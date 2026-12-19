import LeanAudit.Twins

/-!
# Twins report: clusters over one or more fingerprint databases

Databases from different Lake projects (and toolchains) merge by declaration
name; the first occurrence wins. Each finding names its members by module and
line and carries an estimated cost in source lines that one meaning occupies
more than once.
-/

open Lean

namespace LeanAudit.Twins

structure Member where
  name : Name
  module : Name
  line : Nat
  lines : Nat
  kind : String
  deriving Inhabited, BEq, ToJson, FromJson

structure TwinFinding where
  cls : String
  title : String
  members : Array Member
  evidence : String
  cost : Nat
  deriving Inhabited, ToJson, FromJson

def Member.text (m : Member) : String := s!"{m.name} ({m.module}:{m.line}, {m.lines} lines)"

def TwinFinding.text (f : TwinFinding) : String :=
  let ms := f.members.toList.map Member.text
  s!"[{f.cls}] {f.title} | cost {f.cost} lines | {f.evidence}\n  " ++ String.intercalate "\n  " ms

def member (e : Entry) : Member := ⟨e.name, e.module, e.line, e.lines, e.kind⟩

def shortOf (n : Name) : String := match n with
  | .str _ s => s
  | _ => toString n

/-- Short names of the first few members, for titles. -/
def names (ms : Array Member) : String :=
  let shown := (ms.extract 0 3).toList.map fun m => s!"`{shortOf m.name}`"
  let more := if ms.size > 3 then s!" and {ms.size - 3} more" else ""
  String.intercalate ", " shown ++ more

private def surplus (ms : Array Member) : Nat :=
  let total := ms.foldl (· + ·.lines) 0
  total - ms.foldl (fun a m => max a m.lines) 0

private def jaccard (a b : Array String) : Float × Nat :=
  let common := (a.filter b.contains).size
  let union := a.size + b.size - common
  (if union == 0 then 0 else common.toFloat / union.toFloat, common)

/-- Order-preserving deduplication in linear time (`List.eraseDups` is quadratic). -/
def dedup {α} [BEq α] [Hashable α] (xs : Array α) : Array α := Id.run do
  let mut seen : Std.HashSet α := {}
  let mut out := #[]
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out

private def pct (x : Float) : String := s!"{(x * 100).round.toUInt64}%"

/-! ## Union-find -/

private structure UF where
  parent : Array Nat

private partial def UF.find (u : UF) (i : Nat) : Nat :=
  let p := u.parent[i]!
  if p == i then i else u.find p

private def UF.union (u : UF) (i j : Nat) : UF :=
  let a := u.find i
  let b := u.find j
  if a == b then u else ⟨u.parent.set! (max a b) (min a b)⟩

private def UF.groups (u : UF) (idx : Array Nat) : Array (Array Nat) := Id.run do
  let mut m : Std.HashMap Nat (Array Nat) := {}
  for i in idx do
    let r := u.find i
    m := m.insert r ((m.getD r #[]).push i)
  return m.values.toArray.filter (·.size >= 2)

/-! ## Classes -/

def codeKinds : List String := ["def", "abbrev", "type", "pred", "opaque"]
def typeKinds : List String := ["structure", "inductive", "class", "type"]

/-- Same structure through helpers: equal shape and equal type. -/
def exactTwins (es : Array Entry) (minSize := 24) : Array TwinFinding := Id.run do
  let mut groups : Std.HashMap (UInt64 × UInt64) (Array Nat) := {}
  for i in [:es.size] do
    let e := es[i]!
    if e.size < minSize || !(codeKinds.contains e.kind || typeKinds.contains e.kind) then continue
    let k := (e.shape, if typeKinds.contains e.kind then 0 else e.type)
    groups := groups.insert k ((groups.getD k #[]).push i)
  let mut out := #[]
  for idx in groups.values do
    if idx.size < 2 then continue
    -- Enumerations agree in shape whenever their sizes agree. Ask for shared
    -- constructor names among inductives; definitions need nothing more.
    let mut uf : UF := ⟨Array.range es.size⟩
    for a in idx do
      for b in idx do
        if a < b then
          let (ea, eb) := (es[a]!, es[b]!)
          let ok := if ea.ctorNames.isEmpty && eb.ctorNames.isEmpty then true
            else (jaccard ea.ctorNames eb.ctorNames).1 >= 0.5
          if ok then uf := uf.union a b
    for g in uf.groups idx do
      let ms := g.map (member es[·]!)
      let e := es[g[0]!]!
      out := out.push {
        cls := "exact", title := s!"{names ms} are structurally identical {e.kind}s ({e.size} nodes)",
        members := ms, evidence := "equal shape after unfolding project references 3 rounds",
        cost := surplus ms }
  return out

private def similarity (a b : Array UInt64) : Float :=
  if a.size != b.size || a.isEmpty then 0 else
  let same := (List.range a.size).foldl (fun n k => if a[k]! == b[k]! then n+1 else n) 0
  same.toFloat / a.size.toFloat

/-- MinHash LSH over subterm sets, then a Jaccard estimate per candidate pair. -/
def nearTwins (es : Array Entry) (threshold := 0.75) (minSize := 40) : Array TwinFinding := Id.run do
  let rows := 4
  let mut buckets : Std.HashMap (Nat × UInt64) (Array Nat) := {}
  let mut idx := #[]
  for i in [:es.size] do
    let e := es[i]!
    if e.size < minSize || e.minhash.size != minhashWidth then continue
    if !(codeKinds.contains e.kind || typeKinds.contains e.kind) then continue
    idx := idx.push i
    for band in [:minhashWidth / rows] do
      let key := (List.range rows).foldl (fun h k => mixHash h e.minhash[band*rows + k]!) (band.toUInt64)
      buckets := buckets.insert (band, key) ((buckets.getD (band, key) #[]).push i)
  let mut uf : UF := ⟨Array.range es.size⟩
  let mut sims : Std.HashMap (Nat × Nat) Float := {}
  for b in buckets.values do
    if b.size < 2 || b.size > 40 then continue
    for x in b do
      for y in b do
        if x < y && !sims.contains (x, y) then
          let (ex, ey) := (es[x]!, es[y]!)
          if ex.shape == ey.shape && ex.type == ey.type then continue
          let ratio := (max ex.size ey.size).toFloat / (min ex.size ey.size).toFloat
          if ratio > 2.5 then continue
          let s := similarity ex.minhash ey.minhash
          sims := sims.insert (x, y) s
          if s >= threshold then uf := uf.union x y
  let mut out := #[]
  for g in uf.groups idx do
    let ms := g.map (member es[·]!)
    let mut best := 0.0
    for ((x, y), s) in sims do
      if g.contains x && g.contains y && s > best then best := s
    let modules := (dedup (g.map (es[·]!.module))).toList
    out := out.push {
      cls := "near", title := s!"{names ms} are near-identical {es[g[0]!]!.kind}s",
      members := ms, cost := surplus ms,
      evidence := s!"subterm Jaccard up to {pct best}, {modules.length} module(s)" }
  return out

/-- One proposition stated and proved more than once. -/
def statements (es : Array Entry) (minSize := 16) : Array TwinFinding := Id.run do
  let mut groups : Std.HashMap UInt64 (Array Nat) := {}
  for i in [:es.size] do
    let e := es[i]!
    if e.kind != "theorem" || e.size < minSize then continue
    groups := groups.insert e.type ((groups.getD e.type #[]).push i)
  let mut out := #[]
  for g in groups.values do
    if g.size < 2 then continue
    let ms := g.map (member es[·]!)
    out := out.push {
      cls := "statement", title := s!"{names ms} state the same theorem ({es[g[0]!]!.size} nodes)",
      members := ms, cost := surplus ms, evidence := "equal statement shape; proofs are irrelevant" }
  return out

/-- A type name defined in several namespaces. -/
def homonyms (es : Array Entry) : Array TwinFinding := Id.run do
  let mut groups : Std.HashMap String (Array Nat) := {}
  for i in [:es.size] do
    let e := es[i]!
    if !typeKinds.contains e.kind then continue
    let s := shortOf e.name
    if s.length < 3 then continue
    groups := groups.insert s ((groups.getD s #[]).push i)
  let mut out := #[]
  for (s, g) in groups do
    if g.size < 2 then continue
    let shapes := (dedup (g.map (es[·]!.shape))).size
    let ms := g.map (member es[·]!)
    let what := if shapes == 1 then "all one shape" else s!"{shapes} different shapes"
    out := out.push {
      cls := "homonym", title := s!"`{s}` defined {g.size} times",
      members := ms, cost := g.size, evidence := what }
  return out

/-- The same definition-plus-lemmas family in two namespaces. -/
def skeletons (es : Array Entry) : Array TwinFinding := Id.run do
  let mut byName : Std.HashMap Name Nat := {}
  for i in [:es.size] do byName := byName.insert es[i]!.name i
  -- (namespace, base) ↦ companion suffixes
  let mut companions : Std.HashMap (Name × String) (Array String) := {}
  for e in es do
    let .str ns s := e.name | continue
    let parts := s.splitOn "_"
    for k in [1:parts.length] do
      let base := String.intercalate "_" (parts.take k)
      let suf := String.intercalate "_" (parts.drop k)
      if suf.isEmpty then continue
      if !byName.contains (.str ns base) then continue
      companions := companions.insert (ns, base) ((companions.getD (ns, base) #[]).push suf)
  let mut families : Std.HashMap String (Array (Name × Array String)) := {}
  for ((ns, base), sufs) in companions do
    if base.length < 4 || sufs.size < 2 then continue
    let some i := byName[Name.str ns base]? | continue
    if !codeKinds.contains es[i]!.kind then continue
    families := families.insert base ((families.getD base #[]).push (ns, sufs))
  let mut out := #[]
  for (base, fams) in families do
    if fams.size < 2 then continue
    for a in [:fams.size] do
      for b in [a+1:fams.size] do
        let (na, sa) := fams[a]!
        let (nb, sb) := fams[b]!
        let common := (sa.filter sb.contains).qsort (· < ·)
        if common.size < 2 then continue
        let names := #[Name.str na base, Name.str nb base] ++
          common.flatMap fun c => #[Name.str na (base ++ "_" ++ c), Name.str nb (base ++ "_" ++ c)]
        let ms := names.filterMap fun n => byName[n]?.map (member es[·]!)
        let cost := min (ms.filter (·.name.getPrefix == na) |>.foldl (· + ·.lines) 0)
                        (ms.filter (·.name.getPrefix == nb) |>.foldl (· + ·.lines) 0)
        out := out.push {
          cls := "skeleton",
          title := s!"`{base}` and its companions in {na} and {nb}",
          members := ms, cost, evidence := s!"shared companions {common.toList}" }
  return out

/-- Normalized constructor names, for aligning splits over different types. -/
private def norm (s : String) : String := (String.ofList (s.toList.filter Char.isAlphanum)).toLower

/-- Many functions casing over the same constructors: one meaning per constructor, restated. -/
def restated (es : Array Entry) (minFns := 3) : Array TwinFinding := Id.run do
  -- Constructor vocabulary of each split inductive.
  let mut vocab : Std.HashMap Name (Array String) := {}
  for e in es do
    if !e.ctorNames.isEmpty then vocab := vocab.insert e.name (e.ctorNames.map norm)
  let mut uses : Std.HashMap Name (Array (Nat × Split)) := {}
  for i in [:es.size] do
    for s in es[i]!.splits do
      if !vocab.contains s.ind then
        vocab := vocab.insert s.ind ((s.arms.map (·.ctor)).filter (· != "_") |>.map norm)
      uses := uses.insert s.ind ((uses.getD s.ind #[]).push (i, s))
  -- Align inductives with largely the same constructor names.
  let inds := uses.keys.toArray.qsort Name.lt
  let mut uf : UF := ⟨Array.range inds.size⟩
  for a in [:inds.size] do
    for b in [a+1:inds.size] do
      let (va, vb) := (vocab[inds[a]!]!, vocab[inds[b]!]!)
      let (j, common) := jaccard va vb
      let small := min va.size vb.size
      -- Containment would chain every operator vocabulary into one family.
      if common >= 6 && j >= 0.5 && small > 0 then uf := uf.union a b
  let mut fams : Std.HashMap Nat (Array Nat) := {}
  for k in [:inds.size] do
    let r := uf.find k
    fams := fams.insert r ((fams.getD r #[]).push k)
  let mut out := #[]
  for members in fams.values do
    let types := members.map (inds[·]!)
    -- One record per function, merging its splits.
    let mut fns : Std.HashMap Nat (Array Arm) := {}
    for t in types do
      for (i, s) in uses.getD t #[] do
        fns := fns.insert i ((fns.getD i #[]) ++ s.arms)
    if fns.size < minFns then continue
    let modules := (dedup (fns.keys.toArray.map (es[·]!.module))).toList
    if modules.length < 2 then continue
    let semantic := fns.toArray.filter fun (_, arms) =>
      let named := arms.filter (·.ctor != "_")
      named.size >= 4 && 2 * (named.filter (!·.ops.isEmpty)).size >= named.size
    -- Agreement of operation classes on shared constructors between semantic functions.
    let mut agree := 0.0
    let mut pairs := 0
    for x in [:semantic.size] do
      for y in [x+1:semantic.size] do
        let (_, ax) := semantic[x]!
        let (_, ay) := semantic[y]!
        let mut sum := 0.0
        let mut n := 0
        for a in ax do
          if a.ops.isEmpty || a.ctor == "_" then continue
          if let some b := ay.find? (fun b => norm b.ctor == norm a.ctor && !b.ops.isEmpty) then
            sum := sum + (jaccard a.ops b.ops).1
            n := n + 1
        if n >= 3 then
          agree := agree + sum / n.toFloat
          pairs := pairs + 1
    let ms := (fns.keys.toArray.qsort (· < ·)).map (member es[·]!)
    let semLines := semantic.foldl (fun n (i, _) => n + es[i]!.lines) 0
    let ctors := (types.map fun t => (vocab.getD t #[]).size).foldl max 0
    let agreement := if pairs == 0 then "no two semantic splits to compare"
      else s!"operation classes agree {pct (agree / pairs.toFloat)} on shared constructors"
    out := out.push {
      cls := "restated",
      title := s!"{fns.size} functions split {types.toList} ({ctors} constructors) across {modules.length} modules",
      members := ms, cost := if semantic.size >= 2 then semLines else 0,
      evidence := s!"{semantic.size} compute per constructor; {agreement}" }
  return out

/-- IDF-weighted Jaccard between modules over named features. -/
private def weighted (occ : Std.HashMap String (Array Name)) (n : Float) (mult : String → Float)
    (idf := true) (maxDf := 60) : Std.HashMap (Name × Name) (Float × Nat) := Id.run do
  let weight := fun (f : String) (df : Nat) => if idf then mult f * Float.log (n / df.toFloat) else 1
  let mut total : Std.HashMap Name Float := {}
  for (f, ms) in occ do
    for m in ms do total := total.insert m (total.getD m 0 + weight f ms.size)
  let mut shared : Std.HashMap (Name × Name) (Float × Nat) := {}
  for (f, ms) in occ do
    if ms.size < 2 || ms.size > maxDf then continue
    let w := weight f ms.size
    for a in ms do
      for b in ms do
        if Name.lt a b && a.getPrefix != b.getPrefix then
          let (s, k) := shared.getD (a, b) (0, 0)
          shared := shared.insert (a, b) (s + w, k + 1)
  return shared.fold (init := {}) fun acc k (s, c) =>
    let union := total.getD k.1 0 + total.getD k.2 0 - s
    acc.insert k (if union <= 0 then 0 else s / union, c)

private def stopTokens : List String :=
  ["eq", "of", "to", "mk", "is", "ok", "go", "aux", "def", "spec", "sound", "lemma", "iff", "le",
   "lt", "ne", "the", "and", "or", "not", "at", "on", "in", "with", "get", "set", "run", "val",
   "eval", "step", "size", "length", "nil", "cons", "zero", "one", "succ", "map", "fold", "list",
   "nat", "bool", "some", "none", "all", "any", "wf", "fst", "snd", "cases", "simp", "apply"]

/-- Groups of modules in different namespaces that agree in their rare
literals (opcode tables, round constants, moduli; IDF-weighted, small values
discounted), in the vocabulary of their declaration names, or that share twin
clusters: one specification written in several places, often in different
representations. -/
def affinity (es : Array Entry) (twins : Array TwinFinding) : Array TwinFinding := Id.run do
  let mut litOcc : Std.HashMap String (Array Name) := {}
  let mut vocOcc : Std.HashMap String (Array Name) := {}
  for e in es do
    for x in e.lits do
      let f := toString x
      let ms := litOcc.getD f #[]
      if !ms.contains e.module then litOcc := litOcc.insert f (ms.push e.module)
    for t in tokens (shortOf e.name) do
      if t.length < 2 || stopTokens.contains t || t.all Char.isDigit then continue
      let ms := vocOcc.getD t #[]
      if !ms.contains e.module then vocOcc := vocOcc.insert t (ms.push e.module)
  let n := (dedup (es.map (·.module))).size.toFloat
  let lit := weighted litOcc n fun f => if f.toNat! >= 256 then 1 else 0.3
  let voc := weighted vocOcc n fun _ => 1
  -- Unweighted agreement catches a table of small constants (opcodes) whose
  -- members are each common but whose combination is not.
  let plain := weighted litOcc n (fun _ => 1) (idf := false) (maxDf := 400)
  let mut twinCount : Std.HashMap (Name × Name) Nat := {}
  for f in twins do
    let ms := dedup (f.members.map (·.module))
    for a in ms do
      for b in ms do
        if Name.lt a b && a.getPrefix != b.getPrefix then
          twinCount := twinCount.insert (a, b) (twinCount.getD (a, b) 0 + 1)
  -- (pair, literal agreement, shared literals, twin clusters, vocabulary agreement, shared tokens)
  let mut pairs : Array ((Name × Name) × Float × Nat × Nat × Float × Nat) := #[]
  for k in dedup (lit.keys.toArray ++ voc.keys.toArray ++ twinCount.keys.toArray) do
    let (j, l) := lit.getD k (0, 0)
    let (v, w) := voc.getD k (0, 0)
    let t := twinCount.getD k 0
    let (u, ul) := plain.getD k (0, 0)
    let table := u >= 0.4 && ul >= 12 && w >= 4
    if (j >= 0.3 && l >= 8) || (v >= 0.25 && w >= 6) || t >= 3 || table then
      pairs := pairs.push (k, max j (if table then u else 0), max l (if table then ul else 0), t, v, w)
  -- Cluster on strong edges only; a large group falls back to its pairs.
  let strong := pairs.filter fun (_, j, l, t, v, w) => (j >= 0.6 && l >= 12) || (v >= 0.4 && w >= 10) || t >= 3
  let mods := dedup (strong.flatMap fun ((a, b), _) => #[a, b])
  let index := mods.zipIdx.foldl (fun (m : Std.HashMap Name Nat) (x, i) => m.insert x i) {}
  let mut uf : UF := ⟨Array.range mods.size⟩
  for ((a, b), _) in strong do uf := uf.union index[a]! index[b]!
  let mut groups : Array (Array Name) := #[]
  for g in uf.groups (Array.range mods.size) do
    let gm := g.map (mods[·]!)
    if gm.size <= 10 then groups := groups.push gm
    else
      let inside := (strong.filter fun ((a, _), _) => gm.contains a).qsort
        (fun x y => x.2.1 + x.2.2.2.2.1 > y.2.1 + y.2.2.2.2.1)
      for ((a, b), _) in inside.extract 0 10 do groups := groups.push #[a, b]
  -- Weaker pairs outside every strong group still count as findings.
  let covered := groups.foldl (fun (s : NameSet) g => g.foldl (·.insert ·) s) {}
  for ((a, b), _) in pairs do
    if !covered.contains a && !covered.contains b then groups := groups.push #[a, b]
  let mut out := #[]
  for gm in groups do
    let inside := pairs.filter fun ((a, b), _) => gm.contains a && gm.contains b
    let best := inside.foldl (fun x (_, j, _, _, _, _) => max x j) 0
    let most := inside.foldl (fun x (_, _, l, _, _, _) => max x l) 0
    let twins := inside.foldl (fun x (_, _, _, t, _, _) => x + t) 0
    let vbest := inside.foldl (fun x (_, _, _, _, v, _) => max x v) 0
    let vmost := inside.foldl (fun x (_, _, _, _, _, w) => max x w) 0
    let ms := gm.map fun m => (⟨m, m, 0, 0, "module"⟩ : Member)
    out := out.push {
      cls := "affinity", title := s!"{gm.size} modules restate one specification: {gm.toList.take 4}",
      members := ms, cost := twins * 10 + (best * 100).toUInt64.toNat + (vbest * 100).toUInt64.toNat,
      evidence := s!"literals agree up to {pct best} ({most} shared), name vocabulary up to {pct vbest} ({vmost} shared rare tokens), {twins} twin clusters" }
  return out

structure Report where
  databases : Array String
  entries : Nat
  findings : Array TwinFinding
  deriving ToJson, FromJson

def report (es : Array Entry) (dbs : Array String) : Report :=
  let ex := exactTwins es
  let near := nearTwins es
  let fs := ex ++ near ++ statements es ++ homonyms es ++ skeletons es ++ restated es
  let fs := fs ++ affinity es (ex ++ near)
  let order := ["restated", "skeleton", "exact", "near", "affinity", "homonym", "statement"]
  let rank := fun (c : String) => order.findIdx (· == c)
  ⟨dbs, es.size, fs.qsort fun a b =>
    if a.cls != b.cls then rank a.cls < rank b.cls
    else if a.cost != b.cost then a.cost > b.cost else a.title < b.title⟩

def load (paths : Array String) : IO (Array Entry) := do
  let mut seen : NameSet := {}
  let mut out := #[]
  for p in paths do
    let j ← IO.ofExcept (Json.parse (← IO.FS.readFile p))
    let db : Db ← IO.ofExcept (fromJson? j)
    for e in db.entries do
      if seen.contains e.name then continue
      seen := seen.insert e.name
      out := out.push e
  return out

def Report.markdown (r : Report) (perClass := 40) : String := Id.run do
  let mut lines := #[s!"# Twins over {r.entries} declarations", "",
    s!"Databases: {r.databases.toList}", ""]
  for cls in ["restated", "skeleton", "exact", "near", "affinity", "homonym", "statement"] do
    let fs := r.findings.filter (·.cls == cls)
    if fs.isEmpty then continue
    lines := lines.push s!"## {cls} ({fs.size})" |>.push ""
    for f in fs.extract 0 perClass do
      lines := lines.push s!"- **{f.title}** · cost {f.cost} · {f.evidence}"
      for m in f.members.extract 0 12 do lines := lines.push s!"  - `{m.name}` {m.module}:{m.line} ({m.lines} lines)"
      if f.members.size > 12 then lines := lines.push s!"  - … {f.members.size - 12} more"
    if fs.size > perClass then lines := lines.push s!"- … {fs.size - perClass} more in JSON"
    lines := lines.push ""
  return String.intercalate "\n" lines.toList

/-! ## Accrual against a baseline -/

/-- A finding is the same cluster when its class and member set agree. -/
def TwinFinding.key (f : TwinFinding) : String :=
  f.cls ++ "|" ++ String.intercalate "," ((f.members.map (toString ·.name)).qsort (· < ·)).toList

structure Change where
  status : String
  finding : TwinFinding
  /-- Members absent from every baseline cluster of the class it grew from. -/
  added : Array Name := #[]
  deriving ToJson

/-- Clusters that are new since `base`, and old clusters that gained members. -/
def accrual (base r : Report) : Array Change := Id.run do
  let keys := base.findings.foldl (fun (s : Std.HashSet String) f => s.insert f.key) {}
  let mut byMember : Std.HashMap (String × Name) (Array Name) := {}
  for f in base.findings do
    let ms := f.members.map (·.name)
    for m in ms do byMember := byMember.insert (f.cls, m) ((byMember.getD (f.cls, m) #[]) ++ ms)
  let mut out := #[]
  for f in r.findings do
    if keys.contains f.key then continue
    let old := f.members.filter fun m => byMember.contains (f.cls, m.name)
    if old.isEmpty then out := out.push ⟨"new", f, f.members.map (·.name)⟩
    else
      let known := old.foldl (fun (s : NameSet) m => (byMember.getD (f.cls, m.name) #[]).foldl (·.insert ·) s) {}
      let added := (f.members.map (·.name)).filter (!known.contains ·)
      if !added.isEmpty then out := out.push ⟨"grown", f, added⟩
  return out

def changesMarkdown (cs : Array Change) (base : String) : String := Id.run do
  let mut lines := #[s!"# Twin clusters new since {base}: {(cs.filter (·.status == "new")).size} new, {(cs.filter (·.status == "grown")).size} grown", ""]
  for c in cs do
    let f := c.finding
    lines := lines.push s!"- **{c.status} {f.cls}: {f.title}** · cost {f.cost} · {f.evidence}"
    for m in f.members.extract 0 12 do
      let mark := if c.added.contains m.name then " (added)" else ""
      lines := lines.push s!"  - `{m.name}` {m.module}:{m.line}{mark}"
  return String.intercalate "\n" lines.toList

/-- Each expectation line is `class token...`: some finding of that class must
mention every token in its title, evidence or member names. -/
private def has (s t : String) : Bool := t.isEmpty || (s.splitOn t).length > 1

def check (r : Report) (spec : String) : Array String := Id.run do
  let mut missing := #[]
  for raw in spec.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    let cls :: toks := line.splitOn " " |>.filter (!·.isEmpty) | continue
    let hit := r.findings.any fun f =>
      f.cls == cls && toks.all fun t =>
        has f.title t || has f.evidence t ||
        f.members.any fun m => has (toString m.name) t || has (toString m.module) t
    if !hit then missing := missing.push line
  return missing

end LeanAudit.Twins

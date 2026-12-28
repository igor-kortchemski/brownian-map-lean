/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.Basic
public import BrownianMap.Triangulations.DecoratedTree
public import BrownianMap.Quadrangulations.CutGraph

/-!
# Definitions for the coding of pointed triangulations

A midpoint is added to each flat edge of a pointed triangulation, which gives a bipartite map, and
the mobile of this map is read as a decorated tree. Both the mobile and the decorated tree are
readings of one syntax tree (`Stem`). `Profile` describes the mobiles obtained, `Good` the marked
bipartite maps, `Frame` the correspondence between a mobile and its map, `Split` the insertion of
the midpoints and `Trace` the comparison of the two contours.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

/-! ## The two readings of a group -/

mutual
  /-- Remaining groups at an original vertex. -/
  inductive Stem
    | stop
    | more (up : Bool) (group : Branch) (rest : Stem)

  /-- A group tree with the complete subtrees attached to its leaves. -/
  inductive Branch
    | tip (down : Bool) (child : Stem)
    | fork (left right : Branch)
end

/-- A tree decorated in preorder. Separating the shape avoids dependent equality
of the label functions when comparing two descriptions. -/
structure Record (α : Type) where
  /-- The shape of the tree. -/
  tree : PlaneTree
  /-- The data of the vertices, in depth-first order. -/
  data : List α

/-- The record with root datum `x` and the given subtrees. -/
def recordNode {α : Type} (x : α) (cs : List (Record α)) : Record α :=
  ⟨.node (cs.map Record.tree), x :: cs.flatMap Record.data⟩

/-- The groups at a vertex: the step up or not, and the group tree. -/
abbrev Groups := List (Bool × GroupTree)

/-- Keep the root's groups and its ordered forest separate until the root is closed. -/
abbrev OpenRoot := Groups × List (Record Groups)

/-- Close the root: its groups become the datum of the root. -/
def closeRoot (a : OpenRoot) : Record Groups := recordNode a.1 a.2

mutual
  /-- The groups at the current vertex and the forest of its children. -/
  def Stem.unroll : Stem → OpenRoot
    | .stop => ([], [])
    | .more a g s =>
      let p := g.unroll
      let q := s.unroll
      ((a, p.1) :: q.1, p.2 ++ q.2)

  /-- The group tree of a branch and the trees attached to its leaves. -/
  def Branch.unroll : Branch → GroupTree × List (Record Groups)
    | .tip b s => (.leaf b, [closeRoot s.unroll])
    | .fork g h =>
      let p := g.unroll
      let q := h.unroll
      (.node p.1 q.1, p.2 ++ q.2)
end

/-- First reading of a syntax tree: the plane tree with its groups. -/
def Stem.plain (s : Stem) : Record Groups := closeRoot s.unroll

/-- Syntax trees whose decorated tree has `N` vertices. -/
abbrev SyntaxTree (N : ℕ) := {s : Stem // s.plain.tree.size = N}

/-- The record of a decorated tree: its shape and its groups in depth-first order. -/
def decorations {N : ℕ} (T : DecoratedTree N) : Record Groups :=
  ⟨T.tree, List.ofFn fun i => (T.decoration (T.tree.dfsEquiv i)).1⟩

mutual
  /-- Each group starts with a quadrangle. Its last child resumes the parent. -/
  def Stem.collapse : Stem → ℤ → Record ℤ
    | .stop, z => recordNode z []
    | .more a g s, z => recordNode z [g.collapse (z + if a then 1 else 0), s.collapse z]

  /-- Two visits to each midpoint. The second visit is the rightmost leaf. -/
  def Branch.collapse : Branch → ℤ → Record ℤ
    | .tip b s, z => recordNode z [s.collapse (z - if b then 1 else 0), recordNode z []]
    | .fork g h, z => recordNode z [g.collapse z, h.collapse z, recordNode z []]
end

/-- The subtrees attached to the leaves of a branch, from left to right. -/
def Branch.childStems : Branch → List Stem
  | .tip _ s => [s]
  | .fork g h => g.childStems ++ h.childStems

/-- The subtrees attached to all the groups of a vertex, in order. -/
def Stem.childStems : Stem → List Stem
  | .stop => []
  | .more _ g r => g.childStems ++ r.childStems

/-- The vertex whose rightmost leaf comes just before the child number `j` of `a`. -/
def prevAddress (a : List ℕ) : ℕ → List ℕ
  | 0 => a
  | j + 1 => a ++ [j]

/-- Mobiles, in the form used by `bgw`: well-labelled plane trees. -/
abbrev Mobile := WellLabelledPlaneTree
/-- The white vertices of a mobile are the leaves of the tree. -/
abbrev White (L : Mobile) := LeafVertex L.tree

/-- The record of a mobile: its shape and its labels in depth-first order. -/
def labels (L : Mobile) : Record ℤ :=
  ⟨L.tree, List.ofFn fun i => L.label (L.tree.dfsEquiv i)⟩

/-- The number of corners of the white contour, without the final return to the root. -/
abbrev period (L : Mobile) : ℕ := L.tree.size - 1

/-- Includes the terminal occurrence of the root. Values beyond it are irrelevant. -/
def white (L : Mobile) (i : ℕ) : White L :=
  rightmostLeafProjection L (if h : i < L.tree.size then ⟨i, h⟩ else ⟨0, L.tree.size_pos⟩)

/-- The label of the white vertex at corner `i`. -/
def height (L : Mobile) (i : ℕ) : ℤ := L.label (white L i).1

/-- Within the tree, `white` is the rightmost leaf below the vertex of that index. -/
theorem white_of_lt (L : Mobile) {i : ℕ} (h : i < L.tree.size) :
    white L i = rightmostLeafProjection L ⟨i, h⟩ := by
  unfold white
  rw [dite_eq_left h]

/-- The terminal corner of the white contour equals its initial corner. -/
theorem white_period (L : Mobile) : white L (period L) = white L 0 := by
  have hs : 0 < L.tree.size := L.tree.size_pos
  rw [white_of_lt L (show period L < L.tree.size by unfold period; omega), white_of_lt L hs]
  exact rightmostLeafProjection_terminal L

/-- The gap after corner i belongs to the parent of the *next* DFS vertex. -/
def owner (L : Mobile) (i : Fin (period L)) : List ℕ :=
  (L.tree.dfsEquiv ⟨i.val + 1, by have := i.isLt; unfold period at this; omega⟩).val.dropLast

/-- Local constraints pulled back from a subdivided triangulation.
The final root visit is excluded from all incidence counts. -/
structure Profile (N : ℕ) (L : Mobile) (P : White L → Prop) : Prop where
  root : ¬ P (white L 0)
  originals : Nat.card {u // ¬ P u} = N
  twice : ∀ u, P u → Nat.card {i : Fin (period L) // white L i = u} = 2
  peak : ∀ i < period L, P (white L (i + 1)) → height L i ≤ height L (i + 1)
  faces : ∀ a : InternalVertex L.tree,
    (outdegree a.1 = 2 ∧ ∃! i : Fin (period L), owner L i = a.1.1 ∧ P (white L i)) ∨
    (outdegree a.1 = 3 ∧ ∀ i : Fin (period L), owner L i = a.1.1 → P (white L i))

/-! ## The bipartite map and its descending darts -/

/-- Rooted pointed bipartite planar maps, before the quotient by renumbering. -/
abbrev Bip := RawOrientedPointedMap
/-- The vertices of a bipartite map. -/
abbrev BV {m : ℕ} (B : Bip m) := OrbitClass B.rotation.vertex
/-- The faces of a bipartite map. -/
abbrev BF {m : ℕ} (B : Bip m) := OrbitClass (facePerm B.rotation)
/-- The darts of a map with `m` edges. -/
abbrev Dart (m : ℕ) := Fin (2 * m)
/-- Rooted pointed bipartite maps of all sizes. -/
abbrev Key := Σ m, OrientedRootedPointedBipartiteMap m

/-- The isomorphism class of a map, with its size. -/
def key {m : ℕ} (B : Bip m) : Key :=
  ⟨m, OrientedRootedPointedBipartiteMap.ofRaw B⟩

/-- The image of a mobile and a sign under the bijection of `bgw`. -/
def image (L : Mobile) (h : 0 < period L) (b : Bool) : Key :=
  let T : LabelledMobileCell L.tree.size (L.tree.degreeCount 0) := ⟨L, rfl, rfl⟩
  ⟨period L, (bdgjsMap (by unfold period at h; omega) T b).1⟩

/-- The origin of a dart. -/
def src {m : ℕ} (B : Bip m) (d : Dart m) : BV B := orbit B.rotation.vertex d

/-- The distance to the marked point. -/
def radial {m : ℕ} (B : Bip m) (x : BV B) : ℕ :=
  (mapSimpleGraph B.rotation).dist x B.point

/-- A dart that goes one step closer to the marked point. -/
def desc {m : ℕ} (B : Bip m) (d : Dart m) : Prop :=
  radial B (src B (B.rotation.edge d)) < radial B (src B d)

/-- Turning around a vertex does not change the origin of a dart. -/
theorem src_vertex {m : ℕ} (B : Bip m) (d : Dart m) :
    src B (B.rotation.vertex d) = src B d :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))

/-- The face on the other side of a dart. -/
def rightFace {m : ℕ} (B : Bip m) (d : Dart m) : BF B :=
  orbit (facePerm B.rotation) (B.rotation.edge d)

/-- A descending dart whose opposite dart lies on the face `f`. -/
def incident {m : ℕ} (B : Bip m) (f : BF B) (d : Dart m) : Prop :=
  desc B d ∧ rightFace B d = f

/-- Conditions needed for erasing a specified set of vertices. Incidences are
counted by darts, including when a vertex is visited repeatedly. -/
structure Good (n : ℕ) {m : ℕ} (B : Bip m) (M : BV B → Prop) : Prop where
  point : ¬ M B.point
  root : ¬ M (src B B.rootDart)
  opposite : ¬ M (src B (B.rotation.edge B.rootDart))
  originals : Nat.card {v // ¬ M v} = n
  degree : ∀ v, M v → Nat.card {d // src B d = v} = 2
  down : ∀ d, M (src B d) → desc B d
  faces : ∀ f : BF B,
    (faceDegree f = 4 ∧ ∃! d, incident B f d ∧ M (src B d)) ∨
    (faceDegree f = 6 ∧ ∀ d, incident B f d → M (src B d))

/-- No edge joins two vertices of a good set, since both its darts would be descending. -/
theorem Good.separate {n m : ℕ} {B : Bip m} {M : BV B → Prop} (hM : Good n B M) (d : Dart m)
    (hd : M (src B d)) : ¬ M (src B (B.rotation.edge d)) := fun he => by
  have h₁ := hM.down d hd
  have h₂ := hM.down _ he
  unfold desc at h₁ h₂
  rw [B.rotation.edge_involutive] at h₂
  exact Nat.lt_asymm h₁ h₂

/-- The extra face assertion is at every gap. The source index of that gap
precedes the child in preorder. No choice of a particular raw representative. -/
structure Frame (L : Mobile) (b : Bool) {m : ℕ} (B : Bip m) where
  pos : 0 < period L
  /-- The vertices of the map are the white vertices and the distinguished one. -/
  vertex : Option (White L) ≃ BV B
  point : vertex none = B.point
  /-- The descending dart at each corner of the white contour. -/
  dart : Fin (period L) ≃ {d // desc B d}
  /-- The faces of the map are the internal vertices of the tree. -/
  face : InternalVertex L.tree ≃ BF B
  start : ∀ i, src B (dart i).1 = vertex (some (white L i))
  finish : ∀ i : Fin (period L), IsCyclicTarget (white L) (period L) (fun u => L.label u.1) i
    (vertex.symm (src B (B.rotation.edge (dart i).1)))
  root : (dart ⟨0, pos⟩).1 = if b then B.rootDart else B.rotation.edge B.rootDart
  levels : ∃ c : ℤ, ∀ u, (radial B (vertex (some u)) : ℤ) = L.label u.1 + c
  degrees : ∀ a, faceDegree (face a) = 2 * outdegree a.1
  incidence : ∀ i a, rightFace B (dart i).1 = face a ↔ owner L i = a.1.1

/-! ## Splitting and joining edges -/

/-- Rooted pointed maps with the number of edges of a triangulation with `n` vertices. -/
abbrev Tri (n : ℕ) := RawPointedPlanarMap (3 * (n - 2))
/-- The vertices of a pointed map. -/
abbrev RV {k : ℕ} (R : RawPointedPlanarMap k) := OrbitClass R.rotation.vertex

/-- The map itself, or the map with its root edge reversed. -/
def oriented {k : ℕ} (R : RawPointedPlanarMap k) (b : Bool) : RawPointedPlanarMap k :=
  if b then R else { R with rootDart := R.rotation.edge R.rootDart }

/-- A dart whose two ends are at the same distance from the marked point. -/
def flat {k : ℕ} (R : RawPointedPlanarMap k) (d : Dart k) : Prop :=
  (planarGraph R.rotation).dist (orbit R.rotation.vertex d) R.point =
  (planarGraph R.rotation).dist (orbit R.rotation.vertex (R.rotation.edge d)) R.point

/-- Identify the old darts by their origins. At a split edge follow the
involution, turn once about the midpoint, then follow the involution again. -/
structure Split {k m : ℕ} (R : RawPointedPlanarMap k) (B : Bip m) (M : BV B → Prop) where
  /-- The darts of the map are those of the bipartite map that start at an unmarked vertex. -/
  keep : Dart k ≃ {d // ¬ M (src B d)}
  root : (keep R.rootDart).1 = B.rootDart
  point : ∀ d, orbit R.rotation.vertex d = R.point ↔ src B (keep d).1 = B.point
  turn : ∀ d, (keep (R.rotation.vertex d)).1 = B.rotation.vertex (keep d).1
  direct : ∀ d, ¬ M (src B (B.rotation.edge (keep d).1)) →
    (keep (R.rotation.edge d)).1 = B.rotation.edge (keep d).1
  across : ∀ d, M (src B (B.rotation.edge (keep d).1)) →
    (keep (R.rotation.edge d)).1 =
      B.rotation.edge (B.rotation.vertex (B.rotation.edge (keep d).1))

/-- The split edges are the flat edges. -/
def FlatTest {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m} {M : BV B → Prop}
    (s : Split R B M) : Prop :=
  ∀ d, flat R d ↔ M (src B (B.rotation.edge (s.keep d).1))

/-- The properties available immediately after inserting the new darts,
before computing distances in the bipartite graph. -/
structure Inserted {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m} {M : BV B → Prop}
    (s : Split R B M) : Prop where
  point : ¬ M B.point
  degree : ∀ v, M v → Nat.card {d // src B d = v} = 2
  separate : ∀ d, M (src B d) → ¬ M (src B (B.rotation.edge d))
  test : FlatTest s

/-- What the insertion of the midpoints preserves: distances to the marked point, the number of
non-flat edges, which is that of the descending darts starting at an unmarked vertex, and distances
between vertices up to an inequality. -/
structure MetricData {k m : ℕ} {R : RawPointedPlanarMap k} {B : Bip m} {M : BV B → Prop}
    (s : Split R B M) : Prop where
  test : FlatTest s
  down : ∀ d, M (src B d) → desc B d
  count : R.nonFlatEdges = Nat.card {d // desc B d ∧ ¬ M (src B d)}
  vertices : ∃ e : RV R ≃ {v // ¬ M v},
    (∀ d, (e (orbit R.rotation.vertex d)).1 = src B (s.keep d).1) ∧
    (∀ x, (planarGraph R.rotation).dist x R.point = radial B (e x).1) ∧
    ∀ x y, (planarGraph R.rotation).dist x y ≤
      (mapSimpleGraph B.rotation).dist (e x).1 (e y).1

/-- A triangulation whose root edge is not flat. -/
def Valid {k : ℕ} (R : RawPointedPlanarMap k) : Prop :=
  IsTriangulated R.rotation ∧ R.RootNotFlat

/-! ## Comparison of contours -/

/-- A forward gap with no label below its initial label before its end.
The last step is allowed to drop. The endpoints need not be distinct. -/
def Hop (L : Mobile) (x y : White L) : Prop :=
  ∃ p q, p < q ∧ q ≤ period L ∧ white L p = x ∧ white L q = y ∧
    ∀ k, p ≤ k → k < q → height L p ≤ height L k

/-- There is a chain of `r` hops from the first vertex to the second one. -/
inductive Hops (L : Mobile) : ℕ → White L → White L → Prop
  | nil (x) : Hops L 0 x x
  | cons {r x y z} : Hop L x y → Hops L r y z → Hops L (r + 1) x z

/-- One of the two arcs between `i` and `j` on the circle of length `r` stays above `a`. -/
def Arc (z : ℕ → ℤ) (r i j : ℕ) (a : ℤ) : Prop :=
  (∀ k, i ≤ k → k ≤ j → a ≤ z k) ∨ ∀ k ≤ r, k ≤ i ∨ j ≤ k → a ≤ z k

/-- The last index of the contour of a tree with `N` vertices. -/
def stopIndex (N : ℕ) : ℕ := 2 * (N - 1)

/-- A comparison of the contour of a decorated tree with that of a mobile. Some corners of the
tree, the real ones, are matched in order with corners of the mobile. Each other corner follows a
real one, and is joined to it by chains of hops in both directions, of total length at most the
number of children plus one. In the intended construction the omitted corners are those strictly
between children of the same group; the structure does not require it. The first and final root
visits are both real, even though they give one dart. -/
structure Trace {N : ℕ} (T : DecoratedTree N) (L : Mobile) (P : White L → Prop) where
  /-- The vertices of the tree are the unmarked white vertices. -/
  embed : T.tree.Vertex ≃ {u // ¬ P u}
  label : ∀ u, L.label (embed u).1.1 = T.label u
  root : (embed ⟨[], isVertex_nil T.tree⟩).1 = white L 0
  count : Nat.card {i : Fin (period L) // ¬ P (white L i)} = N - 1 + T.groupCount
  /-- The corners of the tree that are matched with a corner of the mobile. -/
  real : ℕ → Prop
  /-- The corner of the mobile matched with a real corner of the tree. -/
  pos : ℕ → ℕ
  first : real 0 ∧ pos 0 = 0
  last : real (stopIndex N) ∧ pos (stopIndex N) = period L
  mono : ∀ i j, i < j → j ≤ stopIndex N → real i → real j → pos i < pos j
  visit : ∀ i ≤ stopIndex N, real i → white L (pos i) = (embed (T.corner i)).1
  gap : ∀ i j, i < j → j ≤ stopIndex N → real i → real j →
    (∀ k, i < k → k < j → ¬ real k) →
    ∀ p, pos i ≤ p → p < pos j → height L (pos i) ≤ height L p
  missing : ∀ i ≤ stopIndex N, ¬ real i →
    real (i - 1) ∧ |T.label (T.corner i) - T.label (T.corner (i - 1))| ≤ 1 ∧
    ∃ a b, a + b ≤ outdegree (T.corner i) + 1 ∧
      Hops L a (embed (T.corner i)).1 (embed (T.corner (i - 1))).1 ∧
      Hops L b (embed (T.corner (i - 1))).1 (embed (T.corner i)).1

/-- The distance in the bipartite map between two white vertices. -/
def whiteDist {m : ℕ} {L : Mobile} {b : Bool} {B : Bip m} (F : Frame L b B)
    (x y : White L) : ℤ :=
  (mapSimpleGraph B.rotation).dist (F.vertex (some x)) (F.vertex (some y))

/-- The two distance bounds in the bipartite map: along an arc of the contour, and across a hop. -/
def WhiteBounds {m : ℕ} {L : Mobile} {b : Bool} {B : Bip m} (F : Frame L b B) : Prop :=
    (∀ i j a, i ≤ j → j ≤ period L → Arc (height L) (period L) i j a →
      whiteDist F (white L i) (white L j) ≤ height L i + height L j - 2 * a + 2) ∧
    ∀ x y, Hop L x y → whiteDist F x y ≤ 2 + L.label y.1 - L.label x.1

/-- The distance bound along the contour of the decorated tree. -/
def Transferred {N m : ℕ} {T : DecoratedTree N} {L : Mobile} {P : White L → Prop}
    {b : Bool} {B : Bip m} (F : Frame L b B) (t : Trace T L P) : Prop :=
  ∀ (K i j : ℕ) (a : ℤ), (∀ u : T.tree.Vertex, outdegree u ≤ K) →
    i ≤ j → j ≤ stopIndex N → Arc (fun k => T.label (T.corner k)) (stopIndex N) i j a →
    whiteDist F (t.embed (T.corner i)).1 (t.embed (T.corner j)).1 ≤
      T.label (T.corner i) + T.label (T.corner j) - 2 * a + 2 * K + 10

end

end BrownianMap.TriCoding

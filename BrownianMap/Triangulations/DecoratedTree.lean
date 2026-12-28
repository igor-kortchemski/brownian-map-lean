/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Quadrangulations.LabelledTree

/-!
# Decorated trees

Plane trees in which the children of each vertex are divided into groups, each with a binary tree
and label steps. They code pointed triangulations.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open scoped unitInterval

namespace BrownianMap

/-- The binary tree of a group of children. A leaf stands for a child and carries the last step of
its label: `true` for `-1`, `false` for `0`. -/
inductive GroupTree
  | leaf (down : Bool)
  | node (left right : GroupTree)

/-- The last steps of the labels of the children of a group, from left to right. -/
def GroupTree.steps : GroupTree → List ℤ
  | leaf down => [if down then -1 else 0]
  | node l r => l.steps ++ r.steps

/-- The increments of the labels of the children of a group. The first step, `1` or `0`, is common
to the whole group. -/
def groupIncrements (g : Bool × GroupTree) : List ℤ :=
  g.2.steps.map fun b => (if g.1 then 1 else 0) + b

/-- The increments of the labels of the children of a vertex, for a list of groups. -/
def increments (gs : List (Bool × GroupTree)) : List ℤ := (gs.map groupIncrements).flatten

/-- A decoration of a vertex with `k` children: a division of its children into groups, with the
binary tree and the label steps of each group. -/
def Decoration (k : ℕ) := {gs : List (Bool × GroupTree) // (increments gs).length = k}

/-- A plane tree with `N` vertices and a decoration of each vertex, with the labels they give. -/
structure DecoratedTree (N : ℕ) where
  /-- The plane tree. -/
  tree : PlaneTree
  size_eq : tree.size = N
  /-- The groups of children of each vertex. -/
  decoration : ∀ u : tree.Vertex, Decoration (outdegree u)
  /-- The label of a vertex. -/
  label : tree.Vertex → ℤ
  label_root : label ⟨[], isVertex_nil tree⟩ = 0
  label_child : ∀ (u : tree.Vertex) (i : Fin (outdegree u)),
    label (childVertex u i) = label u + (increments (decoration u).1).getD i 0

/-- The vertex at position `i` of the contour, for `0 ≤ i ≤ 2 (N - 1)`. -/
def DecoratedTree.corner {N : ℕ} (T : DecoratedTree N) (i : ℕ) : T.tree.Vertex :=
  ⟨T.tree.vertexContour.getD i [], LabelledTree.isVertex_getD_vertexContour T.tree i⟩

/-- The number of groups of children in a decorated tree. -/
noncomputable def DecoratedTree.groupCount {N : ℕ} (T : DecoratedTree N) : ℕ :=
  ∑ᶠ u : T.tree.Vertex, (T.decoration u).1.length

end BrownianMap

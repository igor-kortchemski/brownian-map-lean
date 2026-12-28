/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.Law
public import BrownianMap.Triangulations.DecorationCount
public import BrownianMap.Quadrangulations.TreeLaw
public import BGW.StableTrees.ExactPlaneTreeLaw
public import BGW.Tree.VertexFinite
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.List.GetD
import all BGW.RandomMaps.LabelledMobileAuxBase

/-!
# The law of a uniform decorated tree: definitions
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

instance Decoration.instFinite (k : ℕ) : Finite (Decoration k) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_decoration]
    exact mul_ne_zero (by positivity) (Nat.choose_pos (by omega)).ne')

instance Decoration.instNonempty (k : ℕ) : Nonempty (Decoration k) := by
  refine (Nat.card_ne_zero.1 ?_).1
  rw [card_decoration]
  exact mul_ne_zero (by positivity) (Nat.choose_pos (by omega)).ne'

instance Decoration.instMeasurableSpace (k : ℕ) : MeasurableSpace (Decoration k) := ⊤

instance Decoration.instDiscreteMeasurableSpace (k : ℕ) :
    DiscreteMeasurableSpace (Decoration k) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The increment of the label of child `i`. -/
def Decoration.increment {k : ℕ} (δ : Decoration k) (i : ℕ) : ℤ := (increments δ.1).getD i 0

open scoped Classical in
/-- The increment of the label of child `i` of the vertex with address `w`. -/
noncomputable def addressIncrement (t : PlaneTree) (δ : ∀ u : t.Vertex, Decoration (outdegree u))
    (w : List ℕ) (i : ℕ) : ℤ :=
  if h : t.IsVertex w then (δ ⟨w, h⟩).increment i else 0

/-- The label of `u`: the sum of the increments along the path from the root to `u`. -/
noncomputable def decorationLabel (t : PlaneTree) (δ : ∀ u : t.Vertex, Decoration (outdegree u))
    (u : t.Vertex) : ℤ :=
  ∑ i ∈ Finset.range u.1.length, addressIncrement t δ (u.1.take i) (u.1.getD i 0)

/-- The label of a child is the label of its parent plus the increment. -/
theorem decorationLabel_child (t : PlaneTree) (δ : ∀ u : t.Vertex, Decoration (outdegree u))
    (u : t.Vertex) (i : Fin (outdegree u)) :
    decorationLabel t δ (childVertex u i) = decorationLabel t δ u + (δ u).increment i := by
  have hc : (childVertex u i).1 = u.1 ++ [i.1] := rfl
  unfold decorationLabel
  rw [hc, List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    have h₁ : (u.1 ++ [i.1]).take j = u.1.take j := List.take_append_of_le_length hj.le
    have h₂ : (u.1 ++ [i.1]).getD j 0 = u.1.getD j 0 := List.getD_append _ _ _ _ hj
    rw [h₁, h₂]
  · have h₁ : (u.1 ++ [i.1]).take u.1.length = u.1 := by simp
    have h₂ : (u.1 ++ [i.1]).getD u.1.length 0 = i := by simp [List.getD_eq_getElem?_getD]
    rw [h₁, h₂]
    exact dite_eq_left u.2

/-- The decorated tree given by a plane tree and the decorations of its vertices. -/
noncomputable def decoratedTreeOf {m : ℕ} (t : PlaneTreeWithEdges m)
    (δ : ∀ u : t.1.Vertex, Decoration (outdegree u)) : DecoratedTree (m + 1) where
  tree := t.1
  size_eq := t.2
  decoration := δ
  label := decorationLabel t.1 δ
  label_root := rfl
  label_child := decorationLabel_child t.1 δ

/-- The plane tree of a decorated tree. -/
def DecoratedTree.plane {m : ℕ} (T : DecoratedTree (m + 1)) : PlaneTreeWithEdges m :=
  ⟨T.tree, T.size_eq⟩

/-- The labels of a decorated tree are the sums of the increments. -/
theorem DecoratedTree.label_eq {N : ℕ} (T : DecoratedTree N) :
    T.label = decorationLabel T.tree T.decoration := by
  funext ⟨u, hu⟩
  induction u using List.reverseRecOn with
  | nil => exact T.label_root
  | append_singleton u i ih =>
    let v : T.tree.Vertex := ⟨u, hu.prefix⟩
    have hi : i < outdegree v := (isVertex_append_singleton_iff (fringe_subtree v) i).1 hu
    have h₁ := T.label_child v ⟨i, hi⟩
    have h₂ := decorationLabel_child T.tree T.decoration v ⟨i, hi⟩
    have h₃ : T.label v = _ := ih hu.prefix
    rw [h₃] at h₁
    exact h₁.trans h₂.symm

/-- A decorated tree is given by its plane tree and its decorations. -/
theorem decoratedTreeOf_plane {m : ℕ} (T : DecoratedTree (m + 1)) :
    decoratedTreeOf T.plane T.decoration = T := by
  have h := T.label_eq
  obtain ⟨t, ht, δ, l, h₀, h₁⟩ := T
  change l = decorationLabel t δ at h
  subst h
  rfl

instance DecoratedTree.instFinite (m : ℕ) : Finite (DecoratedTree (m + 1)) :=
  Finite.of_surjective (fun p : Σ t : PlaneTreeWithEdges m,
      ∀ u : t.1.Vertex, Decoration (outdegree u) => decoratedTreeOf p.1 p.2)
    fun T => ⟨⟨T.plane, T.decoration⟩, decoratedTreeOf_plane T⟩

instance DecoratedTree.instNonempty (m : ℕ) : Nonempty (DecoratedTree (m + 1)) :=
  ⟨decoratedTreeOf (Classical.arbitrary _) fun _ => Classical.arbitrary _⟩

instance DecoratedTree.instMeasurableSpace (N : ℕ) : MeasurableSpace (DecoratedTree N) := ⊤

instance DecoratedTree.instDiscreteMeasurableSpace (N : ℕ) :
    DiscreteMeasurableSpace (DecoratedTree N) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The law of the plane tree of a uniform decorated tree with `m` edges. -/
noncomputable def planeTreeLaw (m : ℕ) : ProbabilityMeasure (PlaneTreeWithEdges m) :=
  (uniformLaw (DecoratedTree (m + 1))).map DecoratedTree.plane

/-- Independent uniform decorations of the vertices of a tree. -/
noncomputable def decorationLaw (t : PlaneTree) :
    ProbabilityMeasure (∀ u : t.Vertex, Decoration (outdegree u)) :=
  ⟨Measure.pi fun u : t.Vertex => (uniformLaw (Decoration (outdegree u)) : Measure _),
    inferInstance⟩

end BrownianMap

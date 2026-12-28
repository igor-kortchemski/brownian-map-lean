/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.Basic
import BrownianMap.Triangulations.Coding

/-!
# The law of the space of a uniform triangulation
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open scoped unitInterval

namespace BrownianMap

/-- The tree with `N + 1` vertices in which each vertex but the last has one child. -/
private def path : ℕ → PlaneTree
  | 0 => leaf
  | N + 1 => node [path N]

private theorem size_path (N : ℕ) : (path N).size = N + 1 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [path, size_node, ih]; omega

private theorem increments_replicate (k : ℕ) :
    increments (List.replicate k (false, GroupTree.leaf false)) = List.replicate k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [increments] at ih ⊢
    rw [List.replicate_succ, List.map_cons, List.flatten_cons, ih, List.replicate_succ]
    rfl

/-- The path with all labels equal to zero, each child being a group of its own. -/
private def pathTree (N : ℕ) : DecoratedTree (N + 1) where
  tree := path N
  size_eq := size_path N
  decoration u := ⟨List.replicate (outdegree u) (false, GroupTree.leaf false), by
    rw [increments_replicate, List.length_replicate]⟩
  label _ := 0
  label_root := rfl
  label_child u i := by
    simp only [increments_replicate]
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl

theorem nonempty_rootedTriangulation (n : ℕ) (hn : 3 ≤ n) : Nonempty (RootedTriangulation n) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  obtain ⟨Φ, hΦ, -⟩ := exists_triangulation_coding (N + 2) hn
  exact ⟨⟨Quotient.mk _ (Φ (pathTree N, true)).toRawBoundaryMap, _, rfl, (hΦ _).1⟩⟩

instance RootedTriangulation.instNonempty (n : ℕ) : Nonempty (RootedTriangulation (n + 3)) :=
  nonempty_rootedTriangulation (n + 3) (by omega)

/-- The scale `(3 / n)^{1/4}` of distances in a triangulation with `n` vertices. -/
noncomputable def triangulationScale (n : ℕ) : ℝ := (3 / n) ^ (1 / 4 : ℝ)

theorem triangulationScale_pos {n : ℕ} (hn : 0 < n) : 0 < triangulationScale n := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 hn
  unfold triangulationScale
  positivity

/-- The law of the vertex set of a uniform rooted triangulation with `n + 3` vertices, with the
graph distance multiplied by `(3 / (n + 3))^{1/4}` and the uniform probability measure. -/
noncomputable def triangulationSpaceLaw (n : ℕ) : ProbabilityMeasure MeasuredGHSpace.{0} :=
  (uniformLaw (RootedTriangulation (n + 3))).map fun M =>
    MeasuredGHSpace.scale (triangulationScale (n + 3)) (triangulationScale_pos (by omega))
      (triangulationSpace M)

end BrownianMap

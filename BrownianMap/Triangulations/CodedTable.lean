/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.TripleDefs

/-!
# The distances of a coded triangulation form a table

The heights, the labels and the distances of the corners of a decorated tree satisfy
`IsCodingTable`, with an error given by the largest number of children of a vertex.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-- The height changes by one at each step of the contour. -/
lemma abs_contourAt_succ_sub (t : PlaneTree) {i : ℕ} (hi : i < 2 * (t.size - 1)) :
    |(t.contourAt (i + 1) : ℤ) - t.contourAt i| = 1 := by
  have hlen : t.contour.length = 2 * (t.size - 1) + 1 := by
    rw [← map_length_vertexContour, List.length_map, length_vertexContour]
  have h := List.isChain_iff_getElem.mp (isChain_contour t) i (by omega)
  have h₀ : t.contourAt i = t.contour[i] := List.getD_eq_getElem t.contour 0 (by omega)
  have h₁ : t.contourAt (i + 1) = t.contour[i + 1] := List.getD_eq_getElem t.contour 0 (by omega)
  rw [← h₀, ← h₁] at h
  rcases h with h | h
  · rw [← h]
    simp
  · rw [← h]
    simp

/-- The length of the address of a visited vertex is the height of the contour. -/
private lemma length_getD_vertexContour (t : PlaneTree) (k : ℕ) :
    (t.vertexContour.getD k []).length = t.contourAt k := by
  change _ = t.contour.getD k 0
  rw [← map_length_vertexContour]
  exact (List.getD_map t.vertexContour [] List.length (n := k)).symm

/-- Two visits at the same height, with nothing lower in between, are visits of the same vertex. -/
private lemma getD_vertexContour_eq (t : PlaneTree) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ 2 * (t.size - 1)) (hH : t.contourAt i = t.contourAt j)
    (hmin : ∀ k, i ≤ k → k ≤ j → t.contourAt i ≤ t.contourAt k) :
    t.vertexContour.getD i [] = t.vertexContour.getD j [] := by
  have hget : ∀ k ≤ j, t.vertexContour[k]? = some (t.vertexContour.getD k []) := fun k hk => by
    have hlt : k < t.vertexContour.length := by
      rw [length_vertexContour]
      omega
    rw [List.getD_eq_getElem t.vertexContour [] hlt, List.getElem?_eq_getElem hlt]
  obtain ⟨k, hik, hkj, hk⟩ := lca_visit_between_contour_visits (hget i hij) (hget j le_rfl)
  rw [min_eq_left hij] at hik
  rw [max_eq_right hij] at hkj
  have hle := hmin k hik hkj
  rw [← length_getD_vertexContour t k, Option.some.inj ((hget k hkj).symm.trans hk)] at hle
  have hl := lca_prefix_left (t.vertexContour.getD i []) (t.vertexContour.getD j [])
  have hr := lca_prefix_right (t.vertexContour.getD i []) (t.vertexContour.getD j [])
  exact (hl.eq_of_length_le (by rwa [length_getD_vertexContour])).symm.trans
    (hr.eq_of_length_le (by rwa [length_getD_vertexContour, ← hH]))

namespace TriangulationCoding

variable {n : ℕ} (Φ : TriangulationCoding n) (c : DecoratedTree (n + 2) × Bool)

/-- The heights, the labels and the distances in the map of the corners of a decorated tree form a
table. The error in the upper bound for the distances is `2 Δ + 10`, where `Δ` is the largest
number of children of a vertex. -/
theorem isCodingTable : IsCodingTable (2 * (n + 1)) c.1.tree.contourAt c.1.cornerLabel
    (Φ.cornerDist c) (2 * maxOutdegree c.1.tree + 10) := by
  have hsize : 2 * (c.1.tree.size - 1) = 2 * (n + 1) := by
    rw [c.1.size_eq]
    omega
  refine
    { height_step := fun i hi => abs_contourAt_succ_sub c.1.tree (hsize ▸ hi)
      dist_self := fun i => SimpleGraph.dist_self
      dist_comm := fun i j => SimpleGraph.dist_comm
      dist_triangle := fun i j k => (connected_planarGraph (Φ.map c).rotation).dist_triangle
      dist_eq_zero := fun i j hij hj hH hmin => ?_
      dist_le := fun i j m hij hj hm => ?_ }
  · have h : c.1.corner i = c.1.corner j :=
      Subtype.ext (getD_vertexContour_eq c.1.tree hij (hsize ▸ hj) hH hmin)
    rw [cornerDist, h, SimpleGraph.dist_self]
  · have h := Φ.dist_le c i j m hij hj hm
    rw [cornerDist]
    push_cast
    linarith

end TriangulationCoding

end BrownianMap

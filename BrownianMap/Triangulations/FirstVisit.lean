/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.TwoPointDefs

/-!
# First visits of the vertices in the contour

The first visit of the `i`-th vertex in depth-first order occurs at time `2 * i` minus its depth,
and summing over depth-first indices recovers the sum over all vertices.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-- The first visit of the `i`-th depth-first vertex occurs at `2 * i` minus its depth, and is at
most the traversal duration. -/
theorem firstVisit_add_contourAt (t : PlaneTree) {i : ℕ} (hi : i < t.size) :
    firstVisit t i + t.contourAt (firstVisit t i) = 2 * i ∧ firstVisit t i ≤ 2 * (t.size - 1) := by
  have hiV : i < t.vertices.length := by
    simpa only [length_vertices] using hi
  let u := t.vertices[i]'hiV
  have hgetD : t.vertices.getD i [] = u := List.getD_eq_getElem t.vertices [] hiV
  have hfirst : firstVisit t i = t.vertexContour.idxOf u := by
    simp only [firstVisit, hgetD]
  have huV : t.IsVertex u := (mem_vertices_iff t u).mp (List.getElem_mem hiV)
  have hbalance : t.vertexContour.idxOf u + u.length = 2 * t.vertices.idxOf u :=
    idxOf_vertexContour_add_length t u huV
  have hidxV : t.vertices.idxOf u = i := (nodup_vertices t).idxOf_getElem i hiV
  have hheight : t.heightSeq i = u.length := by
    have hgetSome : t.vertices[i]? = some u := List.getElem?_eq_getElem hiV
    simp [heightSeq, hgetSome]
  have hadd : firstVisit t i + u.length = 2 * i := by
    rw [hfirst, hbalance, hidxV]
  have hcontour : t.contourAt (firstVisit t i) = u.length := by
    have hsub : 2 * i - t.heightSeq i = firstVisit t i := by
      rw [hheight]
      omega
    rw [← hsub, contourAt_firstVisit t hi, hheight]
  refine ⟨?_, ?_⟩
  · rw [hcontour]
    exact hadd
  · omega

/-- For `i < t.size`, the contour vertex at the first visit of `i` is `t.dfsEquiv i`. -/
theorem contourVertex_firstVisit (t : PlaneTree) (i : Fin t.size) :
    contourVertex t (firstVisit t (i : ℕ)) = t.dfsEquiv i := by
  have hiV : (i : ℕ) < t.vertices.length := by
    simpa only [length_vertices] using i.2
  let u := t.vertices[(i : ℕ)]'hiV
  have hgetD : t.vertices.getD (i : ℕ) [] = u := List.getD_eq_getElem t.vertices [] hiV
  have hfirst : firstVisit t (i : ℕ) = t.vertexContour.idxOf u := by
    simp only [firstVisit, hgetD]
  have huV : t.IsVertex u := (mem_vertices_iff t u).mp (List.getElem_mem hiV)
  have huC : u ∈ t.vertexContour := (mem_vertexContour_iff t u).mpr huV
  have hlt : t.vertexContour.idxOf u < t.vertexContour.length :=
    List.idxOf_lt_length_of_mem huC
  apply Subtype.ext
  rw [dfsEquiv_apply_val]
  change t.vertexContour.getD (firstVisit t (i : ℕ)) [] = u
  rw [hfirst, List.getD_eq_getElem t.vertexContour [] hlt, List.getElem_idxOf hlt]

/-- A uniform vertex is the vertex met at the first visit of a uniform index. -/
theorem sum_vertex_eq_sum_firstVisit (t : PlaneTree) {M : Type*} [AddCommMonoid M]
    (f : t.Vertex → M) :
    ∑ u, f u = ∑ i ∈ Finset.range t.size, f (contourVertex t (firstVisit t i)) := by
  rw [← Equiv.sum_comp (t.dfsEquiv) f]
  rw [Finset.sum_range (fun i => f (contourVertex t (firstVisit t i)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [contourVertex_firstVisit t i]

end BrownianMap

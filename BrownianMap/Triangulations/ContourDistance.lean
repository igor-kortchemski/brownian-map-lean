/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodeDefs

/-!
# Distances in a plane tree read on its contour

The graph distance between two contour vertices is read from their heights and the minimum
height of the contour between them.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-- The depth of a contour vertex is its length in the tree, i.e. the contour height. -/
lemma length_contourVertex (t : PlaneTree) (k : ℕ) :
    (contourVertex t k).1.length = t.contourAt k := by
  change (t.vertexContour.getD k []).length = t.contour.getD k 0
  rw [← map_length_vertexContour]
  exact (List.getD_map t.vertexContour [] List.length (n := k)).symm

/-- The contour lookup at a time within the traversal is an actual vertex visit. -/
lemma getElem?_vertexContour_contourVertex (t : PlaneTree) {i : ℕ}
    (hi : i ≤ 2 * (t.size - 1)) :
    t.vertexContour[i]? = some (contourVertex t i).1 := by
  have hlt : i < t.vertexContour.length := by
    rw [length_vertexContour]
    omega
  have hget : (contourVertex t i).1 = t.vertexContour[i] :=
    List.getD_eq_getElem t.vertexContour [] hlt
  rw [hget]
  exact List.getElem?_eq_getElem hlt

/-- The minimum height on the contour interval between two times is the depth of the LCA. -/
lemma contourMin_eq_lca_length (t : PlaneTree) {i j : ℕ}
    (hi : i ≤ 2 * (t.size - 1)) (hj : j ≤ 2 * (t.size - 1)) :
    contourMin t i j =
      (lca (contourVertex t i).1 (contourVertex t j).1).length := by
  have ha := getElem?_vertexContour_contourVertex t hi
  have hb := getElem?_vertexContour_contourVertex t hj
  have hmax : max i j ≤ 2 * (t.size - 1) := max_le hi hj
  refine le_antisymm ?_ ?_
  · -- `contourMin ≤ L`, attained at the visit to the LCA.
    obtain ⟨k, hklo, hkhi, hkw⟩ := lca_visit_between_contour_visits ha hb
    have hklt : k < t.vertexContour.length := by
      rw [length_vertexContour]
      omega
    have hget : (contourVertex t k).1 =
        lca (contourVertex t i).1 (contourVertex t j).1 := by
      change t.vertexContour.getD k [] = _
      rw [List.getD_eq_getElem t.vertexContour [] hklt]
      have h := (List.getElem?_eq_getElem hklt).symm.trans hkw
      exact Option.some.inj h
    have hdepth : t.contourAt k =
        (lca (contourVertex t i).1 (contourVertex t j).1).length := by
      rw [← length_contourVertex t k, hget]
    have hk_mem : k ∈ Finset.Icc (min i j) (max i j) :=
      Finset.mem_Icc.mpr ⟨hklo, hkhi⟩
    calc
      contourMin t i j ≤ t.contourAt k := Finset.inf'_le _ hk_mem
      _ = (lca (contourVertex t i).1 (contourVertex t j).1).length := hdepth
  · -- `L ≤ contourMin`: every intermediate visit lies below the LCA.
    refine (Finset.le_inf'_iff (s := Finset.Icc (min i j) (max i j))
      ⟨min i j, by simp⟩ t.contourAt).mpr ?_
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hklt : k < t.vertexContour.length := by
      rw [length_vertexContour]
      omega
    have hkw : t.vertexContour[k]? = some (t.vertexContour.getD k []) := by
      rw [List.getD_eq_getElem t.vertexContour [] hklt]
      exact List.getElem?_eq_getElem hklt
    have hpref := lca_prefix_vertexContour_between_visits ha hb hk.1 hk.2 hkw
    have hlen : (lca (contourVertex t i).1 (contourVertex t j).1).length ≤
        (contourVertex t k).1.length := hpref.length_le
    rw [length_contourVertex] at hlen
    exact hlen

/-- The distance in the tree, read on the contour. -/
theorem graphDist_contourVertex (t : PlaneTree) {i j : ℕ} (hi : i ≤ 2 * (t.size - 1))
    (hj : j ≤ 2 * (t.size - 1)) :
    graphDist (contourVertex t i).1 (contourVertex t j).1 + 2 * contourMin t i j =
      t.contourAt i + t.contourAt j := by
  have hdist := graphDist_add_two_lca (contourVertex t i).1 (contourVertex t j).1
  rw [← contourMin_eq_lca_length t hi hj] at hdist
  rw [length_contourVertex, length_contourVertex] at hdist
  exact hdist

end BrownianMap

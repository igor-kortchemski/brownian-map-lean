/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.ContourDefs


/-!
# The cycle lemma for functions invariant under rotation
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.StableTrees
open scoped ENNReal NNReal

namespace BrownianMap

open BGW.Looptrees ProbabilityTheory

attribute [local instance] planeTreeMeasurableSpace

/-- An admissible size is positive. -/
private theorem admissible_pos {μ : PMF ℕ} {N : ℕ} (hN : Admissible μ N) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · exact (hN (by simp [LocallyFinite.sizeEvent_zero])).elim
  · exact hpos

/-- The bridge probability at `-1` is `N` times the size probability. -/
private theorem ofReal_walkProb_eq {μ : PMF ℕ} {N : ℕ} (hN : Admissible μ N) :
    ENNReal.ofReal (walkProb μ N (-1)) =
      (N : ℝ≥0∞) * LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.sizeEvent N) := by
  have hNpos : 0 < N := admissible_pos hN
  have hsize : (N : ℝ) * (LocallyFinite.bienaymeLaw μ.toMeasure).real
      (LocallyFinite.sizeEvent N) = walkProb μ N (-1) :=
    BGW.StableTrees.Attraction.nat_mul_sizeProb (μ := μ) (n := N) (by omega)
  rw [← hsize, measureReal_def, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The atom of the exact plane-tree law at a plane tree. -/
theorem exactPlaneTreeLaw_apply_singleton {μ : PMF ℕ} {N : ℕ} (hN : Admissible μ N)
    (t : PlaneTree) :
    (exactPlaneTreeLaw μ N : Measure PlaneTree) {t} =
      if t.size = N then
        PlaneTree.weight (fun d => μ.toMeasure {d}) t /
          LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.sizeEvent N)
      else 0 := by
  rw [BGW.Looptrees.exactPlaneTreeLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply BGW.Looptrees.measurable_finiteTreeOrLeaf (measurableSet_singleton t),
    BGW.StableTrees.DiscreteForest.exactTreeLaw_toMeasure μ N hN]
  have hset : (BGW.Looptrees.finiteTreeOrLeaf ⁻¹' {t}) =ᵐ[
      ProbabilityTheory.cond (LocallyFinite.bienaymeLaw μ.toMeasure)
        (LocallyFinite.sizeEvent N)] {t.toLocallyFinite} := by
    filter_upwards [ProbabilityTheory.ae_cond_mem (LocallyFinite.measurableSet_sizeEvent N)]
      with τ hτ
    obtain ⟨σ, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff τ).mpr hτ.1
    simp [BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite,
      PlaneTree.toLocallyFinite_injective.eq_iff]
  rw [measure_congr hset, LocallyFinite.cond_sizeEvent_singleton]

/-- The integral against the exact plane-tree law as a sum over trees of size `N`. -/
private theorem lintegral_exactPlaneTreeLaw_eq_tsum {μ : PMF ℕ} {N : ℕ} (hN : Admissible μ N)
    (G : List ℕ → ℝ≥0∞) :
    ∫⁻ t, G t.degrees ∂(exactPlaneTreeLaw μ N : Measure PlaneTree) =
      ∑' t : {t : PlaneTree // t.size = N},
        G t.1.degrees * (PlaneTree.weight (fun d => μ.toMeasure {d}) t.1 /
          LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.sizeEvent N)) := by
  rw [lintegral_countable']
  simp_rw [exactPlaneTreeLaw_apply_singleton hN]
  have hpoint : ∀ t : PlaneTree,
      G t.degrees * (if t.size = N then
        PlaneTree.weight (fun d => μ.toMeasure {d}) t /
          LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.sizeEvent N)
        else 0) =
      Set.indicator {t : PlaneTree | t.size = N}
        (fun t => G t.degrees * (PlaneTree.weight (fun d => μ.toMeasure {d}) t /
          LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.sizeEvent N))) t := by
    intro t
    by_cases ht : t.size = N <;> simp [Set.indicator, ht]
  simp_rw [hpoint]
  rw [← tsum_subtype {t : PlaneTree | t.size = N}
    (fun t => G t.degrees * (PlaneTree.weight (fun d => μ.toMeasure {d}) t /
      LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.sizeEvent N)))]
  rfl

/-- Rotation of increments is rotation of degrees followed by subtracting one. -/
private theorem increments_rotate (t : PlaneTree) (i : ℕ) :
    t.increments.rotate i = (t.degrees.rotate i).map (fun d : ℕ => (d : ℤ) - 1) := by
  rw [BGW.PlaneTree.increments, ← List.map_rotate]

/-- Re-encoding a step word of length `N` gives its offspring counts. -/
private theorem ofFn_countsOfWord_eq_map {N : ℕ} {x : List ℤ} (hlen : x.length = N) :
    List.ofFn (countsOfWord N x) = x.map (fun a : ℤ => (a + 1).toNat) := by
  subst hlen
  rw [← List.ofFn_getElem_eq_map x (fun a : ℤ => (a + 1).toNat)]
  congr 1
  funext i
  simp [countsOfWord]

/-- The offspring count vector of a rotated Łukasiewicz code is the rotation of the degrees. -/
private theorem ofFn_countsOfWord_rotate_increments {t : PlaneTree} {N : ℕ} (ht : t.size = N)
    (i : ℕ) :
    List.ofFn (countsOfWord N (t.increments.rotate i)) = t.degrees.rotate i := by
  have hlen : (t.increments.rotate i).length = N := by
    simp [BGW.PlaneTree.length_increments, ht]
  rw [ofFn_countsOfWord_eq_map hlen, increments_rotate, List.map_map]
  have hcomp : (fun a : ℤ => (a + 1).toNat) ∘ (fun d : ℕ => (d : ℤ) - 1) = id := by
    funext d
    simp
  rw [hcomp, List.map_id]

/-- The bridge integral as a sum over the bridge count vectors. -/
theorem lintegral_bridgeSet_eq_tsum {μ : PMF ℕ} {N : ℕ} (G : List ℕ → ℝ≥0∞) :
    ∫⁻ x in bridgeSet N, G (List.ofFn x) ∂(Measure.pi fun _ : Fin N => μ.toMeasure) =
      ∑' ω : Fin N → ℕ,
        Set.indicator (countBridges N)
          (fun ω => (∏ i, μ.toMeasure {ω i}) * G (List.ofFn ω)) ω := by
  change ∫⁻ x in countBridges N, G (List.ofFn x)
    ∂(Measure.pi fun _ : Fin N => μ.toMeasure) = _
  rw [lintegral_countable _ (Set.to_countable _)]
  rw [← tsum_subtype (countBridges N)
    (fun ω => (∏ i, μ.toMeasure {ω i}) * G (List.ofFn ω))]
  refine tsum_congr fun ω => ?_
  rw [Measure.pi_singleton, mul_comm]

/-- **Cycle lemma.** For a function of the sequence of numbers of children that does not change
under rotation, a tree with `N` vertices can be replaced by a bridge. -/
theorem lintegral_degrees_exactPlaneTreeLaw {μ : PMF ℕ} {N : ℕ} (hN : Admissible μ N)
    (G : List ℕ → ℝ≥0∞) (hG : ∀ l k, G (l.rotate k) = G l) :
    (∫⁻ t, G t.degrees ∂(exactPlaneTreeLaw μ N : Measure PlaneTree)) *
        ENNReal.ofReal (walkProb μ N (-1)) =
      ∫⁻ x in bridgeSet N, G (List.ofFn x) ∂Measure.pi fun _ : Fin N => μ.toMeasure := by
  let p : ℕ → ℝ≥0∞ := fun d => μ.toMeasure {d}
  let P : ℝ≥0∞ := LocallyFinite.bienaymeLaw μ.toMeasure (LocallyFinite.sizeEvent N)
  have hP0 : P ≠ 0 := hN
  have hPtop : P ≠ ⊤ := measure_ne_top _ _
  have hR := lintegral_bridgeSet_eq_tsum (μ := μ) (N := N) G
  have hbridge_to_tree :
      (∑' ω : Fin N → ℕ,
        Set.indicator (countBridges N)
          (fun ω => (∏ i, p (ω i)) * G (List.ofFn ω)) ω) =
      ∑' q : {t : PlaneTree // t.size = N} × Fin N,
        PlaneTree.weight p q.1.1 * G q.1.1.degrees := by
    let g : List ℤ → ℝ≥0∞ := fun x => G (List.ofFn (countsOfWord N x))
    have h1 := BGW.tsum_bridgeWords_walkWeight_mul p N g
    have hω : (∑' ω : Fin N → ℕ,
        Set.indicator (countBridges N)
          (fun ω => (∏ i, p (ω i)) * G (List.ofFn ω)) ω) =
        ∑' ω : Fin N → ℕ,
        Set.indicator (countBridges N)
          (fun ω => (∏ i, p (ω i)) * g (stepWord ω)) ω := by
      refine tsum_congr fun ω => ?_
      by_cases hmem : ω ∈ countBridges N
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
        simp [g, countsOfWord_stepWord]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
    rw [hω, ← h1]
    have h2 := BGW.tsum_shift_weight_mul p N g
    rw [← h2]
    refine tsum_congr fun q => ?_
    congr 1
    simp only [g]
    rw [ofFn_countsOfWord_rotate_increments q.1.2 q.2]
    exact hG q.1.1.degrees q.2
  have htree_card :
      (∑' q : {t : PlaneTree // t.size = N} × Fin N,
        PlaneTree.weight p q.1.1 * G q.1.1.degrees) =
      (N : ℝ≥0∞) * ∑' t : {t : PlaneTree // t.size = N},
        PlaneTree.weight p t.1 * G t.1.degrees := by
    rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
    refine tsum_congr fun t => ?_
    rw [tsum_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL : (∫⁻ t, G t.degrees ∂(exactPlaneTreeLaw μ N : Measure PlaneTree)) *
      ENNReal.ofReal (walkProb μ N (-1)) =
      (N : ℝ≥0∞) * ∑' t : {t : PlaneTree // t.size = N},
        PlaneTree.weight p t.1 * G t.1.degrees := by
    rw [ofReal_walkProb_eq hN, mul_comm (N : ℝ≥0∞) P, ← mul_assoc]
    rw [lintegral_exactPlaneTreeLaw_eq_tsum hN G]
    have hmulP : (∑' t : {t : PlaneTree // t.size = N},
        G t.1.degrees * (PlaneTree.weight p t.1 / P)) * P =
        ∑' t : {t : PlaneTree // t.size = N},
          G t.1.degrees * PlaneTree.weight p t.1 := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun t => ?_
      rw [div_eq_mul_inv, mul_assoc, mul_assoc, ENNReal.inv_mul_cancel hP0 hPtop, mul_one]
    rw [hmulP, mul_comm (N : ℝ≥0∞)]
    congr 1
    refine tsum_congr fun t => ?_
    exact mul_comm _ _
  rw [hR, hbridge_to_tree, htree_card, ← hL]

end BrownianMap

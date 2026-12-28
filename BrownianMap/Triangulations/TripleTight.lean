/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.TripleDefs
public import BrownianMap.Triangulations.CodedTable
public import BrownianMap.Triangulations.TableCompact
public import BrownianMap.Triangulations.CodeLimit
public import BrownianMap.Triangulations.MaxOutdegree

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Order.LiminfLimsup

/-!
# Tightness of the rescaled distances, and their limits
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-- The rescaled error of the coding table of a decorated tree. -/
private noncomputable def tripleError (n : ℕ) (c : DecoratedTree (n + 2) × Bool) : ℝ :=
  triangulationScale (n + 3) * ((2 * maxOutdegree c.1.tree + 10 : ℕ) : ℝ)

/-- The rescaled coding error exceeds any fixed positive threshold with probability tending
to zero. -/
private lemma tendsto_uniformLaw_tripleError_gt {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (uniformLaw (DecoratedTree (n + 2) × Bool) :
      Measure (DecoratedTree (n + 2) × Bool)) {c | δ < tripleError n c}) atTop (𝓝 0) := by
  have hsmall : ∀ᶠ n : ℕ in atTop, triangulationScale (n + 3) < δ / 20 :=
    tendsto_triangulationScale_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 20))
  have hlim : Tendsto (fun n : ℕ => (uniformLaw (DecoratedTree (n + 2)) :
      Measure (DecoratedTree (n + 2)))
      {T | δ / 4 < triangulationScale (n + 3) * maxOutdegree T.tree}) atTop (𝓝 0) :=
    tendsto_maxOutdegree (by positivity : (0 : ℝ) < δ / 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hsmall] with n hsmall_n
  have hsub : {c : DecoratedTree (n + 2) × Bool | δ < tripleError n c} ⊆
      {c | δ / 4 < triangulationScale (n + 3) * (maxOutdegree c.1.tree : ℝ)} := by
    intro c hc
    have hc' : δ < triangulationScale (n + 3) *
        ((2 * maxOutdegree c.1.tree + 10 : ℕ) : ℝ) := hc
    push_cast at hc'
    have hc'' : δ < 2 * (triangulationScale (n + 3) * (maxOutdegree c.1.tree : ℝ)) +
        10 * triangulationScale (n + 3) := by
      calc δ < triangulationScale (n + 3) *
            (2 * (maxOutdegree c.1.tree : ℝ) + 10) := hc'
        _ = 2 * (triangulationScale (n + 3) * (maxOutdegree c.1.tree : ℝ)) +
              10 * triangulationScale (n + 3) := by ring
    have hbpos : 0 < triangulationScale (n + 3) := triangulationScale_pos (by omega)
    have h10 : 10 * triangulationScale (n + 3) < δ / 2 := by linarith
    have h2 : δ / 2 <
        2 * (triangulationScale (n + 3) * (maxOutdegree c.1.tree : ℝ)) := by linarith
    have hdiv := div_lt_div_of_pos_right h2 (show (0 : ℝ) < 2 by norm_num)
    have hsimp : (δ / 2) / 2 = δ / 4 := by ring
    have hsimp2 : (2 * (triangulationScale (n + 3) * (maxOutdegree c.1.tree : ℝ))) / 2 =
        triangulationScale (n + 3) * (maxOutdegree c.1.tree : ℝ) := by ring
    rwa [hsimp, hsimp2] at hdiv
  refine (measure_mono hsub).trans_eq ?_
  have hmap : (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
      {T | δ / 4 < triangulationScale (n + 3) * maxOutdegree T.tree} =
      (uniformLaw (DecoratedTree (n + 2) × Bool) :
        Measure (DecoratedTree (n + 2) × Bool))
        {c | δ / 4 < triangulationScale (n + 3) * (maxOutdegree c.1.tree : ℝ)} := by
    rw [← uniformLaw_map_fst (α := DecoratedTree (n + 2)) (β := Bool)]
    exact ProbabilityMeasure.map_apply' _ (Measurable.of_discrete).aemeasurable
      MeasurableSet.of_discrete
  exact hmap.symm

/-- There is a vanishing sequence of thresholds whose violation probabilities tend to zero. -/
private lemma exists_vanishing_thresholds :
    ∃ α : ℕ → ℝ, (∀ n, 0 < α n) ∧ Tendsto α atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (uniformLaw (DecoratedTree (n + 2) × Bool) :
        Measure (DecoratedTree (n + 2) × Bool)) {c | α n < tripleError n c}) atTop (𝓝 0) := by
  have hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (uniformLaw (DecoratedTree (n + 2) × Bool) : Measure (DecoratedTree (n + 2) × Bool))
        {c | (1 : ℝ) / (k + 1 : ℝ) < tripleError n c} ≤
        ENNReal.ofReal ((1 : ℝ) / (k + 1 : ℝ)) := by
    intro k
    have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    have hpos_enn : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 : ℝ) / (k + 1 : ℝ)) :=
      ENNReal.ofReal_pos.mpr hpos
    have hev := (tendsto_uniformLaw_tripleError_gt hpos).eventually (Iio_mem_nhds hpos_enn)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    exact ⟨N, fun n hn => (hN n hn).le⟩
  let N : ℕ → ℕ := fun k => Classical.choose (hstep k)
  have hN : ∀ k n, N k ≤ n →
      (uniformLaw (DecoratedTree (n + 2) × Bool) : Measure (DecoratedTree (n + 2) × Bool))
        {c | (1 : ℝ) / (k + 1 : ℝ) < tripleError n c} ≤
        ENNReal.ofReal ((1 : ℝ) / (k + 1 : ℝ)) :=
    fun k => Classical.choose_spec (hstep k)
  let k : ℕ → ℕ := fun n => Nat.findGreatest (fun j => N j ≤ n) n
  let α : ℕ → ℝ := fun n => (1 : ℝ) / (k n + 1 : ℝ)
  have hk_top : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    exact ⟨max M (N M), fun n hn =>
      Nat.le_findGreatest (n := n) (P := fun j => N j ≤ n)
        (le_trans (le_max_left M (N M)) hn)
        (le_trans (le_max_right M (N M)) hn)⟩
  have hαlim : Tendsto α atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hk_top
    simpa [Function.comp_def, α, Nat.cast_add, Nat.cast_one] using h
  refine ⟨α, fun n => by dsimp [α]; positivity, hαlim, ?_⟩
  have hof : Tendsto (fun n : ℕ => ENNReal.ofReal (α n)) atTop (𝓝 0) := by
    simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hαlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hof
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  have hNk : N (k n) ≤ n :=
    Nat.findGreatest_spec (n := n) (P := fun j => N j ≤ n) (Nat.zero_le n) hn
  have h := hN (k n) n hNk
  simpa [α] using h

/-- The product uniform law pushes the rescaled code of the decorated tree to the decorated code
law. -/
private lemma uniformLaw_map_fst_scaledCode {n : ℕ} {S : Set (C(I, ℝ) × C(I, ℝ))}
    (hS : MeasurableSet S) :
    (uniformLaw (DecoratedTree (n + 2) × Bool) :
      Measure (DecoratedTree (n + 2) × Bool)) {c | c.1.scaledCode ∈ S} =
    (decoratedCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) S := by
  have hmeas : Measurable (DecoratedTree.scaledCode (n := n)) := Measurable.of_discrete
  rw [decoratedCodeLaw, ProbabilityMeasure.toMeasure_map, Measure.map_apply hmeas hS]
  rw [← uniformLaw_map_fst (α := DecoratedTree (n + 2)) (β := Bool)]
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_fst (hmeas hS)]
  rfl

/-- The contour function of a plane tree is the interpolation of the contour heights. -/
private lemma contourFunction_eq_interpolate {m : ℕ} (T : DecoratedTree (m + 2)) :
    T.tree.contourFunction =
      interpolate (2 * (m + 1)) (fun i => (T.tree.contourAt i : ℝ)) := by
  have key (L : List ℕ) (hL : L.length = 2 * (m + 1) + 1) (s : I) :
      ∑ i : Fin L.length, (L[i.val] : ℝ) * max 0 (1 - |((L.length - 1 : ℕ) : ℝ) * s - i|) =
        ∑ i ∈ Finset.range (2 * (m + 1) + 1),
          (L.getD i 0 : ℝ) * tent (((2 * (m + 1) : ℕ) : ℝ) * s - i) := by
    rw [← hL, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : L.length - 1 = 2 * (m + 1) := by omega
    rw [List.getD_eq_getElem _ _ i.2, tent, h]
  ext s
  have hlen : T.tree.contour.length = 2 * (m + 1) + 1 := by
    rw [PlaneTree.length_contour, T.size_eq]
    omega
  exact key T.tree.contour hlen s

/-- The rescaled contour is the scaling of the interpolation of the contour heights. -/
private lemma DecoratedTree.scaledContour_eq_interpolate {m : ℕ} (T : DecoratedTree (m + 2)) :
    T.scaledContour = (triangulationScale (m + 3) ^ 2 / 2) •
      interpolate (2 * (m + 1)) (fun i => (T.tree.contourAt i : ℝ)) := by
  rw [DecoratedTree.scaledContour, contourFunction_eq_interpolate T]

theorem isTightMeasureSet_range_tripleLaw (Φ : ∀ n, TriangulationCoding n) :
    IsTightMeasureSet (Set.range fun n =>
      ((Φ n).tripleLaw : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)))) := by
  obtain ⟨α, hαpos, hαlim, hαprob⟩ := exists_vanishing_thresholds
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hεhalf : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨K₁, hK₁, hK₁le⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      isTightMeasureSet_range_decoratedCodeLaw) (ε / 2) hεhalf
  let L : Set C(I, ℝ) := Prod.snd '' K₁
  have hL : IsCompact L := hK₁.image continuous_snd
  obtain ⟨D', hD', hD'prop⟩ := exists_isCompact_interpolate₂_mem_of_isCodingTable hL hαlim
  let ι : (C(I, ℝ) × C(I, ℝ)) × C(I × I, ℝ) →
      C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) := fun p => (p.1.1, p.1.2, p.2)
  have hι : Continuous ι :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  let Kbig : Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) := ι '' (K₁ ×ˢ D')
  have hKbig : IsCompact Kbig := (hK₁.prod hD').image hι
  have hev : ∀ᶠ n : ℕ in atTop,
      (uniformLaw (DecoratedTree (n + 2) × Bool) : Measure (DecoratedTree (n + 2) × Bool))
        {c | α n < tripleError n c} ≤ ε / 2 := by
    have hlt := hαprob.eventually (Iio_mem_nhds hεhalf)
    filter_upwards [hlt] with n hn
    exact hn.le
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev
  let F : Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :=
    ⋃ n ∈ Finset.range n₀, Set.range (Φ n).triple
  have hF_fin : F.Finite := by
    dsimp [F]
    exact (Finset.finite_toSet (Finset.range n₀)).biUnion
      fun n _ => Set.finite_range (Φ n).triple
  have hF_comp : IsCompact F := hF_fin.isCompact
  refine ⟨Kbig ∪ F, hKbig.union hF_comp, fun μ hμ => ?_⟩
  rcases hμ with ⟨n, rfl⟩
  by_cases hn : n < n₀
  · have hpre : (Φ n).triple ⁻¹' (Kbig ∪ F)ᶜ = ∅ := by
      ext c
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
      intro hmem
      exact hmem (Or.inr (Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, ⟨c, rfl⟩⟩))
    have hzero : ((Φ n).tripleLaw : Measure _) (Kbig ∪ F)ᶜ = 0 := by
      rw [TriangulationCoding.tripleLaw, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (Measurable.of_discrete)
          (hKbig.union hF_comp).isClosed.measurableSet.compl,
        hpre, measure_empty]
    rw [hzero]
    exact zero_le
  · have hn₀' : n₀ ≤ n := le_of_not_gt hn
    have hcode_le : (decoratedCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) K₁ᶜ ≤ ε / 2 :=
      hK₁le (decoratedCodeLaw n) ⟨n, rfl⟩
    have hbad_le : (uniformLaw (DecoratedTree (n + 2) × Bool) :
        Measure (DecoratedTree (n + 2) × Bool)) {c | α n < tripleError n c} ≤ ε / 2 :=
      hn₀ n hn₀'
    have hK1_meas : MeasurableSet K₁ᶜ := hK₁.isClosed.measurableSet.compl
    have hbound : ((Φ n).tripleLaw : Measure _) Kbigᶜ ≤
        (decoratedCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) K₁ᶜ +
          (uniformLaw (DecoratedTree (n + 2) × Bool) :
            Measure (DecoratedTree (n + 2) × Bool))
            {c | α n < tripleError n c} := by
      have hmap : ((Φ n).tripleLaw : Measure _) Kbigᶜ =
          (uniformLaw (DecoratedTree (n + 2) × Bool) :
            Measure (DecoratedTree (n + 2) × Bool)) ((Φ n).triple ⁻¹' Kbigᶜ) := by
        rw [TriangulationCoding.tripleLaw, ProbabilityMeasure.toMeasure_map,
          Measure.map_apply (Measurable.of_discrete) hKbig.isClosed.measurableSet.compl]
      rw [hmap]
      have hsub : (Φ n).triple ⁻¹' Kbigᶜ ⊆
          {c : DecoratedTree (n + 2) × Bool | c.1.scaledCode ∈ K₁ᶜ} ∪
            {c | α n < tripleError n c} := by
        intro c hc
        by_cases hbad : α n < tripleError n c
        · exact Or.inr hbad
        · left
          by_contra hcode
          apply hc
          have hcode_mem : c.1.scaledCode ∈ K₁ := by
            by_contra h
            exact hcode h
          have htab : IsCodingTable (2 * (n + 1)) c.1.tree.contourAt c.1.cornerLabel
              ((Φ n).cornerDist c) (2 * maxOutdegree c.1.tree + 10) :=
            (Φ n).isCodingTable c
          have hE : triangulationScale (n + 3) *
              ((2 * maxOutdegree c.1.tree + 10 : ℕ) : ℝ) ≤ α n := by
            simpa [tripleError] using le_of_not_gt hbad
          have hlab : triangulationScale (n + 3) •
              interpolate (2 * (n + 1)) (fun i => (c.1.cornerLabel i : ℝ)) ∈ L := by
            refine ⟨c.1.scaledCode, hcode_mem, ?_⟩
            rfl
          have hdist := hD'prop n c.1.tree.contourAt c.1.cornerLabel
            ((Φ n).cornerDist c) (2 * maxOutdegree c.1.tree + 10) htab hE hlab
          exact ⟨((c.1.scaledContour, c.1.scaledLabels),
            triangulationScale (n + 3) • interpolate₂ (2 * (n + 1))
              (fun i j => ((Φ n).cornerDist c i j : ℝ))),
            ⟨by simpa [DecoratedTree.scaledCode] using hcode_mem, hdist⟩, rfl⟩
      calc (uniformLaw (DecoratedTree (n + 2) × Bool) :
            Measure (DecoratedTree (n + 2) × Bool)) ((Φ n).triple ⁻¹' Kbigᶜ)
          ≤ (uniformLaw (DecoratedTree (n + 2) × Bool) :
              Measure (DecoratedTree (n + 2) × Bool))
              ({c : DecoratedTree (n + 2) × Bool | c.1.scaledCode ∈ K₁ᶜ} ∪
                {c | α n < tripleError n c}) := measure_mono hsub
        _ ≤ (uniformLaw (DecoratedTree (n + 2) × Bool) :
              Measure (DecoratedTree (n + 2) × Bool)) {c | c.1.scaledCode ∈ K₁ᶜ} +
            (uniformLaw (DecoratedTree (n + 2) × Bool) :
              Measure (DecoratedTree (n + 2) × Bool)) {c | α n < tripleError n c} :=
              measure_union_le _ _
        _ = (decoratedCodeLaw n : Measure (C(I, ℝ) × C(I, ℝ))) K₁ᶜ +
            (uniformLaw (DecoratedTree (n + 2) × Bool) :
              Measure (DecoratedTree (n + 2) × Bool)) {c | α n < tripleError n c} := by
            rw [uniformLaw_map_fst_scaledCode hK1_meas]
    calc ((Φ n).tripleLaw : Measure _) (Kbig ∪ F)ᶜ
        ≤ ((Φ n).tripleLaw : Measure _) Kbigᶜ :=
          measure_mono (Set.compl_subset_compl.mpr Set.subset_union_left)
      _ ≤ (decoratedCodeLaw n : Measure _) K₁ᶜ +
            (uniformLaw (DecoratedTree (n + 2) × Bool) :
              Measure (DecoratedTree (n + 2) × Bool)) {c | α n < tripleError n c} := hbound
      _ ≤ ε / 2 + ε / 2 := add_le_add hcode_le hbad_le
      _ = ε := ENNReal.add_halves ε

/-- Almost every element of a limit is a limit of tables. -/
theorem IsCodedLimit.ae_isCodingTableLimit {Φ : ∀ n, TriangulationCoding n}
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))} (h : IsCodedLimit Φ π) :
    ∀ᵐ x ∂(π : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))),
      IsCodingTableLimit x.1 x.2.1 x.2.2 := by
  obtain ⟨α, hαpos, hαlim, hαprob⟩ := exists_vanishing_thresholds
  obtain ⟨φ, hφ, hlim⟩ := h
  let good : (k : ℕ) → Set (DecoratedTree (φ k + 2) × Bool) :=
    fun k => {c | tripleError (φ k) c ≤ α (φ k)}
  let F : ℕ → Set (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) := fun j =>
    closure (⋃ k ∈ Set.Ici j, (Φ (φ k)).triple '' good k)
  have hF_closed (j : ℕ) : IsClosed (F j) := isClosed_closure
  have hF_ae (j : ℕ) : (π : Measure _) (F j) = 1 := by
    have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
      (isOpen_compl_iff.mpr (hF_closed j))
    have hb_lim : Tendsto (fun k : ℕ =>
        (uniformLaw (DecoratedTree (φ k + 2) × Bool) : Measure _)
          {c | α (φ k) < tripleError (φ k) c}) atTop (𝓝 0) :=
      hαprob.comp hφ.tendsto_atTop
    have hle_ev : ∀ᶠ k : ℕ in atTop,
        ((Φ (φ k)).tripleLaw : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) (F j)ᶜ ≤
          (uniformLaw (DecoratedTree (φ k + 2) × Bool) : Measure _)
            {c | α (φ k) < tripleError (φ k) c} := by
      filter_upwards [eventually_ge_atTop j] with k hk
      have hmeas_set : MeasurableSet (F j)ᶜ := (hF_closed j).isOpen_compl.measurableSet
      have hmap : ((Φ (φ k)).tripleLaw :
            Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) (F j)ᶜ =
          (uniformLaw (DecoratedTree (φ k + 2) × Bool) : Measure _)
            ((Φ (φ k)).triple ⁻¹' (F j)ᶜ) := by
        rw [TriangulationCoding.tripleLaw, ProbabilityMeasure.toMeasure_map,
          Measure.map_apply (Measurable.of_discrete) hmeas_set]
      rw [hmap]
      refine measure_mono fun c hc => ?_
      by_contra hbad
      have hgood : c ∈ good k := by
        dsimp [good]
        exact le_of_not_gt hbad
      exact hc (subset_closure (Set.mem_iUnion₂.mpr ⟨k, hk, c, hgood, rfl⟩))
    have hliminf_le : atTop.liminf (fun k =>
        ((Φ (φ k)).tripleLaw : Measure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) (F j)ᶜ) ≤ 0 := by
      rw [Filter.liminf_le_iff]
      intro y hy
      have hb_small : ∀ᶠ k : ℕ in atTop,
          (uniformLaw (DecoratedTree (φ k + 2) × Bool) : Measure _)
            {c | α (φ k) < tripleError (φ k) c} < y :=
        hb_lim.eventually (Iio_mem_nhds hy)
      have hev : ∀ᶠ k : ℕ in atTop,
          ((Φ (φ k)).tripleLaw : Measure _) (F j)ᶜ < y := by
        filter_upwards [hle_ev, hb_small] with k hk1 hk2
        exact lt_of_le_of_lt hk1 hk2
      exact hev.frequently
    have hcompl0 : (π : Measure _) (F j)ᶜ = 0 :=
      le_antisymm (hopen.trans hliminf_le) zero_le
    have hadd := measure_add_measure_compl (μ := (π : Measure _)) (hF_closed j).measurableSet
    rw [hcompl0, add_zero, measure_univ] at hadd
    exact hadd
  have hFj_ae (j : ℕ) : ∀ᵐ x ∂(π : Measure _), x ∈ F j := by
    rw [ae_iff]
    have h := measure_compl (μ := (π : Measure _)) (hF_closed j).measurableSet
      (measure_ne_top (π : Measure _) (F j))
    rw [measure_univ, hF_ae j, tsub_self] at h
    exact h
  have hF_all : ∀ᵐ x ∂(π : Measure _), ∀ j, x ∈ F j := by
    rw [MeasureTheory.ae_all_iff]
    exact hFj_ae
  filter_upwards [hF_all] with x hx
  have hexists (j : ℕ) :
      ∃ (k : ℕ) (c : DecoratedTree (φ k + 2) × Bool),
        j ≤ k ∧ tripleError (φ k) c ≤ α (φ k) ∧
          dist x ((Φ (φ k)).triple c) < 1 / ((j : ℝ) + 1) := by
    have hxcl : x ∈ closure (⋃ k ∈ Set.Ici j, (Φ (φ k)).triple '' good k) := hx j
    have hδ : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hxcl _ hδ
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hy
    obtain ⟨k, hk, c, hc, rfl⟩ := hy
    exact ⟨k, c, Set.mem_Ici.mp hk, hc, hdist⟩
  let k : ℕ → ℕ := fun j => Classical.choose (hexists j)
  let c : ∀ j, DecoratedTree (φ (k j) + 2) × Bool := fun j =>
    Classical.choose (Classical.choose_spec (hexists j))
  have hk_ge (j : ℕ) : j ≤ k j :=
    (Classical.choose_spec (Classical.choose_spec (hexists j))).1
  have hc_good (j : ℕ) : tripleError (φ (k j)) (c j) ≤ α (φ (k j)) :=
    (Classical.choose_spec (Classical.choose_spec (hexists j))).2.1
  have hc_dist (j : ℕ) :
      dist x ((Φ (φ (k j))).triple (c j)) < 1 / ((j : ℝ) + 1) :=
    (Classical.choose_spec (Classical.choose_spec (hexists j))).2.2
  have hk_top : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    exact ⟨M, fun j hj => le_trans hj (hk_ge j)⟩
  have hφk_top : Tendsto (fun j => φ (k j)) atTop atTop := hφ.tendsto_atTop.comp hk_top
  have hscale_zero : Tendsto (fun j => triangulationScale (φ (k j) + 3)) atTop (𝓝 0) :=
    tendsto_triangulationScale_zero.comp hφk_top
  have htriple_lim : Tendsto (fun j => (Φ (φ (k j))).triple (c j)) atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have hδzero : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun j => by rw [dist_comm]; exact (hc_dist j).le) hδzero
  rw [Prod.tendsto_iff] at htriple_lim
  obtain ⟨h1, htriple_lim₂⟩ := htriple_lim
  rw [Prod.tendsto_iff] at htriple_lim₂
  obtain ⟨h2, hD⟩ := htriple_lim₂
  let N : ℕ → ℕ := fun j => 2 * (φ (k j) + 1)
  let H : ℕ → ℕ → ℕ := fun j => (c j).1.tree.contourAt
  let ℓ : ℕ → ℕ → ℤ := fun j => (c j).1.cornerLabel
  let d : ℕ → ℕ → ℕ → ℕ := fun j => (Φ (φ (k j))).cornerDist (c j)
  let E : ℕ → ℕ := fun j => 2 * maxOutdegree (c j).1.tree + 10
  let a : ℕ → ℝ := fun j => triangulationScale (φ (k j) + 3) ^ 2 / 2
  let b : ℕ → ℝ := fun j => triangulationScale (φ (k j) + 3)
  refine ⟨N, H, ℓ, d, E, a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    simpa [N, H, ℓ, d, E] using (Φ (φ (k j))).isCodingTable (c j)
  · rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.mp hφk_top M
    exact ⟨J, fun j hj => by
      have h := hJ j hj
      dsimp [N]
      omega⟩
  · intro j
    dsimp [a]
    have h := triangulationScale_pos (n := φ (k j) + 3) (by omega)
    positivity
  · have ha_eq : a = fun j => b j ^ 2 / 2 := rfl
    rw [ha_eq]
    have hsq : Tendsto (fun j => b j ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) := hscale_zero.pow 2
    simpa using hsq.div_const 2
  · intro j
    exact triangulationScale_pos (by omega)
  · exact hscale_zero
  · have hE_le (j : ℕ) : b j * (E j : ℝ) ≤ α (φ (k j)) := by
      simpa [tripleError, b, E] using hc_good j
    have hα_sub : Tendsto (fun j => α (φ (k j))) atTop (𝓝 0) := hαlim.comp hφk_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hα_sub
      (fun j => ?_) hE_le
    exact mul_nonneg (le_of_lt (triangulationScale_pos (by omega))) (Nat.cast_nonneg _)
  · have hcontour_eq : (fun j => ((Φ (φ (k j))).triple (c j)).1) =
        fun j => a j • interpolate (N j) (fun i => (H j i : ℝ)) := by
      funext j
      exact DecoratedTree.scaledContour_eq_interpolate (c j).1
    rw [hcontour_eq] at h1
    exact h1
  · have hlabels_eq : (fun j => ((Φ (φ (k j))).triple (c j)).2.1) =
        fun j => b j • interpolate (N j) (fun i => (ℓ j i : ℝ)) := by
      funext j
      rfl
    rw [hlabels_eq] at h2
    exact h2
  · have hdist_eq : (fun j => ((Φ (φ (k j))).triple (c j)).2.2) =
        fun j => b j • interpolate₂ (N j) (fun i l => (d j i l : ℝ)) := by
      funext j
      rfl
    rw [hdist_eq] at hD
    exact hD

/-- In a limit, the contour and the labels form the labelled excursion. -/
theorem IsCodedLimit.map_code_eq {Φ : ∀ n, TriangulationCoding n}
    {π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))} (h : IsCodedLimit Φ π)
    {L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))} (hL : IsLabelledExcursionLaw L) :
    π.map (fun x => (x.1, x.2.1)) = L := by
  obtain ⟨φ, hφ, hlim⟩ := h
  have hc : Continuous (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have h₁ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hc
  simp only [TriangulationCoding.tripleLaw_map_code] at h₁
  exact tendsto_nhds_unique h₁ ((tendsto_decoratedCodeLaw hL).comp hφ.tendsto_atTop)

end BrownianMap

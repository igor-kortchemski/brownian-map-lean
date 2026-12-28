/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.TransferDefs
public import BrownianMap.Triangulations.GroupCount
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The error of the transfer tends to zero
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-! ### Private helpers for the transfer error -/

private lemma r56_sqrt3_pos : (0 : ℝ) < Real.sqrt 3 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma r56_sqrt3_gt_one : (1 : ℝ) < Real.sqrt 3 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

/-- If a bounded sequence converges to `c` in probability, its integrals converge to `c`. -/
private lemma r56_tendsto_integral_of_tendsto_prob
    {f : ∀ n : ℕ, DecoratedTree (n + 2) → ℝ} {c C : ℝ}
    (hC : 0 ≤ C)
    (hbound : ∀ n (T : DecoratedTree (n + 2)), |f n T - c| ≤ C)
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ =>
        (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
          {T | ε < |f n T - c|}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      ∫ T, f n T ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))))
      atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  let C' : ℝ := C + 1
  have hC' : 0 < C' := by linarith
  have hμ :
      Tendsto (fun n : ℕ =>
        (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))).real
          {T | δ < |f n T - c|}) atTop (𝓝 0) := by
    have hfin : ∀ n, (uniformLaw (DecoratedTree (n + 2)) :
        Measure (DecoratedTree (n + 2))) {T | δ < |f n T - c|} ≠ ∞ :=
      fun n => measure_ne_top _ _
    have h := (ENNReal.tendsto_toReal_iff hfin ENNReal.zero_ne_top).mpr (hprob δ hδ)
    simpa [measureReal_def] using h
  have hev : ∀ᶠ n : ℕ in atTop,
      (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))).real
        {T | δ < |f n T - c|} < ε / (2 * C') :=
    hμ.eventually (Iio_mem_nhds (by positivity))
  have hbound_int : ∀ n : ℕ,
      ∫ T, |f n T - c| ∂(uniformLaw (DecoratedTree (n + 2)) :
          Measure (DecoratedTree (n + 2))) ≤
        δ + C' * (uniformLaw (DecoratedTree (n + 2)) :
          Measure (DecoratedTree (n + 2))).real {T | δ < |f n T - c|} := by
    intro n
    let μn : Measure (DecoratedTree (n + 2)) := uniformLaw (DecoratedTree (n + 2))
    let s : Set (DecoratedTree (n + 2)) := {T | δ < |f n T - c|}
    have hs : MeasurableSet s := MeasurableSet.of_discrete
    have hmono : ∫ T, |f n T - c| ∂μn ≤
        ∫ T, (δ + C' * s.indicator (fun _ : DecoratedTree (n + 2) => (1 : ℝ)) T) ∂μn := by
      apply integral_mono (Integrable.of_finite) (Integrable.of_finite)
      intro T
      dsimp only
      by_cases hT : T ∈ s
      · rw [Set.indicator_of_mem hT, mul_one]
        have hT' : δ < |f n T - c| := hT
        have h1 : |f n T - c| ≤ C := hbound n T
        have h2 : C ≤ C' := by dsimp [C']; linarith
        linarith
      · rw [Set.indicator_of_notMem hT, mul_zero, add_zero]
        exact le_of_not_gt hT
    have hcalc : ∫ T, (δ + C' * s.indicator
          (fun _ : DecoratedTree (n + 2) => (1 : ℝ)) T) ∂μn =
        δ + C' * μn.real s := by
      rw [integral_add (Integrable.of_finite) (Integrable.of_finite)]
      rw [integral_const_mul, integral_indicator_const (1 : ℝ) hs]
      simp only [smul_eq_mul, mul_one]
      rw [integral_const]
      have huniv : μn.real Set.univ = 1 := by
        dsimp [μn]
        rw [measureReal_def, measure_univ, ENNReal.toReal_one]
      rw [smul_eq_mul, huniv, one_mul]
    exact le_trans hmono (le_of_eq hcalc)
  filter_upwards [hev] with n hn
  have hint : ∫ T, |f n T - c| ∂(uniformLaw (DecoratedTree (n + 2)) :
      Measure (DecoratedTree (n + 2))) < ε := by
    have h1 := hbound_int n
    have h2 : C' * (uniformLaw (DecoratedTree (n + 2)) :
        Measure (DecoratedTree (n + 2))).real {T | δ < |f n T - c|} < C' * (ε / (2 * C')) :=
      mul_lt_mul_of_pos_left hn hC'
    have h3 : C' * (ε / (2 * C')) = ε / 2 := by
      field_simp [hC'.ne']
    rw [h3] at h2
    have hδ' : δ = ε / 2 := rfl
    linarith
  have hsub : (∫ T, f n T ∂(uniformLaw (DecoratedTree (n + 2)) :
        Measure (DecoratedTree (n + 2)))) - c =
      ∫ T, (f n T - c) ∂(uniformLaw (DecoratedTree (n + 2)) :
        Measure (DecoratedTree (n + 2))) := by
    rw [integral_sub (Integrable.of_finite) (Integrable.of_finite), integral_const]
    have huniv : (uniformLaw (DecoratedTree (n + 2)) :
        Measure (DecoratedTree (n + 2))).real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    rw [smul_eq_mul, huniv, one_mul]
  rw [Real.dist_eq, hsub]
  exact lt_of_le_of_lt (abs_integral_le_integral_abs) hint

/-- The rescaled inverse number of non-flat edges. -/
private noncomputable def r56W (n : ℕ) (T : DecoratedTree (n + 2)) : ℝ :=
  ((n + 2 : ℕ) : ℝ) / ((n + 1 + T.groupCount : ℕ) : ℝ)

private lemma r56W_nonneg (n : ℕ) (T : DecoratedTree (n + 2)) : 0 ≤ r56W n T := by
  unfold r56W
  exact div_nonneg (by positivity) (by positivity)

private lemma r56W_le_two (n : ℕ) (T : DecoratedTree (n + 2)) : r56W n T ≤ 2 := by
  unfold r56W
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 1 + T.groupCount : ℕ) : ℝ))]
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hg0 : (0 : ℝ) ≤ (T.groupCount : ℝ) := by positivity
  push_cast
  linarith

private lemma r56_abs_inv_sub_inv_le {d s : ℝ} (hd : (1 : ℝ) / 2 ≤ d) (hs : 1 ≤ s) :
    |d⁻¹ - s⁻¹| ≤ 2 * |d - s| := by
  have hdpos : 0 < d := by linarith
  have hspos : 0 < s := by linarith
  have hden : 0 < d * s := mul_pos hdpos hspos
  have hcalc : d⁻¹ - s⁻¹ = (s - d) / (d * s) := by
    field_simp [hdpos.ne', hspos.ne']
  rw [hcalc, abs_div, abs_of_pos hden, abs_sub_comm s d, div_le_iff₀ hden]
  have hmul : 1 ≤ 2 * (d * s) := by nlinarith
  have hnonneg : 0 ≤ |d - s| := abs_nonneg _
  nlinarith

private lemma r56_eventually_one_div_nat_add_le {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ a := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / a)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNle : N ≤ n + 2 := by omega
  have hcast : (N : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hNle
  have hlt : (1 : ℝ) / a < ((n + 2 : ℕ) : ℝ) := lt_of_lt_of_le hN hcast
  have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have h2 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) * a := (div_lt_iff₀ ha).mp hlt
  rw [div_le_iff₀ hpos]
  simpa [mul_comm] using h2.le

private lemma r56_abs_W_sub_le {n : ℕ} {T : DecoratedTree (n + 2)} {ε : ℝ}
    (hn : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ ε / 4)
    (hq : |(T.groupCount : ℝ) / ((n + 2 : ℕ) : ℝ) - (Real.sqrt 3 - 1)| ≤ ε / 4) :
    |r56W n T - (Real.sqrt 3)⁻¹| ≤ ε := by
  let N : ℕ := n + 2
  let E : ℕ := n + 1 + T.groupCount
  let q : ℝ := (T.groupCount : ℝ) / (N : ℝ)
  let d : ℝ := (E : ℝ) / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hd_half : (1 : ℝ) / 2 ≤ d := by
    dsimp [d, E, N]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))]
    have hE : (n + 1 : ℕ) ≤ n + 1 + T.groupCount := Nat.le_add_right _ _
    have hEreal : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 + T.groupCount : ℕ) : ℝ) := by
      exact_mod_cast hE
    have hlin : (1 : ℝ) / 2 * ((n + 2 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      push_cast
      have hn0 : (0 : ℝ) ≤ n := by positivity
      linarith
    exact le_trans hlin hEreal
  have hd_pos : 0 < d := by linarith
  have hw_eq : r56W n T = d⁻¹ := by
    dsimp [r56W, d, E, N]
    rw [inv_div]
  have hd_sub : d - Real.sqrt 3 = (q - (Real.sqrt 3 - 1)) - 1 / (N : ℝ) := by
    dsimp [d, q, E, N]
    push_cast
    field_simp [show ((n : ℝ) + 2) ≠ 0 by positivity]
    ring
  have hd_abs : |d - Real.sqrt 3| ≤ ε / 2 := by
    rw [hd_sub]
    calc
      |(q - (Real.sqrt 3 - 1)) - 1 / (N : ℝ)|
          ≤ |q - (Real.sqrt 3 - 1)| + |1 / (N : ℝ)| := abs_sub _ _
      _ = |q - (Real.sqrt 3 - 1)| + 1 / (N : ℝ) := by
            rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
      _ ≤ ε / 4 + ε / 4 := add_le_add hq hn
      _ = ε / 2 := by ring
  have hw_bound : |r56W n T - (Real.sqrt 3)⁻¹| ≤ 2 * |d - Real.sqrt 3| := by
    rw [hw_eq]
    exact r56_abs_inv_sub_inv_le hd_half (le_of_lt r56_sqrt3_gt_one)
  linarith

private lemma r56W_tendsto_prob :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ =>
        (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
          {T | ε < |r56W n T - (Real.sqrt 3)⁻¹|}) atTop (𝓝 0) := by
  intro ε hε
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  have hG := tendsto_groupCount hδ
  have hN := r56_eventually_one_div_nat_add_le hδ
  have hsub : ∀ᶠ n : ℕ in atTop,
      (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
          {T | ε < |r56W n T - (Real.sqrt 3)⁻¹|} ≤
        (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
          {T | δ < |(T.groupCount : ℝ) / ((n + 2 : ℕ) : ℝ) - (Real.sqrt 3 - 1)|} := by
    filter_upwards [hN] with n hn
    apply measure_mono
    intro T hT
    by_contra hbad
    have hq : |(T.groupCount : ℝ) / ((n + 2 : ℕ) : ℝ) -
        (Real.sqrt 3 - 1)| ≤ δ := le_of_not_gt hbad
    have hge := r56_abs_W_sub_le (by simpa [δ] using hn) (by simpa [δ] using hq)
    exact not_lt_of_ge hge hT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
    (Eventually.of_forall fun _ => zero_le) hsub

/-- The error of the transfer tends to zero. -/
theorem tendsto_transferError : Tendsto transferError atTop (𝓝 0) := by
  let c : ℝ := (Real.sqrt 3)⁻¹
  have hc_pos : 0 < c := by dsimp [c]; exact inv_pos.mpr r56_sqrt3_pos
  have hc_le_one : c ≤ 1 := by
    dsimp [c]
    exact inv_le_one_of_one_le₀ (le_of_lt r56_sqrt3_gt_one)
  have hboundW : ∀ n (T : DecoratedTree (n + 2)), |r56W n T - c| ≤ 3 := by
    intro n T
    have h1 := r56W_nonneg n T
    have h2 := r56W_le_two n T
    have h3 : 0 ≤ c := hc_pos.le
    have h4 : c ≤ 1 := hc_le_one
    rw [abs_le]
    constructor <;> linarith
  have hW : Tendsto (fun n : ℕ =>
      ∫ T, r56W n T ∂(uniformLaw (DecoratedTree (n + 2)) :
        Measure (DecoratedTree (n + 2)))) atTop (𝓝 c) :=
    r56_tendsto_integral_of_tendsto_prob (f := r56W) (c := c) (C := 3)
      (by norm_num) hboundW r56W_tendsto_prob
  have hL1 : Tendsto (fun n : ℕ =>
      ∫ T, |r56W n T - c| ∂(uniformLaw (DecoratedTree (n + 2)) :
        Measure (DecoratedTree (n + 2)))) atTop (𝓝 0) := by
    refine r56_tendsto_integral_of_tendsto_prob
      (f := fun n T => |r56W n T - c|) (c := 0) (C := 3) (by norm_num) ?_ ?_
    · intro n T
      simpa using hboundW n T
    · intro ε hε
      simpa only [sub_zero, abs_abs] using r56W_tendsto_prob ε hε
  have hW_eq : ∀ n : ℕ,
      (∫ T, r56W n T ∂(uniformLaw (DecoratedTree (n + 2)) :
        Measure (DecoratedTree (n + 2)))) =
        ((n + 2 : ℕ) : ℝ) * meanRootWeight n := by
    intro n
    have hfun : (fun T : DecoratedTree (n + 2) => r56W n T) =
        fun T => ((n + 2 : ℕ) : ℝ) * T.rootWeight := by
      funext T
      unfold r56W DecoratedTree.rootWeight
      rw [div_eq_mul_inv]
    rw [hfun, integral_const_mul]
    rfl
  have htransfer : ∀ n : ℕ, transferError n =
      ∫ T, |r56W n T / (∫ U, r56W n U ∂(uniformLaw (DecoratedTree (n + 2)) :
          Measure (DecoratedTree (n + 2)))) - 1|
        ∂(uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2))) := by
    intro n
    unfold transferError
    congr 1
    funext T
    rw [hW_eq n]
    have hm : meanRootWeight n ≠ 0 := (meanRootWeight_pos n).ne'
    have hN : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    unfold r56W DecoratedTree.rootWeight
    field_simp [hm, hN]
  have hW_pos : ∀ᶠ n : ℕ in atTop,
      c / 2 ≤ ∫ T, r56W n T ∂(uniformLaw (DecoratedTree (n + 2)) :
        Measure (DecoratedTree (n + 2))) :=
    hW.eventually (eventually_ge_nhds (by linarith : c / 2 < c))
  have hbound_transfer : ∀ᶠ n : ℕ in atTop,
      transferError n ≤ (2 / c) *
        ((∫ T, |r56W n T - c| ∂(uniformLaw (DecoratedTree (n + 2)) :
            Measure (DecoratedTree (n + 2)))) +
          |(∫ T, r56W n T ∂(uniformLaw (DecoratedTree (n + 2)) :
            Measure (DecoratedTree (n + 2)))) - c|) := by
    filter_upwards [hW_pos] with n hWn
    rw [htransfer n]
    let W : ℝ := ∫ T, r56W n T ∂(uniformLaw (DecoratedTree (n + 2)) :
      Measure (DecoratedTree (n + 2)))
    let μn : Measure (DecoratedTree (n + 2)) := uniformLaw (DecoratedTree (n + 2))
    have hWpos : 0 < W := by dsimp [W]; linarith
    have hmono : ∫ T, |r56W n T / W - 1| ∂μn ≤
        ∫ T, (2 / c) * (|r56W n T - c| + |W - c|) ∂μn := by
      apply integral_mono (Integrable.of_finite) (Integrable.of_finite)
      intro T
      dsimp only
      have hwinv : (1 : ℝ) / W ≤ 2 / c := by
        rw [div_le_div_iff₀ hWpos hc_pos]
        have : c / 2 ≤ W := hWn
        linarith
      have hcalc : r56W n T / W - 1 = (r56W n T - W) / W := by
        field_simp [hWpos.ne']
      rw [hcalc, abs_div, abs_of_pos hWpos]
      have htri : |r56W n T - W| ≤ |r56W n T - c| + |W - c| := by
        calc
          |r56W n T - W| = |(r56W n T - c) - (W - c)| := by ring_nf
          _ ≤ |r56W n T - c| + |W - c| := abs_sub _ _
      have hdiv : |r56W n T - W| / W ≤
          (|r56W n T - c| + |W - c|) / W :=
        div_le_div_of_nonneg_right htri hWpos.le
      have hdiv2 : (|r56W n T - c| + |W - c|) / W ≤
          (2 / c) * (|r56W n T - c| + |W - c|) := by
        have hnonneg : 0 ≤ |r56W n T - c| + |W - c| := by positivity
        calc
          (|r56W n T - c| + |W - c|) / W =
              (|r56W n T - c| + |W - c|) * (1 / W) := by ring
          _ ≤ (|r56W n T - c| + |W - c|) * (2 / c) :=
              mul_le_mul_of_nonneg_left hwinv hnonneg
          _ = (2 / c) * (|r56W n T - c| + |W - c|) := by ring
      exact le_trans hdiv hdiv2
    have hint : ∫ T, (2 / c) * (|r56W n T - c| + |W - c|) ∂μn =
        (2 / c) * ((∫ T, |r56W n T - c| ∂μn) + |W - c|) := by
      rw [integral_const_mul]
      rw [integral_add (Integrable.of_finite) (Integrable.of_finite)]
      have hconst : ∫ T, |W - c| ∂μn = |W - c| := by
        rw [integral_const]
        have huniv : μn.real Set.univ = 1 := by
          dsimp [μn]
          rw [measureReal_def, measure_univ, ENNReal.toReal_one]
        rw [smul_eq_mul, huniv, one_mul]
      rw [hconst]
    rw [hint] at hmono
    exact hmono
  have hR : Tendsto (fun n : ℕ => (2 / c) *
      ((∫ T, |r56W n T - c| ∂(uniformLaw (DecoratedTree (n + 2)) :
          Measure (DecoratedTree (n + 2)))) +
        |(∫ T, r56W n T ∂(uniformLaw (DecoratedTree (n + 2)) :
          Measure (DecoratedTree (n + 2)))) - c|)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ =>
        (∫ T, |r56W n T - c| ∂(uniformLaw (DecoratedTree (n + 2)) :
          Measure (DecoratedTree (n + 2)))) +
        |(∫ T, r56W n T ∂(uniformLaw (DecoratedTree (n + 2)) :
          Measure (DecoratedTree (n + 2)))) - c|) atTop (𝓝 (0 + 0)) := by
      refine hL1.add ?_
      have hsub : Tendsto (fun n : ℕ =>
          (∫ T, r56W n T ∂(uniformLaw (DecoratedTree (n + 2)) :
            Measure (DecoratedTree (n + 2)))) - c) atTop (𝓝 (c - c)) :=
        hW.sub (tendsto_const_nhds (x := c))
      have h := hsub.abs
      simpa using h
    simpa using hsum.const_mul (2 / c)
  have hnonneg_transfer : ∀ n : ℕ, 0 ≤ transferError n := by
    intro n
    unfold transferError
    exact integral_nonneg fun T => abs_nonneg _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
    (Eventually.of_forall fun n => hnonneg_transfer n) hbound_transfer

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.GroupLaw
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.Order.Field
import all BGW.RandomMaps.LabelledMobileAuxBase

/-!
# The number of groups of a uniform decorated tree

The number of groups of a decorated tree is at most its number of edges, and its rescaled law
under the uniform decorated tree concentrates at `√3 - 1`.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-! ### Private helpers for the group count bound -/

/-- A group's binary tree has at least one leaf. -/
private lemma groupTree_steps_length_pos (t : GroupTree) : 1 ≤ t.steps.length := by
  induction t with
  | leaf down => simp [GroupTree.steps]
  | node l r ihl ihr => simp [GroupTree.steps]; omega

/-- Every group of a decoration has at least one child. -/
private lemma groupIncrements_length_pos (grp : Bool × GroupTree) :
    1 ≤ (groupIncrements grp).length := by
  simpa [groupIncrements] using groupTree_steps_length_pos grp.2

/-- A list of groups has at most as many groups as increments. -/
private lemma length_le_increments_length (gs : List (Bool × GroupTree)) :
    gs.length ≤ (increments gs).length := by
  induction gs with
  | nil => simp [increments]
  | cons grp rest ih =>
    have hgrp := groupIncrements_length_pos grp
    have hinc : increments (grp :: rest) = groupIncrements grp ++ increments rest := rfl
    rw [hinc, List.length_append, List.length_cons]
    omega

/-- A decorated tree with `m + 1` vertices has at most `m` groups: every group has at least one
leaf, and the total number of children is `m`. -/
theorem DecoratedTree.groupCount_le {m : ℕ} (T : DecoratedTree (m + 1)) : T.groupCount ≤ m := by
  have hle : ∀ u : T.tree.Vertex, (T.decoration u).1.length ≤ outdegree u := by
    intro u
    have h := length_le_increments_length (T.decoration u).1
    have h2 : (increments (T.decoration u).1).length = outdegree u := (T.decoration u).2
    omega
  calc
    T.groupCount = ∑ u : T.tree.Vertex, (T.decoration u).1.length := by
      rw [DecoratedTree.groupCount, finsum_eq_sum_of_fintype]
    _ ≤ ∑ u : T.tree.Vertex, outdegree u := Finset.sum_le_sum fun u _ => hle u
    _ = T.tree.degrees.sum := sum_outdegree T.tree
    _ = m := by
      have h := T.tree.sum_degrees_add_one
      have hs : T.tree.size = m + 1 := T.size_eq
      omega

/-! ### Private helpers for the law of the group count -/

private lemma sqrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt3_gt_one : (1 : ℝ) < √3 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

/-- The parameter `1 / √3` of the geometric law of the number of groups of a vertex. -/
private noncomputable def groupParam : unitInterval :=
  ⟨1 / √3, by positivity, by
    rw [div_le_one sqrt3_pos]
    exact sqrt3_gt_one.le⟩

private lemma groupParam_eq : (groupParam : ℝ) = 1 / √3 := rfl

private lemma groupParam_ne_zero : groupParam ≠ 0 := by
  intro h
  have h0 : (groupParam : ℝ) = 0 := congrArg Subtype.val h
  rw [groupParam_eq] at h0
  have : (0 : ℝ) < 1 / √3 := by positivity
  linarith

private lemma groupParam_pos : (0 : ℝ) < (groupParam : ℝ) := by
  rw [groupParam_eq]; positivity

private lemma groupParam_lt_one : (groupParam : ℝ) < 1 := by
  rw [groupParam_eq, div_lt_one sqrt3_pos]
  exact sqrt3_gt_one

private lemma one_sub_groupParam_pos : 0 < 1 - (groupParam : ℝ) := by
  linarith [groupParam_lt_one]

private lemma norm_one_sub_groupParam_lt_one : ‖1 - (groupParam : ℝ)‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos one_sub_groupParam_pos]
  linarith [groupParam_pos]

/-- The law of the number of groups of a vertex is a geometric measure. -/
private lemma groupMeasure_eq :
    groupLaw.toMeasure = ProbabilityTheory.geometricMeasure groupParam := by
  apply Measure.ext_of_singleton
  intro g
  rw [PMF.toMeasure_apply_singleton groupLaw g (measurableSet_singleton g),
    groupLaw_apply, ProbabilityTheory.geometricMeasure_singleton groupParam_ne_zero g]
  congr 1
  rw [groupParam_eq, div_eq_mul_inv]
  ring

private lemma groupLaw_integral_id :
    ∫ g : ℕ, (g : ℝ) ∂groupLaw.toMeasure = √3 - 1 := by
  rw [groupMeasure_eq,
    ProbabilityTheory.integral_geometricMeasure (p := groupParam)
      (f := fun g : ℕ => (g : ℝ)) groupParam_ne_zero]
  have hterm : ∀ g : ℕ,
      ((1 - (groupParam : ℝ)) ^ g * (groupParam : ℝ)) • (g : ℝ) =
        (groupParam : ℝ) * ((g : ℝ) * (1 - (groupParam : ℝ)) ^ g) := by
    intro g
    rw [smul_eq_mul]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one norm_one_sub_groupParam_lt_one]
  rw [groupParam_eq]
  have hs : √3 ≠ 0 := sqrt3_pos.ne'
  field_simp [hs]
  ring

private lemma groupLaw_integral_sq :
    ∫ g : ℕ, (g : ℝ) ^ 2 ∂groupLaw.toMeasure = 7 - 3 * √3 := by
  rw [groupMeasure_eq,
    ProbabilityTheory.integral_geometricMeasure (p := groupParam)
      (f := fun g : ℕ => (g : ℝ) ^ 2) groupParam_ne_zero]
  have hterm : ∀ g : ℕ,
      ((1 - (groupParam : ℝ)) ^ g * (groupParam : ℝ)) • (g : ℝ) ^ 2 =
        (groupParam : ℝ) * ((g : ℝ) ^ 2 * (1 - (groupParam : ℝ)) ^ g) := by
    intro g
    rw [smul_eq_mul]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_sq_mul_geometric_of_norm_lt_one norm_one_sub_groupParam_lt_one]
  rw [groupParam_eq]
  have hs : √3 ≠ 0 := sqrt3_pos.ne'
  field_simp [hs]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma groupLaw_integrable_sq :
    Integrable (fun g : ℕ => (g : ℝ) ^ 2) groupLaw.toMeasure := by
  rw [groupMeasure_eq,
    ProbabilityTheory.integrable_geometricMeasure_iff groupParam_ne_zero]
  have h := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2
    norm_one_sub_groupParam_lt_one).mul_left (groupParam : ℝ)
  convert h using 1
  ext g
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g : ℝ))]
  ring

private lemma groupLaw_memLp :
    MemLp (fun g : ℕ => (g : ℝ)) 2 groupLaw.toMeasure := by
  rw [memLp_two_iff_integrable_sq (Measurable.of_discrete).aestronglyMeasurable]
  exact groupLaw_integrable_sq

private lemma groupLaw_variance :
    Var[(fun g : ℕ => (g : ℝ)); groupLaw.toMeasure] = 3 - √3 := by
  rw [ProbabilityTheory.variance_eq_sub groupLaw_memLp]
  simp only [Pi.pow_apply]
  rw [groupLaw_integral_sq, groupLaw_integral_id]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma product_mean (N : ℕ) :
    ∫ x : Fin N → ℕ, (∑ i, (x i : ℝ))
        ∂(Measure.pi fun _ : Fin N => groupLaw.toMeasure) = (N : ℝ) * (√3 - 1) := by
  have hint : ∀ i : Fin N, Integrable (fun x : Fin N → ℕ => (x i : ℝ))
      (Measure.pi fun _ : Fin N => groupLaw.toMeasure) :=
    fun i => MeasureTheory.integrable_comp_eval
      (μ := fun _ : Fin N => groupLaw.toMeasure)
      (f := fun n : ℕ => (n : ℝ))
      (groupLaw_memLp.integrable one_le_two)
  rw [integral_finsetSum Finset.univ (fun i _ => hint i)]
  simp_rw [MeasureTheory.integral_comp_eval
    (μ := fun _ : Fin N => groupLaw.toMeasure)
    (f := fun n : ℕ => (n : ℝ)) (Measurable.of_discrete).aestronglyMeasurable]
  simp [groupLaw_integral_id, Finset.card_univ, nsmul_eq_mul]
  ring

private lemma product_variance (N : ℕ) :
    Var[(fun x : Fin N → ℕ => (∑ i, (x i : ℝ)));
        Measure.pi fun _ : Fin N => groupLaw.toMeasure] = (N : ℝ) * (3 - √3) := by
  have h := ProbabilityTheory.variance_sum_pi (ι := Fin N) (Ω := fun _ => ℕ)
    (μ := fun _ : Fin N => groupLaw.toMeasure)
    (X := fun (_ : Fin N) (n : ℕ) => (n : ℝ)) (fun _ => groupLaw_memLp)
  have hfun : (∑ i : Fin N, fun ω : Fin N → ℕ => (ω i : ℝ)) =
      fun ω : Fin N → ℕ => ∑ i, (ω i : ℝ) := by
    funext ω
    simp only [Finset.sum_apply]
  rw [hfun] at h
  rw [h]
  simp [groupLaw_variance, Finset.card_univ, nsmul_eq_mul]
  ring

private lemma product_memLp (N : ℕ) :
    MemLp (fun x : Fin N → ℕ => (∑ i, (x i : ℝ)))
      2 (Measure.pi fun _ : Fin N => groupLaw.toMeasure) := by
  have hcoord : ∀ i : Fin N, MemLp (fun x : Fin N → ℕ => (x i : ℝ)) 2
      (Measure.pi fun _ : Fin N => groupLaw.toMeasure) :=
    fun i => groupLaw_memLp.comp_measurePreserving (measurePreserving_eval _ i)
  simpa using memLp_finsetSum (p := 2)
    (μ := Measure.pi fun _ : Fin N => groupLaw.toMeasure) Finset.univ
    (f := fun i (x : Fin N → ℕ) => (x i : ℝ))
    (fun i _ => hcoord i)

private lemma product_prob_le {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin N => groupLaw.toMeasure)
      {x : Fin N → ℕ | ε < |(∑ i, (x i : ℝ)) / (N : ℝ) - (√3 - 1)|} ≤
    ENNReal.ofReal ((3 - √3) / ((N : ℝ) * ε ^ 2)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (product_memLp N)
    (c := ε * (N : ℝ)) (by positivity)
  have hmean := product_mean N
  have hvar := product_variance N
  have hsub : {x : Fin N → ℕ | ε < |(∑ i, (x i : ℝ)) / (N : ℝ) - (√3 - 1)|} ⊆
      {x : Fin N → ℕ | ε * (N : ℝ) ≤
        |(∑ i, (x i : ℝ)) - ∫ y, (∑ i, (y i : ℝ))
          ∂(Measure.pi fun _ : Fin N => groupLaw.toMeasure)|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hmean]
    have hfac : (∑ i, (x i : ℝ)) - (N : ℝ) * (√3 - 1) =
        (N : ℝ) * ((∑ i, (x i : ℝ)) / (N : ℝ) - (√3 - 1)) := by
      field_simp [hNpos.ne']
    have hmul : |(∑ i, (x i : ℝ)) - (N : ℝ) * (√3 - 1)| =
        (N : ℝ) * |(∑ i, (x i : ℝ)) / (N : ℝ) - (√3 - 1)| := by
      rw [hfac, abs_mul, abs_of_pos hNpos]
    rw [hmul]
    nlinarith [hx, hε, hNpos]
  calc
    (Measure.pi fun _ : Fin N => groupLaw.toMeasure)
        {x : Fin N → ℕ | ε < |(∑ i, (x i : ℝ)) / (N : ℝ) - (√3 - 1)|}
      ≤ (Measure.pi fun _ : Fin N => groupLaw.toMeasure)
        {x : Fin N → ℕ | ε * (N : ℝ) ≤
          |(∑ i, (x i : ℝ)) - ∫ y, (∑ i, (y i : ℝ))
            ∂(Measure.pi fun _ : Fin N => groupLaw.toMeasure)|} := measure_mono hsub
    _ ≤ ENNReal.ofReal (Var[(fun x : Fin N → ℕ => (∑ i, (x i : ℝ)));
            Measure.pi fun _ : Fin N => groupLaw.toMeasure] / (ε * (N : ℝ)) ^ 2) := hcheb
    _ = ENNReal.ofReal ((3 - √3) / ((N : ℝ) * ε ^ 2)) := by
      rw [hvar]
      congr 1
      field_simp [hNpos.ne', hε.ne']

/-- The number of groups divided by the number of vertices tends to `√3 - 1`. -/
theorem tendsto_groupCount {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
      {T | ε < |(T.groupCount : ℝ) / ((n + 2 : ℕ) : ℝ) - (√3 - 1)|}) atTop (𝓝 0) := by
  obtain ⟨c, hc, hwalk⟩ := isRegularOffspring_triangulationOffspring.exists_le_walkProb
  let K : ℝ := (3 - √3) / (c * ε ^ 2)
  have hbound : ∀ m : ℕ,
      (uniformLaw (DecoratedTree (m + 1)) : Measure (DecoratedTree (m + 1)))
        {T | ε < |(T.groupCount : ℝ) / ((m + 1 : ℕ) : ℝ) - (√3 - 1)|} ≤
      ENNReal.ofReal (K / Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
    intro m
    let N : ℕ := m + 1
    let A : Set ℕ := {g : ℕ | ε < |(g : ℝ) / (N : ℝ) - (√3 - 1)|}
    have hNpos : 0 < N := Nat.succ_pos m
    have hle := uniformLaw_groupCount_mul_le m A
    have hwalkN : c / Real.sqrt (N : ℝ) ≤ walkProb triangulationOffspring N (-1) :=
      hwalk N (Nat.succ_le_of_lt hNpos)
    have htermpos : (0 : ℝ) < c / Real.sqrt (N : ℝ) := by positivity
    have hwle : ENNReal.ofReal (c / Real.sqrt (N : ℝ)) ≤
        ENNReal.ofReal (walkProb triangulationOffspring N (-1)) :=
      ENNReal.ofReal_le_ofReal hwalkN
    have hw0 : ENNReal.ofReal (c / Real.sqrt (N : ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr htermpos).ne'
    have hwtop : ENNReal.ofReal (c / Real.sqrt (N : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hPw : (uniformLaw (DecoratedTree (m + 1)) : Measure (DecoratedTree (m + 1)))
          {T | ε < |(T.groupCount : ℝ) / ((m + 1 : ℕ) : ℝ) - (√3 - 1)|} *
          ENNReal.ofReal (c / Real.sqrt (N : ℝ)) ≤
        (Measure.pi fun _ : Fin N => groupLaw.toMeasure)
          {x : Fin N → ℕ | ∑ i, x i ∈ A} :=
      le_trans (mul_le_mul_right hwle _) (by simpa [N, A] using hle)
    have hQle : (Measure.pi fun _ : Fin N => groupLaw.toMeasure)
          {x : Fin N → ℕ | ∑ i, x i ∈ A} ≤
        ENNReal.ofReal ((3 - √3) / ((N : ℝ) * ε ^ 2)) := by
      have hQeq : (Measure.pi fun _ : Fin N => groupLaw.toMeasure)
            {x : Fin N → ℕ | ∑ i, x i ∈ A} =
          (Measure.pi fun _ : Fin N => groupLaw.toMeasure)
            {x : Fin N → ℕ | ε < |(∑ i, (x i : ℝ)) / (N : ℝ) - (√3 - 1)|} := by
        congr 1
        ext x
        simp [A]
      rw [hQeq]
      exact product_prob_le hNpos hε
    have hP_bound : (uniformLaw (DecoratedTree (m + 1)) : Measure (DecoratedTree (m + 1)))
          {T | ε < |(T.groupCount : ℝ) / ((m + 1 : ℕ) : ℝ) - (√3 - 1)|} ≤
        ENNReal.ofReal (K / Real.sqrt (N : ℝ)) := by
      have hQB := le_trans hPw hQle
      have hw_inv : ENNReal.ofReal (c / Real.sqrt (N : ℝ)) *
          (ENNReal.ofReal (c / Real.sqrt (N : ℝ)))⁻¹ = 1 :=
        ENNReal.mul_inv_cancel hw0 hwtop
      calc
        (uniformLaw (DecoratedTree (m + 1)) : Measure (DecoratedTree (m + 1)))
            {T | ε < |(T.groupCount : ℝ) / ((m + 1 : ℕ) : ℝ) - (√3 - 1)|}
          = _ * 1 := (mul_one _).symm
        _ = _ * (ENNReal.ofReal (c / Real.sqrt (N : ℝ)) *
              (ENNReal.ofReal (c / Real.sqrt (N : ℝ)))⁻¹) := by rw [hw_inv]
        _ = (_ * ENNReal.ofReal (c / Real.sqrt (N : ℝ))) *
              (ENNReal.ofReal (c / Real.sqrt (N : ℝ)))⁻¹ := by rw [mul_assoc]
        _ ≤ ENNReal.ofReal ((3 - √3) / ((N : ℝ) * ε ^ 2)) *
              (ENNReal.ofReal (c / Real.sqrt (N : ℝ)))⁻¹ :=
            mul_le_mul_left hQB _
        _ = ENNReal.ofReal (K / Real.sqrt (N : ℝ)) := by
            rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos htermpos]
            congr 1
            simp only [K]
            have hsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
            field_simp [hc.ne', hε.ne', hNpos.ne', hsqrt.ne']
            rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ))]
    simpa [N] using hP_bound
  have hb : Tendsto (fun n : ℕ => K / Real.sqrt ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop := by
      simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (2 : ℝ)))
    have h2 : Tendsto (fun n : ℕ => (((n : ℝ) + 2) ^ (1 / 2 : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h1
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((n + 2 : ℕ) : ℝ)) atTop atTop := by
      simpa [Real.sqrt_eq_rpow] using h2
    exact hsqrt.const_div_atTop K
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  by_cases hδtop : δ = ⊤
  · exact ⟨0, fun n _ => by rw [hδtop]; exact le_top⟩
  · have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
    have hev : ∀ᶠ n : ℕ in atTop, K / Real.sqrt ((n + 2 : ℕ) : ℝ) < δ.toReal :=
      (tendsto_order.1 hb).2 δ.toReal hδr
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
    refine ⟨N₀, fun n hn => ?_⟩
    calc
      (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
          {T | ε < |(T.groupCount : ℝ) / ((n + 2 : ℕ) : ℝ) - (√3 - 1)|}
        ≤ ENNReal.ofReal (K / Real.sqrt ((n + 2 : ℕ) : ℝ)) := by
          simpa [add_assoc] using hbound (n + 1)
      _ ≤ ENNReal.ofReal δ.toReal := ENNReal.ofReal_le_ofReal (hN₀ n hn).le
      _ = δ := ENNReal.ofReal_toReal hδtop

end BrownianMap

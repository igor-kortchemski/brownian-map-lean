/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodeDefs
public import BrownianMap.Triangulations.Increments
import BrownianMap.Triangulations.ContourDistance
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Integral.Pi
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BrownianMap.Quadrangulations.ConditionalLabels

/-!
# The characteristic function of the labels, given the tree

Given the tree, a linear combination of labels is a sum of independent centred variables, one for
each vertex. Its characteristic function is compared with that of a Gaussian variable whose
variance is read on the contour.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-! ### One factor -/

private lemma norm_cexp_sub_taylor_le {x A : ℝ} (hA : A ≤ 1) (hx : |x| ≤ A) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - (1 + Complex.I * (x : ℂ) - ((x ^ 2 : ℝ) : ℂ) / 2)‖ ≤
      2 / 9 * A ^ 3 := by
  have hn : ‖Complex.I * (x : ℂ)‖ = |x| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hb := Complex.exp_bound (x := Complex.I * (x : ℂ)) (by rw [hn]; exact hx.trans hA)
    (n := 3) (by norm_num)
  have hs : ∑ m ∈ Finset.range 3, (Complex.I * (x : ℂ)) ^ m / (m.factorial : ℂ) =
      1 + Complex.I * (x : ℂ) - ((x ^ 2 : ℝ) : ℂ) / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero]
    simp only [Nat.factorial]
    push_cast
    linear_combination ((x : ℂ) ^ 2 / 2) * Complex.I_sq
  rw [hs, hn] at hb
  have h3 : |x| ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hx 3
  refine hb.trans ?_
  have hc : (((3 : ℕ).succ : ℝ) * (((3 : ℕ).factorial : ℝ) * ((3 : ℕ) : ℝ))⁻¹) = 2 / 9 := by
    norm_num [Nat.factorial]
  rw [hc]
  linarith

/-- One factor: the characteristic function of a small centred variable. -/
private lemma norm_integral_cexp_sub_le {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) {A : ℝ}
    (hA0 : 0 ≤ A) (hA : A ≤ 1) (hX : ∀ ω, |X ω| ≤ A) (h0 : ∫ ω, X ω ∂μ = 0) :
    ‖∫ ω, Complex.exp (Complex.I * (X ω : ℂ)) ∂μ -
      ((Real.exp (-(∫ ω, X ω ^ 2 ∂μ) / 2) : ℝ) : ℂ)‖ ≤ A ^ 3 := by
  have hint : ∀ f : Ω → ℂ, Integrable f μ := fun f => Integrable.of_finite
  have hV0 : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hV1 : ∫ ω, X ω ^ 2 ∂μ ≤ A ^ 2 := by
    calc ∫ ω, X ω ^ 2 ∂μ ≤ ∫ _ω, A ^ 2 ∂μ :=
          integral_mono Integrable.of_finite Integrable.of_finite fun ω => by
            have h := pow_le_pow_left₀ (abs_nonneg (X ω)) (hX ω) 2
            rwa [sq_abs] at h
      _ = A ^ 2 := by simp
  have h1 : ∫ ω, ((1 : ℂ) + Complex.I * (X ω : ℂ) - ((X ω ^ 2 : ℝ) : ℂ) / 2) ∂μ =
      ((1 - (∫ ω, X ω ^ 2 ∂μ) / 2 : ℝ) : ℂ) := by
    rw [integral_sub (hint _) (hint _), integral_add (hint _) (hint _), integral_const_mul,
      integral_div, integral_complex_ofReal, integral_complex_ofReal, h0]
    simp
  set V := ∫ ω, X ω ^ 2 ∂μ with hV
  have h2 : ‖∫ ω, Complex.exp (Complex.I * (X ω : ℂ)) ∂μ - ((1 - V / 2 : ℝ) : ℂ)‖ ≤
      2 / 9 * A ^ 3 := by
    rw [← h1, ← integral_sub (hint _) (hint _)]
    refine (norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun ω => norm_cexp_sub_taylor_le hA (hX ω))).trans ?_
    simp
  have hA2 : A ^ 2 ≤ 1 := pow_le_one₀ hA0 hA
  have h3 : ‖((1 - V / 2 : ℝ) : ℂ) - ((Real.exp (-V / 2) : ℝ) : ℂ)‖ ≤ 1 / 4 * A ^ 3 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have h := Real.abs_exp_sub_one_sub_id_le (x := -V / 2)
      (by rw [abs_le]; constructor <;> linarith)
    have hr : Real.exp (-V / 2) - (1 - V / 2) = Real.exp (-V / 2) - 1 - -V / 2 := by ring
    rw [hr]
    refine h.trans ?_
    have h4 : V * V ≤ A ^ 2 * A ^ 2 := mul_le_mul hV1 hV1 hV0 (sq_nonneg A)
    have h5 : A ^ 3 * A ≤ A ^ 3 * 1 := mul_le_mul_of_nonneg_left hA (pow_nonneg hA0 3)
    nlinarith
  have h6 : (0 : ℝ) ≤ A ^ 3 := pow_nonneg hA0 3
  calc ‖∫ ω, Complex.exp (Complex.I * (X ω : ℂ)) ∂μ - ((Real.exp (-V / 2) : ℝ) : ℂ)‖
      ≤ ‖∫ ω, Complex.exp (Complex.I * (X ω : ℂ)) ∂μ - ((1 - V / 2 : ℝ) : ℂ)‖ +
          ‖((1 - V / 2 : ℝ) : ℂ) - ((Real.exp (-V / 2) : ℝ) : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 / 9 * A ^ 3 + 1 / 4 * A ^ 3 := add_le_add h2 h3
    _ ≤ A ^ 3 := by linarith

/-- Two Gaussian factors with close variances. -/
private lemma abs_exp_sub_exp_le {S Q B : ℝ} (hS : 0 ≤ S) (hB : B ≤ 1)
    (h : |S - Q / 2| ≤ B / 4) : |Real.exp (-S / 2) - Real.exp (-Q / 4)| ≤ B := by
  have hB0 : 0 ≤ B := by linarith [abs_nonneg (S - Q / 2)]
  have hd : |S / 2 - Q / 4| ≤ B / 8 := by
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have he : Real.exp (-Q / 4) = Real.exp (-S / 2) * Real.exp (S / 2 - Q / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : Real.exp (-S / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.abs_exp_sub_one_le (x := S / 2 - Q / 4) (by linarith)
  have h3 : Real.exp (-S / 2) - Real.exp (-Q / 4) =
      -(Real.exp (-S / 2) * (Real.exp (S / 2 - Q / 4) - 1)) := by rw [he]; ring
  rw [h3, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-S / 2) * |Real.exp (S / 2 - Q / 4) - 1|
      ≤ 1 * (2 * |S / 2 - Q / 4|) :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ ≤ B := by linarith

/-! ### Strict ancestors -/

/-- The address `v` is a strict ancestor of `u`. -/
private def StrictAnc (v u : List ℕ) : Prop := v <+: u ∧ v.length < u.length

open scoped Classical in
/-- The indicator function of the strict ancestors. -/
private noncomputable def anc (v u : List ℕ) : ℝ := if StrictAnc v u then 1 else 0

private lemma anc_of {v u : List ℕ} (h : StrictAnc v u) : anc v u = 1 := by
  unfold anc
  simp [h]

private lemma anc_of_not {v u : List ℕ} (h : ¬ StrictAnc v u) : anc v u = 0 := by
  unfold anc
  simp [h]

private lemma anc_nonneg (v u : List ℕ) : 0 ≤ anc v u := by
  by_cases h : StrictAnc v u
  · rw [anc_of h]; exact zero_le_one
  · rw [anc_of_not h]

private lemma anc_le_one (v u : List ℕ) : anc v u ≤ 1 := by
  by_cases h : StrictAnc v u
  · rw [anc_of h]
  · rw [anc_of_not h]; exact zero_le_one

private lemma append_getD_prefix {v u : List ℕ} (h : StrictAnc v u) :
    v ++ [u.getD v.length 0] <+: u := by
  obtain ⟨⟨s, rfl⟩, hl⟩ := h
  cases s with
  | nil => simp at hl
  | cons c s =>
    have hc : (v ++ c :: s).getD v.length 0 = c := by simp [List.getD_eq_getElem?_getD]
    rw [hc]
    exact ⟨s, by simp⟩

private lemma getD_of_prefix {l u : List ℕ} (h : l <+: u) {k : ℕ} (hk : k < l.length) :
    u.getD k 0 = l.getD k 0 := by
  obtain ⟨s, rfl⟩ := h
  exact List.getD_append _ _ _ _ hk

private lemma isVertex_take {t : PlaneTree} (u : t.Vertex) (k : ℕ) : t.IsVertex (u.1.take k) :=
  IsVertex.prefix (v := u.1.drop k) (by rw [List.take_append_drop]; exact u.2)

private lemma getD_lt_outdegree {t : PlaneTree} {v u : t.Vertex} (h : StrictAnc v.1 u.1) :
    u.1.getD v.1.length 0 < outdegree v := by
  refine (isVertex_append_singleton_iff (fringe_subtree v) _).1 ?_
  obtain ⟨r, hr⟩ := append_getD_prefix h
  exact IsVertex.prefix (v := r) (by rw [hr]; exact u.2)

/-- A sum over the strict ancestors of `u` is a sum over their heights. -/
private lemma sum_anc_mul {t : PlaneTree} (u : t.Vertex) (f : t.Vertex → ℝ) :
    ∑ v : t.Vertex, anc v.1 u.1 * f v =
      ∑ k ∈ Finset.range u.1.length, f ⟨u.1.take k, isVertex_take u k⟩ := by
  classical
  have h : ∑ v : t.Vertex, anc v.1 u.1 * f v =
      ∑ v ∈ Finset.univ.filter (fun v : t.Vertex => StrictAnc v.1 u.1), f v := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : StrictAnc v.1 u.1
    · simp [anc_of hv, hv]
    · simp [anc_of_not hv, hv]
  rw [h]
  symm
  refine Finset.sum_bij (fun k _ => (⟨u.1.take k, isVertex_take u k⟩ : t.Vertex)) ?_ ?_ ?_ ?_
  · intro k hk
    have hk := Finset.mem_range.1 hk
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, List.take_prefix k u.1, ?_⟩
    change (u.1.take k).length < u.1.length
    rw [List.length_take]
    omega
  · intro k hk l hl hkl
    have hk := Finset.mem_range.1 hk
    have hl := Finset.mem_range.1 hl
    have h1 : (u.1.take k).length = (u.1.take l).length :=
      congrArg (fun w : t.Vertex => w.1.length) hkl
    rw [List.length_take, List.length_take] at h1
    omega
  · intro v hv
    have hv := (Finset.mem_filter.1 hv).2
    exact ⟨v.1.length, Finset.mem_range.2 hv.2,
      Subtype.ext (List.prefix_iff_eq_take.1 hv.1).symm⟩
  · intro k _
    rfl

private lemma sum_anc {t : PlaneTree} (u : t.Vertex) :
    ∑ v : t.Vertex, anc v.1 u.1 = (u.1.length : ℝ) := by
  have h := sum_anc_mul u fun _ => 1
  simpa using h

/-- The label is a sum over all vertices, where only the strict ancestors contribute. -/
private lemma label_eq_sum_anc (t : PlaneTree) (δ : ∀ u : t.Vertex, Decoration (outdegree u))
    (u : t.Vertex) :
    (decorationLabel t δ u : ℝ) =
      ∑ v : t.Vertex, anc v.1 u.1 * ((δ v).increment (u.1.getD v.1.length 0) : ℝ) := by
  rw [sum_anc_mul u fun v => ((δ v).increment (u.1.getD v.1.length 0) : ℝ)]
  unfold decorationLabel
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_range.1 hk
  have hl : (u.1.take k).length = k := by rw [List.length_take]; omega
  have h : addressIncrement t δ (u.1.take k) (u.1.getD k 0) =
      (δ ⟨u.1.take k, isVertex_take u k⟩).increment (u.1.getD k 0) :=
    dite_eq_left (isVertex_take u k)
  change ((addressIncrement t δ (u.1.take k) (u.1.getD k 0) : ℤ) : ℝ) =
    (((δ ⟨u.1.take k, isVertex_take u k⟩).increment
      (u.1.getD (u.1.take k).length 0) : ℤ) : ℝ)
  rw [h, hl]

/-! ### Covariances -/

/-- The contribution of the family of `v` to the covariance of the labels of `u` and `u'`. -/
private noncomputable def famCov {t : PlaneTree} (u u' v : t.Vertex) : ℝ :=
  ∫ d, (anc v.1 u.1 * ((d.increment (u.1.getD v.1.length 0) : ℤ) : ℝ)) *
      (anc v.1 u'.1 * ((d.increment (u'.1.getD v.1.length 0) : ℤ) : ℝ))
    ∂(uniformLaw (Decoration (outdegree v)) : Measure (Decoration (outdegree v)))

private lemma abs_famCov_sub_le {t : PlaneTree} (u u' v : t.Vertex) :
    |famCov u u' v - 1 / 2 * anc v.1 (lca u.1 u'.1)| ≤
      if v.1 = lca u.1 u'.1 then (1 / 4 : ℝ) else 0 := by
  have hpl := lca_prefix_left u.1 u'.1
  have hpr := lca_prefix_right u.1 u'.1
  by_cases h : StrictAnc v.1 u.1 ∧ StrictAnc v.1 u'.1
  · obtain ⟨h1, h2⟩ := h
    have hw : v.1 <+: lca u.1 u'.1 := (prefix_lca_iff _ _ _).2 ⟨h1.1, h2.1⟩
    have hc1 := getD_lt_outdegree h1
    have hc2 := getD_lt_outdegree h2
    unfold famCov
    simp only [anc_of h1, anc_of h2, one_mul]
    rcases hw.length_le.lt_or_eq with hlt | heq
    · have hne : v.1 ≠ lca u.1 u'.1 := fun he => by rw [← he] at hlt; exact lt_irrefl _ hlt
      have hcc : u'.1.getD v.1.length 0 = u.1.getD v.1.length 0 := by
        rw [getD_of_prefix hpl hlt, getD_of_prefix hpr hlt]
      have hsq := integral_increment_sq hc1
      simp only [sq] at hsq
      rw [hcc, hsq, anc_of ⟨hw, hlt⟩, ite_eq_right hne]
      norm_num
    · have he : v.1 = lca u.1 u'.1 := hw.eq_of_length heq
      have hna : ¬ StrictAnc v.1 (lca u.1 u'.1) := fun hs => absurd hs.2 (by omega)
      have hne : u.1.getD v.1.length 0 ≠ u'.1.getD v.1.length 0 := by
        intro hcc
        have h3 := append_getD_prefix h1
        have h4 := append_getD_prefix h2
        rw [← hcc] at h4
        have h5 := ((prefix_lca_iff _ _ _).2 ⟨h3, h4⟩).length_le
        rw [List.length_append, List.length_singleton] at h5
        omega
      have hm := integral_increment_mul_mem hc1 hc2 hne
      rw [anc_of_not hna, ite_eq_left he, mul_zero, sub_zero, abs_of_nonneg hm.1]
      exact hm.2
  · have h0 : famCov u u' v = 0 := by
      unfold famCov
      rcases not_and_or.1 h with h | h
      · simp [anc_of_not h]
      · simp [anc_of_not h]
    have hna : ¬ StrictAnc v.1 (lca u.1 u'.1) := fun hs =>
      h ⟨⟨hs.1.trans hpl, hs.2.trans_le hpl.length_le⟩,
        ⟨hs.1.trans hpr, hs.2.trans_le hpr.length_le⟩⟩
    rw [h0, anc_of_not hna, mul_zero, sub_zero, abs_zero]
    split_ifs <;> norm_num

private lemma abs_sum_famCov_sub_le {t : PlaneTree} (u u' : t.Vertex) :
    |∑ v, famCov u u' v - 1 / 2 * ((lca u.1 u'.1).length : ℝ)| ≤ 1 / 4 := by
  classical
  let w : t.Vertex := ⟨lca u.1 u'.1, isVertex_lca u.2 u'.2⟩
  have hw : ∑ v : t.Vertex, anc v.1 (lca u.1 u'.1) = ((lca u.1 u'.1).length : ℝ) := sum_anc w
  rw [← hw, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ v, (famCov u u' v - 1 / 2 * anc v.1 (lca u.1 u'.1))|
      ≤ ∑ v, |famCov u u' v - 1 / 2 * anc v.1 (lca u.1 u'.1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v : t.Vertex, (if v.1 = lca u.1 u'.1 then (1 / 4 : ℝ) else 0) :=
        Finset.sum_le_sum fun v _ => abs_famCov_sub_le u u' v
    _ = 1 / 4 := by
        rw [Finset.sum_eq_single w]
        · exact ite_eq_left rfl
        · intro v _ hv
          exact ite_eq_right fun he => hv (Subtype.ext he)
        · intro h
          exact absurd (Finset.mem_univ w) h

/-! ### The contribution of one family -/

section Family

variable {t : PlaneTree} {p : ℕ} (u : Fin p → t.Vertex) (θ : Fin p → ℝ)

/-- The contribution of the family of `v` to the linear combination of the labels. -/
private noncomputable def famSum (v : t.Vertex) (d : Decoration (outdegree v)) : ℝ :=
  ∑ a, θ a * (anc v.1 (u a).1 * ((d.increment ((u a).1.getD v.1.length 0) : ℤ) : ℝ))

private lemma sum_label_eq (δ : ∀ u : t.Vertex, Decoration (outdegree u)) :
    ∑ a, θ a * (decorationLabel t δ (u a) : ℝ) = ∑ v, famSum u θ v (δ v) := by
  unfold famSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [label_eq_sum_anc, Finset.mul_sum]

private lemma abs_famSum_le (v : t.Vertex) (d : Decoration (outdegree v)) :
    |famSum u θ v d| ≤ ∑ a, |θ a| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have h1 : |((d.increment ((u a).1.getD v.1.length 0) : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast d.abs_increment_le ((u a).1.getD v.1.length 0)
  rw [abs_mul, abs_mul, abs_of_nonneg (anc_nonneg _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((mul_le_mul (anc_le_one _ _) h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))

private lemma integral_famSum (v : t.Vertex) :
    ∫ d, famSum u θ v d
      ∂(uniformLaw (Decoration (outdegree v)) : Measure (Decoration (outdegree v))) = 0 := by
  unfold famSum
  rw [integral_finsetSum _ fun a _ => Integrable.of_finite]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [integral_const_mul, integral_const_mul, integral_increment, mul_zero, mul_zero]

private lemma integral_famSum_sq (v : t.Vertex) :
    ∫ d, famSum u θ v d ^ 2
        ∂(uniformLaw (Decoration (outdegree v)) : Measure (Decoration (outdegree v))) =
      ∑ a, ∑ b, θ a * θ b * famCov (u a) (u b) v := by
  have h : ∀ d : Decoration (outdegree v), famSum u θ v d ^ 2 =
      ∑ a, ∑ b, θ a * θ b *
        ((anc v.1 (u a).1 * ((d.increment ((u a).1.getD v.1.length 0) : ℤ) : ℝ)) *
          (anc v.1 (u b).1 * ((d.increment ((u b).1.getD v.1.length 0) : ℤ) : ℝ))) := by
    intro d
    unfold famSum
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [h]
  rw [integral_finsetSum _ fun a _ => Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => Integrable.of_finite]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul]
  rfl

/-- The variance of the linear combination of the labels, up to the corrections at the forks. -/
private lemma abs_sum_variance_sub_le :
    |∑ v, ∫ d, famSum u θ v d ^ 2
        ∂(uniformLaw (Decoration (outdegree v)) : Measure (Decoration (outdegree v))) -
      (∑ a, ∑ b, θ a * θ b * ((lca (u a).1 (u b).1).length : ℝ)) / 2| ≤
      (∑ a, |θ a|) ^ 2 / 4 := by
  have h : ∑ v, ∫ d, famSum u θ v d ^ 2
        ∂(uniformLaw (Decoration (outdegree v)) : Measure (Decoration (outdegree v))) -
      (∑ a, ∑ b, θ a * θ b * ((lca (u a).1 (u b).1).length : ℝ)) / 2 =
      ∑ a, ∑ b, θ a * θ b *
        (∑ v, famCov (u a) (u b) v - 1 / 2 * ((lca (u a).1 (u b).1).length : ℝ)) := by
    simp_rw [integral_famSum_sq]
    rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [h, sq, Finset.sum_mul_sum, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul_of_nonneg_left (abs_sum_famCov_sub_le (u a) (u b))
    (mul_nonneg (abs_nonneg (θ a)) (abs_nonneg (θ b)))
  linarith

private lemma norm_factor_sub_le (hθ : ∑ a, |θ a| ≤ 1) (v : t.Vertex) :
    ‖∫ d, Complex.exp (Complex.I * (famSum u θ v d : ℂ))
          ∂(uniformLaw (Decoration (outdegree v)) : Measure (Decoration (outdegree v))) -
        ((Real.exp (-(∫ d, famSum u θ v d ^ 2
          ∂(uniformLaw (Decoration (outdegree v)) :
            Measure (Decoration (outdegree v)))) / 2) : ℝ) : ℂ)‖ ≤
      (∑ a, |θ a|) ^ 3 * ∑ a, anc v.1 (u a).1 := by
  have hA0 : 0 ≤ ∑ a, |θ a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  have hs0 : 0 ≤ ∑ a, anc v.1 (u a).1 := Finset.sum_nonneg fun a _ => anc_nonneg _ _
  by_cases h : ∃ a, StrictAnc v.1 (u a).1
  · obtain ⟨a, ha⟩ := h
    have h1 : 1 ≤ ∑ a, anc v.1 (u a).1 := by
      rw [← anc_of ha]
      exact Finset.single_le_sum (f := fun a => anc v.1 (u a).1)
        (fun b _ => anc_nonneg _ _) (Finset.mem_univ a)
    exact (norm_integral_cexp_sub_le _ _ hA0 hθ (abs_famSum_le u θ v)
      (integral_famSum u θ v)).trans (le_mul_of_one_le_right (pow_nonneg hA0 3) h1)
  · have h0 : ∀ d, famSum u θ v d = 0 := fun d =>
      Finset.sum_eq_zero fun a _ => by rw [anc_of_not fun ha => h ⟨a, ha⟩, zero_mul, mul_zero]
    simp only [h0]
    simpa using mul_nonneg (pow_nonneg hA0 3) hs0

/-- The comparison for arbitrary vertices, in terms of their common ancestors. -/
private lemma norm_integral_cexp_label_sub_le_aux (hθ : ∑ a, |θ a| ≤ 1) :
    ‖∫ δ, Complex.exp (Complex.I * ((∑ a, θ a * (decorationLabel t δ (u a) : ℝ) : ℝ) : ℂ))
          ∂(decorationLaw t : Measure _) -
        ((Real.exp (-(∑ a, ∑ b, θ a * θ b * ((lca (u a).1 (u b).1).length : ℝ)) / 4) : ℝ) : ℂ)‖ ≤
      (∑ a, |θ a|) ^ 2 + (∑ a, |θ a|) ^ 3 * ∑ a, ((u a).1.length : ℝ) := by
  have hA0 : 0 ≤ ∑ a, |θ a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  let V : t.Vertex → ℝ := fun v => ∫ d, famSum u θ v d ^ 2
    ∂(uniformLaw (Decoration (outdegree v)) : Measure (Decoration (outdegree v)))
  let E : t.Vertex → ℂ := fun v => ∫ d, Complex.exp (Complex.I * (famSum u θ v d : ℂ))
    ∂(uniformLaw (Decoration (outdegree v)) : Measure (Decoration (outdegree v)))
  have hV0 : ∀ v, 0 ≤ V v := fun v => integral_nonneg fun d => sq_nonneg _
  have hprod : ∫ δ, Complex.exp
        (Complex.I * ((∑ a, θ a * (decorationLabel t δ (u a) : ℝ) : ℝ) : ℂ))
        ∂(decorationLaw t : Measure _) = ∏ v, E v := by
    have h1 : ∀ δ : ∀ u : t.Vertex, Decoration (outdegree u),
        Complex.exp (Complex.I * ((∑ a, θ a * (decorationLabel t δ (u a) : ℝ) : ℝ) : ℂ)) =
          ∏ v, Complex.exp (Complex.I * (famSum u θ v (δ v) : ℂ)) := by
      intro δ
      rw [sum_label_eq, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    simp_rw [h1]
    exact integral_fintype_prod_eq_prod
      (fun (v : t.Vertex) (d : Decoration (outdegree v)) =>
        Complex.exp (Complex.I * (famSum u θ v d : ℂ)))
  have hexp : ((Real.exp (-(∑ v, V v) / 2) : ℝ) : ℂ) =
      ∏ v, ((Real.exp (-(V v) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  have h1 : ‖∏ v, E v - ((Real.exp (-(∑ v, V v) / 2) : ℝ) : ℂ)‖ ≤
      (∑ a, |θ a|) ^ 3 * ∑ a, ((u a).1.length : ℝ) := by
    rw [hexp]
    refine (IncrementTree.norm_prod_sub_prod_le _ _ _ ?_ ?_).trans ?_
    · intro v _
      refine (norm_integral_le_of_norm_le_const (C := 1)
        (Eventually.of_forall fun d => ?_)).trans ?_
      · rw [Complex.norm_exp_I_mul_ofReal]
      · simp
    · intro v _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by linarith [hV0 v])
    · refine (Finset.sum_le_sum fun v _ => norm_factor_sub_le u θ hθ v).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun a _ => sum_anc (u a)
  have h2 := abs_exp_sub_exp_le (Finset.sum_nonneg fun v _ => hV0 v) (pow_le_one₀ hA0 hθ)
    (abs_sum_variance_sub_le u θ)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub] at h2
  rw [hprod, add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)

end Family

/-! ### Reading on the contour -/

private lemma length_lca_contourVertex (t : PlaneTree) {i j : ℕ} (hi : i ≤ 2 * (t.size - 1))
    (hj : j ≤ 2 * (t.size - 1)) :
    (lca (contourVertex t i).1 (contourVertex t j).1).length = contourMin t i j := by
  have h1 := graphDist_contourVertex t hi hj
  have h2 := graphDist_add_two_lca (contourVertex t i).1 (contourVertex t j).1
  rw [length_contourVertex, length_contourVertex] at h2
  omega

/-- The characteristic function of finitely many labels, given the tree. -/
theorem norm_integral_cexp_label_sub_le (t : PlaneTree) {p : ℕ} (i : Fin p → ℕ)
    (hi : ∀ a, i a ≤ 2 * (t.size - 1)) (θ : Fin p → ℝ) (hθ : ∑ a, |θ a| ≤ 1) :
    ‖∫ δ, Complex.exp (Complex.I *
          (∑ a, θ a * (decorationLabel t δ (contourVertex t (i a)) : ℝ) : ℝ))
          ∂(decorationLaw t : Measure _) -
        (Real.exp (-(∑ a, ∑ b, θ a * θ b * (contourMin t (i a) (i b) : ℝ)) / 4) : ℂ)‖ ≤
      (∑ a, |θ a|) ^ 2 + (∑ a, |θ a|) ^ 3 * ∑ a, (t.contourAt (i a) : ℝ) := by
  have h := norm_integral_cexp_label_sub_le_aux (fun a => contourVertex t (i a)) θ hθ
  simp only [length_lca_contourVertex t (hi _) (hi _), length_contourVertex] at h
  exact h

end BrownianMap

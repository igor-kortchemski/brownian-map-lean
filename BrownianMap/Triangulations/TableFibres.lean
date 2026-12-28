/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.TableLimit

import all BrownianMap.Limits.DistanceTable

/-!
# Limits of tables vanish on the fibres of the tree
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

namespace BrownianMap

namespace IsCodingTableLimit

open IsDistanceTableLimit

variable {e z : C(I, ℝ)} {D : C(I × I, ℝ)}

/-- The limit of the heights is nonnegative. -/
private lemma contour_nonneg_coding (h : IsCodingTableLimit e z D) (t : I) : 0 ≤ e t := by
  obtain ⟨N, H, ℓ, d, E, a, b, htab, hN, hapos, ha0, hbpos, hb0, hbE0, he, hz, hD⟩ := h
  have ht := tendsto_height_corner he (tendsto_floorCorner hN t)
  exact ge_of_tendsto ht (Eventually.of_forall fun n =>
    mul_nonneg (hapos n).le (Nat.cast_nonneg _))

/-- A pseudometric code takes nonnegative values. -/
private lemma pseudometricCode_nonneg_coding (hP : IsPseudometricCode D) (s t : I) :
    0 ≤ D (s, t) := by
  have h := hP.triangle s t s
  rw [hP.self s, hP.comm t s] at h
  linarith

/-- The minimum of a function on an interval equals `c` when the function starts at `c` and stays
above `c`. -/
private lemma intervalMin_eq_of_forall_le {g : C(I, ℝ)} {a b : I} {c : ℝ}
    (hab : a ≤ b) (h : ∀ x : I, a ≤ x → x ≤ b → c ≤ g x) (ha : g a = c) :
    intervalMin g a b = c := by
  refine le_antisymm ?_ ?_
  · rw [← ha]
    exact intervalMin_le_left g a b
  · refine le_intervalMin g a b ?_
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact h x hx.1 hx.2

/-- The strict case: if the height is strictly above its endpoint value inside the interval, then
the limit distance vanishes at the endpoints. -/
private lemma D_eq_zero_of_strict_coding (h : IsCodingTableLimit e z D)
    {s t : I} (hst : s < t) (hcd : codingDist e s t = 0)
    (hstrict : ∀ r : I, s < r → r < t → e s < e r) : D (s, t) = 0 := by
  have h0nonneg : 0 ≤ e s := contour_nonneg_coding h s
  obtain ⟨N, H, ℓ, d, E, a, b, htab, hN, hapos, ha0, hbpos, hb0, hbE0, he, hz, hD⟩ := h
  have hcdm := eq_intervalMin_of_codingDist_eq_zero hcd
  have het : e t = e s := by rw [hcdm.2, hcdm.1]
  have hcorn := exists_zero_corners_strict
    (fun n k hk => (htab n).height_step k hk)
    (fun n i j hij hjN hi hmin => (htab n).dist_eq_zero i j hij hjN hi hmin)
    hN hapos ha0 he hst h0nonneg het hstrict
  let η : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hηpos : ∀ m, 0 < η m := fun m => by dsimp [η]; positivity
  have hη0 : Tendsto η atTop (𝓝 0) := by
    simpa [η] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hcorn' : ∀ m : ℕ, ∃ N0 : ℕ, ∀ n ≥ N0, ∃ i j, ∃ hi : i ≤ N n, ∃ hj : j ≤ N n,
      |(gridPoint (N n) i hi : ℝ) - (s : ℝ)| ≤ η m ∧
      |(gridPoint (N n) j hj : ℝ) - (t : ℝ)| ≤ η m ∧ d n i j = 0 :=
    fun m => hcorn (η m) (hηpos m)
  choose N0 hN0 using hcorn'
  let n : ℕ → ℕ := fun m => max (N0 m) m
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun m => le_max_right (N0 m) m) tendsto_id
  have hnex : ∀ m, ∃ i j, ∃ hi : i ≤ N (n m), ∃ hj : j ≤ N (n m),
      |(gridPoint (N (n m)) i hi : ℝ) - (s : ℝ)| ≤ η m ∧
      |(gridPoint (N (n m)) j hj : ℝ) - (t : ℝ)| ≤ η m ∧ d (n m) i j = 0 :=
    fun m => hN0 m (n m) (le_max_left _ _)
  choose iseq jseq hi hj hcls_s hcls_t hd0 using hnex
  have hI_lim : Tendsto (fun m => gridPoint (N (n m)) (iseq m) (hi m)) atTop (𝓝 s) := by
    rw [tendsto_subtype_rng]
    have hzero : Tendsto (fun m => |(gridPoint (N (n m)) (iseq m) (hi m) : ℝ) - (s : ℝ)|)
        atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall hcls_s) hη0
    have hsub : Tendsto (fun m => (gridPoint (N (n m)) (iseq m) (hi m) : ℝ) - (s : ℝ))
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hzero)
    simpa using hsub.add_const (s : ℝ)
  have hJ_lim : Tendsto (fun m => gridPoint (N (n m)) (jseq m) (hj m)) atTop (𝓝 t) := by
    rw [tendsto_subtype_rng]
    have hzero : Tendsto (fun m => |(gridPoint (N (n m)) (jseq m) (hj m) : ℝ) - (t : ℝ)|)
        atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall hcls_t) hη0
    have hsub : Tendsto (fun m => (gridPoint (N (n m)) (jseq m) (hj m) : ℝ) - (t : ℝ))
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hzero)
    simpa using hsub.add_const (t : ℝ)
  have hD' : Tendsto (fun m => b (n m) • interpolate₂ (N (n m))
      fun i j => (d (n m) i j : ℝ)) atTop (𝓝 D) := hD.comp hn_top
  have hlim : Tendsto (fun m => b (n m) * (d (n m) (iseq m) (jseq m) : ℝ)) atTop
      (𝓝 (D (s, t))) :=
    tendsto_dist_corner (N := fun m => N (n m)) (d := fun m => d (n m))
      (b := fun m => b (n m)) (r := iseq) (r' := jseq) (hrN := hi) (hr'N := hj)
      hD' hI_lim hJ_lim
  have hzero : (fun m => b (n m) * (d (n m) (iseq m) (jseq m) : ℝ)) = fun _ => 0 := by
    funext m
    rw [hd0 m, Nat.cast_zero, mul_zero]
  rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- The zero-distance identification for strictly ordered times. -/
private lemma eq_zero_of_codingDist_eq_zero_lt (h : IsCodingTableLimit e z D)
    (hmult : ∀ a b c d : I, a < b → b < c → c < d →
      ¬ (codingDist e a b = 0 ∧ codingDist e b c = 0 ∧ codingDist e c d = 0))
    {s t : I} (hst : s < t) (hcd : codingDist e s t = 0) : D (s, t) = 0 := by
  have hP := isPseudometricCode h
  have hcdm := eq_intervalMin_of_codingDist_eq_zero hcd
  have het : e t = e s := by rw [hcdm.2, hcdm.1]
  have hle_on : ∀ r : I, s ≤ r → r ≤ t → e s ≤ e r := by
    intro r hsr hrt
    rw [hcdm.1]
    exact intervalMin_le e s t (by rw [Set.uIcc_of_le hst.le]; exact ⟨hsr, hrt⟩)
  have hcd_zero : ∀ a b : I, s ≤ a → a ≤ b → b ≤ t → e a = e s → e b = e s →
      codingDist e a b = 0 := by
    intro a b hsa hab hbt hea heb
    have hmin : intervalMin e a b = e s :=
      intervalMin_eq_of_forall_le hab
        (fun x hax hxb => hle_on x (hsa.trans hax) (hxb.trans hbt)) hea
    dsimp [codingDist]
    rw [hea, heb, hmin]
    ring
  have hsub : ∀ r₁ r₂ : I, s < r₁ → r₁ < t → e r₁ = e s →
      s < r₂ → r₂ < t → e r₂ = e s → r₁ = r₂ := by
    intro r₁ r₂ hsr₁ hr₁t he₁ hsr₂ hr₂t he₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt12 | hgt12
    · exact hmult s r₁ r₂ t hsr₁ hlt12 hr₂t
        ⟨hcd_zero s r₁ le_rfl hsr₁.le hr₁t.le rfl he₁,
         hcd_zero r₁ r₂ hsr₁.le hlt12.le hr₂t.le he₁ he₂,
         hcd_zero r₂ t hsr₂.le hr₂t.le le_rfl he₂ het⟩
    · exact hmult s r₂ r₁ t hsr₂ hgt12 hr₁t
        ⟨hcd_zero s r₂ le_rfl hsr₂.le hr₂t.le rfl he₂,
         hcd_zero r₂ r₁ hsr₂.le hgt12.le hr₁t.le he₂ he₁,
         hcd_zero r₁ t hsr₁.le hr₁t.le le_rfl he₁ het⟩
  by_cases hsome : ∃ r : I, s < r ∧ r < t ∧ e r = e s
  · obtain ⟨r, hsr, hrt, her⟩ := hsome
    have hstrict_sr : ∀ x : I, s < x → x < r → e s < e x := by
      intro x hsx hxr
      have hle := hle_on x hsx.le (hxr.le.trans hrt.le)
      have hxe : e x ≠ e s := by
        intro hxe
        have hxeq : x = r := hsub x r hsx (hxr.trans hrt) hxe hsr hrt her
        exact hxr.ne hxeq
      exact lt_of_le_of_ne hle (Ne.symm hxe)
    have hstrict_rt : ∀ x : I, r < x → x < t → e s < e x := by
      intro x hrx hxt
      have hle := hle_on x (hsr.le.trans hrx.le) hxt.le
      have hxr : e x ≠ e s := by
        intro hxe
        have hrxeq : r = x := hsub r x hsr hrt her (hsr.trans hrx) hxt hxe
        exact hrx.ne hrxeq
      exact lt_of_le_of_ne hle (Ne.symm hxr)
    have hcd_sr : codingDist e s r = 0 :=
      hcd_zero s r le_rfl hsr.le hrt.le rfl her
    have hcd_rt : codingDist e r t = 0 :=
      hcd_zero r t hsr.le hrt.le le_rfl her het
    have hDsr : D (s, r) = 0 := D_eq_zero_of_strict_coding h hsr hcd_sr hstrict_sr
    have hDrt : D (r, t) = 0 := by
      refine D_eq_zero_of_strict_coding h hrt hcd_rt ?_
      intro x hrx hxt
      rw [her]
      exact hstrict_rt x hrx hxt
    have htri := hP.triangle s r t
    rw [hDsr, hDrt] at htri
    have hnonneg := pseudometricCode_nonneg_coding hP s t
    linarith
  · have hstrict : ∀ x : I, s < x → x < t → e s < e x := by
      intro x hsx hxt
      have hle := hle_on x hsx.le hxt.le
      have hxe : e x ≠ e s := fun hxe => hsome ⟨x, hsx, hxt, hxe⟩
      exact lt_of_le_of_ne hle (Ne.symm hxe)
    exact D_eq_zero_of_strict_coding h hst hcd hstrict

/-- **Tree fibres.** The limit distance vanishes at two times that code the same point of the tree,
if no point is visited four times. -/
theorem eq_zero_of_codingDist_eq_zero (h : IsCodingTableLimit e z D)
    (hmult : ∀ a b c d : I, a < b → b < c → c < d →
      ¬ (codingDist e a b = 0 ∧ codingDist e b c = 0 ∧ codingDist e c d = 0))
    {s t : I} (hst : codingDist e s t = 0) : D (s, t) = 0 := by
  have hP := isPseudometricCode h
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact eq_zero_of_codingDist_eq_zero_lt h hmult hlt hst
  · rw [heq]
    exact hP.self t
  · have hcd' : codingDist e t s = 0 := by
      rw [codingDist_comm]
      exact hst
    have hDts : D (t, s) = 0 := eq_zero_of_codingDist_eq_zero_lt h hmult hgt hcd'
    rw [hP.comm s t]
    exact hDts

end IsCodingTableLimit

end BrownianMap

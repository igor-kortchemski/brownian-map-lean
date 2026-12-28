/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.TableDefs
public import BrownianMap.Identification.Criterion

import all BrownianMap.Limits.DistanceTable

/-!
# Limits of tables are pseudometrics below the cyclic cost
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

namespace BrownianMap

namespace IsCodingTableLimit

open IsDistanceTableLimit

variable {e z : C(I, ℝ)} {D : C(I × I, ℝ)}

/-- Pass scaled corner bounds on distances to the limit. -/
private lemma limit_le_of_tendsto {b : ℕ → ℝ} {E : ℕ → ℕ} {s t : I}
    {D : C(I × I, ℝ)} {zs zt m : ℝ} {dn ℓi ℓj : ℕ → ℝ}
    (hd : Tendsto dn atTop (𝓝 (D (s, t))))
    (hi : Tendsto ℓi atTop (𝓝 zs))
    (hj : Tendsto ℓj atTop (𝓝 zt))
    (hE : Tendsto (fun n => b n * (E n : ℝ)) atTop (𝓝 0))
    (hineq : ∀ ε > 0, ∀ᶠ n in atTop,
      dn n ≤ ℓi n + ℓj n - 2 * (m - ε) + b n * (E n : ℝ)) :
    D (s, t) ≤ zs + zt - 2 * m := by
  have hbound : ∀ ε > 0, D (s, t) ≤ zs + zt - 2 * m + 2 * ε := by
    intro ε hε
    have hc : Tendsto (fun _ : ℕ => 2 * (m - ε)) atTop (𝓝 (2 * (m - ε))) :=
      tendsto_const_nhds
    have hlim_rhs : Tendsto
        (fun n => ℓi n + ℓj n - 2 * (m - ε) + b n * (E n : ℝ))
        atTop (𝓝 ((zs + zt) - 2 * (m - ε) + 0)) :=
      ((hi.add hj).sub hc).add hE
    have hle := le_of_tendsto_of_tendsto hd hlim_rhs (hineq ε hε)
    linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h := hbound (δ / 2) (by linarith)
  linarith

/-- The limit of the distances is a pseudometric on the unit interval. -/
theorem isPseudometricCode (h : IsCodingTableLimit e z D) : IsPseudometricCode D := by
  obtain ⟨N, H, ℓ, d, E, a, b, htab, hN, hapos, ha0, hbpos, hb0, hbE0, he, hz, hD⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hlim := tendsto_dist_corner hD (tendsto_floorCorner hN x)
      (tendsto_floorCorner hN x)
    have hzero : (fun n => b n * (d n (floorCorner (N n) x) (floorCorner (N n) x) : ℝ)) =
        fun _ => 0 := by
      funext n
      rw [(htab n).dist_self, Nat.cast_zero, mul_zero]
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · intro x y
    have hxy := tendsto_dist_corner hD (tendsto_floorCorner hN x)
      (tendsto_floorCorner hN y)
    have hyx := tendsto_dist_corner hD (tendsto_floorCorner hN y)
      (tendsto_floorCorner hN x)
    have heq : (fun n => b n * (d n (floorCorner (N n) x) (floorCorner (N n) y) : ℝ)) =
        fun n => b n * (d n (floorCorner (N n) y) (floorCorner (N n) x) : ℝ) := by
      funext n
      rw [(htab n).dist_comm]
    rw [heq] at hxy
    exact tendsto_nhds_unique hxy hyx
  · intro x y w
    have hxy := tendsto_dist_corner hD (tendsto_floorCorner hN x)
      (tendsto_floorCorner hN y)
    have hyw := tendsto_dist_corner hD (tendsto_floorCorner hN y)
      (tendsto_floorCorner hN w)
    have hxw := tendsto_dist_corner hD (tendsto_floorCorner hN x)
      (tendsto_floorCorner hN w)
    refine le_of_tendsto_of_tendsto hxw (hxy.add hyw) (Eventually.of_forall fun n => ?_)
    have htri := (htab n).dist_triangle (floorCorner (N n) x) (floorCorner (N n) y)
      (floorCorner (N n) w)
    have htri' : (d n (floorCorner (N n) x) (floorCorner (N n) w) : ℝ) ≤
        (d n (floorCorner (N n) x) (floorCorner (N n) y) : ℝ) +
          (d n (floorCorner (N n) y) (floorCorner (N n) w) : ℝ) := by
      exact_mod_cast htri
    nlinarith [htri', (hbpos n).le]

/-- The limit distance is at most the cyclic label cost. -/
theorem le_cyclicCost (h : IsCodingTableLimit e z D) (s t : I) : D (s, t) ≤ cyclicCost z s t := by
  have hP := isPseudometricCode h
  obtain ⟨N, H, ℓ, d, E, a, b, htab, hN, hapos, ha0, hbpos, hb0, hbE0, he, hz, hD⟩ := h
  have hdist_bound : ∀ (n : ℕ) (i j : ℕ) (M : ℤ), i ≤ j → j ≤ N n →
      ((∀ k, i ≤ k → k ≤ j → M ≤ ℓ n k) ∨
        ∀ k ≤ N n, k ≤ i ∨ j ≤ k → M ≤ ℓ n k) →
      b n * (d n i j : ℝ) ≤ b n * (ℓ n i : ℝ) + b n * (ℓ n j : ℝ)
        - 2 * (b n * (M : ℝ)) + b n * (E n : ℝ) := by
    intro n i j M hij hjN hM
    have hdle := (htab n).dist_le i j M hij hjN hM
    have hdle' : (d n i j : ℝ) ≤ (ℓ n i : ℝ) + (ℓ n j : ℝ) - 2 * (M : ℝ) +
        (E n : ℝ) := by
      have h : ((d n i j : ℤ) : ℝ) ≤
          ((ℓ n i + ℓ n j - 2 * M + (E n : ℤ) : ℤ) : ℝ) :=
        Int.cast_le.mpr hdle
      push_cast at h
      exact h
    have hbposn : 0 < b n := hbpos n
    have hmul := mul_le_mul_of_nonneg_left hdle' hbposn.le
    have hrew : b n * ((ℓ n i : ℝ) + (ℓ n j : ℝ) - 2 * (M : ℝ) + (E n : ℝ)) =
        b n * (ℓ n i : ℝ) + b n * (ℓ n j : ℝ) - 2 * (b n * (M : ℝ)) +
          b n * (E n : ℝ) := by
      ring
    rwa [hrew] at hmul
  have key : ∀ s t : I, s < t → D (s, t) ≤ cyclicCost z s t := by
    intro s t hst_lt
    have hst : s ≤ t := hst_lt.le
    let m : ℝ := cyclicMin z s t
    have hm : (∀ r, s ≤ r → r ≤ t → m ≤ z r) ∨
        ∀ r, r ≤ s ∨ t ≤ r → m ≤ z r := by
      have h' := le_cyclicMin_iff.1 (le_refl (cyclicMin z s t))
      rwa [min_eq_left hst, max_eq_right hst] at h'
    have hNpos := eventually_N_pos hN
    rcases hm with hm1 | hm2
    · let i : ℕ → ℕ := fun n => ceilCorner (N n) s
      let j : ℕ → ℕ := fun n => floorCorner (N n) t
      have hiN : ∀ n, i n ≤ N n := fun n => ceilCorner_le _ _
      have hjN : ∀ n, j n ≤ N n := fun n => floorCorner_le _ _
      have hgi : Tendsto (fun n => gridPoint (N n) (i n) (hiN n)) atTop (𝓝 s) :=
        tendsto_ceilCorner hN s
      have hgj : Tendsto (fun n => gridPoint (N n) (j n) (hjN n)) atTop (𝓝 t) :=
        tendsto_floorCorner hN t
      have hij : ∀ᶠ n in atTop, i n ≤ j n := by
        have hlt : ∀ᶠ n in atTop,
            (gridPoint (N n) (i n) (hiN n) : ℝ) <
              (gridPoint (N n) (j n) (hjN n) : ℝ) :=
          (tendsto_subtype_rng.mp hgi).eventually_lt (tendsto_subtype_rng.mp hgj) hst_lt
        filter_upwards [hlt, hNpos] with n hn hNn
        have hmul : (N n : ℝ) * (gridPoint (N n) (i n) (hiN n) : ℝ) <
            (N n : ℝ) * (gridPoint (N n) (j n) (hjN n) : ℝ) :=
          mul_lt_mul_of_pos_left hn (Nat.cast_pos.mpr hNn)
        rw [mul_coe_gridPoint, mul_coe_gridPoint] at hmul
        exact le_of_lt (by exact_mod_cast hmul)
      change D (s, t) ≤ z s + z t - 2 * m
      refine limit_le_of_tendsto
        (tendsto_dist_corner hD hgi hgj)
        (tendsto_label_corner hz hgi)
        (tendsto_label_corner hz hgj) hbE0 ?_
      intro ε hε
      filter_upwards [hNpos, hij, eventually_label_close hz hε] with n hNn hnij hclose
      have hbound := hdist_bound n (i n) (j n) ⌈(m - ε) / b n⌉ hnij (hjN n)
      have hM_ge : m - ε ≤ b n * ((⌈(m - ε) / b n⌉ : ℤ) : ℝ) := by
        have hh := Int.le_ceil ((m - ε) / b n)
        rw [div_le_iff₀ (hbpos n)] at hh
        linarith
      have hmain := hbound (Or.inl (by
        intro k hik hkj
        have hkN : k ≤ N n := hkj.trans (hjN n)
        have hgi_ge : (s : ℝ) ≤ (gridPoint (N n) (i n) (hiN n) : ℝ) := by
          rw [coe_gridPoint]
          exact coe_le_ceilCorner hNn s
        have hgj_le : (gridPoint (N n) (j n) (hjN n) : ℝ) ≤ (t : ℝ) := by
          rw [coe_gridPoint]
          exact floorCorner_coe_le hNn t
        have hmono1 : (gridPoint (N n) (i n) (hiN n) : ℝ) ≤
            (gridPoint (N n) k hkN : ℝ) :=
          gridPoint_mono hik (hiN n) hkN
        have hmono2 : (gridPoint (N n) k hkN : ℝ) ≤
            (gridPoint (N n) (j n) (hjN n) : ℝ) :=
          gridPoint_mono hkj hkN (hjN n)
        have hsk : s ≤ gridPoint (N n) k hkN := le_trans hgi_ge hmono1
        have hkt : gridPoint (N n) k hkN ≤ t := le_trans hmono2 hgj_le
        have hz_ge : m ≤ z (gridPoint (N n) k hkN) := hm1 _ hsk hkt
        have hcl := hclose k hkN
        rw [Int.ceil_le, div_le_iff₀ (hbpos n)]
        rw [abs_lt] at hcl
        nlinarith [hcl.1, hz_ge]))
      have hle : - 2 * (b n * ((⌈(m - ε) / b n⌉ : ℤ) : ℝ)) ≤ - 2 * (m - ε) := by
        linarith
      linarith
    · let i : ℕ → ℕ := fun n => floorCorner (N n) s
      let j : ℕ → ℕ := fun n => ceilCorner (N n) t
      have hiN : ∀ n, i n ≤ N n := fun n => floorCorner_le _ _
      have hjN : ∀ n, j n ≤ N n := fun n => ceilCorner_le _ _
      have hgi : Tendsto (fun n => gridPoint (N n) (i n) (hiN n)) atTop (𝓝 s) :=
        tendsto_floorCorner hN s
      have hgj : Tendsto (fun n => gridPoint (N n) (j n) (hjN n)) atTop (𝓝 t) :=
        tendsto_ceilCorner hN t
      have hij_all : ∀ n, i n ≤ j n := fun n => floorCorner_le_ceilCorner hst
      change D (s, t) ≤ z s + z t - 2 * m
      refine limit_le_of_tendsto
        (tendsto_dist_corner hD hgi hgj)
        (tendsto_label_corner hz hgi)
        (tendsto_label_corner hz hgj) hbE0 ?_
      intro ε hε
      filter_upwards [hNpos, eventually_label_close hz hε] with n hNn hclose
      have hbound := hdist_bound n (i n) (j n) ⌈(m - ε) / b n⌉ (hij_all n) (hjN n)
      have hM_ge : m - ε ≤ b n * ((⌈(m - ε) / b n⌉ : ℤ) : ℝ) := by
        have hh := Int.le_ceil ((m - ε) / b n)
        rw [div_le_iff₀ (hbpos n)] at hh
        linarith
      have hmain := hbound (Or.inr (by
        intro k hkN hkij
        have hcl := hclose k hkN
        rw [Int.ceil_le, div_le_iff₀ (hbpos n)]
        rcases hkij with hki | hkj
        · have hmono : (gridPoint (N n) k hkN : ℝ) ≤
              (gridPoint (N n) (i n) (hiN n) : ℝ) :=
            gridPoint_mono hki hkN (hiN n)
          have hgi_le : (gridPoint (N n) (i n) (hiN n) : ℝ) ≤ (s : ℝ) := by
            rw [coe_gridPoint]
            exact floorCorner_coe_le hNn s
          have hks : gridPoint (N n) k hkN ≤ s := le_trans hmono hgi_le
          have hz_ge : m ≤ z (gridPoint (N n) k hkN) := hm2 _ (Or.inl hks)
          rw [abs_lt] at hcl
          nlinarith [hcl.1, hz_ge]
        · have hmono : (gridPoint (N n) (j n) (hjN n) : ℝ) ≤
              (gridPoint (N n) k hkN : ℝ) :=
            gridPoint_mono hkj (hjN n) hkN
          have hgj_ge : (t : ℝ) ≤ (gridPoint (N n) (j n) (hjN n) : ℝ) := by
            rw [coe_gridPoint]
            exact coe_le_ceilCorner hNn t
          have hkt : t ≤ gridPoint (N n) k hkN := le_trans hgj_ge hmono
          have hz_ge : m ≤ z (gridPoint (N n) k hkN) := hm2 _ (Or.inr hkt)
          rw [abs_lt] at hcl
          nlinarith [hcl.1, hz_ge]))
      have hle : - 2 * (b n * ((⌈(m - ε) / b n⌉ : ℤ) : ℝ)) ≤ - 2 * (m - ε) := by
        linarith
      linarith
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact key s t hlt
  · subst heq
    rw [hP.self s, cyclicCost_self]
  · rw [hP.comm s t, cyclicCost_comm z s t]
    exact key t s hgt

end IsCodingTableLimit

end BrownianMap

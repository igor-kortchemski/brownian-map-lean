/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.TableDefs

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Bounded
import all BrownianMap.Limits.DistanceCompactness

/-!
# Compactness of the rescaled distances
-/

@[expose] public section

open Filter Finset Metric Topology
open scoped unitInterval BoundedContinuousFunction

namespace BrownianMap

/-- The coding distances are `1`-Lipschitz for the corner graph metric. -/
private lemma coding_abs_dist_sub_le {N : ℕ} {H : ℕ → ℕ} {ℓ : ℕ → ℤ} {d : ℕ → ℕ → ℕ}
    {E : ℕ} (h : IsCodingTable N H ℓ d E) {i j i' j' : ℕ} :
    |(d i j : ℝ) - (d i' j' : ℝ)| ≤ (d i i' : ℝ) + (d j j' : ℝ) := by
  have ht1 : d i j ≤ d i i' + d i' j := h.dist_triangle i i' j
  have ht2 : d i' j ≤ d i' j' + d j' j := h.dist_triangle i' j' j
  have ht3 : d i j' ≤ d i j + d j j' := h.dist_triangle i j j'
  have ht4 : d i' j' ≤ d i' i + d i j' := h.dist_triangle i' i j'
  have h1 : d i j ≤ d i i' + d i' j' + d j j' := by
    have hs : d j' j = d j j' := h.dist_comm j' j
    omega
  have h2 : d i' j' ≤ d i i' + d i j + d j j' := by
    have hs : d i' i = d i i' := h.dist_comm i' i
    omega
  have h1r : (d i j : ℝ) ≤ (d i i' : ℝ) + (d i' j' : ℝ) + (d j j' : ℝ) := by
    exact_mod_cast h1
  have h2r : (d i' j' : ℝ) ≤ (d i i' : ℝ) + (d i j : ℝ) + (d j j' : ℝ) := by
    exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- The upper bound on `d i j` from the least label on an interval, after scaling. -/
private lemma coding_scaled_dist_le_ordered
    {N : ℕ} (hN : 0 < N)
    {H : ℕ → ℕ} {ℓ : ℕ → ℤ} {d : ℕ → ℕ → ℕ} {E : ℕ}
    (h : IsCodingTable N H ℓ d E) {c : ℝ} (hc : 0 ≤ c) {f : C(I, ℝ)}
    (hf : f = c • interpolate N (fun i => (ℓ i : ℝ)))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    ∃ k : ℕ, i ≤ k ∧ ∃ hkj : k ≤ j,
      c * (d i j : ℝ) ≤
        (f (gridPoint N hN i (le_trans hij hj)) -
          f (gridPoint N hN k (le_trans hkj hj))) +
        (f (gridPoint N hN j hj) -
          f (gridPoint N hN k (le_trans hkj hj))) +
          c * (E : ℝ) := by
  obtain ⟨k, hk_mem, hk_min⟩ :=
    Finset.exists_min_image (Finset.Icc i j) ℓ (Finset.nonempty_Icc.mpr hij)
  have hik : i ≤ k := (Finset.mem_Icc.mp hk_mem).1
  have hkj : k ≤ j := (Finset.mem_Icc.mp hk_mem).2
  have hdist_int : (d i j : ℤ) ≤ ℓ i + ℓ j - 2 * ℓ k + E :=
    h.dist_le i j (ℓ k) hij hj (Or.inl fun x hix hxj =>
      hk_min x (Finset.mem_Icc.mpr ⟨hix, hxj⟩))
  have hdist_real : (d i j : ℝ) ≤ (ℓ i : ℝ) + (ℓ j : ℝ) - 2 * (ℓ k : ℝ) + (E : ℝ) := by
    exact_mod_cast hdist_int
  have hmul := mul_le_mul_of_nonneg_left hdist_real hc
  have hfi : f (gridPoint N hN i (le_trans hij hj)) = c * (ℓ i : ℝ) := by
    rw [hf]
    change c * interpolate N (fun i => (ℓ i : ℝ))
      (gridPoint N hN i (le_trans hij hj)) = _
    rw [interpolate_apply_of_eq (fun i => (ℓ i : ℝ)) (le_trans hij hj)
      (mul_gridPoint N hN i (le_trans hij hj))]
  have hfj : f (gridPoint N hN j hj) = c * (ℓ j : ℝ) := by
    rw [hf]
    change c * interpolate N (fun i => (ℓ i : ℝ)) (gridPoint N hN j hj) = _
    rw [interpolate_apply_of_eq (fun i => (ℓ i : ℝ)) hj (mul_gridPoint N hN j hj)]
  have hfk : f (gridPoint N hN k (le_trans hkj hj)) = c * (ℓ k : ℝ) := by
    rw [hf]
    change c * interpolate N (fun i => (ℓ i : ℝ))
      (gridPoint N hN k (le_trans hkj hj)) = _
    rw [interpolate_apply_of_eq (fun i => (ℓ i : ℝ)) (le_trans hkj hj)
      (mul_gridPoint N hN k (le_trans hkj hj))]
  refine ⟨k, hik, hkj, ?_⟩
  calc c * (d i j : ℝ)
      ≤ c * ((ℓ i : ℝ) + (ℓ j : ℝ) - 2 * (ℓ k : ℝ) + (E : ℝ)) := hmul
    _ = (f (gridPoint N hN i (le_trans hij hj)) -
          f (gridPoint N hN k (le_trans hkj hj))) +
        (f (gridPoint N hN j hj) -
          f (gridPoint N hN k (le_trans hkj hj))) +
          c * (E : ℝ) := by
        rw [hfi, hfj, hfk]
        ring

/-- A uniform bound on the scaled distances of an ordered pair of corners. -/
private lemma coding_scaled_dist_le_ordered_of_bound
    {N : ℕ} (hN : 0 < N)
    {H : ℕ → ℕ} {ℓ : ℕ → ℤ} {d : ℕ → ℕ → ℕ} {E : ℕ}
    (h : IsCodingTable N H ℓ d E) {c : ℝ} (hc : 0 ≤ c) {f : C(I, ℝ)}
    (hf : f = c • interpolate N (fun i => (ℓ i : ℝ)))
    {B : ℝ} (hfB : ∀ s : I, |f s| ≤ B)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    c * (d i j : ℝ) ≤ 4 * B + c * (E : ℝ) := by
  obtain ⟨k, hik, hkj, hle⟩ := coding_scaled_dist_le_ordered hN h hc hf hij hj
  have h1 : f (gridPoint N hN i (le_trans hij hj)) -
      f (gridPoint N hN k (le_trans hkj hj)) ≤ 2 * B := by
    have hiB := abs_le.mp (hfB (gridPoint N hN i (le_trans hij hj)))
    have hkB := abs_le.mp (hfB (gridPoint N hN k (le_trans hkj hj)))
    linarith
  have h2 : f (gridPoint N hN j hj) -
      f (gridPoint N hN k (le_trans hkj hj)) ≤ 2 * B := by
    have hjB := abs_le.mp (hfB (gridPoint N hN j hj))
    have hkB := abs_le.mp (hfB (gridPoint N hN k (le_trans hkj hj)))
    linarith
  linarith

/-- A uniform bound on the scaled distances of any pair of corners. -/
private lemma coding_scaled_dist_le_of_bound
    {N : ℕ} (hN : 0 < N)
    {H : ℕ → ℕ} {ℓ : ℕ → ℤ} {d : ℕ → ℕ → ℕ} {E : ℕ}
    (h : IsCodingTable N H ℓ d E) {c : ℝ} (hc : 0 ≤ c) {f : C(I, ℝ)}
    (hf : f = c • interpolate N (fun i => (ℓ i : ℝ)))
    {B : ℝ} (hfB : ∀ s : I, |f s| ≤ B)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    c * (d i j : ℝ) ≤ 4 * B + c * (E : ℝ) := by
  rcases le_total i j with hij | hji
  · exact coding_scaled_dist_le_ordered_of_bound hN h hc hf hfB hij hj
  · rw [h.dist_comm i j]
    exact coding_scaled_dist_le_ordered_of_bound hN h hc hf hfB hji hi

/-- An upper bound on an ordered pair of scaled distances when the labels are close. -/
private lemma coding_scaled_dist_lt_ordered_of_close
    {N : ℕ} (hN : 0 < N)
    {H : ℕ → ℕ} {ℓ : ℕ → ℤ} {d : ℕ → ℕ → ℕ} {E : ℕ}
    (h : IsCodingTable N H ℓ d E) {c : ℝ} (hc : 0 ≤ c) {f : C(I, ℝ)}
    (hf : f = c • interpolate N (fun i => (ℓ i : ℝ)))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) {η : ℝ}
    (hclose : ∀ (k : ℕ) (_hik : i ≤ k) (hkj : k ≤ j),
      |f (gridPoint N hN i (le_trans hij hj)) -
          f (gridPoint N hN k (le_trans hkj hj))| < η ∧
      |f (gridPoint N hN j hj) -
          f (gridPoint N hN k (le_trans hkj hj))| < η) :
    c * (d i j : ℝ) < 2 * η + c * (E : ℝ) := by
  obtain ⟨k, hik, hkj, hle⟩ := coding_scaled_dist_le_ordered hN h hc hf hij hj
  obtain ⟨h1, h2⟩ := hclose k hik hkj
  clear hik
  have h1' : f (gridPoint N hN i (le_trans hij hj)) -
      f (gridPoint N hN k (le_trans hkj hj)) < η :=
    lt_of_le_of_lt (le_abs_self _) h1
  have h2' : f (gridPoint N hN j hj) -
      f (gridPoint N hN k (le_trans hkj hj)) < η :=
    lt_of_le_of_lt (le_abs_self _) h2
  linarith

/-- An upper bound on any pair of scaled distances when the labels are close. -/
private lemma coding_scaled_dist_lt_of_close
    {N : ℕ} (hN : 0 < N)
    {H : ℕ → ℕ} {ℓ : ℕ → ℤ} {d : ℕ → ℕ → ℕ} {E : ℕ}
    (h : IsCodingTable N H ℓ d E) {c : ℝ} (hc : 0 ≤ c) {f : C(I, ℝ)}
    (hf : f = c • interpolate N (fun i => (ℓ i : ℝ)))
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) {η δ : ℝ}
    (hdist : dist (gridPoint N hN i hi) (gridPoint N hN j hj) < δ)
    (hclose : ∀ x y : I, dist x y < δ → |f x - f y| < η) :
    c * (d i j : ℝ) < 2 * η + c * (E : ℝ) := by
  rcases le_total i j with hij | hji
  · apply coding_scaled_dist_lt_ordered_of_close hN h hc hf hij hj
    intro k hik hkj
    have hk_le : k ≤ N := le_trans hkj hj
    have h1 : dist (gridPoint N hN i hi) (gridPoint N hN k hk_le) < δ := by
      refine lt_of_le_of_lt ?_ hdist
      exact dist_gridPoint_le_of_between hN hi hj hk_le
        (by simpa [min_eq_left hij] using hik) (by simpa [max_eq_right hij] using hkj)
    have hdist' : dist (gridPoint N hN j hj) (gridPoint N hN i hi) < δ := by
      rwa [dist_comm]
    have h2 : dist (gridPoint N hN j hj) (gridPoint N hN k hk_le) < δ := by
      exact lt_of_le_of_lt
        (dist_gridPoint_le_of_between hN hj hi hk_le
          (by simpa [min_eq_right hij] using hik) (by simpa [max_eq_left hij] using hkj))
        hdist'
    exact ⟨hclose _ _ h1, hclose _ _ h2⟩
  · rw [h.dist_comm i j]
    apply coding_scaled_dist_lt_ordered_of_close hN h hc hf hji hi
    intro k hik hkj
    have hk_le : k ≤ N := le_trans hkj hi
    have hdist' : dist (gridPoint N hN j hj) (gridPoint N hN i hi) < δ := by
      rwa [dist_comm]
    have h1 : dist (gridPoint N hN j hj) (gridPoint N hN k hk_le) < δ := by
      exact lt_of_le_of_lt
        (dist_gridPoint_le_of_between hN hj hi hk_le
          (by simpa [min_eq_left hji] using hik) (by simpa [max_eq_right hji] using hkj))
        hdist'
    have h2 : dist (gridPoint N hN i hi) (gridPoint N hN k hk_le) < δ := by
      exact lt_of_le_of_lt
        (dist_gridPoint_le_of_between hN hi hj hk_le
          (by simpa [min_eq_right hji] using hik) (by simpa [max_eq_left hji] using hkj))
        hdist
    exact ⟨hclose _ _ h1, hclose _ _ h2⟩

/-- The set of rescaled coding distances under consideration. -/
private def codingDistanceSet (K : Set C(I, ℝ)) (a : ℕ → ℝ) : Set C(I × I, ℝ) :=
  {g | ∃ (n : ℕ) (H : ℕ → ℕ) (ℓ : ℕ → ℤ) (d : ℕ → ℕ → ℕ) (E : ℕ),
    IsCodingTable (2 * (n + 1)) H ℓ d E ∧
      triangulationScale (n + 3) * E ≤ a n ∧
      triangulationScale (n + 3) • interpolate (2 * (n + 1)) (fun i => (ℓ i : ℝ)) ∈ K ∧
        g = triangulationScale (n + 3) •
          interpolate₂ (2 * (n + 1)) (fun i j => (d i j : ℝ))}

/-- A uniform bound on the rescaled coding distances. -/
private lemma codingDistanceSet_bound {K : Set C(I, ℝ)} (hK : IsCompact K) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) :
    ∃ M : ℝ, 0 < M ∧ ∀ g ∈ codingDistanceSet K a, ∀ p : I × I, |g p| ≤ M := by
  obtain ⟨B, hBpos, hB⟩ := exists_bound_of_isCompact hK
  have hbdd := Metric.isBounded_range_of_tendsto a ha
  obtain ⟨A, hA⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hbdd
  have hA_nonneg : 0 ≤ A := by
    have h0 := hA (Set.mem_range_self (0 : ℕ))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h0
    exact (abs_nonneg (a 0)).trans h0
  let M : ℝ := 4 * B + A
  have hMpos : 0 < M := by
    dsimp [M]
    linarith
  refine ⟨M, hMpos, fun g hg p => ?_⟩
  rcases hg with ⟨n, H, ℓ, d, E, htab, hcE, hfK, rfl⟩
  let N : ℕ := 2 * (n + 1)
  have hN : 0 < N := by dsimp [N]; omega
  let c : ℝ := triangulationScale (n + 3)
  have hcpos : 0 < c := triangulationScale_pos (by omega)
  have hc0 : 0 ≤ c := hcpos.le
  let aval : ℕ → ℕ → ℝ := fun i j => c * (d i j : ℝ)
  have hg_eq : c • interpolate₂ N (fun i j => (d i j : ℝ)) = interpolate₂ N aval :=
    smul_interpolate₂ c N (fun i j => (d i j : ℝ))
  have ha' : ∀ i ≤ N, ∀ j ≤ N, 0 ≤ aval i j ∧ aval i j ≤ M := by
    intro i hi j hj
    constructor
    · exact mul_nonneg hc0 (Nat.cast_nonneg _)
    · have hfB : ∀ s : I, |(c • interpolate N (fun i => (ℓ i : ℝ))) s| ≤ B := by
        simpa [c, N] using hB _ hfK
      have hbound := coding_scaled_dist_le_of_bound hN htab hc0
        (f := c • interpolate N (fun i => (ℓ i : ℝ))) rfl hfB hi hj
      have hcE' : c * (E : ℝ) ≤ a n := by simpa [c] using hcE
      have han : a n ≤ A := by
        have hmem : a n ∈ Set.range a := ⟨n, rfl⟩
        have hdist := hA hmem
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hdist
        exact (le_abs_self _).trans hdist
      dsimp [aval, M]
      linarith
  rw [hg_eq]
  have hp := interpolate₂_mem_Icc (L := (0 : ℝ)) (U := M) ha' p
  rw [abs_of_nonneg hp.1]
  exact hp.2

/-- The rescaled coding distances have a uniform modulus of continuity. -/
private lemma codingDistanceSet_uniformModulus {K : Set C(I, ℝ)} (hK : IsCompact K)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∀ ε > 0, ∃ δ > 0, ∀ g ∈ codingDistanceSet K a, ∀ p q : I × I,
      dist p q < δ → dist (g p) (g q) < ε := by
  intro ε hε
  obtain ⟨M, hMpos, hM⟩ := codingDistanceSet_bound hK ha
  let η : ℝ := ε / 16
  have hηpos : 0 < η := by dsimp [η]; positivity
  obtain ⟨δK, hδKpos, hδK⟩ := exists_modulus_of_isCompact hK hηpos
  have hεpos' : (0 : ℝ) < 3 * ε / 8 := by positivity
  obtain ⟨Na, hNa⟩ := Filter.eventually_atTop.mp (ha.eventually (Iio_mem_nhds hεpos'))
  obtain ⟨Nrate, hNrate⟩ := exists_nat_ge (4 / δK)
  let n₀ : ℕ := max Na Nrate
  let lip : ℕ → ℝ := fun n =>
    2 * ((2 * (n + 1) : ℕ) : ℝ) * ((((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 2)) * M
  have hlip_nonneg : ∀ n, 0 ≤ lip n := by
    intro n
    dsimp [lip]
    have h1 : 0 ≤ 2 * ((2 * (n + 1) : ℕ) : ℝ) := by positivity
    have h2 : 0 ≤ (((2 * (n + 1) + 1 : ℕ) : ℝ) ^ 2) := by positivity
    exact mul_nonneg (mul_nonneg h1 h2) hMpos.le
  let L : ℝ := 1 + ∑ k ∈ Finset.range n₀, lip k
  have hLpos : 0 < L := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range n₀, lip k :=
      Finset.sum_nonneg fun k _ => hlip_nonneg k
    dsimp [L]
    linarith
  let δ : ℝ := min (δK / 2) (ε / (L + 1))
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by positivity) (by positivity)
  refine ⟨δ, hδpos, fun g hg p q hpq => ?_⟩
  rcases hg with ⟨n, H, ℓ, d, E, htab, hcE, hfK, rfl⟩
  let N : ℕ := 2 * (n + 1)
  have hN : 0 < N := by dsimp [N]; omega
  let c : ℝ := triangulationScale (n + 3)
  have hcpos : 0 < c := triangulationScale_pos (by omega)
  have hc0 : 0 ≤ c := hcpos.le
  let aval : ℕ → ℕ → ℝ := fun i j => c * (d i j : ℝ)
  have hg_eq : c • interpolate₂ N (fun i j => (d i j : ℝ)) = interpolate₂ N aval :=
    smul_interpolate₂ c N (fun i j => (d i j : ℝ))
  have hmemS : c • interpolate₂ N (fun i j => (d i j : ℝ)) ∈ codingDistanceSet K a :=
    ⟨n, H, ℓ, d, E, htab, by simpa [c] using hcE, by simpa [c, N] using hfK, rfl⟩
  have ha0 : ∀ i ≤ N, ∀ j ≤ N, 0 ≤ aval i j := by
    intro i _ j _
    exact mul_nonneg hc0 (Nat.cast_nonneg _)
  have haM : ∀ i ≤ N, ∀ j ≤ N, aval i j ≤ M := by
    intro i hi j hj
    have hgval : interpolate₂ N aval
        (gridPoint N hN i hi, gridPoint N hN j hj) = aval i j := by
      simpa only using interpolate₂_apply_of_eq aval hi hj
        (s := gridPoint N hN i hi) (t := gridPoint N hN j hj)
        (mul_gridPoint N hN i hi) (mul_gridPoint N hN j hj)
    have hbound := (abs_le.mp (hM _ hmemS
      (gridPoint N hN i hi, gridPoint N hN j hj))).2
    rw [hg_eq] at hbound
    rw [hgval] at hbound
    exact hbound
  by_cases hnlt : n < n₀
  · have hlip := interpolate₂_lipschitz hN ha0 haM p q
    have hlip_le : lip n ≤ L := by
      have hmem : n ∈ Finset.range n₀ := Finset.mem_range.mpr hnlt
      have hsingle : lip n ≤ ∑ k ∈ Finset.range n₀, lip k :=
        Finset.single_le_sum (fun k _ => hlip_nonneg k) hmem
      dsimp [L]
      linarith
    rw [Real.dist_eq, hg_eq]
    have hlip' : |interpolate₂ N aval p - interpolate₂ N aval q| ≤ lip n * dist p q := by
      simpa [lip, N] using hlip
    calc |interpolate₂ N aval p - interpolate₂ N aval q|
        ≤ lip n * dist p q := hlip'
      _ ≤ L * dist p q := mul_le_mul_of_nonneg_right hlip_le dist_nonneg
      _ < L * (ε / (L + 1)) := by
          have hpq' : dist p q < ε / (L + 1) := lt_of_lt_of_le hpq (min_le_right _ _)
          exact mul_lt_mul_of_pos_left hpq' hLpos
      _ < ε := by
          have hL1 : 0 < L + 1 := by linarith
          have hfrac : L / (L + 1) < 1 := by
            rw [div_lt_one hL1]
            linarith
          calc L * (ε / (L + 1)) = (L / (L + 1)) * ε := by field_simp
            _ < 1 * ε := mul_lt_mul_of_pos_right hfrac hε
            _ = ε := one_mul ε
  · have hn0_le : n₀ ≤ n := le_of_not_gt hnlt
    have hNale : Na ≤ n₀ := le_max_left _ _
    have hNratele : Nrate ≤ n₀ := le_max_right _ _
    have han : a n < 3 * ε / 8 := hNa n (le_trans hNale hn0_le)
    have hrate : 4 / δK ≤ (n : ℝ) := by
      have hNr : (Nrate : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_trans hNratele hn0_le)
      exact hNrate.trans hNr
    have hNbig : 2 / (N : ℝ) ≤ δK / 4 := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hNcast : (N : ℝ) = 2 * ((n : ℝ) + 1) := by
        dsimp [N]
        push_cast
        ring
      rw [hNcast]
      have h4 : (4 : ℝ) ≤ δK * ((n : ℝ) + 1) := by
        have h4' : (4 : ℝ) ≤ (n : ℝ) * δK := (div_le_iff₀ hδKpos).mp hrate
        have hle : (n : ℝ) * δK ≤ δK * ((n : ℝ) + 1) := by
          have heq : δK * ((n : ℝ) + 1) = (n : ℝ) * δK + δK := by ring
          rw [heq]
          linarith
        exact h4'.trans hle
      rw [show (2 : ℝ) / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) by field_simp]
      rw [div_le_iff₀ hn1]
      have hgoal : (1 : ℝ) ≤ δK / 4 * ((n : ℝ) + 1) := by
        rw [show δK / 4 * ((n : ℝ) + 1) = δK * ((n : ℝ) + 1) / 4 by ring]
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
        linarith
      exact hgoal
    have hfclose : ∀ x y : I, dist x y < δK →
        |(c • interpolate N (fun i => (ℓ i : ℝ))) x -
          (c • interpolate N (fun i => (ℓ i : ℝ))) y| < η := by
      intro x y hxy
      have h := hδK _ (by simpa [c, N] using hfK) x y hxy
      simpa [Real.dist_eq] using h
    have hpq_half : dist p q < δK / 2 := lt_of_lt_of_le hpq (min_le_left _ _)
    have hxcoord : dist p.1 q.1 < δK / 2 := by
      have hle : dist p.1 q.1 ≤ dist p q := by
        rw [Prod.dist_eq]
        exact le_max_left _ _
      exact lt_of_le_of_lt hle hpq_half
    have hycoord : dist p.2 q.2 < δK / 2 := by
      have hle : dist p.2 q.2 ≤ dist p q := by
        rw [Prod.dist_eq]
        exact le_max_right _ _
      exact lt_of_le_of_lt hle hpq_half
    let G : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
    let W : I × I → ℕ × ℕ → ℝ := fun r idx =>
      tent ((N : ℝ) * (r.1 : ℝ) - idx.1) * tent ((N : ℝ) * (r.2 : ℝ) - idx.2)
    let xval : ℕ × ℕ → ℝ := fun idx => aval idx.1 idx.2
    have hW0 : ∀ (r : I × I) (idx : ℕ × ℕ), idx ∈ G → 0 ≤ W r idx := by
      intro r idx _
      dsimp [W]
      exact mul_nonneg (tent_nonneg _) (tent_nonneg _)
    have hWsum : ∀ r : I × I, ∑ idx ∈ G, W r idx = 1 := by
      intro r
      simpa [G, W] using sum_interpolate₂_weights N r
    have hcorner : ∀ idx ∈ G, ∀ idx' ∈ G, W p idx ≠ 0 → W q idx' ≠ 0 →
        |xval idx - xval idx'| ≤ 4 * η + 2 * a n := by
      intro idx hidx idx' hidx' hWp hWq
      rw [Finset.mem_product] at hidx hidx'
      have hiN : idx.1 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx.1)
      have hjN : idx.2 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx.2)
      have hkN : idx'.1 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx'.1)
      have hlN : idx'.2 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx'.2)
      have hWp_parts := mul_ne_zero_iff.mp hWp
      have hWq_parts := mul_ne_zero_iff.mp hWq
      have hxgrid : dist (gridPoint N hN idx.1 hiN) (gridPoint N hN idx'.1 hkN) < δK :=
        gridPoint_dist_lt_of_tent_pair hN hiN hkN hWp_parts.1 hWq_parts.1 hδKpos hxcoord hNbig
      have hygrid : dist (gridPoint N hN idx.2 hjN) (gridPoint N hN idx'.2 hlN) < δK :=
        gridPoint_dist_lt_of_tent_pair hN hjN hlN hWp_parts.2 hWq_parts.2 hδKpos hycoord hNbig
      have h1c := coding_scaled_dist_lt_of_close hN htab hc0
        (f := c • interpolate N (fun i => (ℓ i : ℝ))) rfl hiN hkN hxgrid hfclose
      have h2c := coding_scaled_dist_lt_of_close hN htab hc0
        (f := c • interpolate N (fun i => (ℓ i : ℝ))) rfl hjN hlN hygrid hfclose
      have hxabs : |xval idx - xval idx'| =
          c * |(d idx.1 idx.2 : ℝ) - (d idx'.1 idx'.2 : ℝ)| := by
        dsimp [xval, aval]
        rw [← mul_sub, abs_mul, abs_of_nonneg hc0]
      have htri := coding_abs_dist_sub_le htab (i := idx.1) (j := idx.2)
        (i' := idx'.1) (j' := idx'.2)
      have hmul := mul_le_mul_of_nonneg_left htri hc0
      have hcE' : c * (E : ℝ) ≤ a n := by simpa [c] using hcE
      calc |xval idx - xval idx'|
          = c * |(d idx.1 idx.2 : ℝ) - (d idx'.1 idx'.2 : ℝ)| := hxabs
        _ ≤ c * ((d idx.1 idx'.1 : ℝ) + (d idx.2 idx'.2 : ℝ)) := hmul
        _ = c * (d idx.1 idx'.1 : ℝ) + c * (d idx.2 idx'.2 : ℝ) := by ring
        _ ≤ (2 * η + c * (E : ℝ)) + (2 * η + c * (E : ℝ)) := by linarith
        _ = 4 * η + 2 * (c * (E : ℝ)) := by ring
        _ ≤ 4 * η + 2 * a n := by linarith
    have hweighted := abs_weighted_sum_sub_le G (W p) (W q) xval
      (fun idx hidx => hW0 p idx hidx) (fun idx hidx => hW0 q idx hidx)
      (hWsum p) (hWsum q) hcorner
    have hrep_p : interpolate₂ N aval p = ∑ idx ∈ G, W p idx * xval idx := by
      simpa [G, W, xval] using interpolate₂_eq_weighted_sum N aval p
    have hrep_q : interpolate₂ N aval q = ∑ idx ∈ G, W q idx * xval idx := by
      simpa [G, W, xval] using interpolate₂_eq_weighted_sum N aval q
    rw [Real.dist_eq, hg_eq, hrep_p, hrep_q]
    have htight : 4 * η + 2 * a n < ε := by
      dsimp [η] at han ⊢
      linarith
    exact lt_of_le_of_lt hweighted htight

/-- Labels in a compact set and errors that tend to `0` give distances in a compact set. -/
theorem exists_isCompact_interpolate₂_mem_of_isCodingTable {K : Set C(I, ℝ)} (hK : IsCompact K)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∃ K' : Set C(I × I, ℝ), IsCompact K' ∧ ∀ (n : ℕ) (H : ℕ → ℕ) (ℓ : ℕ → ℤ) (d : ℕ → ℕ → ℕ)
      (E : ℕ), IsCodingTable (2 * (n + 1)) H ℓ d E → triangulationScale (n + 3) * E ≤ a n →
      triangulationScale (n + 3) • interpolate (2 * (n + 1)) (fun i => (ℓ i : ℝ)) ∈ K →
      triangulationScale (n + 3) • interpolate₂ (2 * (n + 1)) (fun i j => (d i j : ℝ)) ∈ K' := by
  obtain ⟨M, hMpos, hM⟩ := codingDistanceSet_bound hK ha
  let e := ContinuousMap.isometryEquivBoundedOfCompact (I × I) ℝ
  let S := codingDistanceSet K a
  let A : Set (I × I →ᵇ ℝ) := e '' S
  have hA_in : ∀ (f : I × I →ᵇ ℝ) (x : I × I), f ∈ A → f x ∈ Set.Icc (-M) M := by
    rintro f x ⟨g, hgS, rfl⟩
    have hgx : (e g) x = g x := by simp [e]
    rw [hgx]
    have hb := abs_le.mp (hM g hgS x)
    exact ⟨by linarith, hb.2⟩
  have hA_eqcont : Equicontinuous ((↑) : A → I × I → ℝ) := by
    refine UniformEquicontinuous.equicontinuous ?_
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ := codingDistanceSet_uniformModulus hK ha ε hε
    refine ⟨δ, hδpos, fun p q hpq f => ?_⟩
    rcases f with ⟨fval, hfval⟩
    rcases hfval with ⟨g, hgS, rfl⟩
    have h := hδ g hgS p q hpq
    simpa [e] using h
  have hAcompact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc A hA_in hA_eqcont
  refine ⟨e.symm '' closure A, hAcompact.image e.symm.continuous, ?_⟩
  intro n H ℓ d E htab hcE hfK
  have hmemS : triangulationScale (n + 3) •
      interpolate₂ (2 * (n + 1)) (fun i j => (d i j : ℝ)) ∈ S :=
    ⟨n, H, ℓ, d, E, htab, hcE, hfK, rfl⟩
  refine ⟨e (triangulationScale (n + 3) •
      interpolate₂ (2 * (n + 1)) (fun i j => (d i j : ℝ))), ?_, ?_⟩
  · exact subset_closure ⟨triangulationScale (n + 3) •
      interpolate₂ (2 * (n + 1)) (fun i j => (d i j : ℝ)), hmemS, rfl⟩
  · exact e.symm_apply_apply _

end BrownianMap

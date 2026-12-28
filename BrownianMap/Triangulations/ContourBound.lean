/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodingDefs
import BrownianMap.Quadrangulations.Rooted
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# The distance bound along the contour of the decorated tree

The bound on distances along the white contour of a mobile gives a bound along the contour of the
decorated tree. A corner that the mobile does not visit is replaced by the previous corner.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

/-! ## Distances between white vertices -/

section Distance

variable {m : ℕ} {L : Mobile} {b : Bool} {B : Bip m}

private theorem whiteDist_self (F : Frame L b B) (x : White L) : whiteDist F x x = 0 := by
  simp [whiteDist]

private theorem whiteDist_comm (F : Frame L b B) (x y : White L) :
    whiteDist F x y = whiteDist F y x := by
  unfold whiteDist
  rw [SimpleGraph.dist_comm]

private theorem whiteDist_triangle (F : Frame L b B) (x y z : White L) :
    whiteDist F x z ≤ whiteDist F x y + whiteDist F y z := by
  unfold whiteDist
  exact_mod_cast (connected_mapSimpleGraph B.rotation).dist_triangle

/-- Along `r` hops the label differences telescope. -/
private theorem whiteDist_le_of_hops (F : Frame L b B) (hw : WhiteBounds F) {r : ℕ}
    {x y : White L} (h : Hops L r x y) :
    whiteDist F x y ≤ 2 * r + L.label y.1 - L.label x.1 := by
  induction h with
  | nil x => simp [whiteDist_self]
  | @cons r x y z hxy _ ih =>
    have h₁ := hw.2 x y hxy
    have h₂ := whiteDist_triangle F x y z
    push_cast
    linarith

end Distance

/-! ## Real corners -/

section Corners

variable {N : ℕ} {T : DecoratedTree N} {L : Mobile} {P : White L → Prop}

/-- At a real corner the two contours have the same label. -/
private theorem height_pos (t : Trace T L P) {k : ℕ} (hk : k ≤ stopIndex N) (hr : t.real k) :
    height L (t.pos k) = T.label (T.corner k) := by
  unfold height
  rw [t.visit k hk hr, t.label]

private theorem pos_le (t : Trace T L P) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ stopIndex N)
    (hi : t.real i) (hj' : t.real j) : t.pos i ≤ t.pos j := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (t.mono i j hlt hj hi hj').le

/-- The last real corner before a position of the white contour has a label at most the height at
this position. -/
private theorem exists_real_before (t : Trace T L P) {p : ℕ} (hp : p ≤ period L) :
    ∃ k ≤ stopIndex N, t.real k ∧ t.pos k ≤ p ∧ T.label (T.corner k) ≤ height L p ∧
      ∀ k' ≤ stopIndex N, t.real k' → t.pos k' ≤ p → k' ≤ k := by
  classical
  let Q : ℕ → Prop := fun k => t.real k ∧ t.pos k ≤ p
  have hQ0 : Q 0 := ⟨t.first.1, by rw [t.first.2]; exact Nat.zero_le _⟩
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.findGreatest Q (stopIndex N) := ⟨_, rfl⟩
  have hks : k ≤ stopIndex N := hk ▸ Nat.findGreatest_le _
  have hQk : Q k := hk ▸ Nat.findGreatest_spec (P := Q) (Nat.zero_le _) hQ0
  have hmax : ∀ k' ≤ stopIndex N, t.real k' → t.pos k' ≤ p → k' ≤ k := fun k' h₁ h₂ h₃ =>
    hk ▸ Nat.le_findGreatest (P := Q) h₁ ⟨h₂, h₃⟩
  refine ⟨k, hks, hQk.1, hQk.2, ?_, hmax⟩
  rw [← height_pos t hks hQk.1]
  rcases hks.eq_or_lt with heq | hlt
  · have hpk : t.pos k = period L := by rw [heq]; exact t.last.2
    have : p = t.pos k := le_antisymm (hpk ▸ hp) hQk.2
    rw [this]
  · have hex : ∃ j, k < j ∧ j ≤ stopIndex N ∧ t.real j := ⟨_, hlt, le_rfl, t.last.1⟩
    obtain ⟨h₁, h₂, h₃⟩ := Nat.find_spec hex
    refine t.gap k (Nat.find hex) h₁ h₂ hQk.1 h₃ (fun l hl hl' hr => ?_) p hQk.2 ?_
    · exact Nat.find_min hex hl' ⟨hl, by omega, hr⟩
    · by_contra hcon
      have := hmax _ h₂ h₃ (not_lt.mp hcon)
      omega

/-- Each corner is real or follows a real corner, whose label differs by at most one and whose
vertex is at distance at most `K + 1`. -/
private theorem exists_real_near {m : ℕ} {b : Bool} {B : Bip m} (F : Frame L b B)
    (t : Trace T L P) (hw : WhiteBounds F) {K : ℕ} (hK : ∀ u : T.tree.Vertex, outdegree u ≤ K)
    {i : ℕ} (hi : i ≤ stopIndex N) :
    ∃ i', t.real i' ∧ (i' = i ∨ i' + 1 = i) ∧
      |T.label (T.corner i) - T.label (T.corner i')| ≤ 1 ∧
      whiteDist F (t.embed (T.corner i)).1 (t.embed (T.corner i')).1 ≤ K + 1 := by
  by_cases hr : t.real i
  · refine ⟨i, hr, Or.inl rfl, by simp, ?_⟩
    rw [whiteDist_self]
    positivity
  · obtain ⟨hr', hl, a, c, hac, ha, hc⟩ := t.missing i hi hr
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hr t.first.1
    refine ⟨i - 1, hr', Or.inr (by omega), hl, ?_⟩
    have h₁ := whiteDist_le_of_hops F hw ha
    have h₂ := whiteDist_le_of_hops F hw hc
    rw [whiteDist_comm F] at h₂
    have h₃ := hK (T.corner i)
    have h₄ : (a : ℤ) + c ≤ K + 1 := by exact_mod_cast hac.trans (by omega)
    linarith

/-- An arc of the contour of the tree above `a` gives an arc of the white contour above `a - 1`,
between real corners equal to the ends or just before them. -/
private theorem arc_of_arc (t : Trace T L P) {i j i' j' : ℕ} {a : ℤ} (hij : i ≤ j)
    (hj : j ≤ stopIndex N) (hi' : i' = i ∨ i' + 1 = i) (hj' : j' = j ∨ j' + 1 = j)
    (hij' : i' ≤ j') (hri : t.real i') (hrj : t.real j')
    (hli : T.label (T.corner i) - 1 ≤ T.label (T.corner i'))
    (hlj : T.label (T.corner j) - 1 ≤ T.label (T.corner j'))
    (h : Arc (fun k => T.label (T.corner k)) (stopIndex N) i j a) :
    Arc (height L) (period L) (t.pos i') (t.pos j') (a - 1) := by
  have hjs : j' ≤ stopIndex N := by omega
  have hjp : t.pos j' ≤ period L := t.last.2 ▸ pos_le t hjs le_rfl hrj t.last.1
  rcases h with h | h
  · refine Or.inl fun p hp hp' => ?_
    obtain ⟨k, hks, hkr, hkp, hkl, hmax⟩ := exists_real_before t (hp'.trans hjp)
    have hik : i' ≤ k := hmax i' (hij'.trans hjs) hri hp
    have hkj : k ≤ j' := by
      by_contra hcon
      have := t.mono j' k (not_le.mp hcon) hks hrj hkr
      omega
    refine le_trans ?_ hkl
    rcases Nat.lt_or_ge k i with hlt | hge
    · obtain rfl : k = i' := by omega
      have := h i le_rfl hij
      dsimp only at this
      linarith
    · have := h k hge (by omega)
      dsimp only at this
      linarith
  · refine Or.inr fun p hp hor => ?_
    obtain ⟨k, hks, hkr, hkp, hkl, hmax⟩ := exists_real_before t hp
    refine le_trans ?_ hkl
    rcases hor with hor | hor
    · have hki : k ≤ i' := by
        by_contra hcon
        have := t.mono i' k (not_le.mp hcon) hks hri hkr
        omega
      have := h k hks (Or.inl (by omega))
      dsimp only at this
      linarith
    · have hjk : j' ≤ k := hmax j' hjs hrj hor
      rcases Nat.lt_or_ge k j with hlt | hge
      · obtain rfl : k = j' := by omega
        have := h j hj (Or.inr le_rfl)
        dsimp only at this
        linarith
      · have := h k hks (Or.inr hge)
        dsimp only at this
        linarith

end Corners

/-- If distances between white vertices of a mobile satisfy the arc and hop bounds, then distances
along the contour of the decorated tree satisfy the arc bound, with an additional error of twice
the largest outdegree plus a constant. -/
theorem transfer {N m : ℕ} {T : DecoratedTree N} {L : Mobile} {P : White L → Prop}
    {b : Bool} {B : Bip m} (F : Frame L b B) (t : Trace T L P)
    (hw : WhiteBounds F) : Transferred F t := by
  intro K i j a hK hij hj harc
  rcases hij.eq_or_lt with rfl | hlt
  · have ha : a ≤ T.label (T.corner i) := by
      rcases harc with h | h
      · exact h i le_rfl le_rfl
      · exact h i hj (Or.inl le_rfl)
    rw [whiteDist_self]
    have hK0 : (0 : ℤ) ≤ K := Nat.cast_nonneg K
    linarith
  obtain ⟨i', hri, hi', hli, hdi⟩ := exists_real_near F t hw hK (hij.trans hj)
  obtain ⟨j', hrj, hj', hlj, hdj⟩ := exists_real_near F t hw hK hj
  have hij' : i' ≤ j' := by omega
  have hjs : j' ≤ stopIndex N := by omega
  rw [abs_le] at hli hlj
  have hmid := hw.1 (t.pos i') (t.pos j') (a - 1) (pos_le t hij' hjs hri hrj)
    (t.last.2 ▸ pos_le t hjs le_rfl hrj t.last.1)
    (arc_of_arc t hij hj hi' hj' hij' hri hrj (by linarith) (by linarith) harc)
  rw [height_pos t (hij'.trans hjs) hri, height_pos t hjs hrj, t.visit i' (hij'.trans hjs) hri,
    t.visit j' hjs hrj] at hmid
  rw [whiteDist_comm F] at hdj
  have h₁ := whiteDist_triangle F (t.embed (T.corner i)).1 (t.embed (T.corner i')).1
    (t.embed (T.corner j)).1
  have h₂ := whiteDist_triangle F (t.embed (T.corner i')).1 (t.embed (T.corner j')).1
    (t.embed (T.corner j)).1
  linarith

end

end BrownianMap.TriCoding

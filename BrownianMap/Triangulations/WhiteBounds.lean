/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodingDefs
public import BrownianMap.Triangulations.CodingFrame
public import BrownianMap.Triangulations.OrbitTransport
import Mathlib.Combinatorics.SimpleGraph.Metric
import all BGW.RandomMaps.LabelledMobileAuxBase
import all BGW.RandomMaps.LabelledMobileAuxContour
import all BGW.RandomMaps.LabelledMobileAuxInsertion

/-!
# Distances in the bipartite map along the mobile

The bipartite map coded by a mobile is the graph of the cyclic contour of the white vertices.
Following first label drops bounds the distance along an arc staying above a floor and across a
hop.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

/-! ## The periodic white contour -/

/-- The white vertex at position `k` on the periodic lift of the white contour. -/
private def liftWhite (L : Mobile) (k : ℕ) : White L :=
  white L (k % period L)

/-- The label of the periodic white contour at position `k`. -/
private def liftHeight (L : Mobile) (k : ℕ) : ℤ :=
  L.label (liftWhite L k).1

/-- Up to the period, the periodic lift agrees with `white`. -/
private theorem liftWhite_eq_white_of_le (L : Mobile) {k : ℕ}
    (hk : k ≤ period L) : liftWhite L k = white L k := by
  unfold liftWhite
  rcases lt_or_eq_of_le hk with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]
  · rw [heq, Nat.mod_self]
    exact (white_period L).symm

/-- The periodic lift is periodic. -/
private theorem liftWhite_add (L : Mobile) (k : ℕ) :
    liftWhite L (k + period L) = liftWhite L k := by
  unfold liftWhite
  rw [Nat.add_mod_right]

/-- The periodic labels are periodic. -/
private theorem liftHeight_add (L : Mobile) (k : ℕ) :
    liftHeight L (k + period L) = liftHeight L k := by
  unfold liftHeight
  rw [liftWhite_add]

/-- At indices within one period, the lift and `height` agree. -/
private theorem liftHeight_eq_height_of_le (L : Mobile) {k : ℕ}
    (hk : k ≤ period L) : liftHeight L k = height L k := by
  unfold liftHeight height
  rw [liftWhite_eq_white_of_le L hk]

/-- Every white vertex occurs in the first period of the contour. -/
private theorem exists_lt_period_white (L : Mobile) (hN : 0 < period L) (v : White L) :
    ∃ i < period L, white L i = v := by
  have hsize : 1 < L.tree.size := by unfold period at hN; omega
  obtain ⟨j, hj⟩ := whiteContourLeaf_surjective L hsize v
  refine ⟨j.val, j.2, ?_⟩
  rw [← hj]
  change white L j.val = bdgjsWhiteContourLeaf L (sourceCorner L j)
  rw [bdgjs_whiteContour_projection]
  unfold white sourceCorner
  have hper : period L = L.tree.size - 1 := rfl
  have hjlt : j.val < L.tree.size := by have := j.2; omega
  rw [dite_eq_left hjlt]

/-! ## Minimum label and first lower hit -/

/-- The least label among the white corners of one period. -/
private noncomputable def minHeight (L : Mobile) (hN : 0 < period L) : ℤ :=
  (Finset.univ.image fun i : Fin (period L) => height L i.val).min'
    ⟨height L 0, Finset.mem_image.mpr ⟨⟨0, hN⟩, Finset.mem_univ _, rfl⟩⟩

/-- The least label of the white contour is at most every corner label. -/
private theorem minHeight_le_height (L : Mobile) (hN : 0 < period L)
    (i : Fin (period L)) : minHeight L hN ≤ height L i.val :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- The least label of the white contour is attained. -/
private theorem minHeight_mem (L : Mobile) (hN : 0 < period L) :
    ∃ i : Fin (period L), height L i.val = minHeight L hN := by
  have hne : (Finset.univ.image fun i : Fin (period L) => height L i.val).Nonempty :=
    ⟨height L 0, Finset.mem_image.mpr ⟨⟨0, hN⟩, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
  exact ⟨i, hi⟩

/-- The minimum label is at most the label of every white vertex. -/
private theorem minHeight_le_label (L : Mobile) (hN : 0 < period L) (v : White L) :
    minHeight L hN ≤ L.label v.1 := by
  obtain ⟨i, hi, hwi⟩ := exists_lt_period_white L hN v
  have hle := minHeight_le_height L hN ⟨i, hi⟩
  change minHeight L hN ≤ L.label (white L i).1 at hle
  rwa [hwi] at hle

/-- The minimum label is at most every periodic lift label. -/
private theorem liftHeight_ge_minHeight (L : Mobile) (hN : 0 < period L) (k : ℕ) :
    minHeight L hN ≤ liftHeight L k :=
  minHeight_le_label L hN (liftWhite L k)

/-- Some position strictly after `k` has label at most `a - 1`. -/
private theorem exists_gt_height_le (L : Mobile) (hN : 0 < period L) (k : ℕ) {a : ℤ}
    (ha : minHeight L hN < a) : ∃ q, k < q ∧ liftHeight L q ≤ a - 1 := by
  obtain ⟨i, hi⟩ := minHeight_mem L hN
  refine ⟨i.val + (k + 1) * period L, ?_, ?_⟩
  · have h1 : (k + 1) * period L ≥ k + 1 := Nat.le_mul_of_pos_right (k + 1) hN
    omega
  · unfold liftHeight liftWhite
    have hmod : (i.val + (k + 1) * period L) % period L = i.val := by
      simp [Nat.mod_eq_of_lt i.2]
    rw [hmod]
    change height L i.val ≤ a - 1
    rw [hi]
    omega

/-- The first position after `k` with label at most `a - 1`. -/
private noncomputable def firstLower (L : Mobile) (k : ℕ) (a : ℤ) : ℕ := by
  classical
  exact if h : ∃ q, k < q ∧ liftHeight L q ≤ a - 1 then Nat.find h else k

private theorem firstLower_gt (L : Mobile) (k : ℕ) (a : ℤ)
    (hex : ∃ q, k < q ∧ liftHeight L q ≤ a - 1) :
    k < firstLower L k a := by
  unfold firstLower
  rw [dite_eq_left hex]
  exact (Nat.find_spec hex).1

private theorem firstLower_le_val (L : Mobile) (k : ℕ) (a : ℤ)
    (hex : ∃ q, k < q ∧ liftHeight L q ≤ a - 1) :
    liftHeight L (firstLower L k a) ≤ a - 1 := by
  unfold firstLower
  rw [dite_eq_left hex]
  exact (Nat.find_spec hex).2

private theorem firstLower_le_of (L : Mobile) (k : ℕ) (a : ℤ)
    (hex : ∃ q, k < q ∧ liftHeight L q ≤ a - 1) {t : ℕ} (hkt : k < t)
    (hle : liftHeight L t ≤ a - 1) : firstLower L k a ≤ t := by
  unfold firstLower
  rw [dite_eq_left hex]
  exact Nat.find_min' hex ⟨hkt, hle⟩

/-- The first lower hit between two positions on an arc above `a` is the same from both ends. -/
private theorem firstLower_eq_of_between (L : Mobile) (hN : 0 < period L) {i j : ℕ} {a : ℤ}
    (hij : i ≤ j) (ha : ∀ t, i ≤ t → t ≤ j → a ≤ liftHeight L t)
    (hm : minHeight L hN < a) : firstLower L i a = firstLower L j a := by
  have hex_i := exists_gt_height_le L hN i hm
  have hex_j := exists_gt_height_le L hN j hm
  apply le_antisymm
  · have hjgt : j < firstLower L j a := firstLower_gt L j a hex_j
    have hilt : i < firstLower L j a := lt_of_le_of_lt hij hjgt
    exact firstLower_le_of L i a hex_i hilt (firstLower_le_val L j a hex_j)
  · have higt : i < firstLower L i a := firstLower_gt L i a hex_i
    have hle_val : liftHeight L (firstLower L i a) ≤ a - 1 :=
      firstLower_le_val L i a hex_i
    have hjlt : j < firstLower L i a := by
      by_contra hnot
      have hji : firstLower L i a ≤ j := le_of_not_gt hnot
      have := ha (firstLower L i a) higt.le hji
      omega
    exact firstLower_le_of L j a hex_j hjlt hle_val

/-! ## Steps of the frame graph -/

/-- The dart of the frame at a corner joins the white vertex of this corner to its target. -/
private theorem frame_adj_of_target {m : ℕ} {L : Mobile} {b : Bool} {B : Bip m}
    (F : Frame L b B) (i : Fin (period L)) {o : Option (White L)}
    (ho : F.vertex.symm (src B (B.rotation.edge (F.dart i).1)) = o) :
    (mapSimpleGraph B.rotation).Adj (F.vertex (some (white L i.val))) (F.vertex o) := by
  refine ⟨(F.dart i).1, F.start i, ?_⟩
  have h := congrArg F.vertex ho
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- When `k` is not minimal, the frame gives an edge to the first lower corner. -/
private theorem frame_step {m : ℕ} {L : Mobile} {b : Bool} {B : Bip m}
    (F : Frame L b B) (k : ℕ) (hk : minHeight L F.pos < liftHeight L k) :
    ∃ l : ℕ, k < l ∧ l ≤ k + period L ∧
      liftHeight L l = liftHeight L k - 1 ∧
      (∀ t, t < l - k → liftHeight L k ≤ liftHeight L (k + t)) ∧
      (mapSimpleGraph B.rotation).Adj (F.vertex (some (liftWhite L k)))
        (F.vertex (some (liftWhite L l))) := by
  let N := period L
  let p : Fin N := ⟨k % N, Nat.mod_lt _ F.pos⟩
  let d := (F.dart p).1
  cases hval : F.vertex.symm (src B (B.rotation.edge d)) with
  | none =>
    exfalso
    have htgt : IsCyclicTarget (white L) N (fun u => L.label u.1) p.val none := by
      rw [← hval]
      exact F.finish p
    change ∀ v : White L, L.label (white L p.val).1 ≤ L.label v.1 at htgt
    obtain ⟨i0, hi0⟩ := minHeight_mem L F.pos
    let v0 : White L := liftWhite L i0.val
    have hv0 : L.label v0.1 = minHeight L F.pos := by
      unfold v0
      rw [liftWhite_eq_white_of_le L i0.2.le]
      exact hi0
    have hle : L.label (white L p.val).1 ≤ L.label v0.1 := htgt v0
    change liftHeight L k ≤ L.label v0.1 at hle
    rw [hv0] at hle
    omega
  | some v =>
    have htgt : IsCyclicTarget (white L) N (fun u => L.label u.1) p.val (some v) := by
      rw [← hval]
      exact F.finish p
    obtain ⟨mm, hmm, hcm, hlab, hmin⟩ := htgt
    have hmm' := Finset.mem_Icc.mp hmm
    set l := k + mm
    have hkl : k < l := by omega
    have hlN : l ≤ k + N := by omega
    have hv : liftWhite L l = v := by
      unfold liftWhite
      rw [← Nat.mod_add_mod]
      exact hcm
    have hlab' : liftHeight L l = liftHeight L k - 1 := by
      unfold liftHeight
      rw [hv]
      change L.label v.1 = L.label (white L p.val).1 - 1
      exact hlab
    have hmin' : ∀ t, t < l - k → liftHeight L k ≤ liftHeight L (k + t) := by
      intro t ht
      have ht' : t < mm := by omega
      have h := hmin t ht'
      change L.label (white L p.val).1 ≤ L.label (white L ((p.val + t) % N)).1 at h
      have hmod : (p.val + t) % N = (k + t) % N := by
        unfold p
        rw [Nat.mod_add_mod]
      change L.label (white L p.val).1 ≤ L.label (white L ((k + t) % N)).1
      rw [← hmod]
      exact h
    have ho : F.vertex.symm (src B (B.rotation.edge d)) = some (liftWhite L l) := by
      rw [hval, hv]
    have hadj := frame_adj_of_target F p ho
    refine ⟨l, hkl, hlN, hlab', hmin', ?_⟩
    simpa [liftWhite] using hadj

/-! ## Walks along first drops -/

/-- A walk from `k` to the first lower hit `a - 1`. -/
private theorem exists_walk_firstLower {m : ℕ} {L : Mobile} {b : Bool} {B : Bip m}
    (F : Frame L b B) (k : ℕ) {a : ℤ}
    (hm : minHeight L F.pos < a) (hle : a ≤ liftHeight L k) :
    ∃ w : (mapSimpleGraph B.rotation).Walk
        (F.vertex (some (liftWhite L k)))
        (F.vertex (some (liftWhite L (firstLower L k a)))),
      w.length = (liftHeight L k - a).toNat + 1 := by
  let P : ℕ → Prop := fun n =>
    ∀ k, (liftHeight L k - a).toNat = n → a ≤ liftHeight L k →
      ∃ w : (mapSimpleGraph B.rotation).Walk
          (F.vertex (some (liftWhite L k)))
          (F.vertex (some (liftWhite L (firstLower L k a)))),
        w.length = n + 1
  have hmain : P (liftHeight L k - a).toNat := by
    induction (liftHeight L k - a).toNat using Nat.strong_induction_on with
    | h n ih =>
    intro k hk hle
    by_cases hge : liftHeight L k = a
    · have hnk : n = 0 := by
        rw [← hk, hge, sub_self, Int.toNat_zero]
      subst hnk
      have hmk : minHeight L F.pos < liftHeight L k := by omega
      obtain ⟨l, hkl, -, hlab, hmin, hadj⟩ := frame_step F k hmk
      have hex := exists_gt_height_le L F.pos k hm
      have hfl_val := firstLower_le_val L k a hex
      have hfl_gt := firstLower_gt L k a hex
      have heq : firstLower L k a = l := by
        apply le_antisymm
        · exact firstLower_le_of L k a hex hkl (by rw [hlab, hge])
        · by_contra hnot
          have hlt : firstLower L k a < l := lt_of_not_ge hnot
          have hsub : firstLower L k a - k < l - k := by omega
          have hmin' := hmin (firstLower L k a - k) hsub
          have hkadd : k + (firstLower L k a - k) = firstLower L k a := by omega
          rw [hkadd] at hmin'
          omega
      refine ⟨hadj.toWalk.copy rfl
        (congrArg (fun q => F.vertex (some (liftWhite L q))) heq.symm), ?_⟩
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Adj.length_toWalk]
    · have hgt : liftHeight L k > a := by omega
      have hmk : minHeight L F.pos < liftHeight L k := by omega
      obtain ⟨l, hkl, -, hlab, hmin, hadj⟩ := frame_step F k hmk
      have hle_l : a ≤ liftHeight L l := by omega
      have hfl_eq : firstLower L l a = firstLower L k a := by
        symm
        exact firstLower_eq_of_between L F.pos hkl.le (by
          intro t hkt htl
          by_cases htl' : t = l
          · rw [htl']; exact hle_l
          · have hlt : t - k < l - k := by omega
            have h := hmin (t - k) hlt
            have hkadd : k + (t - k) = t := by omega
            rw [hkadd] at h
            exact le_trans hle h) hm
      have h1 : ((liftHeight L k - a).toNat : ℤ) = liftHeight L k - a :=
        Int.toNat_of_nonneg (by omega)
      have h2 : ((liftHeight L l - a).toNat : ℤ) = liftHeight L l - a :=
        Int.toNat_of_nonneg (by omega)
      have h3 : (n : ℤ) = liftHeight L k - a := by rw [← hk]; exact h1
      have hn1 : 1 ≤ n := by
        have hpos : (0 : ℤ) < (n : ℤ) := by rw [h3]; omega
        omega
      have h4 : ((liftHeight L l - a).toNat : ℤ) = ((n - 1 : ℕ) : ℤ) := by
        rw [h2, hlab]
        have h5 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
          rw [Nat.cast_sub hn1]
          simp
        rw [h5, h3]
        omega
      have hn'_eq : (liftHeight L l - a).toNat = n - 1 := by exact_mod_cast h4
      have hnlt : (liftHeight L l - a).toNat < n := by rw [hn'_eq]; omega
      obtain ⟨w, hw⟩ := ih (liftHeight L l - a).toNat hnlt l rfl hle_l
      let hw' : (mapSimpleGraph B.rotation).Walk
          (F.vertex (some (liftWhite L l)))
          (F.vertex (some (liftWhite L (firstLower L k a)))) :=
        w.copy rfl (congrArg (fun q => F.vertex (some (liftWhite L q))) hfl_eq)
      have hlen' : hw'.length = (liftHeight L l - a).toNat + 1 := by
        dsimp only [hw']
        rw [SimpleGraph.Walk.length_copy]
        exact hw
      refine ⟨SimpleGraph.Walk.cons hadj hw', ?_⟩
      rw [SimpleGraph.Walk.length_cons, hlen', hn'_eq]
      omega
  exact hmain k rfl hle

/-- A walk from `k` to the marked point. -/
private theorem exists_walk_point {m : ℕ} {L : Mobile} {b : Bool} {B : Bip m}
    (F : Frame L b B) (k : ℕ) :
    ∃ w : (mapSimpleGraph B.rotation).Walk
        (F.vertex (some (liftWhite L k))) B.point,
      w.length = (liftHeight L k - minHeight L F.pos).toNat + 1 := by
  let m0 := minHeight L F.pos
  let P : ℕ → Prop := fun n =>
    ∀ k, (liftHeight L k - m0).toNat = n →
      ∃ w : (mapSimpleGraph B.rotation).Walk
          (F.vertex (some (liftWhite L k))) B.point,
        w.length = n + 1
  have hmain : P (liftHeight L k - m0).toNat := by
    induction (liftHeight L k - m0).toNat using Nat.strong_induction_on with
    | h n ih =>
    intro k hk
    by_cases hbase : liftHeight L k = m0
    · have hnk : n = 0 := by
        rw [← hk, hbase, sub_self, Int.toNat_zero]
      subst hnk
      let p : Fin (period L) := ⟨k % period L, Nat.mod_lt _ F.pos⟩
      have hnone : IsCyclicTarget (white L) (period L) (fun u => L.label u.1) p.val none := by
        intro v
        change liftHeight L k ≤ L.label v.1
        rw [hbase]
        exact minHeight_le_label L F.pos v
      have hfin := F.finish p
      have huniq := hfin.unique hnone
      have hsrc : src B (B.rotation.edge (F.dart p).1) = B.point := by
        have h := congrArg F.vertex huniq
        rw [Equiv.apply_symm_apply, F.point] at h
        exact h
      have hstart : src B (F.dart p).1 = F.vertex (some (liftWhite L k)) := by
        simpa [p, liftWhite] using F.start p
      have hadj : (mapSimpleGraph B.rotation).Adj
          (F.vertex (some (liftWhite L k))) B.point :=
        ⟨(F.dart p).1, hstart, hsrc⟩
      exact ⟨hadj.toWalk, by simp⟩
    · have hgt : liftHeight L k > m0 := by
        have hge := liftHeight_ge_minHeight L F.pos k
        omega
      have hnpos : 0 < n := by
        have h1 : ((liftHeight L k - m0).toNat : ℤ) = liftHeight L k - m0 :=
          Int.toNat_of_nonneg (by
            have hge := liftHeight_ge_minHeight L F.pos k
            omega)
        have : (0 : ℤ) < (n : ℤ) := by rw [← hk]; rw [h1]; omega
        omega
      obtain ⟨l, hkl, -, hlab, -, hadj⟩ := frame_step F k hgt
      have disj : m0 ≤ liftHeight L l := by
        have hge := liftHeight_ge_minHeight L F.pos l
        exact hge
      have h1 : ((liftHeight L k - m0).toNat : ℤ) = liftHeight L k - m0 :=
        Int.toNat_of_nonneg (by
          have hge := liftHeight_ge_minHeight L F.pos k
          omega)
      have h2 : ((liftHeight L l - m0).toNat : ℤ) = liftHeight L l - m0 :=
        Int.toNat_of_nonneg (by omega)
      have h3 : (n : ℤ) = liftHeight L k - m0 := by rw [← hk]; exact h1
      have h4 : ((liftHeight L l - m0).toNat : ℤ) = ((n - 1 : ℕ) : ℤ) := by
        rw [h2, hlab]
        have h5 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
          rw [Nat.cast_sub hnpos]
          simp
        rw [h5, h3]
        omega
      have hn'_eq : (liftHeight L l - m0).toNat = n - 1 := by exact_mod_cast h4
      have hnlt : (liftHeight L l - m0).toNat < n := by rw [hn'_eq]; omega
      obtain ⟨w, hw⟩ := ih (liftHeight L l - m0).toNat hnlt l rfl
      refine ⟨SimpleGraph.Walk.cons hadj w, ?_⟩
      rw [SimpleGraph.Walk.length_cons, hw, hn'_eq]
      omega
  exact hmain k rfl

/-! ## The arc bound on the periodic lift -/

/-- The contour distance bound along an arc of the periodic lift. -/
private theorem lift_arc_bound {m : ℕ} {L : Mobile} {b : Bool} {B : Bip m}
    (F : Frame L b B) (i j : ℕ) (a : ℤ) (hij : i ≤ j)
    (ha : ∀ t, i ≤ t → t ≤ j → a ≤ liftHeight L t) :
    ((mapSimpleGraph B.rotation).dist (F.vertex (some (liftWhite L i)))
      (F.vertex (some (liftWhite L j))) : ℤ) ≤
      liftHeight L i + liftHeight L j - 2 * a + 2 := by
  let m0 := minHeight L F.pos
  have hbound : ∀ a, m0 ≤ a → (∀ t, i ≤ t → t ≤ j → a ≤ liftHeight L t) →
      ((mapSimpleGraph B.rotation).dist (F.vertex (some (liftWhite L i)))
        (F.vertex (some (liftWhite L j))) : ℤ) ≤
        liftHeight L i + liftHeight L j - 2 * a + 2 := by
    intro a hma ha
    rcases lt_or_eq_of_le hma with hlt | heq
    · have hi_le : a ≤ liftHeight L i := ha i le_rfl hij
      have hj_le : a ≤ liftHeight L j := ha j hij le_rfl
      have hfl := firstLower_eq_of_between L F.pos hij ha hlt
      obtain ⟨wi, hwi⟩ := exists_walk_firstLower F i hlt hi_le
      obtain ⟨wj, hwj⟩ := exists_walk_firstLower F j hlt hj_le
      have hq : (fun q => F.vertex (some (liftWhite L q))) (firstLower L j a) =
          (fun q => F.vertex (some (liftWhite L q))) (firstLower L i a) :=
        congrArg (fun q => F.vertex (some (liftWhite L q))) hfl.symm
      let w2 : (mapSimpleGraph B.rotation).Walk
          (F.vertex (some (liftWhite L i)))
          (F.vertex (some (liftWhite L j))) :=
        wi.append (wj.reverse.copy hq rfl)
      have hdist : ((mapSimpleGraph B.rotation).dist
          (F.vertex (some (liftWhite L i)))
          (F.vertex (some (liftWhite L j))) : ℤ) ≤ (w2.length : ℤ) := by
        exact_mod_cast SimpleGraph.dist_le w2
      have hw2 : w2.length = ((liftHeight L i - a).toNat + 1) +
          ((liftHeight L j - a).toNat + 1) := by
        dsimp only [w2]
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
          SimpleGraph.Walk.length_reverse, hwi, hwj]
      rw [hw2] at hdist
      have hcast_i : (((liftHeight L i - a).toNat : ℕ) : ℤ) = liftHeight L i - a :=
        Int.toNat_of_nonneg (by omega)
      have hcast_j : (((liftHeight L j - a).toNat : ℕ) : ℤ) = liftHeight L j - a :=
        Int.toNat_of_nonneg (by omega)
      push_cast at hdist
      rw [hcast_i, hcast_j] at hdist
      omega
    · obtain ⟨wi, hwi⟩ := exists_walk_point F i
      obtain ⟨wj, hwj⟩ := exists_walk_point F j
      let w2 : (mapSimpleGraph B.rotation).Walk
          (F.vertex (some (liftWhite L i)))
          (F.vertex (some (liftWhite L j))) := wi.append wj.reverse
      have hdist : ((mapSimpleGraph B.rotation).dist
          (F.vertex (some (liftWhite L i)))
          (F.vertex (some (liftWhite L j))) : ℤ) ≤ (w2.length : ℤ) := by
        exact_mod_cast SimpleGraph.dist_le w2
      have hw2 : w2.length = ((liftHeight L i - m0).toNat + 1) +
          ((liftHeight L j - m0).toNat + 1) := by
        dsimp only [w2]
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hwi, hwj]
      rw [hw2] at hdist
      have hcast_i : (((liftHeight L i - m0).toNat : ℕ) : ℤ) = liftHeight L i - m0 :=
        Int.toNat_of_nonneg (by have := ha i le_rfl hij; omega)
      have hcast_j : (((liftHeight L j - m0).toNat : ℕ) : ℤ) = liftHeight L j - m0 :=
        Int.toNat_of_nonneg (by have := ha j hij le_rfl; omega)
      push_cast at hdist
      rw [hcast_i, hcast_j] at hdist
      rw [heq] at hdist
      omega
  by_cases hlt : a < m0
  · have h := hbound m0 le_rfl (fun t _ _ => liftHeight_ge_minHeight L F.pos t)
    omega
  · exact hbound a (le_of_not_gt hlt) ha

/-! ## The two distance bounds -/

/-- Along an arc of the white contour staying above a floor `a`, the distance in the bipartite map
is at most `height i + height j - 2 a + 2`; across a hop it is at most
`2 + label y - label x`. -/
theorem whiteBounds {m : ℕ} {L : Mobile} {b : Bool} {B : Bip m} (F : Frame L b B) :
    WhiteBounds F := by
  have hN : 0 < period L := F.pos
  have arc_part : ∀ i j a, i ≤ j → j ≤ period L → Arc (height L) (period L) i j a →
      whiteDist F (white L i) (white L j) ≤ height L i + height L j - 2 * a + 2 := by
    intro i j a hij hjN hArc
    rcases hArc with hforward | hcomp
    · have hlift_arc : ∀ t, i ≤ t → t ≤ j → a ≤ liftHeight L t := by
        intro t hit htj
        have h := hforward t hit htj
        rwa [liftHeight_eq_height_of_le L (le_trans htj hjN)]
      have h := lift_arc_bound F i j a hij hlift_arc
      have hiN : i ≤ period L := le_trans hij hjN
      rw [liftWhite_eq_white_of_le L hiN, liftWhite_eq_white_of_le L hjN,
        liftHeight_eq_height_of_le L hiN, liftHeight_eq_height_of_le L hjN] at h
      exact h
    · have hlift_arc : ∀ t, j ≤ t → t ≤ i + period L → a ≤ liftHeight L t := by
        intro t hjt hti
        by_cases htN : t ≤ period L
        · have hcon := hcomp t htN (Or.inr hjt)
          rwa [liftHeight_eq_height_of_le L htN]
        · have hgt : period L < t := lt_of_not_ge htN
          set k := t - period L
          have hk_le_i : k ≤ i := by omega
          have hk_le_N : k ≤ period L := le_trans hk_le_i (le_trans hij hjN)
          have hcon := hcomp k hk_le_N (Or.inl hk_le_i)
          have hlift : liftHeight L t = liftHeight L k := by
            have ht_eq : t = k + period L := by omega
            rw [ht_eq, liftHeight_add]
          rw [hlift, liftHeight_eq_height_of_le L hk_le_N]
          exact hcon
      have hji : j ≤ i + period L := le_trans hjN (Nat.le_add_left (period L) i)
      have h := lift_arc_bound F j (i + period L) a hji hlift_arc
      have hiN : i ≤ period L := le_trans hij hjN
      have hwi' : liftWhite L (i + period L) = white L i := by
        rw [liftWhite_add, liftWhite_eq_white_of_le L hiN]
      have hhi' : liftHeight L (i + period L) = height L i := by
        rw [liftHeight_add, liftHeight_eq_height_of_le L hiN]
      rw [liftWhite_eq_white_of_le L hjN, hwi',
        liftHeight_eq_height_of_le L hjN, hhi'] at h
      rw [SimpleGraph.dist_comm] at h
      have h' : whiteDist F (white L i) (white L j) ≤ height L i + height L j - 2 * a + 2 := by
        unfold whiteDist
        omega
      exact h'
  refine ⟨arc_part, ?_⟩
  intro x y hhop
  obtain ⟨p, q, hpq, hqN, hxp, hyq, hhop_le⟩ := hhop
  rw [← hxp, ← hyq]
  by_cases hlt : height L q < height L p
  · have hdrop : height L q = height L p - 1 := by
      set t := q - 1
      have hpq_le : p ≤ t := by omega
      have htq : t < q := by omega
      have htN : t < period L := by omega
      have hpt : height L p ≤ height L t := hhop_le t hpq_le htq
      have hstep := height_step L htN
      have hq_eq : t + 1 = q := by omega
      rw [hq_eq] at hstep
      omega
    let P : Fin (period L) := ⟨p, by omega⟩
    have hcyc : IsCyclicTarget (white L) (period L) (fun u => L.label u.1) P.val
        (some (white L q)) := by
      refine ⟨q - p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_, ?_⟩
      · have hsum : p + (q - p) = q := by omega
        rw [hsum]
        exact liftWhite_eq_white_of_le L hqN
      · change height L q = height L p - 1
        exact hdrop
      · intro k hk
        have hkq : p + k < q := by omega
        have hkN : p + k < period L := by omega
        change height L p ≤ height L ((p + k) % period L)
        rw [Nat.mod_eq_of_lt hkN]
        exact hhop_le (p + k) (by omega) hkq
    have hfin := F.finish P
    have huniq := hfin.unique hcyc
    have ho : F.vertex.symm (src B (B.rotation.edge (F.dart P).1)) =
        some (white L q) := huniq
    have hadj := frame_adj_of_target F P ho
    have hdist : whiteDist F (white L p) (white L q) = 1 := by
      unfold whiteDist
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
      norm_num
    rw [hdist]
    change (1 : ℤ) ≤ 2 + height L q - height L p
    omega
  · have hge : height L p ≤ height L q := le_of_not_gt hlt
    have hArc : Arc (height L) (period L) p q (height L p) := by
      apply Or.inl
      intro k hpk hkq
      by_cases hkq_eq : k = q
      · rw [hkq_eq]; exact hge
      · exact hhop_le k hpk (lt_of_le_of_ne hkq hkq_eq)
    have h := arc_part p q (height L p) hpq.le hqN hArc
    change whiteDist F (white L p) (white L q) ≤ 2 + height L q - height L p
    omega

end

end BrownianMap.TriCoding

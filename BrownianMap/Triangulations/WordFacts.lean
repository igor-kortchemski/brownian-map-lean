/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.WordDefs

/-!
# Properties of the common word

Facts about the word read from a stem: equal endpoint visits, the correspondence between addresses
in the decorated tree and the mobile, the gap inequality and the circuit around a missing visit.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

private theorem stem_word_ne_nil (s : Stem) :
    ∀ z u a k, (s.word z u a k) ≠ [] := by
  intro z u a k
  cases s <;> simp [Stem.word]

private theorem stem_word_first (s : Stem) :
    ∀ z u a k, ∃ rest, s.word z u a k = .orig u (a ++ s.last) z :: rest := by
  intro z u a k
  cases s with
  | stop => exact ⟨[], by simp [Stem.word, Stem.last]⟩
  | more x g r =>
      refine ⟨g.word z (z + if x then 1 else 0) u (a ++ [0]) k ++
        r.word z u (a ++ [1]) (k + g.leaves), ?_⟩
      rfl

private theorem stem_word_last (s : Stem) :
    ∀ z u a k, (s.word z u a k).getLast? = some (.orig u (a ++ s.last) z) := by
  intro z u a k
  cases s with
  | stop =>
      simp [Stem.word, Stem.last]
  | more x g r =>
      have hr := stem_word_ne_nil r z u (a ++ [1]) (k + g.leaves)
      have hlast : (g.word z (z + if x then 1 else 0) u (a ++ [0]) k ++
          r.word z u (a ++ [1]) (k + g.leaves)).getLast? =
          some (.orig u ((a ++ [1]) ++ r.last) z) := by
        rw [List.getLast?_append_of_ne_nil _ hr]
        exact stem_word_last r z u (a ++ [1]) (k + g.leaves)
      rw [Stem.word, List.getLast?_cons_of_ne_nil]
      · simpa [Stem.last, List.append_assoc] using hlast
      · exact List.append_ne_nil_of_right_ne_nil _ hr

private theorem stem_last_zero_not_mem (s : Stem) : 0 ∉ s.last := by
  cases s with
  | stop => simp [Stem.last]
  | more _ _ r => simp [Stem.last, stem_last_zero_not_mem r]

/-- A group tree has at least one leaf. -/
theorem Branch.leaves_pos (b : Branch) : 0 < b.leaves := by
  cases b with
  | tip _ _ => simp [Branch.leaves]
  | fork g h => simp [Branch.leaves, Branch.leaves_pos g, Branch.leaves_pos h]

private def Branch.firstDown : Branch → Bool
  | .tip down _ => down
  | .fork g _ => g.firstDown

private def Branch.lastDown : Branch → Bool
  | .tip down _ => down
  | .fork _ h => h.lastDown

private theorem branch_word_first_orig (b : Branch) :
    ∀ z y u a k, ∃ (pre post : List Letter) (a' : List ℕ),
      b.word z y u a k =
        pre ++ .orig (u ++ [k]) a' (y - if b.firstDown then 1 else 0) :: post ∧
      ∀ l ∈ pre, ¬ l.IsOrig := by
  intro z y u a k
  cases b with
  | tip down s =>
      obtain ⟨rest, hrest⟩ := stem_word_first s (y - if down then 1 else 0) (u ++ [k])
        (a ++ [0]) 0
      refine ⟨[.mid (a ++ [1]) y], rest ++ [.mid (a ++ [1]) y],
        ((a ++ [0]) ++ s.last), ?_, ?_⟩
      · rw [Branch.word, hrest]
        simp only [List.cons_append, List.append_assoc]
        rfl
      · intro l hl
        simp at hl
        subst l
        simp [Letter.IsOrig]
  | fork g h =>
      obtain ⟨pre, post, a', hword, hpre⟩ := branch_word_first_orig g z y u (a ++ [0]) k
      refine ⟨.mid (a ++ [2]) y :: pre,
        post ++ .miss u z :: (h.word z y u (a ++ [1]) (k + g.leaves) ++
          [.mid (a ++ [2]) y]), a', ?_, ?_⟩
      · rw [Branch.word, hword]
        simp only [List.cons_append, List.append_assoc]
        rfl
      · intro l hl
        simp only [List.mem_cons] at hl
        rcases hl with rfl | hl
        · simp [Letter.IsOrig]
        · exact hpre l hl

private theorem branch_word_last_orig (b : Branch) :
    ∀ z y u a k, ∃ (pre post : List Letter) (a' : List ℕ),
      b.word z y u a k =
        pre ++ .orig (u ++ [k + b.leaves - 1]) a'
          (y - if b.lastDown then 1 else 0) :: post ∧
      ∀ l ∈ post, ∃ b' x, l = .mid b' x := by
  intro z y u a k
  cases b with
  | tip down s =>
      have hlast := stem_word_last s (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0
      obtain ⟨q, hq⟩ := List.getLast?_eq_some_iff.mp hlast
      refine ⟨.mid (a ++ [1]) y :: q, [.mid (a ++ [1]) y],
        ((a ++ [0]) ++ s.last), ?_, ?_⟩
      · rw [Branch.word, hq]
        simp only [Branch.leaves, List.cons_append, List.append_assoc]
        rfl
      · intro l hl
        simp at hl
        subst l
        exact ⟨a ++ [1], y, rfl⟩
  | fork g h =>
      obtain ⟨pre, post, a', hword, hpost⟩ :=
        branch_word_last_orig h z y u (a ++ [1]) (k + g.leaves)
      refine ⟨.mid (a ++ [2]) y :: (g.word z y u (a ++ [0]) k ++
          .miss u z :: pre), post ++ [.mid (a ++ [2]) y], a', ?_, ?_⟩
      · have hle : 1 ≤ h.leaves := Branch.leaves_pos h
        have hidx : k + (g.leaves + h.leaves) - 1 =
            k + g.leaves + h.leaves - 1 := by omega
        rw [Branch.word, hword]
        simp only [Branch.leaves, List.cons_append, List.append_assoc]
        rw [← hidx]
        rfl
      · intro l hl
        simp only [List.mem_append, List.mem_singleton] at hl
        rcases hl with hl | rfl
        · exact hpost l hl
        · exact ⟨a ++ [2], y, rfl⟩

mutual
private def stemMob : Stem → List ℕ → Option (List ℕ)
  | .stop, [] => some []
  | .stop, _ :: _ => none
  | .more _ _ r, [] => some (1 :: r.last)
  | .more _ g r, k :: rest =>
      if k < g.leaves then
        (branchMob g (k :: rest)).map (List.cons 0)
      else
        (stemMob r ((k - g.leaves) :: rest)).map (List.cons 1)

private def branchMob : Branch → List ℕ → Option (List ℕ)
  | .tip _ s, 0 :: rest => (stemMob s rest).map (List.cons 0)
  | .tip _ _, _ => none
  | .fork _ _, [] => none
  | .fork g h, k :: rest =>
      if k < g.leaves then
        (branchMob g (k :: rest)).map (List.cons 0)
      else
        (branchMob h ((k - g.leaves) :: rest)).map (List.cons 1)
end

mutual
private theorem stemMob_cons_mem_zero (s : Stem) :
    ∀ k rest m, stemMob s (k :: rest) = some m → 0 ∈ m := by
  intro k rest m h
  cases s with
  | stop => simp [stemMob] at h
  | more x g r =>
      rw [stemMob] at h
      by_cases hk : k < g.leaves
      · simp only [hk, ↓reduceIte] at h
        cases hb : branchMob g (k :: rest) with
        | none => rw [hb] at h; simp at h
        | some m' =>
            rw [hb] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst m
            exact List.mem_cons_of_mem 0 (branchMob_mem_zero g (k :: rest) m' hb)
      · simp only [hk, ↓reduceIte] at h
        cases hr : stemMob r ((k - g.leaves) :: rest) with
        | none => rw [hr] at h; simp at h
        | some m' =>
            rw [hr] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst m
            exact List.mem_cons_of_mem 1
              (stemMob_cons_mem_zero r (k - g.leaves) rest m' hr)

private theorem branchMob_mem_zero (b : Branch) :
    ∀ xs m, branchMob b xs = some m → 0 ∈ m := by
  intro xs m hbm
  cases b with
  | tip down s =>
      cases xs with
      | nil => simp [branchMob] at hbm
      | cons k rest =>
          cases k with
          | zero =>
              rw [branchMob] at hbm
              cases hs : stemMob s rest with
              | none => rw [hs] at hbm; simp at hbm
              | some m' =>
                  rw [hs] at hbm
                  simp only [Option.map_some, Option.some.injEq] at hbm
                  subst m
                  exact List.mem_cons_self
          | succ k => simp [branchMob] at hbm
  | fork g h =>
      cases xs with
      | nil => simp [branchMob] at hbm
      | cons k rest =>
          rw [branchMob] at hbm
          by_cases hk : k < g.leaves
          · simp only [hk, ↓reduceIte] at hbm
            cases hg : branchMob g (k :: rest) with
            | none => rw [hg] at hbm; simp at hbm
            | some m' =>
                rw [hg] at hbm
                simp only [Option.map_some, Option.some.injEq] at hbm
                subst m
                exact List.mem_cons_of_mem 0 (branchMob_mem_zero g (k :: rest) m' hg)
          · simp only [hk, ↓reduceIte] at hbm
            cases hh : branchMob h ((k - g.leaves) :: rest) with
            | none => rw [hh] at hbm; simp at hbm
            | some m' =>
                rw [hh] at hbm
                simp only [Option.map_some, Option.some.injEq] at hbm
                subst m
                exact List.mem_cons_of_mem 1
                  (branchMob_mem_zero h ((k - g.leaves) :: rest) m' hh)
end

private theorem stemMob_ne_last (s : Stem) {k rest m}
    (h : stemMob s (k :: rest) = some m) : m ≠ s.last := by
  intro hm
  have h0 := stemMob_cons_mem_zero s k rest m h
  rw [hm] at h0
  exact stem_last_zero_not_mem s h0

mutual
private theorem stemMob_inj (s : Stem) :
    ∀ {d d' m}, stemMob s d = some m → stemMob s d' = some m → d = d' := by
  intro d d' m hd hd'
  cases s with
  | stop =>
      cases d <;> cases d' <;> simp [stemMob] at hd hd' ⊢
  | more x g r =>
      cases d with
      | nil =>
          cases d' with
          | nil => rfl
          | cons k' rest' =>
              simp only [stemMob, Option.some.injEq] at hd
              subst m
              have hm := stemMob_ne_last (.more x g r) (k := k') (rest := rest')
                (by simpa [stemMob] using hd')
              exact (hm rfl).elim
      | cons k rest =>
          cases d' with
          | nil =>
              simp only [stemMob, Option.some.injEq] at hd'
              subst m
              have hm := stemMob_ne_last (.more x g r) (k := k) (rest := rest)
                (by simpa [stemMob] using hd)
              exact (hm rfl).elim
          | cons k' rest' =>
              rw [stemMob] at hd hd'
              by_cases hk : k < g.leaves
              · by_cases hk' : k' < g.leaves
                · simp only [hk, hk', ↓reduceIte] at hd hd'
                  cases hg : branchMob g (k :: rest) with
                  | none => rw [hg] at hd; simp at hd
                  | some m' =>
                      cases hg' : branchMob g (k' :: rest') with
                      | none => rw [hg'] at hd'; simp at hd'
                      | some m'' =>
                          rw [hg] at hd; rw [hg'] at hd'
                          simp only [Option.map_some, Option.some.injEq] at hd hd'
                          have hmm : m' = m'' := by
                            simpa using (hd.trans hd'.symm)
                          subst m''
                          exact branchMob_inj g hg hg'
                · simp only [hk, hk', ↓reduceIte] at hd hd'
                  cases hg : branchMob g (k :: rest) with
                  | none => rw [hg] at hd; simp at hd
                  | some m' =>
                      cases hr : stemMob r ((k' - g.leaves) :: rest') with
                      | none => simp [hr] at hd'
                      | some m'' =>
                          rw [hg] at hd; rw [hr] at hd'
                          simp only [Option.map_some, Option.some.injEq] at hd hd'
                          have hc : (0 :: m') = (1 :: m'') := hd.trans hd'.symm
                          simp at hc
              · by_cases hk' : k' < g.leaves
                · simp only [hk, hk', ↓reduceIte] at hd hd'
                  cases hg' : branchMob g (k' :: rest') with
                  | none => rw [hg'] at hd'; simp at hd'
                  | some m'' =>
                      cases hr : stemMob r ((k - g.leaves) :: rest) with
                      | none => simp [hr] at hd
                      | some m' =>
                          rw [hr] at hd; rw [hg'] at hd'
                          simp only [Option.map_some, Option.some.injEq] at hd hd'
                          have hc : (1 :: m') = (0 :: m'') := hd.trans hd'.symm
                          simp at hc
                · simp only [hk, hk', ↓reduceIte] at hd hd'
                  cases hr : stemMob r ((k - g.leaves) :: rest) with
                  | none => simp [hr] at hd
                  | some m' =>
                      cases hr' : stemMob r ((k' - g.leaves) :: rest') with
                      | none => simp [hr'] at hd'
                      | some m'' =>
                          rw [hr] at hd; rw [hr'] at hd'
                          simp only [Option.map_some, Option.some.injEq] at hd hd'
                          have hmm : m' = m'' := by
                            simpa using (hd.trans hd'.symm)
                          subst m''
                          have hlist := stemMob_inj r hr hr'
                          have hhead : k - g.leaves = k' - g.leaves :=
                            (List.cons.inj hlist).1
                          have htail : rest = rest' := (List.cons.inj hlist).2
                          have hkk : k = k' := by omega
                          subst hkk
                          subst htail
                          rfl

private theorem branchMob_inj (b : Branch) :
    ∀ {xs xs' m}, branchMob b xs = some m → branchMob b xs' = some m → xs = xs' := by
  intro xs xs' m hd hd'
  cases b with
  | tip down s =>
      cases xs with
      | nil => simp [branchMob] at hd
      | cons k rest =>
          cases xs' with
          | nil => simp [branchMob] at hd'
          | cons k' rest' =>
              cases k with
              | zero =>
                  cases k' with
                  | zero =>
                      rw [branchMob] at hd hd'
                      cases hs : stemMob s rest with
                      | none => rw [hs] at hd; simp at hd
                      | some m' =>
                          cases hs' : stemMob s rest' with
                          | none => rw [hs'] at hd'; simp at hd'
                          | some m'' =>
                              rw [hs] at hd; rw [hs'] at hd'
                              simp only [Option.map_some, Option.some.injEq] at hd hd'
                              have hmm : m' = m'' := by
                                simpa using (hd.trans hd'.symm)
                              subst m''
                              rw [stemMob_inj s hs hs']
                  | succ k' => simp [branchMob] at hd'
              | succ k => simp [branchMob] at hd
  | fork g h =>
      cases xs with
      | nil => simp [branchMob] at hd
      | cons k rest =>
          cases xs' with
          | nil => simp [branchMob] at hd'
          | cons k' rest' =>
              rw [branchMob] at hd hd'
              by_cases hk : k < g.leaves
              · by_cases hk' : k' < g.leaves
                · simp only [hk, hk', ↓reduceIte] at hd hd'
                  cases hg : branchMob g (k :: rest) with
                  | none => rw [hg] at hd; simp at hd
                  | some m' =>
                      cases hg' : branchMob g (k' :: rest') with
                      | none => rw [hg'] at hd'; simp at hd'
                      | some m'' =>
                          rw [hg] at hd; rw [hg'] at hd'
                          simp only [Option.map_some, Option.some.injEq] at hd hd'
                          have hmm : m' = m'' := by
                            simpa using (hd.trans hd'.symm)
                          subst m''
                          exact branchMob_inj g hg hg'
                · simp only [hk, hk', ↓reduceIte] at hd hd'
                  cases hg : branchMob g (k :: rest) with
                  | none => rw [hg] at hd; simp at hd
                  | some m' =>
                      cases hh : branchMob h ((k' - g.leaves) :: rest') with
                      | none => simp [hh] at hd'
                      | some m'' =>
                          rw [hg] at hd; rw [hh] at hd'
                          simp only [Option.map_some, Option.some.injEq] at hd hd'
                          have hc : (0 :: m') = (1 :: m'') := hd.trans hd'.symm
                          simp at hc
              · by_cases hk' : k' < g.leaves
                · simp only [hk, hk', ↓reduceIte] at hd hd'
                  cases hg' : branchMob g (k' :: rest') with
                  | none => rw [hg'] at hd'; simp at hd'
                  | some m'' =>
                      cases hh : branchMob h ((k - g.leaves) :: rest) with
                      | none => simp [hh] at hd
                      | some m' =>
                          rw [hh] at hd; rw [hg'] at hd'
                          simp only [Option.map_some, Option.some.injEq] at hd hd'
                          have hc : (1 :: m') = (0 :: m'') := hd.trans hd'.symm
                          simp at hc
                · simp only [hk, hk', ↓reduceIte] at hd hd'
                  cases hh : branchMob h ((k - g.leaves) :: rest) with
                  | none => rw [hh] at hd; simp at hd
                  | some m' =>
                      cases hh' : branchMob h ((k' - g.leaves) :: rest') with
                      | none => rw [hh'] at hd'; simp at hd'
                      | some m'' =>
                          rw [hh] at hd; rw [hh'] at hd'
                          simp only [Option.map_some, Option.some.injEq] at hd hd'
                          have hmm : m' = m'' := by
                            simpa using (hd.trans hd'.symm)
                          subst m''
                          have hlist := branchMob_inj h hh hh'
                          have hhead : k - g.leaves = k' - g.leaves :=
                            (List.cons.inj hlist).1
                          have htail : rest = rest' := (List.cons.inj hlist).2
                          have hkk : k = k' := by omega
                          subst hkk
                          subst htail
                          rfl
end

private theorem stemMob_nil (s : Stem) : stemMob s [] = some s.last := by
  cases s <;> simp [stemMob, Stem.last]

mutual
private theorem stem_orig_mem (s : Stem) :
    ∀ z u a k v a' z', Letter.orig v a' z' ∈ s.word z u a k →
      (v = u ∧ a' = a ++ s.last) ∨
      ∃ (i : ℕ) (rest m : List ℕ),
        v = u ++ (k + i) :: rest ∧ a' = a ++ m ∧
          stemMob s (i :: rest) = some m := by
  intro z u a k v a' z' hm
  cases s with
  | stop =>
      simp only [Stem.word, List.mem_singleton] at hm
      cases hm
      left
      simp [Stem.last]
  | more x g r =>
      simp only [Stem.word, List.mem_cons, List.mem_append] at hm
      rcases hm with hhead | hg | hr
      · cases hhead
        left
        simp [Stem.last]
      · obtain ⟨i, rest, m, hlt, hv, ha, hbm⟩ :=
          branch_orig_mem g z (z + if x then 1 else 0) u (a ++ [0]) k v a' z' hg
        right
        refine ⟨i, rest, 0 :: m, hv, ?_, ?_⟩
        · simpa [List.append_assoc] using ha
        · simp only [stemMob, hlt, ↓reduceIte, hbm]
          rfl
      · obtain ⟨hv, ha⟩ | ⟨i, rest, m, hv, ha, hsm⟩ :=
          stem_orig_mem r z u (a ++ [1]) (k + g.leaves) v a' z' hr
        · left
          refine ⟨hv, ?_⟩
          simpa [Stem.last, List.append_assoc] using ha
        · right
          refine ⟨g.leaves + i, rest, 1 :: m, ?_, ?_, ?_⟩
          · have hidx : k + (g.leaves + i) = k + g.leaves + i := by omega
            rw [hidx]
            exact hv
          · simpa [List.append_assoc] using ha
          · have hnot : ¬ g.leaves + i < g.leaves := by omega
            have hsub : g.leaves + i - g.leaves = i := by omega
            simp only [stemMob, hnot, ↓reduceIte, hsub, hsm]
            rfl

private theorem branch_orig_mem (b : Branch) :
    ∀ z y u a k v a' z', Letter.orig v a' z' ∈ b.word z y u a k →
      ∃ (i : ℕ) (rest m : List ℕ),
        i < b.leaves ∧ v = u ++ (k + i) :: rest ∧ a' = a ++ m ∧
          branchMob b (i :: rest) = some m := by
  intro z y u a k v a' z' hm
  cases b with
  | tip down s =>
      have hs : Letter.orig v a' z' ∈
          s.word (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0 := by
        simpa [Branch.word] using hm
      obtain ⟨hv, ha⟩ | ⟨i, rest, m, hv, ha, hsm⟩ :=
        stem_orig_mem s (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0 v a' z' hs
      · refine ⟨0, [], 0 :: s.last, ?_, ?_, ?_, ?_⟩
        · simp [Branch.leaves]
        · simpa using hv
        · simpa [List.append_assoc] using ha
        · simp only [branchMob, stemMob_nil]
          rfl
      · refine ⟨0, i :: rest, 0 :: m, ?_, ?_, ?_, ?_⟩
        · simp [Branch.leaves]
        · have hv' : v = u ++ k :: (i :: rest) := by
            simpa [List.append_assoc] using hv
          simpa using hv'
        · simpa [List.append_assoc] using ha
        · simp only [branchMob, hsm]
          rfl
  | fork g h =>
      have hmem : Letter.orig v a' z' ∈ g.word z y u (a ++ [0]) k ∨
          Letter.orig v a' z' ∈ h.word z y u (a ++ [1]) (k + g.leaves) := by
        simpa [Branch.word] using hm
      rcases hmem with hg | hh
      · obtain ⟨i, rest, m, hlt, hv, ha, hbm⟩ :=
          branch_orig_mem g z y u (a ++ [0]) k v a' z' hg
        refine ⟨i, rest, 0 :: m, ?_, hv, ?_, ?_⟩
        · simp only [Branch.leaves]
          omega
        · simpa [List.append_assoc] using ha
        · simp only [branchMob, hlt, ↓reduceIte, hbm]
          rfl
      · obtain ⟨i, rest, m, hlt, hv, ha, hbm⟩ :=
          branch_orig_mem h z y u (a ++ [1]) (k + g.leaves) v a' z' hh
        refine ⟨g.leaves + i, rest, 1 :: m, ?_, ?_, ?_, ?_⟩
        · simp only [Branch.leaves]
          omega
        · have hk : k + (g.leaves + i) = k + g.leaves + i := by omega
          rw [hk]
          exact hv
        · simpa [List.append_assoc] using ha
        · have hnot : ¬ g.leaves + i < g.leaves := by omega
          have hsub : g.leaves + i - g.leaves = i := by omega
          simp only [branchMob, hnot, ↓reduceIte, hsub, hbm]
          rfl
end

private theorem word_endpoints (s : Stem) :
    ∃ a, (s.word 0 [] [] 0)[0]? = some (.orig [] a 0) ∧
      (s.word 0 [] [] 0).getLast? = some (.orig [] a 0) := by
  refine ⟨s.last, ?_, ?_⟩
  · obtain ⟨rest, hrest⟩ := stem_word_first s 0 [] [] 0
    rw [hrest]
    simp
  · rw [stem_word_last]
    simp

private theorem stem_orig_mem_top (s : Stem) {v a' : List ℕ} {z' : ℤ}
    (h : Letter.orig v a' z' ∈ s.word 0 [] [] 0) :
    ∃ d m : List ℕ, v = d ∧ a' = m ∧ stemMob s d = some m := by
  rcases stem_orig_mem s 0 [] [] 0 v a' z' h with ⟨hv, ha⟩ | ⟨i, rest, m, hv, ha, hsm⟩
  · refine ⟨[], s.last, ?_, ?_, ?_⟩
    · simpa using hv
    · simpa using ha
    · exact stemMob_nil s
  · refine ⟨i :: rest, m, ?_, ?_, hsm⟩
    · simpa using hv
    · simpa using ha

private theorem word_orig_correspondence (s : Stem) :
    ∀ (u a : List ℕ) (z : ℤ) (u' a' : List ℕ) (z' : ℤ),
      Letter.orig u a z ∈ s.word 0 [] [] 0 →
      Letter.orig u' a' z' ∈ s.word 0 [] [] 0 → (u = u' ↔ a = a') := by
  intro u a z u' a' z' hu hu'
  obtain ⟨d, m, hvd, ham, hdm⟩ := stem_orig_mem_top s hu
  obtain ⟨d', m', hvd', ham', hdm'⟩ := stem_orig_mem_top s hu'
  constructor
  · intro huu
    have hdd : d = d' := by
      rw [hvd, hvd'] at huu
      exact huu
    subst hdd
    rw [ham, ham']
    exact Option.some.inj (hdm.symm.trans hdm')
  · intro haa
    have hmm : m = m' := by
      rw [ham, ham'] at haa
      exact haa
    subst hmm
    have hdd : d = d' := stemMob_inj s hdm hdm'
    rw [hvd, hvd', hdd]

private def GapFrom : Option ℤ → List Letter → Prop
  | _, [] => True
  | _, .orig _ _ z :: rest => GapFrom (some z) rest
  | o, .miss _ _ :: rest => GapFrom o rest
  | none, .mid _ _ :: rest => GapFrom none rest
  | some p, .mid _ y :: rest => p ≤ y ∧ GapFrom (some p) rest

private def lastOrigFrom : Option ℤ → List Letter → Option ℤ
  | o, [] => o
  | _, .orig _ _ z :: rest => lastOrigFrom (some z) rest
  | o, .miss _ _ :: rest => lastOrigFrom o rest
  | o, .mid _ _ :: rest => lastOrigFrom o rest

private theorem gapFrom_mid (o : Option ℤ) (b : List ℕ) (y : ℤ) (rest : List Letter) :
    GapFrom o (.mid b y :: rest) ↔ (∀ p, o = some p → p ≤ y) ∧ GapFrom o rest := by
  cases o <;> simp [GapFrom]

private theorem gapFrom_mid_tail (o : Option ℤ) (b : List ℕ) (y : ℤ) (rest : List Letter)
    (h : GapFrom o (.mid b y :: rest)) : GapFrom o rest := by
  cases o with
  | none => simpa [GapFrom] using h
  | some p =>
      have h' := h
      simp [GapFrom] at h'
      exact h'.2

private theorem gapFrom_append (o : Option ℤ) (x y : List Letter) :
    GapFrom o (x ++ y) ↔ GapFrom o x ∧ GapFrom (lastOrigFrom o x) y := by
  induction x generalizing o with
  | nil => simp [GapFrom, lastOrigFrom]
  | cons l x ih =>
      cases l with
      | orig u a z =>
          have h := ih (some z)
          simp [GapFrom, lastOrigFrom, h]
      | miss u z =>
          have h := ih o
          simp [GapFrom, lastOrigFrom, h]
      | mid a y =>
          cases o with
          | none =>
              have h := ih none
              simp [GapFrom, lastOrigFrom, h]
          | some p =>
              have h := ih (some p)
              simp only [GapFrom, lastOrigFrom, List.cons_append, h]
              constructor
              · rintro ⟨hp, hx, hy⟩
                exact ⟨⟨hp, hx⟩, hy⟩
              · rintro ⟨⟨hp, hx⟩, hy⟩
                exact ⟨hp, hx, hy⟩

private theorem lastOrigFrom_append (o : Option ℤ) (x y : List Letter) :
    lastOrigFrom o (x ++ y) = lastOrigFrom (lastOrigFrom o x) y := by
  induction x generalizing o with
  | nil => simp [lastOrigFrom]
  | cons l x ih =>
      cases l with
      | orig u a z => simpa [lastOrigFrom] using ih (some z)
      | miss u z => simpa [lastOrigFrom] using ih o
      | mid a y => simpa [lastOrigFrom] using ih o

mutual
private theorem stem_gap (s : Stem) :
    ∀ z u a k (o : Option ℤ),
      GapFrom o (s.word z u a k) ∧
      lastOrigFrom o (s.word z u a k) = some z := by
  intro z u a k o
  cases s with
  | stop =>
      simp [Stem.word, GapFrom, lastOrigFrom]
  | more x g r =>
      let y : ℤ := z + if x then 1 else 0
      have hy : z ≤ y := by
        dsimp [y]
        split <;> omega
      obtain ⟨hg_gap, t, hg_last, ht_le⟩ :=
        branch_gap g z y u (a ++ [0]) k (some z) (by
          intro p hp
          cases hp
          exact hy)
      have hr := stem_gap r z u (a ++ [1]) (k + g.leaves) (some t)
      constructor
      · rw [Stem.word, GapFrom]
        rw [gapFrom_append]
        refine ⟨hg_gap, ?_⟩
        rw [hg_last]
        exact hr.1
      · rw [Stem.word, lastOrigFrom]
        rw [lastOrigFrom_append, hg_last]
        exact hr.2

private theorem branch_gap (b : Branch) :
    ∀ z y u a k (o : Option ℤ), (∀ p, o = some p → p ≤ y) →
      GapFrom o (b.word z y u a k) ∧
      ∃ t, lastOrigFrom o (b.word z y u a k) = some t ∧ t ≤ y := by
  intro z y u a k o ho
  cases b with
  | tip down s =>
      let zc : ℤ := y - if down then 1 else 0
      have hzc : zc ≤ y := by
        dsimp [zc]
        split <;> omega
      have hs := stem_gap s zc (u ++ [k]) (a ++ [0]) 0 o
      have hlast_single : lastOrigFrom o
          (s.word zc (u ++ [k]) (a ++ [0]) 0 ++ [.mid (a ++ [1]) y]) =
          some zc := by
        rw [lastOrigFrom_append, hs.2]
        simp [lastOrigFrom]
      constructor
      · rw [Branch.word, gapFrom_mid]
        refine ⟨ho, ?_⟩
        rw [gapFrom_append]
        refine ⟨hs.1, ?_⟩
        rw [hs.2]
        simp [GapFrom, hzc]
      · refine ⟨zc, ?_, hzc⟩
        rw [Branch.word]
        simpa [lastOrigFrom] using hlast_single
  | fork g h =>
      obtain ⟨hg_gap, tg, hg_last, htg_le⟩ :=
        branch_gap g z y u (a ++ [0]) k o ho
      obtain ⟨hh_gap, th, hh_last, hth_le⟩ :=
        branch_gap h z y u (a ++ [1]) (k + g.leaves) (some tg) (by
          intro p hp
          cases hp
          exact htg_le)
      have hrest_gap : GapFrom o
          (g.word z y u (a ++ [0]) k ++ .miss u z ::
            (h.word z y u (a ++ [1]) (k + g.leaves) ++ [.mid (a ++ [2]) y])) := by
        rw [gapFrom_append]
        refine ⟨hg_gap, ?_⟩
        rw [hg_last]
        simp only [GapFrom]
        rw [gapFrom_append]
        refine ⟨hh_gap, ?_⟩
        rw [hh_last]
        simp [GapFrom, hth_le]
      constructor
      · rw [Branch.word, gapFrom_mid]
        exact ⟨ho, hrest_gap⟩
      · refine ⟨th, ?_, hth_le⟩
        rw [Branch.word]
        simp only [lastOrigFrom]
        rw [lastOrigFrom_append, hg_last]
        simp only [lastOrigFrom]
        rw [lastOrigFrom_append, hh_last]
        simp [lastOrigFrom]
end


private theorem gapFrom_drop_of_orig :
    ∀ (o : Option ℤ) (w : List Letter) (i : ℕ) (u a : List ℕ) (z : ℤ),
      GapFrom o w → w[i]? = some (Letter.orig u a z) →
      GapFrom (some z) (w.drop (i + 1)) := by
  intro o w i
  induction i generalizing o w with
  | zero =>
      intro u a z hg hi
      cases w with
      | nil => simp at hi
      | cons l w =>
          rw [List.getElem?_cons_zero] at hi
          cases hi
          simpa [GapFrom] using hg
  | succ i ih =>
      intro u a z hg hi
      cases w with
      | nil => simp at hi
      | cons l w =>
          rw [List.getElem?_cons_succ] at hi
          cases l with
          | orig u' a' z' =>
              exact ih (some z') w u a z (by simpa [GapFrom] using hg) hi
          | miss u' z' =>
              exact ih o w u a z (by simpa [GapFrom] using hg) hi
          | mid a' y' =>
              have hg2 := gapFrom_mid_tail o a' y' w hg
              exact ih o w u a z hg2 hi

private theorem le_of_gapFrom_to_mid :
    ∀ (z : ℤ) (w : List Letter) (t : ℕ) (b : List ℕ) (y : ℤ),
      GapFrom (some z) w → w[t]? = some (Letter.mid b y) →
      (∀ k, k < t → ∀ l : Letter, w[k]? = some l → ¬ l.IsOrig) → z ≤ y := by
  intro z w t
  induction t generalizing z w with
  | zero =>
      intro b y hg hmid _
      cases w with
      | nil => simp at hmid
      | cons l w =>
          rw [List.getElem?_cons_zero] at hmid
          cases hmid
          have h := hg
          simp [GapFrom] at h
          exact h.1
  | succ t ih =>
      intro b y hg hmid hno
      cases w with
      | nil => simp at hmid
      | cons l w =>
          have hnot : ¬ l.IsOrig :=
            hno 0 (by omega) l (rfl : (l :: w)[0]? = some l)
          cases l with
          | orig u a z' => exact (hnot ⟨u, a, z', rfl⟩).elim
          | miss u z' =>
              rw [List.getElem?_cons_succ] at hmid
              have hg' : GapFrom (some z) w := by simpa [GapFrom] using hg
              exact ih z w b y hg' hmid (by
                intro k hk l hl
                exact hno (k + 1) (by omega) l (by simpa using hl))
          | mid a' y' =>
              rw [List.getElem?_cons_succ] at hmid
              have hg' := gapFrom_mid_tail (some z) a' y' w hg
              exact ih z w b y hg' hmid (by
                intro k hk l hl
                exact hno (k + 1) (by omega) l (by simpa using hl))

private theorem word_gap (s : Stem) :
    ∀ (i j : ℕ) (u a : List ℕ) (z : ℤ) (b : List ℕ) (y : ℤ), i < j →
      (s.word 0 [] [] 0)[i]? = some (.orig u a z) →
      (s.word 0 [] [] 0)[j]? = some (.mid b y) →
      (∀ k, i < k → k < j → ∀ l : Letter,
        (s.word 0 [] [] 0)[k]? = some l → ¬ l.IsOrig) → z ≤ y := by
  intro i j u a z b y hij hi hj hno
  let w := s.word 0 [] [] 0
  have hg0 : GapFrom none w := (stem_gap s 0 [] [] 0 none).1
  have hgd : GapFrom (some z) (w.drop (i + 1)) :=
    gapFrom_drop_of_orig none w i u a z hg0 hi
  have hjdrop : (w.drop (i + 1))[j - (i + 1)]? = some (.mid b y) := by
    rw [List.getElem?_drop]
    have hidx : i + 1 + (j - (i + 1)) = j := by omega
    rw [hidx]
    exact hj
  apply le_of_gapFrom_to_mid z (w.drop (i + 1)) (j - (i + 1)) b y hgd hjdrop
  intro k hk l hl
  rw [List.getElem?_drop] at hl
  have hlt : i < i + 1 + k := by omega
  have hgt : i + 1 + k < j := by omega
  exact hno (i + 1 + k) hlt hgt l hl

private theorem next_append_right {w v : List Letter} {x y : List ℕ}
    (h : Next w x y) : Next (w ++ v) x y := by
  rcases h with ⟨i, j, a, b, p, q, hij, hi, hj, hno⟩
  have hiL : i < w.length := (List.getElem?_eq_some_iff.mp hi).1
  have hjL : j < w.length := (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨i, j, a, b, p, q, hij, ?_, ?_, ?_⟩
  · rwa [List.getElem?_append_left hiL]
  · rwa [List.getElem?_append_left hjL]
  · intro k hik hkj l hk
    have hkL : k < w.length := by omega
    rw [List.getElem?_append_left hkL] at hk
    exact hno k hik hkj l hk

private theorem next_append_left (u : List Letter) {w : List Letter} {x y : List ℕ}
    (h : Next w x y) : Next (u ++ w) x y := by
  rcases h with ⟨i, j, a, b, p, q, hij, hi, hj, hno⟩
  refine ⟨u.length + i, u.length + j, a, b, p, q, by omega, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_right (by omega)]
    simpa using hi
  · rw [List.getElem?_append_right (by omega)]
    simpa using hj
  · intro k hik hkj l hk
    have hle : u.length ≤ k := by omega
    rw [List.getElem?_append_right hle] at hk
    exact hno (k - u.length) (by omega) (by omega) l hk

private theorem steps_append_right {w v : List Letter} {p : ℕ} {x y : List ℕ}
    (h : Steps w p x y) : Steps (w ++ v) p x y := by
  induction h with
  | nil x => exact Steps.nil x
  | cons hnext hsteps ih => exact Steps.cons (next_append_right hnext) ih

private theorem steps_append_left (u : List Letter) {w : List Letter} {p : ℕ} {x y : List ℕ}
    (h : Steps w p x y) : Steps (u ++ w) p x y := by
  induction h with
  | nil x => exact Steps.nil x
  | cons hnext hsteps ih => exact Steps.cons (next_append_left u hnext) ih

private theorem steps_trans {w : List Letter} {p : ℕ} {x y : List ℕ} {q : ℕ} {z : List ℕ}
    (h1 : Steps w p x y) (h2 : Steps w q y z) : Steps w (p + q) x z := by
  induction h1 with
  | nil x => simpa using h2
  | cons hnext hsteps ih =>
      have h := Steps.cons hnext (ih h2)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

private theorem steps_of_next_chain (w : List Letter) (f : ℕ → List ℕ) :
    ∀ (n a : ℕ),
      (∀ t, a ≤ t → t < a + n → Next w (f t) (f (t + 1))) →
      Steps w n (f a) (f (a + n)) := by
  intro n
  induction n with
  | zero =>
      intro a _
      simpa using Steps.nil (w := w) (x := f a)
  | succ n ih =>
      intro a h
      have h1 : Next w (f a) (f (a + 1)) := h a le_rfl (by omega)
      have htail : ∀ t, a + 1 ≤ t → t < (a + 1) + n →
          Next w (f t) (f (t + 1)) := by
        intro t ht1 ht2
        exact h t (by omega) (by omega)
      have hsteps := Steps.cons h1 (ih (a + 1) htail)
      have hidx : a + 1 + n = a + (n + 1) := by omega
      rwa [hidx] at hsteps

private def Stem.childCount : Stem → ℕ
  | .stop => 0
  | .more _ g r => g.leaves + r.childCount

private def offsetAddr (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | i :: rest => (k + i) :: rest

mutual
private def stemCountAt : Stem → List ℕ → Option ℕ
  | s, [] => some s.childCount
  | .stop, _ :: _ => none
  | .more _ g r, k :: rest =>
      if k < g.leaves then
        branchCountAt g (k :: rest)
      else
        stemCountAt r ((k - g.leaves) :: rest)

private def branchCountAt : Branch → List ℕ → Option ℕ
  | .tip _ t, 0 :: rest => stemCountAt t rest
  | .tip _ _, _ => none
  | .fork _ _, [] => none
  | .fork g h, k :: rest =>
      if k < g.leaves then
        branchCountAt g (k :: rest)
      else
        branchCountAt h ((k - g.leaves) :: rest)
end

private theorem next_last_first
    {A C B Apre Apost Bpre Bpost : List Letter}
    {x y a b : List ℕ} {p q : ℤ}
    (hA : A = Apre ++ .orig x a p :: Apost)
    (hApost : ∀ l ∈ Apost, ¬ l.IsOrig)
    (hC : ∀ l ∈ C, ¬ l.IsOrig)
    (hB : B = Bpre ++ .orig y b q :: Bpost)
    (hBpre : ∀ l ∈ Bpre, ¬ l.IsOrig) :
    Next (A ++ (C ++ B)) x y := by
  let i := Apre.length
  let j := A.length + C.length + Bpre.length
  have hiA : A[i]? = some (.orig x a p) := by
    rw [hA]
    rw [List.getElem?_append_right (le_rfl : Apre.length ≤ Apre.length)]
    simp
  have hiLen : i < A.length := by
    rw [hA]
    simp only [List.length_append, List.length_cons]
    omega
  have hi : (A ++ (C ++ B))[i]? = some (.orig x a p) := by
    rw [List.getElem?_append_left hiLen]
    exact hiA
  have hjB : B[Bpre.length]? = some (.orig y b q) := by
    rw [hB]
    rw [List.getElem?_append_right (le_rfl : Bpre.length ≤ Bpre.length)]
    simp
  have hj : (A ++ (C ++ B))[j]? = some (.orig y b q) := by
    have hjA : A.length ≤ j := by dsimp [j]; omega
    rw [List.getElem?_append_right hjA]
    have hsub : j - A.length = C.length + Bpre.length := by dsimp [j]; omega
    rw [hsub, List.getElem?_append_right (by omega : C.length ≤ C.length + Bpre.length),
      Nat.add_sub_cancel_left]
    exact hjB
  refine ⟨i, j, a, b, p, q, ?_, hi, hj, ?_⟩
  · dsimp [i, j]
    omega
  · intro k hik hkj l hk
    by_cases hkA : k < A.length
    · rw [List.getElem?_append_left hkA] at hk
      rw [hA] at hk
      have hle : Apre.length ≤ k := by omega
      rw [List.getElem?_append_right hle] at hk
      have hpos : k - Apre.length = (k - Apre.length - 1) + 1 := by omega
      rw [hpos, List.getElem?_cons_succ] at hk
      exact hApost l (List.mem_of_getElem? hk)
    · have hA_le : A.length ≤ k := by omega
      rw [List.getElem?_append_right hA_le] at hk
      have hsubA : k - A.length < C.length + Bpre.length := by
        dsimp [j] at hkj
        omega
      by_cases hkC : k - A.length < C.length
      · rw [List.getElem?_append_left hkC] at hk
        exact hC l (List.mem_of_getElem? hk)
      · have hC_le : C.length ≤ k - A.length := by omega
        rw [List.getElem?_append_right hC_le] at hk
        have hsubC : k - A.length - C.length < Bpre.length := by omega
        rw [hB] at hk
        rw [List.getElem?_append_left hsubC] at hk
        exact hBpre l (List.mem_of_getElem? hk)

private theorem mid_not_orig (b : List ℕ) (x : ℤ) : ¬ (Letter.mid b x).IsOrig := by
  simp [Letter.IsOrig]

private theorem branch_next_adjacent (b : Branch) :
    ∀ z y u a k i, i + 1 < b.leaves →
      Next (b.word z y u a k) (u ++ [k + i]) (u ++ [k + (i + 1)]) := by
  intro z y u a k i hi
  cases b with
  | tip down s => simp [Branch.leaves] at hi
  | fork g h =>
      simp only [Branch.leaves] at hi
      have hgpos := Branch.leaves_pos g
      have hhpos := Branch.leaves_pos h
      by_cases hlt : i + 1 < g.leaves
      · have hnext := branch_next_adjacent g z y u (a ++ [0]) k i hlt
        have hlift := next_append_right
          (v := .miss u z :: (h.word z y u (a ++ [1]) (k + g.leaves) ++
            [.mid (a ++ [2]) y])) hnext
        have hlift2 := next_append_left ([.mid (a ++ [2]) y]) hlift
        simpa [Branch.word] using hlift2
      · by_cases hleft : i < g.leaves
        · have hi_eq : i + 1 = g.leaves := by omega
          obtain ⟨pre, post, cA, hAg, hpost⟩ :=
            branch_word_last_orig g z y u (a ++ [0]) k
          obtain ⟨preH, postH, cB, hBh, hpreH⟩ :=
            branch_word_first_orig h z y u (a ++ [1]) (k + g.leaves)
          have hAno : ∀ l ∈ post, ¬ l.IsOrig := by
            intro l hl
            obtain ⟨bb, xx, rfl⟩ := hpost l hl
            exact mid_not_orig bb xx
          have hMissNo : ∀ l ∈ ([.miss u z] : List Letter), ¬ l.IsOrig := by
            intro l hl
            simp only [List.mem_singleton] at hl
            subst l
            simp [Letter.IsOrig]
          have hB' : h.word z y u (a ++ [1]) (k + g.leaves) ++
              [.mid (a ++ [2]) y] =
              preH ++
                .orig (u ++ [k + g.leaves]) cB
                  (y - if h.firstDown then 1 else 0) ::
                (postH ++ [.mid (a ++ [2]) y]) := by
            rw [hBh]
            simp only [List.cons_append, List.append_assoc]
          have hnext := next_last_first hAg hAno hMissNo hB' hpreH
          have hlift := next_append_left ([.mid (a ++ [2]) y]) hnext
          have hx : k + g.leaves - 1 = k + i := by omega
          have hy : k + g.leaves = k + (i + 1) := by omega
          simpa [Branch.word, hx, hy, List.append_assoc] using hlift
        · have hgle : g.leaves ≤ i := by omega
          have hlt_h : (i - g.leaves) + 1 < h.leaves := by omega
          have hnext := branch_next_adjacent h z y u (a ++ [1]) (k + g.leaves)
            (i - g.leaves) hlt_h
          have h1 := next_append_right (v := [.mid (a ++ [2]) y]) hnext
          have h2 := next_append_left ([.miss u z]) h1
          have h3 := next_append_left
            (g.word z y u (a ++ [0]) k) h2
          have h4 := next_append_left ([.mid (a ++ [2]) y]) h3
          have hx : (k + g.leaves) + (i - g.leaves) = k + i := by omega
          have hy : (k + g.leaves) + ((i - g.leaves) + 1) = k + (i + 1) := by omega
          simpa [Branch.word, hx, hy, List.append_assoc] using h4

private theorem stem_more_first_next (x : Bool) (g : Branch) (r : Stem) :
    ∀ z u a k,
      Next ((Stem.more x g r).word z u a k) u (u ++ [k]) := by
  intro z u a k
  let y : ℤ := z + if x then 1 else 0
  obtain ⟨pre, post, c, hBg, hpre⟩ :=
    branch_word_first_orig g z y u (a ++ [0]) k
  have hnext := next_last_first
    (A := [.orig u (a ++ (1 :: r.last)) z])
    (C := [])
    (B := g.word z y u (a ++ [0]) k)
    (Apre := []) (Apost := [])
    (Bpre := pre) (Bpost := post)
    (x := u) (y := u ++ [k])
    (a := a ++ (1 :: r.last)) (b := c)
    (p := z) (q := y - if g.firstDown then 1 else 0)
    (by simp) (by simp) (by simp) hBg hpre
  have hnext' := next_append_right
    (v := r.word z u (a ++ [1]) (k + g.leaves)) hnext
  simpa [Stem.word, y] using hnext'

private theorem stem_more_last_next (x : Bool) (g : Branch) (r : Stem) :
    ∀ z u a k,
      Next ((Stem.more x g r).word z u a k)
        (u ++ [k + (g.leaves - 1)]) u := by
  intro z u a k
  let y : ℤ := z + if x then 1 else 0
  obtain ⟨pre, post, c, hAg, hpost⟩ :=
    branch_word_last_orig g z y u (a ++ [0]) k
  have hAno : ∀ l ∈ post, ¬ l.IsOrig := by
    intro l hl
    obtain ⟨bb, xx, rfl⟩ := hpost l hl
    exact mid_not_orig bb xx
  obtain ⟨rest, hBr⟩ := stem_word_first r z u (a ++ [1]) (k + g.leaves)
  have hB' : r.word z u (a ++ [1]) (k + g.leaves) =
      [] ++ .orig u (((a ++ [1]) ++ r.last)) z :: rest := by
    simpa using hBr
  have hnext := next_last_first
    (A := g.word z y u (a ++ [0]) k)
    (C := [])
    (B := r.word z u (a ++ [1]) (k + g.leaves))
    (Apre := pre) (Apost := post)
    (Bpre := []) (Bpost := rest)
    (x := u ++ [k + g.leaves - 1]) (y := u)
    (a := c) (b := ((a ++ [1]) ++ r.last))
    (p := y - if g.lastDown then 1 else 0) (q := z)
    hAg hAno (by simp) hB' (by simp)
  have hlift := next_append_left ([.orig u (a ++ (1 :: r.last)) z]) hnext
  have hidx : k + g.leaves - 1 = k + (g.leaves - 1) := by
    have := Branch.leaves_pos g
    omega
  simpa [Stem.word, y, List.append_assoc, hidx] using hlift

private theorem stem_more_internal_next (x : Bool) (g : Branch) (r : Stem) :
    ∀ z u a k t, t + 1 < g.leaves →
      Next ((Stem.more x g r).word z u a k)
        (u ++ [k + t]) (u ++ [k + (t + 1)]) := by
  intro z u a k t ht
  let y : ℤ := z + if x then 1 else 0
  have hnext := branch_next_adjacent g z y u (a ++ [0]) k t ht
  have h1 := next_append_right
    (v := r.word z u (a ++ [1]) (k + g.leaves)) hnext
  have h2 := next_append_left ([.orig u (a ++ (1 :: r.last)) z]) h1
  simpa [Stem.word, y] using h2

private theorem stem_more_group_steps (x : Bool) (g : Branch) (r : Stem) :
    ∀ z u a k i, i < g.leaves →
      ∃ p q, p + q ≤ g.leaves + 1 ∧
        Steps ((Stem.more x g r).word z u a k) p u (u ++ [k + i]) ∧
        Steps ((Stem.more x g r).word z u a k) q (u ++ [k + i]) u := by
  intro z u a k i hi
  let w := (Stem.more x g r).word z u a k
  let f : ℕ → List ℕ := fun t => u ++ [k + t]
  have hfirst : Next w u (f 0) := by
    simpa [w, f] using stem_more_first_next x g r z u a k
  have hlast : Next w (f (g.leaves - 1)) u := by
    simpa [w, f] using stem_more_last_next x g r z u a k
  have hchain1 : Steps w i (f 0) (f i) := by
    have h := steps_of_next_chain w f i 0 (by
      intro t ht0 hti
      exact stem_more_internal_next x g r z u a k t (by omega))
    simpa using h
  have hstep1 : Steps w (1 + i) u (f i) := by
    have h1 := Steps.cons hfirst (Steps.nil (w := w) (x := f 0))
    exact steps_trans h1 hchain1
  have hchain2 : Steps w (g.leaves - 1 - i) (f i) (f (g.leaves - 1)) := by
    have hend : i + (g.leaves - 1 - i) = g.leaves - 1 := by omega
    have h := steps_of_next_chain w f (g.leaves - 1 - i) i (by
      intro t hti htend
      exact stem_more_internal_next x g r z u a k t (by omega))
    simpa [hend] using h
  have hlastStep : Steps w 1 (f (g.leaves - 1)) u := Steps.cons hlast (Steps.nil u)
  have hstep2 : Steps w (g.leaves - 1 - i + 1) (f i) u :=
    steps_trans hchain2 hlastStep
  refine ⟨1 + i, g.leaves - 1 - i + 1, by omega, ?_, ?_⟩
  · simpa [f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep1
  · simpa [f, Nat.add_assoc] using hstep2

mutual
private theorem stem_miss_prefix (s : Stem) :
    ∀ z u a k v z', Letter.miss v z' ∈ s.word z u a k →
      ∃ d : List ℕ, v = u ++ d := by
  intro z u a k v z' hm
  cases s with
  | stop => simp [Stem.word] at hm
  | more x g r =>
      simp only [Stem.word, List.mem_cons, List.mem_append] at hm
      rcases hm with h | h | h
      · cases h
      · exact branch_miss_prefix g z (z + if x then 1 else 0) u (a ++ [0]) k v z' h
      · exact stem_miss_prefix r z u (a ++ [1]) (k + g.leaves) v z' h

private theorem branch_miss_prefix (b : Branch) :
    ∀ z y u a k v z', Letter.miss v z' ∈ b.word z y u a k →
      ∃ d : List ℕ, v = u ++ d := by
  intro z y u a k v z' hm
  cases b with
  | tip down s =>
      have hs : Letter.miss v z' ∈
          s.word (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0 := by
        simpa [Branch.word] using hm
      obtain ⟨d, hd⟩ :=
        stem_miss_prefix s (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0 v z' hs
      refine ⟨k :: d, ?_⟩
      rw [hd]
      simp [List.append_assoc]
  | fork g h =>
      simp [Branch.word, List.mem_append] at hm
      rcases hm with hmg | hmt | hmh
      · exact branch_miss_prefix g z y u (a ++ [0]) k v z' hmg
      · exact ⟨[], by simpa using hmt.1⟩
      · exact branch_miss_prefix h z y u (a ++ [1]) (k + g.leaves) v z' hmh
end

private theorem stem_miss_child_not_same {s : Stem} {z0 u a k v z'}
    (h : Letter.miss v z' ∈ s.word z0 (u ++ [k]) a 0) : v ≠ u := by
  obtain ⟨d, hd⟩ := stem_miss_prefix s z0 (u ++ [k]) a 0 v z' h
  intro hv
  subst hv
  have hlen := congrArg List.length hd
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  omega

private theorem getElem?_append_cons_at {α : Type*} (pre post : List α) (x : α) :
    (pre ++ x :: post)[pre.length]? = some x := by
  rw [List.getElem?_append_right (le_rfl : pre.length ≤ pre.length)]
  simp

private theorem getElem?_append_cons_tail {α : Type*} (pre post : List α) (x : α) (m : ℕ)
    (hm1 : pre.length < m) :
    (pre ++ x :: post)[m]? = post[m - pre.length - 1]? := by
  rw [List.getElem?_append_right (by omega : pre.length ≤ m)]
  conv_lhs => rw [show m - pre.length = (m - pre.length - 1) + 1 by omega]
  rw [List.getElem?_cons_succ]

private theorem getElem?_append_len_add {α : Type*} (A B : List α) (i : ℕ) :
    (A ++ B)[A.length + i]? = B[i]? := by
  rw [List.getElem?_append_right (by omega)]
  simp

private theorem branch_parent_miss (b : Branch) :
    ∀ (z y : ℤ) (u a : List ℕ) (k i : ℕ),
      (b.word z y u a k)[i]? = some (Letter.miss u z) →
      ∃ j pos a' t, j < i ∧ pos < b.leaves ∧
        (b.word z y u a k)[j]? = some (Letter.orig (u ++ [k + pos]) a' t) ∧
        (∀ m, j < m → m < i → ∃ (bb : List ℕ) (xx : ℤ),
          (b.word z y u a k)[m]? = some (Letter.mid bb xx)) ∧
        ∃ d : Bool, t = y - if d then 1 else 0 := by
  intro z y u a k i hi
  cases b with
  | tip down s =>
      exfalso
      have hmem : Letter.miss u z ∈
          s.word (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0 := by
        have hmem' := List.mem_of_getElem? hi
        simpa [Branch.word, List.mem_append] using hmem'
      exact stem_miss_child_not_same (s := s) (z0 := y - if down then 1 else 0)
        (u := u) (a := a ++ [0]) (k := k) (v := u) (z' := z) hmem rfl
  | fork g h =>
      cases i with
      | zero => simp [Branch.word] at hi
      | succ i' =>
          simp only [Branch.word, List.getElem?_cons_succ] at hi
          by_cases hg_lt : i' < (g.word z y u (a ++ [0]) k).length
          · have hig : (g.word z y u (a ++ [0]) k)[i']? = some (.miss u z) := by
              rw [List.getElem?_append_left hg_lt] at hi
              exact hi
            obtain ⟨jg, pos, a', t, hjg, hpos, hjget, hmid, hlab⟩ :=
              branch_parent_miss g z y u (a ++ [0]) k i' hig
            refine ⟨jg + 1, pos, a', t, by omega, by simp only [Branch.leaves]; omega,
              ?_, ?_, hlab⟩
            · have hjlen : jg < (g.word z y u (a ++ [0]) k).length :=
                (List.getElem?_eq_some_iff.mp hjget).1
              simp only [Branch.word, List.getElem?_cons_succ]
              rw [List.getElem?_append_left hjlen]
              exact hjget
            · intro m hjm hmi
              obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
              have hm'g : m' < (g.word z y u (a ++ [0]) k).length := by omega
              obtain ⟨bb, xx, hmidm⟩ := hmid m' (by omega) (by omega)
              refine ⟨bb, xx, ?_⟩
              simp only [Branch.word, List.getElem?_cons_succ]
              rw [List.getElem?_append_left hm'g]
              exact hmidm
          · have hge : (g.word z (y) u (a ++ [0]) k).length ≤ i' := by omega
            obtain ⟨d, hd_eq⟩ : ∃ d, i' = (g.word z (y) u (a ++ [0]) k).length + d :=
              ⟨i' - (g.word z (y) u (a ++ [0]) k).length, by omega⟩
            have htail : (Letter.miss u z ::
                (h.word z y u (a ++ [1]) (k + g.leaves) ++
                  [Letter.mid (a ++ [2]) y]))[d]? = some (Letter.miss u z) := by
              rw [hd_eq, List.getElem?_append_right (by omega)] at hi
              simpa using hi
            rcases Nat.eq_zero_or_pos d with hd0 | hdpos
            · rw [show d = 0 from hd0, List.getElem?_cons_zero] at htail
              obtain ⟨pre, post, c, hAg, hpost⟩ :=
                branch_word_last_orig g z y u (a ++ [0]) k
              have hpos : g.leaves - 1 < (g.fork h).leaves := by
                simp only [Branch.leaves]
                have := Branch.leaves_pos g
                have := Branch.leaves_pos h
                omega
              have hidx : k + g.leaves - 1 = k + (g.leaves - 1) := by
                have := Branch.leaves_pos g
                omega
              refine ⟨pre.length + 1, g.leaves - 1, c,
                y - if g.lastDown then 1 else 0, ?_, hpos, ?_, ?_, ⟨g.lastDown, rfl⟩⟩
              · have hlenG : (g.word z (y) u (a ++ [0]) k).length =
                    pre.length + 1 + post.length := by
                  rw [hAg]
                  simp only [List.length_append, List.length_cons]
                  omega
                omega
              · have hprelen : pre.length < (g.word z (y) u (a ++ [0]) k).length := by
                  rw [hAg]; simp
                simp only [Branch.word, List.getElem?_cons_succ]
                rw [List.getElem?_append_left hprelen, hAg]
                rw [getElem?_append_cons_at]
                simp [hidx]
              · intro m hjm hmi
                have hlenG : (g.word z (y) u (a ++ [0]) k).length =
                    pre.length + 1 + post.length := by
                  rw [hAg]
                  simp only [List.length_append, List.length_cons]
                  omega
                obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
                have hpre_lt : pre.length < m' := by omega
                have hpost_lt : m' - pre.length - 1 < post.length := by omega
                obtain ⟨bb, xx, hletter⟩ :=
                  hpost (post[m' - pre.length - 1]) (List.getElem_mem hpost_lt)
                have hmget : post[m' - pre.length - 1]? = some (Letter.mid bb xx) := by
                  rw [List.getElem?_eq_getElem hpost_lt]
                  exact congrArg some hletter
                refine ⟨bb, xx, ?_⟩
                have hm'lt : m' < (g.word z (y) u (a ++ [0]) k).length := by omega
                simp only [Branch.word, List.getElem?_cons_succ]
                rw [List.getElem?_append_left hm'lt, hAg]
                rw [getElem?_append_cons_tail pre post _ m' hpre_lt]
                exact hmget
            · obtain ⟨ih', hih'⟩ : ∃ ih', d = ih' + 1 := ⟨d - 1, by omega⟩
              rw [hih', List.getElem?_cons_succ] at htail
              by_cases hh_lt : ih' < (h.word z y u (a ++ [1]) (k + g.leaves)).length
              · have hih : (h.word z y u (a ++ [1]) (k + g.leaves))[ih']? =
                    some (.miss u z) := by
                  rw [List.getElem?_append_left hh_lt] at htail
                  exact htail
                obtain ⟨jh, posh, a', t, hjh, hposh, hjget, hmid, hlab⟩ :=
                  branch_parent_miss h z y u (a ++ [1]) (k + g.leaves) ih' hih
                have hpos : g.leaves + posh < (g.fork h).leaves := by
                  simp only [Branch.leaves]
                  omega
                have hidx : k + (g.leaves + posh) = (k + g.leaves) + posh := by omega
                refine ⟨((g.word z (y) u (a ++ [0]) k).length + (jh + 1)) + 1,
                  g.leaves + posh, a', t, ?_, hpos, ?_, ?_, hlab⟩
                · have hlenh : jh <
                      (h.word z y u (a ++ [1]) (k + g.leaves)).length :=
                    (List.getElem?_eq_some_iff.mp hjget).1
                  omega
                · have hlenh : jh <
                      (h.word z y u (a ++ [1]) (k + g.leaves)).length :=
                    (List.getElem?_eq_some_iff.mp hjget).1
                  simp only [Branch.word, List.getElem?_cons_succ]
                  rw [getElem?_append_len_add]
                  rw [List.getElem?_cons_succ, List.getElem?_append_left hlenh]
                  simpa [hidx]
                · intro m hjm hmi
                  have hlenh : ih' <
                      (h.word z y u (a ++ [1]) (k + g.leaves)).length := hh_lt
                  obtain ⟨m', hm_eq⟩ : ∃ m',
                      m = ((g.word z (y) u (a ++ [0]) k).length + (m' + 1)) + 1 :=
                    ⟨m - (g.word z (y) u (a ++ [0]) k).length - 2, by omega⟩
                  have hm'lt : m' <
                      (h.word z y u (a ++ [1]) (k + g.leaves)).length := by omega
                  obtain ⟨bb, xx, hmidm⟩ := hmid m' (by omega) (by omega)
                  refine ⟨bb, xx, ?_⟩
                  rw [hm_eq]
                  simp only [Branch.word, List.getElem?_cons_succ]
                  rw [getElem?_append_len_add]
                  rw [List.getElem?_cons_succ, List.getElem?_append_left hm'lt]
                  exact hmidm
              · exfalso
                have hgeh : (h.word z y u (a ++ [1]) (k + g.leaves)).length ≤ ih' := by
                  omega
                rw [List.getElem?_append_right hgeh] at htail
                rcases Nat.eq_zero_or_pos
                    (ih' - (h.word z y u (a ++ [1]) (k + g.leaves)).length) with hz | hpos
                · rw [show ih' - (h.word z y u (a ++ [1]) (k + g.leaves)).length = 0
                      from hz] at htail
                  simp at htail
                · have hsub : ih' - (h.word z y u (a ++ [1]) (k + g.leaves)).length =
                      (ih' - (h.word z y u (a ++ [1]) (k + g.leaves)).length - 1) + 1 := by
                    omega
                  rw [hsub, List.getElem?_cons_succ] at htail
                  simp at htail

private theorem branch_parent_miss_label (b : Branch) :
    ∀ (z y : ℤ) (u a : List ℕ) (k : ℕ) (v : List ℕ) (zm : ℤ),
      Letter.miss v zm ∈ b.word z y u a k → v = u → zm = z := by
  intro z y u a k v zm hmem hv
  cases b with
  | tip down s =>
      have hs : Letter.miss v zm ∈
          s.word (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0 := by
        simpa [Branch.word] using hmem
      exact (stem_miss_child_not_same (s := s) (z0 := y - if down then 1 else 0)
        (u := u) (a := a ++ [0]) (k := k) (v := v) (z' := zm) hs hv).elim
  | fork g h =>
      simp [Branch.word, List.mem_append] at hmem
      rcases hmem with hmg | hmt | hmh
      · exact branch_parent_miss_label g z y u (a ++ [0]) k v zm hmg hv
      · exact hmt.2
      · exact branch_parent_miss_label h z y u (a ++ [1]) (k + g.leaves) v zm hmh hv

private theorem branchCountAt_head_lt (b : Branch) :
    ∀ (i : ℕ) (rest : List ℕ) (n : ℕ),
      branchCountAt b (i :: rest) = some n → i < b.leaves := by
  intro i rest n hc
  cases b with
  | tip down t =>
      cases i with
      | zero =>
          simp [branchCountAt] at hc
          simp [Branch.leaves]
      | succ i => simp [branchCountAt] at hc
  | fork g h =>
      rw [branchCountAt] at hc
      by_cases hk : i < g.leaves
      · simp only [hk, ↓reduceIte] at hc
        have := branchCountAt_head_lt g i rest n hc
        simp only [Branch.leaves]
        omega
      · simp only [hk, ↓reduceIte] at hc
        have := branchCountAt_head_lt h (i - g.leaves) rest n hc
        have hpos := Branch.leaves_pos g
        simp only [Branch.leaves]
        omega

private theorem offsetAddr_eq_append (k : ℕ) (u : List ℕ) (d : List ℕ) :
    u ++ offsetAddr k (0 :: d) = (u ++ [k]) ++ d := by
  cases d <;> simp [offsetAddr, List.append_assoc]

private theorem offsetAddr_shift (a b : ℕ) (i : ℕ) (rest : List ℕ) :
    offsetAddr (a + b) (i :: rest) = offsetAddr a ((b + i) :: rest) := by
  simp [offsetAddr, Nat.add_assoc]

private theorem abs_le_one_of_group (z y : ℤ) (x d : Bool)
    (hy : y = z + if x then 1 else 0) :
    |z - (y - if d then 1 else 0)| ≤ 1 := by
  rcases x <;> rcases d <;> simp [hy]

private theorem offsetAddr_zero (d : List ℕ) : offsetAddr 0 d = d := by
  cases d <;> simp [offsetAddr]

private theorem stemCountAt_more_group (x : Bool) (g : Branch) (r : Stem) (i : ℕ)
    (rest : List ℕ) (n : ℕ) (hi : i < g.leaves)
    (h : branchCountAt g (i :: rest) = some n) :
    stemCountAt (.more x g r) (i :: rest) = some n := by
  rw [stemCountAt]
  simp only [hi, ↓reduceIte]
  exact h

private theorem stemCountAt_more_rest (x : Bool) (g : Branch) (r : Stem) (i : ℕ)
    (rest : List ℕ) (n : ℕ) (hi : ¬ i < g.leaves)
    (h : stemCountAt r ((i - g.leaves) :: rest) = some n) :
    stemCountAt (.more x g r) (i :: rest) = some n := by
  rw [stemCountAt]
  simp only [hi, ↓reduceIte]
  exact h

mutual
private theorem stem_miss_any (s : Stem) :
    ∀ (z : ℤ) (u a : List ℕ) (k i : ℕ) (v : List ℕ) (zm : ℤ),
      (s.word z u a k)[i]? = some (Letter.miss v zm) →
      ∃ (d : List ℕ) (n : ℕ) (j : ℕ) (c a' : List ℕ) (t : ℤ),
        stemCountAt s d = some n ∧
        v = u ++ offsetAddr k d ∧
        j < i ∧
        (s.word z u a k)[j]? = some (Letter.orig c a' t) ∧
        (∀ m, j < m → m < i → ∃ (bb : List ℕ) (xx : ℤ),
          (s.word z u a k)[m]? = some (Letter.mid bb xx)) ∧
        |zm - t| ≤ 1 ∧
        ∃ p q, p + q ≤ n + 1 ∧
          Steps (s.word z u a k) p v c ∧ Steps (s.word z u a k) q c v := by
  intro z u a k i v zm hi
  cases s with
  | stop =>
      cases i <;> simp [Stem.word] at hi
  | more x g r =>
      let y : ℤ := z + if x then 1 else 0
      cases i with
      | zero => simp [Stem.word] at hi
      | succ i' =>
          simp only [Stem.word, List.getElem?_cons_succ] at hi
          by_cases hg_lt : i' < (g.word z (z + if x then 1 else 0) u (a ++ [0]) k).length
          · have hig : (g.word z (z + if x then 1 else 0) u (a ++ [0]) k)[i']? =
                some (Letter.miss v zm) := by
              rw [List.getElem?_append_left hg_lt] at hi
              exact hi
            by_cases hv : v = u
            · subst v
              have hmem : Letter.miss u zm ∈ g.word z (z + if x then 1 else 0) u (a ++ [0]) k :=
                List.mem_of_getElem? hig
              have hzm : zm = z :=
                branch_parent_miss_label g z y u (a ++ [0]) k u zm hmem rfl
              subst zm
              obtain ⟨jg, pos, a', t, hjg, hpos, hjget, hmid, hlab⟩ :=
                branch_parent_miss g z y u (a ++ [0]) k i' hig
              obtain ⟨down, ht⟩ := hlab
              obtain ⟨p, q, hpq, hp, hq⟩ :=
                stem_more_group_steps x g r z u a k pos hpos
              refine ⟨[], (Stem.more x g r).childCount, jg + 1, u ++ [k + pos], a', t,
                rfl, ?_, by omega, ?_, ?_, ?_, ⟨p, q, ?_, hp, hq⟩⟩
              · simp [offsetAddr]
              · simp only [Stem.word, List.getElem?_cons_succ]
                have hjlen : jg < (g.word z (z + if x then 1 else 0) u (a ++ [0]) k).length :=
                  (List.getElem?_eq_some_iff.mp hjget).1
                rw [List.getElem?_append_left hjlen]
                exact hjget
              · intro m hjm hmi
                obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
                have hm'g : m' <
                    (g.word z (z + if x then 1 else 0) u (a ++ [0]) k).length := by
                  omega
                obtain ⟨bb, xx, hmidm⟩ := hmid m' (by omega) (by omega)
                refine ⟨bb, xx, ?_⟩
                simp only [Stem.word, List.getElem?_cons_succ]
                rw [List.getElem?_append_left hm'g]
                exact hmidm
              · rw [ht]
                exact abs_le_one_of_group z y x down rfl
              · simp only [Stem.childCount]
                omega
            · obtain ⟨dg, n, jg, c, a', t, hcnt, hvaddr, hjg, hjget, hmid, habs,
                  p, q, hpq, hp, hq⟩ :=
                branch_deep_miss g z y u (a ++ [0]) k i' v zm hig hv
              cases dg with
              | nil =>
                  have : v = u := by simpa [offsetAddr] using hvaddr
                  exact (hv this).elim
              | cons d0 drest =>
                  have hd0 : d0 < g.leaves :=
                    branchCountAt_head_lt g d0 drest n hcnt
                  have hcnt' : stemCountAt (.more x g r) (d0 :: drest) = some n :=
                    stemCountAt_more_group x g r d0 drest n hd0 hcnt
                  have hLift : ∀ {x0 y0 : List ℕ} {p0 : ℕ},
                      Steps (g.word z (z + if x then 1 else 0) u (a ++ [0]) k) p0 x0 y0 →
                      Steps ((Stem.more x g r).word z u a k) p0 x0 y0 := by
                    intro x0 y0 p0 hst
                    have h1 := steps_append_right
                      (v := r.word z u (a ++ [1]) (k + g.leaves)) hst
                    have h2 := steps_append_left
                      ([.orig u (a ++ (1 :: r.last)) z]) h1
                    simpa [Stem.word] using h2
                  refine ⟨d0 :: drest, n, jg + 1, c, a', t, hcnt', hvaddr,
                    by omega, ?_, ?_, habs, ⟨p, q, hpq, hLift hp, hLift hq⟩⟩
                  · simp only [Stem.word, List.getElem?_cons_succ]
                    have hjlen : jg < (g.word z (z + if x then 1 else 0) u (a ++ [0]) k).length :=
                      (List.getElem?_eq_some_iff.mp hjget).1
                    rw [List.getElem?_append_left hjlen]
                    exact hjget
                  · intro m hjm hmi
                    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
                    have hm'g : m' <
                        (g.word z (z + if x then 1 else 0) u (a ++ [0]) k).length := by
                      omega
                    obtain ⟨bb, xx, hmidm⟩ := hmid m' (by omega) (by omega)
                    refine ⟨bb, xx, ?_⟩
                    simp only [Stem.word, List.getElem?_cons_succ]
                    rw [List.getElem?_append_left hm'g]
                    exact hmidm
          · have hge : (g.word z (z + if x then 1 else 0) u (a ++ [0]) k).length ≤ i' := by omega
            obtain ⟨ir, hir⟩ : ∃ ir,
                i' = (g.word z (z + if x then 1 else 0) u (a ++ [0]) k).length + ir :=
              ⟨i' - (g.word z (z + if x then 1 else 0) u (a ++ [0]) k).length, by omega⟩
            have hi_rw : (r.word z u (a ++ [1]) (k + g.leaves))[ir]? =
                some (Letter.miss v zm) := by
              rw [hir, List.getElem?_append_right (by omega)] at hi
              simpa using hi
            have hir_lt : ir < (r.word z u (a ++ [1]) (k + g.leaves)).length :=
              (List.getElem?_eq_some_iff.mp hi_rw).1
            obtain ⟨dr, n, jr, c, a', t, hcnt, hvaddr, hjr, hjget, hmid, habs,
              p, q, hpq, hp, hq⟩ :=
              stem_miss_any r z u (a ++ [1]) (k + g.leaves) ir v zm hi_rw
            have hLift : ∀ {x0 y0 : List ℕ} {p0 : ℕ},
                Steps (r.word z u (a ++ [1]) (k + g.leaves)) p0 x0 y0 →
                Steps ((Stem.more x g r).word z u a k) p0 x0 y0 := by
              intro x0 y0 p0 hst
              have h1 := steps_append_left
                ([.orig u (a ++ (1 :: r.last)) z] ++
                  g.word z (z + if x then 1 else 0) u (a ++ [0]) k) hst
              simpa [Stem.word, List.append_assoc] using h1
            have hIndex : ∀ {x0 y0 : List ℕ} {p0 : ℕ},
                Steps (r.word z u (a ++ [1]) (k + g.leaves)) p0 x0 y0 →
                Steps ((Stem.more x g r).word z u a k) p0 x0 y0 := hLift
            cases dr with
            | nil =>
                have hn : n = r.childCount := by
                  have hc := hcnt
                  simp only [stemCountAt, Option.some.injEq] at hc
                  omega
                refine ⟨[], (Stem.more x g r).childCount,
                  (g.word z (z + if x then 1 else 0) u (a ++ [0]) k).length + jr + 1,
                  c, a', t, rfl, ?_, ?_, ?_, ?_, habs,
                  ⟨p, q, ?_, hLift hp, hLift hq⟩⟩
                · simpa [offsetAddr] using hvaddr
                · omega
                · simp only [Stem.word, List.getElem?_cons_succ]
                  rw [getElem?_append_len_add]
                  exact hjget
                · intro m hjm hmi
                  obtain ⟨mr, hm_eq⟩ : ∃ mr,
                      m = ((g.word z (z + if x then 1 else 0) u (a ++ [0]) k).length + mr) + 1 :=
                    ⟨m - (g.word z (z + if x then 1 else 0) u (a ++ [0]) k).length - 1, by omega⟩
                  have hmr : mr < (r.word z u (a ++ [1]) (k + g.leaves)).length := by
                    have hlen := (List.getElem?_eq_some_iff.mp hjget).1
                    omega
                  obtain ⟨bb, xx, hmidm⟩ := hmid mr (by omega) (by omega)
                  refine ⟨bb, xx, ?_⟩
                  rw [hm_eq]
                  simp only [Stem.word, List.getElem?_cons_succ]
                  rw [getElem?_append_len_add]
                  exact hmidm
                · simp only [Stem.childCount]
                  omega
            | cons d0 drest =>
                have hnot : ¬ g.leaves + d0 < g.leaves := by omega
                have hsub : g.leaves + d0 - g.leaves = d0 := by omega
                have hcnt' : stemCountAt (.more x g r)
                    ((g.leaves + d0) :: drest) = some n := by
                  apply stemCountAt_more_rest x g r (g.leaves + d0) drest n hnot
                  rw [hsub]
                  exact hcnt
                have hv' : v = u ++ offsetAddr k ((g.leaves + d0) :: drest) := by
                  rw [hvaddr, offsetAddr_shift]
                refine ⟨(g.leaves + d0) :: drest, n,
                  (g.word z (z + if x then 1 else 0) u (a ++ [0]) k).length + jr + 1,
                  c, a', t, hcnt', hv', ?_, ?_, ?_, habs,
                  ⟨p, q, hpq, hLift hp, hLift hq⟩⟩
                · omega
                · simp only [Stem.word, List.getElem?_cons_succ]
                  rw [getElem?_append_len_add]
                  exact hjget
                · intro m hjm hmi
                  obtain ⟨mr, hm_eq⟩ : ∃ mr,
                      m = ((g.word z (z + if x then 1 else 0) u (a ++ [0]) k).length + mr) + 1 :=
                    ⟨m - (g.word z (z + if x then 1 else 0) u (a ++ [0]) k).length - 1, by omega⟩
                  have hmr : mr < (r.word z u (a ++ [1]) (k + g.leaves)).length := by
                    have hlen := (List.getElem?_eq_some_iff.mp hjget).1
                    omega
                  obtain ⟨bb, xx, hmidm⟩ := hmid mr (by omega) (by omega)
                  refine ⟨bb, xx, ?_⟩
                  rw [hm_eq]
                  simp only [Stem.word, List.getElem?_cons_succ]
                  rw [getElem?_append_len_add]
                  exact hmidm


private theorem branch_deep_miss (b : Branch) :
    ∀ (z y : ℤ) (u a : List ℕ) (k i : ℕ) (v : List ℕ) (zm : ℤ),
      (b.word z y u a k)[i]? = some (Letter.miss v zm) → v ≠ u →
      ∃ (d : List ℕ) (n : ℕ) (j : ℕ) (c a' : List ℕ) (t : ℤ),
        branchCountAt b d = some n ∧
        v = u ++ offsetAddr k d ∧
        j < i ∧
        (b.word z y u a k)[j]? = some (Letter.orig c a' t) ∧
        (∀ m, j < m → m < i → ∃ (bb : List ℕ) (xx : ℤ),
          (b.word z y u a k)[m]? = some (Letter.mid bb xx)) ∧
        |zm - t| ≤ 1 ∧
        ∃ p q, p + q ≤ n + 1 ∧
          Steps (b.word z y u a k) p v c ∧ Steps (b.word z y u a k) q c v := by
  intro z y u a k i v zm hi hvne
  cases b with
  | tip down s =>
      cases i with
      | zero => simp [Branch.word] at hi
      | succ i' =>
          simp only [Branch.word, List.getElem?_cons_succ] at hi
          by_cases hlt : i' <
              (s.word (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0).length
          · have hchild :
                (s.word (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0)[i']? =
                  some (Letter.miss v zm) := by
              rw [List.getElem?_append_left hlt] at hi
              exact hi
            obtain ⟨dt, n, jt, c, a', t, hcnt, hvaddr, hjt, hjget, hmid, habs,
              p, q, hpq, hp, hq⟩ :=
              stem_miss_any s (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0 i'
                v zm hchild
            have hcnt' : branchCountAt (.tip down s) (0 :: dt) = some n := by
              simpa [branchCountAt] using hcnt
            have hv' : v = u ++ offsetAddr k (0 :: dt) := by
              rw [offsetAddr_eq_append]
              simpa [offsetAddr_zero] using hvaddr
            have hLift : ∀ {x0 y0 : List ℕ} {p0 : ℕ},
                Steps (s.word (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0)
                  p0 x0 y0 →
                Steps ((Branch.tip down s).word z y u a k) p0 x0 y0 := by
              intro x0 y0 p0 hst
              have h1 := steps_append_right (v := [.mid (a ++ [1]) y]) hst
              have h2 := steps_append_left ([.mid (a ++ [1]) y]) h1
              simpa [Branch.word] using h2
            refine ⟨0 :: dt, n, jt + 1, c, a', t, hcnt', hv', by omega, ?_, ?_,
              habs, ⟨p, q, hpq, hLift hp, hLift hq⟩⟩
            · simp only [Branch.word, List.getElem?_cons_succ]
              rw [List.getElem?_append_left (by omega :
                jt < (s.word (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0).length)]
              exact hjget
            · intro m hjm hmi
              obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
              have hm'lt : m' <
                  (s.word (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0).length := by
                omega
              obtain ⟨bb, xx, hmidm⟩ := hmid m' (by omega) (by omega)
              refine ⟨bb, xx, ?_⟩
              simp only [Branch.word, List.getElem?_cons_succ]
              rw [List.getElem?_append_left hm'lt]
              exact hmidm
          · exfalso
            have hge :
                (s.word (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0).length ≤ i' := by
              omega
            rw [List.getElem?_append_right hge] at hi
            rcases Nat.eq_zero_or_pos (i' -
                (s.word (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0).length) with hz | hpos
            · rw [show i' -
                  (s.word (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0).length = 0
                  from hz, List.getElem?_cons_zero] at hi
              simp at hi
            · have hsubeq : i' -
                  (s.word (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0).length =
                  (i' - (s.word (y - if down then 1 else 0) (u ++ [k]) (a ++ [0]) 0).length - 1)
                    + 1 := by omega
              rw [hsubeq, List.getElem?_cons_succ] at hi
              simp at hi
  | fork g h =>
      cases i with
      | zero => simp [Branch.word] at hi
      | succ i' =>
          simp only [Branch.word, List.getElem?_cons_succ] at hi
          by_cases hg_lt : i' < (g.word z y u (a ++ [0]) k).length
          · have hchild : (g.word z y u (a ++ [0]) k)[i']? =
                some (Letter.miss v zm) := by
              rw [List.getElem?_append_left hg_lt] at hi
              exact hi
            obtain ⟨dg, n, jg, c, a', t, hcnt, hvaddr, hjg, hjget, hmid, habs,
              p, q, hpq, hp, hq⟩ :=
              branch_deep_miss g z y u (a ++ [0]) k i' v zm hchild hvne
            cases dg with
            | nil =>
                have : v = u := by simpa [offsetAddr] using hvaddr
                exact (hvne this).elim
            | cons d0 drest =>
                have hd0 : d0 < g.leaves := branchCountAt_head_lt g d0 drest n hcnt
                have hcnt' : branchCountAt (.fork g h) (d0 :: drest) = some n := by
                  rw [branchCountAt]
                  simp only [hd0, ↓reduceIte]
                  exact hcnt
                have hLift : ∀ {x0 y0 : List ℕ} {p0 : ℕ},
                    Steps (g.word z y u (a ++ [0]) k) p0 x0 y0 →
                    Steps ((Branch.fork g h).word z y u a k) p0 x0 y0 := by
                  intro x0 y0 p0 hst
                  have h1 := steps_append_right
                    (v := .miss u z :: (h.word z y u (a ++ [1]) (k + g.leaves) ++
                      [.mid (a ++ [2]) y])) hst
                  have h2 := steps_append_left ([.mid (a ++ [2]) y]) h1
                  simpa [Branch.word] using h2
                refine ⟨d0 :: drest, n, jg + 1, c, a', t, hcnt', hvaddr, by omega,
                  ?_, ?_, habs, ⟨p, q, hpq, hLift hp, hLift hq⟩⟩
                · simp only [Branch.word, List.getElem?_cons_succ]
                  have hjlen : jg < (g.word z y u (a ++ [0]) k).length :=
                    (List.getElem?_eq_some_iff.mp hjget).1
                  rw [List.getElem?_append_left hjlen]
                  exact hjget
                · intro m hjm hmi
                  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
                  have hm'g : m' < (g.word z y u (a ++ [0]) k).length := by omega
                  obtain ⟨bb, xx, hmidm⟩ := hmid m' (by omega) (by omega)
                  refine ⟨bb, xx, ?_⟩
                  simp only [Branch.word, List.getElem?_cons_succ]
                  rw [List.getElem?_append_left hm'g]
                  exact hmidm
          · have hge : (g.word z y u (a ++ [0]) k).length ≤ i' := by omega
            obtain ⟨d, hd_eq⟩ : ∃ d, i' = (g.word z y u (a ++ [0]) k).length + d :=
              ⟨i' - (g.word z y u (a ++ [0]) k).length, by omega⟩
            have htail : (.miss u z ::
                (h.word z y u (a ++ [1]) (k + g.leaves) ++
                  [.mid (a ++ [2]) y]))[d]? = some (Letter.miss v zm) := by
              rw [hd_eq, List.getElem?_append_right (by omega)] at hi
              simpa using hi
            rcases Nat.eq_zero_or_pos d with hd0 | hdpos
            · rw [show d = 0 from hd0, List.getElem?_cons_zero] at htail
              have hvu : v = u := by
                have hh := htail
                simp only [Option.some.injEq, Letter.miss.injEq] at hh
                exact hh.1.symm
              exact (hvne hvu).elim
            · obtain ⟨ih', hih'⟩ : ∃ ih', d = ih' + 1 := ⟨d - 1, by omega⟩
              rw [hih', List.getElem?_cons_succ] at htail
              by_cases hh_lt : ih' <
                  (h.word z y u (a ++ [1]) (k + g.leaves)).length
              · have hchild :
                    (h.word z y u (a ++ [1]) (k + g.leaves))[ih']? =
                      some (Letter.miss v zm) := by
                  rw [List.getElem?_append_left hh_lt] at htail
                  exact htail
                obtain ⟨dh, n, jh, c, a', t, hcnt, hvaddr, hjh, hjget, hmid, habs,
                  p, q, hpq, hp, hq⟩ :=
                  branch_deep_miss h z y u (a ++ [1]) (k + g.leaves) ih' v zm hchild hvne
                cases dh with
                | nil =>
                    have : v = u := by simpa [offsetAddr] using hvaddr
                    exact (hvne this).elim
                | cons d0 drest =>
                    have hd0 : d0 < h.leaves := branchCountAt_head_lt h d0 drest n hcnt
                    have hcnt' : branchCountAt (.fork g h)
                        ((g.leaves + d0) :: drest) = some n := by
                      rw [branchCountAt]
                      have hnot : ¬ g.leaves + d0 < g.leaves := by omega
                      simp only [hnot, ↓reduceIte]
                      have hsub : g.leaves + d0 - g.leaves = d0 := by omega
                      rw [hsub]
                      exact hcnt
                    have hv' : v = u ++ offsetAddr k ((g.leaves + d0) :: drest) := by
                      rw [hvaddr, offsetAddr_shift]
                    have hLift : ∀ {x0 y0 : List ℕ} {p0 : ℕ},
                        Steps (h.word z y u (a ++ [1]) (k + g.leaves)) p0 x0 y0 →
                        Steps ((Branch.fork g h).word z y u a k) p0 x0 y0 := by
                      intro x0 y0 p0 hst
                      have h1 := steps_append_right (v := [.mid (a ++ [2]) y]) hst
                      have h2 := steps_append_left ([.miss u z]) h1
                      have h3 := steps_append_left
                        (g.word z y u (a ++ [0]) k) h2
                      have h4 := steps_append_left ([.mid (a ++ [2]) y]) h3
                      simpa [Branch.word, List.append_assoc] using h4
                    refine ⟨(g.leaves + d0) :: drest, n,
                      ((g.word z y u (a ++ [0]) k).length + (jh + 1)) + 1,
                      c, a', t, hcnt', hv', ?_, ?_, ?_, habs,
                      ⟨p, q, hpq, hLift hp, hLift hq⟩⟩
                    · have hlenh : jh <
                          (h.word z y u (a ++ [1]) (k + g.leaves)).length :=
                        (List.getElem?_eq_some_iff.mp hjget).1
                      omega
                    · have hlenh : jh <
                          (h.word z y u (a ++ [1]) (k + g.leaves)).length :=
                        (List.getElem?_eq_some_iff.mp hjget).1
                      simp only [Branch.word, List.getElem?_cons_succ]
                      rw [getElem?_append_len_add]
                      rw [List.getElem?_cons_succ, List.getElem?_append_left hlenh]
                      exact hjget
                    · intro m hjm hmi
                      have hlenh : ih' <
                          (h.word z y u (a ++ [1]) (k + g.leaves)).length := hh_lt
                      obtain ⟨m', hm_eq⟩ : ∃ m',
                          m = ((g.word z y u (a ++ [0]) k).length + (m' + 1)) + 1 :=
                        ⟨m - (g.word z y u (a ++ [0]) k).length - 2, by omega⟩
                      have hm'lt : m' <
                          (h.word z y u (a ++ [1]) (k + g.leaves)).length := by omega
                      obtain ⟨bb, xx, hmidm⟩ := hmid m' (by omega) (by omega)
                      refine ⟨bb, xx, ?_⟩
                      rw [hm_eq]
                      simp only [Branch.word, List.getElem?_cons_succ]
                      rw [getElem?_append_len_add]
                      rw [List.getElem?_cons_succ, List.getElem?_append_left hm'lt]
                      exact hmidm
              · exfalso
                have hgeh : (h.word z y u (a ++ [1]) (k + g.leaves)).length ≤ ih' := by
                  omega
                rw [List.getElem?_append_right hgeh] at htail
                rcases Nat.eq_zero_or_pos (ih' -
                    (h.word z y u (a ++ [1]) (k + g.leaves)).length) with hz | hpos
                · rw [show ih' -
                      (h.word z y u (a ++ [1]) (k + g.leaves)).length = 0 from hz,
                    List.getElem?_cons_zero] at htail
                  simp at htail
                · have hsubeq : ih' -
                      (h.word z y u (a ++ [1]) (k + g.leaves)).length =
                      (ih' - (h.word z y u (a ++ [1]) (k + g.leaves)).length - 1) + 1 := by
                    omega
                  rw [hsubeq, List.getElem?_cons_succ] at htail
                  simp at htail

end

mutual
private theorem Branch.childStems_length (b : Branch) :
    (Branch.childStems b).length = b.leaves := by
  cases b with
  | tip _ s => simp [Branch.childStems, Branch.leaves]
  | fork g h =>
      simp [Branch.childStems, Branch.leaves,
        Branch.childStems_length g, Branch.childStems_length h]

private theorem Stem.childStems_length (s : Stem) :
    (Stem.childStems s).length = s.childCount := by
  cases s with
  | stop => simp [Stem.childStems, Stem.childCount]
  | more x g r =>
      simp [Stem.childStems, Stem.childCount,
        Branch.childStems_length g, Stem.childStems_length r]
end

private theorem branch_unroll_trees (b : Branch) :
    (b.unroll.2).map Record.tree =
      (Branch.childStems b).map (fun s => s.plain.tree) := by
  cases b with
  | tip down s =>
      simp [Branch.unroll, Branch.childStems, Stem.plain, closeRoot, recordNode]
  | fork g h =>
      simp [Branch.unroll, Branch.childStems, branch_unroll_trees g,
        branch_unroll_trees h, List.map_append]

private theorem stem_unroll_trees (s : Stem) :
    (s.unroll.2).map Record.tree = s.plain.tree.children := by
  cases s <;> simp [Stem.plain, Stem.unroll, closeRoot, recordNode]

private theorem stem_plain_children (s : Stem) :
    s.plain.tree.children = (Stem.childStems s).map (fun t => t.plain.tree) := by
  cases s with
  | stop => simp [Stem.plain, Stem.unroll, closeRoot, recordNode, Stem.childStems]
  | more x g r =>
      have hg := branch_unroll_trees g
      have hr := (stem_unroll_trees r).trans (stem_plain_children r)
      simp [Stem.plain, Stem.unroll, closeRoot, recordNode, Stem.childStems,
        hg, hr, List.map_append]

mutual
private theorem branchCountAt_eq_lookup (b : Branch) :
    ∀ k rest, branchCountAt b (k :: rest) =
      match (Branch.childStems b)[k]? with
      | some t => stemCountAt t rest
      | none => none := by
  intro k rest
  cases b with
  | tip down s =>
      cases k with
      | zero => simp [branchCountAt, Branch.childStems]
      | succ k => simp [branchCountAt, Branch.childStems]
  | fork g h =>
      rw [branchCountAt]
      by_cases hk : k < g.leaves
      · simp only [hk, ↓reduceIte]
        rw [branchCountAt_eq_lookup g k rest]
        have hlen : k < (Branch.childStems g).length := by
          rw [Branch.childStems_length]
          exact hk
        simp only [Branch.childStems, List.getElem?_append_left hlen]
      · simp only [hk, ↓reduceIte]
        rw [branchCountAt_eq_lookup h (k - g.leaves) rest]
        have hge : (Branch.childStems g).length ≤ k := by
          rw [Branch.childStems_length]
          omega
        simp only [Branch.childStems, List.getElem?_append_right hge,
          Branch.childStems_length]

private theorem stemCountAt_eq_lookup (s : Stem) :
    ∀ k rest, stemCountAt s (k :: rest) =
      match (Stem.childStems s)[k]? with
      | some t => stemCountAt t rest
      | none => none := by
  intro k rest
  cases s with
  | stop => simp [stemCountAt, Stem.childStems]
  | more x g r =>
      rw [stemCountAt]
      by_cases hk : k < g.leaves
      · simp only [hk, ↓reduceIte]
        rw [branchCountAt_eq_lookup g k rest]
        have hlen : k < (Branch.childStems g).length := by
          rw [Branch.childStems_length]
          exact hk
        simp only [Stem.childStems, List.getElem?_append_left hlen]
      · simp only [hk, ↓reduceIte]
        rw [stemCountAt_eq_lookup r (k - g.leaves) rest]
        have hge : (Branch.childStems g).length ≤ k := by
          rw [Branch.childStems_length]
          omega
        simp only [Stem.childStems, List.getElem?_append_right hge,
          Branch.childStems_length]
end

private theorem stemCountAt_fringe (s : Stem) :
    ∀ (d : List ℕ) (n : ℕ), stemCountAt s d = some n →
      ∃ t : PlaneTree, s.plain.tree.fringe? d = some t ∧ t.children.length = n := by
  intro d
  cases d with
  | nil =>
      intro n h
      have hn : s.childCount = n := by simpa [stemCountAt] using h
      refine ⟨s.plain.tree, by simp, ?_⟩
      rw [stem_plain_children, List.length_map, Stem.childStems_length]
      exact hn
  | cons k rest =>
      intro n h
      rw [stemCountAt_eq_lookup] at h
      cases hl : (Stem.childStems s)[k]? with
      | none =>
          rw [hl] at h
          simp at h
      | some t =>
          rw [hl] at h
          obtain ⟨s', hfr, hlen⟩ := stemCountAt_fringe t rest n h
          refine ⟨s', ?_, hlen⟩
          rw [← PlaneTree.node_children s.plain.tree, PlaneTree.fringe?_node_cons]
          rw [stem_plain_children]
          simp only [List.getElem?_map, hl, Option.map_some, Option.bind_some]
          exact hfr

/-- The number of children of a vertex, counted on the list of addresses, is the root degree of
its fringe subtree. -/
theorem vertices_countP_dropLast (t : PlaneTree) (u : List ℕ) (s : PlaneTree)
    (hs : t.fringe? u = some s) :
    t.vertices.countP (fun v => v.dropLast = u ∧ v ≠ []) = s.rootDegree := by
  have hcard := (PlaneTree.nodup_vertices t).card_eq_countP
    (P := fun v => v.dropLast = u ∧ v ≠ [])
  rw [← hcard]
  have hF : t.vertices.toFinset.filter (fun v => v.dropLast = u ∧ v ≠ []) =
      (Finset.range s.rootDegree).image (fun i => u ++ [i]) := by
    ext v
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hv, hdrop, hne⟩
      have hvEq : v = u ++ [v.getLast hne] := by
        have h := List.dropLast_concat_getLast hne
        rw [hdrop] at h
        exact h.symm
      have hvertex : t.IsVertex (u ++ [v.getLast hne]) := by
        rw [← hvEq]
        exact (PlaneTree.mem_vertices_iff t v).mp hv
      refine ⟨v.getLast hne, ?_, hvEq.symm⟩
      exact (PlaneTree.isVertex_append_singleton_iff hs _).mp hvertex
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, by simp, by simp⟩
      have hvertex : t.IsVertex (u ++ [i]) :=
        (PlaneTree.isVertex_append_singleton_iff hs i).mpr hi
      exact (PlaneTree.mem_vertices_iff t (u ++ [i])).mpr hvertex
  rw [hF, Finset.card_image_of_injective _ ?_, Finset.card_range]
  intro i j hij
  simpa using (List.append_cancel_left hij : [i] = [j])

private theorem stemCountAt_count (s : Stem) :
    ∀ (d : List ℕ) (n : ℕ), stemCountAt s d = some n →
      s.plain.tree.vertices.countP (fun v => v.dropLast = d ∧ v ≠ []) = n := by
  intro d n h
  obtain ⟨t, hfr, hlen⟩ := stemCountAt_fringe s d n h
  rw [vertices_countP_dropLast s.plain.tree d t hfr]
  exact hlen

private theorem word_miss (s : Stem) :
    ∀ (i : ℕ) (u : List ℕ) (z : ℤ),
      (s.word 0 [] [] 0)[i]? = some (.miss u z) →
      ∃ (j : ℕ) (c a : List ℕ) (y : ℤ), j < i ∧
        (s.word 0 [] [] 0)[j]? = some (.orig c a y) ∧
        (∀ k, j < k → k < i → ∃ (b : List ℕ) (x : ℤ),
          (s.word 0 [] [] 0)[k]? = some (.mid b x)) ∧ |z - y| ≤ 1 ∧
        ∃ p q, p + q ≤
          s.plain.tree.vertices.countP (fun v => v.dropLast = u ∧ v ≠ []) + 1 ∧
          Steps (s.word 0 [] [] 0) p u c ∧ Steps (s.word 0 [] [] 0) q c u := by
  intro i u z hi
  obtain ⟨d, n, j, c, a, t, hcnt, hv, hji, hjget, hmid, habs,
    p, q, hpq, hs1, hs2⟩ :=
    stem_miss_any s 0 [] [] 0 i u z hi
  have hdu : d = u := by
    have h := hv
    simpa [offsetAddr_zero] using h.symm
  have hcount : s.plain.tree.vertices.countP
      (fun v => v.dropLast = u ∧ v ≠ []) = n := by
    rw [← hdu]
    exact stemCountAt_count s d n hcnt
  refine ⟨j, c, a, t, hji, hjget, hmid, habs, p, q, ?_, hs1, hs2⟩
  rw [hcount]
  exact hpq

/-- The common word starts and ends with the same original letter, its original letters pair the
addresses of the decorated tree and of the mobile injectively, the gap between two original
letters gives the label bound, and each missing visit lies on a short circuit of the parent. -/
theorem word_facts (s : Stem) :
    let w := s.word 0 [] [] 0
    (∃ a, w[0]? = some (.orig [] a 0) ∧ w.getLast? = some (.orig [] a 0)) ∧
    (∀ (u a : List ℕ) (z : ℤ) (u' a' : List ℕ) (z' : ℤ),
      Letter.orig u a z ∈ w → Letter.orig u' a' z' ∈ w → (u = u' ↔ a = a')) ∧
    (∀ (i j : ℕ) (u a : List ℕ) (z : ℤ) (b : List ℕ) (y : ℤ), i < j →
      w[i]? = some (.orig u a z) → w[j]? = some (.mid b y) →
      (∀ k, i < k → k < j → ∀ l : Letter, w[k]? = some l → ¬ l.IsOrig) → z ≤ y) ∧
    ∀ (i : ℕ) (u : List ℕ) (z : ℤ), w[i]? = some (.miss u z) →
      ∃ (j : ℕ) (c a : List ℕ) (y : ℤ), j < i ∧ w[j]? = some (.orig c a y) ∧
        (∀ k, j < k → k < i → ∃ (b : List ℕ) (x : ℤ), w[k]? = some (.mid b x)) ∧ |z - y| ≤ 1 ∧
        ∃ p q, p + q ≤ s.plain.tree.vertices.countP (fun v => v.dropLast = u ∧ v ≠ []) + 1 ∧
          Steps w p u c ∧ Steps w q c u := by
  dsimp only
  refine ⟨word_endpoints s, ?_, ?_, ?_⟩
  · intro u a z u' a' z' hu hu'
    exact word_orig_correspondence s u a z u' a' z' hu hu'
  · intro i j u a z b y hij hi hj hno
    exact word_gap s i j u a z b y hij hi hj hno
  · intro i u z hi
    exact word_miss s i u z hi

end

end BrownianMap.TriCoding

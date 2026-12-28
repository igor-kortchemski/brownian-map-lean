/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.SplitPermDefs
public import BrownianMap.Triangulations.OrbitTransport

/-!
# Orbits after skipping darts

The permutations obtained by skipping marked vertex two-cycles preserve connectivity, while
vertices and faces split into unmarked orbits and marked darts.
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps Equiv.Perm

namespace BrownianMap.TriCoding

noncomputable section

private theorem sameCycle_apply_one {D : Type*} (f : Equiv.Perm D) (d : D) :
    f.SameCycle d (f d) :=
  ⟨1, by simp⟩

/-- A predicate invariant under a permutation of a finite type is constant on each cycle. -/
theorem iff_of_sameCycle_of_invariant {D : Type*} [Finite D] (f : Equiv.Perm D) (p : D → Prop)
    (hp : ∀ d, p (f d) ↔ p d) {a b : D} (hab : f.SameCycle a b) : p a ↔ p b := by
  obtain ⟨n, hn⟩ := hab.exists_nat_pow_eq
  have hpow : ∀ n : ℕ, p ((f ^ n) a) ↔ p a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hp, ih]
  rw [← hn]
  exact (hpow n).symm

private def orbitClassSubtypeSum {D : Type*} [Finite D] (f : Equiv.Perm D) (p : D → Prop)
    [DecidablePred p] (hp : ∀ d, p (f d) ↔ p d) :
    OrbitClass f ≃ OrbitClass (f.subtypePerm hp) ⊕
      OrbitClass (f.subtypePerm (p := fun d => ¬ p d) (fun d => not_congr (hp d))) := by
  classical
  let hp' : ∀ d, ¬ p (f d) ↔ ¬ p d := fun d => not_congr (hp d)
  let g1 : OrbitClass (f.subtypePerm hp) → OrbitClass f :=
    Quotient.map Subtype.val (fun _ _ hab => (Equiv.Perm.sameCycle_subtypePerm).1 hab)
  let g2 : OrbitClass (f.subtypePerm (p := fun d => ¬ p d) hp') → OrbitClass f :=
    Quotient.map Subtype.val (fun _ _ hab => (Equiv.Perm.sameCycle_subtypePerm).1 hab)
  let g : OrbitClass (f.subtypePerm hp) ⊕
      OrbitClass (f.subtypePerm (p := fun d => ¬ p d) hp') → OrbitClass f :=
    Sum.elim g1 g2
  have hg : Function.Bijective g := by
    constructor
    · intro x y hxy
      cases x with
      | inl x1 =>
        cases y with
        | inl y1 =>
          induction x1 using Quotient.inductionOn with
          | _ a =>
            induction y1 using Quotient.inductionOn with
            | _ b =>
              have hab : f.SameCycle a.1 b.1 := Quotient.exact hxy
              exact congrArg Sum.inl (Quotient.sound ((Equiv.Perm.sameCycle_subtypePerm).2 hab))
        | inr y2 =>
          induction y2 using Quotient.inductionOn with
          | _ b =>
            induction x1 using Quotient.inductionOn with
            | _ a =>
              have hab : f.SameCycle a.1 b.1 := Quotient.exact hxy
              have hiff := iff_of_sameCycle_of_invariant f p hp hab
              exact False.elim (b.2 (hiff.mp a.2))
      | inr x2 =>
        cases y with
        | inl y1 =>
          induction x2 using Quotient.inductionOn with
          | _ a =>
            induction y1 using Quotient.inductionOn with
            | _ b =>
              have hab : f.SameCycle a.1 b.1 := Quotient.exact hxy
              have hiff := iff_of_sameCycle_of_invariant f p hp hab
              exact False.elim (a.2 (hiff.mpr b.2))
        | inr y2 =>
          induction x2 using Quotient.inductionOn with
          | _ a =>
            induction y2 using Quotient.inductionOn with
            | _ b =>
              have hab : f.SameCycle a.1 b.1 := Quotient.exact hxy
              exact congrArg Sum.inr (Quotient.sound ((Equiv.Perm.sameCycle_subtypePerm).2 hab))
    · intro c
      induction c using Quotient.inductionOn with
      | _ d =>
        by_cases hd : p d
        · refine ⟨Sum.inl (orbit (f.subtypePerm hp) ⟨d, hd⟩), ?_⟩
          rfl
        · refine ⟨Sum.inr (orbit (f.subtypePerm hp') ⟨d, hd⟩), ?_⟩
          rfl
  exact (Equiv.ofBijective g hg).symm

/-- A finite type has twice as many elements as a fixed-point-free involution has orbits. -/
theorem card_eq_two_mul_card_orbitClass {X : Type*} [Finite X] (f : Equiv.Perm X)
    (hfix : ∀ x, f x ≠ x) (hinv : ∀ x, f (f x) = x) :
    Nat.card X = 2 * Nat.card (OrbitClass f) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype (OrbitClass f) := Fintype.ofFinite _
  have hcard_fiber : ∀ c : OrbitClass f, Nat.card {x : X // orbit f x = c} = 2 := by
    intro c
    induction c using Quotient.inductionOn with
    | _ x₀ =>
      let F := {x : X // orbit f x = orbit f x₀}
      let a : F := ⟨x₀, rfl⟩
      have hb0 : orbit f (f x₀) = orbit f x₀ :=
        Quotient.sound (sameCycle_apply_one f x₀).symm
      let b : F := ⟨f x₀, hb0⟩
      have hba : b ≠ a := by
        intro h
        exact hfix x₀ (congrArg Subtype.val h)
      have huniq : ∀ y : F, y ≠ a → y = b := by
        rintro ⟨x, hx⟩ hne
        have hsc : f.SameCycle x x₀ := Quotient.exact hx
        obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
        have hpow : ∀ n : ℕ, (f ^ n) x = x ∨ (f ^ n) x = f x := by
          intro n
          induction n with
          | zero => exact Or.inl rfl
          | succ n ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            rcases ih with h | h
            · exact Or.inr (by rw [h])
            · exact Or.inl (by rw [h, hinv])
        rcases hpow n with h | h
        · rw [hn] at h
          exact False.elim (hne (Subtype.ext h.symm))
        · rw [hn] at h
          have hx' : x = f x₀ := ((congrArg f h).trans (hinv x)).symm
          exact Subtype.ext hx'
      have h2 : Nat.card F = 2 :=
        (Nat.card_eq_two_iff' a).2 ⟨b, hba, huniq⟩
      exact h2
  have h := Nat.card_sigma (β := fun c : OrbitClass f => {x : X // orbit f x = c})
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (orbit f))] at h
  rw [h, Finset.sum_congr rfl (fun c _ => hcard_fiber c)]
  simp [Nat.card_eq_fintype_card]
  omega

private theorem SplitPerm.sigma_not_marked {D E : Type*} {α σ : Equiv.Perm D} {β τ : Equiv.Perm E}
    {M : D → Prop} {i : E ≃ {d // ¬ M d}} (h : SplitPerm α σ β τ M i)
    {d : D} (hd : ¬ M d) : ¬ M (σ d) := by
  let x := i.symm ⟨d, hd⟩
  have hx : (i x).1 = d := congrArg Subtype.val (i.apply_symm_apply ⟨d, hd⟩)
  rw [← hx, ← h.turn x]
  exact (i (τ x)).2

private theorem SplitPerm.sigma_marked {D E : Type*} {α σ : Equiv.Perm D} {β τ : Equiv.Perm E}
    {M : D → Prop} {i : E ≃ {d // ¬ M d}} (h : SplitPerm α σ β τ M i)
    {d : D} (hd : M d) : M (σ d) := by
  by_contra hnd
  let x := i.symm ⟨σ d, hnd⟩
  have hx : (i x).1 = σ d := congrArg Subtype.val (i.apply_symm_apply ⟨σ d, hnd⟩)
  have hd_eq : (i (τ x)).1 = d := by
    rw [h.turn x, hx, (h.two d hd).2]
  have hnd' : ¬ M (i (τ x)).1 := (i (τ x)).2
  rw [hd_eq] at hnd'
  exact hnd' hd

/-- When marked darts are skipped, `σ` preserves the set of marked darts. -/
theorem SplitPerm.sigma_marked_iff {D E : Type*} {α σ : Equiv.Perm D}
    {β τ : Equiv.Perm E} {M : D → Prop} {i : E ≃ {d // ¬ M d}}
    (h : SplitPerm α σ β τ M i) (d : D) : M (σ d) ↔ M d :=
  ⟨fun hσd => by
    by_contra hnd
    exact h.sigma_not_marked hnd hσd,
   h.sigma_marked⟩

private theorem SplitPerm.alpha_symm {D E : Type*} {α σ : Equiv.Perm D} {β τ : Equiv.Perm E}
    {M : D → Prop} {i : E ≃ {d // ¬ M d}} (h : SplitPerm α σ β τ M i) : α.symm = α := by
  ext d
  exact α.injective (by rw [Equiv.apply_symm_apply, h.invol])

/-- The number of vertices after skipping marked darts: twice the number of `σ`-orbits equals
twice the number of `τ`-orbits plus the number of marked darts. -/
theorem SplitPerm.vertices {D E : Type*} [Finite D] {α σ : Equiv.Perm D} {β τ : Equiv.Perm E}
    {M : D → Prop} {i : E ≃ {d // ¬ M d}} (h : SplitPerm α σ β τ M i) :
    2 * Nat.card (OrbitClass σ) = 2 * Nat.card (OrbitClass τ) + Nat.card {d // M d} := by
  classical
  have : Finite E := Finite.of_equiv {d : D // ¬ M d} i.symm
  have hM : ∀ d, M (σ d) ↔ M d := h.sigma_marked_iff
  let σM := σ.subtypePerm hM
  let σU := σ.subtypePerm (p := fun d => ¬ M d) (fun d => not_congr (hM d))
  let e_sum : OrbitClass σ ≃ OrbitClass σM ⊕ OrbitClass σU :=
    orbitClassSubtypeSum σ M hM
  have hcard_sum : Nat.card (OrbitClass σ) =
      Nat.card (OrbitClass σM) + Nat.card (OrbitClass σU) := by
    rw [Nat.card_congr e_sum, Nat.card_sum]
  have hcard_U : Nat.card (OrbitClass σU) = Nat.card (OrbitClass τ) := by
    have e_U : OrbitClass τ ≃ OrbitClass σU :=
      orbitEquivOfConj i (fun x => by
        apply Subtype.ext
        change (i (τ x)).1 = σ (i x).1
        exact h.turn x)
    exact (Nat.card_congr e_U).symm
  have hfixM : ∀ x : {d // M d}, σM x ≠ x := by
    intro x hx
    exact (h.two x.1 x.2).1 (congrArg Subtype.val hx)
  have hinvM : ∀ x : {d // M d}, σM (σM x) = x := by
    intro x
    exact Subtype.ext (h.two x.1 x.2).2
  have hcard_M : Nat.card {d // M d} = 2 * Nat.card (OrbitClass σM) :=
    card_eq_two_mul_card_orbitClass σM hfixM hinvM
  omega

/-- The permutation of the unmarked darts induced by an involution `α` is an involution. -/
theorem SplitPerm.beta_invol {D E : Type*} {α σ : Equiv.Perm D} {β τ : Equiv.Perm E}
    {M : D → Prop} {i : E ≃ {d // ¬ M d}} (h : SplitPerm α σ β τ M i)
    (x : E) : β (β x) = x := by
  by_cases hα : ¬ M (α (i x).1)
  · have hbx : (i (β x)).1 = α (i x).1 := h.direct x hα
    let y : E := i.symm ⟨α (i x).1, hα⟩
    have hy : (i y).1 = α (i x).1 :=
      congrArg Subtype.val (i.apply_symm_apply ⟨α (i x).1, hα⟩)
    have hy_eq : y = β x := by
      apply i.injective
      exact Subtype.ext (hy.trans hbx.symm)
    have hnot : ¬ M (α (i y).1) := by
      rw [hy, h.invol (i x).1]
      exact (i x).2
    have hby : (i (β y)).1 = α (i y).1 := h.direct y hnot
    have hβy : β y = x := by
      apply i.injective
      exact Subtype.ext (hby.trans (by rw [hy, h.invol]))
    rw [← hy_eq, hβy]
  · have hα' : M (α (i x).1) := not_not.mp hα
    have hbx : (i (β x)).1 = α (σ (α (i x).1)) := h.across x hα'
    have hσm : M (σ (α (i x).1)) := h.sigma_marked hα'
    have hse : ¬ M (α (σ (α (i x).1))) := h.separate _ hσm
    let y : E := i.symm ⟨α (σ (α (i x).1)), hse⟩
    have hy : (i y).1 = α (σ (α (i x).1)) :=
      congrArg Subtype.val (i.apply_symm_apply ⟨α (σ (α (i x).1)), hse⟩)
    have hy_eq : y = β x := by
      apply i.injective
      exact Subtype.ext (hy.trans hbx.symm)
    have hαy : M (α (i y).1) := by
      rw [hy, h.invol (σ (α (i x).1))]
      exact hσm
    have hby : (i (β y)).1 = α (σ (α (i y).1)) := h.across y hαy
    have hβy : β y = x := by
      apply i.injective
      exact Subtype.ext (by
        rw [hby, hy, h.invol (σ (α (i x).1)), (h.two (α (i x).1) hα').2,
          h.invol (i x).1])
    rw [← hy_eq, hβy]

private theorem SplitPerm.beta_symm {D E : Type*} {α σ : Equiv.Perm D} {β τ : Equiv.Perm E}
    {M : D → Prop} {i : E ≃ {d // ¬ M d}} (h : SplitPerm α σ β τ M i) : β.symm = β := by
  ext x
  exact β.injective (by rw [Equiv.apply_symm_apply, h.beta_invol])

private noncomputable def SplitPerm.proj {D E : Type*} {α σ : Equiv.Perm D} {β τ : Equiv.Perm E}
    {M : D → Prop} {i : E ≃ {d // ¬ M d}} (h : SplitPerm α σ β τ M i) (d : D) : E := by
  classical
  exact if hd : M d then i.symm ⟨α d, h.separate d hd⟩ else i.symm ⟨d, hd⟩

private theorem SplitPerm.proj_unmarked {D E : Type*} {α σ : Equiv.Perm D}
    {β τ : Equiv.Perm E} {M : D → Prop} {i : E ≃ {d // ¬ M d}}
    (h : SplitPerm α σ β τ M i) {d : D} (hd : ¬ M d) :
    (i (h.proj d)).1 = d := by
  classical
  simp [SplitPerm.proj, hd]

private theorem SplitPerm.proj_marked {D E : Type*} {α σ : Equiv.Perm D}
    {β τ : Equiv.Perm E} {M : D → Prop} {i : E ≃ {d // ¬ M d}}
    (h : SplitPerm α σ β τ M i) {d : D} (hd : M d) :
    (i (h.proj d)).1 = α d := by
  classical
  simp [SplitPerm.proj, hd]

private theorem SplitPerm.proj_ι {D E : Type*} {α σ : Equiv.Perm D} {β τ : Equiv.Perm E}
    {M : D → Prop} {i : E ≃ {d // ¬ M d}} (h : SplitPerm α σ β τ M i) (x : E) :
    h.proj (i x).1 = x := by
  classical
  simp [SplitPerm.proj, (i x).2, i.symm_apply_apply]

private theorem SplitPerm.ι_proj {D E : Type*} {α σ : Equiv.Perm D} {β τ : Equiv.Perm E}
    {M : D → Prop} {i : E ≃ {d // ¬ M d}} (h : SplitPerm α σ β τ M i) (d : D) :
    (i (h.proj d)).1 = d ∨ (i (h.proj d)).1 = α d := by
  classical
  by_cases hd : M d
  · right
    simp [SplitPerm.proj, hd, i.apply_symm_apply]
  · left
    simp [SplitPerm.proj, hd, i.apply_symm_apply]

private theorem SplitPerm.proj_alpha_marked {D E : Type*} {α σ : Equiv.Perm D}
    {β τ : Equiv.Perm E} {M : D → Prop} {i : E ≃ {d // ¬ M d}}
    (h : SplitPerm α σ β τ M i) {d : D} (hd : M d) :
    h.proj (α d) = h.proj d := by
  apply i.injective
  apply Subtype.ext
  change (i (h.proj (α d))).1 = (i (h.proj d)).1
  rw [h.proj_unmarked (h.separate d hd), h.proj_marked hd]

private theorem SplitPerm.proj_alpha_unmarked {D E : Type*} {α σ : Equiv.Perm D}
    {β τ : Equiv.Perm E} {M : D → Prop} {i : E ≃ {d // ¬ M d}}
    (h : SplitPerm α σ β τ M i) {d : D} (hd : ¬ M d) :
    h.proj (α d) = h.proj d ∨ h.proj (α d) = β (h.proj d) := by
  by_cases hαd : ¬ M (α d)
  · right
    apply i.injective
    apply Subtype.ext
    change (i (h.proj (α d))).1 = (i (β (h.proj d))).1
    have hx : (i (h.proj d)).1 = d := h.proj_unmarked hd
    have hαx : ¬ M (α (i (h.proj d)).1) := by
      rw [hx]
      exact hαd
    rw [h.proj_unmarked hαd, h.direct (h.proj d) hαx, hx]
  · left
    have hαd' : M (α d) := not_not.mp hαd
    apply i.injective
    apply Subtype.ext
    change (i (h.proj (α d))).1 = (i (h.proj d)).1
    rw [h.proj_marked hαd', h.proj_unmarked hd, h.invol d]

private theorem SplitPerm.proj_sigma_unmarked {D E : Type*} {α σ : Equiv.Perm D}
    {β τ : Equiv.Perm E} {M : D → Prop} {i : E ≃ {d // ¬ M d}}
    (h : SplitPerm α σ β τ M i) {d : D} (hd : ¬ M d) :
    h.proj (σ d) = τ (h.proj d) := by
  have hσd : ¬ M (σ d) := h.sigma_not_marked hd
  apply i.injective
  apply Subtype.ext
  change (i (h.proj (σ d))).1 = (i (τ (h.proj d))).1
  have hx : (i (h.proj d)).1 = d := h.proj_unmarked hd
  rw [h.proj_unmarked hσd, h.turn (h.proj d), hx]

private theorem SplitPerm.proj_sigma_marked {D E : Type*} {α σ : Equiv.Perm D}
    {β τ : Equiv.Perm E} {M : D → Prop} {i : E ≃ {d // ¬ M d}}
    (h : SplitPerm α σ β τ M i) {d : D} (hd : M d) :
    h.proj (σ d) = β (h.proj d) := by
  have hσd : M (σ d) := h.sigma_marked hd
  apply i.injective
  apply Subtype.ext
  change (i (h.proj (σ d))).1 = (i (β (h.proj d))).1
  have hx : (i (h.proj d)).1 = α d := h.proj_marked hd
  have hαx : M (α (i (h.proj d)).1) := by
    rw [hx, h.invol d]
    exact hd
  rw [h.proj_marked hσd, h.across (h.proj d) hαx, hx, h.invol d]

private theorem SplitPerm.proj_sigma_symm_unmarked {D E : Type*} {α σ : Equiv.Perm D}
    {β τ : Equiv.Perm E} {M : D → Prop} {i : E ≃ {d // ¬ M d}}
    (h : SplitPerm α σ β τ M i) {d : D} (hd : ¬ M d) :
    h.proj (σ.symm d) = τ.symm (h.proj d) := by
  have hd' : ¬ M (σ.symm d) := by
    intro hm
    have hsm := h.sigma_marked hm
    rw [Equiv.apply_symm_apply] at hsm
    exact hd hsm
  apply i.injective
  apply Subtype.ext
  change (i (h.proj (σ.symm d))).1 = (i (τ.symm (h.proj d))).1
  have hx : (i (h.proj d)).1 = d := h.proj_unmarked hd
  have hturn := h.turn (τ.symm (h.proj d))
  rw [Equiv.apply_symm_apply] at hturn
  rw [hx] at hturn
  rw [h.proj_unmarked hd', Equiv.symm_apply_eq]
  exact hturn

private theorem SplitPerm.proj_sigma_symm_marked {D E : Type*} {α σ : Equiv.Perm D}
    {β τ : Equiv.Perm E} {M : D → Prop} {i : E ≃ {d // ¬ M d}}
    (h : SplitPerm α σ β τ M i) {d : D} (hd : M d) :
    h.proj (σ.symm d) = β (h.proj d) := by
  have hd' : M (σ.symm d) := by
    by_contra hnd
    have hsm := h.sigma_not_marked hnd
    rw [Equiv.apply_symm_apply] at hsm
    exact hsm hd
  have hstep := h.proj_sigma_marked hd'
  rw [Equiv.apply_symm_apply] at hstep
  calc
    h.proj (σ.symm d) = β (β (h.proj (σ.symm d))) := (h.beta_invol _).symm
    _ = β (h.proj d) := by rw [← hstep]

private theorem SplitPerm.proj_foldl {D E : Type*} {α σ : Equiv.Perm D} {β τ : Equiv.Perm E}
    {M : D → Prop} {i : E ≃ {d // ¬ M d}} (h : SplitPerm α σ β τ M i) :
    ∀ (hs : List (Equiv.Perm D)) (d : D),
      (∀ g ∈ hs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) →
      ∃ gs : List (Equiv.Perm E),
        (∀ g ∈ gs, g = β ∨ g = β.symm ∨ g = τ ∨ g = τ.symm) ∧
        gs.foldl (fun z g => g z) (h.proj d) = h.proj (hs.foldl (fun z g => g z) d) := by
  intro hs
  induction hs with
  | nil =>
    intro d _
    exact ⟨[], by simp, rfl⟩
  | cons g hs ih =>
    intro d hg
    have hg_head : g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm :=
      hg g List.mem_cons_self
    have hg_tail : ∀ g' ∈ hs, g' = α ∨ g' = α.symm ∨ g' = σ ∨ g' = σ.symm :=
      fun g' hg' => hg g' (List.mem_cons_of_mem g hg')
    obtain ⟨gs', hgs', hfold'⟩ := ih (g d) hg_tail
    have hpre : ∃ pre : List (Equiv.Perm E),
        (∀ z ∈ pre, z = β ∨ z = β.symm ∨ z = τ ∨ z = τ.symm) ∧
        pre.foldl (fun z g => g z) (h.proj d) = h.proj (g d) := by
      rcases hg_head with rfl | rfl | rfl | rfl
      · by_cases hd : M d
        · exact ⟨[], by simp, (h.proj_alpha_marked hd).symm⟩
        · rcases h.proj_alpha_unmarked hd with h1 | h2
          · exact ⟨[], by simp, h1.symm⟩
          · exact ⟨[β], by simp, h2.symm⟩
      · rw [h.alpha_symm]
        by_cases hd : M d
        · exact ⟨[], by simp, (h.proj_alpha_marked hd).symm⟩
        · rcases h.proj_alpha_unmarked hd with h1 | h2
          · exact ⟨[], by simp, h1.symm⟩
          · exact ⟨[β], by simp, h2.symm⟩
      · by_cases hd : M d
        · exact ⟨[β], by simp, (h.proj_sigma_marked hd).symm⟩
        · exact ⟨[τ], by simp, (h.proj_sigma_unmarked hd).symm⟩
      · by_cases hd : M d
        · exact ⟨[β], by simp, (h.proj_sigma_symm_marked hd).symm⟩
        · exact ⟨[τ.symm], by simp, (h.proj_sigma_symm_unmarked hd).symm⟩
    obtain ⟨pre, hpre_mem, hpre_fold⟩ := hpre
    refine ⟨pre ++ gs', ?_, ?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hpre_mem z hz
      · exact hgs' z hz
    · rw [List.foldl_append, hpre_fold]
      exact hfold'

private theorem SplitPerm.lift_foldl {D E : Type*} {α σ : Equiv.Perm D} {β τ : Equiv.Perm E}
    {M : D → Prop} {i : E ≃ {d // ¬ M d}} (h : SplitPerm α σ β τ M i) :
    ∀ (gs : List (Equiv.Perm E)) (x : E),
      (∀ g ∈ gs, g = β ∨ g = β.symm ∨ g = τ ∨ g = τ.symm) →
      ∃ hs : List (Equiv.Perm D),
        (∀ g ∈ hs, g = α ∨ g = α.symm ∨ g = σ ∨ g = σ.symm) ∧
        hs.foldl (fun z g => g z) (i x).1 =
          (i (gs.foldl (fun z g => g z) x)).1 := by
  intro gs
  induction gs with
  | nil =>
    intro x _
    exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    intro x hg
    have hg_head : g = β ∨ g = β.symm ∨ g = τ ∨ g = τ.symm :=
      hg g List.mem_cons_self
    have hg_tail : ∀ g' ∈ gs, g' = β ∨ g' = β.symm ∨ g' = τ ∨ g' = τ.symm :=
      fun g' hg' => hg g' (List.mem_cons_of_mem g hg')
    obtain ⟨hs', hhs', hfold'⟩ := ih (g x) hg_tail
    have hpre : ∃ pre : List (Equiv.Perm D),
        (∀ z ∈ pre, z = α ∨ z = α.symm ∨ z = σ ∨ z = σ.symm) ∧
        pre.foldl (fun z g => g z) (i x).1 = (i (g x)).1 := by
      rcases hg_head with rfl | rfl | rfl | rfl
      · by_cases hα : ¬ M (α (i x).1)
        · exact ⟨[α], by simp, by simpa using (h.direct x hα).symm⟩
        · have hα' : M (α (i x).1) := not_not.mp hα
          exact ⟨[α, σ, α], by simp, by simpa using (h.across x hα').symm⟩
      · rw [h.beta_symm]
        by_cases hα : ¬ M (α (i x).1)
        · exact ⟨[α], by simp, by simpa using (h.direct x hα).symm⟩
        · have hα' : M (α (i x).1) := not_not.mp hα
          exact ⟨[α, σ, α], by simp, by simpa using (h.across x hα').symm⟩
      · exact ⟨[σ], by simp, by simpa using (h.turn x).symm⟩
      · refine ⟨[σ.symm], by simp, ?_⟩
        simp only [List.foldl_cons, List.foldl_nil]
        have hturn := h.turn (τ.symm x)
        rw [Equiv.apply_symm_apply] at hturn
        rw [Equiv.symm_apply_eq]
        exact hturn
    obtain ⟨pre, hpre_mem, hpre_fold⟩ := hpre
    refine ⟨pre ++ hs', ?_, ?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hpre_mem z hz
      · exact hhs' z hz
    · rw [List.foldl_append, hpre_fold]
      exact hfold'

/-- The rotation system `(α, σ)` is rotationally connected if and only if `(β, τ)` is. -/
theorem SplitPerm.connected_iff {D E : Type*} {α σ : Equiv.Perm D}
    {β τ : Equiv.Perm E} {M : D → Prop} {i : E ≃ {d // ¬ M d}} (h : SplitPerm α σ β τ M i) :
    RotationConnected α σ ↔ RotationConnected β τ := by
  constructor
  · intro hconn x y
    obtain ⟨hs, hhs, hfold⟩ := hconn (i x).1 (i y).1
    obtain ⟨gs, hgs, hfold'⟩ := h.proj_foldl hs (i x).1 hhs
    rw [hfold, h.proj_ι x, h.proj_ι y] at hfold'
    exact ⟨gs, hgs, hfold'⟩
  · intro hconn d e
    obtain ⟨gs, hgs, hfold⟩ := hconn (h.proj d) (h.proj e)
    obtain ⟨hs, hhs, hfold'⟩ := h.lift_foldl gs (h.proj d) hgs
    rw [hfold] at hfold'
    have hstart : ∃ pre : List (Equiv.Perm D),
        (∀ z ∈ pre, z = α ∨ z = α.symm ∨ z = σ ∨ z = σ.symm) ∧
        pre.foldl (fun z g => g z) d = (i (h.proj d)).1 := by
      rcases h.ι_proj d with h1 | h1
      · exact ⟨[], by simp, h1.symm⟩
      · exact ⟨[α], by simp, by simpa using h1.symm⟩
    have hend : ∃ post : List (Equiv.Perm D),
        (∀ z ∈ post, z = α ∨ z = α.symm ∨ z = σ ∨ z = σ.symm) ∧
        post.foldl (fun z g => g z) (i (h.proj e)).1 = e := by
      rcases h.ι_proj e with h1 | h1
      · exact ⟨[], by simp, h1⟩
      · exact ⟨[α], by simp, by simp [h1, h.invol e]⟩
    obtain ⟨pre, hpre_mem, hpre_fold⟩ := hstart
    obtain ⟨post, hpost_mem, hpost_fold⟩ := hend
    refine ⟨pre ++ (hs ++ post), ?_, ?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hpre_mem z hz
      · rcases List.mem_append.mp hz with hz | hz
        · exact hhs z hz
        · exact hpost_mem z hz
    · rw [List.foldl_append, hpre_fold, List.foldl_append, hfold', hpost_fold]

private theorem SplitPerm.phi_not_marked {D E : Type*} {α σ : Equiv.Perm D}
    {β τ : Equiv.Perm E} {M : D → Prop} {i : E ≃ {d // ¬ M d}}
    (h : SplitPerm α σ β τ M i) {d : D} (hd : M d) :
    ¬ M ((α.trans σ) d) := by
  change ¬ M (σ (α d))
  exact h.sigma_not_marked (h.separate d hd)

private theorem SplitPerm.psi_direct {D E : Type*} {α σ : Equiv.Perm D} {β τ : Equiv.Perm E}
    {M : D → Prop} {i : E ≃ {d // ¬ M d}} (h : SplitPerm α σ β τ M i)
    (x : E) (hα : ¬ M (α (i x).1)) :
    (i ((β.trans τ) x)).1 = (α.trans σ) (i x).1 := by
  change (i (τ (β x))).1 = σ (α (i x).1)
  rw [h.turn (β x), h.direct x hα]

private theorem SplitPerm.psi_twice {D E : Type*} {α σ : Equiv.Perm D} {β τ : Equiv.Perm E}
    {M : D → Prop} {i : E ≃ {d // ¬ M d}} (h : SplitPerm α σ β τ M i)
    (x : E) (hα : M (α (i x).1)) :
    (i ((β.trans τ) x)).1 = (α.trans σ) ((α.trans σ) (i x).1) := by
  change (i (τ (β x))).1 = σ (α (σ (α (i x).1)))
  rw [h.turn (β x), h.across x hα]

private theorem SplitPerm.psi_step_sameCycle {D E : Type*} {α σ : Equiv.Perm D}
    {β τ : Equiv.Perm E} {M : D → Prop} {i : E ≃ {d // ¬ M d}}
    (h : SplitPerm α σ β τ M i) (x : E) :
    SameCycle (α.trans σ) (i x).1 (i ((β.trans τ) x)).1 := by
  by_cases hα : ¬ M (α (i x).1)
  · rw [h.psi_direct x hα]
    exact sameCycle_apply_one (α.trans σ) (i x).1
  · have hα' : M (α (i x).1) := not_not.mp hα
    rw [h.psi_twice x hα']
    exact (sameCycle_apply_one (α.trans σ) (i x).1).trans
      (sameCycle_apply_one (α.trans σ) ((α.trans σ) (i x).1))

private theorem SplitPerm.psi_sameCycle_imp_phi {D E : Type*} [Finite D]
    {α σ : Equiv.Perm D} {β τ : Equiv.Perm E} {M : D → Prop} {i : E ≃ {d // ¬ M d}}
    (h : SplitPerm α σ β τ M i) {x y : E}
    (hxy : SameCycle (β.trans τ) x y) :
    SameCycle (α.trans σ) (i x).1 (i y).1 := by
  have : Finite E := Finite.of_equiv {d : D // ¬ M d} i.symm
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  have hpow : ∀ n : ℕ, SameCycle (α.trans σ) (i x).1
      (i (((β.trans τ) ^ n) x)).1 := by
    intro n
    induction n with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (h.psi_step_sameCycle (((β.trans τ) ^ n) x))
  have hres := hpow n
  rw [hn] at hres
  exact hres

private theorem SplitPerm.phi_pow_step {D E : Type*} {α σ : Equiv.Perm D} {β τ : Equiv.Perm E}
    {M : D → Prop} {i : E ≃ {d // ¬ M d}} (h : SplitPerm α σ β τ M i) (x : E) :
    ∀ n : ℕ, (∃ y : E, (i y).1 = ((α.trans σ : Equiv.Perm D) ^ n) (i x).1 ∧
        SameCycle (β.trans τ) x y) ∨
      (∃ y : E, M (((α.trans σ : Equiv.Perm D) ^ n) (i x).1) ∧
        (i y).1 = (α.trans σ) (((α.trans σ : Equiv.Perm D) ^ n) (i x).1) ∧
        SameCycle (β.trans τ) x y) := by
  intro n
  induction n with
  | zero =>
    left
    exact ⟨x, by simp, Equiv.Perm.SameCycle.refl _ _⟩
  | succ n ih =>
    rcases ih with ⟨y, hy, hcy⟩ | ⟨y, hMy, hy, hcy⟩
    · by_cases hα : ¬ M (α (i y).1)
      · left
        refine ⟨(β.trans τ) y, ?_, hcy.trans (sameCycle_apply_one (β.trans τ) y)⟩
        rw [h.psi_direct y hα, hy, pow_succ', Equiv.Perm.mul_apply]
      · right
        have hα' : M (α (i y).1) := not_not.mp hα
        refine ⟨(β.trans τ) y, ?_, ?_, hcy.trans (sameCycle_apply_one (β.trans τ) y)⟩
        · rw [pow_succ', Equiv.Perm.mul_apply, ← hy]
          change M (σ (α (i y).1))
          exact h.sigma_marked hα'
        · rw [h.psi_twice y hα', pow_succ', Equiv.Perm.mul_apply, ← hy]
    · left
      refine ⟨y, ?_, hcy⟩
      rw [hy, pow_succ', Equiv.Perm.mul_apply]

private theorem SplitPerm.phi_sameCycle_imp_psi {D E : Type*} [Finite D]
    {α σ : Equiv.Perm D} {β τ : Equiv.Perm E} {M : D → Prop} {i : E ≃ {d // ¬ M d}}
    (h : SplitPerm α σ β τ M i) {x y : E}
    (hxy : SameCycle (α.trans σ) (i x).1 (i y).1) :
    SameCycle (β.trans τ) x y := by
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  rcases h.phi_pow_step x n with ⟨z, hz, hxz⟩ | ⟨z, hMz, hz, hxz⟩
  · have hz_eq : z = y := i.injective (Subtype.ext (hz.trans hn))
    rwa [hz_eq] at hxz
  · have hMy : M (i y).1 := by
      rw [← hn]
      exact hMz
    exact False.elim ((i y).2 hMy)

/-- Faces of `(β, τ)` correspond to faces of `(α, σ)` by first return, and the degree of each
face increases by the number of marked darts it contains. -/
theorem SplitPerm.faces {D E : Type*} [Finite D] {α σ : Equiv.Perm D} {β τ : Equiv.Perm E}
    {M : D → Prop} {i : E ≃ {d // ¬ M d}} (h : SplitPerm α σ β τ M i) :
    ∃ F : OrbitClass (β.trans τ) ≃ OrbitClass (α.trans σ),
      (∀ x, F (orbit (β.trans τ) x) = orbit (α.trans σ) (i x).1) ∧
      ∀ f, Nat.card {d // orbit (α.trans σ) d = F f} =
        Nat.card {x // orbit (β.trans τ) x = f} +
          Nat.card {d // M d ∧ orbit (α.trans σ) d = F f} := by
  classical
  have : Finite E := Finite.of_equiv {d : D // ¬ M d} i.symm
  let φ : Equiv.Perm D := α.trans σ
  let ψ : Equiv.Perm E := β.trans τ
  let F_map : OrbitClass ψ → OrbitClass φ :=
    Quotient.map (fun x => (i x).1) (fun _ _ hab => h.psi_sameCycle_imp_phi hab)
  have F_inj : Function.Injective F_map := by
    intro c1 c2 hc
    induction c1 using Quotient.inductionOn with
    | _ x =>
      induction c2 using Quotient.inductionOn with
      | _ y =>
        have hc' : orbit φ (i x).1 = orbit φ (i y).1 := hc
        exact Quotient.sound (h.phi_sameCycle_imp_psi (Quotient.exact hc'))
  have F_surj : Function.Surjective F_map := by
    intro c
    induction c using Quotient.inductionOn with
    | _ d =>
      by_cases hd : M d
      · have hφd : ¬ M (φ d) := h.phi_not_marked hd
        refine ⟨orbit ψ (i.symm ⟨φ d, hφd⟩), ?_⟩
        change orbit φ (i (i.symm ⟨φ d, hφd⟩)).1 = orbit φ d
        rw [congrArg Subtype.val (i.apply_symm_apply ⟨φ d, hφd⟩)]
        exact (Quotient.sound (sameCycle_apply_one φ d)).symm
      · refine ⟨orbit ψ (i.symm ⟨d, hd⟩), ?_⟩
        change orbit φ (i (i.symm ⟨d, hd⟩)).1 = orbit φ d
        rw [congrArg Subtype.val (i.apply_symm_apply ⟨d, hd⟩)]
  let F : OrbitClass ψ ≃ OrbitClass φ := Equiv.ofBijective F_map ⟨F_inj, F_surj⟩
  have hF_orbit : ∀ x : E, F (orbit ψ x) = orbit φ (i x).1 := fun _ => rfl
  have hF_inj : Function.Injective F := F.injective
  refine ⟨F, hF_orbit, fun f => ?_⟩
  let C := F f
  have hsplit : Nat.card {d // orbit φ d = C} =
      Nat.card {d : {d // orbit φ d = C} // M d.1} +
        Nat.card {d : {d // orbit φ d = C} // ¬ M d.1} := by
    rw [Nat.card_congr
      (Equiv.sumCompl (fun d : {d // orbit φ d = C} => M d.1)).symm, Nat.card_sum]
  have hMcard : Nat.card {d : {d // orbit φ d = C} // M d.1} =
      Nat.card {d // M d ∧ orbit φ d = C} := by
    apply Nat.card_congr
    exact
      { toFun := fun d => ⟨d.1.1, d.2, d.1.2⟩
        invFun := fun d => ⟨⟨d.1, d.2.2⟩, d.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let e_unmarked : {d : {d // orbit φ d = C} // ¬ M d.1} ≃ {x // orbit ψ x = f} :=
  { toFun := fun d =>
      ⟨i.symm ⟨d.1.1, d.2⟩, by
        apply hF_inj
        rw [hF_orbit (i.symm ⟨d.1.1, d.2⟩)]
        rw [congrArg Subtype.val (i.apply_symm_apply ⟨d.1.1, d.2⟩)]
        exact d.1.2⟩
    invFun := fun x =>
      ⟨⟨(i x.1).1, by
        have hF := hF_orbit x.1
        rw [x.2] at hF
        exact hF.symm⟩, (i x.1).2⟩
    left_inv := fun d => by
      apply Subtype.ext
      apply Subtype.ext
      simp
    right_inv := fun x => by
      apply Subtype.ext
      simp }
  have hUnmarked : Nat.card {d : {d // orbit φ d = C} // ¬ M d.1} =
      Nat.card {x // orbit ψ x = f} := Nat.card_congr e_unmarked
  rw [hsplit, hMcard, hUnmarked]
  change Nat.card {d // M d ∧ orbit φ d = C} + Nat.card {x // orbit ψ x = f} =
    Nat.card {x // orbit ψ x = f} + Nat.card {d // M d ∧ orbit φ d = C}
  rw [Nat.add_comm]

end

end BrownianMap.TriCoding

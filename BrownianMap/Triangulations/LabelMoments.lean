/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodeDefs
public import BrownianMap.Triangulations.Increments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Pi
import all BGW.RandomMaps.LabelledMobileAuxBase

/-!
# Moments of the label differences, given the tree

Bounds the even moments of the difference of the labels at two vertices, given the tree, by a
constant times the `q`-th power of their graph distance.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

private lemma integral_pi_unique_eval {κ : Type} (a : κ)
    {α : κ → Type} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : α a → ℝ) :
    ∫ y : (∀ i : {i : κ // i = a}, α i), f (y ⟨a, rfl⟩) ∂
        (Measure.pi fun i : {i : κ // i = a} => μ i) =
      ∫ z : α a, f z ∂(μ a) := by
  let _ : Unique {i : κ // i = a} :=
    { default := ⟨a, rfl⟩
      uniq := fun x => Subtype.ext x.2 }
  let e := MeasurableEquiv.piUnique (fun i : {i : κ // i = a} => α i)
  have hmp : MeasurePreserving e (Measure.pi fun i : {i : κ // i = a} => μ i)
      (μ a) := measurePreserving_piUnique (fun i : {i : κ // i = a} => μ i.1)
  have he : ∀ y : (∀ i : {i : κ // i = a}, α i), e y = y ⟨a, rfl⟩ := by
    intro y
    change y default = y ⟨a, rfl⟩
    rfl
  calc
    ∫ y, f (y ⟨a, rfl⟩) ∂(Measure.pi fun i : {i : κ // i = a} => μ i)
        = ∫ y, f (e y) ∂(Measure.pi fun i : {i : κ // i = a} => μ i) := by
            refine integral_congr_ae ?_
            exact ae_of_all _ fun y => congrArg f (he y).symm
    _ = ∫ z, f z ∂(μ a) := hmp.integral_comp' f

private lemma integral_pi_subtype {κ : Type} [Fintype κ]
    {α : κ → Type} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] [∀ i, Finite (α i)]
    {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)]
    (p : κ → Prop) [DecidablePred p]
    (F : ((i : {i // p i}) → α i) → ℝ) :
    ∫ x : (∀ i, α i), F (fun i : {i // p i} => x i.1) ∂(Measure.pi μ) =
      ∫ y : ((i : {i // p i}) → α i), F y ∂(Measure.pi fun i : {i // p i} => μ i.1) := by
  classical
  let _ : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  have : Fintype (∀ i, α i) := Pi.instFintype
  have : Finite (∀ i, α i) := Finite.of_fintype _
  have : Fintype (∀ i : {i // p i}, α i) := Pi.instFintype
  have : Finite (∀ i : {i // p i}, α i) := Finite.of_fintype _
  have : Fintype (∀ i : {i // ¬ p i}, α i) := Pi.instFintype
  have : Finite (∀ i : {i // ¬ p i}, α i) := Finite.of_fintype _
  let e := MeasurableEquiv.piEquivPiSubtypeProd α p
  have hmp : MeasurePreserving e (Measure.pi μ)
      ((Measure.pi fun i : {i // p i} => μ i).prod
        (Measure.pi fun i : {i // ¬ p i} => μ i)) :=
    measurePreserving_piEquivPiSubtypeProd (μ := μ) p
  have h1 : ∫ x : (∀ i, α i), F (fun i : {i // p i} => x i.1) ∂(Measure.pi μ) =
      ∫ y : ((∀ i : {i // p i}, α i) × (∀ i : {i // ¬ p i}, α i)),
        F (fun i : {i // p i} => (e.symm y) i.1) ∂
          ((Measure.pi fun i : {i // p i} => μ i).prod
            (Measure.pi fun i : {i // ¬ p i} => μ i)) :=
    (hmp.symm.integral_comp' (fun x => F (fun i : {i // p i} => x i.1))).symm
  have h2 : ∀ y : ((∀ i : {i // p i}, α i) × (∀ i : {i // ¬ p i}, α i)),
      F (fun i : {i // p i} => (e.symm y) i.1) = F y.1 := by
    intro y
    congr 1
    funext i
    change (Equiv.piEquivPiSubtypeProd p α).symm y i.1 = y.1 i
    simp [Equiv.piEquivPiSubtypeProd, i.2]
  rw [h1]
  simp_rw [h2]
  rw [integral_prod (fun y => F y.1) (Integrable.of_finite)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma abs_integral_pow_le {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) (n : ℕ) :
    |∫ x, f x ^ n ∂μ| ≤ M ^ n := by
  calc
    |∫ x, f x ^ n ∂μ| ≤ ∫ x, |f x ^ n| ∂μ := abs_integral_le_integral_abs
    _ = ∫ x, |f x| ^ n ∂μ := by simp_rw [abs_pow]
    _ ≤ ∫ x, M ^ n ∂μ := by
          refine integral_mono (Integrable.of_finite) (integrable_const _) ?_
          intro x
          exact pow_le_pow_left₀ (abs_nonneg _) (hf x) n
    _ = M ^ n := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma abs_pow_le_one_add_pow_even (z : ℝ) {m k : ℕ} (hm : m ≤ 2 * k) :
    |z| ^ m ≤ 1 + z ^ (2 * k) := by
  by_cases h1 : |z| ≤ 1
  · have h2 : |z| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg z) h1
    have hpos : 0 ≤ z ^ (2 * k) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg z) k
    linarith
  · have h1' : 1 < |z| := lt_of_not_ge h1
    have h2 : |z| ^ m ≤ |z| ^ (2 * k) := pow_le_pow_right₀ h1'.le hm
    have hpos : 0 ≤ z ^ (2 * k) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg z) k
    have h3 : z ^ (2 * k) = |z| ^ (2 * k) := by
      rw [← abs_pow, abs_of_nonneg hpos]
    linarith



private lemma measure_pi_fintype_congr {ι : Type} {α : ι → Type} (m : ∀ i, MeasurableSpace (α i))
    (μ : ∀ i, Measure (α i)) (F G : Fintype ι) :
    @Measure.pi ι α F m μ = @Measure.pi ι α G m μ := by
  rw [Subsingleton.elim F G]

private lemma sum_range_add_two (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 2), f j = f 0 + f 1 + ∑ j ∈ Finset.range n, f (j + 2) := by
  change ∑ j ∈ Finset.range ((n + 1) + 1), f j = _
  rw [Finset.sum_range_succ']
  have h := Finset.sum_range_succ' (fun j => f (j + 1)) n
  have h' : ∑ j ∈ Finset.range n, f ((j + 1) + 1) =
      ∑ j ∈ Finset.range n, f (j + 2) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
  rw [h, h']
  ring

private lemma exists_integral_pi_sum_pow_le (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {κ : Type} [Fintype κ] [DecidableEq κ]
      {α : κ → Type} [∀ i, MeasurableSpace (α i)]
      [∀ i, MeasurableSingletonClass (α i)] [∀ i, Finite (α i)]
      (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
      (X : (i : κ) → α i → ℝ),
      (∀ i a, |X i a| ≤ 2) →
      (∀ i, ∫ a, X i a ∂(μ i) = 0) →
      ∫ x : (∀ i, α i), (∑ i, X i (x i)) ^ (2 * q) ∂(Measure.pi μ)
        ≤ C * (Fintype.card κ : ℝ) ^ q := by
  induction q with
  | zero =>
      refine ⟨1, zero_le_one, ?_⟩
      intro κ _ _ α _ _ _ μ _ X _ _
      have h : ∫ x : (∀ i, α i), (∑ i, X i (x i)) ^ (2 * 0) ∂(Measure.pi μ) = 1 := by
        simp only [mul_zero, pow_zero]
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [h]
      simp
  | succ q ih =>
      obtain ⟨Cq, hCq_nonneg, hCq⟩ := ih
      let Q := q + 1
      let C : ℝ := (2 : ℝ) ^ (2 * Q) +
        ((2 * Q : ℕ) : ℝ) * (2 : ℝ) ^ (4 * Q) * (1 + Cq)
      have hC_nonneg : 0 ≤ C := by
        dsimp [C]
        positivity
      refine ⟨C, hC_nonneg, ?_⟩
      intro κ _ _ α _ _ _ μ _ X hbound hcenter
      classical
      -- inner induction on the cardinality of the index type
      have hind : ∀ n : ℕ,
          ∀ {κ : Type} [Fintype κ] [DecidableEq κ]
            {α : κ → Type} [∀ i, MeasurableSpace (α i)]
            [∀ i, MeasurableSingletonClass (α i)] [∀ i, Finite (α i)]
            (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
            (X : (i : κ) → α i → ℝ),
            (∀ i a, |X i a| ≤ 2) →
            (∀ i, ∫ a, X i a ∂(μ i) = 0) →
            Fintype.card κ = n →
            ∫ x : (∀ i, α i), (∑ i, X i (x i)) ^ (2 * Q) ∂(Measure.pi μ)
              ≤ C * (n : ℝ) ^ Q := by
        intro n
        induction n with
        | zero =>
            intro κ _ _ α _ _ _ μ _ X _ _ hcard
            have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard
            have hzero : ∀ x : (∀ i, α i), (∑ i, X i (x i)) ^ (2 * Q) = 0 := by
              intro x
              simp only [Finset.univ_eq_empty, Finset.sum_empty]
              exact zero_pow (by dsimp [Q]; omega)
            simp_rw [hzero]
            have h0 : ∫ x : (∀ i, α i), (0 : ℝ) ∂(Measure.pi μ) = 0 := by simp
            rw [h0]
            simp [Q]
        | succ n ih_n =>
            intro κ _ _ α _ _ _ μ _ X hbound hcenter hcard
            have hpos : 0 < Fintype.card κ := by omega
            obtain ⟨a⟩ : Nonempty κ := Fintype.card_pos_iff.mp hpos
            let _ : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
            let p : κ → Prop := fun i => i = a
            let _ : Fintype {i : κ // p i} := Subtype.fintype p
            let _ : Fintype {i : κ // ¬ p i} := Subtype.fintype (fun i => ¬ p i)
            let A := (∀ i : {i : κ // p i}, α i)
            let B := (∀ i : {i : κ // ¬ p i}, α i)
            let μA : Measure A := Measure.pi fun i : {i : κ // p i} => μ i.1
            let μB : Measure B := Measure.pi fun i : {i : κ // ¬ p i} => μ i.1
            let Y : A → ℝ := fun y => X a (y ⟨a, rfl⟩)
            let Z : B → ℝ := fun y => ∑ i : {i : κ // ¬ p i}, X i.1 (y i)
            have : Fintype A := Pi.instFintype
            have : Finite A := Finite.of_fintype _
            have : Fintype B := Pi.instFintype
            have : Finite B := Finite.of_fintype _
            have : Finite (A × B) := inferInstance
            have hcardB : Fintype.card {i : κ // ¬ p i} = n := by
              have h1 : Fintype.card {i : κ // p i} = 1 := Fintype.card_subtype_eq a
              rw [Fintype.card_subtype_compl p, hcard, h1]
              simp
            have hboundB : ∀ i : {i : κ // ¬ p i}, ∀ z : α i.1, |X i.1 z| ≤ 2 :=
              fun i z => hbound i.1 z
            have hcenterB : ∀ i : {i : κ // ¬ p i}, ∫ z, X i.1 z ∂(μ i.1) = 0 :=
              fun i => hcenter i.1
            have hYbound : ∀ y : A, |Y y| ≤ 2 := fun y => hbound a (y ⟨a, rfl⟩)
            have hYcenter : ∫ y : A, Y y ∂μA = 0 := by
              have h := integral_pi_unique_eval a μ (fun z => X a z)
              have hc := h.trans (hcenter a)
              convert hc using 2
              exact (measure_pi_fintype_congr _ _ (Fintype.subtypeEq a) (Subtype.fintype p)).symm
            have hZcenter : ∫ y : B, Z y ∂μB = 0 := by
              have h1 : ∫ y : B, Z y ∂μB =
                  ∑ i : {i : κ // ¬ p i}, ∫ y : B, X i.1 (y i) ∂μB := by
                dsimp [Z]
                rw [integral_finsetSum]
                · intro i _
                  exact Integrable.of_finite
              rw [h1]
              refine Finset.sum_eq_zero fun i _ => ?_
              rw [integral_comp_eval (μ := fun j : {j : κ // ¬ p j} => μ j.1)]
              · exact hcenter i.1
              · exact AEStronglyMeasurable.of_discrete
            let e := MeasurableEquiv.piEquivPiSubtypeProd α p
            have hmp : MeasurePreserving e (Measure.pi μ) (μA.prod μB) := by
              simpa [A, B, μA, μB, e] using measurePreserving_piEquivPiSubtypeProd (μ := μ) p
            have hsplit_sum : ∀ y : A × B,
                (∑ i : κ, X i ((e.symm y) i)) = Y y.1 + Z y.2 := by
              intro y
              rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => X i ((e.symm y) i)) a]
              congr 1
              · congr 1
                change (Equiv.piEquivPiSubtypeProd p α).symm y a = y.1 ⟨a, rfl⟩
                simp [Equiv.piEquivPiSubtypeProd, p]
              · refine Finset.sum_congr rfl fun i _ => ?_
                congr 1
                change (Equiv.piEquivPiSubtypeProd p α).symm y i.1 = y.2 i
                simp [Equiv.piEquivPiSubtypeProd, p, i.2]
            have h_int_eq :
                ∫ x : (∀ i, α i), (∑ i, X i (x i)) ^ (2 * Q) ∂(Measure.pi μ) =
                  ∫ y : A × B, (Y y.1 + Z y.2) ^ (2 * Q) ∂(μA.prod μB) := by
              have h1 := (hmp.symm.integral_comp'
                (fun x : (∀ i, α i) => (∑ i, X i (x i)) ^ (2 * Q))).symm
              rw [h1]
              refine integral_congr_ae (ae_of_all _ fun y => ?_)
              dsimp only
              rw [hsplit_sum y]
            let T : ℕ → ℝ := fun j =>
              (Nat.choose (2 * Q) j : ℝ) *
                ((∫ y1 : A, (Y y1) ^ j ∂μA) *
                  ∫ y2 : B, (Z y2) ^ (2 * Q - j) ∂μB)
            have hYpow0 : ∫ y1 : A, (Y y1) ^ 0 ∂μA = 1 := by
              simp only [pow_zero]
              rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
            have hZpow0 : ∫ y2 : B, (Z y2) ^ 0 ∂μB = 1 := by
              simp only [pow_zero]
              rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
            have hYpow1 : ∫ y1 : A, (Y y1) ^ 1 ∂μA = 0 := by
              simpa using hYcenter
            have hT1 : T 1 = 0 := by
              dsimp [T]
              rw [hYpow1, zero_mul, mul_zero]
            have hT0 : T 0 = ∫ y2 : B, (Z y2) ^ (2 * Q) ∂μB := by
              dsimp [T]
              rw [Nat.choose_zero_right, Nat.cast_one, hYpow0]
              ring
            have hZpowQ : ∫ y2 : B, (Z y2) ^ (2 * Q) ∂μB ≤ C * (n : ℝ) ^ Q := by
              have h := ih_n (κ := {i : κ // ¬ p i}) (α := fun i => α i.1)
                (μ := fun i => μ i.1) (X := fun i => X i.1) hboundB hcenterB hcardB
              simpa [Z, μB] using h
            have hZpowq : ∫ y2 : B, (Z y2) ^ (2 * q) ∂μB ≤ Cq * (n : ℝ) ^ q := by
              have h := hCq (κ := {i : κ // ¬ p i}) (α := fun i => α i.1)
                (μ := fun i => μ i.1) (X := fun i => X i.1) hboundB hcenterB
              rw [hcardB] at h
              simpa [Z, μB] using h
            have hT2Q : T (2 * Q) ≤ (2 : ℝ) ^ (2 * Q) := by
              have hZterm : ∫ y2 : B, (Z y2) ^ (2 * Q - 2 * Q) ∂μB = 1 := by
                rw [Nat.sub_self]
                exact hZpow0
              have hY := abs_integral_pow_le (μ := μA) (f := Y) (M := 2) hYbound (2 * Q)
              dsimp [T]
              rw [Nat.choose_self, Nat.cast_one, hZterm, mul_one, one_mul]
              exact (le_abs_self _).trans hY
            have hterm_int (j : ℕ) :
                ∫ y : A × B, (Y y.1) ^ j * (Z y.2) ^ (2 * Q - j) *
                    (Nat.choose (2 * Q) j : ℝ) ∂(μA.prod μB) = T j := by
              dsimp [T]
              rw [show (fun y : A × B => (Y y.1) ^ j * (Z y.2) ^ (2 * Q - j) *
                    (Nat.choose (2 * Q) j : ℝ)) =
                    fun y => (Nat.choose (2 * Q) j : ℝ) *
                      ((Y y.1) ^ j * (Z y.2) ^ (2 * Q - j)) by
                    funext y; ring]
              rw [integral_const_mul]
              congr 1
              exact integral_prod_mul (fun y1 : A => (Y y1) ^ j)
                (fun y2 : B => (Z y2) ^ (2 * Q - j))
            have h_expand_int :
                ∫ y : A × B, (Y y.1 + Z y.2) ^ (2 * Q) ∂(μA.prod μB) =
                  ∑ j ∈ Finset.range (2 * Q + 1), T j := by
              conv_lhs => arg 2; ext y; rw [add_pow (Y y.1) (Z y.2) (2 * Q)]
              rw [integral_finsetSum]
              · exact Finset.sum_congr rfl fun j _ => hterm_int j
              · intro j _
                exact Integrable.of_finite
            have hsum_split :
                ∑ j ∈ Finset.range (2 * Q + 1), T j =
                  T 0 + T (2 * Q) + ∑ j ∈ Finset.range (2 * Q - 2), T (j + 2) := by
              have hQpos : 0 < Q := by dsimp [Q]; omega
              have h2Q1 : 2 * Q + 1 = (2 * Q) + 1 := rfl
              rw [h2Q1, Finset.sum_range_succ]
              have h2Q2 : 2 * Q = (2 * Q - 2) + 2 := by omega
              conv_lhs => rw [h2Q2]
              rw [sum_range_add_two, hT1, add_zero, show 2 * Q - 2 + 2 = 2 * Q by omega]
              ring
            let Bnd : ℝ := (2 : ℝ) ^ (4 * Q) * (1 + Cq) * (n + 1 : ℝ) ^ q
            have hBnd_nonneg : 0 ≤ Bnd := by
              dsimp [Bnd]
              positivity
            have hT_mid : ∀ j ∈ Finset.range (2 * Q - 2), |T (j + 2)| ≤ Bnd := by
              intro j hj
              have hj_lt : j < 2 * Q - 2 := Finset.mem_range.mp hj
              by_cases hlast : j + 2 = 2 * Q - 1
              · have hm : 2 * Q - (j + 2) = 1 := by omega
                have hZ1 : ∫ y2 : B, (Z y2) ^ (2 * Q - (j + 2)) ∂μB = 0 := by
                  simpa [hm] using hZcenter
                have hTzero : T (j + 2) = 0 := by
                  dsimp [T]
                  rw [hZ1, mul_zero, mul_zero]
                rw [hTzero, abs_zero]
                exact hBnd_nonneg
              · have hpow : 2 * Q - (j + 2) ≤ 2 * q := by
                  dsimp [Q] at *; omega
                have hZ_bound :
                    |∫ y2 : B, (Z y2) ^ (2 * Q - (j + 2)) ∂μB| ≤
                      1 + Cq * (n : ℝ) ^ q := by
                  calc
                    |∫ y2 : B, (Z y2) ^ (2 * Q - (j + 2)) ∂μB|
                        ≤ ∫ y2 : B, |(Z y2) ^ (2 * Q - (j + 2))| ∂μB :=
                          abs_integral_le_integral_abs
                    _ = ∫ y2 : B, |Z y2| ^ (2 * Q - (j + 2)) ∂μB := by
                          simp_rw [abs_pow]
                    _ ≤ ∫ y2 : B, (1 + (Z y2) ^ (2 * q)) ∂μB := by
                          refine integral_mono (Integrable.of_finite) (Integrable.of_finite) ?_
                          intro y2
                          exact abs_pow_le_one_add_pow_even (Z y2) hpow
                    _ = 1 + ∫ y2 : B, (Z y2) ^ (2 * q) ∂μB := by
                          rw [integral_add (Integrable.of_finite) (Integrable.of_finite)]
                          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
                    _ ≤ 1 + Cq * (n : ℝ) ^ q := by linarith
                have hchoose : (Nat.choose (2 * Q) (j + 2) : ℝ) ≤ (2 : ℝ) ^ (2 * Q) := by
                  exact_mod_cast Nat.choose_le_two_pow (2 * Q) (j + 2)
                have hYpow_bound :
                    |∫ y1 : A, (Y y1) ^ (j + 2) ∂μA| ≤ (2 : ℝ) ^ (2 * Q) := by
                  refine (abs_integral_pow_le (μ := μA) (f := Y) (M := 2) hYbound
                    (j + 2)).trans ?_
                  exact pow_le_pow_right₀ (by norm_num) (by omega)
                have hmid_le : (1 : ℝ) ≤ (n + 1 : ℝ) ^ q := by
                  refine one_le_pow₀ ?_
                  have h0n : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                  linarith
                have hn_le : (n : ℝ) ^ q ≤ (n + 1 : ℝ) ^ q := by
                  exact pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) q
                have hzn : (1 + Cq * (n : ℝ) ^ q) ≤ (1 + Cq) * (n + 1 : ℝ) ^ q := by
                  have hmul : Cq * (n : ℝ) ^ q ≤ Cq * (n + 1 : ℝ) ^ q :=
                    mul_le_mul_of_nonneg_left hn_le hCq_nonneg
                  have h1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ q := hmid_le
                  nlinarith
                calc
                  |T (j + 2)| = |(Nat.choose (2 * Q) (j + 2) : ℝ) *
                      ((∫ y1 : A, (Y y1) ^ (j + 2) ∂μA) *
                        ∫ y2 : B, (Z y2) ^ (2 * Q - (j + 2)) ∂μB)| := rfl
                  _ ≤ (2 : ℝ) ^ (2 * Q) * ((2 : ℝ) ^ (2 * Q) *
                        (1 + Cq * (n : ℝ) ^ q)) := by
                        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                        gcongr
                  _ = (2 : ℝ) ^ (4 * Q) * (1 + Cq * (n : ℝ) ^ q) := by
                        have hpow : (2 : ℝ) ^ (2 * Q) * (2 : ℝ) ^ (2 * Q) =
                            (2 : ℝ) ^ (4 * Q) := by
                          rw [← pow_add]
                          congr 1
                          ring
                        calc
                          (2 : ℝ) ^ (2 * Q) * ((2 : ℝ) ^ (2 * Q) *
                              (1 + Cq * (n : ℝ) ^ q))
                              = ((2 : ℝ) ^ (2 * Q) * (2 : ℝ) ^ (2 * Q)) *
                                  (1 + Cq * (n : ℝ) ^ q) := by ring
                          _ = (2 : ℝ) ^ (4 * Q) * (1 + Cq * (n : ℝ) ^ q) := by rw [hpow]
                  _ ≤ Bnd := by
                        dsimp [Bnd]
                        have h1 : 0 ≤ (2 : ℝ) ^ (4 * Q) := by positivity
                        calc
                          (2 : ℝ) ^ (4 * Q) * (1 + Cq * (n : ℝ) ^ q)
                              ≤ (2 : ℝ) ^ (4 * Q) * ((1 + Cq) * (n + 1 : ℝ) ^ q) :=
                                mul_le_mul_of_nonneg_left hzn h1
                          _ = (2 : ℝ) ^ (4 * Q) * (1 + Cq) * (n + 1 : ℝ) ^ q := by ring
            have h_range_card : (2 * Q - 2 : ℕ) ≤ 2 * Q := by omega
            calc
              ∫ x : (∀ i, α i), (∑ i, X i (x i)) ^ (2 * Q) ∂(Measure.pi μ)
                  = ∫ y : A × B, (Y y.1 + Z y.2) ^ (2 * Q) ∂(μA.prod μB) := h_int_eq
              _ = ∑ j ∈ Finset.range (2 * Q + 1), T j := h_expand_int
              _ = T 0 + T (2 * Q) + ∑ j ∈ Finset.range (2 * Q - 2), T (j + 2) := hsum_split
              _ ≤ (∫ y2 : B, (Z y2) ^ (2 * Q) ∂μB) + (2 : ℝ) ^ (2 * Q) +
                    ∑ j ∈ Finset.range (2 * Q - 2), |T (j + 2)| := by
                    rw [hT0]
                    have hsum_abs := Finset.sum_le_sum (s := Finset.range (2 * Q - 2))
                      (fun j _ => le_abs_self (T (j + 2)))
                    linarith
              _ ≤ C * (n : ℝ) ^ Q + (2 : ℝ) ^ (2 * Q) +
                    ∑ j ∈ Finset.range (2 * Q - 2), Bnd := by
                    have hsum := Finset.sum_le_sum (s := Finset.range (2 * Q - 2)) hT_mid
                    linarith [hZpowQ, hsum]
              _ ≤ C * (n : ℝ) ^ Q + (2 : ℝ) ^ (2 * Q) +
                    ((2 * Q : ℕ) : ℝ) * Bnd := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    have hcard_range : ((Finset.range (2 * Q - 2)).card : ℝ) ≤ (2 * Q : ℕ) := by
                      rw [Finset.card_range]
                      exact_mod_cast h_range_card
                    have : ((Finset.range (2 * Q - 2)).card : ℝ) * Bnd ≤
                        ((2 * Q : ℕ) : ℝ) * Bnd :=
                      mul_le_mul_of_nonneg_right hcard_range hBnd_nonneg
                    linarith
              _ ≤ C * ((n + 1 : ℕ) : ℝ) ^ Q := by
                    have hpow_diff : ((n + 1 : ℕ) : ℝ) ^ Q - (n : ℝ) ^ Q ≥
                        ((n + 1 : ℕ) : ℝ) ^ q := by
                      have hQ : Q = q + 1 := rfl
                      rw [hQ, pow_succ, pow_succ]
                      have hle : (n : ℝ) ^ q ≤ (n + 1 : ℝ) ^ q :=
                        pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) q
                      have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
                      have h1 : (n : ℝ) ^ q * n ≤ (n + 1 : ℝ) ^ q * n :=
                        mul_le_mul_of_nonneg_right hle hn_nonneg
                      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
                      rw [hcast]
                      nlinarith
                    have hCstep : (2 : ℝ) ^ (2 * Q) + ((2 * Q : ℕ) : ℝ) * Bnd ≤
                        C * ((n + 1 : ℕ) : ℝ) ^ q := by
                      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
                      rw [hcast]
                      have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ q := by
                        refine one_le_pow₀ ?_
                        have h0n : (0 : ℝ) ≤ n := Nat.cast_nonneg n
                        linarith
                      have ha : 0 ≤ (2 : ℝ) ^ (2 * Q) := by positivity
                      have h1 : (2 : ℝ) ^ (2 * Q) ≤
                          (2 : ℝ) ^ (2 * Q) * ((n : ℝ) + 1) ^ q := by
                        nlinarith
                      calc
                        (2 : ℝ) ^ (2 * Q) + ((2 * Q : ℕ) : ℝ) * Bnd
                            = (2 : ℝ) ^ (2 * Q) +
                                ((2 * Q : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * Q) * (1 + Cq) *
                                  ((n : ℝ) + 1) ^ q) := by dsimp [Bnd]
                        _ ≤ (2 : ℝ) ^ (2 * Q) * ((n : ℝ) + 1) ^ q +
                              ((2 * Q : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * Q) * (1 + Cq)) *
                                ((n : ℝ) + 1) ^ q := by
                              rw [show ((2 * Q : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * Q) * (1 + Cq) *
                                    ((n : ℝ) + 1) ^ q) =
                                  ((2 * Q : ℕ) : ℝ) * ((2 : ℝ) ^ (4 * Q) * (1 + Cq)) *
                                    ((n : ℝ) + 1) ^ q by ring]
                              linarith
                        _ = C * ((n : ℝ) + 1) ^ q := by
                              dsimp [C]
                              ring
                    have hCmul : C * ((n + 1 : ℕ) : ℝ) ^ q ≤
                        C * (((n + 1 : ℕ) : ℝ) ^ Q - (n : ℝ) ^ Q) :=
                      mul_le_mul_of_nonneg_left hpow_diff hC_nonneg
                    nlinarith [hCstep, hCmul]
      exact hind (Fintype.card κ) (κ := κ) (α := α) (μ := μ) (X := X)
        hbound hcenter rfl


private def vval {t : PlaneTree} (w : t.Vertex) : List ℕ := w.1

private lemma isVertex_append_take {t : PlaneTree} {l q : List ℕ}
    (hlq : t.IsVertex (l ++ q)) (k : ℕ) : t.IsVertex (l ++ q.take k) := by
  have hpref : l ++ q.take k <+: l ++ q :=
    (List.prefix_append_right_inj l).mpr (List.take_prefix k q)
  obtain ⟨r, hr⟩ := List.prefix_iff_exists_append_eq.mp hpref
  rw [← hr] at hlq
  exact hlq.prefix

private lemma decorationLabel_sub_of_append {t : PlaneTree}
    (δ : ∀ u : t.Vertex, Decoration (outdegree u)) {p q : List ℕ}
    (hp : t.IsVertex p) (hpq : t.IsVertex (p ++ q)) :
    decorationLabel t δ ⟨p ++ q, hpq⟩ - decorationLabel t δ ⟨p, hp⟩ =
      ∑ i ∈ Finset.range q.length,
        addressIncrement t δ (p ++ q.take i) (q.getD i 0) := by
  unfold decorationLabel
  rw [List.length_append, Finset.sum_range_add]
  have hfirst : ∑ i ∈ Finset.range p.length,
      addressIncrement t δ ((p ++ q).take i) ((p ++ q).getD i 0) =
      ∑ i ∈ Finset.range p.length,
        addressIncrement t δ (p.take i) (p.getD i 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < p.length := Finset.mem_range.mp hi
    rw [List.take_append_of_le_length hi'.le, List.getD_append _ _ _ _ hi']
  have hsecond : ∑ i ∈ Finset.range q.length,
      addressIncrement t δ ((p ++ q).take (p.length + i)) ((p ++ q).getD (p.length + i) 0) =
      ∑ i ∈ Finset.range q.length,
        addressIncrement t δ (p ++ q.take i) (q.getD i 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.take_length_add_append]
    have hlen : p.length ≤ p.length + i := Nat.le_add_right _ _
    rw [List.getD_append_right _ _ _ _ hlen, Nat.add_sub_cancel_left]
  rw [hfirst, hsecond]
  abel

private lemma branch_sum_split (t : PlaneTree)
    (δ : ∀ u : t.Vertex, Decoration (outdegree u)) (l q : List ℕ) :
    (∑ i ∈ Finset.range q.length, addressIncrement t δ (l ++ q.take i) (q.getD i 0)) =
      (if 0 < q.length then addressIncrement t δ l (q.getD 0 0) else 0) +
        ∑ i ∈ Finset.range (q.length - 1),
          addressIncrement t δ (l ++ q.take (i + 1)) (q.getD (i + 1) 0) := by
  rcases Nat.eq_zero_or_pos q.length with h0 | hpos
  · rw [h0]
    simp
  · have hlen : q.length = (q.length - 1) + 1 := by omega
    have hq : ∑ i ∈ Finset.range q.length, addressIncrement t δ (l ++ q.take i) (q.getD i 0) =
        ∑ i ∈ Finset.range ((q.length - 1) + 1),
          addressIncrement t δ (l ++ q.take i) (q.getD i 0) := by
      conv_lhs => rw [hlen]
    rw [hq, Finset.sum_range_succ', ite_eq_left hpos]
    have hf0 : addressIncrement t δ (l ++ q.take 0) (q.getD 0 0) =
        addressIncrement t δ l (q.getD 0 0) := by
      rw [List.take_zero, List.append_nil]
    rw [hf0, add_comm]

private noncomputable def branchVertex (t : PlaneTree) (l q : List ℕ)
    (hlq : t.IsVertex (l ++ q)) (i : ℕ) : t.Vertex :=
  if _ : i + 1 ≤ q.length then
    (⟨l ++ q.take (i + 1), isVertex_append_take hlq (i + 1)⟩ : t.Vertex)
  else
    (⟨[], isVertex_nil t⟩ : t.Vertex)

private lemma branchVertex_of_lt {t : PlaneTree} {l q : List ℕ} (hlq : t.IsVertex (l ++ q))
    {i : ℕ} (hi : i < q.length - 1) :
    vval (branchVertex t l q hlq i) = l ++ q.take (i + 1) := by
  have h : i + 1 ≤ q.length := by omega
  have hbv : branchVertex t l q hlq i =
      (⟨l ++ q.take (i + 1), isVertex_append_take hlq (i + 1)⟩ : t.Vertex) := by
    unfold branchVertex
    exact dite_eq_left h
  simpa [vval] using congrArg vval hbv

private lemma branchVertex_injOn (t : PlaneTree) (l q : List ℕ) (hlq : t.IsVertex (l ++ q)) :
    Set.InjOn (branchVertex t l q hlq) (Finset.range (q.length - 1) : Set ℕ) := by
  intro i hi j hj hij
  have hi' : i < q.length - 1 := Finset.mem_range.mp hi
  have hj' : j < q.length - 1 := Finset.mem_range.mp hj
  have hval : l ++ q.take (i + 1) = l ++ q.take (j + 1) := by
    rw [← branchVertex_of_lt hlq hi', ← branchVertex_of_lt hlq hj']
    exact congrArg vval hij
  have hlen := congrArg List.length hval
  simp only [List.length_append, List.length_take] at hlen
  have hi_le : i + 1 ≤ q.length := by omega
  have hj_le : j + 1 ≤ q.length := by omega
  rw [Nat.min_eq_left hi_le, Nat.min_eq_left hj_le] at hlen
  omega

private noncomputable def branchVerts (t : PlaneTree) (l q : List ℕ)
    (hlq : t.IsVertex (l ++ q)) : Finset t.Vertex := by
  classical
  exact (Finset.range (q.length - 1)).image (branchVertex t l q hlq)

private lemma card_branchVerts (t : PlaneTree) (l q : List ℕ) (hlq : t.IsVertex (l ++ q)) :
    (branchVerts t l q hlq).card = q.length - 1 := by
  classical
  rw [branchVerts, Finset.card_image_of_injOn (branchVertex_injOn t l q hlq), Finset.card_range]

private lemma not_mem_branchVerts_of_val_eq (t : PlaneTree) {l q : List ℕ}
    (hlq : t.IsVertex (l ++ q)) (w : t.Vertex) (hw : vval w = l) :
    w ∉ branchVerts t l q hlq := by
  classical
  intro hmem
  rw [branchVerts, Finset.mem_image] at hmem
  obtain ⟨j, hj, hjeq⟩ := hmem
  have hj' : j < q.length - 1 := Finset.mem_range.mp hj
  have hval : vval (branchVertex t l q hlq j) = l := by
    rw [hjeq, hw]
  rw [branchVertex_of_lt hlq hj'] at hval
  have hlen := congrArg List.length hval
  simp only [List.length_append, List.length_take] at hlen
  have hjle : j + 1 ≤ q.length := by omega
  rw [Nat.min_eq_left hjle] at hlen
  omega

private lemma branchVerts_disjoint {t : PlaneTree} {a b l qu qv : List ℕ}
    (hl : l = lca a b) (ha : l ++ qu = a) (hb : l ++ qv = b)
    (hqu : t.IsVertex (l ++ qu)) (hqv : t.IsVertex (l ++ qv)) :
    Disjoint (branchVerts t l qu hqu) (branchVerts t l qv hqv) := by
  classical
  rw [Finset.disjoint_left]
  intro w hwU hwV
  rw [branchVerts, Finset.mem_image] at hwU hwV
  obtain ⟨i, hi, rfl⟩ := hwU
  obtain ⟨j, hj, hjeq⟩ := hwV
  have hi' : i < qu.length - 1 := Finset.mem_range.mp hi
  have hj' : j < qv.length - 1 := Finset.mem_range.mp hj
  have hval : l ++ qu.take (i + 1) = l ++ qv.take (j + 1) := by
    have h1 := branchVertex_of_lt hqu hi'
    have h2 := branchVertex_of_lt hqv hj'
    have h3 : vval (branchVertex t l qv hqv j) = vval (branchVertex t l qu hqu i) :=
      congrArg vval hjeq
    rw [h2, h1] at h3
    exact h3.symm
  have hpi : l ++ qu.take (i + 1) <+: a := by
    rw [← ha]
    exact (List.prefix_append_right_inj l).mpr (List.take_prefix (i + 1) qu)
  have hpj : l ++ qv.take (j + 1) <+: b := by
    rw [← hb]
    exact (List.prefix_append_right_inj l).mpr (List.take_prefix (j + 1) qv)
  have hpb : l ++ qu.take (i + 1) <+: b := by
    rw [hval]
    exact hpj
  have hlca : l ++ qu.take (i + 1) <+: l := by
    conv_rhs => rw [hl]
    exact (prefix_lca_iff _ _ _).mpr ⟨hpi, hpb⟩
  have hlenle := hlca.length_le
  simp only [List.length_append, List.length_take] at hlenle
  have hile : i + 1 ≤ qu.length := by omega
  rw [Nat.min_eq_left hile] at hlenle
  omega

private lemma addressIncrement_eq_of_isVertex {t : PlaneTree}
    (δ : ∀ w : t.Vertex, Decoration (outdegree w)) {w : List ℕ} (hw : t.IsVertex w) (i : ℕ) :
    addressIncrement t δ w i = (δ ⟨w, hw⟩).increment i := by
  unfold addressIncrement
  rw [dite_eq_left hw]

private lemma addressIncrement_eq_vval {t : PlaneTree}
    (δ : ∀ w : t.Vertex, Decoration (outdegree w)) (w : t.Vertex) (i : ℕ) :
    addressIncrement t δ (vval w) i = (δ w).increment i :=
  addressIncrement_eq_of_isVertex δ w.2 i

private lemma abs_increment_real_le {k : ℕ} (d : Decoration k) (i : ℕ) :
    |((d.increment i : ℤ) : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  exact_mod_cast Decoration.abs_increment_le d i

/-- Moments of the label differences, given the tree. -/
theorem exists_integral_label_sub_pow_le (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : PlaneTree) (u v : t.Vertex),
      ∫ δ, ((decorationLabel t δ u : ℝ) - decorationLabel t δ v) ^ (2 * q)
          ∂(decorationLaw t : Measure _) ≤ C * (graphDist u.1 v.1 : ℝ) ^ q := by
  rcases q with _ | q
  · refine ⟨1, zero_le_one, ?_⟩
    intro t u v
    have h : ∫ δ, ((decorationLabel t δ u : ℝ) - decorationLabel t δ v) ^ (2 * 0)
        ∂(decorationLaw t : Measure _) = 1 := by
      simp only [mul_zero, pow_zero]
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [h]
    simp
  · obtain ⟨C, hC_nonneg, hC⟩ := exists_integral_pi_sum_pow_le (q + 1)
    refine ⟨C, hC_nonneg, ?_⟩
    intro t u v
    classical
    change ∫ δ, ((decorationLabel t δ u : ℝ) - decorationLabel t δ v) ^ (2 * (q + 1))
        ∂(decorationLaw t : Measure _) ≤
      C * (graphDist (vval u) (vval v) : ℝ) ^ (q + 1)
    by_cases huv : u = v
    · subst huv
      have hI : ∫ δ, ((decorationLabel t δ u : ℝ) - decorationLabel t δ u) ^
          (2 * (q + 1)) ∂(decorationLaw t : Measure _) = 0 := by
        simp [sub_self, zero_pow (by omega : 2 * (q + 1) ≠ 0)]
      have hgd0 : graphDist (vval u) (vval u) = 0 := by
        change graphDist u.1 u.1 = 0
        exact graphDist_self u.1
      rw [hI, hgd0, Nat.cast_zero, zero_pow (Nat.succ_ne_zero q), mul_zero]
    · let a : List ℕ := vval u
      let b : List ℕ := vval v
      let l : List ℕ := lca a b
      have hl : t.IsVertex l := isVertex_lca u.2 v.2
      have hla : l <+: a := lca_prefix_left a b
      have hlb : l <+: b := lca_prefix_right a b
      let qu : List ℕ := a.drop l.length
      let qv : List ℕ := b.drop l.length
      have hqu_eq : l ++ qu = a := by
        have htake : l = a.take l.length := List.prefix_iff_eq_take.mp hla
        calc
          l ++ qu = a.take l.length ++ a.drop l.length := by rw [← htake]
          _ = a := List.take_append_drop _ _
      have hqv_eq : l ++ qv = b := by
        have htake : l = b.take l.length := List.prefix_iff_eq_take.mp hlb
        calc
          l ++ qv = b.take l.length ++ b.drop l.length := by rw [← htake]
          _ = b := List.take_append_drop _ _
      have hlqu : t.IsVertex (l ++ qu) := by rw [hqu_eq]; exact u.2
      have hlqv : t.IsVertex (l ++ qv) := by rw [hqv_eq]; exact v.2
      let wl : t.Vertex := ⟨l, hl⟩
      let Su : Finset t.Vertex := branchVerts t l qu hlqu
      let Sv : Finset t.Vertex := branchVerts t l qv hlqv
      let S : Finset t.Vertex := insert wl (Su ∪ Sv)
      have hdisj : Disjoint Su Sv := branchVerts_disjoint rfl hqu_eq hqv_eq hlqu hlqv
      have hl_not_u : wl ∉ Su := not_mem_branchVerts_of_val_eq t hlqu wl rfl
      have hl_not_v : wl ∉ Sv := not_mem_branchVerts_of_val_eq t hlqv wl rfl
      have hlen_pos : 0 < qu.length + qv.length := by
        by_contra hnot
        have hq0 : qu.length = 0 := by omega
        have hr0 : qv.length = 0 := by omega
        have hqu_nil : qu = [] := List.length_eq_zero_iff.mp hq0
        have hqv_nil : qv = [] := List.length_eq_zero_iff.mp hr0
        apply huv
        apply Subtype.ext
        change vval u = vval v
        calc
          vval u = a := rfl
          _ = l ++ qu := hqu_eq.symm
          _ = l := by rw [hqu_nil, List.append_nil]
          _ = l ++ qv := by rw [hqv_nil, List.append_nil]
          _ = b := hqv_eq
          _ = vval v := rfl
      have hgd : graphDist (vval u) (vval v) = qu.length + qv.length := by
        change graphDist a b = qu.length + qv.length
        have hlu : (l ++ qu).length = a.length := congrArg List.length hqu_eq
        have hlv : (l ++ qv).length = b.length := congrArg List.length hqv_eq
        simp only [List.length_append] at hlu hlv
        have hlc : (lca a b).length = l.length := rfl
        unfold graphDist
        rw [hlc]
        omega
      have hcardS_nat : S.card ≤ graphDist (vval u) (vval v) := by
        have hcardS : S.card = 1 + Su.card + Sv.card := by
          dsimp [S]
          rw [Finset.card_insert_of_notMem (by simp [hl_not_u, hl_not_v]),
            Finset.card_union_of_disjoint hdisj]
          omega
        have hcardSu : Su.card = qu.length - 1 := card_branchVerts t l qu hlqu
        have hcardSv : Sv.card = qv.length - 1 := card_branchVerts t l qv hlqv
        rw [hcardS, hcardSu, hcardSv, hgd]
        omega
      have hcardS_real : (S.card : ℝ) ≤ (graphDist (vval u) (vval v) : ℝ) := by
        exact_mod_cast hcardS_nat
      let Xall : (w : t.Vertex) → Decoration (outdegree w) → ℝ := fun w d =>
        if vval w = l then
          (if 0 < qu.length then ((d.increment (qu.getD 0 0) : ℤ) : ℝ) else 0) -
          (if 0 < qv.length then ((d.increment (qv.getD 0 0) : ℤ) : ℝ) else 0)
        else if w ∈ Su then
          ((d.increment (qu.getD ((vval w).length - l.length) 0) : ℤ) : ℝ)
        else if w ∈ Sv then
          -((d.increment (qv.getD ((vval w).length - l.length) 0) : ℤ) : ℝ)
        else 0
      have hXall_bound : ∀ (w : t.Vertex) (d : Decoration (outdegree w)), |Xall w d| ≤ 2 := by
        intro w d
        dsimp [Xall]
        split_ifs with h1 h2 h3 h4 h5
        · have ha := abs_increment_real_le d (qu.getD 0 0)
          have hb := abs_increment_real_le d (qv.getD 0 0)
          have htri : |((d.increment (qu.getD 0 0) : ℤ) : ℝ) -
              ((d.increment (qv.getD 0 0) : ℤ) : ℝ)| ≤
              |((d.increment (qu.getD 0 0) : ℤ) : ℝ)| +
                |((d.increment (qv.getD 0 0) : ℤ) : ℝ)| := abs_sub _ _
          linarith
        · have ha := abs_increment_real_le d (qu.getD 0 0)
          rw [sub_zero]
          exact ha.trans (by norm_num)
        · have hb := abs_increment_real_le d (qv.getD 0 0)
          rw [zero_sub, abs_neg]
          exact hb.trans (by norm_num)
        · simp
        · have ha := abs_increment_real_le d (qu.getD ((vval w).length - l.length) 0)
          linarith
        · have hb := abs_increment_real_le d (qv.getD ((vval w).length - l.length) 0)
          rw [abs_neg]
          linarith
        · simp
      have hXall_center : ∀ w : t.Vertex,
          ∫ d, Xall w d ∂((uniformLaw (Decoration (outdegree w)) : Measure _)) = 0 := by
        intro w
        dsimp [Xall]
        by_cases hwl : vval w = l
        · simp only [hwl, ite_true]
          by_cases hqu_pos : 0 < qu.length <;> by_cases hqv_pos : 0 < qv.length
          · simp only [hqu_pos, hqv_pos, ite_true]
            rw [integral_sub (Integrable.of_finite) (Integrable.of_finite),
              integral_increment, integral_increment, sub_self]
          · simp only [hqu_pos, hqv_pos, ite_true, ite_false, sub_zero]
            exact integral_increment
          · simp only [hqu_pos, hqv_pos, ite_true, ite_false, zero_sub]
            rw [integral_neg, integral_increment, neg_zero]
          · simp only [hqu_pos, hqv_pos, ite_false, sub_self]
            simp
        · simp only [hwl, ite_false]
          by_cases hmemSu : w ∈ Su
          · simp only [hmemSu, ite_true]
            exact integral_increment
          · simp only [hmemSu, ite_false]
            by_cases hmemSv : w ∈ Sv
            · simp only [hmemSv, ite_true]
              rw [integral_neg, integral_increment, neg_zero]
            · simp only [hmemSv, ite_false]
              simp
      let κ := {w : t.Vertex // w ∈ S}
      let ακ : κ → Type := fun w => Decoration (outdegree w.1)
      let μκ : ∀ w : κ, Measure (ακ w) := fun w =>
        (uniformLaw (Decoration (outdegree w.1)) : Measure (ακ w))
      let X : (w : κ) → ακ w → ℝ := fun w d => Xall w.1 d
      have hXbound : ∀ (w : κ) (d : ακ w), |X w d| ≤ 2 := by
        intro w d
        exact hXall_bound w.1 d
      have hXcenter : ∀ w : κ, ∫ d, X w d ∂(μκ w) = 0 := by
        intro w
        exact hXall_center w.1
      have hsum_X : ∀ δ : ∀ w : t.Vertex, Decoration (outdegree w),
          (∑ w : κ, X w (δ w.1)) = ((decorationLabel t δ u : ℝ) - decorationLabel t δ v) := by
        intro δ
        have hu_sub : decorationLabel t δ u - decorationLabel t δ wl =
            ∑ i ∈ Finset.range qu.length,
              addressIncrement t δ (l ++ qu.take i) (qu.getD i 0) := by
          have h := decorationLabel_sub_of_append δ hl hlqu
          have hsub : (⟨l ++ qu, hlqu⟩ : t.Vertex) = u := Subtype.ext hqu_eq
          simpa [hsub, wl] using h
        have hv_sub : decorationLabel t δ v - decorationLabel t δ wl =
            ∑ j ∈ Finset.range qv.length,
              addressIncrement t δ (l ++ qv.take j) (qv.getD j 0) := by
          have h := decorationLabel_sub_of_append δ hl hlqv
          have hsub : (⟨l ++ qv, hlqv⟩ : t.Vertex) = v := Subtype.ext hqv_eq
          simpa [hsub, wl] using h
        let firstUz : ℤ := if 0 < qu.length then addressIncrement t δ l (qu.getD 0 0) else 0
        let firstVz : ℤ := if 0 < qv.length then addressIncrement t δ l (qv.getD 0 0) else 0
        let sumUz : ℤ := ∑ i ∈ Finset.range (qu.length - 1),
          addressIncrement t δ (l ++ qu.take (i + 1)) (qu.getD (i + 1) 0)
        let sumVz : ℤ := ∑ j ∈ Finset.range (qv.length - 1),
          addressIncrement t δ (l ++ qv.take (j + 1)) (qv.getD (j + 1) 0)
        have hbranchU := branch_sum_split t δ l qu
        have hbranchV := branch_sum_split t δ l qv
        have hdiff_z : decorationLabel t δ u - decorationLabel t δ v =
            firstUz - firstVz + sumUz - sumVz := by
          calc
            decorationLabel t δ u - decorationLabel t δ v
                = (∑ i ∈ Finset.range qu.length,
                    addressIncrement t δ (l ++ qu.take i) (qu.getD i 0)) -
                  (∑ j ∈ Finset.range qv.length,
                    addressIncrement t δ (l ++ qv.take j) (qv.getD j 0)) := by
                    rw [← hu_sub, ← hv_sub]; ring
            _ = (firstUz + sumUz) - (firstVz + sumVz) := by
                    rw [hbranchU, hbranchV]
            _ = firstUz - firstVz + sumUz - sumVz := by ring
        have hXwl : Xall wl (δ wl) = ((firstUz - firstVz : ℤ) : ℝ) := by
          have hwlval : vval wl = l := rfl
          have hU : addressIncrement t δ l (qu.getD 0 0) = (δ wl).increment (qu.getD 0 0) := by
            rw [← hwlval]
            exact addressIncrement_eq_vval δ wl (qu.getD 0 0)
          have hV : addressIncrement t δ l (qv.getD 0 0) = (δ wl).increment (qv.getD 0 0) := by
            rw [← hwlval]
            exact addressIncrement_eq_vval δ wl (qv.getD 0 0)
          dsimp [Xall, firstUz, firstVz]
          rw [ite_eq_left hwlval]
          by_cases hqu0 : 0 < qu.length <;> by_cases hqv0 : 0 < qv.length
          · simp only [hqu0, hqv0, ite_true]
            rw [hU, hV]
            push_cast
            ring
          · simp only [hqu0, hqv0, ite_true, ite_false]
            rw [hU]
            push_cast
            ring
          · simp only [hqu0, hqv0, ite_true, ite_false]
            rw [hV]
            push_cast
            ring
          · simp only [hqu0, hqv0, ite_false]
            push_cast
            ring
        have h_sumSu : ∑ w ∈ Su, Xall w (δ w) =
            ∑ i ∈ Finset.range (qu.length - 1),
              ((addressIncrement t δ (l ++ qu.take (i + 1)) (qu.getD (i + 1) 0) : ℤ) : ℝ) := by
          dsimp [Su, branchVerts]
          rw [Finset.sum_image (branchVertex_injOn t l qu hlqu)]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i < qu.length - 1 := Finset.mem_range.mp hi
          let w := branchVertex t l qu hlqu i
          have hmem : w ∈ branchVerts t l qu hlqu := by
            rw [branchVerts, Finset.mem_image]
            exact ⟨i, Finset.mem_range.mpr hi', rfl⟩
          have hwval : vval w = l ++ qu.take (i + 1) := branchVertex_of_lt hlqu hi'
          have hnotl : vval w ≠ l := by
            intro hwl
            exact (not_mem_branchVerts_of_val_eq t hlqu w hwl) hmem
          have hklen : (vval w).length - l.length = i + 1 := by
            rw [hwval, List.length_append, List.length_take]
            have hile : i + 1 ≤ qu.length := by omega
            rw [Nat.min_eq_left hile]
            omega
          change Xall w (δ w) = _
          dsimp [Xall]
          rw [ite_eq_right hnotl, ite_eq_left hmem, hklen]
          have hinc : ((δ w).increment (qu.getD (i + 1) 0) : ℤ) =
              addressIncrement t δ (l ++ qu.take (i + 1)) (qu.getD (i + 1) 0) := by
            rw [← hwval]
            exact (addressIncrement_eq_vval δ w (qu.getD (i + 1) 0)).symm
          rw [hinc]
        have h_sumSv : ∑ w ∈ Sv, Xall w (δ w) =
            - ∑ j ∈ Finset.range (qv.length - 1),
              ((addressIncrement t δ (l ++ qv.take (j + 1)) (qv.getD (j + 1) 0) : ℤ) : ℝ) := by
          dsimp [Sv, branchVerts]
          rw [Finset.sum_image (branchVertex_injOn t l qv hlqv)]
          have hneg : ∑ j ∈ Finset.range (qv.length - 1),
              Xall (branchVertex t l qv hlqv j) (δ (branchVertex t l qv hlqv j)) =
              ∑ j ∈ Finset.range (qv.length - 1),
                -((addressIncrement t δ (l ++ qv.take (j + 1)) (qv.getD (j + 1) 0) : ℤ) : ℝ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hj' : j < qv.length - 1 := Finset.mem_range.mp hj
            let w := branchVertex t l qv hlqv j
            have hmem : w ∈ branchVerts t l qv hlqv := by
              rw [branchVerts, Finset.mem_image]
              exact ⟨j, Finset.mem_range.mpr hj', rfl⟩
            have hmemSv : w ∈ Sv := hmem
            have hnotl : vval w ≠ l := by
              intro hwl
              exact (not_mem_branchVerts_of_val_eq t hlqv w hwl) hmem
            have hnotSu : w ∉ Su := fun hwSu =>
              (Finset.disjoint_left.mp hdisj) hwSu hmemSv
            have hwval : vval w = l ++ qv.take (j + 1) := branchVertex_of_lt hlqv hj'
            have hklen : (vval w).length - l.length = j + 1 := by
              rw [hwval, List.length_append, List.length_take]
              have hjle : j + 1 ≤ qv.length := by omega
              rw [Nat.min_eq_left hjle]
              omega
            change Xall w (δ w) = _
            dsimp [Xall]
            rw [ite_eq_right hnotl, ite_eq_right hnotSu, ite_eq_left hmemSv, hklen]
            have hinc : ((δ w).increment (qv.getD (j + 1) 0) : ℤ) =
                addressIncrement t δ (l ++ qv.take (j + 1)) (qv.getD (j + 1) 0) := by
              rw [← hwval]
              exact (addressIncrement_eq_vval δ w (qv.getD (j + 1) 0)).symm
            rw [hinc]
          rw [hneg, Finset.sum_neg_distrib]
        have hS_sum : ∑ w ∈ S, Xall w (δ w) =
            Xall wl (δ wl) + ∑ w ∈ Su, Xall w (δ w) + ∑ w ∈ Sv, Xall w (δ w) := by
          dsimp [S]
          rw [Finset.sum_insert (by simp [hl_not_u, hl_not_v]), Finset.sum_union hdisj]
          ring
        have h_castU :
            ∑ i ∈ Finset.range (qu.length - 1),
              ((addressIncrement t δ (l ++ qu.take (i + 1)) (qu.getD (i + 1) 0) : ℤ) : ℝ) =
              (sumUz : ℝ) := by
          dsimp [sumUz]
          push_cast
          rfl
        have h_castV :
            ∑ j ∈ Finset.range (qv.length - 1),
              ((addressIncrement t δ (l ++ qv.take (j + 1)) (qv.getD (j + 1) 0) : ℤ) : ℝ) =
              (sumVz : ℝ) := by
          dsimp [sumVz]
          push_cast
          rfl
        have hcoe : ∑ w : κ, X w (δ w.1) = ∑ w ∈ S, Xall w (δ w) := by
          exact Finset.sum_coe_sort S (fun w : t.Vertex => Xall w (δ w))
        have hcast_diff : ((decorationLabel t δ u : ℝ) - decorationLabel t δ v) =
            ((decorationLabel t δ u - decorationLabel t δ v : ℤ) : ℝ) := by
          push_cast
          ring
        rw [hcoe, hS_sum, hXwl, h_sumSu, h_sumSv, h_castU, h_castV, hcast_diff, hdiff_z]
        push_cast
        ring
      have h_int_explicit :
          ∫ δ, ((decorationLabel t δ u : ℝ) - decorationLabel t δ v) ^ (2 * (q + 1))
              ∂(decorationLaw t : Measure _) =
            ∫ y : (∀ w : κ, ακ w), (∑ w : κ, X w (y w)) ^ (2 * (q + 1))
              ∂(Measure.pi μκ) := by
        change ∫ δ : (∀ w : t.Vertex, Decoration (outdegree w)),
            ((decorationLabel t δ u : ℝ) - decorationLabel t δ v) ^ (2 * (q + 1))
              ∂(Measure.pi fun w : t.Vertex =>
                (uniformLaw (Decoration (outdegree w)) : Measure _)) =
          ∫ y : (∀ w : κ, ακ w), (∑ w : κ, X w (y w)) ^ (2 * (q + 1))
              ∂(Measure.pi μκ)
        have hsub := integral_pi_subtype (κ := t.Vertex)
          (α := fun w : t.Vertex => Decoration (outdegree w))
          (μ := fun w : t.Vertex =>
            (uniformLaw (Decoration (outdegree w)) : Measure _))
          (p := fun w : t.Vertex => w ∈ S)
          (F := fun y : (∀ w : κ, ακ w) => (∑ w : κ, X w (y w)) ^ (2 * (q + 1)))
        have h_LHS_eq : ∫ δ : (∀ w : t.Vertex, Decoration (outdegree w)),
              ((decorationLabel t δ u : ℝ) - decorationLabel t δ v) ^ (2 * (q + 1))
                ∂(Measure.pi fun w : t.Vertex =>
                  (uniformLaw (Decoration (outdegree w)) : Measure _)) =
            ∫ x : (∀ w : t.Vertex, Decoration (outdegree w)),
              (∑ w : κ, X w (x w.1)) ^ (2 * (q + 1))
                ∂(Measure.pi fun w : t.Vertex =>
                  (uniformLaw (Decoration (outdegree w)) : Measure _)) := by
          refine integral_congr_ae (ae_of_all _ fun δ => ?_)
          dsimp only
          rw [← hsum_X δ]
        rw [h_LHS_eq, hsub]
        let μS : ∀ w : {w : t.Vertex // w ∈ S},
            Measure (Decoration (outdegree w.1)) :=
          fun w => (uniformLaw (Decoration (outdegree w.1)) : Measure _)
        have hpi_inst : @Measure.pi {w : t.Vertex // w ∈ S}
            (fun w => Decoration (outdegree w.1))
            (Subtype.fintype (fun w => w ∈ S)) _ μS =
          @Measure.pi {w : t.Vertex // w ∈ S}
            (fun w => Decoration (outdegree w.1))
            (Finset.Subtype.fintype S) _ μS :=
          measure_pi_fintype_congr _ _ _ _
        rw [hpi_inst]
      have h_bound := hC (κ := κ) (α := ακ) (μ := μκ) (X := X) hXbound hXcenter
      have hcardκ : (Fintype.card κ : ℝ) = (S.card : ℝ) := by
        have hcard : Fintype.card κ = S.card := Fintype.card_of_subtype S (fun _ => Iff.rfl)
        norm_cast
      rw [h_int_explicit]
      calc
        ∫ y : (∀ w : κ, ακ w), (∑ w : κ, X w (y w)) ^ (2 * (q + 1))
            ∂(Measure.pi μκ)
            ≤ C * (Fintype.card κ : ℝ) ^ (q + 1) := h_bound
        _ = C * (S.card : ℝ) ^ (q + 1) := by rw [hcardκ]
        _ ≤ C * (graphDist (vval u) (vval v) : ℝ) ^ (q + 1) := by
              refine mul_le_mul_of_nonneg_left ?_ hC_nonneg
              exact pow_le_pow_left₀ (Nat.cast_nonneg S.card) hcardS_real (q + 1)

end BrownianMap

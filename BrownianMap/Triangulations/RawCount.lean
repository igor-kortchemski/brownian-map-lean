/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.TransferDefs
public import BrownianMap.Triangulations.OrbitTransport

/-!
# Counting rooted pointed maps with labelled darts

A permutation of the darts that commutes with the two permutations of a map and fixes the root dart
is the identity, so each isomorphism class of rooted pointed planar maps has `(2 m)!` labelled
representatives. Summing over the root choices of a
fixed map gives the identity relating all roots to the non-flat roots.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-! ### Private helpers for dart relabelling and orbit counting -/

private noncomputable instance r54FintypeRawPointedPlanarMap (m : ℕ) :
    Fintype (RawPointedPlanarMap m) :=
  Fintype.ofFinite _

private noncomputable instance r54FintypeBase (m : ℕ) :
    Fintype (Σ ρ : PlanarRotationSystem m, OrbitClass ρ.vertex) :=
  Fintype.ofFinite _

private theorem r54PermCongr_rotationConnected {D E : Type*} (e : D ≃ E)
    (α π : Equiv.Perm D) (h : RotationConnected α π) :
    RotationConnected (e.permCongr α) (e.permCongr π) := by
  intro x y
  obtain ⟨gs, hgs, hfold⟩ := h (e.symm x) (e.symm y)
  refine ⟨gs.map e.permCongr, ?_, ?_⟩
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    rcases hgs g' hg' with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr (Or.inl ?_)
      ext z
      apply (e.permCongr α).injective
      simp
    · exact Or.inr (Or.inr (Or.inl rfl))
    · refine Or.inr (Or.inr (Or.inr ?_))
      ext z
      apply (e.permCongr π).injective
      simp
  · induction gs generalizing x with
    | nil => simpa using hfold
    | cons g gs ih =>
      simp only [List.map_cons, List.foldl_cons, Equiv.permCongr_apply]
      rw [List.foldl_cons] at hfold
      apply ih (e (g (e.symm x))) (fun z hz => hgs z (List.mem_cons_of_mem g hz))
      simpa only [Equiv.symm_apply_apply] using hfold

private noncomputable def r54RelabelRotation {m : ℕ} (π : Equiv.Perm (Fin (2 * m)))
    (ρ : PlanarRotationSystem m) : PlanarRotationSystem m where
  edge := π.permCongr ρ.edge
  vertex := π.permCongr ρ.vertex
  edge_involutive := by
    intro d
    simp [ρ.edge_involutive]
  edge_fixedPointFree := by
    intro d h
    apply ρ.edge_fixedPointFree (π.symm d)
    have h' := congrArg π.symm h
    simpa [Equiv.permCongr_apply] using h'
  connected := r54PermCongr_rotationConnected π ρ.edge ρ.vertex ρ.connected
  genus_zero := by
    have hface : (π.permCongr ρ.edge).trans (π.permCongr ρ.vertex) =
        π.permCongr (ρ.edge.trans ρ.vertex) :=
      Equiv.permCongr_trans π ρ.edge ρ.vertex
    have hV : Nat.card (OrbitClass (π.permCongr ρ.vertex)) =
        Nat.card (OrbitClass ρ.vertex) :=
      (Nat.card_congr (orbitEquivOfConj (f := ρ.vertex) (g := π.permCongr ρ.vertex) π
        (fun d => by simp))).symm
    have hF : Nat.card (OrbitClass (π.permCongr (ρ.edge.trans ρ.vertex))) =
        Nat.card (OrbitClass (ρ.edge.trans ρ.vertex)) :=
      (Nat.card_congr (orbitEquivOfConj (f := ρ.edge.trans ρ.vertex)
        (g := π.permCongr (ρ.edge.trans ρ.vertex)) π
        (fun d => by simp))).symm
    rw [hface, hV, hF]
    exact ρ.genus_zero

private noncomputable def r54RelabelPointed {m : ℕ} (π : Equiv.Perm (Fin (2 * m)))
    (R : RawPointedPlanarMap m) : RawPointedPlanarMap m where
  toRawBoundaryMap :=
    { rotation := r54RelabelRotation π R.rotation
      rootDart := π R.rootDart }
  point :=
    (orbitEquivOfConj (f := R.rotation.vertex)
      (g := (r54RelabelRotation π R.rotation).vertex) π
      (fun d => by simp [r54RelabelRotation])) R.point

private lemma r54RelabelPointed_point {m : ℕ} (π : Equiv.Perm (Fin (2 * m)))
    (R : RawPointedPlanarMap m) :
    (r54RelabelPointed π R).point =
      (orbitEquivOfConj (f := R.rotation.vertex)
        (g := (r54RelabelRotation π R.rotation).vertex) π
        (fun d => by simp [r54RelabelRotation])) R.point := rfl

private theorem r54PlanarRotationSystem_ext {m : ℕ} {R S : PlanarRotationSystem m}
    (hE : R.edge = S.edge) (hV : R.vertex = S.vertex) : R = S := by
  cases R
  cases S
  simp_all

private theorem r54RawPointedPlanarMap_ext {m : ℕ} {R S : RawPointedPlanarMap m}
    (hRot : R.rotation = S.rotation) (hRoot : R.rootDart = S.rootDart)
    (hP : HEq R.point S.point) : R = S := by
  have hrb : R.toRawBoundaryMap = S.toRawBoundaryMap := by
    rw [RawBoundaryMap.mk.injEq]
    exact ⟨hRot, hRoot⟩
  change ({ toRawBoundaryMap := R.toRawBoundaryMap, point := R.point } :
      RawPointedPlanarMap m) =
    ({ toRawBoundaryMap := S.toRawBoundaryMap, point := S.point } : RawPointedPlanarMap m)
  rw [RawPointedPlanarMap.mk.injEq]
  exact ⟨hrb, hP⟩

private lemma r54heq_orbit {D : Type*} {f g : Equiv.Perm D} (h : f = g) (a : D) :
    HEq (orbit f a) (orbit g a) := by
  subst h
  exact heq_of_eq rfl

private theorem r54RelabelPointed_iso {m : ℕ} (π : Equiv.Perm (Fin (2 * m)))
    (R : RawPointedPlanarMap m) : R.Iso (r54RelabelPointed π R) := by
  refine ⟨π, ?_, ?_, rfl, ?_⟩
  · intro d
    simp [r54RelabelPointed, r54RelabelRotation]
  · intro d
    simp [r54RelabelPointed, r54RelabelRotation]
  · intro d
    let E := orbitEquivOfConj (f := R.rotation.vertex)
      (g := (r54RelabelRotation π R.rotation).vertex) π
      (fun d => by simp [r54RelabelRotation])
    have hE : E (orbit R.rotation.vertex d) =
        orbit (r54RelabelPointed π R).rotation.vertex (π d) := rfl
    have hP : E R.point = (r54RelabelPointed π R).point := rfl
    constructor
    · intro h
      rw [← hE, ← hP, h]
    · intro h
      apply E.injective
      rw [hE, h, hP]

private theorem r54Iso_symm {m : ℕ} {R S : RawPointedPlanarMap m} (h : R.Iso S) : S.Iso R := by
  obtain ⟨e, hE, hV, hR, hP⟩ := h
  refine ⟨e.symm, ?_, ?_, ?_, ?_⟩
  · intro d
    apply e.injective
    rw [e.apply_symm_apply, hE (e.symm d), e.apply_symm_apply]
  · intro d
    apply e.injective
    rw [e.apply_symm_apply, hV (e.symm d), e.apply_symm_apply]
  · apply e.injective
    rw [e.apply_symm_apply, hR]
  · intro d
    simpa using (hP (e.symm d)).symm

private theorem r54Iso_trans {m : ℕ} {R S T : RawPointedPlanarMap m}
    (hRS : R.Iso S) (hST : S.Iso T) : R.Iso T := by
  obtain ⟨e, hE, hV, hR, hP⟩ := hRS
  obtain ⟨e', hE', hV', hR', hP'⟩ := hST
  refine ⟨e.trans e', ?_, ?_, ?_, ?_⟩
  · intro d
    change e' (e (R.rotation.edge d)) = T.rotation.edge (e' (e d))
    rw [hE d, hE' (e d)]
  · intro d
    change e' (e (R.rotation.vertex d)) = T.rotation.vertex (e' (e d))
    rw [hV d, hV' (e d)]
  · change e' (e R.rootDart) = T.rootDart
    rw [hR, hR']
  · intro d
    exact (hP d).trans (hP' (e d))

private theorem r54Iso_iff_exists_relabel {m : ℕ} {R S : RawPointedPlanarMap m} :
    R.Iso S ↔ ∃ π : Equiv.Perm (Fin (2 * m)), r54RelabelPointed π R = S := by
  constructor
  · rintro ⟨e, hE, hV, hRoot, hP⟩
    refine ⟨e, ?_⟩
    let T := r54RelabelPointed e R
    have hEdge : T.rotation.edge = S.rotation.edge := by
      apply Equiv.ext
      intro d
      calc
        T.rotation.edge d = e (R.rotation.edge (e.symm d)) := by
          simp [T, r54RelabelPointed, r54RelabelRotation]
        _ = S.rotation.edge (e (e.symm d)) := by rw [hE]
        _ = S.rotation.edge d := by simp
    have hVertex : T.rotation.vertex = S.rotation.vertex := by
      apply Equiv.ext
      intro d
      calc
        T.rotation.vertex d = e (R.rotation.vertex (e.symm d)) := by
          simp [T, r54RelabelPointed, r54RelabelRotation]
        _ = S.rotation.vertex (e (e.symm d)) := by rw [hV]
        _ = S.rotation.vertex d := by simp
    have hRot : T.rotation = S.rotation :=
      r54PlanarRotationSystem_ext hEdge hVertex
    have hRootT : T.rootDart = S.rootDart := hRoot
    have hPoint : HEq T.point S.point := by
      obtain ⟨dR, hdR⟩ := Quotient.exists_rep R.point
      have hdR' : orbit R.rotation.vertex dR = R.point := hdR
      have hTS : T.point = orbit T.rotation.vertex (e dR) := by
        rw [r54RelabelPointed_point, ← hdR', orbitEquivOfConj_orbit]
        rfl
      have hSP : orbit S.rotation.vertex (e dR) = S.point := by
        exact (hP dR).1 hdR'
      have hEqOrbit : HEq (orbit T.rotation.vertex (e dR))
          (orbit S.rotation.vertex (e dR)) := r54heq_orbit hVertex (e dR)
      exact (heq_of_eq hTS).trans (hEqOrbit.trans (heq_of_eq hSP))
    exact r54RawPointedPlanarMap_ext hRot hRootT hPoint
  · rintro ⟨π, rfl⟩
    exact r54RelabelPointed_iso π R

/-- A permutation of the darts of a connected rotation system that commutes with its two
permutations and fixes one dart is the identity. -/
theorem eq_one_of_rotationConnected {D : Type*} {α π : Equiv.Perm D}
    (hconn : RotationConnected α π) (e : Equiv.Perm D)
    (hα : ∀ d, e (α d) = α (e d)) (hπ : ∀ d, e (π d) = π (e d))
    (d0 : D) (hroot : e d0 = d0) : e = 1 := by
  have hinvα : ∀ d, e (α.symm d) = α.symm (e d) := by
    intro d
    apply α.injective
    rw [← hα (α.symm d), α.apply_symm_apply, α.apply_symm_apply]
  have hinvπ : ∀ d, e (π.symm d) = π.symm (e d) := by
    intro d
    apply π.injective
    rw [← hπ (π.symm d), π.apply_symm_apply, π.apply_symm_apply]
  have hfold_comm : ∀ (gs : List (Equiv.Perm D)) (x : D),
      (∀ g ∈ gs, g = α ∨ g = α.symm ∨ g = π ∨ g = π.symm) →
      e (gs.foldl (fun x g => g x) x) = gs.foldl (fun x g => g x) (e x) := by
    intro gs
    induction gs with
    | nil => intro x _; rfl
    | cons g gs ih =>
      intro x hgmem
      simp only [List.foldl_cons]
      have hmem : ∀ h ∈ gs, h = α ∨ h = α.symm ∨ h = π ∨ h = π.symm :=
        fun h hh => hgmem h (List.mem_cons_of_mem _ hh)
      rw [ih (g x) hmem]
      have hg : e (g x) = g (e x) := by
        rcases hgmem g List.mem_cons_self with rfl | rfl | rfl | rfl
        · exact hα x
        · exact hinvα x
        · exact hπ x
        · exact hinvπ x
      rw [hg]
  apply Equiv.ext
  intro d
  obtain ⟨gs, hgs, hfold⟩ := hconn d0 d
  have h := hfold_comm gs d0 hgs
  rw [hfold, hroot] at h
  simpa [hfold] using h

private theorem r54RelabelPointed_injective {m : ℕ} (R : RawPointedPlanarMap m) :
    Function.Injective (fun π : Equiv.Perm (Fin (2 * m)) => r54RelabelPointed π R) := by
  intro π τ h
  let e : Equiv.Perm (Fin (2 * m)) := τ⁻¹ * π
  have hrot : (r54RelabelPointed π R).rotation = (r54RelabelPointed τ R).rotation :=
    congrArg (fun X : RawPointedPlanarMap m => X.rotation) h
  have hEdge : π.permCongr R.rotation.edge = τ.permCongr R.rotation.edge :=
    congrArg PlanarRotationSystem.edge hrot
  have hVertex : π.permCongr R.rotation.vertex = τ.permCongr R.rotation.vertex :=
    congrArg PlanarRotationSystem.vertex hrot
  have hRoot : π R.rootDart = τ R.rootDart :=
    congrArg (fun X : RawPointedPlanarMap m => X.rootDart) h
  have hCommEdge : ∀ d, e (R.rotation.edge d) = R.rotation.edge (e d) := by
    intro d
    have hπd : π (R.rotation.edge d) = (π.permCongr R.rotation.edge) (π d) := by
      simp
    calc
      e (R.rotation.edge d) = τ⁻¹ (π (R.rotation.edge d)) := rfl
      _ = τ⁻¹ ((π.permCongr R.rotation.edge) (π d)) := by rw [hπd]
      _ = τ⁻¹ ((τ.permCongr R.rotation.edge) (π d)) := by rw [hEdge]
      _ = τ⁻¹ (τ (R.rotation.edge (τ.symm (π d)))) := by
        simp
      _ = R.rotation.edge (e d) := by simp [e]
  have hCommVertex : ∀ d, e (R.rotation.vertex d) = R.rotation.vertex (e d) := by
    intro d
    have hπd : π (R.rotation.vertex d) = (π.permCongr R.rotation.vertex) (π d) := by
      simp
    calc
      e (R.rotation.vertex d) = τ⁻¹ (π (R.rotation.vertex d)) := rfl
      _ = τ⁻¹ ((π.permCongr R.rotation.vertex) (π d)) := by rw [hπd]
      _ = τ⁻¹ ((τ.permCongr R.rotation.vertex) (π d)) := by rw [hVertex]
      _ = τ⁻¹ (τ (R.rotation.vertex (τ.symm (π d)))) := by
        simp
      _ = R.rotation.vertex (e d) := by simp [e]
  have hFixRoot : e R.rootDart = R.rootDart := by
    calc
      e R.rootDart = τ⁻¹ (π R.rootDart) := rfl
      _ = τ⁻¹ (τ R.rootDart) := by rw [hRoot]
      _ = R.rootDart := by simp
  have he : e = 1 :=
    eq_one_of_rotationConnected R.rotation.connected e hCommEdge hCommVertex
      R.rootDart hFixRoot
  have hπτ : π = τ := by
    have := congrArg (fun p => τ * p) he
    simpa [e] using this
  exact hπτ

private lemma r54card_nonflat_eq_two_mul_desc {m : ℕ} (ρ : PlanarRotationSystem m)
    (p : OrbitClass ρ.vertex) :
    Nat.card {d : Fin (2 * m) //
        (planarGraph ρ).dist (orbit ρ.vertex (ρ.edge d)) p ≠
          (planarGraph ρ).dist (orbit ρ.vertex d) p} =
      2 * Nat.card {d : Fin (2 * m) //
        (planarGraph ρ).dist (orbit ρ.vertex (ρ.edge d)) p <
          (planarGraph ρ).dist (orbit ρ.vertex d) p} := by
  classical
  let P : Fin (2 * m) → Prop := fun d =>
    (planarGraph ρ).dist (orbit ρ.vertex (ρ.edge d)) p <
      (planarGraph ρ).dist (orbit ρ.vertex d) p
  let Q : Fin (2 * m) → Prop := fun d =>
    (planarGraph ρ).dist (orbit ρ.vertex d) p <
      (planarGraph ρ).dist (orbit ρ.vertex (ρ.edge d)) p
  have hpred : (fun d : Fin (2 * m) =>
      (planarGraph ρ).dist (orbit ρ.vertex (ρ.edge d)) p ≠
        (planarGraph ρ).dist (orbit ρ.vertex d) p) = fun d => P d ∨ Q d := by
    funext d
    apply propext
    rw [ne_iff_lt_or_gt]
  have hdisj : Disjoint P Q := by
    rw [Pi.disjoint_iff]
    intro d
    rw [disjoint_iff_inf_le]
    exact fun h => lt_asymm h.1 h.2
  have hcardQ : Nat.card {d : Fin (2 * m) // Q d} = Nat.card {d : Fin (2 * m) // P d} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Fintype.card_congr ?_
    refine
      { toFun := fun d => ⟨ρ.edge d.1, by
          simpa [P, Q, ρ.edge_involutive] using d.2⟩
        invFun := fun d => ⟨ρ.edge d.1, by
          simpa [P, Q, ρ.edge_involutive] using d.2⟩
        left_inv := fun d => Subtype.ext (ρ.edge_involutive d.1)
        right_inv := fun d => Subtype.ext (ρ.edge_involutive d.1) }
  have hcardOr : Nat.card {d : Fin (2 * m) // P d ∨ Q d} =
      Nat.card {d : Fin (2 * m) // P d} + Nat.card {d : Fin (2 * m) // Q d} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_or_disjoint P Q hdisj
  rw [hpred, hcardOr, hcardQ]
  change Nat.card {d : Fin (2 * m) // P d} + Nat.card {d : Fin (2 * m) // P d} =
    2 * Nat.card {d : Fin (2 * m) // P d}
  omega

private noncomputable def r54RootMap {m : ℕ} (ρ : PlanarRotationSystem m)
    (p : OrbitClass ρ.vertex) (d : Fin (2 * m)) : RawPointedPlanarMap m where
  toRawBoundaryMap := { rotation := ρ, rootDart := d }
  point := p

private def r54Base {m : ℕ} (R : RawPointedPlanarMap m) :
    Σ ρ : PlanarRotationSystem m, OrbitClass ρ.vertex :=
  ⟨R.rotation, R.point⟩

private lemma r54RootMap_base {m : ℕ} (ρ : PlanarRotationSystem m)
    (p : OrbitClass ρ.vertex) (d : Fin (2 * m)) :
    r54Base (r54RootMap ρ p d) = ⟨ρ, p⟩ := rfl

private lemma r54RootMap_ext {m : ℕ} (ρ : PlanarRotationSystem m)
    (p : OrbitClass ρ.vertex) (d d' : Fin (2 * m)) :
    r54RootMap ρ p d = r54RootMap ρ p d' ↔ d = d' := by
  constructor
  · intro h
    exact congrArg (fun X : RawPointedPlanarMap m => X.rootDart) h
  · intro h
    rw [h]

private lemma r54RootMap_update {m : ℕ} (ρ : PlanarRotationSystem m)
    (p : OrbitClass ρ.vertex) (d d' : Fin (2 * m)) :
    { r54RootMap ρ p d with rootDart := d' } = r54RootMap ρ p d' := by
  rfl

private lemma r54RootMap_eq_of_base {m : ℕ} (ρ : PlanarRotationSystem m)
    (p : OrbitClass ρ.vertex) (R : RawPointedPlanarMap m)
    (hbase : r54Base R = ⟨ρ, p⟩) :
    r54RootMap ρ p R.rootDart = R := by
  cases hbase
  rfl

private lemma r54RootMap_base_eq {m : ℕ} (ρ : PlanarRotationSystem m)
    (p : OrbitClass ρ.vertex) (R : RawPointedPlanarMap m)
    (hbase : r54Base R = ⟨ρ, p⟩) :
    R = r54RootMap ρ p R.rootDart :=
  (r54RootMap_eq_of_base ρ p R hbase).symm




open scoped Classical in
private lemma r54_sum_fiber {m : ℕ} (ρ : PlanarRotationSystem m)
    (p : OrbitClass ρ.vertex) (G : RawPointedPlanarMap m → ℝ) :
    ∑ R ∈ Finset.univ.filter (fun R => r54Base R = ⟨ρ, p⟩), G R =
      ∑ d : Fin (2 * m), G (r54RootMap ρ p d) := by
  classical
  have hfilter : Finset.univ.filter (fun R : RawPointedPlanarMap m => r54Base R = ⟨ρ, p⟩)
      = Finset.univ.image (fun d : Fin (2 * m) => r54RootMap ρ p d) := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hbase
      exact ⟨R.rootDart, (r54RootMap_base_eq ρ p R hbase).symm⟩
    · rintro ⟨d, rfl⟩
      exact r54RootMap_base ρ p d
  rw [hfilter, Finset.sum_image]
  intro d _ d' _ h
  exact (r54RootMap_ext ρ p d d').1 h

/-- A rooted map has no automorphism, so each isomorphism class of rooted pointed maps with `m`
edges has `(2 m)!` elements. -/
theorem finsum_rawPointedPlanarMap {m : ℕ} {ι : Type*} [Finite ι] (r : ι → RawPointedPlanarMap m)
    (hr : ∀ i j, (r i).Iso (r j) → i = j) (S : Set (RawPointedPlanarMap m))
    (hS : ∀ R, R ∈ S ↔ ∃ i, (r i).Iso R) (F : RawPointedPlanarMap m → ℝ)
    (hF : ∀ R R', R.Iso R' → F R = F R') :
    ∑ᶠ R ∈ S, F R = (2 * m).factorial * ∑ᶠ i, F (r i) := by
  classical
  have hfinι : Fintype ι := Fintype.ofFinite ι
  have hL : ∑ᶠ R ∈ S, F R =
      ∑ R : RawPointedPlanarMap m, if R ∈ S then F R else 0 := by
    rw [finsum_mem_def, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun R _ => ?_
    simp [Set.indicator]
  have hR : ∑ᶠ i, F (r i) = ∑ i : ι, F (r i) := finsum_eq_sum_of_fintype _
  have hsplit : ∀ R : RawPointedPlanarMap m,
      (if R ∈ S then F R else 0) = ∑ i : ι, if (r i).Iso R then F R else 0 := by
    intro R
    by_cases hRS : R ∈ S
    · obtain ⟨i, hi⟩ := (hS R).1 hRS
      rw [ite_eq_left hRS]
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left hi]
      · intro j _ hji
        rw [ite_eq_right]
        intro hj
        exact hji (hr j i (r54Iso_trans hj (r54Iso_symm hi)))
      · intro hi'
        exact (hi' (Finset.mem_univ i)).elim
    · rw [ite_eq_right hRS]
      symm
      apply Finset.sum_eq_zero
      intro i _
      rw [ite_eq_right]
      intro hi
      exact hRS ((hS R).2 ⟨i, hi⟩)
  rw [hL, hR]
  calc
    ∑ R : RawPointedPlanarMap m, (if R ∈ S then F R else 0)
        = ∑ R : RawPointedPlanarMap m,
            ∑ i : ι, (if (r i).Iso R then F R else 0) :=
          Finset.sum_congr rfl fun R _ => hsplit R
    _ = ∑ i : ι, ∑ R : RawPointedPlanarMap m, (if (r i).Iso R then F R else 0) :=
          Finset.sum_comm
    _ = ∑ i : ι, (2 * m).factorial * F (r i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          let f : Equiv.Perm (Fin (2 * m)) → RawPointedPlanarMap m :=
            fun π => r54RelabelPointed π (r i)
          have hinj : Function.Injective f := r54RelabelPointed_injective (r i)
          have hfilter : Finset.univ.filter (fun R : RawPointedPlanarMap m => (r i).Iso R)
              = Finset.univ.image f := by
            ext R
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact r54Iso_iff_exists_relabel
          rw [← Finset.sum_filter, hfilter,
            Finset.sum_image (fun x _ y _ hxy => hinj hxy)]
          have hconst : ∀ π : Equiv.Perm (Fin (2 * m)),
              F (f π) = F (r i) := by
            intro π
            exact (hF (r i) (f π) (r54RelabelPointed_iso π (r i))).symm
          simp_rw [hconst]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
    _ = (2 * m).factorial * ∑ i : ι, F (r i) :=
          ((Finset.mul_sum Finset.univ (fun i => F (r i))) ((2 * m).factorial : ℝ)).symm

/-- Among the `2 m` choices of the root, twice the number of non-flat edges are not flat. -/
theorem mul_finsum_rootNotFlat {m : ℕ} (S : Set (RawPointedPlanarMap m))
    (hS : ∀ R ∈ S, ∀ d, ({ R with rootDart := d } : RawPointedPlanarMap m) ∈ S)
    (hE : ∀ R ∈ S, 0 < R.nonFlatEdges) (F : RawPointedPlanarMap m → ℝ)
    (hF : ∀ (R : RawPointedPlanarMap m) (d : Fin (2 * m)), F { R with rootDart := d } = F R) :
    m * ∑ᶠ R ∈ {R | R ∈ S ∧ R.RootNotFlat}, F R * (R.nonFlatEdges : ℝ)⁻¹ = ∑ᶠ R ∈ S, F R := by
  classical
  have hL : ∑ᶠ R ∈ {R | R ∈ S ∧ R.RootNotFlat}, F R * (R.nonFlatEdges : ℝ)⁻¹ =
      ∑ R : RawPointedPlanarMap m,
        if R ∈ S ∧ R.RootNotFlat then F R * (R.nonFlatEdges : ℝ)⁻¹ else 0 := by
    rw [finsum_mem_def, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun R _ => ?_
    simp [Set.indicator]
  have hR : ∑ᶠ R ∈ S, F R =
      ∑ R : RawPointedPlanarMap m, if R ∈ S then F R else 0 := by
    rw [finsum_mem_def, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun R _ => ?_
    simp [Set.indicator]
  rw [hL, hR, Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ r54Base
        (fun R => (m : ℝ) * (if R ∈ S ∧ R.RootNotFlat then
          F R * (R.nonFlatEdges : ℝ)⁻¹ else 0)),
      ← Finset.sum_fiberwise Finset.univ r54Base
        (fun R => if R ∈ S then F R else 0)]
  apply Finset.sum_congr rfl
  intro b _
  rcases b with ⟨ρ, p⟩
  rw [r54_sum_fiber ρ p (fun R => if R ∈ S then F R else 0),
    r54_sum_fiber ρ p (fun R => (m : ℝ) * (if R ∈ S ∧ R.RootNotFlat then
      F R * (R.nonFlatEdges : ℝ)⁻¹ else 0))]
  by_cases hne : ∃ R0 : RawPointedPlanarMap m, R0 ∈ S ∧ r54Base R0 = ⟨ρ, p⟩
  · obtain ⟨R0, hR0S, hbase⟩ := hne
    let E0 : ℕ := R0.nonFlatEdges
    have hE0pos : 0 < E0 := hE R0 hR0S
    have hRd_eq : ∀ d : Fin (2 * m),
        r54RootMap ρ p d = { R0 with rootDart := d } := by
      intro d
      rw [← r54RootMap_eq_of_base ρ p R0 hbase]
      exact (r54RootMap_update ρ p R0.rootDart d).symm
    have hRfib : ∑ d : Fin (2 * m),
        (if r54RootMap ρ p d ∈ S then F (r54RootMap ρ p d) else 0) =
        ((2 * m : ℕ) : ℝ) * F R0 := by
      have hEq : ∀ d : Fin (2 * m),
          (if r54RootMap ρ p d ∈ S then F (r54RootMap ρ p d) else 0) = F R0 := by
        intro d
        rw [hRd_eq d, ite_eq_left (hS R0 hR0S d), hF R0 d]
      simp_rw [hEq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    let P : Fin (2 * m) → Prop := fun d =>
      (planarGraph ρ).dist (orbit ρ.vertex (ρ.edge d)) p ≠
        (planarGraph ρ).dist (orbit ρ.vertex d) p
    have hPiff : ∀ d : Fin (2 * m), (r54RootMap ρ p d).RootNotFlat ↔ P d := by
      intro d
      exact ne_comm
    let D : Fin (2 * m) → Prop := fun d =>
      (planarGraph ρ).dist (orbit ρ.vertex (ρ.edge d)) p <
        (planarGraph ρ).dist (orbit ρ.vertex d) p
    have hE0 : E0 = Nat.card {d : Fin (2 * m) // D d} := by
      dsimp [E0, RawPointedPlanarMap.nonFlatEdges, D]
      rw [r54RootMap_base_eq ρ p R0 hbase]
      rfl
    have hcardP : Nat.card {d : Fin (2 * m) // P d} = 2 * E0 := by
      rw [r54card_nonflat_eq_two_mul_desc ρ p]
      rw [← hE0]
    have hsumP : ∑ d : Fin (2 * m),
        (if P d then F R0 * (E0 : ℝ)⁻¹ else 0) =
        ((2 * E0 : ℕ) : ℝ) * (F R0 * (E0 : ℝ)⁻¹) := by
      rw [← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcardFilter : (Finset.univ.filter P).card = 2 * E0 := by
        rw [← Fintype.card_subtype P, ← Nat.card_eq_fintype_card]
        exact hcardP
      rw [hcardFilter]
    have hLfib : ∑ d : Fin (2 * m), (m : ℝ) * (if r54RootMap ρ p d ∈ S ∧
          (r54RootMap ρ p d).RootNotFlat then
            F (r54RootMap ρ p d) * ((r54RootMap ρ p d).nonFlatEdges : ℝ)⁻¹ else 0) =
        ((2 * m : ℕ) : ℝ) * F R0 := by
      have hterm : ∀ d : Fin (2 * m),
          (m : ℝ) * (if r54RootMap ρ p d ∈ S ∧
            (r54RootMap ρ p d).RootNotFlat then
              F (r54RootMap ρ p d) * ((r54RootMap ρ p d).nonFlatEdges : ℝ)⁻¹ else 0) =
          (m : ℝ) * (if P d then F R0 * (E0 : ℝ)⁻¹ else 0) := by
        intro d
        have hmem : r54RootMap ρ p d ∈ S := by
          rw [hRd_eq d]
          exact hS R0 hR0S d
        have hFd : F (r54RootMap ρ p d) = F R0 := by
          rw [hRd_eq d, hF R0 d]
        have hEd : (r54RootMap ρ p d).nonFlatEdges = E0 := by
          rw [hRd_eq d]
          rfl
        have hnf := hPiff d
        by_cases hp : P d
        · rw [ite_eq_left ⟨hmem, hnf.2 hp⟩, ite_eq_left hp, hFd, hEd]
        · rw [ite_eq_right (fun h => hp (hnf.1 h.2)), ite_eq_right hp]
      calc
        ∑ d : Fin (2 * m), (m : ℝ) * (if r54RootMap ρ p d ∈ S ∧
              (r54RootMap ρ p d).RootNotFlat then
                F (r54RootMap ρ p d) * ((r54RootMap ρ p d).nonFlatEdges : ℝ)⁻¹ else 0)
            = ∑ d : Fin (2 * m),
                (m : ℝ) * (if P d then F R0 * (E0 : ℝ)⁻¹ else 0) :=
              Finset.sum_congr rfl fun d _ => hterm d
        _ = (m : ℝ) * ∑ d : Fin (2 * m),
                (if P d then F R0 * (E0 : ℝ)⁻¹ else 0) :=
              ((Finset.mul_sum Finset.univ
                fun d => if P d then F R0 * (E0 : ℝ)⁻¹ else 0) (m : ℝ)).symm
        _ = (m : ℝ) * (((2 * E0 : ℕ) : ℝ) * (F R0 * (E0 : ℝ)⁻¹)) := by rw [hsumP]
        _ = ((2 * m : ℕ) : ℝ) * F R0 := by
              have hE0ne : (E0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hE0pos)
              push_cast
              field_simp [hE0ne]
    rw [hRfib, hLfib]
  · have hRzero : ∑ d : Fin (2 * m),
        (if r54RootMap ρ p d ∈ S then F (r54RootMap ρ p d) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro d _
      rw [ite_eq_right]
      intro hmem
      exact hne ⟨r54RootMap ρ p d, hmem, r54RootMap_base ρ p d⟩
    have hLzero : ∑ d : Fin (2 * m), (m : ℝ) * (if r54RootMap ρ p d ∈ S ∧
          (r54RootMap ρ p d).RootNotFlat then
            F (r54RootMap ρ p d) * ((r54RootMap ρ p d).nonFlatEdges : ℝ)⁻¹ else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro d _
      rw [ite_eq_right (show ¬ (r54RootMap ρ p d ∈ S ∧
        (r54RootMap ρ p d).RootNotFlat) from
          fun h => hne ⟨r54RootMap ρ p d, h.1, r54RootMap_base ρ p d⟩)]
      simp
    rw [hRzero, hLzero]

end BrownianMap


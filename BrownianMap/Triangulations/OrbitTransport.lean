/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.Basic
public import BrownianMap.Quadrangulations.CutGraph
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Transport of orbits and graph distances

A bijection of darts that intertwines two permutations carries the orbits of one onto the orbits of
the other, and a renaming of the darts of a planar map preserves the graph distance. The module also
records that the target of a corner in a labelled contour is unique.
-/

@[expose] public section

open BGW BGW.RandomMaps

namespace BrownianMap

/-! ## Orbits of one permutation -/

/-- Two darts have the same orbit exactly when they lie in the same cycle. -/
theorem orbit_eq_iff_sameCycle {D : Type*} (f : Equiv.Perm D) (a b : D) :
    orbit f a = orbit f b ↔ f.SameCycle a b := by
  change Quotient.mk _ a = Quotient.mk _ b ↔ _
  rw [Quotient.eq]
  rfl

/-- The orbit of a dart is invariant under the permutation. -/
theorem orbit_perm_apply {D : Type*} (f : Equiv.Perm D) (a : D) :
    orbit f (f a) = orbit f a :=
  (orbit_eq_iff_sameCycle f _ _).2
    (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl f a))

/-! ## Transport between two dart types -/

section Conj

variable {D E : Type*} {f : Equiv.Perm D} {g : Equiv.Perm E}

/-- A bijection that intertwines two permutations preserves their cycles. -/
theorem sameCycle_of_conj (e : D ≃ E) (h : ∀ d, e (f d) = g (e d)) {a b : D}
    (hab : f.SameCycle a b) : g.SameCycle (e a) (e b) := by
  obtain ⟨i, rfl⟩ := hab
  refine ⟨i, ?_⟩
  have hg : g = e.permCongr f := by
    ext y
    simpa using (h (e.symm y)).symm
  rw [hg, ← Equiv.permCongrHom_coe, ← map_zpow]
  simp

/-- A bijection that intertwines two permutations preserves and reflects their cycles. -/
theorem sameCycle_iff_of_conj (e : D ≃ E) (h : ∀ d, e (f d) = g (e d)) (a b : D) :
    g.SameCycle (e a) (e b) ↔ f.SameCycle a b :=
  ⟨fun hab => by
    have hab' := sameCycle_of_conj e.symm (f := g) (g := f) (fun d => e.injective (by simp [h])) hab
    rwa [e.symm_apply_apply, e.symm_apply_apply] at hab', sameCycle_of_conj e h⟩

/-- The bijection between the orbits of two conjugate permutations. -/
def orbitEquivOfConj (e : D ≃ E) (h : ∀ d, e (f d) = g (e d)) : OrbitClass f ≃ OrbitClass g :=
  Quotient.congr e fun a b => (sameCycle_iff_of_conj e h a b).symm

/-- The bijection of orbits sends the orbit of a dart to the orbit of its image. -/
theorem orbitEquivOfConj_orbit (e : D ≃ E) (h : ∀ d, e (f d) = g (e d)) (d : D) :
    orbitEquivOfConj e h (orbit f d) = orbit g (e d) := rfl

/-- Corresponding orbits of two conjugate permutations have the same number of darts. -/
theorem natCard_fibre_of_conj (e : D ≃ E) (h : ∀ d, e (f d) = g (e d)) (x : OrbitClass f) :
    Nat.card {d // orbit f d = x} = Nat.card {d // orbit g d = orbitEquivOfConj e h x} :=
  Nat.card_congr (e.subtypeEquiv fun d => by
    rw [← orbitEquivOfConj_orbit e h, (orbitEquivOfConj e h).injective.eq_iff])

/-- An injective map that intertwines two permutations preserves and reflects their orbits. -/
theorem orbit_eq_iff_of_injective {j : D → E} (hj : Function.Injective j)
    (h : ∀ d, j (f d) = g (j d)) (a b : D) :
    orbit g (j a) = orbit g (j b) ↔ orbit f a = orbit f b := by
  have hz : ∀ (i : ℤ) (d : D), j ((f ^ i) d) = (g ^ i) (j d) := by
    intro i
    induction i using Int.induction_on with
    | zero => intro d; simp
    | succ i ih =>
      intro d
      rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h]
    | pred i ih =>
      intro d
      have hd : j (f⁻¹ d) = g⁻¹ (j d) := by
        apply g.injective
        rw [← h]
        simp
      rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hd]
  rw [orbit_eq_iff_sameCycle, orbit_eq_iff_sameCycle]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, hj ((hz i a).trans hi)⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (hz i a).symm.trans (congrArg j hi)⟩

end Conj

/-- A renaming that preserves the pairs of opposite darts preserves the ends of edges. -/
theorem exists_dart_iff_of_conj {D E : Type*} {α σ : Equiv.Perm D} {α' σ' : Equiv.Perm E}
    (e : D ≃ E) (hα : ∀ d, e (α d) = α' (e d)) (hσ : ∀ d, e (σ d) = σ' (e d))
    (v w : OrbitClass σ) :
    (∃ d, orbit σ' d = orbitEquivOfConj e hσ v ∧
        orbit σ' (α' d) = orbitEquivOfConj e hσ w) ↔
      ∃ d, orbit σ d = v ∧ orbit σ (α d) = w := by
  rw [← e.exists_congr_right]
  refine exists_congr fun d => ?_
  rw [← hα, ← orbitEquivOfConj_orbit e hσ, ← orbitEquivOfConj_orbit e hσ,
    (orbitEquivOfConj e hσ).injective.eq_iff, (orbitEquivOfConj e hσ).injective.eq_iff]

/-! ## Graph distances -/

/-- An isomorphism of connected graphs preserves the graph distance. -/
theorem dist_graphIso_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (f : G ≃g H) (u v : V) :
    H.dist (f u) (f v) = G.dist u v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  obtain ⟨q, hq⟩ := hH.exists_walk_length_eq_dist (f u) (f v)
  refine le_antisymm ?_ ?_
  · simpa [hp] using H.dist_le (p.map f.toHom)
  · simpa [hq] using G.dist_le (q.map f.symm.toHom)

/-- A renaming of the darts of a planar map preserves the graph distance. -/
theorem dist_planarGraph_of_conj {m : ℕ} {R S : PlanarRotationSystem m}
    (e : Fin (2 * m) ≃ Fin (2 * m)) (hE : ∀ d, e (R.edge d) = S.edge (e d))
    (hV : ∀ d, e (R.vertex d) = S.vertex (e d)) (u v : OrbitClass R.vertex) :
    (planarGraph S).dist (orbitEquivOfConj e hV u) (orbitEquivOfConj e hV v) =
      (planarGraph R).dist u v :=
  dist_graphIso_apply (connected_planarGraph R) (connected_planarGraph S)
    ⟨orbitEquivOfConj e hV, fun {v w} => by
      simp only [planarGraph, SimpleGraph.fromRel_adj, exists_dart_iff_of_conj e hE hV, ne_eq,
        (orbitEquivOfConj e hV).injective.eq_iff]⟩ u v

/-- The vertices of a planar map, with or without the graph distance. -/
def PlanarVertex.equivOrbitClass {m : ℕ} (R : PlanarRotationSystem m) :
    PlanarVertex R ≃ OrbitClass R.vertex where
  toFun v := v.vertex
  invFun q := ⟨q⟩
  left_inv _ := PlanarVertex.ext rfl
  right_inv _ := rfl

/-! ## The target of a corner -/

/-- The target of a corner of a labelled contour is unique. -/
theorem IsCyclicTarget.unique {V : Type*} {c : ℕ → V} {N : ℕ} {ℓ : V → ℤ} {i : ℕ}
    {x y : Option V} (hx : IsCyclicTarget c N ℓ i x) (hy : IsCyclicTarget c N ℓ i y) :
    x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some v =>
      obtain ⟨m, _, _, hl, _⟩ := hy
      have := hx v
      rw [hl] at this
      omega
  | some v =>
    cases y with
    | none =>
      obtain ⟨m, _, _, hl, _⟩ := hx
      have := hy v
      rw [hl] at this
      omega
    | some w =>
      obtain ⟨m, hm, hcm, hl, hmin⟩ := hx
      obtain ⟨m', hm', hcm', hl', hmin'⟩ := hy
      have hmeq : m = m' := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hle := hmin' m (by omega)
          rw [hcm, hl] at hle
          omega
        · have hle := hmin m' (by omega)
          rw [hcm', hl'] at hle
          omega
      subst hmeq
      rw [← hcm, ← hcm']

end BrownianMap

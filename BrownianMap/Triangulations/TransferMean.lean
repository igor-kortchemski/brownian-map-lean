/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.RawCount
import BrownianMap.Triangulations.UniformFacts

/-!
# Means over uniform triangulations as weighted means over codes

The mean over uniform pointed triangulations is expressed as a weighted mean over the codes,
with the inverse number of non-flat edges as weight.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-! ### Private helpers for counting -/

private lemma r55_orbitCongr_point {m : ℕ} {R S : RawPointedPlanarMap m}
    (e : Fin (2 * m) ≃ Fin (2 * m))
    (hV : ∀ d, e (R.rotation.vertex d) = S.rotation.vertex (e d))
    (hP : ∀ d, orbit R.rotation.vertex d = R.point ↔
      orbit S.rotation.vertex (e d) = S.point) :
    orbitEquivOfConj e hV R.point = S.point := by
  obtain ⟨d, hd⟩ := Quotient.exists_rep R.point
  have hd' : orbit R.rotation.vertex d = R.point := hd
  rw [← hd', orbitEquivOfConj_orbit e hV d]
  exact (hP d).1 hd'

private theorem r55_rootNotFlat_iff_of_iso {m : ℕ} {R S : RawPointedPlanarMap m}
    (h : R.Iso S) : R.RootNotFlat ↔ S.RootNotFlat := by
  obtain ⟨e, hE, hV, hRoot, hP⟩ := h
  have hpt : orbitEquivOfConj e hV R.point = S.point :=
    r55_orbitCongr_point e hV hP
  have hd1 : (planarGraph S.rotation).dist
        (orbit S.rotation.vertex S.rootDart) S.point =
      (planarGraph R.rotation).dist
        (orbit R.rotation.vertex R.rootDart) R.point := by
    have hdist := dist_planarGraph_of_conj e hE hV (orbit R.rotation.vertex R.rootDart) R.point
    rw [orbitEquivOfConj_orbit, hRoot, hpt] at hdist
    exact hdist
  have hd2 : (planarGraph S.rotation).dist
        (orbit S.rotation.vertex (S.rotation.edge S.rootDart)) S.point =
      (planarGraph R.rotation).dist
        (orbit R.rotation.vertex (R.rotation.edge R.rootDart)) R.point := by
    have hdist := dist_planarGraph_of_conj e hE hV
      (orbit R.rotation.vertex (R.rotation.edge R.rootDart)) R.point
    have harg : orbitEquivOfConj e hV
        (orbit R.rotation.vertex (R.rotation.edge R.rootDart)) =
        orbit S.rotation.vertex (S.rotation.edge S.rootDart) := by
      rw [orbitEquivOfConj_orbit, hE, hRoot]
    rw [harg, hpt] at hdist
    exact hdist
  unfold RawPointedPlanarMap.RootNotFlat
  rw [hd1, hd2]

private theorem r55_nonFlatEdges_eq_of_iso {m : ℕ} {R S : RawPointedPlanarMap m}
    (h : R.Iso S) : R.nonFlatEdges = S.nonFlatEdges := by
  obtain ⟨e, hE, hV, hRoot, hP⟩ := h
  have hpt : orbitEquivOfConj e hV R.point = S.point :=
    r55_orbitCongr_point e hV hP
  let PR : Fin (2 * m) → Prop := fun d =>
    (planarGraph R.rotation).dist
        (orbit R.rotation.vertex (R.rotation.edge d)) R.point <
      (planarGraph R.rotation).dist (orbit R.rotation.vertex d) R.point
  let PS : Fin (2 * m) → Prop := fun d =>
    (planarGraph S.rotation).dist
        (orbit S.rotation.vertex (S.rotation.edge d)) S.point <
      (planarGraph S.rotation).dist (orbit S.rotation.vertex d) S.point
  have hpred : ∀ d, PR d ↔ PS (e d) := by
    intro d
    have hd1 := dist_planarGraph_of_conj e hE hV
      (orbit R.rotation.vertex (R.rotation.edge d)) R.point
    have hd2 := dist_planarGraph_of_conj e hE hV (orbit R.rotation.vertex d) R.point
    have harg1 : orbitEquivOfConj e hV
        (orbit R.rotation.vertex (R.rotation.edge d)) =
        orbit S.rotation.vertex (S.rotation.edge (e d)) := by
      rw [orbitEquivOfConj_orbit, hE]
    have harg2 : orbitEquivOfConj e hV (orbit R.rotation.vertex d) =
        orbit S.rotation.vertex (e d) := orbitEquivOfConj_orbit e hV d
    rw [harg1, hpt] at hd1
    rw [harg2, hpt] at hd2
    dsimp [PR, PS]
    rw [hd1, hd2]
  have hcard : Nat.card {d : Fin (2 * m) // PR d} =
      Nat.card {d : Fin (2 * m) // PS d} := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun x => ⟨e x.1, (hpred x.1).1 x.2⟩
        invFun := fun x => ⟨e.symm x.1, ?_⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1) }
    exact (hpred (e.symm x.1)).2 (by simpa using x.2)
  unfold RawPointedPlanarMap.nonFlatEdges
  exact hcard

private theorem r55Point_eq_of_iso {m : ℕ} (R : RawBoundaryMap m)
    (p q : OrbitClass R.rotation.vertex)
    (h : ({ toRawBoundaryMap := R, point := p } : RawPointedPlanarMap m).Iso
      { toRawBoundaryMap := R, point := q }) : p = q := by
  obtain ⟨e, hE, hV, hRoot, hP⟩ := h
  have he : e = 1 := eq_one_of_rotationConnected R.rotation.connected e hE hV
    R.rootDart hRoot
  obtain ⟨d, hd⟩ := Quotient.exists_rep p
  have hd' : orbit R.rotation.vertex d = p := hd
  have hq : orbit R.rotation.vertex d = q := by
    have h1 := (hP d).1 hd'
    simpa [he] using h1
  exact hd'.symm.trans hq

private theorem r55_rawBoundaryIso {m : ℕ} {R S : RawPointedPlanarMap m} (h : R.Iso S) :
    RawBoundaryMapIso R.toRawBoundaryMap S.toRawBoundaryMap := by
  obtain ⟨e, hE, hV, hRoot, -⟩ := h
  exact ⟨e, hE, hV, hRoot⟩

private theorem r55_isTriangulated_congr {m : ℕ} {R S : RawBoundaryMap m}
    (h : RawBoundaryMapIso R S) (hR : IsTriangulated R.rotation) :
    IsTriangulated S.rotation := by
  obtain ⟨e, hE, hV, -⟩ := h
  have hface : ∀ d, e (R.rotation.facePerm d) = S.rotation.facePerm (e d) := by
    intro d
    change e (R.rotation.vertex (R.rotation.edge d)) =
      S.rotation.vertex (S.rotation.edge (e d))
    rw [hV, hE]
  let F : OrbitClass R.rotation.facePerm ≃ OrbitClass S.rotation.facePerm :=
    orbitEquivOfConj e hface
  intro f
  obtain ⟨fR, rfl⟩ := F.surjective f
  show Nat.card {d : Fin (2 * m) // orbit S.rotation.facePerm d = F fR} = 3
  rw [← natCard_fibre_of_conj e hface fR]
  exact hR fR

private lemma r55_isTriangulated_rooted_out {n : ℕ} (M : RootedTriangulation (n + 3)) :
    IsTriangulated M.1.out.rotation := by
  obtain ⟨R0, hquot, htri⟩ := M.2
  have hout : Quotient.mk _ M.1.out = Quotient.mk _ R0 :=
    (Quotient.out_eq M.1).trans hquot.symm
  exact r55_isTriangulated_congr (Quotient.exact hout.symm) htri

private lemma r55_card_vertex_planar_rooted {n : ℕ} (M : RootedTriangulation (n + 3)) :
    Nat.card (PlanarVertex M.1.out.rotation) = n + 3 := by
  calc
    Nat.card (PlanarVertex M.1.out.rotation) =
        Nat.card (OrbitClass M.1.out.rotation.vertex) :=
      Nat.card_congr (PlanarVertex.equivOrbitClass M.1.out.rotation)
    _ = n + 3 :=
      card_vertex_of_isTriangulated (n := n + 3) (by omega) M.1.out.rotation
        (r55_isTriangulated_rooted_out M)

private theorem r55_nonFlatEdges_pos {m : ℕ} (R : RawPointedPlanarMap m)
    (hN : 2 ≤ Nat.card (OrbitClass R.rotation.vertex)) : 0 < R.nonFlatEdges := by
  classical
  let r55FintypeV : Fintype (OrbitClass R.rotation.vertex) := Fintype.ofFinite _
  have hlt : 1 < Fintype.card (OrbitClass R.rotation.vertex) := by
    rw [← Nat.card_eq_fintype_card]
    omega
  let r55NontrivialV : Nontrivial (OrbitClass R.rotation.vertex) :=
    Fintype.one_lt_card_iff_nontrivial.mp hlt
  obtain ⟨w, hadj⟩ :=
    (connected_planarGraph R.rotation).preconnected.exists_adj_of_nontrivial R.point
  have hadj' : R.point ≠ w ∧ ((∃ d, orbit R.rotation.vertex d = R.point ∧
      orbit R.rotation.vertex (R.rotation.edge d) = w) ∨
      (∃ d, orbit R.rotation.vertex d = w ∧
        orbit R.rotation.vertex (R.rotation.edge d) = R.point)) := by
    simpa [planarGraph] using hadj
  have hdist : (planarGraph R.rotation).dist w R.point = 1 :=
    (SimpleGraph.dist_eq_one_iff_adj).2 hadj.symm
  have hex : ∃ d : Fin (2 * m),
      (planarGraph R.rotation).dist
          (orbit R.rotation.vertex (R.rotation.edge d)) R.point <
        (planarGraph R.rotation).dist (orbit R.rotation.vertex d) R.point := by
    obtain ⟨_, hrel | hrel⟩ := hadj'
    · obtain ⟨d, hd1, hd2⟩ := hrel
      refine ⟨R.rotation.edge d, ?_⟩
      have hedge : R.rotation.edge (R.rotation.edge d) = d :=
        R.rotation.edge_involutive d
      change (planarGraph R.rotation).dist
          (orbit R.rotation.vertex (R.rotation.edge (R.rotation.edge d))) R.point <
        (planarGraph R.rotation).dist
          (orbit R.rotation.vertex (R.rotation.edge d)) R.point
      rw [hedge, hd1, hd2, hdist]
      simp
    · obtain ⟨d, hd1, hd2⟩ := hrel
      refine ⟨d, ?_⟩
      rw [hd1, hd2, hdist]
      simp
  obtain ⟨d0, hd0⟩ := hex
  unfold RawPointedPlanarMap.nonFlatEdges
  exact Finite.card_pos_iff.mpr ⟨⟨d0, hd0⟩⟩

private lemma r55_finsum_one_real {α : Type*} [Finite α] :
    ∑ᶠ _ : α, (1 : ℝ) = (Nat.card α : ℝ) := by
  classical
  let r55Fintype : Fintype α := Fintype.ofFinite α
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  simp

private lemma r55_pointedMean_eq {m : ℕ} (F : RawPointedPlanarMap m → ℝ)
    (R : RawBoundaryMap m) :
    pointedMean F R = (Nat.card (PlanarVertex R.rotation) : ℝ)⁻¹ *
      ∑ᶠ v : PlanarVertex R.rotation,
        F { toRawBoundaryMap := R, point := v.vertex } := by
  unfold pointedMean
  exact integral_uniformLaw_eq_inv_mul_finsum _

private lemma r55_triangulationMean_eq {n : ℕ}
    (F : RawPointedPlanarMap (3 * (n + 3 - 2)) → ℝ) :
    triangulationMean n F = (Nat.card (RootedTriangulation (n + 3)) : ℝ)⁻¹ *
      ∑ᶠ M : RootedTriangulation (n + 3), pointedMean F M.1.out := by
  unfold triangulationMean
  exact integral_uniformLaw_eq_inv_mul_finsum _

private lemma r55_meanRootWeight_eq (n : ℕ) :
    meanRootWeight n = (Nat.card (DecoratedTree (n + 2)) : ℝ)⁻¹ *
      ∑ᶠ T : DecoratedTree (n + 2), T.rootWeight := by
  unfold meanRootWeight
  exact integral_uniformLaw_eq_inv_mul_finsum _

private lemma r55_pointedMean_one {m : ℕ} (R : RawBoundaryMap m) :
    pointedMean (fun _ : RawPointedPlanarMap m => (1 : ℝ)) R = 1 := by
  rw [r55_pointedMean_eq]
  have hcardpos : (Nat.card (PlanarVertex R.rotation) : ℝ) ≠ 0 := by
    have hpos : 0 < Nat.card (PlanarVertex R.rotation) := Nat.card_pos
    exact_mod_cast hpos.ne'
  rw [r55_finsum_one_real, inv_mul_cancel₀ hcardpos]

private lemma r55_sum_code_rootWeight (n : ℕ) :
    ∑ᶠ c : DecoratedTree (n + 2) × Bool, c.1.rootWeight =
      (Nat.card (DecoratedTree (n + 2) × Bool) : ℝ) * meanRootWeight n := by
  classical
  let r55FintypeTree : Fintype (DecoratedTree (n + 2)) := Fintype.ofFinite _
  have hcard : (Fintype.card (DecoratedTree (n + 2)) : ℝ) ≠ 0 := by
    have hpos : 0 < Fintype.card (DecoratedTree (n + 2)) :=
      Fintype.card_pos_iff.mpr inferInstance
    exact_mod_cast hpos.ne'
  rw [finsum_eq_sum_of_fintype]
  rw [r55_meanRootWeight_eq, finsum_eq_sum_of_fintype]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]
  simp_rw [← two_mul]
  rw [← Finset.mul_sum]
  push_cast
  field_simp [hcard]

/-- **Counting labelled darts.** The mean over uniform triangulations is a weighted mean over the
codes. -/
theorem TriangulationCoding.triangulationMean_mul {n : ℕ} (Φ : TriangulationCoding n)
    {F : RawPointedPlanarMap (3 * (n + 3 - 2)) → ℝ} (hF : IsMapInvariant F) :
    triangulationMean n F * meanRootWeight n =
      ∫ c, F (Φ.map c) * c.1.rootWeight
        ∂(uniformLaw (DecoratedTree (n + 2) × Bool) : Measure (DecoratedTree (n + 2) × Bool)) := by
  classical
  let m : ℕ := 3 * (n + 3 - 2)
  let RT := RootedTriangulation (n + 3)
  let Code := DecoratedTree (n + 2) × Bool
  let ι := Σ M : RT, PlanarVertex M.1.out.rotation
  let rep : ι → RawPointedPlanarMap m := fun x =>
    { toRawBoundaryMap := x.1.1.out, point := x.2.vertex }
  let S : Set (RawPointedPlanarMap m) := {R | IsTriangulated R.rotation}
  let SN : Set (RawPointedPlanarMap m) := {R | R ∈ S ∧ R.RootNotFlat}
  have h_root_closed : ∀ R ∈ S, ∀ d : Fin (2 * m),
      ({ R with rootDart := d } : RawPointedPlanarMap m) ∈ S := by
    intro R hR d
    exact hR
  have h_nonflat_pos : ∀ R ∈ S, 0 < R.nonFlatEdges := by
    intro R hR
    apply r55_nonFlatEdges_pos R
    have hcard : Nat.card (OrbitClass R.rotation.vertex) = n + 3 :=
      card_vertex_of_isTriangulated (n := n + 3) (by omega) R.rotation hR
    rw [hcard]
    omega
  have hr_code : ∀ c c' : Code, (Φ.map c).Iso (Φ.map c') → c = c' :=
    fun c c' h => Φ.injective c c' h
  have hSN_rep : ∀ R : RawPointedPlanarMap m,
      R ∈ SN ↔ ∃ c : Code, (Φ.map c).Iso R := by
    intro R
    constructor
    · intro hR
      exact Φ.surjective R hR.1 hR.2
    · rintro ⟨c, hIso⟩
      exact ⟨r55_isTriangulated_congr (r55_rawBoundaryIso hIso) (Φ.isTriangulated c),
        (r55_rootNotFlat_iff_of_iso hIso).1 (Φ.rootNotFlat c)⟩
  have hr_rep : ∀ x y : ι, (rep x).Iso (rep y) → x = y := by
    rintro ⟨Mx, vx⟩ ⟨My, vy⟩ hIso
    have hBoundary : RawBoundaryMapIso Mx.1.out My.1.out := r55_rawBoundaryIso hIso
    have hMquot : Mx.1 = My.1 := by
      have h := Quotient.sound (s := boundaryMapSetoid m) hBoundary
      simpa only [Quotient.out_eq] using h
    have hM : Mx = My := Subtype.ext hMquot
    subst My
    change ({ toRawBoundaryMap := Mx.1.out, point := vx.vertex } :
        RawPointedPlanarMap m).Iso
      { toRawBoundaryMap := Mx.1.out, point := vy.vertex } at hIso
    have hpt : vx.vertex = vy.vertex :=
      r55Point_eq_of_iso Mx.1.out vx.vertex vy.vertex hIso
    have hVeq : vx = vy := PlanarVertex.ext hpt
    cases hVeq
    rfl
  have hS_rep : ∀ R : RawPointedPlanarMap m, R ∈ S ↔ ∃ x : ι, (rep x).Iso R := by
    intro R
    constructor
    · intro hRtri
      let M : RT :=
        ⟨Quotient.mk _ R.toRawBoundaryMap, ⟨R.toRawBoundaryMap, rfl, hRtri⟩⟩
      have hout : Quotient.mk (boundaryMapSetoid m) M.1.out =
          Quotient.mk (boundaryMapSetoid m) R.toRawBoundaryMap :=
        Quotient.out_eq M.1
      have hIsoB : RawBoundaryMapIso M.1.out R.toRawBoundaryMap :=
        Quotient.exact (s := boundaryMapSetoid m) hout
      obtain ⟨e, hE, hV, hRoot⟩ := hIsoB
      obtain ⟨dR, hdR⟩ := Quotient.exists_rep R.point
      let v : PlanarVertex M.1.out.rotation :=
        ⟨orbit M.1.out.rotation.vertex (e.symm dR)⟩
      let x : ι := ⟨M, v⟩
      refine ⟨x, ?_⟩
      let E : OrbitClass M.1.out.rotation.vertex ≃ OrbitClass R.rotation.vertex :=
        orbitEquivOfConj e hV
      have hEapply : ∀ d : Fin (2 * m),
          E (orbit M.1.out.rotation.vertex d) = orbit R.rotation.vertex (e d) :=
        fun d => orbitEquivOfConj_orbit e hV d
      have hEv : E v.vertex = R.point := by
        dsimp [v]
        rw [hEapply, e.apply_symm_apply]
        exact hdR
      refine ⟨e, hE, hV, hRoot, ?_⟩
      intro d
      constructor
      · intro hd
        have h := congrArg E hd
        rw [hEapply d, hEv] at h
        exact h
      · intro hd
        apply E.injective
        rw [hEapply d, hEv]
        exact hd
    · rintro ⟨x, hIso⟩
      exact r55_isTriangulated_congr (r55_rawBoundaryIso hIso)
        (r55_isTriangulated_rooted_out x.1)
  have hroot_any : ∀ (G : RawPointedPlanarMap m → ℝ),
      (∀ (R : RawPointedPlanarMap m) (d : Fin (2 * m)),
        G { R with rootDart := d } = G R) →
      (m : ℝ) * ∑ᶠ R ∈ SN, G R * (R.nonFlatEdges : ℝ)⁻¹ = ∑ᶠ R ∈ S, G R := by
    intro G hGroot
    exact mul_finsum_rootNotFlat S h_root_closed h_nonflat_pos G hGroot
  have hall_any : ∀ (G : RawPointedPlanarMap m → ℝ),
      (∀ R R', R.Iso R' → G R = G R') →
      ∑ᶠ R ∈ S, G R = ((2 * m).factorial : ℝ) * ∑ᶠ x : ι, G (rep x) := by
    intro G hGiso
    exact finsum_rawPointedPlanarMap rep hr_rep S hS_rep G hGiso
  have hcode_any : ∀ (G : RawPointedPlanarMap m → ℝ),
      (∀ R R', R.Iso R' → G R = G R') →
      ∑ᶠ R ∈ SN, G R = ((2 * m).factorial : ℝ) *
        ∑ᶠ c : Code, G (Φ.map c) := by
    intro G hGiso
    exact finsum_rawPointedPlanarMap (fun c : Code => Φ.map c) hr_code SN hSN_rep G hGiso
  have hM_any : ∀ (G : RawPointedPlanarMap m → ℝ), IsMapInvariant G →
      (m : ℝ) * ∑ᶠ c : Code, G (Φ.map c) * c.1.rootWeight =
        ∑ᶠ x : ι, G (rep x) := by
    intro G hG
    let Gwt : RawPointedPlanarMap m → ℝ := fun R =>
      G R * (R.nonFlatEdges : ℝ)⁻¹
    have hGwt_iso : ∀ R R', R.Iso R' → Gwt R = Gwt R' := by
      intro R R' hRR'
      dsimp [Gwt]
      rw [hG.iso R R' hRR', r55_nonFlatEdges_eq_of_iso hRR']
    have hcode : ∑ᶠ R ∈ SN, Gwt R = ((2 * m).factorial : ℝ) *
        ∑ᶠ c : Code, Gwt (Φ.map c) :=
      hcode_any Gwt hGwt_iso
    have hcode_eval : ∀ c : Code,
        Gwt (Φ.map c) = G (Φ.map c) * c.1.rootWeight := by
      intro c
      dsimp [Gwt, DecoratedTree.rootWeight]
      rw [Φ.nonFlatEdges_eq c]
    have hcode' : ∑ᶠ R ∈ SN, Gwt R = ((2 * m).factorial : ℝ) *
        ∑ᶠ c : Code, G (Φ.map c) * c.1.rootWeight := by
      rw [hcode]
      simp_rw [hcode_eval]
    have hall : ∑ᶠ R ∈ S, G R = ((2 * m).factorial : ℝ) * ∑ᶠ x : ι, G (rep x) :=
      hall_any G hG.iso
    have hrootG : (m : ℝ) * ∑ᶠ R ∈ SN, Gwt R = ∑ᶠ R ∈ S, G R :=
      hroot_any G hG.root
    have hfac : ((2 * m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcombined :
        ((2 * m).factorial : ℝ) *
            ((m : ℝ) * ∑ᶠ c : Code, G (Φ.map c) * c.1.rootWeight) =
          ((2 * m).factorial : ℝ) * ∑ᶠ x : ι, G (rep x) := by
      calc
        ((2 * m).factorial : ℝ) *
              ((m : ℝ) * ∑ᶠ c : Code, G (Φ.map c) * c.1.rootWeight)
            = (m : ℝ) * (((2 * m).factorial : ℝ) *
                ∑ᶠ c : Code, G (Φ.map c) * c.1.rootWeight) := by rw [mul_left_comm]
        _ = (m : ℝ) * ∑ᶠ R ∈ SN, Gwt R := by rw [hcode']
        _ = ∑ᶠ R ∈ S, G R := hrootG
        _ = ((2 * m).factorial : ℝ) * ∑ᶠ x : ι, G (rep x) := hall
    exact mul_left_cancel₀ hfac hcombined
  have h_rep_any : ∀ G : RawPointedPlanarMap m → ℝ,
      ∑ᶠ x : ι, G (rep x) =
        ((n + 3 : ℕ) : ℝ) * ∑ᶠ M : RT, pointedMean G M.1.out := by
    intro G
    let r55FintypeRT : Fintype RT := Fintype.ofFinite _
    let r55FintypeFiber : ∀ M : RT,
        Fintype (PlanarVertex M.1.out.rotation) := fun M => Fintype.ofFinite _
    have hpointed : ∀ M : RT,
        ∑ᶠ v : PlanarVertex M.1.out.rotation,
            G { toRawBoundaryMap := M.1.out, point := v.vertex } =
          ((n + 3 : ℕ) : ℝ) * pointedMean G M.1.out := by
      intro M
      rw [r55_pointedMean_eq, r55_card_vertex_planar_rooted M]
      have hV : ((n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hV]
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    rw [Fintype.sum_sigma, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro M _
    change (∑ v : PlanarVertex M.1.out.rotation,
        G { toRawBoundaryMap := M.1.out, point := v.vertex }) =
      ((n + 3 : ℕ) : ℝ) * pointedMean G M.1.out
    have h := hpointed M
    rw [finsum_eq_sum_of_fintype] at h
    exact h
  have hMF0 : (m : ℝ) * ∑ᶠ c : Code, F (Φ.map c) * c.1.rootWeight =
      ∑ᶠ x : ι, F (rep x) :=
    hM_any F hF
  have hMF : (m : ℝ) * ∑ᶠ c : Code, F (Φ.map c) * c.1.rootWeight =
      ((n + 3 : ℕ) : ℝ) * ∑ᶠ M : RT, pointedMean F M.1.out := by
    rw [hMF0]
    exact h_rep_any F
  have hOne : IsMapInvariant (fun _ : RawPointedPlanarMap m => (1 : ℝ)) :=
    ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
  have hMOne : (m : ℝ) * ∑ᶠ c : Code, c.1.rootWeight =
      ((n + 3 : ℕ) : ℝ) * (Nat.card RT : ℝ) := by
    have h := hM_any (fun _ : RawPointedPlanarMap m => (1 : ℝ)) hOne
    simp only [one_mul] at h
    rw [h_rep_any (fun _ : RawPointedPlanarMap m => (1 : ℝ))] at h
    simp_rw [r55_pointedMean_one] at h
    rw [r55_finsum_one_real] at h
    exact h
  let A : ℝ := ∑ᶠ c : Code, F (Φ.map c) * c.1.rootWeight
  let B : ℝ := ∑ᶠ c : Code, c.1.rootWeight
  let K : ℝ := ∑ᶠ M : RT, pointedMean F M.1.out
  let cardRT : ℝ := (Nat.card RT : ℝ)
  let cardCode : ℝ := (Nat.card Code : ℝ)
  let V : ℝ := ((n + 3 : ℕ) : ℝ)
  have hMF' : (m : ℝ) * A = V * K := hMF
  have hMOne' : (m : ℝ) * B = V * cardRT := hMOne
  have hB : B = cardCode * meanRootWeight n := r55_sum_code_rootWeight n
  have hVne : V ≠ 0 := by
    dsimp [V]
    positivity
  have hcardRTpos : 0 < Nat.card RT := Nat.card_pos
  have hcardRTne : cardRT ≠ 0 := by
    dsimp [cardRT]
    exact_mod_cast hcardRTpos.ne'
  have hcardCodepos : 0 < Nat.card Code := Nat.card_pos
  have hcardCodene : cardCode ≠ 0 := by
    dsimp [cardCode]
    exact_mod_cast hcardCodepos.ne'
  have hkey_mul : V * (K * B) = V * (cardRT * A) := by
    calc
      V * (K * B) = (V * K) * B := by ring
      _ = ((m : ℝ) * A) * B := by rw [← hMF']
      _ = A * ((m : ℝ) * B) := by ring
      _ = A * (V * cardRT) := by rw [hMOne']
      _ = V * (cardRT * A) := by ring
  have hkey : K * B = cardRT * A := mul_left_cancel₀ hVne hkey_mul
  have htri : triangulationMean n F = cardRT⁻¹ * K := by
    dsimp [cardRT, K, RT]
    exact r55_triangulationMean_eq F
  have hint : ∫ c, F (Φ.map c) * c.1.rootWeight
        ∂(uniformLaw (DecoratedTree (n + 2) × Bool) :
          Measure (DecoratedTree (n + 2) × Bool)) = cardCode⁻¹ * A := by
    dsimp [cardCode, A, Code]
    exact integral_uniformLaw_eq_inv_mul_finsum _
  have hfinal_mul :
      cardRT * cardCode * (triangulationMean n F * meanRootWeight n) =
        cardRT * cardCode * (cardCode⁻¹ * A) := by
    calc
      cardRT * cardCode * (triangulationMean n F * meanRootWeight n)
          = cardRT * cardCode * ((cardRT⁻¹ * K) * meanRootWeight n) := by rw [htri]
      _ = cardCode * (K * meanRootWeight n) := by
            field_simp [hcardRTne]
      _ = K * (cardCode * meanRootWeight n) := by ring
      _ = K * B := by rw [hB]
      _ = cardRT * A := hkey
      _ = cardRT * cardCode * (cardCode⁻¹ * A) := by
            field_simp [hcardCodene]
  have hprodne : cardRT * cardCode ≠ 0 := mul_ne_zero hcardRTne hcardCodene
  have hfinal : triangulationMean n F * meanRootWeight n = cardCode⁻¹ * A :=
    mul_left_cancel₀ hprodne hfinal_mul
  exact hfinal.trans hint.symm

end BrownianMap

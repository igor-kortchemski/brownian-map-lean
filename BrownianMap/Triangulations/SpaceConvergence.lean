/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.FirstVisit
public import BrownianMap.Identification.Criterion
import BrownianMap.Triangulations.UniformFacts
import BrownianMap.Triangulations.CodeContour
import BrownianMap.Triangulations.UniformSampler
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Convergence of the spaces along codes

The rescaled spaces of the coded maps converge to the space coded by the limit of the
rescaled distance functions.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-- The index in `Fin N` sampled by a uniform time in `[0,1]`. -/
private noncomputable def idxFin (N : ℕ) (hN : 2 ≤ N) (u : I) : Fin N :=
  ⟨cellIndex N u, cellIndex_lt N (by omega) u⟩

private lemma preimage_idxFin {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    idxFin N hN ⁻¹' {j} = {t : I | cellIndex N t = j.1} := by
  ext u
  simp [idxFin, Fin.ext_iff]

private lemma measurable_idxFin (N : ℕ) (hN : 2 ≤ N) : Measurable (idxFin N hN) :=
  measurable_to_countable' fun j => by
    rw [preimage_idxFin]
    exact measurableSet_cellIndex_eq (by omega) j

private lemma map_idxFin_eq_uniformLaw (N : ℕ) (hN : 2 ≤ N) [Nonempty (Fin N)] :
    (volume : Measure I).map (idxFin N hN) = (uniformLaw (Fin N) : Measure (Fin N)) := by
  refine Measure.ext_of_singleton fun j => ?_
  rw [Measure.map_apply (measurable_idxFin N hN) (measurableSet_singleton j),
    uniformLaw_atom_eq_inv_card, Nat.card_fin, preimage_idxFin, volume_cellIndex_eq (by omega) j,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

private noncomputable def treeEquiv {N : ℕ} (T : DecoratedTree N) :
    Fin N ≃ T.tree.Vertex where
  toFun j := T.tree.dfsEquiv (finCongr T.size_eq.symm j)
  invFun u := finCongr T.size_eq (T.tree.dfsEquiv.symm u)
  left_inv j := by
    simp
  right_inv u := by
    simp

private abbrev nonPointVertices {n : ℕ} (Φ : TriangulationCoding n)
    (c : DecoratedTree (n + 2) × Bool) :=
  {v : PlanarVertex (Φ.map c).rotation // v ≠ ⟨(Φ.map c).point⟩}

private noncomputable def nonPointEquiv {n : ℕ} (Φ : TriangulationCoding n)
    (c : DecoratedTree (n + 2) × Bool) :
    Fin (n + 2) ≃ nonPointVertices Φ c := by
  classical
  let T := c.1
  let g : Fin (n + 2) → nonPointVertices Φ c := fun j =>
    ⟨⟨Φ.vertex c (some (treeEquiv T j))⟩, by
      intro h
      have hv : Φ.vertex c (some (treeEquiv T j)) = (Φ.map c).point :=
        congrArg PlanarVertex.vertex h
      have hv' : Φ.vertex c (some (treeEquiv T j)) = Φ.vertex c none := by
        rw [hv, ← Φ.vertex_none c]
      have hsome : some (treeEquiv T j) = none := (Φ.vertex c).injective hv'
      cases hsome⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro j₁ j₂ hj
    have h1 : Φ.vertex c (some (treeEquiv T j₁)) = Φ.vertex c (some (treeEquiv T j₂)) :=
      congrArg (fun v : nonPointVertices Φ c => (v.1 : PlanarVertex _).vertex) hj
    have h2 : some (treeEquiv T j₁) = some (treeEquiv T j₂) := (Φ.vertex c).injective h1
    have h3 : treeEquiv T j₁ = treeEquiv T j₂ := Option.some.inj h2
    exact (treeEquiv T).injective h3
  · intro v
    cases ho : (Φ.vertex c).symm v.1.vertex with
    | none =>
      exfalso
      apply v.2
      have hval : v.1.vertex = (Φ.map c).point := by
        have h := (Φ.vertex c).apply_symm_apply v.1.vertex
        rw [ho, Φ.vertex_none c] at h
        exact h.symm
      exact PlanarVertex.ext hval
    | some u =>
      refine ⟨(treeEquiv T).symm u, ?_⟩
      apply Subtype.ext
      apply PlanarVertex.ext
      change Φ.vertex c (some (treeEquiv T ((treeEquiv T).symm u))) = v.1.vertex
      rw [Equiv.apply_symm_apply]
      have h := (Φ.vertex c).apply_symm_apply v.1.vertex
      rwa [ho] at h

private lemma nonPointEquiv_apply_val {n : ℕ} (Φ : TriangulationCoding n)
    (c : DecoratedTree (n + 2) × Bool) (j : Fin (n + 2)) :
    ((nonPointEquiv Φ c j).1 : PlanarVertex (Φ.map c).rotation) =
      ⟨Φ.vertex c (some (treeEquiv c.1 j))⟩ := rfl

private lemma dist_planarVertex_eq {m : ℕ} (R : PlanarRotationSystem m)
    (u v : PlanarVertex R) :
    dist u v = ((planarGraph R).dist u.vertex v.vertex : ℝ) := rfl

private lemma treeEquiv_eq_corner {N : ℕ} (T : DecoratedTree N) (i : Fin N) :
    treeEquiv T i = T.corner (firstVisit T.tree i.val) := by
  change T.tree.dfsEquiv (finCongr T.size_eq.symm i) =
    contourVertex T.tree (firstVisit T.tree i.val)
  have h := contourVertex_firstVisit T.tree (finCongr T.size_eq.symm i)
  have hval : (finCongr T.size_eq.symm i).val = i.val := rfl
  rw [hval] at h
  exact h.symm

/-- The uniform modulus of `D` at scale `η`. -/
private noncomputable def uModulus (D : C(I × I, ℝ)) (η : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ p q : I × I, dist p q ≤ η ∧ x = |D p - D q|}

private lemma bddAbove_uModulus (D : C(I × I, ℝ)) (η : ℝ) :
    BddAbove {x : ℝ | ∃ p q : I × I, dist p q ≤ η ∧ x = |D p - D q|} := by
  have hb : BddAbove (Set.range fun p : I × I => |D p|) :=
    (isCompact_range (continuous_abs.comp D.continuous)).isBounded.bddAbove
  obtain ⟨B, hB⟩ := hb
  refine ⟨2 * B, ?_⟩
  rintro x ⟨p, q, _, rfl⟩
  have hp := hB ⟨p, rfl⟩
  have hq := hB ⟨q, rfl⟩
  have habs : |D p - D q| ≤ |D p| + |D q| := abs_sub _ _
  linarith

private lemma le_uModulus (D : C(I × I, ℝ)) {η : ℝ} {p q : I × I} (h : dist p q ≤ η) :
    |D p - D q| ≤ uModulus D η :=
  le_csSup (bddAbove_uModulus D η) ⟨p, q, h, rfl⟩

private lemma uModulus_nonneg (D : C(I × I, ℝ)) {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ uModulus D η := by
  have h0 : (0 : ℝ) = |D (0, 0) - D (0, 0)| := by simp
  rw [h0]
  exact le_uModulus D (p := (0, 0)) (q := (0, 0)) (by simpa using hη)

private lemma tendsto_uModulus {D : C(I × I, ℝ)} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδnn : ∀ k, 0 ≤ δ k) :
    Tendsto (fun k => uModulus D (δ k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hunif := CompactSpace.uniformContinuous_of_continuous D.continuous
  rw [Metric.uniformContinuous_iff] at hunif
  obtain ⟨η, hηpos, hη⟩ := hunif (ε / 2) (by linarith)
  have hev : ∀ᶠ k in atTop, δ k < η := hδ.eventually (eventually_lt_nhds hηpos)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  refine ⟨K, fun k hk => ?_⟩
  have hδk : 0 ≤ δ k := hδnn k
  have hle : uModulus D (δ k) ≤ ε / 2 := by
    refine csSup_le ⟨0, ?_⟩ ?_
    · exact ⟨(0, 0), (0, 0), by simpa using hδk, by simp⟩
    · rintro x ⟨p, q, hpq, rfl⟩
      have hdist : dist p q < η := lt_of_le_of_lt hpq (hK k hk)
      have h := hη hdist
      rw [Real.dist_eq] at h
      exact le_of_lt h
  have hnn : 0 ≤ uModulus D (δ k) := uModulus_nonneg D hδk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

private lemma tendsto_natCast_phi_add_atTop {φ : ℕ → ℕ} (hφ : StrictMono φ) (c : ℕ) :
    Tendsto (fun k => ((φ k + c : ℕ) : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro a
  obtain ⟨N, hN⟩ := exists_nat_ge a
  refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
  have hk_le : k ≤ φ k := hφ.id_le k
  have h1 : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast (le_trans hk hk_le)
  have h2 : (φ k : ℝ) ≤ ((φ k + c : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
  linarith

private lemma tendsto_inv_natCast_phi_add_zero {φ : ℕ → ℕ} (hφ : StrictMono φ) (c : ℕ) :
    Tendsto (fun k => ((φ k + c : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_phi_add_atTop hφ c)

private lemma tendsto_one_div_natCast_phi_add_zero {φ : ℕ → ℕ} (hφ : StrictMono φ) (c : ℕ) :
    Tendsto (fun k => (1 : ℝ) / ((φ k + c : ℕ) : ℝ)) atTop (𝓝 0) := by
  simpa [one_div] using tendsto_inv_natCast_phi_add_zero hφ c

/-- The uniform law on `X` is a convex combination of the uniform law on the complement of
`x₀` and the Dirac mass at `x₀`. -/
private lemma uniformLaw_eq_convex_combo
    {X V : Type*} [Finite X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (ι : V → X) (hι_inj : Function.Injective ι) (hι_meas : Measurable ι)
    (x₀ : X) (hι_range : Set.range ι = {x | x ≠ x₀})
    (hcard : Nat.card V + 1 = Nat.card X) :
    (uniformLaw X : Measure X) =
      ENNReal.ofReal (1 - 1 / (Nat.card X : ℝ)) •
        ((uniformLaw V : Measure V).map ι) +
      ENNReal.ofReal (1 / (Nat.card X : ℝ)) • Measure.dirac x₀ := by
  classical
  set M := Nat.card V with hMdef
  set N := Nat.card X with hNdef
  have hXpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.card_pos (α := X)
  have hVpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.card_pos (α := V)
  have hMN : (M : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hcard
  have hnonneg : 0 ≤ 1 - 1 / (N : ℝ) := by
    have h1 : (1 : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hXpos]
      exact_mod_cast (Nat.card_pos (α := X))
    linarith
  have hmap_atom : ∀ x : X, ((uniformLaw V : Measure V).map ι) {x} =
      if x ∈ Set.range ι then (M : ℝ≥0∞)⁻¹ else 0 := by
    intro x
    rw [Measure.map_apply hι_meas (measurableSet_singleton x)]
    split_ifs with hx
    · obtain ⟨v, rfl⟩ := hx
      have hpre : ι ⁻¹' {ι v} = {v} := by
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h => hι_inj h, fun h => by rw [h]⟩
      rw [hpre, uniformLaw_atom_eq_inv_card]
    · have hempty : ι ⁻¹' {x} = ∅ := by
        ext w
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hx ⟨w, h⟩
      rw [hempty, measure_empty]
  have hR : ENNReal.ofReal (1 - 1 / (N : ℝ)) * (M : ℝ≥0∞)⁻¹ = (N : ℝ≥0∞)⁻¹ := by
    have hMcast : (M : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((M : ℝ)⁻¹) := by
      rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_inv_of_pos hVpos]
    have hNcast : (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((N : ℝ)⁻¹) := by
      rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_inv_of_pos hXpos]
    rw [hMcast, hNcast, ← ENNReal.ofReal_mul hnonneg]
    congr 1
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hXpos
    have hMne : (M : ℝ) ≠ 0 := ne_of_gt hVpos
    field_simp [hNne, hMne]
    linarith
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    uniformLaw_atom_eq_inv_card, hmap_atom x, Measure.dirac_apply]
  by_cases hx : x = x₀
  · subst hx
    have hnot : x ∉ Set.range ι := by
      rw [hι_range]
      simp
    rw [ite_eq_right hnot]
    simp only [Set.indicator_of_mem (by simp : x ∈ ({x} : Set X)), Pi.one_apply,
      mul_zero, zero_add, mul_one]
    rw [one_div, ENNReal.ofReal_inv_of_pos hXpos, ENNReal.ofReal_natCast]
  · have hin : x ∈ Set.range ι := by
      rw [hι_range]
      exact hx
    rw [ite_eq_left hin]
    have hdirac0 : ({x} : Set X).indicator (1 : X → ℝ≥0∞) x₀ = 0 := by
      simp [Set.indicator, Ne.symm hx]
    rw [hdirac0, mul_zero, add_zero]
    exact hR.symm

private lemma levyProkhorovDist_le_of_convex_comb
    {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
    (μ ν κ : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure κ]
    {t : ℝ} (ht0 : 0 ≤ t)
    (hμ : μ = ENNReal.ofReal (1 - t) • ν + ENNReal.ofReal t • κ) :
    levyProkhorovDist μ ν ≤ t := by
  apply levyProkhorovDist_le_of_forall_le μ ν ht0
  intro ε B hε hB
  have hε0 : 0 < ε := lt_of_le_of_lt ht0 hε
  have h1 : (ENNReal.ofReal (1 - t)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hμB : μ B = ENNReal.ofReal (1 - t) * ν B + ENNReal.ofReal t * κ B := by
    rw [hμ, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  have hle : μ B ≤ ν B + ENNReal.ofReal t := by
    rw [hμB]
    calc ENNReal.ofReal (1 - t) * ν B + ENNReal.ofReal t * κ B
        ≤ 1 * ν B + 1 * ENNReal.ofReal t := by
          apply add_le_add
          · exact mul_le_mul' h1 le_rfl
          · rw [one_mul]
            exact (mul_le_mul' le_rfl prob_le_one).trans_eq (mul_one _)
    _ = ν B + ENNReal.ofReal t := by simp
  have hmono : ν B ≤ ν (Metric.thickening ε B) :=
    measure_mono (Metric.self_subset_thickening hε0 B)
  have hte : ENNReal.ofReal t ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hε.le
  calc μ B ≤ ν B + ENNReal.ofReal t := hle
    _ ≤ ν (Metric.thickening ε B) + ENNReal.ofReal ε := add_le_add hmono hte

section Limits

variable (Φ : ∀ n, TriangulationCoding n) {φ : ℕ → ℕ}
  (c : ∀ k, DecoratedTree (φ k + 2) × Bool) {e z : C(I, ℝ)} {D : C(I × I, ℝ)}

/-- The space of the map, along codes that converge. -/
theorem tendsto_space (hφ : StrictMono φ)
    (hc : Tendsto (fun k => (Φ (φ k)).triple (c k)) atTop (𝓝 (e, z, D)))
    (hD : IsPseudometricCode D) :
    Tendsto (fun k => (Φ (φ k)).space (c k)) atTop (𝓝 (PseudometricCode.space ⟨D, hD⟩)) := by
  classical
  let cD : PseudometricCode := ⟨D, hD⟩
  have hcont : Tendsto (fun k => (((Φ (φ k)).triple (c k)).1)) atTop (𝓝 e) := by
    have h : Continuous fun p : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => p.1 := continuous_fst
    exact (h.continuousAt (x := (e, z, D))).tendsto.comp hc
  have hthird : Tendsto (fun k => (((Φ (φ k)).triple (c k)).2.2)) atTop (𝓝 D) := by
    have h : Continuous fun p : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => p.2.2 :=
      continuous_snd.comp continuous_snd
    exact (h.continuousAt (x := (e, z, D))).tendsto.comp hc
  let Δ : ℕ → ℝ := fun k => dist (((Φ (φ k)).triple (c k)).2.2) D
  have hΔ_tendsto : Tendsto Δ atTop (𝓝 0) := by
    simpa [Δ] using tendsto_iff_dist_tendsto_zero.mp hthird
  let δ : ℕ → ℝ := fun k => 2 / ((φ k + 2 : ℕ) : ℝ) +
      ‖(c k).1.tree.contourFunction‖ / (2 * ((φ k + 1 : ℕ) : ℝ))
  let ω : ℕ → ℝ := fun k => uModulus D (δ k)
  let ε : ℕ → ℝ := fun k => (Δ k + ω k + 1 / ((φ k + 1 : ℕ) : ℝ)) / 2
  let B : ℕ → ℝ := fun k => triangulationScale (φ k + 3) +
      1 / ((φ k + 3 : ℕ) : ℝ) + 2 * ε k
  have hδnn : ∀ k, 0 ≤ δ k := fun k => by positivity
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    tendsto_firstVisit_error hφ (by simpa [TriangulationCoding.triple] using hcont)
  have hω_tendsto : Tendsto ω atTop (𝓝 0) :=
    tendsto_uModulus hδ_tendsto hδnn
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    have h1 := hΔ_tendsto.add hω_tendsto
    have h2 := h1.add (tendsto_one_div_natCast_phi_add_zero hφ 1)
    have h3 : Tendsto (fun k => (1 / 2 : ℝ) *
        (Δ k + ω k + 1 / ((φ k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa using h2.const_mul (1 / 2 : ℝ)
    simpa [ε, div_eq_mul_inv, mul_comm] using h3
  have hεpos : ∀ k, 0 < ε k := by
    intro k
    have h1 : (0 : ℝ) < 1 / ((φ k + 1 : ℕ) : ℝ) := by positivity
    have hΔnn : 0 ≤ Δ k := dist_nonneg
    have hωnn : 0 ≤ ω k := uModulus_nonneg D (hδnn k)
    have hsum : 0 < Δ k + ω k + 1 / ((φ k + 1 : ℕ) : ℝ) := by linarith
    dsimp [ε]
    linarith
  have hbound : ∀ k, dist ((Φ (φ k)).space (c k)) cD.space ≤ B k := by
    intro k
    let n := φ k
    let N := n + 2
    let sk : ℝ := triangulationScale (n + 3)
    have hsk_pos : 0 < sk := triangulationScale_pos (by omega)
    let cks : Set.Ioi (0 : ℝ) := ⟨sk, hsk_pos⟩
    let ck := c k
    let T : DecoratedTree N := ck.1
    let R := (Φ n).map ck
    let X0 := PlanarVertex R.rotation
    let pointVertex : X0 := ⟨R.point⟩
    let Y0 := nonPointVertices (Φ n) ck
    let X := ScaledMetric cks X0
    let Y := ScaledMetric cks Y0
    let e : Fin N ≃ Y0 := nonPointEquiv (Φ n) ck
    let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    let _ : Nonempty Y0 := ⟨e ⟨0, by omega⟩⟩
    let _ : Finite X := Finite.of_equiv X0 (ScaledMetric.equiv cks X0)
    let _ : Finite Y := Finite.of_equiv Y0 (ScaledMetric.equiv cks Y0)
    let _ : Finite T.tree.Vertex := Finite.of_equiv (Fin N) (treeEquiv T)
    let _ : Nonempty T.tree.Vertex := ⟨treeEquiv T ⟨0, by omega⟩⟩
    let incl : Y → X := fun y =>
      ScaledMetric.toScaled cks (ScaledMetric.ofScaled cks y).1
    let p : I → Y := fun u => ScaledMetric.toScaled cks (e (idxFin N (by omega) u))
    have hincl_iso : Isometry incl := by
      refine Isometry.of_dist_eq fun y₁ y₂ => ?_
      rfl
    have hincl_meas : Measurable incl :=
      (ScaledMetric.measurable_toScaled cks).comp
        (measurable_subtype_coe.comp (ScaledMetric.measurable_ofScaled cks))
    have hcard_X0 : Nat.card X0 = n + 3 := by
      let eTree : T.tree.Vertex ≃ Fin N :=
        T.tree.dfsEquiv.symm.trans (finCongr T.size_eq)
      let eOpt : Option T.tree.Vertex ≃ Option (Fin N) := Equiv.optionCongr eTree
      let ePlanar : X0 ≃ Option T.tree.Vertex :=
        { toFun := fun v => ((Φ n).vertex ck).symm v.vertex
          invFun := fun o => ⟨(Φ n).vertex ck o⟩
          left_inv := by intro v; apply PlanarVertex.ext; simp
          right_inv := by intro o; simp }
      have hcard : Nat.card X0 = Nat.card (Option (Fin N)) :=
        Nat.card_congr (ePlanar.trans eOpt)
      rw [hcard, Finite.card_option, Nat.card_fin]
    have hcard_Y0 : Nat.card Y0 = n + 2 := by
      have h := (Nat.card_congr e).symm
      rw [Nat.card_fin] at h
      simpa [N] using h
    have hcardX : Nat.card X = n + 3 := by
      have h := (Nat.card_congr (ScaledMetric.equiv cks X0)).symm
      rw [hcard_X0] at h
      exact h
    have hcardY : Nat.card Y = n + 2 := by
      have h := (Nat.card_congr (ScaledMetric.equiv cks Y0)).symm
      rw [hcard_Y0] at h
      exact h
    have hincl_range : Set.range incl =
        {x : X | x ≠ ScaledMetric.toScaled cks pointVertex} := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        intro h
        have h1 : (ScaledMetric.ofScaled cks y).1 = pointVertex := by
          have := congrArg (ScaledMetric.ofScaled cks) h
          simpa [incl] using this
        exact (ScaledMetric.ofScaled cks y).2 h1
      · intro hx
        refine ⟨ScaledMetric.toScaled cks ⟨ScaledMetric.ofScaled cks x, ?_⟩, ?_⟩
        · intro hpoint
          apply hx
          have : ScaledMetric.toScaled cks (ScaledMetric.ofScaled cks x) =
              ScaledMetric.toScaled cks pointVertex := by rw [hpoint]
          simpa using this
        · change ScaledMetric.toScaled cks (ScaledMetric.ofScaled cks x) = x
          exact ScaledMetric.toScaled_ofScaled cks x
    have hconv := uniformLaw_eq_convex_combo (X := X) (V := Y) incl
      hincl_iso.injective hincl_meas (ScaledMetric.toScaled cks pointVertex) hincl_range
      (by omega : Nat.card Y + 1 = Nat.card X)
    obtain ⟨w, hw⟩ := Finite.exists_min (f := T.label)
    let vw : Y0 := ⟨⟨(Φ n).vertex ck (some w)⟩, by
      intro h
      have hv : (Φ n).vertex ck (some w) = ((Φ n).map ck).point :=
        congrArg PlanarVertex.vertex h
      have hv' : (Φ n).vertex ck (some w) = (Φ n).vertex ck none := by
        rw [hv, ← (Φ n).vertex_none ck]
      have hsome : some w = none := ((Φ n).vertex ck).injective hv'
      cases hsome⟩
    have hdist_w : dist pointVertex vw.1 = 1 := by
      have h0 : dist pointVertex vw.1 =
          ((planarGraph ((Φ n).map ck).rotation).dist ((Φ n).map ck).point
            ((Φ n).vertex ck (some w)) : ℝ) := rfl
      rw [h0]
      have h := (Φ n).dist_point ck w w hw
      have h1 : ((planarGraph ((Φ n).map ck).rotation).dist
          ((Φ n).vertex ck (some w)) ((Φ n).vertex ck none) : ℤ) = 1 := by
        simpa using h
      have h2 : (planarGraph ((Φ n).map ck).rotation).dist
          ((Φ n).vertex ck (some w)) ((Φ n).vertex ck none) = 1 := by
        exact_mod_cast h1
      have h3 : (planarGraph ((Φ n).map ck).rotation).dist ((Φ n).map ck).point
          ((Φ n).vertex ck (some w)) = 1 := by
        rw [← (Φ n).vertex_none ck, SimpleGraph.dist_comm]
        exact h2
      exact_mod_cast h3
    let x₀ : X := ScaledMetric.toScaled cks pointVertex
    have hx0_vw : dist x₀ (ScaledMetric.toScaled cks vw.1) = sk := by
      rw [ScaledMetric.dist_toScaled, hdist_w, mul_one]
    let f : X → Y := fun x =>
      if hpoint : ScaledMetric.ofScaled cks x = pointVertex
      then ScaledMetric.toScaled cks vw
      else ScaledMetric.toScaled cks ⟨ScaledMetric.ofScaled cks x, hpoint⟩
    have hf_meas : Measurable f := measurable_of_finite f
    have hf_incl : f ∘ incl = id := by
      funext y
      have hy : ScaledMetric.ofScaled cks (incl y) ≠ pointVertex := by
        intro hpt
        have hval : (ScaledMetric.ofScaled cks y).1 = pointVertex := by
          simpa [incl] using hpt
        exact (ScaledMetric.ofScaled cks y).2 hval
      change f (incl y) = y
      simp [f, hy]
      change ScaledMetric.toScaled cks (ScaledMetric.ofScaled cks y) = y
      exact ScaledMetric.toScaled_ofScaled cks y
    have hdist_both_nonpoint : ∀ a b : X,
        ScaledMetric.ofScaled cks a ≠ pointVertex →
        ScaledMetric.ofScaled cks b ≠ pointVertex →
        |dist a b - dist (f a) (f b)| ≤ sk := by
      intro a b ha hb
      have hfa : f a = ScaledMetric.toScaled cks ⟨ScaledMetric.ofScaled cks a, ha⟩ := by
        simp [f, ha]
      have hfb : f b = ScaledMetric.toScaled cks ⟨ScaledMetric.ofScaled cks b, hb⟩ := by
        simp [f, hb]
      have hinc_a : incl (ScaledMetric.toScaled cks
          ⟨ScaledMetric.ofScaled cks a, ha⟩) = a := by
        change ScaledMetric.toScaled cks (ScaledMetric.ofScaled cks a) = a
        exact ScaledMetric.toScaled_ofScaled cks a
      have hinc_b : incl (ScaledMetric.toScaled cks
          ⟨ScaledMetric.ofScaled cks b, hb⟩) = b := by
        change ScaledMetric.toScaled cks (ScaledMetric.ofScaled cks b) = b
        exact ScaledMetric.toScaled_ofScaled cks b
      have hdist : dist (f a) (f b) = dist a b := by
        rw [hfa, hfb, ← hincl_iso.dist_eq, hinc_a, hinc_b]
      rw [hdist, sub_self, abs_zero]
      exact hsk_pos.le
    have hdist_one_point : ∀ a b : X,
        ScaledMetric.ofScaled cks a = pointVertex →
        ScaledMetric.ofScaled cks b ≠ pointVertex →
        |dist a b - dist (f a) (f b)| ≤ sk := by
      intro a b ha hb
      have hfa : f a = ScaledMetric.toScaled cks vw := by simp [f, ha]
      have hfb : f b = ScaledMetric.toScaled cks
          ⟨ScaledMetric.ofScaled cks b, hb⟩ := by simp [f, hb]
      have hinc_b : incl (ScaledMetric.toScaled cks
          ⟨ScaledMetric.ofScaled cks b, hb⟩) = b := by
        change ScaledMetric.toScaled cks (ScaledMetric.ofScaled cks b) = b
        exact ScaledMetric.toScaled_ofScaled cks b
      have hinc_vw : incl (ScaledMetric.toScaled cks vw) =
          ScaledMetric.toScaled cks vw.1 := by
        change ScaledMetric.toScaled cks
          (ScaledMetric.ofScaled cks (ScaledMetric.toScaled cks vw)).1 = _
        rw [ScaledMetric.ofScaled_toScaled]
      have hdist_f : dist (f a) (f b) = dist (ScaledMetric.toScaled cks vw.1) b := by
        rw [hfa, hfb, ← hincl_iso.dist_eq, hinc_vw, hinc_b]
      have ha_eq : a = x₀ := by
        rw [← ScaledMetric.toScaled_ofScaled cks a, ha]
      have h1 : dist a b ≤ dist a (ScaledMetric.toScaled cks vw.1) +
          dist (ScaledMetric.toScaled cks vw.1) b := dist_triangle _ _ _
      have h2 : dist (ScaledMetric.toScaled cks vw.1) b ≤
          dist (ScaledMetric.toScaled cks vw.1) a + dist a b := dist_triangle _ _ _
      have h3 : dist (ScaledMetric.toScaled cks vw.1) a =
          dist a (ScaledMetric.toScaled cks vw.1) := dist_comm _ _
      have h4 : dist a (ScaledMetric.toScaled cks vw.1) = sk := by
        rw [ha_eq]
        exact hx0_vw
      rw [hdist_f, abs_le]
      constructor <;> linarith
    have hf_dis : ∀ x x' : X, |dist x x' - dist (f x) (f x')| ≤ sk := by
      intro x x'
      by_cases hx : ScaledMetric.ofScaled cks x = pointVertex
      · by_cases hx' : ScaledMetric.ofScaled cks x' = pointVertex
        · have hxx' : x = x' := by
            rw [← ScaledMetric.toScaled_ofScaled cks x,
              ← ScaledMetric.toScaled_ofScaled cks x', hx, hx']
          subst hxx'
          rw [dist_self, dist_self, sub_self, abs_zero]
          exact hsk_pos.le
        · exact hdist_one_point x x' hx hx'
      · by_cases hx' : ScaledMetric.ofScaled cks x' = pointVertex
        · have h := hdist_one_point x' x hx' hx
          rw [dist_comm x x', dist_comm (f x) (f x')]
          exact h
        · exact hdist_both_nonpoint x x' hx hx'
    have hf_dense : ∀ y : Y, ∃ x : X, dist y (f x) ≤ 0 := by
      intro y
      refine ⟨incl y, ?_⟩
      have : f (incl y) = y := congrFun hf_incl y
      rw [this, dist_self]
    have hf_prob : levyProkhorovDist ((uniformLaw X : Measure X).map f)
        (uniformLaw Y : Measure Y) ≤ 1 / ((n + 3 : ℕ) : ℝ) := by
      have hnonneg : (0 : ℝ) ≤ 1 / ((n + 3 : ℕ) : ℝ) := by positivity
      have hconv' : (uniformLaw X : Measure X) =
          ENNReal.ofReal (1 - 1 / ((n + 3 : ℕ) : ℝ)) •
            ((uniformLaw Y : Measure Y).map incl) +
          ENNReal.ofReal (1 / ((n + 3 : ℕ) : ℝ)) • Measure.dirac x₀ := by
        simpa [hcardX, x₀] using hconv
      have hf_x0 : f x₀ = ScaledMetric.toScaled cks vw := by
        simp [f, x₀]
      have hmap_incl : ((uniformLaw Y : Measure Y).map incl).map f =
          (uniformLaw Y : Measure Y) := by
        rw [Measure.map_map hf_meas hincl_meas, hf_incl, Measure.map_id]
      have hmap_conv : (uniformLaw X : Measure X).map f =
          ENNReal.ofReal (1 - 1 / ((n + 3 : ℕ) : ℝ)) • (uniformLaw Y : Measure Y) +
          ENNReal.ofReal (1 / ((n + 3 : ℕ) : ℝ)) •
            Measure.dirac (ScaledMetric.toScaled cks vw) := by
        rw [hconv']
        rw [Measure.map_add _ _ hf_meas, Measure.map_smul _ hf_meas.aemeasurable,
          Measure.map_smul _ hf_meas.aemeasurable, hmap_incl]
        rw [Measure.map_dirac (f := f) x₀, hf_x0]
      exact levyProkhorovDist_le_of_convex_comb
        ((uniformLaw X : Measure X).map f) (uniformLaw Y : Measure Y)
        (Measure.dirac (ScaledMetric.toScaled cks vw)) hnonneg hmap_conv
    have hghp_sub : ghpDistance (uniformLaw X : Measure X) (uniformLaw Y : Measure Y) ≤
        sk + 1 / ((n + 3 : ℕ) : ℝ) := by
      have hδ : (0 : ℝ) < sk / 2 := by positivity
      have hdis' : ∀ x x' : X, |dist x x' - dist (f x) (f x')| ≤ 2 * (sk / 2) := by
        intro x x'
        have h := hf_dis x x'
        linarith
      have h := ghpDistance_le_of_approx (uniformLaw X : Measure X)
        (uniformLaw Y : Measure Y) f hf_meas hδ hdis' hf_dense hf_prob
      calc ghpDistance (uniformLaw X : Measure X) (uniformLaw Y : Measure Y)
          ≤ 2 * (sk / 2) + 0 + 1 / ((n + 3 : ℕ) : ℝ) := h
        _ = sk + 1 / ((n + 3 : ℕ) : ℝ) := by ring
    have hμX : ((uniformLaw X0 : ProbabilityMeasure X0).map
        (ScaledMetric.toScaled cks) : Measure X) = (uniformLaw X : Measure X) :=
      congrArg (fun μ : ProbabilityMeasure X => (μ : Measure X))
        (uniformLaw_map_equiv (ScaledMetric.equiv cks X0)
          (ScaledMetric.measurable_toScaled cks))
    have hμY : ((uniformLaw Y0 : ProbabilityMeasure Y0).map
        (ScaledMetric.toScaled cks) : Measure Y) = (uniformLaw Y : Measure Y) :=
      congrArg (fun μ : ProbabilityMeasure Y => (μ : Measure Y))
        (uniformLaw_map_equiv (ScaledMetric.equiv cks Y0)
          (ScaledMetric.measurable_toScaled cks))
    have hfull : (Φ n).space ck =
        toMeasuredGHSpace (CompactMeasuredSpace.of X
          ((uniformLaw X0 : ProbabilityMeasure X0).map
            (ScaledMetric.toScaled cks))) := by
      change MeasuredGHSpace.scale sk hsk_pos
          (toMeasuredGHSpace (CompactMeasuredSpace.of X0 (uniformLaw X0))) = _
      rw [MeasuredGHSpace.scale_toMeasuredGHSpace]
      rfl
    let subSpace : MeasuredGHSpace.{0} :=
      MeasuredGHSpace.scale sk hsk_pos
        (toMeasuredGHSpace (CompactMeasuredSpace.of Y0 (uniformLaw Y0)))
    have hsub : subSpace =
        toMeasuredGHSpace (CompactMeasuredSpace.of Y
          ((uniformLaw Y0 : ProbabilityMeasure Y0).map
            (ScaledMetric.toScaled cks))) := by
      change MeasuredGHSpace.scale sk hsk_pos
          (toMeasuredGHSpace (CompactMeasuredSpace.of Y0 (uniformLaw Y0))) = _
      rw [MeasuredGHSpace.scale_toMeasuredGHSpace]
      rfl
    have hdist_full_sub : dist ((Φ n).space ck) subSpace ≤
        sk + 1 / ((n + 3 : ℕ) : ℝ) := by
      have hdist_eq : dist ((Φ n).space ck) subSpace =
          ghpDistance (uniformLaw X : Measure X) (uniformLaw Y : Measure Y) := by
        rw [hfull, hsub, MeasuredGHSpace.dist_toMeasuredGHSpace]
        change ghpDistance (((uniformLaw X0 : ProbabilityMeasure X0).map
            (ScaledMetric.toScaled cks) : Measure X))
          (((uniformLaw Y0 : ProbabilityMeasure Y0).map
            (ScaledMetric.toScaled cks) : Measure Y)) = _
        rw [hμX, hμY]
      rw [hdist_eq]
      exact hghp_sub
    have hp_meas : Measurable p :=
      (ScaledMetric.measurable_toScaled cks).comp
        ((measurable_of_finite e).comp (measurable_idxFin N (by omega)))
    have hp_surj : Function.Surjective p := by
      intro y
      let j : Fin N := e.symm (ScaledMetric.ofScaled cks y)
      let u : I := uniformGridPoint N (by omega) j.val (by omega)
      refine ⟨u, ?_⟩
      show ScaledMetric.toScaled cks (e (idxFin N (by omega) u)) = y
      have hidx : idxFin N (by omega) u = j := by
        apply Fin.ext
        change min ⌊((N : ℝ) * (u : ℝ))⌋₊ (N - 1) = j.val
        rw [coe_uniformGridPoint, mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0),
          Nat.floor_natCast]
        exact min_eq_left (by omega : j.val ≤ N - 1)
      rw [hidx]
      dsimp [j]
      rw [Equiv.apply_symm_apply]
      exact ScaledMetric.toScaled_ofScaled cks y
    have hp_push : (volume : Measure I).map p = (uniformLaw Y : Measure Y) := by
      calc
        (volume : Measure I).map p =
            ((volume : Measure I).map (idxFin N (by omega))).map
              (ScaledMetric.toScaled cks ∘ e) := by
          rw [Measure.map_map]
          · rfl
          · exact (ScaledMetric.measurable_toScaled cks).comp (measurable_of_finite e)
          · exact measurable_idxFin N (by omega)
        _ = (uniformLaw (Fin N) : Measure (Fin N)).map
              (ScaledMetric.toScaled cks ∘ e) := by
          rw [map_idxFin_eq_uniformLaw N (by omega)]
        _ = ((uniformLaw (Fin N) : Measure (Fin N)).map e).map
              (ScaledMetric.toScaled cks) := by
          rw [Measure.map_map (ScaledMetric.measurable_toScaled cks) (measurable_of_finite e)]
        _ = (uniformLaw Y0 : Measure Y0).map (ScaledMetric.toScaled cks) := by
          have heq := uniformLaw_map_equiv e (measurable_of_finite e)
          exact congrArg (fun μ : ProbabilityMeasure Y0 =>
            (μ : Measure Y0).map (ScaledMetric.toScaled cks)) heq
        _ = (uniformLaw Y : Measure Y) := by
          have heq := uniformLaw_map_equiv (ScaledMetric.equiv cks Y0)
            (ScaledMetric.measurable_toScaled cks)
          have hcoe := congrArg (fun μ : ProbabilityMeasure Y => (μ : Measure Y)) heq
          simpa [ScaledMetric.equiv] using hcoe
    have hdis : ∀ u v : I,
        |dist (p u) (p v) - dist (cD.proj u) (cD.proj v)| ≤ 2 * ε k := by
      intro u v
      let iu : Fin N := idxFin N (by omega) u
      let iv : Fin N := idxFin N (by omega) v
      let fvu := firstVisit T.tree iu.val
      let fvv := firstVisit T.tree iv.val
      have hN2 : 2 ≤ n + 2 := by omega
      have hAu_le : fvu ≤ 2 * (n + 1) := firstVisit_le_of_size T.size_eq hN2 _
      have hAv_le : fvv ≤ 2 * (n + 1) := firstVisit_le_of_size T.size_eq hN2 _
      let Au : I := firstVisitTime T.tree (n + 2) T.size_eq hN2 (cellIndex (n + 2) u)
      let Av : I := firstVisitTime T.tree (n + 2) T.size_eq hN2 (cellIndex (n + 2) v)
      have hAu_mul : ((2 * (n + 1) : ℕ) : ℝ) * (Au : ℝ) = (fvu : ℝ) :=
        mul_firstVisitTime T.tree (n + 2) T.size_eq hN2 _
      have hAv_mul : ((2 * (n + 1) : ℕ) : ℝ) * (Av : ℝ) = (fvv : ℝ) :=
        mul_firstVisitTime T.tree (n + 2) T.size_eq hN2 _
      have htree_iu : treeEquiv T iu = T.corner fvu := by
        rw [treeEquiv_eq_corner T iu]
      have htree_iv : treeEquiv T iv = T.corner fvv := by
        rw [treeEquiv_eq_corner T iv]
      have hdist_e : dist (e iu) (e iv) = ((Φ n).cornerDist ck fvu fvv : ℝ) := by
        rw [Subtype.dist_eq]
        have he_iu : (e iu).1 = ⟨(Φ n).vertex ck (some (treeEquiv T iu))⟩ :=
          nonPointEquiv_apply_val (Φ n) ck iu
        have he_iv : (e iv).1 = ⟨(Φ n).vertex ck (some (treeEquiv T iv))⟩ :=
          nonPointEquiv_apply_val (Φ n) ck iv
        change dist (e iu).1 (e iv).1 = _
        rw [dist_planarVertex_eq, he_iu, he_iv, htree_iu, htree_iv]
        rfl
      have hdist_p : dist (p u) (p v) =
          sk * ((Φ n).cornerDist ck fvu fvv : ℝ) := by
        change dist (ScaledMetric.toScaled cks (e iu))
          (ScaledMetric.toScaled cks (e iv)) = _
        rw [ScaledMetric.dist_toScaled, hdist_e]
      let Dk : C(I × I, ℝ) := ((Φ n).triple ck).2.2
      have hDk_apply : Dk (Au, Av) = sk * ((Φ n).cornerDist ck fvu fvv : ℝ) := by
        change sk * (interpolate₂ (2 * (n + 1))
          (fun i j => ((Φ n).cornerDist ck i j : ℝ))) (Au, Av) = _
        rw [interpolate₂_apply_of_eq (fun i j => ((Φ n).cornerDist ck i j : ℝ))
          hAu_le hAv_le hAu_mul hAv_mul]
      have hEq : dist (p u) (p v) = Dk (Au, Av) := by
        rw [hdist_p, hDk_apply]
      have hDk_close : |Dk (Au, Av) - D (Au, Av)| ≤ Δ k := by
        have h := ContinuousMap.dist_apply_le_dist (f := Dk) (g := D) (Au, Av)
        rwa [Real.dist_eq] at h
      have htime (w : I) : dist (firstVisitTime T.tree (n + 2) T.size_eq hN2
          (cellIndex (n + 2) w)) w ≤ δ k := by
        rw [Subtype.dist_eq, Real.dist_eq]
        simpa [δ, n, N, T, ck, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
          abs_firstVisitTime_cellIndex_sub_le T.size_eq hN2 w
      have htime_u : dist Au u ≤ δ k := htime u
      have htime_v : dist Av v ≤ δ k := htime v
      have hprod : dist (Au, Av) (u, v) ≤ δ k := by
        rw [Prod.dist_eq]
        exact max_le htime_u htime_v
      have hDmod : |D (Au, Av) - D (u, v)| ≤ ω k := le_uModulus D hprod
      have hq_dist : dist (cD.proj u) (cD.proj v) = D (u, v) := by
        rw [PseudometricCode.dist_proj]
      rw [hq_dist]
      have hmain : |dist (p u) (p v) - D (u, v)| ≤ Δ k + ω k := by
        calc |dist (p u) (p v) - D (u, v)|
            = |Dk (Au, Av) - D (u, v)| := by rw [hEq]
          _ ≤ |Dk (Au, Av) - D (Au, Av)| + |D (Au, Av) - D (u, v)| := abs_sub_le _ _ _
          _ ≤ Δ k + ω k := add_le_add hDk_close hDmod
      have hεk : Δ k + ω k ≤ 2 * ε k := by
        have hone : (0 : ℝ) ≤ 1 / ((φ k + 1 : ℕ) : ℝ) := by positivity
        have hΔnn : 0 ≤ Δ k := dist_nonneg
        have hωnn : 0 ≤ ω k := uModulus_nonneg D (hδnn k)
        dsimp [ε]
        linarith
      exact hmain.trans hεk
    have hsub_cD : dist subSpace cD.space ≤ 2 * ε k := by
      have hghp := ghpDistance_map_le_of_distortion
        (S := I) (X := Y) (Y := cD.Quotient)
        (volume : Measure I) p cD.proj
        hp_meas cD.continuous_proj.measurable hp_surj cD.proj_surjective
        (hεpos k) hdis
      rw [hp_push] at hghp
      change ghpDistance (uniformLaw Y : Measure Y) (cD.mass : Measure cD.Quotient) ≤
        2 * ε k at hghp
      have hsub_dist_eq : dist subSpace cD.space =
          ghpDistance (uniformLaw Y : Measure Y) (cD.mass : Measure cD.Quotient) := by
        rw [hsub]
        change dist (toMeasuredGHSpace (CompactMeasuredSpace.of Y
            ((uniformLaw Y0 : ProbabilityMeasure Y0).map
              (ScaledMetric.toScaled cks)))) (toMeasuredGHSpace cD.compactMeasuredSpace) = _
        rw [MeasuredGHSpace.dist_toMeasuredGHSpace]
        change ghpDistance (((uniformLaw Y0 : ProbabilityMeasure Y0).map
            (ScaledMetric.toScaled cks) : Measure Y)) (cD.mass : Measure cD.Quotient) = _
        rw [hμY]
      rw [hsub_dist_eq]
      exact hghp
    have hdist_full_cD : dist ((Φ n).space ck) cD.space ≤
        sk + 1 / ((n + 3 : ℕ) : ℝ) + 2 * ε k := by
      have htri := dist_triangle ((Φ n).space ck) subSpace cD.space
      have h1 := htri.trans (add_le_add hdist_full_sub hsub_cD)
      exact h1
    simpa [B, n, sk, ck] using hdist_full_cD
  have hB_tendsto : Tendsto B atTop (𝓝 0) := by
    have h1 := (tendsto_triangulationScale_zero.comp hφ.tendsto_atTop).add
      (tendsto_one_div_natCast_phi_add_zero hφ 3)
    have h2 := h1.add (hε_tendsto.const_mul 2)
    simpa [B, mul_comm] using h2
  have hzero : Tendsto (fun k => dist ((Φ (φ k)).space (c k)) cD.space) atTop (𝓝 0) :=
    squeeze_zero (fun k => dist_nonneg) hbound hB_tendsto
  exact tendsto_iff_dist_tendsto_zero.mpr hzero

end Limits

end BrownianMap

/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.DecorationLaw
public import BrownianMap.Triangulations.OffspringLaw
import BrownianMap.Triangulations.UniformFacts
import BrownianMap.Triangulations.CycleLemma

import all BGW.RandomMaps.LabelledMobileAuxBase

/-!
# The plane tree and the decorations of a uniform decorated tree

The plane tree of a uniform decorated tree with `m` edges is a `triangulationOffspring`
Galton-Watson tree conditioned to have `m + 1` vertices, and given the tree the decorations of
the vertices are independent and uniform.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-! ### Outdegrees of the vertices -/

/-- The DFS order lists the outdegrees of the vertices. -/
theorem ofFn_outdegree (t : PlaneTree) :
    List.ofFn (fun i : Fin t.size => outdegree (t.dfsEquiv i)) = t.degrees := by
  let g : List ℕ → ℕ := fun u => ((t.fringe? u).map rootDegree).getD 0
  have hmap : t.vertices.map g = t.degrees := by
    have h := congrArg (fun l : List (Option ℕ) => l.map (fun o => o.getD 0))
      (map_fringe?_vertices_rootDegree t)
    simpa [g, List.map_map, Function.comp_def] using h
  rw [← hmap]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    let j : Fin t.size := ⟨i, by simpa using hi⟩
    have hit : i < t.vertices.length := by simpa using hi'
    simp only [List.getElem_ofFn, List.getElem_map]
    change outdegree (t.dfsEquiv j) = g (t.vertices[i]'hit)
    rw [← show (t.dfsEquiv j).1 = t.vertices[i]'hit from dfsEquiv_apply_val t j]
    simp only [g, fringe_subtree, Option.map_some, Option.getD_some]
    rfl

/-! ### Private helpers -/

/-- The product of a function of the outdegrees over all vertices is the tree weight. -/
private theorem weight_eq_prod_outdegree (t : PlaneTree) (w : ℕ → ℝ≥0∞) :
    t.weight w = ∏ u : t.Vertex, w (outdegree u) := by
  rw [PlaneTree.weight, ← ofFn_outdegree t, List.map_ofFn, List.prod_ofFn]
  exact Equiv.prod_comp t.dfsEquiv (fun u => w (outdegree u))

/-- The sum of the outdegrees over all vertices is the sum of the degree list. -/
theorem sum_outdegree (t : PlaneTree) :
    ∑ u : t.Vertex, outdegree u = t.degrees.sum := by
  rw [← ofFn_outdegree t, List.sum_ofFn]
  exact (Equiv.sum_comp t.dfsEquiv (fun u => outdegree u)).symm

/-- The offspring atom of `triangulationOffspring`, in terms of the decoration count. -/
private lemma triangulationOffspring_toMeasure_singleton (k : ℕ) :
    triangulationOffspring.toMeasure {k} =
      (Nat.card (Decoration k) : ℝ≥0∞) * (12 : ℝ≥0∞)⁻¹ ^ k *
        (ENNReal.ofReal (Real.sqrt 3))⁻¹ := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
  rw [triangulationOffspring_apply, card_decoration]
  have h12 : (12 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((1 : ℝ) / 12) := by
    rw [show (1 : ℝ) / 12 = (12 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hsqrt : (ENNReal.ofReal (Real.sqrt 3))⁻¹ =
      ENNReal.ofReal ((1 : ℝ) / Real.sqrt 3) := by
    rw [show (1 : ℝ) / Real.sqrt 3 = (Real.sqrt 3)⁻¹ by rw [one_div],
      ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.mpr (by norm_num))]
  rw [h12, hsqrt]
  rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 12) k,
    ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  have hpow : ((1 : ℝ) / 6) ^ k = (2 : ℝ) ^ k * ((1 : ℝ) / 12) ^ k := by
    rw [← mul_pow]; norm_num
  field_simp
  rw [hpow]
  push_cast
  ring

/-- The product over the vertices is the decoration count times a fixed constant. -/
private theorem weight_eq_const_mul_fibre {m : ℕ} (t : PlaneTree) (ht : t.size = m + 1) :
    PlaneTree.weight (fun d => triangulationOffspring.toMeasure {d}) t =
      ((12 : ℝ≥0∞)⁻¹ ^ m * (ENNReal.ofReal (Real.sqrt 3))⁻¹ ^ (m + 1)) *
        (Nat.card (∀ u : t.Vertex, Decoration (outdegree u)) : ℝ≥0∞) := by
  have hweight : PlaneTree.weight (fun d => triangulationOffspring.toMeasure {d}) t =
      ∏ u : t.Vertex, triangulationOffspring.toMeasure {outdegree u} :=
    weight_eq_prod_outdegree t _
  rw [hweight, Finset.prod_congr rfl
    (fun u _ => triangulationOffspring_toMeasure_singleton (outdegree u))]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hA : (∏ u : t.Vertex, (Nat.card (Decoration (outdegree u)) : ℝ≥0∞)) =
      (Nat.card (∀ u : t.Vertex, Decoration (outdegree u)) : ℝ≥0∞) := by
    rw [Nat.card_pi, Nat.cast_prod]
  have hB : (∏ u : t.Vertex, (12 : ℝ≥0∞)⁻¹ ^ outdegree u) =
      (12 : ℝ≥0∞)⁻¹ ^ m := by
    calc (∏ u : t.Vertex, (12 : ℝ≥0∞)⁻¹ ^ outdegree u)
        = (12 : ℝ≥0∞)⁻¹ ^ (∑ u : t.Vertex, outdegree u) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ = (12 : ℝ≥0∞)⁻¹ ^ t.degrees.sum := by rw [sum_outdegree]
      _ = (12 : ℝ≥0∞)⁻¹ ^ m := by
          have hsum : t.degrees.sum = m := by
            have h := sum_degrees_add_one t
            omega
          rw [hsum]
  have hC : (∏ u : t.Vertex, (ENNReal.ofReal (Real.sqrt 3))⁻¹) =
      ((ENNReal.ofReal (Real.sqrt 3))⁻¹) ^ (m + 1) := by
    rw [Finset.prod_const, Finset.card_univ, BGW.ContinuumTrees.FiniteTree.card_vertex, ht]
  rw [hA, hB, hC]
  ac_rfl

/-- The bijection between decorated trees and pairs (plane tree, decorations). -/
private noncomputable def decoratedTreeSigmaEquiv (m : ℕ) :
    (Sigma fun t : PlaneTreeWithEdges m =>
        ∀ u : t.1.Vertex, Decoration (outdegree u)) ≃ DecoratedTree (m + 1) where
  toFun p := decoratedTreeOf p.1 p.2
  invFun T := ⟨T.plane, T.decoration⟩
  left_inv p := by
    obtain ⟨⟨t, ht⟩, δ⟩ := p
    rfl
  right_inv T := decoratedTreeOf_plane T

/-- The fibre of decorated trees over a fixed tree. -/
private noncomputable def fibreEquiv {m : ℕ} (t : PlaneTree) (ht : t.size = m + 1) :
    {T : DecoratedTree (m + 1) // T.tree = t} ≃
      (∀ u : t.Vertex, Decoration (outdegree u)) where
  toFun T := T.2 ▸ T.1.decoration
  invFun δ := ⟨decoratedTreeOf ⟨t, ht⟩ δ, rfl⟩
  left_inv T := by
    obtain ⟨T, hT⟩ := T
    apply Subtype.ext
    dsimp only
    cases hT
    exact decoratedTreeOf_plane T
  right_inv δ := rfl

/-- The fibre of decorated trees over a fixed tree with a fixed size witness. -/
private noncomputable def fibrePlaneEquiv {m : ℕ} (t : PlaneTreeWithEdges m) :
    {T : DecoratedTree (m + 1) // T.plane = t} ≃
      (∀ u : t.1.Vertex, Decoration (outdegree u)) where
  toFun T := T.2 ▸ T.1.decoration
  invFun δ := ⟨decoratedTreeOf t δ, rfl⟩
  left_inv T := by
    obtain ⟨T, hT⟩ := T
    apply Subtype.ext
    dsimp only
    cases hT
    exact decoratedTreeOf_plane T
  right_inv δ := rfl

/-- The number of decorated trees is the total number of decorations. -/
private theorem card_decoratedTree_eq_tsum (m : ℕ) :
    (Nat.card (DecoratedTree (m + 1)) : ℝ≥0∞) =
      ∑' t : PlaneTreeWithEdges m,
        (Nat.card (∀ u : t.1.Vertex, Decoration (outdegree u)) : ℝ≥0∞) := by
  have hF : Fintype (PlaneTreeWithEdges m) := Fintype.ofFinite _
  have h1 : Nat.card (DecoratedTree (m + 1)) =
      Nat.card (Sigma fun t : PlaneTreeWithEdges m =>
        ∀ u : t.1.Vertex, Decoration (outdegree u)) :=
    Nat.card_congr (decoratedTreeSigmaEquiv m).symm
  rw [h1, Nat.card_sigma, Nat.cast_sum, tsum_fintype]

/-- The atom of the plane-tree law in terms of the number of decorations. -/
private lemma planeTreeLaw_apply_singleton_eq_card (m : ℕ) (t : PlaneTreeWithEdges m) :
    (planeTreeLaw m : Measure (PlaneTreeWithEdges m)) {t} =
      (Nat.card (DecoratedTree (m + 1)) : ℝ≥0∞)⁻¹ *
        (Nat.card (∀ u : t.1.Vertex, Decoration (outdegree u)) : ℝ≥0∞) := by
  have h1 : (planeTreeLaw m : Measure (PlaneTreeWithEdges m)) {t} =
      (uniformLaw (DecoratedTree (m + 1)) : Measure (DecoratedTree (m + 1)))
        {T : DecoratedTree (m + 1) | T.plane = t} := by
    rw [planeTreeLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (Measurable.of_discrete) MeasurableSpace.measurableSet_top]
    rfl
  rw [h1, uniformLaw_set_eq_card_div]
  have hcard : Nat.card {T : DecoratedTree (m + 1) | T.plane = t} =
      Nat.card (∀ u : t.1.Vertex, Decoration (outdegree u)) :=
    Nat.card_congr (fibrePlaneEquiv t)
  rw [hcard, ENNReal.div_eq_inv_mul]

/-- The atom of the independent decoration law at a point. -/
private lemma decorationLaw_apply_singleton (t : PlaneTree)
    (δ : ∀ u : t.Vertex, Decoration (outdegree u)) :
    (decorationLaw t : Measure (∀ u : t.Vertex, Decoration (outdegree u))) {δ} =
      (Nat.card (∀ u : t.Vertex, Decoration (outdegree u)) : ℝ≥0∞)⁻¹ := by
  have hSigma : ∀ u : t.Vertex,
      SigmaFinite (uniformLaw (Decoration (outdegree u)) : Measure (Decoration (outdegree u))) :=
    fun _ => inferInstance
  change Measure.pi (fun u : t.Vertex =>
    (uniformLaw (Decoration (outdegree u)) : Measure (Decoration (outdegree u)))) {δ} = _
  rw [Measure.pi_singleton]
  simp_rw [uniformLaw_atom_eq_inv_card]
  rw [← ENNReal.prod_inv_distrib (by
    intro i _ j _ _
    left
    have hpos : 0 < Nat.card (Decoration (outdegree i)) := Nat.card_pos
    exact Nat.cast_ne_zero.2 hpos.ne')]
  rw [← Nat.cast_prod, Nat.card_pi]

/-- The mass of the size event in terms of the number of decorated trees. -/
private theorem bienaymeLaw_sizeEvent_eq_const_mul_card (m : ℕ) :
    LocallyFinite.bienaymeLaw triangulationOffspring.toMeasure
      (LocallyFinite.sizeEvent (m + 1)) =
      ((12 : ℝ≥0∞)⁻¹ ^ m * (ENNReal.ofReal (Real.sqrt 3))⁻¹ ^ (m + 1)) *
        (Nat.card (DecoratedTree (m + 1)) : ℝ≥0∞) := by
  let Z := LocallyFinite.bienaymeLaw triangulationOffspring.toMeasure
    (LocallyFinite.sizeEvent (m + 1))
  change Z = _
  have hN : Admissible triangulationOffspring (m + 1) :=
    isRegularOffspring_triangulationOffspring.admissible (by omega)
  have hZ0 : Z ≠ 0 := hN
  have hZtop : Z ≠ ⊤ := measure_ne_top _ _
  have hF : Fintype (PlaneTreeWithEdges m) := Fintype.ofFinite _
  have htotal : (1 : ℝ≥0∞) = ∑ t : PlaneTreeWithEdges m,
      ProbabilityTheory.cond (LocallyFinite.bienaymeLaw triangulationOffspring.toMeasure)
        (LocallyFinite.sizeEvent (m + 1)) {t.1.toLocallyFinite} := by
    have h := LocallyFinite.cond_sizeEvent_image_eq_tsum triangulationOffspring.toMeasure
      (n := m + 1) (A := {t : PlaneTree | t.size = m + 1})
    rw [← LocallyFinite.sizeEvent_eq_image] at h
    rw [LocallyFinite.cond_sizeEvent_self triangulationOffspring.toMeasure hN] at h
    have hind : ∀ t : {t : PlaneTree // t.size = m + 1},
        Set.indicator {t : PlaneTree | t.size = m + 1} (1 : PlaneTree → ℝ≥0∞) t.1 = 1 :=
      fun t => by simp
    simp_rw [hind, mul_one] at h
    rw [tsum_fintype (L := SummationFilter.unconditional _)] at h
    exact h
  have hW : (1 : ℝ≥0∞) = ∑ t : PlaneTreeWithEdges m,
      PlaneTree.weight (fun d => triangulationOffspring.toMeasure {d}) t.1 / Z := by
    rw [htotal]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [LocallyFinite.cond_sizeEvent_singleton triangulationOffspring.toMeasure (m + 1) t.1,
      ite_eq_left t.2]
  have hstep : (1 : ℝ≥0∞) =
      ((12 : ℝ≥0∞)⁻¹ ^ m * (ENNReal.ofReal (Real.sqrt 3))⁻¹ ^ (m + 1)) *
        ((∑ t : PlaneTreeWithEdges m,
          (Nat.card (∀ u : t.1.Vertex, Decoration (outdegree u)) : ℝ≥0∞)) / Z) := by
    rw [hW]
    have hterm : ∀ t : PlaneTreeWithEdges m,
        PlaneTree.weight (fun d => triangulationOffspring.toMeasure {d}) t.1 / Z =
          ((12 : ℝ≥0∞)⁻¹ ^ m * (ENNReal.ofReal (Real.sqrt 3))⁻¹ ^ (m + 1)) *
            ((Nat.card (∀ u : t.1.Vertex, Decoration (outdegree u)) : ℝ≥0∞) / Z) := by
      intro t
      rw [weight_eq_const_mul_fibre t.1 t.2, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    rw [Finset.sum_congr rfl (fun t _ => hterm t), ← Finset.mul_sum, ENNReal.sum_div]
  have hcardD : (∑ t : PlaneTreeWithEdges m,
      (Nat.card (∀ u : t.1.Vertex, Decoration (outdegree u)) : ℝ≥0∞)) =
      (Nat.card (DecoratedTree (m + 1)) : ℝ≥0∞) := by
    rw [← tsum_fintype (L := SummationFilter.unconditional _)]
    exact (card_decoratedTree_eq_tsum m).symm
  rw [hcardD] at hstep
  have hdiv : ((12 : ℝ≥0∞)⁻¹ ^ m * (ENNReal.ofReal (Real.sqrt 3))⁻¹ ^ (m + 1)) *
      (Nat.card (DecoratedTree (m + 1)) : ℝ≥0∞) / Z = 1 := by
    have h1 : ((12 : ℝ≥0∞)⁻¹ ^ m * (ENNReal.ofReal (Real.sqrt 3))⁻¹ ^ (m + 1)) *
        (Nat.card (DecoratedTree (m + 1)) : ℝ≥0∞) / Z =
        ((12 : ℝ≥0∞)⁻¹ ^ m * (ENNReal.ofReal (Real.sqrt 3))⁻¹ ^ (m + 1)) *
          ((Nat.card (DecoratedTree (m + 1)) : ℝ≥0∞) / Z) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    rw [h1, ← hstep]
  exact ((ENNReal.div_eq_one_iff hZ0 hZtop).mp hdiv).symm

/-- **The plane tree is a conditioned Bienaymé tree.** -/
theorem planeTreeLaw_map_val (m : ℕ) :
    (planeTreeLaw m).map Subtype.val = exactPlaneTreeLaw triangulationOffspring (m + 1) := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_singleton
  intro t
  have hN : Admissible triangulationOffspring (m + 1) :=
    isRegularOffspring_triangulationOffspring.admissible (by omega)
  have hmap : (((planeTreeLaw m).map Subtype.val : ProbabilityMeasure PlaneTree) :
      Measure PlaneTree) =
      (uniformLaw (DecoratedTree (m + 1)) : Measure (DecoratedTree (m + 1))).map
        (fun T => T.tree) := by
    rw [ProbabilityMeasure.toMeasure_map, planeTreeLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (Measurable.of_discrete) (Measurable.of_discrete)]
    rfl
  rw [hmap, Measure.map_apply (Measurable.of_discrete) MeasurableSpace.measurableSet_top]
  change (uniformLaw (DecoratedTree (m + 1)) : Measure (DecoratedTree (m + 1)))
    {T : DecoratedTree (m + 1) | T.tree = t} = _
  rw [uniformLaw_set_eq_card_div, ENNReal.div_eq_inv_mul,
    exactPlaneTreeLaw_apply_singleton hN t]
  by_cases ht : t.size = m + 1
  · rw [ite_eq_left ht]
    have hfib : Nat.card {T : DecoratedTree (m + 1) | T.tree = t} =
        Nat.card (∀ u : t.Vertex, Decoration (outdegree u)) :=
      Nat.card_congr (fibreEquiv t ht)
    rw [hfib, weight_eq_const_mul_fibre t ht, bienaymeLaw_sizeEvent_eq_const_mul_card m]
    have hC0 : (12 : ℝ≥0∞)⁻¹ ^ m * (ENNReal.ofReal (Real.sqrt 3))⁻¹ ^ (m + 1) ≠ 0 := by
      apply mul_ne_zero
      · exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top)
      · exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
    have hCtop : (12 : ℝ≥0∞)⁻¹ ^ m *
        (ENNReal.ofReal (Real.sqrt 3))⁻¹ ^ (m + 1) ≠ ⊤ := by
      finiteness
    rw [ENNReal.mul_div_mul_left _ _ hC0 hCtop, ENNReal.div_eq_inv_mul]
  · rw [ite_eq_right ht]
    have hfib0 : Nat.card {T : DecoratedTree (m + 1) | T.tree = t} = 0 := by
      have hE : IsEmpty {T : DecoratedTree (m + 1) // T.tree = t} :=
        ⟨fun T => ht (T.2 ▸ T.1.size_eq)⟩
      exact Nat.card_eq_zero.2 (Or.inl hE)
    rw [hfib0, Nat.cast_zero, mul_zero]

/-- The decoration of `decoratedTreeOf t δ` is `δ`, as a heterogeneous equality. -/
private lemma hEq_decoration_of_decoratedTreeOf_eq {m : ℕ} (t : PlaneTreeWithEdges m)
    (δ : ∀ u : t.1.Vertex, Decoration (outdegree u)) (T : DecoratedTree (m + 1))
    (h : decoratedTreeOf t δ = T) : HEq δ T.decoration := by
  subst h
  exact HEq.rfl

/-- **Given the tree, the decorations are independent and uniform.** -/
theorem uniformLaw_decoratedTree_eq_bind (m : ℕ) :
    (uniformLaw (DecoratedTree (m + 1)) : Measure (DecoratedTree (m + 1))) =
      (planeTreeLaw m : Measure (PlaneTreeWithEdges m)).bind fun t =>
        (decorationLaw t.1 : Measure _).map (decoratedTreeOf t) := by
  apply Measure.ext_of_singleton
  intro T
  rw [uniformLaw_atom_eq_inv_card]
  have hmeas : AEMeasurable (fun t : PlaneTreeWithEdges m =>
      (decorationLaw t.1 : Measure (∀ u : t.1.Vertex, Decoration (outdegree u))).map
        (decoratedTreeOf t)) (planeTreeLaw m : Measure (PlaneTreeWithEdges m)) :=
    Measurable.of_discrete.aemeasurable
  rw [Measure.bind_apply MeasurableSpace.measurableSet_top hmeas]
  have hF : Fintype (PlaneTreeWithEdges m) := Fintype.ofFinite _
  rw [lintegral_fintype]
  rw [Finset.sum_eq_single (s := Finset.univ) (⟨T.tree, T.size_eq⟩ : PlaneTreeWithEdges m)]
  · have hmapT : ((decorationLaw T.tree :
        Measure (∀ u : T.tree.Vertex, Decoration (outdegree u))).map
          (decoratedTreeOf (⟨T.tree, T.size_eq⟩ : PlaneTreeWithEdges m))) {T} =
        (decorationLaw T.tree :
          Measure (∀ u : T.tree.Vertex, Decoration (outdegree u))) {T.decoration} := by
      rw [Measure.map_apply (Measurable.of_discrete) MeasurableSpace.measurableSet_top]
      congr 1
      ext δ
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        exact eq_of_heq (hEq_decoration_of_decoratedTreeOf_eq _ δ T h)
      · intro h
        rw [h]
        simpa only [DecoratedTree.plane] using decoratedTreeOf_plane T
    rw [hmapT, decorationLaw_apply_singleton T.tree T.decoration,
      planeTreeLaw_apply_singleton_eq_card m ⟨T.tree, T.size_eq⟩]
    let A : ℝ≥0∞ :=
      (Nat.card (∀ u : T.tree.Vertex, Decoration (outdegree u)) : ℝ≥0∞)
    change (Nat.card (DecoratedTree (m + 1)) : ℝ≥0∞)⁻¹ =
      A⁻¹ * ((Nat.card (DecoratedTree (m + 1)) : ℝ≥0∞)⁻¹ * A)
    have hne : Nat.card (∀ u : T.tree.Vertex, Decoration (outdegree u)) ≠ 0 :=
      Nat.card_ne_zero.2 ⟨⟨fun _ => Classical.arbitrary _⟩, inferInstance⟩
    have hA0 : A ≠ 0 := Nat.cast_ne_zero.2 hne
    have hAtop : A ≠ ⊤ := ENNReal.natCast_ne_top _
    have hreorder : A⁻¹ * ((Nat.card (DecoratedTree (m + 1)) : ℝ≥0∞)⁻¹ * A) =
        (Nat.card (DecoratedTree (m + 1)) : ℝ≥0∞)⁻¹ * (A⁻¹ * A) := by ac_rfl
    rw [hreorder, ENNReal.inv_mul_cancel hA0 hAtop, mul_one]
  · intro t _ ht
    have hmap_zero : ((decorationLaw t.1 : Measure _).map (decoratedTreeOf t)) {T} = 0 := by
      rw [Measure.map_apply (Measurable.of_discrete) MeasurableSpace.measurableSet_top]
      have hempty : (decoratedTreeOf t) ⁻¹' {T} = ∅ := by
        ext δ
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        apply ht
        exact Subtype.ext (congrArg DecoratedTree.tree h)
      rw [hempty, measure_empty]
    rw [hmap_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ (⟨T.tree, T.size_eq⟩ : PlaneTreeWithEdges m)) hnot

/-- The same statement, as an integral formula. -/
theorem integral_uniformLaw_decoratedTree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (m : ℕ) (F : DecoratedTree (m + 1) → E) :
    ∫ T, F T ∂(uniformLaw (DecoratedTree (m + 1)) : Measure (DecoratedTree (m + 1))) =
      ∫ t, ∫ δ, F (decoratedTreeOf t δ) ∂(decorationLaw t.1 : Measure _)
        ∂(planeTreeLaw m : Measure (PlaneTreeWithEdges m)) := by
  let B : ℝ := (Nat.card (DecoratedTree (m + 1)) : ℝ)
  let A : PlaneTreeWithEdges m → ℝ := fun t =>
    (Nat.card (∀ u : t.1.Vertex, Decoration (outdegree u)) : ℝ)
  have hFD : Fintype (DecoratedTree (m + 1)) := Fintype.ofFinite _
  have hFP : Fintype (PlaneTreeWithEdges m) := Fintype.ofFinite _
  have hFi : ∀ t : PlaneTreeWithEdges m,
      Fintype (∀ u : t.1.Vertex, Decoration (outdegree u)) := fun _ => Fintype.ofFinite _
  have hL : ∫ T, F T ∂(uniformLaw (DecoratedTree (m + 1)) :
        Measure (DecoratedTree (m + 1))) =
      B⁻¹ • ∑ T : DecoratedTree (m + 1), F T := by
    rw [integral_fintype (Integrable.of_finite)]
    have hreal : ∀ T : DecoratedTree (m + 1),
        (uniformLaw (DecoratedTree (m + 1)) :
          Measure (DecoratedTree (m + 1))).real {T} = B⁻¹ := by
      intro T
      rw [measureReal_def, uniformLaw_atom_eq_inv_card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [hreal, Finset.smul_sum]
  have hR : ∫ t, ∫ δ, F (decoratedTreeOf t δ) ∂(decorationLaw t.1 : Measure _)
        ∂(planeTreeLaw m : Measure (PlaneTreeWithEdges m)) =
      B⁻¹ • ∑ t : PlaneTreeWithEdges m,
        ∑ δ : ∀ u : t.1.Vertex, Decoration (outdegree u), F (decoratedTreeOf t δ) := by
    rw [integral_fintype (Integrable.of_finite)]
    have houter : ∀ t : PlaneTreeWithEdges m,
        (planeTreeLaw m : Measure (PlaneTreeWithEdges m)).real {t} = B⁻¹ * A t := by
      intro t
      rw [measureReal_def, planeTreeLaw_apply_singleton_eq_card m t,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast]
    have hinner : ∀ t : PlaneTreeWithEdges m,
        ∫ δ, F (decoratedTreeOf t δ) ∂(decorationLaw t.1 : Measure _) =
          (A t)⁻¹ • ∑ δ : ∀ u : t.1.Vertex, Decoration (outdegree u),
            F (decoratedTreeOf t δ) := by
      intro t
      rw [integral_fintype (Integrable.of_finite)]
      have hreal : ∀ δ : ∀ u : t.1.Vertex, Decoration (outdegree u),
          (decorationLaw t.1 : Measure _).real {δ} = (A t)⁻¹ := by
        intro δ
        rw [measureReal_def, decorationLaw_apply_singleton, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
      simp_rw [hreal, Finset.smul_sum]
    simp_rw [houter, hinner, smul_smul]
    have hA_ne : ∀ t : PlaneTreeWithEdges m,
        (Nat.card (∀ u : t.1.Vertex, Decoration (outdegree u)) : ℝ) ≠ 0 := by
      intro t
      have hne : Nat.card (∀ u : t.1.Vertex, Decoration (outdegree u)) ≠ 0 :=
        Nat.card_ne_zero.2 ⟨⟨fun _ => Classical.arbitrary _⟩, inferInstance⟩
      exact_mod_cast hne
    have hcoef : ∀ t : PlaneTreeWithEdges m,
        (B⁻¹ * A t) * (A t)⁻¹ = B⁻¹ := by
      intro t
      rw [mul_assoc, mul_inv_cancel₀ (hA_ne t), mul_one]
    simp_rw [hcoef]
    rw [Finset.smul_sum]
  have hsum : (∑ t : PlaneTreeWithEdges m,
        ∑ δ : ∀ u : t.1.Vertex, Decoration (outdegree u), F (decoratedTreeOf t δ)) =
      ∑ T : DecoratedTree (m + 1), F T := by
    rw [← Fintype.sum_sigma']
    exact Equiv.sum_comp (decoratedTreeSigmaEquiv m) F
  rw [hL, hR, hsum]

/-- Events of the plane tree alone. -/
theorem uniformLaw_decoratedTree_tree (m : ℕ) (A : Set PlaneTree) :
    (uniformLaw (DecoratedTree (m + 1)) : Measure (DecoratedTree (m + 1))) {T | T.tree ∈ A} =
      (exactPlaneTreeLaw triangulationOffspring (m + 1) : Measure PlaneTree) A := by
  rw [← planeTreeLaw_map_val, planeTreeLaw, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_apply .of_discrete MeasurableSpace.measurableSet_top,
    Measure.map_apply .of_discrete .of_discrete]
  rfl

end BrownianMap

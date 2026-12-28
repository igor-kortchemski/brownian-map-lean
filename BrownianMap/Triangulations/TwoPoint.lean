/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.FirstVisit
import BrownianMap.Triangulations.UniformFacts
import BrownianMap.Triangulations.CodeContour
import BrownianMap.Triangulations.UniformSampler
import all BrownianMap.Limits.DistanceCompactness

/-!
# Convergence of the distances between uniform vertices along codes

Averages over uniform vertices of a bounded continuous function of a rescaled distance converge
along codes. For the distance between two vertices the limit is the average of the function at
`D (U, V)`, where `D` is the limiting distance and `U`, `V` are independent uniform times; for the
distance to the distinguished vertex, it is its average at `z U - min z`, where `z` is the limiting
label function.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

private lemma integral_cellIndex_one {N : ℕ} (hN : 0 < N) (F : ℕ → ℝ) :
    ∫ t : I, F (cellIndex N t) ∂volume = (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F i := by
  classical
  let box : ℕ → Set I := fun i => {t : I | cellIndex N t = i}
  have hbox : ∀ i : Fin N, MeasurableSet (box i.1) := fun i => measurableSet_cellIndex_eq hN i
  have hpoint : ∀ t : I, F (cellIndex N t) =
      ∑ i : Fin N, (box i.1).indicator (fun _ => F i.1) t := by
    intro t
    let i0 : Fin N := ⟨cellIndex N t, cellIndex_lt N hN t⟩
    have ht0 : t ∈ box i0.1 := rfl
    rw [Finset.sum_eq_single i0]
    · simp only [Set.indicator_of_mem ht0, i0]
    · intro i _ hne
      have hnot : t ∉ box i.1 := by
        intro ht
        exact hne (Fin.ext ht.symm)
      simp only [Set.indicator_of_notMem hnot]
    · intro hnot
      exact (hnot (Finset.mem_univ i0)).elim
  calc ∫ t : I, F (cellIndex N t) ∂volume
      = ∫ t : I, ∑ i : Fin N, (box i.1).indicator (fun _ => F i.1) t ∂volume := by
        simp_rw [hpoint]
    _ = ∑ i : Fin N, ∫ t : I, (box i.1).indicator (fun _ => F i.1) t ∂volume := by
        rw [integral_finsetSum]
        intro i _
        exact (integrable_const (F i.1)).indicator (hbox i)
    _ = ∑ i : Fin N, volume.real (box i.1) * F i.1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_indicator_const (F i.1) (hbox i), smul_eq_mul]
    _ = ∑ i : Fin N, (N : ℝ)⁻¹ * F i.1 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change volume.real {t : I | cellIndex N t = i.1} * F i.1 = _
        rw [Measure.real_def, volume_cellIndex_eq hN i]
        simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
    _ = (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, F i := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range F N]

private lemma integral_cellIndex_two {N : ℕ} (hN : 0 < N) (G : ℕ → ℕ → ℝ) :
    ∫ p : I × I, G (cellIndex N p.1) (cellIndex N p.2) ∂volume =
      (N : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, G i j := by
  classical
  let box : Fin N × Fin N → Set (I × I) := fun k =>
    {t : I | cellIndex N t = k.1.1} ×ˢ {t : I | cellIndex N t = k.2.1}
  have hbox : ∀ k : Fin N × Fin N, MeasurableSet (box k) := fun k =>
    (measurableSet_cellIndex_eq hN k.1).prod (measurableSet_cellIndex_eq hN k.2)
  have hvol : ∀ k : Fin N × Fin N, volume.real (box k) = (N : ℝ)⁻¹ ^ 2 := by
    intro k
    rw [Measure.real_def, MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod,
      volume_cellIndex_eq hN k.1, volume_cellIndex_eq hN k.2,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
    ring
  have hpoint : ∀ p : I × I, G (cellIndex N p.1) (cellIndex N p.2) =
      ∑ k : Fin N × Fin N, (box k).indicator
        (fun _ => G k.1.1 k.2.1) p := by
    intro p
    let k0 : Fin N × Fin N :=
      (⟨cellIndex N p.1, cellIndex_lt N hN p.1⟩, ⟨cellIndex N p.2, cellIndex_lt N hN p.2⟩)
    have hp0 : p ∈ box k0 := ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single k0]
    · simp only [Set.indicator_of_mem hp0, k0]
    · intro k _ hne
      have hnot : p ∉ box k := by
        rintro ⟨h1, h2⟩
        apply hne
        exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
      simp only [Set.indicator_of_notMem hnot]
    · intro hnot
      exact (hnot (Finset.mem_univ k0)).elim
  calc ∫ p : I × I, G (cellIndex N p.1) (cellIndex N p.2) ∂volume
      = ∫ p : I × I, ∑ k : Fin N × Fin N, (box k).indicator
          (fun _ => G k.1.1 k.2.1) p ∂volume := by
        simp_rw [hpoint]
    _ = ∑ k : Fin N × Fin N, ∫ p : I × I, (box k).indicator
          (fun _ => G k.1.1 k.2.1) p ∂volume := by
        rw [integral_finsetSum]
        intro k _
        exact (integrable_const (G k.1.1 k.2.1)).indicator (hbox k)
    _ = ∑ k : Fin N × Fin N, volume.real (box k) * G k.1.1 k.2.1 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_indicator_const (G k.1.1 k.2.1) (hbox k), smul_eq_mul]
    _ = (N : ℝ)⁻¹ ^ 2 * ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, G i j := by
        simp_rw [hvol]
        rw [← Finset.mul_sum]
        congr 1
        rw [Fintype.sum_prod_type,
          ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range N, G i j) N]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Fin.sum_univ_eq_sum_range (fun j => G i.1 j) N

private lemma exists_corner_eq {N : ℕ} (T : DecoratedTree N) (u : T.tree.Vertex) :
    ∃ i ≤ 2 * (N - 1), T.corner i = u := by
  have hmem : u.1 ∈ T.tree.vertexContour :=
    (mem_vertexContour_iff T.tree u.1).mpr u.2
  obtain ⟨i, hi, hcont⟩ := List.getElem_of_mem hmem
  have hlen : T.tree.vertexContour.length = 2 * (N - 1) + 1 := by
    rw [length_vertexContour, T.size_eq]
  have hiN : i ≤ 2 * (N - 1) := by omega
  refine ⟨i, hiN, ?_⟩
  apply Subtype.ext
  change T.tree.vertexContour.getD i [] = u.1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hcont]
  simp

private lemma scaledLabels_iInf_eq_min {n : ℕ} (c : DecoratedTree (n + 2) × Bool)
    {w : c.1.tree.Vertex} (hw : ∀ x, c.1.label w ≤ c.1.label x) :
    (⨅ r : I, c.1.scaledLabels r) =
      triangulationScale (n + 3) * (c.1.label w : ℝ) := by
  classical
  set M := 2 * (n + 1)
  have hM : 0 < M := by omega
  set s := triangulationScale (n + 3)
  have hs0 : 0 ≤ s := (triangulationScale_pos (by omega)).le
  have hbound_each : ∀ r : I, s * (c.1.label w : ℝ) ≤ c.1.scaledLabels r := by
    intro r
    have hscaled : c.1.scaledLabels r = s *
        (∑ i ∈ Finset.range (M + 1),
          tent ((M : ℝ) * (r : ℝ) - (i : ℝ)) * (c.1.cornerLabel i : ℝ)) := by
      unfold DecoratedTree.scaledLabels
      rw [ContinuousMap.smul_apply, smul_eq_mul]
      congr 1
      change (∑ i ∈ Finset.range (M + 1),
        (c.1.cornerLabel i : ℝ) * tent ((M : ℝ) * (r : ℝ) - (i : ℝ))) = _
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hscaled]
    refine mul_le_mul_of_nonneg_left ?_ hs0
    set u : ℕ → ℝ := fun i => tent ((M : ℝ) * (r : ℝ) - (i : ℝ))
    have hu0 : ∀ i ∈ Finset.range (M + 1), 0 ≤ u i := fun i _ => tent_nonneg _
    have hu1 : ∑ i ∈ Finset.range (M + 1), u i = 1 := sum_tent_grid M r
    have hsum_min : ∑ i ∈ Finset.range (M + 1), u i * (c.1.label w : ℝ) =
        (c.1.label w : ℝ) := by
      rw [← Finset.sum_mul, hu1, one_mul]
    rw [← hsum_min]
    refine Finset.sum_le_sum fun i hi => ?_
    have hli : (c.1.label w : ℝ) ≤ (c.1.cornerLabel i : ℝ) := by
      have h1 := hw (c.1.corner i)
      exact_mod_cast h1
    exact mul_le_mul_of_nonneg_left hli (hu0 i hi)
  have hlow : s * (c.1.label w : ℝ) ≤ ⨅ r : I, c.1.scaledLabels r :=
    le_ciInf hbound_each
  have hup : (⨅ r : I, c.1.scaledLabels r) ≤ s * (c.1.label w : ℝ) := by
    obtain ⟨i, hiM, hcorner⟩ := exists_corner_eq c.1 w
    let r := uniformGridPoint M hM i hiM
    have hgrid : (M : ℝ) * (r : ℝ) = (i : ℝ) := mul_uniformGridPoint M hM i hiM
    have hbdd : BddBelow (Set.range c.1.scaledLabels) :=
      ⟨s * (c.1.label w : ℝ), by
        rintro _ ⟨r, rfl⟩
        exact hbound_each r⟩
    have hlab : c.1.cornerLabel i = c.1.label w := by
      unfold DecoratedTree.cornerLabel
      rw [hcorner]
    have hval : c.1.scaledLabels r = s * (c.1.label w : ℝ) := by
      unfold DecoratedTree.scaledLabels
      rw [ContinuousMap.smul_apply, smul_eq_mul]
      congr 1
      change interpolate M (fun i => (c.1.cornerLabel i : ℝ)) r = _
      rw [interpolate_apply_of_eq (N := M) (fun i => (c.1.cornerLabel i : ℝ)) hiM hgrid]
      exact_mod_cast hlab
    calc (⨅ r : I, c.1.scaledLabels r) ≤ c.1.scaledLabels r := ciInf_le hbdd r
      _ = s * (c.1.label w : ℝ) := hval
  exact le_antisymm hup hlow

private lemma abs_iInf_sub_iInf_le_dist (u v : C(I, ℝ)) :
    |(⨅ r : I, u r) - (⨅ r : I, v r)| ≤ dist u v := by
  have hu_bdd : BddBelow (Set.range fun r : I => u r) :=
    (isCompact_range u.continuous).bddBelow
  have hv_bdd : BddBelow (Set.range fun r : I => v r) :=
    (isCompact_range v.continuous).bddBelow
  have hpoint : ∀ r : I, |u r - v r| ≤ dist u v := fun r => by
    have h := ContinuousMap.dist_apply_le_dist (f := u) (g := v) r
    rw [Real.dist_eq] at h
    exact h
  have h1 : (⨅ r : I, u r) - dist u v ≤ (⨅ r : I, v r) := by
    refine le_ciInf fun r => ?_
    have hu : (⨅ s : I, u s) ≤ u r := ciInf_le hu_bdd r
    have hle : u r - v r ≤ dist u v := (abs_le.mp (hpoint r)).2
    linarith
  have h2 : (⨅ r : I, v r) - dist u v ≤ (⨅ r : I, u r) := by
    refine le_ciInf fun r => ?_
    have hv : (⨅ s : I, v s) ≤ v r := ciInf_le hv_bdd r
    have hle : v r - u r ≤ dist u v := by
      have := (abs_le.mp (hpoint r)).1
      linarith
    linarith
  rw [abs_le]
  constructor <;> linarith

private noncomputable def optionVertexEquiv {m : ℕ} (R : RawPointedPlanarMap m)
    {T : PlaneTree} (e : Option T.Vertex ≃ OrbitClass R.rotation.vertex) :
    Option T.Vertex ≃ PlanarVertex R.rotation where
  toFun o := ⟨e o⟩
  invFun x := e.symm x.vertex
  left_inv o := e.symm_apply_apply o
  right_inv x := PlanarVertex.ext (e.apply_symm_apply x.vertex)

private lemma twoPoint_eq_sum {m : ℕ} (s : ℝ) (h : BoundedContinuousFunction ℝ ℝ)
    (R : RawPointedPlanarMap m) :
    twoPoint s h R =
      ((Nat.card (PlanarVertex R.rotation) : ℝ)⁻¹) ^ 2 *
        ∑ᶠ x : PlanarVertex R.rotation,
          ∑ᶠ y : PlanarVertex R.rotation, h (s * dist x y) := by
  let _ : Fintype (PlanarVertex R.rotation) := Fintype.ofFinite _
  have hcard : (Nat.card (PlanarVertex R.rotation) : ℝ) =
      (Fintype.card (PlanarVertex R.rotation) : ℝ) := by
    rw [Nat.card_eq_fintype_card]
  rw [hcard]
  simp_rw [finsum_eq_sum_of_fintype]
  unfold twoPoint
  rw [integral_uniformLaw_eq_inv_mul_sum]
  have hinner : ∀ x : PlanarVertex R.rotation,
      ∫ y : PlanarVertex R.rotation, h (s * dist x y)
        ∂(uniformLaw (PlanarVertex R.rotation) : Measure _) =
        (Fintype.card (PlanarVertex R.rotation) : ℝ)⁻¹ *
          ∑ y : PlanarVertex R.rotation, h (s * dist x y) := fun x =>
    integral_uniformLaw_eq_inv_mul_sum _
  simp_rw [hinner]
  rw [← Finset.mul_sum]
  ring

private lemma twoPoint_eq_option_sum {n : ℕ} (Φ : TriangulationCoding n)
    (c : DecoratedTree (n + 2) × Bool) (s : ℝ) (h : BoundedContinuousFunction ℝ ℝ) :
    twoPoint s h (Φ.map c) =
      ((n + 3 : ℕ) : ℝ)⁻¹ ^ 2 *
        ∑ a : Option c.1.tree.Vertex, ∑ b : Option c.1.tree.Vertex,
          h (s * dist (optionVertexEquiv (Φ.map c) (Φ.vertex c) a)
            (optionVertexEquiv (Φ.map c) (Φ.vertex c) b)) := by
  let _ : Fintype (PlanarVertex (Φ.map c).rotation) := Fintype.ofFinite _
  let ev := optionVertexEquiv (Φ.map c) (Φ.vertex c)
  rw [twoPoint_eq_sum]
  have hcard : (Nat.card (PlanarVertex (Φ.map c).rotation) : ℝ) = ((n + 3 : ℕ) : ℝ) := by
    have h1 : Nat.card (PlanarVertex (Φ.map c).rotation) =
        Nat.card (Option c.1.tree.Vertex) := Nat.card_congr ev.symm
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_option,
      BGW.ContinuumTrees.FiniteTree.card_vertex, c.1.size_eq]
  have hsum : (∑ᶠ x : PlanarVertex (Φ.map c).rotation,
      ∑ᶠ y : PlanarVertex (Φ.map c).rotation, h (s * dist x y)) =
      ∑ a : Option c.1.tree.Vertex, ∑ b : Option c.1.tree.Vertex,
        h (s * dist (ev a) (ev b)) := by
    simp_rw [finsum_eq_sum_of_fintype]
    rw [← Equiv.sum_comp ev (fun x => ∑ y : PlanarVertex (Φ.map c).rotation,
      h (s * dist x y))]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (Equiv.sum_comp ev (fun y => h (s * dist (ev a) y))).symm
  rw [hsum, hcard]

private lemma abs_sum_option_sub_some_le {α : Type*} [Fintype α]
    (f : Option α → Option α → ℝ) {B : ℝ} (hf : ∀ a b, |f a b| ≤ B) :
    |(∑ a : Option α, ∑ b : Option α, f a b) -
      ∑ a : α, ∑ b : α, f (some a) (some b)| ≤
      (2 * (Fintype.card α : ℝ) + 1) * B := by
  have hsplit : (∑ a : Option α, ∑ b : Option α, f a b) =
      f none none + (∑ a : α, f (some a) none) +
        (∑ b : α, f none (some b)) +
        (∑ a : α, ∑ b : α, f (some a) (some b)) := by
    rw [Fintype.sum_option]
    have h1 : (∑ b : Option α, f none b) = f none none + ∑ b : α, f none (some b) :=
      Fintype.sum_option _
    rw [h1]
    have h2 : ∀ a : α, (∑ b : Option α, f (some a) b) =
        f (some a) none + ∑ b : α, f (some a) (some b) := fun a =>
      Fintype.sum_option _
    rw [Finset.sum_congr rfl fun a _ => h2 a]
    rw [Finset.sum_add_distrib]
    ring
  have hnone : |f none none| ≤ B := hf none none
  have hleft : |∑ a : α, f (some a) none| ≤ (Fintype.card α : ℝ) * B := by
    calc |∑ a : α, f (some a) none|
        ≤ ∑ a : α, |f (some a) none| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : α, B := Finset.sum_le_sum fun a _ => hf _ _
      _ = (Fintype.card α : ℝ) * B := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hright : |∑ b : α, f none (some b)| ≤ (Fintype.card α : ℝ) * B := by
    calc |∑ b : α, f none (some b)|
        ≤ ∑ b : α, |f none (some b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : α, B := Finset.sum_le_sum fun b _ => hf _ _
      _ = (Fintype.card α : ℝ) * B := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsplit]
  have heq : f none none + (∑ a : α, f (some a) none) +
      (∑ b : α, f none (some b)) +
      (∑ a : α, ∑ b : α, f (some a) (some b)) -
      (∑ a : α, ∑ b : α, f (some a) (some b)) =
      f none none + (∑ a : α, f (some a) none) + (∑ b : α, f none (some b)) := by
    ring
  rw [heq]
  calc |f none none + (∑ a : α, f (some a) none) + (∑ b : α, f none (some b))|
      ≤ |f none none| + |∑ a : α, f (some a) none| + |∑ b : α, f none (some b)| := by
        have h1 := abs_add_le (f none none + (∑ a : α, f (some a) none))
          (∑ b : α, f none (some b))
        have h2 := abs_add_le (f none none) (∑ a : α, f (some a) none)
        linarith
    _ ≤ B + (Fintype.card α : ℝ) * B + (Fintype.card α : ℝ) * B := by
        linarith
    _ = (2 * (Fintype.card α : ℝ) + 1) * B := by ring

private lemma sum_tree_vertices_firstVisit {n : ℕ} (Φ : TriangulationCoding n)
    (c : DecoratedTree (n + 2) × Bool) (s : ℝ) (h : BoundedContinuousFunction ℝ ℝ) :
    ∑ a : c.1.tree.Vertex, ∑ b : c.1.tree.Vertex,
        h (s * dist (optionVertexEquiv (Φ.map c) (Φ.vertex c) (some a))
          (optionVertexEquiv (Φ.map c) (Φ.vertex c) (some b))) =
      ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
        h (s * (Φ.cornerDist c (firstVisit c.1.tree i) (firstVisit c.1.tree j) : ℝ)) := by
  let F : c.1.tree.Vertex → c.1.tree.Vertex → ℝ := fun a b =>
    h (s * dist (optionVertexEquiv (Φ.map c) (Φ.vertex c) (some a))
      (optionVertexEquiv (Φ.map c) (Φ.vertex c) (some b)))
  have ht : c.1.tree.size = n + 2 := c.1.size_eq
  calc ∑ a : c.1.tree.Vertex, ∑ b : c.1.tree.Vertex, F a b
      = ∑ a : c.1.tree.Vertex, ∑ j ∈ Finset.range c.1.tree.size,
          F a (contourVertex c.1.tree (firstVisit c.1.tree j)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact sum_vertex_eq_sum_firstVisit c.1.tree (fun b => F a b)
    _ = ∑ i ∈ Finset.range c.1.tree.size, ∑ j ∈ Finset.range c.1.tree.size,
          F (contourVertex c.1.tree (firstVisit c.1.tree i))
            (contourVertex c.1.tree (firstVisit c.1.tree j)) := by
        exact sum_vertex_eq_sum_firstVisit c.1.tree
          (fun a => ∑ j ∈ Finset.range c.1.tree.size,
            F a (contourVertex c.1.tree (firstVisit c.1.tree j)))
    _ = ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
          h (s * (Φ.cornerDist c (firstVisit c.1.tree i) (firstVisit c.1.tree j) : ℝ)) := by
        rw [ht]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hF : F (contourVertex c.1.tree (firstVisit c.1.tree i))
            (contourVertex c.1.tree (firstVisit c.1.tree j)) =
            h (s * (Φ.cornerDist c (firstVisit c.1.tree i) (firstVisit c.1.tree j) : ℝ)) := by
          change h (s * dist (optionVertexEquiv (Φ.map c) (Φ.vertex c)
              (some (c.1.corner (firstVisit c.1.tree i))))
            (optionVertexEquiv (Φ.map c) (Φ.vertex c)
              (some (c.1.corner (firstVisit c.1.tree j))))) = _
          rfl
        exact hF

private lemma abs_inv_sq_mul_sub_le {N : ℕ} (hN : 0 < N) {S R B : ℝ}
    (hR : |R| ≤ (2 * (N : ℝ) + 1) * B)
    (hS : |S| ≤ (N : ℝ) ^ 2 * B) (hB : 0 ≤ B) :
    |((N : ℝ) + 1)⁻¹ ^ 2 * (S + R) - (N : ℝ)⁻¹ ^ 2 * S| ≤
      4 * B / ((N : ℝ) + 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hdiff : (1 / ((N : ℝ) + 1) ^ 2 - 1 / (N : ℝ) ^ 2) =
      -((2 * (N : ℝ) + 1) / ((N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2)) := by
    field_simp
    ring
  have hdiffabs : |1 / ((N : ℝ) + 1) ^ 2 - 1 / (N : ℝ) ^ 2| =
      (2 * (N : ℝ) + 1) / ((N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2) := by
    rw [hdiff, abs_neg]
    exact abs_of_nonneg (by positivity)
  have hle2 : (2 * (N : ℝ) + 1) / ((N : ℝ) + 1) ^ 2 ≤ 2 / ((N : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) hN1pos]
    nlinarith [hNpos]
  have h1 : |1 / ((N : ℝ) + 1) ^ 2 - 1 / (N : ℝ) ^ 2| * |S| ≤
      2 * B / ((N : ℝ) + 1) := by
    rw [hdiffabs]
    calc (2 * (N : ℝ) + 1) / ((N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2) * |S|
        ≤ (2 * (N : ℝ) + 1) / ((N : ℝ) ^ 2 * ((N : ℝ) + 1) ^ 2) *
            ((N : ℝ) ^ 2 * B) := by
          exact mul_le_mul_of_nonneg_left hS (by positivity)
      _ = (2 * (N : ℝ) + 1) / ((N : ℝ) + 1) ^ 2 * B := by
          field_simp
      _ ≤ 2 / ((N : ℝ) + 1) * B := by
          exact mul_le_mul_of_nonneg_right hle2 hB
      _ = 2 * B / ((N : ℝ) + 1) := by ring
  have h2 : 1 / ((N : ℝ) + 1) ^ 2 * |R| ≤ 2 * B / ((N : ℝ) + 1) := by
    calc 1 / ((N : ℝ) + 1) ^ 2 * |R|
        ≤ 1 / ((N : ℝ) + 1) ^ 2 * ((2 * (N : ℝ) + 1) * B) := by
          exact mul_le_mul_of_nonneg_left hR (by positivity)
      _ = (2 * (N : ℝ) + 1) / ((N : ℝ) + 1) ^ 2 * B := by ring
      _ ≤ 2 / ((N : ℝ) + 1) * B := by
          exact mul_le_mul_of_nonneg_right hle2 hB
      _ = 2 * B / ((N : ℝ) + 1) := by ring
  have hrewrite : ((N : ℝ) + 1)⁻¹ ^ 2 * (S + R) - (N : ℝ)⁻¹ ^ 2 * S =
      (1 / ((N : ℝ) + 1) ^ 2 - 1 / (N : ℝ) ^ 2) * S +
        1 / ((N : ℝ) + 1) ^ 2 * R := by
    rw [inv_pow, inv_pow, one_div, one_div]
    ring
  rw [hrewrite]
  calc |(1 / ((N : ℝ) + 1) ^ 2 - 1 / (N : ℝ) ^ 2) * S +
        1 / ((N : ℝ) + 1) ^ 2 * R|
      ≤ |(1 / ((N : ℝ) + 1) ^ 2 - 1 / (N : ℝ) ^ 2) * S| +
        |1 / ((N : ℝ) + 1) ^ 2 * R| := abs_add_le _ _
    _ = |1 / ((N : ℝ) + 1) ^ 2 - 1 / (N : ℝ) ^ 2| * |S| +
        1 / ((N : ℝ) + 1) ^ 2 * |R| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) ^ 2)]
    _ ≤ 2 * B / ((N : ℝ) + 1) + 2 * B / ((N : ℝ) + 1) := by linarith
    _ = 4 * B / ((N : ℝ) + 1) := by ring

private lemma abs_twoPoint_sub_treeSum_le {n : ℕ} (Φ : TriangulationCoding n)
    (c : DecoratedTree (n + 2) × Bool) (s : ℝ) (h : BoundedContinuousFunction ℝ ℝ) :
    |twoPoint s h (Φ.map c) -
      ((n + 2 : ℕ) : ℝ)⁻¹ ^ 2 *
        ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
          h (s * (Φ.cornerDist c (firstVisit c.1.tree i) (firstVisit c.1.tree j) : ℝ))| ≤
      4 * ‖h‖ / ((n + 3 : ℕ) : ℝ) := by
  let N : ℕ := n + 2
  have hN : 0 < N := by omega
  let f : Option c.1.tree.Vertex → Option c.1.tree.Vertex → ℝ := fun a b =>
    h (s * dist (optionVertexEquiv (Φ.map c) (Φ.vertex c) a)
      (optionVertexEquiv (Φ.map c) (Φ.vertex c) b))
  have hTV : Fintype.card c.1.tree.Vertex = N := by
    rw [BGW.ContinuumTrees.FiniteTree.card_vertex, c.1.size_eq]
  have hf : ∀ a b, |f a b| ≤ ‖h‖ := fun a b => by
    simpa [f, Real.norm_eq_abs] using
      h.norm_coe_le_norm (s * dist (optionVertexEquiv (Φ.map c) (Φ.vertex c) a)
        (optionVertexEquiv (Φ.map c) (Φ.vertex c) b))
  have hopt := abs_sum_option_sub_some_le f hf
  rw [hTV] at hopt
  have hS_bdd : |∑ a : c.1.tree.Vertex, ∑ b : c.1.tree.Vertex, f (some a) (some b)| ≤
      (N : ℝ) ^ 2 * ‖h‖ := by
    calc |∑ a : c.1.tree.Vertex, ∑ b : c.1.tree.Vertex, f (some a) (some b)|
        ≤ ∑ a : c.1.tree.Vertex, |∑ b : c.1.tree.Vertex, f (some a) (some b)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : c.1.tree.Vertex, ∑ _b : c.1.tree.Vertex, ‖h‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          calc |∑ b : c.1.tree.Vertex, f (some a) (some b)|
              ≤ ∑ b : c.1.tree.Vertex, |f (some a) (some b)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _b : c.1.tree.Vertex, ‖h‖ := Finset.sum_le_sum fun b _ => hf _ _
      _ = (N : ℝ) ^ 2 * ‖h‖ := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, hTV]
          simp [nsmul_eq_mul]
          ring
  have key := abs_inv_sq_mul_sub_le hN
    (S := ∑ a : c.1.tree.Vertex, ∑ b : c.1.tree.Vertex, f (some a) (some b))
    (R := (∑ a : Option c.1.tree.Vertex, ∑ b : Option c.1.tree.Vertex, f a b) -
      ∑ a : c.1.tree.Vertex, ∑ b : c.1.tree.Vertex, f (some a) (some b))
    (B := ‖h‖) (by simpa using hopt) hS_bdd (norm_nonneg _)
  have hSopt : (∑ a : c.1.tree.Vertex, ∑ b : c.1.tree.Vertex, f (some a) (some b)) +
      ((∑ a : Option c.1.tree.Vertex, ∑ b : Option c.1.tree.Vertex, f a b) -
        ∑ a : c.1.tree.Vertex, ∑ b : c.1.tree.Vertex, f (some a) (some b)) =
      (∑ a : Option c.1.tree.Vertex, ∑ b : Option c.1.tree.Vertex, f a b) := by ring
  rw [hSopt] at key
  have htwo := twoPoint_eq_option_sum Φ c s h
  have htree := sum_tree_vertices_firstVisit Φ c s h
  have hcast : ((n + 3 : ℕ) : ℝ) = (N : ℝ) + 1 := by
    rw [show n + 3 = N + 1 by omega]
    push_cast
    ring
  have key'' : |((N : ℝ) + 1)⁻¹ ^ 2 *
        (∑ a : Option c.1.tree.Vertex, ∑ b : Option c.1.tree.Vertex,
          h (s * dist (optionVertexEquiv (Φ.map c) (Φ.vertex c) a)
            (optionVertexEquiv (Φ.map c) (Φ.vertex c) b))) -
      (N : ℝ)⁻¹ ^ 2 *
        ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
          h (s * (Φ.cornerDist c (firstVisit c.1.tree i) (firstVisit c.1.tree j) : ℝ))| ≤
      4 * ‖h‖ / ((N : ℝ) + 1) := by
    rw [← htree]
    simpa [f] using key
  rw [htwo, hcast]
  exact key''

private lemma triple_dist_firstVisit {n : ℕ} (Φ : TriangulationCoding n)
    (c : DecoratedTree (n + 2) × Bool) (i j : ℕ) :
    (Φ.triple c).2.2
      (firstVisitTime c.1.tree (n + 2) c.1.size_eq (by omega) i,
       firstVisitTime c.1.tree (n + 2) c.1.size_eq (by omega) j) =
      triangulationScale (n + 3) *
        (Φ.cornerDist c (firstVisit c.1.tree i) (firstVisit c.1.tree j) : ℝ) := by
  have hN : 2 ≤ n + 2 := by omega
  have hiM : firstVisit c.1.tree i ≤ 2 * (n + 1) := by
    simpa using firstVisit_le_of_size c.1.size_eq hN i
  have hjM : firstVisit c.1.tree j ≤ 2 * (n + 1) := by
    simpa using firstVisit_le_of_size c.1.size_eq hN j
  have hiG : ((2 * (n + 1) : ℕ) : ℝ) *
      (firstVisitTime c.1.tree (n + 2) c.1.size_eq hN i : ℝ) =
      (firstVisit c.1.tree i : ℝ) := by
    simpa using mul_firstVisitTime c.1.tree (n + 2) c.1.size_eq hN i
  have hjG : ((2 * (n + 1) : ℕ) : ℝ) *
      (firstVisitTime c.1.tree (n + 2) c.1.size_eq hN j : ℝ) =
      (firstVisit c.1.tree j : ℝ) := by
    simpa using mul_firstVisitTime c.1.tree (n + 2) c.1.size_eq hN j
  rw [TriangulationCoding.triple]
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  congr 1
  rw [interpolate₂_apply_of_eq (N := 2 * (n + 1))
    (fun i j => (Φ.cornerDist c i j : ℝ)) hiM hjM hiG hjG]

private lemma scaledLabels_firstVisit {n : ℕ} (c : DecoratedTree (n + 2) × Bool)
    (i : ℕ) :
    c.1.scaledLabels (firstVisitTime c.1.tree (n + 2) c.1.size_eq (by omega) i) =
      triangulationScale (n + 3) * (c.1.cornerLabel (firstVisit c.1.tree i) : ℝ) := by
  have hN : 2 ≤ n + 2 := by omega
  have hiM : firstVisit c.1.tree i ≤ 2 * (n + 1) := by
    simpa using firstVisit_le_of_size c.1.size_eq hN i
  have hiG : ((2 * (n + 1) : ℕ) : ℝ) *
      (firstVisitTime c.1.tree (n + 2) c.1.size_eq hN i : ℝ) =
      (firstVisit c.1.tree i : ℝ) := by
    simpa using mul_firstVisitTime c.1.tree (n + 2) c.1.size_eq hN i
  unfold DecoratedTree.scaledLabels
  rw [ContinuousMap.smul_apply, smul_eq_mul]
  congr 1
  exact interpolate_apply_of_eq (N := 2 * (n + 1))
    (fun i => (c.1.cornerLabel i : ℝ)) hiM hiG

private lemma treeSum_eq_integral {n : ℕ} (Φ : TriangulationCoding n)
    (c : DecoratedTree (n + 2) × Bool) (h : BoundedContinuousFunction ℝ ℝ) :
    ((n + 2 : ℕ) : ℝ)⁻¹ ^ 2 *
      ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 2),
        h (triangulationScale (n + 3) *
          (Φ.cornerDist c (firstVisit c.1.tree i) (firstVisit c.1.tree j) : ℝ)) =
    ∫ p : I × I, h ((Φ.triple c).2.2
      (firstVisitTime c.1.tree (n + 2) c.1.size_eq (by omega) (cellIndex (n + 2) p.1),
       firstVisitTime c.1.tree (n + 2) c.1.size_eq (by omega) (cellIndex (n + 2) p.2)))
      ∂volume := by
  rw [integral_cellIndex_two (N := n + 2) (by omega : 0 < n + 2)
    (fun i j => h ((Φ.triple c).2.2
      (firstVisitTime c.1.tree (n + 2) c.1.size_eq (by omega) i,
       firstVisitTime c.1.tree (n + 2) c.1.size_eq (by omega) j)))]
  congr 1
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [triple_dist_firstVisit Φ c i j]

private lemma dist_optionVertexEquiv_some_point {n : ℕ} (Φ : TriangulationCoding n)
    (c : DecoratedTree (n + 2) × Bool) {w : c.1.tree.Vertex}
    (hw : ∀ x, c.1.label w ≤ c.1.label x) (u : c.1.tree.Vertex) :
    dist (optionVertexEquiv (Φ.map c) (Φ.vertex c) (some u)) ⟨(Φ.map c).point⟩ =
      ((c.1.label u - c.1.label w + 1 : ℤ) : ℝ) := by
  have hInt : ((((planarGraph (Φ.map c).rotation).dist (Φ.vertex c (some u))
      (Φ.vertex c none) : ℕ) : ℤ) : ℝ) =
      ((c.1.label u - c.1.label w + 1 : ℤ) : ℝ) := by
    rw [Φ.dist_point c u w hw]
  rw [← Φ.vertex_none c]
  change (((planarGraph (Φ.map c).rotation).dist (Φ.vertex c (some u))
      (Φ.vertex c none) : ℕ) : ℝ) = _
  simpa using hInt

private lemma onePoint_eq_integral_scaledLabels {n : ℕ} (Φ : TriangulationCoding n)
    (c : DecoratedTree (n + 2) × Bool) {w : c.1.tree.Vertex}
    (hw : ∀ x, c.1.label w ≤ c.1.label x) (h : BoundedContinuousFunction ℝ ℝ) :
    onePoint (triangulationScale (n + 3)) h (Φ.map c) =
      h 0 / ((n + 3 : ℕ) : ℝ) + ((n + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) *
        ∫ u : I, h (c.1.scaledLabels
            (firstVisitTime c.1.tree (n + 2) c.1.size_eq (by omega) (cellIndex (n + 2) u)) -
          (⨅ r : I, c.1.scaledLabels r) + triangulationScale (n + 3)) ∂volume := by
  let _ : Fintype (PlanarVertex (Φ.map c).rotation) := Fintype.ofFinite _
  let N := n + 2
  have hN : 0 < N := by omega
  have hcardNat : Nat.card (PlanarVertex (Φ.map c).rotation) = n + 3 := by
    have h1 : Nat.card (PlanarVertex (Φ.map c).rotation) =
        Nat.card (Option c.1.tree.Vertex) :=
      Nat.card_congr (optionVertexEquiv (Φ.map c) (Φ.vertex c)).symm
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_option,
      BGW.ContinuumTrees.FiniteTree.card_vertex, c.1.size_eq]
  have hcard : (Fintype.card (PlanarVertex (Φ.map c).rotation) : ℝ) =
      ((n + 3 : ℕ) : ℝ) := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast hcardNat
  let ev := optionVertexEquiv (Φ.map c) (Φ.vertex c)
  have hsum_ev : (∑ x : PlanarVertex (Φ.map c).rotation,
      h (triangulationScale (n + 3) * dist x ⟨(Φ.map c).point⟩)) =
      ∑ o : Option c.1.tree.Vertex,
        h (triangulationScale (n + 3) * dist (ev o) ⟨(Φ.map c).point⟩) :=
    (Equiv.sum_comp ev _).symm
  have hev_none : ev none = ⟨(Φ.map c).point⟩ := PlanarVertex.ext (Φ.vertex_none c)
  have hsome : (∑ u : c.1.tree.Vertex,
      h (triangulationScale (n + 3) * dist (ev (some u)) ⟨(Φ.map c).point⟩)) =
      ∑ u : c.1.tree.Vertex,
        h (triangulationScale (n + 3) * ((c.1.label u - c.1.label w + 1 : ℤ) : ℝ)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [dist_optionVertexEquiv_some_point Φ c hw u]
  have hfv := sum_vertex_eq_sum_firstVisit c.1.tree
    (fun u => h (triangulationScale (n + 3) *
      ((c.1.label u - c.1.label w + 1 : ℤ) : ℝ)))
  have harg : ∀ i, i < N →
      h (triangulationScale (n + 3) *
          ((c.1.label (contourVertex c.1.tree (firstVisit c.1.tree i)) -
            c.1.label w + 1 : ℤ) : ℝ)) =
      h (c.1.scaledLabels
          (firstVisitTime c.1.tree (n + 2) c.1.size_eq (by omega) i) -
        (⨅ r : I, c.1.scaledLabels r) + triangulationScale (n + 3)) := by
    intro i hi
    congr 1
    have h1 := scaledLabels_firstVisit c i
    have h2 := scaledLabels_iInf_eq_min c hw
    have hcc : c.1.label (contourVertex c.1.tree (firstVisit c.1.tree i)) =
        c.1.cornerLabel (firstVisit c.1.tree i) := rfl
    rw [hcc]
    push_cast
    rw [h1, h2]
    ring
  have hint := integral_cellIndex_one hN
    (fun i => h (c.1.scaledLabels
        (firstVisitTime c.1.tree (n + 2) c.1.size_eq (by omega) i) -
      (⨅ r : I, c.1.scaledLabels r) + triangulationScale (n + 3)))
  unfold onePoint
  rw [integral_uniformLaw_eq_inv_mul_sum]
  rw [hsum_ev, Fintype.sum_option]
  have hnone_term : h (triangulationScale (n + 3) * dist (ev none) ⟨(Φ.map c).point⟩) =
      h 0 := by
    rw [hev_none, dist_self, mul_zero]
  rw [hnone_term, hsome, hfv]
  have hsum_eq : (∑ i ∈ Finset.range c.1.tree.size,
      h (triangulationScale (n + 3) *
        ((c.1.label (contourVertex c.1.tree (firstVisit c.1.tree i)) -
          c.1.label w + 1 : ℤ) : ℝ))) =
      ∑ i ∈ Finset.range N, h (c.1.scaledLabels
          (firstVisitTime c.1.tree (n + 2) c.1.size_eq (by omega) i) -
        (⨅ r : I, c.1.scaledLabels r) + triangulationScale (n + 3)) := by
    rw [c.1.size_eq]
    refine Finset.sum_congr rfl fun i hi => harg i (Finset.mem_range.mp hi)
  rw [hsum_eq]
  have hN3 : ((n + 3 : ℕ) : ℝ) = (N : ℝ) + 1 := by
    rw [show n + 3 = N + 1 by omega]
    push_cast
    ring
  rw [hint, hcard, hN3]
  have hNinv : (N : ℝ) ≠ 0 := by positivity
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

section Limits

variable (Φ : ∀ n, TriangulationCoding n) {φ : ℕ → ℕ}
  (c : ∀ k, DecoratedTree (φ k + 2) × Bool) {e z : C(I, ℝ)} {D : C(I × I, ℝ)}

/-- The distance between two uniform vertices, along codes that converge. -/
theorem tendsto_twoPoint (hφ : StrictMono φ)
    (hc : Tendsto (fun k => (Φ (φ k)).triple (c k)) atTop (𝓝 (e, z, D)))
    (h : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun k => twoPoint (triangulationScale (φ k + 3)) h ((Φ (φ k)).map (c k))) atTop
      (𝓝 (∫ p : I × I, h (D p))) := by
  have hsc : Tendsto (fun k => (c k).1.scaledContour) atTop (𝓝 e) := by
    have hcomp : Continuous fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => x.1 :=
      continuous_fst
    have := (hcomp.tendsto (e, z, D)).comp hc
    simpa [Function.comp_def, TriangulationCoding.triple] using this
  have hD : Tendsto (fun k => ((Φ (φ k)).triple (c k)).2.2) atTop (𝓝 D) := by
    have hcomp : Continuous fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => x.2.2 :=
      continuous_snd.comp continuous_snd
    have := (hcomp.tendsto (e, z, D)).comp hc
    simpa [Function.comp_def] using this
  let A : ∀ k, ℕ → I := fun k i =>
    firstVisitTime (c k).1.tree (φ k + 2) (c k).1.size_eq (by omega) i
  let Dk : ℕ → C(I × I, ℝ) := fun k => ((Φ (φ k)).triple (c k)).2.2
  let F : ℕ → I × I → ℝ := fun k p =>
    h (Dk k (A k (cellIndex (φ k + 2) p.1), A k (cellIndex (φ k + 2) p.2)))
  have herr : ∀ k, |twoPoint (triangulationScale (φ k + 3)) h ((Φ (φ k)).map (c k)) -
      ∫ p : I × I, F k p ∂volume| ≤ 4 * ‖h‖ / ((φ k + 3 : ℕ) : ℝ) := by
    intro k
    have h1 := abs_twoPoint_sub_treeSum_le (Φ (φ k)) (c k) (triangulationScale (φ k + 3)) h
    have h2 := treeSum_eq_integral (Φ (φ k)) (c k) h
    rwa [h2] at h1
  have herr_lim : Tendsto (fun k => (4 * ‖h‖) / ((φ k + 3 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hden : Tendsto (fun k => φ k + 3) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_add_right (φ k) 3) hφ.tendsto_atTop
    exact (tendsto_const_div_atTop_nhds_zero_nat (4 * ‖h‖)).comp hden
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) volume := by
    intro k
    have hcell1 : Measurable (fun p : I × I => cellIndex (φ k + 2) p.1) :=
      (measurable_cellIndex (φ k + 2) (by omega)).comp measurable_fst
    have hcell2 : Measurable (fun p : I × I => cellIndex (φ k + 2) p.2) :=
      (measurable_cellIndex (φ k + 2) (by omega)).comp measurable_snd
    have hA1 : Measurable (fun p : I × I => A k (cellIndex (φ k + 2) p.1)) :=
      (Measurable.of_discrete (f := A k)).comp hcell1
    have hA2 : Measurable (fun p : I × I => A k (cellIndex (φ k + 2) p.2)) :=
      (Measurable.of_discrete (f := A k)).comp hcell2
    have hcomp : Measurable (fun p : I × I =>
        Dk k (A k (cellIndex (φ k + 2) p.1), A k (cellIndex (φ k + 2) p.2))) :=
      (Dk k).continuous.measurable.comp (hA1.prodMk hA2)
    exact ((h.continuous.measurable.comp hcomp).aestronglyMeasurable)
  have hbound : ∀ k, ∀ᵐ p ∂(volume : Measure (I × I)), ‖F k p‖ ≤ ‖h‖ := by
    intro k
    exact Eventually.of_forall fun p => by
      simpa [F, Real.norm_eq_abs] using
        h.norm_coe_le_norm (Dk k (A k (cellIndex (φ k + 2) p.1),
          A k (cellIndex (φ k + 2) p.2)))
  have herr_fv := tendsto_firstVisit_error hφ hsc
  have hcoord : ∀ u : I, Tendsto (fun k => A k (cellIndex (φ k + 2) u)) atTop (𝓝 u) := by
    intro u
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := herr_fv.eventually (Iio_mem_nhds hε)
    rw [eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    refine ⟨K, fun k hk => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    have h1 := abs_firstVisitTime_cellIndex_sub_le (c k).1.size_eq
      (by omega : 2 ≤ φ k + 2) u
    have h1' : |(A k (cellIndex (φ k + 2) u) : ℝ) - (u : ℝ)| ≤
        2 / ((φ k + 2 : ℕ) : ℝ) +
          ‖(c k).1.tree.contourFunction‖ / (2 * ((φ k + 1 : ℕ) : ℝ)) := by
      simpa [A, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h1
    have h2 := hK k hk
    linarith
  have hpair : ∀ p : I × I, Tendsto (fun k =>
      (A k (cellIndex (φ k + 2) p.1), A k (cellIndex (φ k + 2) p.2))) atTop (𝓝 p) := by
    intro p
    have := (hcoord p.1).prodMk_nhds (hcoord p.2)
    simpa using this
  have hlim : ∀ p : I × I, Tendsto (fun k => F k p) atTop (𝓝 (h (D p))) := by
    intro p
    have hDk : Tendsto (fun k => Dk k (A k (cellIndex (φ k + 2) p.1),
        A k (cellIndex (φ k + 2) p.2))) atTop (𝓝 (D p)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h1 : Tendsto (fun k => dist (Dk k) D) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hD
      have h2 : Tendsto (fun k => dist (D (A k (cellIndex (φ k + 2) p.1),
          A k (cellIndex (φ k + 2) p.2))) (D p)) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp ((D.continuous.tendsto p).comp (hpair p))
      have h3 := h1.add h2
      simp only [add_zero] at h3
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h3
      calc dist (Dk k (A k (cellIndex (φ k + 2) p.1),
            A k (cellIndex (φ k + 2) p.2))) (D p)
          ≤ dist (Dk k (A k (cellIndex (φ k + 2) p.1), A k (cellIndex (φ k + 2) p.2)))
              (D (A k (cellIndex (φ k + 2) p.1), A k (cellIndex (φ k + 2) p.2))) +
            dist (D (A k (cellIndex (φ k + 2) p.1), A k (cellIndex (φ k + 2) p.2))) (D p) :=
            dist_triangle _ _ _
        _ ≤ dist (Dk k) D +
            dist (D (A k (cellIndex (φ k + 2) p.1),
              A k (cellIndex (φ k + 2) p.2))) (D p) := by
            have hdist := ContinuousMap.dist_apply_le_dist
              (f := Dk k) (g := D)
              (A k (cellIndex (φ k + 2) p.1), A k (cellIndex (φ k + 2) p.2))
            linarith
    exact (h.continuous.tendsto (D p)).comp hDk
  have hconv : Tendsto (fun k => ∫ p : I × I, F k p ∂volume) atTop
      (𝓝 (∫ p : I × I, h (D p))) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := F) (f := fun p => h (D p)) (bound := fun _ => ‖h‖)
      hF_meas (integrable_const ‖h‖) hbound (Eventually.of_forall hlim)
  have hdiff : Tendsto (fun k => |twoPoint (triangulationScale (φ k + 3)) h
      ((Φ (φ k)).map (c k)) - ∫ p : I × I, F k p ∂volume|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) herr herr_lim
  rw [tendsto_iff_dist_tendsto_zero] at hconv ⊢
  have hconv' : Tendsto (fun k => |∫ p : I × I, F k p ∂volume -
      ∫ p : I × I, h (D p)|) atTop (𝓝 0) := by
    simpa [Real.dist_eq] using hconv
  have hsum := hdiff.add hconv'
  simp only [add_zero] at hsum
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hsum
  calc dist (twoPoint (triangulationScale (φ k + 3)) h ((Φ (φ k)).map (c k)))
        (∫ p : I × I, h (D p))
      ≤ dist (twoPoint (triangulationScale (φ k + 3)) h ((Φ (φ k)).map (c k)))
          (∫ p : I × I, F k p ∂volume) +
        dist (∫ p : I × I, F k p ∂volume) (∫ p : I × I, h (D p)) :=
        dist_triangle _ _ _
    _ = |twoPoint (triangulationScale (φ k + 3)) h ((Φ (φ k)).map (c k)) -
          ∫ p : I × I, F k p ∂volume| +
        |∫ p : I × I, F k p ∂volume - ∫ p : I × I, h (D p)| := by
        rw [Real.dist_eq, Real.dist_eq]

/-- The distance from a uniform vertex to the distinguished one, along codes that converge. -/
theorem tendsto_onePoint (hφ : StrictMono φ)
    (hc : Tendsto (fun k => (Φ (φ k)).triple (c k)) atTop (𝓝 (e, z, D)))
    (h : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun k => onePoint (triangulationScale (φ k + 3)) h ((Φ (φ k)).map (c k))) atTop
      (𝓝 (∫ p : I × I, h (z p.1 - ⨅ r, z r))) := by
  have hz : Tendsto (fun k => (c k).1.scaledLabels) atTop (𝓝 z) := by
    have hcomp : Continuous fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => x.2.1 :=
      continuous_fst.comp continuous_snd
    have := (hcomp.tendsto (e, z, D)).comp hc
    simpa [Function.comp_def, TriangulationCoding.triple] using this
  have hsc : Tendsto (fun k => (c k).1.scaledContour) atTop (𝓝 e) := by
    have hcomp : Continuous fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => x.1 :=
      continuous_fst
    have := (hcomp.tendsto (e, z, D)).comp hc
    simpa [Function.comp_def, TriangulationCoding.triple] using this
  choose w hw using fun k : ℕ =>
    Finite.exists_min (α := (c k).1.tree.Vertex) (fun v => (c k).1.label v)
  let A : ∀ k, ℕ → I := fun k i =>
    firstVisitTime (c k).1.tree (φ k + 2) (c k).1.size_eq (by omega) i
  let G : ℕ → I → ℝ := fun k u =>
    h ((c k).1.scaledLabels (A k (cellIndex (φ k + 2) u)) -
      (⨅ r : I, (c k).1.scaledLabels r) + triangulationScale (φ k + 3))
  have hone : ∀ k, onePoint (triangulationScale (φ k + 3)) h ((Φ (φ k)).map (c k)) =
      h 0 / ((φ k + 3 : ℕ) : ℝ) + ((φ k + 2 : ℕ) : ℝ) / ((φ k + 3 : ℕ) : ℝ) *
        ∫ u : I, G k u ∂volume := by
    intro k
    have := onePoint_eq_integral_scaledLabels (Φ (φ k)) (c k) (hw k) h
    simpa [G, A] using this
  have hG_meas : ∀ k, AEStronglyMeasurable (G k) volume := by
    intro k
    have hcell : Measurable (fun u : I => cellIndex (φ k + 2) u) :=
      measurable_cellIndex (φ k + 2) (by omega)
    have hAmeas : Measurable (fun u : I => A k (cellIndex (φ k + 2) u)) :=
      (Measurable.of_discrete (f := A k)).comp hcell
    have hlab : Measurable (fun u : I => (c k).1.scaledLabels
        (A k (cellIndex (φ k + 2) u))) :=
      (c k).1.scaledLabels.continuous.measurable.comp hAmeas
    have hinf : Measurable (fun _ : I => (⨅ r : I, (c k).1.scaledLabels r)) :=
      measurable_const
    have hsub : Measurable (fun u : I => (c k).1.scaledLabels
        (A k (cellIndex (φ k + 2) u)) -
          (⨅ r : I, (c k).1.scaledLabels r) + triangulationScale (φ k + 3)) :=
      (hlab.sub hinf).add measurable_const
    exact (h.continuous.measurable.comp hsub).aestronglyMeasurable
  have hG_bound : ∀ k, ∀ᵐ u ∂(volume : Measure I), ‖G k u‖ ≤ ‖h‖ := by
    intro k
    exact Eventually.of_forall fun u => by
      simpa [G, Real.norm_eq_abs] using h.norm_coe_le_norm _
  have hcoord : ∀ u : I, Tendsto (fun k => A k (cellIndex (φ k + 2) u)) atTop (𝓝 u) := by
    intro u
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := (tendsto_firstVisit_error hφ hsc).eventually (Iio_mem_nhds hε)
    rw [eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    refine ⟨K, fun k hk => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    have h1 := abs_firstVisitTime_cellIndex_sub_le (c k).1.size_eq
      (by omega : 2 ≤ φ k + 2) u
    have h1' : |(A k (cellIndex (φ k + 2) u) : ℝ) - (u : ℝ)| ≤
        2 / ((φ k + 2 : ℕ) : ℝ) +
          ‖(c k).1.tree.contourFunction‖ / (2 * ((φ k + 1 : ℕ) : ℝ)) := by
      simpa [A, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h1
    have h2 := hK k hk
    linarith
  have hlim : ∀ u : I, Tendsto (fun k => G k u) atTop
      (𝓝 (h (z u - ⨅ r : I, z r))) := by
    intro u
    have hlab : Tendsto (fun k => (c k).1.scaledLabels
        (A k (cellIndex (φ k + 2) u))) atTop (𝓝 (z u)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h1 : Tendsto (fun k => dist ((c k).1.scaledLabels) z) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hz
      have h2 : Tendsto (fun k => dist (z (A k (cellIndex (φ k + 2) u))) (z u))
          atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp ((z.continuous.tendsto u).comp (hcoord u))
      have h3 := h1.add h2
      simp only [add_zero] at h3
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h3
      calc dist ((c k).1.scaledLabels (A k (cellIndex (φ k + 2) u))) (z u)
          ≤ dist ((c k).1.scaledLabels (A k (cellIndex (φ k + 2) u)))
              (z (A k (cellIndex (φ k + 2) u))) +
            dist (z (A k (cellIndex (φ k + 2) u))) (z u) := dist_triangle _ _ _
        _ ≤ dist ((c k).1.scaledLabels) z +
            dist (z (A k (cellIndex (φ k + 2) u))) (z u) := by
            have hdist := ContinuousMap.dist_apply_le_dist
              (f := (c k).1.scaledLabels) (g := z) (A k (cellIndex (φ k + 2) u))
            linarith
    have hinf : Tendsto (fun k => (⨅ r : I, (c k).1.scaledLabels r))
        atTop (𝓝 (⨅ r : I, z r)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h1 : Tendsto (fun k => dist ((c k).1.scaledLabels) z) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hz
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h1
      rw [Real.dist_eq]
      exact abs_iInf_sub_iInf_le_dist ((c k).1.scaledLabels) z
    have hscale := tendsto_triangulationScale_zero.comp hφ.tendsto_atTop
    have harg := (hlab.sub hinf).add hscale
    simp only [add_zero] at harg
    exact (h.continuous.tendsto (z u - ⨅ r : I, z r)).comp harg
  have hconv : Tendsto (fun k => ∫ u : I, G k u ∂volume) atTop
      (𝓝 (∫ u : I, h (z u - ⨅ r : I, z r))) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := G) (f := fun u => h (z u - ⨅ r : I, z r)) (bound := fun _ => ‖h‖)
      hG_meas (integrable_const ‖h‖) hG_bound (Eventually.of_forall hlim)
  have hprod : Tendsto (fun k => ((φ k + 2 : ℕ) : ℝ) / ((φ k + 3 : ℕ) : ℝ))
      atTop (𝓝 1) := by
    have hden : Tendsto (fun k => φ k + 3) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_add_right (φ k) 3) hφ.tendsto_atTop
    have h1 : Tendsto (fun k => (1 : ℝ) - 1 / ((φ k + 3 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hden)
    simp only [sub_zero] at h1
    refine h1.congr fun k => ?_
    have hcast : ((φ k + 2 : ℕ) : ℝ) = ((φ k + 3 : ℕ) : ℝ) - 1 := by
      have h : φ k + 2 + 1 = φ k + 3 := by omega
      have h' := congrArg (fun m : ℕ => (m : ℝ)) h
      push_cast at h' ⊢
      linarith
    rw [hcast]
    have hne : ((φ k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hbase : Tendsto (fun k => h 0 / ((φ k + 3 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hden : Tendsto (fun k => φ k + 3) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_add_right (φ k) 3) hφ.tendsto_atTop
    exact (tendsto_const_div_atTop_nhds_zero_nat (h 0)).comp hden
  have hmain : Tendsto (fun k => onePoint (triangulationScale (φ k + 3)) h
      ((Φ (φ k)).map (c k))) atTop (𝓝 (∫ u : I, h (z u - ⨅ r : I, z r))) := by
    have hsum : Tendsto (fun k => h 0 / ((φ k + 3 : ℕ) : ℝ) +
        (((φ k + 2 : ℕ) : ℝ) / ((φ k + 3 : ℕ) : ℝ)) * ∫ u : I, G k u ∂volume)
        atTop (𝓝 (0 + 1 * ∫ u : I, h (z u - ⨅ r : I, z r))) :=
      hbase.add (hprod.mul hconv)
    have hone' : (fun k => onePoint (triangulationScale (φ k + 3)) h ((Φ (φ k)).map (c k))) =
        fun k => h 0 / ((φ k + 3 : ℕ) : ℝ) +
          (((φ k + 2 : ℕ) : ℝ) / ((φ k + 3 : ℕ) : ℝ)) * ∫ u : I, G k u ∂volume := by
      funext k
      exact hone k
    rw [hone']
    simpa using hsum
  have hFubini : (∫ p : I × I, h (z p.1 - ⨅ r : I, z r)) =
      ∫ u : I, h (z u - ⨅ r : I, z r) := by
    rw [MeasureTheory.Measure.volume_eq_prod]
    have hz_meas : Measurable (fun u : I => z u - ⨅ r : I, z r) :=
      z.continuous.measurable.sub measurable_const
    have hcomp : Measurable (fun p : I × I => z p.1 - ⨅ r : I, z r) :=
      hz_meas.comp measurable_fst
    have hint : Integrable (fun p : I × I => h (z p.1 - ⨅ r : I, z r))
        (volume.prod volume) :=
      Integrable.of_bound (h.continuous.measurable.comp hcomp).aestronglyMeasurable ‖h‖
        (Eventually.of_forall fun p => by
          simpa [Real.norm_eq_abs] using h.norm_coe_le_norm (z p.1 - ⨅ r : I, z r))
    rw [MeasureTheory.integral_prod (fun p : I × I => h (z p.1 - ⨅ r : I, z r)) hint]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    change (∫ _y : I, h (z u - ⨅ r : I, z r) ∂volume) = h (z u - ⨅ r : I, z r)
    rw [integral_const, probReal_univ, one_smul]
  rw [hFubini]
  exact hmain


end Limits

end BrownianMap

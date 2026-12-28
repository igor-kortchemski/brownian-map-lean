/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.DecoratedLaw
public import BrownianMap.Triangulations.CycleLemma
import BrownianMap.Triangulations.UniformFacts

import all BGW.RandomMaps.LabelledMobileAuxBase

/-!
# The number of groups of a vertex and of a tree
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-! ### Private helpers -/

/-- The number of children in one group. -/
private def groupChildCount (grp : Bool × GroupTree) : ℕ :=
  (groupIncrements grp).length

/-- A power of the number of children of a list of groups factors over its groups. -/
private lemma pow_length_increments_eq_prod (gs : List (Bool × GroupTree)) (a : ℝ≥0∞) :
    a ^ (increments gs).length = (gs.map fun grp => a ^ groupChildCount grp).prod := by
  induction gs with
  | nil => simp [increments]
  | cons grp rest ih =>
    rw [show increments (grp :: rest) = groupIncrements grp ++ increments rest by rfl,
      List.length_append, pow_add, ih, List.map_cons, List.prod_cons, groupChildCount]

/-- One decoration with `k` children has mass `12^{-k} / √3` under the mixture. -/
private lemma triangulationOffspring_mul_inv_card_decoration (k : ℕ) :
    triangulationOffspring k * (Nat.card (Decoration k) : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal ((1 : ℝ) / √3) * ((12 : ℝ≥0∞)⁻¹) ^ k := by
  have hchoose : (0 : ℝ) < ((2 * k).choose k : ℝ) := by
    exact_mod_cast Nat.centralBinom_pos k
  have hcard_pos : (0 : ℝ) < ((2 ^ k * (2 * k).choose k : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (pow_pos (by norm_num) k) (Nat.centralBinom_pos k)
  have hsqrt : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h12 : (12 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((1 : ℝ) / 12) := by
    rw [show (1 : ℝ) / 12 = (12 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hpow : ((1 / 6 : ℝ) ^ k) / (2 : ℝ) ^ k = (1 / 12 : ℝ) ^ k := by
    rw [← div_pow]
    norm_num
  rw [triangulationOffspring_apply, card_decoration, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hcard_pos, ← ENNReal.ofReal_mul (by positivity)]
  rw [h12, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 12),
    ← ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  push_cast
  calc
    ((2 * k).choose k * (1 / 6) ^ k / √3) * (((2 : ℝ) ^ k) * ((2 * k).choose k : ℝ))⁻¹
        = (1 / √3) * (((1 / 6 : ℝ) ^ k) / (2 : ℝ) ^ k) := by
          have h2k : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
          have hbinom : ((2 * k).choose k : ℝ) ≠ 0 := hchoose.ne'
          field_simp [hsqrt.ne', hbinom, h2k]
    _ = (1 / √3) * (1 / 12) ^ k := by rw [hpow]

/-- The number of groups of a vertex with `k` children and uniform decoration. -/
private noncomputable def vertexGroupLaw (k : ℕ) : PMF ℕ :=
  ((uniformLaw (Decoration k) : Measure (Decoration k)).toPMF).map fun δ => δ.1.length

/-- The total weight `12^{-leaves}` of one group. -/
private noncomputable def groupWeightSum : ℝ≥0∞ :=
  ∑' grp : Bool × GroupTree, (12 : ℝ≥0∞)⁻¹ ^ groupChildCount grp

/-- The coefficient `1 / √3`. -/
private noncomputable def groupLawCoeff : ℝ≥0∞ :=
  ENNReal.ofReal ((1 : ℝ) / √3)

/-- Splitting a tuple of length `n + 1` into its first entry and the rest. -/
private noncomputable def finConsEquiv (α : Type*) (n : ℕ) :
    (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun x := (x 0, fun i => x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := by
    rcases p with ⟨a, x⟩
    simp

/-- The sum of a product over a finite tuple factors as a product of sums. -/
private lemma tsum_fun_fin_prod {α : Type*} {N : ℕ} (f : Fin N → α → ℝ≥0∞) :
    (∑' x : Fin N → α, ∏ i, f i (x i)) = ∏ i, ∑' a, f i a := by
  induction N with
  | zero =>
    let a : Fin 0 → α := fun i => i.elim0
    rw [tsum_eq_single a]
    · simp
    · intro b hb
      exact absurd (Subsingleton.elim b a) hb
  | succ n ih =>
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) := finConsEquiv α n
    have h1 : (∑' x : Fin (n + 1) → α, ∏ i, f i (x i)) =
        ∑' x : Fin (n + 1) → α,
          (fun p : α × (Fin n → α) =>
            f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) (e x) := by
      refine tsum_congr fun x => ?_
      rw [Fin.prod_univ_succ]
      rfl
    have h2 : (∑' x : Fin (n + 1) → α,
          (fun p : α × (Fin n → α) =>
            f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)) (e x)) =
        ∑' p : α × (Fin n → α), f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) :=
      e.tsum_eq (fun p : α × (Fin n → α) =>
        f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i))
    rw [h1, h2]
    calc
      (∑' p : α × (Fin n → α), f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i))
          = ∑' a : α, ∑' y : Fin n → α, f 0 a * ∏ i, f i.succ (y i) := by
            rw [ENNReal.tsum_prod']
      _ = ∑' a : α, f 0 a * (∑' y : Fin n → α, ∏ i, f i.succ (y i)) := by
            refine tsum_congr fun a => ?_
            rw [ENNReal.tsum_mul_left]
      _ = (∑' a : α, f 0 a) * (∑' y : Fin n → α, ∏ i, f i.succ (y i)) := by
            rw [ENNReal.tsum_mul_right]
      _ = (∑' a : α, f 0 a) * (∏ i : Fin n, ∑' k, f i.succ k) := by
            rw [ih (fun i : Fin n => f i.succ)]
      _ = ∏ i : Fin (n + 1), ∑' k, f i k := by
            rw [Fin.prod_univ_succ]

/-- Lists of a fixed length as tuples. -/
private noncomputable def listLengthEquiv (α : Type*) (g : ℕ) :
    {gs : List α // gs.length = g} ≃ (Fin g → α) where
  toFun gs i := gs.1.get ⟨i.1, by rw [gs.2]; exact i.2⟩
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv p := by
    obtain ⟨gs, hgs⟩ := p
    apply Subtype.ext
    apply List.ext_getElem
    · simp [hgs]
    · intro i hi hi'
      simp
  right_inv f := by
    funext i
    simp

/-- A product over all lists of a given length factors as the length-th power of the sum. -/
private lemma tsum_list_prod_length (w : Bool × GroupTree → ℝ≥0∞) (g : ℕ) :
    (∑' gs : List (Bool × GroupTree), if gs.length = g then (gs.map w).prod else 0) =
      (∑' grp : Bool × GroupTree, w grp) ^ g := by
  have hind : (∑' gs : List (Bool × GroupTree),
        if gs.length = g then (gs.map w).prod else 0) =
      ∑' gs, Set.indicator {gs : List (Bool × GroupTree) | gs.length = g}
        (fun gs => (gs.map w).prod) gs := by
    refine tsum_congr fun gs => ?_
    by_cases h : gs.length = g <;> simp [Set.indicator, h]
  rw [hind, ← tsum_subtype _ _]
  change (∑' x : {gs : List (Bool × GroupTree) // gs.length = g},
      (x.1.map w).prod) = (∑' grp : Bool × GroupTree, w grp) ^ g
  let e := listLengthEquiv (Bool × GroupTree) g
  let F : (Fin g → Bool × GroupTree) → ℝ≥0∞ :=
    fun u => ((List.ofFn u).map w).prod
  have hterm : ∀ x : {gs : List (Bool × GroupTree) // gs.length = g},
      (x.1.map w).prod = F (e x) := by
    intro x
    have hx : List.ofFn (e x) = x.1 := congrArg Subtype.val (e.left_inv x)
    simp only [F, hx]
  have hsum : (∑' x : {gs : List (Bool × GroupTree) // gs.length = g},
        (x.1.map w).prod) =
      ∑' u : Fin g → Bool × GroupTree, F u := by
    rw [tsum_congr hterm]
    exact e.tsum_eq F
  rw [hsum]
  have hprod : ∀ u : Fin g → Bool × GroupTree,
      F u = ∏ i, w (u i) := by
    intro u
    dsimp only [F]
    rw [List.map_ofFn, Fin.prod_ofFn]
    rfl
  simp_rw [hprod]
  rw [tsum_fun_fin_prod (fun (_ : Fin g) grp => w grp)]
  simp [Finset.prod_const]

/-- Lists of groups are the disjoint union of the decorations by child count. -/
private noncomputable def sigmaDecorationEquiv :
    (Σ k : ℕ, Decoration k) ≃ List (Bool × GroupTree) where
  toFun p := p.2.1
  invFun gs := ⟨(increments gs).length, ⟨gs, rfl⟩⟩
  left_inv p := by
    obtain ⟨k, ⟨gs, h⟩⟩ := p
    subst h
    rfl
  right_inv gs := rfl

/-- Sums over a decoration and its child count are sums over lists of groups. -/
private lemma tsum_sigmaDecoration (f : (Σ k : ℕ, Decoration k) → ℝ≥0∞) :
    (∑' k : ℕ, ∑' δ : Decoration k, f ⟨k, δ⟩) =
      ∑' gs : List (Bool × GroupTree), f (sigmaDecorationEquiv.symm gs) := by
  have h1 : (∑' k : ℕ, ∑' δ : Decoration k, f ⟨k, δ⟩) =
      ∑' p : Σ k : ℕ, Decoration k, f p :=
    (ENNReal.tsum_sigma' (f := f)).symm
  exact h1.trans (sigmaDecorationEquiv.symm.tsum_eq f).symm

/-- The law of the number of groups of a vertex whose number of children has the offspring law and
whose decoration is uniform. -/
noncomputable def groupLaw : PMF ℕ :=
  triangulationOffspring.bind fun k =>
    (uniformLaw (Decoration k) : Measure (Decoration k)).toPMF.map fun δ => δ.1.length

private lemma groupLaw_eq_bind :
    groupLaw = triangulationOffspring.bind vertexGroupLaw := rfl

private lemma vertexGroupLaw_apply (k g : ℕ) :
    vertexGroupLaw k g =
      ∑' δ : Decoration k,
        if g = δ.1.length then (Nat.card (Decoration k) : ℝ≥0∞)⁻¹ else 0 := by
  rw [vertexGroupLaw, PMF.map_apply]
  refine tsum_congr fun δ => ?_
  rw [Measure.toPMF_apply, uniformLaw_atom_eq_inv_card]
  by_cases h : g = δ.1.length <;> simp [h]

/-- The atom of `groupLaw` is `u^g / √3`, where `u` is the total weight of one group. -/
private lemma groupLaw_apply_eq_coeff_mul_pow (g : ℕ) :
    groupLaw g = groupLawCoeff * groupWeightSum ^ g := by
  let f : (Σ k : ℕ, Decoration k) → ℝ≥0∞ := fun p =>
    triangulationOffspring p.1 *
      (if g = p.2.1.length then (Nat.card (Decoration p.1) : ℝ≥0∞)⁻¹ else 0)
  have h1 : groupLaw g = ∑' p : Σ k : ℕ, Decoration k, f p := by
    rw [groupLaw_eq_bind, PMF.bind_apply]
    simp_rw [vertexGroupLaw_apply]
    have hL : (∑' k : ℕ, triangulationOffspring k *
          ∑' δ : Decoration k,
            (if g = δ.1.length then (Nat.card (Decoration k) : ℝ≥0∞)⁻¹ else 0)) =
        ∑' k : ℕ, ∑' δ : Decoration k, f ⟨k, δ⟩ := by
      refine tsum_congr fun k => ?_
      rw [← ENNReal.tsum_mul_left]
    rw [hL]
    exact (ENNReal.tsum_sigma' (f := f)).symm
  have h2 : groupLaw g = ∑' gs : List (Bool × GroupTree),
      f (sigmaDecorationEquiv.symm gs) := by
    refine h1.trans ?_
    exact (ENNReal.tsum_sigma' (f := f)).trans (tsum_sigmaDecoration f)
  rw [h2]
  have hterm : ∀ gs : List (Bool × GroupTree),
      f (sigmaDecorationEquiv.symm gs) = if gs.length = g then
        groupLawCoeff *
          (gs.map fun grp => (12 : ℝ≥0∞)⁻¹ ^ groupChildCount grp).prod else 0 := by
    intro gs
    change triangulationOffspring (increments gs).length *
      (if g = gs.length then
        (Nat.card (Decoration (increments gs).length) : ℝ≥0∞)⁻¹ else 0) =
      if gs.length = g then
        groupLawCoeff *
          (gs.map fun grp => (12 : ℝ≥0∞)⁻¹ ^ groupChildCount grp).prod else 0
    rw [mul_ite, mul_zero, triangulationOffspring_mul_inv_card_decoration,
      pow_length_increments_eq_prod]
    by_cases h : gs.length = g
    · simp [h, groupLawCoeff]
    · have h' : ¬ g = gs.length := fun hh => h hh.symm
      simp [h, h']
  simp_rw [hterm]
  rw [show (∑' gs : List (Bool × GroupTree), if gs.length = g then
        groupLawCoeff *
          (gs.map fun grp => (12 : ℝ≥0∞)⁻¹ ^ groupChildCount grp).prod else 0) =
      groupLawCoeff * ∑' gs : List (Bool × GroupTree), if gs.length = g then
        (gs.map fun grp => (12 : ℝ≥0∞)⁻¹ ^ groupChildCount grp).prod else 0 by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun gs => ?_
    by_cases h : gs.length = g <;> simp [h]]
  rw [tsum_list_prod_length (fun grp => (12 : ℝ≥0∞)⁻¹ ^ groupChildCount grp) g]
  rfl

/-- The total weight of one group is `1 - 1 / √3`. -/
private lemma groupWeightSum_eq : groupWeightSum = ENNReal.ofReal (1 - 1 / √3) := by
  have hc0 : groupLawCoeff ≠ 0 := by
    rw [groupLawCoeff, ENNReal.ofReal_ne_zero_iff]
    positivity
  have hctop : groupLawCoeff ≠ ⊤ := by
    simp [groupLawCoeff]
  have hsum : groupLawCoeff * (1 - groupWeightSum)⁻¹ = 1 := by
    have h := PMF.tsum_coe groupLaw
    rw [tsum_congr (fun g => groupLaw_apply_eq_coeff_mul_pow g),
      ENNReal.tsum_mul_left, ENNReal.tsum_geometric] at h
    exact h
  have h1sub : 1 - groupWeightSum = groupLawCoeff := by
    have h := congrArg (fun x => groupLawCoeff⁻¹ * x) hsum
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul, mul_one] at h
    rw [← inv_inj]
    exact h
  have hSle : groupWeightSum ≤ 1 := by
    by_contra hle
    have hgt : 1 < groupWeightSum := lt_of_not_ge hle
    have hzero : 1 - groupWeightSum = 0 := tsub_eq_zero_of_le hgt.le
    rw [hzero] at hsum
    have htop : groupLawCoeff * (0 : ℝ≥0∞)⁻¹ = ⊤ := by
      simp [hc0]
    rw [htop] at hsum
    exact ENNReal.top_ne_one hsum
  have hone : (1 : ℝ≥0∞) = groupWeightSum + groupLawCoeff := by
    rw [← h1sub, add_comm]
    exact (tsub_add_cancel_of_le hSle).symm
  have hS : groupWeightSum = 1 - groupLawCoeff := by
    exact (ENNReal.sub_eq_of_eq_add hctop hone).symm
  rw [hS, groupLawCoeff, ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]

/-- The number of groups is geometric. -/
theorem groupLaw_apply (g : ℕ) :
    groupLaw g = ENNReal.ofReal ((1 - 1 / √3) ^ g / √3) := by
  have hpos3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hone_le : (1 : ℝ) ≤ √3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hu_nonneg : (0 : ℝ) ≤ 1 - 1 / √3 := by
    have hle : (1 : ℝ) / √3 ≤ 1 := (div_le_one hpos3).mpr hone_le
    linarith
  have hinv_nonneg : (0 : ℝ) ≤ 1 / √3 := by positivity
  rw [groupLaw_apply_eq_coeff_mul_pow, groupWeightSum_eq]
  rw [groupLawCoeff, ← ENNReal.ofReal_pow hu_nonneg]
  rw [← ENNReal.ofReal_mul hinv_nonneg]
  have hrhs_nonneg : (0 : ℝ) ≤ (1 - 1 / √3) ^ g / √3 :=
    div_nonneg (pow_nonneg hu_nonneg g) hpos3.le
  rw [ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hinv_nonneg (pow_nonneg hu_nonneg g))
    hrhs_nonneg]
  rw [div_eq_mul_inv]
  ring


/-! ### Private helpers for the tree group count -/

/-- The outdegree of the vertex at a DFS index is the corresponding entry of `t.degrees`. -/
private lemma outdegree_dfsEquiv_eq_get (t : PlaneTree) (i : Fin t.degrees.length) :
    outdegree (t.dfsEquiv ((finCongr (length_degrees t)) i)) = t.degrees.get i := by
  have hi : i.1 < t.size := by
    rw [← length_degrees t]
    exact i.2
  have h := congrArg (fun l : List ℕ => l[i.1]?) (ofFn_outdegree t)
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi),
    List.getElem?_eq_getElem i.2, List.getElem_ofFn] at h
  simp only [Option.some.injEq] at h
  rw [show (finCongr (length_degrees t)) i = (⟨i.1, hi⟩ : Fin t.size) by
    apply Fin.ext
    rfl]
  simpa [List.get] using h

/-- The number of groups of a decorated tree is the sum of the groups of its vertices. -/
private lemma groupCount_decoratedTreeOf {m : ℕ} (t : PlaneTreeWithEdges m)
    (δ : ∀ u : t.1.Vertex, Decoration (outdegree u)) :
    (decoratedTreeOf t δ).groupCount = ∑ u : t.1.Vertex, (δ u).1.length := by
  rw [DecoratedTree.groupCount, finsum_eq_sum_of_fintype]
  rfl

/-- The law of the number of groups of a vertex is the pushforward of its uniform decoration law. -/
private lemma vertexGroupLaw_toMeasure (k : ℕ) :
    (vertexGroupLaw k).toMeasure =
      (uniformLaw (Decoration k) : Measure (Decoration k)).map fun δ => δ.1.length := by
  change (((uniformLaw (Decoration k) : Measure (Decoration k)).toPMF).map
    (fun δ : Decoration k => δ.1.length)).toMeasure = _
  rw [← PMF.toMeasure_map
    (p := (uniformLaw (Decoration k) : Measure (Decoration k)).toPMF)
    (f := fun δ : Decoration k => δ.1.length) (Measurable.of_discrete)]
  congr 1
  exact Measure.toPMF_toMeasure _

/-- Given the tree, the group count is a sum of independent group counts of the vertices. -/
private lemma decorationLaw_groupCount_mass {m : ℕ} (t : PlaneTreeWithEdges m) (A : Set ℕ) :
    (decorationLaw t.1 : Measure (∀ u : t.1.Vertex, Decoration (outdegree u)))
        {δ | (∑ u : t.1.Vertex, (δ u).1.length) ∈ A} =
      (Measure.pi fun u : t.1.Vertex => (vertexGroupLaw (outdegree u)).toMeasure)
        {y : t.1.Vertex → ℕ | ∑ u, y u ∈ A} := by
  let f : (∀ u : t.1.Vertex, Decoration (outdegree u)) → (t.1.Vertex → ℕ) :=
    fun δ u => (δ u).1.length
  have hdec : (decorationLaw t.1 : Measure (∀ u : t.1.Vertex, Decoration (outdegree u))) =
      Measure.pi (fun u : t.1.Vertex =>
        (uniformLaw (Decoration (outdegree u)) : Measure (Decoration (outdegree u)))) := rfl
  have hmap : (Measure.pi (fun u : t.1.Vertex =>
        (uniformLaw (Decoration (outdegree u)) : Measure (Decoration (outdegree u))))).map f =
      Measure.pi fun u : t.1.Vertex => (vertexGroupLaw (outdegree u)).toMeasure := by
    have h := Measure.pi_map_pi
      (μ := fun u : t.1.Vertex =>
        (uniformLaw (Decoration (outdegree u)) : Measure (Decoration (outdegree u))))
      (f := fun u (δ : Decoration (outdegree u)) => δ.1.length)
      (hf := fun _ => (Measurable.of_discrete).aemeasurable)
    rw [h]
    congr 1
    funext u
    exact (vertexGroupLaw_toMeasure (outdegree u)).symm
  rw [hdec, ← hmap, Measure.map_apply (Measurable.of_discrete) (Set.to_countable _).measurableSet]
  rfl

/-- An integral over the plane-tree law of size `m + 1` is an integral over the exact law. -/
private lemma lintegral_planeTreeLaw_eq_exactPlaneTreeLaw (m : ℕ) (F : PlaneTree → ℝ≥0∞) :
    (∫⁻ t : PlaneTreeWithEdges m, F t.1 ∂(planeTreeLaw m : Measure (PlaneTreeWithEdges m))) =
      ∫⁻ t : PlaneTree, F t ∂(exactPlaneTreeLaw triangulationOffspring (m + 1)) := by
  have hmap : (exactPlaneTreeLaw triangulationOffspring (m + 1) : Measure PlaneTree) =
      (planeTreeLaw m : Measure (PlaneTreeWithEdges m)).map Subtype.val := by
    rw [← planeTreeLaw_map_val m]
    rfl
  rw [hmap, lintegral_map (Measurable.of_discrete) (Measurable.of_discrete)]

/-- The probability that a degree list produces a total group count in `A`. -/
private noncomputable def groupCountListLaw (A : Set ℕ) (l : List ℕ) : ℝ≥0∞ :=
  (Measure.pi fun i : Fin l.length => (vertexGroupLaw (l.get i)).toMeasure)
    {x : Fin l.length → ℕ | ∑ i, x i ∈ A}

/-- Renaming the coordinates of a product measure preserves the distribution of their sum. -/
private lemma pi_sum_event_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (ν : ι' → Measure ℕ) [∀ i, SigmaFinite (ν i)] (e : ι ≃ ι') (A : Set ℕ) :
    (Measure.pi ν) {v : ι' → ℕ | ∑ u, v u ∈ A} =
      (Measure.pi fun i => ν (e i)) {v : ι → ℕ | ∑ i, v i ∈ A} := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι' => ℕ) e
  have hs (v : ι → ℕ) : ∑ u : ι', E v u = ∑ i : ι, v i := by
    simpa only [E, MeasurableEquiv.piCongrLeft_apply_apply] using
      (e.sum_comp (fun u : ι' => E v u)).symm
  rw [← Measure.pi_map_piCongrLeft e ν,
    Measure.map_apply E.measurable (Set.to_countable _).measurableSet]
  congr 1
  ext v
  change (∑ u : ι', E v u ∈ A) ↔ (∑ i : ι, v i ∈ A)
  rw [hs]

/-- The group count of a tree has the law of the group counts read from its degrees. -/
private lemma groupCountListLaw_degrees (A : Set ℕ) (t : PlaneTree) :
    (Measure.pi fun u : t.Vertex => (vertexGroupLaw (outdegree u)).toMeasure)
        {y : t.Vertex → ℕ | ∑ u, y u ∈ A} =
      groupCountListLaw A t.degrees := by
  let e : Fin t.degrees.length ≃ t.Vertex :=
    (finCongr (length_degrees t)).trans t.dfsEquiv
  have h := pi_sum_event_equiv
    (fun u : t.Vertex => (vertexGroupLaw (outdegree u)).toMeasure) e A
  rw [h]
  unfold groupCountListLaw
  have hpi : (fun i : Fin t.degrees.length =>
        (vertexGroupLaw (outdegree (e i))).toMeasure) =
      fun i : Fin t.degrees.length =>
        (vertexGroupLaw (t.degrees.get i)).toMeasure := by
    funext i
    rw [show outdegree (e i) = t.degrees.get i from
      outdegree_dfsEquiv_eq_get t i]
  rw [hpi]

/-- The probability that degrees produce a group count in `A` is unchanged by rotation. -/
private lemma groupCountListLaw_rotate (A : Set ℕ) (l : List ℕ) (k : ℕ) :
    groupCountListLaw A (l.rotate k) = groupCountListLaw A l := by
  by_cases hlen : l.length = 0
  · have hl : l = [] := List.eq_nil_of_length_eq_zero hlen
    subst hl
    rfl
  · have hn : 0 < l.length := Nat.pos_of_ne_zero hlen
    let kf : Fin l.length := ⟨k % l.length, Nat.mod_lt _ hn⟩
    let e : Fin (l.rotate k).length ≃ Fin l.length :=
      (finCongr (List.length_rotate l k)).trans (finCycle kf)
    have hget : ∀ i : Fin (l.rotate k).length, (l.rotate k).get i = l.get (e i) := by
      intro i
      rw [List.get_rotate]
      congr 1
      apply Fin.ext
      simp only [e, kf]
      exact (Nat.add_mod_mod i.1 k l.length).symm
    let ν : Fin l.length → Measure ℕ := fun j => (vertexGroupLaw (l.get j)).toMeasure
    have h := pi_sum_event_equiv ν e A
    have hfun : (fun i : Fin (l.rotate k).length => ν (e i)) =
        fun i : Fin (l.rotate k).length =>
          (vertexGroupLaw ((l.rotate k).get i)).toMeasure := by
      funext i
      dsimp only [ν]
      rw [← hget i]
    unfold groupCountListLaw
    rw [congrArg Measure.pi hfun.symm]
    exact h.symm

/-- The group count of a vector of degrees is the product measure evaluated on its sum. -/
private lemma groupCountListLaw_ofFn (A : Set ℕ) {N : ℕ} (x : Fin N → ℕ) :
    groupCountListLaw A (List.ofFn x) =
      (Measure.pi fun i : Fin N => (vertexGroupLaw (x i)).toMeasure)
        {y : Fin N → ℕ | ∑ i, y i ∈ A} := by
  let e : Fin (List.ofFn x).length ≃ Fin N := finCongr (List.length_ofFn (f := x))
  have h := pi_sum_event_equiv
    (fun i : Fin N => (vertexGroupLaw (x i)).toMeasure) e A
  unfold groupCountListLaw
  have hfun : (fun i : Fin (List.ofFn x).length =>
        (vertexGroupLaw (x (e i))).toMeasure) =
      fun i : Fin (List.ofFn x).length =>
        (vertexGroupLaw ((List.ofFn x).get i)).toMeasure := by
    funext i
    congr 1
    rw [List.get_ofFn]
    congr 1
  rw [congrArg Measure.pi hfun.symm]
  exact h.symm

/-- The uniform decorated tree law, restricted to a group-count event, as an integral over the
plane-tree law. -/
private lemma uniformLaw_groupCount_eq_lintegral_planeTreeLaw (m : ℕ) (A : Set ℕ) :
    (uniformLaw (DecoratedTree (m + 1)) : Measure (DecoratedTree (m + 1)))
        {T | T.groupCount ∈ A} =
      ∫⁻ t : PlaneTreeWithEdges m,
        (Measure.pi fun u : t.1.Vertex => (vertexGroupLaw (outdegree u)).toMeasure)
          {y | ∑ u, y u ∈ A} ∂(planeTreeLaw m : Measure (PlaneTreeWithEdges m)) := by
  have hmeas : AEMeasurable (fun t : PlaneTreeWithEdges m =>
      (decorationLaw t.1 : Measure _).map (decoratedTreeOf t))
      (planeTreeLaw m : Measure (PlaneTreeWithEdges m)) :=
    Measurable.of_discrete.aemeasurable
  rw [uniformLaw_decoratedTree_eq_bind m,
    Measure.bind_apply MeasurableSpace.measurableSet_top hmeas]
  refine lintegral_congr fun t => ?_
  rw [Measure.map_apply (Measurable.of_discrete) MeasurableSpace.measurableSet_top]
  have hpre : (decoratedTreeOf t) ⁻¹'
        {T : DecoratedTree (m + 1) | T.groupCount ∈ A} =
      {δ : ∀ u : t.1.Vertex, Decoration (outdegree u) |
        (∑ u : t.1.Vertex, (δ u).1.length) ∈ A} := by
    ext δ
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, groupCount_decoratedTreeOf]
  rw [hpre, decorationLaw_groupCount_mass t A]

/-- The uniform decorated tree law, restricted to a group-count event, as an integral over the
exact plane-tree law. -/
private lemma uniformLaw_groupCount_eq_lintegral_exactPlaneTreeLaw (m : ℕ) (A : Set ℕ) :
    (uniformLaw (DecoratedTree (m + 1)) : Measure (DecoratedTree (m + 1)))
        {T | T.groupCount ∈ A} =
      ∫⁻ t, groupCountListLaw A t.degrees ∂
        (exactPlaneTreeLaw triangulationOffspring (m + 1) : Measure PlaneTree) := by
  rw [uniformLaw_groupCount_eq_lintegral_planeTreeLaw m A]
  rw [lintegral_planeTreeLaw_eq_exactPlaneTreeLaw m (fun t : PlaneTree =>
    (Measure.pi fun u : t.Vertex => (vertexGroupLaw (outdegree u)).toMeasure)
      {y : t.Vertex → ℕ | ∑ u, y u ∈ A})]
  exact lintegral_congr fun t => groupCountListLaw_degrees A t

/-- The product of mixture laws is the mixture of product laws. -/
private lemma pi_bind_toMeasure_eq_sum {N : ℕ} (μ : PMF ℕ) (H : ℕ → PMF ℕ) :
    (Measure.pi fun _ : Fin N => (μ.bind H).toMeasure) =
      Measure.sum fun x : Fin N → ℕ =>
        (∏ i, μ (x i)) • Measure.pi (fun i => (H (x i)).toMeasure) := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.pi_singleton, Measure.sum_apply _ (measurableSet_singleton y)]
  have hbind (i : Fin N) :
      (μ.bind H).toMeasure ({y i} : Set ℕ) =
        ∑' k, μ k * (H k).toMeasure ({y i} : Set ℕ) :=
    PMF.toMeasure_bind_apply (p := μ) (f := H) (s := ({y i} : Set ℕ))
      (measurableSet_singleton _)
  have hL : (∏ i, (μ.bind H).toMeasure ({y i} : Set ℕ)) =
      ∑' x : Fin N → ℕ, (∏ i, μ (x i)) *
        Measure.pi (fun i => (H (x i)).toMeasure) {y} := by
    calc
      (∏ i, (μ.bind H).toMeasure ({y i} : Set ℕ))
          = ∏ i, ∑' k, μ k * (H k).toMeasure ({y i} : Set ℕ) := by
            simp_rw [hbind]
      _ = ∑' x : Fin N → ℕ, ∏ i, μ (x i) * (H (x i)).toMeasure ({y i} : Set ℕ) := by
            rw [← tsum_fun_fin_prod
              (fun i k => μ k * (H k).toMeasure ({y i} : Set ℕ))]
      _ = ∑' x : Fin N → ℕ, (∏ i, μ (x i)) *
            ∏ i, (H (x i)).toMeasure ({y i} : Set ℕ) := by
            refine tsum_congr fun x => ?_
            exact Finset.prod_mul_distrib
      _ = ∑' x : Fin N → ℕ, (∏ i, μ (x i)) *
            Measure.pi (fun i => (H (x i)).toMeasure) {y} := by
            refine tsum_congr fun x => ?_
            rw [← Measure.pi_singleton]
  rw [hL]
  refine tsum_congr fun x => ?_
  rw [Measure.smul_apply, smul_eq_mul]

/-- The number of groups of a decorated tree is compared with a sum of independent variables. -/
theorem uniformLaw_groupCount_mul_le (m : ℕ) (A : Set ℕ) :
    (uniformLaw (DecoratedTree (m + 1)) : Measure (DecoratedTree (m + 1)))
          {T | T.groupCount ∈ A} *
        ENNReal.ofReal (walkProb triangulationOffspring (m + 1 : ℕ) (-1)) ≤
      (Measure.pi fun _ : Fin (m + 1) => groupLaw.toMeasure) {x | ∑ i, x i ∈ A} := by
  have hN : Admissible triangulationOffspring (m + 1) :=
    isRegularOffspring_triangulationOffspring.admissible (by omega)
  have hcyc := lintegral_degrees_exactPlaneTreeLaw (μ := triangulationOffspring)
    (N := m + 1) hN (groupCountListLaw A) (groupCountListLaw_rotate A)
  rw [uniformLaw_groupCount_eq_lintegral_exactPlaneTreeLaw m A, hcyc,
    lintegral_bridgeSet_eq_tsum (μ := triangulationOffspring) (N := m + 1) (groupCountListLaw A)]
  rw [groupLaw_eq_bind]
  rw [pi_bind_toMeasure_eq_sum (N := m + 1) triangulationOffspring vertexGroupLaw]
  rw [Measure.sum_apply _ (Set.to_countable _).measurableSet]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ countBridges (m + 1)
  · rw [Set.indicator_of_mem hx, Measure.smul_apply, smul_eq_mul]
    have hμ : (∏ i : Fin (m + 1), triangulationOffspring.toMeasure ({x i} : Set ℕ)) =
        ∏ i : Fin (m + 1), triangulationOffspring (x i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      exact PMF.toMeasure_apply_singleton triangulationOffspring (x i)
        (measurableSet_singleton (x i))
    rw [hμ, groupCountListLaw_ofFn A x]
  · rw [Set.indicator_of_notMem hx]
    exact zero_le

end BrownianMap

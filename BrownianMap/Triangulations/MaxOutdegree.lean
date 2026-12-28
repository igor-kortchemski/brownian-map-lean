/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodeDefs
public import BrownianMap.Triangulations.DecoratedLaw
public import BrownianMap.Triangulations.CycleLemma
import BGW.Tree.AttachedForestHeight
import all BGW.RandomMaps.LabelledMobileAuxBase
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Rotate
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# The largest number of children

The largest outdegree of the coding tree has an exponential tail and is negligible with respect to
the rescaled distances.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-! ### Private helpers -/

/-- Every list entry is at most the maximum of the list, with zero as default. -/
private lemma le_foldr_max_iff (l : List ℕ) (x : ℕ) :
    x ≤ l.foldr max 0 ↔ x = 0 ∨ ∃ a ∈ l, x ≤ a := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.foldr, le_max_iff, ih]
    constructor
    · rintro (hxa | h0 | ⟨b, hb, hxb⟩)
      · exact Or.inr ⟨a, by simp, hxa⟩
      · exact Or.inl h0
      · exact Or.inr ⟨b, by simp [hb], hxb⟩
    · rintro (rfl | ⟨b, hb, hxb⟩)
      · exact Or.inl (Nat.zero_le _)
      · rcases List.mem_cons.mp hb with rfl | hbt
        · exact Or.inl hxb
        · exact Or.inr (Or.inr ⟨b, hbt, hxb⟩)

/-- The maximum of a list is invariant under rotation. -/
private lemma foldr_max_rotate (l : List ℕ) (k : ℕ) :
    (l.rotate k).foldr max 0 = l.foldr max 0 :=
  (List.rotate_perm l k).foldr_op_eq

/-- A nonempty `Fin`-indexed list attains its maximum at one of the coordinates. -/
private lemma le_foldr_max_ofFn_iff {N : ℕ} (hN : 1 ≤ N) (ω : Fin N → ℕ) {x : ℕ} :
    x ≤ (List.ofFn ω).foldr max 0 ↔ ∃ i : Fin N, x ≤ ω i := by
  rw [le_foldr_max_iff]
  constructor
  · rintro (rfl | ⟨a, ha, hxa⟩)
    · exact ⟨⟨0, by omega⟩, Nat.zero_le _⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact ⟨i, hxa⟩
  · rintro ⟨i, hi⟩
    exact Or.inr ⟨ω i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩

/-- `N` times the square root of `N` is `N ^ (3 / 2)`. -/
private lemma nat_mul_sqrt_eq_rpow (N : ℕ) :
    (N : ℝ) * Real.sqrt N = (N : ℝ) ^ (3 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    calc (N : ℝ) * Real.sqrt N
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = (N : ℝ) ^ (1 + 1 / 2 : ℝ) := (Real.rpow_add hNpos 1 (1 / 2)).symm
      _ = (N : ℝ) ^ (3 / 2 : ℝ) := by norm_num

theorem outdegree_le_maxOutdegree (t : PlaneTree) (u : t.Vertex) :
    outdegree u ≤ maxOutdegree t := by
  have hmem : outdegree u ∈ t.degrees := by
    rw [← BGW.PlaneTree.map_degreeAt_vertices t]
    refine List.mem_map.mpr ⟨u.1, (BGW.PlaneTree.mem_vertices_iff t u.1).mpr u.2, ?_⟩
    simp only [BGW.PlaneTree.degreeAt, outdegree, fringe_subtree u, Option.map_some,
      Option.getD_some]
  simpa [maxOutdegree] using List.le_max_of_le' 0 hmem le_rfl

/-- For a regular offspring law, the largest outdegree has an exponential tail of order
`N^{3/2} e^{-a x}`. -/
theorem IsRegularOffspring.exists_maxOutdegree_tail {μ : PMF ℕ} (h : IsRegularOffspring μ) :
    ∃ C a : ℝ, 0 < a ∧ ∀ N x : ℕ, 1 ≤ N →
      (exactPlaneTreeLaw μ N : Measure PlaneTree) {t | x ≤ maxOutdegree t} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(a * x))) := by
  obtain ⟨a, ha, hexp⟩ := h.exp_moment
  obtain ⟨c, hc, hwalk⟩ := h.exists_le_walkProb
  let M : ℝ := ∫ k : ℕ, Real.exp (a * (k : ℝ)) ∂μ.toMeasure
  have hM_nonneg : 0 ≤ M := integral_nonneg fun k => (Real.exp_pos _).le
  have hMlin : ENNReal.ofReal M =
      ∫⁻ k : ℕ, ENNReal.ofReal (Real.exp (a * (k : ℝ))) ∂μ.toMeasure :=
    ofReal_integral_eq_lintegral_ofReal hexp (Eventually.of_forall fun k => (Real.exp_pos _).le)
  refine ⟨M / c, a, ha, fun N x hN => ?_⟩
  let A : Set PlaneTree := {t | x ≤ maxOutdegree t}
  let G : List ℕ → ℝ≥0∞ := fun l =>
    Set.indicator {l : List ℕ | x ≤ l.foldr max 0} (1 : List ℕ → ℝ≥0∞) l
  have hGrot : ∀ l k, G (l.rotate k) = G l := by
    intro l k
    dsimp [G]
    by_cases h : x ≤ (l.rotate k).foldr max 0
    · have h' : x ≤ l.foldr max 0 := by rwa [foldr_max_rotate l k] at h
      rw [Set.indicator_of_mem (s := {l : List ℕ | x ≤ l.foldr max 0})
            (a := l.rotate k) h (1 : List ℕ → ℝ≥0∞),
        Set.indicator_of_mem (s := {l : List ℕ | x ≤ l.foldr max 0})
            (a := l) h' (1 : List ℕ → ℝ≥0∞)]
      rfl
    · have h' : ¬ x ≤ l.foldr max 0 := by
        intro hc
        exact h (by rwa [foldr_max_rotate l k])
      rw [Set.indicator_of_notMem (s := {l : List ℕ | x ≤ l.foldr max 0})
            (a := l.rotate k) h (1 : List ℕ → ℝ≥0∞),
        Set.indicator_of_notMem (s := {l : List ℕ | x ≤ l.foldr max 0})
            (a := l) h' (1 : List ℕ → ℝ≥0∞)]
  have hadm : Admissible μ N := h.admissible hN
  have hlint : (∫⁻ t, G t.degrees ∂(exactPlaneTreeLaw μ N : Measure PlaneTree)) =
      (exactPlaneTreeLaw μ N : Measure PlaneTree) A := by
    rw [← lintegral_indicator_one (s := A) MeasurableSet.of_discrete]
    refine lintegral_congr fun t => ?_
    dsimp [G, A, maxOutdegree]
    by_cases hx : x ≤ t.degrees.foldr max 0
    · rw [Set.indicator_of_mem (s := {l : List ℕ | x ≤ l.foldr max 0})
            (a := t.degrees) hx (1 : List ℕ → ℝ≥0∞),
        Set.indicator_of_mem (s := {t : PlaneTree | x ≤ t.degrees.foldr max 0})
            (a := t) hx (1 : PlaneTree → ℝ≥0∞)]
      rfl
    · rw [Set.indicator_of_notMem (s := {l : List ℕ | x ≤ l.foldr max 0})
            (a := t.degrees) hx (1 : List ℕ → ℝ≥0∞),
        Set.indicator_of_notMem (s := {t : PlaneTree | x ≤ t.degrees.foldr max 0})
            (a := t) hx (1 : PlaneTree → ℝ≥0∞)]
  have hcycle := lintegral_degrees_exactPlaneTreeLaw hadm G hGrot
  rw [hlint] at hcycle
  let pi : Measure (Fin N → ℕ) := Measure.pi fun _ : Fin N => μ.toMeasure
  have hG_le_sum : ∀ ω : Fin N → ℕ,
      G (List.ofFn ω) ≤ ∑ i : Fin N,
        Set.indicator {ω : Fin N → ℕ | x ≤ ω i} (1 : (Fin N → ℕ) → ℝ≥0∞) ω := by
    intro ω
    by_cases hω : x ≤ (List.ofFn ω).foldr max 0
    · obtain ⟨i, hi⟩ := (le_foldr_max_ofFn_iff hN ω).mp hω
      have hG1 : G (List.ofFn ω) = 1 := by
        dsimp [G]
        rw [Set.indicator_of_mem (s := {l : List ℕ | x ≤ l.foldr max 0})
          (a := List.ofFn ω) hω (1 : List ℕ → ℝ≥0∞)]
        rfl
      have hterm : Set.indicator {ω : Fin N → ℕ | x ≤ ω i}
          (1 : (Fin N → ℕ) → ℝ≥0∞) ω = 1 := by
        rw [Set.indicator_of_mem (s := {ω : Fin N → ℕ | x ≤ ω i})
          (a := ω) hi (1 : (Fin N → ℕ) → ℝ≥0∞)]
        rfl
      rw [hG1, ← hterm]
      refine Finset.single_le_sum
        (f := fun j : Fin N => Set.indicator {ω : Fin N → ℕ | x ≤ ω j}
          (1 : (Fin N → ℕ) → ℝ≥0∞) ω)
        (fun j _ => zero_le) (Finset.mem_univ i)
    · have hG0 : G (List.ofFn ω) = 0 := by
        dsimp [G]
        rw [Set.indicator_of_notMem (s := {l : List ℕ | x ≤ l.foldr max 0})
          (a := List.ofFn ω) hω (1 : List ℕ → ℝ≥0∞)]
      rw [hG0]
      exact zero_le
  have hterm (i : Fin N) :
      ∫⁻ ω : Fin N → ℕ, Set.indicator {ω : Fin N → ℕ | x ≤ ω i}
        (1 : (Fin N → ℕ) → ℝ≥0∞) ω ∂pi = μ.toMeasure {k : ℕ | x ≤ k} := by
    have hmeas : MeasurableSet {ω : Fin N → ℕ | x ≤ ω i} := MeasurableSet.of_discrete
    rw [lintegral_indicator_one hmeas]
    have hmp : MeasurePreserving (Function.eval i) pi μ.toMeasure :=
      measurePreserving_eval (μ := fun _ : Fin N => μ.toMeasure) i
    exact hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet
  have hpi_le : ∫⁻ ω : Fin N → ℕ, G (List.ofFn ω) ∂pi ≤
      (N : ℝ≥0∞) * μ.toMeasure {k : ℕ | x ≤ k} := by
    calc ∫⁻ ω : Fin N → ℕ, G (List.ofFn ω) ∂pi
        ≤ ∫⁻ ω : Fin N → ℕ, (∑ i : Fin N,
            Set.indicator {ω : Fin N → ℕ | x ≤ ω i} (1 : (Fin N → ℕ) → ℝ≥0∞) ω) ∂pi :=
          lintegral_mono hG_le_sum
      _ = ∑ i : Fin N, ∫⁻ ω : Fin N → ℕ,
            Set.indicator {ω : Fin N → ℕ | x ≤ ω i} (1 : (Fin N → ℕ) → ℝ≥0∞) ω ∂pi :=
          lintegral_finsetSum Finset.univ
            (fun i _ => measurable_const.indicator MeasurableSet.of_discrete)
      _ = ∑ _i : Fin N, μ.toMeasure {k : ℕ | x ≤ k} := by
          exact Finset.sum_congr rfl fun i _ => hterm i
      _ = (N : ℝ≥0∞) * μ.toMeasure {k : ℕ | x ≤ k} := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hμbound : μ.toMeasure {k : ℕ | x ≤ k} ≤
      ENNReal.ofReal (Real.exp (-(a * (x : ℝ))) * M) := by
    have hstep : ∀ k : ℕ,
        Set.indicator {k : ℕ | x ≤ k} (1 : ℕ → ℝ≥0∞) k ≤
          ENNReal.ofReal (Real.exp (-(a * (x : ℝ)))) *
            ENNReal.ofReal (Real.exp (a * (k : ℝ))) := by
      intro k
      by_cases hk : x ≤ k
      · rw [Set.indicator_of_mem (s := {k : ℕ | x ≤ k})
          (a := k) hk (1 : ℕ → ℝ≥0∞)]
        have hxle : (x : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hexp_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (-(a * (x : ℝ))) *
            Real.exp (a * (k : ℝ))) := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          rw [← Real.exp_add]
          have harg : -(a * (x : ℝ)) + a * (k : ℝ) = a * ((k : ℝ) - (x : ℝ)) := by ring
          rw [harg]
          exact Real.one_le_exp (mul_nonneg ha.le (sub_nonneg.mpr hxle))
        rwa [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      · rw [Set.indicator_of_notMem (s := {k : ℕ | x ≤ k})
          (a := k) hk (1 : ℕ → ℝ≥0∞)]
        exact zero_le
    calc μ.toMeasure {k : ℕ | x ≤ k}
        = ∫⁻ k : ℕ, Set.indicator {k : ℕ | x ≤ k} (1 : ℕ → ℝ≥0∞) k ∂μ.toMeasure :=
          (lintegral_indicator_one MeasurableSet.of_discrete).symm
      _ ≤ ∫⁻ k : ℕ, ENNReal.ofReal (Real.exp (-(a * (x : ℝ)))) *
            ENNReal.ofReal (Real.exp (a * (k : ℝ))) ∂μ.toMeasure :=
          lintegral_mono hstep
      _ = ENNReal.ofReal (Real.exp (-(a * (x : ℝ)))) *
            ∫⁻ k : ℕ, ENNReal.ofReal (Real.exp (a * (k : ℝ))) ∂μ.toMeasure :=
          lintegral_const_mul _ (measurable_of_countable _)
      _ = ENNReal.ofReal (Real.exp (-(a * (x : ℝ)))) * ENNReal.ofReal M := by rw [hMlin]
      _ = ENNReal.ofReal (Real.exp (-(a * (x : ℝ))) * M) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  have hLHS_le : (exactPlaneTreeLaw μ N : Measure PlaneTree) A *
      ENNReal.ofReal (walkProb μ N (-1)) ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(a * (x : ℝ))) * M) := by
    calc (exactPlaneTreeLaw μ N : Measure PlaneTree) A *
          ENNReal.ofReal (walkProb μ N (-1))
        = ∫⁻ ω in bridgeSet N, G (List.ofFn ω) ∂pi := hcycle
      _ ≤ ∫⁻ ω : Fin N → ℕ, G (List.ofFn ω) ∂pi :=
          setLIntegral_le_lintegral _ _
      _ ≤ (N : ℝ≥0∞) * μ.toMeasure {k : ℕ | x ≤ k} := hpi_le
      _ ≤ (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(a * (x : ℝ))) * M) := by gcongr
  let q : ℝ≥0∞ := ENNReal.ofReal (c / Real.sqrt N)
  have hqreal : 0 < c / Real.sqrt N :=
    div_pos hc (Real.sqrt_pos.mpr (by exact_mod_cast hN))
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hqreal).ne'
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq_le : q ≤ ENNReal.ofReal (walkProb μ N (-1)) :=
    ENNReal.ofReal_le_ofReal (hwalk N hN)
  have hmul_q : (exactPlaneTreeLaw μ N : Measure PlaneTree) A * q ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(a * (x : ℝ))) * M) := by
    calc (exactPlaneTreeLaw μ N : Measure PlaneTree) A * q
        ≤ (exactPlaneTreeLaw μ N : Measure PlaneTree) A *
            ENNReal.ofReal (walkProb μ N (-1)) := by gcongr
      _ ≤ (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(a * (x : ℝ))) * M) := hLHS_le
  have hcancel : (exactPlaneTreeLaw μ N : Measure PlaneTree) A =
      ((exactPlaneTreeLaw μ N : Measure PlaneTree) A * q) * q⁻¹ := by
    rw [mul_assoc, ENNReal.mul_inv_cancel hq0 hqt, mul_one]
  have hNposR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNposR
  have hreal : ((N : ℝ) * (Real.exp (-(a * (x : ℝ))) * M) *
        (c / Real.sqrt N)⁻¹) =
      (M / c) * (N : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(a * (x : ℝ))) := by
    rw [inv_div]
    field_simp [hc.ne']
    rw [← nat_mul_sqrt_eq_rpow N]
    ring
  calc (exactPlaneTreeLaw μ N : Measure PlaneTree) A
      = ((exactPlaneTreeLaw μ N : Measure PlaneTree) A * q) * q⁻¹ := hcancel
    _ ≤ ((N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(a * (x : ℝ))) * M)) * q⁻¹ := by gcongr
    _ = ENNReal.ofReal (↑N * (Real.exp (-(a * (x : ℝ))) * M)) * q⁻¹ := by
        rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    _ = ENNReal.ofReal (↑N * (Real.exp (-(a * (x : ℝ))) * M)) *
          ENNReal.ofReal ((c / Real.sqrt N)⁻¹) := by
        rw [show q⁻¹ = ENNReal.ofReal ((c / Real.sqrt N)⁻¹) from
          (ENNReal.ofReal_inv_of_pos hqreal).symm]
    _ = ENNReal.ofReal ((N : ℝ) * (Real.exp (-(a * (x : ℝ))) * M) *
          (c / Real.sqrt N)⁻¹) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg N)
          (mul_nonneg (Real.exp_pos _).le hM_nonneg))]
    _ = ENNReal.ofReal ((M / c) * (N : ℝ) ^ (3 / 2 : ℝ) *
          Real.exp (-(a * (x : ℝ)))) := by rw [hreal]

/-- The largest number of children is negligible with respect to the distances. -/
theorem tendsto_maxOutdegree {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
      {T | ε < triangulationScale (n + 3) * maxOutdegree T.tree}) atTop (𝓝 0) := by
  obtain ⟨C, a, ha, htail⟩ :=
    isRegularOffspring_triangulationOffspring.exists_maxOutdegree_tail
  let C' : ℝ := max C 0 + 1
  have hC'pos : 0 < C' := by
    dsimp [C']
    have h0 : 0 ≤ max C 0 := le_max_right C 0
    linarith
  have hC'ge : C ≤ C' := by
    dsimp [C']
    have h0 : C ≤ max C 0 := le_max_left C 0
    linarith
  let b : ℕ → ℝ := fun n => triangulationScale (n + 3)
  let y : ℕ → ℝ := fun n => (((n : ℝ) + 3) / 3) ^ (1 / 4 : ℝ)
  let x : ℕ → ℕ := fun n => Nat.ceil (ε / b n)
  let d : ℝ := a * ε
  let K : ℝ := C' * (3 : ℝ) ^ (3 / 2 : ℝ)
  let g : ℕ → ℝ := fun n =>
    C' * ((n + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(a * (x n : ℝ)))
  have hy_pos : ∀ n, 0 < y n := fun n =>
    Real.rpow_pos_of_pos (by positivity : 0 < ((n : ℝ) + 3) / 3) _
  have hy_b : ∀ n, 1 / b n = y n := fun n => by
    have hbpos : 0 < b n := triangulationScale_pos (by omega)
    have hyb : b n * y n = 1 := by
      dsimp [b, y, triangulationScale]
      have hcast : ((n + 3 : ℕ) : ℝ) = (n : ℝ) + 3 := by push_cast; ring
      rw [hcast]
      rw [← Real.mul_rpow (by positivity : (0 : ℝ) ≤ 3 / ((n : ℝ) + 3))
        (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 3) / 3)]
      have hprod : (3 / ((n : ℝ) + 3)) * (((n : ℝ) + 3) / 3) = 1 := by
        field_simp
      rw [hprod, Real.one_rpow]
    exact ((eq_div_iff hbpos.ne').2 (by rw [mul_comm]; exact hyb)).symm
  have hx_ge : ∀ n, ε * y n ≤ (x n : ℝ) := fun n => by
    have hle : ε / b n ≤ (x n : ℝ) := Nat.le_ceil (ε / b n)
    have hdiv : ε / b n = ε * y n := by
      rw [div_eq_mul_one_div, hy_b n]
    simpa [hdiv] using hle
  have hy4 : ∀ n, (y n) ^ (4 : ℕ) = ((n + 3 : ℕ) : ℝ) / 3 := fun n => by
    have hbase_pos : 0 < ((n : ℝ) + 3) / 3 := by positivity
    have hcast : ((n + 3 : ℕ) : ℝ) = (n : ℝ) + 3 := by push_cast; ring
    dsimp [y]
    rw [hcast, ← Real.rpow_natCast ((((n : ℝ) + 3) / 3) ^ (1 / 4 : ℝ)) 4,
      ← Real.rpow_mul hbase_pos.le]
    norm_num
  have hpoly : ∀ n, ((n + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
      (3 : ℝ) ^ (3 / 2 : ℝ) * (y n) ^ 6 := fun n => by
    have hposy : 0 ≤ y n := (hy_pos n).le
    have hle : ((n + 2 : ℕ) : ℝ) ≤ 3 * (y n) ^ 4 := by
      calc ((n + 2 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by
            exact_mod_cast (show n + 2 ≤ n + 3 by omega)
        _ = 3 * (((n + 3 : ℕ) : ℝ) / 3) := by ring
        _ = 3 * (y n) ^ 4 := by rw [hy4 n]
    have hp1 : ((n + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ (3 * (y n) ^ 4) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hle (by norm_num)
    have hy6 : ((y n) ^ (4 : ℕ)) ^ (3 / 2 : ℝ) = (y n) ^ 6 := by
      rw [← Real.rpow_natCast (y n) 4, ← Real.rpow_mul hposy]
      norm_num
    have hp2 : (3 * (y n) ^ 4) ^ (3 / 2 : ℝ) =
        (3 : ℝ) ^ (3 / 2 : ℝ) * (y n) ^ 6 := by
      rw [Real.mul_rpow (by norm_num) (by positivity), hy6]
    exact hp1.trans (le_of_eq hp2)
  have hexp_le : ∀ n, Real.exp (-(a * (x n : ℝ))) ≤ Real.exp (-(d * y n)) := fun n => by
    apply Real.exp_le_exp.mpr
    have hmul : a * (ε * y n) ≤ a * (x n : ℝ) :=
      mul_le_mul_of_nonneg_left (hx_ge n) ha.le
    calc -(a * (x n : ℝ)) ≤ -(a * (ε * y n)) := by linarith
      _ = -(d * y n) := by dsimp [d]; ring
  have hg_nonneg : ∀ n, 0 ≤ g n := fun n =>
    mul_nonneg (mul_nonneg hC'pos.le (Real.rpow_nonneg (by positivity) _))
      (Real.exp_pos _).le
  have hg_bound : ∀ n, g n ≤ K * ((y n) ^ 6 * Real.exp (-(d * y n))) := fun n => by
    have hA : C' * ((n + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
        C' * ((3 : ℝ) ^ (3 / 2 : ℝ) * (y n) ^ 6) :=
      mul_le_mul_of_nonneg_left (hpoly n) hC'pos.le
    have hB : C' * ((n + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(a * (x n : ℝ))) ≤
        C' * ((3 : ℝ) ^ (3 / 2 : ℝ) * (y n) ^ 6) * Real.exp (-(d * y n)) :=
      mul_le_mul hA (hexp_le n) (Real.exp_pos _).le
        (mul_nonneg hC'pos.le (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (pow_nonneg (hy_pos n).le 6)))
    calc g n = C' * ((n + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
          Real.exp (-(a * (x n : ℝ))) := rfl
      _ ≤ C' * ((3 : ℝ) ^ (3 / 2 : ℝ) * (y n) ^ 6) *
          Real.exp (-(d * y n)) := hB
      _ = K * ((y n) ^ 6 * Real.exp (-(d * y n))) := by dsimp [K]; ring
  have hy_top : Tendsto y atTop atTop := by
    have hlin1 : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
      tendsto_atTop_add_const_right atTop (3 : ℝ) tendsto_natCast_atTop_atTop
    have hlin : Tendsto (fun n : ℕ => (((n : ℝ) + 3) / 3)) atTop atTop :=
      hlin1.atTop_div_const (by norm_num)
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hlin
  have hcomp : Tendsto (fun n : ℕ => (y n) ^ 6 * Real.exp (-(d * y n))) atTop (𝓝 0) := by
    have hd : 0 < d := mul_pos ha hε
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 6 d hd).comp hy_top
    simpa [Function.comp_def, Real.rpow_natCast, neg_mul] using h
  have hK_lim : Tendsto (fun n : ℕ => K * ((y n) ^ 6 * Real.exp (-(d * y n))))
      atTop (𝓝 0) := by
    have h := hcomp.const_mul K
    simpa using h
  have hg_lim : Tendsto g atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK_lim
      hg_nonneg hg_bound
  have hof : Tendsto (fun n : ℕ => ENNReal.ofReal (g n)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hg_lim
    simpa [ENNReal.ofReal_zero] using h
  have hle (n : ℕ) :
      (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
        {T | ε < triangulationScale (n + 3) * maxOutdegree T.tree} ≤
        ENNReal.ofReal (g n) := by
    let Aε : Set PlaneTree := {t | ε < triangulationScale (n + 3) * maxOutdegree t}
    let Ax : Set PlaneTree := {t | x n ≤ maxOutdegree t}
    have hN : 1 ≤ n + 2 := by omega
    have hAε_sub : Aε ⊆ Ax := by
      intro t ht
      have hbpos : 0 < b n := triangulationScale_pos (by omega)
      have ht' : ε < b n * (maxOutdegree t : ℝ) := by simpa [Aε, b] using ht
      have hk : ε / b n < (maxOutdegree t : ℝ) := by
        rw [div_lt_iff₀ hbpos]
        simpa [mul_comm] using ht'
      exact Nat.ceil_le.2 (le_of_lt hk)
    have hunif : (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
        {T | T.tree ∈ Ax} =
        (exactPlaneTreeLaw triangulationOffspring (n + 2) : Measure PlaneTree) Ax :=
      uniformLaw_decoratedTree_tree (n + 1) Ax
    have hmono :
        (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
          {T | ε < triangulationScale (n + 3) * maxOutdegree T.tree} ≤
        (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
          {T | T.tree ∈ Ax} := by
      apply measure_mono
      intro T hT
      exact hAε_sub hT
    have htailN := htail (n + 2) (x n) hN
    have hCbound : C * ((n + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
          Real.exp (-(a * (x n : ℝ))) ≤
        C' * ((n + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(a * (x n : ℝ))) := by
      gcongr
    calc (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
          {T | ε < triangulationScale (n + 3) * maxOutdegree T.tree}
        ≤ (uniformLaw (DecoratedTree (n + 2)) : Measure (DecoratedTree (n + 2)))
          {T | T.tree ∈ Ax} := hmono
      _ = (exactPlaneTreeLaw triangulationOffspring (n + 2) : Measure PlaneTree) Ax := hunif
      _ ≤ ENNReal.ofReal (C * ((n + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
            Real.exp (-(a * (x n : ℝ)))) := by simpa [Ax] using htailN
      _ ≤ ENNReal.ofReal (C' * ((n + 2 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
            Real.exp (-(a * (x n : ℝ)))) := ENNReal.ofReal_le_ofReal hCbound
      _ = ENNReal.ofReal (g n) := rfl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hof
    (fun n => zero_le) hle

end BrownianMap

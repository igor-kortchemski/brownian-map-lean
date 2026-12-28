/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.SmallBallDefs
public import BrownianMap.Triangulations.OrbitTransport
import BrownianMap.Triangulations.UniformFacts
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Sequences

/-!
# Balls of small mass: closedness, coded spaces and triangulations

The set of measured spaces with a small ball is closed, coded spaces admit a positive mass
threshold, and a sparse vertex ball in a rooted triangulation yields a small ball after scaling.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open scoped unitInterval ENNReal NNReal

namespace BrownianMap

private lemma hasSmallBall_iff_rep {ε δ : ℝ} {X : MeasuredGHSpace.{0}}
    (K : CompactMeasuredSpace.{0}) (hK : toMeasuredGHSpace K = X) :
    HasSmallBall ε δ X ↔
      ∃ x : K, (K.law : Measure K).real (Metric.ball x ε) ≤ δ := by
  constructor
  · rintro ⟨L, hL, x, hx⟩
    have hLK : toMeasuredGHSpace L = toMeasuredGHSpace K := hL.trans hK.symm
    obtain ⟨e, he⟩ := (MeasuredGHSpace.toMeasuredGHSpace_eq_iff L K).mp hLK
    refine ⟨e x, ?_⟩
    have hball : (K.law : Measure K).real (Metric.ball (e x) ε) =
        (L.law : Measure L).real (Metric.ball x ε) := by
      rw [← he, map_measureReal_apply e.continuous.measurable Metric.isOpen_ball.measurableSet]
      simp only [IsometryEquiv.preimage_ball, e.symm_apply_apply]
    rw [hball]
    exact hx
  · rintro ⟨x, hx⟩
    exact ⟨K, hK, x, hx⟩

private lemma hasSmallBall_of_nonpos {ε δ : ℝ} (hε : ε ≤ 0) (hδ : 0 ≤ δ)
    (X : MeasuredGHSpace.{0}) : HasSmallBall ε δ X := by
  induction X using Quotient.inductionOn with
  | _ K =>
    refine ⟨K, rfl, Classical.choice K.nonempty, ?_⟩
    rw [Metric.ball_eq_empty.mpr hε]
    simpa using hδ

private lemma not_hasSmallBall_of_neg {ε δ : ℝ} (hδ : δ < 0)
    (X : MeasuredGHSpace.{0}) : ¬ HasSmallBall ε δ X := by
  rintro ⟨K, -, x, hx⟩
  linarith [measureReal_nonneg (μ := (K.law : Measure K)) (s := Metric.ball x ε)]

private lemma exists_ghpCoupling_cost_lt {X Y : Type} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [Nonempty Y] (μ : Measure X) (ν : Measure Y) {r : ℝ}
    (h : ghpDistance μ ν < r) : ∃ C : GHPCoupling X Y, C.cost μ ν < r := by
  obtain ⟨a, ha, hlt⟩ := exists_lt_of_csInf_lt (ghpCosts_nonempty μ ν)
    (show sInf (ghpCosts μ ν) < r by simpa [ghpDistance] using h)
  obtain ⟨Z, m, i, j, hi, hj, rfl⟩ := ha
  let nodeMetric : MetricSpace Z := m
  let nodeTopology : TopologicalSpace Z := m.toUniformSpace.toTopologicalSpace
  let nodeMeasurable : MeasurableSpace Z := borel Z
  exact ⟨⟨Z, m, i, j, hi, hj⟩, hlt⟩

private lemma hasSmallBall_of_tendsto {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    {K : CompactMeasuredSpace.{0}} {Xs : ℕ → MeasuredGHSpace.{0}}
    (hlim : Tendsto Xs atTop (𝓝 (toMeasuredGHSpace K)))
    (hXs : ∀ n, HasSmallBall ε δ (Xs n)) :
    ∃ x : K, (K.law : Measure K).real (Metric.ball x ε) ≤ δ := by
  have hW : ∀ n, ∃ K' : CompactMeasuredSpace.{0}, ∃ x : K',
      toMeasuredGHSpace K' = Xs n ∧ (K'.law : Measure K').real (Metric.ball x ε) ≤ δ := by
    intro n
    rcases hXs n with ⟨K', hK', x, hx⟩
    exact ⟨K', x, hK', hx⟩
  choose Kn cn hKn hcn using hW
  let η : ℕ → ℝ := fun n => dist (Xs n) (toMeasuredGHSpace K) + 1 / ((n : ℝ) + 1)
  have hη_pos (n : ℕ) : 0 < η n := by
    dsimp [η]
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith [dist_nonneg (x := Xs n) (y := toMeasuredGHSpace K), h1]
  have hdist_zero : Tendsto (fun n => dist (Xs n) (toMeasuredGHSpace K)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hlim
  have hη_zero : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [η] using hdist_zero.add h1
  have hghp : ∀ n, ghpDistance ((Kn n).law : Measure (Kn n)) (K.law : Measure K) < η n := by
    intro n
    have hd : dist (Xs n) (toMeasuredGHSpace K) < η n := by
      dsimp [η]
      exact lt_add_of_pos_right _ (by positivity)
    rw [← hKn n, MeasuredGHSpace.dist_toMeasuredGHSpace] at hd
    simpa [CompactMeasuredSpace.distance] using hd
  have hcoupling : ∀ n, ∃ C : GHPCoupling (Kn n) K,
      C.cost ((Kn n).law : Measure (Kn n)) (K.law : Measure K) < η n :=
    fun n => exists_ghpCoupling_cost_lt _ _ (hghp n)
  choose C hC using hcoupling
  have happrox : ∀ n, ∃ f : (Kn n) → K,
      ∀ x, dist ((C n).left x) ((C n).right (f x)) < η n := by
    intro n
    obtain ⟨f, hf, -, -⟩ := (C n).exists_approximation ((Kn n).law : Measure (Kn n))
      (K.law : Measure K) (hC n)
    exact ⟨f, hf⟩
  choose f hf using happrox
  let z : ℕ → K := fun n => f n (cn n)
  obtain ⟨x, φ, hφ, hzlim⟩ := CompactSpace.tendsto_subseq z
  have hz_dist_zero : Tendsto (fun k => dist (z (φ k)) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hzlim
  have hηφ_zero : Tendsto (fun k => η (φ k)) atTop (𝓝 0) :=
    hη_zero.comp hφ.tendsto_atTop
  have hball_bound (r : ℝ) (hr : r < ε) :
      (K.law : Measure K).real (Metric.ball x r) ≤ δ := by
    have hsum_zero : Tendsto (fun k => dist (z (φ k)) x + 2 * η (φ k)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k => 2 * η (φ k)) atTop (𝓝 0) := by
        simpa using hηφ_zero.const_mul (2 : ℝ)
      simpa using hz_dist_zero.add h2
    have hevent : ∀ᶠ k in atTop, dist (z (φ k)) x + 2 * η (φ k) < ε - r :=
      hsum_zero.eventually_lt_const (sub_pos.mpr hr)
    have hstep (n : ℕ) (hn : dist (z n) x + 2 * η n < ε - r) :
        (K.law : Measure K).real (Metric.ball x r) ≤ δ + η n := by
      let B : Set (C n).ambient := Metric.ball ((C n).right x) r
      let T : Set (C n).ambient := Metric.thickening (η n) B
      have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
      have hTmeas : MeasurableSet T := Metric.isOpen_thickening.measurableSet
      have hLPreal : levyProkhorovDist
          (((Kn n).law : Measure (Kn n)).map (C n).left)
          ((K.law : Measure K).map (C n).right) < η n := by
        have hc := hC n
        unfold GHPCoupling.cost at hc
        exact (le_add_of_nonneg_right Metric.hausdorffDist_nonneg).trans_lt hc
      have hLP : levyProkhorovEDist
          (((Kn n).law : Measure (Kn n)).map (C n).left)
          ((K.law : Measure K).map (C n).right) < ENNReal.ofReal (η n) :=
        (ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top _ _)).mpr hLPreal
      have hENN := right_measure_le_of_levyProkhorovEDist_lt hLP hBmeas
      have hENN' : ((K.law : Measure K).map (C n).right) B ≤
          (((Kn n).law : Measure (Kn n)).map (C n).left) T + ENNReal.ofReal (η n) := by
        simpa [T, ENNReal.toReal_ofReal (hη_pos n).le] using hENN
      have hpre : (C n).left ⁻¹' T ⊆ Metric.ball (cn n) ε := by
        intro y hy
        rw [Set.mem_preimage] at hy
        rw [Metric.mem_thickening_iff] at hy
        obtain ⟨u, hu, huy⟩ := hy
        rw [Metric.mem_ball] at hu ⊢
        have hleft : dist ((C n).left (cn n)) ((C n).right (z n)) < η n := hf n (cn n)
        have hright_close : dist ((C n).right (z n)) ((C n).left (cn n)) < η n := by
          rw [dist_comm]
          exact hleft
        have hzx : dist ((C n).right x) ((C n).right (z n)) = dist (z n) x := by
          rw [(C n).right_isometry.dist_eq x (z n), dist_comm]
        have htri : dist ((C n).left y) ((C n).left (cn n)) ≤
            dist ((C n).left y) u + dist u ((C n).right x) +
              dist ((C n).right x) ((C n).right (z n)) +
                dist ((C n).right (z n)) ((C n).left (cn n)) := by
          have t1 := dist_triangle ((C n).left y) u ((C n).left (cn n))
          have t2 := dist_triangle u ((C n).right x) ((C n).left (cn n))
          have t3 := dist_triangle ((C n).right x) ((C n).right (z n)) ((C n).left (cn n))
          linarith
        have hlt : dist ((C n).left y) ((C n).left (cn n)) < ε := by
          linarith
        rwa [(C n).left_isometry.dist_eq y (cn n)] at hlt
      have hmap_left :
          (((Kn n).law : Measure (Kn n)).map (C n).left).real T =
            ((Kn n).law : Measure (Kn n)).real ((C n).left ⁻¹' T) :=
        map_measureReal_apply (C n).left_isometry.continuous.measurable hTmeas
      have hmap_right :
          ((K.law : Measure K).map (C n).right).real B =
            (K.law : Measure K).real (Metric.ball x r) := by
        rw [map_measureReal_apply (C n).right_isometry.continuous.measurable hBmeas,
          Isometry.preimage_ball (C n).right_isometry x r]
      have hreal_enn :
          ((K.law : Measure K).map (C n).right).real B ≤
            (((Kn n).law : Measure (Kn n)).map (C n).left).real T + η n := by
        have hfin : (((Kn n).law : Measure (Kn n)).map (C n).left) T +
            ENNReal.ofReal (η n) ≠ ∞ := by
          simp [measure_ne_top]
        calc
          ((K.law : Measure K).map (C n).right).real B
              = ((((K.law : Measure K).map (C n).right) B).toReal) := rfl
          _ ≤ ((((Kn n).law : Measure (Kn n)).map (C n).left) T +
                ENNReal.ofReal (η n)).toReal := ENNReal.toReal_mono hfin hENN'
          _ = (((Kn n).law : Measure (Kn n)).map (C n).left).real T + η n := by
            rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal (hη_pos n).le]
            rfl
      have hT_le :
          (((Kn n).law : Measure (Kn n)).map (C n).left).real T ≤
            ((Kn n).law : Measure (Kn n)).real (Metric.ball (cn n) ε) := by
        rw [hmap_left]
        exact measureReal_mono hpre
      calc
        (K.law : Measure K).real (Metric.ball x r)
            = ((K.law : Measure K).map (C n).right).real B := hmap_right.symm
        _ ≤ (((Kn n).law : Measure (Kn n)).map (C n).left).real T + η n := hreal_enn
        _ ≤ ((Kn n).law : Measure (Kn n)).real (Metric.ball (cn n) ε) + η n :=
            add_le_add hT_le (le_refl (η n))
        _ ≤ δ + η n := add_le_add (hcn n) (le_refl (η n))
    have hev_bound : ∀ᶠ k in atTop,
        (K.law : Measure K).real (Metric.ball x r) ≤ δ + η (φ k) := by
      filter_upwards [hevent] with k hk
      exact hstep (φ k) hk
    have hlim_rhs : Tendsto (fun k => δ + η (φ k)) atTop (𝓝 δ) := by
      simpa using tendsto_const_nhds.add hηφ_zero
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs hev_bound
  refine ⟨x, ?_⟩
  let r : ℕ → ℝ := fun n => ε - ε / ((n : ℝ) + 1)
  have hr_lt (n : ℕ) : r n < ε := by
    dsimp [r]
    have : 0 < ε / ((n : ℝ) + 1) := by positivity
    linarith
  have hr_mono : Monotone r := by
    intro m n hmn
    dsimp [r]
    have hden : (0 : ℝ) < ((m : ℝ) + 1) := by positivity
    have hle : ((m : ℝ) + 1) ≤ ((n : ℝ) + 1) := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hdiv : ε / ((n : ℝ) + 1) ≤ ε / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left hε.le hden hle
    exact sub_le_sub_left hdiv ε
  have hr_union : (⋃ n, Metric.ball x (r n)) = Metric.ball x ε := by
    apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun n y hy => ?_
      rw [Metric.mem_ball] at hy ⊢
      exact hy.trans (hr_lt n)
    · intro y hy
      rw [Metric.mem_ball] at hy
      have hpos : 0 < (ε - dist y x) / ε := div_pos (sub_pos.mpr hy) hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      rw [Metric.mem_ball]
      have hmul : ε * (1 / ((n : ℝ) + 1)) < ε * ((ε - dist y x) / ε) :=
        mul_lt_mul_of_pos_left hn hε
      have hsimp : ε * ((ε - dist y x) / ε) = ε - dist y x := by
        field_simp [hε.ne']
      have hεn : ε / ((n : ℝ) + 1) < ε - dist y x := by
        rw [← hsimp]
        simpa [div_eq_mul_inv] using hmul
      dsimp [r]
      linarith
  have hset_mono : Monotone (fun n => Metric.ball x (r n)) :=
    fun m n hmn => Metric.ball_subset_ball (hr_mono hmn)
  have htend : Tendsto (fun n => (K.law : Measure K) (Metric.ball x (r n))) atTop
      (𝓝 ((K.law : Measure K) (Metric.ball x ε))) := by
    have := tendsto_measure_iUnion_atTop (μ := (K.law : Measure K))
      (s := fun n => Metric.ball x (r n)) hset_mono
    simpa [Function.comp_def, hr_union] using this
  have henn (n : ℕ) : (K.law : Measure K) (Metric.ball x (r n)) ≤ ENNReal.ofReal δ := by
    rw [← ofReal_measureReal (μ := (K.law : Measure K)) (s := Metric.ball x (r n))]
    exact ENNReal.ofReal_le_ofReal (hball_bound (r n) (hr_lt n))
  have hlim_le : (K.law : Measure K) (Metric.ball x ε) ≤ ENNReal.ofReal δ :=
    le_of_tendsto htend (Eventually.of_forall henn)
  have hreal_le : (K.law : Measure K).real (Metric.ball x ε) ≤ δ := by
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim_le
    simpa [Measure.real, ENNReal.toReal_ofReal hδ] using h2
  exact hreal_le

private lemma uniformLaw_real_eq_ncard_div {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (s : Set α) :
    (uniformLaw α : Measure α).real s = (Nat.card s : ℝ) / Nat.card α := by
  rw [Measure.real, uniformLaw_set_eq_card_div s]
  simp

private lemma triangulation_ball_radius (n : ℕ) (ε : ℝ) :
    ((3 : ℝ) ^ (1 / 4 : ℝ) * ε) / triangulationScale (n + 3) =
      ε * ((n + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
  unfold triangulationScale
  rw [Real.div_rpow (by norm_num) (by positivity : (0 : ℝ) ≤ ((n + 3 : ℕ) : ℝ))]
  have h3 : (3 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
  have hm : (((n + 3 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
  field_simp [h3, hm]

/-- For fixed radii and mass bounds, the measured spaces with a small ball form a closed set. -/
theorem isClosed_hasSmallBall (ε δ : ℝ) : IsClosed {X | HasSmallBall ε δ X} := by
  by_cases hδ : δ < 0
  · have hset : {X : MeasuredGHSpace.{0} | HasSmallBall ε δ X} = ∅ := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact not_hasSmallBall_of_neg hδ X
    rw [hset]
    exact isClosed_empty
  · have hδ0 : 0 ≤ δ := le_of_not_gt hδ
    by_cases hε : ε ≤ 0
    · have hset : {X : MeasuredGHSpace.{0} | HasSmallBall ε δ X} = Set.univ := by
        ext X
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact hasSmallBall_of_nonpos hε hδ0 X
      rw [hset]
      exact isClosed_univ
    · have hε0 : 0 < ε := lt_of_not_ge hε
      rw [← isSeqClosed_iff_isClosed]
      intro Xs X hXs hlim
      induction X using Quotient.inductionOn with
      | _ K =>
        have hK : ∃ x : K, (K.law : Measure K).real (Metric.ball x ε) ≤ δ :=
          hasSmallBall_of_tendsto hε0 hδ0 hlim hXs
        change HasSmallBall ε δ (toMeasuredGHSpace K)
        rw [hasSmallBall_iff_rep K rfl]
        exact hK

/-- The mass measure of a coded space has full support, so its balls have a mass bounded below. -/
theorem PseudometricCode.exists_not_hasSmallBall (c : PseudometricCode) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ¬ HasSmallBall ε δ c.space := by
  let K : CompactMeasuredSpace.{0} := c.compactMeasuredSpace
  let α := K.carrier
  obtain ⟨t, -, htfin, hcover⟩ := finite_cover_balls_of_compact
    (s := (Set.univ : Set α)) isCompact_univ (show 0 < ε / 2 by linarith)
  have htne : t.Nonempty := by
    obtain ⟨y⟩ := (inferInstance : Nonempty α)
    have hy := hcover (Set.mem_univ y)
    simp only [Set.mem_iUnion] at hy
    obtain ⟨p, hp, -⟩ := hy
    exact ⟨p, hp⟩
  let massBall : α → ℝ := fun p => (K.law : Measure α).real (Metric.ball p (ε / 2))
  have hpos : ∀ p ∈ t, 0 < massBall p := by
    intro p hp
    have hopenPos : (K.law : Measure α).IsOpenPosMeasure := by
      dsimp [K, α, PseudometricCode.compactMeasuredSpace, CompactMeasuredSpace.of]
      exact PseudometricCode.mass.instIsOpenPosMeasure c
    have hne : (K.law : Measure α) (Metric.ball p (ε / 2)) ≠ 0 :=
      hopenPos.open_pos _ Metric.isOpen_ball ⟨p, Metric.mem_ball_self (by linarith)⟩
    exact ENNReal.toReal_pos hne (measure_ne_top _ _)
  obtain ⟨pmin, hpmin_mem, hpmin_le⟩ :=
    Set.exists_min_image t massBall htfin htne
  let δ : ℝ := massBall pmin / 2
  have hδ : 0 < δ := half_pos (hpos pmin hpmin_mem)
  refine ⟨δ, hδ, ?_⟩
  change ¬ HasSmallBall ε δ (toMeasuredGHSpace K)
  rw [hasSmallBall_iff_rep K rfl]
  rintro ⟨y, hy⟩
  have hycover := hcover (Set.mem_univ y)
  rw [Set.mem_iUnion] at hycover
  obtain ⟨p, hpy⟩ := hycover
  rw [Set.mem_iUnion] at hpy
  obtain ⟨hpt, hyp⟩ := hpy
  have hp : p ∈ t := hpt
  rw [Metric.mem_ball] at hyp
  have hsub : Metric.ball p (ε / 2) ⊆ Metric.ball y ε := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    rw [dist_comm z p] at hz
    calc
      dist z y = dist y z := dist_comm _ _
      _ ≤ dist y p + dist p z := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hyp hz
      _ = ε := by ring
  have hmono : massBall p ≤ (K.law : Measure α).real (Metric.ball y ε) :=
    measureReal_mono hsub
  have hlt : δ < massBall p := by
    have hpmin_pos := hpos pmin hpmin_mem
    have hle := hpmin_le p hp
    dsimp [δ]
    linarith
  linarith

/-- A ball with few vertices gives a small ball in the rescaled space. -/
theorem hasSmallBall_triangulationSpace {n : ℕ} {M : RootedTriangulation (n + 3)}
    {R : RawBoundaryMap (3 * (n + 3 - 2))} (hR : Quotient.mk _ R = M.1)
    (x : PlanarVertex R.rotation) {ε δ : ℝ}
    (h : ({y | dist x y ≤ ε * ((n + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ)}.ncard : ℝ) <
      δ * ((n + 3 : ℕ) : ℝ)) :
    HasSmallBall ((3 : ℝ) ^ (1 / 4 : ℝ) * ε) δ (MeasuredGHSpace.scale (triangulationScale (n + 3))
      (triangulationScale_pos (by omega)) (triangulationSpace M)) := by
  let s : ℝ := triangulationScale (n + 3)
  have hs : 0 < s := triangulationScale_pos (by omega)
  let c : Set.Ioi (0 : ℝ) := ⟨s, hs⟩
  let K0 : CompactMeasuredSpace.{0} :=
    CompactMeasuredSpace.of (PlanarVertex R.rotation) (uniformLaw (PlanarVertex R.rotation))
  let K : CompactMeasuredSpace.{0} := CompactMeasuredSpace.scale s hs K0
  have hspace : triangulationSpace M = planarSpace R.rotation := by
    unfold triangulationSpace
    rw [← hR]
    rfl
  refine ⟨K, ?_, ScaledMetric.toScaled c x, ?_⟩
  · rw [hspace]
    change toMeasuredGHSpace K =
      MeasuredGHSpace.scale s hs (toMeasuredGHSpace K0)
    rw [MeasuredGHSpace.scale_toMeasuredGHSpace]
  · let rt : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ) * ε
    have hradius : rt / s = ε * ((n + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp [rt, s]
      exact triangulation_ball_radius n ε
    have hpre : (ScaledMetric.toScaled c) ⁻¹'
        Metric.ball (ScaledMetric.toScaled c x) rt = Metric.ball x (rt / s) := by
      ext y
      simp only [Set.mem_preimage, Metric.mem_ball, ScaledMetric.dist_toScaled]
      rw [lt_div_iff₀ hs, mul_comm (dist y x) s]
    obtain ⟨S, hS, hStri⟩ := M.2
    have hRS : RawBoundaryMapIso R S := Quotient.eq.mp (hR.trans hS.symm)
    obtain ⟨e, -, hσ, -⟩ := hRS
    have hcardR : Nat.card (PlanarVertex R.rotation) = n + 3 := by
      calc
        Nat.card (PlanarVertex R.rotation)
            = Nat.card (OrbitClass R.rotation.vertex) :=
                Nat.card_congr (PlanarVertex.equivOrbitClass R.rotation)
        _ = Nat.card (OrbitClass S.rotation.vertex) := Nat.card_congr (orbitEquivOfConj e hσ)
        _ = n + 3 := card_vertex_of_isTriangulated (by omega) S.rotation hStri
    have hmass :
        (K.law : Measure K).real (Metric.ball (ScaledMetric.toScaled c x) rt) =
          (uniformLaw (PlanarVertex R.rotation) :
            Measure (PlanarVertex R.rotation)).real (Metric.ball x (rt / s)) := by
      change ((uniformLaw (PlanarVertex R.rotation) :
          Measure (PlanarVertex R.rotation)).map (ScaledMetric.toScaled c)).real
            (Metric.ball (ScaledMetric.toScaled c x) rt) =
          (uniformLaw (PlanarVertex R.rotation) :
            Measure (PlanarVertex R.rotation)).real (Metric.ball x (rt / s))
      rw [map_measureReal_apply (ScaledMetric.measurable_toScaled c)
        Metric.isOpen_ball.measurableSet, hpre]
    have hmass2 :
        (uniformLaw (PlanarVertex R.rotation) :
          Measure (PlanarVertex R.rotation)).real (Metric.ball x (rt / s)) =
          ((Metric.ball x (rt / s)).ncard : ℝ) / ((n + 3 : ℕ) : ℝ) := by
      rw [uniformLaw_real_eq_ncard_div, Nat.card_coe_set_eq, hcardR]
    have hsub : Metric.ball x (rt / s) ⊆
        {y | dist x y ≤ ε * ((n + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ)} := by
      intro y hy
      rw [Metric.mem_ball, hradius] at hy
      rw [Set.mem_ofPred_eq, dist_comm]
      exact hy.le
    have hmpos : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
    have hboundmass :
        ((Metric.ball x (rt / s)).ncard : ℝ) / ((n + 3 : ℕ) : ℝ) ≤ δ := by
      have h1 : ((Metric.ball x (rt / s)).ncard : ℝ) ≤
          ({y | dist x y ≤ ε * ((n + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ)}.ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub
      have h2 :
          ({y | dist x y ≤ ε * ((n + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ)}.ncard : ℝ) /
            ((n + 3 : ℕ) : ℝ) < δ := by
        rw [div_lt_iff₀ hmpos]
        exact h
      exact (div_le_div_of_nonneg_right h1 hmpos.le).trans h2.le
    change (K.law : Measure K).real (Metric.ball (ScaledMetric.toScaled c x) rt) ≤ δ
    calc
      (K.law : Measure K).real (Metric.ball (ScaledMetric.toScaled c x) rt)
          = (uniformLaw (PlanarVertex R.rotation) :
              Measure (PlanarVertex R.rotation)).real (Metric.ball x (rt / s)) := hmass
      _ = ((Metric.ball x (rt / s)).ncard : ℝ) / ((n + 3 : ℕ) : ℝ) := hmass2
      _ ≤ δ := hboundmass

end BrownianMap

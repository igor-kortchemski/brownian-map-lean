/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.SmallBallNodes
import BrownianMap.Triangulations.SpaceLimit

/-!
# Small balls of uniform triangulations
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-- In the Brownian sphere, all balls of a given radius have a mass larger than some `δ > 0`,
outside an event of small probability. -/
theorem exists_sphereLaw_hasSmallBall_lt (L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ))) {ε : ℝ}
    (hε : 0 < ε) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > (0 : ℝ), (sphereLaw L : Measure MeasuredGHSpace.{0}) {X | HasSmallBall ε δ X} < η := by
  let S (k : ℕ) : Set MeasuredGHSpace.{0} := {X | HasSmallBall ε (1 / ((k : ℝ) + 1)) X}
  have hS : Antitone S := fun k l hkl X hX =>
    HasSmallBall.mono (one_div_le_one_div_of_le (by positivity) (by gcongr)) hX
  have h₀ : (sphereLaw L : Measure MeasuredGHSpace.{0}) (⋂ k, S k) = 0 := by
    rw [sphereLaw, ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_sphere
      (MeasurableSet.iInter fun k => (isClosed_hasSmallBall _ _).measurableSet)]
    convert measure_empty (μ := (L : Measure (C(I, ℝ) × C(I, ℝ))))
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨δ, hδ, hp'⟩ := (dStarCode p.1 p.2).exists_not_hasSmallBall hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    exact hp' ((Set.mem_iInter.1 hp k).mono hk.le)
  have h := tendsto_measure_iInter_atTop (μ := (sphereLaw L : Measure MeasuredGHSpace.{0}))
    (s := S)
    (fun k => (isClosed_hasSmallBall ε (1 / ((k : ℝ) + 1))).measurableSet.nullMeasurableSet)
    hS ⟨0, measure_ne_top _ _⟩
  rw [h₀] at h
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds hη)).exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩

/-- The statement of `uniformTriangulation_exists_forall_ball_card_ge`. -/
theorem uniformTriangulation_exists_forall_ball_card_ge_proof :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ n : ℕ,
      (uniformLaw (RootedTriangulation (n + 3)) : Measure (RootedTriangulation (n + 3))).real
        {M | ∃ R : RawBoundaryMap (3 * (n + 3 - 2)), Quotient.mk _ R = M.1 ∧
          ∃ x : PlanarVertex R.rotation,
            ({y | dist x y ≤ ε * ((n + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ)}.ncard : ℝ) <
              δ * ((n + 3 : ℕ) : ℝ)} ≤ η := by
  intro ε hε η hη
  obtain ⟨L, -, hT⟩ := uniformTriangulation_tendsto_ghp_proof
  obtain ⟨δ₀, hδ₀, hL⟩ := exists_sphereLaw_hasSmallBall_lt L
    (ε := (3 : ℝ) ^ (1 / 4 : ℝ) * ε) (by positivity) (ENNReal.ofReal_pos.2 hη)
  have hlim := (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hT
    (isClosed_hasSmallBall ((3 : ℝ) ^ (1 / 4 : ℝ) * ε) δ₀)).trans_lt hL
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hlim)
  refine ⟨min δ₀ (1 / ((n₀ + 3 : ℕ) : ℝ)), by positivity, fun n => ?_⟩
  rcases lt_or_ge n n₀ with hn | hn
  · convert hη.le
    convert measureReal_empty
    refine Set.eq_empty_of_forall_notMem ?_
    rintro M ⟨R, -, x, hx⟩
    have h₁ : (1 : ℝ) ≤
        ({y | dist x y ≤ ε * ((n + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ)} : Set _).ncard := by
      have hx : x ∈ {y | dist x y ≤ ε * ((n + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ)} := by
        change dist x x ≤ _
        rw [dist_self]
        positivity
      exact_mod_cast (Set.ncard_pos (Set.toFinite _)).2 ⟨x, hx⟩
    have h₂ : min δ₀ (1 / ((n₀ + 3 : ℕ) : ℝ)) * ((n + 3 : ℕ) : ℝ) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
      rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
      exact_mod_cast (by omega : n + 3 ≤ n₀ + 3)
    linarith
  · refine ENNReal.toReal_le_of_le_ofReal hη.le (le_trans ?_ (hn₀ n hn).le)
    rw [triangulationSpaceLaw, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply .of_discrete (isClosed_hasSmallBall _ _).measurableSet]
    refine measure_mono ?_
    rintro M ⟨R, hR, x, hx⟩
    exact hasSmallBall_triangulationSpace hR x (hx.trans_le (by gcongr; exact min_le_left _ _))

end BrownianMap

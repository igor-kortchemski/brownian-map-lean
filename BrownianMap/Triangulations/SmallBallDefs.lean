/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.Law
public import BrownianMap.Snake.Law

/-!
# Spaces with a small ball
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure
open scoped unitInterval ENNReal NNReal

namespace BrownianMap

/-- Some open ball of radius `ε` has mass at most `δ`. -/
def HasSmallBall (ε δ : ℝ) (X : MeasuredGHSpace.{0}) : Prop :=
  ∃ K : CompactMeasuredSpace.{0}, toMeasuredGHSpace K = X ∧
    ∃ x : K, (K.law : Measure K).real (Metric.ball x ε) ≤ δ

/-- A larger bound for the mass is a weaker condition. -/
theorem HasSmallBall.mono {ε δ δ' : ℝ} (hδ : δ ≤ δ') {X : MeasuredGHSpace.{0}}
    (h : HasSmallBall ε δ X) : HasSmallBall ε δ' X := by
  obtain ⟨K, hK, x, hx⟩ := h
  exact ⟨K, hK, x, hx.trans hδ⟩

end BrownianMap

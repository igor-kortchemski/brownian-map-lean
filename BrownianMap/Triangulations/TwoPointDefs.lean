/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.TripleDefs

/-!
# Distances between uniform vertices: definitions
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-- The position in the contour of the first visit of the `i`-th vertex, in depth-first order. -/
def firstVisit (t : PlaneTree) (i : ℕ) : ℕ := t.vertexContour.idxOf (t.vertices.getD i [])

/-- The mean of `h (s d(x, y))` for two independent uniform vertices `x, y`. -/
noncomputable def twoPoint {m : ℕ} (s : ℝ) (h : BoundedContinuousFunction ℝ ℝ)
    (R : RawPointedPlanarMap m) : ℝ :=
  ∫ x : PlanarVertex R.rotation, ∫ y : PlanarVertex R.rotation, h (s * dist x y)
    ∂(uniformLaw (PlanarVertex R.rotation) : Measure (PlanarVertex R.rotation))
    ∂(uniformLaw (PlanarVertex R.rotation) : Measure (PlanarVertex R.rotation))

/-- The mean of `h (s d(x, ∂))` for a uniform vertex `x`, `∂` being the distinguished vertex. -/
noncomputable def onePoint {m : ℕ} (s : ℝ) (h : BoundedContinuousFunction ℝ ℝ)
    (R : RawPointedPlanarMap m) : ℝ :=
  ∫ x : PlanarVertex R.rotation, h (s * dist x ⟨R.point⟩)
    ∂(uniformLaw (PlanarVertex R.rotation) : Measure (PlanarVertex R.rotation))

end BrownianMap

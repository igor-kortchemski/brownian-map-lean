/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.DecorationLaw
public import BrownianMap.Quadrangulations.Interpolation
public import BrownianMap.Snake.LabelledExcursion
public import BGW.Tree.ContourMetric
public import BGW.StableTrees.FiniteVarianceContour

/-!
# The rescaled contour and labels: definitions
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

/-- The vertex at position `i` of the contour. -/
def contourVertex (t : PlaneTree) (i : ℕ) : t.Vertex :=
  ⟨t.vertexContour.getD i [], LabelledTree.isVertex_getD_vertexContour t i⟩

/-- The least height of the contour between the times `i` and `j`. -/
def contourMin (t : PlaneTree) (i j : ℕ) : ℕ :=
  (Finset.Icc (min i j) (max i j)).inf' ⟨min i j, by simp⟩ t.contourAt

namespace DecoratedTree

variable {n : ℕ} (T : DecoratedTree (n + 2))

/-- The contour, normalised so that its limit is the Brownian excursion. The tree has `n + 2`
vertices and codes maps with `n + 3` vertices. -/
noncomputable def scaledContour : C(I, ℝ) :=
  (triangulationScale (n + 3) ^ 2 / 2) • T.tree.contourFunction

/-- The label of corner `i`. -/
def cornerLabel (i : ℕ) : ℤ := T.label (T.corner i)

/-- The labels along the contour, with the scale of the distances. -/
noncomputable def scaledLabels : C(I, ℝ) :=
  triangulationScale (n + 3) • interpolate (2 * (n + 1)) fun i => (T.cornerLabel i : ℝ)

/-- The rescaled contour and labels. -/
noncomputable def scaledCode : C(I, ℝ) × C(I, ℝ) := (T.scaledContour, T.scaledLabels)

end DecoratedTree

/-- The law of the rescaled contour and labels. -/
noncomputable def decoratedCodeLaw (n : ℕ) : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)) :=
  (uniformLaw (DecoratedTree (n + 2))).map DecoratedTree.scaledCode

/-- The largest number of children of a vertex. -/
def maxOutdegree (t : PlaneTree) : ℕ := t.degrees.foldr max 0

end BrownianMap

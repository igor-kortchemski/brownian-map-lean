/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.TransferDefs
public import BrownianMap.Triangulations.TableDefs

/-!
# The rescaled contour, labels and distances: definitions
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open BGW.StableTrees BGW.Looptrees BGW.ContinuumTrees BGW.ContinuumTrees.Coding
open scoped unitInterval ENNReal NNReal

attribute [local instance] planeTreeMeasurableSpace

namespace BrownianMap

namespace TriangulationCoding

variable {n : ℕ} (Φ : TriangulationCoding n) (c : DecoratedTree (n + 2) × Bool)

/-- The distance in the map between two corners of the tree. -/
noncomputable def cornerDist (i j : ℕ) : ℕ :=
  (planarGraph (Φ.map c).rotation).dist (Φ.vertex c (some (c.1.corner i)))
    (Φ.vertex c (some (c.1.corner j)))

/-- The rescaled contour, labels and distances. -/
noncomputable def triple : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) :=
  (c.1.scaledContour, c.1.scaledLabels,
    triangulationScale (n + 3) • interpolate₂ (2 * (n + 1)) fun i j => (Φ.cornerDist c i j : ℝ))

/-- The law of the rescaled contour, labels and distances. -/
noncomputable def tripleLaw : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ)) :=
  (uniformLaw (DecoratedTree (n + 2) × Bool)).map Φ.triple

/-- The rescaled space of the coded map. -/
noncomputable def space : MeasuredGHSpace.{0} :=
  MeasuredGHSpace.scale (triangulationScale (n + 3)) (triangulationScale_pos (by omega))
    (planarSpace (Φ.map c).rotation)

/-- The contour and the labels of the triple have the law of the rescaled code. -/
theorem tripleLaw_map_code : Φ.tripleLaw.map (fun x => (x.1, x.2.1)) = decoratedCodeLaw n := by
  have hm : Measurable (fun x : C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ) => (x.1, x.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [decoratedCodeLaw, ← uniformLaw_map_fst (β := Bool), tripleLaw]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hm .of_discrete, Measure.map_map .of_discrete measurable_fst]
  rfl

end TriangulationCoding

/-- `π` is a limit of the laws of the rescaled contour, labels and distances along a sequence of
sizes. -/
def IsCodedLimit (Φ : ∀ n, TriangulationCoding n)
    (π : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ) × C(I × I, ℝ))) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => (Φ (φ k)).tripleLaw) atTop (𝓝 π)

end BrownianMap

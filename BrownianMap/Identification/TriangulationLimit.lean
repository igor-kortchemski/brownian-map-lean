/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.Law
public import BrownianMap.Snake.Law
import BrownianMap.Triangulations.SpaceLimit
import BrownianMap.Triangulations.SmallBalls

/-!
# Convergence of uniform triangulations to the Brownian sphere

Uniform rooted triangulations with loops and multiple edges, with rescaled graph distances and the
uniform probability measure on their vertices, converge in law to the Brownian sphere for the
Gromov--Hausdorff--Prokhorov topology (Le Gall, *Uniqueness and universality of the Brownian map*,
Theorem 1.1, for triangulations; Bertoin, Curien and Kortchemski, *Random planar maps and
growth-fragmentations*, (39)). Their small balls contain a number of vertices of order `n`, the
number of vertices of the triangulation (ibid., Proposition 23).
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open scoped unitInterval

namespace BrownianMap

/-- **Uniform triangulations converge to the Brownian map.** The vertex set of a uniform rooted
triangulation of the sphere with `n` vertices, loops and multiple edges being allowed, with the
graph distance multiplied by `(3 / n)^{1/4}` and the uniform probability measure, converges in law
to the Brownian sphere, in the Gromov--Hausdorff--Prokhorov topology. -/
theorem uniformTriangulation_tendsto_ghp :
    ∃ L : ProbabilityMeasure (C(I, ℝ) × C(I, ℝ)), IsLabelledExcursionLaw L ∧
      Tendsto triangulationSpaceLaw atTop (𝓝 (sphereLaw L)) := by
  exact uniformTriangulation_tendsto_ghp_proof

/-- **Small balls contain a number of vertices of order `n`.** For all `ε, η > 0` there is `δ > 0`
such that, for every `n ≥ 3`, with probability at least `1 - η` every ball of radius `ε n^{1/4}`
in a uniform rooted triangulation with `n` vertices has at least `δ n` vertices. -/
theorem uniformTriangulation_exists_forall_ball_card_ge :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ n : ℕ,
      (uniformLaw (RootedTriangulation (n + 3)) : Measure (RootedTriangulation (n + 3))).real
        {M | ∃ R : RawBoundaryMap (3 * (n + 3 - 2)), Quotient.mk _ R = M.1 ∧
          ∃ x : PlanarVertex R.rotation,
            ({y | dist x y ≤ ε * ((n + 3 : ℕ) : ℝ) ^ (1 / 4 : ℝ)}.ncard : ℝ) <
              δ * ((n + 3 : ℕ) : ℝ)} ≤ η := by
  exact uniformTriangulation_exists_forall_ball_card_ge_proof

end BrownianMap

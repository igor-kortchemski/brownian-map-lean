/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.DecoratedTree
import BrownianMap.Triangulations.DecorationCountProof

/-!
# The number of decorations of a vertex
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.MetricMeasure BGW.RandomMaps
open scoped unitInterval

namespace BrownianMap

/-- A vertex with `k` children has `2^k (2k choose k)` decorations. -/
theorem card_decoration (k : ℕ) : Nat.card (Decoration k) = 2 ^ k * (2 * k).choose k := by
  exact natCard_decoration k

end BrownianMap

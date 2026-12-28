/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.OffspringCriticality
public import BGW.StableTrees.ExactPlaneTreeLaw
public import BGW.StableTrees.FiniteVarianceContour
public import BGW.Tree.ContourMetric
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Walks, records and contours of trees

Definitions for the Hölder bound on the contour of a conditioned Bienaymé tree: the walk of a
sequence of numbers of children, repeated periodically, and the numbers of its records.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW BGW.PlaneTree BGW.StableTrees
open scoped ENNReal NNReal

namespace BrownianMap

/-- The hypotheses on an offspring law under which the contour is studied. -/
structure IsRegularOffspring (μ : PMF ℕ) : Prop where
  critical : IsCritical μ
  ne_zero : ∀ k, μ k ≠ 0
  exp_moment : ∃ a > (0 : ℝ), Integrable (fun k : ℕ => Real.exp (a * k)) μ.toMeasure

/-- The sequences of `N` numbers of children whose walk ends at `-1`. -/
def bridgeSet (N : ℕ) : Set (Fin N → ℕ) := {x | ∑ i, x i + 1 = N}

/-- The walk with steps `l i - 1`, the list `l` being repeated periodically. -/
def cyclicWalk (l : List ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, ((l.getD (i % l.length) 0 : ℤ) - 1)

/-- Up to the length of the list, the periodic walk reads the list itself. -/
theorem cyclicWalk_eq_sum_getD (l : List ℕ) {k : ℕ} (hk : k ≤ l.length) :
    cyclicWalk l k = ∑ i ∈ Finset.range k, ((l.getD i 0 : ℤ) - 1) :=
  Finset.sum_congr rfl fun i hi => by
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)]

/-- The `r` successive terms from position `a` in the periodic repetition of `l`. -/
def cyclicWindow (l : List ℕ) (a r : ℕ) : List ℕ :=
  (List.range r).map fun i => l.getD ((a + i) % l.length) 0

/-- The number of `k ∈ (i, j]` at which `W` is at its minimum over `[k, j]`. -/
def recordCount (W : ℕ → ℤ) (i j : ℕ) : ℕ :=
  ((Finset.Ioc i j).filter fun k => ∀ l ∈ Finset.Icc k j, W k ≤ W l).card

/-- The bound `B r^α` for the number of records on the dyadic intervals of `[0, 2 N]` of length
`r ≤ N / 2`. -/
def DyadicBound (W : ℕ → ℤ) (N : ℕ) (α B : ℝ) : Prop :=
  ∀ r a : ℕ, 2 ^ (r + 1) ≤ N → (a + 1) * 2 ^ r ≤ 2 * N →
    (recordCount W (a * 2 ^ r) ((a + 1) * 2 ^ r) : ℝ) ≤ B * ((2 : ℝ) ^ r) ^ α

/-- The contour has Hölder constant at most `B`, for the exponent `α`, at integer times. -/
def ContourHolder (t : PlaneTree) (α B : ℝ) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ 2 * (t.size - 1) →
    |(t.contourAt i : ℝ) - t.contourAt j| ≤ B * ((j : ℝ) - i) ^ α

end BrownianMap

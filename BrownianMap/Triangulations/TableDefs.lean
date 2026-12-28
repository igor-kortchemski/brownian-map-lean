/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.Law
public import BrownianMap.Quadrangulations.Interpolation

/-!
# Tables of heights, labels and distances
-/

@[expose] public section

open Filter Topology
open scoped unitInterval

namespace BrownianMap

/-- Heights `H`, labels `ℓ` and distances `d` of the corners `0, …, N`, with an error `E` in the
upper bound for the distances. -/
structure IsCodingTable (N : ℕ) (H : ℕ → ℕ) (ℓ : ℕ → ℤ) (d : ℕ → ℕ → ℕ) (E : ℕ) : Prop where
  height_step (i : ℕ) : i < N → |(H (i + 1) : ℤ) - H i| = 1
  dist_self (i : ℕ) : d i i = 0
  dist_comm (i j : ℕ) : d i j = d j i
  dist_triangle (i j k : ℕ) : d i k ≤ d i j + d j k
  dist_eq_zero (i j : ℕ) : i ≤ j → j ≤ N → H i = H j → (∀ k, i ≤ k → k ≤ j → H i ≤ H k) →
    d i j = 0
  dist_le (i j : ℕ) (m : ℤ) : i ≤ j → j ≤ N →
    ((∀ k, i ≤ k → k ≤ j → m ≤ ℓ k) ∨ ∀ k ≤ N, k ≤ i ∨ j ≤ k → m ≤ ℓ k) →
      (d i j : ℤ) ≤ ℓ i + ℓ j - 2 * m + E

/-- The functions `e`, `z` and `D` are uniform limits of rescaled tables whose rescaled errors tend
to `0`. -/
def IsCodingTableLimit (e z : C(I, ℝ)) (D : C(I × I, ℝ)) : Prop :=
  ∃ (N : ℕ → ℕ) (H : ℕ → ℕ → ℕ) (ℓ : ℕ → ℕ → ℤ) (d : ℕ → ℕ → ℕ → ℕ) (E : ℕ → ℕ) (a b : ℕ → ℝ),
    (∀ n, IsCodingTable (N n) (H n) (ℓ n) (d n) (E n)) ∧ Tendsto N atTop atTop ∧
      (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ (∀ n, 0 < b n) ∧ Tendsto b atTop (𝓝 0) ∧
        Tendsto (fun n => b n * E n) atTop (𝓝 0) ∧
          Tendsto (fun n => a n • interpolate (N n) fun i => (H n i : ℝ)) atTop (𝓝 e) ∧
            Tendsto (fun n => b n • interpolate (N n) fun i => (ℓ n i : ℝ)) atTop (𝓝 z) ∧
              Tendsto (fun n => b n • interpolate₂ (N n) fun i j => (d n i j : ℝ)) atTop (𝓝 D)

end BrownianMap

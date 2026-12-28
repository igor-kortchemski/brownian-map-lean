/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.RandomMaps.Scoop

/-!
# Skipping darts in a rotation system
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

/-- `(β, τ)` on `E` is obtained from `(α, σ)` on `D` by skipping the marked darts, which come
in vertex cycles of length two. No planarity, no distance. -/
structure SplitPerm {D E : Type*} (α σ : Equiv.Perm D) (β τ : Equiv.Perm E) (M : D → Prop)
    (i : E ≃ {d // ¬ M d}) : Prop where
  invol : ∀ d, α (α d) = d
  turn : ∀ x, (i (τ x)).1 = σ (i x).1
  two : ∀ d, M d → σ d ≠ d ∧ σ (σ d) = d
  separate : ∀ d, M d → ¬ M (α d)
  direct : ∀ x, ¬ M (α (i x).1) → (i (β x)).1 = α (i x).1
  across : ∀ x, M (α (i x).1) → (i (β x)).1 = α (σ (α (i x).1))

end

end BrownianMap.TriCoding

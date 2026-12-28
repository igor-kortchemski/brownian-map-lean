/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BrownianMap.Triangulations.CodingDefs

/-!
# The common word of a mobile and of a decorated tree
-/

@[expose] public section

open BGW BGW.PlaneTree BGW.RandomMaps

namespace BrownianMap.TriCoding

noncomputable section

/-- One letter for each event of the common contour. `orig` is seen by both readings, `mid` by the
mobile only, `miss` by the contour of the decorated tree only. `u` is an address in the decorated
tree, `a` the address of a leaf of the mobile, `z` a label. -/
inductive Letter
  | orig (u a : List ℕ) (z : ℤ)
  | mid (a : List ℕ) (z : ℤ)
  | miss (u : List ℕ) (z : ℤ)

/-- The number of leaves of a branch. -/
def Branch.leaves : Branch → ℕ
  | .tip _ _ => 1
  | .fork g h => g.leaves + h.leaves

/-- The address of the last leaf. -/
def Stem.last : Stem → List ℕ
  | .stop => []
  | .more _ _ r => 1 :: r.last

mutual
  /-- `z` label, `u` address in the decorated tree, `a` address in the mobile, `k` children seen. -/
  def Stem.word : Stem → ℤ → List ℕ → List ℕ → ℕ → List Letter
    | .stop, z, u, a, _ => [.orig u a z]
    | .more x g r, z, u, a, k =>
      .orig u (a ++ 1 :: r.last) z :: (g.word z (z + if x then 1 else 0) u (a ++ [0]) k ++
        r.word z u (a ++ [1]) (k + g.leaves))
  /-- `z` label of the parent, `y` level of the group. -/
  def Branch.word : Branch → ℤ → ℤ → List ℕ → List ℕ → ℕ → List Letter
    | .tip b s, _, y, u, a, k =>
      .mid (a ++ [1]) y :: (s.word (y - if b then 1 else 0) (u ++ [k]) (a ++ [0]) 0 ++
        [.mid (a ++ [1]) y])
    | .fork g h, z, y, u, a, k =>
      .mid (a ++ [2]) y :: (g.word z y u (a ++ [0]) k ++ .miss u z ::
        (h.word z y u (a ++ [1]) (k + g.leaves) ++ [.mid (a ++ [2]) y]))
end

/-- What the mobile sees of a letter: the address, the label, and whether it is a midpoint. -/
def Letter.mobile : Letter → Option (List ℕ × ℤ × Prop)
  | .orig _ a z => some (a, z, False)
  | .mid a z => some (a, z, True)
  | .miss _ _ => none

/-- What the contour of the decorated tree sees of a letter: the address and the label. -/
def Letter.contour : Letter → Option (List ℕ × ℤ)
  | .orig u _ z => some (u, z)
  | .mid _ _ => none
  | .miss u z => some (u, z)

/-- The letter is seen by both readings. -/
def Letter.IsOrig (l : Letter) : Prop := ∃ u a z, l = .orig u a z

/-- The address `y` is the next original visit after a visit of `x`. -/
def Next (w : List Letter) (x y : List ℕ) : Prop :=
  ∃ (i j : ℕ) (a b : List ℕ) (p q : ℤ), i < j ∧ w[i]? = some (.orig x a p) ∧
    w[j]? = some (.orig y b q) ∧ ∀ k, i < k → k < j → ∀ l : Letter, w[k]? = some l → ¬ l.IsOrig

/-- A chain of `r` successive original visits. -/
inductive Steps (w : List Letter) : ℕ → List ℕ → List ℕ → Prop
  | nil (x) : Steps w 0 x x
  | cons {r x y z} : Next w x y → Steps w r y z → Steps w (r + 1) x z

end

end BrownianMap.TriCoding

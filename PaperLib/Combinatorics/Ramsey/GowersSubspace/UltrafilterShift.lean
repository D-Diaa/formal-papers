module

public import PaperLib.Combinatorics.CentralSet.StoneCech
public import PaperLib.Combinatorics.Ramsey.GowersSubspace.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Coordinate Projections, Padding, and Stone--Čech Shifts on `X_k` and `Y_k`

This module defines prefix projections, zero/one padding homomorphisms, heterogeneous operations
between dimensions `j ≤ k`, and their continuous Stone--Čech extensions:

1. **Additive operations on `X_k` (`NonzeroHead k`)**:
   - `Combinatorics.projFin`, `Combinatorics.padFin`, `Combinatorics.projNonzeroHead`,
     `Combinatorics.hetAddLeftNonzeroHead`, `Combinatorics.hetAddRightNonzeroHead`.
   - `Combinatorics.shiftZeroStar`, `Combinatorics.shiftZeroStarIter`,
     `Combinatorics.hetAddLeftUF`, `Combinatorics.hetAddRightUF`, along with continuity,
     self-coincidence with `+` in `Ultrafilter (NonzeroHead k)`, and bridge identities into
     `Ultrafilter (Fin k → ℕ)`.
2. **Multiplicative operations on `Y_k` (`NonOneHead k`)**:
   - `Combinatorics.projFinMul`, `Combinatorics.padFinMul`, `Combinatorics.projNonOneHead`,
     `Combinatorics.hetMulLeftNonOneHead`, `Combinatorics.hetMulRightNonOneHead`.
   - `Combinatorics.shiftOneStar`, `Combinatorics.shiftOneStarIter`,
     `Combinatorics.hetMulLeftUF`, `Combinatorics.hetMulRightUF`, along with continuity and
     self-coincidence with `*` in `Ultrafilter (NonOneHead k)`.

## Main declarations

- `Combinatorics.projFin`, `Combinatorics.padFin`, `Combinatorics.projNonzeroHead`,
  `Combinatorics.hetAddLeftNonzeroHead`, `Combinatorics.hetAddRightNonzeroHead`,
  `Combinatorics.shiftZeroStar`, `Combinatorics.shiftZeroStarIter`,
  `Combinatorics.hetAddLeftUF`, `Combinatorics.hetAddRightUF`.
- `Combinatorics.projFinMul`, `Combinatorics.padFinMul`, `Combinatorics.projNonOneHead`,
  `Combinatorics.hetMulLeftNonOneHead`, `Combinatorics.hetMulRightNonOneHead`,
  `Combinatorics.shiftOneStar`, `Combinatorics.shiftOneStarIter`,
  `Combinatorics.hetMulLeftUF`, `Combinatorics.hetMulRightUF`.
-/

public section

open Filter Topology
open scoped PaperLib.UltrafilterSemigroup

namespace Combinatorics

private lemma continuous_ultrafilter_map {α β : Type*} (f : α → β) :
    Continuous (Ultrafilter.map f) :=
  ultrafilterBasis_is_basis.continuous_iff.mpr <| Set.forall_mem_range.mpr fun s ↦ by
    simpa [Set.preimage] using ultrafilter_isOpen_basic (f ⁻¹' s)

private lemma continuous_ultrafilter_bind_left {α β γ : Type*} (g : α → β → γ)
    (v : Ultrafilter β) : Continuous (fun u : Ultrafilter α ↦ u.bind fun a ↦ v.map (g a)) :=
  ultrafilterBasis_is_basis.continuous_iff.mpr <| Set.forall_mem_range.mpr fun s ↦ by
    change IsOpen {u : Ultrafilter α | {a : α | {b : β | g a b ∈ s} ∈ v} ∈ u}
    exact ultrafilter_isOpen_basic {a : α | {b : β | g a b ∈ s} ∈ v}

section AdditiveUltrafilterShifts

/-- Coordinate prefix projection `(Fin k → ℕ) →+ (Fin j → ℕ)` for `j ≤ k`. -/
def projFin {j k : ℕ} (hjk : j ≤ k) : (Fin k → ℕ) →+ (Fin j → ℕ) where
  toFun x i := x ⟨i.1, lt_of_lt_of_le i.2 hjk⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem projFin_apply {j k : ℕ} (hjk : j ≤ k) (x : Fin k → ℕ) (i : Fin j) :
    projFin hjk x i = x ⟨i.1, lt_of_lt_of_le i.2 hjk⟩ := by rfl

/-- Zero-padding homomorphism `(Fin j → ℕ) →+ (Fin k → ℕ)` prepending `k - j` zeros for
`j ≤ k`. -/
def padFin {j k : ℕ} (hjk : j ≤ k) : (Fin j → ℕ) →+ (Fin k → ℕ) where
  toFun x i := if h : k - j ≤ i.1 then x ⟨i.1 - (k - j), by omega⟩ else 0
  map_zero' := by ext i; split_ifs <;> rfl
  map_add' x y := by ext i; by_cases h : k ≤ i.1 + j <;> simp [h]

@[simp]
theorem padFin_apply {j k : ℕ} (hjk : j ≤ k) (x : Fin j → ℕ) (i : Fin k) :
    padFin hjk x i = if h : k - j ≤ i.1 then x ⟨i.1 - (k - j), by omega⟩ else 0 := by rfl

@[simp]
theorem padFin_self (k : ℕ) (x : Fin k → ℕ) : padFin le_rfl x = x := by
  ext i
  simp

/-- Composition law for `Combinatorics.padFin`. -/
theorem padFin_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : Fin i → ℕ) :
    padFin hjk (padFin hij x) = padFin (hij.trans hjk) x := by
  ext a
  by_cases ha : k - j ≤ a.1
  · simp only [padFin_apply, ha, ↓reduceDIte]
    by_cases hb : j - i ≤ a.1 - (k - j)
    · have hc : k - i ≤ a.1 := by omega
      simp only [hb, hc, ↓reduceDIte]
      congr 1
      ext
      dsimp
      omega
    · have hc : ¬ k - i ≤ a.1 := by omega
      simp [hb, hc]
  · have hc : ¬ k - i ≤ a.1 := by omega
    simp [ha, hc]

/-- Padded prefix projection coincides with iterating `shiftZero`. -/
theorem padFin_projFin_eq_iterate_shiftZero {k r : ℕ} (hr : r ≤ k) (x : Fin k → ℕ) :
    padFin (Nat.sub_le k r) (projFin (Nat.sub_le k r) x) = (shiftZero k)^[r] x := by
  ext i
  rw [padFin_apply, shiftZero_iterate]
  have hsub : k - (k - r) = r := Nat.sub_sub_self hr
  by_cases hi : r ≤ i.1
  · have hi' : k - (k - r) ≤ i.1 := hsub.symm ▸ hi
    simp only [hi, hi', ↓reduceDIte, ↓reduceIte, projFin_apply]
    congr 1
    ext
    dsimp
    omega
  · have hi' : ¬ k - (k - r) ≤ i.1 := hsub.symm ▸ hi
    simp [hi, hi']

/-- Compatibility of `projFin` with `padFin` when `2 ≤ j ≤ k`. -/
theorem projFin_padFin_of_two_le {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) (x : Fin j → ℕ) :
    projFin (Nat.sub_le k 1) (padFin hjk x) =
      padFin (by omega : j - 1 ≤ k - 1) (projFin (Nat.sub_le j 1) x) := by
  ext i
  have hsub : k - 1 - (j - 1) = k - j := by omega
  by_cases hi : k - j ≤ i.1
  · have hi' : k - 1 - (j - 1) ≤ i.1 := hsub ▸ hi
    simp only [projFin_apply, padFin_apply, hi, hi', ↓reduceDIte]
    congr 1
    ext
    dsimp
    omega
  · have hi' : ¬ k - 1 - (j - 1) ≤ i.1 := hsub ▸ hi
    simp [projFin_apply, padFin_apply, hi, hi']

/-- Truncating the `1`-dimensional padded tuple to `k - 1` coordinates vanishes for `2 ≤ k`. -/
theorem projFin_padFin_one {k : ℕ} (hk : 2 ≤ k) (x : Fin 1 → ℕ) :
    projFin (Nat.sub_le k 1) (padFin (by omega : 1 ≤ k) x) = 0 := by
  ext i
  have hnot : ¬ k - 1 ≤ i.1 := by omega
  simp [hnot]

/-- Prefix projection `NonzeroHead k →ₙ+ NonzeroHead j` for `0 < j ≤ k`. -/
def projNonzeroHead {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    NonzeroHead k →ₙ+ NonzeroHead j where
  toFun x := NonzeroHead.mk hj (projFin hjk (x : Fin k → ℕ))
    (x.head_pos (lt_of_lt_of_le hj hjk))
  map_add' x y := Subtype.ext <| by
    calc
      (NonzeroHead.mk hj (projFin hjk ((x + y : NonzeroHead k) : Fin k → ℕ))
          ((x + y).head_pos (lt_of_lt_of_le hj hjk)) : Fin j → ℕ)
          = projFin hjk ((x + y : NonzeroHead k) : Fin k → ℕ) := NonzeroHead.coe_mk _ _ _
      _ = projFin hjk ((x : Fin k → ℕ) + (y : Fin k → ℕ)) := by rw [AddMemClass.coe_add]
      _ = projFin hjk (x : Fin k → ℕ) + projFin hjk (y : Fin k → ℕ) := map_add _ _ _
      _ = (NonzeroHead.mk hj (projFin hjk (x : Fin k → ℕ))
              (x.head_pos (lt_of_lt_of_le hj hjk)) : Fin j → ℕ) +
            (NonzeroHead.mk hj (projFin hjk (y : Fin k → ℕ))
              (y.head_pos (lt_of_lt_of_le hj hjk)) : Fin j → ℕ) :=
          congrArg₂ (· + ·) (NonzeroHead.coe_mk _ _ _).symm (NonzeroHead.coe_mk _ _ _).symm
      _ = ((NonzeroHead.mk hj (projFin hjk (x : Fin k → ℕ))
              (x.head_pos (lt_of_lt_of_le hj hjk)) +
            NonzeroHead.mk hj (projFin hjk (y : Fin k → ℕ))
              (y.head_pos (lt_of_lt_of_le hj hjk)) : NonzeroHead j) : Fin j → ℕ) := by
          rw [AddMemClass.coe_add]

@[simp]
theorem coe_projNonzeroHead {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) (x : NonzeroHead k) :
    (projNonzeroHead hj hjk x : Fin j → ℕ) = projFin hjk (x : Fin k → ℕ) := by
  dsimp [projNonzeroHead]
  exact NonzeroHead.coe_mk _ _ _

@[simp]
theorem projNonzeroHead_self {k : ℕ} (hk : 0 < k) (x : NonzeroHead k) :
    projNonzeroHead hk le_rfl x = x := by
  ext i
  simp

/-- Heterogeneous addition `(m₁, …, m_j) + (n₁, …, n_k)` mapping `X_j × X_k → X_k` for
`j ≤ k`. -/
def hetAddLeftNonzeroHead {j k : ℕ} (hjk : j ≤ k) (x : NonzeroHead j) (y : NonzeroHead k) :
    NonzeroHead k :=
  NonzeroHead.mk y.pos (padFin hjk (x : Fin j → ℕ) + (y : Fin k → ℕ))
    (Nat.add_pos_right _ (y.head_pos y.pos))

@[simp]
theorem coe_hetAddLeftNonzeroHead {j k : ℕ} (hjk : j ≤ k) (x : NonzeroHead j)
    (y : NonzeroHead k) :
    (hetAddLeftNonzeroHead hjk x y : Fin k → ℕ) =
      padFin hjk (x : Fin j → ℕ) + (y : Fin k → ℕ) := by
  simp [hetAddLeftNonzeroHead]

/-- Heterogeneous addition `(n₁, …, n_k) + (m₁, …, m_j)` mapping `X_k × X_j → X_k` for
`j ≤ k`. -/
def hetAddRightNonzeroHead {j k : ℕ} (hjk : j ≤ k) (x : NonzeroHead k) (y : NonzeroHead j) :
    NonzeroHead k :=
  NonzeroHead.mk x.pos ((x : Fin k → ℕ) + padFin hjk (y : Fin j → ℕ))
    (Nat.add_pos_left (x.head_pos x.pos) _)

@[simp]
theorem coe_hetAddRightNonzeroHead {j k : ℕ} (hjk : j ≤ k) (x : NonzeroHead k)
    (y : NonzeroHead j) :
    (hetAddRightNonzeroHead hjk x y : Fin k → ℕ) =
      (x : Fin k → ℕ) + padFin hjk (y : Fin j → ℕ) := by
  simp [hetAddRightNonzeroHead]

/-- Induced Stone--Čech shift `T^* : U(X_k) → U(X_{k-1})` for `k ≥ 2`. -/
def shiftZeroStar {k : ℕ} (hk : 2 ≤ k) (α : Ultrafilter (NonzeroHead k)) :
    Ultrafilter (NonzeroHead (k - 1)) :=
  α.map (projNonzeroHead (by omega) (Nat.sub_le k 1))

/-- Iterated Stone--Čech shift `(T^*)^j : U(X_k) → U(X_{k-j})` for `0 ≤ j < k`. -/
def shiftZeroStarIter {k : ℕ} (j : ℕ) (hj : j < k) (α : Ultrafilter (NonzeroHead k)) :
    Ultrafilter (NonzeroHead (k - j)) :=
  α.map (projNonzeroHead (Nat.sub_pos_of_lt hj) (Nat.sub_le k j))

/-- Definitional equation for `Combinatorics.shiftZeroStar`. -/
theorem shiftZeroStar_def {k : ℕ} (hk : 2 ≤ k) (α : Ultrafilter (NonzeroHead k)) :
    shiftZeroStar hk α = α.map (projNonzeroHead (by omega) (Nat.sub_le k 1)) := by rfl

/-- Definitional equation for `Combinatorics.shiftZeroStarIter`. -/
theorem shiftZeroStarIter_def {k : ℕ} (j : ℕ) (hj : j < k) (α : Ultrafilter (NonzeroHead k)) :
    shiftZeroStarIter j hj α =
      α.map (projNonzeroHead (Nat.sub_pos_of_lt hj) (Nat.sub_le k j)) := by rfl

/-- Continuity of `Combinatorics.shiftZeroStar`. -/
theorem continuous_shiftZeroStar {k : ℕ} (hk : 2 ≤ k) :
    Continuous (shiftZeroStar hk) :=
  continuous_ultrafilter_map _

/-- Continuity of `Combinatorics.shiftZeroStarIter`. -/
theorem continuous_shiftZeroStarIter {k : ℕ} (j : ℕ) (hj : j < k) :
    Continuous (shiftZeroStarIter j hj) :=
  continuous_ultrafilter_map _

@[simp]
theorem shiftZeroStarIter_zero {k : ℕ} (hk : 0 < k) (α : Ultrafilter (NonzeroHead k)) :
    shiftZeroStarIter 0 hk α = α := by
  have hid : (fun x : NonzeroHead k ↦ projNonzeroHead (Nat.sub_pos_of_lt hk) (Nat.sub_le k 0) x) =
      id := by
    funext x
    ext i
    simp
  rw [shiftZeroStarIter]
  change α.map (fun x : NonzeroHead k ↦ projNonzeroHead (Nat.sub_pos_of_lt hk) (Nat.sub_le k 0) x) =
    α
  rw [hid, Ultrafilter.map_id]

/-- Identification of `(T^*)^1` with `T^*`. -/
theorem shiftZeroStarIter_one {k : ℕ} (hk : 1 < k) (α : Ultrafilter (NonzeroHead k)) :
    shiftZeroStarIter 1 hk α = shiftZeroStar (by omega : 2 ≤ k) α := by rfl

/-- `T^*` is an additive ultrafilter homomorphism on `U(X_k)` (`k ≥ 2`). -/
theorem shiftZeroStar_add {k : ℕ} (hk : 2 ≤ k) (α β : Ultrafilter (NonzeroHead k)) :
    shiftZeroStar hk (α + β) = shiftZeroStar hk α + shiftZeroStar hk β := by
  refine Ultrafilter.ext fun s ↦ ?_
  change (∀ᶠ x in (α + β : Filter (NonzeroHead k)),
      projNonzeroHead (by omega) (Nat.sub_le k 1) x ∈ s) ↔
    (∀ᶠ y in (shiftZeroStar hk α + shiftZeroStar hk β : Filter (NonzeroHead (k - 1))), y ∈ s)
  simp only [Ultrafilter.eventually_add, shiftZeroStar, Ultrafilter.coe_map,
    Filter.eventually_map, map_add]

/-- Zero-padded pushforward of `(T^*)^j α` agrees with the `T^j`-pushforward of `α` in
`Ultrafilter (Fin k → ℕ)`. -/
theorem map_padFin_shiftZeroStarIter {k : ℕ} (j : ℕ) (hj : j < k)
    (α : Ultrafilter (NonzeroHead k)) :
    (shiftZeroStarIter j hj α).map
        (fun x : NonzeroHead (k - j) ↦ padFin (Nat.sub_le k j) (x : Fin (k - j) → ℕ)) =
      α.map (fun x : NonzeroHead k ↦ (shiftZero k)^[j] (x : Fin k → ℕ)) := by
  refine Ultrafilter.ext fun s ↦ ?_
  change (∀ᶠ x in (α : Filter (NonzeroHead k)),
      padFin (Nat.sub_le k j)
        ((projNonzeroHead (Nat.sub_pos_of_lt hj) (Nat.sub_le k j) x).1) ∈ s) ↔
    (∀ᶠ x in (α : Filter (NonzeroHead k)), (shiftZero k)^[j] x.1 ∈ s)
  simp only [coe_projNonzeroHead, padFin_projFin_eq_iterate_shiftZero hj.le]

/-- Left heterogeneous addition `U(X_j) × U(X_k) → U(X_k)` for `j ≤ k`. -/
def hetAddLeftUF {j k : ℕ} (hjk : j ≤ k) (α : Ultrafilter (NonzeroHead j))
    (β : Ultrafilter (NonzeroHead k)) : Ultrafilter (NonzeroHead k) :=
  α.bind fun x ↦ β.map (hetAddLeftNonzeroHead hjk x)

/-- Membership characterization for `Combinatorics.hetAddLeftUF`. -/
@[simp]
theorem mem_hetAddLeftUF_iff {j k : ℕ} (hjk : j ≤ k) (α : Ultrafilter (NonzeroHead j))
    (β : Ultrafilter (NonzeroHead k)) (s : Set (NonzeroHead k)) :
    s ∈ hetAddLeftUF hjk α β ↔
      ∀ᶠ x in (α : Filter (NonzeroHead j)),
        ∀ᶠ y in (β : Filter (NonzeroHead k)), hetAddLeftNonzeroHead hjk x y ∈ s := by rfl

/-- Right heterogeneous addition `U(X_k) × U(X_j) → U(X_k)` for `j ≤ k`. -/
def hetAddRightUF {j k : ℕ} (hjk : j ≤ k) (α : Ultrafilter (NonzeroHead k))
    (β : Ultrafilter (NonzeroHead j)) : Ultrafilter (NonzeroHead k) :=
  α.bind fun x ↦ β.map (hetAddRightNonzeroHead hjk x)

/-- Membership characterization for `Combinatorics.hetAddRightUF`. -/
@[simp]
theorem mem_hetAddRightUF_iff {j k : ℕ} (hjk : j ≤ k) (α : Ultrafilter (NonzeroHead k))
    (β : Ultrafilter (NonzeroHead j)) (s : Set (NonzeroHead k)) :
    s ∈ hetAddRightUF hjk α β ↔
      ∀ᶠ x in (α : Filter (NonzeroHead k)),
        ∀ᶠ y in (β : Filter (NonzeroHead j)), hetAddRightNonzeroHead hjk x y ∈ s := by rfl

/-- Left continuity of `Combinatorics.hetAddLeftUF` in its first argument. -/
theorem continuous_hetAddLeftUF_left {j k : ℕ} (hjk : j ≤ k)
    (β : Ultrafilter (NonzeroHead k)) :
    Continuous (fun α : Ultrafilter (NonzeroHead j) ↦ hetAddLeftUF hjk α β) :=
  continuous_ultrafilter_bind_left (hetAddLeftNonzeroHead hjk) β

/-- Left continuity of `Combinatorics.hetAddRightUF` in its first argument. -/
theorem continuous_hetAddRightUF_left {j k : ℕ} (hjk : j ≤ k)
    (β : Ultrafilter (NonzeroHead j)) :
    Continuous (fun α : Ultrafilter (NonzeroHead k) ↦ hetAddRightUF hjk α β) :=
  continuous_ultrafilter_bind_left (hetAddRightNonzeroHead hjk) β

@[simp]
theorem hetAddLeftUF_self {k : ℕ} (α β : Ultrafilter (NonzeroHead k)) :
    hetAddLeftUF le_rfl α β = α + β := by
  refine Ultrafilter.ext fun s ↦ ?_
  change (∀ᶠ x in (α : Filter (NonzeroHead k)),
      ∀ᶠ y in (β : Filter (NonzeroHead k)), hetAddLeftNonzeroHead le_rfl x y ∈ s) ↔
    (∀ᶠ x in (α : Filter (NonzeroHead k)), ∀ᶠ y in (β : Filter (NonzeroHead k)), x + y ∈ s)
  have heq : ∀ x y : NonzeroHead k, hetAddLeftNonzeroHead le_rfl x y = x + y := fun x y ↦ by
    ext i; simp
  simp only [heq]

@[simp]
theorem hetAddRightUF_self {k : ℕ} (α β : Ultrafilter (NonzeroHead k)) :
    hetAddRightUF le_rfl α β = α + β := by
  refine Ultrafilter.ext fun s ↦ ?_
  change (∀ᶠ x in (α : Filter (NonzeroHead k)),
      ∀ᶠ y in (β : Filter (NonzeroHead k)), hetAddRightNonzeroHead le_rfl x y ∈ s) ↔
    (∀ᶠ x in (α : Filter (NonzeroHead k)), ∀ᶠ y in (β : Filter (NonzeroHead k)), x + y ∈ s)
  have heq : ∀ x y : NonzeroHead k, hetAddRightNonzeroHead le_rfl x y = x + y := fun x y ↦ by
    ext i; simp
  simp only [heq]

/-- Embedding `hetAddLeftUF` into `Ultrafilter (Fin k → ℕ)`. -/
theorem map_toFin_hetAddLeftUF {j k : ℕ} (hjk : j ≤ k) (α : Ultrafilter (NonzeroHead j))
    (β : Ultrafilter (NonzeroHead k)) :
    (hetAddLeftUF hjk α β).map (fun x : NonzeroHead k ↦ (x : Fin k → ℕ)) =
      α.map (fun x : NonzeroHead j ↦ padFin hjk (x : Fin j → ℕ)) +
        β.map (fun x : NonzeroHead k ↦ (x : Fin k → ℕ)) := by
  refine Ultrafilter.ext fun s ↦ ?_
  change (∀ᶠ x in (α : Filter (NonzeroHead j)), ∀ᶠ y in (β : Filter (NonzeroHead k)),
      (hetAddLeftNonzeroHead hjk x y).1 ∈ s) ↔
    s ∈ α.map (fun x : NonzeroHead j ↦ padFin hjk (x : Fin j → ℕ)) +
      β.map (fun x : NonzeroHead k ↦ (x : Fin k → ℕ))
  have hR : s ∈ α.map (fun x : NonzeroHead j ↦ padFin hjk (x : Fin j → ℕ)) +
      β.map (fun x : NonzeroHead k ↦ (x : Fin k → ℕ)) ↔
      ∀ᶠ x in (α : Filter (NonzeroHead j)), ∀ᶠ y in (β : Filter (NonzeroHead k)),
        padFin hjk x.1 + y.1 ∈ s := Iff.rfl
  rw [hR]
  simp only [coe_hetAddLeftNonzeroHead]

/-- Embedding `hetAddRightUF` into `Ultrafilter (Fin k → ℕ)`. -/
theorem map_toFin_hetAddRightUF {j k : ℕ} (hjk : j ≤ k) (α : Ultrafilter (NonzeroHead k))
    (β : Ultrafilter (NonzeroHead j)) :
    (hetAddRightUF hjk α β).map (fun x : NonzeroHead k ↦ (x : Fin k → ℕ)) =
      α.map (fun x : NonzeroHead k ↦ (x : Fin k → ℕ)) +
        β.map (fun x : NonzeroHead j ↦ padFin hjk (x : Fin j → ℕ)) := by
  refine Ultrafilter.ext fun s ↦ ?_
  change (∀ᶠ x in (α : Filter (NonzeroHead k)), ∀ᶠ y in (β : Filter (NonzeroHead j)),
      (hetAddRightNonzeroHead hjk x y).1 ∈ s) ↔
    s ∈ α.map (fun x : NonzeroHead k ↦ (x : Fin k → ℕ)) +
      β.map (fun x : NonzeroHead j ↦ padFin hjk (x : Fin j → ℕ))
  have hR : s ∈ α.map (fun x : NonzeroHead k ↦ (x : Fin k → ℕ)) +
      β.map (fun x : NonzeroHead j ↦ padFin hjk (x : Fin j → ℕ)) ↔
      ∀ᶠ x in (α : Filter (NonzeroHead k)), ∀ᶠ y in (β : Filter (NonzeroHead j)),
        x.1 + padFin hjk y.1 ∈ s := Iff.rfl
  rw [hR]
  simp only [coe_hetAddRightNonzeroHead]

/-- Interaction of `shiftZeroStar` with left heterogeneous addition from `k = 1`. -/
theorem shiftZeroStar_hetAddLeftUF_one {k : ℕ} (hk : 2 ≤ k)
    (α : Ultrafilter (NonzeroHead 1)) (β : Ultrafilter (NonzeroHead k)) :
    shiftZeroStar hk (hetAddLeftUF (by omega : 1 ≤ k) α β) = shiftZeroStar hk β := by
  refine Ultrafilter.ext fun s ↦ ?_
  change (∀ᶠ x in (α : Filter (NonzeroHead 1)), ∀ᶠ y in (β : Filter (NonzeroHead k)),
      projNonzeroHead (by omega) (Nat.sub_le k 1)
        (hetAddLeftNonzeroHead (by omega : 1 ≤ k) x y) ∈ s) ↔
    (∀ᶠ y in (β : Filter (NonzeroHead k)), projNonzeroHead (by omega) (Nat.sub_le k 1) y ∈ s)
  have heq : ∀ (x : NonzeroHead 1) (y : NonzeroHead k),
      projNonzeroHead (by omega) (Nat.sub_le k 1)
          (hetAddLeftNonzeroHead (by omega : 1 ≤ k) x y) =
        projNonzeroHead (by omega) (Nat.sub_le k 1) y := by
    intro x y
    refine Subtype.ext ?_
    simp [projFin_padFin_one hk]
  simp only [heq, Filter.eventually_const]

/-- Interaction of `shiftZeroStar` with right heterogeneous addition from `k = 1`. -/
theorem shiftZeroStar_hetAddRightUF_one {k : ℕ} (hk : 2 ≤ k)
    (α : Ultrafilter (NonzeroHead k)) (β : Ultrafilter (NonzeroHead 1)) :
    shiftZeroStar hk (hetAddRightUF (by omega : 1 ≤ k) α β) = shiftZeroStar hk α := by
  refine Ultrafilter.ext fun s ↦ ?_
  change (∀ᶠ x in (α : Filter (NonzeroHead k)), ∀ᶠ y in (β : Filter (NonzeroHead 1)),
      projNonzeroHead (by omega) (Nat.sub_le k 1)
        (hetAddRightNonzeroHead (by omega : 1 ≤ k) x y) ∈ s) ↔
    (∀ᶠ x in (α : Filter (NonzeroHead k)), projNonzeroHead (by omega) (Nat.sub_le k 1) x ∈ s)
  have heq : ∀ (x : NonzeroHead k) (y : NonzeroHead 1),
      projNonzeroHead (by omega) (Nat.sub_le k 1)
          (hetAddRightNonzeroHead (by omega : 1 ≤ k) x y) =
        projNonzeroHead (by omega) (Nat.sub_le k 1) x := by
    intro x y
    refine Subtype.ext ?_
    simp [projFin_padFin_one hk]
  simp only [heq, Filter.eventually_const]

/-- Interaction of `shiftZeroStar` with left heterogeneous addition for `2 ≤ j ≤ k`. -/
theorem shiftZeroStar_hetAddLeftUF_two_le {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k)
    (α : Ultrafilter (NonzeroHead j)) (β : Ultrafilter (NonzeroHead k)) :
    shiftZeroStar (hj.trans hjk) (hetAddLeftUF hjk α β) =
      hetAddLeftUF (by omega : j - 1 ≤ k - 1) (shiftZeroStar hj α)
        (shiftZeroStar (hj.trans hjk) β) := by
  refine Ultrafilter.ext fun s ↦ ?_
  change (∀ᶠ x in (α : Filter (NonzeroHead j)), ∀ᶠ y in (β : Filter (NonzeroHead k)),
      projNonzeroHead (by omega) (Nat.sub_le k 1) (hetAddLeftNonzeroHead hjk x y) ∈ s) ↔
    (∀ᶠ x in (α : Filter (NonzeroHead j)), ∀ᶠ y in (β : Filter (NonzeroHead k)),
      hetAddLeftNonzeroHead (by omega : j - 1 ≤ k - 1)
        (projNonzeroHead (by omega) (Nat.sub_le j 1) x)
        (projNonzeroHead (by omega) (Nat.sub_le k 1) y) ∈ s)
  have heq : ∀ (x : NonzeroHead j) (y : NonzeroHead k),
      projNonzeroHead (by omega) (Nat.sub_le k 1) (hetAddLeftNonzeroHead hjk x y) =
        hetAddLeftNonzeroHead (by omega : j - 1 ≤ k - 1)
          (projNonzeroHead (by omega) (Nat.sub_le j 1) x)
          (projNonzeroHead (by omega) (Nat.sub_le k 1) y) := by
    intro x y
    refine Subtype.ext ?_
    simpa [coe_projNonzeroHead, coe_hetAddLeftNonzeroHead, map_add] using
      congrArg (· + projFin (Nat.sub_le k 1) (y : Fin k → ℕ))
        (projFin_padFin_of_two_le hj hjk (x : Fin j → ℕ))
  simp only [heq]

/-- Interaction of `shiftZeroStar` with right heterogeneous addition for `2 ≤ j ≤ k`. -/
theorem shiftZeroStar_hetAddRightUF_two_le {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k)
    (α : Ultrafilter (NonzeroHead k)) (β : Ultrafilter (NonzeroHead j)) :
    shiftZeroStar (hj.trans hjk) (hetAddRightUF hjk α β) =
      hetAddRightUF (by omega : j - 1 ≤ k - 1) (shiftZeroStar (hj.trans hjk) α)
        (shiftZeroStar hj β) := by
  refine Ultrafilter.ext fun s ↦ ?_
  change (∀ᶠ x in (α : Filter (NonzeroHead k)), ∀ᶠ y in (β : Filter (NonzeroHead j)),
      projNonzeroHead (by omega) (Nat.sub_le k 1) (hetAddRightNonzeroHead hjk x y) ∈ s) ↔
    (∀ᶠ x in (α : Filter (NonzeroHead k)), ∀ᶠ y in (β : Filter (NonzeroHead j)),
      hetAddRightNonzeroHead (by omega : j - 1 ≤ k - 1)
        (projNonzeroHead (by omega) (Nat.sub_le k 1) x)
        (projNonzeroHead (by omega) (Nat.sub_le j 1) y) ∈ s)
  have heq : ∀ (x : NonzeroHead k) (y : NonzeroHead j),
      projNonzeroHead (by omega) (Nat.sub_le k 1) (hetAddRightNonzeroHead hjk x y) =
        hetAddRightNonzeroHead (by omega : j - 1 ≤ k - 1)
          (projNonzeroHead (by omega) (Nat.sub_le k 1) x)
          (projNonzeroHead (by omega) (Nat.sub_le j 1) y) := by
    intro x y
    refine Subtype.ext ?_
    simpa [coe_projNonzeroHead, coe_hetAddRightNonzeroHead, map_add] using
      congrArg (projFin (Nat.sub_le k 1) (x : Fin k → ℕ) + ·)
        (projFin_padFin_of_two_le hj hjk (y : Fin j → ℕ))
  simp only [heq]

end AdditiveUltrafilterShifts

section MultiplicativeUltrafilterShifts

private lemma pnat_mul_ne_one_left {a b : ℕ+} (hb : b ≠ 1) : a * b ≠ 1 := by
  intro hab
  have hb1 : (b : ℕ) ≠ 1 := fun h ↦ hb (PNat.coe_inj.mp h)
  have hb2 : 2 ≤ (b : ℕ) := by have := b.pos; omega
  have ha1 : 1 ≤ (a : ℕ) := a.pos
  have hab' : (a : ℕ) * (b : ℕ) = 1 := congrArg PNat.val hab
  have hle : 2 ≤ (a : ℕ) * (b : ℕ) := le_trans hb2 (Nat.le_mul_of_pos_left _ ha1)
  omega

/-- Coordinate prefix projection `(Fin k → ℕ+) →* (Fin j → ℕ+)` for `j ≤ k`. -/
def projFinMul {j k : ℕ} (hjk : j ≤ k) : (Fin k → ℕ+) →* (Fin j → ℕ+) where
  toFun x i := x ⟨i.1, lt_of_lt_of_le i.2 hjk⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem projFinMul_apply {j k : ℕ} (hjk : j ≤ k) (x : Fin k → ℕ+) (i : Fin j) :
    projFinMul hjk x i = x ⟨i.1, lt_of_lt_of_le i.2 hjk⟩ := by rfl

/-- One-padding homomorphism `(Fin j → ℕ+) →* (Fin k → ℕ+)` prepending `k - j` ones for
`j ≤ k`. -/
def padFinMul {j k : ℕ} (hjk : j ≤ k) : (Fin j → ℕ+) →* (Fin k → ℕ+) where
  toFun x i := if h : k - j ≤ i.1 then x ⟨i.1 - (k - j), by omega⟩ else 1
  map_one' := by ext i; split_ifs <;> rfl
  map_mul' x y := by ext i; by_cases h : k ≤ i.1 + j <;> simp [h]

@[simp]
theorem padFinMul_apply {j k : ℕ} (hjk : j ≤ k) (x : Fin j → ℕ+) (i : Fin k) :
    padFinMul hjk x i = if h : k - j ≤ i.1 then x ⟨i.1 - (k - j), by omega⟩ else 1 := by rfl

@[simp]
theorem padFinMul_self (k : ℕ) (x : Fin k → ℕ+) : padFinMul le_rfl x = x := by
  ext i
  simp

/-- Prefix projection `NonOneHead k →ₙ* NonOneHead j` for `0 < j ≤ k`. -/
def projNonOneHead {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    NonOneHead k →ₙ* NonOneHead j where
  toFun x := NonOneHead.mk hj (projFinMul hjk (x : Fin k → ℕ+))
    (x.head_ne_one (lt_of_lt_of_le hj hjk))
  map_mul' x y := Subtype.ext <| by
    calc
      (NonOneHead.mk hj (projFinMul hjk ((x * y : NonOneHead k) : Fin k → ℕ+))
          ((x * y).head_ne_one (lt_of_lt_of_le hj hjk)) : Fin j → ℕ+)
          = projFinMul hjk ((x * y : NonOneHead k) : Fin k → ℕ+) := NonOneHead.coe_mk _ _ _
      _ = projFinMul hjk ((x : Fin k → ℕ+) * (y : Fin k → ℕ+)) := by rw [MulMemClass.coe_mul]
      _ = projFinMul hjk (x : Fin k → ℕ+) * projFinMul hjk (y : Fin k → ℕ+) := map_mul _ _ _
      _ = (NonOneHead.mk hj (projFinMul hjk (x : Fin k → ℕ+))
              (x.head_ne_one (lt_of_lt_of_le hj hjk)) : Fin j → ℕ+) *
            (NonOneHead.mk hj (projFinMul hjk (y : Fin k → ℕ+))
              (y.head_ne_one (lt_of_lt_of_le hj hjk)) : Fin j → ℕ+) :=
          congrArg₂ (· * ·) (NonOneHead.coe_mk _ _ _).symm (NonOneHead.coe_mk _ _ _).symm
      _ = ((NonOneHead.mk hj (projFinMul hjk (x : Fin k → ℕ+))
              (x.head_ne_one (lt_of_lt_of_le hj hjk)) *
            NonOneHead.mk hj (projFinMul hjk (y : Fin k → ℕ+))
              (y.head_ne_one (lt_of_lt_of_le hj hjk)) : NonOneHead j) : Fin j → ℕ+) := by
          rw [MulMemClass.coe_mul]

@[simp]
theorem coe_projNonOneHead {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) (x : NonOneHead k) :
    (projNonOneHead hj hjk x : Fin j → ℕ+) = projFinMul hjk (x : Fin k → ℕ+) := by
  dsimp [projNonOneHead]
  exact NonOneHead.coe_mk _ _ _

/-- Heterogeneous multiplication `(m₁, …, m_j) * (n₁, …, n_k)` mapping `Y_j × Y_k → Y_k` for
`j ≤ k`. -/
def hetMulLeftNonOneHead {j k : ℕ} (hjk : j ≤ k) (x : NonOneHead j) (y : NonOneHead k) :
    NonOneHead k :=
  NonOneHead.mk y.pos (padFinMul hjk (x : Fin j → ℕ+) * (y : Fin k → ℕ+))
    (pnat_mul_ne_one_left (y.head_ne_one y.pos))

@[simp]
theorem coe_hetMulLeftNonOneHead {j k : ℕ} (hjk : j ≤ k) (x : NonOneHead j)
    (y : NonOneHead k) :
    (hetMulLeftNonOneHead hjk x y : Fin k → ℕ+) =
      padFinMul hjk (x : Fin j → ℕ+) * (y : Fin k → ℕ+) := by
  simp [hetMulLeftNonOneHead]

/-- Heterogeneous multiplication `(n₁, …, n_k) * (m₁, …, m_j)` mapping `Y_k × Y_j → Y_k` for
`j ≤ k`. -/
def hetMulRightNonOneHead {j k : ℕ} (hjk : j ≤ k) (x : NonOneHead k) (y : NonOneHead j) :
    NonOneHead k :=
  NonOneHead.mk x.pos ((x : Fin k → ℕ+) * padFinMul hjk (y : Fin j → ℕ+))
    (by
      have hx := x.head_ne_one x.pos
      have hcomm : ((x : Fin k → ℕ+) * padFinMul hjk (y : Fin j → ℕ+)) ⟨0, x.pos⟩ =
          padFinMul hjk (y : Fin j → ℕ+) ⟨0, x.pos⟩ * (x : Fin k → ℕ+) ⟨0, x.pos⟩ := by
        rw [Pi.mul_apply, mul_comm]
      rw [hcomm]
      exact pnat_mul_ne_one_left hx)

@[simp]
theorem coe_hetMulRightNonOneHead {j k : ℕ} (hjk : j ≤ k) (x : NonOneHead k)
    (y : NonOneHead j) :
    (hetMulRightNonOneHead hjk x y : Fin k → ℕ+) =
      (x : Fin k → ℕ+) * padFinMul hjk (y : Fin j → ℕ+) := by
  simp [hetMulRightNonOneHead]

/-- Induced Stone--Čech multiplicative shift `S^* : U(Y_k) → U(Y_{k-1})` for `k ≥ 2`. -/
def shiftOneStar {k : ℕ} (hk : 2 ≤ k) (α : Ultrafilter (NonOneHead k)) :
    Ultrafilter (NonOneHead (k - 1)) :=
  α.map (projNonOneHead (by omega) (Nat.sub_le k 1))

/-- Iterated Stone--Čech multiplicative shift `(S^*)^j : U(Y_k) → U(Y_{k-j})` for `0 ≤ j < k`. -/
def shiftOneStarIter {k : ℕ} (j : ℕ) (hj : j < k) (α : Ultrafilter (NonOneHead k)) :
    Ultrafilter (NonOneHead (k - j)) :=
  α.map (projNonOneHead (Nat.sub_pos_of_lt hj) (Nat.sub_le k j))

/-- Continuity of `Combinatorics.shiftOneStar`. -/
theorem continuous_shiftOneStar {k : ℕ} (hk : 2 ≤ k) :
    Continuous (shiftOneStar hk) :=
  continuous_ultrafilter_map _

/-- Left heterogeneous multiplication `U(Y_j) × U(Y_k) → U(Y_k)` for `j ≤ k`. -/
def hetMulLeftUF {j k : ℕ} (hjk : j ≤ k) (α : Ultrafilter (NonOneHead j))
    (β : Ultrafilter (NonOneHead k)) : Ultrafilter (NonOneHead k) :=
  α.bind fun x ↦ β.map (hetMulLeftNonOneHead hjk x)

/-- Right heterogeneous multiplication `U(Y_k) × U(Y_j) → U(Y_k)` for `j ≤ k`. -/
def hetMulRightUF {j k : ℕ} (hjk : j ≤ k) (α : Ultrafilter (NonOneHead k))
    (β : Ultrafilter (NonOneHead j)) : Ultrafilter (NonOneHead k) :=
  α.bind fun x ↦ β.map (hetMulRightNonOneHead hjk x)

/-- Left continuity of `Combinatorics.hetMulLeftUF` in its first argument. -/
theorem continuous_hetMulLeftUF_left {j k : ℕ} (hjk : j ≤ k)
    (β : Ultrafilter (NonOneHead k)) :
    Continuous (fun α : Ultrafilter (NonOneHead j) ↦ hetMulLeftUF hjk α β) :=
  continuous_ultrafilter_bind_left (hetMulLeftNonOneHead hjk) β

/-- Left continuity of `Combinatorics.hetMulRightUF` in its first argument. -/
theorem continuous_hetMulRightUF_left {j k : ℕ} (hjk : j ≤ k)
    (β : Ultrafilter (NonOneHead j)) :
    Continuous (fun α : Ultrafilter (NonOneHead k) ↦ hetMulRightUF hjk α β) :=
  continuous_ultrafilter_bind_left (hetMulRightNonOneHead hjk) β

@[simp]
theorem hetMulLeftUF_self {k : ℕ} (α β : Ultrafilter (NonOneHead k)) :
    hetMulLeftUF le_rfl α β = α * β := by
  refine Ultrafilter.ext fun s ↦ ?_
  change (∀ᶠ x in (α : Filter (NonOneHead k)),
      ∀ᶠ y in (β : Filter (NonOneHead k)), hetMulLeftNonOneHead le_rfl x y ∈ s) ↔
    (∀ᶠ x in (α : Filter (NonOneHead k)), ∀ᶠ y in (β : Filter (NonOneHead k)), x * y ∈ s)
  have heq : ∀ x y : NonOneHead k, hetMulLeftNonOneHead le_rfl x y = x * y := fun x y ↦ by
    ext i; simp
  simp only [heq]

@[simp]
theorem hetMulRightUF_self {k : ℕ} (α β : Ultrafilter (NonOneHead k)) :
    hetMulRightUF le_rfl α β = α * β := by
  refine Ultrafilter.ext fun s ↦ ?_
  change (∀ᶠ x in (α : Filter (NonOneHead k)),
      ∀ᶠ y in (β : Filter (NonOneHead k)), hetMulRightNonOneHead le_rfl x y ∈ s) ↔
    (∀ᶠ x in (α : Filter (NonOneHead k)), ∀ᶠ y in (β : Filter (NonOneHead k)), x * y ∈ s)
  have heq : ∀ x y : NonOneHead k, hetMulRightNonOneHead le_rfl x y = x * y := fun x y ↦ by
    ext i; simp
  simp only [heq]

end MultiplicativeUltrafilterShifts

end Combinatorics

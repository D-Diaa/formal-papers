module

public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Basic

/-!
# Additive and Multiplicative Shifts and Head-Constrained Subsemigroups

This module defines the coordinate right shifts and head-constrained subsemigroups underlying
Gowers' additive and multiplicative subspace Ramsey theory on `ℕ₀^k` and `ℕ₊^k` (Gowers 1992):

1. **Additive shift and nonzero-head subsemigroup `X_k`**:
   - `Combinatorics.shiftZero`: the additive right shift `T(n₁, …, n_k) = (0, n₁, …, n_{k-1})`
     on `Fin k → ℕ`, packaged as the additive monoid homomorphism `Combinatorics.shiftZeroHom`.
   - `Combinatorics.nonzeroHeadSet`: the complement `X_k = ℕ₀^k \ T(ℕ₀^k) = {x | x₀ ≠ 0}`
     (`Combinatorics.compl_range_shiftZero`), forming the additive subsemigroup
     `Combinatorics.nonzeroHeadSubsemigroup` (`Combinatorics.NonzeroHead`), together with
     `Combinatorics.NonzeroHead.equivPNatOfOne : NonzeroHead 1 ≃+ ℕ+`.
2. **Multiplicative shift and nonunit-head subsemigroup `Y_k`**:
   - `Combinatorics.shiftOne`: the multiplicative right shift `S(n₁, …, n_k) = (1, n₁, …, n_{k-1})`
     on `Fin k → ℕ+`, packaged as `Combinatorics.shiftOneHom`.
   - `Combinatorics.nonOneHeadSet`: the complement `Y_k = ℕ₊^k \ S(ℕ₊^k) = {x | x₀ ≠ 1}`
     (`Combinatorics.compl_range_shiftOne`), forming `Combinatorics.nonOneHeadSubsemigroup`
     (`Combinatorics.NonOneHead`).
3. **Canonical embeddings**:
   - `Combinatorics.pnatTupleToNonzeroHead` embedding `Fin k → ℕ+` into `NonzeroHead k` (`k > 0`)
     and `Combinatorics.nonOneHeadToNonzeroHead` embedding `NonOneHead k` into `NonzeroHead k`.

## Main declarations

- `Combinatorics.shiftZero`, `Combinatorics.shiftZeroHom`, `Combinatorics.shiftZero_iterate`,
  `Combinatorics.nonzeroHeadSet`, `Combinatorics.compl_range_shiftZero`,
  `Combinatorics.nonzeroHeadSubsemigroup`, `Combinatorics.NonzeroHead`,
  `Combinatorics.NonzeroHead.mk`, `Combinatorics.NonzeroHead.equivPNatOfOne`.
- `Combinatorics.shiftOne`, `Combinatorics.shiftOneHom`, `Combinatorics.shiftOne_iterate`,
  `Combinatorics.nonOneHeadSet`, `Combinatorics.compl_range_shiftOne`,
  `Combinatorics.nonOneHeadSubsemigroup`, `Combinatorics.NonOneHead`, `Combinatorics.NonOneHead.mk`.
- `Combinatorics.pnatTupleToNonzeroHead`, `Combinatorics.nonOneHeadToNonzeroHead`.
-/

public section

namespace Combinatorics

section AdditiveShift

/-- The additive zero-inserting right shift `T(n₁, …, n_k) = (0, n₁, …, n_{k-1})` on
`Fin k → ℕ`. -/
def shiftZero (k : ℕ) (x : Fin k → ℕ) : Fin k → ℕ :=
  fun i ↦ if 0 < i.1 then x ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 0

/-- Definitional equation for `Combinatorics.shiftZero`. -/
theorem shiftZero_def (k : ℕ) :
    shiftZero k = fun x i ↦
      if 0 < i.1 then x ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 0 := by rfl

@[simp]
theorem shiftZero_apply_zero {k : ℕ} (hk : 0 < k) (x : Fin k → ℕ) :
    shiftZero k x ⟨0, hk⟩ = 0 := by
  simp [shiftZero]

@[simp]
theorem shiftZero_apply_succ {k : ℕ} (x : Fin k → ℕ) {i : ℕ} (hi : i + 1 < k) :
    shiftZero k x ⟨i + 1, hi⟩ = x ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  simp [shiftZero]

@[simp]
theorem shiftZero_zero (k : ℕ) : shiftZero k 0 = 0 := by
  ext i
  by_cases h : 0 < i.1 <;> simp [shiftZero, h]

@[simp]
theorem shiftZero_add {k : ℕ} (x y : Fin k → ℕ) :
    shiftZero k (x + y) = shiftZero k x + shiftZero k y := by
  ext i
  by_cases h : 0 < i.1 <;> simp [shiftZero, h]

/-- The additive monoid homomorphism induced by `Combinatorics.shiftZero`. -/
def shiftZeroHom (k : ℕ) : (Fin k → ℕ) →+ (Fin k → ℕ) where
  toFun := shiftZero k
  map_zero' := shiftZero_zero k
  map_add' := shiftZero_add

/-- Definitional equation for `Combinatorics.shiftZeroHom`. -/
theorem shiftZeroHom_def (k : ℕ) :
    (shiftZeroHom k : (Fin k → ℕ) → (Fin k → ℕ)) = shiftZero k := by rfl

@[simp]
theorem shiftZeroHom_apply (k : ℕ) (x : Fin k → ℕ) :
    shiftZeroHom k x = shiftZero k x := by rfl

/-- Explicit coordinate formula for iterates of `Combinatorics.shiftZero`. -/
theorem shiftZero_iterate (k r : ℕ) (x : Fin k → ℕ) (i : Fin k) :
    (shiftZero k)^[r] x i =
      if r ≤ i.1 then x ⟨i.1 - r, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 0 := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    by_cases h0 : 0 < i.1
    · have heq : (shiftZero k ((shiftZero k)^[r] x)) i =
          (shiftZero k)^[r] x ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
        simp [shiftZero, h0]
      rw [heq, ih ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩]
      by_cases hr : r + 1 ≤ i.1
      · have hr' : r ≤ i.1 - 1 := by omega
        simp only [hr, hr', ↓reduceIte]
        congr 1
        ext
        dsimp
        omega
      · have hr' : ¬ r ≤ i.1 - 1 := by omega
        simp [hr, hr']
    · have h0' : i.1 = 0 := Nat.eq_zero_of_not_pos h0
      have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.2
      have hi0 : i = ⟨0, hk⟩ := Fin.ext h0'
      rw [hi0, shiftZero_apply_zero hk]
      simp

/-- The set `X_k = ℕ₀^k \ T(ℕ₀^k) = {x : Fin k → ℕ | x₀ ≠ 0}` (empty for `k = 0`). -/
def nonzeroHeadSet (k : ℕ) : Set (Fin k → ℕ) :=
  {x | ∃ h : 0 < k, 0 < x ⟨0, h⟩}

/-- Definitional equation for `Combinatorics.nonzeroHeadSet`. -/
theorem nonzeroHeadSet_def (k : ℕ) :
    nonzeroHeadSet k = {x : Fin k → ℕ | ∃ h : 0 < k, 0 < x ⟨0, h⟩} := by rfl

@[simp]
theorem mem_nonzeroHeadSet_iff {k : ℕ} {x : Fin k → ℕ} :
    x ∈ nonzeroHeadSet k ↔ ∃ h : 0 < k, 0 < x ⟨0, h⟩ := by rfl

/-- Exact complement-of-range identity `ℕ₀^k \ T(ℕ₀^k) = X_k`. -/
theorem compl_range_shiftZero (k : ℕ) : (Set.range (shiftZero k))ᶜ = nonzeroHeadSet k := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_range, mem_nonzeroHeadSet_iff]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun h ↦ False.elim (h ⟨fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩), fun ⟨h, _⟩ ↦ ?_⟩
    exact absurd h (Nat.lt_irrefl 0)
  · constructor
    · intro h
      refine ⟨hk, Nat.pos_of_ne_zero fun hx0 ↦ h ?_⟩
      refine ⟨fun i ↦ if hi : i.1 + 1 < k then x ⟨i.1 + 1, hi⟩ else 0, ?_⟩
      ext i
      by_cases hi0 : i.1 = 0
      · have hieq : i = ⟨0, hk⟩ := Fin.ext hi0
        subst hieq
        simp [hx0]
      · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
        simp only [shiftZero, hi_pos, ↓reduceIte]
        have heq_sub : (⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin k).1 + 1 < k := by
          dsimp
          omega
        simp only [heq_sub, ↓reduceDIte]
        congr 1
        ext
        dsimp
        omega
    · rintro ⟨_, hx⟩ ⟨y, rfl⟩
      rw [shiftZero_apply_zero hk] at hx
      exact Nat.lt_irrefl 0 hx

/-- The canonical additive subsemigroup `X_k ⊆ (Fin k → ℕ, +)` of nonzero-head tuples. -/
def nonzeroHeadSubsemigroup (k : ℕ) : AddSubsemigroup (Fin k → ℕ) where
  carrier := nonzeroHeadSet k
  add_mem' := by
    rintro x y ⟨hk, hx⟩ _
    exact ⟨hk, Nat.add_pos_left hx _⟩

/-- Definitional equation for `Combinatorics.nonzeroHeadSubsemigroup`. -/
theorem nonzeroHeadSubsemigroup_def (k : ℕ) :
    (nonzeroHeadSubsemigroup k : Set (Fin k → ℕ)) = nonzeroHeadSet k := by rfl

@[simp]
theorem mem_nonzeroHeadSubsemigroup_iff {k : ℕ} {x : Fin k → ℕ} :
    x ∈ nonzeroHeadSubsemigroup k ↔ ∃ h : 0 < k, 0 < x ⟨0, h⟩ := by rfl

/-- Canonical subtype carrier `↥(nonzeroHeadSubsemigroup k)` for `X_k`. -/
abbrev NonzeroHead (k : ℕ) : Type := nonzeroHeadSubsemigroup k

/-- Construct an element of `NonzeroHead k` from a tuple `x : Fin k → ℕ` with positive head. -/
def NonzeroHead.mk {k : ℕ} (hk : 0 < k) (x : Fin k → ℕ) (hx : 0 < x ⟨0, hk⟩) :
    NonzeroHead k :=
  ⟨x, hk, hx⟩

@[simp]
theorem NonzeroHead.coe_mk {k : ℕ} (hk : 0 < k) (x : Fin k → ℕ) (hx : 0 < x ⟨0, hk⟩) :
    ((NonzeroHead.mk hk x hx : NonzeroHead k) : Fin k → ℕ) = x := by rfl

/-- Positivity of the dimension `k` witnessed by any inhabitant of `NonzeroHead k`. -/
theorem NonzeroHead.pos {k : ℕ} (x : NonzeroHead k) : 0 < k :=
  x.2.choose

/-- Positivity of the initial coordinate of any `x : NonzeroHead k`. -/
theorem NonzeroHead.head_pos {k : ℕ} (x : NonzeroHead k) (hk : 0 < k := x.pos) :
    0 < (x : Fin k → ℕ) ⟨0, hk⟩ := by
  obtain ⟨_, h⟩ := x.2
  exact h

/-- `NonzeroHead k` is nonempty for every `0 < k`. -/
theorem NonzeroHead.nonempty {k : ℕ} (hk : 0 < k) : Nonempty (NonzeroHead k) :=
  ⟨NonzeroHead.mk hk (fun _ ↦ 1) Nat.one_pos⟩

/-- Additive semigroup isomorphism `NonzeroHead 1 ≃+ ℕ+` identifying `X₁` with `ℕ+`. -/
def NonzeroHead.equivPNatOfOne : NonzeroHead 1 ≃+ ℕ+ where
  toFun x := ⟨(x : Fin 1 → ℕ) 0, x.head_pos Nat.one_pos⟩
  invFun n := NonzeroHead.mk Nat.one_pos (fun _ ↦ n) n.pos
  left_inv x := Subtype.ext <| funext fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rfl
  right_inv _ := PNat.coe_inj.mp rfl
  map_add' _ _ := PNat.coe_inj.mp rfl

@[simp]
theorem NonzeroHead.equivPNatOfOne_apply_val (x : NonzeroHead 1) :
    (equivPNatOfOne x : ℕ) = (x : Fin 1 → ℕ) 0 := by rfl

@[simp]
theorem NonzeroHead.equivPNatOfOne_symm_apply (n : ℕ+) (i : Fin 1) :
    ((equivPNatOfOne.symm n : NonzeroHead 1) : Fin 1 → ℕ) i = (n : ℕ) := by rfl

end AdditiveShift

section MultiplicativeShift

/-- The multiplicative one-inserting right shift `S(n₁, …, n_k) = (1, n₁, …, n_{k-1})` on
`Fin k → ℕ+`. -/
def shiftOne (k : ℕ) (x : Fin k → ℕ+) : Fin k → ℕ+ :=
  fun i ↦ if 0 < i.1 then x ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 1

/-- Definitional equation for `Combinatorics.shiftOne`. -/
theorem shiftOne_def (k : ℕ) :
    shiftOne k = fun x i ↦
      if 0 < i.1 then x ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 1 := by rfl

@[simp]
theorem shiftOne_apply_zero {k : ℕ} (hk : 0 < k) (x : Fin k → ℕ+) :
    shiftOne k x ⟨0, hk⟩ = 1 := by
  simp [shiftOne]

@[simp]
theorem shiftOne_apply_succ {k : ℕ} (x : Fin k → ℕ+) {i : ℕ} (hi : i + 1 < k) :
    shiftOne k x ⟨i + 1, hi⟩ = x ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  simp [shiftOne]

@[simp]
theorem shiftOne_one (k : ℕ) : shiftOne k 1 = 1 := by
  ext i
  by_cases h : 0 < i.1 <;> simp [shiftOne, h]

@[simp]
theorem shiftOne_mul {k : ℕ} (x y : Fin k → ℕ+) :
    shiftOne k (x * y) = shiftOne k x * shiftOne k y := by
  ext i
  by_cases h : 0 < i.1 <;> simp [shiftOne, h]

/-- The monoid homomorphism induced by `Combinatorics.shiftOne`. -/
def shiftOneHom (k : ℕ) : (Fin k → ℕ+) →* (Fin k → ℕ+) where
  toFun := shiftOne k
  map_one' := shiftOne_one k
  map_mul' := shiftOne_mul

/-- Definitional equation for `Combinatorics.shiftOneHom`. -/
theorem shiftOneHom_def (k : ℕ) :
    (shiftOneHom k : (Fin k → ℕ+) → (Fin k → ℕ+)) = shiftOne k := by rfl

@[simp]
theorem shiftOneHom_apply (k : ℕ) (x : Fin k → ℕ+) : shiftOneHom k x = shiftOne k x := by rfl

/-- Explicit coordinate formula for iterates of `Combinatorics.shiftOne`. -/
theorem shiftOne_iterate (k r : ℕ) (x : Fin k → ℕ+) (i : Fin k) :
    (shiftOne k)^[r] x i =
      if r ≤ i.1 then x ⟨i.1 - r, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ else 1 := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    by_cases h0 : 0 < i.1
    · have heq : (shiftOne k ((shiftOne k)^[r] x)) i =
          (shiftOne k)^[r] x ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
        simp [shiftOne, h0]
      rw [heq, ih ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩]
      by_cases hr : r + 1 ≤ i.1
      · have hr' : r ≤ i.1 - 1 := by omega
        simp only [hr, hr', ↓reduceIte]
        congr 1
        ext
        dsimp
        omega
      · have hr' : ¬ r ≤ i.1 - 1 := by omega
        simp [hr, hr']
    · have h0' : i.1 = 0 := Nat.eq_zero_of_not_pos h0
      have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.2
      have hi0 : i = ⟨0, hk⟩ := Fin.ext h0'
      rw [hi0, shiftOne_apply_zero hk]
      simp

/-- The set `Y_k = ℕ₊^k \ S(ℕ₊^k) = {x : Fin k → ℕ+ | x₀ ≠ 1}` (empty for `k = 0`). -/
def nonOneHeadSet (k : ℕ) : Set (Fin k → ℕ+) :=
  {x | ∃ h : 0 < k, x ⟨0, h⟩ ≠ 1}

/-- Definitional equation for `Combinatorics.nonOneHeadSet`. -/
theorem nonOneHeadSet_def (k : ℕ) :
    nonOneHeadSet k = {x : Fin k → ℕ+ | ∃ h : 0 < k, x ⟨0, h⟩ ≠ 1} := by rfl

@[simp]
theorem mem_nonOneHeadSet_iff {k : ℕ} {x : Fin k → ℕ+} :
    x ∈ nonOneHeadSet k ↔ ∃ h : 0 < k, x ⟨0, h⟩ ≠ 1 := by rfl

/-- Exact complement-of-range identity `ℕ₊^k \ S(ℕ₊^k) = Y_k`. -/
theorem compl_range_shiftOne (k : ℕ) : (Set.range (shiftOne k))ᶜ = nonOneHeadSet k := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_range, mem_nonOneHeadSet_iff]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨fun h ↦ False.elim (h ⟨fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩), fun ⟨h, _⟩ ↦ ?_⟩
    exact absurd h (Nat.lt_irrefl 0)
  · constructor
    · intro h
      refine ⟨hk, fun hx1 ↦ h ?_⟩
      refine ⟨fun i ↦ if hi : i.1 + 1 < k then x ⟨i.1 + 1, hi⟩ else 1, ?_⟩
      ext i
      by_cases hi0 : i.1 = 0
      · have hieq : i = ⟨0, hk⟩ := Fin.ext hi0
        subst hieq
        simp [hx1]
      · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
        simp only [shiftOne, hi_pos, ↓reduceIte]
        have heq_sub : (⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin k).1 + 1 < k := by
          dsimp
          omega
        simp only [heq_sub, ↓reduceDIte]
        congr 1
        ext
        dsimp
        omega
    · rintro ⟨_, hx⟩ ⟨y, rfl⟩
      rw [shiftOne_apply_zero hk] at hx
      exact hx rfl

private lemma pnat_mul_ne_one_of_ne_one {a b : ℕ+} (ha : a ≠ 1) : a * b ≠ 1 := by
  intro hab
  have ha1 : (a : ℕ) ≠ 1 := fun h ↦ ha (PNat.coe_inj.mp h)
  have ha2 : 2 ≤ (a : ℕ) := by have := a.pos; omega
  have hb1 : 1 ≤ (b : ℕ) := b.pos
  have hab' : (a : ℕ) * (b : ℕ) = 1 := congrArg PNat.val hab
  have hle : 2 ≤ (a : ℕ) * (b : ℕ) := le_trans ha2 (Nat.le_mul_of_pos_right _ hb1)
  omega

/-- The canonical multiplicative subsemigroup `Y_k ⊆ (Fin k → ℕ+, *)` of nonunit-head tuples. -/
def nonOneHeadSubsemigroup (k : ℕ) : Subsemigroup (Fin k → ℕ+) where
  carrier := nonOneHeadSet k
  mul_mem' := by
    rintro x y ⟨hk, hx⟩ _
    exact ⟨hk, pnat_mul_ne_one_of_ne_one hx⟩

/-- Definitional equation for `Combinatorics.nonOneHeadSubsemigroup`. -/
theorem nonOneHeadSubsemigroup_def (k : ℕ) :
    (nonOneHeadSubsemigroup k : Set (Fin k → ℕ+)) = nonOneHeadSet k := by rfl

@[simp]
theorem mem_nonOneHeadSubsemigroup_iff {k : ℕ} {x : Fin k → ℕ+} :
    x ∈ nonOneHeadSubsemigroup k ↔ ∃ h : 0 < k, x ⟨0, h⟩ ≠ 1 := by rfl

/-- Canonical subtype carrier `↥(nonOneHeadSubsemigroup k)` for `Y_k`. -/
abbrev NonOneHead (k : ℕ) : Type := nonOneHeadSubsemigroup k

/-- Construct an element of `NonOneHead k` from a tuple `x : Fin k → ℕ+` with head `≠ 1`. -/
def NonOneHead.mk {k : ℕ} (hk : 0 < k) (x : Fin k → ℕ+) (hx : x ⟨0, hk⟩ ≠ 1) :
    NonOneHead k :=
  ⟨x, hk, hx⟩

@[simp]
theorem NonOneHead.coe_mk {k : ℕ} (hk : 0 < k) (x : Fin k → ℕ+) (hx : x ⟨0, hk⟩ ≠ 1) :
    ((NonOneHead.mk hk x hx : NonOneHead k) : Fin k → ℕ+) = x := by rfl

/-- Positivity of the dimension `k` witnessed by any inhabitant of `NonOneHead k`. -/
theorem NonOneHead.pos {k : ℕ} (x : NonOneHead k) : 0 < k :=
  x.2.choose

/-- Nonunit condition on the initial coordinate of any `x : NonOneHead k`. -/
theorem NonOneHead.head_ne_one {k : ℕ} (x : NonOneHead k) (hk : 0 < k := x.pos) :
    (x : Fin k → ℕ+) ⟨0, hk⟩ ≠ 1 := by
  obtain ⟨_, h⟩ := x.2
  exact h

/-- `NonOneHead k` is nonempty for every `0 < k`. -/
theorem NonOneHead.nonempty {k : ℕ} (hk : 0 < k) : Nonempty (NonOneHead k) :=
  ⟨NonOneHead.mk hk (fun _ ↦ 2) (by decide)⟩

end MultiplicativeShift

section Embeddings

/-- Embedding of `ℕ₊^k` (`Fin k → ℕ+`) into `X_k` (`NonzeroHead k`) for `0 < k`. -/
def pnatTupleToNonzeroHead (k : ℕ) (hk : 0 < k) (x : Fin k → ℕ+) : NonzeroHead k :=
  NonzeroHead.mk hk (fun i ↦ (x i : ℕ)) (x ⟨0, hk⟩).pos

@[simp]
theorem pnatTupleToNonzeroHead_apply (k : ℕ) (hk : 0 < k) (x : Fin k → ℕ+) (i : Fin k) :
    (pnatTupleToNonzeroHead k hk x : Fin k → ℕ) i = (x i : ℕ) := by rfl

/-- Injectivity of `Combinatorics.pnatTupleToNonzeroHead`. -/
theorem pnatTupleToNonzeroHead_injective (k : ℕ) (hk : 0 < k) :
    Function.Injective (pnatTupleToNonzeroHead k hk) := by
  intro x y h
  ext i
  exact PNat.coe_inj.mp (congrFun (congrArg Subtype.val h) i)

/-- Embedding of `Y_k` (`NonOneHead k`) into `X_k` (`NonzeroHead k`). -/
def nonOneHeadToNonzeroHead (k : ℕ) (x : NonOneHead k) : NonzeroHead k :=
  NonzeroHead.mk x.pos (fun i ↦ ((x : Fin k → ℕ+) i : ℕ)) ((x : Fin k → ℕ+) ⟨0, x.pos⟩).pos

@[simp]
theorem nonOneHeadToNonzeroHead_apply {k : ℕ} (x : NonOneHead k) (i : Fin k) :
    (nonOneHeadToNonzeroHead k x : Fin k → ℕ) i = ((x : Fin k → ℕ+) i : ℕ) := by rfl

/-- Injectivity of `Combinatorics.nonOneHeadToNonzeroHead`. -/
theorem nonOneHeadToNonzeroHead_injective (k : ℕ) :
    Function.Injective (nonOneHeadToNonzeroHead k) := by
  intro x y h
  ext i
  exact PNat.coe_inj.mp (congrFun (congrArg Subtype.val h) i)

/-- Every image point of `nonOneHeadToNonzeroHead` lies in the range of
`pnatTupleToNonzeroHead`. -/
theorem nonOneHeadToNonzeroHead_mem_range_pnat (k : ℕ) (hk : 0 < k) (x : NonOneHead k) :
    nonOneHeadToNonzeroHead k x ∈ Set.range (pnatTupleToNonzeroHead k hk) :=
  ⟨(x : Fin k → ℕ+), Subtype.ext rfl⟩

end Embeddings

end Combinatorics

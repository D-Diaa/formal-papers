module

public import PaperLib.RingTheory.CoreInverse.Basic

/-!
# Pseudo-Core and Dual Pseudo-Core Inverses in Monoids with Involution

This module develops Gao–Chen pseudo-core and dual pseudo-core inverses across monoids and
`StarMul` monoids:

1. **Monoid power-absorption identities**: `mul_pow_succ_eq_pow_of_mul_sq`,
   `pow_mul_pow_eq_mul_of_mul_sq`, `pow_mul_pow_succ_eq_of_mul_sq`,
   `mul_self_eq_of_pow_mul_and_mul_sq`, `mul_pow_succ_and_pow_mul_pow_of_pow_mul`,
   `pow_mul_pow_mul_pow_eq_of_pow_mul_and_mul_sq`, `isDrazinInverseOf_pow_succ_mul_pow`, and
   `eq_pow_succ_mul_pow_two_mul_pow_of_pow_mul_and_mul_sq`.
2. **Pseudo-core and dual pseudo-core inverses**: `StarRing.IsPseudoCoreInverseOf`,
   `StarRing.IsPseudoCoreInvertible`, `StarRing.pseudoCoreIndex`, `StarRing.pseudoCoreInverse`,
   `StarRing.IsDualPseudoCoreInverseOf`, `StarRing.IsDualPseudoCoreInvertible`,
   `StarRing.dualPseudoCoreIndex`, `StarRing.dualPseudoCoreInverse`, uniqueness, involution
   duality, and index-`1` coincidence with `StarRing.IsCoreInverseOf`.
3. **Drazin plus `{1,3}`-inverse characterization and index equality**:
   `StarRing.isPseudoCoreInverseOf_mul_pow_of_isDrazinInverseOf`,
   `StarRing.isPseudoCoreInvertible_and_index_eq_iff`,
   `StarRing.IsPseudoCoreInvertible.pseudoCoreIndex_eq_posDrazinIndex`, and
   `StarRing.IsDualPseudoCoreInvertible.dualPseudoCoreIndex_eq_posDrazinIndex`.

## Main declarations

- `mul_pow_succ_eq_pow_of_mul_sq`, `pow_mul_pow_eq_mul_of_mul_sq`,
  `mul_self_eq_of_pow_mul_and_mul_sq`, `isDrazinInverseOf_pow_succ_mul_pow`,
  `eq_pow_succ_mul_pow_two_mul_pow_of_pow_mul_and_mul_sq`.
- `StarRing.IsPseudoCoreInverseOf`, `StarRing.IsPseudoCoreInvertible`, `StarRing.pseudoCoreIndex`,
  `StarRing.pseudoCoreInverse`, `StarRing.IsDualPseudoCoreInverseOf`,
  `StarRing.IsDualPseudoCoreInvertible`, `StarRing.dualPseudoCoreIndex`,
  `StarRing.dualPseudoCoreInverse`.
- `StarRing.IsPseudoCoreInverseOf.unique`, `StarRing.IsDualPseudoCoreInverseOf.unique`,
  `StarRing.isCoreInverseOf_iff_isPseudoCoreInverseOf_one`,
  `StarRing.isPseudoCoreInvertible_and_index_eq_one_iff`,
  `StarRing.isPseudoCoreInverseOf_mul_pow_of_isDrazinInverseOf`,
  `StarRing.isPseudoCoreInvertible_and_index_eq_iff`,
  `StarRing.IsPseudoCoreInvertible.pseudoCoreIndex_eq_posDrazinIndex`,
  `StarRing.IsDualPseudoCoreInvertible.dualPseudoCoreIndex_eq_posDrazinIndex`.
-/

@[expose] public section

section MonoidReduction

variable {R : Type*} [Monoid R]

/-- From `a * x ^ 2 = x`, one has `a * x ^ (k + 1) = x ^ k` for every `k ≥ 1`. -/
theorem mul_pow_succ_eq_pow_of_mul_sq {a x : R} (hII : a * x ^ 2 = x) :
    ∀ {k : ℕ}, 1 ≤ k → a * x ^ (k + 1) = x ^ k
  | 0, hk => absurd hk (by decide)
  | 1, _ => by simpa only [pow_one] using hII
  | k + 2, _ => by
    calc a * x ^ (k + 3) = (a * x ^ 2) * x ^ (k + 1) := by
          rw [show k + 3 = 2 + (k + 1) by omega, pow_add, ← mul_assoc]
      _ = x * x ^ (k + 1) := by rw [hII]
      _ = x ^ (k + 2) := (pow_succ' x (k + 1)).symm

/-- From `a * x ^ 2 = x`, one has `a ^ k * x ^ k = a * x` for every `k ≥ 1`. -/
theorem pow_mul_pow_eq_mul_of_mul_sq {a x : R} (hII : a * x ^ 2 = x) :
    ∀ {k : ℕ}, 1 ≤ k → a ^ k * x ^ k = a * x
  | 0, hk => absurd hk (by decide)
  | 1, _ => by simp only [pow_one]
  | k + 2, _ => by
    calc a ^ (k + 2) * x ^ (k + 2)
        = a ^ (k + 1) * (a * x ^ (k + 2)) := by rw [pow_succ a (k + 1), mul_assoc]
      _ = a ^ (k + 1) * x ^ (k + 1) := by
          rw [mul_pow_succ_eq_pow_of_mul_sq hII (Nat.succ_pos k)]
      _ = a * x := pow_mul_pow_eq_mul_of_mul_sq hII (Nat.succ_pos k)

/-- From `a * x ^ 2 = x`, one has `a ^ k * x ^ (k + 1) = x` for every `k : ℕ`. -/
theorem pow_mul_pow_succ_eq_of_mul_sq {a x : R} (hII : a * x ^ 2 = x) :
    ∀ k : ℕ, a ^ k * x ^ (k + 1) = x
  | 0 => by simp
  | k + 1 => by
    calc a ^ (k + 1) * x ^ (k + 2)
        = (a ^ (k + 1) * x ^ (k + 1)) * x := by rw [pow_succ x (k + 1), ← mul_assoc]
      _ = (a * x) * x := by rw [pow_mul_pow_eq_mul_of_mul_sq hII (Nat.succ_pos k)]
      _ = x := by rw [mul_assoc, ← sq, hII]

/-- Outer regularity `x * a * x = x` from `x * a ^ (m + 1) = a ^ m` and `a * x ^ 2 = x`. -/
theorem mul_self_eq_of_pow_mul_and_mul_sq {a x : R} {m : ℕ}
    (hI : x * a ^ (m + 1) = a ^ m) (hII : a * x ^ 2 = x) : x * a * x = x := by
  calc x * a * x = x * (a * x) := mul_assoc x a x
    _ = x * (a ^ (m + 1) * x ^ (m + 1)) := by
        rw [pow_mul_pow_eq_mul_of_mul_sq hII (Nat.succ_pos m)]
    _ = (x * a ^ (m + 1)) * x ^ (m + 1) := (mul_assoc _ _ _).symm
    _ = a ^ m * x ^ (m + 1) := by rw [hI]
    _ = x := pow_mul_pow_succ_eq_of_mul_sq hII m

/-- Upward power propagation `x * a ^ (k + 1) = a ^ k` and
`x ^ k * a ^ k = x ^ (k + 1) * a ^ (k + 1)` from `x * a ^ (m + 1) = a ^ m` for every `k ≥ m`. -/
theorem mul_pow_succ_and_pow_mul_pow_of_pow_mul {a x : R} {m k : ℕ}
    (hI : x * a ^ (m + 1) = a ^ m) (hmk : m ≤ k) :
    x * a ^ (k + 1) = a ^ k ∧ x ^ k * a ^ k = x ^ (k + 1) * a ^ (k + 1) := by
  have hk : x * a ^ (k + 1) = a ^ k := by
    calc x * a ^ (k + 1)
        = (x * a ^ (m + 1)) * a ^ (k - m) := by
          rw [mul_assoc, ← pow_add, show m + 1 + (k - m) = k + 1 by omega]
      _ = a ^ m * a ^ (k - m) := by rw [hI]
      _ = a ^ k := by rw [← pow_add, Nat.add_sub_of_le hmk]
  refine ⟨hk, ?_⟩
  calc x ^ k * a ^ k = x ^ k * (x * a ^ (k + 1)) := by rw [hk]
    _ = x ^ (k + 1) * a ^ (k + 1) := by rw [← mul_assoc, ← pow_succ x k]

/-- Inner regularity `a ^ k * x ^ k * a ^ k = a ^ k` for every `k ≥ m` from
`x * a ^ (m + 1) = a ^ m` and `a * x ^ 2 = x`. -/
theorem pow_mul_pow_mul_pow_eq_of_pow_mul_and_mul_sq {a x : R} {m k : ℕ}
    (hI : x * a ^ (m + 1) = a ^ m) (hII : a * x ^ 2 = x) (hmk : m ≤ k) :
    a ^ k * x ^ k * a ^ k = a ^ k := by
  have hk : x * a ^ (k + 1) = a ^ k := (mul_pow_succ_and_pow_mul_pow_of_pow_mul hI hmk).1
  calc a ^ k * x ^ k * a ^ k
      = a ^ k * x ^ k * (x * a ^ (k + 1)) := by conv_lhs => enter [2]; rw [← hk]
    _ = (a ^ k * x ^ (k + 1)) * a ^ (k + 1) := by
        rw [mul_assoc (a ^ k) (x ^ k), ← mul_assoc (x ^ k) x, ← pow_succ x k, ← mul_assoc]
    _ = x * a ^ (k + 1) := by rw [pow_mul_pow_succ_eq_of_mul_sq hII k]
    _ = a ^ k := hk

/-- If `1 ≤ m`, `x * a ^ (m + 1) = a ^ m`, and `a * x ^ 2 = x`, then `x ^ (m + 1) * a ^ m` is an
index-`m` Drazin inverse of `a`. -/
theorem isDrazinInverseOf_pow_succ_mul_pow {a x : R} {m : ℕ} (hm : 1 ≤ m)
    (hI : x * a ^ (m + 1) = a ^ m) (hII : a * x ^ 2 = x) :
    IsDrazinInverseOf a (x ^ (m + 1) * a ^ m) m := by
  obtain ⟨_, hpow_eq⟩ := mul_pow_succ_and_pow_mul_pow_of_pow_mul hI le_rfl
  have hm3 : a ^ m * x ^ m * a ^ m = a ^ m :=
    pow_mul_pow_mul_pow_eq_of_pow_mul_and_mul_sq hI hII le_rfl
  have hcomm : Commute a (x ^ (m + 1) * a ^ m) := by
    change a * (x ^ (m + 1) * a ^ m) = (x ^ (m + 1) * a ^ m) * a
    calc a * (x ^ (m + 1) * a ^ m) = (a * x ^ (m + 1)) * a ^ m := (mul_assoc _ _ _).symm
      _ = x ^ m * a ^ m := by rw [mul_pow_succ_eq_pow_of_mul_sq hII hm]
      _ = x ^ (m + 1) * a ^ (m + 1) := hpow_eq
      _ = (x ^ (m + 1) * a ^ m) * a := by rw [pow_succ a m, ← mul_assoc]
  refine ⟨hcomm, ?_, ?_⟩
  · calc (x ^ (m + 1) * a ^ m) * a * (x ^ (m + 1) * a ^ m)
        = (x ^ (m + 1) * a ^ (m + 1)) * x ^ (m + 1) * a ^ m := by simp only [pow_succ, mul_assoc]
      _ = x ^ m * (a ^ m * x ^ (m + 1)) * a ^ m := by rw [← hpow_eq]; simp only [mul_assoc]
      _ = x ^ m * x * a ^ m := by rw [pow_mul_pow_succ_eq_of_mul_sq hII m]
      _ = x ^ (m + 1) * a ^ m := by rw [← pow_succ]
  · calc a ^ m * (x ^ (m + 1) * a ^ m) * a
        = a ^ m * (x ^ (m + 1) * a ^ (m + 1)) := by simp only [pow_succ, mul_assoc]
      _ = a ^ m * x ^ m * a ^ m := by rw [← hpow_eq, ← mul_assoc]
      _ = a ^ m := hm3

/-- Iterative absorption `x = (x ^ (k + 1) * a ^ k) * (a ^ k * x ^ k)` from
`x * a ^ (m + 1) = a ^ m` and `a * x ^ 2 = x` for every `k ≥ m ≥ 1`. -/
theorem eq_pow_succ_mul_pow_two_mul_pow_of_pow_mul_and_mul_sq {a x : R} {m k : ℕ} (hm : 1 ≤ m)
    (hI : x * a ^ (m + 1) = a ^ m) (hII : a * x ^ 2 = x) (hkm : m ≤ k) :
    x = (x ^ (k + 1) * a ^ k) * (a ^ k * x ^ k) := by
  have hk1 : 1 ≤ k := le_trans hm hkm
  have hxk : x * a ^ (k + 1) = a ^ k := (mul_pow_succ_and_pow_mul_pow_of_pow_mul hI hkm).1
  have hiter : ∀ r : ℕ, x * a ^ k = x ^ (r + 1) * a ^ (k + r) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      calc x * a ^ k = x ^ (r + 1) * (a ^ k * a ^ r) := by rw [ih, pow_add a k r]
        _ = x ^ (r + 1) * ((x * a ^ (k + 1)) * a ^ r) := by rw [hxk]
        _ = (x ^ (r + 1) * x) * (a ^ (k + 1) * a ^ r) := by simp only [mul_assoc]
        _ = x ^ (r + 2) * a ^ (k + (r + 1)) := by
          rw [← pow_succ x (r + 1), ← pow_add a (k + 1) r,
            show k + 1 + r = k + (r + 1) by omega]
  calc x = x * a * x := (mul_self_eq_of_pow_mul_and_mul_sq hI hII).symm
    _ = x * (a * x) := mul_assoc x a x
    _ = x * (a ^ k * x ^ k) := by rw [pow_mul_pow_eq_mul_of_mul_sq hII hk1]
    _ = (x * a ^ k) * x ^ k := (mul_assoc _ _ _).symm
    _ = (x ^ (k + 1) * a ^ (k + k)) * x ^ k := by rw [hiter k]
    _ = (x ^ (k + 1) * a ^ k) * (a ^ k * x ^ k) := by
      rw [pow_add a k k]; simp only [mul_assoc]

end MonoidReduction

namespace StarRing

section MonoidStar

variable {R : Type*} [Monoid R] [StarMul R]

/-- An element `x` is a pseudo-core inverse of `a` at positive exponent `m` if `1 ≤ m`,
`x * a ^ (m + 1) = a ^ m`, `a * x ^ 2 = x`, and `star (a * x) = a * x`. -/
def IsPseudoCoreInverseOf (a x : R) (m : ℕ) : Prop :=
  1 ≤ m ∧ x * a ^ (m + 1) = a ^ m ∧ a * x ^ 2 = x ∧ star (a * x) = a * x

/-- Definitional unfolding of `StarRing.IsPseudoCoreInverseOf`. -/
theorem isPseudoCoreInverseOf_def (a x : R) (m : ℕ) :
    IsPseudoCoreInverseOf a x m =
      (1 ≤ m ∧ x * a ^ (m + 1) = a ^ m ∧ a * x ^ 2 = x ∧ star (a * x) = a * x) := rfl

@[simp, grind =]
theorem isPseudoCoreInverseOf_iff {a x : R} {m : ℕ} :
    IsPseudoCoreInverseOf a x m ↔
      1 ≤ m ∧ x * a ^ (m + 1) = a ^ m ∧ a * x ^ 2 = x ∧ star (a * x) = a * x := Iff.rfl

/-- An element `a` is pseudo-core invertible if there exist `x : R` and `m ≥ 1` satisfying
`IsPseudoCoreInverseOf a x m`. -/
def IsPseudoCoreInvertible (a : R) : Prop :=
  ∃ x : R, ∃ m : ℕ, IsPseudoCoreInverseOf a x m

/-- Definitional unfolding of `StarRing.IsPseudoCoreInvertible`. -/
theorem isPseudoCoreInvertible_def (a : R) :
    IsPseudoCoreInvertible a = ∃ x : R, ∃ m : ℕ, IsPseudoCoreInverseOf a x m := rfl

@[simp, grind =]
theorem isPseudoCoreInvertible_iff {a : R} :
    IsPseudoCoreInvertible a ↔ ∃ x : R, ∃ m : ℕ, IsPseudoCoreInverseOf a x m := Iff.rfl

/-- Upward monotonicity in the exponent `m`: if `IsPseudoCoreInverseOf a x m` and `m ≤ k`, then
`IsPseudoCoreInverseOf a x k`. -/
theorem IsPseudoCoreInverseOf.mono {a x : R} {m k : ℕ}
    (h : IsPseudoCoreInverseOf a x m) (hmk : m ≤ k) : IsPseudoCoreInverseOf a x k :=
  ⟨le_trans h.1 hmk, (mul_pow_succ_and_pow_mul_pow_of_pow_mul h.2.1 hmk).1, h.2.2.1, h.2.2.2⟩

/-- If `IsPseudoCoreInverseOf a x m` and `m ≤ k`, then `x ^ k` is a `{1,3}`-inverse of `a ^ k`. -/
theorem IsPseudoCoreInverseOf.isOneThreeInverse_pow {a x : R} {m k : ℕ}
    (h : IsPseudoCoreInverseOf a x m) (hmk : m ≤ k) :
    IsOneThreeInverse (a ^ k) (x ^ k) := by
  have hk1 : 1 ≤ k := le_trans h.1 hmk
  refine isOneThreeInverse_iff.mpr ⟨pow_mul_pow_mul_pow_eq_of_pow_mul_and_mul_sq h.2.1 h.2.2.1 hmk,
    ?_⟩
  rw [pow_mul_pow_eq_mul_of_mul_sq h.2.2.1 hk1, h.2.2.2]

/-- If `IsPseudoCoreInverseOf a x m`, then `x ^ (m + 1) * a ^ m` is an index-`m` Drazin inverse of
`a`. -/
theorem IsPseudoCoreInverseOf.isDrazinInverseOf {a x : R} {m : ℕ}
    (h : IsPseudoCoreInverseOf a x m) : IsDrazinInverseOf a (x ^ (m + 1) * a ^ m) m :=
  isDrazinInverseOf_pow_succ_mul_pow h.1 h.2.1 h.2.2.1

/-- Every pseudo-core-invertible element is Drazin invertible. -/
theorem IsPseudoCoreInvertible.isDrazinInvertible {a : R} (ha : IsPseudoCoreInvertible a) :
    IsDrazinInvertible a :=
  let ⟨x, m, h⟩ := ha; ⟨x ^ (m + 1) * a ^ m, m, h.isDrazinInverseOf⟩

/-- Uniqueness of the pseudo-core inverse in any `StarMul` monoid. -/
theorem IsPseudoCoreInverseOf.unique {a x y : R} {m n : ℕ}
    (hx : IsPseudoCoreInverseOf a x m) (hy : IsPseudoCoreInverseOf a y n) : x = y := by
  let k := max m n
  have hmk : m ≤ k := le_max_left m n
  have hnk : n ≤ k := le_max_right m n
  have hxk : IsPseudoCoreInverseOf a x k := hx.mono hmk
  have hyk : IsPseudoCoreInverseOf a y k := hy.mono hnk
  have hd : x ^ (k + 1) * a ^ k = y ^ (k + 1) * a ^ k :=
    hxk.isDrazinInverseOf.unique hyk.isDrazinInverseOf
  have h13 : a ^ k * x ^ k = a ^ k * y ^ k :=
    (hx.isOneThreeInverse_pow hmk).mul_eq_mul (hy.isOneThreeInverse_pow hnk)
  rw [eq_pow_succ_mul_pow_two_mul_pow_of_pow_mul_and_mul_sq hx.1 hx.2.1 hx.2.2.1 hmk,
    eq_pow_succ_mul_pow_two_mul_pow_of_pow_mul_and_mul_sq hy.1 hy.2.1 hy.2.2.1 hnk,
    hd, h13]

/-- The pseudo-core index `I(a)` of `a : R`, returning `0` when `a` is not pseudo-core
invertible. -/
noncomputable def pseudoCoreIndex (a : R) : ℕ := by
  classical exact if h : ∃ m : ℕ, ∃ x : R, IsPseudoCoreInverseOf a x m then Nat.find h else 0

/-- Definitional unfolding of `StarRing.pseudoCoreIndex`. -/
theorem pseudoCoreIndex_def (a : R) :
    pseudoCoreIndex a =
      (by classical exact if h : ∃ m : ℕ, ∃ x : R, IsPseudoCoreInverseOf a x m
        then Nat.find h else 0) := rfl

/-- Positive lower bound `1 ≤ pseudoCoreIndex a` when `a` is pseudo-core invertible. -/
theorem IsPseudoCoreInvertible.one_le_pseudoCoreIndex {a : R} (ha : IsPseudoCoreInvertible a) :
    1 ≤ pseudoCoreIndex a := by
  classical
  have hex : ∃ m : ℕ, ∃ x : R, IsPseudoCoreInverseOf a x m :=
    let ⟨x, m, h⟩ := ha; ⟨m, x, h⟩
  obtain ⟨y, hy⟩ : ∃ x : R, IsPseudoCoreInverseOf a x (pseudoCoreIndex a) := by
    simp only [pseudoCoreIndex_def, hex, ↓reduceDIte]
    exact Nat.find_spec hex
  exact hy.1

/-- Minimality of `pseudoCoreIndex a`: any exponent `m` witnessing `IsPseudoCoreInverseOf a x m`
satisfies `pseudoCoreIndex a ≤ m`. -/
theorem IsPseudoCoreInverseOf.pseudoCoreIndex_le {a x : R} {m : ℕ}
    (h : IsPseudoCoreInverseOf a x m) : pseudoCoreIndex a ≤ m := by
  classical
  have hex : ∃ k : ℕ, ∃ y : R, IsPseudoCoreInverseOf a y k := ⟨m, x, h⟩
  simp only [pseudoCoreIndex_def, hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨x, h⟩

/-- An element `x` is a dual pseudo-core inverse of `a` at positive exponent `m` if `1 ≤ m`,
`a ^ (m + 1) * x = a ^ m`, `x ^ 2 * a = x`, and `star (x * a) = x * a`. -/
def IsDualPseudoCoreInverseOf (a x : R) (m : ℕ) : Prop :=
  1 ≤ m ∧ a ^ (m + 1) * x = a ^ m ∧ x ^ 2 * a = x ∧ star (x * a) = x * a

/-- Definitional unfolding of `StarRing.IsDualPseudoCoreInverseOf`. -/
theorem isDualPseudoCoreInverseOf_def (a x : R) (m : ℕ) :
    IsDualPseudoCoreInverseOf a x m =
      (1 ≤ m ∧ a ^ (m + 1) * x = a ^ m ∧ x ^ 2 * a = x ∧ star (x * a) = x * a) := rfl

@[simp, grind =]
theorem isDualPseudoCoreInverseOf_iff {a x : R} {m : ℕ} :
    IsDualPseudoCoreInverseOf a x m ↔
      1 ≤ m ∧ a ^ (m + 1) * x = a ^ m ∧ x ^ 2 * a = x ∧ star (x * a) = x * a := Iff.rfl

/-- An element `a` is dual pseudo-core invertible if there exist `x : R` and `m ≥ 1` satisfying
`IsDualPseudoCoreInverseOf a x m`. -/
def IsDualPseudoCoreInvertible (a : R) : Prop :=
  ∃ x : R, ∃ m : ℕ, IsDualPseudoCoreInverseOf a x m

/-- Definitional unfolding of `StarRing.IsDualPseudoCoreInvertible`. -/
theorem isDualPseudoCoreInvertible_def (a : R) :
    IsDualPseudoCoreInvertible a = ∃ x : R, ∃ m : ℕ, IsDualPseudoCoreInverseOf a x m := rfl

@[simp, grind =]
theorem isDualPseudoCoreInvertible_iff {a : R} :
    IsDualPseudoCoreInvertible a ↔ ∃ x : R, ∃ m : ℕ, IsDualPseudoCoreInverseOf a x m := Iff.rfl

/-- Involution duality: `IsPseudoCoreInverseOf a x m` holds if and only if
`IsDualPseudoCoreInverseOf (star a) (star x) m` holds. -/
theorem isPseudoCoreInverseOf_iff_isDualPseudoCoreInverseOf_star {a x : R} {m : ℕ} :
    IsPseudoCoreInverseOf a x m ↔ IsDualPseudoCoreInverseOf (star a) (star x) m := by
  refine ⟨fun ⟨hm, hI, hII, hIII⟩ ↦ ⟨hm, ?_, ?_, ?_⟩,
    fun ⟨hm, hI, hII, hIII⟩ ↦ ⟨hm, ?_, ?_, ?_⟩⟩
  · simpa only [star_mul, star_pow] using congrArg star hI
  · simpa only [star_mul, star_pow] using congrArg star hII
  · calc star (star x * star a) = star (star (a * x)) := by rw [← star_mul a x]
      _ = a * x := star_star (a * x)
      _ = star (a * x) := hIII.symm
      _ = star x * star a := star_mul a x
  · simpa only [star_mul, star_pow, star_star] using congrArg star hI
  · simpa only [star_mul, star_pow, star_star] using congrArg star hII
  · calc star (a * x) = star x * star a := star_mul a x
      _ = star (star x * star a) := hIII.symm
      _ = a * x := by rw [← star_mul a x, star_star]

/-- Uniqueness of the dual pseudo-core inverse in any `StarMul` monoid. -/
theorem IsDualPseudoCoreInverseOf.unique {a x y : R} {m n : ℕ}
    (hx : IsDualPseudoCoreInverseOf a x m) (hy : IsDualPseudoCoreInverseOf a y n) : x = y := by
  have hx' : IsPseudoCoreInverseOf (star a) (star x) m := by
    rwa [isPseudoCoreInverseOf_iff_isDualPseudoCoreInverseOf_star, star_star, star_star]
  have hy' : IsPseudoCoreInverseOf (star a) (star y) n := by
    rwa [isPseudoCoreInverseOf_iff_isDualPseudoCoreInverseOf_star, star_star, star_star]
  exact star_injective (hx'.unique hy')

/-- The dual pseudo-core index `I'(a)` of `a : R`, returning `0` when `a` is not dual pseudo-core
invertible. -/
noncomputable def dualPseudoCoreIndex (a : R) : ℕ := by
  classical exact if h : ∃ m : ℕ, ∃ x : R, IsDualPseudoCoreInverseOf a x m then Nat.find h else 0

/-- Definitional unfolding of `StarRing.dualPseudoCoreIndex`. -/
theorem dualPseudoCoreIndex_def (a : R) :
    dualPseudoCoreIndex a =
      (by classical exact if h : ∃ m : ℕ, ∃ x : R, IsDualPseudoCoreInverseOf a x m
        then Nat.find h else 0) := rfl

/-- Involution duality for existence: `a` is pseudo-core invertible if and only if `star a` is
dual pseudo-core invertible. -/
theorem isPseudoCoreInvertible_iff_isDualPseudoCoreInvertible_star {a : R} :
    IsPseudoCoreInvertible a ↔ IsDualPseudoCoreInvertible (star a) := by
  refine ⟨fun ⟨x, m, h⟩ ↦
      ⟨star x, m, isPseudoCoreInverseOf_iff_isDualPseudoCoreInverseOf_star.mp h⟩,
    fun ⟨y, m, h⟩ ↦ ⟨star y, m, ?_⟩⟩
  rwa [isPseudoCoreInverseOf_iff_isDualPseudoCoreInverseOf_star, star_star]

/-- Index-`1` characterization: `IsCoreInverseOf a x` holds if and only if
`IsPseudoCoreInverseOf a x 1` holds. -/
theorem isCoreInverseOf_iff_isPseudoCoreInverseOf_one {a x : R} :
    IsCoreInverseOf a x ↔ IsPseudoCoreInverseOf a x 1 := by
  rw [isCoreInverseOf_iff_three_eqs, isPseudoCoreInverseOf_iff]
  refine ⟨fun ⟨hsa, hxa2, hax2⟩ ↦ ⟨le_rfl, by simpa only [pow_one] using hxa2, hax2, hsa⟩,
    fun ⟨_, hxa2, hax2, hsa⟩ ↦ ⟨hsa, by simpa only [pow_one] using hxa2, hax2⟩⟩

/-- Index-`1` specialization: `a` is pseudo-core invertible with `pseudoCoreIndex a = 1` if and
only if `a` is core invertible. -/
theorem isPseudoCoreInvertible_and_index_eq_one_iff {a : R} :
    (IsPseudoCoreInvertible a ∧ pseudoCoreIndex a = 1) ↔ IsCoreInvertible a := by
  classical
  refine ⟨fun ⟨ha, h1⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hex : ∃ m : ℕ, ∃ y : R, IsPseudoCoreInverseOf a y m :=
      let ⟨y, m, hy⟩ := ha; ⟨m, y, hy⟩
    obtain ⟨y, hy⟩ : ∃ y : R, IsPseudoCoreInverseOf a y (pseudoCoreIndex a) := by
      simp only [pseudoCoreIndex_def, hex, ↓reduceDIte]; exact Nat.find_spec hex
    rw [h1, ← isCoreInverseOf_iff_isPseudoCoreInverseOf_one] at hy
    exact ⟨y, hy⟩
  · have h1 : IsPseudoCoreInverseOf a x 1 :=
      isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp hx
    have ha : IsPseudoCoreInvertible a := ⟨x, 1, h1⟩
    exact ⟨ha, le_antisymm h1.pseudoCoreIndex_le ha.one_le_pseudoCoreIndex⟩

/-- Dual index-`1` characterization: `IsDualCoreInverseOf a x` holds if and only if
`IsDualPseudoCoreInverseOf a x 1` holds. -/
theorem isDualCoreInverseOf_iff_isDualPseudoCoreInverseOf_one {a x : R} :
    IsDualCoreInverseOf a x ↔ IsDualPseudoCoreInverseOf a x 1 := by
  rw [isDualCoreInverseOf_iff_three_eqs, isDualPseudoCoreInverseOf_iff]
  refine ⟨fun ⟨hsa, ha2x, hx2a⟩ ↦ ⟨le_rfl, by simpa only [pow_one] using ha2x, hx2a, hsa⟩,
    fun ⟨_, ha2x, hx2a, hsa⟩ ↦ ⟨hsa, by simpa only [pow_one] using ha2x, hx2a⟩⟩

/-- Dual index-`1` specialization: `a` is dual pseudo-core invertible with
`dualPseudoCoreIndex a = 1` if and only if `a` is dual core invertible. -/
theorem isDualPseudoCoreInvertible_and_index_eq_one_iff {a : R} :
    (IsDualPseudoCoreInvertible a ∧ dualPseudoCoreIndex a = 1) ↔ IsDualCoreInvertible a := by
  classical
  refine ⟨fun ⟨ha, h1⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hex : ∃ m : ℕ, ∃ y : R, IsDualPseudoCoreInverseOf a y m :=
      let ⟨y, m, hy⟩ := ha; ⟨m, y, hy⟩
    obtain ⟨y, hy⟩ : ∃ y : R, IsDualPseudoCoreInverseOf a y (dualPseudoCoreIndex a) := by
      simp only [dualPseudoCoreIndex_def, hex, ↓reduceDIte]; exact Nat.find_spec hex
    rw [h1, ← isDualCoreInverseOf_iff_isDualPseudoCoreInverseOf_one] at hy
    exact ⟨y, hy⟩
  · have h1 : IsDualPseudoCoreInverseOf a x 1 :=
      isDualCoreInverseOf_iff_isDualPseudoCoreInverseOf_one.mp hx
    have ha : IsDualPseudoCoreInvertible a := ⟨x, 1, h1⟩
    have hex : ∃ m : ℕ, ∃ y : R, IsDualPseudoCoreInverseOf a y m := ⟨1, x, h1⟩
    have hle : dualPseudoCoreIndex a ≤ 1 := by
      simp only [dualPseudoCoreIndex_def, hex, ↓reduceDIte]
      exact Nat.find_min' hex ⟨x, h1⟩
    have hge : 1 ≤ dualPseudoCoreIndex a := by
      obtain ⟨y, hy⟩ : ∃ y : R, IsDualPseudoCoreInverseOf a y (dualPseudoCoreIndex a) := by
        simp only [dualPseudoCoreIndex_def, hex, ↓reduceDIte]; exact Nat.find_spec hex
      exact hy.1
    exact ⟨ha, le_antisymm hle hge⟩

private lemma drazin_pow_add_mul_pow_eq {M : Type*} [Monoid M] {a d : M} {m : ℕ}
    (hd : IsDrazinInverseOf a d m) :
    ∀ r : ℕ, a ^ (m + r) * d ^ r = a ^ m
  | 0 => by simp
  | r + 1 => by
    have hmr : IsDrazinInverseOf a d (m + r) := hd.mono (Nat.le_add_right m r)
    calc a ^ (m + (r + 1)) * d ^ (r + 1)
        = (a ^ (m + r) * a * d) * d ^ r := by
          rw [show m + (r + 1) = (m + r) + 1 by omega, pow_succ a (m + r), pow_succ' d r]
          simp only [mul_assoc]
      _ = (a ^ (m + r) * d * a) * d ^ r := by
          rw [mul_assoc (a ^ (m + r)) a d, hd.commute.eq, ← mul_assoc (a ^ (m + r)) d a]
      _ = a ^ (m + r) * d ^ r := by rw [hmr.pow_mul_self]
      _ = a ^ m := drazin_pow_add_mul_pow_eq hd r

/-- If `d` is an index-`m` Drazin inverse of `a` (`1 ≤ m ≤ k`) and `z` is a `{1,3}`-inverse of
`a ^ k`, then `d * a ^ k * z` is a pseudo-core inverse of `a` at exponent `m`. -/
theorem isPseudoCoreInverseOf_mul_pow_of_isDrazinInverseOf {a d z : R} {m k : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) (hd : IsDrazinInverseOf a d m)
    (hz : IsOneThreeInverse (a ^ k) z) :
    IsPseudoCoreInverseOf a (d * a ^ k * z) m := by
  rw [isOneThreeInverse_iff] at hz
  have hdk : IsDrazinInverseOf a d k := hd.mono hmk
  have had : a * (d * a ^ k * z) = a ^ k * z := by
    calc a * (d * a ^ k * z) = ((a * d) * a ^ k) * z := by simp only [mul_assoc]
      _ = ((d * a) * a ^ k) * z := by rw [hd.commute.eq]
      _ = (d * (a * a ^ k)) * z := by simp only [mul_assoc]
      _ = (d * (a ^ k * a)) * z := by rw [← pow_succ' a k, pow_succ a k]
      _ = ((d * a ^ k) * a) * z := by simp only [mul_assoc]
      _ = (a ^ k * d * a) * z := by rw [(hd.commute.pow_left k).symm.eq]
      _ = a ^ k * z := by rw [hdk.pow_mul_self]
  refine ⟨hm, ?_, ?_, ?_⟩
  · have hsub1 : a ^ (k + 1) * d ^ (k - m) = a ^ (m + 1) := by
      simpa only [show m + 1 + (k - m) = k + 1 by omega] using
        drazin_pow_add_mul_pow_eq (hd.mono (Nat.le_succ m)) (k - m)
    have hsub0 : a ^ k * d ^ (k - m) = a ^ m := by
      simpa only [Nat.add_sub_of_le hmk] using drazin_pow_add_mul_pow_eq hd (k - m)
    calc (d * a ^ k * z) * a ^ (m + 1)
        = d * a ^ k * z * (a ^ (k + 1) * d ^ (k - m)) := by rw [← hsub1]
      _ = d * (a ^ k * z * a ^ k) * a * d ^ (k - m) := by
          rw [pow_succ a k]; simp only [mul_assoc]
      _ = ((d * a ^ k) * a) * d ^ (k - m) := by rw [hz.1]
      _ = (a ^ k * d * a) * d ^ (k - m) := by rw [(hd.commute.pow_left k).symm.eq]
      _ = a ^ k * d ^ (k - m) := by rw [hdk.pow_mul_self]
      _ = a ^ m := hsub0
  · have hd_pow : d = a ^ k * d ^ (k + 1) :=
      eq_pow_mul_pow_succ_of_commute_of_mul_self hd.commute hd.mul_self k
    calc a * (d * a ^ k * z) ^ 2 = (a * (d * a ^ k * z)) * (d * a ^ k * z) := by
          rw [sq, ← mul_assoc]
      _ = a ^ k * z * ((a ^ k * d ^ (k + 1)) * a ^ k * z) := by rw [had, ← hd_pow]
      _ = (a ^ k * z * a ^ k) * d ^ (k + 1) * a ^ k * z := by simp only [mul_assoc]
      _ = (a ^ k * d ^ (k + 1)) * a ^ k * z := by rw [hz.1]
      _ = d * a ^ k * z := by rw [← hd_pow]
  · rw [had, hz.2]

/-- Drazin plus `{1,3}`-inverse characterization of pseudo-core invertibility: for `m ≤ k`, `a` is
pseudo-core invertible with `pseudoCoreIndex a = m` if and only if `a` is Drazin invertible with
`posDrazinIndex a = m` and `a ^ k` is `{1,3}`-invertible. -/
theorem isPseudoCoreInvertible_and_index_eq_iff {a : R} {m k : ℕ} (hmk : m ≤ k) :
    (IsPseudoCoreInvertible a ∧ pseudoCoreIndex a = m) ↔
      (IsDrazinInvertible a ∧ posDrazinIndex a = m ∧ IsOneThreeInvertible (a ^ k)) := by
  classical
  refine ⟨fun ⟨ha, rfl⟩ ↦ ?_, fun ⟨hd, rfl, z, hz⟩ ↦ ?_⟩
  · have hm : 1 ≤ pseudoCoreIndex a := ha.one_le_pseudoCoreIndex
    have hex : ∃ n : ℕ, ∃ y : R, IsPseudoCoreInverseOf a y n :=
      let ⟨y, n, hy⟩ := ha; ⟨n, y, hy⟩
    obtain ⟨x, hx⟩ : ∃ y : R, IsPseudoCoreInverseOf a y (pseudoCoreIndex a) := by
      simp only [pseudoCoreIndex_def, hex, ↓reduceDIte]; exact Nat.find_spec hex
    have hd_a : IsDrazinInvertible a := ⟨_, _, hx.isDrazinInverseOf⟩
    have hle1 : posDrazinIndex a ≤ pseudoCoreIndex a :=
      hx.isDrazinInverseOf.posDrazinIndex_le hm
    obtain ⟨hm_d, d, hd⟩ := hd_a.one_le_and_exists_posDrazinIndex
    have hz_m : IsOneThreeInverse (a ^ pseudoCoreIndex a) (x ^ pseudoCoreIndex a) :=
      hx.isOneThreeInverse_pow le_rfl
    have hpc_d : IsPseudoCoreInverseOf a (d * a ^ pseudoCoreIndex a * x ^ pseudoCoreIndex a)
        (posDrazinIndex a) :=
      isPseudoCoreInverseOf_mul_pow_of_isDrazinInverseOf hm_d hle1 hd hz_m
    exact ⟨hd_a, le_antisymm hle1 hpc_d.pseudoCoreIndex_le,
      ⟨x ^ k, hx.isOneThreeInverse_pow hmk⟩⟩
  · obtain ⟨hm_d, d, hd_spec⟩ := hd.one_le_and_exists_posDrazinIndex
    have hpc : IsPseudoCoreInverseOf a (d * a ^ k * z) (posDrazinIndex a) :=
      isPseudoCoreInverseOf_mul_pow_of_isDrazinInverseOf hm_d hmk hd_spec hz
    have ha : IsPseudoCoreInvertible a := ⟨_, _, hpc⟩
    have hex : ∃ n : ℕ, ∃ y : R, IsPseudoCoreInverseOf a y n :=
      ⟨posDrazinIndex a, _, hpc⟩
    obtain ⟨y, hy⟩ : ∃ y : R, IsPseudoCoreInverseOf a y (pseudoCoreIndex a) := by
      simp only [pseudoCoreIndex_def, hex, ↓reduceDIte]; exact Nat.find_spec hex
    have hle2 : posDrazinIndex a ≤ pseudoCoreIndex a :=
      hy.isDrazinInverseOf.posDrazinIndex_le ha.one_le_pseudoCoreIndex
    exact ⟨ha, le_antisymm hpc.pseudoCoreIndex_le hle2⟩

/-- Equality `pseudoCoreIndex a = posDrazinIndex a` whenever `a` is pseudo-core invertible. -/
theorem IsPseudoCoreInvertible.pseudoCoreIndex_eq_posDrazinIndex {a : R}
    (ha : IsPseudoCoreInvertible a) : pseudoCoreIndex a = posDrazinIndex a :=
  ((isPseudoCoreInvertible_and_index_eq_iff le_rfl).mp ⟨ha, rfl⟩).2.1.symm

/-- Dual index equality `dualPseudoCoreIndex a = posDrazinIndex a` whenever `a` is dual pseudo-core
invertible. -/
theorem IsDualPseudoCoreInvertible.dualPseudoCoreIndex_eq_posDrazinIndex {a : R}
    (ha : IsDualPseudoCoreInvertible a) :
    dualPseudoCoreIndex a = posDrazinIndex a := by
  classical
  have hsa : IsPseudoCoreInvertible (star a) := by
    rwa [isPseudoCoreInvertible_iff_isDualPseudoCoreInvertible_star, star_star]
  have hex_d : ∃ m : ℕ, ∃ y : R, IsDualPseudoCoreInverseOf a y m :=
    let ⟨y, m, hy⟩ := ha; ⟨m, y, hy⟩
  obtain ⟨y, hy⟩ : ∃ y : R, IsDualPseudoCoreInverseOf a y (dualPseudoCoreIndex a) := by
    simp only [dualPseudoCoreIndex_def, hex_d, ↓reduceDIte]; exact Nat.find_spec hex_d
  have hy_pc : IsPseudoCoreInverseOf (star a) (star y) (dualPseudoCoreIndex a) := by
    rwa [isPseudoCoreInverseOf_iff_isDualPseudoCoreInverseOf_star, star_star, star_star]
  have hex_p : ∃ m : ℕ, ∃ z : R, IsPseudoCoreInverseOf (star a) z m :=
    let ⟨z, m, hz⟩ := hsa; ⟨m, z, hz⟩
  obtain ⟨z, hz⟩ : ∃ z : R, IsPseudoCoreInverseOf (star a) z (pseudoCoreIndex (star a)) := by
    simp only [pseudoCoreIndex_def, hex_p, ↓reduceDIte]; exact Nat.find_spec hex_p
  have hz_d : IsDualPseudoCoreInverseOf a (star z) (pseudoCoreIndex (star a)) := by
    simpa only [star_star] using isPseudoCoreInverseOf_iff_isDualPseudoCoreInverseOf_star.mp hz
  have hle2 : dualPseudoCoreIndex a ≤ pseudoCoreIndex (star a) := by
    simp only [dualPseudoCoreIndex_def, hex_d, ↓reduceDIte]
    exact Nat.find_min' hex_d ⟨star z, hz_d⟩
  have heq : dualPseudoCoreIndex a = pseudoCoreIndex (star a) :=
    le_antisymm hle2 hy_pc.pseudoCoreIndex_le
  rw [heq, hsa.pseudoCoreIndex_eq_posDrazinIndex, posDrazinIndex_star]

end MonoidStar

section MonoidZeroStar

variable {R : Type*} [Monoid R] [Zero R] [StarMul R]

/-- Chosen pseudo-core inverse `a^{D⃝}` of `a : R`, returning `0` when `a` is not pseudo-core
invertible. -/
noncomputable def pseudoCoreInverse (a : R) : R := by
  classical exact if h : IsPseudoCoreInvertible a then h.choose else 0

/-- Definitional unfolding of `StarRing.pseudoCoreInverse`. -/
theorem pseudoCoreInverse_def (a : R) :
    pseudoCoreInverse a =
      (by classical exact if h : IsPseudoCoreInvertible a then h.choose else 0) := rfl

/-- When `a` is not pseudo-core invertible, `pseudoCoreInverse a = 0`. -/
theorem pseudoCoreInverse_eq_zero_of_not_isPseudoCoreInvertible {a : R}
    (ha : ¬ IsPseudoCoreInvertible a) : pseudoCoreInverse a = 0 := by
  simp only [pseudoCoreInverse_def, ha, ↓reduceDIte]

/-- Specification of `pseudoCoreInverse` and `pseudoCoreIndex` when `a` is pseudo-core
invertible. -/
theorem IsPseudoCoreInvertible.isPseudoCoreInverseOf_pseudoCoreInverse {a : R}
    (ha : IsPseudoCoreInvertible a) :
    IsPseudoCoreInverseOf a (pseudoCoreInverse a) (pseudoCoreIndex a) := by
  classical
  have hex : ∃ m : ℕ, ∃ x : R, IsPseudoCoreInverseOf a x m :=
    let ⟨x, m, h⟩ := ha; ⟨m, x, h⟩
  obtain ⟨y, hy⟩ : ∃ x : R, IsPseudoCoreInverseOf a x (pseudoCoreIndex a) := by
    simp only [pseudoCoreIndex_def, hex, ↓reduceDIte]; exact Nat.find_spec hex
  obtain ⟨_, hm₀⟩ : ∃ m : ℕ, IsPseudoCoreInverseOf a (pseudoCoreInverse a) m := by
    simp only [pseudoCoreInverse_def, ha, ↓reduceDIte]; exact ha.choose_spec
  rwa [hy.unique hm₀] at hy

/-- Any witness `IsPseudoCoreInverseOf a x m` equals `pseudoCoreInverse a`. -/
theorem IsPseudoCoreInverseOf.eq_pseudoCoreInverse {a x : R} {m : ℕ}
    (h : IsPseudoCoreInverseOf a x m) : x = pseudoCoreInverse a :=
  h.unique (IsPseudoCoreInvertible.isPseudoCoreInverseOf_pseudoCoreInverse ⟨x, m, h⟩)

/-- Characterization `IsPseudoCoreInverseOf a x m ↔ IsPseudoCoreInvertible a ∧
x = pseudoCoreInverse a ∧ pseudoCoreIndex a ≤ m`. -/
theorem isPseudoCoreInverseOf_iff_eq_and_index_le {a x : R} {m : ℕ} :
    IsPseudoCoreInverseOf a x m ↔
      IsPseudoCoreInvertible a ∧ x = pseudoCoreInverse a ∧ pseudoCoreIndex a ≤ m :=
  ⟨fun h ↦ ⟨⟨x, m, h⟩, h.eq_pseudoCoreInverse, h.pseudoCoreIndex_le⟩,
    fun ⟨ha, hx, hle⟩ ↦ hx.symm ▸ ha.isPseudoCoreInverseOf_pseudoCoreInverse.mono hle⟩

/-- Whenever `a` is core invertible, `coreInverse a = pseudoCoreInverse a`. -/
theorem IsCoreInvertible.coreInverse_eq_pseudoCoreInverse {a : R} (h : IsCoreInvertible a) :
    coreInverse a = pseudoCoreInverse a :=
  (isCoreInverseOf_iff_isPseudoCoreInverseOf_one.mp
    h.isCoreInverseOf_coreInverse).eq_pseudoCoreInverse

/-- Chosen dual pseudo-core inverse `a_{D⃝}` of `a : R`, returning `0` when `a` is not dual
pseudo-core invertible. -/
noncomputable def dualPseudoCoreInverse (a : R) : R := by
  classical exact if h : IsDualPseudoCoreInvertible a then h.choose else 0

/-- Definitional unfolding of `StarRing.dualPseudoCoreInverse`. -/
theorem dualPseudoCoreInverse_def (a : R) :
    dualPseudoCoreInverse a =
      (by classical exact if h : IsDualPseudoCoreInvertible a then h.choose else 0) := rfl

/-- Specification of `dualPseudoCoreInverse` and `dualPseudoCoreIndex` when `a` is dual pseudo-core
invertible. -/
theorem IsDualPseudoCoreInvertible.isDualPseudoCoreInverseOf_dualPseudoCoreInverse {a : R}
    (ha : IsDualPseudoCoreInvertible a) :
    IsDualPseudoCoreInverseOf a (dualPseudoCoreInverse a) (dualPseudoCoreIndex a) := by
  classical
  have hex : ∃ m : ℕ, ∃ x : R, IsDualPseudoCoreInverseOf a x m :=
    let ⟨x, m, h⟩ := ha; ⟨m, x, h⟩
  obtain ⟨y, hy⟩ : ∃ x : R, IsDualPseudoCoreInverseOf a x (dualPseudoCoreIndex a) := by
    simp only [dualPseudoCoreIndex_def, hex, ↓reduceDIte]; exact Nat.find_spec hex
  obtain ⟨_, hm₀⟩ : ∃ m : ℕ, IsDualPseudoCoreInverseOf a (dualPseudoCoreInverse a) m := by
    simp only [dualPseudoCoreInverse_def, ha, ↓reduceDIte]; exact ha.choose_spec
  rwa [hy.unique hm₀] at hy

/-- Any witness `IsDualPseudoCoreInverseOf a x m` satisfies `x = dualPseudoCoreInverse a` and
`dualPseudoCoreIndex a ≤ m`. -/
theorem IsDualPseudoCoreInverseOf.eq_and_index_le {a x : R} {m : ℕ}
    (h : IsDualPseudoCoreInverseOf a x m) :
    x = dualPseudoCoreInverse a ∧ dualPseudoCoreIndex a ≤ m := by
  classical
  have hex : ∃ k : ℕ, ∃ y : R, IsDualPseudoCoreInverseOf a y k := ⟨m, x, h⟩
  refine ⟨h.unique
    (IsDualPseudoCoreInvertible.isDualPseudoCoreInverseOf_dualPseudoCoreInverse ⟨x, m, h⟩), ?_⟩
  simp only [dualPseudoCoreIndex_def, hex, ↓reduceDIte]
  exact Nat.find_min' hex ⟨x, h⟩

/-- Explicit Drazin plus `{1,3}`-inverse formula `pseudoCoreInverse a = drazinInverse a * a ^ k * z`
whenever `a` is Drazin invertible, `posDrazinIndex a ≤ k`, and `z` is a `{1,3}`-inverse of
`a ^ k`. -/
theorem pseudoCoreInverse_eq_drazinInverse_mul_pow_of_isOneThreeInverse {a z : R} {k : ℕ}
    (hd : IsDrazinInvertible a) (hmk : posDrazinIndex a ≤ k)
    (hz : IsOneThreeInverse (a ^ k) z) :
    pseudoCoreInverse a = drazinInverse a * a ^ k * z :=
  (isPseudoCoreInverseOf_mul_pow_of_isDrazinInverseOf hd.one_le_posDrazinIndex hmk
    hd.isDrazinInverseOf_posDrazinIndex hz).eq_pseudoCoreInverse.symm

/-- Canonical formula `pseudoCoreInverse a = drazinInverse a * a ^ k * oneThreeInverse (a ^ k)` for
any `k ≥ pseudoCoreIndex a` when `a` is pseudo-core invertible. -/
theorem IsPseudoCoreInvertible.pseudoCoreInverse_eq_drazinInverse_mul_pow_oneThreeInverse {a : R}
    {k : ℕ} (ha : IsPseudoCoreInvertible a) (hmk : pseudoCoreIndex a ≤ k) :
    pseudoCoreInverse a = drazinInverse a * a ^ k * oneThreeInverse (a ^ k) := by
  obtain ⟨hd, heq, h13⟩ := (isPseudoCoreInvertible_and_index_eq_iff hmk).mp ⟨ha, rfl⟩
  exact pseudoCoreInverse_eq_drazinInverse_mul_pow_of_isOneThreeInverse hd (heq ▸ hmk)
    h13.isOneThreeInverse_oneThreeInverse

end MonoidZeroStar

section MonoidWithZeroStar

variable {R : Type*} [MonoidWithZero R] [StarMul R]

/-- Involution formula `star (pseudoCoreInverse a) = dualPseudoCoreInverse (star a)` and index
identity `dualPseudoCoreIndex (star a) = pseudoCoreIndex a` in any `StarMul` monoid with zero. -/
theorem star_pseudoCoreInverse_eq_dualPseudoCoreInverse_star (a : R) :
    star (pseudoCoreInverse a) = dualPseudoCoreInverse (star a) ∧
      dualPseudoCoreIndex (star a) = pseudoCoreIndex a := by
  classical
  have hstar0 : star (0 : R) = 0 := by
    calc star (0 : R) = star (0 * star 0) := by rw [zero_mul]
      _ = star (star 0) * star 0 := star_mul 0 (star 0)
      _ = 0 * star 0 := by rw [star_star]
      _ = 0 := zero_mul (star 0)
  by_cases ha : IsPseudoCoreInvertible a
  · have hpc := ha.isPseudoCoreInverseOf_pseudoCoreInverse
    have hdual : IsDualPseudoCoreInverseOf (star a) (star (pseudoCoreInverse a))
        (pseudoCoreIndex a) :=
      isPseudoCoreInverseOf_iff_isDualPseudoCoreInverseOf_star.mp hpc
    obtain ⟨heq, hle1⟩ := hdual.eq_and_index_le
    have hsa : IsDualPseudoCoreInvertible (star a) :=
      isPseudoCoreInvertible_iff_isDualPseudoCoreInvertible_star.mp ha
    have hdual2 := hsa.isDualPseudoCoreInverseOf_dualPseudoCoreInverse
    have hpc2 : IsPseudoCoreInverseOf a (star (dualPseudoCoreInverse (star a)))
        (dualPseudoCoreIndex (star a)) := by
      rw [isPseudoCoreInverseOf_iff_isDualPseudoCoreInverseOf_star, star_star]
      exact hdual2
    exact ⟨heq, le_antisymm hle1 hpc2.pseudoCoreIndex_le⟩
  · have hsa : ¬ IsDualPseudoCoreInvertible (star a) := by
      rwa [← isPseudoCoreInvertible_iff_isDualPseudoCoreInvertible_star]
    have h1 : pseudoCoreInverse a = 0 := pseudoCoreInverse_eq_zero_of_not_isPseudoCoreInvertible ha
    have h2 : dualPseudoCoreInverse (star a) = 0 := by
      simp only [dualPseudoCoreInverse_def, hsa, ↓reduceDIte]
    have hnex1 : ¬ ∃ m : ℕ, ∃ x : R, IsPseudoCoreInverseOf a x m :=
      fun ⟨m, x, h⟩ ↦ ha ⟨x, m, h⟩
    have hnex2 : ¬ ∃ m : ℕ, ∃ x : R, IsDualPseudoCoreInverseOf (star a) x m :=
      fun ⟨m, x, h⟩ ↦ hsa ⟨x, m, h⟩
    have hi1 : pseudoCoreIndex a = 0 := by simp only [pseudoCoreIndex_def, hnex1, ↓reduceDIte]
    have hi2 : dualPseudoCoreIndex (star a) = 0 := by
      simp only [dualPseudoCoreIndex_def, hnex2, ↓reduceDIte]
    rw [h1, h2, hstar0, hi1, hi2]
    exact ⟨rfl, rfl⟩

end MonoidWithZeroStar

section Witnesses

/-- Positive and negative `[Nontrivial]` witnesses on `ℤ × ℤ` separating pseudo-core/core
invertibility (`(1, 0)`) from non-invertibility (`(2, 0)`). -/
theorem exists_nontrivial_pseudoCore_witnesses :
    IsPseudoCoreInvertible ((1, 0) : ℤ × ℤ) ∧
    pseudoCoreInverse ((1, 0) : ℤ × ℤ) = (1, 0) ∧
    pseudoCoreIndex ((1, 0) : ℤ × ℤ) = 1 ∧
    ¬ IsPseudoCoreInvertible ((2, 0) : ℤ × ℤ) ∧
    ¬ IsDualPseudoCoreInvertible ((2, 0) : ℤ × ℤ) := by
  have hpc1 : IsPseudoCoreInverseOf ((1, 0) : ℤ × ℤ) (1, 0) 1 := by
    refine ⟨le_rfl, ?_, ?_, ?_⟩ <;> ext <;> simp
  have hnot_pc2 : ¬ IsPseudoCoreInvertible ((2, 0) : ℤ × ℤ) := by
    rintro ⟨⟨x₁, _⟩, m, _, h1, _, _⟩
    have hfst : x₁ * (2 : ℤ) ^ (m + 1) = (2 : ℤ) ^ m := by
      simpa using congrArg Prod.fst h1
    have h2m : (2 : ℤ) ^ m ≠ 0 := pow_ne_zero m (by decide)
    have hmul : (2 * x₁ - 1) * (2 : ℤ) ^ m = 0 := by
      calc (2 * x₁ - 1) * (2 : ℤ) ^ m = x₁ * (2 : ℤ) ^ (m + 1) - (2 : ℤ) ^ m := by
            rw [sub_mul, one_mul, pow_succ' (2 : ℤ) m, ← mul_assoc, mul_comm 2 x₁, mul_assoc]
        _ = 0 := by rw [hfst, sub_self]
    rcases mul_eq_zero.mp hmul with hx1 | hpow
    · omega
    · exact h2m hpow
  have hnot_dpc2 : ¬ IsDualPseudoCoreInvertible ((2, 0) : ℤ × ℤ) := by
    intro hdual
    have hstar : star ((2, 0) : ℤ × ℤ) = (2, 0) := by ext <;> simp
    rw [← hstar] at hdual
    exact hnot_pc2 (isPseudoCoreInvertible_iff_isDualPseudoCoreInvertible_star.mpr hdual)
  exact ⟨⟨(1, 0), 1, hpc1⟩, hpc1.eq_pseudoCoreInverse.symm,
    le_antisymm hpc1.pseudoCoreIndex_le
      (IsPseudoCoreInvertible.one_le_pseudoCoreIndex ⟨(1, 0), 1, hpc1⟩),
    hnot_pc2, hnot_dpc2⟩

end Witnesses

end StarRing

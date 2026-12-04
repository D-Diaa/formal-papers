module

public import PaperLib.RingTheory.Idempotents.CleanExchange
public import PaperLib.Topology.Separation.PSpace

/-!
# Weakly Clean, Semiclean, Almost Clean, and Exchange Rings

This module develops generalizations of clean rings over associative unital semirings and rings:
weakly clean elements and rings (`Ring.IsWeaklyCleanElem`, `Ring.IsWeaklyCleanRing`, Ahn–Anderson),
periodic elements (`Ring.IsPeriodicElem`), semiclean elements and rings (`Ring.IsSemicleanElem`,
`Ring.IsSemicleanRing`, Ye), and almost clean elements and rings (`Ring.IsAlmostCleanElem`,
`Ring.IsAlmostCleanRing`, McGovern).

1. **Definitions, symmetry, and functoriality**: `_def`/`_iff` APIs, ordered-exponent
   characterization `Ring.isPeriodicElem_iff_lt`, negation symmetry for weakly clean, periodic, and
   semiclean elements, complement symmetry `x ↦ 1 - x` for almost clean elements, homomorphism
   preservation (`Ring.IsWeaklyCleanElem.map`, `Ring.IsPeriodicElem.map`,
   `Ring.IsSemicleanElem.map`, `Ring.IsWeaklyCleanRing.of_surjective`,
   `Ring.IsSemicleanRing.of_surjective`), and `RingEquiv` invariance.
2. **Hierarchy, commutative von Neumann regularity, and Monk's criterion**: the strict hierarchy
   `IsCleanRing → IsWeaklyCleanRing → IsSemicleanRing` and `IsCleanRing → IsAlmostCleanRing`,
   the commutative von Neumann regular to clean theorem (`Ring.isCleanElem_of_exists_mul_self`,
   `Ring.IsVonNeumannRegular.isCleanRing`), and Monk's elementwise exchange criterion
   (`Ring.isExchangeElem_iff_monk`).
3. **Real periodicity and concrete `[Nontrivial]` separation witnesses**: classification of periodic
   elements in `ℝ` (`Real.eq_zero_or_one_or_neg_one_of_isPeriodicElem`) and `ℤ`, `ℤ` as an almost
   clean ring (`Int.isAlmostCleanRing`) that is neither clean (`Int.not_isCleanRing`), semiclean
   (`Int.not_isSemicleanElem_three`, `Int.not_isSemicleanRing`), nor weakly clean
   (`Int.not_isWeaklyCleanRing`), `-2 : ℤ` separating weakly clean from exchange/clean elements,
   `-1 : ℤ` separating periodic from idempotent elements, `ZMod n` instances for `[NeZero n]` and
   `n = 0` boundary sharpness, and commutative subring and direct-product witnesses in `ℚ`
   separating `IsCleanRing`, `IsWeaklyCleanRing`, and `IsSemicleanRing`, plus
   `Ring.isCleanRing_continuousMap_onePointLindelof` linking commutative von Neumann regularity on
   the one-point Lindelöfication `TopologicalSpace.OnePointLindelof D` to cleanness.

## Main declarations

* `Ring.IsWeaklyCleanElem`, `Ring.IsWeaklyCleanRing`, `Ring.IsPeriodicElem`,
  `Ring.isPeriodicElem_iff_lt`, `Ring.IsSemicleanElem`, `Ring.IsSemicleanRing`,
  `Ring.IsAlmostCleanElem`, `Ring.IsAlmostCleanRing`.
* `Ring.IsWeaklyCleanElem.map`, `Ring.IsPeriodicElem.map`, `Ring.IsSemicleanElem.map`,
  `Ring.IsWeaklyCleanRing.of_surjective`, `Ring.IsSemicleanRing.of_surjective`.
* `Ring.IsCleanElem.isWeaklyCleanElem`, `Ring.IsCleanRing.toIsWeaklyCleanRing`,
  `IsIdempotentElem.neg_isPeriodicElem`, `Ring.IsWeaklyCleanElem.isSemicleanElem`,
  `Ring.IsWeaklyCleanRing.toIsSemicleanRing`, `Ring.IsCleanElem.isAlmostCleanElem`,
  `Ring.IsCleanRing.toIsAlmostCleanRing`, `Ring.isAlmostCleanRing_of_noZeroDivisors`.
* `Ring.isCleanElem_of_exists_mul_self`, `Ring.IsVonNeumannRegular.isCleanRing`,
  `Ring.isCleanRing_continuousMap_onePointLindelof`, `Ring.isExchangeElem_iff_monk`,
  `Real.eq_zero_or_one_or_neg_one_of_isPeriodicElem`.
* `Int.isAlmostCleanRing`, `Int.not_isSemicleanElem_three`, `Int.not_isSemicleanRing`,
  `Int.not_isWeaklyCleanRing`, `Int.isPeriodicElem_neg_one`, `Int.not_isIdempotentElem_neg_one`,
  `Int.isWeaklyCleanElem_neg_two`, `ZMod.isWeaklyCleanRing`, `ZMod.isSemicleanRing`,
  `ZMod.isAlmostCleanRing`, `Ring.exists_isWeaklyCleanRing_not_isCleanRing`,
  `Ring.exists_isSemicleanRing_not_isWeaklyCleanRing`.
-/

@[expose] public section

namespace Ring

/-! ### 1. Weakly Clean, Periodic, Semiclean, and Almost Clean Definitions -/

section WeaklyCleanDefs

variable {R : Type*} [Ring R]

/-- An element `x` of a ring `R` is *weakly clean* (Ahn–Anderson) if `x = u + e` or `x = u - e`
for some idempotent `e : R` and unit `u : R`. -/
def IsWeaklyCleanElem (x : R) : Prop :=
  ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ (x = u + e ∨ x = u - e)

/-- Definitional equality for `Ring.IsWeaklyCleanElem`. -/
theorem isWeaklyCleanElem_def (x : R) : IsWeaklyCleanElem x =
    (∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ (x = u + e ∨ x = u - e)) := rfl

/-- Unfolding equivalence for `Ring.IsWeaklyCleanElem`. -/
@[simp, grind =] theorem isWeaklyCleanElem_iff {x : R} : IsWeaklyCleanElem x ↔
    ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ (x = u + e ∨ x = u - e) := Iff.rfl

variable (R) in
/-- A ring `R` is *weakly clean* (Ahn–Anderson) if every element of `R` is weakly clean. -/
class IsWeaklyCleanRing : Prop where
  /-- Every element of `R` decomposes as `u + e` or `u - e` with `e` idempotent and `u` a unit. -/
  isWeaklyCleanElem : ∀ x : R, IsWeaklyCleanElem x

/-- Characterization of `Ring.IsWeaklyCleanRing`. -/
@[grind =] theorem isWeaklyCleanRing_iff :
    IsWeaklyCleanRing R ↔ ∀ x : R, IsWeaklyCleanElem x :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

end WeaklyCleanDefs

section PeriodicDefs

variable {R : Type*} [Monoid R]

/-- An element `a` of a monoid `R` is *periodic* if `a ^ k = a ^ l` for some distinct positive
natural numbers `k` and `l`. -/
def IsPeriodicElem (a : R) : Prop :=
  ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ k ≠ l ∧ a ^ k = a ^ l

/-- Definitional equality for `Ring.IsPeriodicElem`. -/
theorem isPeriodicElem_def (a : R) :
    IsPeriodicElem a = (∃ k l : ℕ, 0 < k ∧ 0 < l ∧ k ≠ l ∧ a ^ k = a ^ l) := rfl

/-- Unfolding equivalence for `Ring.IsPeriodicElem`. -/
@[simp, grind =] theorem isPeriodicElem_iff {a : R} :
    IsPeriodicElem a ↔ ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ k ≠ l ∧ a ^ k = a ^ l := Iff.rfl

/-- Ordered-exponent characterization of `Ring.IsPeriodicElem`: `a ^ k = a ^ l` for some
`0 < k < l`. -/
theorem isPeriodicElem_iff_lt {a : R} :
    IsPeriodicElem a ↔ ∃ k l : ℕ, 0 < k ∧ k < l ∧ a ^ k = a ^ l := by
  rw [isPeriodicElem_iff]
  refine ⟨fun ⟨k, l, hk, hl, hne, hpow⟩ ↦ ?_, fun ⟨k, l, hk, hkl, hpow⟩ ↦
    ⟨k, l, hk, hk.trans hkl, hkl.ne, hpow⟩⟩
  rcases lt_or_gt_of_ne hne with hkl | hlk
  · exact ⟨k, l, hk, hkl, hpow⟩
  · exact ⟨l, k, hl, hlk, hpow.symm⟩

end PeriodicDefs

section SemicleanDefs

variable {R : Type*} [Semiring R]

/-- An element `x` of a semiring `R` is *semiclean* (Ye) if `x = a + u` for some periodic element
`a : R` and unit `u : R`. -/
def IsSemicleanElem (x : R) : Prop :=
  ∃ a u : R, IsPeriodicElem a ∧ IsUnit u ∧ x = a + u

/-- Definitional equality for `Ring.IsSemicleanElem`. -/
theorem isSemicleanElem_def (x : R) :
    IsSemicleanElem x = (∃ a u : R, IsPeriodicElem a ∧ IsUnit u ∧ x = a + u) := rfl

/-- Unfolding equivalence for `Ring.IsSemicleanElem`. -/
@[simp, grind =] theorem isSemicleanElem_iff {x : R} :
    IsSemicleanElem x ↔ ∃ a u : R, IsPeriodicElem a ∧ IsUnit u ∧ x = a + u := Iff.rfl

variable (R) in
/-- A semiring `R` is *semiclean* (Ye) if every element of `R` is semiclean. -/
class IsSemicleanRing : Prop where
  /-- Every element of `R` decomposes as the sum of a periodic element and a unit. -/
  isSemicleanElem : ∀ x : R, IsSemicleanElem x

/-- Characterization of `Ring.IsSemicleanRing`. -/
@[grind =] theorem isSemicleanRing_iff :
    IsSemicleanRing R ↔ ∀ x : R, IsSemicleanElem x :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

end SemicleanDefs

section AlmostCleanDefs

variable {R : Type*} [Semiring R]

/-- An element `x` of a semiring `R` is *almost clean* (McGovern) if `x = e + r` for some
idempotent `e : R` and non-zero-divisor `r ∈ nonZeroDivisors R`. -/
def IsAlmostCleanElem (x : R) : Prop :=
  ∃ e r : R, IsIdempotentElem e ∧ r ∈ nonZeroDivisors R ∧ x = e + r

/-- Definitional equality for `Ring.IsAlmostCleanElem`. -/
theorem isAlmostCleanElem_def (x : R) : IsAlmostCleanElem x =
    (∃ e r : R, IsIdempotentElem e ∧ r ∈ nonZeroDivisors R ∧ x = e + r) := rfl

/-- Unfolding equivalence for `Ring.IsAlmostCleanElem`. -/
@[simp, grind =] theorem isAlmostCleanElem_iff {x : R} : IsAlmostCleanElem x ↔
    ∃ e r : R, IsIdempotentElem e ∧ r ∈ nonZeroDivisors R ∧ x = e + r := Iff.rfl

end AlmostCleanDefs

section AlmostCleanRingDef

variable (R : Type*) [Ring R]

/-- A ring `R` is *almost clean* (McGovern) if every element of `R` is almost clean. -/
class IsAlmostCleanRing : Prop where
  /-- Every element of `R` decomposes as the sum of an idempotent and a non-zero-divisor. -/
  isAlmostCleanElem : ∀ x : R, IsAlmostCleanElem x

/-- Characterization of `Ring.IsAlmostCleanRing`. -/
@[grind =] theorem isAlmostCleanRing_iff :
    IsAlmostCleanRing R ↔ ∀ x : R, IsAlmostCleanElem x :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

end AlmostCleanRingDef

/-! ### 2. Symmetry, Homomorphism Preservation, and Products -/

section Functoriality

private lemma pow_add_mul_sub_eq {R : Type*} [Monoid R] {a : R} {k l : ℕ} (hkl : k ≤ l)
    (hpow : a ^ k = a ^ l) (m : ℕ) : a ^ (k + m * (l - k)) = a ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc a ^ (k + (m + 1) * (l - k))
      _ = a ^ (k + m * (l - k) + (l - k)) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      _ = a ^ (k + m * (l - k)) * a ^ (l - k) := pow_add a _ _
      _ = a ^ k * a ^ (l - k) := by rw [ih]
      _ = a ^ (k + (l - k)) := (pow_add a k (l - k)).symm
      _ = a ^ l := by rw [Nat.add_sub_of_le hkl]
      _ = a ^ k := hpow.symm

/-- Monoid (in particular ring) homomorphisms preserve periodic elements. -/
theorem IsPeriodicElem.map {F R S : Type*} [Monoid R] [Monoid S] [FunLike F R S]
    [MonoidHomClass F R S] (φ : F) {a : R} (ha : IsPeriodicElem a) : IsPeriodicElem (φ a) := by
  rcases ha with ⟨k, l, hk, hl, hne, hpow⟩
  refine ⟨k, l, hk, hl, hne, ?_⟩
  rw [← map_pow, ← map_pow, hpow]

/-- Ring homomorphisms preserve weakly clean elements. -/
theorem IsWeaklyCleanElem.map {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) {x : R}
    (hx : IsWeaklyCleanElem x) : IsWeaklyCleanElem (φ x) := by
  rcases hx with ⟨e, u, he, hu, rfl | rfl⟩
  · exact ⟨φ e, φ u, he.map φ, hu.map φ, Or.inl (map_add φ u e)⟩
  · exact ⟨φ e, φ u, he.map φ, hu.map φ, Or.inr (map_sub φ u e)⟩

/-- Ring homomorphisms preserve semiclean elements. -/
theorem IsSemicleanElem.map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) {x : R}
    (hx : IsSemicleanElem x) : IsSemicleanElem (φ x) := by
  rcases hx with ⟨a, u, ha, hu, rfl⟩
  exact ⟨φ a, φ u, ha.map φ, hu.map φ, map_add φ a u⟩

/-- Surjective ring homomorphisms preserve `Ring.IsWeaklyCleanRing`. -/
theorem IsWeaklyCleanRing.of_surjective {R S : Type*} [Ring R] [Ring S] [IsWeaklyCleanRing R]
    (φ : R →+* S) (hφ : Function.Surjective φ) : IsWeaklyCleanRing S :=
  ⟨fun y ↦ let ⟨x, hx⟩ := hφ y; hx ▸ (IsWeaklyCleanRing.isWeaklyCleanElem x).map φ⟩

/-- Surjective ring homomorphisms preserve `Ring.IsSemicleanRing`. -/
theorem IsSemicleanRing.of_surjective {R S : Type*} [Semiring R] [Semiring S]
    [IsSemicleanRing R] (φ : R →+* S) (hφ : Function.Surjective φ) : IsSemicleanRing S :=
  ⟨fun y ↦ let ⟨x, hx⟩ := hφ y; hx ▸ (IsSemicleanRing.isSemicleanElem x).map φ⟩

/-- Ring isomorphisms preserve `Ring.IsWeaklyCleanRing`. -/
theorem _root_.RingEquiv.isWeaklyCleanRing_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    IsWeaklyCleanRing R ↔ IsWeaklyCleanRing S :=
  ⟨fun _ ↦ IsWeaklyCleanRing.of_surjective e.toRingHom e.surjective,
    fun _ ↦ IsWeaklyCleanRing.of_surjective e.symm.toRingHom e.symm.surjective⟩

/-- Ring isomorphisms preserve `Ring.IsSemicleanRing`. -/
theorem _root_.RingEquiv.isSemicleanRing_iff {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) : IsSemicleanRing R ↔ IsSemicleanRing S :=
  ⟨fun _ ↦ IsSemicleanRing.of_surjective e.toRingHom e.surjective,
    fun _ ↦ IsSemicleanRing.of_surjective e.symm.toRingHom e.symm.surjective⟩

private lemma isAlmostCleanRing_of_ringEquiv {R S : Type*} [Ring R] [Ring S]
    [IsAlmostCleanRing R] (e : R ≃+* S) : IsAlmostCleanRing S where
  isAlmostCleanElem y := by
    obtain ⟨f, r, hf, hr, hsum⟩ := IsAlmostCleanRing.isAlmostCleanElem (e.symm y)
    refine ⟨e f, e r, hf.map e, ?_, ?_⟩
    · have heq : (e r) ∈ nonZeroDivisors S := by
        rw [mem_nonZeroDivisors_iff] at hr ⊢
        refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
        · have h0 : r * e.symm s = 0 := e.injective (by simp [hs])
          simpa using congrArg e (hr.1 _ h0)
        · have h0 : e.symm s * r = 0 := e.injective (by simp [hs])
          simpa using congrArg e (hr.2 _ h0)
      exact heq
    · calc y = e (e.symm y) := (e.apply_symm_apply y).symm
        _ = e (f + r) := by rw [hsum]
        _ = e f + e r := map_add e f r

/-- Ring isomorphisms preserve `Ring.IsAlmostCleanRing`. -/
theorem _root_.RingEquiv.isAlmostCleanRing_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    IsAlmostCleanRing R ↔ IsAlmostCleanRing S :=
  ⟨fun _ ↦ isAlmostCleanRing_of_ringEquiv e, fun _ ↦ isAlmostCleanRing_of_ringEquiv e.symm⟩

/-- `Ring.IsWeaklyCleanElem` is preserved under negation `x ↦ -x`. -/
theorem IsWeaklyCleanElem.neg {R : Type*} [Ring R] {x : R} (hx : IsWeaklyCleanElem x) :
    IsWeaklyCleanElem (-x) := by
  rcases hx with ⟨e, u, he, hu, rfl | rfl⟩
  · exact ⟨e, -u, he, hu.neg, Or.inr (by abel)⟩
  · exact ⟨e, -u, he, hu.neg, Or.inl (by abel)⟩

/-- Equivalence of `Ring.IsWeaklyCleanElem` at `-x` and `x`. -/
theorem isWeaklyCleanElem_neg_iff {R : Type*} [Ring R] {x : R} :
    IsWeaklyCleanElem (-x) ↔ IsWeaklyCleanElem x :=
  ⟨fun h ↦ neg_neg x ▸ h.neg, IsWeaklyCleanElem.neg⟩

/-- `Ring.IsPeriodicElem` is preserved under negation `a ↦ -a` in any ring. -/
theorem IsPeriodicElem.neg {R : Type*} [Ring R] {a : R} (ha : IsPeriodicElem a) :
    IsPeriodicElem (-a) := by
  obtain ⟨k, l, hk, hkl, hpow⟩ := isPeriodicElem_iff_lt.mp ha
  have hd : 0 < l - k := Nat.sub_pos_of_lt hkl
  have hlt : k < k + 2 * (l - k) := by omega
  refine isPeriodicElem_iff_lt.mpr ⟨k, k + 2 * (l - k), hk, hlt, ?_⟩
  have ha_eq : a ^ (k + 2 * (l - k)) = a ^ k := pow_add_mul_sub_eq hkl.le hpow 2
  have hneg_pow : ∀ n : ℕ, (-a) ^ n = (-1 : R) ^ n * a ^ n := fun n ↦ by
    rw [← neg_one_mul a, (Commute.neg_one_left a).mul_pow]
  have hneg1 : (-1 : R) ^ (k + 2 * (l - k)) = (-1 : R) ^ k := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hneg_pow, hneg_pow, hneg1, ha_eq]

/-- Equivalence of `Ring.IsPeriodicElem` at `-a` and `a` in any ring. -/
theorem isPeriodicElem_neg_iff {R : Type*} [Ring R] {a : R} :
    IsPeriodicElem (-a) ↔ IsPeriodicElem a :=
  ⟨fun h ↦ neg_neg a ▸ h.neg, IsPeriodicElem.neg⟩

/-- `Ring.IsSemicleanElem` is preserved under negation `x ↦ -x` in any ring. -/
theorem IsSemicleanElem.neg {R : Type*} [Ring R] {x : R} (hx : IsSemicleanElem x) :
    IsSemicleanElem (-x) := by
  rcases hx with ⟨a, u, ha, hu, rfl⟩
  exact ⟨-a, -u, ha.neg, hu.neg, neg_add a u⟩

/-- Equivalence of `Ring.IsSemicleanElem` at `-x` and `x` in any ring. -/
theorem isSemicleanElem_neg_iff {R : Type*} [Ring R] {x : R} :
    IsSemicleanElem (-x) ↔ IsSemicleanElem x :=
  ⟨fun h ↦ neg_neg x ▸ h.neg, IsSemicleanElem.neg⟩

/-- `Ring.IsAlmostCleanElem` is preserved under `x ↦ 1 - x` in any ring. -/
theorem IsAlmostCleanElem.one_sub {R : Type*} [Ring R] {x : R} (hx : IsAlmostCleanElem x) :
    IsAlmostCleanElem (1 - x) := by
  rcases hx with ⟨e, r, he, hr, rfl⟩
  have hnr : -r ∈ nonZeroDivisors R := by
    rw [mem_nonZeroDivisors_iff] at hr ⊢
    exact ⟨fun y hy ↦ hr.1 y (by simpa using hy), fun y hy ↦ hr.2 y (by simpa using hy)⟩
  exact ⟨1 - e, -r, he.one_sub, hnr, by abel⟩

/-- Equivalence of `Ring.IsAlmostCleanElem` at `1 - x` and `x` in any ring. -/
theorem isAlmostCleanElem_one_sub_iff {R : Type*} [Ring R] {x : R} :
    IsAlmostCleanElem (1 - x) ↔ IsAlmostCleanElem x :=
  ⟨fun h ↦ sub_sub_cancel 1 x ▸ h.one_sub, IsAlmostCleanElem.one_sub⟩

/-- Binary products of semiclean semirings are semiclean. -/
instance instIsSemicleanRingProd {A B : Type*} [Semiring A] [Semiring B] [IsSemicleanRing A]
    [IsSemicleanRing B] : IsSemicleanRing (A × B) where
  isSemicleanElem x := by
    obtain ⟨a₁, u₁, ha₁, hu₁, hs₁⟩ := IsSemicleanRing.isSemicleanElem x.1
    obtain ⟨a₂, u₂, ha₂, hu₂, hs₂⟩ := IsSemicleanRing.isSemicleanElem x.2
    obtain ⟨k₁, l₁, hk₁, hkl₁, hpow₁⟩ := isPeriodicElem_iff_lt.mp ha₁
    obtain ⟨k₂, l₂, hk₂, hkl₂, hpow₂⟩ := isPeriodicElem_iff_lt.mp ha₂
    let k : ℕ := max k₁ k₂
    let d₁ : ℕ := l₁ - k₁
    let d₂ : ℕ := l₂ - k₂
    have hk : 0 < k := lt_of_lt_of_le hk₁ (le_max_left k₁ k₂)
    have hd₁ : 0 < d₁ := Nat.sub_pos_of_lt hkl₁
    have hd₂ : 0 < d₂ := Nat.sub_pos_of_lt hkl₂
    have hl : k < k + d₁ * d₂ := Nat.lt_add_of_pos_right (Nat.mul_pos hd₁ hd₂)
    have hp₁ : a₁ ^ (k + d₁ * d₂) = a₁ ^ k := by
      calc a₁ ^ (k + d₁ * d₂)
        _ = a₁ ^ ((k - k₁) + (k₁ + d₂ * d₁)) := by
            congr 1; rw [Nat.mul_comm d₁ d₂]; have := le_max_left k₁ k₂; omega
        _ = a₁ ^ (k - k₁) * a₁ ^ (k₁ + d₂ * d₁) := pow_add a₁ _ _
        _ = a₁ ^ (k - k₁) * a₁ ^ k₁ := by rw [pow_add_mul_sub_eq hkl₁.le hpow₁ d₂]
        _ = a₁ ^ ((k - k₁) + k₁) := (pow_add a₁ _ _).symm
        _ = a₁ ^ k := by rw [Nat.sub_add_cancel (le_max_left k₁ k₂)]
    have hp₂ : a₂ ^ (k + d₁ * d₂) = a₂ ^ k := by
      calc a₂ ^ (k + d₁ * d₂)
        _ = a₂ ^ ((k - k₂) + (k₂ + d₁ * d₂)) := by
            congr 1; have := le_max_right k₁ k₂; omega
        _ = a₂ ^ (k - k₂) * a₂ ^ (k₂ + d₁ * d₂) := pow_add a₂ _ _
        _ = a₂ ^ (k - k₂) * a₂ ^ k₂ := by rw [pow_add_mul_sub_eq hkl₂.le hpow₂ d₁]
        _ = a₂ ^ ((k - k₂) + k₂) := (pow_add a₂ _ _).symm
        _ = a₂ ^ k := by rw [Nat.sub_add_cancel (le_max_right k₁ k₂)]
    refine ⟨(a₁, a₂), (u₁, u₂), isPeriodicElem_iff_lt.mpr ⟨k, k + d₁ * d₂, hk, hl, ?_⟩,
      Prod.isUnit_iff.mpr ⟨hu₁, hu₂⟩, Prod.ext hs₁ hs₂⟩
    exact Prod.ext hp₁.symm hp₂.symm

/-- Binary products of almost clean rings are almost clean. -/
instance instIsAlmostCleanRingProd {A B : Type*} [Ring A] [Ring B] [IsAlmostCleanRing A]
    [IsAlmostCleanRing B] : IsAlmostCleanRing (A × B) where
  isAlmostCleanElem x := by
    obtain ⟨e₁, r₁, he₁, hr₁, hs₁⟩ := IsAlmostCleanRing.isAlmostCleanElem x.1
    obtain ⟨e₂, r₂, he₂, hr₂, hs₂⟩ := IsAlmostCleanRing.isAlmostCleanElem x.2
    rw [mem_nonZeroDivisors_iff] at hr₁ hr₂
    have hr : (r₁, r₂) ∈ nonZeroDivisors (A × B) := by
      rw [mem_nonZeroDivisors_iff]
      refine ⟨fun y hy ↦ Prod.ext (hr₁.1 y.1 (congrArg Prod.fst hy))
          (hr₂.1 y.2 (congrArg Prod.snd hy)),
        fun y hy ↦ Prod.ext (hr₁.2 y.1 (congrArg Prod.fst hy))
          (hr₂.2 y.2 (congrArg Prod.snd hy))⟩
    exact ⟨(e₁, e₂), (r₁, r₂), Prod.ext he₁.eq he₂.eq, hr, Prod.ext hs₁ hs₂⟩

/-- Arbitrary direct products of almost clean rings are almost clean. -/
instance instIsAlmostCleanRingPi {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)]
    [∀ i, IsAlmostCleanRing (A i)] : IsAlmostCleanRing (∀ i, A i) where
  isAlmostCleanElem x := by
    choose e r he hr hsum using fun i ↦ IsAlmostCleanRing.isAlmostCleanElem (x i)
    have hr_pi : r ∈ nonZeroDivisors (∀ i, A i) := by
      rw [mem_nonZeroDivisors_iff]
      refine ⟨fun y hy ↦ funext fun i ↦ (mem_nonZeroDivisors_iff.mp (hr i)).1 (y i)
          (congr_fun hy i),
        fun y hy ↦ funext fun i ↦ (mem_nonZeroDivisors_iff.mp (hr i)).2 (y i)
          (congr_fun hy i)⟩
    exact ⟨e, r, funext fun i ↦ (he i).eq, hr_pi, funext hsum⟩

end Functoriality

/-! ### 3. Clean Hierarchy, Commutative Regularity, and Monk's Criterion -/

section Hierarchy

/-- Every clean element of a ring is weakly clean. -/
theorem IsCleanElem.isWeaklyCleanElem {R : Type*} [Ring R] {x : R} (hx : IsCleanElem x) :
    IsWeaklyCleanElem x := by
  rcases hx with ⟨e, u, he, hu, rfl⟩
  exact ⟨e, u, he, hu, Or.inl (add_comm e u)⟩

/-- Every clean ring is weakly clean. -/
instance (priority := 100) IsCleanRing.toIsWeaklyCleanRing {R : Type*} [Ring R] [IsCleanRing R] :
    IsWeaklyCleanRing R :=
  ⟨fun x ↦ (IsCleanRing.isCleanElem x).isWeaklyCleanElem⟩

/-- Every idempotent element of a monoid is periodic (`e ^ 1 = e ^ 2`). -/
theorem _root_.IsIdempotentElem.isPeriodicElem {R : Type*} [Monoid R] {e : R}
    (he : IsIdempotentElem e) : IsPeriodicElem e :=
  ⟨1, 2, Nat.zero_lt_one, by omega, by omega, by simpa [pow_two] using he.eq.symm⟩

/-- The multiplicative identity `1` is periodic in every monoid. -/
theorem isPeriodicElem_one {R : Type*} [Monoid R] : IsPeriodicElem (1 : R) :=
  IsIdempotentElem.one.isPeriodicElem

/-- The additive identity `0` is periodic in every monoid with zero. -/
theorem isPeriodicElem_zero {R : Type*} [MonoidWithZero R] : IsPeriodicElem (0 : R) :=
  IsIdempotentElem.zero.isPeriodicElem

/-- For every idempotent `e` of a ring `R`, `-e` is periodic (`(-e) ^ 1 = (-e) ^ 3`). -/
theorem _root_.IsIdempotentElem.neg_isPeriodicElem {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) : IsPeriodicElem (-e) := by
  refine ⟨1, 3, Nat.zero_lt_one, by omega, by omega, ?_⟩
  calc (-e) ^ 1 = -e := pow_one (-e)
    _ = -(e * e * e) := by rw [he.eq, he.eq]
    _ = (-e) * (-e) * (-e) := by rw [neg_mul_neg, mul_neg]
    _ = (-e) ^ 3 := by rw [pow_succ, pow_two]

/-- Every nilpotent element of a semiring is periodic. -/
theorem _root_.IsNilpotent.isPeriodicElem {R : Type*} [Semiring R] {a : R} (ha : IsNilpotent a) :
    IsPeriodicElem a := by
  obtain ⟨n, hn⟩ := ha
  have hn1 : a ^ (n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  refine ⟨n + 1, n + 2, Nat.succ_pos n, Nat.succ_pos (n + 1), Nat.ne_of_lt (Nat.lt_succ_self _),
    ?_⟩
  calc a ^ (n + 1) = 0 := hn1
    _ = a ^ (n + 1) * a := by rw [hn1, zero_mul]
    _ = a ^ (n + 2) := (pow_succ a (n + 1)).symm

/-- Every clean element of a semiring is semiclean. -/
theorem IsCleanElem.isSemicleanElem {R : Type*} [Semiring R] {x : R} (hx : IsCleanElem x) :
    IsSemicleanElem x := by
  rcases hx with ⟨e, u, he, hu, rfl⟩
  exact ⟨e, u, he.isPeriodicElem, hu, rfl⟩

/-- Every clean semiring is semiclean. -/
instance (priority := 90) IsCleanRing.toIsSemicleanRing {R : Type*} [Semiring R] [IsCleanRing R] :
    IsSemicleanRing R :=
  ⟨fun x ↦ (IsCleanRing.isCleanElem x).isSemicleanElem⟩

/-- Every weakly clean element of a ring is semiclean. -/
theorem IsWeaklyCleanElem.isSemicleanElem {R : Type*} [Ring R] {x : R} (hx : IsWeaklyCleanElem x) :
    IsSemicleanElem x := by
  rcases hx with ⟨e, u, he, hu, rfl | rfl⟩
  · exact ⟨e, u, he.isPeriodicElem, hu, add_comm u e⟩
  · exact ⟨-e, u, he.neg_isPeriodicElem, hu, (sub_eq_add_neg u e).trans (add_comm u (-e))⟩

/-- Every weakly clean ring is semiclean. -/
instance (priority := 100) IsWeaklyCleanRing.toIsSemicleanRing {R : Type*} [Ring R]
    [IsWeaklyCleanRing R] : IsSemicleanRing R :=
  ⟨fun x ↦ (IsWeaklyCleanRing.isWeaklyCleanElem x).isSemicleanElem⟩

/-- Every clean element of a semiring is almost clean, since units lie in `nonZeroDivisors R`. -/
theorem IsCleanElem.isAlmostCleanElem {R : Type*} [Semiring R] {x : R} (hx : IsCleanElem x) :
    IsAlmostCleanElem x := by
  rcases hx with ⟨e, u, he, hu, rfl⟩
  exact ⟨e, u, he, hu.mem_nonZeroDivisors, rfl⟩

/-- Every clean ring is almost clean. -/
instance (priority := 100) IsCleanRing.toIsAlmostCleanRing {R : Type*} [Ring R] [IsCleanRing R] :
    IsAlmostCleanRing R :=
  ⟨fun x ↦ (IsCleanRing.isCleanElem x).isAlmostCleanElem⟩

/-- Every non-zero-divisor is almost clean (`r = 0 + r`). -/
theorem isAlmostCleanElem_of_mem_nonZeroDivisors {R : Type*} [Semiring R] {r : R}
    (hr : r ∈ nonZeroDivisors R) : IsAlmostCleanElem r :=
  ⟨0, r, IsIdempotentElem.zero, hr, (zero_add r).symm⟩

/-- Every ring without zero divisors is almost clean (`0 = 1 + (-1)` and nonzero `x = 0 + x`). -/
instance (priority := 80) isAlmostCleanRing_of_noZeroDivisors {R : Type*} [Ring R]
    [NoZeroDivisors R] : IsAlmostCleanRing R where
  isAlmostCleanElem x := by
    by_cases hx : x = 0
    · exact ⟨1, -1, IsIdempotentElem.one, isUnit_one.neg.mem_nonZeroDivisors, by
        rw [hx, add_neg_cancel]⟩
    · exact isAlmostCleanElem_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hx)

/-- Every unit of a ring is weakly clean. -/
theorem isWeaklyCleanElem_of_isUnit {R : Type*} [Ring R] {u : R} (hu : IsUnit u) :
    IsWeaklyCleanElem u :=
  (isStronglyCleanElem_of_isUnit hu).isCleanElem.isWeaklyCleanElem

/-- Zero is weakly clean in every ring. -/
theorem isWeaklyCleanElem_zero {R : Type*} [Ring R] : IsWeaklyCleanElem (0 : R) :=
  isStronglyCleanElem_zero.isCleanElem.isWeaklyCleanElem

/-- One is weakly clean in every ring. -/
theorem isWeaklyCleanElem_one {R : Type*} [Ring R] : IsWeaklyCleanElem (1 : R) :=
  isStronglyCleanElem_one.isCleanElem.isWeaklyCleanElem

/-- Every idempotent of a ring is weakly clean. -/
theorem _root_.IsIdempotentElem.isWeaklyCleanElem {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) : IsWeaklyCleanElem e :=
  he.isStronglyCleanElem.isCleanElem.isWeaklyCleanElem

/-- Every nilpotent element of a ring is weakly clean. -/
theorem _root_.IsNilpotent.isWeaklyCleanElem {R : Type*} [Ring R] {x : R}
    (hx : IsNilpotent x) : IsWeaklyCleanElem x :=
  hx.isStronglyCleanElem.isCleanElem.isWeaklyCleanElem

/-- Every element of `Ring.jacobson R` is weakly clean. -/
theorem isWeaklyCleanElem_of_mem_jacobson {R : Type*} [Ring R] {x : R}
    (hx : x ∈ Ring.jacobson R) : IsWeaklyCleanElem x :=
  (isStronglyCleanElem_of_mem_jacobson hx).isCleanElem.isWeaklyCleanElem

/-- Every unit of a ring is semiclean. -/
theorem isSemicleanElem_of_isUnit {R : Type*} [Ring R] {u : R} (hu : IsUnit u) :
    IsSemicleanElem u :=
  (isWeaklyCleanElem_of_isUnit hu).isSemicleanElem

/-- Zero is semiclean in every ring. -/
theorem isSemicleanElem_zero {R : Type*} [Ring R] : IsSemicleanElem (0 : R) :=
  isWeaklyCleanElem_zero.isSemicleanElem

/-- One is semiclean in every ring. -/
theorem isSemicleanElem_one {R : Type*} [Ring R] : IsSemicleanElem (1 : R) :=
  isWeaklyCleanElem_one.isSemicleanElem

/-- Every idempotent of a ring is semiclean. -/
theorem _root_.IsIdempotentElem.isSemicleanElem {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) : IsSemicleanElem e :=
  he.isWeaklyCleanElem.isSemicleanElem

/-- Every nilpotent element of a ring is semiclean. -/
theorem _root_.IsNilpotent.isSemicleanElem {R : Type*} [Ring R] {x : R}
    (hx : IsNilpotent x) : IsSemicleanElem x :=
  hx.isWeaklyCleanElem.isSemicleanElem

/-- Every element of `Ring.jacobson R` is semiclean. -/
theorem isSemicleanElem_of_mem_jacobson {R : Type*} [Ring R] {x : R}
    (hx : x ∈ Ring.jacobson R) : IsSemicleanElem x :=
  (isWeaklyCleanElem_of_mem_jacobson hx).isSemicleanElem

/-- In a commutative ring `R`, any element `a` admitting `x : R` with `a * x * a = a` is clean:
setting `c = x * x * a`, the element `e = 1 - a * c` is idempotent and `u = a + a * c - 1` is a
unit with inverse `c + a * c - 1`. -/
theorem isCleanElem_of_exists_mul_self {R : Type*} [CommRing R] {a : R}
    (ha : ∃ x : R, a * x * a = a) : IsCleanElem a := by
  obtain ⟨x, hx⟩ := ha
  let c : R := x * x * a
  have haca : a * c * a = a := by
    calc a * c * a = (a * x * a) * (a * x) := by simp only [c]; ring
      _ = a * (a * x) := by rw [hx]
      _ = a * x * a := by ring
      _ = a := hx
  have hcac : c * a * c = c := by
    calc c * a * c = x * x * (a * x * a) * (x * a) := by simp only [c]; ring
      _ = x * x * a * (x * a) := by rw [hx]
      _ = x * x * (a * x * a) := by ring
      _ = c := by rw [hx]
  have hac_idem : IsIdempotentElem (a * c) := by
    rw [isIdempotentElem_iff]
    calc (a * c) * (a * c) = (a * c * a) * c := by ring
      _ = a * c := by rw [haca]
  let e : R := 1 - a * c
  let u : R := a + a * c - 1
  let v : R := c + a * c - 1
  have huv : u * v = 1 := by
    calc u * v = (a * c * a - a) + (c * a * c - c) + ((a * c) * (a * c) - a * c) + 1 := by
          simp only [u, v]; ring
      _ = 1 := by rw [haca, hcac, hac_idem.eq]; ring
  have hvu : v * u = 1 := (mul_comm v u).trans huv
  exact ⟨e, u, hac_idem.one_sub, isUnit_iff_exists.mpr ⟨v, huv, hvu⟩, by simp only [e, u]; ring⟩

/-- Every commutative von Neumann regular ring is clean (hence also weakly clean, semiclean, and
almost clean). -/
instance (priority := 100) IsVonNeumannRegular.isCleanRing {R : Type*} [CommRing R]
    [IsVonNeumannRegular R] : IsCleanRing R :=
  ⟨fun a ↦ isCleanElem_of_exists_mul_self (IsVonNeumannRegular.exists_mul_self a)⟩

/-- For every type `D`, the function ring `C(L(D), ℝ)` on the one-point Lindelöfication
`TopologicalSpace.OnePointLindelof D` is clean (hence weakly clean, semiclean, and almost clean). -/
theorem isCleanRing_continuousMap_onePointLindelof (D : Type*) :
    IsCleanRing C(TopologicalSpace.OnePointLindelof D, ℝ) := by
  have : IsVonNeumannRegular C(TopologicalSpace.OnePointLindelof D, ℝ) :=
    TopologicalSpace.OnePointLindelof.isVonNeumannRegular_continuousMap D
  infer_instance

/-- **Monk's characterization of exchange elements** in a commutative ring `R`: `a` is an exchange
element if and only if there exist `b, c : R` with `b * a * b = b` and
`c * (1 - a) * (1 - b * a) = 1 - b * a`. -/
theorem isExchangeElem_iff_monk {R : Type*} [CommRing R] {a : R} :
    IsExchangeElem a ↔ ∃ b c : R, b * a * b = b ∧ c * (1 - a) * (1 - b * a) = 1 - b * a := by
  rw [isExchangeElem_iff_exists_mul]
  refine ⟨fun ⟨e, x, y, he, hxa, hya⟩ ↦ ⟨e * x, y, ?_, ?_⟩, fun ⟨b, c, hb, hc⟩ ↦ ?_⟩
  · calc (e * x) * a * (e * x) = e * (x * a) * e * x := by simp only [mul_assoc]
      _ = e * e * e * x := by rw [hxa]
      _ = e * x := by rw [he.eq, he.eq]
  · have hba : (e * x) * a = e := by rw [mul_assoc, hxa, he.eq]
    rw [hba, hya, he.one_sub.eq]
  · have he : IsIdempotentElem (b * a) := by
      rw [isIdempotentElem_iff]
      calc (b * a) * (b * a) = (b * a * b) * a := by ring
        _ = b * a := by rw [hb]
    refine ⟨b * a, b, c * (1 - b * a), he, rfl, ?_⟩
    calc c * (1 - b * a) * (1 - a) = c * (1 - a) * (1 - b * a) := by ring
      _ = 1 - b * a := hc

end Hierarchy

end Ring

/-! ### 4. Periodic Elements in `ℝ` and Concrete `[Nontrivial]` Separation Witnesses -/

namespace Real

/-- Every periodic element of `ℝ` is `0`, `1`, or `-1`. -/
theorem eq_zero_or_one_or_neg_one_of_isPeriodicElem {a : ℝ} (ha : Ring.IsPeriodicElem a) :
    a = 0 ∨ a = 1 ∨ a = -1 := by
  obtain ⟨k, l, hk, hkl, hpow⟩ := Ring.isPeriodicElem_iff_lt.mp ha
  by_cases ha0 : a = 0
  · exact Or.inl ha0
  · right
    have hd : 0 < l - k := Nat.sub_pos_of_lt hkl
    have hmul : a ^ k * a ^ (l - k) = a ^ k * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hkl.le, hpow, mul_one]
    have hpow1 : a ^ (l - k) = 1 := mul_left_cancel₀ (pow_ne_zero k ha0) hmul
    have habs : |a| ^ (l - k) = 1 := by rw [← abs_pow, hpow1, abs_one]
    rcases lt_trichotomy |a| 1 with hlt | heq | hgt
    · have hle : |a| ^ (l - k) ≤ |a| := pow_le_of_le_one (abs_nonneg a) hlt.le hd.ne'
      linarith
    · exact (abs_eq zero_le_one).mp heq
    · have h1lt : 1 < |a| ^ (l - k) := one_lt_pow₀ hgt hd.ne'
      linarith

end Real

namespace Int

/-- Every periodic element of `ℤ` is `0`, `1`, or `-1`. -/
theorem eq_zero_or_one_or_neg_one_of_isPeriodicElem {a : ℤ} (ha : Ring.IsPeriodicElem a) :
    a = 0 ∨ a = 1 ∨ a = -1 := by
  have hr := Real.eq_zero_or_one_or_neg_one_of_isPeriodicElem (ha.map (Int.castRingHom ℝ))
  rcases hr with h | h | h
  · left; simpa using h
  · right; left; simpa using h
  · right; right; exact Int.cast_injective (by simpa using h)

/-- `ℤ` is an almost clean ring: `0 = 1 + (-1)` and every nonzero `n` writes as `0 + n` with
`n ∈ nonZeroDivisors ℤ`. -/
instance isAlmostCleanRing : Ring.IsAlmostCleanRing ℤ where
  isAlmostCleanElem n := by
    by_cases hn : n = 0
    · refine ⟨1, -1, IsIdempotentElem.one, mem_nonZeroDivisors_of_ne_zero (by norm_num), ?_⟩
      omega
    · exact ⟨0, n, IsIdempotentElem.zero, mem_nonZeroDivisors_of_ne_zero hn, (zero_add n).symm⟩

/-- In `ℤ`, `3` is not semiclean. -/
theorem not_isSemicleanElem_three : ¬ Ring.IsSemicleanElem (3 : ℤ) := by
  rintro ⟨a, u, ha, hu, hsum⟩
  rcases eq_zero_or_one_or_neg_one_of_isPeriodicElem ha with rfl | rfl | rfl <;>
    rcases Int.isUnit_iff.mp hu with rfl | rfl <;> omega

/-- `ℤ` is not a semiclean ring. -/
theorem not_isSemicleanRing : ¬ Ring.IsSemicleanRing ℤ :=
  fun h ↦ not_isSemicleanElem_three (h.isSemicleanElem 3)

/-- `ℤ` is not a weakly clean ring. -/
theorem not_isWeaklyCleanRing : ¬ Ring.IsWeaklyCleanRing ℤ :=
  fun h ↦ not_isSemicleanRing h.toIsSemicleanRing

/-- In `ℤ`, `-1` is periodic (`(-1) ^ 1 = (-1) ^ 3`). -/
theorem isPeriodicElem_neg_one : Ring.IsPeriodicElem (-1 : ℤ) :=
  IsIdempotentElem.one.neg_isPeriodicElem

/-- In `ℤ`, `-1` is not idempotent. -/
theorem not_isIdempotentElem_neg_one : ¬ IsIdempotentElem (-1 : ℤ) := by
  rw [isIdempotentElem_iff]
  norm_num

/-- In `ℤ`, `-2 = (-1) - 1` is weakly clean (and hence semiclean), contrasting with
`Int.not_isExchangeElem_neg_two`. -/
theorem isWeaklyCleanElem_neg_two : Ring.IsWeaklyCleanElem (-2 : ℤ) :=
  ⟨1, -1, IsIdempotentElem.one, isUnit_one.neg, Or.inr (by norm_num)⟩

end Int

namespace ZMod

/-- For every nonzero modulus `n : ℕ` (`[NeZero n]`), `ZMod n` is a weakly clean ring. -/
instance isWeaklyCleanRing (n : ℕ) [NeZero n] : Ring.IsWeaklyCleanRing (ZMod n) :=
  inferInstance

/-- For every nonzero modulus `n : ℕ` (`[NeZero n]`), `ZMod n` is a semiclean ring. -/
instance isSemicleanRing (n : ℕ) [NeZero n] : Ring.IsSemicleanRing (ZMod n) :=
  inferInstance

/-- For every nonzero modulus `n : ℕ` (`[NeZero n]`), `ZMod n` is an almost clean ring. -/
instance isAlmostCleanRing (n : ℕ) [NeZero n] : Ring.IsAlmostCleanRing (ZMod n) :=
  inferInstance

/-- Guard sharpness at `n = 0`: `ZMod 0` (`≃+* ℤ`) is not a weakly clean ring. -/
theorem not_isWeaklyCleanRing_zero : ¬ Ring.IsWeaklyCleanRing (ZMod 0) :=
  (RingEquiv.refl ℤ).isWeaklyCleanRing_iff.not.mp Int.not_isWeaklyCleanRing

/-- Guard sharpness at `n = 0`: `ZMod 0` (`≃+* ℤ`) is not a semiclean ring. -/
theorem not_isSemicleanRing_zero : ¬ Ring.IsSemicleanRing (ZMod 0) :=
  (RingEquiv.refl ℤ).isSemicleanRing_iff.not.mp Int.not_isSemicleanRing

/-- `ZMod 0` (`≃+* ℤ`) is an almost clean ring. -/
instance isAlmostCleanRing_zero : Ring.IsAlmostCleanRing (ZMod 0) :=
  (RingEquiv.refl ℤ).isAlmostCleanRing_iff.mp Int.isAlmostCleanRing

end ZMod

namespace Ring

private def ratSubringCoprime15 : Subring ℚ where
  carrier := {q : ℚ | ¬ 3 ∣ q.den ∧ ¬ 5 ∣ q.den}
  mul_mem' {p q} hp hq := by
    have hdvd : (p * q).den ∣ p.den * q.den := Rat.mul_den_dvd p q
    exact ⟨fun h3 ↦ (Nat.Prime.dvd_mul Nat.prime_three).mp (h3.trans hdvd) |>.elim hp.1 hq.1,
      fun h5 ↦ (Nat.Prime.dvd_mul Nat.prime_five).mp (h5.trans hdvd) |>.elim hp.2 hq.2⟩
  one_mem' := by simp
  add_mem' {p q} hp hq := by
    have hdvd : (p + q).den ∣ p.den * q.den := Rat.add_den_dvd p q
    exact ⟨fun h3 ↦ (Nat.Prime.dvd_mul Nat.prime_three).mp (h3.trans hdvd) |>.elim hp.1 hq.1,
      fun h5 ↦ (Nat.Prime.dvd_mul Nat.prime_five).mp (h5.trans hdvd) |>.elim hp.2 hq.2⟩
  zero_mem' := by simp
  neg_mem' {p} hp := by simpa using hp

private lemma isUnit_ratSubringCoprime15_of_not_dvd {q : ratSubringCoprime15}
    (h3 : ¬ (3 : ℤ) ∣ q.1.num) (h5 : ¬ (5 : ℤ) ∣ q.1.num) : IsUnit q := by
  have hne : q.1 ≠ 0 := by
    intro h0
    apply h3
    rw [h0, Rat.zero_num]
    exact dvd_zero 3
  have hden_inv : (q.1⁻¹).den = q.1.num.natAbs := Rat.den_inv_of_ne_zero hne
  have h3d : ¬ 3 ∣ (q.1⁻¹).den := by
    rw [hden_inv]
    intro h
    exact h3 (Int.ofNat_dvd_left.mpr h)
  have h5d : ¬ 5 ∣ (q.1⁻¹).den := by
    rw [hden_inv]
    intro h
    exact h5 (Int.ofNat_dvd_left.mpr h)
  refine isUnit_iff_exists.mpr ⟨⟨q.1⁻¹, h3d, h5d⟩, ?_, ?_⟩ <;>
    exact Subtype.ext (by simp [mul_inv_cancel₀ hne, inv_mul_cancel₀ hne])

private lemma not_isUnit_ratSubringCoprime15_of_dvd {n : ℤ} (h6 : (3 : ℤ) ∣ n ∨ (5 : ℤ) ∣ n) :
    ¬ IsUnit (⟨(n : ℚ), by simp⟩ : ratSubringCoprime15) := by
  intro hu
  obtain ⟨v, huv, _⟩ := isUnit_iff_exists.mp hu
  have hmul : (n : ℚ) * v.1 = 1 := congrArg Subtype.val huv
  have hv3 : ¬ 3 ∣ v.1.den := v.2.1
  have hv5 : ¬ 5 ∣ v.1.den := v.2.2
  have hv_num : (n : ℚ) * (v.1.num : ℚ) = (v.1.den : ℚ) := by
    have hv_rat : v.1 = (v.1.num : ℚ) / (v.1.den : ℚ) := (Rat.num_div_den v.1).symm
    have hden_ne : (v.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v.1.den_ne_zero
    calc (n : ℚ) * (v.1.num : ℚ) = ((n : ℚ) * ((v.1.num : ℚ) / (v.1.den : ℚ))) * (v.1.den : ℚ) := by
          field_simp [hden_ne]
      _ = ((n : ℚ) * v.1) * (v.1.den : ℚ) := by rw [← hv_rat]
      _ = (v.1.den : ℚ) := by rw [hmul, one_mul]
  have hZ : n * v.1.num = (v.1.den : ℤ) := by exact_mod_cast hv_num
  rcases h6 with h3 | h5
  · exact hv3 (Int.ofNat_dvd.mp ⟨(n / 3) * v.1.num, by
      calc (v.1.den : ℤ) = n * v.1.num := hZ.symm
        _ = (3 * (n / 3)) * v.1.num := by rw [Int.mul_ediv_cancel' h3]
        _ = 3 * ((n / 3) * v.1.num) := mul_assoc _ _ _⟩)
  · exact hv5 (Int.ofNat_dvd.mp ⟨(n / 5) * v.1.num, by
      calc (v.1.den : ℤ) = n * v.1.num := hZ.symm
        _ = (5 * (n / 5)) * v.1.num := by rw [Int.mul_ediv_cancel' h5]
        _ = 5 * ((n / 5) * v.1.num) := mul_assoc _ _ _⟩)

private lemma sub_one_num_rat (q : ℚ) : (q - 1).num = q.num - (q.den : ℤ) := by
  have h := Rat.sub_num_den' q 1
  have hden : (q - 1).den = q.den := Rat.sub_ofNat_den q 1
  simp only [Rat.den_ofNat, Rat.num_ofNat, Nat.cast_one, mul_one, one_mul, hden] at h
  exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr q.den_ne_zero) h

private lemma add_one_num_rat (q : ℚ) : (q + 1).num = q.num + (q.den : ℤ) := by
  have h := Rat.add_num_den' q 1
  have hden : (q + 1).den = q.den := Rat.add_ofNat_den q 1
  simp only [Rat.den_ofNat, Rat.num_ofNat, Nat.cast_one, mul_one, one_mul, hden] at h
  exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr q.den_ne_zero) h

private instance instIsWeaklyCleanRingRatSubringCoprime15 :
    IsWeaklyCleanRing ratSubringCoprime15 where
  isWeaklyCleanElem x := by
    let a : ℤ := x.1.num
    let b : ℤ := (x.1.den : ℤ)
    have h3b : ¬ (3 : ℤ) ∣ b := Int.ofNat_dvd.not.mpr x.2.1
    have h5b : ¬ (5 : ℤ) ∣ b := Int.ofNat_dvd.not.mpr x.2.2
    have hsub_unit : ¬ (3 : ℤ) ∣ (a - b) → ¬ (5 : ℤ) ∣ (a - b) → IsWeaklyCleanElem x :=
      fun h3s h5s ↦ ⟨1, x - 1, IsIdempotentElem.one,
        isUnit_ratSubringCoprime15_of_not_dvd (by simpa [sub_one_num_rat] using h3s)
          (by simpa [sub_one_num_rat] using h5s),
        Or.inl (sub_add_cancel x 1).symm⟩
    have hadd_unit : ¬ (3 : ℤ) ∣ (a + b) → ¬ (5 : ℤ) ∣ (a + b) → IsWeaklyCleanElem x :=
      fun h3s h5s ↦ ⟨1, x + 1, IsIdempotentElem.one,
        isUnit_ratSubringCoprime15_of_not_dvd (by simpa [add_one_num_rat] using h3s)
          (by simpa [add_one_num_rat] using h5s),
        Or.inr (eq_sub_iff_add_eq.mpr rfl)⟩
    by_cases h3a : (3 : ℤ) ∣ a <;> by_cases h5a : (5 : ℤ) ∣ a
    · exact hsub_unit (fun ⟨k, hk⟩ ↦ h3b ⟨a / 3 - k, by have := Int.mul_ediv_cancel' h3a; linarith⟩)
        (fun ⟨k, hk⟩ ↦ h5b ⟨a / 5 - k, by have := Int.mul_ediv_cancel' h5a; linarith⟩)
    · have h3sub : ¬ (3 : ℤ) ∣ (a - b) :=
        fun ⟨k, hk⟩ ↦ h3b ⟨a / 3 - k, by have := Int.mul_ediv_cancel' h3a; linarith⟩
      have h3add : ¬ (3 : ℤ) ∣ (a + b) :=
        fun ⟨k, hk⟩ ↦ h3b ⟨k - a / 3, by have := Int.mul_ediv_cancel' h3a; linarith⟩
      by_cases h5sub : (5 : ℤ) ∣ (a - b)
      · refine hadd_unit h3add fun h5add ↦ h5a ?_
        obtain ⟨k, hk⟩ := h5add
        obtain ⟨m, hm⟩ := h5sub
        exact ⟨a - 2 * (k + m), by linarith⟩
      · exact hsub_unit h3sub h5sub
    · have h5sub : ¬ (5 : ℤ) ∣ (a - b) :=
        fun ⟨k, hk⟩ ↦ h5b ⟨a / 5 - k, by have := Int.mul_ediv_cancel' h5a; linarith⟩
      have h5add : ¬ (5 : ℤ) ∣ (a + b) :=
        fun ⟨k, hk⟩ ↦ h5b ⟨k - a / 5, by have := Int.mul_ediv_cancel' h5a; linarith⟩
      by_cases h3sub : (3 : ℤ) ∣ (a - b)
      · refine hadd_unit (fun h3add ↦ h3a ?_) h5add
        obtain ⟨k, hk⟩ := h3add
        obtain ⟨m, hm⟩ := h3sub
        exact ⟨a - (k + m), by linarith⟩
      · exact hsub_unit h3sub h5sub
    · exact ⟨0, x, IsIdempotentElem.zero, isUnit_ratSubringCoprime15_of_not_dvd h3a h5a,
        Or.inl (add_zero x).symm⟩

/-- There exists a nontrivial commutative weakly clean ring (namely the semilocal domain
`ℤ_{(3,5)} ⊆ ℚ`) that is not clean (and hence not an exchange ring). -/
theorem exists_isWeaklyCleanRing_not_isCleanRing :
    ∃ (R : Type) (_ : CommRing R), Nontrivial R ∧ IsWeaklyCleanRing R ∧ ¬ IsCleanRing R := by
  refine ⟨ratSubringCoprime15, inferInstance, inferInstance,
    instIsWeaklyCleanRingRatSubringCoprime15, fun hclean ↦ ?_⟩
  obtain ⟨e, u, he, hu, hsum⟩ := hclean.isCleanElem ⟨6, by simp⟩
  have h01 : e = 0 ∨ e = 1 := IsIdempotentElem.iff_eq_zero_or_one.mp he
  rcases h01 with rfl | rfl
  · rw [zero_add] at hsum
    exact not_isUnit_ratSubringCoprime15_of_dvd (Or.inl ⟨2, by norm_num⟩) (hsum ▸ hu)
  · have hval : (6 : ℚ) = (1 : ℚ) + u.1 := congrArg Subtype.val hsum
    have hu5 : u = ⟨5, by simp⟩ := Subtype.ext (by linarith)
    exact not_isUnit_ratSubringCoprime15_of_dvd (Or.inr ⟨1, by norm_num⟩) (hu5 ▸ hu)

/-- There exists a nontrivial commutative semiclean ring (namely `ℤ_{(3,5)} × ℤ_{(3,5)}`) that
is not weakly clean. -/
theorem exists_isSemicleanRing_not_isWeaklyCleanRing :
    ∃ (R : Type) (_ : CommRing R), Nontrivial R ∧ IsSemicleanRing R ∧ ¬ IsWeaklyCleanRing R := by
  let _ : IsWeaklyCleanRing ratSubringCoprime15 := instIsWeaklyCleanRingRatSubringCoprime15
  refine ⟨ratSubringCoprime15 × ratSubringCoprime15, inferInstance, inferInstance,
    inferInstance, fun hwc ↦ ?_⟩
  let x₆ : ratSubringCoprime15 := ⟨6, by simp⟩
  obtain ⟨e, u, he, hu, hsum⟩ := hwc.isWeaklyCleanElem (x₆, -x₆)
  rcases hsum with hadd | hsub
  · have he1 : e.1 = 0 ∨ e.1 = 1 := IsIdempotentElem.iff_eq_zero_or_one.mp (congrArg Prod.fst he)
    have hu1 : IsUnit u.1 := (Prod.isUnit_iff.mp hu).1
    have hx1 : x₆ = u.1 + e.1 := congrArg Prod.fst hadd
    rcases he1 with h0 | h1
    · rw [h0, add_zero] at hx1
      exact not_isUnit_ratSubringCoprime15_of_dvd (Or.inl ⟨2, by norm_num⟩) (hx1 ▸ hu1)
    · have hval : (6 : ℚ) = u.1.1 + 1 := by rw [h1] at hx1; exact congrArg Subtype.val hx1
      have hu5 : u.1 = ⟨5, by simp⟩ := Subtype.ext (by linarith)
      exact not_isUnit_ratSubringCoprime15_of_dvd (Or.inr ⟨1, by norm_num⟩) (hu5 ▸ hu1)
  · have he2 : e.2 = 0 ∨ e.2 = 1 := IsIdempotentElem.iff_eq_zero_or_one.mp (congrArg Prod.snd he)
    have hu2 : IsUnit u.2 := (Prod.isUnit_iff.mp hu).2
    have hx2 : -x₆ = u.2 - e.2 := congrArg Prod.snd hsub
    rcases he2 with h0 | h1
    · rw [h0, sub_zero] at hx2
      exact not_isUnit_ratSubringCoprime15_of_dvd (Or.inl ⟨-2, by norm_num⟩) (hx2 ▸ hu2)
    · have hval : -(6 : ℚ) = u.2.1 - 1 := by rw [h1] at hx2; exact congrArg Subtype.val hx2
      have hu5 : u.2 = ⟨-5, by simp⟩ := Subtype.ext (by linarith)
      exact not_isUnit_ratSubringCoprime15_of_dvd (Or.inr ⟨-1, by norm_num⟩) (hu5 ▸ hu2)

end Ring

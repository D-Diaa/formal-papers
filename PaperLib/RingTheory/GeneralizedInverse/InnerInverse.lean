module

public import PaperLib.Algebra.Group.InverseSemigroup
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Algebra.Ring.Prod

/-!
# Inner Inverses, Element Annihilators, and Regular Principal-Ideal Duality

This module develops generalized $\{1\}$-inverses (`IsInnerInverse`), von Neumann regular elements
(`IsVonNeumannRegularElem`), chosen inner inverses (`innerInverse`), and reflexive
`IsSemigroupInverse` refinements $y a y$; defines element annihilators (`Ring.elemLeftAnnihilator`,
`Ring.elemRightAnnihilator`) and principal one-sided ideal bridges over semirings; proves Koliha's
idempotent annihilator formulas, Peirce complementation, span–annihilator duality, and the five-way
`List.TFAE` regularity theorem via `IsComplemented`; and gives separation witnesses on
$\mathbb{Z} \times \mathbb{Z}$ and $\mathbb{Z}$.

## Main declarations

- `IsInnerInverse`, `IsVonNeumannRegularElem`, `innerInverse`,
  `IsInnerInverse.isSemigroupInverse_mul_self`,
  `isVonNeumannRegularElem_iff_exists_isSemigroupInverse`: inner inverses $a y a = a$, regular
  elements, chosen inner inverse $a^-$, reflexive refinement $y a y$, and functoriality.
- `Ring.elemLeftAnnihilator`, `Ring.elemRightAnnihilator`, `RingEquiv.mem_leftAnnihilator_iff`,
  `RingEquiv.mem_rightAnnihilator_iff`, `RingEquiv.leftAnnihilator_eq_iff`,
  `RingEquiv.rightAnnihilator_eq_iff`, `mem_span_singleton_left_iff`,
  `mem_span_singleton_right_iff`, `span_singleton_left_le_iff`, `span_singleton_right_le_iff`:
  semiring annihilator ideals, isomorphism invariance, and principal one-sided ideals.
- `IsIdempotentElem.rightAnnihilator_eq_span_one_sub`,
  `IsIdempotentElem.leftAnnihilator_eq_span_one_sub`,
  `IsIdempotentElem.isCompl_span_right_rightAnnihilator`,
  `IsIdempotentElem.isCompl_span_left_leftAnnihilator`: Koliha's idempotent annihilator formulas
  and Peirce ideal complementation.
- `rightAnnihilator_anti_of_span_left_le`, `leftAnnihilator_anti_of_span_right_le`,
  `IsVonNeumannRegularElem.span_left_le_iff_rightAnnihilator_le`,
  `IsVonNeumannRegularElem.span_right_le_iff_leftAnnihilator_le`,
  `IsVonNeumannRegularElem.isComplemented_span_right`,
  `IsVonNeumannRegularElem.isComplemented_span_left`, `isVonNeumannRegularElem_tfae`:
  span–annihilator duality and five-way `List.TFAE` regularity equivalence.
- `isInnerInverse_prod_one_zero_one_two`, `not_isSemigroupInverse_prod_one_zero_one_two`,
  `exists_nontrivial_isInnerInverse_not_isSemigroupInverse`, `Int.not_isVonNeumannRegularElem_two`,
  `Int.not_isInnerInverse_two`, `Int.innerInverse_two`,
  `exists_nontrivial_not_isInnerInverse_ne`: separation witnesses on $\mathbb{Z} \times \mathbb{Z}$
  and $\mathbb{Z}$.
-/

@[expose] public section

section InnerInverseFoundations

/-- An element $y \in M$ is an *inner inverse* ($\{1\}$-inverse) of $a \in M$ if $(a y) a = a$. -/
def IsInnerInverse {M : Type*} [Mul M] (a y : M) : Prop := a * y * a = a

/-- Unfolding equivalence for `IsInnerInverse`. -/
@[simp, grind =] theorem isInnerInverse_iff {M : Type*} [Mul M] {a y : M} :
    IsInnerInverse a y ↔ a * y * a = a := Iff.rfl

/-- Equation projection for `IsInnerInverse`: $(a y) a = a$. -/
lemma IsInnerInverse.eq {M : Type*} [Mul M] {a y : M} (h : IsInnerInverse a y) :
    a * y * a = a := h

/-- An element $a \in M$ is *von Neumann regular* if it admits an inner inverse $y \in M$. -/
def IsVonNeumannRegularElem {M : Type*} [Mul M] (a : M) : Prop := ∃ y : M, IsInnerInverse a y

/-- Unfolding equivalence for `IsVonNeumannRegularElem`. -/
@[grind =] theorem isVonNeumannRegularElem_iff {M : Type*} [Mul M] {a : M} :
    IsVonNeumannRegularElem a ↔ ∃ y : M, IsInnerInverse a y := Iff.rfl

/-- Any element admitting an inner inverse is von Neumann regular. -/
lemma IsInnerInverse.isVonNeumannRegularElem {M : Type*} [Mul M] {a y : M}
    (h : IsInnerInverse a y) : IsVonNeumannRegularElem a := ⟨y, h⟩

/-- Chosen inner inverse $a^-$ of $a \in M$ when $a$ is von Neumann regular, and $0$ otherwise. -/
noncomputable def innerInverse {M : Type*} [Mul M] [Zero M] (a : M) : M := by
  classical exact if h : IsVonNeumannRegularElem a then Classical.choose h else 0

/-- Definitional unfolding of `innerInverse`. -/
lemma innerInverse_def {M : Type*} [Mul M] [Zero M] (a : M) :
    innerInverse a =
      (by classical exact if h : IsVonNeumannRegularElem a then Classical.choose h else 0) := rfl

/-- If $a \in M$ is von Neumann regular, then `innerInverse a` is an inner inverse of $a$. -/
theorem IsVonNeumannRegularElem.isInnerInverse_innerInverse {M : Type*} [Mul M] [Zero M] {a : M}
    (ha : IsVonNeumannRegularElem a) : IsInnerInverse a (innerInverse a) := by
  simp only [innerInverse, ha, ↓reduceDIte]; exact Classical.choose_spec ha

/-- If $a \in M$ is von Neumann regular, then $(a \cdot a^-) \cdot a = a$. -/
theorem IsVonNeumannRegularElem.mul_innerInverse_mul {M : Type*} [Mul M] [Zero M] {a : M}
    (ha : IsVonNeumannRegularElem a) : a * innerInverse a * a = a :=
  ha.isInnerInverse_innerInverse.eq

/-- When $a \in M$ is not von Neumann regular, `innerInverse a` equals $0$. -/
lemma innerInverse_eq_zero_of_not_isVonNeumannRegularElem {M : Type*} [Mul M] [Zero M] {a : M}
    (ha : ¬ IsVonNeumannRegularElem a) : innerInverse a = 0 := by
  simp only [innerInverse, ha, ↓reduceDIte]

/-- If $a$ and $y$ are semigroup inverses in $M$, then $y$ is an inner inverse of $a$. -/
lemma IsSemigroupInverse.isInnerInverse_left {M : Type*} [Semigroup M] {a y : M}
    (h : IsSemigroupInverse a y) : IsInnerInverse a y := (isSemigroupInverse_iff.mp h).1

/-- If $a$ and $y$ are semigroup inverses in $M$, then $a$ is an inner inverse of $y$. -/
lemma IsSemigroupInverse.isInnerInverse_right {M : Type*} [Semigroup M] {a y : M}
    (h : IsSemigroupInverse a y) : IsInnerInverse y a := (isSemigroupInverse_iff.mp h).2

/-- If $y$ is an inner inverse of $a$ in a semigroup $M$, then $a y$ is idempotent. -/
theorem IsInnerInverse.isIdempotentElem_mul_right {M : Type*} [Semigroup M] {a y : M}
    (h : IsInnerInverse a y) : IsIdempotentElem (a * y) := by
  rw [IsIdempotentElem, ← mul_assoc (a * y) a y, h.eq]

/-- If $y$ is an inner inverse of $a$ in a semigroup $M$, then $y a$ is idempotent. -/
theorem IsInnerInverse.isIdempotentElem_mul_left {M : Type*} [Semigroup M] {a y : M}
    (h : IsInnerInverse a y) : IsIdempotentElem (y * a) := by
  rw [IsIdempotentElem, mul_assoc y a (y * a), ← mul_assoc a y a, h.eq]

/-- If $y$ is an inner inverse of $a$ in a semigroup $M$, so is $y a y$. -/
theorem IsInnerInverse.isInnerInverse_mul_self {M : Type*} [Semigroup M] {a y : M}
    (h : IsInnerInverse a y) : IsInnerInverse a (y * a * y) := by
  rw [isInnerInverse_iff, ← mul_assoc a (y * a) y, ← mul_assoc a y a, h.eq, h.eq]

/-- If $y$ is an inner inverse of $a$ in a semigroup $M$, then $z = y a y$ satisfies $z a z = z$. -/
theorem IsInnerInverse.mul_self_mul_eq {M : Type*} [Semigroup M] {a y : M}
    (h : IsInnerInverse a y) : (y * a * y) * a * (y * a * y) = y * a * y := by
  calc (y * a * y) * a * (y * a * y) = y * ((a * y * a) * y * a) * y := by simp only [mul_assoc]
    _ = y * (a * y * a) * y := by conv_lhs => rw [h.eq]
    _ = y * a * y := by rw [h.eq]

/-- If $y$ is an inner inverse of $a$ in a semigroup $M$, $y a y$ is a semigroup inverse of $a$. -/
theorem IsInnerInverse.isSemigroupInverse_mul_self {M : Type*} [Semigroup M] {a y : M}
    (h : IsInnerInverse a y) : IsSemigroupInverse a (y * a * y) :=
  isSemigroupInverse_iff.mpr ⟨h.isInnerInverse_mul_self.eq, h.mul_self_mul_eq⟩

/-- Every von Neumann regular element of a semigroup admits a semigroup inverse. -/
theorem IsVonNeumannRegularElem.exists_isSemigroupInverse {M : Type*} [Semigroup M] {a : M}
    (ha : IsVonNeumannRegularElem a) : ∃ z : M, IsSemigroupInverse a z :=
  let ⟨y, hy⟩ := ha; ⟨y * a * y, hy.isSemigroupInverse_mul_self⟩

/-- In a semigroup $M$, $a$ is von Neumann regular iff $a$ admits a semigroup inverse. -/
theorem isVonNeumannRegularElem_iff_exists_isSemigroupInverse {M : Type*} [Semigroup M] {a : M} :
    IsVonNeumannRegularElem a ↔ ∃ z : M, IsSemigroupInverse a z :=
  ⟨IsVonNeumannRegularElem.exists_isSemigroupInverse,
    fun ⟨_, hz⟩ ↦ hz.isInnerInverse_left.isVonNeumannRegularElem⟩

/-- If $a$ is von Neumann regular in a semigroup equipped with $0$, then $a a^-$ is idempotent. -/
lemma IsVonNeumannRegularElem.isIdempotentElem_mul_innerInverse {M : Type*} [Semigroup M] [Zero M]
    {a : M} (ha : IsVonNeumannRegularElem a) : IsIdempotentElem (a * innerInverse a) :=
  ha.isInnerInverse_innerInverse.isIdempotentElem_mul_right

/-- If $a$ is von Neumann regular in a semigroup equipped with $0$, then $a^- a$ is idempotent. -/
lemma IsVonNeumannRegularElem.isIdempotentElem_innerInverse_mul {M : Type*} [Semigroup M] [Zero M]
    {a : M} (ha : IsVonNeumannRegularElem a) : IsIdempotentElem (innerInverse a * a) :=
  ha.isInnerInverse_innerInverse.isIdempotentElem_mul_left

/-- In any semigroup with zero, $a a^-$ is unconditionally idempotent for every $a \in M$. -/
theorem isIdempotentElem_mul_innerInverse {M : Type*} [SemigroupWithZero M] (a : M) :
    IsIdempotentElem (a * innerInverse a) := by
  by_cases ha : IsVonNeumannRegularElem a
  · exact ha.isIdempotentElem_mul_innerInverse
  · rw [innerInverse_eq_zero_of_not_isVonNeumannRegularElem ha, mul_zero]; exact zero_mul (0 : M)

/-- In any semigroup with zero, $a^- a$ is unconditionally idempotent for every $a \in M$. -/
theorem isIdempotentElem_innerInverse_mul {M : Type*} [SemigroupWithZero M] (a : M) :
    IsIdempotentElem (innerInverse a * a) := by
  by_cases ha : IsVonNeumannRegularElem a
  · exact ha.isIdempotentElem_innerInverse_mul
  · rw [innerInverse_eq_zero_of_not_isVonNeumannRegularElem ha, zero_mul]; exact zero_mul (0 : M)

/-- In a `MulZeroClass`, every element $y \in M$ is an inner inverse of $0$. -/
theorem isInnerInverse_zero {M : Type*} [MulZeroClass M] (y : M) : IsInnerInverse (0 : M) y := by
  simp only [isInnerInverse_iff, zero_mul]

/-- In a `MulZeroClass`, $0$ is von Neumann regular. -/
theorem isVonNeumannRegularElem_zero {M : Type*} [MulZeroClass M] :
    IsVonNeumannRegularElem (0 : M) := (isInnerInverse_zero (0 : M)).isVonNeumannRegularElem

/-- In a semigroup with zero, $0$ is the unique semigroup inverse of $0$. -/
@[grind =] theorem isSemigroupInverse_zero_iff {M : Type*} [SemigroupWithZero M] {z : M} :
    IsSemigroupInverse (0 : M) z ↔ z = 0 := by
  simp only [isSemigroupInverse_iff, zero_mul, mul_zero, true_and, eq_comm]

/-- In a monoid $M$, $1$ is an inner inverse of $1$. -/
lemma isInnerInverse_one {M : Type*} [Monoid M] : IsInnerInverse (1 : M) 1 := by
  simp only [isInnerInverse_iff, mul_one]

/-- In a monoid $M$, $1$ is a semigroup inverse of $1$. -/
theorem isSemigroupInverse_one {M : Type*} [Monoid M] : IsSemigroupInverse (1 : M) 1 := by
  simp only [isSemigroupInverse_iff, mul_one, and_self]

/-- In a monoid $M$, $1$ is von Neumann regular. -/
theorem isVonNeumannRegularElem_one {M : Type*} [Monoid M] : IsVonNeumannRegularElem (1 : M) :=
  isInnerInverse_one.isVonNeumannRegularElem

/-- Every idempotent element $e$ of a multiplicative type $M$ is its own inner inverse. -/
theorem IsIdempotentElem.isInnerInverse_self {M : Type*} [Mul M] {e : M} (he : IsIdempotentElem e) :
    IsInnerInverse e e := by rw [isInnerInverse_iff, he.eq, he.eq]

/-- Every idempotent element $e$ of a semigroup $M$ is its own semigroup inverse. -/
theorem IsIdempotentElem.isSemigroupInverse_self {M : Type*} [Semigroup M] {e : M}
    (he : IsIdempotentElem e) : IsSemigroupInverse e e :=
  isSemigroupInverse_iff.mpr ⟨he.isInnerInverse_self.eq, he.isInnerInverse_self.eq⟩

/-- Every idempotent element $e$ of a multiplicative type $M$ is von Neumann regular. -/
theorem IsIdempotentElem.isVonNeumannRegularElem {M : Type*} [Mul M] {e : M}
    (he : IsIdempotentElem e) : IsVonNeumannRegularElem e :=
  he.isInnerInverse_self.isVonNeumannRegularElem

/-- In a monoid $M$, $1$ is an inner inverse of every idempotent element $e \in M$. -/
lemma IsIdempotentElem.isInnerInverse_one {M : Type*} [Monoid M] {e : M} (he : IsIdempotentElem e) :
    IsInnerInverse e 1 := by rw [isInnerInverse_iff, mul_one, he.eq]

/-- For every unit $u \in M^\times$, $u^{-1}$ is an inner inverse of $u$. -/
lemma Units.isInnerInverse_inv {M : Type*} [Monoid M] (u : Mˣ) :
    IsInnerInverse (u : M) (↑u⁻¹ : M) := by simp only [isInnerInverse_iff, Units.mul_inv, one_mul]

/-- Any inner inverse of a unit $u \in M^\times$ equals $u^{-1}$. -/
theorem Units.eq_inv_of_isInnerInverse {M : Type*} [Monoid M] (u : Mˣ) {y : M}
    (hy : IsInnerInverse (u : M) y) : y = (↑u⁻¹ : M) := by
  calc y = ↑u⁻¹ * ((u : M) * y * (u : M)) * ↑u⁻¹ := by
        simp only [mul_assoc, Units.mul_inv, mul_one, Units.inv_mul_cancel_left]
    _ = (↑u⁻¹ : M) := by rw [hy.eq, Units.inv_mul, one_mul]

/-- For every unit $u \in M^\times$, $u^{-1}$ is a semigroup inverse of $u$. -/
theorem Units.isSemigroupInverse_inv {M : Type*} [Monoid M] (u : Mˣ) :
    IsSemigroupInverse (u : M) (↑u⁻¹ : M) := by
  simp only [isSemigroupInverse_iff, Units.mul_inv, Units.inv_mul, one_mul, and_self]

/-- An element $z \in M$ is a semigroup inverse of $u \in M^\times$ iff $z = u^{-1}$. -/
theorem Units.isSemigroupInverse_iff_eq_inv {M : Type*} [Monoid M] (u : Mˣ) {z : M} :
    IsSemigroupInverse (u : M) z ↔ z = (↑u⁻¹ : M) :=
  ⟨fun h ↦ u.eq_inv_of_isInnerInverse h.isInnerInverse_left,
    fun h ↦ h ▸ u.isSemigroupInverse_inv⟩

/-- For a unit $a$ in a monoid $M$, any two inner inverses of $a$ are equal. -/
theorem IsInnerInverse.eq_of_isUnit {M : Type*} [Monoid M] {a y₁ y₂ : M} (ha : IsUnit a)
    (h₁ : IsInnerInverse a y₁) (h₂ : IsInnerInverse a y₂) : y₁ = y₂ := by
  rcases ha with ⟨u, rfl⟩
  exact (u.eq_inv_of_isInnerInverse h₁).trans (u.eq_inv_of_isInnerInverse h₂).symm

/-- For any unit $a$ in a monoid $M$, the inverse of `ha.unit` is an inner inverse of $a$. -/
theorem IsUnit.isInnerInverse_unit_inv {M : Type*} [Monoid M] {a : M} (ha : IsUnit a) :
    IsInnerInverse a (↑ha.unit⁻¹ : M) := by
  conv_lhs => rw [← ha.unit_spec]
  exact ha.unit.isInnerInverse_inv

/-- Every unit $a$ in a monoid $M$ is von Neumann regular. -/
theorem IsUnit.isVonNeumannRegularElem {M : Type*} [Monoid M] {a : M} (ha : IsUnit a) :
    IsVonNeumannRegularElem a := ha.isInnerInverse_unit_inv.isVonNeumannRegularElem

/-- For any unit $u \in M^\times$ in a monoid with $0$, `innerInverse u` equals $u^{-1}$. -/
theorem innerInverse_coe_unit {M : Type*} [Monoid M] [Zero M] (u : Mˣ) :
    innerInverse (u : M) = (↑u⁻¹ : M) :=
  u.eq_inv_of_isInnerInverse u.isUnit.isVonNeumannRegularElem.isInnerInverse_innerInverse

/-- For any unit $a$ in a monoid with $0$, `innerInverse a` equals `(↑ha.unit⁻¹ : M)`. -/
theorem IsUnit.innerInverse_eq {M : Type*} [Monoid M] [Zero M] {a : M} (ha : IsUnit a) :
    innerInverse a = (↑ha.unit⁻¹ : M) := by
  conv_lhs => rw [← ha.unit_spec]
  exact innerInverse_coe_unit ha.unit

/-- In any monoid equipped with $0$, `innerInverse` applied to $1$ equals $1$. -/
@[simp, grind =] theorem innerInverse_one {M : Type*} [Monoid M] [Zero M] :
    innerInverse (1 : M) = 1 := by
  simpa only [Units.val_one, inv_one] using innerInverse_coe_unit (1 : Mˣ)

/-- Any multiplicative homomorphism preserves `IsInnerInverse`. -/
lemma IsInnerInverse.map {M N F : Type*} [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N]
    (f : F) {a y : M} (h : IsInnerInverse a y) : IsInnerInverse (f a) (f y) := by
  rw [isInnerInverse_iff, ← map_mul, ← map_mul, h.eq]

/-- Any injective multiplicative homomorphism preserves and reflects `IsInnerInverse`. -/
theorem isInnerInverse_map_iff_of_injective {M N F : Type*} [Mul M] [Mul N] [FunLike F M N]
    [MulHomClass F M N] {f : F} (hf : Function.Injective f) {a y : M} :
    IsInnerInverse (f a) (f y) ↔ IsInnerInverse a y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩
  rw [isInnerInverse_iff] at h ⊢; rw [← map_mul, ← map_mul] at h; exact hf h

/-- Any multiplicative homomorphism between semigroups preserves `IsSemigroupInverse`. -/
lemma IsSemigroupInverse.map {M N F : Type*} [Semigroup M] [Semigroup N] [FunLike F M N]
    [MulHomClass F M N] (f : F) {a z : M} (h : IsSemigroupInverse a z) :
    IsSemigroupInverse (f a) (f z) :=
  isSemigroupInverse_iff.mpr ⟨(h.isInnerInverse_left.map f).eq, (h.isInnerInverse_right.map f).eq⟩

/-- Any injective multiplicative homomorphism between semigroups reflects `IsSemigroupInverse`. -/
theorem isSemigroupInverse_map_iff_of_injective {M N F : Type*} [Semigroup M] [Semigroup N]
    [FunLike F M N] [MulHomClass F M N] {f : F} (hf : Function.Injective f) {a z : M} :
    IsSemigroupInverse (f a) (f z) ↔ IsSemigroupInverse a z := by
  simp only [isSemigroupInverse_iff, ← isInnerInverse_iff, isInnerInverse_map_iff_of_injective hf]

/-- Any multiplicative homomorphism preserves `IsVonNeumannRegularElem`. -/
lemma IsVonNeumannRegularElem.map {M N F : Type*} [Mul M] [Mul N] [FunLike F M N]
    [MulHomClass F M N] (f : F) {a : M} (ha : IsVonNeumannRegularElem a) :
    IsVonNeumannRegularElem (f a) :=
  let ⟨_, hy⟩ := ha; (hy.map f).isVonNeumannRegularElem

/-- Any multiplicative equivalence preserves and reflects `IsInnerInverse`. -/
theorem MulEquiv.isInnerInverse_iff {M N : Type*} [Mul M] [Mul N] (e : M ≃* N) {a y : M} :
    IsInnerInverse (e a) (e y) ↔ IsInnerInverse a y :=
  isInnerInverse_map_iff_of_injective e.injective

/-- Any multiplicative equivalence of semigroups preserves and reflects `IsSemigroupInverse`. -/
theorem MulEquiv.isSemigroupInverse_iff {M N : Type*} [Semigroup M] [Semigroup N] (e : M ≃* N)
    {a z : M} : IsSemigroupInverse (e a) (e z) ↔ IsSemigroupInverse a z :=
  isSemigroupInverse_map_iff_of_injective e.injective

/-- Any multiplicative equivalence preserves and reflects `IsVonNeumannRegularElem`. -/
theorem MulEquiv.isVonNeumannRegularElem_iff {M N : Type*} [Mul M] [Mul N] (e : M ≃* N) {a : M} :
    IsVonNeumannRegularElem (e a) ↔ IsVonNeumannRegularElem a :=
  ⟨fun h ↦ by simpa only [MulEquiv.symm_apply_apply] using h.map e.symm, fun h ↦ h.map e⟩

/-- Any ring isomorphism preserves and reflects `IsInnerInverse`. -/
theorem RingEquiv.isInnerInverse_iff {R S : Type*} [Mul R] [Add R] [Mul S] [Add S]
    (e : R ≃+* S) {a y : R} :
    IsInnerInverse (e a) (e y) ↔ IsInnerInverse a y := e.toMulEquiv.isInnerInverse_iff

/-- Any ring isomorphism under associative multiplication preserves `IsSemigroupInverse`. -/
theorem RingEquiv.isSemigroupInverse_iff {R S : Type*} [Semigroup R] [Add R] [Semigroup S]
    [Add S] (e : R ≃+* S) {a z : R} :
    IsSemigroupInverse (e a) (e z) ↔ IsSemigroupInverse a z :=
  e.toMulEquiv.isSemigroupInverse_iff

/-- Any ring isomorphism preserves and reflects `IsVonNeumannRegularElem`. -/
theorem RingEquiv.isVonNeumannRegularElem_iff {R S : Type*} [Mul R] [Add R] [Mul S] [Add S]
    (e : R ≃+* S) {a : R} :
    IsVonNeumannRegularElem (e a) ↔ IsVonNeumannRegularElem a :=
  e.toMulEquiv.isVonNeumannRegularElem_iff

/-- In a semigroup $M$, `MulOpposite.op` preserves and reflects `IsInnerInverse`. -/
theorem isInnerInverse_op_iff {M : Type*} [Semigroup M] {a y : M} :
    IsInnerInverse (MulOpposite.op a) (MulOpposite.op y) ↔ IsInnerInverse a y := by
  rw [isInnerInverse_iff, isInnerInverse_iff, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
    ← mul_assoc, MulOpposite.op_inj]

/-- In a semigroup $M$, `MulOpposite.op` preserves and reflects `IsSemigroupInverse`. -/
theorem isSemigroupInverse_op_iff {M : Type*} [Semigroup M] {a z : M} :
    IsSemigroupInverse (MulOpposite.op a) (MulOpposite.op z) ↔ IsSemigroupInverse a z := by
  simp only [isSemigroupInverse_iff, ← isInnerInverse_iff, isInnerInverse_op_iff]

/-- In a semigroup $M$, `MulOpposite.op` preserves and reflects `IsVonNeumannRegularElem`. -/
theorem isVonNeumannRegularElem_op_iff {M : Type*} [Semigroup M] {a : M} :
    IsVonNeumannRegularElem (MulOpposite.op a) ↔ IsVonNeumannRegularElem a := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y.unop, isInnerInverse_op_iff.mp ?_⟩,
    fun ⟨y, hy⟩ ↦ ⟨MulOpposite.op y, isInnerInverse_op_iff.mpr hy⟩⟩
  simpa only [MulOpposite.op_unop] using hy

/-- Coordinatewise characterization of `IsInnerInverse` in a binary product $M \times N$. -/
theorem isInnerInverse_prod_iff {M N : Type*} [Mul M] [Mul N] {a y : M × N} :
    IsInnerInverse a y ↔ IsInnerInverse a.1 y.1 ∧ IsInnerInverse a.2 y.2 := by
  simp only [isInnerInverse_iff, Prod.fst_mul, Prod.snd_mul, Prod.ext_iff]

/-- Coordinatewise characterization of `IsSemigroupInverse` in a binary product $M \times N$. -/
theorem isSemigroupInverse_prod_iff {M N : Type*} [Semigroup M] [Semigroup N] {a z : M × N} :
    IsSemigroupInverse a z ↔ IsSemigroupInverse a.1 z.1 ∧ IsSemigroupInverse a.2 z.2 := by
  simp only [isSemigroupInverse_iff, ← isInnerInverse_iff, isInnerInverse_prod_iff,
    and_and_and_comm]

/-- Coordinatewise characterization of `IsVonNeumannRegularElem` in $M \times N$. -/
theorem isVonNeumannRegularElem_prod_iff {M N : Type*} [Mul M] [Mul N] {a : M × N} :
    IsVonNeumannRegularElem a ↔ IsVonNeumannRegularElem a.1 ∧ IsVonNeumannRegularElem a.2 := by
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y.1, (isInnerInverse_prod_iff.mp hy).1⟩,
      ⟨y.2, (isInnerInverse_prod_iff.mp hy).2⟩⟩,
    fun ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ ↦ ⟨(y₁, y₂), isInnerInverse_prod_iff.mpr ⟨hy₁, hy₂⟩⟩⟩

/-- Coordinatewise characterization of `IsInnerInverse` in an indexed product $\prod_i P_i$. -/
theorem isInnerInverse_pi_iff {ι : Type*} {P : ι → Type*} [∀ i, Mul (P i)] {a y : ∀ i, P i} :
    IsInnerInverse a y ↔ ∀ i, IsInnerInverse (a i) (y i) := by
  simp only [isInnerInverse_iff, Pi.mul_apply, funext_iff]

/-- Coordinatewise characterization of `IsSemigroupInverse` in an indexed product $\prod_i P_i$. -/
theorem isSemigroupInverse_pi_iff {ι : Type*} {P : ι → Type*} [∀ i, Semigroup (P i)]
    {a z : ∀ i, P i} : IsSemigroupInverse a z ↔ ∀ i, IsSemigroupInverse (a i) (z i) := by
  simp only [isSemigroupInverse_iff, ← isInnerInverse_iff, isInnerInverse_pi_iff, forall_and]

/-- Coordinatewise characterization of `IsVonNeumannRegularElem` in $\prod_i P_i$. -/
theorem isVonNeumannRegularElem_pi_iff {ι : Type*} {P : ι → Type*} [∀ i, Mul (P i)]
    {a : ∀ i, P i} : IsVonNeumannRegularElem a ↔ ∀ i, IsVonNeumannRegularElem (a i) := by
  refine ⟨fun ⟨y, hy⟩ i ↦ ⟨y i, (isInnerInverse_pi_iff.mp hy) i⟩, fun h ↦ ?_⟩
  choose y hy using h
  exact ⟨y, isInnerInverse_pi_iff.mpr hy⟩

end InnerInverseFoundations

namespace Ring

section SemiringAnnihilators

variable {R : Type*} [Semiring R]

/-- Left annihilator $\mathrm{lann}_R(a) = \{r \in R \mid r a = 0\}$ as a `Submodule R R`. -/
def elemLeftAnnihilator (a : R) : Submodule R R := LinearMap.ker (LinearMap.mulRight R a)

/-- Definitional unfolding of `Ring.elemLeftAnnihilator`. -/
lemma elemLeftAnnihilator_def (a : R) :
    elemLeftAnnihilator a = LinearMap.ker (LinearMap.mulRight R a) := rfl

/-- Membership characterization for `Ring.elemLeftAnnihilator`. -/
@[simp, grind =] theorem mem_leftAnnihilator_iff {a r : R} :
    r ∈ elemLeftAnnihilator a ↔ r * a = 0 := Iff.rfl

/-- Right annihilator $\mathrm{rann}_R(a) = \{r \in R \mid a r = 0\}$ as a `Submodule Rᵐᵒᵖ R`. -/
def elemRightAnnihilator (a : R) : Submodule Rᵐᵒᵖ R := LinearMap.ker (LinearMap.mulLeft Rᵐᵒᵖ a)

/-- Definitional unfolding of `Ring.elemRightAnnihilator`. -/
lemma elemRightAnnihilator_def (a : R) :
    elemRightAnnihilator a = LinearMap.ker (LinearMap.mulLeft Rᵐᵒᵖ a) := rfl

/-- Membership characterization for `Ring.elemRightAnnihilator`. -/
@[simp, grind =] theorem mem_rightAnnihilator_iff {a r : R} :
    r ∈ elemRightAnnihilator a ↔ a * r = 0 := Iff.rfl

/-- The left annihilator of $0$ in a semiring $R$ is $\top$. -/
@[simp, grind =] theorem leftAnnihilator_zero : elemLeftAnnihilator (0 : R) = ⊤ := by
  ext r; simp only [mem_leftAnnihilator_iff, mul_zero, Submodule.mem_top]

/-- The right annihilator of $0$ in a semiring $R$ is $\top$. -/
@[simp, grind =] theorem rightAnnihilator_zero : elemRightAnnihilator (0 : R) = ⊤ := by
  ext r; simp only [mem_rightAnnihilator_iff, zero_mul, Submodule.mem_top]

/-- The left annihilator of $1$ in a semiring $R$ is $\bot$. -/
@[simp, grind =] theorem leftAnnihilator_one : elemLeftAnnihilator (1 : R) = ⊥ := by
  ext r; simp only [mem_leftAnnihilator_iff, mul_one, Submodule.mem_bot]

/-- The right annihilator of $1$ in a semiring $R$ is $\bot$. -/
@[simp, grind =] theorem rightAnnihilator_one : elemRightAnnihilator (1 : R) = ⊥ := by
  ext r; simp only [mem_rightAnnihilator_iff, one_mul, Submodule.mem_bot]

/-- The left annihilator of any unit $u \in R^\times$ in a semiring $R$ is $\bot$. -/
@[simp] theorem leftAnnihilator_coe_unit (u : Rˣ) : elemLeftAnnihilator (u : R) = ⊥ := by
  ext r; simp only [mem_leftAnnihilator_iff, Units.mul_left_eq_zero, Submodule.mem_bot]

/-- The right annihilator of any unit $u \in R^\times$ in a semiring $R$ is $\bot$. -/
@[simp] theorem rightAnnihilator_coe_unit (u : Rˣ) : elemRightAnnihilator (u : R) = ⊥ := by
  ext r; simp only [mem_rightAnnihilator_iff, Units.mul_right_eq_zero, Submodule.mem_bot]

/-- If $x \in R$ is a unit in a semiring $R$, then its left annihilator is $\bot$. -/
theorem leftAnnihilator_eq_bot_of_isUnit {x : R} (hx : IsUnit x) : elemLeftAnnihilator x = ⊥ := by
  rcases hx with ⟨u, rfl⟩; exact leftAnnihilator_coe_unit u

/-- If $x \in R$ is a unit in a semiring $R$, then its right annihilator is $\bot$. -/
theorem rightAnnihilator_eq_bot_of_isUnit {x : R} (hx : IsUnit x) : elemRightAnnihilator x = ⊥ := by
  rcases hx with ⟨u, rfl⟩; exact rightAnnihilator_coe_unit u

/-- Monotonicity of `elemLeftAnnihilator`: $\mathrm{lann}_R(a) \le \mathrm{lann}_R(a b)$. -/
theorem leftAnnihilator_le_mul_right (a b : R) :
    elemLeftAnnihilator a ≤ elemLeftAnnihilator (a * b) := by
  intro r hr; rw [mem_leftAnnihilator_iff] at hr ⊢; rw [← mul_assoc, hr, zero_mul]

/-- Monotonicity of `elemRightAnnihilator`: $\mathrm{rann}_R(b) \le \mathrm{rann}_R(a b)$. -/
theorem rightAnnihilator_le_mul_left (a b : R) :
    elemRightAnnihilator b ≤ elemRightAnnihilator (a * b) := by
  intro r hr; rw [mem_rightAnnihilator_iff] at hr ⊢; rw [mul_assoc, hr, mul_zero]

/-- If $y$ is an inner inverse of $a$, then $\mathrm{lann}_R(a y) = \mathrm{lann}_R(a)$. -/
theorem leftAnnihilator_mul_of_isInnerInverse {a y : R} (h : IsInnerInverse a y) :
    elemLeftAnnihilator (a * y) = elemLeftAnnihilator a := by
  refine le_antisymm (fun r hr ↦ ?_) (leftAnnihilator_le_mul_right a y)
  rw [mem_leftAnnihilator_iff] at hr ⊢
  calc r * a = r * (a * y * a) := by rw [h.eq]
    _ = (r * (a * y)) * a := by simp only [mul_assoc]
    _ = 0 := by rw [hr, zero_mul]

/-- If $y$ is an inner inverse of $a$, then $\mathrm{rann}_R(y a) = \mathrm{rann}_R(a)$. -/
theorem rightAnnihilator_mul_of_isInnerInverse {a y : R} (h : IsInnerInverse a y) :
    elemRightAnnihilator (y * a) = elemRightAnnihilator a := by
  refine le_antisymm (fun r hr ↦ ?_) (rightAnnihilator_le_mul_left y a)
  rw [mem_rightAnnihilator_iff] at hr ⊢
  calc a * r = (a * y * a) * r := by rw [h.eq]
    _ = a * (y * a * r) := by simp only [mul_assoc]
    _ = 0 := by rw [hr, mul_zero]

end SemiringAnnihilators

section RingAnnihilators

variable {R : Type*} [Ring R]

/-- Negation preserves `Ring.elemLeftAnnihilator`. -/
@[simp, grind =] theorem leftAnnihilator_neg (x : R) :
    elemLeftAnnihilator (-x) = elemLeftAnnihilator x := by
  ext r; simp only [mem_leftAnnihilator_iff, mul_neg, neg_eq_zero]

/-- Negation preserves `Ring.elemRightAnnihilator`. -/
@[simp, grind =] theorem rightAnnihilator_neg (x : R) :
    elemRightAnnihilator (-x) = elemRightAnnihilator x := by
  ext r; simp only [mem_rightAnnihilator_iff, neg_mul, neg_eq_zero]

end RingAnnihilators

end Ring

section AnnihilatorEquivAndPrincipalIdeals

/-- Any semiring isomorphism preserves and reflects membership in `Ring.elemLeftAnnihilator`. -/
theorem RingEquiv.mem_leftAnnihilator_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S)
    {x r : R} : e r ∈ Ring.elemLeftAnnihilator (e x) ↔ r ∈ Ring.elemLeftAnnihilator x := by
  simp only [Ring.mem_leftAnnihilator_iff, ← map_mul, map_eq_zero_iff e e.injective]

/-- Any semiring isomorphism preserves and reflects membership in `Ring.elemRightAnnihilator`. -/
theorem RingEquiv.mem_rightAnnihilator_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S)
    {x r : R} : e r ∈ Ring.elemRightAnnihilator (e x) ↔ r ∈ Ring.elemRightAnnihilator x := by
  simp only [Ring.mem_rightAnnihilator_iff, ← map_mul, map_eq_zero_iff e e.injective]

/-- Any semiring isomorphism preserves and reflects equality of left annihilators. -/
theorem RingEquiv.leftAnnihilator_eq_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S)
    {x z : R} :
    Ring.elemLeftAnnihilator (e x) = Ring.elemLeftAnnihilator (e z) ↔
      Ring.elemLeftAnnihilator x = Ring.elemLeftAnnihilator z := by
  simp only [SetLike.ext_iff, e.surjective.forall, e.mem_leftAnnihilator_iff]

/-- Any semiring isomorphism preserves and reflects equality of right annihilators. -/
theorem RingEquiv.rightAnnihilator_eq_iff {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S)
    {x z : R} :
    Ring.elemRightAnnihilator (e x) = Ring.elemRightAnnihilator (e z) ↔
      Ring.elemRightAnnihilator x = Ring.elemRightAnnihilator z := by
  simp only [SetLike.ext_iff, e.surjective.forall, e.mem_rightAnnihilator_iff]

variable {R : Type*} [Semiring R]

/-- Membership in $R a$: $x \in \mathrm{span}_R \{a\} \iff \exists r \in R,\, r a = x$. -/
theorem mem_span_singleton_left_iff {a x : R} :
    x ∈ Submodule.span R ({a} : Set R) ↔ ∃ r : R, r * a = x := by
  simp only [Submodule.mem_span_singleton, smul_eq_mul]

/-- Membership in $a R$: $x \in \mathrm{span}_{R^{\mathrm{op}}} \{a\} \iff \exists r,\, a r = x$. -/
theorem mem_span_singleton_right_iff {a x : R} :
    x ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R) ↔ ∃ r : R, a * r = x := by
  rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.unop, by rwa [MulOpposite.smul_eq_mul_unop] at hr⟩,
    fun ⟨r, hr⟩ ↦ ⟨MulOpposite.op r, by
      simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using hr⟩⟩

/-- Left multiples $r a$ belong to the principal left ideal $\mathrm{span}_R \{a\}$. -/
lemma mul_left_mem_span_singleton_left (r a : R) : r * a ∈ Submodule.span R ({a} : Set R) :=
  mem_span_singleton_left_iff.mpr ⟨r, rfl⟩

/-- Right multiples $a r$ belong to $\mathrm{span}_{R^{\mathrm{op}}} \{a\}$. -/
lemma mul_right_mem_span_singleton_right (a r : R) : a * r ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R) :=
  mem_span_singleton_right_iff.mpr ⟨r, rfl⟩

/-- Principal left-ideal inclusion: $R a \le R b \iff \exists r \in R,\, a = r b$. -/
theorem span_singleton_left_le_iff {a b : R} :
    Submodule.span R ({a} : Set R) ≤ Submodule.span R ({b} : Set R) ↔ ∃ r : R, a = r * b := by
  rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_left_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩⟩

/-- Principal right-ideal inclusion: $a R \le b R \iff \exists r \in R,\, a = b r$. -/
theorem span_singleton_right_le_iff {a b : R} :
    Submodule.span Rᵐᵒᵖ ({a} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({b} : Set R) ↔
      ∃ r : R, a = b * r := by
  rw [Submodule.span_singleton_le_iff_mem, mem_span_singleton_right_iff]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩⟩

/-- For all $a, b \in R$, the principal left ideal $R (a b)$ is contained in $R b$. -/
lemma span_singleton_mul_left_le (a b : R) :
    Submodule.span R ({a * b} : Set R) ≤ Submodule.span R ({b} : Set R) :=
  span_singleton_left_le_iff.mpr ⟨a, rfl⟩

/-- For all $a, b \in R$, the principal right ideal $(a b) R$ is contained in $a R$. -/
lemma span_singleton_mul_right_le (a b : R) :
    Submodule.span Rᵐᵒᵖ ({a * b} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({a} : Set R) :=
  span_singleton_right_le_iff.mpr ⟨b, rfl⟩

/-- If $y$ is an inner inverse of $a$ in a semiring $R$, then $a R = (a y) R$. -/
theorem IsInnerInverse.span_right_eq_span_mul_right {a y : R} (h : IsInnerInverse a y) :
    Submodule.span Rᵐᵒᵖ ({a} : Set R) = Submodule.span Rᵐᵒᵖ ({a * y} : Set R) :=
  le_antisymm (span_singleton_right_le_iff.mpr ⟨a, h.eq.symm⟩)
    (span_singleton_mul_right_le a y)

/-- If $y$ is an inner inverse of $a$ in a semiring $R$, then $R a = R (y a)$. -/
theorem IsInnerInverse.span_left_eq_span_mul_left {a y : R} (h : IsInnerInverse a y) :
    Submodule.span R ({a} : Set R) = Submodule.span R ({y * a} : Set R) :=
  le_antisymm (span_singleton_left_le_iff.mpr ⟨a, h.eq.symm.trans (mul_assoc a y a)⟩)
    (span_singleton_mul_left_le y a)

/-- Principal left-ideal inclusion reverses `elemRightAnnihilator`. -/
theorem rightAnnihilator_anti_of_span_left_le {x d : R}
    (h : Submodule.span R ({x} : Set R) ≤ Submodule.span R ({d} : Set R)) :
    Ring.elemRightAnnihilator d ≤ Ring.elemRightAnnihilator x := by
  obtain ⟨s, rfl⟩ := span_singleton_left_le_iff.mp h
  exact Ring.rightAnnihilator_le_mul_left s d

/-- Equal principal left ideals have equal `elemRightAnnihilator`s. -/
theorem rightAnnihilator_eq_of_span_left_eq {x d : R}
    (h : Submodule.span R ({x} : Set R) = Submodule.span R ({d} : Set R)) :
    Ring.elemRightAnnihilator x = Ring.elemRightAnnihilator d :=
  le_antisymm (rightAnnihilator_anti_of_span_left_le h.ge)
    (rightAnnihilator_anti_of_span_left_le h.le)

/-- Principal right-ideal inclusion reverses `elemLeftAnnihilator`. -/
theorem leftAnnihilator_anti_of_span_right_le {x d : R}
    (h : Submodule.span Rᵐᵒᵖ ({x} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({d} : Set R)) :
    Ring.elemLeftAnnihilator d ≤ Ring.elemLeftAnnihilator x := by
  obtain ⟨s, rfl⟩ := span_singleton_right_le_iff.mp h
  exact Ring.leftAnnihilator_le_mul_right d s

/-- Equal principal right ideals have equal `elemLeftAnnihilator`s. -/
theorem leftAnnihilator_eq_of_span_right_eq {x d : R}
    (h : Submodule.span Rᵐᵒᵖ ({x} : Set R) = Submodule.span Rᵐᵒᵖ ({d} : Set R)) :
    Ring.elemLeftAnnihilator x = Ring.elemLeftAnnihilator d :=
  le_antisymm (leftAnnihilator_anti_of_span_right_le h.ge)
    (leftAnnihilator_anti_of_span_right_le h.le)

end AnnihilatorEquivAndPrincipalIdeals

section KolihaAndRegularDuality

variable {R : Type*} [Ring R]

/-- **Koliha's right annihilator formula**: if $a^2 = a$, then $\mathrm{rann}_R(a) = (1 - a) R$. -/
theorem IsIdempotentElem.rightAnnihilator_eq_span_one_sub {a : R} (ha : IsIdempotentElem a) :
    Ring.elemRightAnnihilator a = Submodule.span Rᵐᵒᵖ ({1 - a} : Set R) := by
  ext r; rw [Ring.mem_rightAnnihilator_iff, mem_span_singleton_right_iff]
  exact ⟨fun har ↦ ⟨r, by rw [sub_mul, one_mul, har, sub_zero]⟩,
    fun ⟨s, hs⟩ ↦ by rw [← hs, ← mul_assoc, mul_sub, mul_one, ha.eq, sub_self, zero_mul]⟩

/-- **Koliha's left annihilator formula**: if $a^2 = a$, then $\mathrm{lann}_R(a) = R (1 - a)$. -/
theorem IsIdempotentElem.leftAnnihilator_eq_span_one_sub {a : R} (ha : IsIdempotentElem a) :
    Ring.elemLeftAnnihilator a = Submodule.span R ({1 - a} : Set R) := by
  ext r; rw [Ring.mem_leftAnnihilator_iff, mem_span_singleton_left_iff]
  exact ⟨fun hra ↦ ⟨r, by rw [mul_sub, mul_one, hra, sub_zero]⟩,
    fun ⟨s, hs⟩ ↦ by rw [← hs, mul_assoc, sub_mul, one_mul, ha.eq, sub_self, mul_zero]⟩

/-- If $a \in R$ is idempotent, then $\mathrm{rann}_R(1 - a) = a R$. -/
theorem IsIdempotentElem.rightAnnihilator_one_sub_eq_span {a : R} (ha : IsIdempotentElem a) :
    Ring.elemRightAnnihilator (1 - a) = Submodule.span Rᵐᵒᵖ ({a} : Set R) := by
  simpa only [sub_sub_cancel] using ha.one_sub.rightAnnihilator_eq_span_one_sub

/-- If $a \in R$ is idempotent, then $\mathrm{lann}_R(1 - a) = R a$. -/
theorem IsIdempotentElem.leftAnnihilator_one_sub_eq_span {a : R} (ha : IsIdempotentElem a) :
    Ring.elemLeftAnnihilator (1 - a) = Submodule.span R ({a} : Set R) := by
  simpa only [sub_sub_cancel] using ha.one_sub.leftAnnihilator_eq_span_one_sub

/-- For idempotent $a \in R$, $a R$ and $\mathrm{rann}_R(a)$ satisfy `IsCompl`. -/
theorem IsIdempotentElem.isCompl_span_right_rightAnnihilator {a : R} (ha : IsIdempotentElem a) :
    IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)) (Ring.elemRightAnnihilator a) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hxa hxann ↦ ?_,
    codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := mem_span_singleton_right_iff.mp hxa
    rw [Ring.mem_rightAnnihilator_iff] at hxann
    calc   a * s = (a * a) * s := by rw [ha.eq]
      _ = a * (a * s) := mul_assoc a a s
      _ = 0 := hxann
  · have hdecomp : a * x + (1 - a) * x = x := by rw [sub_mul, one_mul, add_sub_cancel]
    exact hdecomp ▸ Submodule.add_mem_sup (mul_right_mem_span_singleton_right a x)
      (by rw [ha.rightAnnihilator_eq_span_one_sub]; exact mul_right_mem_span_singleton_right _ x)

/-- For idempotent $a \in R$, $R a$ and $\mathrm{lann}_R(a)$ satisfy `IsCompl`. -/
theorem IsIdempotentElem.isCompl_span_left_leftAnnihilator {a : R} (ha : IsIdempotentElem a) :
    IsCompl (Submodule.span R ({a} : Set R)) (Ring.elemLeftAnnihilator a) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hxa hxann ↦ ?_,
    codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := mem_span_singleton_left_iff.mp hxa
    rw [Ring.mem_leftAnnihilator_iff] at hxann
    calc   s * a = s * (a * a) := by rw [ha.eq]
      _ = (s * a) * a := (mul_assoc s a a).symm
      _ = 0 := hxann
  · have hdecomp : x * a + x * (1 - a) = x := by rw [mul_sub, mul_one, add_sub_cancel]
    exact hdecomp ▸ Submodule.add_mem_sup (mul_left_mem_span_singleton_left x a)
      (by rw [ha.leftAnnihilator_eq_span_one_sub]; exact mul_left_mem_span_singleton_left x _)

/-- For any idempotent $a \in R$, the right ideals $a R$ and $(1 - a) R$ satisfy `IsCompl`. -/
theorem IsIdempotentElem.isCompl_span_right_span_one_sub {a : R} (ha : IsIdempotentElem a) :
    IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R)) (Submodule.span Rᵐᵒᵖ ({1 - a} : Set R)) := by
  rw [← ha.rightAnnihilator_eq_span_one_sub]; exact ha.isCompl_span_right_rightAnnihilator

/-- For any idempotent $a \in R$, the left ideals $R a$ and $R (1 - a)$ satisfy `IsCompl`. -/
theorem IsIdempotentElem.isCompl_span_left_span_one_sub {a : R} (ha : IsIdempotentElem a) :
    IsCompl (Submodule.span R ({a} : Set R)) (Submodule.span R ({1 - a} : Set R)) := by
  rw [← ha.leftAnnihilator_eq_span_one_sub]; exact ha.isCompl_span_left_leftAnnihilator

/-- For regular $d \in R$, $\mathrm{rann}_R(d) \le \mathrm{rann}_R(x)$ implies $R x \le R d$. -/
theorem IsVonNeumannRegularElem.span_left_le_of_rightAnnihilator_le {x d : R}
    (hd : IsVonNeumannRegularElem d)
    (h : Ring.elemRightAnnihilator d ≤ Ring.elemRightAnnihilator x) :
    Submodule.span R ({x} : Set R) ≤ Submodule.span R ({d} : Set R) := by
  rcases hd with ⟨y, hy⟩
  have hmem : 1 - y * d ∈ Ring.elemRightAnnihilator d := by
    rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, ← mul_assoc, hy.eq, sub_self]
  have hx : x * (1 - y * d) = 0 := Ring.mem_rightAnnihilator_iff.mp (h hmem)
  rw [mul_sub, mul_one, ← mul_assoc, sub_eq_zero] at hx
  exact span_singleton_left_le_iff.mpr ⟨x * y, hx⟩

/-- For regular $d \in R$, $R x \le R d \iff \mathrm{rann}_R(d) \le \mathrm{rann}_R(x)$. -/
theorem IsVonNeumannRegularElem.span_left_le_iff_rightAnnihilator_le {x d : R}
    (hd : IsVonNeumannRegularElem d) :
    Submodule.span R ({x} : Set R) ≤ Submodule.span R ({d} : Set R) ↔
      Ring.elemRightAnnihilator d ≤ Ring.elemRightAnnihilator x :=
  ⟨rightAnnihilator_anti_of_span_left_le, hd.span_left_le_of_rightAnnihilator_le⟩

/-- For regular $x, d \in R$, $R x = R d \iff \mathrm{rann}_R(x) = \mathrm{rann}_R(d)$. -/
theorem IsVonNeumannRegularElem.span_left_eq_iff_rightAnnihilator_eq {x d : R}
    (hx : IsVonNeumannRegularElem x) (hd : IsVonNeumannRegularElem d) :
    Submodule.span R ({x} : Set R) = Submodule.span R ({d} : Set R) ↔
      Ring.elemRightAnnihilator x = Ring.elemRightAnnihilator d :=
  ⟨rightAnnihilator_eq_of_span_left_eq, fun h ↦
    le_antisymm (hd.span_left_le_of_rightAnnihilator_le h.ge)
      (hx.span_left_le_of_rightAnnihilator_le h.le)⟩

/-- For regular $d \in R$, $\mathrm{lann}_R(d) \le \mathrm{lann}_R(x)$ implies $x R \le d R$. -/
theorem IsVonNeumannRegularElem.span_right_le_of_leftAnnihilator_le {x d : R}
    (hd : IsVonNeumannRegularElem d) (h : Ring.elemLeftAnnihilator d ≤ Ring.elemLeftAnnihilator x) :
    Submodule.span Rᵐᵒᵖ ({x} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({d} : Set R) := by
  rcases hd with ⟨y, hy⟩
  have hmem : 1 - d * y ∈ Ring.elemLeftAnnihilator d := by
    rw [Ring.mem_leftAnnihilator_iff, sub_mul, one_mul, hy.eq, sub_self]
  have hx : (1 - d * y) * x = 0 := Ring.mem_leftAnnihilator_iff.mp (h hmem)
  rw [sub_mul, one_mul, mul_assoc, sub_eq_zero] at hx
  exact span_singleton_right_le_iff.mpr ⟨y * x, hx⟩

/-- For regular $d \in R$, $x R \le d R \iff \mathrm{lann}_R(d) \le \mathrm{lann}_R(x)$. -/
theorem IsVonNeumannRegularElem.span_right_le_iff_leftAnnihilator_le {x d : R}
    (hd : IsVonNeumannRegularElem d) :
    Submodule.span Rᵐᵒᵖ ({x} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({d} : Set R) ↔
      Ring.elemLeftAnnihilator d ≤ Ring.elemLeftAnnihilator x :=
  ⟨leftAnnihilator_anti_of_span_right_le, hd.span_right_le_of_leftAnnihilator_le⟩

/-- For regular $x, d \in R$, $x R = d R \iff \mathrm{lann}_R(x) = \mathrm{lann}_R(d)$. -/
theorem IsVonNeumannRegularElem.span_right_eq_iff_leftAnnihilator_eq {x d : R}
    (hx : IsVonNeumannRegularElem x) (hd : IsVonNeumannRegularElem d) :
    Submodule.span Rᵐᵒᵖ ({x} : Set R) = Submodule.span Rᵐᵒᵖ ({d} : Set R) ↔
      Ring.elemLeftAnnihilator x = Ring.elemLeftAnnihilator d :=
  ⟨leftAnnihilator_eq_of_span_right_eq, fun h ↦
    le_antisymm (hd.span_right_le_of_leftAnnihilator_le h.ge)
      (hx.span_right_le_of_leftAnnihilator_le h.le)⟩

/-- If $y$ is an inner inverse of $a$ in a ring $R$, then $\mathrm{rann}_R(a) = (1 - y a) R$. -/
theorem IsInnerInverse.rightAnnihilator_eq_span_one_sub_mul_left {a y : R}
    (h : IsInnerInverse a y) :
    Ring.elemRightAnnihilator a = Submodule.span Rᵐᵒᵖ ({1 - y * a} : Set R) := by
  rw [← Ring.rightAnnihilator_mul_of_isInnerInverse h,
    h.isIdempotentElem_mul_left.rightAnnihilator_eq_span_one_sub]

/-- If $y$ is an inner inverse of $a$ in a ring $R$, then $\mathrm{lann}_R(a) = R (1 - a y)$. -/
theorem IsInnerInverse.leftAnnihilator_eq_span_one_sub_mul_right {a y : R}
    (h : IsInnerInverse a y) :
    Ring.elemLeftAnnihilator a = Submodule.span R ({1 - a * y} : Set R) := by
  rw [← Ring.leftAnnihilator_mul_of_isInnerInverse h,
    h.isIdempotentElem_mul_right.leftAnnihilator_eq_span_one_sub]

/-- If $y$ is an inner inverse of $a$ in a ring $R$, $a R$ and $(1 - a y) R$ satisfy `IsCompl`. -/
theorem IsInnerInverse.isCompl_span_right_span_one_sub_mul_right {a y : R}
    (h : IsInnerInverse a y) :
    IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R))
      (Submodule.span Rᵐᵒᵖ ({1 - a * y} : Set R)) := by
  rw [h.span_right_eq_span_mul_right]
  exact h.isIdempotentElem_mul_right.isCompl_span_right_span_one_sub

/-- If $y$ is an inner inverse of $a$ in a ring $R$, $R a$ and $R (1 - y a)$ satisfy `IsCompl`. -/
theorem IsInnerInverse.isCompl_span_left_span_one_sub_mul_left {a y : R}
    (h : IsInnerInverse a y) :
    IsCompl (Submodule.span R ({a} : Set R)) (Submodule.span R ({1 - y * a} : Set R)) := by
  rw [h.span_left_eq_span_mul_left]
  exact h.isIdempotentElem_mul_left.isCompl_span_left_span_one_sub

/-- If $a \in R$ is von Neumann regular, then $a R$ is complemented (`IsComplemented`). -/
theorem IsVonNeumannRegularElem.isComplemented_span_right {a : R}
    (ha : IsVonNeumannRegularElem a) :
    IsComplemented (Submodule.span Rᵐᵒᵖ ({a} : Set R)) :=
  let ⟨y, hy⟩ := ha
  ⟨Submodule.span Rᵐᵒᵖ ({1 - a * y} : Set R), hy.isCompl_span_right_span_one_sub_mul_right⟩

/-- If $a \in R$ is von Neumann regular, then $R a$ is complemented (`IsComplemented`). -/
theorem IsVonNeumannRegularElem.isComplemented_span_left {a : R}
    (ha : IsVonNeumannRegularElem a) :
    IsComplemented (Submodule.span R ({a} : Set R)) :=
  let ⟨y, hy⟩ := ha
  ⟨Submodule.span R ({1 - y * a} : Set R), hy.isCompl_span_left_span_one_sub_mul_left⟩

/-- If the principal right ideal $a R$ satisfies `IsComplemented`, then $a$ is regular. -/
theorem isVonNeumannRegularElem_of_isComplemented_span_right {a : R}
    (h : IsComplemented (Submodule.span Rᵐᵒᵖ ({a} : Set R))) :
    IsVonNeumannRegularElem a := by
  rcases h with ⟨K, hK⟩
  have h1 : (1 : R) ∈ Submodule.span Rᵐᵒᵖ ({a} : Set R) ⊔ K :=
    codisjoint_iff_le_sup.mp hK.codisjoint trivial
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
  obtain ⟨y, rfl⟩ := mem_span_singleton_right_iff.mp hu
  have hva_K : v * a ∈ K := by
    simpa only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using
      K.smul_mem (MulOpposite.op a) hv
  have hva_eq : v * a = a * (1 - y * a) := by
    calc   v * a = (a * y + v) * a - a * y * a := by rw [add_mul, add_sub_cancel_left]
      _ = 1 * a - a * (y * a) := by rw [huv, mul_assoc]
      _ = a * (1 - y * a) := by rw [one_mul, mul_sub, mul_one]
  have hva0 : v * a = 0 := Submodule.disjoint_def.mp hK.disjoint (v * a)
    (hva_eq ▸ mul_right_mem_span_singleton_right a (1 - y * a)) hva_K
  refine ⟨y, ?_⟩
  calc a * y * a = a * y * a + v * a := by rw [hva0, add_zero]
    _ = (a * y + v) * a := (add_mul (a * y) v a).symm
    _ = a := by rw [huv, one_mul]

/-- If the principal left ideal $R a$ satisfies `IsComplemented`, then $a$ is regular. -/
theorem isVonNeumannRegularElem_of_isComplemented_span_left {a : R}
    (h : IsComplemented (Submodule.span R ({a} : Set R))) :
    IsVonNeumannRegularElem a := by
  rcases h with ⟨K, hK⟩
  have h1 : (1 : R) ∈ Submodule.span R ({a} : Set R) ⊔ K :=
    codisjoint_iff_le_sup.mp hK.codisjoint trivial
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1
  obtain ⟨y, rfl⟩ := mem_span_singleton_left_iff.mp hu
  have hav_K : a * v ∈ K := by simpa only [smul_eq_mul] using K.smul_mem a hv
  have hav_eq : a * v = (1 - a * y) * a := by
    calc   a * v = a * (y * a + v) - a * y * a := by rw [mul_add, mul_assoc, add_sub_cancel_left]
      _ = a * 1 - (a * y) * a := by rw [huv]
      _ = (1 - a * y) * a := by rw [mul_one, sub_mul, one_mul]
  have hav0 : a * v = 0 := Submodule.disjoint_def.mp hK.disjoint (a * v)
    (hav_eq ▸ mul_left_mem_span_singleton_left (1 - a * y) a) hav_K
  refine ⟨y, ?_⟩
  calc a * y * a = a * (y * a) + a * v := by rw [mul_assoc, hav0, add_zero]
    _ = a * (y * a + v) := (mul_add a (y * a) v).symm
    _ = a := by rw [huv, mul_one]

/-- **Five-way characterization of von Neumann regular elements**: $a$ is regular iff $a R = e R$
for an idempotent $e$, iff $a R$ satisfies `IsComplemented`, iff $R a = R f$ for an idempotent $f$,
iff $R a$ satisfies `IsComplemented`. -/
theorem isVonNeumannRegularElem_tfae (a : R) :
    [IsVonNeumannRegularElem a,
      ∃ e : R, IsIdempotentElem e ∧
        Submodule.span Rᵐᵒᵖ ({a} : Set R) = Submodule.span Rᵐᵒᵖ ({e} : Set R),
      IsComplemented (Submodule.span Rᵐᵒᵖ ({a} : Set R)),
      ∃ f : R, IsIdempotentElem f ∧
        Submodule.span R ({a} : Set R) = Submodule.span R ({f} : Set R),
      IsComplemented (Submodule.span R ({a} : Set R))].TFAE := by
  tfae_have 1 → 2 := fun ⟨y, hy⟩ ↦
    ⟨a * y, hy.isIdempotentElem_mul_right, hy.span_right_eq_span_mul_right⟩
  tfae_have 2 → 3 := by
    rintro ⟨e, he, hspan⟩
    rw [hspan]; exact ⟨Ring.elemRightAnnihilator e, he.isCompl_span_right_rightAnnihilator⟩
  tfae_have 3 → 1 := isVonNeumannRegularElem_of_isComplemented_span_right
  tfae_have 1 → 4 := fun ⟨y, hy⟩ ↦
    ⟨y * a, hy.isIdempotentElem_mul_left, hy.span_left_eq_span_mul_left⟩
  tfae_have 4 → 5 := by
    rintro ⟨f, hf, hspan⟩
    rw [hspan]; exact ⟨Ring.elemLeftAnnihilator f, hf.isCompl_span_left_leftAnnihilator⟩
  tfae_have 5 → 1 := isVonNeumannRegularElem_of_isComplemented_span_left
  tfae_finish

end KolihaAndRegularDuality

section ConcreteWitnesses

/-- In $\mathbb{Z} \times \mathbb{Z}$, $(1, 2)$ is an inner inverse of $(1, 0)$. -/
theorem isInnerInverse_prod_one_zero_one_two :
    IsInnerInverse ((1, 0) : ℤ × ℤ) (1, 2) := by
  rw [isInnerInverse_iff]; ext <;> simp

/-- In $\mathbb{Z} \times \mathbb{Z}$, $(1, 2)$ is not a semigroup inverse of $(1, 0)$. -/
theorem not_isSemigroupInverse_prod_one_zero_one_two :
    ¬ IsSemigroupInverse ((1, 0) : ℤ × ℤ) (1, 2) := by
  rw [isSemigroupInverse_prod_iff, isSemigroupInverse_zero_iff]; rintro ⟨_, h⟩; omega

/-- In $\mathbb{Z} \times \mathbb{Z}$, $(1, 0)$ is a semigroup inverse of itself. -/
theorem isSemigroupInverse_prod_one_zero_self :
    IsSemigroupInverse ((1, 0) : ℤ × ℤ) (1, 0) :=
  isSemigroupInverse_prod_iff.mpr ⟨isSemigroupInverse_one, isSemigroupInverse_zero_iff.mpr rfl⟩

/-- Non-vacuity and separation witness on a nontrivial ring: distinct non-zero non-units $a \neq y$
with `IsInnerInverse a y` and `¬ IsSemigroupInverse a y`. -/
theorem exists_nontrivial_isInnerInverse_not_isSemigroupInverse :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (a y : R),
      a ≠ 0 ∧ y ≠ 0 ∧ a ≠ y ∧ ¬ IsUnit a ∧ ¬ IsUnit y ∧
        IsInnerInverse a y ∧ ¬ IsSemigroupInverse a y := by
  refine ⟨ℤ × ℤ, inferInstance, inferInstance, (1, 0), (1, 2), by simp, by simp, ?_, ?_, ?_,
    isInnerInverse_prod_one_zero_one_two, not_isSemigroupInverse_prod_one_zero_one_two⟩
  · intro h; have hsnd := congrArg Prod.snd h; omega
  · exact fun h ↦ not_isUnit_zero (Prod.isUnit_iff.mp h).2
  · intro h; rcases Int.isUnit_iff.mp (Prod.isUnit_iff.mp h).2 with h2 | h2 <;> omega

/-- In $\mathbb{Z}$, the element $2$ is not von Neumann regular. -/
theorem Int.not_isVonNeumannRegularElem_two : ¬ IsVonNeumannRegularElem (2 : ℤ) := by
  rintro ⟨y, hy⟩; rw [isInnerInverse_iff] at hy; omega

/-- In $\mathbb{Z}$, the element $2$ admits no inner inverse. -/
theorem Int.not_isInnerInverse_two (y : ℤ) : ¬ IsInnerInverse (2 : ℤ) y :=
  fun h ↦ Int.not_isVonNeumannRegularElem_two h.isVonNeumannRegularElem

/-- In $\mathbb{Z}$, the element $2$ admits no semigroup inverse. -/
theorem Int.not_isSemigroupInverse_two (z : ℤ) : ¬ IsSemigroupInverse (2 : ℤ) z :=
  fun h ↦ Int.not_isInnerInverse_two z h.isInnerInverse_left

/-- Because $2 \in \mathbb{Z}$ is not regular, `innerInverse (2 : ℤ)` evaluates to $0$. -/
theorem Int.innerInverse_two : innerInverse (2 : ℤ) = 0 :=
  innerInverse_eq_zero_of_not_isVonNeumannRegularElem Int.not_isVonNeumannRegularElem_two

/-- Non-tautology witness for `IsInnerInverse` on a nontrivial ring ($a, y \neq 0$, $a \neq y$). -/
theorem exists_nontrivial_not_isInnerInverse_ne :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R) (a y : R),
      a ≠ 0 ∧ y ≠ 0 ∧ a ≠ y ∧ ¬ IsInnerInverse a y :=
  ⟨ℤ, inferInstance, inferInstance, 2, 1, by omega, by omega, by omega,
    Int.not_isInnerInverse_two 1⟩

end ConcreteWitnesses

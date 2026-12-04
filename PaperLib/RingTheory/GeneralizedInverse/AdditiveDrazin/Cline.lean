module

public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent
public import Mathlib.Data.Matrix.Mul

/-!
# Symmetries, Orthogonal Sums, and Cline's Formula for Drazin and Group Inverses

This module develops foundational algebraic symmetries, orthogonal additivity, and Cline's formula
for algebraic Drazin inverses, group inverses, and Drazin spectral idempotents across monoids,
unital rings, algebras, and rectangular matrices:

1. **Opposite-ring and scaling symmetries**: invariance of `IsDrazinInverseOf`,
   `IsDrazinInvertible`, `IsGroupInvertible`, `drazinInverse`, `drazinIndex`, and
   `drazinSpectralIdempotent` under `MulOpposite.op`, negation `a ↦ -a`, unit-scalar
   multiplication `c • a` over commutative semirings, and nonzero scalar multiplication over fields.
2. **Orthogonal sums**: additivity of index-$1$ Drazin inverses, group invertibility,
   `drazinInverse`, and `drazinSpectralIdempotent` for orthogonally annihilating summands
   ($a b = 0$ and $b a = 0$).
3. **Cline's formula and group-inverse refinements in monoids and rings**:
   `IsDrazinInverseOf.cline` sending an index-$k$ Drazin inverse $x$ of $a b$ to the index-$(k+1)$
   Drazin inverse $b x^2 a$ of $b a$, the swap equivalence `isDrazinInvertible_mul_comm`,
   unconditional swap formulas for `drazinInverse` and `drazinSpectralIdempotent`, and index-$1$
   group-inverse refinements under $b p_D(a b) = 0$ or $p_D(a b) a = 0$.
4. **Heterogeneous rectangular matrix Cline's formula**: extensions of Cline's formula,
   swap identities, and group-inverse refinements to products $B C \in M_m(R)$ and
   $C B \in M_n(R)$ for rectangular matrices $B \in M_{m \times n}(R)$ and
   $C \in M_{n \times m}(R)$ over an arbitrary ring $R$, together with concrete witnesses.

## Main declarations

All declarations live in `namespace PaperLib`:

* `PaperLib.isDrazinInverseOf_op_iff`, `PaperLib.isDrazinInvertible_op_iff`,
  `PaperLib.isGroupInvertible_op_iff`, `PaperLib.drazinInverse_op`, `PaperLib.drazinIndex_op`,
  `PaperLib.drazinSpectralIdempotent_op`.
* `PaperLib.isDrazinInverseOf_neg_iff`, `PaperLib.isDrazinInvertible_neg_iff`,
  `PaperLib.isGroupInvertible_neg_iff`, `PaperLib.drazinInverse_neg`,
  `PaperLib.drazinSpectralIdempotent_neg`, `PaperLib.IsDrazinInverseOf.smul_of_isUnit`,
  `PaperLib.isGroupInvertible_smul_iff_of_isUnit`, `PaperLib.drazinInverse_smul_of_isUnit`,
  `PaperLib.drazinSpectralIdempotent_smul_of_isUnit`, `PaperLib.isGroupInvertible_smul_iff`,
  `PaperLib.drazinInverse_smul`, `PaperLib.drazinSpectralIdempotent_smul`.
* `PaperLib.IsDrazinInverseOf.add_of_mul_eq_zero_of_one`,
  `PaperLib.IsGroupInvertible.add_of_mul_eq_zero`,
  `PaperLib.IsGroupInvertible.drazinInverse_add_of_mul_eq_zero`,
  `PaperLib.IsGroupInvertible.drazinSpectralIdempotent_add_of_mul_eq_zero`.
* `PaperLib.IsDrazinInverseOf.cline`, `PaperLib.isDrazinInvertible_mul_comm`,
  `PaperLib.drazinInverse_mul_swap`, `PaperLib.mul_drazinInverse_mul_swap`,
  `PaperLib.drazinInverse_mul_swap_mul`, `PaperLib.mul_drazinSpectralIdempotent_mul_swap`,
  `PaperLib.drazinSpectralIdempotent_mul_swap_mul`,
  `PaperLib.IsDrazinInvertible.isGroupInvertible_of_mul_drazinSpectralIdempotent_eq_zero`,
  `PaperLib.IsDrazinInvertible.isGroupInvertible_of_drazinSpectralIdempotent_mul_eq_zero`,
  `PaperLib.IsGroupInvertible.cline_of_mul_drazinSpectralIdempotent_eq_zero`,
  `PaperLib.IsGroupInvertible.cline_of_drazinSpectralIdempotent_mul_eq_zero`.
* `PaperLib.Matrix.IsDrazinInverseOf.cline`, `PaperLib.Matrix.isDrazinInvertible_mul_comm`,
  `PaperLib.Matrix.drazinInverse_mul_swap`, `PaperLib.Matrix.mul_drazinInverse_mul_swap`,
  `PaperLib.Matrix.drazinInverse_mul_swap_mul`,
  `PaperLib.Matrix.mul_drazinSpectralIdempotent_mul_swap`,
  `PaperLib.Matrix.drazinSpectralIdempotent_mul_swap_mul`,
  `PaperLib.Matrix.IsDrazinInvertible.isGroupInvertible_of_mul_drazinSpectralIdempotent_eq_zero`,
  `PaperLib.Matrix.IsDrazinInvertible.isGroupInvertible_of_drazinSpectralIdempotent_mul_eq_zero`,
  `PaperLib.Matrix.IsGroupInvertible.cline_of_mul_drazinSpectralIdempotent_eq_zero`,
  `PaperLib.Matrix.IsGroupInvertible.cline_of_drazinSpectralIdempotent_mul_eq_zero`.
* `PaperLib.Matrix.rectLeftWitness`, `PaperLib.Matrix.rectRightWitness`,
  `PaperLib.Matrix.rectSharpLeftWitness`, `PaperLib.Matrix.rectSharpRightWitness`.
-/

public section

namespace PaperLib

/-! ### Multiplicative-opposite symmetries -/

section MulOppositeSymmetry

section Monoid

variable {A : Type*} [Monoid A]

/-- In a monoid $A$, `MulOpposite.op` preserves and reflects `IsDrazinInverseOf`. -/
theorem isDrazinInverseOf_op_iff {a x : A} {k : ℕ} :
    IsDrazinInverseOf (MulOpposite.op a) (MulOpposite.op x) k ↔ IsDrazinInverseOf a x k := by
  simp only [isDrazinInverseOf_iff, MulOpposite.commute_op, ← MulOpposite.op_pow,
    ← MulOpposite.op_mul, MulOpposite.op_inj]
  have hcomm (hc : Commute a x) : a * (x * a ^ k) = a ^ k * x * a := by
    rw [← mul_assoc, hc.eq, mul_assoc, ← pow_succ', (hc.pow_left (k + 1)).symm.eq, pow_succ,
      mul_assoc, hc.eq, ← mul_assoc]
  refine ⟨fun ⟨hc, hxax, hpow⟩ ↦ ⟨hc, by rwa [← mul_assoc] at hxax, ?_⟩,
    fun ⟨hc, hxax, hpow⟩ ↦ ⟨hc, by rwa [← mul_assoc], ?_⟩⟩
  · rwa [← hcomm hc]
  · rwa [hcomm hc]

/-- In a monoid $A$, `MulOpposite.op a` is Drazin invertible iff $a$ is Drazin invertible. -/
theorem isDrazinInvertible_op_iff {a : A} :
    IsDrazinInvertible (MulOpposite.op a) ↔ IsDrazinInvertible a := by
  simp only [isDrazinInvertible_iff]
  exact ⟨fun ⟨y, k, hy⟩ ↦ ⟨y.unop, k, isDrazinInverseOf_op_iff.mp (by simpa using hy)⟩,
    fun ⟨x, k, hx⟩ ↦ ⟨MulOpposite.op x, k, isDrazinInverseOf_op_iff.mpr hx⟩⟩

/-- In a monoid $A$, `MulOpposite.op a` is group invertible iff $a$ is group invertible. -/
theorem isGroupInvertible_op_iff {a : A} :
    IsGroupInvertible (MulOpposite.op a) ↔ IsGroupInvertible a := by
  simp only [isGroupInvertible_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.unop, isDrazinInverseOf_op_iff.mp (by simpa using hy)⟩,
    fun ⟨x, hx⟩ ↦ ⟨MulOpposite.op x, isDrazinInverseOf_op_iff.mpr hx⟩⟩

/-- In a monoid $A$, the Drazin index satisfies `drazinIndex (MulOpposite.op a) = drazinIndex a`.
-/
@[simp, grind =] theorem drazinIndex_op (a : A) :
    drazinIndex (MulOpposite.op a) = drazinIndex a := by
  by_cases ha : IsDrazinInvertible a
  · rcases ha.exists_isDrazinInverseOf_drazinIndex with ⟨x, hx⟩
    rcases (isDrazinInvertible_op_iff.mpr ha).exists_isDrazinInverseOf_drazinIndex with ⟨y, hy⟩
    have hy' : IsDrazinInverseOf a y.unop (drazinIndex (MulOpposite.op a)) :=
      isDrazinInverseOf_op_iff.mp (by simpa using hy)
    exact le_antisymm (isDrazinInverseOf_op_iff.mpr hx).drazinIndex_le hy'.drazinIndex_le
  · rw [drazinIndex_eq_zero_of_not_isDrazinInvertible ha,
      drazinIndex_eq_zero_of_not_isDrazinInvertible (mt isDrazinInvertible_op_iff.mp ha)]

end Monoid

/-- In a monoid equipped with $0$, $(a^{\mathrm{op}})^d = (a^d)^{\mathrm{op}}$. -/
@[simp, grind =] theorem drazinInverse_op {A : Type*} [Monoid A] [Zero A] (a : A) :
    drazinInverse (MulOpposite.op a) = MulOpposite.op (drazinInverse a) := by
  by_cases ha : IsDrazinInvertible a
  · exact (isDrazinInverseOf_op_iff.mpr ha.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible ha, MulOpposite.op_zero,
      drazinInverse_eq_zero_of_not_isDrazinInvertible (mt isDrazinInvertible_op_iff.mp ha)]

/-- In a unital ring $A$, $p_D(a^{\mathrm{op}}) = p_D(a)^{\mathrm{op}}$. -/
@[simp, grind =] theorem drazinSpectralIdempotent_op {A : Type*} [Ring A] (a : A) :
    drazinSpectralIdempotent (MulOpposite.op a) = MulOpposite.op (drazinSpectralIdempotent a) := by
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, drazinInverse_op,
    ← MulOpposite.op_mul, (commute_drazinInverse a).eq, ← MulOpposite.op_one, ← MulOpposite.op_sub]

end MulOppositeSymmetry

/-! ### Negation and scalar-unit scaling symmetries -/

section NegAndUnitSmul

section Negation

variable {A : Type*} [Ring A]

/-- In a ring $A$, $-x$ is an index-$k$ Drazin inverse of $-a$ iff $x$ is an index-$k$ Drazin
inverse of $a$. -/
theorem isDrazinInverseOf_neg_iff {a x : A} {k : ℕ} :
    IsDrazinInverseOf (-a) (-x) k ↔ IsDrazinInverseOf a x k := by
  rw [isDrazinInverseOf_iff, isDrazinInverseOf_iff, Commute.neg_left_iff, Commute.neg_right_iff]
  have hunit : IsUnit ((-1 : A) ^ k) := (isUnit_one.neg).pow k
  have hmul : (-x) * (-a) * (-x) = -x ↔ x * a * x = x := by
    rw [neg_mul_neg, mul_neg, neg_inj]
  have hpow : (-a) ^ k * (-x) * (-a) = (-a) ^ k ↔ a ^ k * x * a = a ^ k := by
    rw [mul_assoc, neg_mul_neg, neg_pow, mul_assoc, mul_assoc]
    exact ⟨fun h ↦ hunit.mul_left_cancel h, fun h ↦ congrArg _ h⟩
  rw [hmul, hpow]

/-- In a ring $A$, $-a$ is Drazin invertible iff $a$ is Drazin invertible. -/
theorem isDrazinInvertible_neg_iff {a : A} : IsDrazinInvertible (-a) ↔ IsDrazinInvertible a := by
  simp only [isDrazinInvertible_iff]
  refine ⟨fun ⟨y, k, hy⟩ ↦ ⟨-y, k, isDrazinInverseOf_neg_iff.mp (by simpa using hy)⟩,
    fun ⟨x, k, hx⟩ ↦ ⟨-x, k, isDrazinInverseOf_neg_iff.mpr hx⟩⟩

/-- In a ring $A$, $-a$ is group invertible iff $a$ is group invertible. -/
theorem isGroupInvertible_neg_iff {a : A} : IsGroupInvertible (-a) ↔ IsGroupInvertible a := by
  simp only [isGroupInvertible_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨-y, isDrazinInverseOf_neg_iff.mp (by simpa using hy)⟩,
    fun ⟨x, hx⟩ ↦ ⟨-x, isDrazinInverseOf_neg_iff.mpr hx⟩⟩

/-- In a ring $A$, `drazinInverse (-a) = -drazinInverse a`. -/
@[simp, grind =] theorem drazinInverse_neg (a : A) : drazinInverse (-a) = -drazinInverse a := by
  by_cases ha : IsDrazinInvertible a
  · exact (isDrazinInverseOf_neg_iff.mpr
      ha.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible ha, neg_zero,
      drazinInverse_eq_zero_of_not_isDrazinInvertible (mt isDrazinInvertible_neg_iff.mp ha)]

/-- In a ring $A$, `drazinSpectralIdempotent (-a) = drazinSpectralIdempotent a`. -/
@[simp, grind =] theorem drazinSpectralIdempotent_neg (a : A) :
    drazinSpectralIdempotent (-a) = drazinSpectralIdempotent a := by
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, drazinInverse_neg, neg_mul_neg]

/-- In a ring $A$, `drazinIndex (-a) = drazinIndex a`. -/
@[simp, grind =] theorem drazinIndex_neg (a : A) : drazinIndex (-a) = drazinIndex a := by
  by_cases ha : IsDrazinInvertible a
  · rcases ha.exists_isDrazinInverseOf_drazinIndex with ⟨x, hx⟩
    rcases (isDrazinInvertible_neg_iff.mpr ha).exists_isDrazinInverseOf_drazinIndex with ⟨y, hy⟩
    have hy' : IsDrazinInverseOf a (-y) (drazinIndex (-a)) :=
      isDrazinInverseOf_neg_iff.mp (by simpa using hy)
    exact le_antisymm (isDrazinInverseOf_neg_iff.mpr hx).drazinIndex_le hy'.drazinIndex_le
  · rw [drazinIndex_eq_zero_of_not_isDrazinInvertible ha,
      drazinIndex_eq_zero_of_not_isDrazinInvertible (mt isDrazinInvertible_neg_iff.mp ha)]

end Negation

section CommSemiringSmul

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- If $x$ is an index-$k$ Drazin inverse of $a$ and $c \in R^\times$ is a unit, then
$c^{-1} \cdot x$ is an index-$k$ Drazin inverse of $c \cdot a$. -/
theorem IsDrazinInverseOf.smul_of_isUnit {c : R} {a x : A} {k : ℕ}
    (h : IsDrazinInverseOf a x k) (hc : IsUnit c) :
    IsDrazinInverseOf (c • a) ((↑hc.unit⁻¹ : R) • x) k := by
  have hinv_mul : (↑hc.unit⁻¹ : R) * c = 1 :=
    (congrArg ((↑hc.unit⁻¹ : R) * ·) hc.unit_spec.symm).trans (Units.inv_mul hc.unit)
  refine isDrazinInverseOf_iff.mpr ⟨(h.1.smul_left c).smul_right (↑hc.unit⁻¹ : R), ?_, ?_⟩
  · calc (↑hc.unit⁻¹ : R) • x * (c • a) * ((↑hc.unit⁻¹ : R) • x)
        = (↑hc.unit⁻¹ * c * ↑hc.unit⁻¹) • (x * a * x) := by
          simp only [smul_mul_smul_comm]
      _ = (↑hc.unit⁻¹ : R) • x := by rw [hinv_mul, one_mul, h.2.1]
  · calc (c • a) ^ k * ((↑hc.unit⁻¹ : R) • x) * (c • a)
        = (c ^ k * (↑hc.unit⁻¹ * c)) • (a ^ k * x * a) := by
          rw [smul_pow]; simp only [smul_mul_smul_comm, mul_assoc]
      _ = (c • a) ^ k := by rw [hinv_mul, mul_one, h.2.2, ← smul_pow]

/-- Scaling by a unit $c \in R^\times$ preserves and reflects Drazin invertibility. -/
theorem isDrazinInvertible_smul_iff_of_isUnit {c : R} (hc : IsUnit c) {a : A} :
    IsDrazinInvertible (c • a) ↔ IsDrazinInvertible a := by
  refine ⟨fun ⟨y, k, hy⟩ ↦ ?_,
    fun ⟨x, k, hx⟩ ↦ ⟨(↑hc.unit⁻¹ : R) • x, k, IsDrazinInverseOf.smul_of_isUnit hx hc⟩⟩
  have hinv : IsUnit (↑hc.unit⁻¹ : R) := Units.isUnit hc.unit⁻¹
  have hinv_mul : (↑hc.unit⁻¹ : R) * c = 1 :=
    (congrArg ((↑hc.unit⁻¹ : R) * ·) hc.unit_spec.symm).trans (Units.inv_mul hc.unit)
  have ha : (↑hc.unit⁻¹ : R) • (c • a) = a := by rw [smul_smul, hinv_mul, one_smul]
  exact ⟨_, k, ha ▸ IsDrazinInverseOf.smul_of_isUnit hy hinv⟩

/-- Scaling by a unit $c \in R^\times$ preserves and reflects group invertibility. -/
theorem isGroupInvertible_smul_iff_of_isUnit {c : R} (hc : IsUnit c) {a : A} :
    IsGroupInvertible (c • a) ↔ IsGroupInvertible a := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_,
    fun ⟨x, hx⟩ ↦ ⟨(↑hc.unit⁻¹ : R) • x, IsDrazinInverseOf.smul_of_isUnit hx hc⟩⟩
  have hinv : IsUnit (↑hc.unit⁻¹ : R) := Units.isUnit hc.unit⁻¹
  have hinv_mul : (↑hc.unit⁻¹ : R) * c = 1 :=
    (congrArg ((↑hc.unit⁻¹ : R) * ·) hc.unit_spec.symm).trans (Units.inv_mul hc.unit)
  have ha : (↑hc.unit⁻¹ : R) • (c • a) = a := by rw [smul_smul, hinv_mul, one_smul]
  exact ⟨_, ha ▸ IsDrazinInverseOf.smul_of_isUnit hy hinv⟩

/-- Scaling by a unit $c \in R^\times$ scales the Drazin inverse by $c^{-1}$. -/
theorem drazinInverse_smul_of_isUnit {c : R} (hc : IsUnit c) (a : A) :
    drazinInverse (c • a) = (↑hc.unit⁻¹ : R) • drazinInverse a := by
  by_cases ha : IsDrazinInvertible a
  · exact (IsDrazinInverseOf.smul_of_isUnit
      ha.isDrazinInverseOf_drazinInverse hc).eq_drazinInverse.symm
  · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible ha, smul_zero,
      drazinInverse_eq_zero_of_not_isDrazinInvertible
        (mt (isDrazinInvertible_smul_iff_of_isUnit hc).mp ha)]

/-- Scaling by a unit $c \in R^\times$ preserves `drazinIndex`. -/
theorem drazinIndex_smul_of_isUnit {c : R} (hc : IsUnit c) (a : A) :
    drazinIndex (c • a) = drazinIndex a := by
  by_cases ha : IsDrazinInvertible a
  · rcases ha.exists_isDrazinInverseOf_drazinIndex with ⟨x, hx⟩
    rcases ((isDrazinInvertible_smul_iff_of_isUnit hc).mpr
      ha).exists_isDrazinInverseOf_drazinIndex with ⟨y, hy⟩
    have hinv : IsUnit (↑hc.unit⁻¹ : R) := Units.isUnit hc.unit⁻¹
    have hinv_mul : (↑hc.unit⁻¹ : R) * c = 1 :=
      (congrArg ((↑hc.unit⁻¹ : R) * ·) hc.unit_spec.symm).trans (Units.inv_mul hc.unit)
    have haeq : (↑hc.unit⁻¹ : R) • (c • a) = a := by rw [smul_smul, hinv_mul, one_smul]
    exact le_antisymm (IsDrazinInverseOf.smul_of_isUnit hx hc).drazinIndex_le
      (haeq ▸ IsDrazinInverseOf.smul_of_isUnit hy hinv).drazinIndex_le
  · rw [drazinIndex_eq_zero_of_not_isDrazinInvertible ha,
      drazinIndex_eq_zero_of_not_isDrazinInvertible
        (mt (isDrazinInvertible_smul_iff_of_isUnit hc).mp ha)]

end CommSemiringSmul

/-- Scaling by a unit $c \in R^\times$ preserves `drazinSpectralIdempotent`. -/
theorem drazinSpectralIdempotent_smul_of_isUnit {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] {c : R} (hc : IsUnit c) (a : A) :
    drazinSpectralIdempotent (c • a) = drazinSpectralIdempotent a := by
  have hmul_inv : c * (↑hc.unit⁻¹ : R) = 1 :=
    (congrArg (· * (↑hc.unit⁻¹ : R)) hc.unit_spec.symm).trans (Units.mul_inv hc.unit)
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, drazinInverse_smul_of_isUnit hc,
    smul_mul_smul_comm, hmul_inv, one_smul]

section FieldSmul

variable {K A : Type*} [Field K] [Semiring A] [Algebra K A]

/-- Scaling by a nonzero scalar $c \in K^\times$ preserves and reflects group invertibility. -/
theorem isGroupInvertible_smul_iff {c : K} (hc : c ≠ 0) {a : A} :
    IsGroupInvertible (c • a) ↔ IsGroupInvertible a :=
  isGroupInvertible_smul_iff_of_isUnit hc.isUnit

/-- Scaling by a nonzero scalar $c \in K^\times$ scales `drazinInverse` by $c^{-1}$. -/
theorem drazinInverse_smul {c : K} (hc : c ≠ 0) (a : A) :
    drazinInverse (c • a) = c⁻¹ • drazinInverse a := by
  simpa using drazinInverse_smul_of_isUnit hc.isUnit a

/-- Scaling by a nonzero scalar $c \in K^\times$ preserves `drazinIndex`. -/
theorem drazinIndex_smul {c : K} (hc : c ≠ 0) (a : A) :
    drazinIndex (c • a) = drazinIndex a :=
  drazinIndex_smul_of_isUnit hc.isUnit a

end FieldSmul

/-- Scaling by a nonzero scalar $c \in K^\times$ preserves `drazinSpectralIdempotent`. -/
theorem drazinSpectralIdempotent_smul {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {c : K} (hc : c ≠ 0) (a : A) :
    drazinSpectralIdempotent (c • a) = drazinSpectralIdempotent a :=
  drazinSpectralIdempotent_smul_of_isUnit hc.isUnit a

end NegAndUnitSmul

/-! ### Orthogonal sums (`a * b = 0`, `b * a = 0`) -/

section OrthogonalSums

private lemma mul_eq_zero_of_isDrazinInverseOf_left {A : Type*} [Semiring A]
    {a b x : A} (ha : IsDrazinInverseOf a x 1) (hab : a * b = 0) : x * b = 0 := by
  have hx : x = x ^ 2 * a := by
    simpa only [pow_one] using eq_pow_succ_mul_pow_of_commute_of_mul_self ha.1 ha.2.1 1
  rw [hx, mul_assoc, hab, mul_zero]

private lemma mul_eq_zero_of_isDrazinInverseOf_right {A : Type*} [Semiring A]
    {a b x : A} (ha : IsDrazinInverseOf a x 1) (hba : b * a = 0) : b * x = 0 := by
  have hx : x = a * x ^ 2 := by
    simpa only [pow_one] using eq_pow_mul_pow_succ_of_commute_of_mul_self ha.1 ha.2.1 1
  rw [hx, ← mul_assoc, hba, zero_mul]

section Semiring

variable {A : Type*} [Semiring A]

/-- If $x, y$ are index-$1$ Drazin inverses of $a, b$ with $a b = 0$ and $b a = 0$, then $x + y$ is
an index-$1$ Drazin inverse of $a + b$. -/
theorem IsDrazinInverseOf.add_of_mul_eq_zero_of_one {a b x y : A}
    (ha : IsDrazinInverseOf a x 1) (hb : IsDrazinInverseOf b y 1)
    (hab : a * b = 0) (hba : b * a = 0) : IsDrazinInverseOf (a + b) (x + y) 1 := by
  have hxb : x * b = 0 := mul_eq_zero_of_isDrazinInverseOf_left ha hab
  have hbx : b * x = 0 := mul_eq_zero_of_isDrazinInverseOf_right ha hba
  have hya : y * a = 0 := mul_eq_zero_of_isDrazinInverseOf_left hb hba
  have hay : a * y = 0 := mul_eq_zero_of_isDrazinInverseOf_right hb hab
  have hax_by : (a + b) * (x + y) = a * x + b * y := by
    rw [add_mul, mul_add, mul_add, hay, hbx, add_zero, zero_add]
  have hxa_yb : (x + y) * (a + b) = x * a + y * b := by
    rw [add_mul, mul_add, mul_add, hxb, hya, add_zero, zero_add]
  refine isDrazinInverseOf_iff.mpr ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, hax_by, hxa_yb, ha.1.eq, hb.1.eq]
  · calc (x + y) * (a + b) * (x + y)
        = (x * a + y * b) * (x + y) := by rw [hxa_yb]
      _ = x * a * x + y * b * y := by
          rw [add_mul, mul_add, mul_add, mul_assoc x a y, hay, mul_zero, add_zero,
            mul_assoc y b x, hbx, mul_zero, zero_add]
      _ = x + y := by rw [ha.2.1, hb.2.1]
  · calc (a + b) ^ 1 * (x + y) * (a + b)
        = (a * x + b * y) * (a + b) := by rw [pow_one, hax_by]
      _ = a * x * a + b * y * b := by
          rw [add_mul, mul_add, mul_add, mul_assoc a x b, hxb, mul_zero, add_zero,
            mul_assoc b y a, hya, mul_zero, zero_add]
      _ = (a + b) ^ 1 := by
          rw [pow_one]
          simpa only [pow_one] using congrArg₂ (· + ·) ha.2.2 hb.2.2

/-- The sum of two group-invertible elements $a, b$ satisfying $a b = 0$ and $b a = 0$ is group
invertible. -/
theorem IsGroupInvertible.add_of_mul_eq_zero {a b : A}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hab : a * b = 0) (hba : b * a = 0) :
    IsGroupInvertible (a + b) := by
  rcases ha with ⟨x, hx⟩
  rcases hb with ⟨y, hy⟩
  exact ⟨x + y, IsDrazinInverseOf.add_of_mul_eq_zero_of_one hx hy hab hba⟩

/-- For group-invertible $a, b$ with $a b = 0$ and $b a = 0$,
`drazinInverse (a + b) = drazinInverse a + drazinInverse b`. -/
theorem IsGroupInvertible.drazinInverse_add_of_mul_eq_zero {a b : A}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hab : a * b = 0) (hba : b * a = 0) :
    drazinInverse (a + b) = drazinInverse a + drazinInverse b := by
  rcases ha with ⟨x, hx⟩
  rcases hb with ⟨y, hy⟩
  rw [← hx.eq_drazinInverse, ← hy.eq_drazinInverse]
  exact (IsDrazinInverseOf.add_of_mul_eq_zero_of_one hx hy hab hba).eq_drazinInverse.symm

end Semiring

section Ring

variable {A : Type*} [Ring A]

/-- For group-invertible $a, b$ in a unital ring $A$ with $a b = 0$ and $b a = 0$,
`drazinSpectralIdempotent (a + b) = drazinSpectralIdempotent a + drazinSpectralIdempotent b - 1`. -/
theorem IsGroupInvertible.drazinSpectralIdempotent_add_of_mul_eq_zero {a b : A}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hab : a * b = 0) (hba : b * a = 0) :
    drazinSpectralIdempotent (a + b) =
      drazinSpectralIdempotent a + drazinSpectralIdempotent b - 1 := by
  rcases ha with ⟨x, hx⟩
  rcases hb with ⟨y, hy⟩
  have hadd := IsDrazinInverseOf.add_of_mul_eq_zero_of_one hx hy hab hba
  have hay : a * y = 0 := mul_eq_zero_of_isDrazinInverseOf_right hy hab
  have hbx : b * x = 0 := mul_eq_zero_of_isDrazinInverseOf_right hx hba
  rw [hadd.drazinSpectralIdempotent_eq, hx.drazinSpectralIdempotent_eq,
    hy.drazinSpectralIdempotent_eq, add_mul, mul_add, mul_add, hay, hbx, add_zero, zero_add]
  abel

/-- Multiplicative idempotent form for orthogonal group-invertible sums: when $a b = 0$ and
$b a = 0$, `p_D(a + b) = p_D(a) * p_D(b)`. -/
theorem IsGroupInvertible.drazinSpectralIdempotent_add_eq_mul_of_mul_eq_zero {a b : A}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hab : a * b = 0) (hba : b * a = 0) :
    drazinSpectralIdempotent (a + b) = drazinSpectralIdempotent a * drazinSpectralIdempotent b := by
  rcases ha with ⟨x, hx⟩
  rcases hb with ⟨y, hy⟩
  have hadd := IsDrazinInverseOf.add_of_mul_eq_zero_of_one hx hy hab hba
  have hay : a * y = 0 := mul_eq_zero_of_isDrazinInverseOf_right hy hab
  have hbx : b * x = 0 := mul_eq_zero_of_isDrazinInverseOf_right hx hba
  have hxb : x * b = 0 := mul_eq_zero_of_isDrazinInverseOf_left hx hab
  calc drazinSpectralIdempotent (a + b)
      = 1 - (a * x + b * y) := by
        rw [hadd.drazinSpectralIdempotent_eq, add_mul, mul_add, mul_add, hay, hbx, add_zero,
          zero_add]
    _ = (1 - a * x) * (1 - b * y) := by
        rw [mul_sub, mul_one, sub_mul, one_mul, mul_assoc a x (b * y), ← mul_assoc x b y, hxb,
          zero_mul, mul_zero, sub_zero, sub_add_eq_sub_sub]
    _ = drazinSpectralIdempotent a * drazinSpectralIdempotent b := by
        rw [hx.drazinSpectralIdempotent_eq, hy.drazinSpectralIdempotent_eq]

end Ring

end OrthogonalSums

/-! ### Cline's formula and group-inverse refinements in monoids and rings -/

section RingCline

private lemma swap_pow_succ {A : Type*} [Monoid A] (a b : A) (k : ℕ) :
    (b * a) ^ (k + 1) = b * (a * b) ^ k * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (b * a) (k + 1), ih, pow_succ (a * b) k]
    simp only [mul_assoc]

section Monoid

variable {A : Type*} [Monoid A]

/-- **Cline's formula (monoid form)**: if $x$ is an index-$k$ Drazin inverse of $a b$, then
$b x^2 a$ is an index-$(k + 1)$ Drazin inverse of $b a$. -/
theorem IsDrazinInverseOf.cline {a b x : A} {k : ℕ} (h : IsDrazinInverseOf (a * b) x k) :
    IsDrazinInverseOf (b * a) (b * x ^ 2 * a) (k + 1) := by
  have habx2 : (a * b) * x ^ 2 = x := by
    rw [sq, ← mul_assoc, h.1.eq, mul_assoc, ← mul_assoc x, h.2.1]
  have hx2ab : x ^ 2 * (a * b) = x := by
    rw [sq, mul_assoc, ← h.1.eq, ← mul_assoc, h.2.1]
  have hleft : (b * a) * (b * x ^ 2 * a) = b * x * a := by
    calc (b * a) * (b * x ^ 2 * a) = b * ((a * b) * x ^ 2) * a := by simp only [mul_assoc]
      _ = b * x * a := by rw [habx2]
  have hright : (b * x ^ 2 * a) * (b * a) = b * x * a := by
    calc (b * x ^ 2 * a) * (b * a) = b * (x ^ 2 * (a * b)) * a := by simp only [mul_assoc]
      _ = b * x * a := by rw [hx2ab]
  refine isDrazinInverseOf_iff.mpr ⟨hleft.trans hright.symm, ?_, ?_⟩
  · calc (b * x ^ 2 * a) * (b * a) * (b * x ^ 2 * a)
        = (b * x * a) * (b * x ^ 2 * a) := by rw [hright]
      _ = b * (x * (a * b) * x) * x * a := by rw [sq]; simp only [mul_assoc]
      _ = b * x ^ 2 * a := by rw [h.2.1, sq]; simp only [mul_assoc]
  · calc (b * a) ^ (k + 1) * (b * x ^ 2 * a) * (b * a)
        = (b * (a * b) ^ k * a) * (b * x * a) := by
          rw [mul_assoc, hright, swap_pow_succ]
      _ = b * ((a * b) ^ k * ((a * b) * x)) * a := by simp only [mul_assoc]
      _ = b * ((a * b) ^ k * x * (a * b)) * a := by rw [h.1.eq, ← mul_assoc ((a * b) ^ k)]
      _ = (b * a) ^ (k + 1) := by rw [h.2.2, swap_pow_succ]

/-- In any monoid $A$, $a b$ is Drazin invertible if and only if $b a$ is Drazin invertible. -/
theorem isDrazinInvertible_mul_comm {a b : A} :
    IsDrazinInvertible (a * b) ↔ IsDrazinInvertible (b * a) :=
  ⟨fun ⟨x, k, h⟩ ↦ ⟨b * x ^ 2 * a, k + 1, IsDrazinInverseOf.cline h⟩,
    fun ⟨y, k, h⟩ ↦ ⟨a * y ^ 2 * b, k + 1, IsDrazinInverseOf.cline h⟩⟩

end Monoid

section MonoidWithZero

variable {A : Type*} [MonoidWithZero A]

/-- **Cline's formula for the canonical Drazin inverse**:
$(b a)^d = b ((a b)^d)^2 a$ unconditionally in any monoid with zero. -/
theorem drazinInverse_mul_swap (a b : A) :
    drazinInverse (b * a) = b * drazinInverse (a * b) ^ 2 * a := by
  by_cases hab : IsDrazinInvertible (a * b)
  · exact (IsDrazinInverseOf.cline hab.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · have hba : ¬ IsDrazinInvertible (b * a) := mt isDrazinInvertible_mul_comm.mpr hab
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hab,
      drazinInverse_eq_zero_of_not_isDrazinInvertible hba, zero_pow (by decide), mul_zero, zero_mul]

/-- Unconditional swap intertwining $a (b a)^d = (a b)^d a$ in any monoid with zero. -/
theorem mul_drazinInverse_mul_swap (a b : A) :
    a * drazinInverse (b * a) = drazinInverse (a * b) * a := by
  rw [drazinInverse_mul_swap]
  calc a * (b * drazinInverse (a * b) ^ 2 * a)
      = ((a * b) * drazinInverse (a * b)) * drazinInverse (a * b) * a := by
        rw [sq]; simp only [mul_assoc]
    _ = (drazinInverse (a * b) * (a * b) * drazinInverse (a * b)) * a := by
        rw [(commute_drazinInverse (a * b)).eq]
    _ = drazinInverse (a * b) * a := by rw [drazinInverse_mul_self]

/-- Unconditional swap intertwining $(b a)^d b = b (a b)^d$ in any monoid with zero. -/
theorem drazinInverse_mul_swap_mul (a b : A) :
    drazinInverse (b * a) * b = b * drazinInverse (a * b) := by
  rw [drazinInverse_mul_swap, sq]
  simp only [mul_assoc]
  rw [(commute_drazinInverse (a * b)).symm.eq, ← mul_assoc (drazinInverse (a * b)),
    drazinInverse_mul_self]

end MonoidWithZero

section Ring

variable {A : Type*} [Ring A]

/-- Unconditional spectral-idempotent intertwining $a p_D(b a) = p_D(a b) a$ in any ring. -/
theorem mul_drazinSpectralIdempotent_mul_swap (a b : A) :
    a * drazinSpectralIdempotent (b * a) = drazinSpectralIdempotent (a * b) * a := by
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, mul_sub, sub_mul, mul_one,
    one_mul, mul_assoc b a (drazinInverse (b * a)), mul_drazinInverse_mul_swap,
    ← mul_assoc a b (drazinInverse (a * b) * a), ← mul_assoc (a * b) (drazinInverse (a * b)) a]

/-- Unconditional spectral-idempotent intertwining $p_D(b a) b = b p_D(a b)$ in any ring. -/
theorem drazinSpectralIdempotent_mul_swap_mul (a b : A) :
    drazinSpectralIdempotent (b * a) * b = b * drazinSpectralIdempotent (a * b) := by
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, sub_mul, mul_sub, one_mul,
    mul_one, (commute_drazinInverse (b * a)).eq, mul_assoc (drazinInverse (b * a)),
    mul_assoc b a b, ← mul_assoc (drazinInverse (b * a)) b, drazinInverse_mul_swap_mul,
    mul_assoc b (drazinInverse (a * b)), (commute_drazinInverse (a * b)).symm.eq]

private lemma isDrazinInverseOf_one_of_mul_drazinSpectralIdempotent_eq_zero {a b : A}
    (hab : IsDrazinInvertible (a * b)) (hb : b * drazinSpectralIdempotent (a * b) = 0) :
    IsDrazinInverseOf (a * b) (drazinInverse (a * b)) 1 ∧
      IsDrazinInverseOf (b * a) (b * drazinInverse (a * b) ^ 2 * a) 1 := by
  have hd := hab.isDrazinInverseOf_drazinInverse
  have hcl := IsDrazinInverseOf.cline hd
  have hx2ab : drazinInverse (a * b) ^ 2 * (a * b) = drazinInverse (a * b) := by
    rw [sq, mul_assoc, hd.1.symm.eq, ← mul_assoc, hd.2.1]
  rw [drazinSpectralIdempotent_def, mul_sub, mul_one, sub_eq_zero] at hb
  have hab1 : IsDrazinInverseOf (a * b) (drazinInverse (a * b)) 1 := by
    refine isDrazinInverseOf_iff.mpr ⟨hd.1, hd.2.1, ?_⟩
    rw [pow_one, mul_assoc, hd.1.symm.eq, mul_assoc a b, ← hb]
  refine ⟨hab1, isDrazinInverseOf_iff.mpr ⟨hcl.1, hcl.2.1, ?_⟩⟩
  calc (b * a) ^ 1 * (b * drazinInverse (a * b) ^ 2 * a) * (b * a)
      = b * (a * (b * (drazinInverse (a * b) ^ 2 * (a * b)) * a)) := by
        rw [pow_one]; simp only [mul_assoc]
    _ = b * ((a * b) * drazinInverse (a * b)) * a := by
        rw [hx2ab]; simp only [mul_assoc]
    _ = (b * a) ^ 1 := by rw [← hb, pow_one]

private lemma isDrazinInverseOf_one_of_drazinSpectralIdempotent_mul_eq_zero {a b : A}
    (hab : IsDrazinInvertible (a * b)) (ha : drazinSpectralIdempotent (a * b) * a = 0) :
    IsDrazinInverseOf (a * b) (drazinInverse (a * b)) 1 ∧
      IsDrazinInverseOf (b * a) (b * drazinInverse (a * b) ^ 2 * a) 1 := by
  have hd := hab.isDrazinInverseOf_drazinInverse
  have hcl := IsDrazinInverseOf.cline hd
  have hx2ab : drazinInverse (a * b) ^ 2 * (a * b) = drazinInverse (a * b) := by
    rw [sq, mul_assoc, hd.1.symm.eq, ← mul_assoc, hd.2.1]
  rw [drazinSpectralIdempotent_def, sub_mul, one_mul, sub_eq_zero] at ha
  have hab1 : IsDrazinInverseOf (a * b) (drazinInverse (a * b)) 1 := by
    refine isDrazinInverseOf_iff.mpr ⟨hd.1, hd.2.1, ?_⟩
    rw [pow_one, ← mul_assoc ((a * b) * drazinInverse (a * b)) a b, ← ha]
  refine ⟨hab1, isDrazinInverseOf_iff.mpr ⟨hcl.1, hcl.2.1, ?_⟩⟩
  calc (b * a) ^ 1 * (b * drazinInverse (a * b) ^ 2 * a) * (b * a)
      = b * ((a * b) * (drazinInverse (a * b) ^ 2 * (a * b)) * a) := by
        rw [pow_one]; simp only [mul_assoc]
    _ = b * (((a * b) * drazinInverse (a * b)) * a) := by rw [hx2ab]
    _ = (b * a) ^ 1 := by rw [← ha, pow_one]

/-- If $a b$ is Drazin invertible and $b p_D(a b) = 0$, then both $a b$ and $b a$ are group
invertible. -/
theorem IsDrazinInvertible.isGroupInvertible_of_mul_drazinSpectralIdempotent_eq_zero {a b : A}
    (hab : IsDrazinInvertible (a * b)) (hb : b * drazinSpectralIdempotent (a * b) = 0) :
    IsGroupInvertible (a * b) ∧ IsGroupInvertible (b * a) :=
  let ⟨h1, h2⟩ := isDrazinInverseOf_one_of_mul_drazinSpectralIdempotent_eq_zero hab hb
  ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

/-- If $a b$ is Drazin invertible and $p_D(a b) a = 0$, then both $a b$ and $b a$ are group
invertible. -/
theorem IsDrazinInvertible.isGroupInvertible_of_drazinSpectralIdempotent_mul_eq_zero {a b : A}
    (hab : IsDrazinInvertible (a * b)) (ha : drazinSpectralIdempotent (a * b) * a = 0) :
    IsGroupInvertible (a * b) ∧ IsGroupInvertible (b * a) :=
  let ⟨h1, h2⟩ := isDrazinInverseOf_one_of_drazinSpectralIdempotent_mul_eq_zero hab ha
  ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

/-- Explicit index-$1$ Cline witness: if $a b$ is group invertible and $b p_D(a b) = 0$, then
$b ((a b)^d)^2 a$ is an index-$1$ Drazin inverse of $b a$. -/
theorem IsGroupInvertible.cline_of_mul_drazinSpectralIdempotent_eq_zero {a b : A}
    (hab : IsGroupInvertible (a * b)) (hb : b * drazinSpectralIdempotent (a * b) = 0) :
    IsDrazinInverseOf (b * a) (b * drazinInverse (a * b) ^ 2 * a) 1 :=
  (isDrazinInverseOf_one_of_mul_drazinSpectralIdempotent_eq_zero hab.isDrazinInvertible hb).2

/-- Explicit index-$1$ Cline witness: if $a b$ is group invertible and $p_D(a b) a = 0$, then
$b ((a b)^d)^2 a$ is an index-$1$ Drazin inverse of $b a$. -/
theorem IsGroupInvertible.cline_of_drazinSpectralIdempotent_mul_eq_zero {a b : A}
    (hab : IsGroupInvertible (a * b)) (ha : drazinSpectralIdempotent (a * b) * a = 0) :
    IsDrazinInverseOf (b * a) (b * drazinInverse (a * b) ^ 2 * a) 1 :=
  (isDrazinInverseOf_one_of_drazinSpectralIdempotent_mul_eq_zero
    hab.isDrazinInvertible ha).2

end Ring

end RingCline

/-! ### Heterogeneous rectangular matrix Cline's formula -/

namespace Matrix

section RectangularSemiring

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Semiring R]

private lemma swap_pow_succ (B : Matrix m n R) (C : Matrix n m R) (k : ℕ) :
    (C * B) ^ (k + 1) = C * (B * C) ^ k * B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (C * B) (k + 1), ih, pow_succ (B * C) k,
      Matrix.mul_assoc (C * (B * C) ^ k) B (C * B), ← Matrix.mul_assoc B C B,
      Matrix.mul_assoc C ((B * C) ^ k) ((B * C) * B),
      ← Matrix.mul_assoc ((B * C) ^ k) (B * C) B,
      ← Matrix.mul_assoc C ((B * C) ^ k * (B * C)) B]

/-- **Rectangular Cline's formula**: for $B \in M_{m \times n}(R)$ and $C \in M_{n \times m}(R)$,
if $X \in M_m(R)$ is an index-$k$ Drazin inverse of $B C$, then $C X^2 B \in M_n(R)$ is an
index-$(k + 1)$ Drazin inverse of $C B$. -/
theorem IsDrazinInverseOf.cline {B : Matrix m n R} {C : Matrix n m R} {X : Matrix m m R} {k : ℕ}
    (h : _root_.IsDrazinInverseOf (B * C) X k) :
    _root_.IsDrazinInverseOf (C * B) (C * X ^ 2 * B) (k + 1) := by
  have hBCX2 : (B * C) * X ^ 2 = X := by
    rw [sq, ← mul_assoc, h.1.eq, mul_assoc, ← mul_assoc X, h.2.1]
  have hX2BC : X ^ 2 * (B * C) = X := by
    rw [sq, mul_assoc, ← h.1.eq, ← mul_assoc, h.2.1]
  have hleft : (C * B) * (C * X ^ 2 * B) = C * X * B := by
    calc (C * B) * (C * X ^ 2 * B)
        = C * ((B * C) * (X ^ 2 * B)) := by
          rw [Matrix.mul_assoc C (X ^ 2) B, Matrix.mul_assoc C B (C * (X ^ 2 * B)),
            ← Matrix.mul_assoc B C (X ^ 2 * B)]
      _ = C * ((B * C) * X ^ 2) * B := by
          rw [← Matrix.mul_assoc (B * C) (X ^ 2) B, ← Matrix.mul_assoc C ((B * C) * X ^ 2) B]
      _ = C * X * B := by rw [hBCX2]
  have hright : (C * X ^ 2 * B) * (C * B) = C * X * B := by
    calc (C * X ^ 2 * B) * (C * B)
        = C * (X ^ 2 * (B * C)) * B := by
          rw [Matrix.mul_assoc (C * X ^ 2) B (C * B), ← Matrix.mul_assoc B C B,
            Matrix.mul_assoc C (X ^ 2) (B * C * B), ← Matrix.mul_assoc (X ^ 2) (B * C) B,
            ← Matrix.mul_assoc C (X ^ 2 * (B * C)) B]
      _ = C * X * B := by rw [hX2BC]
  refine isDrazinInverseOf_iff.mpr ⟨hleft.trans hright.symm, ?_, ?_⟩
  · calc (C * X ^ 2 * B) * (C * B) * (C * X ^ 2 * B)
        = (C * X * B) * (C * X ^ 2 * B) := by rw [hright]
      _ = (C * X) * (B * (C * (X * X * B))) := by
          rw [sq, Matrix.mul_assoc C (X * X) B, Matrix.mul_assoc (C * X) B (C * (X * X * B))]
      _ = C * (X * ((B * C) * (X * (X * B)))) := by
          rw [← Matrix.mul_assoc B C (X * X * B), Matrix.mul_assoc X X B,
            Matrix.mul_assoc C X ((B * C) * (X * (X * B)))]
      _ = C * (((X * (B * C) * X) * X) * B) := by
          rw [← Matrix.mul_assoc X (B * C) (X * (X * B)),
            ← Matrix.mul_assoc (X * (B * C)) X (X * B),
            ← Matrix.mul_assoc (X * (B * C) * X) X B]
      _ = C * X ^ 2 * B := by rw [h.2.1, sq, ← Matrix.mul_assoc C (X * X) B]
  · calc (C * B) ^ (k + 1) * (C * X ^ 2 * B) * (C * B)
        = (C * (B * C) ^ k * B) * (C * X * B) := by rw [mul_assoc, hright, swap_pow_succ]
      _ = C * ((B * C) ^ k * ((B * C) * X)) * B := by
          rw [Matrix.mul_assoc C X B, Matrix.mul_assoc (C * (B * C) ^ k) B (C * (X * B)),
            ← Matrix.mul_assoc B C (X * B), ← Matrix.mul_assoc (B * C) X B,
            Matrix.mul_assoc C ((B * C) ^ k) ((B * C * X) * B),
            ← Matrix.mul_assoc ((B * C) ^ k) (B * C * X) B,
            ← Matrix.mul_assoc C ((B * C) ^ k * (B * C * X)) B]
      _ = C * ((B * C) ^ k * X * (B * C)) * B := by rw [h.1.eq, ← mul_assoc ((B * C) ^ k)]
      _ = (C * B) ^ (k + 1) := by rw [h.2.2, swap_pow_succ]

/-- For rectangular matrices $B \in M_{m \times n}(R)$ and $C \in M_{n \times m}(R)$, $B C$ is
Drazin invertible iff $C B$ is Drazin invertible. -/
theorem isDrazinInvertible_mul_comm {B : Matrix m n R} {C : Matrix n m R} :
    IsDrazinInvertible (B * C) ↔ IsDrazinInvertible (C * B) :=
  ⟨fun ⟨X, k, h⟩ ↦ ⟨C * X ^ 2 * B, k + 1, IsDrazinInverseOf.cline h⟩,
    fun ⟨Y, k, h⟩ ↦ ⟨B * Y ^ 2 * C, k + 1, IsDrazinInverseOf.cline h⟩⟩

/-- **Rectangular Cline's formula for `drazinInverse`**:
`(C * B)^d = C * (B * C)^d ^ 2 * B`. -/
theorem drazinInverse_mul_swap (B : Matrix m n R) (C : Matrix n m R) :
    drazinInverse (C * B) = C * drazinInverse (B * C) ^ 2 * B := by
  by_cases hBC : IsDrazinInvertible (B * C)
  · exact (IsDrazinInverseOf.cline hBC.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · have hCB : ¬ IsDrazinInvertible (C * B) := mt isDrazinInvertible_mul_comm.mpr hBC
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hBC,
      drazinInverse_eq_zero_of_not_isDrazinInvertible hCB, zero_pow (by decide), Matrix.mul_zero,
      Matrix.zero_mul]

/-- Unconditional rectangular swap intertwining $B (C B)^d = (B C)^d B$. -/
theorem mul_drazinInverse_mul_swap (B : Matrix m n R) (C : Matrix n m R) :
    B * drazinInverse (C * B) = drazinInverse (B * C) * B := by
  rw [drazinInverse_mul_swap, sq,
    ← Matrix.mul_assoc B (C * (drazinInverse (B * C) * drazinInverse (B * C))) B,
    ← Matrix.mul_assoc B C (drazinInverse (B * C) * drazinInverse (B * C)),
    ← Matrix.mul_assoc (B * C) (drazinInverse (B * C)) (drazinInverse (B * C)),
    (commute_drazinInverse (B * C)).eq, drazinInverse_mul_self]

/-- Unconditional rectangular swap intertwining $(C B)^d C = C (B C)^d$. -/
theorem drazinInverse_mul_swap_mul (B : Matrix m n R) (C : Matrix n m R) :
    drazinInverse (C * B) * C = C * drazinInverse (B * C) := by
  rw [drazinInverse_mul_swap, sq,
    Matrix.mul_assoc (C * (drazinInverse (B * C) * drazinInverse (B * C))) B C,
    Matrix.mul_assoc C (drazinInverse (B * C) * drazinInverse (B * C)) (B * C),
    Matrix.mul_assoc (drazinInverse (B * C)) (drazinInverse (B * C)) (B * C),
    (commute_drazinInverse (B * C)).symm.eq,
    ← Matrix.mul_assoc (drazinInverse (B * C)) (B * C) (drazinInverse (B * C)),
    drazinInverse_mul_self]

end RectangularSemiring

section RectangularRing

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Ring R]

/-- Unconditional rectangular spectral-idempotent intertwining
$B p_D(C B) = p_D(B C) B$. -/
theorem mul_drazinSpectralIdempotent_mul_swap (B : Matrix m n R) (C : Matrix n m R) :
    B * drazinSpectralIdempotent (C * B) = drazinSpectralIdempotent (B * C) * B := by
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc C B (drazinInverse (C * B)),
    ← Matrix.mul_assoc B C (B * drazinInverse (C * B)), mul_drazinInverse_mul_swap,
    ← Matrix.mul_assoc (B * C) (drazinInverse (B * C)) B]

/-- Unconditional rectangular spectral-idempotent intertwining
$p_D(C B) C = C p_D(B C)$. -/
theorem drazinSpectralIdempotent_mul_swap_mul (B : Matrix m n R) (C : Matrix n m R) :
    drazinSpectralIdempotent (C * B) * C = C * drazinSpectralIdempotent (B * C) := by
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, (commute_drazinInverse (C * B)).eq,
    Matrix.mul_assoc (drazinInverse (C * B)) (C * B) C, Matrix.mul_assoc C B C,
    ← Matrix.mul_assoc (drazinInverse (C * B)) C (B * C), drazinInverse_mul_swap_mul,
    Matrix.mul_assoc C (drazinInverse (B * C)) (B * C), (commute_drazinInverse (B * C)).symm.eq]

private lemma rect_isDrazinInverseOf_one_of_mul_drazinSpectralIdempotent_eq_zero
    {B : Matrix m n R} {C : Matrix n m R} (hBC : _root_.IsDrazinInvertible (B * C))
    (hC : C * drazinSpectralIdempotent (B * C) = 0) :
    _root_.IsDrazinInverseOf (B * C) (drazinInverse (B * C)) 1 ∧
      _root_.IsDrazinInverseOf (C * B) (C * drazinInverse (B * C) ^ 2 * B) 1 := by
  have hd := hBC.isDrazinInverseOf_drazinInverse
  have hcl := IsDrazinInverseOf.cline hd
  have hx2BC : drazinInverse (B * C) ^ 2 * (B * C) = drazinInverse (B * C) := by
    rw [sq, mul_assoc, hd.1.symm.eq, ← mul_assoc, hd.2.1]
  rw [drazinSpectralIdempotent_def, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hC
  have hBC1 : _root_.IsDrazinInverseOf (B * C) (drazinInverse (B * C)) 1 := by
    refine isDrazinInverseOf_iff.mpr ⟨hd.1, hd.2.1, ?_⟩
    rw [pow_one, mul_assoc, hd.1.symm.eq,
      Matrix.mul_assoc B C ((B * C) * drazinInverse (B * C)), ← hC]
  refine ⟨hBC1, isDrazinInverseOf_iff.mpr ⟨hcl.1, hcl.2.1, ?_⟩⟩
  calc (C * B) ^ 1 * (C * drazinInverse (B * C) ^ 2 * B) * (C * B)
      = C * (B * (C * (drazinInverse (B * C) ^ 2 * (B * C)) * B)) := by
        rw [pow_one, Matrix.mul_assoc (C * B) (C * drazinInverse (B * C) ^ 2 * B) (C * B),
          Matrix.mul_assoc C B _,
          Matrix.mul_assoc (C * drazinInverse (B * C) ^ 2) B (C * B),
          ← Matrix.mul_assoc B C B,
          Matrix.mul_assoc C (drazinInverse (B * C) ^ 2) (B * C * B),
          ← Matrix.mul_assoc (drazinInverse (B * C) ^ 2) (B * C) B,
          ← Matrix.mul_assoc C (drazinInverse (B * C) ^ 2 * (B * C)) B]
    _ = C * ((B * C) * drazinInverse (B * C)) * B := by
        rw [hx2BC, Matrix.mul_assoc C (drazinInverse (B * C)) B,
          ← Matrix.mul_assoc B C (drazinInverse (B * C) * B),
          ← Matrix.mul_assoc (B * C) (drazinInverse (B * C)) B,
          ← Matrix.mul_assoc C ((B * C) * drazinInverse (B * C)) B]
    _ = (C * B) ^ 1 := by rw [← hC, pow_one]

private lemma rect_isDrazinInverseOf_one_of_drazinSpectralIdempotent_mul_eq_zero
    {B : Matrix m n R} {C : Matrix n m R} (hBC : _root_.IsDrazinInvertible (B * C))
    (hB : drazinSpectralIdempotent (B * C) * B = 0) :
    _root_.IsDrazinInverseOf (B * C) (drazinInverse (B * C)) 1 ∧
      _root_.IsDrazinInverseOf (C * B) (C * drazinInverse (B * C) ^ 2 * B) 1 := by
  have hd := hBC.isDrazinInverseOf_drazinInverse
  have hcl := IsDrazinInverseOf.cline hd
  have hx2BC : drazinInverse (B * C) ^ 2 * (B * C) = drazinInverse (B * C) := by
    rw [sq, mul_assoc, hd.1.symm.eq, ← mul_assoc, hd.2.1]
  rw [drazinSpectralIdempotent_def, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hB
  have hBC1 : _root_.IsDrazinInverseOf (B * C) (drazinInverse (B * C)) 1 := by
    refine isDrazinInverseOf_iff.mpr ⟨hd.1, hd.2.1, ?_⟩
    rw [pow_one, ← Matrix.mul_assoc ((B * C) * drazinInverse (B * C)) B C, ← hB]
  refine ⟨hBC1, isDrazinInverseOf_iff.mpr ⟨hcl.1, hcl.2.1, ?_⟩⟩
  calc (C * B) ^ 1 * (C * drazinInverse (B * C) ^ 2 * B) * (C * B)
      = C * (B * (C * (drazinInverse (B * C) ^ 2 * (B * C)) * B)) := by
        rw [pow_one, Matrix.mul_assoc (C * B) (C * drazinInverse (B * C) ^ 2 * B) (C * B),
          Matrix.mul_assoc C B _,
          Matrix.mul_assoc (C * drazinInverse (B * C) ^ 2) B (C * B),
          ← Matrix.mul_assoc B C B,
          Matrix.mul_assoc C (drazinInverse (B * C) ^ 2) (B * C * B),
          ← Matrix.mul_assoc (drazinInverse (B * C) ^ 2) (B * C) B,
          ← Matrix.mul_assoc C (drazinInverse (B * C) ^ 2 * (B * C)) B]
    _ = C * (((B * C) * drazinInverse (B * C)) * B) := by
        rw [hx2BC, Matrix.mul_assoc C (drazinInverse (B * C)) B,
          ← Matrix.mul_assoc B C (drazinInverse (B * C) * B),
          ← Matrix.mul_assoc (B * C) (drazinInverse (B * C)) B]
    _ = (C * B) ^ 1 := by rw [← hB, pow_one]

/-- Rectangular group-inverse refinement: if $B C$ is Drazin invertible and $C p_D(B C) = 0$,
then both $B C$ and $C B$ are group invertible. -/
theorem IsDrazinInvertible.isGroupInvertible_of_mul_drazinSpectralIdempotent_eq_zero
    {B : Matrix m n R} {C : Matrix n m R}
    (hBC : _root_.IsDrazinInvertible (B * C)) (hC : C * drazinSpectralIdempotent (B * C) = 0) :
    _root_.IsGroupInvertible (B * C) ∧ _root_.IsGroupInvertible (C * B) :=
  let ⟨h1, h2⟩ := rect_isDrazinInverseOf_one_of_mul_drazinSpectralIdempotent_eq_zero hBC hC
  ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

/-- Rectangular group-inverse refinement: if $B C$ is Drazin invertible and $p_D(B C) B = 0$,
then both $B C$ and $C B$ are group invertible. -/
theorem IsDrazinInvertible.isGroupInvertible_of_drazinSpectralIdempotent_mul_eq_zero
    {B : Matrix m n R} {C : Matrix n m R}
    (hBC : _root_.IsDrazinInvertible (B * C)) (hB : drazinSpectralIdempotent (B * C) * B = 0) :
    _root_.IsGroupInvertible (B * C) ∧ _root_.IsGroupInvertible (C * B) :=
  let ⟨h1, h2⟩ := rect_isDrazinInverseOf_one_of_drazinSpectralIdempotent_mul_eq_zero hBC hB
  ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

/-- Explicit rectangular index-$1$ Cline witness: if $B C$ is group invertible and
$C p_D(B C) = 0$, then $C ((B C)^d)^2 B$ is an index-$1$ Drazin inverse of $C B$. -/
theorem IsGroupInvertible.cline_of_mul_drazinSpectralIdempotent_eq_zero
    {B : Matrix m n R} {C : Matrix n m R}
    (hBC : _root_.IsGroupInvertible (B * C)) (hC : C * drazinSpectralIdempotent (B * C) = 0) :
    _root_.IsDrazinInverseOf (C * B) (C * drazinInverse (B * C) ^ 2 * B) 1 :=
  (rect_isDrazinInverseOf_one_of_mul_drazinSpectralIdempotent_eq_zero
    hBC.isDrazinInvertible hC).2

/-- Explicit rectangular index-$1$ Cline witness: if $B C$ is group invertible and
$p_D(B C) B = 0$, then $C ((B C)^d)^2 B$ is an index-$1$ Drazin inverse of $C B$. -/
theorem IsGroupInvertible.cline_of_drazinSpectralIdempotent_mul_eq_zero
    {B : Matrix m n R} {C : Matrix n m R}
    (hBC : _root_.IsGroupInvertible (B * C)) (hB : drazinSpectralIdempotent (B * C) * B = 0) :
    _root_.IsDrazinInverseOf (C * B) (C * drazinInverse (B * C) ^ 2 * B) 1 :=
  (rect_isDrazinInverseOf_one_of_drazinSpectralIdempotent_mul_eq_zero
    hBC.isDrazinInvertible hB).2

end RectangularRing

/-! ### Concrete rectangular matrix witnesses -/

section ConcreteWitnesses

/-- A $2 \times 3$ integer matrix $B$ witnessing `C * p_D(B * C) = 0` with `p_D(B * C) * B ≠ 0`. -/
@[expose] def rectLeftWitness : Matrix (Fin 2) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

/-- Definitional unfolding of `Matrix.rectLeftWitness`. -/
theorem rectLeftWitness_def :
    rectLeftWitness =
      Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0 := rfl

/-- Entry evaluation of `Matrix.rectLeftWitness`. -/
@[simp, grind =] theorem rectLeftWitness_apply (i : Fin 2) (j : Fin 3) :
    rectLeftWitness i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := rfl

/-- A $3 \times 2$ integer matrix $C$ pairing with `rectLeftWitness` so `B * C = diag(1, 0)` and
`C * p_D(B * C) = 0`. -/
@[expose] def rectRightWitness : Matrix (Fin 3) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `Matrix.rectRightWitness`. -/
theorem rectRightWitness_def :
    rectRightWitness = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := rfl

/-- Entry evaluation of `Matrix.rectRightWitness`. -/
@[simp, grind =] theorem rectRightWitness_apply (i : Fin 3) (j : Fin 2) :
    rectRightWitness i j = if i = 0 ∧ j = 0 then 1 else 0 := rfl

@[simp] theorem rectLeftWitness_mul_rectRightWitness :
    rectLeftWitness * rectRightWitness =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp] theorem rectRightWitness_mul_rectLeftWitness :
    rectRightWitness * rectLeftWitness =
      Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma isIdempotentElem_rectLeftWitness_mul :
    IsIdempotentElem (rectLeftWitness * rectRightWitness) := by
  rw [IsIdempotentElem, rectLeftWitness_mul_rectRightWitness]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `rectLeftWitness * rectRightWitness` is idempotent and hence group invertible. -/
theorem isGroupInvertible_rectLeftWitness_mul :
    IsGroupInvertible (rectLeftWitness * rectRightWitness) :=
  isIdempotentElem_rectLeftWitness_mul.isGroupInvertible

/-- `rectRightWitness * drazinSpectralIdempotent (rectLeftWitness * rectRightWitness) = 0`. -/
theorem rectRightWitness_mul_drazinSpectralIdempotent_eq_zero :
    rectRightWitness * drazinSpectralIdempotent (rectLeftWitness * rectRightWitness) = 0 := by
  rw [isIdempotentElem_rectLeftWitness_mul.drazinSpectralIdempotent_eq_one_sub,
    rectLeftWitness_mul_rectRightWitness]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `drazinSpectralIdempotent (rectLeftWitness * rectRightWitness) * rectLeftWitness ≠ 0`,
separating the two one-sided spectral-idempotent conditions. -/
theorem drazinSpectralIdempotent_mul_rectLeftWitness_ne_zero :
    drazinSpectralIdempotent (rectLeftWitness * rectRightWitness) * rectLeftWitness ≠ 0 := by
  intro h0
  rw [isIdempotentElem_rectLeftWitness_mul.drazinSpectralIdempotent_eq_one_sub,
    rectLeftWitness_mul_rectRightWitness] at h0
  have h11 := congrFun (congrFun h0 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h11

/-- Via `Matrix.IsGroupInvertible.cline_of_mul_drazinSpectralIdempotent_eq_zero`,
`rectRightWitness * rectLeftWitness` is group invertible. -/
theorem isGroupInvertible_rectRightWitness_mul :
    IsGroupInvertible (rectRightWitness * rectLeftWitness) :=
  ⟨_, IsGroupInvertible.cline_of_mul_drazinSpectralIdempotent_eq_zero
    isGroupInvertible_rectLeftWitness_mul rectRightWitness_mul_drazinSpectralIdempotent_eq_zero⟩

/-- A $2 \times 3$ integer matrix $B$ pairing with `rectSharpRightWitness` to witness the strict
Cline index jump `1 ↦ 2`. -/
@[expose] def rectSharpLeftWitness : Matrix (Fin 2) (Fin 3) ℤ := rectLeftWitness

/-- Definitional unfolding of `Matrix.rectSharpLeftWitness`. -/
theorem rectSharpLeftWitness_def : rectSharpLeftWitness = rectLeftWitness := rfl

/-- Entry evaluation of `Matrix.rectSharpLeftWitness`. -/
@[simp, grind =] theorem rectSharpLeftWitness_apply (i : Fin 2) (j : Fin 3) :
    rectSharpLeftWitness i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := rfl

/-- A $3 \times 2$ integer matrix $C$ such that `rectSharpLeftWitness * rectSharpRightWitness` has
Drazin index $1$ while `rectSharpRightWitness * rectSharpLeftWitness` has Drazin index $2$. -/
@[expose] def rectSharpRightWitness : Matrix (Fin 3) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0

/-- Definitional unfolding of `Matrix.rectSharpRightWitness`. -/
theorem rectSharpRightWitness_def :
    rectSharpRightWitness =
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0 := rfl

/-- Entry evaluation of `Matrix.rectSharpRightWitness`. -/
@[simp, grind =] theorem rectSharpRightWitness_apply (i : Fin 3) (j : Fin 2) :
    rectSharpRightWitness i j = if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0 := rfl

@[simp] theorem rectSharpLeftWitness_mul_rectSharpRightWitness :
    rectSharpLeftWitness * rectSharpRightWitness =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

@[simp] theorem rectSharpRightWitness_mul_rectSharpLeftWitness :
    rectSharpRightWitness * rectSharpLeftWitness =
      Matrix.of fun i j : Fin 3 ↦ if (i = 0 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then 1 else 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `rectSharpLeftWitness * rectSharpRightWitness` is idempotent (group invertible of index $1$). -/
theorem isGroupInvertible_rectSharpLeftWitness_mul :
    IsGroupInvertible (rectSharpLeftWitness * rectSharpRightWitness) := by
  refine IsIdempotentElem.isGroupInvertible ?_
  rw [IsIdempotentElem, rectSharpLeftWitness_mul_rectSharpRightWitness]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- By Cline's formula, `rectSharpRightWitness * rectSharpLeftWitness` is Drazin invertible with
index at most $2$. -/
theorem isDrazinInvertible_rectSharpRightWitness_mul :
    IsDrazinInvertible (rectSharpRightWitness * rectSharpLeftWitness) :=
  isDrazinInvertible_mul_comm.mp isGroupInvertible_rectSharpLeftWitness_mul.isDrazinInvertible

/-- `rectSharpRightWitness * rectSharpLeftWitness` is NOT group invertible, showing sharpness of the
spectral-idempotent side condition and the $1 \mapsto 2$ index jump in Cline's formula. -/
theorem not_isGroupInvertible_rectSharpRightWitness_mul :
    ¬ IsGroupInvertible (rectSharpRightWitness * rectSharpLeftWitness) := by
  intro h
  rcases (isGroupInvertible_iff_exists_sq_mul_and_mul_sq.mp h).1 with ⟨U, hU⟩
  have hsq : (rectSharpRightWitness * rectSharpLeftWitness) ^ 2 =
      Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
    rw [sq, rectSharpRightWitness_mul_rectSharpLeftWitness]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have h21 := congrFun (congrFun hU 2) 1
  rw [hsq, rectSharpRightWitness_mul_rectSharpLeftWitness] at h21
  simp [Matrix.mul_apply] at h21

/-- Exact Drazin index $2$ for `rectSharpRightWitness * rectSharpLeftWitness`. -/
theorem drazinIndex_rectSharpRightWitness_mul :
    drazinIndex (rectSharpRightWitness * rectSharpLeftWitness) = 2 := by
  rcases isGroupInvertible_rectSharpLeftWitness_mul with ⟨X, hX⟩
  refine le_antisymm (IsDrazinInverseOf.cline hX).drazinIndex_le ?_
  by_contra! hlt
  exact not_isGroupInvertible_rectSharpRightWitness_mul
    ⟨drazinInverse (rectSharpRightWitness * rectSharpLeftWitness),
      isDrazinInvertible_rectSharpRightWitness_mul.isDrazinInverseOf_drazinInverse.mono
        (Nat.lt_succ_iff.mp hlt)⟩

end ConcreteWitnesses

end Matrix

end PaperLib

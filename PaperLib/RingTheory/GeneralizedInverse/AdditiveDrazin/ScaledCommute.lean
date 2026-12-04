module

public import PaperLib.RingTheory.GeneralizedInverse.AdditiveDrazin.Cline

import Mathlib.Data.Matrix.Basic

/-!
# Scaled Commutativity, Peirce Splitting, and Additive Group-Inverse Formulas

This module develops scaled commutativity (`a * b = c • (b * a)` with unit `c`), Peirce corner
splittings along commuting idempotents, additive and subtractive group-inverse criteria and
formulas under scaled commutativity, commuting linear-combination formulas, field specializations,
and concrete `Matrix (Fin 2) (Fin 2) ℂ` witnesses.

## Main declarations

All declarations live in `namespace PaperLib`:

* `PaperLib.IsDrazinInverseOf.mul_eq_inv_smul_of_smul_comm`,
  `PaperLib.IsDrazinInvertible.mul_drazinInverse_eq_inv_smul_of_smul_comm`,
  `PaperLib.mul_drazinInverse_eq_inv_smul_of_smul_comm`,
  `PaperLib.commute_mul_drazinInverse_of_smul_comm`,
  `PaperLib.mul_drazinInverse_left_eq_smul_of_smul_comm`,
  `PaperLib.mul_drazinInverse_commute_of_smul_comm`,
  `PaperLib.drazinInverse_mul_drazinInverse_eq_smul_of_smul_comm`,
  `PaperLib.commute_drazinSpectralIdempotent_of_smul_comm`,
  `PaperLib.drazinSpectralIdempotent_commute_of_smul_comm`,
  `PaperLib.drazinSpectralIdempotent_commute_drazinInverse_of_smul_comm`,
  `PaperLib.drazinSpectralIdempotent_commute_drazinSpectralIdempotent_of_smul_comm`,
  `PaperLib.drazinInverse_commute_drazinSpectralIdempotent_of_smul_comm`: scaled commutativity
  laws for Drazin inverses and spectral idempotents.
* `PaperLib.IsGroupInvertible.mul_idempotent_of_commute`,
  `PaperLib.IsGroupInvertible.drazinInverse_mul_idempotent_of_commute`,
  `PaperLib.isGroupInvertible_iff_peirce_mul`, `PaperLib.drazinInverse_eq_peirce_add`,
  `PaperLib.drazinSpectralIdempotent_mul_drazinSpectralIdempotent_of_smul_comm`,
  `PaperLib.IsGroupInvertible.drazinSpectralIdempotent_mul_of_smul_comm`,
  `PaperLib.IsGroupInvertible.drazinInverse_drazinSpectralIdempotent_mul_of_smul_comm`: Peirce
  splitting of group invertibility and `drazinInverse` along a commuting idempotent.
* `PaperLib.isGroupInvertible_add_tfae_of_smul_comm`,
  `PaperLib.drazinInverse_add_eq_spectral_add_mul_one_add`,
  `PaperLib.drazinInverse_add_eq_of_smul_comm`,
  `PaperLib.isGroupInvertible_sub_tfae_of_smul_comm`,
  `PaperLib.isGroupInvertible_sub_iff_of_smul_comm`,
  `PaperLib.drazinInverse_sub_eq_spectral_add_mul_one_sub`,
  `PaperLib.drazinInverse_sub_eq_of_smul_comm`,
  `PaperLib.isGroupInvertible_add_iff_one_add_mul_of_commute`,
  `PaperLib.drazinInverse_add_eq_of_commute`,
  `PaperLib.isGroupInvertible_smul_add_smul_iff_of_commute`,
  `PaperLib.drazinInverse_smul_add_smul_of_commute`, and field `*_of_ne_zero` specializations:
  additive, subtractive, and commuting linear-combination theorems for group inverses.
* `PaperLib.Matrix.scaledCommLeftWitness`, `PaperLib.Matrix.scaledCommRightWitness`,
  `PaperLib.Matrix.isGroupInvertible_scaledCommWitness_add`,
  `PaperLib.Matrix.drazinInverse_scaledCommWitness_add`,
  `PaperLib.Matrix.scaledCommSharpRightWitness`,
  `PaperLib.Matrix.not_isGroupInvertible_scaledCommWitness_add_sharp`,
  `PaperLib.Matrix.peirceWitnessIdem`, `PaperLib.Matrix.peirceWitnessElem`,
  `PaperLib.Matrix.isGroupInvertible_peirceWitnessElem`,
  `PaperLib.Matrix.drazinInverse_peirceWitnessElem`: concrete `Matrix (Fin 2) (Fin 2) ℂ`
  witnesses.
-/

public section

namespace PaperLib

/-! ### Private unit and group-inverse helpers -/

section PrivateHelpers

private lemma inv_unit_mul_self {R : Type*} [Monoid R] {c : R} (hc : IsUnit c) :
    (↑hc.unit⁻¹ : R) * c = 1 :=
  (congrArg ((↑hc.unit⁻¹ : R) * ·) hc.unit_spec.symm).trans (Units.inv_mul hc.unit)

private lemma mul_inv_unit_self {R : Type*} [Monoid R] {c : R} (hc : IsUnit c) :
    c * (↑hc.unit⁻¹ : R) = 1 :=
  (congrArg (· * (↑hc.unit⁻¹ : R)) hc.unit_spec.symm).trans (Units.mul_inv hc.unit)

private lemma smul_comm_symm {R A : Type*} [Monoid R] [Mul A] [MulAction R A]
    {a b : A} {c : R} (hc : IsUnit c) (hcomm : a * b = c • (b * a)) :
    b * a = (↑hc.unit⁻¹ : R) • (a * b) := by
  rw [hcomm, smul_smul, inv_unit_mul_self hc, one_smul]

private lemma coe_inv_unit_isUnit_inv {R : Type*} [Monoid R] {c : R} (hc : IsUnit c) :
    (↑(Units.isUnit hc.unit⁻¹).unit⁻¹ : R) = c := by
  have h1 : (↑(Units.isUnit hc.unit⁻¹).unit⁻¹ : R) * (↑hc.unit⁻¹ : R) = 1 :=
    inv_unit_mul_self (Units.isUnit hc.unit⁻¹)
  calc (↑(Units.isUnit hc.unit⁻¹).unit⁻¹ : R)
      = (↑(Units.isUnit hc.unit⁻¹).unit⁻¹ : R) * ((↑hc.unit⁻¹ : R) * c) := by
        rw [inv_unit_mul_self hc, mul_one]
    _ = ((↑(Units.isUnit hc.unit⁻¹).unit⁻¹ : R) * (↑hc.unit⁻¹ : R)) * c := by rw [← mul_assoc]
    _ = c := by rw [h1, one_mul]

private lemma mul_pow_eq_smul_pow_mul_of_smul_comm {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {a b : A} {c : R} (hcomm : a * b = c • (b * a)) (n : ℕ) :
    a * b ^ n = c ^ n • (b ^ n * a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc a * b ^ (n + 1) = (a * b ^ n) * b := by rw [pow_succ, ← mul_assoc]
      _ = (c ^ n • (b ^ n * a)) * b := by rw [ih]
      _ = c ^ n • (b ^ n * (a * b)) := by rw [smul_mul_assoc, mul_assoc]
      _ = c ^ n • (b ^ n * (c • (b * a))) := by rw [hcomm]
      _ = c ^ (n + 1) • (b ^ (n + 1) * a) := by
          rw [mul_smul_comm, smul_smul, ← pow_succ, ← mul_assoc, ← pow_succ]

private lemma pow_mul_eq_inv_smul_pow_of_smul_comm {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {a b : A} {c : R} (hc : IsUnit c) (hcomm : a * b = c • (b * a)) (n : ℕ) :
    b ^ n * a = (↑hc.unit⁻¹ : R) ^ n • (a * b ^ n) := by
  rw [mul_pow_eq_smul_pow_mul_of_smul_comm hcomm n, smul_smul, ← mul_pow,
    inv_unit_mul_self hc, one_pow, one_smul]

end PrivateHelpers

/-! ### Group-inverse spectral-annihilation helpers -/

section GroupInverseHelpers

variable {A : Type*}

/-- For a group-invertible element $a$ in a unital ring $A$, $a p_D(a) = 0$. -/
theorem IsGroupInvertible.mul_drazinSpectralIdempotent_eq_zero [Ring A] {a : A}
    (ha : IsGroupInvertible a) : a * drazinSpectralIdempotent a = 0 := by
  rw [drazinSpectralIdempotent_def, mul_sub, mul_one, (commute_drazinInverse a).eq,
    ← mul_assoc, ha.isInnerInverse_drazinInverse.eq, sub_self]

/-- For a group-invertible element $a$ in a unital ring $A$, $p_D(a) a = 0$. -/
theorem IsGroupInvertible.drazinSpectralIdempotent_mul_eq_zero [Ring A] {a : A}
    (ha : IsGroupInvertible a) : drazinSpectralIdempotent a * a = 0 := by
  rw [← (commute_drazinSpectralIdempotent a).eq,
    IsGroupInvertible.mul_drazinSpectralIdempotent_eq_zero ha]

/-- For a group-invertible element $a$ in a monoid with zero, $(a a^d) a = a$. -/
theorem IsGroupInvertible.mul_drazinInverse_mul_eq [MonoidWithZero A] {a : A}
    (ha : IsGroupInvertible a) : a * drazinInverse a * a = a :=
  ha.isInnerInverse_drazinInverse.eq

/-- For a group-invertible element $a$ in a monoid with zero, $a (a a^d) = a$. -/
theorem IsGroupInvertible.mul_mul_drazinInverse_eq [MonoidWithZero A] {a : A}
    (ha : IsGroupInvertible a) : a * (a * drazinInverse a) = a := by
  rw [(commute_drazinInverse a).eq, ← mul_assoc, IsGroupInvertible.mul_drazinInverse_mul_eq ha]

end GroupInverseHelpers

/-! ### Scaled commutativity (`a * b = c • (b * a)`) -/

section ScaledCommutativity

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- If $y$ is an index-$k$ Drazin inverse of $b$, $c \in R^\times$, and $a b = c \cdot b a$, then
$a y = c^{-1} \cdot y a$. -/
theorem IsDrazinInverseOf.mul_eq_inv_smul_of_smul_comm {a b y : A} {c : R} {k : ℕ}
    (hy : IsDrazinInverseOf b y k) (hc : IsUnit c) (hcomm : a * b = c • (b * a)) :
    a * y = (↑hc.unit⁻¹ : R) • (y * a) := by
  have hbk_right : b ^ (2 * k + 1) * y ^ (k + 1) = b ^ k := by
    calc b ^ (2 * k + 1) * y ^ (k + 1)
        = b ^ k * (b ^ (k + 1) * y ^ (k + 1)) := by
          rw [two_mul, add_assoc, pow_add, mul_assoc]
      _ = b ^ (k + 1) * y := by
          rw [pow_mul_pow_eq_mul_of_commute_of_mul_self hy.1 hy.2.1 (Nat.succ_pos k),
            ← mul_assoc, ← pow_succ]
      _ = b ^ k := hy.pow_succ_mul_eq_pow le_rfl
  have hbk_left : y ^ (k + 1) * b ^ (2 * k + 1) = b ^ k := by
    rw [two_mul, add_assoc, pow_add b, ← mul_assoc,
      ← eq_pow_succ_mul_pow_of_commute_of_mul_self hy.1 hy.2.1 k, hy.mul_pow_succ_eq_pow le_rfl]
  let c' : R := ↑hc.unit⁻¹
  have hexp1 : c ^ k * c' ^ (2 * k + 1) = c' ^ (k + 1) := by
    rw [two_mul, add_assoc, pow_add, ← mul_assoc, ← mul_pow, mul_inv_unit_self hc, one_pow,
      one_mul]
  have hexp2 : c' ^ (k + 1) * c ^ k = c' := by
    rw [pow_succ', mul_assoc, ← mul_pow, inv_unit_mul_self hc, one_pow, mul_one]
  calc a * y = a * (b ^ k * y ^ (k + 1)) := by
        rw [← eq_pow_mul_pow_succ_of_commute_of_mul_self hy.1 hy.2.1 k]
    _ = (a * b ^ k) * y ^ (k + 1) := by rw [← mul_assoc]
    _ = c ^ k • ((b ^ k * a) * y ^ (k + 1)) := by
        rw [mul_pow_eq_smul_pow_mul_of_smul_comm hcomm k, smul_mul_assoc]
    _ = c ^ k • ((y ^ (k + 1) * b ^ (2 * k + 1)) * a * y ^ (k + 1)) := by rw [hbk_left]
    _ = c ^ k • (y ^ (k + 1) * (b ^ (2 * k + 1) * a) * y ^ (k + 1)) := by simp only [mul_assoc]
    _ = c ^ k • (y ^ (k + 1) * (c' ^ (2 * k + 1) • (a * b ^ (2 * k + 1))) * y ^ (k + 1)) := by
        rw [pow_mul_eq_inv_smul_pow_of_smul_comm hc hcomm (2 * k + 1)]
    _ = (c ^ k * c' ^ (2 * k + 1)) •
          (y ^ (k + 1) * a * (b ^ (2 * k + 1) * y ^ (k + 1))) := by
        simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    _ = c' ^ (k + 1) • (y ^ (k + 1) * a * b ^ k) := by rw [hbk_right, hexp1]
    _ = c' ^ (k + 1) • (y ^ (k + 1) * (c ^ k • (b ^ k * a))) := by
        rw [mul_assoc (y ^ (k + 1)) a (b ^ k), mul_pow_eq_smul_pow_mul_of_smul_comm hcomm k]
    _ = c' • (y * a) := by
        rw [mul_smul_comm, smul_smul, hexp2, ← mul_assoc,
          ← eq_pow_succ_mul_pow_of_commute_of_mul_self hy.1 hy.2.1 k]

/-- If $b$ is Drazin invertible, $c \in R^\times$, and $a b = c \cdot b a$, then
$a b^d = c^{-1} \cdot b^d a$. -/
theorem IsDrazinInvertible.mul_drazinInverse_eq_inv_smul_of_smul_comm {a b : A} {c : R}
    (hb : IsDrazinInvertible b) (hc : IsUnit c) (hcomm : a * b = c • (b * a)) :
    a * drazinInverse b = (↑hc.unit⁻¹ : R) • (drazinInverse b * a) :=
  IsDrazinInverseOf.mul_eq_inv_smul_of_smul_comm hb.isDrazinInverseOf_drazinInverse hc hcomm

/-- If $b$ is group invertible, $c \in R^\times$, and $a b = c \cdot b a$, then
$a b^d = c^{-1} \cdot b^d a$. -/
theorem mul_drazinInverse_eq_inv_smul_of_smul_comm {a b : A} {c : R}
    (hb : IsGroupInvertible b) (hc : IsUnit c) (hcomm : a * b = c • (b * a)) :
    a * drazinInverse b = (↑hc.unit⁻¹ : R) • (drazinInverse b * a) :=
  IsDrazinInvertible.mul_drazinInverse_eq_inv_smul_of_smul_comm hb.isDrazinInvertible hc hcomm

/-- If $b$ is Drazin invertible, $c \in R^\times$, and $a b = c \cdot b a$, then $a$ commutes with
$b b^d$. -/
theorem IsDrazinInvertible.commute_mul_drazinInverse_of_smul_comm {a b : A} {c : R}
    (hb : IsDrazinInvertible b) (hc : IsUnit c) (hcomm : a * b = c • (b * a)) :
    Commute a (b * drazinInverse b) := by
  rw [Commute, SemiconjBy]
  calc a * (b * drazinInverse b) = (a * b) * drazinInverse b := (mul_assoc _ _ _).symm
    _ = c • (b * (a * drazinInverse b)) := by rw [hcomm, smul_mul_assoc, mul_assoc]
    _ = (c * ↑hc.unit⁻¹) • (b * drazinInverse b * a) := by
        rw [IsDrazinInvertible.mul_drazinInverse_eq_inv_smul_of_smul_comm hb hc hcomm,
          mul_smul_comm, smul_smul, mul_assoc]
    _ = b * drazinInverse b * a := by rw [mul_inv_unit_self hc, one_smul]

/-- If $b$ is group invertible, $c \in R^\times$, and $a b = c \cdot b a$, then $a$ commutes with
$b b^d$. -/
theorem commute_mul_drazinInverse_of_smul_comm {a b : A} {c : R}
    (hb : IsGroupInvertible b) (hc : IsUnit c) (hcomm : a * b = c • (b * a)) :
    Commute a (b * drazinInverse b) :=
  IsDrazinInvertible.commute_mul_drazinInverse_of_smul_comm hb.isDrazinInvertible hc hcomm

/-- Dual scaled commutativity: if $a$ is group invertible, $c \in R^\times$, and
$a b = c \cdot b a$, then $b a^d = c \cdot a^d b$. -/
theorem mul_drazinInverse_left_eq_smul_of_smul_comm {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hc : IsUnit c) (hcomm : a * b = c • (b * a)) :
    b * drazinInverse a = c • (drazinInverse a * b) := by
  simpa only [coe_inv_unit_isUnit_inv hc] using
    mul_drazinInverse_eq_inv_smul_of_smul_comm ha (Units.isUnit hc.unit⁻¹)
      (smul_comm_symm hc hcomm)

/-- Dual scaled commutativity: if $a$ is group invertible, $c \in R^\times$, and
$a b = c \cdot b a$, then $a a^d$ commutes with $b$. -/
theorem mul_drazinInverse_commute_of_smul_comm {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hc : IsUnit c) (hcomm : a * b = c • (b * a)) :
    Commute (a * drazinInverse a) b :=
  (commute_mul_drazinInverse_of_smul_comm ha (Units.isUnit hc.unit⁻¹)
    (smul_comm_symm hc hcomm)).symm

/-- If $a, b$ are group invertible, $c \in R^\times$, and $a b = c \cdot b a$, then
$a^d b^d = c \cdot b^d a^d$. -/
theorem drazinInverse_mul_drazinInverse_eq_smul_of_smul_comm {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : IsUnit c)
    (hcomm : a * b = c • (b * a)) :
    drazinInverse a * drazinInverse b = c • (drazinInverse b * drazinInverse a) := by
  have hba : drazinInverse b * a = c • (a * drazinInverse b) := by
    rw [mul_drazinInverse_eq_inv_smul_of_smul_comm hb hc hcomm, smul_smul,
      mul_inv_unit_self hc, one_smul]
  have hinv := mul_drazinInverse_eq_inv_smul_of_smul_comm ha hc hba
  rw [hinv, smul_smul, mul_inv_unit_self hc, one_smul]

end Semiring

section Ring

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- If $b$ is Drazin invertible, $c \in R^\times$, and $a b = c \cdot b a$, then $a$ commutes with
$p_D(b)$. -/
theorem IsDrazinInvertible.commute_drazinSpectralIdempotent_of_smul_comm {a b : A} {c : R}
    (hb : IsDrazinInvertible b) (hc : IsUnit c) (hcomm : a * b = c • (b * a)) :
    Commute a (drazinSpectralIdempotent b) := by
  rw [drazinSpectralIdempotent_def]
  exact (Commute.one_right a).sub_right
    (IsDrazinInvertible.commute_mul_drazinInverse_of_smul_comm hb hc hcomm)

/-- If $b$ is group invertible, $c \in R^\times$, and $a b = c \cdot b a$, then $a$ commutes with
$p_D(b)$. -/
theorem commute_drazinSpectralIdempotent_of_smul_comm {a b : A} {c : R}
    (hb : IsGroupInvertible b) (hc : IsUnit c) (hcomm : a * b = c • (b * a)) :
    Commute a (drazinSpectralIdempotent b) :=
  IsDrazinInvertible.commute_drazinSpectralIdempotent_of_smul_comm hb.isDrazinInvertible hc hcomm

/-- Dual spectral-idempotent commutation: if $a$ is group invertible, $c \in R^\times$, and
$a b = c \cdot b a$, then $p_D(a)$ commutes with $b$. -/
theorem drazinSpectralIdempotent_commute_of_smul_comm {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hc : IsUnit c) (hcomm : a * b = c • (b * a)) :
    Commute (drazinSpectralIdempotent a) b :=
  (commute_drazinSpectralIdempotent_of_smul_comm ha (Units.isUnit hc.unit⁻¹)
    (smul_comm_symm hc hcomm)).symm

/-- If $a, b$ are group invertible, $c \in R^\times$, and $a b = c \cdot b a$, then
$p_D(a)$ commutes with $b^d$. -/
theorem drazinSpectralIdempotent_commute_drazinInverse_of_smul_comm {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : IsUnit c)
    (hcomm : a * b = c • (b * a)) :
    Commute (drazinSpectralIdempotent a) (drazinInverse b) := by
  have had_bd : Commute (a * drazinInverse a) (drazinInverse b) := by
    rw [Commute, SemiconjBy]
    calc (a * drazinInverse a) * drazinInverse b
        = a * (drazinInverse a * drazinInverse b) := mul_assoc _ _ _
      _ = a * (c • (drazinInverse b * drazinInverse a)) := by
          rw [drazinInverse_mul_drazinInverse_eq_smul_of_smul_comm ha hb hc hcomm]
      _ = c • ((a * drazinInverse b) * drazinInverse a) := by
          rw [mul_smul_comm, mul_assoc]
      _ = (c * ↑hc.unit⁻¹) • (drazinInverse b * a * drazinInverse a) := by
          rw [mul_drazinInverse_eq_inv_smul_of_smul_comm hb hc hcomm, smul_mul_assoc, smul_smul]
      _ = drazinInverse b * (a * drazinInverse a) := by
          rw [mul_inv_unit_self hc, one_smul, mul_assoc]
  rw [drazinSpectralIdempotent_def]
  exact (Commute.one_left _).sub_left had_bd

/-- Spectral-idempotent mutual commutation: if $a, b$ are group invertible, $c \in R^\times$, and
$a b = c \cdot b a$, then $p_D(a)$ commutes with $p_D(b)$. -/
theorem drazinSpectralIdempotent_commute_drazinSpectralIdempotent_of_smul_comm {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : IsUnit c)
    (hcomm : a * b = c • (b * a)) :
    Commute (drazinSpectralIdempotent a) (drazinSpectralIdempotent b) := by
  rw [drazinSpectralIdempotent_def b]
  exact (Commute.one_right _).sub_right
    ((drazinSpectralIdempotent_commute_of_smul_comm ha hc hcomm).mul_right
      (drazinSpectralIdempotent_commute_drazinInverse_of_smul_comm ha hb hc hcomm))

/-- Symmetric dual: if $a, b$ are group invertible, $c \in R^\times$, and $a b = c \cdot b a$, then
$a^d$ commutes with $p_D(b)$. -/
theorem drazinInverse_commute_drazinSpectralIdempotent_of_smul_comm {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : IsUnit c)
    (hcomm : a * b = c • (b * a)) :
    Commute (drazinInverse a) (drazinSpectralIdempotent b) :=
  (drazinSpectralIdempotent_commute_drazinInverse_of_smul_comm hb ha (Units.isUnit hc.unit⁻¹)
    (smul_comm_symm hc hcomm)).symm

/-- If $a, b$ are group invertible, $c \in R^\times$, and $a b = c \cdot b a$, then $a a^d$
commutes with $b b^d$. -/
theorem commute_mul_drazinInverse_mul_drazinInverse_of_smul_comm {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : IsUnit c)
    (hcomm : a * b = c • (b * a)) :
    Commute (a * drazinInverse a) (b * drazinInverse b) := by
  have hp := drazinSpectralIdempotent_commute_drazinSpectralIdempotent_of_smul_comm ha hb hc hcomm
  rw [← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse,
    ← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse]
  exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right hp)

end Ring

end ScaledCommutativity

/-! ### Peirce splitting along a commuting idempotent -/

section PeirceSplitting

section Monoid

variable {A : Type*} [Monoid A]

/-- Multiplying a group-invertible element $a$ by a commuting idempotent $e$ produces a
group-invertible element $a e$. -/
theorem IsGroupInvertible.mul_idempotent_of_commute {a e : A}
    (ha : IsGroupInvertible a) (he : IsIdempotentElem e) (hae : Commute a e) :
    IsGroupInvertible (a * e) :=
  ha.mul_of_commute he.isGroupInvertible hae

end Monoid

section MonoidWithZero

variable {A : Type*} [MonoidWithZero A]

/-- If $a$ is Drazin invertible and $e$ is a commuting idempotent, then $(a e)^d = a^d e$. -/
theorem IsDrazinInvertible.drazinInverse_mul_idempotent_of_commute {a e : A}
    (ha : IsDrazinInvertible a) (he : IsIdempotentElem e) (hae : Commute a e) :
    drazinInverse (a * e) = drazinInverse a * e := by
  rw [ha.drazinInverse_mul_of_commute he.isDrazinInvertible hae, he.drazinInverse_eq_self]

/-- If $a$ is group invertible and $e$ is a commuting idempotent, then $(a e)^d = a^d e$. -/
theorem IsGroupInvertible.drazinInverse_mul_idempotent_of_commute {a e : A}
    (ha : IsGroupInvertible a) (he : IsIdempotentElem e) (hae : Commute a e) :
    drazinInverse (a * e) = drazinInverse a * e :=
  IsDrazinInvertible.drazinInverse_mul_idempotent_of_commute ha.isDrazinInvertible he hae

end MonoidWithZero

section Ring

variable {A : Type*} [Ring A]

private lemma peirce_left_eq_mul_of_commute {p x : A}
    (hp : IsIdempotentElem p) (hpx : Commute p x) : p * x * p = x * p := by
  rw [hpx.eq, mul_assoc, hp.eq]

private lemma peirce_right_eq_mul_of_commute {p x : A}
    (hp : IsIdempotentElem p) (hpx : Commute p x) :
    (1 - p) * x * (1 - p) = x * (1 - p) := by
  have h1px : Commute (1 - p) x := (Commute.one_left x).sub_left hpx
  rw [h1px.eq, mul_assoc, hp.one_sub.eq]

private lemma peirce_mul_orthogonal_left {p x : A} (hp : IsIdempotentElem p) :
    (p * x * p) * ((1 - p) * x * (1 - p)) = 0 := by
  calc (p * x * p) * ((1 - p) * x * (1 - p))
      = p * x * (p * (1 - p)) * x * (1 - p) := by simp only [mul_assoc]
    _ = 0 := by rw [hp.mul_one_sub_self, mul_zero, zero_mul, zero_mul]

private lemma peirce_mul_orthogonal_right {p x : A} (hp : IsIdempotentElem p) :
    ((1 - p) * x * (1 - p)) * (p * x * p) = 0 := by
  calc ((1 - p) * x * (1 - p)) * (p * x * p)
      = (1 - p) * x * ((1 - p) * p) * x * p := by simp only [mul_assoc]
    _ = 0 := by rw [hp.one_sub_mul_self, mul_zero, zero_mul, zero_mul]

private lemma peirce_add_eq_self {p x : A}
    (hp : IsIdempotentElem p) (hpx : Commute p x) :
    p * x * p + (1 - p) * x * (1 - p) = x := by
  rw [add_comm]; exact hp.one_sub_mul_self_add_mul_self_of_commute hpx.symm

/-- **Peirce splitting of group invertibility**: for an idempotent $p$ commuting with $x$, $x$ is
group invertible if and only if both diagonal Peirce corners $p x p$ and $(1 - p) x (1 - p)$ are
group invertible. -/
theorem isGroupInvertible_iff_peirce_mul {p x : A}
    (hp : IsIdempotentElem p) (hpx : Commute p x) :
    IsGroupInvertible x ↔
      IsGroupInvertible (p * x * p) ∧ IsGroupInvertible ((1 - p) * x * (1 - p)) := by
  refine ⟨fun hx ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · rw [peirce_left_eq_mul_of_commute hp hpx]
    exact IsGroupInvertible.mul_idempotent_of_commute hx hp hpx.symm
  · rw [peirce_right_eq_mul_of_commute hp hpx]
    exact IsGroupInvertible.mul_idempotent_of_commute hx hp.one_sub
      ((Commute.one_right x).sub_right hpx.symm)
  · rw [← peirce_add_eq_self hp hpx]
    exact IsGroupInvertible.add_of_mul_eq_zero h1 h2 (peirce_mul_orthogonal_left hp)
      (peirce_mul_orthogonal_right hp)

/-- For a Drazin-invertible element $x$ commuting with an idempotent $p$,
$x^d = (p x p)^d + ((1 - p) x (1 - p))^d$. -/
theorem IsDrazinInvertible.drazinInverse_eq_peirce_add {p x : A}
    (hx : IsDrazinInvertible x) (hp : IsIdempotentElem p) (hpx : Commute p x) :
    drazinInverse x = drazinInverse (p * x * p) + drazinInverse ((1 - p) * x * (1 - p)) := by
  rw [peirce_left_eq_mul_of_commute hp hpx, peirce_right_eq_mul_of_commute hp hpx,
    IsDrazinInvertible.drazinInverse_mul_idempotent_of_commute hx hp hpx.symm,
    IsDrazinInvertible.drazinInverse_mul_idempotent_of_commute hx hp.one_sub
      ((Commute.one_right x).sub_right hpx.symm),
    ← mul_add, add_sub_cancel, mul_one]

/-- Peirce additivity of `drazinInverse` for a group-invertible element $x$ commuting with an
idempotent $p$: $x^d = (p x p)^d + ((1 - p) x (1 - p))^d$. -/
theorem drazinInverse_eq_peirce_add {p x : A}
    (hp : IsIdempotentElem p) (hpx : Commute p x) (hx : IsGroupInvertible x) :
    drazinInverse x = drazinInverse (p * x * p) + drazinInverse ((1 - p) * x * (1 - p)) :=
  IsDrazinInvertible.drazinInverse_eq_peirce_add hx.isDrazinInvertible hp hpx

/-- Peirce additivity of `drazinInverse` when both diagonal corners $p x p$ and $(1 - p) x (1 - p)$
are group invertible for a commuting idempotent $p$. -/
theorem drazinInverse_eq_peirce_add_of_peirce {p x : A}
    (hp : IsIdempotentElem p) (hpx : Commute p x)
    (h1 : IsGroupInvertible (p * x * p)) (h2 : IsGroupInvertible ((1 - p) * x * (1 - p))) :
    drazinInverse x = drazinInverse (p * x * p) + drazinInverse ((1 - p) * x * (1 - p)) := by
  conv_lhs => rw [← peirce_add_eq_self hp hpx]
  exact IsGroupInvertible.drazinInverse_add_of_mul_eq_zero h1 h2 (peirce_mul_orthogonal_left hp)
    (peirce_mul_orthogonal_right hp)

end Ring

section ScaledCorner

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- Under $a b = c \cdot b a$ for group-invertible $a$ and unit $c$, the Peirce corner
$p_D(a) b p_D(a)$ equals $p_D(a) b$. -/
theorem drazinSpectralIdempotent_mul_drazinSpectralIdempotent_of_smul_comm {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hc : IsUnit c) (hcomm : a * b = c • (b * a)) :
    drazinSpectralIdempotent a * b * drazinSpectralIdempotent a =
      drazinSpectralIdempotent a * b := by
  have hcb := drazinSpectralIdempotent_commute_of_smul_comm ha hc hcomm
  rw [mul_assoc, ← hcb.eq, ← mul_assoc, (isIdempotentElem_drazinSpectralIdempotent a).eq]

/-- If $a, b$ are group invertible, $c \in R^\times$, and $a b = c \cdot b a$, then $p_D(a) b$ is
group invertible. -/
theorem IsGroupInvertible.drazinSpectralIdempotent_mul_of_smul_comm {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : IsUnit c)
    (hcomm : a * b = c • (b * a)) :
    IsGroupInvertible (drazinSpectralIdempotent a * b) := by
  have hcb := drazinSpectralIdempotent_commute_of_smul_comm ha hc hcomm
  rw [hcb.eq]
  exact IsGroupInvertible.mul_idempotent_of_commute hb
    (isIdempotentElem_drazinSpectralIdempotent a) hcb.symm

/-- If $a, b$ are group invertible, $c \in R^\times$, and $a b = c \cdot b a$, then
$(p_D(a) b)^d = p_D(a) b^d$. -/
theorem IsGroupInvertible.drazinInverse_drazinSpectralIdempotent_mul_of_smul_comm {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : IsUnit c)
    (hcomm : a * b = c • (b * a)) :
    drazinInverse (drazinSpectralIdempotent a * b) =
      drazinSpectralIdempotent a * drazinInverse b := by
  have hcb := drazinSpectralIdempotent_commute_of_smul_comm ha hc hcomm
  have hcbd := drazinSpectralIdempotent_commute_drazinInverse_of_smul_comm ha hb hc hcomm
  rw [hcb.eq, IsGroupInvertible.drazinInverse_mul_idempotent_of_commute hb
    (isIdempotentElem_drazinSpectralIdempotent a) hcb.symm, hcbd.symm.eq]

end ScaledCorner

end PeirceSplitting

/-! ### Additive and subtractive group-inverse theorems under scaled commutativity -/

section AdditiveScaledComm

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

private lemma add_peirce_setup {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hc : IsUnit c) (hcomm : a * b = c • (b * a)) :
    IsIdempotentElem (a * drazinInverse a) ∧
      Commute (a * drazinInverse a) (a + b) ∧
      (a * drazinInverse a) * (a + b) * (a * drazinInverse a) =
        a * (1 + drazinInverse a * b) ∧
      (1 - a * drazinInverse a) * (a + b) * (1 - a * drazinInverse a) =
        drazinSpectralIdempotent a * b := by
  have hp : IsIdempotentElem (a * drazinInverse a) := by
    rw [← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse]
    exact isIdempotentElem_one_sub_drazinSpectralIdempotent a
  have hpa : Commute (a * drazinInverse a) a := by
    rw [Commute, SemiconjBy, mul_assoc, (commute_drazinInverse a).eq, ← mul_assoc,
      (commute_drazinInverse a).eq]
  have hpb : Commute (a * drazinInverse a) b :=
    mul_drazinInverse_commute_of_smul_comm ha hc hcomm
  have hpab : Commute (a * drazinInverse a) (a + b) := hpa.add_right hpb
  have hc1 : (a * drazinInverse a) * (a + b) * (a * drazinInverse a) =
      a * (1 + drazinInverse a * b) := by
    rw [peirce_left_eq_mul_of_commute hp hpab, add_mul,
      IsGroupInvertible.mul_mul_drazinInverse_eq ha,
      hpb.symm.eq, mul_add, mul_one, mul_assoc]
  have hc2 : (1 - a * drazinInverse a) * (a + b) * (1 - a * drazinInverse a) =
      drazinSpectralIdempotent a * b := by
    rw [← drazinSpectralIdempotent_def, mul_add, add_mul,
      IsGroupInvertible.drazinSpectralIdempotent_mul_eq_zero ha, zero_mul, zero_add,
      drazinSpectralIdempotent_mul_drazinSpectralIdempotent_of_smul_comm ha hc hcomm]
  exact ⟨hp, hpab, hc1, hc2⟩

private lemma mul_one_add_peirce_setup {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : IsUnit c)
    (hcomm : a * b = c • (b * a)) :
    IsIdempotentElem (b * drazinInverse b) ∧
      Commute (b * drazinInverse b) (a * (1 + drazinInverse a * b)) ∧
      (b * drazinInverse b) * (a * (1 + drazinInverse a * b)) * (b * drazinInverse b) =
        a * b * drazinInverse b + b * a * drazinInverse a ∧
      (1 - b * drazinInverse b) * (a * (1 + drazinInverse a * b)) * (1 - b * drazinInverse b) =
        a * drazinSpectralIdempotent b := by
  have hq : IsIdempotentElem (b * drazinInverse b) := by
    rw [← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse]
    exact isIdempotentElem_one_sub_drazinSpectralIdempotent b
  have hqa : Commute (b * drazinInverse b) a :=
    (commute_mul_drazinInverse_of_smul_comm hb hc hcomm).symm
  have hqad : Commute (b * drazinInverse b) (a * drazinInverse a) :=
    (commute_mul_drazinInverse_mul_drazinInverse_of_smul_comm ha hb hc hcomm).symm
  have hqb : Commute (b * drazinInverse b) b := by
    rw [Commute, SemiconjBy, mul_assoc, (commute_drazinInverse b).eq, ← mul_assoc,
      (commute_drazinInverse b).eq]
  have hqadb : Commute (b * drazinInverse b) (a * drazinInverse a * b) := hqad.mul_right hqb
  have hqx : Commute (b * drazinInverse b) (a * (1 + drazinInverse a * b)) := by
    rw [mul_add, mul_one, ← mul_assoc]; exact hqa.add_right hqadb
  have hpb : Commute (a * drazinInverse a) b :=
    mul_drazinInverse_commute_of_smul_comm ha hc hcomm
  have hc1 : (b * drazinInverse b) * (a * (1 + drazinInverse a * b)) * (b * drazinInverse b) =
      a * b * drazinInverse b + b * a * drazinInverse a := by
    calc (b * drazinInverse b) * (a * (1 + drazinInverse a * b)) * (b * drazinInverse b)
        = (a + a * (drazinInverse a * b)) * (b * drazinInverse b) := by
          rw [peirce_left_eq_mul_of_commute hq hqx, mul_add, mul_one]
      _ = a * (b * drazinInverse b) +
            (a * drazinInverse a) * (b * (b * drazinInverse b)) := by
          rw [add_mul, ← mul_assoc a (drazinInverse a) b,
            mul_assoc (a * drazinInverse a) b (b * drazinInverse b)]
      _ = a * b * drazinInverse b + b * a * drazinInverse a := by
          rw [← mul_assoc a b (drazinInverse b), IsGroupInvertible.mul_mul_drazinInverse_eq hb,
            hpb.eq, ← mul_assoc b a (drazinInverse a)]
  have hc2 : (1 - b * drazinInverse b) * (a * (1 + drazinInverse a * b)) *
      (1 - b * drazinInverse b) = a * drazinSpectralIdempotent b := by
    rw [peirce_right_eq_mul_of_commute hq hqx, ← drazinSpectralIdempotent_def, mul_add, mul_one,
      ← mul_assoc a (drazinInverse a) b, add_mul, mul_assoc (a * drazinInverse a) b,
      IsGroupInvertible.mul_drazinSpectralIdempotent_eq_zero hb, mul_zero, add_zero]
  exact ⟨hq, hqx, hc1, hc2⟩

/-- **Three-way equivalence for additive group invertibility under scaled commutativity**:
if $a, b$ are group invertible, $c \in R^\times$, and $a b = c \cdot b a$, then the following are
equivalent:
1. $a + b$ is group invertible;
2. $a (1 + a^d b)$ is group invertible;
3. $a b b^d + b a a^d$ is group invertible. -/
theorem isGroupInvertible_add_tfae_of_smul_comm {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : IsUnit c)
    (hcomm : a * b = c • (b * a)) :
    [IsGroupInvertible (a + b),
     IsGroupInvertible (a * (1 + drazinInverse a * b)),
     IsGroupInvertible (a * b * drazinInverse b + b * a * drazinInverse a)].TFAE := by
  obtain ⟨hp, hpab, hp1, hp2⟩ := add_peirce_setup ha hc hcomm
  obtain ⟨hq, hqx, hq1, hq2⟩ := mul_one_add_peirce_setup ha hb hc hcomm
  have h12 : IsGroupInvertible (a + b) ↔ IsGroupInvertible (a * (1 + drazinInverse a * b)) := by
    rw [isGroupInvertible_iff_peirce_mul hp hpab, hp1, hp2]
    exact and_iff_left
      (IsGroupInvertible.drazinSpectralIdempotent_mul_of_smul_comm ha hb hc hcomm)
  have h23 : IsGroupInvertible (a * (1 + drazinInverse a * b)) ↔
      IsGroupInvertible (a * b * drazinInverse b + b * a * drazinInverse a) := by
    rw [isGroupInvertible_iff_peirce_mul hq hqx, hq1, hq2]
    have hcab := commute_drazinSpectralIdempotent_of_smul_comm hb hc hcomm
    exact and_iff_left
      (IsGroupInvertible.mul_idempotent_of_commute ha (isIdempotentElem_drazinSpectralIdempotent b)
        hcab)
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- When $a, b, a + b$ are group invertible and $a b = c \cdot b a$ for a unit $c \in R^\times$,
$(a + b)^d = p_D(a) b^d + (a (1 + a^d b))^d$. -/
theorem drazinInverse_add_eq_spectral_add_mul_one_add {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : IsUnit c)
    (hcomm : a * b = c • (b * a)) (hab : IsGroupInvertible (a + b)) :
    drazinInverse (a + b) =
      drazinSpectralIdempotent a * drazinInverse b +
        drazinInverse (a * (1 + drazinInverse a * b)) := by
  obtain ⟨hp, hpab, hp1, hp2⟩ := add_peirce_setup ha hc hcomm
  rw [drazinInverse_eq_peirce_add hp hpab hab, hp1, hp2,
    IsGroupInvertible.drazinInverse_drazinSpectralIdempotent_mul_of_smul_comm ha hb hc hcomm,
    add_comm]

/-- **Main additive group-inverse formula under scaled commutativity**: when $a, b, a + b$ are group
invertible and $a b = c \cdot b a$ for a unit $c \in R^\times$,
$(a + b)^d = a^d p_D(b) + p_D(a) b^d + (a b b^d + b a a^d)^d$. -/
theorem drazinInverse_add_eq_of_smul_comm {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : IsUnit c)
    (hcomm : a * b = c • (b * a)) (hab : IsGroupInvertible (a + b)) :
    drazinInverse (a + b) =
      drazinInverse a * drazinSpectralIdempotent b +
        drazinSpectralIdempotent a * drazinInverse b +
        drazinInverse (a * b * drazinInverse b + b * a * drazinInverse a) := by
  have hx : IsGroupInvertible (a * (1 + drazinInverse a * b)) :=
    ((isGroupInvertible_add_tfae_of_smul_comm ha hb hc hcomm).out 1 2).mp hab
  obtain ⟨hq, hqx, hq1, hq2⟩ := mul_one_add_peirce_setup ha hb hc hcomm
  have hcab := commute_drazinSpectralIdempotent_of_smul_comm hb hc hcomm
  have hmul : drazinInverse (a * (1 + drazinInverse a * b)) =
      drazinInverse (a * b * drazinInverse b + b * a * drazinInverse a) +
        drazinInverse a * drazinSpectralIdempotent b := by
    rw [drazinInverse_eq_peirce_add hq hqx hx, hq1, hq2,
      IsGroupInvertible.drazinInverse_mul_idempotent_of_commute ha
        (isIdempotentElem_drazinSpectralIdempotent b) hcab]
  rw [drazinInverse_add_eq_spectral_add_mul_one_add ha hb hc hcomm hab, hmul]
  abel

/-! ### Subtraction (`a - b`) under scaled commutativity -/

private lemma smul_comm_neg_right {a b : A} {c : R} (hcomm : a * b = c • (b * a)) :
    a * (-b) = c • ((-b) * a) := by
  rw [mul_neg, hcomm, ← smul_neg, neg_mul]

/-- Three-way equivalence for subtractive group invertibility under scaled commutativity:
if $a, b$ are group invertible, $c \in R^\times$, and $a b = c \cdot b a$, then
`IsGroupInvertible (a - b)`, `IsGroupInvertible (a * (1 - a^d * b))`, and
`IsGroupInvertible (a * b * b^d - b * a * a^d)` are equivalent. -/
theorem isGroupInvertible_sub_tfae_of_smul_comm {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : IsUnit c)
    (hcomm : a * b = c • (b * a)) :
    [IsGroupInvertible (a - b),
     IsGroupInvertible (a * (1 - drazinInverse a * b)),
     IsGroupInvertible (a * b * drazinInverse b - b * a * drazinInverse a)].TFAE := by
  have hneg := isGroupInvertible_add_tfae_of_smul_comm ha (isGroupInvertible_neg_iff.mpr hb) hc
    (smul_comm_neg_right hcomm)
  simpa only [← sub_eq_add_neg, drazinInverse_neg, mul_neg, neg_mul, neg_mul_neg,
    neg_neg] using hneg

/-- For group-invertible $a, b$ with $a b = c \cdot b a$ ($c \in R^\times$), $a - b$ is group
invertible if and only if $a (1 - a^d b)$ is group invertible. -/
theorem isGroupInvertible_sub_iff_of_smul_comm {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : IsUnit c)
    (hcomm : a * b = c • (b * a)) :
    IsGroupInvertible (a - b) ↔ IsGroupInvertible (a * (1 - drazinInverse a * b)) :=
  (isGroupInvertible_sub_tfae_of_smul_comm ha hb hc hcomm).out 1 2

/-- When $a, b, a - b$ are group invertible and $a b = c \cdot b a$ for a unit $c \in R^\times$,
$(a - b)^d = (a (1 - a^d b))^d - p_D(a) b^d$. -/
theorem drazinInverse_sub_eq_spectral_add_mul_one_sub {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : IsUnit c)
    (hcomm : a * b = c • (b * a)) (hab : IsGroupInvertible (a - b)) :
    drazinInverse (a - b) =
      drazinInverse (a * (1 - drazinInverse a * b)) -
        drazinSpectralIdempotent a * drazinInverse b := by
  have hadd := drazinInverse_add_eq_spectral_add_mul_one_add ha
    (isGroupInvertible_neg_iff.mpr hb) hc (smul_comm_neg_right hcomm)
    (by simpa only [← sub_eq_add_neg] using hab)
  rw [← sub_eq_add_neg, drazinInverse_neg, mul_neg, mul_neg, ← sub_eq_add_neg, add_comm,
    ← sub_eq_add_neg] at hadd
  exact hadd

/-- When $a, b, a - b$ are group invertible and $a b = c \cdot b a$ for a unit $c \in R^\times$,
$(a - b)^d = a^d p_D(b) - p_D(a) b^d + (a b b^d - b a a^d)^d$. -/
theorem drazinInverse_sub_eq_of_smul_comm {a b : A} {c : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : IsUnit c)
    (hcomm : a * b = c • (b * a)) (hab : IsGroupInvertible (a - b)) :
    drazinInverse (a - b) =
      drazinInverse a * drazinSpectralIdempotent b -
        drazinSpectralIdempotent a * drazinInverse b +
        drazinInverse (a * b * drazinInverse b - b * a * drazinInverse a) := by
  have hadd := drazinInverse_add_eq_of_smul_comm ha (isGroupInvertible_neg_iff.mpr hb) hc
    (smul_comm_neg_right hcomm) (by simpa only [← sub_eq_add_neg] using hab)
  simpa only [← sub_eq_add_neg, drazinInverse_neg, drazinSpectralIdempotent_neg, mul_neg, neg_mul,
    neg_mul_neg, neg_neg] using hadd

end AdditiveScaledComm

/-! ### Commuting elements and commuting linear combinations -/

section CommutingCase

section Ring

variable {A : Type*} [Ring A]

private lemma commute_mul_drazinInverse_self {a : A} :
    Commute (a * drazinInverse a) a := by
  rw [Commute, SemiconjBy, mul_assoc, (commute_drazinInverse a).eq, ← mul_assoc,
    (commute_drazinInverse a).eq]

private lemma add_mul_drazinInverse_eq_mul_one_add {a b : A}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hcomm : Commute a b) :
    a * b * drazinInverse b + b * a * drazinInverse a =
      (a * (b * drazinInverse b)) * (1 + drazinInverse a * b) := by
  have had_b : Commute (drazinInverse a) b :=
    ha.isDrazinInvertible.commute_drazinInverse_of_commute hcomm
  have had_bd : Commute (drazinInverse a) (drazinInverse b) :=
    (hb.isDrazinInvertible.commute_drazinInverse_of_commute had_b.symm).symm
  rw [mul_add, mul_one]
  congr 1
  · rw [mul_assoc]
  · calc b * a * drazinInverse a = a * drazinInverse a * b := by
          rw [hcomm.symm.eq, mul_assoc, had_b.symm.eq, ← mul_assoc]
      _ = (a * (b * drazinInverse b)) * (drazinInverse a * b) := by
          calc a * drazinInverse a * b
              = a * drazinInverse a * (b * drazinInverse b * b) := by
                rw [IsGroupInvertible.mul_drazinInverse_mul_eq hb]
            _ = a * ((drazinInverse a * (b * drazinInverse b)) * b) := by
                simp only [mul_assoc]
            _ = a * (((b * drazinInverse b) * drazinInverse a) * b) := by
                rw [(had_b.symm.mul_left had_bd.symm).symm.eq]
            _ = (a * (b * drazinInverse b)) * (drazinInverse a * b) := by
                simp only [mul_assoc]

/-- For commuting group-invertible elements $a, b$ in a unital ring $A$, $a + b$ is group
invertible if and only if $1 + a^d b$ is group invertible. -/
theorem isGroupInvertible_add_iff_one_add_mul_of_commute {a b : A}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hcomm : Commute a b) :
    IsGroupInvertible (a + b) ↔ IsGroupInvertible (1 + drazinInverse a * b) := by
  have hsmul : a * b = (1 : ℕ) • (b * a) := by rw [one_smul]; exact hcomm.eq
  have htfae := isGroupInvertible_add_tfae_of_smul_comm ha hb isUnit_one hsmul
  refine ⟨fun hab ↦ ?_, fun h1ab ↦ ?_⟩
  · have hsum : drazinSpectralIdempotent a + drazinInverse a * (a + b) =
        1 + drazinInverse a * b := by
      rw [drazinSpectralIdempotent_def, mul_add, (commute_drazinInverse a).eq]
      abel
    have horth1 : drazinSpectralIdempotent a * (drazinInverse a * (a + b)) = 0 := by
      rw [← mul_assoc, drazinSpectralIdempotent_mul_drazinInverse, zero_mul]
    have hpa_b : Commute (drazinSpectralIdempotent a) (a + b) :=
      (commute_drazinSpectralIdempotent a).symm.add_right
        (commute_drazinSpectralIdempotent_of_commute hcomm)
    have horth2 : (drazinInverse a * (a + b)) * drazinSpectralIdempotent a = 0 := by
      rw [mul_assoc, ← hpa_b.eq, ← mul_assoc, drazinInverse_mul_drazinSpectralIdempotent, zero_mul]
    have hcomm_ad : Commute (drazinInverse a) (a + b) :=
      ha.isDrazinInvertible.commute_drazinInverse_of_commute ((Commute.refl a).add_right hcomm)
    have h1 := (isIdempotentElem_drazinSpectralIdempotent a).isGroupInvertible
    have h2 := (isGroupInvertible_drazinInverse a).mul_of_commute hab hcomm_ad
    rw [← hsum]
    exact IsGroupInvertible.add_of_mul_eq_zero h1 h2 horth1 horth2
  · have hbd : IsIdempotentElem (b * drazinInverse b) := by
      rw [← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse]
      exact isIdempotentElem_one_sub_drazinSpectralIdempotent b
    have ha_bbd : Commute a (b * drazinInverse b) :=
      hcomm.mul_right (hb.isDrazinInvertible.commute_drazinInverse_of_commute hcomm.symm).symm
    have habd_grp : IsGroupInvertible (a * (b * drazinInverse b)) :=
      IsGroupInvertible.mul_idempotent_of_commute ha hbd ha_bbd
    have had_b : Commute (drazinInverse a) b :=
      ha.isDrazinInvertible.commute_drazinInverse_of_commute hcomm
    have ha_ad : Commute a (drazinInverse a) := commute_drazinInverse a
    have had_bd : Commute (drazinInverse a) (drazinInverse b) :=
      (hb.isDrazinInvertible.commute_drazinInverse_of_commute had_b.symm).symm
    have hbbd_ad : Commute (b * drazinInverse b) (drazinInverse a) :=
      had_b.symm.mul_left had_bd.symm
    have hbbd_b : Commute (b * drazinInverse b) b := commute_mul_drazinInverse_self
    have hcomm_prod : Commute (a * (b * drazinInverse b)) (1 + drazinInverse a * b) := by
      refine Commute.add_right (Commute.one_right _) ?_
      exact (ha_ad.mul_right hcomm).mul_left (hbbd_ad.mul_right hbbd_b)
    have hmul_grp : IsGroupInvertible ((a * (b * drazinInverse b)) * (1 + drazinInverse a * b)) :=
      habd_grp.mul_of_commute h1ab hcomm_prod
    rw [← add_mul_drazinInverse_eq_mul_one_add ha hb hcomm] at hmul_grp
    exact (htfae.out 3 1).mp hmul_grp

/-- **Commuting additive group-inverse formula**: when $a, b, a + b$ are group invertible and
$a b = b a$,
$(a + b)^d = a^d p_D(b) + p_D(a) b^d + a^d (1 + a^d b)^d (b b^d)$. -/
theorem drazinInverse_add_eq_of_commute {a b : A}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hcomm : Commute a b)
    (hab : IsGroupInvertible (a + b)) :
    drazinInverse (a + b) =
      drazinInverse a * drazinSpectralIdempotent b +
        drazinSpectralIdempotent a * drazinInverse b +
        drazinInverse a * drazinInverse (1 + drazinInverse a * b) * (b * drazinInverse b) := by
  have hsmul : a * b = (1 : ℕ) • (b * a) := by rw [one_smul]; exact hcomm.eq
  have hadd := drazinInverse_add_eq_of_smul_comm ha hb isUnit_one hsmul hab
  have h1ab : IsGroupInvertible (1 + drazinInverse a * b) :=
    (isGroupInvertible_add_iff_one_add_mul_of_commute ha hb hcomm).mp hab
  have hbd : IsIdempotentElem (b * drazinInverse b) := by
    rw [← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse]
    exact isIdempotentElem_one_sub_drazinSpectralIdempotent b
  have ha_bbd : Commute a (b * drazinInverse b) :=
    hcomm.mul_right (hb.isDrazinInvertible.commute_drazinInverse_of_commute hcomm.symm).symm
  have habd_grp : IsGroupInvertible (a * (b * drazinInverse b)) :=
    IsGroupInvertible.mul_idempotent_of_commute ha hbd ha_bbd
  have had_b : Commute (drazinInverse a) b :=
    ha.isDrazinInvertible.commute_drazinInverse_of_commute hcomm
  have had_bd : Commute (drazinInverse a) (drazinInverse b) :=
    (hb.isDrazinInvertible.commute_drazinInverse_of_commute had_b.symm).symm
  have hbbd_ad : Commute (b * drazinInverse b) (drazinInverse a) :=
    had_b.symm.mul_left had_bd.symm
  have hbbd_b : Commute (b * drazinInverse b) b := commute_mul_drazinInverse_self
  have hcomm_prod : Commute (a * (b * drazinInverse b)) (1 + drazinInverse a * b) := by
    refine Commute.add_right (Commute.one_right _) ?_
    exact ((commute_drazinInverse a).mul_right hcomm).mul_left (hbbd_ad.mul_right hbbd_b)
  have hcomm_bbd_1ab : Commute (b * drazinInverse b) (drazinInverse (1 + drazinInverse a * b)) :=
    (h1ab.isDrazinInvertible.commute_drazinInverse_of_commute
      ((Commute.one_left _).add_left (hbbd_ad.mul_right hbbd_b).symm)).symm
  rw [add_mul_drazinInverse_eq_mul_one_add ha hb hcomm,
    habd_grp.isDrazinInvertible.drazinInverse_mul_of_commute h1ab.isDrazinInvertible hcomm_prod,
    IsGroupInvertible.drazinInverse_mul_idempotent_of_commute ha hbd ha_bbd,
    mul_assoc (drazinInverse a), hcomm_bbd_1ab.eq, ← mul_assoc (drazinInverse a)] at hadd
  exact hadd

end Ring

section CommutingLinearComb

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

private lemma smul_add_smul_mid_eq {a b : A} {c₁ c₂ : R} (hc₁ : IsUnit c₁) (hc₂ : IsUnit c₂) :
    (c₁ • a) * (c₂ • b) * drazinInverse (c₂ • b) +
        (c₂ • b) * (c₁ • a) * drazinInverse (c₁ • a) =
      c₁ • (a * b * drazinInverse b) + c₂ • (b * a * drazinInverse a) := by
  rw [drazinInverse_smul_of_isUnit hc₂, drazinInverse_smul_of_isUnit hc₁,
    smul_mul_smul_comm c₁ a c₂ b, smul_mul_smul_comm _ _ (↑hc₂.unit⁻¹ : R),
    smul_mul_smul_comm c₂ b c₁ a, smul_mul_smul_comm _ _ (↑hc₁.unit⁻¹ : R),
    mul_assoc c₁ c₂ (↑hc₂.unit⁻¹ : R), mul_inv_unit_self hc₂, mul_one,
    mul_assoc c₂ c₁ (↑hc₁.unit⁻¹ : R), mul_inv_unit_self hc₁, mul_one]

/-- **Linear-combination criterion for commuting group-invertible elements**: for unit scalars
$c_1, c_2 \in R^\times$ and commuting group-invertible $a, b$, $c_1 a + c_2 b$ is group invertible
if and only if $c_1 a b b^d + c_2 b a a^d$ is group invertible. -/
theorem isGroupInvertible_smul_add_smul_iff_of_commute {a b : A} {c₁ c₂ : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc₁ : IsUnit c₁) (hc₂ : IsUnit c₂)
    (hcomm : Commute a b) :
    IsGroupInvertible (c₁ • a + c₂ • b) ↔
      IsGroupInvertible (c₁ • (a * b * drazinInverse b) + c₂ • (b * a * drazinInverse a)) := by
  have ha' : IsGroupInvertible (c₁ • a) := (isGroupInvertible_smul_iff_of_isUnit hc₁).mpr ha
  have hb' : IsGroupInvertible (c₂ • b) := (isGroupInvertible_smul_iff_of_isUnit hc₂).mpr hb
  have hsmul : (c₁ • a) * (c₂ • b) = (1 : R) • ((c₂ • b) * (c₁ • a)) := by
    rw [one_smul]; exact ((hcomm.smul_left c₁).smul_right c₂).eq
  have htfae := isGroupInvertible_add_tfae_of_smul_comm ha' hb' isUnit_one hsmul
  rw [← smul_add_smul_mid_eq hc₁ hc₂]
  exact htfae.out 1 3

/-- **Linear-combination formula for commuting group-invertible elements**: when $a, b$ commute
and $a, b, c_1 a + c_2 b$ are group invertible for units $c_1, c_2 \in R^\times$,
$(c_1 a + c_2 b)^d = c_1^{-1} a^d p_D(b) + c_2^{-1} p_D(a) b^d +
(c_1 a b b^d + c_2 b a a^d)^d$. -/
theorem drazinInverse_smul_add_smul_of_commute {a b : A} {c₁ c₂ : R}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc₁ : IsUnit c₁) (hc₂ : IsUnit c₂)
    (hcomm : Commute a b) (hab : IsGroupInvertible (c₁ • a + c₂ • b)) :
    drazinInverse (c₁ • a + c₂ • b) =
      (↑hc₁.unit⁻¹ : R) • (drazinInverse a * drazinSpectralIdempotent b) +
        (↑hc₂.unit⁻¹ : R) • (drazinSpectralIdempotent a * drazinInverse b) +
        drazinInverse (c₁ • (a * b * drazinInverse b) + c₂ • (b * a * drazinInverse a)) := by
  have ha' : IsGroupInvertible (c₁ • a) := (isGroupInvertible_smul_iff_of_isUnit hc₁).mpr ha
  have hb' : IsGroupInvertible (c₂ • b) := (isGroupInvertible_smul_iff_of_isUnit hc₂).mpr hb
  have hsmul : (c₁ • a) * (c₂ • b) = (1 : R) • ((c₂ • b) * (c₁ • a)) := by
    rw [one_smul]; exact ((hcomm.smul_left c₁).smul_right c₂).eq
  have hadd := drazinInverse_add_eq_of_smul_comm ha' hb' isUnit_one hsmul hab
  rw [smul_add_smul_mid_eq hc₁ hc₂, drazinInverse_smul_of_isUnit hc₁,
    drazinInverse_smul_of_isUnit hc₂, drazinSpectralIdempotent_smul_of_isUnit hc₁,
    drazinSpectralIdempotent_smul_of_isUnit hc₂, smul_mul_assoc, mul_smul_comm] at hadd
  exact hadd

end CommutingLinearComb

end CommutingCase

/-! ### Field specializations (`hc : c ≠ 0`) -/

section FieldSpecializations

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Field specialization: if $b$ is group invertible, $c \neq 0$, and $a b = c \cdot b a$, then
$a b^d = c^{-1} \cdot b^d a$. -/
theorem mul_drazinInverse_eq_inv_smul_of_ne_zero {a b : A} {c : K}
    (hb : IsGroupInvertible b) (hc : c ≠ 0) (hcomm : a * b = c • (b * a)) :
    a * drazinInverse b = c⁻¹ • (drazinInverse b * a) := by
  simpa using mul_drazinInverse_eq_inv_smul_of_smul_comm hb hc.isUnit hcomm

/-- Field specialization: if $b$ is group invertible, $c \neq 0$, and $a b = c \cdot b a$, then
$a$ commutes with $b b^d$. -/
theorem commute_mul_drazinInverse_of_ne_zero {a b : A} {c : K}
    (hb : IsGroupInvertible b) (hc : c ≠ 0) (hcomm : a * b = c • (b * a)) :
    Commute a (b * drazinInverse b) :=
  commute_mul_drazinInverse_of_smul_comm hb hc.isUnit hcomm

/-- Field specialization: if $b$ is group invertible, $c \neq 0$, and $a b = c \cdot b a$, then
$a$ commutes with $p_D(b)$. -/
theorem commute_drazinSpectralIdempotent_of_ne_zero {a b : A} {c : K}
    (hb : IsGroupInvertible b) (hc : c ≠ 0) (hcomm : a * b = c • (b * a)) :
    Commute a (drazinSpectralIdempotent b) :=
  commute_drazinSpectralIdempotent_of_smul_comm hb hc.isUnit hcomm

/-- Field specialization: if $a$ is group invertible, $c \neq 0$, and $a b = c \cdot b a$, then
$p_D(a)$ commutes with $b$. -/
theorem drazinSpectralIdempotent_commute_of_ne_zero {a b : A} {c : K}
    (ha : IsGroupInvertible a) (hc : c ≠ 0) (hcomm : a * b = c • (b * a)) :
    Commute (drazinSpectralIdempotent a) b :=
  drazinSpectralIdempotent_commute_of_smul_comm ha hc.isUnit hcomm

/-- Field specialization: if $a, b$ are group invertible, $c \neq 0$, and $a b = c \cdot b a$, then
$p_D(a)$ commutes with $p_D(b)$. -/
theorem drazinSpectralIdempotent_commute_drazinSpectralIdempotent_of_ne_zero {a b : A} {c : K}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : c ≠ 0)
    (hcomm : a * b = c • (b * a)) :
    Commute (drazinSpectralIdempotent a) (drazinSpectralIdempotent b) :=
  drazinSpectralIdempotent_commute_drazinSpectralIdempotent_of_smul_comm ha hb hc.isUnit hcomm

/-- Field specialization: if $a, b$ are group invertible, $c \neq 0$, and $a b = c \cdot b a$, then
$p_D(a)$ commutes with $b^d$. -/
theorem drazinSpectralIdempotent_commute_drazinInverse_of_ne_zero {a b : A} {c : K}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : c ≠ 0)
    (hcomm : a * b = c • (b * a)) :
    Commute (drazinSpectralIdempotent a) (drazinInverse b) :=
  drazinSpectralIdempotent_commute_drazinInverse_of_smul_comm ha hb hc.isUnit hcomm

/-- Field specialization: if $a, b$ are group invertible, $c \neq 0$, and $a b = c \cdot b a$, then
$p_D(a) b$ is group invertible. -/
theorem IsGroupInvertible.drazinSpectralIdempotent_mul_of_ne_zero {a b : A} {c : K}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : c ≠ 0)
    (hcomm : a * b = c • (b * a)) :
    IsGroupInvertible (drazinSpectralIdempotent a * b) :=
  IsGroupInvertible.drazinSpectralIdempotent_mul_of_smul_comm ha hb hc.isUnit hcomm

/-- Field specialization: if $a, b$ are group invertible, $c \neq 0$, and $a b = c \cdot b a$, then
$(p_D(a) b)^d = p_D(a) b^d$. -/
theorem IsGroupInvertible.drazinInverse_drazinSpectralIdempotent_mul_of_ne_zero {a b : A} {c : K}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : c ≠ 0)
    (hcomm : a * b = c • (b * a)) :
    drazinInverse (drazinSpectralIdempotent a * b) =
      drazinSpectralIdempotent a * drazinInverse b :=
  IsGroupInvertible.drazinInverse_drazinSpectralIdempotent_mul_of_smul_comm ha hb hc.isUnit hcomm

/-- Field specialization: three-way TFAE for group invertibility of $a + b$ when
$a b = c \cdot b a$ ($c \neq 0$). -/
theorem isGroupInvertible_add_tfae_of_ne_zero {a b : A} {c : K}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : c ≠ 0)
    (hcomm : a * b = c • (b * a)) :
    [IsGroupInvertible (a + b),
     IsGroupInvertible (a * (1 + drazinInverse a * b)),
     IsGroupInvertible (a * b * drazinInverse b + b * a * drazinInverse a)].TFAE :=
  isGroupInvertible_add_tfae_of_smul_comm ha hb hc.isUnit hcomm

/-- Field specialization: $(a + b)^d = p_D(a) b^d + (a (1 + a^d b))^d$ when $a b = c \cdot b a$
($c \neq 0$). -/
theorem drazinInverse_add_eq_spectral_add_mul_one_add_of_ne_zero {a b : A} {c : K}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : c ≠ 0)
    (hcomm : a * b = c • (b * a)) (hab : IsGroupInvertible (a + b)) :
    drazinInverse (a + b) =
      drazinSpectralIdempotent a * drazinInverse b +
        drazinInverse (a * (1 + drazinInverse a * b)) :=
  drazinInverse_add_eq_spectral_add_mul_one_add ha hb hc.isUnit hcomm hab

/-- Field specialization: $(a + b)^d = a^d p_D(b) + p_D(a) b^d + (a b b^d + b a a^d)^d$ when
$a b = c \cdot b a$ ($c \neq 0$). -/
theorem drazinInverse_add_eq_of_ne_zero {a b : A} {c : K}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : c ≠ 0)
    (hcomm : a * b = c • (b * a)) (hab : IsGroupInvertible (a + b)) :
    drazinInverse (a + b) =
      drazinInverse a * drazinSpectralIdempotent b +
        drazinSpectralIdempotent a * drazinInverse b +
        drazinInverse (a * b * drazinInverse b + b * a * drazinInverse a) :=
  drazinInverse_add_eq_of_smul_comm ha hb hc.isUnit hcomm hab

/-- Field specialization: `IsGroupInvertible (a - b) ↔ IsGroupInvertible (a * (1 - a^d * b))` when
$a b = c \cdot b a$ ($c \neq 0$). -/
theorem isGroupInvertible_sub_iff_of_ne_zero {a b : A} {c : K}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : c ≠ 0)
    (hcomm : a * b = c • (b * a)) :
    IsGroupInvertible (a - b) ↔ IsGroupInvertible (a * (1 - drazinInverse a * b)) :=
  isGroupInvertible_sub_iff_of_smul_comm ha hb hc.isUnit hcomm

/-- Field specialization: $(a - b)^d = (a (1 - a^d b))^d - p_D(a) b^d$ when $a b = c \cdot b a$
($c \neq 0$). -/
theorem drazinInverse_sub_eq_spectral_add_mul_one_sub_of_ne_zero {a b : A} {c : K}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : c ≠ 0)
    (hcomm : a * b = c • (b * a)) (hab : IsGroupInvertible (a - b)) :
    drazinInverse (a - b) =
      drazinInverse (a * (1 - drazinInverse a * b)) -
        drazinSpectralIdempotent a * drazinInverse b :=
  drazinInverse_sub_eq_spectral_add_mul_one_sub ha hb hc.isUnit hcomm hab

/-- Field specialization: $(a - b)^d = a^d p_D(b) - p_D(a) b^d + (a b b^d - b a a^d)^d$ when
$a b = c \cdot b a$ ($c \neq 0$). -/
theorem drazinInverse_sub_eq_of_ne_zero {a b : A} {c : K}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc : c ≠ 0)
    (hcomm : a * b = c • (b * a)) (hab : IsGroupInvertible (a - b)) :
    drazinInverse (a - b) =
      drazinInverse a * drazinSpectralIdempotent b -
        drazinSpectralIdempotent a * drazinInverse b +
        drazinInverse (a * b * drazinInverse b - b * a * drazinInverse a) :=
  drazinInverse_sub_eq_of_smul_comm ha hb hc.isUnit hcomm hab

/-- Field specialization: linear-combination criterion for commuting group-invertible $a, b$ and
nonzero $c_1, c_2 \in K$. -/
theorem isGroupInvertible_smul_add_smul_iff_of_ne_zero {a b : A} {c₁ c₂ : K}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hcomm : Commute a b) :
    IsGroupInvertible (c₁ • a + c₂ • b) ↔
      IsGroupInvertible (c₁ • (a * b * drazinInverse b) + c₂ • (b * a * drazinInverse a)) :=
  isGroupInvertible_smul_add_smul_iff_of_commute ha hb hc₁.isUnit hc₂.isUnit hcomm

/-- Field specialization: linear-combination formula for commuting group-invertible $a, b$ and
nonzero $c_1, c_2 \in K$. -/
theorem drazinInverse_smul_add_smul_of_ne_zero {a b : A} {c₁ c₂ : K}
    (ha : IsGroupInvertible a) (hb : IsGroupInvertible b) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hcomm : Commute a b) (hab : IsGroupInvertible (c₁ • a + c₂ • b)) :
    drazinInverse (c₁ • a + c₂ • b) =
      c₁⁻¹ • (drazinInverse a * drazinSpectralIdempotent b) +
        c₂⁻¹ • (drazinSpectralIdempotent a * drazinInverse b) +
        drazinInverse (c₁ • (a * b * drazinInverse b) + c₂ • (b * a * drazinInverse a)) := by
  simpa using drazinInverse_smul_add_smul_of_commute ha hb hc₁.isUnit hc₂.isUnit hcomm hab

end FieldSpecializations

/-! ### Concrete `Matrix (Fin 2) (Fin 2) ℂ` witnesses -/

namespace Matrix

/-- Swap involution $a = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ in $M_2(\mathbb{C})$. -/
@[expose] noncomputable def scaledCommLeftWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional unfolding of `Matrix.scaledCommLeftWitness`. -/
theorem scaledCommLeftWitness_def :
    scaledCommLeftWitness = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1 := rfl

/-- Entry evaluation of `Matrix.scaledCommLeftWitness`. -/
@[simp, grind =] theorem scaledCommLeftWitness_apply (i j : Fin 2) :
    scaledCommLeftWitness i j = if i = j then 0 else 1 := rfl

/-- Reflection involution $b = \begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix}$ in
$M_2(\mathbb{C})$. -/
@[expose] noncomputable def scaledCommRightWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then -1 else 1) else 0

/-- Definitional unfolding of `Matrix.scaledCommRightWitness`. -/
theorem scaledCommRightWitness_def :
    scaledCommRightWitness =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then -1 else 1) else 0 := rfl

/-- Entry evaluation of `Matrix.scaledCommRightWitness`. -/
@[simp, grind =] theorem scaledCommRightWitness_apply (i j : Fin 2) :
    scaledCommRightWitness i j = if i = j then (if i = 0 then -1 else 1) else 0 := rfl

/-- `scaledCommLeftWitness` is an involution ($a^2 = 1$). -/
@[simp] theorem scaledCommLeftWitness_sq : scaledCommLeftWitness ^ 2 = 1 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `scaledCommRightWitness` is an involution ($b^2 = 1$). -/
@[simp] theorem scaledCommRightWitness_sq : scaledCommRightWitness ^ 2 = 1 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma isDrazinInverseOf_scaledCommLeftWitness :
    _root_.IsDrazinInverseOf scaledCommLeftWitness scaledCommLeftWitness 1 := by
  refine isDrazinInverseOf_iff.mpr ⟨Commute.refl _, ?_, ?_⟩
  · rw [← sq, scaledCommLeftWitness_sq, one_mul]
  · rw [pow_one, ← sq, scaledCommLeftWitness_sq, one_mul]

/-- `scaledCommLeftWitness` is group invertible with group inverse equal to itself. -/
theorem isGroupInvertible_scaledCommLeftWitness :
    IsGroupInvertible scaledCommLeftWitness :=
  ⟨scaledCommLeftWitness, isDrazinInverseOf_scaledCommLeftWitness⟩

/-- `drazinInverse scaledCommLeftWitness = scaledCommLeftWitness`. -/
theorem drazinInverse_scaledCommLeftWitness :
    drazinInverse scaledCommLeftWitness = scaledCommLeftWitness :=
  isDrazinInverseOf_scaledCommLeftWitness.eq_drazinInverse.symm

private lemma isDrazinInverseOf_scaledCommRightWitness :
    _root_.IsDrazinInverseOf scaledCommRightWitness scaledCommRightWitness 1 := by
  refine isDrazinInverseOf_iff.mpr ⟨Commute.refl _, ?_, ?_⟩
  · rw [← sq, scaledCommRightWitness_sq, one_mul]
  · rw [pow_one, ← sq, scaledCommRightWitness_sq, one_mul]

/-- `scaledCommRightWitness` is group invertible with group inverse equal to itself. -/
theorem isGroupInvertible_scaledCommRightWitness :
    IsGroupInvertible scaledCommRightWitness :=
  ⟨scaledCommRightWitness, isDrazinInverseOf_scaledCommRightWitness⟩

/-- `drazinInverse scaledCommRightWitness = scaledCommRightWitness`. -/
theorem drazinInverse_scaledCommRightWitness :
    drazinInverse scaledCommRightWitness = scaledCommRightWitness :=
  isDrazinInverseOf_scaledCommRightWitness.eq_drazinInverse.symm

/-- Anticommutation witness $a b = (-1) \cdot b a$ for `scaledCommLeftWitness` and
`scaledCommRightWitness`. -/
theorem scaledCommLeftWitness_mul_right :
    scaledCommLeftWitness * scaledCommRightWitness =
      (-1 : ℂ) • (scaledCommRightWitness * scaledCommLeftWitness) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `scaledCommLeftWitness` and `scaledCommRightWitness` do not commute ($a b \neq b a$). -/
theorem not_commute_scaledCommWitnesses :
    ¬ Commute scaledCommLeftWitness scaledCommRightWitness := by
  intro h
  have h01 := congrFun (congrFun h.eq 0) 1
  simp [Matrix.mul_apply] at h01; norm_num at h01

private lemma isDrazinInverseOf_scaledCommWitness_add :
    _root_.IsDrazinInverseOf (scaledCommLeftWitness + scaledCommRightWitness)
      ((1 / 2 : ℂ) • (scaledCommLeftWitness + scaledCommRightWitness)) 1 := by
  have hmul : (scaledCommLeftWitness + scaledCommRightWitness) *
      ((1 / 2 : ℂ) • (scaledCommLeftWitness + scaledCommRightWitness)) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring
  refine isDrazinInverseOf_iff.mpr ⟨(Commute.refl _).smul_right _, ?_, ?_⟩
  · rw [smul_mul_assoc, ← mul_smul_comm, hmul, one_mul]
  · rw [pow_one, hmul, one_mul]

/-- The sum `scaledCommLeftWitness + scaledCommRightWitness` is group invertible with explicit
group inverse $\begin{pmatrix} -1/2 & 1/2 \\ 1/2 & 1/2 \end{pmatrix}$. -/
theorem isGroupInvertible_scaledCommWitness_add :
    IsGroupInvertible (scaledCommLeftWitness + scaledCommRightWitness) := by
  have hadd : IsGroupInvertible (scaledCommLeftWitness + scaledCommRightWitness) :=
    ⟨_, isDrazinInverseOf_scaledCommWitness_add⟩
  exact ((isGroupInvertible_add_tfae_of_ne_zero isGroupInvertible_scaledCommLeftWitness
    isGroupInvertible_scaledCommRightWitness (by norm_num : (-1 : ℂ) ≠ 0)
    scaledCommLeftWitness_mul_right).out 1 1).mp hadd

/-- Explicit `drazinInverse` of `scaledCommLeftWitness + scaledCommRightWitness`. -/
theorem drazinInverse_scaledCommWitness_add :
    drazinInverse (scaledCommLeftWitness + scaledCommRightWitness) =
      (1 / 2 : ℂ) • (scaledCommLeftWitness + scaledCommRightWitness) :=
  isDrazinInverseOf_scaledCommWitness_add.eq_drazinInverse.symm

/-- Diagonal imaginary reflection $\begin{pmatrix} i & 0 \\ 0 & -i \end{pmatrix}$ in
$M_2(\mathbb{C})$, anticommuting with `scaledCommLeftWitness` while having a nilpotent sum. -/
@[expose] noncomputable def scaledCommSharpRightWitness : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then Complex.I else -Complex.I) else 0

/-- Definitional unfolding of `Matrix.scaledCommSharpRightWitness`. -/
theorem scaledCommSharpRightWitness_def :
    scaledCommSharpRightWitness =
      Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then Complex.I else -Complex.I) else 0 := rfl

/-- Entry evaluation of `Matrix.scaledCommSharpRightWitness`. -/
@[simp, grind =] theorem scaledCommSharpRightWitness_apply (i j : Fin 2) :
    scaledCommSharpRightWitness i j =
      if i = j then (if i = 0 then Complex.I else -Complex.I) else 0 := rfl

/-- `scaledCommSharpRightWitness` satisfies $b'^2 = -1$ and hence is group invertible. -/
theorem isGroupInvertible_scaledCommSharpRightWitness :
    IsGroupInvertible scaledCommSharpRightWitness := by
  have hsq : scaledCommSharpRightWitness * (-scaledCommSharpRightWitness) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Complex.I_mul_I]
  have hsq' : (-scaledCommSharpRightWitness) * scaledCommSharpRightWitness = 1 := by
    rwa [neg_mul, ← mul_neg]
  exact ⟨-scaledCommSharpRightWitness, isDrazinInverseOf_iff.mpr
    ⟨(Commute.refl _).neg_right, by rw [hsq', one_mul], by
      rw [pow_one, hsq, one_mul]⟩⟩

/-- Anticommutation witness $a b' = (-1) \cdot b' a$ for `scaledCommLeftWitness` and
`scaledCommSharpRightWitness`. -/
theorem scaledCommLeftWitness_mul_sharpRight :
    scaledCommLeftWitness * scaledCommSharpRightWitness =
      (-1 : ℂ) • (scaledCommSharpRightWitness * scaledCommLeftWitness) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Sharpness witness: even though `scaledCommLeftWitness` and `scaledCommSharpRightWitness` are
both group invertible and anticommute, their sum is nonzero nilpotent and not group invertible. -/
theorem not_isGroupInvertible_scaledCommWitness_add_sharp :
    ¬ IsGroupInvertible (scaledCommLeftWitness + scaledCommSharpRightWitness) := by
  have hsq : (scaledCommLeftWitness + scaledCommSharpRightWitness) ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Complex.I_mul_I]
  have hne : scaledCommLeftWitness + scaledCommSharpRightWitness ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp at h01
  intro h
  rcases (isGroupInvertible_iff_exists_sq_mul_and_mul_sq.mp h).1 with ⟨U, hU⟩
  rw [hsq, Matrix.zero_mul] at hU
  exact hne hU

/-- Non-diagonal idempotent $p = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ in
$M_2(\mathbb{C})$. -/
@[expose] noncomputable def peirceWitnessIdem : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Definitional unfolding of `Matrix.peirceWitnessIdem`. -/
theorem peirceWitnessIdem_def :
    peirceWitnessIdem = Matrix.of fun (i _ : Fin 2) ↦ if i = 0 then 1 else 0 := rfl

/-- Entry evaluation of `Matrix.peirceWitnessIdem`. -/
@[simp, grind =] theorem peirceWitnessIdem_apply (i j : Fin 2) :
    peirceWitnessIdem i j = if i = 0 then 1 else 0 := rfl

/-- Matrix $x = \begin{pmatrix} 2 & -1 \\ 0 & 3 \end{pmatrix}$ in $M_2(\mathbb{C})$ commuting with
`peirceWitnessIdem`. -/
@[expose] noncomputable def peirceWitnessElem : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else -1) else (if j = 0 then 0 else 3)

/-- Definitional unfolding of `Matrix.peirceWitnessElem`. -/
theorem peirceWitnessElem_def :
    peirceWitnessElem =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 2 else -1) else (if j = 0 then 0 else 3) := rfl

/-- Entry evaluation of `Matrix.peirceWitnessElem`. -/
@[simp, grind =] theorem peirceWitnessElem_apply (i j : Fin 2) :
    peirceWitnessElem i j =
      if i = 0 then (if j = 0 then 2 else -1) else (if j = 0 then 0 else 3) := rfl

/-- `peirceWitnessIdem` is idempotent. -/
theorem isIdempotentElem_peirceWitnessIdem : IsIdempotentElem peirceWitnessIdem := by
  rw [IsIdempotentElem]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- `peirceWitnessIdem` commutes with `peirceWitnessElem`. -/
theorem commute_peirceWitness : Commute peirceWitnessIdem peirceWitnessElem := by
  rw [Commute, SemiconjBy]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; ring

private lemma peirceWitness_corner_left :
    peirceWitnessIdem * peirceWitnessElem * peirceWitnessIdem = (2 : ℂ) • peirceWitnessIdem := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma peirceWitness_corner_right :
    (1 - peirceWitnessIdem) * peirceWitnessElem * (1 - peirceWitnessIdem) =
      (3 : ℂ) • (1 - peirceWitnessIdem) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Both Peirce corners of `peirceWitnessElem` along `peirceWitnessIdem` are group invertible, hence
`peirceWitnessElem` is group invertible by `isGroupInvertible_iff_peirce_mul`. -/
theorem isGroupInvertible_peirceWitnessElem : IsGroupInvertible peirceWitnessElem := by
  refine (isGroupInvertible_iff_peirce_mul isIdempotentElem_peirceWitnessIdem
    commute_peirceWitness).mpr ⟨?_, ?_⟩
  · rw [peirceWitness_corner_left]
    exact (isGroupInvertible_smul_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
      isIdempotentElem_peirceWitnessIdem.isGroupInvertible
  · rw [peirceWitness_corner_right]
    exact (isGroupInvertible_smul_iff (by norm_num : (3 : ℂ) ≠ 0)).mpr
      isIdempotentElem_peirceWitnessIdem.one_sub.isGroupInvertible

/-- Explicit `drazinInverse` of `peirceWitnessElem` computed via `drazinInverse_eq_peirce_add`. -/
theorem drazinInverse_peirceWitnessElem :
    drazinInverse peirceWitnessElem =
      (1 / 2 : ℂ) • peirceWitnessIdem + (1 / 3 : ℂ) • (1 - peirceWitnessIdem) := by
  rw [drazinInverse_eq_peirce_add isIdempotentElem_peirceWitnessIdem commute_peirceWitness
      isGroupInvertible_peirceWitnessElem,
    peirceWitness_corner_left, peirceWitness_corner_right,
    drazinInverse_smul (by norm_num : (2 : ℂ) ≠ 0),
    drazinInverse_smul (by norm_num : (3 : ℂ) ≠ 0),
    isIdempotentElem_peirceWitnessIdem.drazinInverse_eq_self,
    isIdempotentElem_peirceWitnessIdem.one_sub.drazinInverse_eq_self]
  norm_num

end Matrix

end PaperLib

module

public import PaperLib.Algebra.NonAssociative.BiHomTrialgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# BiHom-Associative Algebras, Tridendriform Algebras, Operators, and Coordinates

Reusable theory of BiHom-tridendriform algebras, Rota–Baxter and averaging operators, total
multiplication defects of BiHom-associative trialgebras, and finite-dimensional coordinate
structure constants under `GL_n(R)`, built on `BiHomAlgebra` from
`PaperLib.Algebra.NonAssociative.BiHomAlgebra.Basic` and `PaperLib.BiHomTrialgebra`.

## Main definitions

- `PaperLib.BiHomTrialgebra.totalMul`, `PaperLib.BiHomTrialgebra.IsTotalBiHomAssociative`,
  `PaperLib.BiHomTrialgebra.toBiHomAlgebra`: total product `x * y = x ⊣ y + x ⊢ y + x ⊥ y`
  and the induced `BiHomAlgebra`.
- `PaperLib.BiHomTridendriform`: BiHom-tridendriform algebras `(A, ≺, ≻, ·, α, β)`.
- `PaperLib.BiHomAlgebra.RotaBaxterOp`, `PaperLib.BiHomAlgebra.RotaBaxterOp.toBiHomTridendriform`:
  weight-`λ` Rota–Baxter operators on BiHom-algebras and their induced BiHom-tridendriform
  structures.
- `PaperLib.BiHomRotaBaxterOp`, `PaperLib.BiHomTrialgebra.IsAveragingOp`: Rota–Baxter and
  averaging operators on BiHom-associative trialgebras.
- `PaperLib.BiHomTrialgebraStruct`, `PaperLib.BiHomTrialgebraStruct.IsBiHomTrialgebra`,
  `PaperLib.BiHomTrialgebraStruct.toBiHomTrialgebra`,
  `PaperLib.BiHomTrialgebraStruct.conjAction`, `PaperLib.BiHomTrialgebraStruct.conjActionEquiv`,
  `PaperLib.BiHomTrialgebraStruct.mapRingHom`, `PaperLib.BiHomTrialgebraStruct.ofLists`:
  coordinate structure constants on `Fin n → R`, base change, and `GL_n(R)` conjugation action.

## Main results

- `PaperLib.BiHomTrialgebra.totalAssociator_eq`: exact BiHom-associator defect
  `(x * y) * β(z) - α(x) * (y * z) = 2 • (α(x) ⊢ (y ⊢ z) - α(x) ⊣ (y ⊣ z))`.
- `PaperLib.BiHomTrialgebra.isTotalBiHomAssociative_iff`,
  `PaperLib.BiHomTrialgebra.isTotalBiHomAssociative_of_eq`,
  `PaperLib.BiHomTrialgebra.isBiHomAssociative_toBiHomAlgebra_iff`: characterization of
  BiHom-associativity of the total multiplication.
- `PaperLib.BiHomAlgebra.RotaBaxterOp.isBiHomTrialgebra_iff`: cross-equalization criterion for a
  Rota–Baxter-induced BiHom-tridendriform algebra to form a BiHom-associative trialgebra.
- `PaperLib.BiHomTrialgebraStruct.isomorphic_iff_nonempty_equiv`,
  `PaperLib.BiHomTrialgebraStruct.IsBiHomTrialgebra.mapRingHom`: orbit–isomorphism
  correspondence under `GL_n(R)` and preservation under base change.

## References

- J.-L. Loday and M. Ronco, *Trialgebras and families of polytopes*, Contemp. Math. 346 (2004),
  369–398, DOI `10.1090/conm/346/06296`.
- E. Burgunder and M. Ronco, *Tridendriform structure on combinatorial Hopf algebras*, J. Algebra
  324 (2010), 2860–2883, DOI `10.1016/j.jalgebra.2010.07.010`.
- C. Bai, L. Guo, and X. Ni, *Relative Rota–Baxter operators and tridendriform algebras*,
  J. Algebra Appl. 12 (2013), 1350027, DOI `10.1142/s0219498813500278`.
- J. Pei and L. Guo, *Averaging algebras, Schröder numbers, rooted trees and operads*,
  J. Algebraic Combin. 42 (2014), 73–109, DOI `10.1007/s10801-014-0574-x`.
- L. Liu, A. Makhlouf, C. Menini, and F. Panaite, *Rota–Baxter operators on BiHom-associative
  algebras and related structures*, Colloq. Math. 161 (2020), 263–294,
  DOI `10.4064/cm7877-5-2019`.
-/

public section

open scoped Matrix

universe u v w

namespace PaperLib

/-! ### 1. Total Multiplication and Bridge to BiHom-Algebras -/

namespace BiHomTrialgebra

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- Total multiplication `x * y = x ⊣ y + x ⊢ y + x ⊥ y` of a BiHom-associative trialgebra. -/
def totalMul (T : BiHomTrialgebra R A) : A →ₗ[R] A →ₗ[R] A :=
  T.dashv + T.vdash + T.bot

theorem totalMul_def (T : BiHomTrialgebra R A) :
    T.totalMul = T.dashv + T.vdash + T.bot := by
  rfl

@[simp, grind =]
theorem totalMul_apply (T : BiHomTrialgebra R A) (x y : A) :
    T.totalMul x y = T.dashv x y + T.vdash x y + T.bot x y := by
  rfl

/-- Exact BiHom-associator formula for the total product of any BiHom-associative trialgebra:
`(x * y) * β(z) - α(x) * (y * z) = 2 • (α(x) ⊢ (y ⊢ z) - α(x) ⊣ (y ⊣ z))`. -/
theorem totalAssociator_eq (T : BiHomTrialgebra R A) (x y z : A) :
    T.totalMul (T.totalMul x y) (T.beta z) - T.totalMul (T.alpha x) (T.totalMul y z) =
      (2 : ℕ) • (T.vdash (T.alpha x) (T.vdash y z) - T.dashv (T.alpha x) (T.dashv y z)) := by
  simp only [totalMul_apply, LinearMap.add_apply, map_add, two_nsmul]
  rw [T.dashv_dashv x y z, T.vdash_dashv x y z, T.bot_dashv x y z,
    T.dashv_vdash_vdash x y z, T.vdash_vdash x y z, T.bot_vdash x y z,
    T.dashv_bot_vdash x y z, T.vdash_bot x y z, T.bot_bot x y z,
    ← T.dashv_vdash x y z, ← T.dashv_bot x y z, T.dashv_dashv x y z]
  abel

/-- Predicate stating that `T.totalMul` is BiHom-associative. -/
def IsTotalBiHomAssociative (T : BiHomTrialgebra R A) : Prop :=
  ∀ x y z : A, T.totalMul (T.totalMul x y) (T.beta z) = T.totalMul (T.alpha x) (T.totalMul y z)

@[grind =]
theorem isTotalBiHomAssociative_iff (T : BiHomTrialgebra R A) :
    T.IsTotalBiHomAssociative ↔
      ∀ x y z : A,
        (2 : ℕ) • (T.vdash (T.alpha x) (T.vdash y z) - T.dashv (T.alpha x) (T.dashv y z)) = 0 := by
  refine forall₃_congr fun x y z ↦ ?_
  rw [← sub_eq_zero, T.totalAssociator_eq x y z]

/-- Sufficient criterion for total BiHom-associativity: `α(x) ⊢ (y ⊢ z) = α(x) ⊣ (y ⊣ z)`
for all `x, y, z : A`. -/
theorem isTotalBiHomAssociative_of_eq (T : BiHomTrialgebra R A)
    (h : ∀ x y z : A, T.vdash (T.alpha x) (T.vdash y z) = T.dashv (T.alpha x) (T.dashv y z)) :
    T.IsTotalBiHomAssociative := by
  rw [T.isTotalBiHomAssociative_iff]
  intro x y z
  rw [h x y z, sub_self, smul_zero]

/-- View a `BiHomTrialgebra` with total multiplication as a `BiHomAlgebra`. -/
def toBiHomAlgebra (T : BiHomTrialgebra R A) : BiHomAlgebra R A where
  toBiHomModule := T.toBiHomModule
  mul := T.totalMul

@[simp, grind =]
theorem toBiHomAlgebra_mul (T : BiHomTrialgebra R A) :
    T.toBiHomAlgebra.mul = T.totalMul := by
  rfl

/-- Formula for the `BiHomAlgebra.biHomAssociator` of `T.toBiHomAlgebra`. -/
theorem toBiHomAlgebra_biHomAssociator (T : BiHomTrialgebra R A) (x y z : A) :
    T.toBiHomAlgebra.biHomAssociator x y z =
      (2 : ℕ) • (T.vdash (T.alpha x) (T.vdash y z) - T.dashv (T.alpha x) (T.dashv y z)) := by
  simpa [BiHomAlgebra.biHomAssociator_def, toBiHomAlgebra, alpha_def, beta_def] using
    T.totalAssociator_eq x y z

theorem isBiHomAssociative_toBiHomAlgebra_iff (T : BiHomTrialgebra R A) :
    T.toBiHomAlgebra.IsBiHomAssociative ↔ T.IsTotalBiHomAssociative := by
  rw [BiHomAlgebra.isBiHomAssociative_iff]
  refine forall₃_congr fun x y z ↦ ?_
  simp [BiHomAlgebra.biHomAssociator_def, toBiHomAlgebra, alpha_def, beta_def, sub_eq_zero]

end BiHomTrialgebra


/-! ### 2. BiHom-Tridendriform Algebras, Rota–Baxter Operators, and Averaging Operators -/

section Operators

/-- A *BiHom-tridendriform algebra* over a commutative ring `R` is a BiHom-module `(A, α, β)`
with commuting structure maps and three `R`-bilinear products `(prec, succ, dot)` obeying the seven
BiHom-twisted Loday–Ronco tridendriform identities. -/
@[ext]
structure BiHomTridendriform (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A]
    extends BiHomModule R A where
  /-- Left product `≺`. -/
  prec : A →ₗ[R] A →ₗ[R] A
  /-- Right product `≻`. -/
  succ : A →ₗ[R] A →ₗ[R] A
  /-- Middle product `·`. -/
  dot : A →ₗ[R] A →ₗ[R] A
  /-- `(x ≺ y) ≺ β(z) = α(x) ≺ (y ≺ z + y ≻ z + y · z)`. -/
  prec_prec' : ∀ x y z : A,
    prec (prec x y) (rightTwist z) = prec (leftTwist x) (prec y z + succ y z + dot y z)
  /-- `(x ≻ y) ≺ β(z) = α(x) ≻ (y ≺ z)`. -/
  prec_succ' : ∀ x y z : A, prec (succ x y) (rightTwist z) = succ (leftTwist x) (prec y z)
  /-- `α(x) ≻ (y ≻ z) = (x ≺ y + x ≻ y + x · y) ≻ β(z)`. -/
  succ_succ' : ∀ x y z : A,
    succ (leftTwist x) (succ y z) = succ (prec x y + succ x y + dot x y) (rightTwist z)
  /-- `(x ≻ y) · β(z) = α(x) ≻ (y · z)`. -/
  dot_succ' : ∀ x y z : A, dot (succ x y) (rightTwist z) = succ (leftTwist x) (dot y z)
  /-- `(x ≺ y) · β(z) = α(x) · (y ≻ z)`. -/
  dot_prec' : ∀ x y z : A, dot (prec x y) (rightTwist z) = dot (leftTwist x) (succ y z)
  /-- `(x · y) ≺ β(z) = α(x) · (y ≺ z)`. -/
  prec_dot' : ∀ x y z : A, prec (dot x y) (rightTwist z) = dot (leftTwist x) (prec y z)
  /-- `(x · y) · β(z) = α(x) · (y · z)`. -/
  dot_dot' : ∀ x y z : A, dot (dot x y) (rightTwist z) = dot (leftTwist x) (dot y z)

namespace BiHomAlgebra

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- A *Rota–Baxter operator of weight `λ`* on a BiHom-algebra `(B, *, α, β)` is an
`R`-linear map `P` commuting with `α` and `β` such that
`P(x) * P(y) = P(P(x) * y + x * P(y) + λ • (x * y))`. -/
@[ext]
structure RotaBaxterOp (B : BiHomAlgebra R A) (weight : R) where
  /-- Underlying `R`-linear operator. -/
  toLinearMap : A →ₗ[R] A
  /-- Commutation with `α`. -/
  comm_leftTwist' : ∀ x : A, B.leftTwist (toLinearMap x) = toLinearMap (B.leftTwist x)
  /-- Commutation with `β`. -/
  comm_rightTwist' : ∀ x : A, B.rightTwist (toLinearMap x) = toLinearMap (B.rightTwist x)
  /-- Weighted Rota–Baxter identity. -/
  rota_baxter' : ∀ x y : A,
    B.mul (toLinearMap x) (toLinearMap y) =
      toLinearMap (B.mul (toLinearMap x) y + B.mul x (toLinearMap y) + weight • B.mul x y)

namespace RotaBaxterOp

instance {B : BiHomAlgebra R A} {lam : R} : FunLike (RotaBaxterOp B lam) A A where
  coe P := P.toLinearMap
  coe_injective P Q h := by
    cases P; cases Q
    congr
    exact DFunLike.coe_injective h

@[simp, grind =]
theorem coe_toLinearMap {B : BiHomAlgebra R A} {lam : R} (P : RotaBaxterOp B lam) (x : A) :
    P.toLinearMap x = P x := by
  rfl

@[simp, grind =]
theorem comm_leftTwist {B : BiHomAlgebra R A} {lam : R} (P : RotaBaxterOp B lam) (x : A) :
    B.leftTwist (P x) = P (B.leftTwist x) :=
  P.comm_leftTwist' x

@[simp, grind =]
theorem comm_rightTwist {B : BiHomAlgebra R A} {lam : R} (P : RotaBaxterOp B lam) (x : A) :
    B.rightTwist (P x) = P (B.rightTwist x) :=
  P.comm_rightTwist' x

theorem rota_baxter {B : BiHomAlgebra R A} {lam : R} (P : RotaBaxterOp B lam) (x y : A) :
    B.mul (P x) (P y) = P (B.mul (P x) y + B.mul x (P y) + lam • B.mul x y) :=
  P.rota_baxter' x y

/-- The BiHom-tridendriform algebra induced by a weight-`λ` Rota–Baxter operator `P` on a
BiHom-associative BiHom-algebra `(B, *, α, β)`: `x ≺ y = x * P(y)`, `x ≻ y = P(x) * y`,
`x · y = λ • (x * y)`. -/
def toBiHomTridendriform {B : BiHomAlgebra R A} [B.IsBiHomAssociative] {lam : R}
    (P : RotaBaxterOp B lam) :
    BiHomTridendriform R A where
  toBiHomModule := B.toBiHomModule
  prec := (B.mul.flip.comp P.toLinearMap).flip
  succ := B.mul.comp P.toLinearMap
  dot := lam • B.mul
  prec_prec' x y z := by
    change B.mul (B.mul x (P y)) (P (B.rightTwist z)) =
      B.mul (B.leftTwist x) (P (B.mul y (P z) + B.mul (P y) z + lam • B.mul y z))
    rw [← P.comm_rightTwist z, BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist,
      P.rota_baxter y z, add_comm (B.mul (P y) z), add_assoc]
  prec_succ' x y z := by
    change B.mul (B.mul (P x) y) (P (B.rightTwist z)) = B.mul (P (B.leftTwist x)) (B.mul y (P z))
    rw [← P.comm_rightTwist z, BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist,
      P.comm_leftTwist x]
  succ_succ' x y z := by
    change B.mul (P (B.leftTwist x)) (B.mul (P y) z) =
      B.mul (P (B.mul x (P y) + B.mul (P x) y + lam • B.mul x y)) (B.rightTwist z)
    rw [← P.comm_leftTwist x, ← BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist,
      P.rota_baxter x y, add_comm (B.mul (P x) y), add_assoc]
  dot_succ' x y z := by
    change lam • B.mul (B.mul (P x) y) (B.rightTwist z) =
      B.mul (P (B.leftTwist x)) (lam • B.mul y z)
    rw [← P.comm_leftTwist x, BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist, map_smul]
  dot_prec' x y z := by
    change lam • B.mul (B.mul x (P y)) (B.rightTwist z) =
      lam • B.mul (B.leftTwist x) (B.mul (P y) z)
    rw [BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist]
  prec_dot' x y z := by
    change B.mul (lam • B.mul x y) (P (B.rightTwist z)) =
      lam • B.mul (B.leftTwist x) (B.mul y (P z))
    rw [← P.comm_rightTwist z, map_smul, LinearMap.smul_apply,
      BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist]
  dot_dot' x y z := by
    change lam • B.mul (lam • B.mul x y) (B.rightTwist z) =
      lam • B.mul (B.leftTwist x) (lam • B.mul y z)
    rw [map_smul, LinearMap.smul_apply, map_smul,
      BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist]

@[simp, grind =]
theorem toBiHomTridendriform_prec_apply {B : BiHomAlgebra R A} [B.IsBiHomAssociative] {lam : R}
    (P : RotaBaxterOp B lam) (x y : A) :
    P.toBiHomTridendriform.prec x y = B.mul x (P y) := by
  rfl

@[simp, grind =]
theorem toBiHomTridendriform_succ_apply {B : BiHomAlgebra R A} [B.IsBiHomAssociative] {lam : R}
    (P : RotaBaxterOp B lam) (x y : A) :
    P.toBiHomTridendriform.succ x y = B.mul (P x) y := by
  rfl

@[simp, grind =]
theorem toBiHomTridendriform_dot_apply {B : BiHomAlgebra R A} [B.IsBiHomAssociative] {lam : R}
    (P : RotaBaxterOp B lam) (x y : A) :
    P.toBiHomTridendriform.dot x y = lam • B.mul x y := by
  rfl

/-- Necessary and sufficient cross-equalization criterion for the Rota–Baxter induced triple
`(x * P(y), P(x) * y, λ • (x * y))` to satisfy the eleven `BiHomTrialgebra` axioms. -/
theorem isBiHomTrialgebra_iff {B : BiHomAlgebra R A} [B.IsBiHomAssociative] {lam : R}
    (P : RotaBaxterOp B lam) :
    (∀ x y z : A,
      B.mul (B.leftTwist x) (P (B.mul y (P z))) = B.mul (B.leftTwist x) (B.mul (P y) (P z)) ∧
      B.mul (B.leftTwist x) (P (B.mul (P y) z)) = B.mul (B.leftTwist x) (B.mul (P y) (P z)) ∧
      lam • B.mul (B.leftTwist x) (P (B.mul y z)) = B.mul (B.leftTwist x) (B.mul (P y) (P z)) ∧
      B.mul (P (B.mul x (P y))) (B.rightTwist z) = B.mul (B.mul (P x) (P y)) (B.rightTwist z) ∧
      B.mul (P (B.mul (P x) y)) (B.rightTwist z) = B.mul (B.mul (P x) (P y)) (B.rightTwist z) ∧
      lam • B.mul (P (B.mul x y)) (B.rightTwist z) =
        B.mul (B.mul (P x) (P y)) (B.rightTwist z)) ↔
      ∃ T : BiHomTrialgebra R A,
        T.toBiHomModule = B.toBiHomModule ∧
        (∀ x y : A, T.dashv x y = B.mul x (P y)) ∧
        (∀ x y : A, T.vdash x y = B.mul (P x) y) ∧
        (∀ x y : A, T.bot x y = lam • B.mul x y) := by
  constructor
  · intro h
    refine ⟨
      { toBiHomModule := B.toBiHomModule
        dashv := (B.mul.flip.comp P.toLinearMap).flip
        vdash := B.mul.comp P.toLinearMap
        bot := lam • B.mul
        dashv_dashv' := fun x y z ↦ by
          change B.mul (B.mul x (P y)) (P (B.rightTwist z)) =
            B.mul (B.leftTwist x) (P (B.mul y (P z)))
          rw [← P.comm_rightTwist z, BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist,
            (h x y z).1]
        dashv_vdash' := fun x y z ↦ by
          change B.mul (B.mul x (P y)) (P (B.rightTwist z)) =
            B.mul (B.leftTwist x) (P (B.mul (P y) z))
          rw [← P.comm_rightTwist z, BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist,
            (h x y z).2.1]
        dashv_bot' := fun x y z ↦ by
          change B.mul (B.mul x (P y)) (P (B.rightTwist z)) =
            B.mul (B.leftTwist x) (P (lam • B.mul y z))
          have hsmul : P (lam • B.mul y z) = lam • P (B.mul y z) := P.toLinearMap.map_smul _ _
          rw [← P.comm_rightTwist z, BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist,
            hsmul, map_smul, (h x y z).2.2.1]
        vdash_dashv' := fun x y z ↦ P.toBiHomTridendriform.prec_succ' x y z
        dashv_vdash_vdash' := fun x y z ↦ by
          change B.mul (P (B.mul x (P y))) (B.rightTwist z) =
            B.mul (P (B.leftTwist x)) (B.mul (P y) z)
          rw [(h x y z).2.2.2.1, ← P.comm_leftTwist x,
            BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist]
        bot_vdash' := fun x y z ↦ by
          change B.mul (P (lam • B.mul x y)) (B.rightTwist z) =
            B.mul (P (B.leftTwist x)) (B.mul (P y) z)
          have hsmul : P (lam • B.mul x y) = lam • P (B.mul x y) := P.toLinearMap.map_smul _ _
          rw [hsmul, map_smul, LinearMap.smul_apply, (h x y z).2.2.2.2.2,
            ← P.comm_leftTwist x, BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist]
        vdash_vdash' := fun x y z ↦ by
          change B.mul (P (B.mul (P x) y)) (B.rightTwist z) =
            B.mul (P (B.leftTwist x)) (B.mul (P y) z)
          rw [(h x y z).2.2.2.2.1, ← P.comm_leftTwist x,
            BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist]
        bot_dashv' := fun x y z ↦ P.toBiHomTridendriform.prec_dot' x y z
        dashv_bot_vdash' := fun x y z ↦ P.toBiHomTridendriform.dot_prec' x y z
        vdash_bot' := fun x y z ↦ P.toBiHomTridendriform.dot_succ' x y z
        bot_bot' := fun x y z ↦ P.toBiHomTridendriform.dot_dot' x y z }, rfl, fun _ _ ↦ rfl,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · rintro ⟨T, hmod, hd, hv, hb⟩ x y z
    have hα : T.alpha = B.leftTwist := by
      rw [BiHomTrialgebra.alpha_def]
      exact congrArg BiHomModule.leftTwist hmod
    have hβ : T.beta = B.rightTwist := by
      rw [BiHomTrialgebra.beta_def]
      exact congrArg BiHomModule.rightTwist hmod
    have hd' (u v : A) : T.dashv u v = B.mul u (P v) := hd u v
    have hv' (u v : A) : T.vdash u v = B.mul (P u) v := hv u v
    have hb' (u v : A) : T.bot u v = lam • B.mul u v := hb u v
    have ha1 := T.dashv_dashv x y z
    have ha2 := T.dashv_vdash x y z
    have ha3 := T.dashv_bot x y z
    have ha4 := T.dashv_vdash_vdash x y z
    have ha5 := T.vdash_vdash x y z
    have ha6 := T.bot_vdash x y z
    have hsmul1 : P (lam • B.mul y z) = lam • P (B.mul y z) := P.toLinearMap.map_smul _ _
    simp only [hα, hβ, hd', hv', hb', ← P.comm_rightTwist z, hsmul1, map_smul,
      LinearMap.smul_apply] at ha1 ha2 ha3 ha4 ha5 ha6
    rw [BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist] at ha1 ha2 ha3
    rw [← P.comm_leftTwist x,
      ← BiHomAlgebra.IsBiHomAssociative.mul_mul_rightTwist] at ha4 ha5 ha6
    exact ⟨ha1.symm, ha2.symm, ha3.symm, ha4, ha5, ha6⟩

end RotaBaxterOp

end BiHomAlgebra

/-- A *Rota–Baxter operator of weight `λ`* on a BiHom-associative trialgebra `T` is an
`R`-linear map `P` commuting with `α` and `β` and satisfying the coupled Rota–Baxter identities
for the three operations `⊣`, `⊢`, and `⊥`. -/
@[ext]
structure BiHomRotaBaxterOp {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
    (T : BiHomTrialgebra R A) (weight : R) where
  /-- Underlying `R`-linear operator. -/
  toLinearMap : A →ₗ[R] A
  /-- Commutation with `α`. -/
  comm_alpha' : ∀ x : A, T.alpha (toLinearMap x) = toLinearMap (T.alpha x)
  /-- Commutation with `β`. -/
  comm_beta' : ∀ x : A, T.beta (toLinearMap x) = toLinearMap (T.beta x)
  /-- Cross-relation `P(x) ⊢ P(y) = P(P(x) ⊣ y + x ⊣ P(y) + λ(x ⊣ y))`. -/
  rb_vdash_dashv' : ∀ x y : A,
    T.vdash (toLinearMap x) (toLinearMap y) =
      toLinearMap (T.dashv (toLinearMap x) y + T.dashv x (toLinearMap y) + weight • T.dashv x y)
  /-- Cross-relation `P(x) ⊣ P(y) = P(P(x) ⊢ y + x ⊢ P(y) + λ(x ⊢ y))`. -/
  rb_dashv_vdash' : ∀ x y : A,
    T.dashv (toLinearMap x) (toLinearMap y) =
      toLinearMap (T.vdash (toLinearMap x) y + T.vdash x (toLinearMap y) + weight • T.vdash x y)
  /-- Relation `P(x) ⊥ P(y) = P(P(x) ⊥ y + x ⊥ P(y) + λ(x ⊥ y))`. -/
  rb_bot' : ∀ x y : A,
    T.bot (toLinearMap x) (toLinearMap y) =
      toLinearMap (T.bot (toLinearMap x) y + T.bot x (toLinearMap y) + weight • T.bot x y)

namespace BiHomTrialgebra

variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- An *averaging operator* on a BiHom-associative trialgebra `T` is an `R`-linear map `P`
commuting with `α` and `β` such that `P(P(x) • y) = P(x) • P(y) = P(x • P(y))` for
`• ∈ {⊣, ⊢, ⊥}`. -/
def IsAveragingOp (T : BiHomTrialgebra R A) (P : A →ₗ[R] A) : Prop :=
  (∀ x : A, T.alpha (P x) = P (T.alpha x)) ∧
  (∀ x : A, T.beta (P x) = P (T.beta x)) ∧
  (∀ x y : A, P (T.dashv (P x) y) = T.dashv (P x) (P y) ∧
    T.dashv (P x) (P y) = P (T.dashv x (P y))) ∧
  (∀ x y : A, P (T.vdash (P x) y) = T.vdash (P x) (P y) ∧
    T.vdash (P x) (P y) = P (T.vdash x (P y))) ∧
  (∀ x y : A, P (T.bot (P x) y) = T.bot (P x) (P y) ∧
    T.bot (P x) (P y) = P (T.bot x (P y)))

@[grind =]
theorem isAveragingOp_iff (T : BiHomTrialgebra R A) (P : A →ₗ[R] A) :
    T.IsAveragingOp P ↔
      (∀ x : A, T.alpha (P x) = P (T.alpha x)) ∧
      (∀ x : A, T.beta (P x) = P (T.beta x)) ∧
      (∀ x y : A, P (T.dashv (P x) y) = T.dashv (P x) (P y) ∧
        T.dashv (P x) (P y) = P (T.dashv x (P y))) ∧
      (∀ x y : A, P (T.vdash (P x) y) = T.vdash (P x) (P y) ∧
        T.vdash (P x) (P y) = P (T.vdash x (P y))) ∧
      (∀ x y : A, P (T.bot (P x) y) = T.bot (P x) (P y) ∧
        T.bot (P x) (P y) = P (T.bot x (P y))) := by
  rfl

end BiHomTrialgebra

end Operators

/-! ### 3. Finite-Dimensional Coordinate Structure Constants and `GL_n(R)` Action -/

section Coordinates

/-- Coordinate structure-constant tensor for an `n`-dimensional BiHom-associative trialgebra over
`R` with basis `e_i`, storing `(γ_{ij}^k, δ_{ij}^k, ξ_{ij}^k)` for `(⊣, ⊢, ⊥)` and matrices
`a_{k i}` for `α(e_i) = ∑ k, a_{k i} e_k` and `b_{k i}` for `β(e_i) = ∑ k, b_{k i} e_k`. -/
@[ext]
structure BiHomTrialgebraStruct (R : Type u) (n : ℕ) where
  /-- Structure constants `γ_{ij}^k` for `⊣`. -/
  dashvConst : Fin n → Fin n → Fin n → R
  /-- Structure constants `δ_{ij}^k` for `⊢`. -/
  vdashConst : Fin n → Fin n → Fin n → R
  /-- Structure constants `ξ_{ij}^k` for `⊥`. -/
  botConst : Fin n → Fin n → Fin n → R
  /-- Matrix entries `a_{k i}` of `α(e_i) = ∑ k, a_{k i} e_k`. -/
  alphaMat : Matrix (Fin n) (Fin n) R
  /-- Matrix entries `b_{k i}` of `β(e_i) = ∑ k, b_{k i} e_k`. -/
  betaMat : Matrix (Fin n) (Fin n) R

namespace BiHomTrialgebraStruct

section CommRingStruct

variable {R : Type u} [CommRing R] {n : ℕ}

/-- Bilinear operation on `Fin n → R` defined by structure constants `c`. -/
def bilinOfConst (c : Fin n → Fin n → Fin n → R) :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) :=
  LinearMap.mk₂ R (fun x y k ↦ ∑ i : Fin n, ∑ j : Fin n, x i * y j * c i j k)
    (fun _ _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_assoc, Finset.mul_sum])

@[simp, grind =]
theorem bilinOfConst_apply (c : Fin n → Fin n → Fin n → R) (x y : Fin n → R) (k : Fin n) :
    bilinOfConst c x y k = ∑ i : Fin n, ∑ j : Fin n, x i * y j * c i j k := by
  rfl

/-- Evaluation of `bilinOfConst c` on standard basis vectors `Pi.single i 1` and `Pi.single j 1`. -/
theorem bilinOfConst_single_single (c : Fin n → Fin n → Fin n → R) (i j k : Fin n) :
    bilinOfConst c (Pi.single i 1) (Pi.single j 1) k = c i j k := by
  simp [bilinOfConst_apply, Pi.single_apply, ite_mul]

/-- The `11`-axiom coordinate system characterizing when `S : BiHomTrialgebraStruct R n`
defines a valid `BiHomTrialgebra R (Fin n → R)`. -/
class IsBiHomTrialgebra (S : BiHomTrialgebraStruct R n) : Prop where
  /-- Commutation of the structure matrices: `A * B = B * A`. -/
  comm_alpha_beta : S.alphaMat * S.betaMat = S.betaMat * S.alphaMat
  /-- The eleven Loday-type BiHom-associative trialgebra coordinate identities. -/
  axioms : ∀ i j k r : Fin n,
    (∑ p : Fin n, ∑ q : Fin n, S.dashvConst i j p * S.betaMat q k * S.dashvConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n, S.alphaMat p i * S.dashvConst j k q * S.dashvConst p q r) ∧
    (∑ p : Fin n, ∑ q : Fin n, S.dashvConst i j p * S.betaMat q k * S.dashvConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n, S.alphaMat p i * S.vdashConst j k q * S.dashvConst p q r) ∧
    (∑ p : Fin n, ∑ q : Fin n, S.dashvConst i j p * S.betaMat q k * S.dashvConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n, S.alphaMat p i * S.botConst j k q * S.dashvConst p q r) ∧
    (∑ p : Fin n, ∑ q : Fin n, S.vdashConst i j p * S.betaMat q k * S.dashvConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n, S.alphaMat p i * S.dashvConst j k q * S.vdashConst p q r) ∧
    (∑ p : Fin n, ∑ q : Fin n, S.dashvConst i j p * S.betaMat q k * S.vdashConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n, S.alphaMat p i * S.vdashConst j k q * S.vdashConst p q r) ∧
    (∑ p : Fin n, ∑ q : Fin n, S.botConst i j p * S.betaMat q k * S.vdashConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n, S.alphaMat p i * S.vdashConst j k q * S.vdashConst p q r) ∧
    (∑ p : Fin n, ∑ q : Fin n, S.vdashConst i j p * S.betaMat q k * S.vdashConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n, S.alphaMat p i * S.vdashConst j k q * S.vdashConst p q r) ∧
    (∑ p : Fin n, ∑ q : Fin n, S.botConst i j p * S.betaMat q k * S.dashvConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n, S.alphaMat p i * S.dashvConst j k q * S.botConst p q r) ∧
    (∑ p : Fin n, ∑ q : Fin n, S.dashvConst i j p * S.betaMat q k * S.botConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n, S.alphaMat p i * S.vdashConst j k q * S.botConst p q r) ∧
    (∑ p : Fin n, ∑ q : Fin n, S.vdashConst i j p * S.betaMat q k * S.botConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n, S.alphaMat p i * S.botConst j k q * S.vdashConst p q r) ∧
    (∑ p : Fin n, ∑ q : Fin n, S.botConst i j p * S.betaMat q k * S.botConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n, S.alphaMat p i * S.botConst j k q * S.botConst p q r)

private lemma mulVec_single (M : Matrix (Fin n) (Fin n) R) (i k : Fin n) :
    M.mulVec (Pi.single i 1) k = M k i := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma eval_struct_axiom (S : BiHomTrialgebraStruct R n)
    {c₁ c₂ c₃ c₄ : Fin n → Fin n → Fin n → R}
    (hax : ∀ i j k r : Fin n,
      (∑ p : Fin n, ∑ q : Fin n, c₁ i j p * S.betaMat q k * c₃ p q r) =
        (∑ p : Fin n, ∑ q : Fin n, S.alphaMat p i * c₂ j k q * c₄ p q r))
    (x y z : Fin n → R) :
    bilinOfConst c₃ (bilinOfConst c₁ x y) (S.betaMat.mulVecLin z) =
      bilinOfConst c₄ (S.alphaMat.mulVecLin x) (bilinOfConst c₂ y z) := by
  have hpi (u : Fin n → R) : u = ∑ i : Fin n, u i • Pi.single (M := fun _ ↦ R) i 1 := by
    ext m; simp [Pi.single_apply]
  conv_lhs => rw [hpi x, hpi y, hpi z]
  conv_rhs => rw [hpi x, hpi y, hpi z]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : bilinOfConst c₃ (bilinOfConst c₁ (Pi.single i 1) (Pi.single j 1))
        (S.betaMat.mulVecLin (Pi.single k 1)) =
      bilinOfConst c₄ (S.alphaMat.mulVecLin (Pi.single i 1))
        (bilinOfConst c₂ (Pi.single j 1) (Pi.single k 1)) := by
    ext r
    simpa [bilinOfConst_apply, Pi.single_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct] using hax i j k r
  simp only [hb, smul_smul]

/-- Build a `BiHomTrialgebra R (Fin n → R)` from a valid coordinate structure `S`. -/
def toBiHomTrialgebra (S : BiHomTrialgebraStruct R n) (hS : S.IsBiHomTrialgebra) :
    BiHomTrialgebra R (Fin n → R) where
  leftTwist := S.alphaMat.mulVecLin
  rightTwist := S.betaMat.mulVecLin
  dashv := bilinOfConst S.dashvConst
  vdash := bilinOfConst S.vdashConst
  bot := bilinOfConst S.botConst
  comm_twist' x := by
    change S.alphaMat.mulVec (S.betaMat.mulVec x) = S.betaMat.mulVec (S.alphaMat.mulVec x)
    rw [Matrix.mulVec_mulVec, hS.comm_alpha_beta, ← Matrix.mulVec_mulVec]
  dashv_dashv' x y z := by
    exact eval_struct_axiom S (fun i j k r ↦ (hS.axioms i j k r).1) x y z
  dashv_vdash' x y z := by
    exact eval_struct_axiom S (fun i j k r ↦ (hS.axioms i j k r).2.1) x y z
  dashv_bot' x y z := by
    exact eval_struct_axiom S (fun i j k r ↦ (hS.axioms i j k r).2.2.1) x y z
  vdash_dashv' x y z := by
    exact eval_struct_axiom S (fun i j k r ↦ (hS.axioms i j k r).2.2.2.1) x y z
  dashv_vdash_vdash' x y z := by
    exact eval_struct_axiom S (fun i j k r ↦ (hS.axioms i j k r).2.2.2.2.1) x y z
  bot_vdash' x y z := by
    exact eval_struct_axiom S (fun i j k r ↦ (hS.axioms i j k r).2.2.2.2.2.1) x y z
  vdash_vdash' x y z := by
    exact eval_struct_axiom S (fun i j k r ↦ (hS.axioms i j k r).2.2.2.2.2.2.1) x y z
  bot_dashv' x y z := by
    exact eval_struct_axiom S (fun i j k r ↦ (hS.axioms i j k r).2.2.2.2.2.2.2.1) x y z
  dashv_bot_vdash' x y z := by
    exact eval_struct_axiom S (fun i j k r ↦ (hS.axioms i j k r).2.2.2.2.2.2.2.2.1) x y z
  vdash_bot' x y z := by
    exact eval_struct_axiom S (fun i j k r ↦ (hS.axioms i j k r).2.2.2.2.2.2.2.2.2.1) x y z
  bot_bot' x y z := by
    exact eval_struct_axiom S (fun i j k r ↦ (hS.axioms i j k r).2.2.2.2.2.2.2.2.2.2) x y z

@[simp, grind =]
theorem toBiHomTrialgebra_alpha (S : BiHomTrialgebraStruct R n) (hS : S.IsBiHomTrialgebra) :
    (S.toBiHomTrialgebra hS).alpha = S.alphaMat.mulVecLin := by
  rw [BiHomTrialgebra.alpha_def]
  rfl

@[simp, grind =]
theorem toBiHomTrialgebra_beta (S : BiHomTrialgebraStruct R n) (hS : S.IsBiHomTrialgebra) :
    (S.toBiHomTrialgebra hS).beta = S.betaMat.mulVecLin := by
  rw [BiHomTrialgebra.beta_def]
  rfl

@[simp, grind =]
theorem toBiHomTrialgebra_dashv (S : BiHomTrialgebraStruct R n) (hS : S.IsBiHomTrialgebra) :
    (S.toBiHomTrialgebra hS).dashv = bilinOfConst S.dashvConst := by
  rfl

@[simp, grind =]
theorem toBiHomTrialgebra_vdash (S : BiHomTrialgebraStruct R n) (hS : S.IsBiHomTrialgebra) :
    (S.toBiHomTrialgebra hS).vdash = bilinOfConst S.vdashConst := by
  rfl

@[simp, grind =]
theorem toBiHomTrialgebra_bot (S : BiHomTrialgebraStruct R n) (hS : S.IsBiHomTrialgebra) :
    (S.toBiHomTrialgebra hS).bot = bilinOfConst S.botConst := by
  rfl

/-- Left `GL_n(R)` transport-of-structure action on coordinate `BiHomTrialgebraStruct R n`:
conjugates `α, β` by `g` and pushes forward `(⊣, ⊢, ⊥)` along `g`. -/
def conjAction (g : Matrix.GeneralLinearGroup (Fin n) R) (S : BiHomTrialgebraStruct R n) :
    BiHomTrialgebraStruct R n where
  dashvConst i j k :=
    bilinOfConst S.dashvConst ((g⁻¹).val.mulVec (Pi.single i 1))
      ((g⁻¹).val.mulVec (Pi.single j 1)) |> fun v ↦ g.val.mulVec v k
  vdashConst i j k :=
    bilinOfConst S.vdashConst ((g⁻¹).val.mulVec (Pi.single i 1))
      ((g⁻¹).val.mulVec (Pi.single j 1)) |> fun v ↦ g.val.mulVec v k
  botConst i j k :=
    bilinOfConst S.botConst ((g⁻¹).val.mulVec (Pi.single i 1))
      ((g⁻¹).val.mulVec (Pi.single j 1)) |> fun v ↦ g.val.mulVec v k
  alphaMat := g.val * S.alphaMat * (g⁻¹).val
  betaMat := g.val * S.betaMat * (g⁻¹).val

private lemma bilin_conjAction (g : Matrix.GeneralLinearGroup (Fin n) R)
    (c : Fin n → Fin n → Fin n → R) (x y : Fin n → R) :
    bilinOfConst (fun i j k ↦ g.val.mulVec
        (bilinOfConst c ((g⁻¹).val.mulVec (Pi.single i 1)) ((g⁻¹).val.mulVec (Pi.single j 1))) k)
        x y =
      g.val.mulVec (bilinOfConst c ((g⁻¹).val.mulVec x) ((g⁻¹).val.mulVec y)) := by
  have hpi (u : Fin n → R) : u = ∑ i : Fin n, u i • Pi.single (M := fun _ ↦ R) i 1 := by
    ext m; simp [Pi.single_apply]
  conv_lhs => rw [hpi x, hpi y]
  conv_rhs => rw [hpi x, hpi y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Matrix.mulVec_sum,
    Matrix.mulVec_smul]
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bilinOfConst_single_single,
    Finset.mul_sum]

private lemma isBiHomTrialgebra_conjAction_aux (g : Matrix.GeneralLinearGroup (Fin n) R)
    {S : BiHomTrialgebraStruct R n} (hS : S.IsBiHomTrialgebra) :
    (conjAction g S).alphaMat * (conjAction g S).betaMat =
      (conjAction g S).betaMat * (conjAction g S).alphaMat ∧
    (∀ i j k r : Fin n,
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).dashvConst i j p * (conjAction g S).betaMat q k *
          (conjAction g S).dashvConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).alphaMat p i * (conjAction g S).dashvConst j k q *
          (conjAction g S).dashvConst p q r) ∧
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).dashvConst i j p * (conjAction g S).betaMat q k *
          (conjAction g S).dashvConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).alphaMat p i * (conjAction g S).vdashConst j k q *
          (conjAction g S).dashvConst p q r) ∧
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).dashvConst i j p * (conjAction g S).betaMat q k *
          (conjAction g S).dashvConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).alphaMat p i * (conjAction g S).botConst j k q *
          (conjAction g S).dashvConst p q r) ∧
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).vdashConst i j p * (conjAction g S).betaMat q k *
          (conjAction g S).dashvConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).alphaMat p i * (conjAction g S).dashvConst j k q *
          (conjAction g S).vdashConst p q r) ∧
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).dashvConst i j p * (conjAction g S).betaMat q k *
          (conjAction g S).vdashConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).alphaMat p i * (conjAction g S).vdashConst j k q *
          (conjAction g S).vdashConst p q r) ∧
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).botConst i j p * (conjAction g S).betaMat q k *
          (conjAction g S).vdashConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).alphaMat p i * (conjAction g S).vdashConst j k q *
          (conjAction g S).vdashConst p q r) ∧
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).vdashConst i j p * (conjAction g S).betaMat q k *
          (conjAction g S).vdashConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).alphaMat p i * (conjAction g S).vdashConst j k q *
          (conjAction g S).vdashConst p q r) ∧
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).botConst i j p * (conjAction g S).betaMat q k *
          (conjAction g S).dashvConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).alphaMat p i * (conjAction g S).dashvConst j k q *
          (conjAction g S).botConst p q r) ∧
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).dashvConst i j p * (conjAction g S).betaMat q k *
          (conjAction g S).botConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).alphaMat p i * (conjAction g S).vdashConst j k q *
          (conjAction g S).botConst p q r) ∧
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).vdashConst i j p * (conjAction g S).betaMat q k *
          (conjAction g S).botConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).alphaMat p i * (conjAction g S).botConst j k q *
          (conjAction g S).vdashConst p q r) ∧
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).botConst i j p * (conjAction g S).betaMat q k *
          (conjAction g S).botConst p q r) =
      (∑ p : Fin n, ∑ q : Fin n,
        (conjAction g S).alphaMat p i * (conjAction g S).botConst j k q *
          (conjAction g S).botConst p q r)) := by
  let e : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
    { toFun := fun v ↦ g.val.mulVec v
      invFun := fun v ↦ (g⁻¹).val.mulVec v
      left_inv := fun v ↦ by simp [Matrix.mulVec_mulVec]
      right_inv := fun v ↦ by simp [Matrix.mulVec_mulVec]
      map_add' := fun _ _ ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.mulVec_smul] }
  let T : BiHomTrialgebra R (Fin n → R) := (S.toBiHomTrialgebra hS).transport e
  have hα : (conjAction g S).alphaMat.mulVecLin = T.alpha := by
    refine LinearMap.ext fun x ↦ funext fun k ↦ ?_
    simp only [T, BiHomTrialgebra.transport_alpha_apply, toBiHomTrialgebra_alpha]
    change (g.val * S.alphaMat * (g⁻¹).val).mulVec x k =
      g.val.mulVec (S.alphaMat.mulVec ((g⁻¹).val.mulVec x)) k
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hβ : (conjAction g S).betaMat.mulVecLin = T.beta := by
    refine LinearMap.ext fun x ↦ funext fun k ↦ ?_
    simp only [T, BiHomTrialgebra.transport_beta_apply, toBiHomTrialgebra_beta]
    change (g.val * S.betaMat * (g⁻¹).val).mulVec x k =
      g.val.mulVec (S.betaMat.mulVec ((g⁻¹).val.mulVec x)) k
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hd : bilinOfConst (conjAction g S).dashvConst = T.dashv := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ funext fun k ↦ ?_
    simp only [T, BiHomTrialgebra.transport_dashv_apply, toBiHomTrialgebra_dashv]
    exact congrFun (bilin_conjAction g S.dashvConst x y) k
  have hv : bilinOfConst (conjAction g S).vdashConst = T.vdash := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ funext fun k ↦ ?_
    simp only [T, BiHomTrialgebra.transport_vdash_apply, toBiHomTrialgebra_vdash]
    exact congrFun (bilin_conjAction g S.vdashConst x y) k
  have hb : bilinOfConst (conjAction g S).botConst = T.bot := by
    refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ funext fun k ↦ ?_
    simp only [T, BiHomTrialgebra.transport_bot_apply, toBiHomTrialgebra_bot]
    exact congrFun (bilin_conjAction g S.botConst x y) k
  refine ⟨?_, fun i j k r ↦ ?_⟩
  · calc (conjAction g S).alphaMat * (conjAction g S).betaMat
        = g.val * S.alphaMat * ((g⁻¹).val * g.val) * S.betaMat * (g⁻¹).val := by
          simp only [conjAction, Matrix.mul_assoc]
      _ = g.val * (S.alphaMat * S.betaMat) * (g⁻¹).val := by simp [Matrix.mul_assoc]
      _ = g.val * (S.betaMat * S.alphaMat) * (g⁻¹).val := by rw [hS.comm_alpha_beta]
      _ = g.val * S.betaMat * ((g⁻¹).val * g.val) * S.alphaMat * (g⁻¹).val := by
          simp [Matrix.mul_assoc]
      _ = (conjAction g S).betaMat * (conjAction g S).alphaMat := by
          simp only [conjAction, Matrix.mul_assoc]
  · have hax {c₁ c₂ c₃ c₄ : Fin n → Fin n → Fin n → R}
        {tc₁ tc₂ tc₃ tc₄ : (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R)}
        (h1 : bilinOfConst c₁ = tc₁) (h2 : bilinOfConst c₂ = tc₂)
        (h3 : bilinOfConst c₃ = tc₃) (h4 : bilinOfConst c₄ = tc₄)
        (ht : tc₃ (tc₁ (Pi.single i 1) (Pi.single j 1)) (T.beta (Pi.single k 1)) =
          tc₄ (T.alpha (Pi.single i 1)) (tc₂ (Pi.single j 1) (Pi.single k 1))) :
        (∑ p : Fin n, ∑ q : Fin n,
            c₁ i j p * (conjAction g S).betaMat q k * c₃ p q r) =
          (∑ p : Fin n, ∑ q : Fin n,
            (conjAction g S).alphaMat p i * c₂ j k q * c₄ p q r) := by
      have h0 := congrFun ht r
      rw [← h1, ← h2, ← h3, ← h4, ← hα, ← hβ] at h0
      simpa [bilinOfConst_apply, Pi.single_apply, Matrix.mulVecLin_apply, mulVec_single] using h0
    refine ⟨hax hd hd hd hd (T.dashv_dashv _ _ _), hax hd hv hd hd (T.dashv_vdash _ _ _),
      hax hd hb hd hd (T.dashv_bot _ _ _), hax hv hd hd hv (T.vdash_dashv _ _ _),
      hax hd hv hv hv (T.dashv_vdash_vdash _ _ _), hax hb hv hv hv (T.bot_vdash _ _ _),
      hax hv hv hv hv (T.vdash_vdash _ _ _), hax hb hd hd hb (T.bot_dashv _ _ _),
      hax hd hv hb hb (T.dashv_bot_vdash _ _ _), hax hv hb hb hv (T.vdash_bot _ _ _),
      hax hb hb hb hb (T.bot_bot _ _ _)⟩

/-- Conjugation by `g ∈ GL_n(R)` preserves `IsBiHomTrialgebra`. -/
instance instIsBiHomTrialgebraConjAction (g : Matrix.GeneralLinearGroup (Fin n) R)
    (S : BiHomTrialgebraStruct R n) [hS : S.IsBiHomTrialgebra] :
    (conjAction g S).IsBiHomTrialgebra :=
  let h := isBiHomTrialgebra_conjAction_aux g hS
  ⟨h.1, h.2⟩

/-- The `GL_n(R)` conjugation isomorphism between `S.toBiHomTrialgebra` and
`(conjAction g S).toBiHomTrialgebra`. -/
def conjActionEquiv (g : Matrix.GeneralLinearGroup (Fin n) R) {S : BiHomTrialgebraStruct R n}
    (hS : S.IsBiHomTrialgebra) :
    BiHomTrialgebraEquiv (S.toBiHomTrialgebra hS)
      ((conjAction g S).toBiHomTrialgebra (instIsBiHomTrialgebraConjAction g S)) where
  toLinearEquiv :=
    { toFun := fun v ↦ g.val.mulVec v
      invFun := fun v ↦ (g⁻¹).val.mulVec v
      left_inv := fun v ↦ by simp [Matrix.mulVec_mulVec]
      right_inv := fun v ↦ by simp [Matrix.mulVec_mulVec]
      map_add' := fun _ _ ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.mulVec_smul] }
  map_leftTwist' x := by
    change g.val.mulVec (S.alphaMat.mulVec x) =
      (g.val * S.alphaMat * (g⁻¹).val).mulVec (g.val.mulVec x)
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  map_rightTwist' x := by
    change g.val.mulVec (S.betaMat.mulVec x) =
      (g.val * S.betaMat * (g⁻¹).val).mulVec (g.val.mulVec x)
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  map_dashv' x y := by
    change g.val.mulVec (bilinOfConst S.dashvConst x y) =
      bilinOfConst (conjAction g S).dashvConst (g.val.mulVec x) (g.val.mulVec y)
    rw [conjAction, bilin_conjAction]
    simp [Matrix.mulVec_mulVec]
  map_vdash' x y := by
    change g.val.mulVec (bilinOfConst S.vdashConst x y) =
      bilinOfConst (conjAction g S).vdashConst (g.val.mulVec x) (g.val.mulVec y)
    rw [conjAction, bilin_conjAction]
    simp [Matrix.mulVec_mulVec]
  map_bot' x y := by
    change g.val.mulVec (bilinOfConst S.botConst x y) =
      bilinOfConst (conjAction g S).botConst (g.val.mulVec x) (g.val.mulVec y)
    rw [conjAction, bilin_conjAction]
    simp [Matrix.mulVec_mulVec]

/-- Orbit equivalence of coordinate `BiHomTrialgebraStruct R n` matches `BiHomTrialgebraEquiv`
of the induced trialgebras. -/
theorem isomorphic_iff_nonempty_equiv {S₁ S₂ : BiHomTrialgebraStruct R n}
    (h₁ : S₁.IsBiHomTrialgebra) (h₂ : S₂.IsBiHomTrialgebra) :
    (∃ g : Matrix.GeneralLinearGroup (Fin n) R, conjAction g S₁ = S₂) ↔
      Nonempty (BiHomTrialgebraEquiv (S₁.toBiHomTrialgebra h₁) (S₂.toBiHomTrialgebra h₂)) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨conjActionEquiv g h₁⟩
  · rintro ⟨e⟩
    let gMat : Matrix (Fin n) (Fin n) R := LinearMap.toMatrix' e.toLinearEquiv.toLinearMap
    let gInv : Matrix (Fin n) (Fin n) R := LinearMap.toMatrix' e.toLinearEquiv.symm.toLinearMap
    let g : Matrix.GeneralLinearGroup (Fin n) R :=
      ⟨gMat, gInv,
        by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id],
        by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
          LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]⟩
    have hg (v : Fin n → R) : g.val.mulVec v = e v :=
      LinearMap.toMatrix'_mulVec e.toLinearEquiv.toLinearMap v
    have hgi (v : Fin n → R) : (g⁻¹).val.mulVec v = e.symm v :=
      (LinearMap.toMatrix'_mulVec e.toLinearEquiv.symm.toLinearMap v).trans
        (e.coe_toLinearEquiv_symm v)
    refine ⟨g, ?_⟩
    ext i j k
    · change g.val.mulVec (bilinOfConst S₁.dashvConst (g⁻¹.val.mulVec (Pi.single i 1))
          (g⁻¹.val.mulVec (Pi.single j 1))) k = S₂.dashvConst i j k
      rw [hg, hgi, hgi]
      have hm := congrFun (e.map_dashv (e.symm (Pi.single i 1)) (e.symm (Pi.single j 1))) k
      simpa [BiHomTrialgebraEquiv.apply_symm_apply, toBiHomTrialgebra_dashv,
        bilinOfConst_apply, Pi.single_apply] using hm
    · change g.val.mulVec (bilinOfConst S₁.vdashConst (g⁻¹.val.mulVec (Pi.single i 1))
          (g⁻¹.val.mulVec (Pi.single j 1))) k = S₂.vdashConst i j k
      rw [hg, hgi, hgi]
      have hm := congrFun (e.map_vdash (e.symm (Pi.single i 1)) (e.symm (Pi.single j 1))) k
      simpa [BiHomTrialgebraEquiv.apply_symm_apply, toBiHomTrialgebra_vdash,
        bilinOfConst_apply, Pi.single_apply] using hm
    · change g.val.mulVec (bilinOfConst S₁.botConst (g⁻¹.val.mulVec (Pi.single i 1))
          (g⁻¹.val.mulVec (Pi.single j 1))) k = S₂.botConst i j k
      rw [hg, hgi, hgi]
      have hm := congrFun (e.map_bot (e.symm (Pi.single i 1)) (e.symm (Pi.single j 1))) k
      simpa [BiHomTrialgebraEquiv.apply_symm_apply, toBiHomTrialgebra_bot,
        bilinOfConst_apply, Pi.single_apply] using hm
    · rw [← mulVec_single (conjAction g S₁).alphaMat j i]
      change (g.val * S₁.alphaMat * (g⁻¹).val).mulVec (Pi.single j 1) i = S₂.alphaMat i j
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg, hgi]
      have ha := congrFun (e.map_alpha (e.symm (Pi.single j 1))) i
      simpa [BiHomTrialgebraEquiv.apply_symm_apply, toBiHomTrialgebra_alpha,
        Matrix.mulVecLin_apply, mulVec_single] using ha
    · rw [← mulVec_single (conjAction g S₁).betaMat j i]
      change (g.val * S₁.betaMat * (g⁻¹).val).mulVec (Pi.single j 1) i = S₂.betaMat i j
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg, hgi]
      have hb := congrFun (e.map_beta (e.symm (Pi.single j 1))) i
      simpa [BiHomTrialgebraEquiv.apply_symm_apply, toBiHomTrialgebra_beta,
        Matrix.mulVecLin_apply, mulVec_single] using hb

/-- Push forward a coordinate `BiHomTrialgebraStruct R n` along a ring homomorphism
`f : R →+* S`. -/
def mapRingHom {S : Type*} [CommRing S] (f : R →+* S) (T : BiHomTrialgebraStruct R n) :
    BiHomTrialgebraStruct S n where
  dashvConst i j k := f (T.dashvConst i j k)
  vdashConst i j k := f (T.vdashConst i j k)
  botConst i j k := f (T.botConst i j k)
  alphaMat := T.alphaMat.map f
  betaMat := T.betaMat.map f

@[simp, grind =]
theorem mapRingHom_dashvConst {S : Type*} [CommRing S] (f : R →+* S)
    (T : BiHomTrialgebraStruct R n) (i j k : Fin n) :
    (T.mapRingHom f).dashvConst i j k = f (T.dashvConst i j k) := by rfl

@[simp, grind =]
theorem mapRingHom_vdashConst {S : Type*} [CommRing S] (f : R →+* S)
    (T : BiHomTrialgebraStruct R n) (i j k : Fin n) :
    (T.mapRingHom f).vdashConst i j k = f (T.vdashConst i j k) := by rfl

@[simp, grind =]
theorem mapRingHom_botConst {S : Type*} [CommRing S] (f : R →+* S)
    (T : BiHomTrialgebraStruct R n) (i j k : Fin n) :
    (T.mapRingHom f).botConst i j k = f (T.botConst i j k) := by rfl

@[simp, grind =]
theorem mapRingHom_alphaMat {S : Type*} [CommRing S] (f : R →+* S)
    (T : BiHomTrialgebraStruct R n) :
    (T.mapRingHom f).alphaMat = T.alphaMat.map f := by rfl

@[simp, grind =]
theorem mapRingHom_betaMat {S : Type*} [CommRing S] (f : R →+* S)
    (T : BiHomTrialgebraStruct R n) :
    (T.mapRingHom f).betaMat = T.betaMat.map f := by rfl

/-- Base change along a ring homomorphism preserves `IsBiHomTrialgebra`. -/
theorem IsBiHomTrialgebra.mapRingHom {S : Type*} [CommRing S] (f : R →+* S)
    {T : BiHomTrialgebraStruct R n} (hT : T.IsBiHomTrialgebra) :
    (T.mapRingHom f).IsBiHomTrialgebra where
  comm_alpha_beta := by
    ext i j
    have h := congrFun (congrFun hT.comm_alpha_beta i) j
    simpa [BiHomTrialgebraStruct.mapRingHom, Matrix.mul_apply, map_sum, map_mul] using
      congrArg f h
  axioms i j k r := by
    have hmap {c₁ c₂ c₃ c₄ : Fin n → Fin n → Fin n → R}
        (h : (∑ p : Fin n, ∑ q : Fin n, c₁ i j p * T.betaMat q k * c₃ p q r) =
          (∑ p : Fin n, ∑ q : Fin n, T.alphaMat p i * c₂ j k q * c₄ p q r)) :
        (∑ p : Fin n, ∑ q : Fin n, f (c₁ i j p) * f (T.betaMat q k) * f (c₃ p q r)) =
          (∑ p : Fin n, ∑ q : Fin n, f (T.alphaMat p i) * f (c₂ j k q) * f (c₄ p q r)) := by
      simpa only [map_sum, map_mul] using congrArg f h
    rcases hT.axioms i j k r with
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨hmap h1, hmap h2, hmap h3, hmap h4, hmap h5, hmap h6,
      hmap h7, hmap h8, hmap h9, hmap h10, hmap h11⟩

end CommRingStruct

section ListBuilder

variable {R : Type u} [CommSemiring R]

/-- Construct a `BiHomTrialgebraStruct R n` from sparse lists of `(i, j, k, c)` operation entries
and `(k, i, c)` matrix entries for `α` and `β`. -/
def ofLists {n : ℕ} (dashvEntries vdashEntries botEntries : List (Fin n × Fin n × Fin n × R))
    (alphaEntries betaEntries : List (Fin n × Fin n × R)) : BiHomTrialgebraStruct R n where
  dashvConst i j k :=
    (dashvEntries.filterMap fun e ↦
      if e.1 = i ∧ e.2.1 = j ∧ e.2.2.1 = k then some e.2.2.2 else none).sum
  vdashConst i j k :=
    (vdashEntries.filterMap fun e ↦
      if e.1 = i ∧ e.2.1 = j ∧ e.2.2.1 = k then some e.2.2.2 else none).sum
  botConst i j k :=
    (botEntries.filterMap fun e ↦
      if e.1 = i ∧ e.2.1 = j ∧ e.2.2.1 = k then some e.2.2.2 else none).sum
  alphaMat := Matrix.of fun k i ↦
    (alphaEntries.filterMap fun e ↦ if e.1 = k ∧ e.2.1 = i then some e.2.2 else none).sum
  betaMat := Matrix.of fun k i ↦
    (betaEntries.filterMap fun e ↦ if e.1 = k ∧ e.2.1 = i then some e.2.2 else none).sum

@[simp, grind =]
theorem ofLists_dashvConst {n : ℕ}
    (dashvEntries vdashEntries botEntries : List (Fin n × Fin n × Fin n × R))
    (alphaEntries betaEntries : List (Fin n × Fin n × R)) (i j k : Fin n) :
    (ofLists dashvEntries vdashEntries botEntries alphaEntries betaEntries).dashvConst i j k =
      (dashvEntries.filterMap fun e ↦
        if e.1 = i ∧ e.2.1 = j ∧ e.2.2.1 = k then some e.2.2.2 else none).sum := by
  rfl

@[simp, grind =]
theorem ofLists_vdashConst {n : ℕ}
    (dashvEntries vdashEntries botEntries : List (Fin n × Fin n × Fin n × R))
    (alphaEntries betaEntries : List (Fin n × Fin n × R)) (i j k : Fin n) :
    (ofLists dashvEntries vdashEntries botEntries alphaEntries betaEntries).vdashConst i j k =
      (vdashEntries.filterMap fun e ↦
        if e.1 = i ∧ e.2.1 = j ∧ e.2.2.1 = k then some e.2.2.2 else none).sum := by
  rfl

@[simp, grind =]
theorem ofLists_botConst {n : ℕ}
    (dashvEntries vdashEntries botEntries : List (Fin n × Fin n × Fin n × R))
    (alphaEntries betaEntries : List (Fin n × Fin n × R)) (i j k : Fin n) :
    (ofLists dashvEntries vdashEntries botEntries alphaEntries betaEntries).botConst i j k =
      (botEntries.filterMap fun e ↦
        if e.1 = i ∧ e.2.1 = j ∧ e.2.2.1 = k then some e.2.2.2 else none).sum := by
  rfl

@[simp, grind =]
theorem ofLists_alphaMat {n : ℕ}
    (dashvEntries vdashEntries botEntries : List (Fin n × Fin n × Fin n × R))
    (alphaEntries betaEntries : List (Fin n × Fin n × R)) (k i : Fin n) :
    (ofLists dashvEntries vdashEntries botEntries alphaEntries betaEntries).alphaMat k i =
      (alphaEntries.filterMap fun e ↦ if e.1 = k ∧ e.2.1 = i then some e.2.2 else none).sum := by
  rfl

@[simp, grind =]
theorem ofLists_betaMat {n : ℕ}
    (dashvEntries vdashEntries botEntries : List (Fin n × Fin n × Fin n × R))
    (alphaEntries betaEntries : List (Fin n × Fin n × R)) (k i : Fin n) :
    (ofLists dashvEntries vdashEntries botEntries alphaEntries betaEntries).betaMat k i =
      (betaEntries.filterMap fun e ↦ if e.1 = k ∧ e.2.1 = i then some e.2.2 else none).sum := by
  rfl

end ListBuilder

end BiHomTrialgebraStruct

end Coordinates

end PaperLib

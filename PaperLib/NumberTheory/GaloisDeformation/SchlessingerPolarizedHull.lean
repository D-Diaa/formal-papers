module
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
/-!
# Polarized Galois Deformations, Schur Rigidity, and Schlessinger Hulls
Polarized Galois deformations after Mazur, Schlessinger, and Clozel-Harris-Taylor.
-/
@[expose] public section
namespace NumberTheory.GaloisDeformation.SchlessingerPolarizedHull
open Matrix (GeneralLinearGroup)
private theorem zmod_two_cases : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
private theorem transpose_algebraMap_mat {n : ℕ} {A : Type*} [CommRing A] (r : A) : (algebraMap A
  (Matrix (Fin n) (Fin n) A) r).transpose =
      algebraMap A (Matrix (Fin n) (Fin n) A) r := by simp [Algebra.algebraMap_eq_smul_one]
private theorem conj_mul_mat {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) (M N : Matrix
  (Fin n) (Fin n) R) : g.1 * (M * N) * (g⁻¹).1 = g.1 * M * (g⁻¹).1 * (g.1 * N * (g⁻¹).1) := by
  rw [show g.1 * M * (g⁻¹).1 * (g.1 * N * (g⁻¹).1) = g.1 * M * ((g⁻¹).1 * g.1) * N * (g⁻¹).1 by
    simp only [mul_assoc], Units.inv_mul, mul_one, mul_assoc g.1 M N]
/-- Concrete Clozel-Harris-Taylor group element combining GL_n, unit multiplier, and parity. -/
structure ChtGroup (n : ℕ) (A : Type*) [CommRing A] where
  /-- Invertible rank-n general linear matrix component over the coefficient ring. -/
  gl : GL (Fin n) A
  /-- Unit multiplier component valued in the multiplicative group of units of A. -/
  mult : Aˣ
  /-- Connected-component parity in ZMod 2 distinguishing G_n^0 from its odd coset. -/
  parity : ZMod 2
theorem chtGroup_ext {n : ℕ} {A : Type*} [CommRing A] : ∀ {x y : ChtGroup n A}, x.gl = y.gl →
  x.mult = y.mult → x.parity = y.parity → x = y
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl, rfl => rfl
/-- Central embedding of a unit scalar into the general linear group GL_n(A). -/
def glScalarUnit (n : ℕ) {A : Type*} [CommRing A] (a : Aˣ) : GL (Fin n) A :=
  ⟨algebraMap A _ (a : A), algebraMap A _ ((a⁻¹ : Aˣ) : A),
    by rw [← map_mul, Units.mul_inv, map_one], by rw [← map_mul, Units.inv_mul, map_one]⟩
/-- Distinguished odd coset representative j = (1, 1, 1) inside ChtGroup n A. -/
def chtJ (n : ℕ) (A : Type*) [CommRing A] : ChtGroup n A := ⟨1, 1, 1⟩
section ChtGroupBasic
variable {n : ℕ} {A : Type*} [CommRing A]
private theorem glScalarUnit_neg_one_sq : glScalarUnit n (-1 : Aˣ) * glScalarUnit n (-1 : Aˣ) = 1
  := Units.ext ((map_mul (algebraMap A _) (-1 : A) (-1)).symm.trans (by simp))
/-- Contragredient transpose-inverse automorphism g -> (g^{-1})^T on GL_n(A). -/
def glContragredient (g : GL (Fin n) A) : GL (Fin n) A :=
  ⟨((g⁻¹ : GL (Fin n) A).1).transpose, g.1.transpose,
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
/-- Clozel-Harris-Taylor outer involution theta(g, a) = (a * (g^{-1})^T, a) on GL_n x A^x. -/
def chtTheta (p : GL (Fin n) A × Aˣ) : GL (Fin n) A × Aˣ := (glScalarUnit n p.2 * glContragredient
  p.1, p.2)
private theorem chtTheta_one_fst : (chtTheta (1, (1 : Aˣ)) : GL (Fin n) A × Aˣ).1 = 1 := Units.ext
  (by simp [chtTheta, glScalarUnit, glContragredient])
private theorem chtTheta_neg_one_fst : (chtTheta (glScalarUnit n (-1 : Aˣ), (1 : Aˣ))).1 =
  glScalarUnit n (-1 : Aˣ) := Units.ext (by simp [chtTheta, glScalarUnit, glContragredient])
@[scoped simp] theorem chtTheta_involutive (p : GL (Fin n) A × Aˣ) : chtTheta (chtTheta p) = p :=
  Prod.ext (Units.ext (by
    change algebraMap A _ ↑p.2 * (((glScalarUnit n p.2 * glContragredient p.1)⁻¹).1).transpose =
      p.1.1
    rw [mul_inv_rev]
    change algebraMap A _ ↑p.2 * (p.1.1.transpose * algebraMap A _ ↑p.2⁻¹).transpose = p.1.1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, transpose_algebraMap_mat, ← mul_assoc, ←
      map_mul, Units.mul_inv, map_one, one_mul])) rfl
theorem chtTheta_mul (p q : GL (Fin n) A × Aˣ) : chtTheta (p * q) = chtTheta p * chtTheta q :=
  Prod.ext (Units.ext (by
    rcases p, q with ⟨⟨g₁, a₁⟩, ⟨g₂, a₂⟩⟩
    change algebraMap A _ ↑(a₁ * a₂) * (((g₁ * g₂)⁻¹).1).transpose = (algebraMap A _ ↑a₁ *
      ((g₁⁻¹).1).transpose) * (algebraMap A _ ↑a₂ * ((g₂⁻¹).1).transpose)
    rw [mul_inv_rev]
    change algebraMap A _ ↑(a₁ * a₂) * ((g₂⁻¹).1 * (g₁⁻¹).1).transpose = _
    rw [Matrix.transpose_mul, Units.val_mul, map_mul, mul_assoc, mul_assoc]
    exact congrArg (algebraMap A _ ↑a₁ * ·) (by rw [← mul_assoc, Algebra.commutes, mul_assoc])))
      rfl
private theorem theta_mul_fst (g₁ g₂ : GL (Fin n) A) (a₁ a₂ : Aˣ) : (chtTheta (g₁ * g₂, a₁ *
  a₂)).1 = (chtTheta (g₁, a₁)).1 * (chtTheta (g₂, a₂)).1 := congrArg Prod.fst (chtTheta_mul (g₁,
  a₁) (g₂, a₂))
private theorem theta_theta_fst (g₁ g₂ : GL (Fin n) A) (a₁ a₂ : Aˣ) : (chtTheta (g₁ * (chtTheta
  (g₂, a₂)).1, a₁ * a₂)).1 = (chtTheta (g₁, a₁)).1 * g₂ := by
  have h := congrArg Prod.fst (chtTheta_mul (g₁, a₁) (chtTheta (g₂, a₂)))
  rwa [chtTheta_involutive] at h
/-- Identity element (1, 1, 0) of the Clozel-Harris-Taylor group ChtGroup n A. -/
scoped instance instOneChtGroup : One (ChtGroup n A) where one := ⟨1, 1, 0⟩
/-- Semidirect-type multiplication on ChtGroup n A with cocycle j^2 = (-1, 1, 0). -/
scoped instance instMulChtGroup : Mul (ChtGroup n A) where
  mul x y := ⟨x.gl * (if x.parity = 0 then y.gl else (chtTheta (y.gl, y.mult)).1) * (if x.parity =
    1 ∧ y.parity = 1 then glScalarUnit n (-1 : Aˣ) else 1), x.mult * y.mult, x.parity + y.parity⟩
/-- Group inversion on ChtGroup n A twisting odd-parity elements by -theta(g^{-1}, a^{-1}). -/
scoped instance instInvChtGroup : Inv (ChtGroup n A) where
  inv x := ⟨if x.parity = 0 then x.gl⁻¹ else glScalarUnit n (-1 : Aˣ) * (chtTheta (x.gl⁻¹,
    x.mult⁻¹)).1, x.mult⁻¹, x.parity⟩
private theorem mul_mk_zero (g₁ g₂ : GL (Fin n) A) (a₁ a₂ : Aˣ) (e₂ : ZMod 2) : (⟨g₁, a₁, 0⟩ :
  ChtGroup n A) * ⟨g₂, a₂, e₂⟩ = ⟨g₁ * g₂, a₁ * a₂, e₂⟩ := chtGroup_ext (by
    change g₁ * (if (0 : ZMod 2) = 0 then g₂ else _) * (if (0 : ZMod 2) = 1 ∧ e₂ = 1 then _ else
      1) = g₁ * g₂
    simp [(by decide : (0 : ZMod 2) ≠ 1)]) rfl (zero_add e₂)
private theorem mul_mk_one_zero (g₁ g₂ : GL (Fin n) A) (a₁ a₂ : Aˣ) : (⟨g₁, a₁, 1⟩ : ChtGroup n A)
  * ⟨g₂, a₂, 0⟩ = ⟨g₁ * (chtTheta (g₂, a₂)).1, a₁ * a₂, 1⟩ := chtGroup_ext (by
    change g₁ * (if (1 : ZMod 2) = 0 then g₂ else _) * (if (1 : ZMod 2) = 1 ∧ (0 : ZMod 2) = 1
      then _ else 1) = _
    simp [(by decide : (1 : ZMod 2) ≠ 0), (by decide : (0 : ZMod 2) ≠ 1)]) rfl (add_zero 1)
private theorem mul_mk_one_one (g₁ g₂ : GL (Fin n) A) (a₁ a₂ : Aˣ) : (⟨g₁, a₁, 1⟩ : ChtGroup n A)
  * ⟨g₂, a₂, 1⟩ = ⟨g₁ * (chtTheta (g₂, a₂)).1 * glScalarUnit n (-1 : Aˣ), a₁ * a₂, 0⟩ :=
  chtGroup_ext (by
    change g₁ * (if (1 : ZMod 2) = 0 then g₂ else _) * (if (1 : ZMod 2) = 1 ∧ (1 : ZMod 2) = 1
      then _ else 1) = _
    simp [(by decide : (1 : ZMod 2) ≠ 0)]) rfl (by decide : ((1 : ZMod 2) + 1) = 0)
private theorem inv_mk_one (g : GL (Fin n) A) (a : Aˣ) : (⟨g, a, 1⟩ : ChtGroup n A)⁻¹ =
  ⟨glScalarUnit n (-1 : Aˣ) * (chtTheta (g⁻¹, a⁻¹)).1, a⁻¹, 1⟩ := chtGroup_ext (by
    change (if (1 : ZMod 2) = 0 then g⁻¹ else glScalarUnit n (-1 : Aˣ) * (chtTheta (g⁻¹, a⁻¹)).1)
      = _
    simp [(by decide : (1 : ZMod 2) ≠ 0)]) rfl rfl
/-- Full group structure on the Clozel-Harris-Taylor group ChtGroup n A. -/
scoped instance instGroupChtGroup : Group (ChtGroup n A) where
  mul_assoc := fun ⟨gx, ax, ex⟩ ⟨gy, ay, ey⟩ ⟨gz, az, ez⟩ ↦ by
    have hc : glScalarUnit n (-1) * gz = gz * glScalarUnit n (-1) := Units.ext (Algebra.commutes
      (-1 : A) gz.1)
    rcases zmod_two_cases ex, zmod_two_cases ey, zmod_two_cases ez with
      ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩
    · simp only [mul_mk_zero, mul_assoc]
    · simp only [mul_mk_zero, mul_assoc]
    · simp only [mul_mk_zero, mul_mk_one_zero, mul_assoc]
    · simp only [mul_mk_zero, mul_mk_one_one, mul_assoc]
    · simp only [mul_mk_one_zero, mul_mk_zero, theta_mul_fst, mul_assoc]
    · simp only [mul_mk_one_zero, mul_mk_zero, mul_mk_one_one, theta_mul_fst, mul_assoc]
    · simp only [mul_mk_one_one, mul_mk_zero, mul_mk_one_zero, theta_theta_fst, mul_assoc, hc]
    · have hm1 := theta_mul_fst (gy * (chtTheta (gz, az)).1) (glScalarUnit n (-1)) (ay * az) 1
      rw [mul_one, chtTheta_neg_one_fst, theta_theta_fst] at hm1
      rw [mul_mk_one_one, mul_mk_zero, mul_mk_one_one, mul_mk_one_zero, hm1]
      simp only [mul_assoc, hc]
  one_mul x := by
    exact (mul_mk_zero 1 x.gl 1 x.mult x.parity).trans (chtGroup_ext (one_mul _) (one_mul _) rfl)
  mul_one := fun ⟨gx, ax, ex⟩ ↦ by
    rcases zmod_two_cases ex with rfl | rfl
    · exact (mul_mk_zero gx 1 ax 1 0).trans (chtGroup_ext (mul_one gx) (mul_one ax) rfl)
    · exact (mul_mk_one_zero gx 1 ax 1).trans (chtGroup_ext (by rw [chtTheta_one_fst, mul_one])
        (mul_one ax) rfl)
  inv_mul_cancel := fun ⟨gx, ax, ex⟩ ↦ by
    rcases zmod_two_cases ex with rfl | rfl
    · exact (mul_mk_zero gx⁻¹ gx ax⁻¹ ax 0).trans (chtGroup_ext (inv_mul_cancel gx)
        (inv_mul_cancel ax) rfl)
    · have hm := theta_mul_fst gx⁻¹ gx ax⁻¹ ax
      rw [inv_mul_cancel, inv_mul_cancel, chtTheta_one_fst] at hm
      rw [inv_mk_one, mul_mk_one_one, mul_assoc (glScalarUnit n (-1)), ← hm, mul_one,
        glScalarUnit_neg_one_sq, inv_mul_cancel]
      rfl
/-- Canonical inclusion of GL_n(A) into the connected unit-one subgroup of ChtGroup n A. -/
def chtOfGL : GL (Fin n) A →* ChtGroup n A :=
  ⟨⟨fun g ↦ ⟨g, 1, 0⟩, rfl⟩, fun g₁ g₂ ↦ by rw [mul_mk_zero, mul_one]⟩
theorem chtJ_conj_connected (g : GL (Fin n) A) (a : Aˣ) : chtJ n A * ⟨g, a, 0⟩ * (chtJ n A)⁻¹ =
  ⟨(chtTheta (g, a)).1, a, 0⟩ := by
  change (⟨1, 1, 1⟩ : ChtGroup n A) * ⟨g, a, 0⟩ * (⟨1, 1, 1⟩ : ChtGroup n A)⁻¹ = _
  rw [inv_mk_one, inv_one, inv_one, chtTheta_one_fst, mul_one, mul_mk_one_zero, one_mul, one_mul,
    mul_mk_one_one, chtTheta_neg_one_fst, mul_one, mul_assoc, glScalarUnit_neg_one_sq, mul_one]
/-- Odd multiplier homomorphism sending (g, a, 0) to a and (g, a, 1) to -a in A^x. -/
def chtMultiplier : ChtGroup n A →* Aˣ where
  toFun x := if x.parity = 0 then x.mult else -x.mult
  map_one' := rfl
  map_mul' := fun ⟨_, ax, ex⟩ ⟨_, ay, ey⟩ ↦ by
    change (if ex + ey = 0 then ax * ay else -(ax * ay)) = (if ex = 0 then ax else -ax) * (if ey =
      0 then ay else -ay)
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
    rcases zmod_two_cases ex, zmod_two_cases ey with ⟨rfl | rfl, rfl | rfl⟩
    · simp
    · simp [h10, mul_neg]
    · simp [h10, neg_mul]
    · simp [h10, h11]
private theorem chtMultiplier_odd (g : GL (Fin n) A) (a : Aˣ) : chtMultiplier (⟨g, a, 1⟩ :
  ChtGroup n A) = -a := by
  change (if (1 : ZMod 2) = 0 then a else -a) = -a
  simp [(by decide : (1 : ZMod 2) ≠ 0)]
end ChtGroupBasic
theorem chtJ_sq (n : ℕ) (A : Type*) [CommRing A] : chtJ n A * chtJ n A = chtOfGL (glScalarUnit n
  (-1 : Aˣ)) := (mul_mk_one_one 1 1 1 1).trans (chtGroup_ext ((congrArg (· * _) ((congrArg (1 * ·)
  chtTheta_one_fst).trans (mul_one 1))).trans (one_mul _)) (mul_one 1) rfl)
@[scoped simp] theorem chtMultiplier_chtJ (n : ℕ) (A : Type*) [CommRing A] : chtMultiplier (chtJ n
  A) = (-1 : Aˣ) := chtMultiplier_odd 1 1
/-- Functorial group homomorphism on ChtGroup induced by a ring homomorphism. -/
def chtMap {n : ℕ} {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) : ChtGroup n A →*
  ChtGroup n B where
  toFun x := ⟨GeneralLinearGroup.map f x.gl, Units.map f.toMonoidHom x.mult, x.parity⟩
  map_one' := chtGroup_ext (map_one _) (map_one _) rfl
  map_mul' := fun ⟨gx, ax, ex⟩ ⟨gy, ay, ey⟩ ↦ by
    have hSc : ∀ u : Aˣ, GeneralLinearGroup.map f (glScalarUnit n u) = glScalarUnit n (Units.map
      f.toMonoidHom u) := fun u ↦ Units.ext <| Matrix.ext fun i j ↦ by
      simp [glScalarUnit, Algebra.algebraMap_eq_smul_one, Matrix.one_apply, apply_ite f]
    have hTh : ∀ (g : GL (Fin n) A) (u : Aˣ), GeneralLinearGroup.map f (chtTheta (g, u)).1 =
      (chtTheta (GeneralLinearGroup.map f g, Units.map f.toMonoidHom u)).1 := fun g u ↦ by
      change GeneralLinearGroup.map f (glScalarUnit n u * glContragredient g) = _
      rw [map_mul, hSc u]
      rfl
    dsimp only
    rcases zmod_two_cases ex with rfl | rfl
    · rw [mul_mk_zero, mul_mk_zero, map_mul, map_mul]
    · rcases zmod_two_cases ey with rfl | rfl
      · rw [mul_mk_one_zero, mul_mk_one_zero, map_mul, map_mul, hTh]
      · rw [mul_mk_one_one, mul_mk_one_one, map_mul, map_mul, map_mul, hTh, hSc (-1), (Units.ext
          (by simp) : Units.map f.toMonoidHom (-1 : Aˣ) = (-1 : Bˣ))]
private theorem chtMap_chtOfGL {n : ℕ} {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (g :
  GL (Fin n) A) : chtMap f (chtOfGL g) = chtOfGL (GeneralLinearGroup.map f g) := chtGroup_ext rfl
  (map_one _) rfl
theorem chtMap_comp {n : ℕ} {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (g : B →+* C)
  (f : A →+* B) (x : ChtGroup n A) : chtMap (g.comp f) x = chtMap g (chtMap f x) := chtGroup_ext
  (Units.ext rfl) (Units.ext rfl) rfl
theorem chtMultiplier_chtMap {n : ℕ} {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x :
  ChtGroup n A) : chtMultiplier (chtMap f x) = Units.map f.toMonoidHom (chtMultiplier x) := by
  rcases x with ⟨gx, ax, ex⟩
  rcases zmod_two_cases ex with rfl | rfl
  · rfl
  · exact (chtMultiplier_odd _ _).trans ((Units.ext (map_neg f (ax : A)).symm).trans (congrArg _
      (chtMultiplier_odd gx ax).symm))
theorem two_ne_zero_zmod {l : ℕ} [Fact l.Prime] (hl : 3 ≤ l) : (2 : ZMod l) ≠ 0 := fun h2 ↦ absurd
  (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 l).mp (by exact_mod_cast h2))) (by omega)
/-- Non-connected j-action X -> -X^T on M_n(R) as an R-linear equivalence. -/
def polarizedJEquiv (n : ℕ) (R : Type*) [CommRing R] : Matrix (Fin n) (Fin n) R ≃ₗ[R] Matrix (Fin
  n) (Fin n) R where
  toFun X := -X.transpose
  map_add' X Y := by rw [Matrix.transpose_add, neg_add]
  map_smul' c X := by rw [Matrix.transpose_smul, RingHom.id_apply, smul_neg]
  invFun X := -X.transpose
  left_inv X := by simp
  right_inv X := by simp
section PolarizedAdjoint
variable {n : ℕ} {R : Type*} [CommRing R]
/-- Standard associative commutator Lie bracket [X, Y] = X * Y - Y * X on n x n matrices. -/
def matLieBracket (X Y : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R := X * Y - Y * X
theorem polarizedJEquiv_lieBracket (X Y : Matrix (Fin n) (Fin n) R) : polarizedJEquiv n R
  (matLieBracket X Y) = matLieBracket (polarizedJEquiv n R X) (polarizedJEquiv n R Y) := by
  dsimp [polarizedJEquiv, matLieBracket]
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, neg_mul_neg, neg_mul_neg,
    neg_sub]
/-- Connected matrix conjugation g X g^{-1} as an R-linear equivalence on M_n(R). -/
def glConjEquiv (g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R ≃ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun X := g.1 * X * (g⁻¹).1
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  invFun X := (g⁻¹).1 * X * g.1
  left_inv X := by
    dsimp only
    rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]
  right_inv X := by
    dsimp only
    rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one]
/-- Polarized adjoint R-linear equivalence of ChtGroup n R acting on g_n^0(R) = M_n(R). -/
def polarizedAdjAct (x : ChtGroup n R) : Matrix (Fin n) (Fin n) R ≃ₗ[R] Matrix (Fin n) (Fin n) R
  := if x.parity = 0 then glConjEquiv x.gl else (polarizedJEquiv n R).trans (glConjEquiv x.gl)
private theorem polarizedAdjAct_connected (g : GL (Fin n) R) (a : Rˣ) (X : Matrix (Fin n) (Fin n)
  R) : polarizedAdjAct (⟨g, a, 0⟩ : ChtGroup n R) X = g.1 * X * (g⁻¹).1 := rfl
private theorem polarizedAdjAct_odd (g : GL (Fin n) R) (a : Rˣ) (X : Matrix (Fin n) (Fin n) R) :
  polarizedAdjAct (⟨g, a, 1⟩ : ChtGroup n R) X = -(g.1 * X.transpose * (g⁻¹).1) := by
  simp [polarizedAdjAct, glConjEquiv, polarizedJEquiv, (by decide : (1 : ZMod 2) ≠ 0)]
private theorem polarizedAdjAct_one (X : Matrix (Fin n) (Fin n) R) : polarizedAdjAct (1 : ChtGroup
  n R) X = X := by
  exact (polarizedAdjAct_connected 1 1 X).trans (by simp)
theorem polarizedAdjAct_lieBracket (x : ChtGroup n R) (X Y : Matrix (Fin n) (Fin n) R) :
  polarizedAdjAct x (matLieBracket X Y) = matLieBracket (polarizedAdjAct x X) (polarizedAdjAct x
  Y) := by
  rcases x with ⟨gx, ax, ex⟩
  rcases zmod_two_cases ex with rfl | rfl
  · simp only [polarizedAdjAct_connected, matLieBracket, Matrix.mul_sub, Matrix.sub_mul,
      conj_mul_mat]
  · simp only [polarizedAdjAct_odd, matLieBracket, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.mul_sub, Matrix.sub_mul, neg_mul_neg, neg_sub, conj_mul_mat]
end PolarizedAdjoint
/-- Concrete polarized residual representation packaging residual map, multiplier, and inertia. -/
structure PolarizedRep (n : ℕ) (k Γ : Type*) [CommRing k] [Group Γ] where
  /-- Residual group homomorphism from Gamma into ChtGroup n k. -/
  rep : Γ →* ChtGroup n k
  /-- Prescribed residual multiplier character from Gamma into k^x. -/
  multChar : Γ →* kˣ
  /-- Unramified inertia subgroup outside the finite ramification locus S. -/
  inertia : Subgroup Γ
section SchurVanishing
variable {n : ℕ} {k Γ : Type*} [CommRing k] [Group Γ]
/-- Compatibility of multiplier character and inertia triviality for a PolarizedRep. -/
def IsCompatiblePolRep (P : PolarizedRep n k Γ) : Prop := (∀ γ : Γ, P.multChar γ = chtMultiplier
  (P.rep γ)) ∧ (∀ γ ∈ P.inertia, P.rep γ = 1)
/-- Schur irreducibility on the connected parity-zero subgroup requiring scalar centralizers. -/
def IsSchurIrredConn (rBar : Γ →* ChtGroup n k) : Prop := ∀ X : Matrix (Fin n) (Fin n) k, (∀ γ :
  Γ, (rBar γ).parity = 0 → (rBar γ).gl.1 * X = X * (rBar γ).gl.1) → ∃ c : k, X = algebraMap k
  (Matrix (Fin n) (Fin n) k) c
/-- Odd polarization condition requiring at least one group element of parity 1 in ZMod 2. -/
def IsOddPolarized (rBar : Γ →* ChtGroup n k) : Prop := ∃ γ₀ : Γ, (rBar γ₀).parity = 1
/-- Invariant k-submodule H^0(Gamma, ad rBar) inside the polarized adjoint module M_n(k). -/
def polarizedH0 (rBar : Γ →* ChtGroup n k) : Submodule k (Matrix (Fin n) (Fin n) k) := ⟨⟨⟨{X | ∀ γ
  : Γ, polarizedAdjAct (rBar γ) X = X}, fun {_ _} hX hY γ ↦ (by rw [map_add, hX γ, hY γ])⟩, fun γ
  ↦ map_zero (polarizedAdjAct (rBar γ))⟩, fun c {_} hX γ ↦ (by rw [map_smul, hX γ])⟩
private theorem mem_polarizedH0_comm_conn {rBar : Γ →* ChtGroup n k} {X : Matrix (Fin n) (Fin n)
  k} (hX : X ∈ polarizedH0 rBar) (γ : Γ) (hp : (rBar γ).parity = 0) : (rBar γ).gl.1 * X = X *
  (rBar γ).gl.1 := by
  have hfix : polarizedAdjAct ⟨(rBar γ).gl, (rBar γ).mult, 0⟩ X = X := hp ▸ hX γ
  rw [polarizedAdjAct_connected] at hfix
  exact (by rw [mul_assoc, Units.inv_mul, mul_one] :
    (rBar γ).gl.1 * X = ((rBar γ).gl.1 * X * ((rBar γ).gl⁻¹).1) * (rBar γ).gl.1).trans (congrArg
      (· * (rBar γ).gl.1) hfix)
theorem schur_polarized_h0_zero {k₀ : Type*} [Field k₀] {rBar : Γ →* ChtGroup n k₀} (hn : 1 ≤ n)
  (h2 : (2 : k₀) ≠ 0) (hSchur : IsSchurIrredConn rBar) (hOdd : IsOddPolarized rBar) : polarizedH0
  rBar = ⊥ := eq_bot_iff.mpr fun X hX ↦ by
  rcases hSchur X (mem_polarizedH0_comm_conn hX), hOdd with ⟨⟨c, rfl⟩, ⟨γ₀, hγ₀⟩⟩
  have hfix₀ : polarizedAdjAct ⟨(rBar γ₀).gl, (rBar γ₀).mult, 1⟩ (algebraMap k₀ (Matrix (Fin n)
    (Fin n) k₀) c) = algebraMap k₀ _ c := hγ₀ ▸ hX γ₀
  rw [polarizedAdjAct_odd, transpose_algebraMap_mat, ← Algebra.commutes c (rBar γ₀).gl.1,
    mul_assoc, Units.mul_inv, mul_one] at hfix₀
  have hent := congrFun (congrFun hfix₀ ⟨0, hn⟩) ⟨0, hn⟩
  simp only [Matrix.neg_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at hent
  rw [Submodule.mem_bot, (mul_eq_zero.mp (by rw [two_mul, add_eq_zero_iff_eq_neg.mpr hent.symm] :
    (2 : k₀) * c = 0)).resolve_left h2, map_zero]
end SchurVanishing
private theorem chtTheta_unit_one {n : ℕ} {A : Type*} [CommRing A] (g : GL (Fin n) A) : (chtTheta
  (g, (1 : Aˣ))).1 = glContragredient g := Units.ext
  (by simp [chtTheta, glScalarUnit, glContragredient])
section DualNumberTangent
variable {n : ℕ} {R : Type*} [CommRing R]
private theorem inr_map_mul_inr_map (X Y : Matrix (Fin n) (Fin n) R) : X.map
  (TrivSqZeroExt.inr : R → DualNumber R) * Y.map (TrivSqZeroExt.inr : R → DualNumber R) = 0 :=
  Matrix.ext fun i j ↦ Matrix.mul_apply.trans
    (Finset.sum_eq_zero fun m _ ↦ TrivSqZeroExt.inr_mul_inr R (X i m) (Y m j))
private theorem map_dualScalar_mul_inr (M N : Matrix (Fin n) (Fin n) R) : M.map
  (TrivSqZeroExt.inlHom R R) * N.map TrivSqZeroExt.inr = (M * N).map TrivSqZeroExt.inr :=
  Matrix.ext fun i j ↦ TrivSqZeroExt.ext (by simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum])
  (by simp [Matrix.mul_apply, TrivSqZeroExt.snd_sum, mul_comm])
private theorem map_inr_mul_dualScalar (N M : Matrix (Fin n) (Fin n) R) : N.map TrivSqZeroExt.inr
  * M.map (TrivSqZeroExt.inlHom R R) = (N * M).map TrivSqZeroExt.inr := Matrix.ext fun i j ↦
  TrivSqZeroExt.ext (by simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum])
  (by simp [Matrix.mul_apply, TrivSqZeroExt.snd_sum])
/-- Infinitesimal exponential (1 + eps * X, 1, 0) in ChtGroup n (DualNumber R) with unit 1. -/
def chtDualExp (X : Matrix (Fin n) (Fin n) R) : ChtGroup n (DualNumber R) :=
  chtOfGL ⟨1 + X.map TrivSqZeroExt.inr, 1 - X.map TrivSqZeroExt.inr,
    by rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, one_mul, mul_one, one_mul,
        inr_map_mul_inr_map, sub_zero, sub_add_cancel],
    by rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, one_mul, mul_one, one_mul,
        inr_map_mul_inr_map, add_zero, add_sub_cancel_right]⟩
private theorem glDualExp_fst (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) : ((chtDualExp X).gl.1
  i j : DualNumber R).fst = (1 : Matrix (Fin n) (Fin n) R) i j := by
  simp [chtDualExp, chtOfGL, Matrix.one_apply, apply_ite TrivSqZeroExt.fst]
private theorem glDualExp_snd (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) : ((chtDualExp X).gl.1
  i j : DualNumber R).snd = X i j := by
  simp [chtDualExp, chtOfGL, Matrix.one_apply, apply_ite TrivSqZeroExt.snd]
theorem chtDualExp_add (X Y : Matrix (Fin n) (Fin n) R) : chtDualExp (X + Y) = chtDualExp X *
  chtDualExp Y := (chtGroup_ext (Units.ext (by
    change (1 : Matrix (Fin n) (Fin n) (DualNumber R)) + (X + Y).map TrivSqZeroExt.inr = (1 +
      X.map TrivSqZeroExt.inr) * (1 + Y.map TrivSqZeroExt.inr)
    rw [(Matrix.ext fun i j ↦ TrivSqZeroExt.inr_add R (X i j) (Y i j) : (X + Y).map
      (TrivSqZeroExt.inr : R → DualNumber R) = X.map TrivSqZeroExt.inr + Y.map TrivSqZeroExt.inr),
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, one_mul, mul_one, one_mul,
      inr_map_mul_inr_map, add_zero]
    abel)) rfl rfl : chtDualExp (X + Y) = chtOfGL ((chtDualExp X).gl * (chtDualExp Y).gl)).trans
    (map_mul chtOfGL _ _)
theorem chtDualExp_injective : Function.Injective (chtDualExp (n := n) (R := R)) := fun X Y hXY ↦
  Matrix.ext fun i j ↦ (glDualExp_snd X i j).symm.trans ((congrArg (fun z : ChtGroup n (DualNumber
  R) ↦ (z.gl.1 i j).snd) hXY).trans (glDualExp_snd Y i j))
private theorem chtMap_inl_conj_chtDualExp (x : ChtGroup n R) (X : Matrix (Fin n) (Fin n) R) :
  chtMap (TrivSqZeroExt.inlHom R R) x * chtDualExp X * (chtMap (TrivSqZeroExt.inlHom R R) x)⁻¹ =
  chtDualExp (polarizedAdjAct x X) := by
  rw [mul_inv_eq_iff_eq_mul]
  let ι := TrivSqZeroExt.inlHom R R
  rcases x with ⟨gx, ax, ex⟩
  rcases zmod_two_cases ex with rfl | rfl
  · rw [polarizedAdjAct_connected]
    change (⟨GeneralLinearGroup.map ι gx, Units.map ι.toMonoidHom ax, 0⟩ : ChtGroup n _) *
      ⟨(chtDualExp X).gl, 1, 0⟩ = ⟨(chtDualExp (gx.1 * X * (gx⁻¹).1)).gl, 1, 0⟩ *
      ⟨GeneralLinearGroup.map ι gx, _, 0⟩
    rw [mul_mk_zero, mul_mk_zero, mul_one, one_mul]
    refine chtGroup_ext (Units.ext ?_) rfl rfl
    change gx.1.map ι * (1 + X.map TrivSqZeroExt.inr) = (1 + (gx.1 * X * (gx⁻¹).1).map
      TrivSqZeroExt.inr) * gx.1.map ι
    rw [Matrix.mul_add, Matrix.add_mul, mul_one, one_mul, map_dualScalar_mul_inr,
      map_inr_mul_dualScalar, mul_assoc, Units.inv_mul, mul_one]
  · rw [polarizedAdjAct_odd]
    change (⟨GeneralLinearGroup.map ι gx, Units.map ι.toMonoidHom ax, 1⟩ : ChtGroup n _) *
      ⟨(chtDualExp X).gl, 1, 0⟩ = ⟨(chtDualExp (-(gx.1 * X.transpose * (gx⁻¹).1))).gl, 1, 0⟩ *
      ⟨GeneralLinearGroup.map ι gx, _, 1⟩
    rw [mul_mk_one_zero, mul_mk_zero, mul_one, one_mul, chtTheta_unit_one]
    refine chtGroup_ext (Units.ext ?_) rfl rfl
    change gx.1.map ι * (1 - X.map (TrivSqZeroExt.inr : R → DualNumber R)).transpose = (1 +
      (-(gx.1 * X.transpose * (gx⁻¹).1)).map TrivSqZeroExt.inr) * gx.1.map ι
    rw [Matrix.transpose_sub, Matrix.transpose_one, ← Matrix.transpose_map,
      (Matrix.ext fun _ _ ↦ by simp [sub_eq_add_neg] :
        1 - X.transpose.map (TrivSqZeroExt.inr : R → DualNumber R) = 1 + (-X.transpose).map
          TrivSqZeroExt.inr),
      Matrix.mul_add, Matrix.add_mul, mul_one, one_mul, map_dualScalar_mul_inr,
        map_inr_mul_dualScalar, Matrix.mul_neg, Matrix.neg_mul, mul_assoc, Units.inv_mul, mul_one]
theorem polarizedAdjAct_mul (x y : ChtGroup n R) (X : Matrix (Fin n) (Fin n) R) : polarizedAdjAct
  (x * y) X = polarizedAdjAct x (polarizedAdjAct y X) := chtDualExp_injective <| by
    rw [← chtMap_inl_conj_chtDualExp, ← chtMap_inl_conj_chtDualExp, ← chtMap_inl_conj_chtDualExp,
      map_mul, mul_inv_rev]
    simp only [mul_assoc]
end DualNumberTangent
private theorem chtDualExp_zero (n : ℕ) (R : Type*) [CommRing R] : chtDualExp (0 : Matrix (Fin n)
  (Fin n) R) = 1 := chtGroup_ext (Units.ext (Matrix.ext fun _ _ ↦ add_zero _)) rfl rfl
section SelmerRankNullity
variable {n : ℕ} {k Γ : Type*} [CommRing k] [Group Γ]
/-- Submodule Z^1(Gamma, ad rBar) of inhomogeneous polarized 1-cocycles into M_n(k). -/
def polarizedCocycleSubmod (rBar : Γ →* ChtGroup n k) : Submodule k (Γ → Matrix (Fin n) (Fin n) k)
  := ⟨⟨⟨{c | ∀ γ₁ γ₂ : Γ, c (γ₁ * γ₂) = c γ₁ + polarizedAdjAct (rBar γ₁) (c γ₂)}, fun {_ _} h₁ h₂
  γ₁ γ₂ ↦ by
      simp only [Pi.add_apply, h₁ γ₁ γ₂, h₂ γ₁ γ₂, map_add]
      abel⟩, fun _ _ ↦ (by simp)⟩,
   fun a {_} hc γ₁ γ₂ ↦ (by simp only [Pi.smul_apply, hc γ₁ γ₂, map_smul, smul_add])⟩
/-- Selmer 1-cocycle submodule Z^1_S(Gamma, ad rBar) vanishing on unramified inertia. -/
def selmerCocycleSubmod (P : PolarizedRep n k Γ) : Submodule k (Γ → Matrix (Fin n) (Fin n) k) :=
  ⟨⟨⟨{c | c ∈ polarizedCocycleSubmod P.rep ∧ ∀ γ ∈ P.inertia, c γ = 0}, fun {_ _} h₁ h₂ ↦
  ⟨(polarizedCocycleSubmod P.rep).add_mem h₁.1 h₂.1, fun γ hγ ↦
  (by simp [h₁.2 γ hγ, h₂.2 γ hγ])⟩⟩, ⟨(polarizedCocycleSubmod P.rep).zero_mem, fun _ _ ↦ rfl⟩⟩,
  fun a {_} hc ↦ ⟨(polarizedCocycleSubmod P.rep).smul_mem a hc.1, fun γ hγ ↦
  (by simp [hc.2 γ hγ])⟩⟩
/-- Strict k-linear coboundary map X -> (gamma -> Ad(rBar gamma) X - X) on M_n(k). -/
def coboundaryLinearMap (rBar : Γ →* ChtGroup n k) : Matrix (Fin n) (Fin n) k →ₗ[k] (Γ → Matrix
  (Fin n) (Fin n) k) := ⟨⟨fun X γ ↦ polarizedAdjAct (rBar γ) X - X, fun _ _ ↦ funext fun _ ↦ by
    simp only [map_add, Pi.add_apply]
    abel⟩, fun _ _ ↦ funext fun _ ↦
      (by simp only [map_smul, RingHom.id_apply, Pi.smul_apply, smul_sub])⟩
/-- Strict 1-coboundary submodule B^1(Gamma, ad rBar) as the range of coboundaryLinearMap. -/
def coboundarySubmod (rBar : Γ →* ChtGroup n k) : Submodule k (Γ → Matrix (Fin n) (Fin n) k) :=
  LinearMap.range (coboundaryLinearMap rBar)
theorem coboundary_le_selmer (P : PolarizedRep n k Γ) (hinert : ∀ γ ∈ P.inertia, P.rep γ = 1) :
  coboundarySubmod P.rep ≤ selmerCocycleSubmod P ∧ selmerCocycleSubmod P ≤ polarizedCocycleSubmod
  P.rep := ⟨fun _ ⟨X, hX⟩ ↦ hX ▸ ⟨fun γ₁ γ₂ ↦ by
      dsimp [coboundaryLinearMap]
      rw [map_mul, polarizedAdjAct_mul, map_sub]
      abel,
    fun γ hγ ↦ (congrArg (· - X) ((congrArg (fun u ↦ polarizedAdjAct u X) (hinert γ hγ)).trans
      (polarizedAdjAct_one X))).trans (sub_self X)⟩, fun _ hc ↦ hc.1⟩
/-- Concrete Selmer Zariski tangent space H^1_S(Gamma, ad rBar) = Z^1_S / B^1. -/
def SelmerTangent (P : PolarizedRep n k Γ) : Type _ := (selmerCocycleSubmod P) ⧸ (coboundarySubmod
  P.rep).comap (selmerCocycleSubmod P).subtype
/-- Additive group structure on the Selmer Zariski tangent quotient SelmerTangent P. -/
scoped instance instAddCGSelmerTangent (P : PolarizedRep n k Γ) : AddCommGroup (SelmerTangent P)
  := Submodule.Quotient.addCommGroup _
/-- Module structure over k on the Selmer Zariski tangent quotient SelmerTangent P. -/
scoped instance instModuleSelmerTangent (P : PolarizedRep n k Γ) : Module k (SelmerTangent P) :=
  Submodule.Quotient.module _
end SelmerRankNullity
section SelmerFieldRankNullity
variable {n : ℕ} {k₀ Γ : Type*} [Field k₀] [Group Γ]
theorem finrank_coboundary_eq_sub (rBar : Γ →* ChtGroup n k₀) : Module.finrank k₀ (polarizedH0
  rBar) ≤ n ^ 2 ∧ Module.finrank k₀ (coboundarySubmod rBar) = n ^ 2 - Module.finrank k₀
  (polarizedH0 rBar) := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (coboundaryLinearMap rBar)
  rw [(Submodule.ext fun _ ↦ (by simp [coboundaryLinearMap, polarizedH0, funext_iff, sub_eq_zero])
    : LinearMap.ker (coboundaryLinearMap rBar) = polarizedH0 rBar), Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self, mul_one, ← pow_two] at hsum
  exact ⟨by omega, by
    change Module.finrank k₀ (LinearMap.range (coboundaryLinearMap rBar)) = _
    omega⟩
theorem finrank_coboundary_of_h0_bot {rBar : Γ →* ChtGroup n k₀} (h0 : polarizedH0 rBar = ⊥) :
  Module.finrank k₀ (coboundarySubmod rBar) = n ^ 2 := by
  rw [(finrank_coboundary_eq_sub rBar).2, h0, finrank_bot, Nat.sub_zero]
/-- Finite-dimensionality of SelmerTangent P inherited from finite-dimensional Z^1_S. -/
scoped instance instFinDimSelmerTangent (P : PolarizedRep n k₀ Γ) [FiniteDimensional k₀
  (selmerCocycleSubmod P)] : FiniteDimensional k₀ (SelmerTangent P) := Module.Finite.quotient k₀ _
theorem finrank_selmerTangent_eq (P : PolarizedRep n k₀ Γ) [FiniteDimensional k₀
  (selmerCocycleSubmod P)] (hP : IsCompatiblePolRep P) : Module.finrank k₀ (coboundarySubmod
  P.rep) ≤ Module.finrank k₀ (selmerCocycleSubmod P) ∧ Module.finrank k₀ (SelmerTangent P) =
  Module.finrank k₀ (selmerCocycleSubmod P) - Module.finrank k₀ (coboundarySubmod P.rep) := by
  have hq := Submodule.finrank_quotient_add_finrank ((coboundarySubmod P.rep).comap
    (selmerCocycleSubmod P).subtype)
  rw [LinearEquiv.finrank_eq (⟨⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun y ↦
    ⟨⟨y.1, (coboundary_le_selmer P hP.2).1 y.2⟩, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    ((coboundarySubmod P.rep).comap (selmerCocycleSubmod P).subtype) ≃ₗ[k₀] coboundarySubmod
    P.rep)] at hq
  change Module.finrank k₀ (SelmerTangent P) + _ = _ at hq
  omega
end SelmerFieldRankNullity
/-- Explicit k-algebra augmentation DualNumber k ->_k k projecting onto fst. -/
def dualAugHom (k : Type*) [CommRing k] : DualNumber k →ₐ[k] k := TrivSqZeroExt.fstHom k k k
section ArtinFiberProduct
variable {n : ℕ} {k Γ : Type*} [CommRing k] [Group Γ]
private theorem glMap_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (g : B →+* C) (f
  : A →+* B) (u : GL (Fin n) A) : GeneralLinearGroup.map (g.comp f) u = GeneralLinearGroup.map g
  (GeneralLinearGroup.map f u) := Units.ext (Matrix.ext fun _ _ ↦ rfl)
/-- Selmer-polarized lift condition fixing residual reduction, multiplier lift, and inertia. -/
def IsSelmerPolLift {A : Type*} [CommRing A] [Algebra k A] (P : PolarizedRep n k Γ) (aug : A →ₐ[k]
  k) (r : Γ →* ChtGroup n A) : Prop := ((∀ γ : Γ, chtMap aug.toRingHom (r γ) = P.rep γ) ∧ (∀ γ :
  Γ, chtMultiplier (r γ) = Units.map (algebraMap k A).toMonoidHom (P.multChar γ))) ∧ ∀ γ ∈
  P.inertia, r γ = 1
/-- Strict equivalence of polarized lifts by conjugation in ker(GL_n(A) -> GL_n(k)). -/
def AreStrictlyEquiv {A : Type*} [CommRing A] [Algebra k A] (aug : A →ₐ[k] k) (r₁ r₂ : Γ →*
  ChtGroup n A) : Prop := ∃ g : GL (Fin n) A, GeneralLinearGroup.map aug.toRingHom g = 1 ∧ ∀ γ :
  Γ, r₂ γ = chtOfGL g * r₁ γ * (chtOfGL g)⁻¹
/-- Set of strict equivalence classes D_S(A) of Selmer-polarized lifts over (A, aug). -/
def PolarizedDef {A : Type*} [CommRing A] [Algebra k A] (P : PolarizedRep n k Γ) (aug : A →ₐ[k] k)
  : Type _ := Quot fun x y : {r : Γ →* ChtGroup n A // IsSelmerPolLift P aug r} ↦ AreStrictlyEquiv
  aug x.1 y.1
private theorem polarDef_eq_iff {A : Type*} [CommRing A] [Algebra k A] {P : PolarizedRep n k Γ}
  {aug : A →ₐ[k] k} (x y : {r : Γ →* ChtGroup n A // IsSelmerPolLift P aug r}) : (Quot.mk (fun a b
  : {r : Γ →* ChtGroup n A // IsSelmerPolLift P aug r} ↦ AreStrictlyEquiv aug a.1 b.1) x :
  PolarizedDef P aug) = Quot.mk _ y ↔ AreStrictlyEquiv aug x.1 y.1 := by
  let s : Setoid {r : Γ →* ChtGroup n A // IsSelmerPolLift P aug r} := ⟨fun a b ↦ AreStrictlyEquiv
    aug a.1 b.1,
      ⟨fun a ↦ ⟨1, map_one _, fun _ ↦ by simp⟩,
       fun ⟨g, hg, hc⟩ ↦ ⟨g⁻¹, by rw [map_inv, hg, inv_one], fun γ ↦ by simp [hc γ, mul_assoc]⟩,
       fun ⟨g₁, hg₁, hc₁⟩ ⟨g₂, hg₂, hc₂⟩ ↦ ⟨g₂ * g₁, by rw [map_mul, hg₂, hg₁, mul_one],
          fun γ ↦ by simp [hc₂ γ, hc₁ γ, mul_assoc]⟩⟩⟩
  exact @Quotient.eq _ s x y
private def conjChtHom {A : Type*} [CommRing A] (g : GL (Fin n) A) : ChtGroup n A →* ChtGroup n A
  := ⟨⟨fun x ↦ chtOfGL g * x * (chtOfGL g)⁻¹, (by simp)⟩, fun _ _ ↦
  (by simp only [mul_assoc, inv_mul_cancel_left])⟩
/-- Functorial pushforward of a Selmer-polarized lift along an augmented k-AlgHom. -/
def polarizedLiftMap {A' A : Type*} [CommRing A'] [Algebra k A'] [CommRing A] [Algebra k A] {P :
  PolarizedRep n k Γ} {aug' : A' →ₐ[k] k} {aug : A →ₐ[k] k} (φ : A' →ₐ[k] A) (haug : aug.comp φ =
  aug') (x : {r : Γ →* ChtGroup n A' // IsSelmerPolLift P aug' r}) : {r : Γ →* ChtGroup n A //
  IsSelmerPolLift P aug r} := ⟨(chtMap φ.toRingHom).comp x.1, ⟨⟨fun γ ↦ (chtMap_comp aug.toRingHom
  φ.toRingHom (x.1 γ)).symm.trans (by
        rw [(RingHom.ext (AlgHom.congr_fun haug) : aug.toRingHom.comp φ.toRingHom =
          aug'.toRingHom), x.2.1.1 γ]),
    fun γ ↦ (chtMultiplier_chtMap φ.toRingHom (x.1 γ)).trans ((congrArg _ (x.2.1.2 γ)).trans
      (Units.ext (φ.commutes (P.multChar γ : k))))⟩, fun γ hγ ↦ (congrArg (chtMap φ.toRingHom)
      (x.2.2 γ hγ)).trans (map_one _)⟩⟩
/-- Covariant pushforward on PolarizedDef induced by an augmentation-compatible AlgHom. -/
def polarizedDefMap {A' A : Type*} [CommRing A'] [Algebra k A'] [CommRing A] [Algebra k A] (P :
  PolarizedRep n k Γ) {aug' : A' →ₐ[k] k} {aug : A →ₐ[k] k} (φ : A' →ₐ[k] A) (haug : aug.comp φ =
  aug') : PolarizedDef P aug' → PolarizedDef P aug := Quot.lift (fun x ↦ Quot.mk _
  (polarizedLiftMap φ haug x)) fun x y ⟨g, hg, hc⟩ ↦ by
    refine (polarDef_eq_iff _ _).mpr ⟨GeneralLinearGroup.map φ.toRingHom g, by
        rw [← glMap_comp, (RingHom.ext (AlgHom.congr_fun haug) : aug.toRingHom.comp φ.toRingHom =
          aug'.toRingHom), hg],
      fun γ ↦ by
        change chtMap φ.toRingHom (y.1 γ) = _
        rw [hc γ, map_mul, map_mul, map_inv, chtMap_chtOfGL]
        rfl⟩
section ArtinPullbackOps
variable {A₁ A₂ A₀ : Type*} [CommRing A₁] [Algebra k A₁] [CommRing A₂] [Algebra k A₂]
  [CommRing A₀] [Algebra k A₀]
/-- Concrete k-subalgebra {(x, y) : A_1 x A_2 | f_1 x = f_2 y} over A_0. -/
def artinPullbackAlg (f₁ : A₁ →ₐ[k] A₀) (f₂ : A₂ →ₐ[k] A₀) : Subalgebra k (A₁ × A₂) := ⟨⟨⟨⟨{p : A₁
  × A₂ | f₁ p.1 = f₂ p.2}, fun {a b} ha hb ↦ (map_mul f₁ a.1 b.1).trans ((congrArg₂ (· * ·) ha
  hb).trans (map_mul f₂ a.2 b.2).symm)⟩, (map_one f₁).trans (map_one f₂).symm⟩, fun {a b} ha hb ↦
  (map_add f₁ a.1 b.1).trans ((congrArg₂ (· + ·) ha hb).trans (map_add f₂ a.2 b.2).symm),
  (map_zero f₁).trans (map_zero f₂).symm⟩, fun r ↦ (f₁.commutes r).trans (f₂.commutes r).symm⟩
/-- First projection k-algebra homomorphism from artinPullbackAlg f_1 f_2 to A_1. -/
def pullbackFst (f₁ : A₁ →ₐ[k] A₀) (f₂ : A₂ →ₐ[k] A₀) : ↥(artinPullbackAlg f₁ f₂) →ₐ[k] A₁ :=
  (AlgHom.fst k A₁ A₂).comp (artinPullbackAlg f₁ f₂).val
/-- Second projection k-algebra homomorphism from artinPullbackAlg f_1 f_2 to A_2. -/
def pullbackSnd (f₁ : A₁ →ₐ[k] A₀) (f₂ : A₂ →ₐ[k] A₀) : ↥(artinPullbackAlg f₁ f₂) →ₐ[k] A₂ :=
  (AlgHom.snd k A₁ A₂).comp (artinPullbackAlg f₁ f₂).val
/-- Induced augmentation k-algebra homomorphism on artinPullbackAlg f_1 f_2. -/
def pullbackAug (f₁ : A₁ →ₐ[k] A₀) (f₂ : A₂ →ₐ[k] A₀) (aug₁ : A₁ →ₐ[k] k) : ↥(artinPullbackAlg f₁
  f₂) →ₐ[k] k := aug₁.comp (pullbackFst f₁ f₂)
theorem artinPullback_comm (f₁ : A₁ →ₐ[k] A₀) (f₂ : A₂ →ₐ[k] A₀) (aug₁ : A₁ →ₐ[k] k) : (1 : A₁ ×
  A₂) ∈ artinPullbackAlg f₁ f₂ ∧ f₁.comp (pullbackFst f₁ f₂) = f₂.comp (pullbackSnd f₁ f₂) ∧
  (aug₁.comp (AlgHom.fst k A₁ A₂)).comp (artinPullbackAlg f₁ f₂).val = pullbackAug f₁ f₂ aug₁ :=
  ⟨(artinPullbackAlg f₁ f₂).one_mem, AlgHom.ext fun p ↦ p.2, AlgHom.ext fun _ ↦ rfl⟩
private def chtPullbackMk (f₁ : A₁ →ₐ[k] A₀) (f₂ : A₂ →ₐ[k] A₀) (x₁ : ChtGroup n A₁) (x₂ :
  ChtGroup n A₂) (hx : chtMap f₁.toRingHom x₁ = chtMap f₂.toRingHom x₂) : ChtGroup n
  ↥(artinPullbackAlg f₁ f₂) :=
  let φ₁ := (pullbackFst f₁ f₂).toRingHom
  let φ₂ := (pullbackSnd f₁ f₂).toRingHom
  let hgl : GeneralLinearGroup.map f₁.toRingHom x₁.gl = GeneralLinearGroup.map f₂.toRingHom x₂.gl
    := congrArg ChtGroup.gl hx
  let hi : GeneralLinearGroup.map f₁.toRingHom x₁.gl⁻¹ =
      GeneralLinearGroup.map f₂.toRingHom x₂.gl⁻¹ := by rw [map_inv, map_inv, hgl]
  let hmu : Units.map f₁.toRingHom.toMonoidHom x₁.mult = Units.map f₂.toRingHom.toMonoidHom
    x₂.mult := congrArg ChtGroup.mult hx
  have hmul : ∀ P Q : Matrix (Fin n) (Fin n) ↥(artinPullbackAlg f₁ f₂), φ₁.mapMatrix P *
    φ₁.mapMatrix Q = 1 → φ₂.mapMatrix P * φ₂.mapMatrix Q = 1 → P * Q = 1 := fun P Q h1 h2 ↦
    Matrix.ext fun i j ↦ Subtype.ext (Prod.ext (congrFun (congrFun ((map_mul φ₁.mapMatrix P
    Q).trans (h1.trans (map_one φ₁.mapMatrix).symm)) i) j) (congrFun (congrFun ((map_mul
    φ₂.mapMatrix P Q).trans (h2.trans (map_one φ₂.mapMatrix).symm)) i) j))
  ⟨⟨Matrix.of fun i j ↦ ⟨(x₁.gl.1 i j, x₂.gl.1 i j), congrFun (congrFun (congrArg (fun u : GL (Fin
    n) A₀ ↦ u.1) hgl) i) j⟩, Matrix.of fun i j ↦ ⟨((x₁.gl⁻¹).1 i j, (x₂.gl⁻¹).1 i j), congrFun
    (congrFun (congrArg (fun u : GL (Fin n) A₀ ↦ u.1) hi) i) j⟩, hmul _ _ x₁.gl.val_inv
    x₂.gl.val_inv, hmul _ _ x₁.gl.inv_val x₂.gl.inv_val⟩, ⟨⟨((x₁.mult : A₁), (x₂.mult : A₂)),
    congrArg Units.val hmu⟩, ⟨(((x₁.mult⁻¹ : A₁ˣ) : A₁), ((x₂.mult⁻¹ : A₂ˣ) : A₂)),
      congrArg Units.val (by rw [map_inv, map_inv, hmu] :
        Units.map f₁.toRingHom.toMonoidHom x₁.mult⁻¹ = Units.map f₂.toRingHom.toMonoidHom
          x₂.mult⁻¹)⟩,
    Subtype.ext (Prod.ext (Units.mul_inv _) (Units.mul_inv _)), Subtype.ext (Prod.ext
      (Units.inv_mul _) (Units.inv_mul _))⟩, x₁.parity⟩
private theorem chtPullback_ext {f₁ : A₁ →ₐ[k] A₀} {f₂ : A₂ →ₐ[k] A₀} {a b : ChtGroup n
  ↥(artinPullbackAlg f₁ f₂)} (h1 : chtMap (pullbackFst f₁ f₂).toRingHom a = chtMap (pullbackFst f₁
  f₂).toRingHom b) (h2 : chtMap (pullbackSnd f₁ f₂).toRingHom a = chtMap (pullbackSnd f₁
  f₂).toRingHom b) : a = b := chtGroup_ext (Units.ext (Matrix.ext fun i j ↦ Subtype.ext (Prod.ext
  (congrFun (congrFun (congrArg (fun u : ChtGroup n A₁ ↦ u.gl.1) h1) i) j) (congrFun (congrFun
  (congrArg (fun u : ChtGroup n A₂ ↦ u.gl.1) h2) i) j)))) (Units.ext (Subtype.ext (Prod.ext
  (congrArg (fun u : ChtGroup n A₁ ↦ (u.mult : A₁)) h1) (congrArg (fun u : ChtGroup n A₂ ↦ (u.mult
  : A₂)) h2)))) (congrArg (fun u : ChtGroup n A₁ ↦ u.parity) h1)
private theorem chtMap_fst_pullbackMk (f₁ : A₁ →ₐ[k] A₀) (f₂ : A₂ →ₐ[k] A₀) (x₁ : ChtGroup n A₁)
  (x₂ : ChtGroup n A₂) (hx : chtMap f₁.toRingHom x₁ = chtMap f₂.toRingHom x₂) : chtMap
  (pullbackFst f₁ f₂).toRingHom (chtPullbackMk f₁ f₂ x₁ x₂ hx) = x₁ := chtGroup_ext (Units.ext
  (Matrix.ext fun _ _ ↦ rfl)) (Units.ext rfl) rfl
private theorem chtMap_snd_pullbackMk (f₁ : A₁ →ₐ[k] A₀) (f₂ : A₂ →ₐ[k] A₀) (x₁ : ChtGroup n A₁)
  (x₂ : ChtGroup n A₂) (hx : chtMap f₁.toRingHom x₁ = chtMap f₂.toRingHom x₂) : chtMap
  (pullbackSnd f₁ f₂).toRingHom (chtPullbackMk f₁ f₂ x₁ x₂ hx) = x₂ := chtGroup_ext (Units.ext
  (Matrix.ext fun _ _ ↦ rfl)) (Units.ext rfl) (congrArg (fun u : ChtGroup n A₀ ↦ u.parity) hx)
/-- Fiber-product comparison map D_S(A_1 x_{A_0} A_2) -> D_S(A_1) x_{D_S(A_0)} D_S(A_2). -/
def polarizedPullbackMap (P : PolarizedRep n k Γ) {aug₁ : A₁ →ₐ[k] k} {aug₂ : A₂ →ₐ[k] k} {aug₀ :
  A₀ →ₐ[k] k} (f₁ : A₁ →ₐ[k] A₀) (f₂ : A₂ →ₐ[k] A₀) (ha₁ : aug₀.comp f₁ = aug₁) (ha₂ : aug₀.comp
  f₂ = aug₂) : PolarizedDef P (pullbackAug f₁ f₂ aug₁) → {q : PolarizedDef P aug₁ × PolarizedDef P
  aug₂ // polarizedDefMap P f₁ ha₁ q.1 = polarizedDefMap P f₂ ha₂ q.2} := fun z ↦
  ⟨(polarizedDefMap P (pullbackFst f₁ f₂) rfl z, polarizedDefMap P (pullbackSnd f₁ f₂) (AlgHom.ext
  fun p ↦ by
      change aug₂ p.1.2 = aug₁ p.1.1
      rw [← ha₂, ← ha₁]
      exact congrArg aug₀ p.2.symm) z), by
    induction z using Quot.ind with
    | _ x =>
      refine congrArg (Quot.mk _) (Subtype.ext (MonoidHom.ext fun γ ↦ ?_))
      change chtMap f₁.toRingHom (chtMap (pullbackFst f₁ f₂).toRingHom (x.1 γ)) = chtMap
        f₂.toRingHom (chtMap (pullbackSnd f₁ f₂).toRingHom (x.1 γ))
      rw [← chtMap_comp, ← chtMap_comp, (RingHom.ext fun p ↦ p.2 : f₁.toRingHom.comp (pullbackFst
        f₁ f₂).toRingHom = f₂.toRingHom.comp (pullbackSnd f₁ f₂).toRingHom)]⟩
private def pullbackSelmerLift {P : PolarizedRep n k Γ} {aug₁ : A₁ →ₐ[k] k} {aug₂ : A₂ →ₐ[k] k}
  (f₁ : A₁ →ₐ[k] A₀) (f₂ : A₂ →ₐ[k] A₀) (x₁ : {r : Γ →* ChtGroup n A₁ // IsSelmerPolLift P aug₁
  r}) (x₂ : {r : Γ →* ChtGroup n A₂ // IsSelmerPolLift P aug₂ r}) (hr : ∀ γ : Γ, chtMap
  f₁.toRingHom (x₁.1 γ) = chtMap f₂.toRingHom (x₂.1 γ)) : {r : Γ →* ChtGroup n ↥(artinPullbackAlg
  f₁ f₂) // IsSelmerPolLift P (pullbackAug f₁ f₂ aug₁) r} :=
  let φ₁ := (pullbackFst f₁ f₂).toRingHom
  let φ₂ := (pullbackSnd f₁ f₂).toRingHom
  ⟨⟨⟨fun γ ↦ chtPullbackMk f₁ f₂ (x₁.1 γ) (x₂.1 γ) (hr γ), chtPullback_ext
    (by rw [chtMap_fst_pullbackMk, map_one, map_one])
    (by rw [chtMap_snd_pullbackMk, map_one, map_one])⟩, fun a b ↦ chtPullback_ext (by
        rw [chtMap_fst_pullbackMk, map_mul, map_mul, chtMap_fst_pullbackMk,
          chtMap_fst_pullbackMk])
      (by
        rw [chtMap_snd_pullbackMk, map_mul, map_mul, chtMap_snd_pullbackMk,
          chtMap_snd_pullbackMk])⟩,
   ⟨⟨fun γ ↦ (chtMap_comp aug₁.toRingHom φ₁ (chtPullbackMk f₁ f₂ _ _ (hr γ))).trans ((congrArg _
     (chtMap_fst_pullbackMk _ _ _ _ _)).trans (x₁.2.1.1 γ)), fun γ ↦ Units.ext (Subtype.ext
     (Prod.ext (congrArg Units.val ((chtMultiplier_chtMap φ₁ _).symm.trans ((congrArg
     chtMultiplier (chtMap_fst_pullbackMk f₁ f₂ _ _ (hr γ))).trans (x₁.2.1.2 γ)))) (congrArg
     Units.val ((chtMultiplier_chtMap φ₂ _).symm.trans ((congrArg chtMultiplier
     (chtMap_snd_pullbackMk f₁ f₂ _ _ (hr γ))).trans (x₂.2.1.2 γ))))))⟩, fun γ hγ ↦
     chtPullback_ext ((chtMap_fst_pullbackMk f₁ f₂ _ _ (hr γ)).trans ((x₁.2.2 γ hγ).trans (map_one
     _).symm)) ((chtMap_snd_pullbackMk f₁ f₂ _ _ (hr γ)).trans ((x₂.2.2 γ hγ).trans (map_one
     _).symm))⟩⟩
private theorem polarizedPullbackMap_injective {P : PolarizedRep n k Γ} {aug₁ : A₁ →ₐ[k] k} {aug₂
  : A₂ →ₐ[k] k} {aug₀ : A₀ →ₐ[k] k} (f₁ : A₁ →ₐ[k] A₀) (f₂ : A₂ →ₐ[k] A₀) (ha₁ : aug₀.comp f₁ =
  aug₁) (ha₂ : aug₀.comp f₂ = aug₂) (hLift : ∀ (r₂ : Γ →* ChtGroup n A₂), IsSelmerPolLift P aug₂
  r₂ → ∀ z₀ : GL (Fin n) A₀, GeneralLinearGroup.map aug₀.toRingHom z₀ = 1 → (∀ γ : Γ, chtOfGL z₀ *
  chtMap f₂.toRingHom (r₂ γ) * (chtOfGL z₀)⁻¹ = chtMap f₂.toRingHom (r₂ γ)) → ∃ z₂ : GL (Fin n)
  A₂, GeneralLinearGroup.map aug₂.toRingHom z₂ = 1 ∧ GeneralLinearGroup.map f₂.toRingHom z₂ = z₀ ∧
  ∀ γ : Γ, chtOfGL z₂ * r₂ γ * (chtOfGL z₂)⁻¹ = r₂ γ) : Function.Injective (polarizedPullbackMap P
  f₁ f₂ ha₁ ha₂) := Quot.ind fun x ↦ Quot.ind fun y hxy ↦ by
    rcases (polarDef_eq_iff _ _).mp (congrArg (fun u ↦ u.1.1) hxy) with ⟨g₁, hg₁, hc₁⟩
    rcases (polarDef_eq_iff _ _).mp (congrArg (fun u ↦ u.1.2) hxy) with ⟨g₂, hg₂, hc₂⟩
    apply (polarDef_eq_iff _ _).mpr
    let z₀ := (GeneralLinearGroup.map f₂.toRingHom g₂)⁻¹ * GeneralLinearGroup.map f₁.toRingHom g₁
    have hz₀_aug : GeneralLinearGroup.map aug₀.toRingHom z₀ = 1 := by
      rw [map_mul, map_inv, ← glMap_comp, (RingHom.ext (AlgHom.congr_fun ha₂) :
        aug₀.toRingHom.comp f₂.toRingHom = aug₂.toRingHom), hg₂, inv_one, one_mul, ← glMap_comp,
        (RingHom.ext (AlgHom.congr_fun ha₁) : aug₀.toRingHom.comp f₁.toRingHom = aug₁.toRingHom),
        hg₁]
    let φ₁ := (pullbackFst f₁ f₂).toRingHom
    let φ₂ := (pullbackSnd f₁ f₂).toRingHom
    have hf12 : ∀ r : ChtGroup n ↥(artinPullbackAlg f₁ f₂), chtMap f₁.toRingHom (chtMap φ₁ r) =
      chtMap f₂.toRingHom (chtMap φ₂ r) := fun r ↦ by
      rw [← chtMap_comp, ← chtMap_comp, (RingHom.ext fun p ↦ p.2 : f₁.toRingHom.comp φ₁ =
        f₂.toRingHom.comp φ₂)]
    have hsnd : aug₂.comp (pullbackSnd f₁ f₂) = pullbackAug f₁ f₂ aug₁ := AlgHom.ext fun p ↦ by
      change aug₂ p.1.2 = aug₁ p.1.1
      rw [← ha₂, ← ha₁]
      exact congrArg aug₀ p.2.symm
    let r₂Lift := polarizedLiftMap (pullbackSnd f₁ f₂) hsnd x
    have hz₀_comm : ∀ γ : Γ, chtOfGL z₀ * chtMap f₂.toRingHom (r₂Lift.1 γ) * (chtOfGL z₀)⁻¹ =
      chtMap f₂.toRingHom (r₂Lift.1 γ) := fun γ ↦ by
      let c₁ := chtOfGL (GeneralLinearGroup.map f₁.toRingHom g₁)
      let c₂ := chtOfGL (GeneralLinearGroup.map f₂.toRingHom g₂)
      have hy1 : chtMap f₁.toRingHom (chtMap φ₁ (y.1 γ)) = chtMap f₁.toRingHom (chtOfGL g₁ *
        chtMap φ₁ (x.1 γ) * (chtOfGL g₁)⁻¹) := congrArg (chtMap f₁.toRingHom) (hc₁ γ)
      have hy2 : chtMap f₂.toRingHom (chtMap φ₂ (y.1 γ)) = chtMap f₂.toRingHom (chtOfGL g₂ *
        r₂Lift.1 γ * (chtOfGL g₂)⁻¹) := congrArg (chtMap f₂.toRingHom) (hc₂ γ)
      rw [hf12 (y.1 γ), map_mul, map_mul, map_inv, chtMap_chtOfGL, hf12 (x.1 γ)] at hy1
      rw [map_mul, map_mul, map_inv, chtMap_chtOfGL] at hy2
      have hmid : c₁ * chtMap f₂.toRingHom (r₂Lift.1 γ) * c₁⁻¹ = c₂ * chtMap f₂.toRingHom
        (r₂Lift.1 γ) * c₂⁻¹ := hy1.symm.trans hy2
      rw [map_mul chtOfGL, map_inv chtOfGL, mul_inv_rev, inv_inv,
        (by simp only [mul_assoc] : c₂⁻¹ * c₁ * chtMap f₂.toRingHom (r₂Lift.1 γ) * (c₁⁻¹ * c₂) =
          c₂⁻¹ * (c₁ * chtMap f₂.toRingHom (r₂Lift.1 γ) * c₁⁻¹) * c₂), hmid]
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    rcases hLift r₂Lift.1 r₂Lift.2 z₀ hz₀_aug hz₀_comm with ⟨z₂, _, hz₂_f₂, hz₂_comm⟩
    let cP := chtPullbackMk f₁ f₂ (chtOfGL g₁) (chtOfGL (g₂ * z₂)) (by
      rw [chtMap_chtOfGL, chtMap_chtOfGL, map_mul, hz₂_f₂]
      simp [z₀])
    refine ⟨cP.gl, hg₁, fun γ ↦ chtPullback_ext ?_ ?_⟩
    · rw [(chtGroup_ext rfl rfl rfl : chtOfGL cP.gl = cP), map_mul, map_mul, map_inv,
        chtMap_fst_pullbackMk]
      exact hc₁ γ
    · rw [(chtGroup_ext rfl rfl rfl : chtOfGL cP.gl = cP), map_mul, map_mul, map_inv,
        chtMap_snd_pullbackMk, map_mul chtOfGL, mul_inv_rev]
      refine (hc₂ γ).trans ((congrArg (fun u ↦ chtOfGL g₂ * u * (chtOfGL g₂)⁻¹) (hz₂_comm
        γ).symm).trans ?_)
      dsimp [r₂Lift, polarizedLiftMap]
      simp only [mul_assoc]
private theorem polarizedPullbackMap_surjective {P : PolarizedRep n k Γ} {aug₁ : A₁ →ₐ[k] k} {aug₂
  : A₂ →ₐ[k] k} {aug₀ : A₀ →ₐ[k] k} (f₁ : A₁ →ₐ[k] A₀) (f₂ : A₂ →ₐ[k] A₀) (ha₁ : aug₀.comp f₁ =
  aug₁) (ha₂ : aug₀.comp f₂ = aug₂) (hsurjGL : ∀ g₀ : GL (Fin n) A₀, GeneralLinearGroup.map
  aug₀.toRingHom g₀ = 1 → ∃ g₂ : GL (Fin n) A₂, GeneralLinearGroup.map aug₂.toRingHom g₂ = 1 ∧
  GeneralLinearGroup.map f₂.toRingHom g₂ = g₀) : Function.Surjective (polarizedPullbackMap P f₁ f₂
  ha₁ ha₂) := by
  rintro ⟨⟨d₁, d₂⟩, hd⟩
  rcases Quot.exists_rep d₁, Quot.exists_rep d₂ with ⟨⟨x₁, rfl⟩, ⟨x₂, rfl⟩⟩
  rcases (polarDef_eq_iff _ _).mp hd with ⟨g₀, hg₀, hconj₀⟩
  rcases hsurjGL g₀⁻¹ (by rw [map_inv, hg₀, inv_one]) with ⟨g₂, hg₂_aug, hg₂_f₂⟩
  let x₂' : {r : Γ →* ChtGroup n A₂ // IsSelmerPolLift P aug₂ r} := ⟨(conjChtHom g₂).comp x₂.1,
    ⟨⟨fun γ ↦ by
          change chtMap aug₂.toRingHom (chtOfGL g₂ * x₂.1 γ * (chtOfGL g₂)⁻¹) = P.rep γ
          rw [map_mul, map_mul, map_inv, chtMap_chtOfGL, hg₂_aug, map_one, inv_one, one_mul,
            mul_one, x₂.2.1.1 γ],
        fun γ ↦ by
          change chtMultiplier (chtOfGL g₂ * x₂.1 γ * (chtOfGL g₂)⁻¹) = _
          rw [map_mul, map_mul, map_inv, show chtMultiplier (chtOfGL g₂) = 1 from rfl, inv_one,
            one_mul, mul_one, x₂.2.1.2 γ]⟩,
       fun γ hγ ↦ by
          change chtOfGL g₂ * x₂.1 γ * (chtOfGL g₂)⁻¹ = 1
          rw [x₂.2.2 γ hγ, mul_one, mul_inv_cancel]⟩⟩
  have hr_eq : ∀ γ : Γ, chtMap f₁.toRingHom (x₁.1 γ) = chtMap f₂.toRingHom (x₂'.1 γ) := fun γ ↦ by
    change chtMap f₁.toRingHom (x₁.1 γ) = chtMap f₂.toRingHom (chtOfGL g₂ * x₂.1 γ * _)
    have hc₀ : chtMap f₂.toRingHom (x₂.1 γ) = chtOfGL g₀ * chtMap f₁.toRingHom (x₁.1 γ) * (chtOfGL
      g₀)⁻¹ := hconj₀ γ
    rw [map_mul, map_mul, map_inv, chtMap_chtOfGL, hg₂_f₂, map_inv, inv_inv, hc₀]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
  refine ⟨Quot.mk _ (pullbackSelmerLift f₁ f₂ x₁ x₂' hr_eq), Subtype.ext (Prod.ext (congrArg
    (Quot.mk _) (Subtype.ext (MonoidHom.ext fun γ ↦ chtMap_fst_pullbackMk f₁ f₂ _ _ (hr_eq γ))))
      ((polarDef_eq_iff _ _).mpr ⟨g₂⁻¹, by rw [map_inv, hg₂_aug, inv_one], fun γ ↦ ?_⟩))⟩
  change x₂.1 γ = chtOfGL g₂⁻¹ * chtMap (pullbackSnd f₁ f₂).toRingHom (chtPullbackMk f₁ f₂ (x₁.1
    γ) (x₂'.1 γ) (hr_eq γ)) * _
  rw [chtMap_snd_pullbackMk, map_inv chtOfGL, inv_inv]
  change x₂.1 γ = (chtOfGL g₂)⁻¹ * (chtOfGL g₂ * x₂.1 γ * (chtOfGL g₂)⁻¹) * chtOfGL g₂
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
end ArtinPullbackOps
private theorem chtMap_dualAug_scalar (x : ChtGroup n k) : chtMap (dualAugHom k).toRingHom (chtMap
  (TrivSqZeroExt.inlHom k k) x) = x := (chtMap_comp _ _ x).symm.trans (by
    rw [(RingHom.ext fun _ ↦ rfl : (dualAugHom k).toRingHom.comp (TrivSqZeroExt.inlHom k k) =
      RingHom.id k)]
    exact chtGroup_ext (Units.ext rfl) (Units.ext rfl) rfl)
private theorem glDualExp_map_fst (X : Matrix (Fin n) (Fin n) k) : GeneralLinearGroup.map
  (dualAugHom k).toRingHom (chtDualExp X).gl = 1 := Units.ext (Matrix.ext fun i j ↦ glDualExp_fst
  X i j)
private theorem glDual_eq_glDualExp {g : GL (Fin n) (DualNumber k)} (hg : GeneralLinearGroup.map
  (dualAugHom k).toRingHom g = 1) : g = (chtDualExp (Matrix.of fun i j ↦ (g.1 i j : DualNumber
  k).snd)).gl := Units.ext <| Matrix.ext fun i j ↦ TrivSqZeroExt.ext ((congrFun (congrFun
  (congrArg (fun u : GL (Fin n) k ↦ u.1) hg) i) j).trans (glDualExp_fst _ i j).symm) (by
      rw [glDualExp_snd]
      rfl)
/-- Canonical lift of a Selmer 1-cocycle to a Selmer-polarized DualNumber k representation. -/
def liftOfSelmerCocycle (P : PolarizedRep n k Γ) (hP : IsCompatiblePolRep P) (c :
  selmerCocycleSubmod P) : {r : Γ →* ChtGroup n (DualNumber k) // IsSelmerPolLift P (dualAugHom k)
  r} := ⟨⟨⟨fun γ ↦ chtDualExp (c.1 γ) * chtMap (TrivSqZeroExt.inlHom k k) (P.rep γ), by
      have h11 := c.2.1 1 1
      rw [mul_one, map_one, polarizedAdjAct_one] at h11
      rw [left_eq_add.mp h11, chtDualExp_zero, map_one (P.rep), map_one (chtMap _), one_mul]⟩,
    fun x y ↦ by
      dsimp only
      rw [c.2.1 x y, chtDualExp_add, map_mul (P.rep), map_mul (chtMap _), ←
        chtMap_inl_conj_chtDualExp]
      simp only [mul_assoc, inv_mul_cancel_left]⟩,
   ⟨⟨fun γ ↦ by
       change chtMap (dualAugHom k).toRingHom (chtDualExp (c.1 γ) * _) = P.rep γ
       rw [map_mul, chtMap_dualAug_scalar, show chtDualExp (c.1 γ) = chtOfGL (chtDualExp (c.1
         γ)).gl from rfl, chtMap_chtOfGL, glDualExp_map_fst, map_one, one_mul],
     fun γ ↦ by
       change chtMultiplier (chtDualExp (c.1 γ) * _) = _
       rw [map_mul, show chtMultiplier (chtDualExp (c.1 γ)) = 1 from rfl, one_mul,
         chtMultiplier_chtMap, ← hP.1 γ]
       exact Units.ext (congrFun (TrivSqZeroExt.algebraMap_eq_inl k k) (P.multChar γ : k)).symm⟩,
    fun γ hγ ↦ by
      change chtDualExp (c.1 γ) * chtMap (TrivSqZeroExt.inlHom k k) (P.rep γ) = 1
      rw [c.2.2 γ hγ, hP.2 γ hγ, chtDualExp_zero, map_one, mul_one]⟩⟩
private theorem dualLift_decomp (P : PolarizedRep n k Γ) (hP : IsCompatiblePolRep P) (x : {r : Γ
  →* ChtGroup n (DualNumber k) // IsSelmerPolLift P (dualAugHom k) r}) (γ : Γ) : x.1 γ =
  chtDualExp (Matrix.of fun i j ↦ ((x.1 γ * (chtMap (TrivSqZeroExt.inlHom k k) (P.rep γ))⁻¹).gl.1
  i j : DualNumber k).snd) * chtMap (TrivSqZeroExt.inlHom k k) (P.rep γ) := by
  set q := x.1 γ * (chtMap (TrivSqZeroExt.inlHom k k) (P.rep γ))⁻¹
  have hq_fst : chtMap (dualAugHom k).toRingHom q = 1 := by
    rw [map_mul, map_inv, x.2.1.1 γ, chtMap_dualAug_scalar, mul_inv_cancel]
  have hq_par : q.parity = 0 := congrArg ChtGroup.parity hq_fst
  have hq_mult : q.mult = 1 := (ite_eq_left_iff.mpr fun h ↦ absurd hq_par h).symm.trans (by
    change chtMultiplier q = 1
    rw [map_mul, map_inv, x.2.1.2 γ, chtMultiplier_chtMap, hP.1 γ, show Units.map (algebraMap k
      (DualNumber k)).toMonoidHom (chtMultiplier (P.rep γ)) = Units.map (TrivSqZeroExt.inlHom k
      k).toMonoidHom (chtMultiplier (P.rep γ)) from Units.ext (congrFun
      (TrivSqZeroExt.algebraMap_eq_inl k k) _), mul_inv_cancel])
  exact (by simp [q, mul_assoc] : x.1 γ = q * chtMap _ (P.rep γ)).trans (congrArg
    (· * chtMap _ (P.rep γ)) (chtGroup_ext (glDual_eq_glDualExp (congrArg ChtGroup.gl hq_fst))
    hq_mult hq_par))
private theorem dualExp_conj_iff (X C₁ C₂ : Matrix (Fin n) (Fin n) k) (z : ChtGroup n k) :
  chtDualExp C₂ * chtMap (TrivSqZeroExt.inlHom k k) z = chtDualExp X * (chtDualExp C₁ * chtMap
  (TrivSqZeroExt.inlHom k k) z) * (chtDualExp X)⁻¹ ↔ polarizedAdjAct z X - X = C₁ - C₂ := by
  rw [eq_mul_inv_iff_mul_eq, show chtDualExp C₂ * chtMap (TrivSqZeroExt.inlHom k k) z * chtDualExp
    X = chtDualExp (C₂ + polarizedAdjAct z X) * chtMap (TrivSqZeroExt.inlHom k k) z by
    rw [chtDualExp_add, ← chtMap_inl_conj_chtDualExp]
    simp only [mul_assoc, inv_mul_cancel, mul_one],
    ← mul_assoc (chtDualExp X), ← chtDualExp_add, mul_left_inj, chtDualExp_injective.eq_iff,
      add_comm C₂, add_comm X C₁, sub_eq_sub_iff_add_eq_add]
/-- Canonical Zariski tangent bijection between dual-number deformations and SelmerTangent P. -/
noncomputable def dualDefToSelmerEquiv (P : PolarizedRep n k Γ) (hP : IsCompatiblePolRep P) :
  PolarizedDef P (dualAugHom k) ≃ SelmerTangent P := Equiv.symm <| Equiv.ofBijective
  (Quotient.lift (fun c ↦ (Quot.mk _ (liftOfSelmerCocycle P hP c) : PolarizedDef P (dualAugHom
  k))) fun c₁ c₂ hrel ↦ by
        rcases (Submodule.Quotient.eq _).mp (Quotient.sound hrel) with ⟨X, hX⟩
        exact (polarDef_eq_iff _ _).mpr ⟨(chtDualExp X).gl, glDualExp_map_fst X, fun γ ↦
          (dualExp_conj_iff X (c₁.1 γ) (c₂.1 γ) (P.rep γ)).mpr (congrFun hX γ)⟩)
    ⟨fun q₁ q₂ hq ↦ by
      revert hq
      refine Quotient.inductionOn₂ q₁ q₂ fun c₁ c₂ heq ↦ ?_
      rcases (polarDef_eq_iff _ _).mp heq with ⟨g, hg, hconj⟩
      let X : Matrix (Fin n) (Fin n) k := Matrix.of fun i j ↦ (g.1 i j : DualNumber k).snd
      have hg_eq : chtOfGL g = chtDualExp X := congrArg chtOfGL (glDual_eq_glDualExp hg)
      refine (Submodule.Quotient.eq _).mpr ⟨X, funext fun γ ↦ ?_⟩
      have hc := hconj γ
      change chtDualExp (c₂.1 γ) * _ = chtOfGL g * (chtDualExp (c₁.1 γ) * _) * (chtOfGL g)⁻¹ at hc
      rw [hg_eq] at hc
      exact (dualExp_conj_iff X (c₁.1 γ) (c₂.1 γ) (P.rep γ)).mp hc,
     Quot.ind fun x ↦ by
      let cFun : Γ → Matrix (Fin n) (Fin n) k := fun γ ↦ Matrix.of fun i j ↦ ((x.1 γ * (chtMap
        (TrivSqZeroExt.inlHom k k) (P.rep γ))⁻¹).gl.1 i j : DualNumber k).snd
      refine ⟨Submodule.Quotient.mk ⟨cFun, fun γ₁ γ₂ ↦ chtDualExp_injective ?_, fun γ hγ ↦
        Matrix.ext fun i j ↦ ?_⟩, congrArg (Quot.mk _) (Subtype.ext (MonoidHom.ext fun γ ↦
        (dualLift_decomp P hP x γ).symm))⟩
      · have hm := map_mul x.1 γ₁ γ₂
        rw [dualLift_decomp P hP x (γ₁ * γ₂), dualLift_decomp P hP x γ₁, dualLift_decomp P hP x
          γ₂] at hm
        change chtDualExp (cFun (γ₁ * γ₂)) * chtMap (TrivSqZeroExt.inlHom k k) (P.rep (γ₁ * γ₂)) =
          chtDualExp (cFun γ₁) * chtMap (TrivSqZeroExt.inlHom k k) (P.rep γ₁) * (chtDualExp (cFun
          γ₂) * chtMap (TrivSqZeroExt.inlHom k k) (P.rep γ₂)) at hm
        rw [map_mul (P.rep), map_mul (chtMap (TrivSqZeroExt.inlHom k k))] at hm
        refine mul_right_cancel (hm.trans ?_)
        rw [chtDualExp_add, ← chtMap_inl_conj_chtDualExp]
        simp only [mul_assoc, inv_mul_cancel_left]
      · change (((x.1 γ * (chtMap _ (P.rep γ))⁻¹).gl.1 i j : DualNumber k).snd) = 0
        rw [(by rw [x.2.2 γ hγ, hP.2 γ hγ, map_one, inv_one, one_mul] :
          x.1 γ * (chtMap (TrivSqZeroExt.inlHom k k) (P.rep γ))⁻¹ = 1), ← chtDualExp_zero n k,
            glDualExp_snd, Matrix.zero_apply]⟩
theorem cht_schlessinger_h2_bijective {A₁ : Type*} [CommRing A₁] [Algebra k A₁] (P : PolarizedRep
  n k Γ) (aug₁ : A₁ →ₐ[k] k) : Function.Bijective (polarizedPullbackMap (A₀ := k) (aug₀ :=
  AlgHom.id k k) P aug₁ (dualAugHom k) rfl rfl) := by
  have h1eq : ∀ g₀ : GL (Fin n) k, GeneralLinearGroup.map (AlgHom.id k k).toRingHom g₀ = 1 → g₀ =
    1 := fun g₀ hg₀ ↦ (Units.ext (Matrix.ext fun _ _ ↦ rfl) : GeneralLinearGroup.map (AlgHom.id k
    k).toRingHom g₀ = g₀).symm.trans hg₀
  refine ⟨polarizedPullbackMap_injective _ _ rfl rfl fun _ _ z₀ hz₀ _ ↦
      ⟨1, map_one _, (h1eq z₀ hz₀).symm ▸ map_one _, fun _ ↦ by simp⟩,
    polarizedPullbackMap_surjective _ _ rfl rfl fun g₀ hg₀ ↦ ⟨1, map_one _, (h1eq g₀ hg₀).symm ▸
      map_one _⟩⟩
end ArtinFiberProduct
section ArtinFieldAxioms
variable {n : ℕ} {k Γ : Type*} [Field k] [Group Γ]
theorem cht_schlessinger_h1_surjective {A₁ A₂ A₀ : Type*} [CommRing A₁] [Algebra k A₁] [CommRing
  A₂] [Algebra k A₂] [IsLocalRing A₂] [CommRing A₀] [Algebra k A₀] (P : PolarizedRep n k Γ) {aug₁
  : A₁ →ₐ[k] k} {aug₂ : A₂ →ₐ[k] k} {aug₀ : A₀ →ₐ[k] k} (f₁ : A₁ →ₐ[k] A₀) (f₂ : A₂ →ₐ[k] A₀) (ha₁
  : aug₀.comp f₁ = aug₁) (ha₂ : aug₀.comp f₂ = aug₂) (hf₂ : Function.Surjective f₂) (hker : ∀ x :
  A₂, aug₂ x = 0 → x ∈ IsLocalRing.maximalIdeal A₂) : Function.Surjective (polarizedPullbackMap P
  f₁ f₂ ha₁ ha₂) := polarizedPullbackMap_surjective f₁ f₂ ha₁ ha₂ fun g₀ hg₀ ↦ by
    classical
    let M₂ : Matrix (Fin n) (Fin n) A₂ := Matrix.of fun i j ↦ Function.surjInv hf₂ ((g₀.1 - 1) i
      j)
    have hM₂_f₂ : f₂.toRingHom.mapMatrix M₂ = g₀.1 - 1 := Matrix.ext fun i j ↦ Function.surjInv_eq
      hf₂ ((g₀.1 - 1) i j)
    have hM₂_aug : aug₂.toRingHom.mapMatrix M₂ = 0 := Matrix.ext fun i j ↦ by
      change aug₂ (Function.surjInv hf₂ ((g₀.1 - 1) i j)) = 0
      rw [← ha₂, AlgHom.comp_apply, Function.surjInv_eq hf₂]
      exact congrFun (congrFun (by
        rw [map_sub, map_one]
        exact sub_eq_zero.mpr (congrArg Units.val hg₀) : aug₀.toRingHom.mapMatrix (g₀.1 - 1) = 0)
          i) j
    have hdet_aug : aug₂.toRingHom (1 + M₂).det = 1 := by
      rw [aug₂.toRingHom.map_det (1 + M₂), map_add, map_one, hM₂_aug, add_zero, Matrix.det_one]
    refine ⟨Matrix.nonsingInvUnit (1 + M₂) (IsLocalRing.notMem_maximalIdeal.mp fun hm ↦
      (IsLocalRing.maximalIdeal.isMaximal A₂).ne_top ((Ideal.eq_top_iff_one _).mpr (by
        rw [← sub_sub_cancel (1 + M₂).det 1]
        exact (IsLocalRing.maximalIdeal A₂).sub_mem hm (hker _ (by
            change aug₂.toRingHom ((1 + M₂).det - 1) = 0
            rw [map_sub, hdet_aug, map_one, sub_self]))))),
      Units.ext (by
        change aug₂.toRingHom.mapMatrix (1 + M₂) = 1
        rw [map_add, map_one, hM₂_aug, add_zero]),
      Units.ext (by
        change f₂.toRingHom.mapMatrix (1 + M₂) = g₀.1
        rw [map_add, map_one, hM₂_f₂, add_sub_cancel])⟩
theorem cht_schlessinger_h3_finrank (P : PolarizedRep n k Γ) [FiniteDimensional k
  (selmerCocycleSubmod P)] (hP : IsCompatiblePolRep P) : Function.Bijective (dualDefToSelmerEquiv
  P hP) ∧ Module.finrank k (SelmerTangent P) = Module.finrank k (selmerCocycleSubmod P) -
  Module.finrank k (coboundarySubmod P.rep) := ⟨(dualDefToSelmerEquiv P hP).bijective,
  (finrank_selmerTangent_eq P hP).2⟩
private theorem exists_smul_socle {R : Type*} [CommRing R] (I : Ideal R) : ∀ (m : ℕ) {X : Matrix
  (Fin n) (Fin n) R}, (∀ s ∈ I ^ m, s • X = 0) → X ≠ 0 → ∃ s : R, s • X ≠ 0 ∧ ∀ r ∈ I, r • (s • X)
  = 0
  | 0, X, h0, hX => False.elim (hX ((one_smul R X).symm.trans
      (h0 1 (by
        rw [pow_zero, Ideal.one_eq_top]
        trivial))))
  | m + 1, X, hm, hX => by
      classical
      by_cases hk : ∀ s ∈ I ^ m, s • X = 0
      · exact exists_smul_socle I m hk hX
      · push Not at hk
        rcases hk with ⟨s, hs, hsX⟩
        exact ⟨s, hsX, fun r hr ↦ (smul_smul r s X).trans (mul_comm r s ▸ hm (s * r) (pow_succ I m
          ▸ Ideal.mul_mem_mul hs hr))⟩
theorem polarized_centralizer_eq_one {A₀ : Type*} [CommRing A₀] [Algebra k A₀] {P : PolarizedRep n
  k Γ} (h0 : polarizedH0 P.rep = ⊥) {aug₀ : A₀ →ₐ[k] k} (hnil : IsNilpotent (RingHom.ker
  aug₀.toRingHom)) {r₀ : Γ →* ChtGroup n A₀} (hr₀ : ∀ γ : Γ, chtMap aug₀.toRingHom (r₀ γ) = P.rep
  γ) {z₀ : GL (Fin n) A₀} (hz_aug : GeneralLinearGroup.map aug₀.toRingHom z₀ = 1) (hz_comm : ∀ γ :
  Γ, chtOfGL z₀ * r₀ γ * (chtOfGL z₀)⁻¹ = r₀ γ) : z₀ = 1 := by
  refine Units.ext (sub_eq_zero.mp (by_contradiction fun hM0 ↦ ?_))
  set M : Matrix (Fin n) (Fin n) A₀ := z₀.1 - 1
  rcases hnil with ⟨N, hN⟩
  rcases exists_smul_socle (RingHom.ker aug₀.toRingHom) N (fun s hs ↦ by
      rw [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at hs
      rw [hs, zero_smul]) hM0 with ⟨s, hsM, hsoc⟩
  set Y : Matrix (Fin n) (Fin n) A₀ := s • M
  let K := RingHom.ker aug₀.toRingHom
  have hY_ent : ∀ i j, ∀ m ∈ K, m * Y i j = 0 := fun i j m hm ↦
    (by simpa only [Y, M, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, Units.val_one] using
      congrFun (congrFun (hsoc m hm) i) j)
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hsM
  obtain ⟨j₁, hY₁⟩ := Function.ne_iff.mp hi₁
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hY₁
  have hφ_mul : ∀ a y : A₀, (∀ m ∈ K, m * y = 0) → φ (a * y) = aug₀ a * φ y := fun a y hy ↦ by
    have hsub : (a - algebraMap k A₀ (aug₀ a)) * y = 0 := hy _ (by simp [K, RingHom.mem_ker])
    rw [sub_mul, sub_eq_zero, ← Algebra.smul_def] at hsub
    rw [hsub, map_smul, smul_eq_mul]
  have hφ_int : ∀ (g : GL (Fin n) A₀) (U : Matrix (Fin n) (Fin n) A₀), (∀ i j, ∀ m ∈ K, m * U i j
    = 0) → g.1 * U = Y * g.1 → (GeneralLinearGroup.map aug₀.toRingHom g).1 * U.map φ = Y.map φ *
    (GeneralLinearGroup.map aug₀.toRingHom g).1 := fun g U hU hEq ↦ Matrix.ext fun i j ↦ by
      have hij := congrFun (congrFun hEq i) j
      change ∑ l, aug₀ (g.1 i l) * φ (U l j) = ∑ l, φ (Y i l) * aug₀ (g.1 l j)
      simp only [Matrix.mul_apply] at hij
      exact ((map_sum φ _ _).trans (Finset.sum_congr rfl fun l _ ↦ hφ_mul _ _ (hU l
        j))).symm.trans ((congrArg φ hij).trans ((map_sum φ _ _).trans (Finset.sum_congr rfl fun l
        _ ↦ by
          rw [mul_comm (Y i l), hφ_mul _ _ (hY_ent i l), mul_comm])))
  have hM_ker : ∀ a b, M a b ∈ K := fun a b ↦ congrFun (congrFun (by
      rw [map_sub, map_one]
      exact sub_eq_zero.mpr (congrArg Units.val hz_aug) : aug₀.toRingHom.mapMatrix M = 0) a) b
  have hYbar_mem : Y.map φ ∈ polarizedH0 P.rep := fun γ ↦ by
    have hcz := hz_comm γ
    rcases hgγ : r₀ γ with ⟨gγ, aγ, eγ⟩
    rw [hgγ] at hcz
    change (⟨z₀, 1, 0⟩ : ChtGroup n A₀) * ⟨gγ, aγ, eγ⟩ * ⟨z₀⁻¹, 1⁻¹, 0⟩ = ⟨gγ, aγ, eγ⟩ at hcz
    let gBar := GeneralLinearGroup.map aug₀.toRingHom gγ
    rw [← hr₀ γ, hgγ]
    change polarizedAdjAct ⟨gBar, Units.map aug₀.toRingHom.toMonoidHom aγ, eγ⟩ (Y.map φ) = Y.map φ
    rcases zmod_two_cases eγ with rfl | rfl
    · rw [inv_one, mul_mk_zero, mul_mk_zero, one_mul, mul_one] at hcz
      have hzg : z₀.1 * gγ.1 = gγ.1 * z₀.1 :=
        (by rw [mul_assoc, Units.inv_mul, mul_one] : _ = z₀.1 * gγ.1 * (z₀⁻¹).1 * z₀.1).trans
        (congrArg (· * z₀.1) (congrArg (fun u : ChtGroup n A₀ ↦ u.gl.1) hcz))
      have hYg : gγ.1 * Y = Y * gγ.1 := (Matrix.mul_smul gγ.1 s M).trans ((congrArg (s • ·)
        (by simp only [M, Matrix.mul_sub, Matrix.sub_mul, mul_one, one_mul, hzg])).trans
        (Matrix.smul_mul s M gγ.1).symm)
      rw [polarizedAdjAct_connected, hφ_int gγ Y hY_ent hYg, mul_assoc, Units.mul_inv, mul_one]
    · rw [inv_one, mul_mk_zero, mul_mk_one_zero, one_mul, mul_one] at hcz
      have hquad : M * gγ.1 + gγ.1 * M.transpose + M * (gγ.1 * M.transpose) = 0 := by
        have h := congrArg (fun u : ChtGroup n A₀ ↦ u.gl.1) hcz
        rw [chtTheta_unit_one] at h
        change z₀.1 * gγ.1 * (((z₀⁻¹)⁻¹).1).transpose = gγ.1 at h
        rw [inv_inv, (by simp [M] : z₀.1 = 1 + M), Matrix.transpose_add, Matrix.transpose_one]
          at h
        refine add_left_cancel (a := gγ.1) (Eq.trans ?_ (h.trans (add_zero _).symm))
        simp only [Matrix.add_mul, Matrix.mul_add, one_mul, mul_one, mul_assoc]
        abel
      have hkill : Y * (gγ.1 * M.transpose) = 0 := Matrix.ext fun i j ↦ by
        rw [Matrix.mul_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun m _ ↦ (mul_comm (Y i m) _).trans (hY_ent i m _ (by
          rw [Matrix.mul_apply]
          exact Submodule.sum_mem _ fun l _ ↦ Ideal.mul_mem_left _ _ (hM_ker j l)))
      have hY_odd : gγ.1 * (-Y.transpose) = Y * gγ.1 := by
        have hsp := congrArg (s • ·) hquad
        rw [smul_zero, smul_add, smul_add, ← Matrix.smul_mul s M gγ.1, ← Matrix.smul_mul s M (gγ.1
          * M.transpose), ← Matrix.mul_smul gγ.1 s M.transpose, ← Matrix.transpose_smul, show s •
          M = Y from rfl, hkill, add_zero, add_eq_zero_iff_eq_neg, ← Matrix.mul_neg] at hsp
        exact hsp.symm
      have hb : gBar.1 * (-(Y.map φ).transpose) = Y.map φ * gBar.1 := (Matrix.ext fun a b ↦
        map_neg φ (Y b a) : _ = -(Y.map φ).transpose) ▸ hφ_int gγ (-Y.transpose)
        (fun a b m hm ↦ by simp [mul_neg, hY_ent b a m hm]) hY_odd
      rw [polarizedAdjAct_odd, ← Matrix.neg_mul, ← Matrix.mul_neg gBar.1, hb, mul_assoc,
        Units.mul_inv, mul_one]
  rw [h0, Submodule.mem_bot] at hYbar_mem
  exact hφ (congrFun (congrFun hYbar_mem i₁) j₁)
theorem cht_schlessinger_h4_bijective {A₁ A₂ A₀ : Type*} [CommRing A₁] [Algebra k A₁] [CommRing
  A₂] [Algebra k A₂] [IsLocalRing A₂] [CommRing A₀] [Algebra k A₀] [IsArtinianRing A₀]
  [IsLocalRing A₀] {P : PolarizedRep n k Γ} (h0 : polarizedH0 P.rep = ⊥) {aug₁ : A₁ →ₐ[k] k} {aug₂
  : A₂ →ₐ[k] k} {aug₀ : A₀ →ₐ[k] k} (f₁ : A₁ →ₐ[k] A₀) (f₂ : A₂ →ₐ[k] A₀) (ha₁ : aug₀.comp f₁ =
  aug₁) (ha₂ : aug₀.comp f₂ = aug₂) (hf₂ : Function.Surjective f₂) (hker₂ : ∀ x : A₂, aug₂ x = 0 →
  x ∈ IsLocalRing.maximalIdeal A₂) : Function.Bijective (polarizedPullbackMap P f₁ f₂ ha₁ ha₂)
  := by
  have hnil₀ : IsNilpotent (RingHom.ker aug₀.toRingHom) := by
    obtain ⟨m, hm⟩ : IsNilpotent (IsLocalRing.maximalIdeal A₀) :=
      IsLocalRing.ringJacobson_eq_maximalIdeal A₀ ▸ IsArtinianRing.isNilpotent_jacobson A₀
    have hle : RingHom.ker aug₀.toRingHom ≤ IsLocalRing.maximalIdeal A₀ :=
      IsLocalRing.le_maximalIdeal fun h ↦ one_ne_zero ((map_one aug₀.toRingHom).symm.trans
      (RingHom.mem_ker.mp (h ▸ Submodule.mem_top)))
    refine ⟨m, ?_⟩
    rw [Ideal.zero_eq_bot] at hm ⊢
    exact le_antisymm ((Ideal.pow_right_mono hle m).trans hm.le) bot_le
  refine ⟨polarizedPullbackMap_injective f₁ f₂ ha₁ ha₂ fun r₂ hr₂ z₀ hz₀ hz_comm ↦ ?_,
    cht_schlessinger_h1_surjective P f₁ f₂ ha₁ ha₂ hf₂ hker₂⟩
  have hcomp : aug₀.toRingHom.comp f₂.toRingHom = aug₂.toRingHom := RingHom.ext (AlgHom.congr_fun
    ha₂)
  have hz1 : z₀ = 1 := polarized_centralizer_eq_one (r₀ := (chtMap f₂.toRingHom).comp r₂) h0 hnil₀
    (fun γ ↦ (chtMap_comp aug₀.toRingHom f₂.toRingHom (r₂ γ)).symm.trans (hcomp ▸ hr₂.1.1 γ)) hz₀
    hz_comm
  exact ⟨1, map_one _, hz1.symm ▸ map_one _, fun _ ↦ by simp⟩
end ArtinFieldAxioms
/-- Augmentation maximal ideal ker(constantCoeff) of formal power series k[[X_1, ..., X_d]]. -/
noncomputable def mvMaxIdeal (d : ℕ) (k : Type*) [Field k] : Ideal (MvPowerSeries (Fin d) k) :=
  RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin d) (R := k))
/-- Linear degree-one coefficient extraction map from mvMaxIdeal d k to (Fin d -> k). -/
noncomputable def mvLinCoeffMap (d : ℕ) (k : Type*) [Field k] : (mvMaxIdeal d k).restrictScalars k
  →ₗ[k] (Fin d → k) := ⟨⟨fun f i ↦ MvPowerSeries.coeff (Finsupp.single i 1) f.1, fun f g ↦ funext
  fun i ↦ map_add (MvPowerSeries.coeff (Finsupp.single i 1)) f.1 g.1⟩, fun c f ↦ funext fun i ↦
  map_smul (MvPowerSeries.coeff (Finsupp.single i 1)) c f.1⟩
theorem mvLinCoeffMap_surjective (d : ℕ) (k : Type*) [Field k] : Function.Surjective
  (mvLinCoeffMap d k) := fun v ↦ by
  let S : MvPowerSeries (Fin d) k := ∑ i : Fin d, v i • MvPowerSeries.X i
  refine ⟨⟨S, ?_⟩, funext fun i ↦ ?_⟩
  · change MvPowerSeries.constantCoeff S = 0
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, MvPowerSeries.coeff_zero_X, smul_zero]
  · change MvPowerSeries.coeff (Finsupp.single i 1) S = v i
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, MvPowerSeries.coeff_index_single_self_X, smul_eq_mul, mul_one]
    · exact fun j _ hji ↦ by
        rw [map_smul, MvPowerSeries.coeff_index_single_X, ite_eq_right_iff.mpr fun h ↦ False.elim
          (hji h.symm), smul_zero]
    · exact fun hi ↦ False.elim (hi (Finset.mem_univ i))
theorem mvMaxIdeal_sq_quadratic (d : ℕ) (k : Type*) [Field k] (f : MvPowerSeries (Fin d) k) (hf :
  f ∈ mvMaxIdeal d k ^ 2) : MvPowerSeries.constantCoeff f = 0 ∧ ∀ i : Fin d, MvPowerSeries.coeff
  (Finsupp.single i 1) f = 0 := by
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ⟨(map_mul MvPowerSeries.constantCoeff a
    b).trans (by rw [ha, zero_mul]), fun i ↦ ?_⟩) (fun x y hx hy ↦
    ⟨(by rw [map_add, hx.1, hy.1, add_zero]), fun i ↦
    (by rw [map_add, hx.2 i, hy.2 i, add_zero])⟩)
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  by_cases hp1 : p.1 = 0
  · rw [hp1, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ha, zero_mul]
  · have hp2 : p.2 = 0 := Finsupp.ext fun j ↦ by
      have hj := Finsupp.ext_iff.mp hp j
      simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply] at hj ⊢
      split_ifs at hj with hij
      · subst hij
        by_cases h1 : p.1 i = 0
        · refine False.elim (hp1 (Finsupp.ext fun m ↦ ?_))
          have hm := Finsupp.ext_iff.mp hp m
          simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
            at hm ⊢
          split_ifs at hm with him
          · exact him ▸ h1
          · omega
        · omega
      · omega
    rw [hp2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hb, mul_zero]
/-- Formal power-series hull presentation k[[X_1, ..., X_d]] / J charted by tangent space V. -/
structure HullPresentation (d : ℕ) (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  /-- Obstruction relation ideal inside the formal power-series ring k[[X_1, ..., X_d]]. -/
  relIdeal : Ideal (MvPowerSeries (Fin d) k)
  /-- Coordinate chart identifying the model tangent space V with k^d. -/
  tangentChart : V ≃ₗ[k] (Fin d → k)
/-- Reduced hull condition requiring the relation ideal to have no constant or linear terms. -/
def IsQuadraticHull {d : ℕ} {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (H :
  HullPresentation d k V) : Prop := ∀ f ∈ H.relIdeal, MvPowerSeries.constantCoeff f = 0 ∧ ∀ i :
  Fin d, MvPowerSeries.coeff (Finsupp.single i 1) f = 0
/-- Canonical k-linear equivalence identifying the hull Zariski cotangent quotient with V. -/
noncomputable def hullCotangentEquiv {d : ℕ} {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (H : HullPresentation d k V) (hQ : IsQuadraticHull H) : (((mvMaxIdeal d k).restrictScalars k) ⧸
  (Submodule.comap ((mvMaxIdeal d k).restrictScalars k).subtype (H.relIdeal.restrictScalars k) ⊔
  LinearMap.ker (mvLinCoeffMap d k))) ≃ₗ[k] V := ((Submodule.quotEquivOfEq _ _ (sup_eq_right.mpr
  fun (f : (mvMaxIdeal d k).restrictScalars k) hf ↦ funext (hQ f.1 hf).2)).trans ((mvLinCoeffMap d
  k).quotKerEquivOfSurjective (mvLinCoeffMap_surjective d k))).trans H.tangentChart.symm
/-- Canonical Schlessinger power-series hull presentation charted by SelmerTangent P. -/
noncomputable def polarizedHullPres {n : ℕ} {k Γ : Type*} [Field k] [Group Γ] (P : PolarizedRep n
  k Γ) [FiniteDimensional k (selmerCocycleSubmod P)] (J : Ideal (MvPowerSeries (Fin
  (Module.finrank k (SelmerTangent P))) k)) : HullPresentation (Module.finrank k (SelmerTangent
  P)) k (SelmerTangent P) := ⟨J ⊓ mvMaxIdeal _ k ^ 2, (Module.finBasis k (SelmerTangent
  P)).equivFun⟩
theorem polarizedHullPres_quadratic {n : ℕ} {k Γ : Type*} [Field k] [Group Γ] (P : PolarizedRep n
  k Γ) [FiniteDimensional k (selmerCocycleSubmod P)] (J : Ideal (MvPowerSeries (Fin
  (Module.finrank k (SelmerTangent P))) k)) : IsQuadraticHull (polarizedHullPres P J) := fun f hf
  ↦ mvMaxIdeal_sq_quadratic _ k f hf.2
theorem finrank_polHullCotangent {n : ℕ} {k Γ : Type*} [Field k] [Group Γ] (P : PolarizedRep n k
  Γ) [FiniteDimensional k (selmerCocycleSubmod P)] (J : Ideal (MvPowerSeries (Fin (Module.finrank
  k (SelmerTangent P))) k)) : Module.finrank k (((mvMaxIdeal (Module.finrank k (SelmerTangent P))
  k).restrictScalars k) ⧸ (Submodule.comap ((mvMaxIdeal _ k).restrictScalars k).subtype
  ((polarizedHullPres P J).relIdeal.restrictScalars k) ⊔ LinearMap.ker (mvLinCoeffMap _ k))) =
  Module.finrank k (SelmerTangent P) := LinearEquiv.finrank_eq (hullCotangentEquiv
  (polarizedHullPres P J) (polarizedHullPres_quadratic P J))
/-- Finiteness of ChtGroup n A over any finite commutative coefficient ring A. -/
scoped instance instFiniteChtGroup {n : ℕ} {A : Type*} [CommRing A] [Finite A] : Finite (ChtGroup
  n A) := Finite.of_injective (fun x : ChtGroup n A ↦ (x.gl.1, (x.mult : A), x.parity)) fun _ _ h
  ↦ chtGroup_ext (Units.ext (congrArg Prod.fst h)) (Units.ext (congrArg (fun p ↦ p.2.1) h))
  (congrArg (fun p ↦ p.2.2) h)
private theorem fin_two_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
private theorem mat2_ext {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R} (h00 : M 0 0 = N 0 0) (h01 :
  M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := Matrix.ext fun i j ↦
  (fin_two_cases i).elim (fun hi ↦ (fin_two_cases j).elim (fun hj ↦ hi ▸ hj ▸ h00) fun hj ↦ hi ▸
  hj ▸ h01) fun hi ↦ (fin_two_cases j).elim (fun hj ↦ hi ▸ hj ▸ h10) fun hj ↦ hi ▸ hj ▸ h11
private theorem isSchurIrred_id2 {R : Type*} [CommRing R] : IsSchurIrredConn (MonoidHom.id
  (ChtGroup 2 R)) := fun X hcomm ↦ by
  have h01 := hcomm ⟨GeneralLinearGroup.transvection 0 1 (by decide) 1, 1, 0⟩ rfl
  have h10 := hcomm ⟨GeneralLinearGroup.transvection 1 0 (by decide) 1, 1, 0⟩ rfl
  have e10 : X 1 0 = 0 := add_left_cancel (a := X 0 0) (by
    simpa [GeneralLinearGroup.transvection, Matrix.transvection, Matrix.mul_apply,
      Fin.sum_univ_two] using congrFun (congrFun h01 0) 0)
  have e11 : X 1 1 = X 0 0 := add_left_cancel (a := X 0 1) (by
    simpa [GeneralLinearGroup.transvection, Matrix.transvection, Matrix.mul_apply,
      Fin.sum_univ_two, add_comm] using congrFun (congrFun h01 0) 1)
  have e01 : X 0 1 = 0 := add_right_cancel (b := X 1 1) (by
    simpa [GeneralLinearGroup.transvection, Matrix.transvection, Matrix.mul_apply,
      Fin.sum_univ_two] using congrFun (congrFun h10 1) 1)
  exact ⟨X 0 0, mat2_ext (by simp [Algebra.algebraMap_eq_smul_one])
    (by simp [Algebra.algebraMap_eq_smul_one, e01])
    (by simp [Algebra.algebraMap_eq_smul_one, e10])
    (by simp [Algebra.algebraMap_eq_smul_one, e11])⟩
/-- First closed ground element of ChtGroup in rank 2 over ZMod 3 with odd parity. -/
def groundChtMod3 : ChtGroup 2 (ZMod 3) :=
  ⟨GeneralLinearGroup.transvection 0 1 (by decide) 1, ⟨2, 2, by decide, by decide⟩, 1⟩
/-- Second closed ground element of ChtGroup in rank 3 over ZMod 5 with odd parity. -/
def groundChtMod5 : ChtGroup 3 (ZMod 5) :=
  ⟨GeneralLinearGroup.transvection 0 2 (by decide) 3, ⟨2, 3, by decide, by decide⟩, 1⟩
/-- Closed ground PolarizedRep in rank 2 over ZMod 3 on ChtGroup 2 (ZMod 3). -/
def groundPolRepMod3 : PolarizedRep 2 (ZMod 3) (ChtGroup 2 (ZMod 3)) := ⟨MonoidHom.id _,
  chtMultiplier, ⊥⟩
/-- First closed ground HullPresentation over ZMod 3 with squared maximal relation ideal. -/
noncomputable def groundHullMod3 : HullPresentation (Module.finrank (ZMod 3) (SelmerTangent
  groundPolRepMod3)) (ZMod 3) (SelmerTangent groundPolRepMod3) := polarizedHullPres
  groundPolRepMod3 (mvMaxIdeal _ (ZMod 3) ^ 2)
/-- Second closed ground HullPresentation over ZMod 3 with smooth zero relation ideal. -/
noncomputable def groundHullSmoothMod3 : HullPresentation (Module.finrank (ZMod 3) (SelmerTangent
  groundPolRepMod3)) (ZMod 3) (SelmerTangent groundPolRepMod3) := polarizedHullPres
  groundPolRepMod3 ⊥
theorem groundCht_fields_nondeg : chtMultiplier groundChtMod3 = 1 ∧ (chtMultiplier groundChtMod5 :
  ZMod 5) = 3 ∧ (ChtGroup.gl groundChtMod3).1 0 1 = 1 ∧ glConjEquiv (glContragredient (ChtGroup.gl
  groundChtMod5)) 1 = 1 :=
  ⟨by decide, by decide, by decide, by simp [glConjEquiv]⟩
theorem groundPolRepMod3_rigidity : IsCompatiblePolRep groundPolRepMod3 ∧ IsSchurIrredConn
  groundPolRepMod3.rep ∧ IsOddPolarized groundPolRepMod3.rep ∧ polarizedH0 groundPolRepMod3.rep =
  ⊥ := ⟨⟨fun _ ↦ rfl, fun _ hγ ↦ Subgroup.mem_bot.mp hγ⟩, isSchurIrred_id2, ⟨chtJ 2 (ZMod 3),
  rfl⟩, schur_polarized_h0_zero (by omega) (two_ne_zero_zmod (by omega)) isSchurIrred_id2 ⟨chtJ 2
  (ZMod 3), rfl⟩⟩
theorem groundMod3_lift_api : PolarizedRep.multChar groundPolRepMod3 (chtJ 2 (ZMod 3)) = -1 ∧
  PolarizedRep.inertia groundPolRepMod3 = ⊥ ∧ (∃ h : IsSelmerPolLift groundPolRepMod3 (AlgHom.id _
  _) groundPolRepMod3.rep, IsSelmerPolLift groundPolRepMod3 (AlgHom.id _ _) (polarizedLiftMap (P
  := groundPolRepMod3) (aug' := AlgHom.id _ _) (aug := AlgHom.id _ _)
            (AlgHom.id (ZMod 3) (ZMod 3)) rfl ⟨groundPolRepMod3.rep, h⟩).1) ∧
      AreStrictlyEquiv (AlgHom.id (ZMod 3) (ZMod 3)) groundPolRepMod3.rep groundPolRepMod3.rep :=
  ⟨chtMultiplier_chtJ 2 (ZMod 3), rfl, ⟨⟨⟨fun _ ↦ chtGroup_ext (Units.ext rfl) (Units.ext rfl)
    rfl, fun _ ↦ rfl⟩, fun _ hγ ↦ Subgroup.mem_bot.mp hγ⟩, (polarizedLiftMap _ rfl _).2⟩,
    ⟨1, map_one _, fun _ ↦ by simp⟩⟩
theorem groundMod3_h4_bij : coboundaryLinearMap groundPolRepMod3.rep 1 ∈ coboundarySubmod
  groundPolRepMod3.rep ∧ IsSelmerPolLift groundPolRepMod3 (dualAugHom (ZMod 3))
  (liftOfSelmerCocycle groundPolRepMod3 groundPolRepMod3_rigidity.1 0).1 ∧ Function.Bijective
  (polarizedPullbackMap (A₀ := ZMod 3) (aug₀ := AlgHom.id (ZMod 3) (ZMod 3)) groundPolRepMod3
  (AlgHom.id (ZMod 3) (ZMod 3)) (AlgHom.id (ZMod 3) (ZMod 3)) rfl rfl) := by
  refine ⟨⟨1, rfl⟩, (liftOfSelmerCocycle _ _ 0).2, cht_schlessinger_h4_bijective
    groundPolRepMod3_rigidity.2.2.2 _ _ rfl rfl (fun c ↦ ⟨c, rfl⟩) fun x hx ↦ ?_⟩
  change x = 0 at hx
  exact hx ▸ Ideal.zero_mem _
theorem groundHull_properties : IsQuadraticHull groundHullMod3 ∧ HullPresentation.relIdeal
  groundHullSmoothMod3 = ⊥ ∧ Function.Bijective (HullPresentation.tangentChart
  groundHullSmoothMod3) ∧ Function.Bijective (hullCotangentEquiv groundHullSmoothMod3
  (polarizedHullPres_quadratic _ _)) := ⟨polarizedHullPres_quadratic _ _, bot_inf_eq _,
  (HullPresentation.tangentChart groundHullSmoothMod3).bijective, (hullCotangentEquiv _
  _).bijective⟩
/-- Polarized rank-2 residual representation in characteristic 2 failing H^0 = 0 sharpness. -/
def charTwoPolRep : PolarizedRep 2 (ZMod 2) (ChtGroup 2 (ZMod 2)) := ⟨MonoidHom.id _,
  chtMultiplier, ⊥⟩
theorem char_two_polarized_h0_ne_bot : IsCompatiblePolRep charTwoPolRep ∧ IsSchurIrredConn
  charTwoPolRep.rep ∧ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈ polarizedH0 charTwoPolRep.rep ∧
  polarizedH0 charTwoPolRep.rep ≠ ⊥ := by
  have hmem : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈ polarizedH0 charTwoPolRep.rep := fun γ ↦ by
    rcases γ with ⟨g, a, e⟩
    rcases zmod_two_cases e with rfl | rfl
    · exact (polarizedAdjAct_connected g a 1).trans ((Matrix.mul_one g.1).symm ▸ Units.mul_inv g)
    · rw [show charTwoPolRep.rep ⟨g, a, 1⟩ = ⟨g, a, 1⟩ from rfl, polarizedAdjAct_odd,
        Matrix.transpose_one, Matrix.mul_one, Units.mul_inv]
      exact mat2_ext (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨fun _ ↦ rfl, fun _ hγ ↦ Subgroup.mem_bot.mp hγ⟩, isSchurIrred_id2, hmem, fun hbot ↦ ?_⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrFun (congrFun hmem 0) 0)
/-- Group homomorphism Multiplicative Z ->* G generated by integer powers of x in G. -/
def zpowHom {G : Type*} [Group G] (x : G) : Multiplicative ℤ →* G := ⟨⟨fun m ↦ x ^
  Multiplicative.toAdd m, zpow_zero x⟩, fun a b ↦ zpow_add x (Multiplicative.toAdd a)
  (Multiplicative.toAdd b)⟩
private theorem zpowHom_apply {G : Type*} [Group G] (x : G) (m : Multiplicative ℤ) : zpowHom x m =
  x ^ Multiplicative.toAdd m := rfl
private theorem comp_zpowHom {G H : Type*} [Group G] [Group H] (f : G →* H) (x : G) : f.comp
  (zpowHom x) = zpowHom (f x) := MonoidHom.ext fun m ↦ map_zpow f x (Multiplicative.toAdd m)
private theorem mul_int_ind {P : Multiplicative ℤ → Prop} (h1 : P 1) (hmul : ∀ {x y}, P x → P y →
  P (x * y)) (hinv : ∀ {x}, P x → P x⁻¹) (hg : P (Multiplicative.ofAdd 1)) (m : Multiplicative ℤ)
  : P m :=
  let H : Subgroup (Multiplicative ℤ) := ⟨⟨⟨{x | P x}, hmul⟩, h1⟩, hinv⟩
  show m ∈ H from (show m = (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd m by
    change m = Multiplicative.ofAdd (Multiplicative.toAdd m • (1 : ℤ))
    rw [zsmul_one, Int.cast_id]
    rfl) ▸ H.zpow_mem hg (Multiplicative.toAdd m)
/-- Finite-dimensionality of Selmer 1-cocycles on the infinite cyclic group Multiplicative Z. -/
scoped instance instFinDimSelmerZ {n : ℕ} {k : Type*} [Field k] (P : PolarizedRep n k
  (Multiplicative ℤ)) : FiniteDimensional k (selmerCocycleSubmod P) := by
  refine FiniteDimensional.of_injective (⟨⟨fun c ↦ c.1 (Multiplicative.ofAdd 1), fun _ _ ↦ rfl⟩,
    fun _ _ ↦ rfl⟩ : selmerCocycleSubmod P →ₗ[k] Matrix (Fin n) (Fin n) k) fun c₁ c₂ heq ↦
    sub_eq_zero.mp ?_
  set c := c₁ - c₂
  have hc : c.1 ∈ polarizedCocycleSubmod P.rep := c.2.1
  have hc1 : c.1 1 = 0 := left_eq_add.mp (by
    have h11 := hc 1 1
    rwa [mul_one, map_one, polarizedAdjAct_one] at h11)
  exact Subtype.ext (funext (mul_int_ind (P := fun x ↦ c.1 x = 0) hc1
    (fun {x y} hx hy ↦ by rw [hc x y, hx, hy, map_zero, add_zero]) (fun {x} hx ↦ by
      have hinv := hc x⁻¹ x
      rw [inv_mul_cancel, hc1, hx, map_zero, add_zero] at hinv
      exact hinv.symm) (sub_eq_zero.mpr heq)))
/-- Invertible 2 x 2 skew-unipotent matrix [[s, 1], [-1, 0]] in GL_2(R) for s in R. -/
def skewUGL2 {R : Type*} [CommRing R] (s : R) : GL (Fin 2) R :=
  ⟨Matrix.of fun i j ↦ if i = 0 then (if j = 0 then s else 1) else if j = 0 then -1 else 0,
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -1) else if j = 0 then 1 else s,
   by exact mat2_ext (by simp [Matrix.mul_apply])
        (by simp [Matrix.mul_apply, Fin.sum_univ_two, mul_neg, neg_add_cancel])
          (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply]),
   by exact mat2_ext (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply])
        (by simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]) (by simp [Matrix.mul_apply])⟩
private theorem chtMap_skewUGL2 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : R) :
  chtMap f ⟨skewUGL2 s, 1, 1⟩ = ⟨skewUGL2 (f s), 1, 1⟩ := chtGroup_ext (Units.ext <| mat2_ext rfl
  (map_one f) ((map_neg f 1).trans (congrArg Neg.neg (map_one f))) (map_zero f)) (map_one _) rfl
private theorem skewUGL2_congr_zero_zero {R : Type*} [CommRing R] (s : R) (G : Matrix (Fin 2) (Fin
  2) R) : (G * (skewUGL2 s).1 * G.transpose) 0 0 = s * (G 0 0 * G 0 0) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, skewUGL2,
    Matrix.of_apply, ↓reduceIte, (by decide : ¬((1 : Fin 2) = 0))]
  ring
/-- Reducible polarized residual representation over ZMod 5 on Multiplicative Z. -/
def reduciblePolRepMod5 : PolarizedRep 2 (ZMod 5) (Multiplicative ℤ) := ⟨zpowHom ⟨skewUGL2 0, 1,
  1⟩, zpowHom (-1 : (ZMod 5)ˣ), ⊥⟩
theorem reducible_mod5_h0_ne_bot : IsCompatiblePolRep reduciblePolRepMod5 ∧ IsOddPolarized
  reduciblePolRepMod5.rep ∧ ¬IsSchurIrredConn reduciblePolRepMod5.rep ∧ polarizedH0
  reduciblePolRepMod5.rep ≠ ⊥ := by
  have hmult : reduciblePolRepMod5.multChar = chtMultiplier.comp reduciblePolRepMod5.rep :=
    (congrArg zpowHom (Units.ext (by rw [chtMultiplier_odd]))).trans (comp_zpowHom _ _).symm
  let D0 : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if
    i = 1 ∧ j = 1 then 4 else 0
  have hD0 : D0 ∈ polarizedH0 reduciblePolRepMod5.rep := mul_int_ind (P := fun w ↦ polarizedAdjAct
    (reduciblePolRepMod5.rep w) D0 = D0) (by rw [map_one, polarizedAdjAct_one]) (fun {x y} hx hy ↦
    (by rw [map_mul, polarizedAdjAct_mul, hy, hx])) (fun {x} hx ↦ (polarizedAdjAct
    (reduciblePolRepMod5.rep x)).injective (by
      rw [← polarizedAdjAct_mul, ← map_mul, mul_inv_cancel, map_one, polarizedAdjAct_one, hx]))
    ((congrArg (fun u ↦ polarizedAdjAct u D0) (zpow_one (⟨skewUGL2 0, 1, 1⟩ : ChtGroup 2 (ZMod
      5)))).trans ((polarizedAdjAct_odd _ _ D0).trans (mat2_ext (by decide) (by decide)
      (by decide) (by decide))))
  refine ⟨⟨fun γ ↦ DFunLike.congr_fun hmult γ, fun γ hγ ↦
    (by rw [Subgroup.mem_bot.mp hγ, map_one])⟩, ⟨Multiplicative.ofAdd 1, congrArg ChtGroup.parity
    (zpow_one (⟨skewUGL2 0, 1, 1⟩ : ChtGroup 2 (ZMod 5)))⟩, fun hschur ↦ ?_, fun hbot ↦ ?_⟩
  · rcases hschur D0 (mem_polarizedH0_comm_conn hD0) with ⟨c, hc⟩
    exact (by decide : (1 : ZMod 5) ≠ 4) ((by
        simpa [Algebra.algebraMap_eq_smul_one] using congrFun (congrFun hc 0) 0 : D0 0 0 =
          c).trans
        (by
          simpa [Algebra.algebraMap_eq_smul_one] using congrFun (congrFun hc 1) 1 : D0 1 1 =
            c).symm)
  · rw [hbot, Submodule.mem_bot] at hD0
    exact (by decide : (1 : ZMod 5) ≠ 0) (congrFun (congrFun hD0 0) 0)
theorem reducible_mod5_retains_h1_h3 : (zpowHom (⟨skewUGL2 0, 1, 1⟩ : ChtGroup 2 (ZMod 5))
  (Multiplicative.ofAdd 1)).parity = 1 ∧ Module.Finite (ZMod 5) (SelmerTangent
  reduciblePolRepMod5) ∧ Function.Bijective (dualDefToSelmerEquiv reduciblePolRepMod5
  reducible_mod5_h0_ne_bot.1) ∧ Function.Bijective (polarizedPullbackMap (A₀ := ZMod 5) (aug₀ :=
  AlgHom.id (ZMod 5) (ZMod 5)) reduciblePolRepMod5 (dualAugHom (ZMod 5)) (dualAugHom (ZMod 5)) rfl
  rfl) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨congrArg ChtGroup.parity (zpow_one (⟨skewUGL2 0, 1, 1⟩ : ChtGroup 2 (ZMod 5))),
    inferInstance, (dualDefToSelmerEquiv _ _).bijective, cht_schlessinger_h2_bijective
    reduciblePolRepMod5 (dualAugHom (ZMod 5))⟩
/-- Truncation ideal (X^d) inside formal power series k[[X]]. -/
noncomputable def psTruncIdeal (d : ℕ) (k : Type*) [CommRing k] : Ideal (PowerSeries k) :=
  Ideal.span {PowerSeries.X ^ d}
/-- Surjective local k-algebra transition k[[X]]/(X^3) -> k[[X]]/(X^2). -/
noncomputable def psCubeToSqHom (k : Type*) [CommRing k] : (PowerSeries k ⧸ psTruncIdeal 3 k)
  →ₐ[k] (PowerSeries k ⧸ psTruncIdeal 2 k) :=
  Ideal.Quotient.factorₐ k (Ideal.span_singleton_le_span_singleton.mpr ⟨PowerSeries.X, by ring⟩)
/-- Residue k-algebra augmentation k[[X]]/(X^2) -> k induced by constantCoeff. -/
noncomputable def psSqAugHom (k : Type*) [CommRing k] : (PowerSeries k ⧸ psTruncIdeal 2 k) →ₐ[k] k
  := Ideal.Quotient.liftₐ (psTruncIdeal 2 k) ⟨PowerSeries.constantCoeff, fun _ ↦
  PowerSeries.constantCoeff_C _⟩ fun f hf ↦ by
      rcases Ideal.mem_span_singleton.mp hf with ⟨g, rfl⟩
      change PowerSeries.constantCoeff (PowerSeries.X ^ 2 * g) = 0
      simp
theorem psCubeToSqHom_surjective (k : Type*) [CommRing k] : PowerSeries.X ^ 3 ∈ psTruncIdeal 3 k ∧
  Function.Surjective (psCubeToSqHom k) ∧ (∀ c : k, psSqAugHom k (psCubeToSqHom k (algebraMap k _
  c)) = c) := ⟨Ideal.subset_span rfl, fun q ↦ Quotient.inductionOn' q fun p ↦ ⟨Ideal.Quotient.mk _
  p, rfl⟩, fun c ↦ PowerSeries.constantCoeff_C c⟩
private theorem conj_skewUGL2_parts {R : Type*} [CommRing R] (u : GL (Fin 2) R) (t : R) :
  (conjChtHom u ⟨skewUGL2 t, 1, 1⟩).gl.1 = u.1 * (skewUGL2 t).1 * u.1.transpose ∧ (conjChtHom u
  ⟨skewUGL2 t, 1, 1⟩).mult = 1 ∧ (conjChtHom u ⟨skewUGL2 t, 1, 1⟩).parity = 1 := by
  change (⟨u, 1, 0⟩ * (⟨skewUGL2 t, 1, 1⟩ : ChtGroup 2 R) * ⟨u⁻¹, 1⁻¹, 0⟩).gl.1 = _ ∧ (⟨u, 1, 0⟩ *
    (⟨skewUGL2 t, 1, 1⟩ : ChtGroup 2 R) * ⟨u⁻¹, 1⁻¹, 0⟩).mult = 1 ∧ (⟨u, 1, 0⟩ * (⟨skewUGL2 t, 1,
    1⟩ : ChtGroup 2 R) * ⟨u⁻¹, 1⁻¹, 0⟩).parity = 1
  rw [inv_one, mul_mk_zero, mul_mk_one_zero, one_mul, mul_one, chtTheta_unit_one, Units.val_mul,
    Units.val_mul, (by
      change (((u⁻¹)⁻¹).1).transpose = u.1.transpose
      rw [inv_inv] : (glContragredient u⁻¹).1 = u.1.transpose)]
  exact ⟨rfl, rfl, rfl⟩
private theorem skewLift_isSelmer {A : Type*} [CommRing A] [Algebra (ZMod 5) A] (aug : A →ₐ[ZMod
  5] ZMod 5) (s : A) (hs : aug s = 0) : IsSelmerPolLift reduciblePolRepMod5 aug (zpowHom ⟨skewUGL2
  s, 1, 1⟩) := ⟨⟨fun γ ↦ by
      rw [zpowHom_apply, map_zpow, chtMap_skewUGL2, show aug.toRingHom s = 0 from hs]
      rfl,
    fun γ ↦ by
      have hn : Units.map (algebraMap (ZMod 5) A).toMonoidHom (-1 : (ZMod 5)ˣ) = -1 := Units.ext
        ((map_neg (algebraMap (ZMod 5) A) 1).trans (congrArg Neg.neg (map_one _)))
      rw [zpowHom_apply, map_zpow, chtMultiplier_odd, show reduciblePolRepMod5.multChar γ = (-1 :
        (ZMod 5)ˣ) ^ Multiplicative.toAdd γ from rfl, map_zpow, hn]⟩,
   fun γ hγ ↦ by rw [Subgroup.mem_bot.mp hγ, map_one]⟩
private noncomputable def psTMod5 : PowerSeries (ZMod 5) ⧸ psTruncIdeal 3 (ZMod 5) :=
  Ideal.Quotient.mk (psTruncIdeal 3 (ZMod 5)) PowerSeries.X
private theorem ps_mod5_arith : 2 * psTMod5 ^ 2 ≠ 0 ∧ (1 + psTMod5) * (1 - psTMod5 + psTMod5 ^ 2)
  = 1 ∧ psTMod5 * ((1 + psTMod5) * (1 + psTMod5)) = psTMod5 + 2 * psTMod5 ^ 2 ∧ ∀ u₁ u₂ :
  PowerSeries (ZMod 5) ⧸ psTruncIdeal 3 (ZMod 5), psCubeToSqHom (ZMod 5) u₁ = psCubeToSqHom (ZMod
  5) u₂ → psTMod5 * (u₁ * u₁) = psTMod5 * (u₂ * u₂) := by
  have ht3 : psTMod5 ^ 3 = 0 := (map_pow (Ideal.Quotient.mk (psTruncIdeal 3 (ZMod 5)))
    PowerSeries.X 3).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
  refine ⟨fun h0 ↦ ?_, (by ring : _ = 1 + psTMod5 ^ 3).trans (by rw [ht3, add_zero]),
    (by ring : _ = psTMod5 + 2 * psTMod5 ^ 2 + psTMod5 ^ 3).trans (by rw [ht3, add_zero]), fun u₁
    u₂ hu ↦ ?_⟩
  · change Ideal.Quotient.mk (psTruncIdeal 3 (ZMod 5)) (2 * PowerSeries.X ^ 2) = 0 at h0
    have hc := (PowerSeries.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp h0))) 2 (by omega)
    rw [(by simp : PowerSeries.coeff (R := ZMod 5) 2 (2 * PowerSeries.X ^ 2) = 2)] at hc
    exact (by decide : (2 : ZMod 5) ≠ 0) hc
  · rcases Quotient.exists_rep u₁, Quotient.exists_rep u₂ with ⟨⟨p₁, rfl⟩, ⟨p₂, rfl⟩⟩
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hu) with ⟨q, hq⟩
    let mk3 := Ideal.Quotient.mk (psTruncIdeal 3 (ZMod 5))
    have hdiff : mk3 p₁ - mk3 p₂ = psTMod5 ^ 2 * mk3 q := by
      change Ideal.Quotient.mk _ p₁ - Ideal.Quotient.mk _ p₂ = _
      rw [← map_sub, hq, map_mul, map_pow, psTMod5]
    exact sub_eq_zero.mp ((by ring :
      psTMod5 * (mk3 p₁ * mk3 p₁) - psTMod5 * (mk3 p₂ * mk3 p₂) = (mk3 p₁ - mk3 p₂) * (mk3 p₁ +
        mk3 p₂) * psTMod5).trans (by
      rw [hdiff, (by ring : psTMod5 ^ 2 * mk3 q * (mk3 p₁ + mk3 p₂) * psTMod5 =
        psTMod5 ^ 3 * (mk3 q * (mk3 p₁ + mk3 p₂))), ht3, zero_mul]))
private noncomputable def psZ1Mod5 : GL (Fin 2) (PowerSeries (ZMod 5) ⧸ psTruncIdeal 3 (ZMod 5))
  :=
  let c₁ := 1 + psTMod5
  let c₂ := 1 - psTMod5 + psTMod5 ^ 2
  have hu : c₁ * c₂ = 1 := ps_mod5_arith.2.1
  have hu' : c₂ * c₁ = 1 := (mul_comm c₂ c₁).trans hu
  ⟨Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then c₁ else if i = 1 ∧ j = 1 then c₂ else 0, Matrix.of
    fun i j ↦ if i = 0 ∧ j = 0 then c₂ else if i = 1 ∧ j = 1 then c₁ else 0, mat2_ext
    (by simp [Matrix.mul_apply, c₁, c₂, hu]) (by simp [Matrix.mul_apply])
    (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply, c₁, c₂, hu']), mat2_ext
    (by simp [Matrix.mul_apply, c₁, c₂, hu']) (by simp [Matrix.mul_apply])
    (by simp [Matrix.mul_apply]) (by simp [Matrix.mul_apply, c₁, c₂, hu])⟩
theorem reducible_mod5_not_h4_inj : ¬Function.Injective (polarizedPullbackMap reduciblePolRepMod5
  (aug₁ := (psSqAugHom (ZMod 5)).comp (psCubeToSqHom (ZMod 5))) (aug₂ := (psSqAugHom (ZMod
  5)).comp (psCubeToSqHom (ZMod 5))) (aug₀ := psSqAugHom (ZMod 5)) (psCubeToSqHom (ZMod 5))
  (psCubeToSqHom (ZMod 5)) rfl rfl) := fun hinj ↦ by
    let R3 := PowerSeries (ZMod 5) ⧸ psTruncIdeal 3 (ZMod 5)
    let f32 := psCubeToSqHom (ZMod 5)
    let aug3 := (psSqAugHom (ZMod 5)).comp f32
    have ht0 : aug3 psTMod5 = 0 := PowerSeries.constantCoeff_X
    have hZ_aug : GeneralLinearGroup.map aug3.toRingHom psZ1Mod5 = 1 := Units.ext (mat2_ext
      (by simp [psZ1Mod5, ht0]) (by simp [psZ1Mod5]) (by simp [psZ1Mod5])
      (by simp [psZ1Mod5, ht0]))
    have hcp := conj_skewUGL2_parts psZ1Mod5 psTMod5
    have hZ_conj : (⟨skewUGL2 (psTMod5 + 2 * psTMod5 ^ 2), 1, 1⟩ : ChtGroup 2 R3) = conjChtHom
      psZ1Mod5 ⟨skewUGL2 psTMod5, 1, 1⟩ := chtGroup_ext (Units.ext (hcp.1.trans ((mat2_ext
      (skewUGL2_congr_zero_zero psTMod5 _)
      (by simp [psZ1Mod5, skewUGL2, Matrix.mul_apply, ps_mod5_arith.2.1]) (by
          simp only [psZ1Mod5, skewUGL2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.transpose_apply, and_self, ↓reduceIte, (by decide : ¬((1 : Fin 2) = 0)),
            (by decide : ¬((0 : Fin 2) = 1)), and_false, false_and]
          exact (by ring : _ = -((1 + psTMod5) * (1 - psTMod5 + psTMod5 ^ 2))).trans (congrArg
            Neg.neg ps_mod5_arith.2.1))
        (by simp [psZ1Mod5, skewUGL2, Matrix.mul_apply])).trans (congrArg (fun x ↦ (skewUGL2 x).1)
          ps_mod5_arith.2.2.1))).symm) hcp.2.1.symm hcp.2.2.symm
    let x₁ : {r : Multiplicative ℤ →* ChtGroup 2 R3 // IsSelmerPolLift reduciblePolRepMod5 aug3 r}
      := ⟨zpowHom ⟨skewUGL2 psTMod5, 1, 1⟩, skewLift_isSelmer aug3 psTMod5 ht0⟩
    let x₂ : {r : Multiplicative ℤ →* ChtGroup 2 R3 // IsSelmerPolLift reduciblePolRepMod5 aug3 r}
      := ⟨zpowHom ⟨skewUGL2 (psTMod5 + 2 * psTMod5 ^ 2), 1, 1⟩, skewLift_isSelmer aug3 _
      (by simp [ht0])⟩
    have hr21 : ∀ γ, chtMap f32.toRingHom (x₂.1 γ) = chtMap f32.toRingHom (x₁.1 γ) := fun γ ↦ by
      dsimp only [x₂, x₁]
      rw [zpowHom_apply, zpowHom_apply, map_zpow, map_zpow, chtMap_skewUGL2, chtMap_skewUGL2,
        map_add, map_mul, show f32.toRingHom (psTMod5 ^ 2) = 0 from (map_pow (Ideal.Quotient.mk
        (psTruncIdeal 2 (ZMod 5))) PowerSeries.X 2).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span rfl)), mul_zero, add_zero]
    let L₁ := pullbackSelmerLift f32 f32 x₁ x₁ fun _ ↦ rfl
    let L₂ := pullbackSelmerLift f32 f32 x₂ x₁ hr21
    have hpull_eq : polarizedPullbackMap reduciblePolRepMod5 (aug₁ := aug3) (aug₂ := aug3) (aug₀
      := psSqAugHom (ZMod 5)) f32 f32 rfl rfl (Quot.mk _ L₁) = polarizedPullbackMap
      reduciblePolRepMod5 (aug₁ := aug3) (aug₂ := aug3) (aug₀ := psSqAugHom (ZMod 5)) f32 f32 rfl
      rfl (Quot.mk _ L₂) := Subtype.ext (Prod.ext ((polarDef_eq_iff _ _).mpr ⟨psZ1Mod5, hZ_aug,
      fun γ ↦ (chtMap_fst_pullbackMk f32 f32 _ _ (hr21 γ)).trans ((DFunLike.congr_fun ((congrArg
      zpowHom hZ_conj).trans (comp_zpowHom (conjChtHom psZ1Mod5) _).symm) γ).trans (congrArg
      (conjChtHom psZ1Mod5) (chtMap_fst_pullbackMk f32 f32 _ _ rfl).symm))⟩) (congrArg (Quot.mk _)
      (Subtype.ext (MonoidHom.ext fun γ ↦ (chtMap_snd_pullbackMk f32 f32 _ _ rfl).trans
      (chtMap_snd_pullbackMk f32 f32 _ _ (hr21 γ)).symm))))
    rcases (polarDef_eq_iff _ _).mp (hinj hpull_eq) with ⟨g, _, hconj⟩
    have hextr : ∀ {s : R3} (u : GL (Fin 2) R3), (⟨skewUGL2 s, 1, 1⟩ : ChtGroup 2 R3) ^ (1 : ℤ) =
      chtOfGL u * ((⟨skewUGL2 psTMod5, 1, 1⟩ : ChtGroup 2 R3) ^ (1 : ℤ)) * (chtOfGL u)⁻¹ → s =
      psTMod5 * (u.1 0 0 * u.1 0 0) := fun u hu ↦ by
      rw [zpow_one, zpow_one] at hu
      exact (congrFun (congrFun ((congrArg (fun v : ChtGroup 2 R3 ↦ v.gl.1) hu).trans
        (conj_skewUGL2_parts u psTMod5).1) 0) 0).trans (skewUGL2_congr_zero_zero psTMod5 u.1)
    have hf1 := congrArg (chtMap (pullbackFst f32 f32).toRingHom) (hconj (Multiplicative.ofAdd 1))
    have hf2 := congrArg (chtMap (pullbackSnd f32 f32).toRingHom) (hconj (Multiplicative.ofAdd 1))
    dsimp only [L₁, L₂, pullbackSelmerLift, MonoidHom.coe_mk, OneHom.coe_mk] at hf1 hf2
    rw [chtMap_fst_pullbackMk, map_mul, map_mul, map_inv, chtMap_fst_pullbackMk, chtMap_chtOfGL]
      at hf1
    rw [chtMap_snd_pullbackMk, map_mul, map_mul, map_inv, chtMap_snd_pullbackMk, chtMap_chtOfGL]
      at hf2
    exact ps_mod5_arith.1 (add_left_cancel (a := psTMod5) (((hextr _ hf1).trans
      ((ps_mod5_arith.2.2.2 _ _ (g.1 0 0).2).trans (hextr _ hf2).symm)).trans (add_zero
      psTMod5).symm))
end NumberTheory.GaloisDeformation.SchlessingerPolarizedHull

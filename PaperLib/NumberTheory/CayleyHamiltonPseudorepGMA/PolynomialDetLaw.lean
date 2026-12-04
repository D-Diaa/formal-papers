module

public import PaperLib.RingTheory.PolynomialLaw.Determinant
public import TauCeti.RingTheory.DividedPowerAlgebra.RobyAlgebra
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Multiplicative Homogeneous Polynomial Determinant Laws

This file develops the characteristic-free theory of degree-`d` multiplicative polynomial laws
(determinant laws / pseudorepresentations) `D : R →ₚₗ[A] A` on an associative `A`-algebra `R`,
following Roby (1963), Chenevier (2014), and Bellaïche–Chenevier (2009, Chapter 1).

## Main Definitions

* `PolynomialLaw.DeterminantLaw A R d`: a degree-`d` homogeneous multiplicative `A`-polynomial
  law `R →ₚₗ[A] A`, equivalently an `A`-algebra homomorphism from Roby's divided-power algebra
  `RobyAlgebra A R d →ₐ[A] A`.
* `PolynomialLaw.DeterminantLaw.eval`: the scalar evaluation `S ⊗[A] R → S` for any commutative
  `A`-algebra `S`.
* `PolynomialLaw.DeterminantLaw.charpoly` and `charpolyRev`: the characteristic polynomial
  `P_D(r, X) = D(X - r)` and reverse characteristic polynomial `D(1 - X r)`.
* `PolynomialLaw.DeterminantLaw.extTraceLaw`, `extTrace`, and `trace`: the degree-`k` exterior
  trace laws `Λ_k` and the trace linear form `Λ_1 : R →ₗ[A] A`.

## Main Results

* `PolynomialLaw.DeterminantLaw.charpoly_monic` and `charpoly_mul_comm`: `P_D(r, X)` is monic of
  degree `d` and satisfies `P_D(r s, X) = P_D(s r, X)` over every commutative ring `A`.
* `PolynomialLaw.DeterminantLaw.newton_identity`: the characteristic-free Newton/Amitsur
  identity `k • Λ_k(r) = ∑_{j=1}^k (-1)^{j-1} Λ_{k-j}(r) T(r^j)`.
* `PolynomialLaw.DeterminantLaw.eq_of_trace_eq_of_isUnit_factorial`: when `d!` is invertible
  in `A`, a degree-`d` determinant law is uniquely determined by its trace linear form.
-/

open scoped TensorProduct Polynomial
open Polynomial TensorProduct

namespace PolynomialLaw

public noncomputable section

universe u v w

/-- A degree-`d` multiplicative polynomial law (determinant law / pseudorepresentation)
from an `A`-algebra `R` to `A`. -/
@[ext]
structure DeterminantLaw (A : Type u) [CommRing A] (R : Type v) [Ring R] [Algebra A R]
    (d : ℕ) where
  /-- The underlying `A`-polynomial law `R →ₚₗ[A] A`. -/
  toPolynomialLaw : R →ₚₗ[A] A
  /-- Homogeneity of degree `d`. -/
  isHomogeneous : toPolynomialLaw.IsHomogeneousOfDegree d
  /-- Multiplicativity over every commutative `A`-algebra. -/
  isMultiplicative : toPolynomialLaw.IsMultiplicative

namespace DeterminantLaw

variable {A : Type u} [CommRing A] {R : Type v} [Ring R] [Algebra A R] {d : ℕ}

/-- Scalar evaluation of a determinant law at a commutative `A`-algebra `S`. -/
def eval (D : DeterminantLaw A R d) (S : Type w) [CommRing S] [Algebra A S]
    (x : S ⊗[A] R) : S :=
  TensorProduct.rid A S (D.toPolynomialLaw.toFun S x)

theorem eval_def (D : DeterminantLaw A R d) (S : Type w) [CommRing S] [Algebra A S]
    (x : S ⊗[A] R) :
    D.eval S x = TensorProduct.rid A S (D.toPolynomialLaw.toFun S x) := by rfl

/-- The ground map `R → A` of a determinant law. -/
def ground (D : DeterminantLaw A R d) (r : R) : A :=
  D.toPolynomialLaw.ground r

theorem ground_def (D : DeterminantLaw A R d) (r : R) :
    D.ground r = D.toPolynomialLaw.ground r := by rfl

private lemma rid_mul_tmul_one {S : Type*} [CommSemiring S] [Algebra A S] (x y : S ⊗[A] A) :
    TensorProduct.rid A S (x * y) = TensorProduct.rid A S x * TensorProduct.rid A S y := by
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
    induction y using TensorProduct.inductionOn with
    | tmul s' a' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.rid_tmul, Algebra.smul_def,
        map_mul]; ring
    | add y₁ y₂ h₁ h₂ => simp [mul_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp [add_mul, h₁, h₂]

private lemma rid_smul_eq {S : Type*} [CommSemiring S] [Algebra A S] (s : S) (x : S ⊗[A] A) :
    TensorProduct.rid A S (s • x) = s * TensorProduct.rid A S x := by
  induction x using TensorProduct.inductionOn with
  | tmul s' a =>
    change TensorProduct.rid A S ((s * s') ⊗ₜ[A] a) = s * TensorProduct.rid A S (s' ⊗ₜ[A] a)
    simp only [TensorProduct.rid_tmul, Algebra.smul_def]; ring
  | add x₁ x₂ h₁ h₂ => simp [smul_add, mul_add, h₁, h₂]

private lemma rid_one_eq {S : Type*} [CommSemiring S] [Algebra A S] :
    TensorProduct.rid A S (1 : S ⊗[A] A) = 1 := by
  change TensorProduct.rid A S ((1 : S) ⊗ₜ[A] (1 : A)) = 1; simp

private lemma rid_rTensor_apply {S S' : Type*} [CommSemiring S] [Algebra A S]
    [CommSemiring S'] [Algebra A S'] (φ : S →ₐ[A] S') (w : S ⊗[A] A) :
    TensorProduct.rid A S' (φ.toLinearMap.rTensor A w) = φ (TensorProduct.rid A S w) := by
  induction w using TensorProduct.inductionOn with
  | tmul s a => simp [Algebra.smul_def, map_mul, AlgHom.commutes]
  | add w₁ w₂ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma toFun_eq_eval_tmul_one (D : DeterminantLaw A R d) (S : Type w) [CommRing S]
    [Algebra A S] (x : S ⊗[A] R) :
    D.toPolynomialLaw.toFun S x = D.eval S x ⊗ₜ[A] (1 : A) := by
  rw [eval, ← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]

@[simp]
theorem eval_one (D : DeterminantLaw A R d) (S : Type w) [CommRing S] [Algebra A S] :
    D.eval S 1 = 1 := by
  rw [eval, D.isMultiplicative.toFun_one S, rid_one_eq]

@[simp]
theorem eval_mul (D : DeterminantLaw A R d) (S : Type w) [CommRing S] [Algebra A S]
    (x y : S ⊗[A] R) :
    D.eval S (x * y) = D.eval S x * D.eval S y := by
  rw [eval, D.isMultiplicative.toFun_mul, rid_mul_tmul_one, ← eval, ← eval]

@[simp]
theorem eval_pow (D : DeterminantLaw A R d) (S : Type w) [CommRing S] [Algebra A S]
    (x : S ⊗[A] R) (n : ℕ) :
    D.eval S (x ^ n) = D.eval S x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, eval_mul, ih]

@[simp]
theorem eval_smul (D : DeterminantLaw A R d) (S : Type w) [CommRing S] [Algebra A S]
    (s : S) (x : S ⊗[A] R) :
    D.eval S (s • x) = s ^ d * D.eval S x := by
  rw [eval, D.isHomogeneous.toFun_smul, rid_smul_eq, ← eval]

@[simp]
theorem eval_tmul (D : DeterminantLaw A R d) (S : Type w) [CommRing S] [Algebra A S]
    (s : S) (r : R) :
    D.eval S (s ⊗ₜ[A] r) = s ^ d * algebraMap A S (D.ground r) := by
  have h1 : s ⊗ₜ[A] r = s • ((1 : S) ⊗ₜ[A] r) := by simp [TensorProduct.smul_tmul']
  rw [h1, eval_smul, eval, ← PolynomialLaw.one_tmul_ground]
  simp [Algebra.smul_def, ground]

theorem eval_one_tmul (D : DeterminantLaw A R d) (S : Type w) [CommRing S] [Algebra A S] (r : R) :
    D.eval S ((1 : S) ⊗ₜ[A] r) = algebraMap A S (D.ground r) := by
  simp [eval_tmul]

theorem eval_algebraMap (D : DeterminantLaw A R d) (S : Type w) [CommRing S] [Algebra A S]
    (s : S) :
    D.eval S (s ⊗ₜ[A] (1 : R)) = s ^ d := by
  rw [eval_tmul, ground, D.isMultiplicative.ground_one, map_one, mul_one]

@[simp]
theorem eval_zero_of_ne_zero (D : DeterminantLaw A R d) (hd : d ≠ 0)
    (S : Type w) [CommRing S] [Algebra A S] :
    D.eval S 0 = 0 := by
  rw [eval, D.isHomogeneous.toFun_zero_of_ne_zero hd S, map_zero]

theorem eval_isCompat (D : DeterminantLaw A R d) {S : Type*} [CommRing S] [Algebra A S]
    {T : Type*} [CommRing T] [Algebra A T] (h : S →ₐ[A] T) (x : S ⊗[A] R) :
    h (D.eval S x) = D.eval T (h.toLinearMap.rTensor R x) := by
  rw [eval, eval]
  have hcp := PolynomialLaw.isCompat_apply (f := D.toPolynomialLaw) h x
  rw [← hcp]
  have hcomm : ∀ z : S ⊗[A] A,
      h (TensorProduct.rid A S z) = TensorProduct.rid A T (h.toLinearMap.rTensor A z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s a => simp [Algebra.smul_def]
    | add z₁ z₂ h₁ h₂ => simp [h₁, h₂]
  exact hcomm _

theorem eval_isUnit (D : DeterminantLaw A R d) {S : Type w} [CommRing S] [Algebra A S]
    {x : S ⊗[A] R} (hx : IsUnit x) : IsUnit (D.eval S x) := by
  rcases hx with ⟨u, rfl⟩
  refine ⟨⟨D.eval S u.1, D.eval S u.2, ?_, ?_⟩, rfl⟩
  · rw [← eval_mul, u.val_inv, eval_one]
  · rw [← eval_mul, u.inv_val, eval_one]

theorem eval_conj (D : DeterminantLaw A R d) {S : Type w} [CommRing S] [Algebra A S]
    (u : (S ⊗[A] R)ˣ) (x : S ⊗[A] R) :
    D.eval S (u.1 * x * u.2) = D.eval S x := by
  rw [eval_mul, eval_mul, mul_comm (D.eval S u.1 * D.eval S x), ← mul_assoc,
    ← eval_mul, u.inv_val, eval_one, one_mul]

@[simp]
theorem ground_one (D : DeterminantLaw A R d) : D.ground 1 = 1 :=
  D.isMultiplicative.ground_one

@[simp]
theorem ground_mul (D : DeterminantLaw A R d) (r s : R) :
    D.ground (r * s) = D.ground r * D.ground s :=
  D.isMultiplicative.ground_mul r s

@[simp]
theorem ground_pow (D : DeterminantLaw A R d) (r : R) (n : ℕ) :
    D.ground (r ^ n) = D.ground r ^ n :=
  D.isMultiplicative.ground_pow r n

@[simp]
theorem ground_smul (D : DeterminantLaw A R d) (a : A) (r : R) :
    D.ground (a • r) = a ^ d * D.ground r := by
  simpa [ground_def, smul_eq_mul] using D.isHomogeneous.ground_smul a r

theorem ext_eval {D₁ D₂ : DeterminantLaw A R d}
    (h : ∀ (S : Type u) [CommRing S] [Algebra A S] (x : S ⊗[A] R), D₁.eval S x = D₂.eval S x) :
    D₁ = D₂ := by
  apply DeterminantLaw.ext
  apply PolynomialLaw.ext_coeff
  intro n m
  ext k
  rw [PolynomialLaw.coeff_apply, PolynomialLaw.coeff_apply,
    toFun_eq_eval_tmul_one, toFun_eq_eval_tmul_one, h (MvPolynomial (Fin n) A)]

section
variable (A R)

/-- Equivalence between degree-`d` determinant laws and `A`-algebra homomorphisms out of
Roby's divided-power algebra `RobyAlgebra A R d`. -/
def robyAlgHomEquiv (d : ℕ) :
    DeterminantLaw A R d ≃ (DividedPowerAlgebra.RobyAlgebra A R d →ₐ[A] A) where
  toFun D := (DividedPowerAlgebra.RobyAlgebra.algHomEquiv A R d A).symm
    ⟨D.toPolynomialLaw, D.isHomogeneous, D.isMultiplicative⟩
  invFun φ :=
    { toPolynomialLaw := (DividedPowerAlgebra.RobyAlgebra.algHomEquiv A R d A φ).1
      isHomogeneous := (DividedPowerAlgebra.RobyAlgebra.algHomEquiv A R d A φ).2.1
      isMultiplicative := (DividedPowerAlgebra.RobyAlgebra.algHomEquiv A R d A φ).2.2 }
  left_inv D := by
    apply DeterminantLaw.ext
    simp
  right_inv φ := by
    exact (DividedPowerAlgebra.RobyAlgebra.algHomEquiv A R d A).symm_apply_apply φ

/-- The trivial degree-`0` determinant law `1`. -/
def one : DeterminantLaw A R 0 where
  toPolynomialLaw := 1
  isHomogeneous := PolynomialLaw.isHomogeneousOfDegree_one_const
  isMultiplicative :=
    { toFun'_one := fun S _ _ ↦ by simp
      toFun'_mul := fun x y ↦ by simp }

end

@[simp]
theorem eval_oneLaw (S : Type w) [CommRing S] [Algebra A S] (x : S ⊗[A] R) :
    (one A R).eval S x = 1 := by
  rw [eval, one, PolynomialLaw.toFun_one, Pi.one_apply, rid_one_eq]

/-- Pullback of a determinant law along an `A`-algebra homomorphism. -/
def compAlgHom {R' : Type*} [Ring R'] [Algebra A R'] (D : DeterminantLaw A R' d)
    (f : R →ₐ[A] R') : DeterminantLaw A R d where
  toPolynomialLaw := D.toPolynomialLaw.comp f.toLinearMap.toPolynomialLaw
  isHomogeneous := by
    simpa using D.isHomogeneous.comp f.toLinearMap.isHomogeneousOfDegree_toPolynomialLaw
  isMultiplicative := D.isMultiplicative.comp f.isMultiplicative_toPolynomialLaw

@[simp]
theorem eval_compAlgHom {R' : Type*} [Ring R'] [Algebra A R'] (D : DeterminantLaw A R' d)
    (f : R →ₐ[A] R') (S : Type w) [CommRing S] [Algebra A S] (x : S ⊗[A] R) :
    (D.compAlgHom f).eval S x = D.eval S (f.toLinearMap.baseChange S x) := by
  rw [eval, compAlgHom, PolynomialLaw.toFun_comp_apply, LinearMap.toPolynomialLaw_toFun, eval]

@[simp]
theorem ground_compAlgHom {R' : Type*} [Ring R'] [Algebra A R'] (D : DeterminantLaw A R' d)
    (f : R →ₐ[A] R') (r : R) :
    (D.compAlgHom f).ground r = D.ground (f r) := by
  change (D.toPolynomialLaw.comp f.toLinearMap.toPolynomialLaw).ground r = _
  rw [PolynomialLaw.ground_apply, PolynomialLaw.toFun'_eq_toFun, PolynomialLaw.toFun_comp_apply,
    LinearMap.toPolynomialLaw_toFun, LinearMap.baseChange_tmul, ← PolynomialLaw.one_tmul_ground]
  simp [ground]

/-- Pointwise product of two determinant laws of degrees `d₁` and `d₂`, yielding a determinant
law of degree `d₁ + d₂`. -/
def mul {d₁ d₂ : ℕ} (D₁ : DeterminantLaw A R d₁) (D₂ : DeterminantLaw A R d₂) :
    DeterminantLaw A R (d₁ + d₂) where
  toPolynomialLaw := D₁.toPolynomialLaw * D₂.toPolynomialLaw
  isHomogeneous := D₁.isHomogeneous.mul D₂.isHomogeneous
  isMultiplicative :=
    { toFun'_one := fun S _ _ ↦ by
        rw [PolynomialLaw.toFun'_mul, D₁.isMultiplicative.toFun'_one,
          D₂.isMultiplicative.toFun'_one, mul_one]
      toFun'_mul := fun {S _ _} x y ↦ by
        rw [PolynomialLaw.toFun'_mul, PolynomialLaw.toFun'_mul, PolynomialLaw.toFun'_mul,
          D₁.isMultiplicative.toFun'_mul, D₂.isMultiplicative.toFun'_mul]
        ring }

@[simp]
theorem eval_mulLaw {d₁ d₂ : ℕ} (D₁ : DeterminantLaw A R d₁) (D₂ : DeterminantLaw A R d₂)
    (S : Type w) [CommRing S] [Algebra A S] (x : S ⊗[A] R) :
    (D₁.mul D₂).eval S x = D₁.eval S x * D₂.eval S x := by
  rw [eval, mul, PolynomialLaw.toFun_mul_apply, rid_mul_tmul_one, eval, eval]

@[simp]
theorem ground_mulLaw {d₁ d₂ : ℕ} (D₁ : DeterminantLaw A R d₁) (D₂ : DeterminantLaw A R d₂)
    (r : R) :
    (D₁.mul D₂).ground r = D₁.ground r * D₂.ground r := by
  change (D₁.toPolynomialLaw * D₂.toPolynomialLaw).ground r = _
  rw [PolynomialLaw.ground_mul, Pi.mul_apply, ground, ground]

private lemma cancelBaseChange_one (B : Type w) [CommRing B] [Algebra A B]
    (S : Type*) [CommSemiring S] [Algebra A S] [Algebra B S] [IsScalarTower A B S] :
    TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R
      (1 : S ⊗[B] (B ⊗[A] R)) = 1 := by
  change TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R
    ((1 : S) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] (1 : R))) = (1 : S) ⊗ₜ[A] (1 : R)
  simp

private lemma cancelBaseChange_mul (B : Type w) [CommRing B] [Algebra A B]
    (S : Type*) [CommSemiring S] [Algebra A S] [Algebra B S] [IsScalarTower A B S]
    (x y : S ⊗[B] (B ⊗[A] R)) :
    TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R (x * y) =
      TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R x *
        TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R y := by
  induction x using TensorProduct.inductionOn with
  | tmul s₁ br₁ =>
    induction br₁ using TensorProduct.inductionOn with
    | tmul b₁ r₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul s₂ br₂ =>
        induction br₂ using TensorProduct.inductionOn with
        | tmul b₂ r₂ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul,
            TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
            Algebra.smul_def, map_mul]; congr 1; ring
        | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.tmul_add, mul_add, map_add]; rw [h₁, h₂]
      | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add]; rw [h₁, h₂]
    | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.tmul_add, add_mul, map_add]; rw [h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add]; rw [h₁, h₂]

private lemma cancelBaseChange_rTensor (B : Type w) [CommRing B] [Algebra A B]
    {S S' : Type*} [CommSemiring S] [Algebra A S] [Algebra B S] [IsScalarTower A B S]
    [CommSemiring S'] [Algebra A S'] [Algebra B S'] [IsScalarTower A B S']
    (φ : S →ₐ[B] S') (z : S ⊗[B] (B ⊗[A] R)) :
    (φ.restrictScalars A).toLinearMap.rTensor R
        (TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R z) =
      TensorProduct.AlgebraTensorModule.cancelBaseChange A B S' S' R
        (φ.toLinearMap.rTensor (B ⊗[A] R) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s br =>
    induction br using TensorProduct.inductionOn with
    | tmul b r => simp [Algebra.smul_def, map_mul, AlgHom.commutes]
    | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add]; rw [h₁, h₂]
  | add z₁ z₂ h₁ h₂ => simp only [map_add]; rw [h₁, h₂]

private lemma exists_fin_sum_tmul_alg (B : Type w) [CommRing B]
    {M : Type*} [AddCommGroup M] [Module B M]
    {S : Type*} [CommRing S] [Algebra B S] (z : S ⊗[B] M) :
    ∃ (n : ℕ) (s : Fin n → S) (m : Fin n → M), z = ∑ i : Fin n, s i ⊗ₜ[B] m i := by
  induction z using TensorProduct.inductionOn with
  | tmul s m => exact ⟨1, fun _ ↦ s, fun _ ↦ m, by simp⟩
  | add z₁ z₂ h₁ h₂ =>
    rcases h₁ with ⟨n₁, s₁, m₁, rfl⟩
    rcases h₂ with ⟨n₂, s₂, m₂, rfl⟩
    refine ⟨n₁ + n₂, Fin.append s₁ s₂, Fin.append m₁ m₂, ?_⟩
    rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

/-- Base change of a determinant law along a commutative `A`-algebra `B`. -/
def baseChange (B : Type w) [CommRing B] [Algebra A B] (D : DeterminantLaw A R d) :
    DeterminantLaw B (B ⊗[A] R) d where
  toPolynomialLaw :=
    { toFun' S _ _ z :=
        let _ : Algebra A S := Algebra.compHom S (algebraMap A B)
        let _ : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq' rfl
        TensorProduct.rid A S
          (D.toPolynomialLaw.toFun S
            (TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R z)) ⊗ₜ[B] (1 : B)
      isCompat' {S _ _ S' _ _} φ := by
        let _ : Algebra A S := Algebra.compHom S (algebraMap A B)
        let _ : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq' rfl
        let _ : Algebra A S' := Algebra.compHom S' (algebraMap A B)
        let _ : IsScalarTower A B S' := IsScalarTower.of_algebraMap_eq' rfl
        ext z
        simp only [Function.comp_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
        congr 1
        have hcp := PolynomialLaw.isCompat_apply (f := D.toPolynomialLaw) (φ.restrictScalars A)
          (TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R z)
        have hrid := rid_rTensor_apply (φ.restrictScalars A)
          (D.toPolynomialLaw.toFun S
            (TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R z))
        change (φ.restrictScalars A) _ = _
        rw [← hrid, hcp, cancelBaseChange_rTensor] }
  isHomogeneous := by
    rw [PolynomialLaw.isHomogeneousOfDegree_iff]
    intro S _ _ s z
    let _ : Algebra A S := Algebra.compHom S (algebraMap A B)
    let _ : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq' rfl
    change TensorProduct.rid A S (D.toPolynomialLaw.toFun S
        (TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R (s • z))) ⊗ₜ[B] (1 : B) =
      s ^ d • (TensorProduct.rid A S (D.toPolynomialLaw.toFun S
        (TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R z)) ⊗ₜ[B] (1 : B))
    rw [map_smul, D.isHomogeneous.toFun_smul, rid_smul_eq, TensorProduct.smul_tmul']; rfl
  isMultiplicative :=
    { toFun'_one S _ _ := by
        let _ : Algebra A S := Algebra.compHom S (algebraMap A B)
        let _ : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq' rfl
        change TensorProduct.rid A S (D.toPolynomialLaw.toFun S
            (TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R 1)) ⊗ₜ[B] (1 : B) = 1
        rw [cancelBaseChange_one, D.isMultiplicative.toFun_one S, rid_one_eq]; rfl
      toFun'_mul := fun {S _ _} x y ↦ by
        let _ : Algebra A S := Algebra.compHom S (algebraMap A B)
        let _ : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq' rfl
        change TensorProduct.rid A S (D.toPolynomialLaw.toFun S
            (TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R (x * y))) ⊗ₜ[B]
            (1 : B) =
          (TensorProduct.rid A S (D.toPolynomialLaw.toFun S
              (TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R x)) ⊗ₜ[B] (1 : B)) *
            (TensorProduct.rid A S (D.toPolynomialLaw.toFun S
              (TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R y)) ⊗ₜ[B] (1 : B))
        rw [cancelBaseChange_mul, D.isMultiplicative.toFun_mul, rid_mul_tmul_one,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one] }

private lemma eval_baseChange_of_hom (B : Type w) [CommRing B] [Algebra A B]
    (D : DeterminantLaw A R d) {P : Type w} [CommRing P] [Algebra B P]
    {S : Type*} [CommRing S] [Algebra A S] [Algebra B S] [IsScalarTower A B S]
    (φ : P →ₐ[B] S) (z₀ : P ⊗[B] (B ⊗[A] R)) :
    (D.baseChange B).eval S (φ.toLinearMap.rTensor (B ⊗[A] R) z₀) =
      D.eval S (TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R
        (φ.toLinearMap.rTensor (B ⊗[A] R) z₀)) := by
  let _ : Algebra A P := Algebra.compHom P (algebraMap A B)
  let _ : IsScalarTower A B P := IsScalarTower.of_algebraMap_eq' rfl
  rw [← (D.baseChange B).eval_isCompat φ z₀]
  have hevalP : (D.baseChange B).eval P z₀ =
      D.eval P (TensorProduct.AlgebraTensorModule.cancelBaseChange A B P P R z₀) := by
    rw [eval, ← PolynomialLaw.toFun'_eq_toFun]
    change TensorProduct.rid B P
      (D.eval P (TensorProduct.AlgebraTensorModule.cancelBaseChange A B P P R z₀) ⊗ₜ[B] (1 : B)) = _
    simp
  rw [hevalP, ← cancelBaseChange_rTensor B φ z₀]
  exact D.eval_isCompat (φ.restrictScalars A) _

theorem eval_baseChange (B : Type w) [CommRing B] [Algebra A B] (D : DeterminantLaw A R d)
    (S : Type*) [CommRing S] [Algebra A S] [Algebra B S] [IsScalarTower A B S]
    (z : S ⊗[B] (B ⊗[A] R)) :
    (D.baseChange B).eval S z =
      D.eval S (TensorProduct.AlgebraTensorModule.cancelBaseChange A B S S R z) := by
  rcases exists_fin_sum_tmul_alg B z with ⟨n, s, x, rfl⟩
  let φ : MvPolynomial (Fin n) B →ₐ[B] S := MvPolynomial.aeval s
  let z₀ : MvPolynomial (Fin n) B ⊗[B] (B ⊗[A] R) :=
    ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) B) ⊗ₜ[B] x i
  have hz : φ.toLinearMap.rTensor (B ⊗[A] R) z₀ = ∑ i : Fin n, s i ⊗ₜ[B] x i := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
    exact congrArg (· ⊗ₜ[B] x i) (MvPolynomial.aeval_X s i)
  rw [← hz]
  exact eval_baseChange_of_hom B D φ z₀

section
variable (A)

/-- The determinant polynomial law on `Matrix I I A`. -/
def ofMatrixDet (I : Type*) [Fintype I] [DecidableEq I] :
    DeterminantLaw A (Matrix I I A) (Fintype.card I) where
  toPolynomialLaw := Matrix.detPolynomialLaw I A
  isHomogeneous := Matrix.isHomogeneousOfDegree_detPolynomialLaw I A
  isMultiplicative := Matrix.isMultiplicative_detPolynomialLaw I A

end

@[simp]
theorem eval_ofMatrixDet (I : Type*) [Fintype I] [DecidableEq I]
    (S : Type w) [CommRing S] [Algebra A S] (z : S ⊗[A] Matrix I I A) :
    (ofMatrixDet A I).eval S z = ((matrixEquivTensor I A S).symm z).det := by
  rw [eval, ofMatrixDet, Matrix.detPolynomialLaw_toFun]
  simp

@[simp]
theorem ground_ofMatrixDet (I : Type*) [Fintype I] [DecidableEq I] (M : Matrix I I A) :
    (ofMatrixDet A I).ground M = M.det :=
  Matrix.ground_detPolynomialLaw I A M

/-- A degree-`1` determinant law associated to an `A`-algebra homomorphism `R →ₐ[A] A`. -/
def ofAlgHom (χ : R →ₐ[A] A) : DeterminantLaw A R 1 where
  toPolynomialLaw := χ.toLinearMap.toPolynomialLaw
  isHomogeneous := χ.toLinearMap.isHomogeneousOfDegree_toPolynomialLaw
  isMultiplicative := χ.isMultiplicative_toPolynomialLaw

@[simp]
theorem ground_ofAlgHom (χ : R →ₐ[A] A) (r : R) :
    (ofAlgHom χ).ground r = χ r := by
  change χ.toLinearMap.toPolynomialLaw.ground r = χ r
  simp [LinearMap.ground_toPolynomialLaw]

/-- The degree-`d` determinant law induced by a matrix representation `ρ : R →ₐ[A] M_d(A)`. -/
def ofMatrixRep (ρ : R →ₐ[A] Matrix (Fin d) (Fin d) A) : DeterminantLaw A R d where
  toPolynomialLaw := ((ofMatrixDet A (Fin d)).compAlgHom ρ).toPolynomialLaw
  isHomogeneous := by
    simpa [Fintype.card_fin] using ((ofMatrixDet A (Fin d)).compAlgHom ρ).isHomogeneous
  isMultiplicative := ((ofMatrixDet A (Fin d)).compAlgHom ρ).isMultiplicative

@[simp]
theorem eval_ofMatrixRep (ρ : R →ₐ[A] Matrix (Fin d) (Fin d) A)
    (S : Type w) [CommRing S] [Algebra A S] (z : S ⊗[A] R) :
    (ofMatrixRep ρ).eval S z =
      ((matrixEquivTensor (Fin d) A S).symm (ρ.toLinearMap.baseChange S z)).det := by
  change ((ofMatrixDet A (Fin d)).compAlgHom ρ).eval S z = _
  rw [eval_compAlgHom, eval_ofMatrixDet]

@[simp]
theorem ground_ofMatrixRep (ρ : R →ₐ[A] Matrix (Fin d) (Fin d) A) (r : R) :
    (ofMatrixRep ρ).ground r = (ρ r).det :=
  (ground_compAlgHom (ofMatrixDet A (Fin d)) ρ r).trans (ground_ofMatrixDet (Fin d) (ρ r))

/-! ### Characteristic Polynomial and Reverse Characteristic Polynomial -/

/-- The characteristic polynomial `P_D(r, X) = D(X - r) ∈ A[X]` of an element `r : R`. -/
def charpoly (D : DeterminantLaw A R d) (r : R) : Polynomial A :=
  D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] (1 : R) - (1 : Polynomial A) ⊗ₜ[A] r)

/-- The reverse characteristic polynomial `D(1 - X r) ∈ A[X]` of an element `r : R`. -/
def charpolyRev (D : DeterminantLaw A R d) (r : R) : Polynomial A :=
  D.eval (Polynomial A) ((1 : Polynomial A) ⊗ₜ[A] (1 : R) - Polynomial.X ⊗ₜ[A] r)

theorem charpoly_def (D : DeterminantLaw A R d) (r : R) :
    D.charpoly r =
      D.eval (Polynomial A) (Polynomial.X ⊗ₜ[A] (1 : R) - (1 : Polynomial A) ⊗ₜ[A] r) := by rfl

theorem charpolyRev_def (D : DeterminantLaw A R d) (r : R) :
    D.charpolyRev r =
      D.eval (Polynomial A) ((1 : Polynomial A) ⊗ₜ[A] (1 : R) - Polynomial.X ⊗ₜ[A] r) := by rfl

theorem map_charpoly (D : DeterminantLaw A R d) {B : Type*} [CommRing B] [Algebra A B] (r : R) :
    (D.charpoly r).map (algebraMap A B) =
      D.eval (Polynomial B)
        (Polynomial.X ⊗ₜ[A] (1 : R) - (1 : Polynomial B) ⊗ₜ[A] r) := by
  let h : Polynomial A →ₐ[A] Polynomial B := Polynomial.mapAlgHom (Algebra.ofId A B)
  have h1 := D.eval_isCompat h (Polynomial.X ⊗ₜ[A] (1 : R) - (1 : Polynomial A) ⊗ₜ[A] r)
  have hmap : h (D.charpoly r) = (D.charpoly r).map (algebraMap A B) := rfl
  rw [← hmap, charpoly_def, h1]
  congr 1
  simp [h, map_sub]

theorem map_charpolyRev (D : DeterminantLaw A R d) {B : Type*} [CommRing B] [Algebra A B]
    (r : R) :
    (D.charpolyRev r).map (algebraMap A B) =
      D.eval (Polynomial B)
        ((1 : Polynomial B) ⊗ₜ[A] (1 : R) - Polynomial.X ⊗ₜ[A] r) := by
  let h : Polynomial A →ₐ[A] Polynomial B := Polynomial.mapAlgHom (Algebra.ofId A B)
  have h1 := D.eval_isCompat h ((1 : Polynomial A) ⊗ₜ[A] (1 : R) - Polynomial.X ⊗ₜ[A] r)
  have hmap : h (D.charpolyRev r) = (D.charpolyRev r).map (algebraMap A B) := rfl
  rw [← hmap, charpolyRev_def, h1]
  congr 1
  simp [h, map_sub]

theorem eval_charpoly (D : DeterminantLaw A R d) (r : R) (a : A) :
    (D.charpoly r).eval a = D.ground (algebraMap A R a - r) := by
  let h : Polynomial A →ₐ[A] A := Polynomial.aeval a
  have h1 := D.eval_isCompat h (Polynomial.X ⊗ₜ[A] (1 : R) - (1 : Polynomial A) ⊗ₜ[A] r)
  have h2 : h (D.charpoly r) = (D.charpoly r).eval a := by simp [h]
  rw [← h2, charpoly_def, h1]
  have harg : h.toLinearMap.rTensor R
      (Polynomial.X ⊗ₜ[A] (1 : R) - (1 : Polynomial A) ⊗ₜ[A] r) =
      (1 : A) ⊗ₜ[A] (algebraMap A R a - r) := by
    rw [map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.tmul_sub]
    have hX : h Polynomial.X = a := by simp [h]
    have h1' : h (1 : Polynomial A) = 1 := map_one h
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hX, h1',
      Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  rw [harg, eval_one_tmul, Algebra.algebraMap_self, RingHom.id_apply]

theorem eval_charpolyRev (D : DeterminantLaw A R d) (r : R) (a : A) :
    (D.charpolyRev r).eval a = D.ground (1 - a • r) := by
  let h : Polynomial A →ₐ[A] A := Polynomial.aeval a
  have h1 := D.eval_isCompat h ((1 : Polynomial A) ⊗ₜ[A] (1 : R) - Polynomial.X ⊗ₜ[A] r)
  have h2 : h (D.charpolyRev r) = (D.charpolyRev r).eval a := by simp [h]
  rw [← h2, charpolyRev_def, h1]
  have harg : h.toLinearMap.rTensor R
      ((1 : Polynomial A) ⊗ₜ[A] (1 : R) - Polynomial.X ⊗ₜ[A] r) =
      (1 : A) ⊗ₜ[A] (1 - a • r) := by
    rw [map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.tmul_sub]
    have hX : h Polynomial.X = a := by simp [h]
    have h1' : h (1 : Polynomial A) = 1 := map_one h
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hX, h1',
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [harg, eval_one_tmul, Algebra.algebraMap_self, RingHom.id_apply]

/-- Expanding `D(X ⊗ r₁ + Y ⊗ r₂)` into bivariate homogeneous coefficients of total degree `d`. -/
private lemma eval_mvPoly_two (D : DeterminantLaw A R d) (r₁ r₂ : R) :
    D.eval (MvPolynomial (Fin 2) A)
      (MvPolynomial.X 0 ⊗ₜ[A] r₁ + MvPolynomial.X 1 ⊗ₜ[A] r₂) =
      (PolynomialLaw.coeff A A ![r₁, r₂] D.toPolynomialLaw).sum fun k a ↦
        MvPolynomial.monomial k a := by
  have hsum :
      MvPolynomial.X (R := A) (0 : Fin 2) ⊗ₜ[A] r₁ + MvPolynomial.X 1 ⊗ₜ[A] r₂ =
        ∑ j : Fin 2, MvPolynomial.X j ⊗ₜ[A] (![r₁, r₂] j) := by
    simp [Fin.sum_univ_two]
  rw [eval, hsum, PolynomialLaw.toFun_sum_X_tmul, map_finsuppSum]
  refine Finsupp.sum_congr fun k _ ↦ ?_
  simp [MvPolynomial.monomial_eq, Algebra.smul_def, mul_comm]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial A) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff A n) f s

private lemma coeff_charpoly_eq_finsupp_sum (D : DeterminantLaw A R d) (r : R) (n : ℕ) :
    (D.charpoly r).coeff n =
      (PolynomialLaw.coeff A A ![(1 : R), -r] D.toPolynomialLaw).sum fun m a ↦
        if m 0 = n then a else 0 := by
  let P : MvPolynomial (Fin 2) A :=
    D.eval (MvPolynomial (Fin 2) A)
      (MvPolynomial.X 0 ⊗ₜ[A] (1 : R) + MvPolynomial.X 1 ⊗ₜ[A] (-r))
  let ev₁ : MvPolynomial (Fin 2) A →ₐ[A] Polynomial A :=
    MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial A)]
  have h₁ : ev₁ P = D.charpoly r := by
    rw [D.eval_isCompat ev₁]
    simp [charpoly, ev₁, map_add, TensorProduct.tmul_neg, sub_eq_add_neg]
  have hP : P = (PolynomialLaw.coeff A A ![(1 : R), -r] D.toPolynomialLaw).sum fun m a ↦
      MvPolynomial.monomial m a := eval_mvPoly_two D 1 (-r)
  rw [← h₁, hP, map_finsuppSum, Finsupp.sum, coeff_finset_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [ev₁, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, eq_comm]

private lemma coeff_charpolyRev_eq_finsupp_sum (D : DeterminantLaw A R d) (r : R) (n : ℕ) :
    (D.charpolyRev r).coeff n =
      (PolynomialLaw.coeff A A ![(1 : R), -r] D.toPolynomialLaw).sum fun m a ↦
        if m 1 = n then a else 0 := by
  let P : MvPolynomial (Fin 2) A :=
    D.eval (MvPolynomial (Fin 2) A)
      (MvPolynomial.X 0 ⊗ₜ[A] (1 : R) + MvPolynomial.X 1 ⊗ₜ[A] (-r))
  let ev₂ : MvPolynomial (Fin 2) A →ₐ[A] Polynomial A :=
    MvPolynomial.aeval ![(1 : Polynomial A), Polynomial.X]
  have h₂ : ev₂ P = D.charpolyRev r := by
    rw [D.eval_isCompat ev₂]
    simp [charpolyRev, ev₂, map_add, TensorProduct.tmul_neg, sub_eq_add_neg]
  have hP : P = (PolynomialLaw.coeff A A ![(1 : R), -r] D.toPolynomialLaw).sum fun m a ↦
      MvPolynomial.monomial m a := eval_mvPoly_two D 1 (-r)
  rw [← h₂, hP, map_finsuppSum, Finsupp.sum, coeff_finset_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [ev₂, MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, eq_comm]

private lemma mem_support_coeff_charpoly_sum_eq (D : DeterminantLaw A R d) (r : R)
    {m : Fin 2 →₀ ℕ}
    (hm : m ∈ (PolynomialLaw.coeff A A ![(1 : R), -r] D.toPolynomialLaw).support) :
    m 0 + m 1 = d := by
  by_contra hne
  exact (Finsupp.mem_support_iff.mp hm)
    (D.isHomogeneous.coeff_eq_zero ![(1 : R), -r] (by simpa [Fin.sum_univ_two] using hne))

theorem coeff_charpoly_eq_coeff_charpolyRev (D : DeterminantLaw A R d) (r : R) {k : ℕ}
    (hk : k ≤ d) :
    (D.charpoly r).coeff (d - k) = (D.charpolyRev r).coeff k := by
  rw [coeff_charpoly_eq_finsupp_sum, coeff_charpolyRev_eq_finsupp_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hsum := mem_support_coeff_charpoly_sum_eq D r hm
  have hiff : m 0 = d - k ↔ m 1 = k := by omega
  simp [hiff]

theorem coeff_charpoly_eq_zero_of_lt (D : DeterminantLaw A R d) (r : R) {n : ℕ} (hn : d < n) :
    (D.charpoly r).coeff n = 0 := by
  rw [coeff_charpoly_eq_finsupp_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hsum := mem_support_coeff_charpoly_sum_eq D r hm
  have hne : m 0 ≠ n := by omega
  simp [hne]

theorem coeff_charpolyRev_eq_zero_of_lt (D : DeterminantLaw A R d) (r : R) {n : ℕ} (hn : d < n) :
    (D.charpolyRev r).coeff n = 0 := by
  rw [coeff_charpolyRev_eq_finsupp_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hsum := mem_support_coeff_charpoly_sum_eq D r hm
  have hne : m 1 ≠ n := by omega
  simp [hne]

@[simp]
theorem coeff_charpolyRev_zero (D : DeterminantLaw A R d) (r : R) :
    (D.charpolyRev r).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_charpolyRev]
  simp only [_root_.zero_smul, sub_zero, ground_one]

@[simp]
theorem coeff_charpoly_self (D : DeterminantLaw A R d) (r : R) :
    (D.charpoly r).coeff d = 1 := by
  simpa using D.coeff_charpoly_eq_coeff_charpolyRev r (Nat.zero_le d)

@[simp]
theorem coeff_charpoly_zero (D : DeterminantLaw A R d) (r : R) :
    (D.charpoly r).coeff 0 = (-1 : A) ^ d * D.ground r := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_charpoly, map_zero, zero_sub,
    show -r = (-1 : A) • r by simp, ground_smul]

@[simp]
theorem coeff_charpolyRev_self (D : DeterminantLaw A R d) (r : R) :
    (D.charpolyRev r).coeff d = (-1 : A) ^ d * D.ground r := by
  have h := D.coeff_charpoly_eq_coeff_charpolyRev r (le_refl d)
  rw [Nat.sub_self] at h
  exact h.symm.trans (D.coeff_charpoly_zero r)

theorem natDegree_charpoly_le (D : DeterminantLaw A R d) (r : R) :
    (D.charpoly r).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ D.coeff_charpoly_eq_zero_of_lt r hn

theorem natDegree_charpolyRev_le (D : DeterminantLaw A R d) (r : R) :
    (D.charpolyRev r).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hn ↦ D.coeff_charpolyRev_eq_zero_of_lt r hn

theorem charpoly_monic (D : DeterminantLaw A R d) (r : R) : (D.charpoly r).Monic := by
  by_cases hA : Nontrivial A
  · have hdeg : (D.charpoly r).natDegree = d :=
      le_antisymm (D.natDegree_charpoly_le r)
        (Polynomial.le_natDegree_of_ne_zero (by simp))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, coeff_charpoly_self]
  · rw [not_nontrivial_iff_subsingleton] at hA
    exact Polynomial.monic_of_subsingleton _

theorem natDegree_charpoly [Nontrivial A] (D : DeterminantLaw A R d) (r : R) :
    (D.charpoly r).natDegree = d :=
  le_antisymm (D.natDegree_charpoly_le r)
    (Polynomial.le_natDegree_of_ne_zero (by simp))

@[simp]
theorem charpoly_zero (D : DeterminantLaw A R d) :
    D.charpoly 0 = Polynomial.X ^ d := by
  rw [charpoly, TensorProduct.tmul_zero, sub_zero, eval_algebraMap]

@[simp]
theorem charpoly_one (D : DeterminantLaw A R d) :
    D.charpoly 1 = (Polynomial.X - 1) ^ d := by
  rw [charpoly, ← TensorProduct.sub_tmul, eval_algebraMap]

@[simp]
theorem charpoly_mulLaw {d₁ d₂ : ℕ} (D₁ : DeterminantLaw A R d₁) (D₂ : DeterminantLaw A R d₂)
    (r : R) :
    (D₁.mul D₂).charpoly r = D₁.charpoly r * D₂.charpoly r := by
  simp [charpoly]

@[simp]
theorem charpolyRev_mulLaw {d₁ d₂ : ℕ} (D₁ : DeterminantLaw A R d₁) (D₂ : DeterminantLaw A R d₂)
    (r : R) :
    (D₁.mul D₂).charpolyRev r = D₁.charpolyRev r * D₂.charpolyRev r := by
  simp [charpolyRev]

@[simp]
theorem charpoly_compAlgHom {R' : Type*} [Ring R'] [Algebra A R'] (D : DeterminantLaw A R' d)
    (f : R →ₐ[A] R') (r : R) :
    (D.compAlgHom f).charpoly r = D.charpoly (f r) := by
  simp [charpoly, map_sub]

@[simp]
theorem charpolyRev_compAlgHom {R' : Type*} [Ring R'] [Algebra A R'] (D : DeterminantLaw A R' d)
    (f : R →ₐ[A] R') (r : R) :
    (D.compAlgHom f).charpolyRev r = D.charpolyRev (f r) := by
  simp [charpolyRev, map_sub]

theorem charpoly_ofMatrixDet (I : Type*) [Fintype I] [DecidableEq I] (M : Matrix I I A) :
    (ofMatrixDet A I).charpoly M = M.charpoly := by
  rw [charpoly, eval_ofMatrixDet, Matrix.charpoly]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [Matrix.charmatrix, map_sub, Matrix.scalar_apply, h]

/-- Characteristic-free proof that `P_D(r * s, X) = P_D(s * r, X)` via monic cancellation of
`D(Y + r)` in `(A[X])[Y]`. -/
theorem charpoly_mul_comm (D : DeterminantLaw A R d) (r s : R) :
    D.charpoly (r * s) = D.charpoly (s * r) := by
  let S := Polynomial (Polynomial A)
  let xS : S := Polynomial.C Polynomial.X
  let yS : S := Polynomial.X
  let yr : S ⊗[A] R := yS ⊗ₜ[A] (1 : R) + (1 : S) ⊗ₜ[A] r
  let sS : S ⊗[A] R := (1 : S) ⊗ₜ[A] s
  let xOne : S ⊗[A] R := xS ⊗ₜ[A] (1 : R)
  have hcomm_x : ∀ z : S ⊗[A] R, xOne * z = z * xOne := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul p t =>
      simp [xOne, Algebra.TensorProduct.tmul_mul_tmul, mul_comm]
    | add z₁ z₂ h₁ h₂ => simp [mul_add, add_mul, h₁, h₂]
  have hid : (xOne - yr * sS) * yr = yr * (xOne - sS * yr) := by
    rw [sub_mul, mul_sub, hcomm_x yr, mul_assoc]
  have hev := congrArg (D.eval S) hid
  rw [eval_mul, eval_mul, mul_comm (D.eval S yr)] at hev
  have hyr_eq : D.eval S yr = (D.charpoly (-r)).map Polynomial.C := by
    let incl : Polynomial A →ₐ[A] S := Polynomial.mapAlgHom (Polynomial.CAlgHom (R := A))
    have h1 := D.eval_isCompat incl
      (Polynomial.X ⊗ₜ[A] (1 : R) - (1 : Polynomial A) ⊗ₜ[A] (-r))
    have hmap : incl (D.charpoly (-r)) = (D.charpoly (-r)).map Polynomial.C := rfl
    rw [← hmap, charpoly_def, h1]
    congr 1
    rw [map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    have hX : incl Polynomial.X = yS := Polynomial.map_X Polynomial.C
    have h1' : incl (1 : Polynomial A) = 1 := map_one incl
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hX, h1',
      TensorProduct.tmul_neg, sub_neg_eq_add]
  have hmonic : (D.eval S yr).Monic := by
    rw [hyr_eq]
    exact (D.charpoly_monic (-r)).map Polynomial.C
  have heq : D.eval S (xOne - yr * sS) = D.eval S (xOne - sS * yr) :=
    hmonic.isRegular.right hev
  let ev0 : S →ₐ[A] Polynomial A :=
    { Polynomial.evalRingHom (0 : Polynomial A) with
      commutes' := fun a ↦ by
        change Polynomial.eval (0 : Polynomial A) (Polynomial.C (Polynomial.C a)) = Polynomial.C a
        simp }
  have h0 := congrArg ev0 heq
  rw [D.eval_isCompat ev0, D.eval_isCompat ev0] at h0
  have hev0_yr : ev0.toLinearMap.rTensor R yr = (1 : Polynomial A) ⊗ₜ[A] r := by
    change ev0 yS ⊗ₜ[A] (1 : R) + ev0 1 ⊗ₜ[A] r = (1 : Polynomial A) ⊗ₜ[A] r
    have hX : ev0 yS = 0 := Polynomial.eval_X
    simp [hX]
  have hev0_sS : ev0.toLinearMap.rTensor R sS = (1 : Polynomial A) ⊗ₜ[A] s := by
    simp [sS]
  have hev0_xOne : ev0.toLinearMap.rTensor R xOne = Polynomial.X ⊗ₜ[A] (1 : R) := by
    change ev0 xS ⊗ₜ[A] (1 : R) = Polynomial.X ⊗ₜ[A] (1 : R)
    have hC : ev0 xS = Polynomial.X := Polynomial.eval_C
    rw [hC]
  have hrTensor_mul : ∀ a b : S ⊗[A] R,
      ev0.toLinearMap.rTensor R (a * b) =
        ev0.toLinearMap.rTensor R a * ev0.toLinearMap.rTensor R b := by
    intro a b
    induction a using TensorProduct.inductionOn with
    | tmul p t =>
      induction b using TensorProduct.inductionOn with
      | tmul q u => simp [Algebra.TensorProduct.tmul_mul_tmul, map_mul]
      | add b₁ b₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
    | add a₁ a₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]
  simp only [map_sub, hrTensor_mul, hev0_yr, hev0_sS, hev0_xOne,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h0
  exact h0

theorem charpolyRev_mul_comm (D : DeterminantLaw A R d) (r s : R) :
    D.charpolyRev (r * s) = D.charpolyRev (s * r) := by
  ext k
  by_cases hk : k ≤ d
  · rw [← D.coeff_charpoly_eq_coeff_charpolyRev (r * s) hk,
      ← D.coeff_charpoly_eq_coeff_charpolyRev (s * r) hk, D.charpoly_mul_comm r s]
  · rw [D.coeff_charpolyRev_eq_zero_of_lt (r * s) (Nat.lt_of_not_ge hk),
      D.coeff_charpolyRev_eq_zero_of_lt (s * r) (Nat.lt_of_not_ge hk)]

/-! ### Exterior Trace Laws `Λ_k` and Trace Linear Map `Λ_1` -/

private lemma coeff_comp_C_mul_X {S : Type*} [CommSemiring S] (P : Polynomial S) (s : S) (k : ℕ) :
    (P.comp (Polynomial.C s * Polynomial.X)).coeff k = s ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    by_cases h : k = n
    · subst h; simp [mul_comm]
    · simp [h]

private def evalPolyOneAddX (D : DeterminantLaw A R d) (S : Type*) [CommSemiring S] [Algebra A S]
    (x : S ⊗[A] R) : Polynomial S :=
  TensorProduct.rid A (Polynomial S) (D.toPolynomialLaw.toFun (Polynomial S)
    ((1 : Polynomial S) ⊗ₜ[A] (1 : R) +
      (Polynomial.X : Polynomial S) •
        ((Polynomial.CAlgHom (R := S)).restrictScalars A).toLinearMap.rTensor R x))

private lemma map_evalPolyOneAddX (D : DeterminantLaw A R d) {S S' : Type*} [CommSemiring S]
    [Algebra A S] [CommSemiring S'] [Algebra A S'] (φX : Polynomial S →ₐ[A] Polynomial S')
    (x : S ⊗[A] R) (y : S' ⊗[A] R)
    (harg : φX.toLinearMap.rTensor R ((Polynomial.X : Polynomial S) •
        ((Polynomial.CAlgHom (R := S)).restrictScalars A).toLinearMap.rTensor R x) =
      (Polynomial.X : Polynomial S') •
        ((Polynomial.CAlgHom (R := S')).restrictScalars A).toLinearMap.rTensor R y) :
    φX (D.evalPolyOneAddX S x) = D.evalPolyOneAddX S' y := by
  rw [evalPolyOneAddX, ← rid_rTensor_apply φX, PolynomialLaw.isCompat_apply, map_add,
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, harg, evalPolyOneAddX]

/-- The `k`-th exterior trace polynomial law `Λ_k : R →ₚₗ[A] A`, defined as the coefficient of
`X ^ k` in `D(1 + X • x)`. -/
def extTraceLaw (D : DeterminantLaw A R d) (k : ℕ) : R →ₚₗ[A] A where
  toFun' S _ _ x := ((D.evalPolyOneAddX S x).coeff k) ⊗ₜ[A] (1 : A)
  isCompat' {S _ _ S' _ _} φ := by
    ext x
    simp only [Function.comp_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
    congr 1
    let φX : Polynomial S →ₐ[A] Polynomial S' := Polynomial.mapAlgHom φ
    have harg : φX.toLinearMap.rTensor R ((Polynomial.X : Polynomial S) •
        ((Polynomial.CAlgHom (R := S)).restrictScalars A).toLinearMap.rTensor R x) =
      (Polynomial.X : Polynomial S') •
        ((Polynomial.CAlgHom (R := S')).restrictScalars A).toLinearMap.rTensor R
          (φ.toLinearMap.rTensor R x) := by
      induction x using TensorProduct.inductionOn with
      | tmul s r =>
        simp [φX, TensorProduct.smul_tmul', Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
      | add x₁ x₂ h₁ h₂ => simp only [map_add, smul_add]; rw [h₁, h₂]
    rw [← D.map_evalPolyOneAddX φX x _ harg]
    exact (Polynomial.coeff_map φ.toRingHom k).symm

theorem isHomogeneousOfDegree_extTraceLaw (D : DeterminantLaw A R d) (k : ℕ) :
    (D.extTraceLaw k).IsHomogeneousOfDegree k := by
  rw [PolynomialLaw.isHomogeneousOfDegree_iff]
  intro S _ _ s x
  change ((D.evalPolyOneAddX S (s • x)).coeff k) ⊗ₜ[A] (1 : A) =
    s ^ k • (((D.evalPolyOneAddX S x).coeff k) ⊗ₜ[A] (1 : A))
  rw [TensorProduct.smul_tmul', smul_eq_mul]
  congr 1
  let ψ : Polynomial S →ₐ[A] Polynomial S :=
    (Polynomial.aeval (Polynomial.C s * Polynomial.X)).restrictScalars A
  have harg : ψ.toLinearMap.rTensor R ((Polynomial.X : Polynomial S) •
      ((Polynomial.CAlgHom (R := S)).restrictScalars A).toLinearMap.rTensor R x) =
    (Polynomial.X : Polynomial S) •
      ((Polynomial.CAlgHom (R := S)).restrictScalars A).toLinearMap.rTensor R (s • x) := by
    induction x using TensorProduct.inductionOn with
    | tmul t r =>
      change ψ.toLinearMap.rTensor R ((Polynomial.X * Polynomial.C t) ⊗ₜ[A] r) =
        (Polynomial.X * Polynomial.C (s * t)) ⊗ₜ[A] r
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
      congr 1
      simp only [ψ, AlgHom.coe_restrictScalars', map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.algebraMap_eq]; ring
    | add x₁ x₂ h₁ h₂ => simp only [map_add, smul_add]; rw [h₁, h₂]
  rw [← D.map_evalPolyOneAddX ψ x _ harg]
  exact coeff_comp_C_mul_X (D.evalPolyOneAddX S x) s k

/-- The `k`-th exterior trace coefficient `Λ_k(r) ∈ A`. -/
def extTrace (D : DeterminantLaw A R d) (k : ℕ) (r : R) : A :=
  (-1 : A) ^ k * (D.charpolyRev r).coeff k

theorem extTrace_def (D : DeterminantLaw A R d) (k : ℕ) (r : R) :
    D.extTrace k r = (-1 : A) ^ k * (D.charpolyRev r).coeff k := by rfl

theorem extTraceLaw_ground (D : DeterminantLaw A R d) (k : ℕ) (r : R) :
    (D.extTraceLaw k).ground r = D.extTrace k r := by
  rw [PolynomialLaw.ground_apply]
  change TensorProduct.lid A A (((D.evalPolyOneAddX A ((1 : A) ⊗ₜ[A] r)).coeff k) ⊗ₜ[A] (1 : A)) =
    D.extTrace k r
  have harg : D.evalPolyOneAddX A ((1 : A) ⊗ₜ[A] r) =
      D.eval (Polynomial A) ((1 : Polynomial A) ⊗ₜ[A] (1 : R) + Polynomial.X ⊗ₜ[A] r) := by
    rw [evalPolyOneAddX, eval]
    congr 2
    simp [TensorProduct.smul_tmul']
  rw [harg, TensorProduct.lid_tmul, smul_eq_mul, mul_one]
  let φ : Polynomial A →ₐ[A] Polynomial A := Polynomial.aeval (Polynomial.C (-1 : A) * Polynomial.X)
  have hcomp := D.eval_isCompat φ ((1 : Polynomial A) ⊗ₜ[A] (1 : R) - Polynomial.X ⊗ₜ[A] r)
  have hneg : D.eval (Polynomial A) ((1 : Polynomial A) ⊗ₜ[A] (1 : R) + Polynomial.X ⊗ₜ[A] r) =
      (D.charpolyRev r).comp (Polynomial.C (-1 : A) * Polynomial.X) := by
    have hφ : φ (D.charpolyRev r) = (D.charpolyRev r).comp (Polynomial.C (-1 : A) * Polynomial.X) :=
      rfl
    rw [← hφ, charpolyRev_def, hcomp]
    congr 1
    rw [map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    simp [φ, TensorProduct.neg_tmul, sub_neg_eq_add]
  rw [hneg, coeff_comp_C_mul_X, extTrace_def]

@[simp]
theorem extTrace_zero (D : DeterminantLaw A R d) (r : R) : D.extTrace 0 r = 1 := by
  simp [extTrace]

@[simp]
theorem extTrace_self (D : DeterminantLaw A R d) (r : R) : D.extTrace d r = D.ground r := by
  rw [extTrace, coeff_charpolyRev_self, ← mul_assoc, ← mul_pow]
  simp

theorem extTrace_eq_zero_of_lt (D : DeterminantLaw A R d) (r : R) {k : ℕ} (hk : d < k) :
    D.extTrace k r = 0 := by
  rw [extTrace, D.coeff_charpolyRev_eq_zero_of_lt r hk, mul_zero]

theorem coeff_charpolyRev_eq (D : DeterminantLaw A R d) (r : R) (k : ℕ) :
    (D.charpolyRev r).coeff k = (-1 : A) ^ k * D.extTrace k r := by
  rw [extTrace, ← mul_assoc, ← mul_pow]
  simp

theorem coeff_charpoly_sub (D : DeterminantLaw A R d) (r : R) {k : ℕ} (hk : k ≤ d) :
    (D.charpoly r).coeff (d - k) = (-1 : A) ^ k * D.extTrace k r := by
  rw [D.coeff_charpoly_eq_coeff_charpolyRev r hk, D.coeff_charpolyRev_eq r k]

theorem charpolyRev_eq_sum (D : DeterminantLaw A R d) (r : R) :
    D.charpolyRev r =
      ∑ k ∈ Finset.range (d + 1),
        Polynomial.C ((-1 : A) ^ k * D.extTrace k r) * Polynomial.X ^ k := by
  ext n
  rw [coeff_finset_sum]
  by_cases hn : n ≤ d
  · rw [Finset.sum_eq_single n]
    · rw [Polynomial.coeff_C_mul_X_pow, D.coeff_charpolyRev_eq r n]
      simp
    · intro k _ hkn
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd h.symm hkn
      · rfl
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hmem
  · rw [D.coeff_charpolyRev_eq_zero_of_lt r (Nat.lt_of_not_ge hn)]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : n ≠ k := by
      have := Finset.mem_range.mp hk
      omega
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exact absurd h hkn
    · rfl

theorem charpoly_eq_sum (D : DeterminantLaw A R d) (r : R) :
    D.charpoly r =
      ∑ k ∈ Finset.range (d + 1),
        Polynomial.C ((-1 : A) ^ k * D.extTrace k r) * Polynomial.X ^ (d - k) := by
  ext n
  rw [coeff_finset_sum]
  by_cases hn : n ≤ d
  · rw [Finset.sum_eq_single (d - n)]
    · have hsub : d - (d - n) = n := Nat.sub_sub_self hn
      rw [hsub, Polynomial.coeff_C_mul_X_pow]
      have h1 := D.coeff_charpoly_sub r (Nat.sub_le d n)
      rw [hsub] at h1
      simp [h1]
    · intro k hk hkne
      have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne : n ≠ d - k := by omega
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd h hne
      · rfl
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le d n))) hmem
  · rw [D.coeff_charpoly_eq_zero_of_lt r (Nat.lt_of_not_ge hn)]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hne : n ≠ d - k := by omega
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exact absurd h hne
    · rfl

/-- The canonical trace linear map `T_D = Λ_1 : R →ₗ[A] A` of a degree-`d` determinant law. -/
def trace (D : DeterminantLaw A R d) : R →ₗ[A] A :=
  (D.isHomogeneousOfDegree_extTraceLaw 1).toLinearMap

theorem trace_apply (D : DeterminantLaw A R d) (r : R) :
    D.trace r = D.extTrace 1 r := by
  rw [trace, PolynomialLaw.IsHomogeneousOfDegree.coe_toLinearMap, extTraceLaw_ground]

theorem trace_eq_neg_coeff_charpolyRev_one (D : DeterminantLaw A R d) (r : R) :
    D.trace r = -(D.charpolyRev r).coeff 1 := by
  simp [trace_apply, extTrace]

@[simp]
theorem trace_one (D : DeterminantLaw A R d) : D.trace 1 = (d : A) := by
  rw [trace_eq_neg_coeff_charpolyRev_one]
  have h1 : D.charpolyRev 1 = (1 - Polynomial.X) ^ d := by
    rw [charpolyRev, ← TensorProduct.sub_tmul, eval_algebraMap]
  rw [h1]
  have hcoeff : ∀ n : ℕ, ((1 - Polynomial.X : Polynomial A) ^ n).coeff 1 = -(n : A) := by
    intro n
    induction n with
    | zero => rw [pow_zero, Polynomial.coeff_one]; simp
    | succ n ih =>
      rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, ih, Polynomial.coeff_mul_X,
        Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, sub_zero, one_pow, Nat.cast_succ]
      ring
  rw [hcoeff d, neg_neg]

theorem trace_mul_comm (D : DeterminantLaw A R d) (r s : R) :
    D.trace (r * s) = D.trace (s * r) := by
  rw [trace_eq_neg_coeff_charpolyRev_one, trace_eq_neg_coeff_charpolyRev_one,
    D.charpolyRev_mul_comm r s]

theorem trace_mulLaw {d₁ d₂ : ℕ} (D₁ : DeterminantLaw A R d₁) (D₂ : DeterminantLaw A R d₂) :
    (D₁.mul D₂).trace = D₁.trace + D₂.trace := by
  ext r
  rw [LinearMap.add_apply, trace_eq_neg_coeff_charpolyRev_one,
    trace_eq_neg_coeff_charpolyRev_one, trace_eq_neg_coeff_charpolyRev_one,
    charpolyRev_mulLaw, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  have h0 : Finset.antidiagonal (0 : ℕ) = {(0, 0)} := rfl
  rw [h0, Finset.sum_singleton]
  simp only [coeff_charpolyRev_zero, one_mul, mul_one]
  ring

theorem trace_compAlgHom {R' : Type*} [Ring R'] [Algebra A R'] (D : DeterminantLaw A R' d)
    (f : R →ₐ[A] R') (r : R) :
    (D.compAlgHom f).trace r = D.trace (f r) := by
  rw [trace_eq_neg_coeff_charpolyRev_one, trace_eq_neg_coeff_charpolyRev_one,
    charpolyRev_compAlgHom]

theorem trace_baseChange_one_tmul (B : Type w) [CommRing B] [Algebra A B]
    (D : DeterminantLaw A R d) (r : R) :
    (D.baseChange B).trace ((1 : B) ⊗ₜ[A] r) = algebraMap A B (D.trace r) := by
  rw [trace_eq_neg_coeff_charpolyRev_one, trace_eq_neg_coeff_charpolyRev_one, map_neg,
    ← Polynomial.coeff_map, D.map_charpolyRev (B := B) r]
  congr 2
  rw [charpolyRev_def, eval_baseChange]
  congr 1
  have hone : (1 : B ⊗[A] R) = (1 : B) ⊗ₜ[A] (1 : R) := rfl
  rw [map_sub, hone]
  simp

theorem ground_baseChange (B : Type w) [CommRing B] [Algebra A B]
    (D : DeterminantLaw A R d) (x : B ⊗[A] R) :
    (D.baseChange B).ground x = D.eval B x := by
  have harg : TensorProduct.AlgebraTensorModule.cancelBaseChange A B B B R
      ((1 : B) ⊗ₜ[B] x) = x := by
    induction x using TensorProduct.inductionOn with
    | tmul b r => simp
    | add x₁ x₂ ih₁ ih₂ => rw [TensorProduct.tmul_add, map_add, ih₁, ih₂]
  have h1 := D.eval_baseChange B B ((1 : B) ⊗ₜ[B] x)
  have h2 : (D.baseChange B).eval B ((1 : B) ⊗ₜ[B] x) = (D.baseChange B).ground x := by
    rw [eval_one_tmul, Algebra.algebraMap_self, RingHom.id_apply]
  rw [← h2, h1, harg]

theorem eval_of_deg_zero (D : DeterminantLaw A R 0) (S : Type w) [CommRing S] [Algebra A S]
    (x : S ⊗[A] R) : D.eval S x = 1 := by
  have hconst : D.toPolynomialLaw = PolynomialLaw.const A R (D.ground 0) :=
    D.isHomogeneous.eq_const_ground_zero.symm
  have hg0 : D.ground 0 = 1 := by
    have h := D.ground_smul (0 : A) (1 : R)
    simp only [_root_.zero_smul, pow_zero, one_mul, ground_one] at h
    exact h
  rw [eval, hconst, hg0, PolynomialLaw.const_one_eq_one, PolynomialLaw.toFun_one, Pi.one_apply,
    rid_one_eq]

theorem eval_one_sub_eps_mul {S : Type w} [CommRing S] [Algebra A S]
    (D : DeterminantLaw A R d) {ε : S} (hε : ε * ε = 0) (x : S ⊗[A] R) :
    D.eval S (1 - ε • x) = 1 - ε * (D.baseChange S).trace x := by
  have h1 : D.eval S (1 - ε • x) = ((D.baseChange S).charpolyRev x).eval ε := by
    rw [eval_charpolyRev, ground_baseChange]
  rw [h1, (D.baseChange S).charpolyRev_eq_sum x]
  change Polynomial.evalRingHom ε _ = _
  rw [map_sum]
  have hpow : ∀ k : ℕ, 2 ≤ k → ε ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, pow_two, hε, zero_mul]
  rcases d with _ | d'
  · rw [Finset.sum_range_one]
    have htr0 : (D.baseChange S).trace x = 0 := by
      rw [trace_apply]
      exact (D.baseChange S).extTrace_eq_zero_of_lt x (by omega)
    have hg1 : (D.baseChange S).ground x = 1 := by
      rw [ground_baseChange, eval_of_deg_zero]
    simp [htr0, hg1]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ k ∈ Finset.range d',
        Polynomial.evalRingHom ε
          (Polynomial.C ((-1 : S) ^ (k + 1 + 1) * (D.baseChange S).extTrace (k + 1 + 1) x) *
            Polynomial.X ^ (k + 1 + 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [hpow (k + 1 + 1) (by omega)]
    rw [hrest, zero_add]
    simp [trace_apply]
    ring

private lemma geom_inv_tmul {S : Type*} [CommRing S] [Algebra A S]
    (tS : S) (r : R) (n : ℕ) (ht : tS ^ n = 0) :
    (1 - tS ⊗ₜ[A] r) * (∑ m ∈ Finset.range n, (tS ^ m) ⊗ₜ[A] (r ^ m)) = 1 := by
  have hmul : (tS ⊗ₜ[A] r) * (∑ m ∈ Finset.range n, (tS ^ m) ⊗ₜ[A] (r ^ m)) =
      ∑ m ∈ Finset.range n, (tS ^ (m + 1)) ⊗ₜ[A] (r ^ (m + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, pow_succ', pow_succ']
  rw [sub_mul, one_mul, hmul]
  rcases n with _ | n
  · simp at ht
    have : Subsingleton S := subsingleton_of_zero_eq_one ht.symm
    exact Subsingleton.elim _ _
  · rw [Finset.sum_range_succ', Finset.sum_range_succ, pow_zero, pow_zero, ht,
      TensorProduct.zero_tmul, add_zero]
    change (∑ m ∈ Finset.range n, (tS ^ (m + 1)) ⊗ₜ[A] (r ^ (m + 1))) + (1 : S ⊗[A] R) -
      ∑ m ∈ Finset.range n, (tS ^ (m + 1)) ⊗ₜ[A] (r ^ (m + 1)) = 1
    abel

private lemma factor_one_sub_add_tmul {S : Type*} [CommRing S] [Algebra A S]
    (tS ε : S) (r : R) (n : ℕ) (ht : tS ^ n = 0) :
    1 - (tS + ε) ⊗ₜ[A] r =
      (1 - tS ⊗ₜ[A] r) *
        (1 - ε • ((∑ m ∈ Finset.range n, (tS ^ m) ⊗ₜ[A] (r ^ m)) * ((1 : S) ⊗ₜ[A] r))) := by
  rw [mul_sub, mul_one, mul_smul_comm, ← mul_assoc, geom_inv_tmul tS r n ht, one_mul,
    TensorProduct.add_tmul, sub_add_eq_sub_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private lemma geom_sum_mul_one_tmul {S : Type*} [CommRing S] [Algebra A S]
    (tS : S) (r : R) (n : ℕ) :
    (∑ m ∈ Finset.range n, (tS ^ m) ⊗ₜ[A] (r ^ m)) * ((1 : S) ⊗ₜ[A] r) =
      ∑ m ∈ Finset.range n, (tS ^ m) • ((1 : S) ⊗ₜ[A] (r ^ (m + 1))) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_succ, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]

/-- **Characteristic-free Newton/Amitsur identity**: for every degree-`d` determinant law `D`,
every `r : R`, and every `k : ℕ`,
`k * Λ_k(r) = ∑_{j=1}^k (-1)^{j-1} Λ_{k-j}(r) * T_D(r^j)`. -/
theorem newton_identity (D : DeterminantLaw A R d) (r : R) (k : ℕ) :
    (k : A) * D.extTrace k r =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : A) ^ (j - 1) * D.extTrace (k - j) r * D.trace (r ^ j) := by
  rcases k with _ | k
  · simp
  let I : Ideal (Polynomial A) := Ideal.span {(Polynomial.X : Polynomial A) ^ (k + 2)}
  let Q := Polynomial A ⧸ I
  let q : Polynomial A →ₐ[A] Q := Ideal.Quotient.mkₐ A I
  let t : Q := q Polynomial.X
  have ht_pow : t ^ (k + 2) = 0 := by
    rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let J : Ideal (Polynomial Q) := Ideal.span {(Polynomial.X : Polynomial Q) ^ 2}
  let S := Polynomial Q ⧸ J
  let pS : Polynomial Q →ₐ[Q] S := Ideal.Quotient.mkₐ Q J
  let ε : S := pS Polynomial.X
  have hε2 : ε * ε = 0 := by
    rw [← sq, ← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let iQS : Q →ₐ[A] S := (Algebra.ofId Q S).restrictScalars A
  let tS : S := iQS t
  have htS_pow : tS ^ (k + 2) = 0 := by
    change iQS t ^ (k + 2) = 0
    rw [← map_pow, ht_pow, map_zero]
  let u : S ⊗[A] R := 1 - tS ⊗ₜ[A] r
  let uInv : S ⊗[A] R := ∑ m ∈ Finset.range (k + 2), (tS ^ m) ⊗ₜ[A] (r ^ m)
  have hfac : 1 - (tS + ε) ⊗ₜ[A] r = u * (1 - ε • (uInv * ((1 : S) ⊗ₜ[A] r))) :=
    factor_one_sub_add_tmul tS ε r (k + 2) htS_pow
  have hD := congrArg (D.eval S) hfac
  rw [eval_mul, D.eval_one_sub_eps_mul hε2] at hD
  have hLHS : D.eval S (1 - (tS + ε) ⊗ₜ[A] r) =
      ((D.charpolyRev r).map (algebraMap A S)).eval (tS + ε) := by
    let ev : Polynomial A →ₐ[A] S := Polynomial.aeval (tS + ε)
    have h1 := D.eval_isCompat ev ((1 : Polynomial A) ⊗ₜ[A] (1 : R) - Polynomial.X ⊗ₜ[A] r)
    rw [← charpolyRev_def] at h1
    have h2 : ev (D.charpolyRev r) = ((D.charpolyRev r).map (algebraMap A S)).eval (tS + ε) := by
      change Polynomial.aeval (tS + ε) (D.charpolyRev r) = _
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [← h2, h1]
    congr 1
    rw [map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    have hX : ev Polynomial.X = tS + ε := by simp [ev]
    have h1' : ev (1 : Polynomial A) = 1 := map_one ev
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hX, h1']
    rfl
  have hDu : D.eval S u = ((D.charpolyRev r).map (algebraMap A S)).eval tS := by
    let ev : Polynomial A →ₐ[A] S := Polynomial.aeval tS
    have h1 := D.eval_isCompat ev ((1 : Polynomial A) ⊗ₜ[A] (1 : R) - Polynomial.X ⊗ₜ[A] r)
    rw [← charpolyRev_def] at h1
    have h2 : ev (D.charpolyRev r) = ((D.charpolyRev r).map (algebraMap A S)).eval tS := by
      change Polynomial.aeval tS (D.charpolyRev r) = _
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [← h2, h1]
    congr 1
    rw [map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    have hX : ev Polynomial.X = tS := by simp [ev]
    have h1' : ev (1 : Polynomial A) = 1 := map_one ev
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hX, h1']
    rfl
  have hTaylor : ∀ (P : Polynomial S), P.eval (tS + ε) = P.eval tS + ε * P.derivative.eval tS := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      simp only [Polynomial.eval_add, Polynomial.derivative_add, ih₁, ih₂]
      ring
    | monomial n a =>
      simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
      have hpow : ∀ m : ℕ, (tS + ε) ^ m = tS ^ m + (m : S) * tS ^ (m - 1) * ε := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ih, Nat.add_sub_cancel]
          cases m with
          | zero => simp
          | succ m' =>
            push_cast
            calc
              (tS ^ (m' + 1) + ((m' : S) + 1) * tS ^ m' * ε) * (tS + ε)
                  = tS ^ (m' + 1) * tS + ((m' : S) + 1) * (tS ^ m' * tS) * ε +
                      tS ^ (m' + 1) * ε + ((m' : S) + 1) * tS ^ m' * (ε * ε) := by ring
              _ = tS ^ (m' + 2) + ((m' : S) + 1 + 1) * tS ^ (m' + 1) * ε := by
                  rw [hε2, mul_zero, add_zero, ← pow_succ, ← pow_succ]
                  ring
      rw [hpow n]
      ring
  have hTr : (D.baseChange S).trace (uInv * ((1 : S) ⊗ₜ[A] r)) =
      ∑ m ∈ Finset.range (k + 2), tS ^ m * algebraMap A S (D.trace (r ^ (m + 1))) := by
    rw [geom_sum_mul_one_tmul, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, D.trace_baseChange_one_tmul S (r ^ (m + 1)), smul_eq_mul]
  rw [hLHS, hTaylor, hDu, hTr, Polynomial.derivative_map] at hD
  have hε_eq : ε * ((D.charpolyRev r).derivative.map (algebraMap A S)).eval tS =
      -(ε * (((D.charpolyRev r).map (algebraMap A S)).eval tS *
        ∑ m ∈ Finset.range (k + 2), tS ^ m * algebraMap A S (D.trace (r ^ (m + 1))))) := by
    linear_combination hD
  have hcoeff_eps : ∀ b : Q, ε * algebraMap Q S b = 0 → b = 0 := by
    intro b hb
    have hmem : (Polynomial.X * Polynomial.C b : Polynomial Q) ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change pS (Polynomial.X * Polynomial.C b) = 0
      rw [map_mul]
      have hCb : pS (Polynomial.C b) = algebraMap Q S b := pS.commutes b
      rw [hCb]
      exact hb
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨g, hg⟩
    have h1 := congrArg (fun p : Polynomial Q ↦ p.coeff 1) hg
    have hlhs : (Polynomial.X * Polynomial.C b : Polynomial Q).coeff 1 = b := by
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
    have hrhs : ((Polynomial.X : Polynomial Q) ^ 2 * g).coeff 1 = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp
    rw [hlhs, hrhs] at h1
    exact h1
  let P_Q : Polynomial Q := (D.charpolyRev r).map (algebraMap A Q)
  let P'_Q : Polynomial Q := (D.charpolyRev r).derivative.map (algebraMap A Q)
  let S_Q : Q := ∑ m ∈ Finset.range (k + 2), t ^ m * algebraMap A Q (D.trace (r ^ (m + 1)))
  have hQ_eq : P'_Q.eval t + P_Q.eval t * S_Q = 0 := by
    apply hcoeff_eps
    have hmap1 : algebraMap Q S (P'_Q.eval t) =
        ((D.charpolyRev r).derivative.map (algebraMap A S)).eval tS := by
      simp [P'_Q, tS, iQS, Polynomial.hom_eval₂, Polynomial.eval_map,
        IsScalarTower.algebraMap_eq A Q S]
    have hmap2 : algebraMap Q S (P_Q.eval t) =
        ((D.charpolyRev r).map (algebraMap A S)).eval tS := by
      simp [P_Q, tS, iQS, Polynomial.hom_eval₂, Polynomial.eval_map,
        IsScalarTower.algebraMap_eq A Q S]
    have hmap3 : algebraMap Q S S_Q =
        ∑ m ∈ Finset.range (k + 2), tS ^ m * algebraMap A S (D.trace (r ^ (m + 1))) := by
      simp [S_Q, tS, iQS, map_sum, map_mul, map_pow, IsScalarTower.algebraMap_eq A Q S]
    rw [map_add, map_mul, hmap1, hmap2, hmap3, mul_add]
    linear_combination hε_eq
  let rhsPoly : Polynomial A :=
    (D.charpolyRev r).derivative +
      D.charpolyRev r *
        ∑ m ∈ Finset.range (k + 2), Polynomial.C (D.trace (r ^ (m + 1))) * Polynomial.X ^ m
  have hmemI : rhsPoly ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change q rhsPoly = 0
    have hq_eval : ∀ P : Polynomial A, q P = (P.map (algebraMap A Q)).eval t := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | monomial n a =>
        simp only [Polynomial.map_monomial, Polynomial.eval_monomial, t]
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        have hCa : q (Polynomial.C a) = algebraMap A Q a := q.commutes a
        rw [hCa]
    rw [map_add, map_mul, hq_eval, hq_eval]
    have hqS : q (∑ m ∈ Finset.range (k + 2),
        Polynomial.C (D.trace (r ^ (m + 1))) * Polynomial.X ^ m) = S_Q := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, map_pow q]
      have hCa : q (Polynomial.C (D.trace (r ^ (m + 1)))) =
          algebraMap A Q (D.trace (r ^ (m + 1))) := q.commutes _
      rw [hCa, mul_comm]
    rw [hqS]
    exact hQ_eq
  rw [Ideal.mem_span_singleton] at hmemI
  rcases hmemI with ⟨g, hg⟩
  have hcoeffk : rhsPoly.coeff k = 0 := by
    rw [hg, Polynomial.coeff_X_pow_mul']
    simp
  have hderiv_coeff : (D.charpolyRev r).derivative.coeff k =
      ((k + 1 : ℕ) : A) * (D.charpolyRev r).coeff (k + 1) := by
    rw [Polynomial.coeff_derivative, mul_comm, Nat.cast_add, Nat.cast_one]
  have hprod_coeff :
      (D.charpolyRev r * ∑ m ∈ Finset.range (k + 2),
          Polynomial.C (D.trace (r ^ (m + 1))) * Polynomial.X ^ m).coeff k =
        ∑ m ∈ Finset.range (k + 1),
          (D.charpolyRev r).coeff (k - m) * D.trace (r ^ (m + 1)) := by
    rw [Finset.mul_sum, coeff_finset_sum]
    rw [Finset.sum_range_succ]
    have hlast : (D.charpolyRev r *
        (Polynomial.C (D.trace (r ^ (k + 1 + 1))) * Polynomial.X ^ (k + 1))).coeff k = 0 := by
      rw [← mul_assoc, mul_comm (D.charpolyRev r), mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_mul_X_pow']
      simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← mul_assoc, mul_comm (D.charpolyRev r), mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_mul_X_pow']
    simp [hmle, mul_comm]
  rw [Polynomial.coeff_add, hderiv_coeff, hprod_coeff] at hcoeffk
  have hsign : (-1 : A) ^ (k + 1) * (((k + 1 : ℕ) : A) * (D.charpolyRev r).coeff (k + 1)) =
      ((k + 1 : ℕ) : A) * D.extTrace (k + 1) r := by
    rw [extTrace_def]
    ring
  have hsum_sign :
      -((-1 : A) ^ (k + 1) *
        ∑ m ∈ Finset.range (k + 1), (D.charpolyRev r).coeff (k - m) * D.trace (r ^ (m + 1))) =
      ∑ j ∈ Finset.Icc 1 (k + 1),
        (-1 : A) ^ (j - 1) * D.extTrace (k + 1 - j) r * D.trace (r ^ j) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Icc]
      omega
    · intro m₁ _ m₂ _ h
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m hm
      have hmle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Nat.add_sub_cancel, Nat.succ_sub_succ, D.coeff_charpolyRev_eq r (k - m)]
      have hpow_eq : -((-1 : A) ^ (k + 1) * (-1 : A) ^ (k - m)) = (-1 : A) ^ m := by
        have h1 : (-1 : A) ^ (k + 1) = -((-1 : A) ^ k) := by rw [pow_succ]; ring
        have h2 : (-1 : A) ^ k = (-1 : A) ^ (k - m) * (-1 : A) ^ m := by
          rw [← pow_add, Nat.sub_add_cancel hmle]
        rw [h1, h2]
        have hsq : (-1 : A) ^ (k - m) * (-1 : A) ^ (k - m) = 1 := by
          rw [← mul_pow]; simp
        calc
          -(-((-1 : A) ^ (k - m) * (-1 : A) ^ m) * (-1 : A) ^ (k - m))
              = ((-1 : A) ^ (k - m) * (-1 : A) ^ (k - m)) * (-1 : A) ^ m := by ring
          _ = (-1 : A) ^ m := by rw [hsq, one_mul]
      calc
        -((-1 : A) ^ (k + 1) * ((-1 : A) ^ (k - m) * D.extTrace (k - m) r * D.trace (r ^ (m + 1))))
            = -((-1 : A) ^ (k + 1) * (-1 : A) ^ (k - m)) * D.extTrace (k - m) r *
                D.trace (r ^ (m + 1)) := by ring
        _ = (-1 : A) ^ m * D.extTrace (k - m) r * D.trace (r ^ (m + 1)) := by rw [hpow_eq]
  calc
    ((k + 1 : ℕ) : A) * D.extTrace (k + 1) r
        = (-1 : A) ^ (k + 1) * (((k + 1 : ℕ) : A) * (D.charpolyRev r).coeff (k + 1)) :=
          hsign.symm
    _ = -((-1 : A) ^ (k + 1) *
          ∑ m ∈ Finset.range (k + 1), (D.charpolyRev r).coeff (k - m) * D.trace (r ^ (m + 1))) := by
          linear_combination (-1 : A) ^ (k + 1) * hcoeffk
    _ = ∑ j ∈ Finset.Icc 1 (k + 1),
          (-1 : A) ^ (j - 1) * D.extTrace (k + 1 - j) r * D.trace (r ^ j) := hsum_sign

/-- When `d!` is a unit in `A`, every exterior trace `Λ_k` (`k ≤ d`) is uniquely determined by
the trace `T_D`, and hence `D` itself is uniquely determined by `D.trace`. -/
theorem extTrace_eq_of_trace_eq_of_isUnit_factorial {D₁ D₂ : DeterminantLaw A R d}
    (hd : IsUnit (d.factorial : A)) (htr : D₁.trace = D₂.trace) {k : ℕ} (hk : k ≤ d) (r : R) :
    D₁.extTrace k r = D₂.extTrace k r := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · simp
    · have hkunit : IsUnit ((k + 1 : ℕ) : A) := by
        have hdvd : (k + 1) ∣ d.factorial := Nat.dvd_factorial (Nat.succ_pos k) hk
        rcases hdvd with ⟨m, hm⟩
        have hmul : ((k + 1 : ℕ) : A) * (m : A) = (d.factorial : A) := by
          rw [← Nat.cast_mul, ← hm]
        exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hd)
      apply hkunit.mul_left_cancel
      rw [D₁.newton_identity r (k + 1), D₂.newton_identity r (k + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hsub : k + 1 - j < k + 1 := by omega
      have hsuble : k + 1 - j ≤ d := by omega
      rw [ih (k + 1 - j) hsub hsuble, htr]

theorem eq_of_trace_eq_of_isUnit_factorial {D₁ D₂ : DeterminantLaw A R d}
    (hd : IsUnit (d.factorial : A)) (htr : D₁.trace = D₂.trace) : D₁ = D₂ := by
  apply ext_eval
  intro S _ _ x
  have htrS : (D₁.baseChange S).trace = (D₂.baseChange S).trace := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul s r =>
      have h1 : s ⊗ₜ[A] r = s • ((1 : S) ⊗ₜ[A] r) := by simp [TensorProduct.smul_tmul']
      rw [h1, map_smul, map_smul, D₁.trace_baseChange_one_tmul S r,
        D₂.trace_baseChange_one_tmul S r, htr]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hdS : IsUnit (d.factorial : S) := by
    simpa using hd.map (algebraMap A S)
  rw [← ground_baseChange S D₁ x, ← ground_baseChange S D₂ x,
    ← (D₁.baseChange S).extTrace_self x, ← (D₂.baseChange S).extTrace_self x]
  exact extTrace_eq_of_trace_eq_of_isUnit_factorial hdS htrS (le_refl d) x

/-- The trace of the matrix determinant law equals `Matrix.trace`. -/
theorem trace_ofMatrixDet (I : Type*) [Fintype I] [DecidableEq I] (M : Matrix I I A) :
    (ofMatrixDet A I).trace M = M.trace := by
  by_cases hI : Nonempty I
  · have hpos : 1 ≤ Fintype.card I := Fintype.card_pos
    have h1 := (ofMatrixDet A I).coeff_charpoly_sub M hpos
    rw [charpoly_ofMatrixDet, pow_one, neg_one_mul] at h1
    rw [Matrix.trace_eq_neg_charpoly_coeff, trace_apply, h1, neg_neg]
  · rw [not_nonempty_iff] at hI
    have hcard : Fintype.card I = 0 := Fintype.card_eq_zero
    rw [trace_apply, extTrace_eq_zero_of_lt _ _ (by omega), Matrix.trace]
    simp

/-- The trace of `ofMatrixRep ρ` equals `Matrix.trace ∘ ρ`. -/
theorem trace_ofMatrixRep (ρ : R →ₐ[A] Matrix (Fin d) (Fin d) A) (r : R) :
    (ofMatrixRep ρ).trace r = (ρ r).trace := by
  have h : (ofMatrixRep ρ).charpolyRev r =
      ((ofMatrixDet A (Fin d)).compAlgHom ρ).charpolyRev r := by
    rfl
  rw [trace_eq_neg_coeff_charpolyRev_one, h, ← trace_eq_neg_coeff_charpolyRev_one,
    trace_compAlgHom, trace_ofMatrixDet]

/-- Non-vacuity witness: `ofMatrixRep id` on `M_2(ℤ)` is a nontrivial degree-2 determinant law
whose trace recovers `Matrix.trace` and whose ground map recovers `Matrix.det`. -/
theorem exists_nontrivial_determinantLaw_fin_two_int :
    ∃ D : DeterminantLaw ℤ (Matrix (Fin 2) (Fin 2) ℤ) 2,
      D.trace !![(2 : ℤ), 3; 5, 7] = 9 ∧ D.ground !![(2 : ℤ), 3; 5, 7] = -1 := by
  refine ⟨ofMatrixRep (AlgHom.id ℤ (Matrix (Fin 2) (Fin 2) ℤ)), ?_, ?_⟩
  · rw [trace_ofMatrixRep]
    norm_num [Matrix.trace]
  · rw [ground_ofMatrixRep]
    norm_num [Matrix.det_fin_two]

end DeterminantLaw

end

end PolynomialLaw

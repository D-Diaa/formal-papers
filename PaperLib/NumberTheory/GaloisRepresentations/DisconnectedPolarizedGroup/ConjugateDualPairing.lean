module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Conjugate-Self-Dual Bilinear Pairings and Adjoint Lie Invariants

This module develops the algebraic theory of polarized conjugate-self-dual representations and
adjoint Lie algebra invariants underlying Clozel–Harris–Taylor (§2.1 Lemma 2.1.1 and §2.2
Lemma 2.2.2) under standard Lean axioms.

## Main declarations

* Gram bridge & Riesz duality: `gramBilinEquiv`, `gramBilinForm`, `IsSkewSymmBilin`,
  `isSymm_gramBilinForm_iff`, `isSkewSymmBilin_gramBilinForm_iff`, `rieszRightEquiv`,
  `bijective_rieszRightMap`, `nondegenerate_gramBilinForm`.
* Polarized pairings: `glTranspose`, `twistRep`, `contragredientTwistRep`, `IsPolarizedPairing`,
  `conjugate_self_dual_three_way_equiv`, `isPolarizedPairing_inv_iff_cht_intertwining`.
* Congruence & determinant law: `conjRep`, `congrPairing`, `congrPairingEquiv`,
  `isPolarizedPairing_congrPairing_iff`, `congrPairing_transpose_eq_smul_iff`,
  `IsPolarizedPairing.det_mul_det_twist_eq_pow`.
* Adjoint Lie dichotomy: `chtAdjointOp`, `chtAdjointLinearEquiv`, `chtAdjointFixed`,
  `chtAdjointNegFixed`, `symmMatrixSubmodule`, `skewSymmMatrixSubmodule`, `symmBasis`,
  `skewSymmBasis`, `finrank_chtAdjointFixed_of_symm`, `finrank_chtAdjointFixed_of_skew`,
  `finrank_chtAdjointFixed_dichotomy`, `chtAdjointFixed_finrank_shift`.
* Concrete witnesses & sharpness: `isPolarizedPairing_torusOne_rat`,
  `isPolarizedPairing_stdSymplecticTwo_rat`, `isPolarizedPairing_permThree_rat`,
  `finrank_symm_lt_finrank_skew_of_pos`, `zero_form_bilin_equivariant`, `not_isom_of_zero_form`.

## Source correspondence

Corresponds to `ConjugateDualPairing.tex` (`\label{sec:cdp-conjugate-dual-pairing}`):
`\label{def:cdp-gram-bilin}`, `\label{prop:cdp-gram-properties}`,
`\label{def:cdp-polarized-pairing}`, `\label{thm:cdp-three-way-equiv}`,
`\label{def:cdp-basis-change}`, `\label{prop:cdp-congruence-invariance}`,
`\label{prop:cdp-det-polarization}`, `\label{def:cdp-cht-adjoint}`,
`\label{lem:cdp-cht-adjoint-lie}`, `\label{prop:cdp-symm-skew-finrank}`,
`\label{thm:cdp-finrank-dichotomy}`, `\label{cor:cdp-concrete-sharpness}`.
-/

@[expose] public section

namespace GaloisRepresentations.DisconnectedPolarizedGroup.ConjugateDualPairing

open Matrix
open LinearMap (BilinForm)

/-! ### 1. Gram Bilinear Pairing Bridge, Symmetry/Skew-Symmetry, and Riesz Duality -/

section GramBridge

/-- $R$-linear equivalence identifying $n \times n$ matrices with bilinear forms on `Fin n → R`. -/
def gramBilinEquiv (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R ≃ₗ[R] BilinForm R (Fin n → R) := Matrix.toBilin'

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Gram bilinear form on `Fin n → R` attached to `M`, sending `(u, v)` to `u ⬝ᵥ M *ᵥ v`. -/
def gramBilinForm (M : Matrix (Fin n) (Fin n) R) : BilinForm R (Fin n → R) := gramBilinEquiv R n M

@[simp] theorem gramBilinForm_zero : gramBilinForm (0 : Matrix (Fin n) (Fin n) R) = 0 :=
  map_zero (gramBilinEquiv R n)

@[simp] theorem gramBilinForm_add (M N : Matrix (Fin n) (Fin n) R) :
    gramBilinForm (M + N) = gramBilinForm M + gramBilinForm N := map_add (gramBilinEquiv R n) M N

@[simp] theorem gramBilinForm_neg (M : Matrix (Fin n) (Fin n) R) :
    gramBilinForm (-M) = -gramBilinForm M := map_neg (gramBilinEquiv R n) M

@[simp] theorem gramBilinForm_sub (M N : Matrix (Fin n) (Fin n) R) :
    gramBilinForm (M - N) = gramBilinForm M - gramBilinForm N := map_sub (gramBilinEquiv R n) M N

@[simp] theorem gramBilinForm_smul (c : R) (M : Matrix (Fin n) (Fin n) R) :
    gramBilinForm (c • M) = c • gramBilinForm M := map_smul (gramBilinEquiv R n) c M

theorem gramBilinForm_apply (M : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) :
    gramBilinForm M u v = u ⬝ᵥ M *ᵥ v := Matrix.toBilin'_apply' M u v

theorem gramBilinForm_single (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    gramBilinForm M (Pi.single i 1) (Pi.single j 1) = M i j := Matrix.toBilin'_single M i j

theorem gramBilinEquiv_symm_eq_of (B : BilinForm R (Fin n → R)) :
    (gramBilinEquiv R n).symm B = Matrix.of fun i j ↦ B (Pi.single i 1) (Pi.single j 1) :=
  Matrix.ext fun i j ↦ LinearMap.BilinForm.toMatrix'_apply B i j

/-- Standard-basis matrix reconstruction for `gramBilinForm`. -/
theorem eq_of_gramBilinForm_single (M : Matrix (Fin n) (Fin n) R) :
    M = Matrix.of fun i j ↦ gramBilinForm M (Pi.single i 1) (Pi.single j 1) :=
  Matrix.ext fun i j ↦ (gramBilinForm_single M i j).symm

theorem gramBilinForm_injective : Function.Injective (gramBilinForm (R := R) (n := n)) :=
  (gramBilinEquiv R n).injective

theorem gramBilinForm_bijective : Function.Bijective (gramBilinForm (R := R) (n := n)) :=
  (gramBilinEquiv R n).bijective

theorem gramBilinForm_transpose_apply (M : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) :
    gramBilinForm M.transpose u v = gramBilinForm M v u := by
  rw [gramBilinForm_apply, gramBilinForm_apply, dotProduct_mulVec, vecMul_transpose,
    dotProduct_comm]

theorem gramBilinForm_mul_apply (A M B : Matrix (Fin n) (Fin n) R) (u v : Fin n → R) :
    gramBilinForm (A.transpose * M * B) u v = gramBilinForm M (A *ᵥ u) (B *ᵥ v) := by
  rw [gramBilinForm_apply, gramBilinForm_apply, Matrix.mul_assoc, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]

/-- `gramBilinForm M` is symmetric if and only if `M.transpose = M`. -/
theorem isSymm_gramBilinForm_iff (M : Matrix (Fin n) (Fin n) R) :
    (gramBilinForm M).IsSymm ↔ M.transpose = M := by
  refine ⟨fun hsymm ↦ Matrix.ext fun i j ↦ ?_, fun hM ↦ ⟨fun u v ↦ ?_⟩⟩
  · rw [transpose_apply, ← gramBilinForm_single M j i, ← gramBilinForm_single M i j]
    exact hsymm.eq (Pi.single j 1) (Pi.single i 1)
  · rw [← gramBilinForm_transpose_apply M v u, hM]

/-- Skew-symmetry predicate on an $R$-bilinear form on `Fin n → R`. -/
def IsSkewSymmBilin (B : BilinForm R (Fin n → R)) : Prop := ∀ u v : Fin n → R, B v u = -B u v

@[simp] theorem isSkewSymmBilin_zero : IsSkewSymmBilin (0 : BilinForm R (Fin n → R)) :=
  fun _ _ ↦ by simp

theorem IsSkewSymmBilin.neg {B : BilinForm R (Fin n → R)} (hB : IsSkewSymmBilin B) :
    IsSkewSymmBilin (-B) := fun u v ↦ by simp only [LinearMap.neg_apply, hB u v, neg_neg]

theorem IsSkewSymmBilin.add {B₁ B₂ : BilinForm R (Fin n → R)}
    (h₁ : IsSkewSymmBilin B₁) (h₂ : IsSkewSymmBilin B₂) : IsSkewSymmBilin (B₁ + B₂) :=
  fun u v ↦ by simp only [LinearMap.add_apply, h₁ u v, h₂ u v, neg_add]

theorem IsSkewSymmBilin.smul {B : BilinForm R (Fin n → R)} (c : R) (hB : IsSkewSymmBilin B) :
    IsSkewSymmBilin (c • B) := fun u v ↦ by
  simp only [LinearMap.smul_apply, smul_eq_mul, hB u v, mul_neg]

/-- `gramBilinForm M` satisfies `IsSkewSymmBilin` if and only if `M.transpose = -M`. -/
theorem isSkewSymmBilin_gramBilinForm_iff (M : Matrix (Fin n) (Fin n) R) :
    IsSkewSymmBilin (gramBilinForm M) ↔ M.transpose = -M := by
  refine ⟨fun hskew ↦ Matrix.ext fun i j ↦ ?_, fun hM u v ↦ ?_⟩
  · rw [transpose_apply, Matrix.neg_apply, ← gramBilinForm_single M j i,
      ← gramBilinForm_single M i j]
    exact hskew (Pi.single i 1) (Pi.single j 1)
  · rw [← gramBilinForm_transpose_apply M u v, hM, gramBilinForm_neg]
    rfl

theorem forall_gramBilinForm_skew_iff (M : Matrix (Fin n) (Fin n) R) :
    (∀ u v : Fin n → R, gramBilinForm M v u = -gramBilinForm M u v) ↔ M.transpose = -M :=
  isSkewSymmBilin_gramBilinForm_iff M

private lemma dual_eval_eq_dotProduct (φ : Module.Dual R (Fin n → R)) (u : Fin n → R) :
    φ u = u ⬝ᵥ fun i ↦ φ (Pi.single i 1) := by
  have hu : u = ∑ i : Fin n, u i • Pi.single i (1 : R) :=
    funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct]

/-- For `M ∈ GL (Fin n) R`, `(gramBilinForm M.1).flip` is an $R$-linear equivalence onto
`Module.Dual R (Fin n → R)`. -/
def rieszRightEquiv (M : GL (Fin n) R) : (Fin n → R) ≃ₗ[R] Module.Dual R (Fin n → R) where
  toLinearMap := (gramBilinForm M.1).flip
  invFun φ := (M⁻¹).1 *ᵥ fun i ↦ φ (Pi.single i 1)
  left_inv v := by
    have hcoord : (fun i ↦ ((gramBilinForm M.1).flip v) (Pi.single i 1)) = M.1 *ᵥ v :=
      funext fun i ↦ by
        change gramBilinForm M.1 (Pi.single i 1) v = (M.1 *ᵥ v) i
        rw [gramBilinForm_apply]
        simp [dotProduct, Pi.single_apply]
    change (M⁻¹).1 *ᵥ (fun i ↦ ((gramBilinForm M.1).flip v) (Pi.single i 1)) = v
    rw [hcoord, mulVec_mulVec, Units.inv_mul, one_mulVec]
  right_inv φ := LinearMap.ext fun u ↦ by
    change gramBilinForm M.1 u ((M⁻¹).1 *ᵥ fun i ↦ φ (Pi.single i 1)) = φ u
    rw [gramBilinForm_apply, mulVec_mulVec, Units.mul_inv, one_mulVec,
      ← dual_eval_eq_dotProduct φ u]

theorem rieszRightEquiv_apply (M : GL (Fin n) R) (v u : Fin n → R) :
    rieszRightEquiv M v u = gramBilinForm M.1 u v := rfl

theorem rieszRightEquiv_symm_apply (M : GL (Fin n) R) (φ : Module.Dual R (Fin n → R)) :
    (rieszRightEquiv M).symm φ = (M⁻¹).1 *ᵥ fun i ↦ φ (Pi.single i 1) := rfl

/-- Bijectivity of the right Riesz map `(gramBilinForm M.1).flip` for `M ∈ GL (Fin n) R`. -/
theorem bijective_rieszRightMap (M : GL (Fin n) R) : Function.Bijective (gramBilinForm M.1).flip :=
  (rieszRightEquiv M).bijective

theorem separatingLeft_gramBilinForm (M : GL (Fin n) R) : (gramBilinForm M.1).SeparatingLeft := by
  intro u hu
  ext i
  have hi := hu ((M⁻¹).1 *ᵥ Pi.single i 1)
  rw [gramBilinForm_apply, mulVec_mulVec, Units.mul_inv, one_mulVec] at hi
  simpa [dotProduct, Pi.single_apply] using hi

theorem separatingRight_gramBilinForm (M : GL (Fin n) R) :
    (gramBilinForm M.1).SeparatingRight := fun v hv ↦
  (rieszRightEquiv M).injective <| LinearMap.ext fun u ↦ by
    rw [rieszRightEquiv_apply, map_zero, LinearMap.zero_apply]
    exact hv u

/-- Nondegeneracy of `gramBilinForm M.1` over any commutative ring `R` whenever `M ∈ GL_n(R)`. -/
theorem nondegenerate_gramBilinForm (M : GL (Fin n) R) : (gramBilinForm M.1).Nondegenerate :=
  ⟨separatingLeft_gramBilinForm M, separatingRight_gramBilinForm M⟩

end GramBridge

/-! ### 2. `GL_n` Transpose, Polarized Pairings, and Three-Way Equivalence (CHT §2.1) -/

section PolarizedPairing

variable {Δ R : Type*} [Group Δ] [CommRing R] {n : ℕ}

/-- Matrix transpose on `GL (Fin n) R`. -/
def glTranspose (g : GL (Fin n) R) : GL (Fin n) R :=
  (GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop

theorem val_glTranspose (g : GL (Fin n) R) : (glTranspose g).1 = g.1.transpose := rfl

@[simp] theorem glTranspose_one : glTranspose (1 : GL (Fin n) R) = 1 := Units.ext transpose_one

@[simp] theorem glTranspose_glTranspose (g : GL (Fin n) R) : glTranspose (glTranspose g) = g :=
  Units.ext (transpose_transpose g.1)

theorem glTranspose_mul (g h : GL (Fin n) R) :
    glTranspose (g * h) = glTranspose h * glTranspose g := Units.ext (transpose_mul g.1 h.1)

@[simp] theorem glTranspose_inv (g : GL (Fin n) R) : glTranspose g⁻¹ = (glTranspose g)⁻¹ := by
  apply mul_left_cancel (a := glTranspose g)
  rw [← glTranspose_mul, inv_mul_cancel, glTranspose_one, mul_inv_cancel]

theorem transpose_val_inv (g : GL (Fin n) R) : (g⁻¹).1.transpose = ((glTranspose g)⁻¹).1 := by
  rw [← glTranspose_inv, val_glTranspose]

theorem det_glTranspose (g : GL (Fin n) R) :
    GeneralLinearGroup.det (glTranspose g) = GeneralLinearGroup.det g :=
  Units.ext (det_transpose g.1)

private lemma val_scalar_mul (u : Rˣ) (A : Matrix (Fin n) (Fin n) R) :
    (GeneralLinearGroup.scalar (Fin n) u).1 * A = (u : R) • A :=
  Matrix.ext fun i j ↦ by simp [GeneralLinearGroup.coe_scalar]

/-- The $\tau$-twisted representation $\rho^\tau : \delta \mapsto \rho(\tau(\delta))$. -/
def twistRep (τ : MulAut Δ) (ρ : Δ →* GL (Fin n) R) : Δ →* GL (Fin n) R := ρ.comp τ.toMonoidHom

theorem twistRep_apply (τ : MulAut Δ) (ρ : Δ →* GL (Fin n) R) (δ : Δ) :
    twistRep τ ρ δ = ρ (τ δ) := rfl

@[simp] theorem twistRep_refl (ρ : Δ →* GL (Fin n) R) : twistRep (MulEquiv.refl Δ) ρ = ρ :=
  MonoidHom.ext fun _ ↦ rfl

/-- The contragredient-twisted representation $\rho^\vee \otimes \mu : \delta \mapsto \mu(\delta)
\rho(\delta)^{-T}$. -/
def contragredientTwistRep (ρ : Δ →* GL (Fin n) R) (μ : Δ →* Rˣ) : Δ →* GL (Fin n) R where
  toFun δ := GeneralLinearGroup.scalar (Fin n) (μ δ) * glTranspose (ρ δ)⁻¹
  map_one' := by simp
  map_mul' δ₁ δ₂ := by
    rw [map_mul, map_mul, map_mul, _root_.mul_inv_rev, glTranspose_mul]
    calc GeneralLinearGroup.scalar (Fin n) (μ δ₁) * GeneralLinearGroup.scalar (Fin n) (μ δ₂) *
          (glTranspose (ρ δ₁)⁻¹ * glTranspose (ρ δ₂)⁻¹)
        = GeneralLinearGroup.scalar (Fin n) (μ δ₁) *
            (GeneralLinearGroup.scalar (Fin n) (μ δ₂) * glTranspose (ρ δ₁)⁻¹) *
            glTranspose (ρ δ₂)⁻¹ := by simp only [mul_assoc]
      _ = GeneralLinearGroup.scalar (Fin n) (μ δ₁) * glTranspose (ρ δ₁)⁻¹ *
            (GeneralLinearGroup.scalar (Fin n) (μ δ₂) * glTranspose (ρ δ₂)⁻¹) := by
          rw [GeneralLinearGroup.scalar_commute (μ δ₂) (glTranspose (ρ δ₁)⁻¹)]
          simp only [mul_assoc]

theorem contragredientTwistRep_apply (ρ : Δ →* GL (Fin n) R) (μ : Δ →* Rˣ) (δ : Δ) :
    contragredientTwistRep ρ μ δ = GeneralLinearGroup.scalar (Fin n) (μ δ) * glTranspose (ρ δ)⁻¹ :=
  rfl

theorem val_contragredientTwistRep_apply (ρ : Δ →* GL (Fin n) R) (μ : Δ →* Rˣ) (δ : Δ) :
    (contragredientTwistRep ρ μ δ).1 = (μ δ : R) • ((ρ δ)⁻¹).1.transpose :=
  val_scalar_mul (μ δ) ((ρ δ)⁻¹).1.transpose

/-- `IsPolarizedPairing τ ρ μ M` states $\rho(\delta)^T M \rho(\tau(\delta)) = \mu(\delta) M$. -/
def IsPolarizedPairing (τ : MulAut Δ) (ρ : Δ →* GL (Fin n) R) (μ : Δ →* Rˣ)
    (M : GL (Fin n) R) : Prop := ∀ δ : Δ, (ρ δ).1.transpose * M.1 * (ρ (τ δ)).1 = (μ δ : R) • M.1

@[simp] theorem isPolarizedPairing_one_trivial (τ : MulAut Δ) :
    IsPolarizedPairing τ (1 : Δ →* GL (Fin n) R) (1 : Δ →* Rˣ) 1 := fun _ ↦ by simp

/-- Equivalence `(1) ↔ (2)`: bilinear equivariance holds iff `IsPolarizedPairing τ ρ μ M`. -/
theorem bilinForm_equivariant_iff_isPolarizedPairing (τ : MulAut Δ) (ρ : Δ →* GL (Fin n) R)
    (μ : Δ →* Rˣ) (M : GL (Fin n) R) : (∀ (δ : Δ) (u v : Fin n → R),
        gramBilinForm M.1 ((ρ δ).1 *ᵥ u) ((ρ (τ δ)).1 *ᵥ v) =
          (μ δ : R) * gramBilinForm M.1 u v) ↔ IsPolarizedPairing τ ρ μ M := by
  refine ⟨fun heq δ ↦ gramBilinForm_injective (LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_),
    fun hpol δ u v ↦ ?_⟩
  · rw [gramBilinForm_mul_apply, gramBilinForm_smul]
    exact heq δ u v
  · rw [← gramBilinForm_mul_apply, hpol δ, gramBilinForm_smul]
    rfl

private lemma transpose_inv_mul_transpose (g : GL (Fin n) R) :
    (g⁻¹).1.transpose * g.1.transpose = 1 := by rw [← transpose_mul, Units.mul_inv, transpose_one]

private lemma transpose_mul_transpose_inv (g : GL (Fin n) R) :
    g.1.transpose * (g⁻¹).1.transpose = 1 := by rw [← transpose_mul, Units.inv_mul, transpose_one]

/-- Equivalence `(2) ↔ (3)`: `IsPolarizedPairing` holds iff `M` intertwines $\rho^\tau$ with
$\mu \otimes \rho^\vee$. -/
theorem isPolarizedPairing_iff_contragredient_intertwining (τ : MulAut Δ) (ρ : Δ →* GL (Fin n) R)
    (μ : Δ →* Rˣ) (M : GL (Fin n) R) : IsPolarizedPairing τ ρ μ M ↔
      ∀ δ : Δ, (ρ (τ δ)).1 = (μ δ : R) • ((M⁻¹).1 * ((ρ δ)⁻¹).1.transpose * M.1) := by
  refine ⟨fun hpol δ ↦ ?_, fun hint δ ↦ ?_⟩
  · have hstep := congrArg (fun X ↦ (M⁻¹).1 * ((ρ δ)⁻¹).1.transpose * X) (hpol δ)
    have hlhs : (M⁻¹).1 * ((ρ δ)⁻¹).1.transpose * ((ρ δ).1.transpose * M.1 * (ρ (τ δ)).1) =
        (ρ (τ δ)).1 := by
      calc (M⁻¹).1 * ((ρ δ)⁻¹).1.transpose * ((ρ δ).1.transpose * M.1 * (ρ (τ δ)).1)
          = (M⁻¹).1 * (((ρ δ)⁻¹).1.transpose * (ρ δ).1.transpose) * M.1 * (ρ (τ δ)).1 := by
            simp only [Matrix.mul_assoc]
        _ = ((M⁻¹).1 * M.1) * (ρ (τ δ)).1 := by
            rw [transpose_inv_mul_transpose, Matrix.mul_one, Matrix.mul_assoc]
        _ = (ρ (τ δ)).1 := by rw [Units.inv_mul, Matrix.one_mul]
    change (M⁻¹).1 * ((ρ δ)⁻¹).1.transpose * ((ρ δ).1.transpose * M.1 * (ρ (τ δ)).1) =
      (M⁻¹).1 * ((ρ δ)⁻¹).1.transpose * ((μ δ : R) • M.1) at hstep
    rwa [hlhs, Matrix.mul_smul] at hstep
  · rw [hint δ, Matrix.mul_smul]
    congr 1
    calc (ρ δ).1.transpose * M.1 * ((M⁻¹).1 * ((ρ δ)⁻¹).1.transpose * M.1)
        = (ρ δ).1.transpose * (M.1 * (M⁻¹).1) * ((ρ δ)⁻¹).1.transpose * M.1 := by
          simp only [Matrix.mul_assoc]
      _ = ((ρ δ).1.transpose * ((ρ δ)⁻¹).1.transpose) * M.1 := by rw [Units.mul_inv, Matrix.mul_one]
      _ = M.1 := by rw [transpose_mul_transpose_inv, Matrix.one_mul]

theorem bilinForm_equivariant_iff_contragredient_intertwining (τ : MulAut Δ)
    (ρ : Δ →* GL (Fin n) R) (μ : Δ →* Rˣ) (M : GL (Fin n) R) : (∀ (δ : Δ) (u v : Fin n → R),
        gramBilinForm M.1 ((ρ δ).1 *ᵥ u) ((ρ (τ δ)).1 *ᵥ v) =
          (μ δ : R) * gramBilinForm M.1 u v) ↔
      ∀ δ : Δ, (ρ (τ δ)).1 = (μ δ : R) • ((M⁻¹).1 * ((ρ δ)⁻¹).1.transpose * M.1) :=
  (bilinForm_equivariant_iff_isPolarizedPairing τ ρ μ M).trans
    (isPolarizedPairing_iff_contragredient_intertwining τ ρ μ M)

/-- **Three-Way Conjugate-Self-Dual Equivalence** (CHT §2.1 Lemma 2.1.1). -/
theorem conjugate_self_dual_three_way_equiv (τ : MulAut Δ) (ρ : Δ →* GL (Fin n) R) (μ : Δ →* Rˣ)
    (M : GL (Fin n) R) : ((∀ (δ : Δ) (u v : Fin n → R),
        gramBilinForm M.1 ((ρ δ).1 *ᵥ u) ((ρ (τ δ)).1 *ᵥ v) = (μ δ : R) * gramBilinForm M.1 u v) ↔
          IsPolarizedPairing τ ρ μ M) ∧
    (IsPolarizedPairing τ ρ μ M ↔
      ∀ δ : Δ, (ρ (τ δ)).1 = (μ δ : R) • ((M⁻¹).1 * ((ρ δ)⁻¹).1.transpose * M.1)) ∧
    ((∀ (δ : Δ) (u v : Fin n → R),
        gramBilinForm M.1 ((ρ δ).1 *ᵥ u) ((ρ (τ δ)).1 *ᵥ v) = (μ δ : R) * gramBilinForm M.1 u v) ↔
      ∀ δ : Δ, (ρ (τ δ)).1 = (μ δ : R) • ((M⁻¹).1 * ((ρ δ)⁻¹).1.transpose * M.1)) :=
  ⟨bilinForm_equivariant_iff_isPolarizedPairing τ ρ μ M,
    isPolarizedPairing_iff_contragredient_intertwining τ ρ μ M,
    bilinForm_equivariant_iff_contragredient_intertwining τ ρ μ M⟩

/-- Setting $J := M^{-1}$ yields $\rho(\tau(\delta)) = \mu(\delta) J \rho(\delta)^{-T} J^{-1}$. -/
theorem isPolarizedPairing_inv_iff_cht_intertwining (τ : MulAut Δ) (ρ : Δ →* GL (Fin n) R)
    (μ : Δ →* Rˣ) (J : GL (Fin n) R) : IsPolarizedPairing τ ρ μ J⁻¹ ↔
      ∀ δ : Δ, (ρ (τ δ)).1 = (μ δ : R) • (J.1 * ((ρ δ)⁻¹).1.transpose * (J⁻¹).1) := by
  rw [isPolarizedPairing_iff_contragredient_intertwining, inv_inv]

theorem IsPolarizedPairing.glTranspose_of_involutive {τ : MulAut Δ} {ρ : Δ →* GL (Fin n) R}
    {μ : Δ →* Rˣ} {M : GL (Fin n) R} (hpol : IsPolarizedPairing τ ρ μ M)
    (hτ : ∀ δ : Δ, τ (τ δ) = δ) (hμ : ∀ δ : Δ, μ (τ δ) = μ δ) :
    IsPolarizedPairing τ ρ μ (glTranspose M) := fun δ ↦ by
  have hstep := congrArg Matrix.transpose (hpol (τ δ))
  rw [transpose_mul, transpose_mul, transpose_transpose, hτ δ, transpose_smul, hμ δ] at hstep
  rw [val_glTranspose, Matrix.mul_assoc]
  exact hstep

theorem isPolarizedPairing_scalar_mul_iff (τ : MulAut Δ) (ρ : Δ →* GL (Fin n) R) (μ : Δ →* Rˣ)
    (M : GL (Fin n) R) (u : Rˣ) :
    IsPolarizedPairing τ ρ μ (GeneralLinearGroup.scalar (Fin n) u * M) ↔
      IsPolarizedPairing τ ρ μ M := by
  have hval : (GeneralLinearGroup.scalar (Fin n) u * M).1 = (u : R) • M.1 := val_scalar_mul u M.1
  refine ⟨fun h δ ↦ ?_, fun h δ ↦ ?_⟩
  · have hδ := h δ
    rw [hval, Matrix.mul_smul, Matrix.smul_mul, smul_comm (μ δ : R) (u : R)] at hδ
    have hinv := congrArg (fun X ↦ ((u⁻¹ : Rˣ) : R) • X) hδ
    change ((u⁻¹ : Rˣ) : R) • ((u : R) • ((ρ δ).1.transpose * M.1 * (ρ (τ δ)).1)) =
      ((u⁻¹ : Rˣ) : R) • ((u : R) • (μ δ : R) • M.1) at hinv
    rwa [smul_smul, smul_smul, Units.inv_mul, one_smul, one_smul] at hinv
  · rw [hval, Matrix.mul_smul, Matrix.smul_mul, h δ, smul_comm]

end PolarizedPairing

/-! ### 3. Basis-Change Congruence Invariance and Determinant Polarization Law -/

section CongruenceAndDeterminant

variable {Δ R : Type*} [Group Δ] [CommRing R] {n : ℕ}

/-- Basis-change conjugation `δ ↦ P * ρ δ * P⁻¹` of a representation `ρ` by `P ∈ GL (Fin n) R`. -/
def conjRep (P : GL (Fin n) R) (ρ : Δ →* GL (Fin n) R) : Δ →* GL (Fin n) R where
  toFun δ := P * ρ δ * P⁻¹
  map_one' := by simp
  map_mul' δ₁ δ₂ := by simp only [map_mul, mul_assoc, inv_mul_cancel_left]

theorem conjRep_apply (P : GL (Fin n) R) (ρ : Δ →* GL (Fin n) R) (δ : Δ) :
    conjRep P ρ δ = P * ρ δ * P⁻¹ := rfl

@[simp] theorem conjRep_one (ρ : Δ →* GL (Fin n) R) : conjRep 1 ρ = ρ :=
  MonoidHom.ext fun _ ↦ by simp [conjRep_apply]

theorem conjRep_mul (P Q : GL (Fin n) R) (ρ : Δ →* GL (Fin n) R) :
    conjRep (P * Q) ρ = conjRep P (conjRep Q ρ) :=
  MonoidHom.ext fun _ ↦ by simp only [conjRep_apply, _root_.mul_inv_rev, mul_assoc]

@[simp] theorem conjRep_inv_conjRep (P : GL (Fin n) R) (ρ : Δ →* GL (Fin n) R) :
    conjRep P⁻¹ (conjRep P ρ) = ρ := by rw [← conjRep_mul, inv_mul_cancel, conjRep_one]

theorem isPolarizedPairing_iff_twistRep_eq_conjRep (τ : MulAut Δ) (ρ : Δ →* GL (Fin n) R)
    (μ : Δ →* Rˣ) (M : GL (Fin n) R) :
    IsPolarizedPairing τ ρ μ M ↔ twistRep τ ρ = conjRep M⁻¹ (contragredientTwistRep ρ μ) := by
  rw [isPolarizedPairing_iff_contragredient_intertwining]
  have hval : ∀ δ : Δ, (conjRep M⁻¹ (contragredientTwistRep ρ μ) δ).1 =
      (μ δ : R) • ((M⁻¹).1 * ((ρ δ)⁻¹).1.transpose * M.1) := fun δ ↦ by
    change (M⁻¹).1 * (contragredientTwistRep ρ μ δ).1 * ((M⁻¹)⁻¹).1 = _
    rw [inv_inv, val_contragredientTwistRep_apply, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨fun hint ↦ ?_, fun heq δ ↦ ?_⟩
  · ext δ i j
    change (ρ (τ δ)).1 i j = (conjRep M⁻¹ (contragredientTwistRep ρ μ) δ).1 i j
    rw [hint δ, hval δ]
  · have hδ := congrArg (fun f : Δ →* GL (Fin n) R ↦ (f δ).1) heq
    change (ρ (τ δ)).1 = (conjRep M⁻¹ (contragredientTwistRep ρ μ) δ).1 at hδ
    rw [hδ, hval δ]

/-- Congruence transformation `congrPairing P M = glTranspose P⁻¹ * M * P⁻¹` on `GL (Fin n) R`. -/
def congrPairing (P M : GL (Fin n) R) : GL (Fin n) R := glTranspose P⁻¹ * M * P⁻¹

theorem val_congrPairing (P M : GL (Fin n) R) :
    (congrPairing P M).1 = (P⁻¹).1.transpose * M.1 * (P⁻¹).1 := rfl

@[simp] theorem congrPairing_one (M : GL (Fin n) R) : congrPairing 1 M = M := by simp [congrPairing]

theorem congrPairing_mul (P Q M : GL (Fin n) R) :
    congrPairing (P * Q) M = congrPairing P (congrPairing Q M) := by
  simp only [congrPairing, _root_.mul_inv_rev, glTranspose_mul, mul_assoc]

@[simp] theorem congrPairing_inv_congrPairing (P M : GL (Fin n) R) :
    congrPairing P⁻¹ (congrPairing P M) = M := by
  rw [← congrPairing_mul, inv_mul_cancel, congrPairing_one]

@[simp] theorem congrPairing_congrPairing_inv (P M : GL (Fin n) R) :
    congrPairing P (congrPairing P⁻¹ M) = M := by
  rw [← congrPairing_mul, mul_inv_cancel, congrPairing_one]

/-- `congrPairing P` packaged as an `Equiv` on `GL (Fin n) R`. -/
def congrPairingEquiv (P : GL (Fin n) R) : GL (Fin n) R ≃ GL (Fin n) R where
  toFun := congrPairing P
  invFun := congrPairing P⁻¹
  left_inv := congrPairing_inv_congrPairing P
  right_inv := congrPairing_congrPairing_inv P

private lemma conj_transpose_congr_lhs (P M A B : GL (Fin n) R) :
    (P * A * P⁻¹).1.transpose * (glTranspose P⁻¹ * M * P⁻¹).1 * (P * B * P⁻¹).1 =
      (P⁻¹).1.transpose * (A.1.transpose * M.1 * B.1) * (P⁻¹).1 := by
  change (P.1 * A.1 * (P⁻¹).1).transpose * ((P⁻¹).1.transpose * M.1 * (P⁻¹).1) *
      (P.1 * B.1 * (P⁻¹).1) = _
  rw [transpose_mul, transpose_mul]
  calc (P⁻¹).1.transpose * (A.1.transpose * P.1.transpose) *
        ((P⁻¹).1.transpose * M.1 * (P⁻¹).1) * (P.1 * B.1 * (P⁻¹).1)
      = (P⁻¹).1.transpose * A.1.transpose * (P.1.transpose * (P⁻¹).1.transpose) *
          M.1 * ((P⁻¹).1 * P.1) * B.1 * (P⁻¹).1 := by simp only [Matrix.mul_assoc]
    _ = (P⁻¹).1.transpose * (A.1.transpose * M.1 * B.1) * (P⁻¹).1 := by
        rw [transpose_mul_transpose_inv P, Units.inv_mul]
        simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- **Basis-Change Congruence Invariance**: `IsPolarizedPairing` for `conjRep P ρ` at
`glTranspose P⁻¹ * M * P⁻¹` is equivalent to `IsPolarizedPairing` for `ρ` at `M`. -/
theorem isPolarizedPairing_congrPairing_iff (τ : MulAut Δ) (ρ : Δ →* GL (Fin n) R) (μ : Δ →* Rˣ)
    (P M : GL (Fin n) R) : IsPolarizedPairing τ (conjRep P ρ) μ (glTranspose P⁻¹ * M * P⁻¹) ↔
      IsPolarizedPairing τ ρ μ M := by
  have hrhs : ∀ δ : Δ, (μ δ : R) • (glTranspose P⁻¹ * M * P⁻¹).1 =
      (P⁻¹).1.transpose * ((μ δ : R) • M.1) * (P⁻¹).1 := fun δ ↦ by
    change (μ δ : R) • ((P⁻¹).1.transpose * M.1 * (P⁻¹).1) = _
    rw [Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨fun hpol δ ↦ ?_, fun hpol δ ↦ ?_⟩
  · have hδ := hpol δ
    simp only [conjRep_apply] at hδ
    rw [conj_transpose_congr_lhs P M (ρ δ) (ρ (τ δ)), hrhs δ] at hδ
    have hcancel := congrArg (fun X ↦ P.1.transpose * X * P.1) hδ
    have hsimp : ∀ Y : Matrix (Fin n) (Fin n) R,
        P.1.transpose * ((P⁻¹).1.transpose * Y * (P⁻¹).1) * P.1 = Y := fun Y ↦ by
      calc P.1.transpose * ((P⁻¹).1.transpose * Y * (P⁻¹).1) * P.1
          = (P.1.transpose * (P⁻¹).1.transpose) * Y * ((P⁻¹).1 * P.1) := by
            simp only [Matrix.mul_assoc]
        _ = Y := by
            rw [transpose_mul_transpose_inv P, Units.inv_mul, Matrix.one_mul, Matrix.mul_one]
    change P.1.transpose * ((P⁻¹).1.transpose * ((ρ δ).1.transpose * M.1 * (ρ (τ δ)).1) *
        (P⁻¹).1) * P.1 =
      P.1.transpose * ((P⁻¹).1.transpose * ((μ δ : R) • M.1) * (P⁻¹).1) * P.1 at hcancel
    rwa [hsimp, hsimp] at hcancel
  · simp only [conjRep_apply]
    rw [conj_transpose_congr_lhs P M (ρ δ) (ρ (τ δ)), hpol δ, hrhs δ]

/-- Bijection between $(\tau, \mu)$-polarized pairings for `ρ` and those for `conjRep P ρ`. -/
def polarizedPairingCongrEquiv (τ : MulAut Δ) (ρ : Δ →* GL (Fin n) R) (μ : Δ →* Rˣ)
    (P : GL (Fin n) R) : {M : GL (Fin n) R // IsPolarizedPairing τ ρ μ M} ≃
      {M' : GL (Fin n) R // IsPolarizedPairing τ (conjRep P ρ) μ M'} where
  toFun m := ⟨congrPairing P m.1, (isPolarizedPairing_congrPairing_iff τ ρ μ P m.1).mpr m.2⟩
  invFun m' := ⟨congrPairing P⁻¹ m'.1, by
    have h := (isPolarizedPairing_congrPairing_iff τ (conjRep P ρ) μ P⁻¹ m'.1).mpr m'.2
    rwa [conjRep_inv_conjRep] at h⟩
  left_inv m := Subtype.ext (congrPairing_inv_congrPairing P m.1)
  right_inv m' := Subtype.ext (congrPairing_congrPairing_inv P m'.1)

/-- Congruence `glTranspose P⁻¹ * M * P⁻¹` preserves symmetry scalars `M.1.transpose = κ • M.1`. -/
theorem congrPairing_transpose_eq_smul_iff (P M : GL (Fin n) R) (κ : R) :
    (glTranspose P⁻¹ * M * P⁻¹).1.transpose = κ • (glTranspose P⁻¹ * M * P⁻¹).1 ↔
      M.1.transpose = κ • M.1 := by
  have forward : ∀ Q N : GL (Fin n) R, N.1.transpose = κ • N.1 →
      (glTranspose Q⁻¹ * N * Q⁻¹).1.transpose = κ • (glTranspose Q⁻¹ * N * Q⁻¹).1 := fun Q N hN ↦ by
    change ((Q⁻¹).1.transpose * N.1 * (Q⁻¹).1).transpose = κ • ((Q⁻¹).1.transpose * N.1 * (Q⁻¹).1)
    rw [transpose_mul, transpose_mul, transpose_transpose, hN, ← Matrix.mul_assoc,
      Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨fun h ↦ ?_, forward P M⟩
  have hback := forward P⁻¹ (glTranspose P⁻¹ * M * P⁻¹) h
  have heq : glTranspose (P⁻¹)⁻¹ * (glTranspose P⁻¹ * M * P⁻¹) * (P⁻¹)⁻¹ = M :=
    congrPairing_inv_congrPairing P M
  rwa [heq] at hback

/-- **Determinant Polarization Law** (in `Rˣ`): `det(ρ(δ)) * det(ρ(τ(δ))) = μ(δ) ^ n`. -/
theorem IsPolarizedPairing.det_mul_det_twist_eq_pow {τ : MulAut Δ} {ρ : Δ →* GL (Fin n) R}
    {μ : Δ →* Rˣ} {M : GL (Fin n) R} (hpol : IsPolarizedPairing τ ρ μ M) (δ : Δ) :
    GeneralLinearGroup.det (ρ δ) * GeneralLinearGroup.det (ρ (τ δ)) = μ δ ^ n := by
  have hdet := congrArg Matrix.det (hpol δ)
  rw [det_mul, det_mul, det_transpose, det_smul, Fintype.card_fin] at hdet
  have hcomm : (ρ δ).1.det * M.1.det * (ρ (τ δ)).1.det =
      ((ρ δ).1.det * (ρ (τ δ)).1.det) * M.1.det := by ring
  rw [hcomm] at hdet
  let uM : Rˣ := GeneralLinearGroup.det M
  have huM : (uM : R) = M.1.det := rfl
  have hcancel := congrArg (fun x : R ↦ x * ((uM⁻¹ : Rˣ) : R)) hdet
  change ((ρ δ).1.det * (ρ (τ δ)).1.det) * M.1.det * ((uM⁻¹ : Rˣ) : R) =
    (μ δ : R) ^ n * M.1.det * ((uM⁻¹ : Rˣ) : R) at hcancel
  rw [← huM, mul_assoc ((ρ δ).1.det * (ρ (τ δ)).1.det), mul_assoc ((μ δ : R) ^ n),
    Units.mul_inv, mul_one, mul_one] at hcancel
  ext
  simpa [Units.val_mul, Units.val_pow_eq_pow_val] using hcancel

theorem IsPolarizedPairing.matrix_det_mul_det_twist_eq_pow {τ : MulAut Δ} {ρ : Δ →* GL (Fin n) R}
    {μ : Δ →* Rˣ} {M : GL (Fin n) R} (hpol : IsPolarizedPairing τ ρ μ M) (δ : Δ) :
    (ρ δ).1.det * (ρ (τ δ)).1.det = (μ δ : R) ^ n := by
  simpa [Units.val_mul, Units.val_pow_eq_pow_val] using
    congrArg Units.val (hpol.det_mul_det_twist_eq_pow δ)

theorem IsPolarizedPairing.det_sq_eq_pow_of_fixed {τ : MulAut Δ} {ρ : Δ →* GL (Fin n) R}
    {μ : Δ →* Rˣ} {M : GL (Fin n) R} (hpol : IsPolarizedPairing τ ρ μ M) {δ : Δ}
    (hδ : τ δ = δ) : GeneralLinearGroup.det (ρ δ) ^ 2 = μ δ ^ n := by
  rw [sq, ← hpol.det_mul_det_twist_eq_pow δ, hδ]

end CongruenceAndDeterminant

/-! ### 4. CHT §2.2 Lemma 2.2.2: Adjoint Lie Involution and Fixed-Subspace Dimension Dichotomy -/

section AdjointLieDichotomy

/-- Submodule of symmetric $n \times n$ matrices $\{Y \mid Y^T = Y\}$. -/
def symmMatrixSubmodule (R : Type*) [CommRing R] (n : ℕ) :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {Y | Y.transpose = Y}
  zero_mem' := transpose_zero
  add_mem' {A B} hA hB := (transpose_add A B).trans (congrArg₂ (· + ·) hA hB)
  smul_mem' c {A} hA := (transpose_smul c A).trans (congrArg (c • ·) hA)

/-- Submodule of skew-symmetric $n \times n$ matrices $\{Y \mid Y^T = -Y\}$. -/
def skewSymmMatrixSubmodule (R : Type*) [CommRing R] (n : ℕ) :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {Y | Y.transpose = -Y}
  zero_mem' := (transpose_zero (n := Fin n) (m := Fin n) (α := R)).trans neg_zero.symm
  add_mem' {A B} hA hB :=
    (transpose_add A B).trans ((congrArg₂ (· + ·) hA hB).trans (neg_add A B).symm)
  smul_mem' c {A} hA := (transpose_smul c A).trans ((congrArg (c • ·) hA).trans (smul_neg c A))

section CommRingLie

variable {R : Type*} [CommRing R] {n : ℕ}
theorem mem_symmMatrixSubmodule_iff {Y : Matrix (Fin n) (Fin n) R} :
    Y ∈ symmMatrixSubmodule R n ↔ Y.transpose = Y := Iff.rfl

theorem mem_skewSymmMatrixSubmodule_iff {Y : Matrix (Fin n) (Fin n) R} :
    Y ∈ skewSymmMatrixSubmodule R n ↔ Y.transpose = -Y := Iff.rfl

/-- The CHT adjoint Lie operator `X ↦ -(J.1 * X.transpose * (J⁻¹).1)` on $\mathfrak{gl}_n(R)$. -/
def chtAdjointOp (J : GL (Fin n) R) : Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun X := -(J.1 * X.transpose * (J⁻¹).1)
  map_add' X Y := by rw [transpose_add, Matrix.mul_add, Matrix.add_mul, neg_add]
  map_smul' c X := by
    rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_neg]

theorem chtAdjointOp_apply (J : GL (Fin n) R) (X : Matrix (Fin n) (Fin n) R) :
    chtAdjointOp J X = -(J.1 * X.transpose * (J⁻¹).1) := rfl

@[simp] theorem chtAdjointOp_one (X : Matrix (Fin n) (Fin n) R) :
    chtAdjointOp (1 : GL (Fin n) R) X = -X.transpose := by simp [chtAdjointOp_apply]

/-- `chtAdjointOp J` preserves the associative matrix commutator `X * Y - Y * X`. -/
theorem chtAdjointOp_commutator (J : GL (Fin n) R) (X Y : Matrix (Fin n) (Fin n) R) :
    chtAdjointOp J (X * Y - Y * X) =
      chtAdjointOp J X * chtAdjointOp J Y - chtAdjointOp J Y * chtAdjointOp J X := by
  rw [chtAdjointOp_apply, chtAdjointOp_apply, chtAdjointOp_apply, neg_mul_neg, neg_mul_neg]
  have prod_eq : ∀ A B : Matrix (Fin n) (Fin n) R,
      (J.1 * A.transpose * (J⁻¹).1) * (J.1 * B.transpose * (J⁻¹).1) =
        J.1 * (B * A).transpose * (J⁻¹).1 := fun A B ↦ by
    calc (J.1 * A.transpose * (J⁻¹).1) * (J.1 * B.transpose * (J⁻¹).1)
        = J.1 * A.transpose * ((J⁻¹).1 * J.1) * B.transpose * (J⁻¹).1 := by
          simp only [Matrix.mul_assoc]
      _ = J.1 * (A.transpose * B.transpose) * (J⁻¹).1 := by
          simp only [Units.inv_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = J.1 * (B * A).transpose * (J⁻¹).1 := by rw [transpose_mul]
  rw [prod_eq X Y, prod_eq Y X, transpose_sub, Matrix.mul_sub, Matrix.sub_mul, neg_sub]

/-- `chtAdjointOp J` is a Lie bracket endomorphism on $\mathfrak{gl}_n(R)$. -/
theorem chtAdjointOp_lie (J : GL (Fin n) R) (X Y : Matrix (Fin n) (Fin n) R) :
    ⁅chtAdjointOp J X, chtAdjointOp J Y⁆ = chtAdjointOp J ⁅X, Y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, chtAdjointOp_commutator]

theorem inv_transpose_eq_smul_of_transpose_eq_smul (J : GL (Fin n) R) {ε : R}
    (hJ : J.1.transpose = ε • J.1) (hε : ε ^ 2 = 1) : (J⁻¹).1.transpose = ε • (J⁻¹).1 := by
  have hright : J.1.transpose * (ε • (J⁻¹).1) = 1 := by
    rw [hJ, smul_mul_smul_comm, ← sq, hε, one_smul, Units.mul_inv]
  calc (J⁻¹).1.transpose = (J⁻¹).1.transpose * (J.1.transpose * (ε • (J⁻¹).1)) := by
        rw [hright, Matrix.mul_one]
    _ = ((J⁻¹).1.transpose * J.1.transpose) * (ε • (J⁻¹).1) := by rw [Matrix.mul_assoc]
    _ = ε • (J⁻¹).1 := by rw [transpose_inv_mul_transpose J, Matrix.one_mul]

/-- When `J.1.transpose = ε • J.1` and `ε ^ 2 = 1`, `chtAdjointOp J` is involutive. -/
theorem chtAdjointOp_involutive (J : GL (Fin n) R) {ε : R} (hJ : J.1.transpose = ε • J.1)
    (hε : ε ^ 2 = 1) (X : Matrix (Fin n) (Fin n) R) : chtAdjointOp J (chtAdjointOp J X) = X := by
  rw [chtAdjointOp_apply, chtAdjointOp_apply, transpose_neg, Matrix.mul_neg, Matrix.neg_mul,
    neg_neg, transpose_mul, transpose_mul, transpose_transpose,
    inv_transpose_eq_smul_of_transpose_eq_smul J hJ hε, hJ]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq, hε, one_smul]
  calc J.1 * ((J⁻¹).1 * (X * J.1)) * (J⁻¹).1
      = (J.1 * (J⁻¹).1) * X * (J.1 * (J⁻¹).1) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

theorem chtAdjointOp_bijective (J : GL (Fin n) R) {ε : R} (hJ : J.1.transpose = ε • J.1)
    (hε : ε ^ 2 = 1) : Function.Bijective (chtAdjointOp J) :=
  Function.Involutive.bijective (chtAdjointOp_involutive J hJ hε)

/-- Involutive $R$-linear equivalence packaging `chtAdjointOp J`. -/
def chtAdjointLinearEquiv (J : GL (Fin n) R) {ε : R} (hJ : J.1.transpose = ε • J.1)
    (hε : ε ^ 2 = 1) : Matrix (Fin n) (Fin n) R ≃ₗ[R] Matrix (Fin n) (Fin n) R where
  toLinearMap := chtAdjointOp J
  invFun := chtAdjointOp J
  left_inv := chtAdjointOp_involutive J hJ hε
  right_inv := chtAdjointOp_involutive J hJ hε

/-- The $(+1)$-eigenspace $\{X \mid \Theta_J(X) = X\}$ of `chtAdjointOp J`. -/
def chtAdjointFixed (J : GL (Fin n) R) : Submodule R (Matrix (Fin n) (Fin n) R) :=
  LinearMap.ker (chtAdjointOp J - LinearMap.id)

theorem mem_chtAdjointFixed_iff {J : GL (Fin n) R} {X : Matrix (Fin n) (Fin n) R} :
    X ∈ chtAdjointFixed J ↔ chtAdjointOp J X = X := by
  rw [chtAdjointFixed, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

theorem lie_mem_chtAdjointFixed {J : GL (Fin n) R} {X Y : Matrix (Fin n) (Fin n) R}
    (hX : X ∈ chtAdjointFixed J) (hY : Y ∈ chtAdjointFixed J) : ⁅X, Y⁆ ∈ chtAdjointFixed J := by
  rw [mem_chtAdjointFixed_iff] at hX hY ⊢
  rw [← chtAdjointOp_lie, hX, hY]

/-- The $(-1)$-eigenspace $\{X \mid \Theta_J(X) = -X\}$ of `chtAdjointOp J`. -/
def chtAdjointNegFixed (J : GL (Fin n) R) : Submodule R (Matrix (Fin n) (Fin n) R) :=
  LinearMap.ker (chtAdjointOp J + LinearMap.id)

theorem mem_chtAdjointNegFixed_iff {J : GL (Fin n) R} {X : Matrix (Fin n) (Fin n) R} :
    X ∈ chtAdjointNegFixed J ↔ chtAdjointOp J X = -X := by
  rw [chtAdjointNegFixed, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
  exact add_eq_zero_iff_eq_neg

theorem lie_mem_chtAdjointFixed_of_negFixed {J : GL (Fin n) R} {X Y : Matrix (Fin n) (Fin n) R}
    (hX : X ∈ chtAdjointNegFixed J) (hY : Y ∈ chtAdjointNegFixed J) :
    ⁅X, Y⁆ ∈ chtAdjointFixed J := by
  rw [mem_chtAdjointNegFixed_iff] at hX hY
  rw [mem_chtAdjointFixed_iff, ← chtAdjointOp_lie, hX, hY, Ring.lie_def, Ring.lie_def,
    neg_mul_neg, neg_mul_neg]

/-- **Core Linear Algebra Identity**: when `J.1.transpose = ε • J.1` with `ε ^ 2 = 1`,
`chtAdjointOp J X = X ↔ (X * J.1).transpose = -(ε • (X * J.1))`. -/
theorem chtAdjointOp_eq_self_iff_mul_transpose (J : GL (Fin n) R) {ε : R}
    (hJ : J.1.transpose = ε • J.1) (hε : ε ^ 2 = 1) (X : Matrix (Fin n) (Fin n) R) :
    chtAdjointOp J X = X ↔ (X * J.1).transpose = -(ε • (X * J.1)) := by
  have hJsymm : J.1 = ε • J.1.transpose := by rw [hJ, smul_smul, ← sq, hε, one_smul]
  refine ⟨fun hfix ↦ ?_, fun hY ↦ ?_⟩
  · rw [chtAdjointOp_apply] at hfix
    have hmul := congrArg (fun M ↦ M * J.1) hfix
    change -(J.1 * X.transpose * (J⁻¹).1) * J.1 = X * J.1 at hmul
    rw [Matrix.neg_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] at hmul
    have htrans : ε • (X * J.1).transpose = -(X * J.1) := by
      rw [transpose_mul, ← Matrix.smul_mul, ← hJsymm]
      exact neg_eq_iff_eq_neg.mp hmul
    have hscale := congrArg (fun M ↦ ε • M) htrans
    change ε • (ε • (X * J.1).transpose) = ε • -(X * J.1) at hscale
    rwa [smul_smul, ← sq, hε, one_smul, smul_neg] at hscale
  · rw [chtAdjointOp_apply]
    have hJX : J.1 * X.transpose = -(X * J.1) := by
      calc J.1 * X.transpose = (ε • J.1.transpose) * X.transpose := by rw [← hJsymm]
        _ = ε • (X * J.1).transpose := by rw [transpose_mul, Matrix.smul_mul]
        _ = -(X * J.1) := by rw [hY, smul_neg, smul_smul, ← sq, hε, one_smul]
    rw [hJX, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem chtAdjointOp_eq_neg_self_iff_mul_transpose (J : GL (Fin n) R) {ε : R}
    (hJ : J.1.transpose = ε • J.1) (hε : ε ^ 2 = 1) (X : Matrix (Fin n) (Fin n) R) :
    chtAdjointOp J X = -X ↔ (X * J.1).transpose = ε • (X * J.1) := by
  have hJsymm : J.1 = ε • J.1.transpose := by rw [hJ, smul_smul, ← sq, hε, one_smul]
  refine ⟨fun hneg ↦ ?_, fun hY ↦ ?_⟩
  · rw [chtAdjointOp_apply, neg_inj] at hneg
    have hmul := congrArg (fun M ↦ M * J.1) hneg
    change J.1 * X.transpose * (J⁻¹).1 * J.1 = X * J.1 at hmul
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] at hmul
    have htrans : ε • (X * J.1).transpose = X * J.1 := by
      rw [transpose_mul, ← Matrix.smul_mul, ← hJsymm]
      exact hmul
    have hscale := congrArg (fun M ↦ ε • M) htrans
    change ε • (ε • (X * J.1).transpose) = ε • (X * J.1) at hscale
    rwa [smul_smul, ← sq, hε, one_smul] at hscale
  · rw [chtAdjointOp_apply, neg_inj]
    have hJX : J.1 * X.transpose = X * J.1 := by
      calc J.1 * X.transpose = (ε • J.1.transpose) * X.transpose := by rw [← hJsymm]
        _ = ε • (X * J.1).transpose := by rw [transpose_mul, Matrix.smul_mul]
        _ = X * J.1 := by rw [hY, smul_smul, ← sq, hε, one_smul]
    rw [hJX, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- Right multiplication `X ↦ X * J.1` restricted to submodules invariant under `· * J.1` and
`· * (J⁻¹).1`. -/
def mulRightSubmoduleEquiv (J : GL (Fin n) R) (S T : Submodule R (Matrix (Fin n) (Fin n) R))
    (hf : ∀ X ∈ S, X * J.1 ∈ T) (hb : ∀ Y ∈ T, Y * (J⁻¹).1 ∈ S) : S ≃ₗ[R] T where
  toFun X := ⟨X.1 * J.1, hf X.1 X.2⟩
  map_add' X Y := Subtype.ext (Matrix.add_mul X.1 Y.1 J.1)
  map_smul' c X := Subtype.ext (Matrix.smul_mul c X.1 J.1)
  invFun Y := ⟨Y.1 * (J⁻¹).1, hb Y.1 Y.2⟩
  left_inv X := Subtype.ext ((Matrix.mul_assoc X.1 J.1 _).trans
    ((congrArg (X.1 * ·) J.mul_inv).trans (Matrix.mul_one X.1)))
  right_inv Y := Subtype.ext ((Matrix.mul_assoc Y.1 (J⁻¹).1 _).trans
    ((congrArg (Y.1 * ·) J.inv_mul).trans (Matrix.mul_one Y.1)))

/-- When `J.1.transpose = J.1` ($\varepsilon = +1$), `X ↦ X * J.1` identifies `chtAdjointFixed J`
with `skewSymmMatrixSubmodule R n`. -/
def chtAdjointFixedSymmEquiv (J : GL (Fin n) R) (hJ : J.1.transpose = J.1) :
    chtAdjointFixed J ≃ₗ[R] skewSymmMatrixSubmodule R n :=
  mulRightSubmoduleEquiv J _ _
    (fun X hX ↦ by
      have h := (chtAdjointOp_eq_self_iff_mul_transpose J
        (hJ.trans (one_smul R J.1).symm) (one_pow 2) X).mp (mem_chtAdjointFixed_iff.mp hX)
      rwa [one_smul] at h)
    (fun Y hY ↦ by
      rw [mem_chtAdjointFixed_iff, chtAdjointOp_eq_self_iff_mul_transpose J
        (hJ.trans (one_smul R J.1).symm) (one_pow 2),
        Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, one_smul]
      exact hY)

/-- When `J.1.transpose = J.1` ($\varepsilon = +1$), `X ↦ X * J.1` identifies
`chtAdjointNegFixed J` with `symmMatrixSubmodule R n`. -/
def chtAdjointNegFixedSymmEquiv (J : GL (Fin n) R) (hJ : J.1.transpose = J.1) :
    chtAdjointNegFixed J ≃ₗ[R] symmMatrixSubmodule R n :=
  mulRightSubmoduleEquiv J _ _
    (fun X hX ↦ by
      have h := (chtAdjointOp_eq_neg_self_iff_mul_transpose J
        (hJ.trans (one_smul R J.1).symm) (one_pow 2) X).mp (mem_chtAdjointNegFixed_iff.mp hX)
      rwa [one_smul] at h)
    (fun Y hY ↦ by
      rw [mem_chtAdjointNegFixed_iff, chtAdjointOp_eq_neg_self_iff_mul_transpose J
        (hJ.trans (one_smul R J.1).symm) (one_pow 2),
        Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, one_smul]
      exact hY)

/-- When `J.1.transpose = -J.1` ($\varepsilon = -1$), `X ↦ X * J.1` identifies `chtAdjointFixed J`
with `symmMatrixSubmodule R n`. -/
def chtAdjointFixedSkewEquiv (J : GL (Fin n) R) (hJ : J.1.transpose = -J.1) :
    chtAdjointFixed J ≃ₗ[R] symmMatrixSubmodule R n :=
  mulRightSubmoduleEquiv J _ _
    (fun X hX ↦ by
      have hsq : (-1 : R) ^ 2 = 1 := by ring
      have h := (chtAdjointOp_eq_self_iff_mul_transpose J
        (hJ.trans (neg_one_smul R J.1).symm) hsq X).mp (mem_chtAdjointFixed_iff.mp hX)
      rwa [neg_one_smul, neg_neg] at h)
    (fun Y hY ↦ by
      have hsq : (-1 : R) ^ 2 = 1 := by ring
      rw [mem_chtAdjointFixed_iff, chtAdjointOp_eq_self_iff_mul_transpose J
        (hJ.trans (neg_one_smul R J.1).symm) hsq,
        Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, neg_one_smul, neg_neg]
      exact hY)

/-- When `J.1.transpose = -J.1` ($\varepsilon = -1$), `X ↦ X * J.1` identifies
`chtAdjointNegFixed J` with `skewSymmMatrixSubmodule R n`. -/
def chtAdjointNegFixedSkewEquiv (J : GL (Fin n) R) (hJ : J.1.transpose = -J.1) :
    chtAdjointNegFixed J ≃ₗ[R] skewSymmMatrixSubmodule R n :=
  mulRightSubmoduleEquiv J _ _
    (fun X hX ↦ by
      have hsq : (-1 : R) ^ 2 = 1 := by ring
      have h := (chtAdjointOp_eq_neg_self_iff_mul_transpose J
        (hJ.trans (neg_one_smul R J.1).symm) hsq X).mp (mem_chtAdjointNegFixed_iff.mp hX)
      rwa [neg_one_smul] at h)
    (fun Y hY ↦ by
      have hsq : (-1 : R) ^ 2 = 1 := by ring
      rw [mem_chtAdjointNegFixed_iff, chtAdjointOp_eq_neg_self_iff_mul_transpose J
        (hJ.trans (neg_one_smul R J.1).symm) hsq,
        Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, neg_one_smul]
      exact hY)

end CommRingLie

/-! #### Upper-Triangular Standard Bases and Exact Cardinality / `finrank` Formulas -/

section BasesAndDimensions

private lemma card_diagPairs (n : ℕ) : Fintype.card {p : Fin n × Fin n // p.1 = p.2} = n :=
  (Fintype.card_congr ⟨fun p ↦ p.1.1, fun i ↦ ⟨(i, i), rfl⟩,
    fun p ↦ Subtype.ext (Prod.ext rfl p.2), fun _ ↦ rfl⟩).trans (Fintype.card_fin n)

/-- Exact cardinality of strict upper-triangular pairs `{(i, j) : Fin n × Fin n | i < j}`. -/
theorem card_strictUpperTri (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  have hUL : Fintype.card {p : Fin n × Fin n // p.1 < p.2} =
      Fintype.card {p : Fin n × Fin n // p.2 < p.1} :=
    Fintype.card_congr ⟨fun p ↦ ⟨(p.1.2, p.1.1), p.2⟩, fun p ↦ ⟨(p.1.2, p.1.1), p.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let ePart : ({p : Fin n × Fin n // p.1 < p.2} ⊕
      ({p : Fin n × Fin n // p.1 = p.2} ⊕ {p : Fin n × Fin n // p.2 < p.1})) ≃ Fin n × Fin n :=
    { toFun := fun
        | Sum.inl p => p.1
        | Sum.inr (Sum.inl p) => p.1
        | Sum.inr (Sum.inr p) => p.1
      invFun := fun p ↦
        if hlt : p.1 < p.2 then Sum.inl ⟨p, hlt⟩
        else if heq : p.1 = p.2 then Sum.inr (Sum.inl ⟨p, heq⟩)
        else Sum.inr (Sum.inr ⟨p, lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)⟩)
      left_inv := fun
        | Sum.inl ⟨_, hp⟩ => by simp [hp]
        | Sum.inr (Sum.inl ⟨_, hp⟩) => by simp [hp]
        | Sum.inr (Sum.inr ⟨_, hp⟩) => by simp [asymm hp, ne_of_gt hp]
      right_inv := fun p ↦ by
        by_cases hlt : p.1 < p.2
        · simp [hlt]
        · by_cases heq : p.1 = p.2
          · simp [heq]
          · simp [hlt, heq] }
  have hsum := Fintype.card_congr ePart
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← hUL,
    card_diagPairs n] at hsum
  let k := Fintype.card {p : Fin n × Fin n // p.1 < p.2}
  change k + (n + k) = n * n at hsum
  have hnat : n * (n - 1) + n = n * n := by
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  have h2k : 2 * k = n * (n - 1) := by omega
  omega

/-- Universal identity `n * (n + 1) / 2 = n * (n - 1) / 2 + n` for every `n : ℕ`. -/
theorem half_mul_succ_eq_half_mul_pred_add (n : ℕ) : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
  have heven : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
    apply Nat.mul_div_cancel'
    cases n with
    | zero => exact dvd_zero 2
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  have hstep : n * (n - 1) + 2 * n = n * (n + 1) := by
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  omega

/-- Exact cardinality of upper-triangular pairs `{(i, j) : Fin n × Fin n | i ≤ j}`. -/
theorem card_upperTri (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) / 2 := by
  let eSplit : ({p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.1 = p.2}) ≃
      {p : Fin n × Fin n // p.1 ≤ p.2} :=
    { toFun := fun
        | Sum.inl p => ⟨p.1, le_of_lt p.2⟩
        | Sum.inr p => ⟨p.1, le_of_eq p.2⟩
      invFun := fun p ↦
        if heq : p.1.1 = p.1.2 then Sum.inr ⟨p.1, heq⟩ else Sum.inl ⟨p.1, lt_of_le_of_ne p.2 heq⟩
      left_inv := fun
        | Sum.inl ⟨_, hp⟩ => by simp [ne_of_lt hp]
        | Sum.inr ⟨_, hp⟩ => by simp [hp]
      right_inv := fun p ↦ by
        by_cases heq : p.1.1 = p.1.2
        · simp [heq]
        · simp [heq] }
  rw [← Fintype.card_congr eSplit, Fintype.card_sum, card_strictUpperTri, card_diagPairs,
    half_mul_succ_eq_half_mul_pred_add]

/-- Elementary symmetric generator: `E_{ii}` when `i = j` and `E_{ij} + E_{ji}` when `i < j`. -/
def symmStdElem (R : Type*) [CommRing R] {n : ℕ}
    (p : {p : Fin n × Fin n // p.1 ≤ p.2}) : Matrix (Fin n) (Fin n) R :=
  if p.1.1 = p.1.2 then Matrix.single p.1.1 p.1.1 1
  else Matrix.single p.1.1 p.1.2 1 + Matrix.single p.1.2 p.1.1 1

theorem symmStdElem_mem {R : Type*} [CommRing R] {n : ℕ}
    (p : {p : Fin n × Fin n // p.1 ≤ p.2}) : symmStdElem R p ∈ symmMatrixSubmodule R n := by
  rw [mem_symmMatrixSubmodule_iff, symmStdElem]
  split_ifs
  · exact transpose_single p.1.1 p.1.1 (1 : R)
  · rw [transpose_add, transpose_single, transpose_single, add_comm]

private lemma symmStdElem_apply_upper {R : Type*} [CommRing R] {n : ℕ}
    (q p : {p : Fin n × Fin n // p.1 ≤ p.2}) :
    symmStdElem R q p.1.1 p.1.2 = if q = p then 1 else 0 := by
  rw [symmStdElem]
  split_ifs with hq hqp hqp
  · subst hqp
    rw [← hq]
    simp [Matrix.single]
  · have hne : ¬ (q.1.1 = p.1.1 ∧ q.1.1 = p.1.2) := fun ⟨h1, h2⟩ ↦
      hqp (Subtype.ext (Prod.ext h1 (hq.symm.trans h2)))
    simp [Matrix.single, hne]
  · subst hqp
    simp [Matrix.single, Ne.symm hq]
  · have hne1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨h1, h2⟩ ↦
      hqp (Subtype.ext (Prod.ext h1 h2))
    have hne2 : ¬ (q.1.2 = p.1.1 ∧ q.1.1 = p.1.2) := fun ⟨h1, h2⟩ ↦
      not_lt_of_ge (h1.symm ▸ h2.symm ▸ p.2) (lt_of_le_of_ne q.2 hq)
    simp [Matrix.single, hne1, hne2]

/-- $R$-linear equivalence between `symmMatrixSubmodule R n` and upper-triangular coordinates. -/
def symmCoordEquiv (R : Type*) [CommRing R] (n : ℕ) :
    symmMatrixSubmodule R n ≃ₗ[R] ({p : Fin n × Fin n // p.1 ≤ p.2} → R) where
  toFun Y p := Y.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨∑ q : {p : Fin n × Fin n // p.1 ≤ p.2}, c q • symmStdElem R q,
    Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ (c q) (symmStdElem_mem q)⟩
  left_inv Y := by
    have hupper : ∀ (i j : Fin n) (hij : i ≤ j),
        (∑ q : {p : Fin n × Fin n // p.1 ≤ p.2},
          Y.1 q.1.1 q.1.2 • symmStdElem R q) i j = Y.1 i j := fun i j hij ↦ by
      let p : {p : Fin n × Fin n // p.1 ≤ p.2} := ⟨(i, j), hij⟩
      change (∑ q, Y.1 q.1.1 q.1.2 • symmStdElem R q) p.1.1 p.1.2 = Y.1 p.1.1 p.1.2
      rw [Matrix.sum_apply]
      simp [Matrix.smul_apply, symmStdElem_apply_upper]
    ext i j
    change (∑ q, Y.1 q.1.1 q.1.2 • symmStdElem R q) i j = Y.1 i j
    by_cases hij : i ≤ j
    · exact hupper i j hij
    · have hji : j ≤ i := le_of_lt (not_le.mp hij)
      have hsum_symm : (∑ q : {p : Fin n × Fin n // p.1 ≤ p.2},
          Y.1 q.1.1 q.1.2 • symmStdElem R q).transpose =
          ∑ q : {p : Fin n × Fin n // p.1 ≤ p.2}, Y.1 q.1.1 q.1.2 • symmStdElem R q :=
        Submodule.sum_mem (symmMatrixSubmodule R n) fun q _ ↦
          Submodule.smul_mem _ _ (symmStdElem_mem q)
      have hswap := congrFun (congrFun hsum_symm j) i
      have hY := congrFun (congrFun Y.2 j) i
      rw [transpose_apply] at hswap hY
      rw [hswap, hupper j i hji, hY]
  right_inv c := funext fun p ↦ by
    change (∑ q, c q • symmStdElem R q) p.1.1 p.1.2 = c p
    rw [Matrix.sum_apply]
    simp [Matrix.smul_apply, symmStdElem_apply_upper]

/-- Explicit `Module.Basis` of `symmMatrixSubmodule R n` from `symmStdElem`. -/
noncomputable def symmBasis (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis {p : Fin n × Fin n // p.1 ≤ p.2} R (symmMatrixSubmodule R n) :=
  (Pi.basisFun R {p : Fin n × Fin n // p.1 ≤ p.2}).map (symmCoordEquiv R n).symm

theorem symmBasis_coe_apply (R : Type*) [CommRing R] {n : ℕ}
    (p : {p : Fin n × Fin n // p.1 ≤ p.2}) : (symmBasis R n p).1 = symmStdElem R p := by
  rw [symmBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  refine Matrix.ext fun i j ↦ ?_
  change (∑ q, (Pi.single p (1 : R) : {p : Fin n × Fin n // p.1 ≤ p.2} → R) q •
    symmStdElem R q) i j = symmStdElem R p i j
  rw [Matrix.sum_apply]
  simp [Pi.single_apply, Matrix.smul_apply]

/-- Elementary skew-symmetric generator `E_{ij} - E_{ji}` for `i < j`. -/
def skewSymmStdElem (R : Type*) [CommRing R] {n : ℕ}
    (p : {p : Fin n × Fin n // p.1 < p.2}) : Matrix (Fin n) (Fin n) R :=
  Matrix.single p.1.1 p.1.2 1 - Matrix.single p.1.2 p.1.1 1

theorem skewSymmStdElem_mem {R : Type*} [CommRing R] {n : ℕ}
    (p : {p : Fin n × Fin n // p.1 < p.2}) : skewSymmStdElem R p ∈ skewSymmMatrixSubmodule R n := by
  rw [mem_skewSymmMatrixSubmodule_iff, skewSymmStdElem, transpose_sub, transpose_single,
    transpose_single, neg_sub]

private lemma skewSymmStdElem_apply_strictUpper {R : Type*} [CommRing R] {n : ℕ}
    (q p : {p : Fin n × Fin n // p.1 < p.2}) :
    skewSymmStdElem R q p.1.1 p.1.2 = if q = p then 1 else 0 := by
  rw [skewSymmStdElem, Matrix.sub_apply]
  have hsecond : Matrix.single q.1.2 q.1.1 (1 : R) p.1.1 p.1.2 = 0 := by
    have hne : ¬ (q.1.2 = p.1.1 ∧ q.1.1 = p.1.2) := fun ⟨h1, h2⟩ ↦
      asymm q.2 (h1.symm ▸ h2.symm ▸ p.2)
    simp [Matrix.single, hne]
  rw [hsecond, sub_zero]
  split_ifs with hqp
  · subst hqp
    simp [Matrix.single]
  · have hne : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨h1, h2⟩ ↦
      hqp (Subtype.ext (Prod.ext h1 h2))
    simp [Matrix.single, hne]

/-- Over a field `K` with `2 ≠ 0`, `skewSymmMatrixSubmodule K n` is $K$-linearly isomorphic to
strict upper-triangular coordinates. -/
def skewSymmCoordEquiv (K : Type*) [Field K] (n : ℕ) (h2 : (2 : K) ≠ 0) :
    skewSymmMatrixSubmodule K n ≃ₗ[K] ({p : Fin n × Fin n // p.1 < p.2} → K) where
  toFun Y p := Y.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨∑ q : {p : Fin n × Fin n // p.1 < p.2}, c q • skewSymmStdElem K q,
    Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ (c q) (skewSymmStdElem_mem q)⟩
  left_inv Y := by
    have hdiag_zero : ∀ M : Matrix (Fin n) (Fin n) K, M.transpose = -M → ∀ i, M i i = 0 :=
      fun M hM i ↦ by
        have hi := congrFun (congrFun hM i) i
        rw [transpose_apply, Matrix.neg_apply] at hi
        have htwo : (2 : K) * M i i = 0 := by
          rw [two_mul]
          nth_rw 2 [hi]
          exact add_neg_cancel (M i i)
        exact (mul_eq_zero.mp htwo).resolve_left h2
    have hupper : ∀ (i j : Fin n) (hij : i < j),
        (∑ q : {p : Fin n × Fin n // p.1 < p.2},
          Y.1 q.1.1 q.1.2 • skewSymmStdElem K q) i j = Y.1 i j := fun i j hij ↦ by
      let p : {p : Fin n × Fin n // p.1 < p.2} := ⟨(i, j), hij⟩
      change (∑ q, Y.1 q.1.1 q.1.2 • skewSymmStdElem K q) p.1.1 p.1.2 = Y.1 p.1.1 p.1.2
      rw [Matrix.sum_apply]
      simp [Matrix.smul_apply, skewSymmStdElem_apply_strictUpper]
    have hsum_skew : (∑ q : {p : Fin n × Fin n // p.1 < p.2},
        Y.1 q.1.1 q.1.2 • skewSymmStdElem K q).transpose =
        -(∑ q : {p : Fin n × Fin n // p.1 < p.2}, Y.1 q.1.1 q.1.2 • skewSymmStdElem K q) :=
      Submodule.sum_mem (skewSymmMatrixSubmodule K n) fun q _ ↦
        Submodule.smul_mem _ _ (skewSymmStdElem_mem q)
    ext i j
    change (∑ q, Y.1 q.1.1 q.1.2 • skewSymmStdElem K q) i j = Y.1 i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hupper i j hij
    · rw [hdiag_zero _ hsum_skew i, hdiag_zero Y.1 Y.2 i]
    · have h1 := congrFun (congrFun hsum_skew j) i
      have h2' := congrFun (congrFun Y.2 j) i
      rw [transpose_apply, Matrix.neg_apply] at h1 h2'
      rw [h1, hupper j i hji, h2']
  right_inv c := funext fun p ↦ by
    change (∑ q, c q • skewSymmStdElem K q) p.1.1 p.1.2 = c p
    rw [Matrix.sum_apply]
    simp [Matrix.smul_apply, skewSymmStdElem_apply_strictUpper]

/-- Explicit `Module.Basis` of `skewSymmMatrixSubmodule K n` formed by `E_{ij} - E_{ji}`. -/
noncomputable def skewSymmBasis (K : Type*) [Field K] (n : ℕ) (h2 : (2 : K) ≠ 0) :
    Module.Basis {p : Fin n × Fin n // p.1 < p.2} K (skewSymmMatrixSubmodule K n) :=
  (Pi.basisFun K {p : Fin n × Fin n // p.1 < p.2}).map (skewSymmCoordEquiv K n h2).symm

theorem skewSymmBasis_coe_apply (K : Type*) [Field K] {n : ℕ} (h2 : (2 : K) ≠ 0)
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    (skewSymmBasis K n h2 p).1 = skewSymmStdElem K p := by
  rw [skewSymmBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  refine Matrix.ext fun i j ↦ ?_
  change (∑ q, (Pi.single p (1 : K) : {p : Fin n × Fin n // p.1 < p.2} → K) q •
    skewSymmStdElem K q) i j = skewSymmStdElem K p i j
  rw [Matrix.sum_apply]
  simp [Pi.single_apply, Matrix.smul_apply]

/-- Dimension of `symmMatrixSubmodule K n` over any field `K` equals `n * (n + 1) / 2`. -/
theorem finrank_symmMatrixSubmodule (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (symmMatrixSubmodule K n) = n * (n + 1) / 2 := by
  rw [LinearEquiv.finrank_eq (symmCoordEquiv K n), Module.finrank_pi, card_upperTri]

/-- Dimension of `skewSymmMatrixSubmodule K n` over `K` (`2 ≠ 0`) equals `n * (n - 1) / 2`. -/
theorem finrank_skewSymmMatrixSubmodule (K : Type*) [Field K] (n : ℕ) (h2 : (2 : K) ≠ 0) :
    Module.finrank K (skewSymmMatrixSubmodule K n) = n * (n - 1) / 2 := by
  rw [LinearEquiv.finrank_eq (skewSymmCoordEquiv K n h2), Module.finrank_pi, card_strictUpperTri]

end BasesAndDimensions

/-! #### CHT §2.2 Eigenspace Decomposition and `finrank` Dichotomy over Fields -/

section FieldDichotomy

variable {K : Type*} [Field K] {n : ℕ}
theorem finiteDimensional_chtAdjointFixed (J : GL (Fin n) K) :
    FiniteDimensional K (chtAdjointFixed J) := inferInstance

theorem finiteDimensional_chtAdjointNegFixed (J : GL (Fin n) K) :
    FiniteDimensional K (chtAdjointNegFixed J) := inferInstance

/-- Direct-sum splitting $\mathfrak{gl}_n(K) = \mathfrak{g}_J^+ \oplus \mathfrak{g}_J^-$ when
`J.1.transpose = ε • J.1`, `ε ^ 2 = 1`, and `2 ≠ 0`. -/
theorem isCompl_chtAdjointFixed_negFixed (J : GL (Fin n) K) {ε : K} (hJ : J.1.transpose = ε • J.1)
    (hε : ε ^ 2 = 1) (h2 : (2 : K) ≠ 0) : IsCompl (chtAdjointFixed J) (chtAdjointNegFixed J) := by
  refine IsCompl.of_eq ?_ ?_
  · ext X
    simp only [Submodule.mem_inf, Submodule.mem_bot, mem_chtAdjointFixed_iff,
      mem_chtAdjointNegFixed_iff]
    refine ⟨fun ⟨hpos, hneg⟩ ↦ ?_, fun h0 ↦ ?_⟩
    · have htwo : (2 : K) • X = 0 := by
        rw [two_smul]
        nth_rw 2 [hpos.symm.trans hneg]
        exact add_neg_cancel X
      exact (smul_eq_zero.mp htwo).resolve_left h2
    · rw [h0]
      exact ⟨map_zero _, by simp⟩
  · ext X
    simp only [Submodule.mem_top, iff_true]
    let Xpos : Matrix (Fin n) (Fin n) K := (2 : K)⁻¹ • (X + chtAdjointOp J X)
    let Xneg : Matrix (Fin n) (Fin n) K := (2 : K)⁻¹ • (X - chtAdjointOp J X)
    have hpos : Xpos ∈ chtAdjointFixed J := by
      rw [mem_chtAdjointFixed_iff]
      simp only [Xpos, map_smul, map_add, chtAdjointOp_involutive J hJ hε X, add_comm]
    have hneg : Xneg ∈ chtAdjointNegFixed J := by
      rw [mem_chtAdjointNegFixed_iff]
      simp only [Xneg, map_smul, map_sub, chtAdjointOp_involutive J hJ hε X, ← smul_neg, neg_sub]
    have hsum : Xpos + Xneg = X := by
      simp only [Xpos, Xneg, ← smul_add, add_add_sub_cancel, ← two_smul K X, smul_smul,
        inv_mul_cancel₀ h2, one_smul]
    exact hsum ▸ Submodule.add_mem_sup hpos hneg

/-- **CHT §2.2 Lemma 2.2.2 (Orthogonal / Odd-Multiplier Case $\varepsilon = +1$)**:
`Module.finrank K (chtAdjointFixed J) = n * (n - 1) / 2`. -/
theorem finrank_chtAdjointFixed_of_symm (J : GL (Fin n) K) (hJ : J.1.transpose = J.1)
    (h2 : (2 : K) ≠ 0) : Module.finrank K (chtAdjointFixed J) = n * (n - 1) / 2 :=
  (LinearEquiv.finrank_eq (chtAdjointFixedSymmEquiv J hJ)).trans
    (finrank_skewSymmMatrixSubmodule K n h2)

theorem finrank_chtAdjointFixed_of_symm_charZero [CharZero K] (J : GL (Fin n) K)
    (hJ : J.1.transpose = J.1) : Module.finrank K (chtAdjointFixed J) = n * (n - 1) / 2 :=
  finrank_chtAdjointFixed_of_symm J hJ two_ne_zero

theorem finrank_chtAdjointNegFixed_of_symm (J : GL (Fin n) K) (hJ : J.1.transpose = J.1) :
    Module.finrank K (chtAdjointNegFixed J) = n * (n + 1) / 2 :=
  (LinearEquiv.finrank_eq (chtAdjointNegFixedSymmEquiv J hJ)).trans
    (finrank_symmMatrixSubmodule K n)

/-- **CHT §2.2 Lemma 2.2.2 (Symplectic / Even-Multiplier Case $\varepsilon = -1$)**:
`Module.finrank K (chtAdjointFixed J) = n * (n + 1) / 2`. -/
theorem finrank_chtAdjointFixed_of_skew (J : GL (Fin n) K) (hJ : J.1.transpose = -J.1) :
    Module.finrank K (chtAdjointFixed J) = n * (n + 1) / 2 :=
  (LinearEquiv.finrank_eq (chtAdjointFixedSkewEquiv J hJ)).trans
    (finrank_symmMatrixSubmodule K n)

theorem finrank_chtAdjointNegFixed_of_skew (J : GL (Fin n) K) (hJ : J.1.transpose = -J.1)
    (h2 : (2 : K) ≠ 0) : Module.finrank K (chtAdjointNegFixed J) = n * (n - 1) / 2 :=
  (LinearEquiv.finrank_eq (chtAdjointNegFixedSkewEquiv J hJ)).trans
    (finrank_skewSymmMatrixSubmodule K n h2)

theorem finrank_chtAdjointNegFixed_of_skew_charZero [CharZero K] (J : GL (Fin n) K)
    (hJ : J.1.transpose = -J.1) : Module.finrank K (chtAdjointNegFixed J) = n * (n - 1) / 2 :=
  finrank_chtAdjointNegFixed_of_skew J hJ two_ne_zero

/-- **Unified Sign-Parameterized Dimension Dichotomy** (CHT §2.2 Lemma 2.2.2). -/
theorem finrank_chtAdjointFixed_dichotomy (J : GL (Fin n) K) {ε : K}
    (hJ : J.1.transpose = ε • J.1) (h2 : (2 : K) ≠ 0) :
    (ε = 1 → Module.finrank K (chtAdjointFixed J) = n * (n - 1) / 2) ∧
      (ε = -1 → Module.finrank K (chtAdjointFixed J) = n * (n + 1) / 2) := by
  refine ⟨fun hε1 ↦ ?_, fun hεneg ↦ ?_⟩
  · subst hε1
    rw [one_smul] at hJ
    exact finrank_chtAdjointFixed_of_symm J hJ h2
  · subst hεneg
    rw [neg_one_smul] at hJ
    exact finrank_chtAdjointFixed_of_skew J hJ

/-- **Local Euler-Characteristic Tangent Shift** (CHT §2.2): symplectic vs symmetric pairings shift
`Module.finrank K (chtAdjointFixed J)` upward by `n`. -/
theorem chtAdjointFixed_finrank_shift (J_symm J_skew : GL (Fin n) K)
    (hsymm : J_symm.1.transpose = J_symm.1) (hskew : J_skew.1.transpose = -J_skew.1)
    (h2 : (2 : K) ≠ 0) :
    Module.finrank K (chtAdjointFixed J_skew) = Module.finrank K (chtAdjointFixed J_symm) + n ∧
      Module.finrank K (chtAdjointFixed J_skew) -
        Module.finrank K (chtAdjointFixed J_symm) = n := by
  rw [finrank_chtAdjointFixed_of_skew J_skew hskew,
    finrank_chtAdjointFixed_of_symm J_symm hsymm h2, half_mul_succ_eq_half_mul_pred_add n]
  exact ⟨rfl, Nat.add_sub_cancel_left _ _⟩

end FieldDichotomy

end AdjointLieDichotomy

/-! ### 5. Concrete Polarized Pairings ($n = 1, 2, 3$) and Sharpness -/

section ConcreteAndSharpness

private lemma matrix_fin_two_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    exacts [h00, h01]
  · fin_cases j
    exacts [h10, h11]

/-- Inversion automorphism $u \mapsto u^{-1}$ on the abelian unit group `Rˣ`. -/
def unitInvAut (R : Type*) [CommRing R] : MulAut Rˣ where
  toFun u := u⁻¹
  invFun u := u⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' u v := by rw [mul_comm, _root_.mul_inv_rev]

/-- One-dimensional scalar representation `Rˣ →* GL_1(R)`. -/
def torusRepOne (R : Type*) [CommRing R] : Rˣ →* GL (Fin 1) R := GeneralLinearGroup.scalar (Fin 1)

theorem isPolarizedPairing_torusOne (R : Type*) [CommRing R] :
    IsPolarizedPairing (unitInvAut R) (torusRepOne R) (1 : Rˣ →* Rˣ) (1 : GL (Fin 1) R) :=
  fun u ↦ Matrix.ext fun i j ↦ by
    fin_cases i
    fin_cases j
    simp [torusRepOne, unitInvAut, GeneralLinearGroup.coe_scalar]

theorem isPolarizedPairing_torusOne_rat :
    IsPolarizedPairing (unitInvAut ℚ) (torusRepOne ℚ) (1 : ℚˣ →* ℚˣ) (1 : GL (Fin 1) ℚ) :=
  isPolarizedPairing_torusOne ℚ

theorem isPolarizedPairing_torusOne_complex :
    IsPolarizedPairing (unitInvAut ℂ) (torusRepOne ℂ) (1 : ℂˣ →* ℂˣ) (1 : GL (Fin 1) ℂ) :=
  isPolarizedPairing_torusOne ℂ

theorem finrank_chtAdjointFixed_one_rat :
    Module.finrank ℚ (chtAdjointFixed (1 : GL (Fin 1) ℚ)) = 0 :=
  finrank_chtAdjointFixed_of_symm_charZero 1 transpose_one

theorem finrank_chtAdjointFixed_one_complex :
    Module.finrank ℂ (chtAdjointFixed (1 : GL (Fin 1) ℂ)) = 0 :=
  finrank_chtAdjointFixed_of_symm_charZero 1 transpose_one

/-- Standard $2 \times 2$ symplectic matrix $J_2 \in \mathrm{GL}_2(R)$. -/
def stdSymplecticTwo (R : Type*) [CommRing R] : GL (Fin 2) R where
  val := Matrix.of ![![0, 1], ![-1, 0]]
  inv := Matrix.of ![![0, -1], ![1, 0]]
  val_inv := Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := Matrix.ext fun i j ↦ by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem stdSymplecticTwo_transpose (R : Type*) [CommRing R] :
    (stdSymplecticTwo R).1.transpose = -(stdSymplecticTwo R).1 :=
  matrix_fin_two_ext (by simp [stdSymplecticTwo]) (by simp [stdSymplecticTwo])
    (by simp [stdSymplecticTwo]) (by simp [stdSymplecticTwo])

theorem isSkewSymmBilin_stdSymplecticTwo_rat :
    IsSkewSymmBilin (gramBilinForm (stdSymplecticTwo ℚ).1) :=
  (isSkewSymmBilin_gramBilinForm_iff (stdSymplecticTwo ℚ).1).mpr (stdSymplecticTwo_transpose ℚ)

theorem isSkewSymmBilin_stdSymplecticTwo_complex :
    IsSkewSymmBilin (gramBilinForm (stdSymplecticTwo ℂ).1) :=
  (isSkewSymmBilin_gramBilinForm_iff (stdSymplecticTwo ℂ).1).mpr (stdSymplecticTwo_transpose ℂ)

/-- Symplectic identity $A^T J_2 A = (\det A) J_2$ on $\mathrm{GL}_2(R)$. -/
theorem isPolarizedPairing_stdSymplecticTwo (R : Type*) [CommRing R] :
    IsPolarizedPairing (MulEquiv.refl (GL (Fin 2) R)) (MonoidHom.id (GL (Fin 2) R))
      GeneralLinearGroup.det (stdSymplecticTwo R) := fun g ↦ by
  have hdet : (GeneralLinearGroup.det g : R) = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 :=
    Matrix.det_fin_two g.1
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_
  all_goals simp [stdSymplecticTwo, Matrix.mul_apply, Fin.sum_univ_two, hdet]
  all_goals ring

theorem isPolarizedPairing_stdSymplecticTwo_rat :
    IsPolarizedPairing (MulEquiv.refl (GL (Fin 2) ℚ)) (MonoidHom.id (GL (Fin 2) ℚ))
      GeneralLinearGroup.det (stdSymplecticTwo ℚ) := isPolarizedPairing_stdSymplecticTwo ℚ

theorem isPolarizedPairing_stdSymplecticTwo_complex :
    IsPolarizedPairing (MulEquiv.refl (GL (Fin 2) ℂ)) (MonoidHom.id (GL (Fin 2) ℂ))
      GeneralLinearGroup.det (stdSymplecticTwo ℂ) := isPolarizedPairing_stdSymplecticTwo ℂ

theorem diagTraceless_mem_chtAdjointFixed_stdSymplecticTwo (R : Type*) [CommRing R] :
    (Matrix.of ![![(1 : R), 0], ![0, -1]] : Matrix (Fin 2) (Fin 2) R) ∈
      chtAdjointFixed (stdSymplecticTwo R) := by
  have hsq : (-1 : R) ^ 2 = 1 := by ring
  rw [mem_chtAdjointFixed_iff, chtAdjointOp_eq_self_iff_mul_transpose (stdSymplecticTwo R)
    ((stdSymplecticTwo_transpose R).trans (neg_one_smul R _).symm) hsq, neg_one_smul, neg_neg]
  refine matrix_fin_two_ext ?_ ?_ ?_ ?_
  all_goals simp [stdSymplecticTwo, Matrix.mul_apply, Fin.sum_univ_two]

theorem diagTraceless_mem_chtAdjointFixed_stdSymplecticTwo_rat :
    (Matrix.of ![![(1 : ℚ), 0], ![0, -1]] : Matrix (Fin 2) (Fin 2) ℚ) ∈
      chtAdjointFixed (stdSymplecticTwo ℚ) := diagTraceless_mem_chtAdjointFixed_stdSymplecticTwo ℚ

theorem diagTraceless_mem_chtAdjointFixed_stdSymplecticTwo_complex :
    (Matrix.of ![![(1 : ℂ), 0], ![0, -1]] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      chtAdjointFixed (stdSymplecticTwo ℂ) := diagTraceless_mem_chtAdjointFixed_stdSymplecticTwo ℂ

theorem one_mem_chtAdjointNegFixed_stdSymplecticTwo_rat :
    (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ chtAdjointNegFixed (stdSymplecticTwo ℚ) := by
  rw [mem_chtAdjointNegFixed_iff, chtAdjointOp_apply, transpose_one, Matrix.mul_one, Units.mul_inv]

theorem one_mem_chtAdjointNegFixed_stdSymplecticTwo_complex :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ chtAdjointNegFixed (stdSymplecticTwo ℂ) := by
  rw [mem_chtAdjointNegFixed_iff, chtAdjointOp_apply, transpose_one, Matrix.mul_one, Units.mul_inv]

theorem offDiagSymm_mem_symmMatrixSubmodule :
    (Matrix.of ![![(0 : ℚ), 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℚ) ∈ symmMatrixSubmodule ℚ 2 ∧
      (Matrix.of ![![(0 : ℂ), 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℂ) ∈ symmMatrixSubmodule ℂ 2 :=
  ⟨matrix_fin_two_ext rfl rfl rfl rfl, matrix_fin_two_ext rfl rfl rfl rfl⟩

theorem stdSymplectic_mem_skewSymmMatrixSubmodule :
    (stdSymplecticTwo ℚ).1 ∈ skewSymmMatrixSubmodule ℚ 2 ∧
      (stdSymplecticTwo ℂ).1 ∈ skewSymmMatrixSubmodule ℂ 2 :=
  ⟨stdSymplecticTwo_transpose ℚ, stdSymplecticTwo_transpose ℂ⟩

theorem finrank_chtAdjointFixed_two_rat :
    Module.finrank ℚ (chtAdjointFixed (stdSymplecticTwo ℚ)) = 3 ∧
      Module.finrank ℚ (chtAdjointFixed (1 : GL (Fin 2) ℚ)) = 1 :=
  ⟨finrank_chtAdjointFixed_of_skew (stdSymplecticTwo ℚ) (stdSymplecticTwo_transpose ℚ),
    finrank_chtAdjointFixed_of_symm_charZero 1 transpose_one⟩

theorem finrank_chtAdjointFixed_two_complex :
    Module.finrank ℂ (chtAdjointFixed (stdSymplecticTwo ℂ)) = 3 ∧
      Module.finrank ℂ (chtAdjointFixed (1 : GL (Fin 2) ℂ)) = 1 :=
  ⟨finrank_chtAdjointFixed_of_skew (stdSymplecticTwo ℂ) (stdSymplecticTwo_transpose ℂ),
    finrank_chtAdjointFixed_of_symm_charZero 1 transpose_one⟩

/-- Left permutation matrix `P_σ` in `Matrix (Fin 3) (Fin 3) R`. -/
def permMatrixThree (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ if σ j = i then 1 else 0

theorem permMatrixThree_one (R : Type*) [CommRing R] : permMatrixThree R 1 = 1 :=
  Matrix.ext fun i j ↦ by simp [permMatrixThree, Matrix.one_apply, eq_comm]

theorem permMatrixThree_mul (R : Type*) [CommRing R] (σ₁ σ₂ : Equiv.Perm (Fin 3)) :
    permMatrixThree R (σ₁ * σ₂) = permMatrixThree R σ₁ * permMatrixThree R σ₂ := by
  ext i k
  simp only [permMatrixThree, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ (σ₂ k)]
  simp only [Finset.mem_univ, ↓reduceIte, Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases h : σ₁ (σ₂ k) = i
  · simp [h]
  · simp [h]

theorem permMatrixThree_transpose (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin 3)) :
    (permMatrixThree R σ).transpose = permMatrixThree R σ⁻¹ := by
  ext i j
  simp only [permMatrixThree, transpose_apply, Matrix.of_apply]
  have heq : (σ i = j) ↔ (σ⁻¹ j = i) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · subst h
      simp
    · subst h
      simp
  simp [heq]

/-- Permutation representation `Equiv.Perm (Fin 3) →* GL_3(R)` of $S_3$. -/
def permRepThree (R : Type*) [CommRing R] : Equiv.Perm (Fin 3) →* GL (Fin 3) R where
  toFun σ :=
    { val := permMatrixThree R σ
      inv := permMatrixThree R σ⁻¹
      val_inv := by rw [← permMatrixThree_mul, mul_inv_cancel, permMatrixThree_one]
      inv_val := by rw [← permMatrixThree_mul, inv_mul_cancel, permMatrixThree_one] }
  map_one' := Units.ext (permMatrixThree_one R)
  map_mul' σ₁ σ₂ := Units.ext (permMatrixThree_mul R σ₁ σ₂)

/-- Outer-coordinate swap conjugation $\sigma \mapsto (0\; 2) \sigma (0\; 2)^{-1}$ on $S_3$. -/
def swapZeroTwoAut : MulAut (Equiv.Perm (Fin 3)) := MulAut.conj (Equiv.swap (0 : Fin 3) 2)

/-- Symmetric anti-diagonal pairing matrix $C_3 \in \mathrm{GL}_3(R)$. -/
def antiDiagThree (R : Type*) [CommRing R] : GL (Fin 3) R :=
  permRepThree R (Equiv.swap (0 : Fin 3) 2)

theorem antiDiagThree_transpose (R : Type*) [CommRing R] :
    (antiDiagThree R).1.transpose = (antiDiagThree R).1 := by
  change (permMatrixThree R (Equiv.swap (0 : Fin 3) 2)).transpose =
    permMatrixThree R (Equiv.swap (0 : Fin 3) 2)
  rw [permMatrixThree_transpose, Equiv.swap_inv]

/-- Non-abelian $S_3$ polarization theorem ($n = 3$) with respect to `antiDiagThree R`. -/
theorem isPolarizedPairing_permThree (R : Type*) [CommRing R] :
    IsPolarizedPairing swapZeroTwoAut (permRepThree R) (1 : Equiv.Perm (Fin 3) →* Rˣ)
      (antiDiagThree R) := fun σ ↦ by
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  change (permMatrixThree R σ).transpose * permMatrixThree R c *
      permMatrixThree R (c * σ * c⁻¹) = (1 : R) • permMatrixThree R c
  rw [one_smul, permMatrixThree_transpose, ← permMatrixThree_mul, ← permMatrixThree_mul]
  congr 1
  calc σ⁻¹ * c * (c * σ * c⁻¹) = σ⁻¹ * (c * c) * σ * c := by
        simp only [c, Equiv.swap_inv, mul_assoc]
    _ = (σ⁻¹ * σ) * c := by simp only [c, Equiv.swap_mul_self, mul_one, mul_assoc]
    _ = c := by rw [inv_mul_cancel, one_mul]

theorem isPolarizedPairing_permThree_rat :
    IsPolarizedPairing swapZeroTwoAut (permRepThree ℚ) (1 : Equiv.Perm (Fin 3) →* ℚˣ)
      (antiDiagThree ℚ) := isPolarizedPairing_permThree ℚ

theorem isPolarizedPairing_permThree_complex :
    IsPolarizedPairing swapZeroTwoAut (permRepThree ℂ) (1 : Equiv.Perm (Fin 3) →* ℂˣ)
      (antiDiagThree ℂ) := isPolarizedPairing_permThree ℂ

theorem finrank_chtAdjointFixed_antiDiagThree :
    Module.finrank ℚ (chtAdjointFixed (antiDiagThree ℚ)) = 3 ∧
      Module.finrank ℂ (chtAdjointFixed (antiDiagThree ℂ)) = 3 :=
  ⟨finrank_chtAdjointFixed_of_symm_charZero (antiDiagThree ℚ) (antiDiagThree_transpose ℚ),
    finrank_chtAdjointFixed_of_symm_charZero (antiDiagThree ℂ) (antiDiagThree_transpose ℂ)⟩

/-- **Sign-Dichotomy Sharpness**: for `0 < n` and `2 ≠ 0`, symmetric vs skew-symmetric fixed
subspaces have strictly unequal `finrank`. -/
theorem finrank_symm_lt_finrank_skew_of_pos {K : Type*} [Field K] {n : ℕ} (hn : 0 < n)
    (h2 : (2 : K) ≠ 0) (J_symm J_skew : GL (Fin n) K) (hsymm : J_symm.1.transpose = J_symm.1)
    (hskew : J_skew.1.transpose = -J_skew.1) :
    Module.finrank K (chtAdjointFixed J_symm) < Module.finrank K (chtAdjointFixed J_skew) ∧
      Module.finrank K (chtAdjointFixed J_symm) ≠ Module.finrank K (chtAdjointFixed J_skew) := by
  rw [(chtAdjointFixed_finrank_shift J_symm J_skew hsymm hskew h2).1]
  exact ⟨Nat.lt_add_of_pos_right hn, Nat.ne_of_lt (Nat.lt_add_of_pos_right hn)⟩

theorem finrank_chtAdjointFixed_two_rat_ne :
    Module.finrank ℚ (chtAdjointFixed (1 : GL (Fin 2) ℚ)) ≠
      Module.finrank ℚ (chtAdjointFixed (stdSymplecticTwo ℚ)) := by
  rw [finrank_chtAdjointFixed_two_rat.2, finrank_chtAdjointFixed_two_rat.1]
  decide

/-- **Degenerate Zero-Form Triviality**: `M = 0` satisfies the bilinear equivariance identity for
any two unrelated representations `ρ₁, ρ₂` and character `μ`. -/
theorem zero_form_bilin_equivariant {Δ R : Type*} [Group Δ] [CommRing R] {n : ℕ}
    (τ : MulAut Δ) (ρ₁ ρ₂ : Δ →* GL (Fin n) R) (μ : Δ →* Rˣ) : ∀ (δ : Δ) (u v : Fin n → R),
      gramBilinForm (0 : Matrix (Fin n) (Fin n) R) ((ρ₁ δ).1 *ᵥ u) ((ρ₂ (τ δ)).1 *ᵥ v) =
        (μ δ : R) * gramBilinForm 0 u v := fun _ _ _ ↦ by simp

/-- **Nondegeneracy Sharpness (`not_isom_of_zero_form`)**: without `M ∈ GL_n(R)`, there exists
`ρ : Multiplicative ℤ →* GL_1(ℚ)` such that `M = 0` satisfies the bilinear identity, its Riesz map
fails to be bijective, and `twistRep (MulEquiv.refl _) ρ` is not conjugate to
`contragredientTwistRep ρ 1`. -/
theorem not_isom_of_zero_form : ∃ ρ : Multiplicative ℤ →* GL (Fin 1) ℚ,
      (∀ (δ : Multiplicative ℤ) (u v : Fin 1 → ℚ),
        gramBilinForm (0 : Matrix (Fin 1) (Fin 1) ℚ)
            ((ρ δ).1 *ᵥ u) ((ρ (MulEquiv.refl _ δ)).1 *ᵥ v) =
          ((1 : Multiplicative ℤ →* ℚˣ) δ : ℚ) * gramBilinForm 0 u v) ∧
      ¬ Function.Bijective (gramBilinForm (0 : Matrix (Fin 1) (Fin 1) ℚ)).flip ∧
      ¬ ∃ P : GL (Fin 1) ℚ,
          twistRep (MulEquiv.refl _) ρ = conjRep P (contragredientTwistRep ρ 1) := by
  let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  let ρ : Multiplicative ℤ →* GL (Fin 1) ℚ :=
    (GeneralLinearGroup.scalar (Fin 1)).comp (zpowersHom ℚˣ u2)
  refine ⟨ρ, zero_form_bilin_equivariant (MulEquiv.refl _) ρ ρ 1, fun hbij ↦ ?_, ?_⟩
  · have hv : (fun _ : Fin 1 ↦ (1 : ℚ)) ≠ 0 := fun h0 ↦ by
      have h00 := congrFun h0 0
      norm_num at h00
    exact hv (hbij.1 (by simp))
  · rintro ⟨P, hconj⟩
    let γ : Multiplicative ℤ := Multiplicative.ofAdd 1
    have hγ := congrArg (fun f : Multiplicative ℤ →* GL (Fin 1) ℚ ↦
      (GeneralLinearGroup.det (f γ) : ℚ)) hconj
    change (GeneralLinearGroup.det (ρ γ) : ℚ) =
      (GeneralLinearGroup.det (P * contragredientTwistRep ρ 1 γ * P⁻¹) : ℚ) at hγ
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul,
      contragredientTwistRep_apply, MonoidHom.one_apply, map_mul, det_glTranspose, map_inv] at hγ
    simp only [GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one, one_mul] at hγ
    have hργ : GeneralLinearGroup.det (ρ γ) = u2 := by simp [ρ, γ, zpowersHom]
    rw [hργ] at hγ
    change (2 : ℚ) = (2 : ℚ)⁻¹ at hγ
    norm_num at hγ

end ConcreteAndSharpness

end GaloisRepresentations.DisconnectedPolarizedGroup.ConjugateDualPairing

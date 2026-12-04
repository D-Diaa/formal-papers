module

public import PaperLib.NumberTheory.ModularForms.UnitaryTubeParabolic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Unitary Tube Domains and Shimura Automorphy Factors

This module develops the general $(r, s) = (s + t, s)$ unitary tube (Siegel-ball) symmetric domain
$\mathfrak{D}_{r,s}(\gamma_0)$, fractional-linear group actions of $\mathrm{GU}(S_{\gamma_0})$,
Shimura's canonical automorphy factors $(\lambda, \mu, J)$, positivity preservation, cocycle laws,
the determinant identity $\det(\alpha) \det \lambda(\alpha, Z) = \det \mu(\alpha, Z)$, and
equivariance of the split subdomain embedding $\jmath : \mathfrak{D}_{s,s} \hookrightarrow
\mathfrak{D}_{s+t,s}$.

## Main declarations

* `UnitarySimilitude.tubeTau`, `UnitarySimilitude.tubeW`, `UnitarySimilitude.tubePoint`: block
  coordinates $(\tau, w)$ of $Z \in M_{(s \oplus t) \times s}(\mathbb{C})$.
* `UnitarySimilitude.tubeKernel`, `UnitarySimilitude.IsInUnitaryTubeDomain`,
  `UnitarySimilitude.tubeOrigin`: Hermitian positivity matrix
  $\eta_{\gamma_0}(Z) = i(\tau^{\mathrm{H}} - \tau - w^{\mathrm{H}} \gamma_0^{-1} w)$, the unitary
  tube domain $\mathfrak{D}_{r,s}(\gamma_0)$, and its canonical origin $\mathbf{i} = (i I_s, 0)$.
* `UnitarySimilitude.tubeMu`, `UnitarySimilitude.tubeAct`, `UnitarySimilitude.tubeLambda`,
  `UnitarySimilitude.tubeAutomorphy`: fractional-linear action $\alpha \cdot Z$, automorphy factors
  $\lambda(\alpha, Z)$, $\mu(\alpha, Z)$, and $J(\alpha, Z) = (\lambda(\alpha, Z), \mu(\alpha, Z))$.
* `UnitarySimilitude.isUnit_tubeMu`, `UnitarySimilitude.isInUnitaryTubeDomain_tubeAct`,
  `UnitarySimilitude.tubeAct_mul`, `UnitarySimilitude.tubeMu_mul`,
  `UnitarySimilitude.tubeLambda_mul`, `UnitarySimilitude.det_mul_det_tubeLambda_eq_det_tubeMu`:
  invertibility of $\mu(\alpha, Z)$, positivity preservation, cocycle laws, and Shimura's
  determinant identity on $\mathrm{U}(S_{\gamma_0})$.
* `UnitarySimilitude.tubeSubdomainEmbed`, `UnitarySimilitude.tubeAct_tubeSubdomainEmbed`,
  `UnitarySimilitude.tubeAutomorphy_tubeSubdomainEmbed`: equivariance of the subdomain embedding
  $\jmath(\tau) = (\tau, 0)$ under `tubeSplitEmbedMat`.
-/

public section

open Matrix
open scoped ComplexOrder

namespace UnitarySimilitude

/-! ### Coordinates, Positivity Kernel $\eta_{\gamma_0}(Z)$, and Origin $\mathbf{i}$ -/

/-- Top $s \times s$ block $\tau$ of $Z = \begin{bmatrix} \tau \\ w \end{bmatrix} \in
M_{(s \oplus t) \times s}(\mathbb{C})$. -/
def tubeTau {s t : Type*} (Z : Matrix (s ⊕ t) s ℂ) : Matrix s s ℂ :=
  Z.submatrix Sum.inl id

/-- Bottom $t \times s$ block $w$ of $Z = \begin{bmatrix} \tau \\ w \end{bmatrix} \in
M_{(s \oplus t) \times s}(\mathbb{C})$. -/
def tubeW {s t : Type*} (Z : Matrix (s ⊕ t) s ℂ) : Matrix t s ℂ :=
  Z.submatrix Sum.inr id

/-- Assembles $(\tau, w) \in M_s(\mathbb{C}) \times M_{t \times s}(\mathbb{C})$ into a block column
matrix $Z = \begin{bmatrix} \tau \\ w \end{bmatrix} \in M_{(s \oplus t) \times s}(\mathbb{C})$. -/
def tubePoint {s t : Type*} (τ : Matrix s s ℂ) (w : Matrix t s ℂ) : Matrix (s ⊕ t) s ℂ :=
  tubeCol τ w

theorem tubePoint_def {s t : Type*} (τ : Matrix s s ℂ) (w : Matrix t s ℂ) :
    tubePoint τ w = tubeCol τ w := by
  rfl

@[simp]
theorem tubeTau_tubePoint {s t : Type*} (τ : Matrix s s ℂ) (w : Matrix t s ℂ) :
    tubeTau (tubePoint τ w) = τ := by
  rw [tubeTau, tubePoint_def]
  ext i j; simp

@[simp]
theorem tubeW_tubePoint {s t : Type*} (τ : Matrix s s ℂ) (w : Matrix t s ℂ) :
    tubeW (tubePoint τ w) = w := by
  rw [tubeW, tubePoint_def]
  ext i j; simp

@[simp]
theorem tubePoint_tubeTau_tubeW {s t : Type*} (Z : Matrix (s ⊕ t) s ℂ) :
    tubePoint (tubeTau Z) (tubeW Z) = Z := by
  rw [tubePoint_def, tubeTau, tubeW]
  exact tubeCol_submatrix Z

/-- The Hermitian positivity kernel
$\eta_{\gamma_0}(Z) = i\bigl(\tau^{\mathrm{H}} - \tau - w^{\mathrm{H}} \gamma_0^{-1} w\bigr)
  \in M_s(\mathbb{C})$. -/
noncomputable def tubeKernel {s t : Type*} [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ)
    (Z : Matrix (s ⊕ t) s ℂ) : Matrix s s ℂ :=
  Complex.I • ((tubeTau Z)ᴴ - tubeTau Z -
    (tubeW Z)ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * tubeW Z)

theorem tubeKernel_def {s t : Type*} [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ)
    (Z : Matrix (s ⊕ t) s ℂ) :
    tubeKernel γ₀ Z =
      Complex.I • ((tubeTau Z)ᴴ - tubeTau Z -
        (tubeW Z)ᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * tubeW Z) := by
  rfl

@[simp]
theorem tubeKernel_tubePoint {s t : Type*} [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ)
    (τ : Matrix s s ℂ) (w : Matrix t s ℂ) :
    tubeKernel γ₀ (tubePoint τ w) =
      Complex.I • (τᴴ - τ - wᴴ * ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * w) := by
  rw [tubeKernel_def, tubeTau_tubePoint, tubeW_tubePoint]

/-- Membership predicate for the unitary tube domain $\mathfrak{D}_{r,s}(\gamma_0)$:
$\eta_{\gamma_0}(Z)$ is Hermitian positive definite. -/
def IsInUnitaryTubeDomain {s t : Type*} [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ)
    (Z : Matrix (s ⊕ t) s ℂ) : Prop :=
  (tubeKernel γ₀ Z).PosDef

theorem isInUnitaryTubeDomain_def {s t : Type*} [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ)
    (Z : Matrix (s ⊕ t) s ℂ) :
    IsInUnitaryTubeDomain γ₀ Z ↔ (tubeKernel γ₀ Z).PosDef := by
  exact Iff.rfl

@[simp]
theorem isInUnitaryTubeDomain_iff {s t : Type*} [Fintype t] [DecidableEq t] {γ₀ : GL t ℂ}
    {Z : Matrix (s ⊕ t) s ℂ} :
    IsInUnitaryTubeDomain γ₀ Z ↔ (tubeKernel γ₀ Z).PosDef := by
  exact Iff.rfl

/-- Canonical origin $\mathbf{i} = \begin{bmatrix} i I_s \\ 0 \end{bmatrix}$ of the unitary tube
domain $\mathfrak{D}_{r,s}(\gamma_0)$. -/
def tubeOrigin (s t : Type*) [DecidableEq s] : Matrix (s ⊕ t) s ℂ :=
  tubePoint (Complex.I • (1 : Matrix s s ℂ)) 0

@[simp]
theorem tubeKernel_tubeOrigin {s t : Type*} [DecidableEq s] [Fintype t] [DecidableEq t]
    (γ₀ : GL t ℂ) :
    tubeKernel γ₀ (tubeOrigin s t) = (2 : Matrix s s ℂ) := by
  rw [tubeOrigin, tubeKernel_tubePoint, show (2 : Matrix s s ℂ) = 1 + 1 by norm_num]
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
    Matrix.conjTranspose_one, neg_smul, Matrix.conjTranspose_zero, Matrix.zero_mul, sub_zero]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq,
      Matrix.add_apply, smul_eq_mul]
    linear_combination -2 * Complex.I_mul_I
  · simp [hij]

/-- The origin $\mathbf{i} = (i I_s, 0)$ lies in $\mathfrak{D}_{r,s}(\gamma_0)$ unconditionally. -/
theorem isInUnitaryTubeDomain_tubeOrigin {s t : Type*} [DecidableEq s]
    [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ) :
    IsInUnitaryTubeDomain γ₀ (tubeOrigin s t) := by
  rw [isInUnitaryTubeDomain_iff, tubeKernel_tubeOrigin]
  exact Matrix.PosDef.ofNat 2

/-- Subdomain inclusion $\jmath : M_s(\mathbb{C}) \hookrightarrow
M_{(s \oplus t) \times s}(\mathbb{C})$ sending $\tau \mapsto \begin{bmatrix} \tau \\ 0
\end{bmatrix}$. -/
def tubeSubdomainEmbed (t : Type*) {s : Type*} (τ : Matrix s s ℂ) : Matrix (s ⊕ t) s ℂ :=
  tubePoint τ 0

@[simp]
theorem tubeKernel_tubeSubdomainEmbed {s t : Type*} [Fintype t] [DecidableEq t]
    (γ₀ : GL t ℂ) (τ : Matrix s s ℂ) :
    tubeKernel γ₀ (tubeSubdomainEmbed t τ) = Complex.I • (τᴴ - τ) := by
  simp [tubeSubdomainEmbed]

/-! ### Shimura Frame Matrices $B_+(Z)$, $B_-(\gamma_0, Z)$, and $\tilde{B}(\gamma_0, Z)$ -/

/-- Homogeneous column lift $B_+(Z) = \begin{bmatrix} \tau \\ w \\ I_s \end{bmatrix} \in
M_{((s \oplus t) \oplus s) \times s}(\mathbb{C})$. -/
def tubeBPlus {s t : Type*} [DecidableEq s] (Z : Matrix (s ⊕ t) s ℂ) :
    Matrix ((s ⊕ t) ⊕ s) s ℂ :=
  tubeCol Z (1 : Matrix s s ℂ)

/-- Complementary column frame
$B_-(\gamma_0, Z) = \begin{bmatrix} \tau^{\mathrm{H}} & w^{\mathrm{H}} \\ 0 & -\gamma_0 \\ I_s & 0
\end{bmatrix} \in M_{((s \oplus t) \oplus s) \times (s \oplus t)}(\mathbb{C})$. -/
def tubeBMinus {s t : Type*} [DecidableEq s] (γ₀ : Matrix t t ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    Matrix ((s ⊕ t) ⊕ s) (s ⊕ t) ℂ :=
  tubeCol
    (Matrix.fromBlocks (tubeTau Z)ᴴ (tubeW Z)ᴴ 0 (-γ₀))
    (tubeRow (1 : Matrix s s ℂ) (0 : Matrix s t ℂ))

/-- Full Shimura frame matrix
$\tilde{B}(\gamma_0, Z) = \begin{bmatrix} B_-(\gamma_0, Z) & B_+(Z) \end{bmatrix}
  \in M_{(s \oplus t) \oplus s}(\mathbb{C})$. -/
def tubeBMatrix {s t : Type*} [DecidableEq s] (γ₀ : Matrix t t ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (tubeTau Z)ᴴ (tubeW Z)ᴴ 0 (-γ₀))
    Z
    (tubeTopIncl s t ℂ)ᴴ
    (1 : Matrix s s ℂ)

private lemma conjTranspose_tubeBPlus_mul_skewTubeFormInv_mul_tubeBPlus
    {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (γ₀ : GL t ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    (tubeBPlus Z)ᴴ * (Complex.I • skewTubeFormInv s γ₀) * tubeBPlus Z = tubeKernel γ₀ Z := by
  have hZ : Z = tubeCol (tubeTau Z) (tubeW Z) := (tubePoint_tubeTau_tubeW Z).symm
  rw [tubeBPlus, skewTubeFormInv_def, tubeTopIncl_conjTranspose, tubeTopIncl_def,
    tubeCol_conjTranspose, Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.smul_mul]
  conv_lhs =>
    rw [hZ]
  simp only [tubeCol_conjTranspose, tubeRow_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add,
    tubeRow_neg, tubeRow_add, neg_zero, tubeRow_mul_tubeCol, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, tubeKernel_def]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_assoc]
  ring

private lemma conjTranspose_tubeBPlus_mul_skewTubeFormInv_mul_tubeBMinus
    {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (γ₀ : GL t ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    (tubeBPlus Z)ᴴ * skewTubeFormInv s γ₀ * tubeBMinus (γ₀ : Matrix t t ℂ) Z = 0 := by
  have hZ : Z = tubeCol (tubeTau Z) (tubeW Z) := (tubePoint_tubeTau_tubeW Z).symm
  rw [tubeBPlus, tubeBMinus, skewTubeFormInv_def, tubeTopIncl_conjTranspose, tubeTopIncl_def]
  conv_lhs =>
    arg 1; arg 1; arg 1; rw [hZ]
  simp only [tubeCol_conjTranspose, Matrix.conjTranspose_one, tubeRow_mul_fromBlocks,
    tubeRow_mul_tubeCol, tubeRow_neg, tubeRow_add, Matrix.mul_zero, add_zero, zero_add,
    neg_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg]
  simp [mul_tubeRow, Matrix.mul_assoc]

/-! ### Fractional-Linear Action and Automorphy Factors $(\lambda, \mu, J)$ -/

/-- Second Shimura automorphy factor $\mu(\alpha, Z) = C Z + D \in M_s(\mathbb{C})$. -/
def tubeMu {s t : Type*} [Fintype s] [Fintype t]
    (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    Matrix s s ℂ :=
  α.toBlocks₂₁ * Z + α.toBlocks₂₂

theorem tubeMu_def {s t : Type*} [Fintype s] [Fintype t]
    (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    tubeMu α Z = α.toBlocks₂₁ * Z + α.toBlocks₂₂ := by
  rfl

@[simp]
theorem tubeMu_one {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (Z : Matrix (s ⊕ t) s ℂ) :
    tubeMu (1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) Z = 1 := by
  rw [tubeMu_def, ← Matrix.fromBlocks_one (l := s ⊕ t) (m := s)]
  simp only [Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, Matrix.zero_mul, zero_add]

/-- Fractional-linear action
$\alpha \cdot Z = (A Z + B)(C Z + D)^{-1} \in M_{(s \oplus t) \times s}(\mathbb{C})$. -/
noncomputable def tubeAct {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t]
    (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    Matrix (s ⊕ t) s ℂ :=
  (α.toBlocks₁₁ * Z + α.toBlocks₁₂) * (tubeMu α Z)⁻¹

theorem tubeAct_def {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t]
    (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    tubeAct α Z = (α.toBlocks₁₁ * Z + α.toBlocks₁₂) * (tubeMu α Z)⁻¹ := by
  rfl

@[simp]
theorem tubeAct_one {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (Z : Matrix (s ⊕ t) s ℂ) :
    tubeAct (1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) Z = Z := by
  rw [tubeAct_def, tubeMu_one, inv_one, Matrix.mul_one,
    ← Matrix.fromBlocks_one (l := s ⊕ t) (m := s)]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂, Matrix.one_mul, add_zero]

private lemma matrix_inv_mul_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma matrix_mul_inv_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma det_ne_zero_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : IsUnit M) : M.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero

private lemma mul_tubeBPlus {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t]
    (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    α * tubeBPlus Z = tubeCol (α.toBlocks₁₁ * Z + α.toBlocks₁₂) (tubeMu α Z) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks α]
  rw [tubeBPlus, fromBlocks_mul_tubeCol, Matrix.mul_one, Matrix.mul_one, ← tubeMu_def]

private lemma mul_tubeBPlus_eq_tubeBPlus_mul_tubeMu
    {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t]
    {α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ} {Z : Matrix (s ⊕ t) s ℂ}
    (hμ : IsUnit (tubeMu α Z)) :
    α * tubeBPlus Z = tubeBPlus (tubeAct α Z) * tubeMu α Z := by
  have hinv_mul : (tubeMu α Z)⁻¹ * tubeMu α Z = 1 := matrix_inv_mul_of_isUnit hμ
  rw [mul_tubeBPlus, tubeBPlus, tubeCol_mul, Matrix.one_mul, tubeAct_def, Matrix.mul_assoc,
    hinv_mul, Matrix.mul_one]

private lemma conjTranspose_mul_skewTubeFormInv_mul_of_isUnitarySimilitude
    {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    {γ₀ : GL t ℂ} {α : GL ((s ⊕ t) ⊕ s) ℂ} {ν : ℂ}
    (hα : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) ν)
    (hν : IsUnit ν) :
    (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)ᴴ * skewTubeFormInv s γ₀ *
      (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) = ν • skewTubeFormInv s γ₀ := by
  rcases hν with ⟨u, rfl⟩
  rw [isUnitarySimilitude_iff] at hα
  set A := (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
  set Ainv := ((α⁻¹ : GL ((s ⊕ t) ⊕ s) ℂ) : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
  have h1 : skewTubeForm s (γ₀ : Matrix t t ℂ) =
      ((u⁻¹ : ℂˣ) : ℂ) • (A * skewTubeForm s (γ₀ : Matrix t t ℂ) * Aᴴ) := by
    rw [hα, smul_smul, Units.inv_mul, one_smul]
  have hα_inv : Ainv * skewTubeForm s (γ₀ : Matrix t t ℂ) * Ainvᴴ =
      ((u⁻¹ : ℂˣ) : ℂ) • skewTubeForm s (γ₀ : Matrix t t ℂ) := by
    calc Ainv * skewTubeForm s (γ₀ : Matrix t t ℂ) * Ainvᴴ
        = Ainv * (((u⁻¹ : ℂˣ) : ℂ) • (A * skewTubeForm s (γ₀ : Matrix t t ℂ) * Aᴴ)) *
            Ainvᴴ := by rw [← h1]
      _ = ((u⁻¹ : ℂˣ) : ℂ) • ((Ainv * A) * skewTubeForm s (γ₀ : Matrix t t ℂ) *
            (Aᴴ * Ainvᴴ)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = ((u⁻¹ : ℂˣ) : ℂ) • skewTubeForm s (γ₀ : Matrix t t ℂ) := by
            rw [Units.inv_mul, Matrix.one_mul, ← Matrix.conjTranspose_mul, Units.inv_mul,
              Matrix.conjTranspose_one, Matrix.mul_one]
  have hprod : (Aᴴ * skewTubeFormInv s γ₀ * A) *
      (Ainv * skewTubeForm s (γ₀ : Matrix t t ℂ) * Ainvᴴ) = 1 := by
    calc (Aᴴ * skewTubeFormInv s γ₀ * A) *
          (Ainv * skewTubeForm s (γ₀ : Matrix t t ℂ) * Ainvᴴ)
        = Aᴴ * skewTubeFormInv s γ₀ * (A * Ainv) *
            skewTubeForm s (γ₀ : Matrix t t ℂ) * Ainvᴴ := by
            simp only [Matrix.mul_assoc]
      _ = Aᴴ * (skewTubeFormInv s γ₀ * skewTubeForm s (γ₀ : Matrix t t ℂ)) * Ainvᴴ := by
            rw [Units.mul_inv, Matrix.mul_one, Matrix.mul_assoc Aᴴ]
      _ = Aᴴ * Ainvᴴ := by rw [skewTubeFormInv_mul, Matrix.mul_one]
      _ = 1 := by rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
  rw [hα_inv] at hprod
  have hunit_cancel : (((u⁻¹ : ℂˣ) : ℂ) • skewTubeForm s (γ₀ : Matrix t t ℂ)) *
      ((u : ℂ) • skewTubeFormInv s γ₀) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul,
      skewTubeForm_mul_inv]
  calc Aᴴ * skewTubeFormInv s γ₀ * A
      = (Aᴴ * skewTubeFormInv s γ₀ * A) *
          ((((u⁻¹ : ℂˣ) : ℂ) • skewTubeForm s (γ₀ : Matrix t t ℂ)) *
            ((u : ℂ) • skewTubeFormInv s γ₀)) := by
          rw [hunit_cancel, Matrix.mul_one]
    _ = ((Aᴴ * skewTubeFormInv s γ₀ * A) *
          (((u⁻¹ : ℂˣ) : ℂ) • skewTubeForm s (γ₀ : Matrix t t ℂ))) *
          ((u : ℂ) • skewTubeFormInv s γ₀) := (Matrix.mul_assoc _ _ _).symm
    _ = (u : ℂ) • skewTubeFormInv s γ₀ := by rw [hprod, Matrix.one_mul]

/-- Under condition $(\mathrm{C}_1)$ ($-i \gamma_0$ Hermitian positive definite) and positive real
similitude $\nu > 0$, the automorphy factor $\mu(\alpha, Z)$ is invertible at every point
$Z \in \mathfrak{D}_{r,s}(\gamma_0)$. -/
theorem isUnit_tubeMu {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    {γ₀ : GL t ℂ} (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    {Z : Matrix (s ⊕ t) s ℂ} (hZ : IsInUnitaryTubeDomain γ₀ Z)
    {α : GL ((s ⊕ t) ⊕ s) ℂ} {ν : ℝ} (hν : 0 < ν)
    (hα : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (ν : ℂ)) :
    IsUnit (tubeMu (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) Z) := by
  set A := (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
  by_contra hnot
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hnot
  rcases hnot with ⟨v, hv, hv0⟩
  have hν_unit : IsUnit (ν : ℂ) := by
    rw [isUnit_iff_ne_zero, Complex.ofReal_ne_zero]
    exact hν.ne'
  set X : ((s ⊕ t) ⊕ s) → ℂ := (A * tubeBPlus Z) *ᵥ v
  have hX_inr : ∀ i : s, X (Sum.inr i) = 0 := by
    intro i
    have hrow : ((A * tubeBPlus Z) *ᵥ v) (Sum.inr i) = (tubeMu A Z *ᵥ v) i := by
      rw [mul_tubeBPlus]
      simp [Matrix.mulVec, dotProduct]
    rw [show X (Sum.inr i) = ((A * tubeBPlus Z) *ᵥ v) (Sum.inr i) from rfl, hrow, hv0,
      Pi.zero_apply]
  have hquad_eq :
      star X ⬝ᵥ ((Complex.I • skewTubeFormInv s γ₀) *ᵥ X) =
        (ν : ℂ) * (star v ⬝ᵥ (tubeKernel γ₀ Z *ᵥ v)) := by
    have hform := conjTranspose_mul_skewTubeFormInv_mul_of_isUnitarySimilitude hα hν_unit
    have hkern := conjTranspose_tubeBPlus_mul_skewTubeFormInv_mul_tubeBPlus γ₀ Z
    calc star X ⬝ᵥ ((Complex.I • skewTubeFormInv s γ₀) *ᵥ X)
        = star v ⬝ᵥ (((tubeBPlus Z)ᴴ *
            (Complex.I • (Aᴴ * skewTubeFormInv s γ₀ * A)) * tubeBPlus Z) *ᵥ v) := by
            rw [show X = (A * tubeBPlus Z) *ᵥ v from rfl, Matrix.star_mulVec,
              ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            congr 2
            simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = star v ⬝ᵥ (((ν : ℂ) • tubeKernel γ₀ Z) *ᵥ v) := by
            dsimp only [A]
            rw [hform, smul_comm Complex.I (ν : ℂ), Matrix.mul_smul, Matrix.smul_mul, hkern]
      _ = (ν : ℂ) * (star v ⬝ᵥ (tubeKernel γ₀ Z *ᵥ v)) := by
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hpos : 0 < RCLike.re (star X ⬝ᵥ ((Complex.I • skewTubeFormInv s γ₀) *ᵥ X)) := by
    rw [hquad_eq]
    change 0 < ((ν : ℂ) * (star v ⬝ᵥ (tubeKernel γ₀ Z *ᵥ v))).re
    rw [Complex.re_ofReal_mul]
    exact mul_pos hν (hZ.re_dotProduct_pos hv)
  set x₁ : s → ℂ := fun i ↦ X (Sum.inl (Sum.inl i))
  set y : t → ℂ := fun j ↦ X (Sum.inl (Sum.inr j))
  have hX_eq : X = Sum.elim (Sum.elim x₁ y) 0 := by
    ext z
    rcases z with (i | j) | k
    · rfl
    · rfl
    · exact hX_inr k
  have hquad_neg :
      star X ⬝ᵥ ((Complex.I • skewTubeFormInv s γ₀) *ᵥ X) =
        -(star y ⬝ᵥ ((Complex.I • ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)) *ᵥ y)) := by
    rw [hX_eq, Matrix.smul_mulVec, skewTubeFormInv_def]
    simp [Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.neg_mulVec, Matrix.smul_mulVec]
  have hH_inv : Complex.I • ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) =
      (-Complex.I • (γ₀ : Matrix t t ℂ))⁻¹ := by
    have hmul : (-Complex.I • (γ₀ : Matrix t t ℂ)) *
        (Complex.I • ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        show -Complex.I * Complex.I = 1 by simp [Complex.I_mul_I], one_smul, Units.mul_inv]
    exact (Matrix.inv_eq_right_inv hmul).symm
  have hinv_pos : (Complex.I • ((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)).PosDef := by
    rw [hH_inv]
    exact hγ_pos.inv
  have hnonpos : RCLike.re (star X ⬝ᵥ ((Complex.I • skewTubeFormInv s γ₀) *ᵥ X)) ≤ 0 := by
    rw [hquad_neg, map_neg]
    exact neg_nonpos.mpr (hinv_pos.posSemidef.re_dotProduct_nonneg y)
  exact not_lt_of_ge hnonpos hpos

/-- Transformation law
$\mu(\alpha, Z)^{\mathrm{H}} \, \eta_{\gamma_0}(\alpha \cdot Z) \, \mu(\alpha, Z)
  = \nu \, \eta_{\gamma_0}(Z)$ for $\alpha \in \mathrm{GU}(S_{\gamma_0})$ with similitude
$\nu > 0$. -/
theorem tubeMu_conjTranspose_mul_tubeKernel_mul {s t : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    {Z : Matrix (s ⊕ t) s ℂ} (hZ : IsInUnitaryTubeDomain γ₀ Z)
    {α : GL ((s ⊕ t) ⊕ s) ℂ} {ν : ℝ} (hν : 0 < ν)
    (hα : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (ν : ℂ)) :
    (tubeMu (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) Z)ᴴ *
        tubeKernel γ₀ (tubeAct (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) Z) *
        tubeMu (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) Z =
      (ν : ℂ) • tubeKernel γ₀ Z := by
  set A := (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
  have hμ := isUnit_tubeMu hγ_pos hZ hν hα
  have hB := mul_tubeBPlus_eq_tubeBPlus_mul_tubeMu hμ
  have hν_unit : IsUnit (ν : ℂ) := by
    rw [isUnit_iff_ne_zero, Complex.ofReal_ne_zero]; exact hν.ne'
  have hform := conjTranspose_mul_skewTubeFormInv_mul_of_isUnitarySimilitude hα hν_unit
  calc (tubeMu A Z)ᴴ * tubeKernel γ₀ (tubeAct A Z) * tubeMu A Z
      = (tubeMu A Z)ᴴ *
          ((tubeBPlus (tubeAct A Z))ᴴ * (Complex.I • skewTubeFormInv s γ₀) *
            tubeBPlus (tubeAct A Z)) * tubeMu A Z := by
          rw [conjTranspose_tubeBPlus_mul_skewTubeFormInv_mul_tubeBPlus γ₀]
    _ = (tubeBPlus (tubeAct A Z) * tubeMu A Z)ᴴ *
          (Complex.I • skewTubeFormInv s γ₀) *
          (tubeBPlus (tubeAct A Z) * tubeMu A Z) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (A * tubeBPlus Z)ᴴ * (Complex.I • skewTubeFormInv s γ₀) *
          (A * tubeBPlus Z) := by rw [← hB]
    _ = (tubeBPlus Z)ᴴ * (Complex.I • (Aᴴ * skewTubeFormInv s γ₀ * A)) *
          tubeBPlus Z := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (ν : ℂ) • tubeKernel γ₀ Z := by
          dsimp only [A]
          rw [hform, smul_comm Complex.I (ν : ℂ), Matrix.mul_smul, Matrix.smul_mul,
            conjTranspose_tubeBPlus_mul_skewTubeFormInv_mul_tubeBPlus γ₀]

/-- Fractional-linear action by $\alpha \in \mathrm{GU}(S_{\gamma_0})$ with positive real
similitude $\nu > 0$ preserves the unitary tube domain $\mathfrak{D}_{r,s}(\gamma_0)$. -/
theorem isInUnitaryTubeDomain_tubeAct {s t : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    {Z : Matrix (s ⊕ t) s ℂ} (hZ : IsInUnitaryTubeDomain γ₀ Z)
    {α : GL ((s ⊕ t) ⊕ s) ℂ} {ν : ℝ} (hν : 0 < ν)
    (hα : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (ν : ℂ)) :
    IsInUnitaryTubeDomain γ₀ (tubeAct (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) Z) := by
  have hμ := isUnit_tubeMu hγ_pos hZ hν hα
  have htrans := tubeMu_conjTranspose_mul_tubeKernel_mul hγ_pos hZ hν hα
  rw [isInUnitaryTubeDomain_iff, ← hμ.posDef_star_left_conjugate_iff,
    Matrix.star_eq_conjTranspose, htrans]
  change (ν • tubeKernel γ₀ Z).PosDef
  exact hZ.smul hν

/-- Projection matrix $\begin{bmatrix} 0 & 0 & I_s \\ 0 & -\gamma_0^{-1} & 0 \end{bmatrix}
  \in M_{(s \oplus t) \times ((s \oplus t) \oplus s)}(\mathbb{C})$ extracting the first automorphy
factor from the frame $B_-$. -/
def tubeLambdaProj (s : Type*) {t : Type*} [DecidableEq s] [Fintype t] [DecidableEq t]
    (γ₀ : GL t ℂ) : Matrix (s ⊕ t) ((s ⊕ t) ⊕ s) ℂ :=
  tubeRow
    (Matrix.fromBlocks (0 : Matrix s s ℂ) 0 0 (-((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)))
    (tubeCol (1 : Matrix s s ℂ) (0 : Matrix t s ℂ))

/-- Complex-conjugate first automorphy factor $\overline{\lambda(\alpha, Z)} \in
M_{s \oplus t}(\mathbb{C})$. -/
def tubeLambdaConj {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (γ₀ : GL t ℂ) (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
    (Z : Matrix (s ⊕ t) s ℂ) : Matrix (s ⊕ t) (s ⊕ t) ℂ :=
  tubeLambdaProj s γ₀ * α * tubeBMinus (γ₀ : Matrix t t ℂ) Z

/-- First Shimura automorphy factor $\lambda(\alpha, Z) \in M_{s \oplus t}(\mathbb{C})$. -/
def tubeLambda {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (γ₀ : GL t ℂ) (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
    (Z : Matrix (s ⊕ t) s ℂ) : Matrix (s ⊕ t) (s ⊕ t) ℂ :=
  (tubeLambdaConj γ₀ α Z).map (starRingEnd ℂ)

theorem tubeLambda_def {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (γ₀ : GL t ℂ) (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
    (Z : Matrix (s ⊕ t) s ℂ) :
    tubeLambda γ₀ α Z = (tubeLambdaConj γ₀ α Z).map (starRingEnd ℂ) := by
  rfl

/-- Full Shimura automorphy pair
$J(\alpha, Z) = (\lambda(\alpha, Z), \mu(\alpha, Z)) \in M_{s \oplus t}(\mathbb{C}) \times
M_s(\mathbb{C})$. -/
def tubeAutomorphy {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (γ₀ : GL t ℂ) (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
    (Z : Matrix (s ⊕ t) s ℂ) : Matrix (s ⊕ t) (s ⊕ t) ℂ × Matrix s s ℂ :=
  (tubeLambda γ₀ α Z, tubeMu α Z)

@[simp]
theorem tubeLambdaConj_one {s t : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    tubeLambdaConj γ₀ (1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) Z = 1 := by
  rw [tubeLambdaConj, Matrix.mul_one, tubeLambdaProj, tubeBMinus, tubeRow_mul_tubeCol,
    Matrix.fromBlocks_multiply, tubeCol_mul_tubeRow]
  simp [Matrix.fromBlocks_add, Matrix.fromBlocks_one]

@[simp]
theorem tubeLambda_one {s t : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    tubeLambda γ₀ (1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) Z = 1 := by
  rw [tubeLambda_def, tubeLambdaConj_one]
  exact RingHom.map_one (RingHom.mapMatrix (starRingEnd ℂ))

private lemma eq_tubeBMinus_mul_tubeLambdaProj_of_orthog
    {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (γ₀ : GL t ℂ) (Z' : Matrix (s ⊕ t) s ℂ)
    {X : Matrix ((s ⊕ t) ⊕ s) (s ⊕ t) ℂ}
    (horth : (tubeBPlus Z')ᴴ * skewTubeFormInv s γ₀ * X = 0) :
    X = tubeBMinus (γ₀ : Matrix t t ℂ) Z' * (tubeLambdaProj s γ₀ * X) := by
  set X_top : Matrix (s ⊕ t) (s ⊕ t) ℂ := X.submatrix Sum.inl id
  set X_bot : Matrix s (s ⊕ t) ℂ := X.submatrix Sum.inr id
  have hX : X = tubeCol X_top X_bot := (tubeCol_submatrix X).symm
  set X₁ : Matrix s (s ⊕ t) ℂ := X_top.submatrix Sum.inl id
  set X₂ : Matrix t (s ⊕ t) ℂ := X_top.submatrix Sum.inr id
  have hX_top : X_top = tubeCol X₁ X₂ := (tubeCol_submatrix X_top).symm
  have hZ' : Z' = tubeCol (tubeTau Z') (tubeW Z') := (tubePoint_tubeTau_tubeW Z').symm
  rw [hX, tubeBPlus, skewTubeFormInv_def, tubeTopIncl_conjTranspose, tubeTopIncl_def] at horth
  conv at horth =>
    lhs; arg 1; arg 1; arg 1; rw [hZ']
  rw [hX_top] at horth
  simp only [tubeCol_conjTranspose, Matrix.conjTranspose_one, tubeRow_mul_fromBlocks,
    Matrix.mul_zero, add_zero, zero_add, tubeRow_neg, tubeRow_add, neg_zero,
    tubeRow_mul_tubeCol, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc] at horth
  have hX₁ : X₁ = (tubeTau Z')ᴴ * X_bot -
      (tubeW Z')ᴴ * (((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) * X₂) := by
    ext i v
    have hiv := congrFun (congrFun horth i) v
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.sub_apply] at hiv ⊢
    linear_combination -hiv
  rw [hX, hX_top, hX₁, tubeBMinus, tubeLambdaProj]
  simp only [tubeRow_mul_tubeCol, fromBlocks_mul_tubeCol]
  simp [tubeCol_mul, sub_eq_add_neg]

private lemma tubeBMatrix_eq_fromBlocks_cols {s t : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] (γ₀ : Matrix t t ℂ) (Z : Matrix (s ⊕ t) s ℂ)
    (L : Matrix (s ⊕ t) (s ⊕ t) ℂ) (M : Matrix s s ℂ) :
    tubeBMatrix γ₀ Z * Matrix.fromBlocks L 0 0 M =
      Matrix.fromBlocks
        (Matrix.fromBlocks (tubeTau Z)ᴴ (tubeW Z)ᴴ 0 (-γ₀) * L)
        (Z * M)
        ((tubeTopIncl s t ℂ)ᴴ * L)
        M := by
  rw [tubeBMatrix, Matrix.fromBlocks_multiply]
  simp

private lemma mul_tubeBMatrix_iff_cols {s t : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
    (γ₀ : Matrix t t ℂ) (Z Z' : Matrix (s ⊕ t) s ℂ)
    (L : Matrix (s ⊕ t) (s ⊕ t) ℂ) (M : Matrix s s ℂ) :
    α * tubeBMatrix γ₀ Z = tubeBMatrix γ₀ Z' * Matrix.fromBlocks L 0 0 M ↔
      α * tubeBMinus γ₀ Z = tubeBMinus γ₀ Z' * L ∧
      α * tubeBPlus Z = tubeBPlus Z' * M := by
  set B₁₁ := α.toBlocks₁₁
  set B₁₂ := α.toBlocks₁₂
  set B₂₁ := α.toBlocks₂₁
  set B₂₂ := α.toBlocks₂₂
  have hα : α = Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := (Matrix.fromBlocks_toBlocks α).symm
  rw [hα, tubeBMatrix_eq_fromBlocks_cols, tubeBMatrix, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj]
  simp only [tubeBMinus, tubeBPlus, fromBlocks_mul_tubeCol, tubeCol_mul, tubeCol_inj,
    tubeTopIncl_conjTranspose, Matrix.one_mul]
  tauto

/-- Shimura's frame transformation law
$\alpha \tilde{B}(Z) = \tilde{B}(\alpha \cdot Z)
  \begin{bmatrix} \overline{\lambda(\alpha, Z)} & 0 \\ 0 & \mu(\alpha, Z) \end{bmatrix}$. -/
theorem mul_tubeBMatrix {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    {γ₀ : GL t ℂ} (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    {Z : Matrix (s ⊕ t) s ℂ} (hZ : IsInUnitaryTubeDomain γ₀ Z)
    {α : GL ((s ⊕ t) ⊕ s) ℂ} {ν : ℝ} (hν : 0 < ν)
    (hα : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (ν : ℂ)) :
    (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) * tubeBMatrix (γ₀ : Matrix t t ℂ) Z =
      tubeBMatrix (γ₀ : Matrix t t ℂ)
        (tubeAct (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) Z) *
        Matrix.fromBlocks
          (tubeLambdaConj γ₀ (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) Z) 0 0
          (tubeMu (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) Z) := by
  set A := (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
  have hμ := isUnit_tubeMu hγ_pos hZ hν hα
  have hBplus := mul_tubeBPlus_eq_tubeBPlus_mul_tubeMu hμ
  have hν_unit : IsUnit (ν : ℂ) := by
    rw [isUnit_iff_ne_zero, Complex.ofReal_ne_zero]; exact hν.ne'
  have hform := conjTranspose_mul_skewTubeFormInv_mul_of_isUnitarySimilitude hα hν_unit
  have horth_Z := conjTranspose_tubeBPlus_mul_skewTubeFormInv_mul_tubeBMinus γ₀ Z
  have horth_act :
      (tubeBPlus (tubeAct A Z))ᴴ * skewTubeFormInv s γ₀ *
        (A * tubeBMinus (γ₀ : Matrix t t ℂ) Z) = 0 := by
    have hmul_orth :
        (tubeMu A Z)ᴴ *
          ((tubeBPlus (tubeAct A Z))ᴴ * skewTubeFormInv s γ₀ *
            (A * tubeBMinus (γ₀ : Matrix t t ℂ) Z)) = 0 := by
      calc (tubeMu A Z)ᴴ *
            ((tubeBPlus (tubeAct A Z))ᴴ * skewTubeFormInv s γ₀ *
              (A * tubeBMinus (γ₀ : Matrix t t ℂ) Z))
          = (tubeBPlus (tubeAct A Z) * tubeMu A Z)ᴴ * skewTubeFormInv s γ₀ *
              (A * tubeBMinus (γ₀ : Matrix t t ℂ) Z) := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (tubeBPlus Z)ᴴ * (Aᴴ * skewTubeFormInv s γ₀ * A) *
              tubeBMinus (γ₀ : Matrix t t ℂ) Z := by
              rw [← hBplus]; dsimp only [A]
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (ν : ℂ) • ((tubeBPlus Z)ᴴ * skewTubeFormInv s γ₀ *
              tubeBMinus (γ₀ : Matrix t t ℂ) Z) := by
              dsimp only [A]
              rw [hform, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = 0 := by rw [horth_Z, smul_zero]
    have hinv_left : ((tubeMu A Z)⁻¹)ᴴ * (tubeMu A Z)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, matrix_mul_inv_of_isUnit hμ, Matrix.conjTranspose_one]
    calc (tubeBPlus (tubeAct A Z))ᴴ * skewTubeFormInv s γ₀ *
          (A * tubeBMinus (γ₀ : Matrix t t ℂ) Z)
        = (((tubeMu A Z)⁻¹)ᴴ * (tubeMu A Z)ᴴ) *
            ((tubeBPlus (tubeAct A Z))ᴴ * skewTubeFormInv s γ₀ *
              (A * tubeBMinus (γ₀ : Matrix t t ℂ) Z)) := by rw [hinv_left, Matrix.one_mul]
      _ = ((tubeMu A Z)⁻¹)ᴴ * (0 : Matrix s (s ⊕ t) ℂ) := by rw [Matrix.mul_assoc, hmul_orth]
      _ = 0 := Matrix.mul_zero _
  rw [mul_tubeBMatrix_iff_cols]
  refine ⟨?_, hBplus⟩
  simpa [tubeLambdaConj, Matrix.mul_assoc] using
    eq_tubeBMinus_mul_tubeLambdaProj_of_orthog γ₀ (tubeAct A Z) horth_act

/-- Determinant formula
$\det \tilde{B}(\gamma_0, Z) = \det(-\gamma_0) \cdot \det\bigl(-i\,\eta_{\gamma_0}(Z)\bigr)$. -/
theorem det_tubeBMatrix {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    (γ₀ : GL t ℂ) (Z : Matrix (s ⊕ t) s ℂ) :
    (tubeBMatrix (γ₀ : Matrix t t ℂ) Z).det =
      (-(γ₀ : Matrix t t ℂ)).det * (-Complex.I • tubeKernel γ₀ Z).det := by
  rw [tubeBMatrix, Matrix.det_fromBlocks_one₂₂]
  have hZ : Z = tubeCol (tubeTau Z) (tubeW Z) := (tubePoint_tubeTau_tubeW Z).symm
  have hsub :
      Matrix.fromBlocks (tubeTau Z)ᴴ (tubeW Z)ᴴ 0 (-(γ₀ : Matrix t t ℂ)) -
        Z * (tubeTopIncl s t ℂ)ᴴ =
      Matrix.fromBlocks ((tubeTau Z)ᴴ - tubeTau Z) (tubeW Z)ᴴ (-tubeW Z)
        (-(γ₀ : Matrix t t ℂ)) := by
    conv_lhs => arg 2; arg 1; rw [hZ]
    rw [tubeTopIncl_conjTranspose, tubeCol_mul_tubeRow, Matrix.mul_one, Matrix.mul_zero,
      Matrix.mul_zero, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    simp [sub_eq_add_neg]
  rw [hsub]
  let invNegGamma : Invertible (-(γ₀ : Matrix t t ℂ)) :=
    { invOf := -((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ)
      invOf_mul_self := by simp
      mul_invOf_self := by simp }
  rw [Matrix.det_fromBlocks₂₂]
  congr 1
  have hinv_eq : ⅟(-(γ₀ : Matrix t t ℂ)) = -((γ₀⁻¹ : GL t ℂ) : Matrix t t ℂ) := rfl
  rw [hinv_eq, Matrix.mul_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg, tubeKernel_def,
    smul_smul, show -Complex.I * Complex.I = 1 by simp [Complex.I_mul_I], one_smul]

private lemma isUnit_tubeBMatrix {s t : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ)
    {Z : Matrix (s ⊕ t) s ℂ} (hZ : IsInUnitaryTubeDomain γ₀ Z) :
    IsUnit (tubeBMatrix (γ₀ : Matrix t t ℂ) Z) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_tubeBMatrix γ₀]
  refine IsUnit.mul ?_ ?_
  · rw [Matrix.det_neg, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (det_ne_zero_of_isUnit (Units.isUnit γ₀))
  · rw [Matrix.det_smul, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
      (det_ne_zero_of_isUnit hZ.isUnit)

/-! ### Cocycle Laws, Determinant Identity, and Subdomain Equivariance -/

/-- Action associativity $(\alpha \beta) \cdot Z = \alpha \cdot (\beta \cdot Z)$ on
$\mathfrak{D}_{r,s}(\gamma_0)$. -/
theorem tubeAct_mul {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    {γ₀ : GL t ℂ} (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    {Z : Matrix (s ⊕ t) s ℂ} (hZ : IsInUnitaryTubeDomain γ₀ Z)
    {α β : GL ((s ⊕ t) ⊕ s) ℂ} {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hα : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (ν₁ : ℂ))
    (hβ : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      (β : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (ν₂ : ℂ)) :
    tubeAct ((α : Matrix _ _ ℂ) * (β : Matrix _ _ ℂ)) Z =
      tubeAct (α : Matrix _ _ ℂ) (tubeAct (β : Matrix _ _ ℂ) Z) := by
  set A := (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
  set B := (β : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
  have hβZ := isInUnitaryTubeDomain_tubeAct hγ_pos hZ hν₂ hβ
  have hαβ : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      ((α * β : GL _ ℂ) : Matrix _ _ ℂ) ((ν₁ * ν₂ : ℝ) : ℂ) := by
    simpa [Complex.ofReal_mul] using hα.mul hβ
  have hμ_β := isUnit_tubeMu hγ_pos hZ hν₂ hβ
  have hμ_α := isUnit_tubeMu hγ_pos hβZ hν₁ hα
  have hμ_αβ := isUnit_tubeMu hγ_pos hZ (mul_pos hν₁ hν₂) hαβ
  have h1 := mul_tubeBPlus_eq_tubeBPlus_mul_tubeMu hμ_αβ
  have h2 : (A * B) * tubeBPlus Z =
      tubeBPlus (tubeAct A (tubeAct B Z)) * (tubeMu A (tubeAct B Z) * tubeMu B Z) := by
    calc (A * B) * tubeBPlus Z
        = A * (B * tubeBPlus Z) := Matrix.mul_assoc _ _ _
      _ = A * (tubeBPlus (tubeAct B Z) * tubeMu B Z) := by
            rw [mul_tubeBPlus_eq_tubeBPlus_mul_tubeMu hμ_β]
      _ = (A * tubeBPlus (tubeAct B Z)) * tubeMu B Z := (Matrix.mul_assoc _ _ _).symm
      _ = tubeBPlus (tubeAct A (tubeAct B Z)) * (tubeMu A (tubeAct B Z) * tubeMu B Z) := by
            rw [mul_tubeBPlus_eq_tubeBPlus_mul_tubeMu hμ_α, Matrix.mul_assoc]
  have heq : tubeBPlus (tubeAct (A * B) Z) * tubeMu (A * B) Z =
      tubeBPlus (tubeAct A (tubeAct B Z)) * (tubeMu A (tubeAct B Z) * tubeMu B Z) :=
    h1.symm.trans h2
  simp only [tubeBPlus, tubeCol_mul, Matrix.one_mul, tubeCol_inj] at heq
  rcases heq with ⟨htop, hbot⟩
  rw [← hbot] at htop
  have hinv := matrix_mul_inv_of_isUnit hμ_αβ
  rw [Units.val_mul] at hinv
  calc tubeAct (A * B) Z
      = tubeAct (A * B) Z * (tubeMu (A * B) Z * (tubeMu (A * B) Z)⁻¹) := by
          rw [hinv, Matrix.mul_one]
    _ = (tubeAct (A * B) Z * tubeMu (A * B) Z) * (tubeMu (A * B) Z)⁻¹ :=
          (Matrix.mul_assoc _ _ _).symm
    _ = tubeAct A (tubeAct B Z) := by
          rw [htop, Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- Automorphy cocycle identity
$\mu(\alpha \beta, Z) = \mu(\alpha, \beta \cdot Z) \mu(\beta, Z)$. -/
theorem tubeMu_mul {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    {γ₀ : GL t ℂ} (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    {Z : Matrix (s ⊕ t) s ℂ} (hZ : IsInUnitaryTubeDomain γ₀ Z)
    {α β : GL ((s ⊕ t) ⊕ s) ℂ} {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hα : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (ν₁ : ℂ))
    (hβ : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      (β : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (ν₂ : ℂ)) :
    tubeMu ((α : Matrix _ _ ℂ) * (β : Matrix _ _ ℂ)) Z =
      tubeMu (α : Matrix _ _ ℂ) (tubeAct (β : Matrix _ _ ℂ) Z) *
        tubeMu (β : Matrix _ _ ℂ) Z := by
  set A := (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
  set B := (β : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
  have hβZ := isInUnitaryTubeDomain_tubeAct hγ_pos hZ hν₂ hβ
  have hαβ : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      ((α * β : GL _ ℂ) : Matrix _ _ ℂ) ((ν₁ * ν₂ : ℝ) : ℂ) := by
    simpa [Complex.ofReal_mul] using hα.mul hβ
  have hμ_β := isUnit_tubeMu hγ_pos hZ hν₂ hβ
  have hμ_α := isUnit_tubeMu hγ_pos hβZ hν₁ hα
  have hμ_αβ := isUnit_tubeMu hγ_pos hZ (mul_pos hν₁ hν₂) hαβ
  have h1 := mul_tubeBPlus_eq_tubeBPlus_mul_tubeMu hμ_αβ
  have h2 : (A * B) * tubeBPlus Z =
      tubeBPlus (tubeAct A (tubeAct B Z)) * (tubeMu A (tubeAct B Z) * tubeMu B Z) := by
    calc (A * B) * tubeBPlus Z
        = A * (B * tubeBPlus Z) := Matrix.mul_assoc _ _ _
      _ = A * (tubeBPlus (tubeAct B Z) * tubeMu B Z) := by
            rw [mul_tubeBPlus_eq_tubeBPlus_mul_tubeMu hμ_β]
      _ = (A * tubeBPlus (tubeAct B Z)) * tubeMu B Z := (Matrix.mul_assoc _ _ _).symm
      _ = tubeBPlus (tubeAct A (tubeAct B Z)) * (tubeMu A (tubeAct B Z) * tubeMu B Z) := by
            rw [mul_tubeBPlus_eq_tubeBPlus_mul_tubeMu hμ_α, Matrix.mul_assoc]
  have heq : tubeBPlus (tubeAct (A * B) Z) * tubeMu (A * B) Z =
      tubeBPlus (tubeAct A (tubeAct B Z)) * (tubeMu A (tubeAct B Z) * tubeMu B Z) :=
    h1.symm.trans h2
  simp only [tubeBPlus, tubeCol_mul, Matrix.one_mul, tubeCol_inj] at heq
  exact heq.2

/-- Automorphy cocycle identity
$\lambda(\alpha \beta, Z) = \lambda(\alpha, \beta \cdot Z) \lambda(\beta, Z)$. -/
theorem tubeLambda_mul {s t : Type*} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
    {γ₀ : GL t ℂ} (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    {Z : Matrix (s ⊕ t) s ℂ} (hZ : IsInUnitaryTubeDomain γ₀ Z)
    {α β : GL ((s ⊕ t) ⊕ s) ℂ} {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hα : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (ν₁ : ℂ))
    (hβ : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      (β : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) (ν₂ : ℂ)) :
    tubeLambda γ₀ ((α : Matrix _ _ ℂ) * (β : Matrix _ _ ℂ)) Z =
      tubeLambda γ₀ (α : Matrix _ _ ℂ) (tubeAct (β : Matrix _ _ ℂ) Z) *
        tubeLambda γ₀ (β : Matrix _ _ ℂ) Z := by
  set A := (α : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
  set B := (β : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
  have hβZ := isInUnitaryTubeDomain_tubeAct hγ_pos hZ hν₂ hβ
  have hαβZ := isInUnitaryTubeDomain_tubeAct hγ_pos hβZ hν₁ hα
  have hαβ : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ))
      ((α * β : GL _ ℂ) : Matrix _ _ ℂ) ((ν₁ * ν₂ : ℝ) : ℂ) := by
    simpa [Complex.ofReal_mul] using hα.mul hβ
  have hB1 := mul_tubeBMatrix hγ_pos hZ (mul_pos hν₁ hν₂) hαβ
  have hB2 : (A * B) * tubeBMatrix (γ₀ : Matrix t t ℂ) Z =
      tubeBMatrix (γ₀ : Matrix t t ℂ) (tubeAct A (tubeAct B Z)) *
        Matrix.fromBlocks
          (tubeLambdaConj γ₀ A (tubeAct B Z) * tubeLambdaConj γ₀ B Z) 0 0
          (tubeMu A (tubeAct B Z) * tubeMu B Z) := by
    calc (A * B) * tubeBMatrix (γ₀ : Matrix t t ℂ) Z
        = A * (B * tubeBMatrix (γ₀ : Matrix t t ℂ) Z) := Matrix.mul_assoc _ _ _
      _ = A * (tubeBMatrix (γ₀ : Matrix t t ℂ) (tubeAct B Z) *
            Matrix.fromBlocks (tubeLambdaConj γ₀ B Z) 0 0 (tubeMu B Z)) := by
            rw [mul_tubeBMatrix hγ_pos hZ hν₂ hβ]
      _ = (A * tubeBMatrix (γ₀ : Matrix t t ℂ) (tubeAct B Z)) *
            Matrix.fromBlocks (tubeLambdaConj γ₀ B Z) 0 0 (tubeMu B Z) :=
            (Matrix.mul_assoc _ _ _).symm
      _ = tubeBMatrix (γ₀ : Matrix t t ℂ) (tubeAct A (tubeAct B Z)) *
            (Matrix.fromBlocks (tubeLambdaConj γ₀ A (tubeAct B Z)) 0 0
              (tubeMu A (tubeAct B Z)) *
            Matrix.fromBlocks (tubeLambdaConj γ₀ B Z) 0 0 (tubeMu B Z)) := by
            rw [mul_tubeBMatrix hγ_pos hβZ hν₁ hα, Matrix.mul_assoc]
      _ = _ := by simp [Matrix.fromBlocks_multiply]
  rw [Units.val_mul, tubeAct_mul hγ_pos hZ hν₁ hν₂ hα hβ] at hB1
  have hB_unit := isUnit_tubeBMatrix γ₀ hαβZ
  have hinv := matrix_inv_mul_of_isUnit hB_unit
  have hblk_eq :
      Matrix.fromBlocks (tubeLambdaConj γ₀ (A * B) Z) 0 0 (tubeMu (A * B) Z) =
      Matrix.fromBlocks
        (tubeLambdaConj γ₀ A (tubeAct B Z) * tubeLambdaConj γ₀ B Z) 0 0
        (tubeMu A (tubeAct B Z) * tubeMu B Z) := by
    calc Matrix.fromBlocks (tubeLambdaConj γ₀ (A * B) Z) 0 0 (tubeMu (A * B) Z)
        = (tubeBMatrix (γ₀ : Matrix t t ℂ) (tubeAct A (tubeAct B Z)))⁻¹ *
            (tubeBMatrix (γ₀ : Matrix t t ℂ) (tubeAct A (tubeAct B Z)) *
              Matrix.fromBlocks (tubeLambdaConj γ₀ (A * B) Z) 0 0 (tubeMu (A * B) Z)) := by
            rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
      _ = (tubeBMatrix (γ₀ : Matrix t t ℂ) (tubeAct A (tubeAct B Z)))⁻¹ *
            (tubeBMatrix (γ₀ : Matrix t t ℂ) (tubeAct A (tubeAct B Z)) *
              Matrix.fromBlocks
                (tubeLambdaConj γ₀ A (tubeAct B Z) * tubeLambdaConj γ₀ B Z) 0 0
                (tubeMu A (tubeAct B Z) * tubeMu B Z)) := by
            rw [← hB1, hB2]
      _ = _ := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  rw [Matrix.fromBlocks_inj] at hblk_eq
  rw [tubeLambda_def, tubeLambda_def, tubeLambda_def, hblk_eq.1]
  ext i j
  simp [Matrix.mul_apply]

/-- Shimura's determinant relation
$\det(\alpha) \cdot \det \lambda(\alpha, Z) = \det \mu(\alpha, Z)$ for every
$\alpha \in \mathrm{U}(S_{\gamma_0})$ and $Z \in \mathfrak{D}_{r,s}(\gamma_0)$. -/
theorem det_mul_det_tubeLambda_eq_det_tubeMu {s t : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] {γ₀ : GL t ℂ}
    (hγ_pos : (-Complex.I • (γ₀ : Matrix t t ℂ)).PosDef)
    {Z : Matrix (s ⊕ t) s ℂ} (hZ : IsInUnitaryTubeDomain γ₀ Z)
    (α : U (skewTubeForm s (γ₀ : Matrix t t ℂ))) :
    (α.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ).det *
        (tubeLambda γ₀ (α.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) Z).det =
      (tubeMu (α.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ) Z).det := by
  set A := (α.1 : Matrix ((s ⊕ t) ⊕ s) ((s ⊕ t) ⊕ s) ℂ)
  have hu : A * skewTubeForm s (γ₀ : Matrix t t ℂ) * Aᴴ =
      skewTubeForm s (γ₀ : Matrix t t ℂ) :=
    mem_U_iff.mp α.2
  have hα : IsUnitarySimilitude (skewTubeForm s (γ₀ : Matrix t t ℂ)) A ((1 : ℝ) : ℂ) := by
    rw [isUnitarySimilitude_iff, Complex.ofReal_one, one_smul]
    exact hu
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hactZ := isInUnitaryTubeDomain_tubeAct hγ_pos hZ h1 hα
  have hμ_unit := isUnit_tubeMu hγ_pos hZ h1 hα
  have hdet_α_norm : A.det * star A.det = 1 := by
    have hdetS : (skewTubeForm s (γ₀ : Matrix t t ℂ)).det ≠ 0 := by
      rw [← coe_skewTubeFormGL s γ₀]
      exact det_ne_zero_of_isUnit (Units.isUnit (skewTubeFormGL s γ₀))
    have hd := congrArg Matrix.det hu
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hd
    exact mul_right_cancel₀ hdetS (by linear_combination hd)
  have hB := congrArg Matrix.det (mul_tubeBMatrix hγ_pos hZ h1 hα)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂,
    det_tubeBMatrix γ₀ Z, det_tubeBMatrix γ₀ (tubeAct A Z)] at hB
  have hkern := congrArg Matrix.det
    (tubeMu_conjTranspose_mul_tubeKernel_mul hγ_pos hZ h1 hα)
  rw [Complex.ofReal_one, one_smul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_conjTranspose] at hkern
  have hdet_gamma_ne : (-(γ₀ : Matrix t t ℂ)).det ≠ 0 := by
    rw [Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (det_ne_zero_of_isUnit (Units.isUnit γ₀))
  have hI_pow_ne : (-Complex.I) ^ Fintype.card s ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
  have hdet_act_ne : (tubeKernel γ₀ (tubeAct A Z)).det ≠ 0 :=
    det_ne_zero_of_isUnit hactZ.isUnit
  have hdet_mu_ne : (tubeMu A Z).det ≠ 0 := det_ne_zero_of_isUnit hμ_unit
  rw [Matrix.det_smul, Matrix.det_smul] at hB
  have hB' : A.det * (tubeKernel γ₀ Z).det =
      (tubeKernel γ₀ (tubeAct A Z)).det * (tubeLambdaConj γ₀ A Z).det * (tubeMu A Z).det := by
    apply mul_left_cancel₀ hdet_gamma_ne
    apply mul_left_cancel₀ hI_pow_ne
    linear_combination hB
  rw [← hkern] at hB'
  have hconj_rel : A.det * star (tubeMu A Z).det = (tubeLambdaConj γ₀ A Z).det := by
    apply mul_right_cancel₀ hdet_act_ne
    apply mul_right_cancel₀ hdet_mu_ne
    linear_combination hB'
  have hdet_lam : (tubeLambda γ₀ A Z).det = star (tubeLambdaConj γ₀ A Z).det := by
    rw [tubeLambda_def]
    exact ((starRingEnd ℂ).map_det (tubeLambdaConj γ₀ A Z)).symm
  rw [hdet_lam, ← hconj_rel, star_mul, star_star]
  calc A.det * ((tubeMu A Z).det * star A.det)
      = (A.det * star A.det) * (tubeMu A Z).det := by ring
    _ = (tubeMu A Z).det := by rw [hdet_α_norm, one_mul]

/-- Subdomain action equivariance $\iota(h) \cdot \jmath(\tau) = \jmath(h \cdot \tau)$ for every
$h \in M_{s \oplus s}(\mathbb{C})$ and $\tau \in M_s(\mathbb{C})$. -/
theorem tubeAct_tubeSubdomainEmbed {s t : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] (h : Matrix (s ⊕ s) (s ⊕ s) ℂ) (τ : Matrix s s ℂ) :
    tubeAct (tubeSplitEmbedMat t h) (tubeSubdomainEmbed t τ) =
      tubeSubdomainEmbed t
        ((h.toBlocks₁₁ * τ + h.toBlocks₁₂) * (h.toBlocks₂₁ * τ + h.toBlocks₂₂)⁻¹) := by
  simp [tubeAct_def, tubeMu_def, tubeSplitEmbedMat_def, tubeSubdomainEmbed, tubePoint_def,
    tubeCol_mul]

/-- Automorphy factor equivariance
$J(\iota(h), \jmath(\tau)) =
  \bigl(\mathrm{diag}(\overline{C} \tau^{\mathsf{T}} + \overline{D},\, I_t),\, C \tau + D\bigr)$
along the split subdomain embedding. -/
theorem tubeAutomorphy_tubeSubdomainEmbed {s t : Type*} [Fintype s] [DecidableEq s]
    [Fintype t] [DecidableEq t] (γ₀ : GL t ℂ)
    (h : Matrix (s ⊕ s) (s ⊕ s) ℂ) (τ : Matrix s s ℂ) :
    tubeAutomorphy γ₀ (tubeSplitEmbedMat t h) (tubeSubdomainEmbed t τ) =
      (Matrix.fromBlocks
        ((h.toBlocks₂₁ * τᴴ + h.toBlocks₂₂).map (starRingEnd ℂ)) 0 0 (1 : Matrix t t ℂ),
       h.toBlocks₂₁ * τ + h.toBlocks₂₂) := by
  have hconj : tubeLambdaConj γ₀ (tubeSplitEmbedMat t h) (tubeSubdomainEmbed t τ) =
      Matrix.fromBlocks (h.toBlocks₂₁ * τᴴ + h.toBlocks₂₂) 0 0 (1 : Matrix t t ℂ) := by
    rw [tubeLambdaConj, tubeLambdaProj, tubeSplitEmbedMat_def, tubeBMinus, tubeSubdomainEmbed]
    simp only [tubeTau_tubePoint, tubeW_tubePoint, Matrix.conjTranspose_zero,
      tubeRow_mul_fromBlocks, Matrix.fromBlocks_multiply, tubeCol_mul_tubeRow,
      fromBlocks_mul_tubeCol]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero,
      zero_add, tubeCol_zero, tubeCol_mul, Matrix.fromBlocks_add]
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  have hmu : tubeMu (tubeSplitEmbedMat t h) (tubeSubdomainEmbed t τ) =
      h.toBlocks₂₁ * τ + h.toBlocks₂₂ := by
    rw [tubeMu_def, tubeSplitEmbedMat_def, tubeSubdomainEmbed, tubePoint_def]
    simp
  rw [tubeAutomorphy, tubeLambda_def, hconj, hmu, Matrix.fromBlocks_map]
  have h01 : (0 : Matrix s t ℂ).map (starRingEnd ℂ) = 0 := by ext; simp
  have h10 : (0 : Matrix t s ℂ).map (starRingEnd ℂ) = 0 := by ext; simp
  have h11 : (1 : Matrix t t ℂ).map (starRingEnd ℂ) = 1 :=
    RingHom.map_one (RingHom.mapMatrix (starRingEnd ℂ))
  rw [h01, h10, h11]

end UnitarySimilitude

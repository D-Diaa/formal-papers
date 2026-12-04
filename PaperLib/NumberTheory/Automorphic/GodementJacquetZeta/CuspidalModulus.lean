/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.MatrixPoissonSummation.ParabolicRank
public import PaperLib.NumberTheory.Automorphic.GodementJacquetZeta.MellinContinuation
public import PaperLib.NumberTheory.AdelicTheta.AdelicFourier

/-!
# Global Adelic $\mathrm{GL}_n(\mathbb{A}_K)$ Modulus, Contragredient, and Cuspidal Vanishing

Algebraic, idelic, and parabolic foundations for standard automorphic zeta integrals on
$\mathrm{GL}_n(\mathbb{A}_K)$ over an arbitrary number field $K$ (Godement–Jacquet 1972,
Chapter II and Section 13, and Bump 1997, Section 3.3), building on `ParabolicRank`,
`MellinContinuation`, and `AdelicFourier` under standard Lean axioms:

1. **Global adelic $\mathrm{GL}_n(\mathbb{A}_K)$ determinant modulus and contragredient
   involution**: `contragredientGL` realizes $g \mapsto (g^{-1})^{\mathsf{T}}$ on
   $\mathrm{GL}_n(R)$ with $\det(\widetilde{g}) = (\det g)^{-1}$. Over any number field $K$,
   `glDiagonal K` embeds $\mathrm{GL}_n(K) \hookrightarrow \mathrm{GL}_n(\mathbb{A}_K)$ and
   `glAdelicModulus K` defines $|\det g|_{\mathbb{A}_K} > 0$ via `ideleNorm`, inverting under
   `contragredientGL` and satisfying Artin product-formula invariance on $\mathrm{GL}_n(K)$.
2. **Contragredient matrix coefficients and cuspidal vanishing on singular strata ($n \ge 2$)**:
   `contragredientCoeff` preserves uniform bounds and left $\mathrm{GL}_n(K)$-invariance
   (`IsLeftGLRatInvariant`). For cuspidal functions (`HasCuspidalUnipotentPeriods`), proper
   parabolic unipotent periods annihilate both the rank-$0$ origin orbital integral ($r = 1$,
   $n \ge 2$) and every singular non-zero stratum $0 < \mathrm{rank}(\gamma) < n$, whereas at
   $n = 1$ (`isEmpty_properParabolicRankOne`) no proper parabolic exists.

## Main declarations

- `GodementJacquet.StandardL.contragredientGL`,
  `GodementJacquet.StandardL.contragredientGL_involutive`,
  `GodementJacquet.StandardL.det_contragredientGL`,
  `GodementJacquet.StandardL.glDiagonal`,
  `GodementJacquet.StandardL.glAdelicModulus`,
  `GodementJacquet.StandardL.glAdelicModulus_contragredientGL`,
  `GodementJacquet.StandardL.glAdelicModulus_rat_eq_one`,
  `GodementJacquet.StandardL.glAdelicModulus_rat_mul_left`,
  `GodementJacquet.StandardL.glAdelicModulus_rat_mul_right`
- `GodementJacquet.StandardL.contragredientCoeff`,
  `GodementJacquet.StandardL.IsLeftGLRatInvariant`,
  `GodementJacquet.StandardL.AdelicUnipotentParam`,
  `GodementJacquet.StandardL.HasCuspidalUnipotentPeriods`,
  `GodementJacquet.StandardL.cuspidal_origin_orbital_vanishing`,
  `GodementJacquet.StandardL.adelic_singular_coset_unipotent_absorption`,
  `GodementJacquet.StandardL.cuspidal_singular_orbital_vanishing`,
  `GodementJacquet.StandardL.isEmpty_properParabolicRankOne`,
  `GodementJacquet.StandardL.hasCuspidalUnipotentPeriods_const_iff_of_two_le`
-/

public section

open Filter IsDedekindDomain MeasureTheory Metric NumberField Set
open scoped BigOperators ENNReal Matrix NNReal Topology
open scoped NumberField.AdeleRing NumberField.AdelicTheta.Global

namespace PaperLib.GodementJacquet.StandardL

/-! ### 1. Global adelic $\mathrm{GL}_n(\mathbb{A}_K)$ modulus and contragredient involution -/

section ContragredientAndModulus

/-- The contragredient group automorphism $g \mapsto (g^{-1})^{\mathsf{T}}$ on
$\mathrm{GL}_n(R)$ over any commutative ring $R$, bundled as a multiplicative equivalence. -/
@[expose]
def contragredientGL {n : ℕ} {R : Type*} [CommRing R] :
    Matrix.GeneralLinearGroup (Fin n) R ≃* Matrix.GeneralLinearGroup (Fin n) R where
  toFun g :=
    { val := (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R))ᵀ
      inv := (g : Matrix (Fin n) (Fin n) R)ᵀ
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  invFun g :=
    { val := (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R))ᵀ
      inv := (g : Matrix (Fin n) (Fin n) R)ᵀ
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  left_inv g := Units.ext (Matrix.transpose_transpose _)
  right_inv g := Units.ext (Matrix.transpose_transpose _)
  map_mul' g h := by
    apply Units.ext
    change (((g * h)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R)ᵀ = _
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
    rfl

/-- Underlying $n \times n$ matrix of `contragredientGL g` is $(g^{-1})^{\mathsf{T}}$. -/
@[simp]
theorem coe_contragredientGL {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    (contragredientGL g : Matrix (Fin n) (Fin n) R) =
      (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R))ᵀ := rfl

/-- Underlying matrix of `(contragredientGL g)⁻¹` is $g^{\mathsf{T}}$. -/
@[simp]
theorem coe_inv_contragredientGL {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    (((contragredientGL g)⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) = (g : Matrix (Fin n) (Fin n) R)ᵀ := rfl

/-- `contragredientGL` is equal to its own inverse equivalence. -/
@[simp]
theorem contragredientGL_symm {n : ℕ} {R : Type*} [CommRing R] :
    (contragredientGL (n := n) (R := R)).symm = contragredientGL := rfl

/-- Applying `contragredientGL` twice recovers `g`. -/
@[simp]
theorem contragredientGL_apply_contragredientGL {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    contragredientGL (contragredientGL g) = g :=
  Units.ext (Matrix.transpose_transpose _)

/-- `contragredientGL` is an involution on $\mathrm{GL}_n(R)$. -/
theorem contragredientGL_involutive {n : ℕ} {R : Type*} [CommRing R] :
    Function.Involutive (contragredientGL (n := n) (R := R)) :=
  fun g ↦ contragredientGL_apply_contragredientGL g

/-- `contragredientGL` fixes the identity element of $\mathrm{GL}_n(R)$. -/
@[simp]
theorem contragredientGL_one {n : ℕ} {R : Type*} [CommRing R] :
    contragredientGL (1 : Matrix.GeneralLinearGroup (Fin n) R) = 1 :=
  map_one contragredientGL

/-- `contragredientGL` is a group homomorphism with respect to multiplication. -/
theorem contragredientGL_mul {n : ℕ} {R : Type*} [CommRing R]
    (g h : Matrix.GeneralLinearGroup (Fin n) R) :
    contragredientGL (g * h) = contragredientGL g * contragredientGL h :=
  map_mul contragredientGL g h

/-- `contragredientGL` commutes with group inversion on $\mathrm{GL}_n(R)$. -/
theorem contragredientGL_inv {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    contragredientGL g⁻¹ = (contragredientGL g)⁻¹ :=
  map_inv contragredientGL g

/-- Determinant inversion identity $\det(\widetilde{g}) = (\det g)^{-1}$ in $R^\times$. -/
@[simp]
theorem det_contragredientGL {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix.GeneralLinearGroup.det (contragredientGL g) =
      (Matrix.GeneralLinearGroup.det g)⁻¹ := by
  apply Units.ext
  change (((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix (Fin n) (Fin n) R)ᵀ).det = _
  rw [Matrix.det_transpose]
  rfl

/-- Naturality of `contragredientGL` under any ring homomorphism $f : R \to+* S$. -/
theorem contragredientGL_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix.GeneralLinearGroup.map f (contragredientGL g) =
      contragredientGL (Matrix.GeneralLinearGroup.map f g) := by
  apply Units.ext
  ext i j
  have h_inv : Matrix.GeneralLinearGroup.map f g⁻¹ = (Matrix.GeneralLinearGroup.map f g)⁻¹ :=
    map_inv (Matrix.GeneralLinearGroup.map f) g
  change f (((contragredientGL g : Matrix (Fin n) (Fin n) R)) i j) =
    (((Matrix.GeneralLinearGroup.map f g)⁻¹ : Matrix.GeneralLinearGroup (Fin n) S) :
      Matrix (Fin n) (Fin n) S) j i
  rw [coe_contragredientGL, Matrix.transpose_apply, ← h_inv]
  rfl

/-- Canonical diagonal group embedding of $\mathrm{GL}_n(K)$ into $\mathrm{GL}_n(\mathbb{A}_K)$
induced by `algebraMap K (AdeleRing (𝓞 K) K)`. -/
@[expose]
noncomputable def glDiagonal (K : Type*) [Field K] [NumberField K] {n : ℕ} :
    Matrix.GeneralLinearGroup (Fin n) K →*
      Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K) :=
  Matrix.GeneralLinearGroup.map (algebraMap K (AdeleRing (𝓞 K) K))

/-- Definitional unfolding of `glDiagonal`. -/
theorem glDiagonal_def (K : Type*) [Field K] [NumberField K] {n : ℕ} :
    glDiagonal K (n := n) = Matrix.GeneralLinearGroup.map (algebraMap K (AdeleRing (𝓞 K) K)) :=
  rfl

/-- Entrywise evaluation of `glDiagonal K γ`. -/
@[simp]
theorem coe_glDiagonal_apply (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) K) (i j : Fin n) :
    (glDiagonal K γ : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) i j =
      algebraMap K (AdeleRing (𝓞 K) K) ((γ : Matrix (Fin n) (Fin n) K) i j) := rfl

/-- `glDiagonal K` is injective on $\mathrm{GL}_n(K)$. -/
theorem glDiagonal_injective (K : Type*) [Field K] [NumberField K] {n : ℕ} :
    Function.Injective (glDiagonal K (n := n)) := by
  intro γ₁ γ₂ hEq
  apply Units.ext
  ext i j
  have hij := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K) ↦
    (g : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) i j) hEq
  rw [coe_glDiagonal_apply, coe_glDiagonal_apply] at hij
  exact AdeleRing.algebraMap_injective (𝓞 K) K hij

/-- `contragredientGL` commutes with the diagonal rational embedding `glDiagonal K`. -/
theorem contragredientGL_glDiagonal (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) K) :
    contragredientGL (glDiagonal K γ) = glDiagonal K (contragredientGL γ) :=
  (contragredientGL_map (algebraMap K (AdeleRing (𝓞 K) K)) γ).symm

/-- The global idelic determinant modulus $|\det g|_{\mathbb{A}_K} \in \mathbb{R}$ on
$\mathrm{GL}_n(\mathbb{A}_K)$ over a number field $K$, defined via `ideleNorm`. -/
@[expose]
noncomputable def glAdelicModulus (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) : ℝ :=
  ((TauCeti.GlobalNumberFields.ideleNorm (Matrix.GeneralLinearGroup.det g) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `glAdelicModulus`. -/
theorem glAdelicModulus_def (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
    glAdelicModulus K g =
      ((TauCeti.GlobalNumberFields.ideleNorm (Matrix.GeneralLinearGroup.det g) : ℝ≥0) : ℝ) := rfl

/-- Strict positivity $|\det g|_{\mathbb{A}_K} > 0$ for all $g \in \mathrm{GL}_n(\mathbb{A}_K)$. -/
theorem glAdelicModulus_pos (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
    0 < glAdelicModulus K g := by
  rw [glAdelicModulus_def]
  exact NNReal.coe_pos.mpr
    (Units.ne_zero (TauCeti.GlobalNumberFields.ideleNorm
      (Matrix.GeneralLinearGroup.det g))).bot_lt

/-- Non-vanishing $|\det g|_{\mathbb{A}_K} \ne 0$ on $\mathrm{GL}_n(\mathbb{A}_K)$. -/
theorem glAdelicModulus_ne_zero (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
    glAdelicModulus K g ≠ 0 :=
  (glAdelicModulus_pos K g).ne'

/-- Normalization $|\det 1|_{\mathbb{A}_K} = 1$. -/
@[simp]
theorem glAdelicModulus_one (K : Type*) [Field K] [NumberField K] {n : ℕ} :
    glAdelicModulus K (1 : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) = 1 := by
  rw [glAdelicModulus_def, map_one, map_one, Units.val_one, NNReal.coe_one]

/-- Multiplicativity $|\det(g h)|_{\mathbb{A}_K} = |\det g|_{\mathbb{A}_K} |\det h|_{\mathbb{A}_K}$
on $\mathrm{GL}_n(\mathbb{A}_K)$. -/
theorem glAdelicModulus_mul (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (g h : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
    glAdelicModulus K (g * h) = glAdelicModulus K g * glAdelicModulus K h := by
  rw [glAdelicModulus_def, glAdelicModulus_def, glAdelicModulus_def,
    map_mul, map_mul, Units.val_mul, NNReal.coe_mul]

/-- Inversion law $|\det(g^{-1})|_{\mathbb{A}_K} = |\det g|_{\mathbb{A}_K}^{-1}$. -/
theorem glAdelicModulus_inv (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
    glAdelicModulus K g⁻¹ = (glAdelicModulus K g)⁻¹ := by
  rw [glAdelicModulus_def, glAdelicModulus_def,
    map_inv, map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv]

/-- Contragredient modulus inversion $|\det(\widetilde{g})|_{\mathbb{A}_K} =
|\det g|_{\mathbb{A}_K}^{-1}$ on $\mathrm{GL}_n(\mathbb{A}_K)$. -/
@[simp]
theorem glAdelicModulus_contragredientGL (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
    glAdelicModulus K (contragredientGL g) = (glAdelicModulus K g)⁻¹ := by
  rw [glAdelicModulus_def, glAdelicModulus_def, det_contragredientGL,
    map_inv, Units.val_inv_eq_inv_val, NNReal.coe_inv]

/-- Central idele scaling $|\det(a I_n)|_{\mathbb{A}_K} = |a|_{\mathbb{A}_K}^n$ for any idele
$a \in \mathbb{A}_K^\times$. -/
theorem glAdelicModulus_scalar (K : Type*) [Field K] [NumberField K] (n : ℕ)
    (a : IdeleGroup (𝓞 K) K) :
    glAdelicModulus K (Matrix.GeneralLinearGroup.scalar (Fin n) a) =
      (((TauCeti.GlobalNumberFields.ideleNorm a : ℝ≥0) : ℝ)) ^ n := by
  rw [glAdelicModulus_def, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
    map_pow, Units.val_pow_eq_pow_val, NNReal.coe_pow]

/-- **Artin Product-Formula Invariance on $\mathrm{GL}_n(K)$**: every diagonally embedded rational
matrix $\gamma \in \mathrm{GL}_n(K)$ has global idelic determinant modulus $1$. -/
@[simp]
theorem glAdelicModulus_rat_eq_one (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) K) :
    glAdelicModulus K (glDiagonal K γ) = 1 := by
  rw [glAdelicModulus_def, glDiagonal_def, Matrix.GeneralLinearGroup.map_det]
  change ((TauCeti.GlobalNumberFields.ideleNorm
    (IdeleGroup.unitEmbedding (𝓞 K) K (Matrix.GeneralLinearGroup.det γ)) : ℝ≥0) : ℝ) = 1
  rw [TauCeti.GlobalNumberFields.ideleNorm_unitEmbedding, Units.val_one, NNReal.coe_one]

/-- Left $\mathrm{GL}_n(K)$-invariance of `glAdelicModulus K`:
$|\det(\gamma g)|_{\mathbb{A}_K} = |\det g|_{\mathbb{A}_K}$. -/
@[simp]
theorem glAdelicModulus_rat_mul_left (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) K)
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
    glAdelicModulus K (glDiagonal K γ * g) = glAdelicModulus K g := by
  rw [glAdelicModulus_mul, glAdelicModulus_rat_eq_one, one_mul]

/-- Right $\mathrm{GL}_n(K)$-invariance of `glAdelicModulus K`:
$|\det(g \gamma)|_{\mathbb{A}_K} = |\det g|_{\mathbb{A}_K}$. -/
@[simp]
theorem glAdelicModulus_rat_mul_right (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) K)
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
    glAdelicModulus K (g * glDiagonal K γ) = glAdelicModulus K g := by
  rw [glAdelicModulus_mul, glAdelicModulus_rat_eq_one, mul_one]

/-- Complex norm-power inversion under `contragredientGL` for every $s \in \mathbb{C}$:
$|\det(\widetilde{g})|_{\mathbb{A}_K}^s = |\det g|_{\mathbb{A}_K}^{-s}$. -/
theorem normPower_glAdelicModulus_contragredientGL (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) (s : ℂ) :
    MellinContinuation.normPower (glAdelicModulus K (contragredientGL g)) s =
      MellinContinuation.normPower (glAdelicModulus K g) (-s) := by
  rw [glAdelicModulus_contragredientGL, MellinContinuation.normPower_inv (glAdelicModulus_pos K g)]

end ContragredientAndModulus

/-! ### 2. Contragredient matrix coefficients and cuspidal vanishing on singular strata -/

section CuspidalSingularVanishing

/-- The contragredient twist $\widetilde{\varphi}(g) := \varphi(\widetilde{g})$ of a function on
$\mathrm{GL}_n(R)$. -/
@[expose]
def contragredientCoeff {n : ℕ} {R E : Type*} [CommRing R]
    (φ : Matrix.GeneralLinearGroup (Fin n) R → E)
    (g : Matrix.GeneralLinearGroup (Fin n) R) : E :=
  φ (contragredientGL g)

/-- Definitional unfolding of `contragredientCoeff`. -/
theorem contragredientCoeff_def {n : ℕ} {R E : Type*} [CommRing R]
    (φ : Matrix.GeneralLinearGroup (Fin n) R → E) :
    contragredientCoeff φ = fun g ↦ φ (contragredientGL g) := rfl

/-- Pointwise evaluation of `contragredientCoeff`. -/
@[simp]
theorem contragredientCoeff_apply {n : ℕ} {R E : Type*} [CommRing R]
    (φ : Matrix.GeneralLinearGroup (Fin n) R → E)
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    contragredientCoeff φ g = φ (contragredientGL g) := rfl

/-- Applying `contragredientCoeff` twice returns the original function $\varphi$. -/
@[simp]
theorem contragredientCoeff_contragredientCoeff {n : ℕ} {R E : Type*} [CommRing R]
    (φ : Matrix.GeneralLinearGroup (Fin n) R → E) :
    contragredientCoeff (contragredientCoeff φ) = φ := by
  funext g
  simp [contragredientCoeff_apply]

/-- `contragredientCoeff` is an involution on functions $\mathrm{GL}_n(R) \to E$. -/
theorem contragredientCoeff_involutive {n : ℕ} {R E : Type*} [CommRing R] :
    Function.Involutive (contragredientCoeff (n := n) (R := R) (E := E)) :=
  fun φ ↦ contragredientCoeff_contragredientCoeff φ

/-- `contragredientCoeff` preserves any uniform norm bound $\|\varphi(g)\| \le M$. -/
theorem norm_contragredientCoeff_le {n : ℕ} {R E : Type*} [CommRing R]
    [SeminormedAddCommGroup E] {φ : Matrix.GeneralLinearGroup (Fin n) R → E} {M : ℝ}
    (hφ : ∀ g, ‖φ g‖ ≤ M) (g : Matrix.GeneralLinearGroup (Fin n) R) :
    ‖contragredientCoeff φ g‖ ≤ M :=
  hφ (contragredientGL g)

/-- Left $\mathrm{GL}_n(K)$-automorphy predicate on $\mathrm{GL}_n(\mathbb{A}_K)$:
$\varphi(\gamma g) = \varphi(g)$ for every $\gamma \in \mathrm{GL}_n(K)$. -/
@[expose]
def IsLeftGLRatInvariant (K : Type*) [Field K] [NumberField K] {n : ℕ} {E : Type*}
    (φ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K) → E) : Prop :=
  ∀ (γ : Matrix.GeneralLinearGroup (Fin n) K)
    (g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)),
    φ (glDiagonal K γ * g) = φ g

/-- Every constant function on $\mathrm{GL}_n(\mathbb{A}_K)$ is left
$\mathrm{GL}_n(K)$-invariant. -/
theorem isLeftGLRatInvariant_const (K : Type*) [Field K] [NumberField K] {n : ℕ} {E : Type*}
    (c : E) :
    IsLeftGLRatInvariant K
      (fun _ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K) ↦ c) :=
  fun _ _ ↦ rfl

/-- The global idelic determinant modulus $N_K(g) = |\det g|_{\mathbb{A}_K}$ is left
$\mathrm{GL}_n(K)$-invariant by Artin's product formula. -/
theorem isLeftGLRatInvariant_glAdelicModulus (K : Type*) [Field K] [NumberField K] {n : ℕ} :
    IsLeftGLRatInvariant K (glAdelicModulus K (n := n)) :=
  fun γ g ↦ glAdelicModulus_rat_mul_left K γ g

/-- `contragredientCoeff` preserves left $\mathrm{GL}_n(K)$-invariance. -/
theorem isLeftGLRatInvariant_contragredientCoeff (K : Type*) [Field K] [NumberField K]
    {n : ℕ} {E : Type*}
    {φ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K) → E}
    (hφ : IsLeftGLRatInvariant K φ) :
    IsLeftGLRatInvariant K (contragredientCoeff φ) := by
  intro γ g
  rw [contragredientCoeff_apply, contragredientCoeff_apply, contragredientGL_mul,
    contragredientGL_glDiagonal, hφ (contragredientGL γ) (contragredientGL g)]

/-- `contragredientCoeff φ` is left $\mathrm{GL}_n(K)$-invariant iff $\varphi$ is. -/
theorem isLeftGLRatInvariant_contragredientCoeff_iff (K : Type*) [Field K] [NumberField K]
    {n : ℕ} {E : Type*}
    (φ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K) → E) :
    IsLeftGLRatInvariant K (contragredientCoeff φ) ↔ IsLeftGLRatInvariant K φ := by
  refine ⟨fun h ↦ ?_, isLeftGLRatInvariant_contragredientCoeff K⟩
  have h_inv := isLeftGLRatInvariant_contragredientCoeff K h
  rwa [contragredientCoeff_contragredientCoeff] at h_inv

/-- Coordinate parameter space $\{i < r\} \to \{r \le j\} \to \mathbb{A}_K$ of the unipotent
radical $U_{r, n-r}(\mathbb{A}_K)$ (equipped automatically with the product Borel measurable space)
feeding `ParabolicRank.maximalUnipotentUnit n r (Matrix.of B)`. -/
abbrev AdelicUnipotentParam (K : Type*) [Field K] [NumberField K] (n r : ℕ) :=
  {i : Fin n // i.1 < r} → {j : Fin n // r ≤ j.1} → AdeleRing (𝓞 K) K

/-- Cuspidal unipotent-period vanishing on $\mathrm{GL}_n(\mathbb{A}_K)$ across all proper
standard maximal parabolics $0 < r < n$. -/
@[expose]
def HasCuspidalUnipotentPeriods (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (μU : ∀ r : ℕ, Measure (AdelicUnipotentParam K n r))
    (φ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K) → ℂ) : Prop :=
  IsLeftGLRatInvariant K φ ∧
    ∀ r : ℕ, 0 < r → r < n →
      ∀ x : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K),
        (∫ B : AdelicUnipotentParam K n r,
          φ (ParabolicRank.maximalUnipotentUnit n r (Matrix.of B) * x) ∂(μU r)) = 0

/-- Diagonal ring embedding $\mathrm{Mat}_n(K) \hookrightarrow \mathrm{Mat}_n(\mathbb{A}_K)$. -/
@[expose]
noncomputable def matDiagonal (K : Type*) [Field K] [NumberField K] {n : ℕ} :
    Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) :=
  RingHom.mapMatrix (algebraMap K (AdeleRing (𝓞 K) K))

/-- Definitional unfolding of `matDiagonal`. -/
theorem matDiagonal_def (K : Type*) [Field K] [NumberField K] {n : ℕ} :
    matDiagonal K (n := n) = RingHom.mapMatrix (algebraMap K (AdeleRing (𝓞 K) K)) := rfl

/-- Compatibility between `glDiagonal` and `matDiagonal` on underlying $n \times n$ matrices. -/
theorem coe_glDiagonal_eq_matDiagonal (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin n) K) :
    (glDiagonal K γ : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) =
      matDiagonal K (γ : Matrix (Fin n) (Fin n) K) := rfl

/-- `matDiagonal K` carries the rational rank-$r$ projector $E_{n, r}(K)$ to the adelic rank-$r$
projector $E_{n, r}(\mathbb{A}_K)$. -/
theorem matDiagonal_rankProjector (K : Type*) [Field K] [NumberField K] (n r : ℕ) :
    matDiagonal K (ParabolicRank.rankProjector n r K) =
      ParabolicRank.rankProjector n r (AdeleRing (𝓞 K) K) := by
  ext i j
  change algebraMap K (AdeleRing (𝓞 K) K) (ParabolicRank.rankProjector n r K i j) =
    ParabolicRank.rankProjector n r (AdeleRing (𝓞 K) K) i j
  rw [ParabolicRank.rankProjector_apply, ParabolicRank.rankProjector_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i.1 < r
    · simp [hi]
    · simp [hi]
  · simp [hij]

private lemma adelic_rankProjector_row_eq (K : Type*) [Field K] [NumberField K] {n r : ℕ}
    {γ : Matrix (Fin n) (Fin n) K} {g₀ : Matrix.GeneralLinearGroup (Fin n) K}
    (hg₀ : ParabolicRank.rankProjector n r K *
      (((g₀⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) * γ) =
      ((g₀⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) * γ) :
    ParabolicRank.rankProjector n r (AdeleRing (𝓞 K) K) *
      ((((glDiagonal K g₀)⁻¹ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
        Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) * matDiagonal K γ) =
      (((glDiagonal K g₀)⁻¹ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
        Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) * matDiagonal K γ := by
  have hMap := congrArg (matDiagonal K) hg₀
  rw [map_mul, map_mul, matDiagonal_rankProjector] at hMap
  have hInvEq : glDiagonal K g₀⁻¹ = (glDiagonal K g₀)⁻¹ := map_inv (glDiagonal K) g₀
  rwa [← coe_glDiagonal_eq_matDiagonal, hInvEq] at hMap

/-- **Cuspidal Vanishing on the Origin Stratum ($\mathrm{rank}(\gamma) = 0$, $n \ge 2$)**:
for $n \ge 2$, the proper maximal parabolic $P_{1, n-1}$ ($0 < 1 < n$) stabilizes $0$ under both
left and right unipotent translates, and cuspidality along $U_{1, n-1}(\mathbb{A}_K)$ annihilates
both origin orbital integrals. -/
theorem cuspidal_origin_orbital_vanishing (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (hn : 2 ≤ n) (μU : ∀ r : ℕ, Measure (AdelicUnipotentParam K n r))
    {φ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K) → ℂ}
    (hφ : HasCuspidalUnipotentPeriods K μU φ)
    (Φ : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ)
    (x : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
    (0 < 1 ∧ 1 < n) ∧
    (∫ B : AdelicUnipotentParam K n 1,
      Φ (0 * ((ParabolicRank.maximalUnipotentUnit n 1 (Matrix.of B) * x :
          Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
          Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K))) *
        φ (ParabolicRank.maximalUnipotentUnit n 1 (Matrix.of B) * x) ∂(μU 1)) = 0 ∧
    (∫ B : AdelicUnipotentParam K n 1,
      Φ ((((ParabolicRank.maximalUnipotentUnit n 1 (Matrix.of B) * x)⁻¹ :
          Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
          Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) * 0) *
        φ (ParabolicRank.maximalUnipotentUnit n 1 (Matrix.of B) * x) ∂(μU 1)) = 0 := by
  have hr1_lt : 1 < n := lt_of_lt_of_le one_lt_two hn
  have h_period := hφ.2 1 zero_lt_one hr1_lt x
  refine ⟨⟨zero_lt_one, hr1_lt⟩, ?_, ?_⟩
  · simp_rw [Matrix.zero_mul]
    rw [MeasureTheory.integral_const_mul, h_period, mul_zero]
  · simp_rw [Matrix.mul_zero]
    rw [MeasureTheory.integral_const_mul, h_period, mul_zero]

/-- **Adelic Singular Parabolic Coset Unipotent Absorption ($0 < \mathrm{rank}(\gamma) < n$)**:
every singular non-zero matrix $\gamma \in \mathrm{Mat}_n(K)$ of rank $r$ determines a unique left
coset $c \in \mathrm{GL}_n(K) / P_{r, n-r}(K)$ whose representatives conjugate every adelic
unipotent $u \in U_{r, n-r}(\mathbb{A}_K)$ into the left stabilizer of
$\mathrm{matDiagonal}\,K\,\gamma$. -/
theorem adelic_singular_coset_unipotent_absorption (K : Type*) [Field K] [NumberField K] {n : ℕ}
    {γ : Matrix (Fin n) (Fin n) K} (hγ : γ ∈ ParabolicRank.singularRankStrata n K) :
    ∃! c : Matrix.GeneralLinearGroup (Fin n) K ⧸ ParabolicRank.maximalParabolicSubgroup n γ.rank K,
      ∀ g₀ : Matrix.GeneralLinearGroup (Fin n) K,
        QuotientGroup.mk g₀ = c →
          ParabolicRank.rankProjector n γ.rank K *
            (((g₀⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) * γ) =
            ((g₀⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) * γ ∧
          ∀ u ∈ ParabolicRank.maximalUnipotentSubgroup n γ.rank (AdeleRing (𝓞 K) K),
            ((glDiagonal K g₀ * u * (glDiagonal K g₀)⁻¹ :
              Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
              Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) * matDiagonal K γ =
              matDiagonal K γ := by
  obtain ⟨_, hrn⟩ := ParabolicRank.mem_singularRankStrata_iff.mp hγ
  obtain ⟨c, hcHold, hcUniq⟩ :=
    ParabolicRank.existsUnique_parabolicCoset_of_rank_eq (le_of_lt hrn) (rfl : γ.rank = γ.rank)
  refine ⟨c, ?_, ?_⟩
  · intro g₀ hg₀
    obtain ⟨hRowK, _⟩ := hcHold g₀ hg₀
    refine ⟨hRowK, fun u hu ↦ ?_⟩
    have hAbsorb := ParabolicRank.coe_mem_maximalUnipotent_mul_of_rankProjector_mul_eq_self
      hu (adelic_rankProjector_row_eq K hRowK)
    calc
      ((glDiagonal K g₀ * u * (glDiagonal K g₀)⁻¹ :
          Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
          Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) * matDiagonal K γ
          = (glDiagonal K g₀ : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
              ((u : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
                ((((glDiagonal K g₀)⁻¹ :
                  Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
                  Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) * matDiagonal K γ)) := by
            simp [Matrix.mul_assoc]
      _ = (glDiagonal K g₀ : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
            ((((glDiagonal K g₀)⁻¹ :
              Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
              Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) * matDiagonal K γ) := by
            rw [hAbsorb]
      _ = matDiagonal K γ := by simp [← Matrix.mul_assoc]
  · intro c' hc'
    apply hcUniq c'
    intro g₀ hg₀
    obtain ⟨hRowK, _⟩ := hc' g₀ hg₀
    exact ⟨hRowK, fun u hu ↦
      ParabolicRank.coe_mem_maximalUnipotent_mul_of_rankProjector_mul_eq_self hu hRowK⟩

/-- **Cuspidal Vanishing on All Singular Non-Zero Strata ($0 < \mathrm{rank}(\gamma) < n$)**:
for every singular non-zero $\gamma \in \mathrm{Mat}_n(K)$ and parabolic coset representative
$g_0 \in \mathrm{GL}_n(K)$ stabilizing the row space of $\gamma$, the conjugated unipotent orbital
integral along $y(B) = g_0 U_{n, r}(B) g_0^{-1} x$ vanishes identically for every cuspidal
$\varphi$. -/
theorem cuspidal_singular_orbital_vanishing (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (μU : ∀ r : ℕ, Measure (AdelicUnipotentParam K n r))
    {φ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K) → ℂ}
    (hφ : HasCuspidalUnipotentPeriods K μU φ)
    {γ : Matrix (Fin n) (Fin n) K} (hγ : γ ∈ ParabolicRank.singularRankStrata n K)
    {g₀ : Matrix.GeneralLinearGroup (Fin n) K}
    (hg₀ : ParabolicRank.rankProjector n γ.rank K *
        (((g₀⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) * γ) =
      ((g₀⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) * γ)
    (Φ : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K) → ℂ)
    (x : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
    (∫ B : AdelicUnipotentParam K n γ.rank,
      Φ ((((glDiagonal K g₀ * ParabolicRank.maximalUnipotentUnit n γ.rank (Matrix.of B) *
              (glDiagonal K g₀)⁻¹ * x)⁻¹ :
            Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
            Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) * matDiagonal K γ) *
        φ (glDiagonal K g₀ * ParabolicRank.maximalUnipotentUnit n γ.rank (Matrix.of B) *
            (glDiagonal K g₀)⁻¹ * x) ∂(μU γ.rank)) = 0 := by
  obtain ⟨hr0, hrn⟩ := ParabolicRank.mem_singularRankStrata_iff.mp hγ
  have hRowAdelic := adelic_rankProjector_row_eq K hg₀
  have hIntegrand : ∀ B : AdelicUnipotentParam K n γ.rank,
      Φ ((((glDiagonal K g₀ * ParabolicRank.maximalUnipotentUnit n γ.rank (Matrix.of B) *
              (glDiagonal K g₀)⁻¹ * x)⁻¹ :
            Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
            Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) * matDiagonal K γ) *
        φ (glDiagonal K g₀ * ParabolicRank.maximalUnipotentUnit n γ.rank (Matrix.of B) *
            (glDiagonal K g₀)⁻¹ * x) =
      Φ (((x⁻¹ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
            Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) * matDiagonal K γ) *
        φ (ParabolicRank.maximalUnipotentUnit n γ.rank (Matrix.of B) *
          ((glDiagonal K g₀)⁻¹ * x)) := by
    intro B
    let u := ParabolicRank.maximalUnipotentUnit n γ.rank (Matrix.of B)
    have hu_inv_mem :
        u⁻¹ ∈ ParabolicRank.maximalUnipotentSubgroup n γ.rank (AdeleRing (𝓞 K) K) :=
      (ParabolicRank.maximalUnipotentSubgroup n γ.rank (AdeleRing (𝓞 K) K)).inv_mem
        (ParabolicRank.maximalUnipotentUnit_mem_maximalUnipotentSubgroup n γ.rank (Matrix.of B))
    have hAbsInv :=
      ParabolicRank.coe_mem_maximalUnipotent_mul_of_rankProjector_mul_eq_self hu_inv_mem hRowAdelic
    have hGroupInv :
        (glDiagonal K g₀ * u * (glDiagonal K g₀)⁻¹ * x)⁻¹ =
          x⁻¹ * glDiagonal K g₀ * u⁻¹ * (glDiagonal K g₀)⁻¹ := by
      simp [_root_.mul_inv_rev, mul_assoc]
    have hMatArg :
        (((glDiagonal K g₀ * u * (glDiagonal K g₀)⁻¹ * x)⁻¹ :
            Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
            Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) * matDiagonal K γ =
          ((x⁻¹ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
            Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) * matDiagonal K γ := by
      calc
        (((glDiagonal K g₀ * u * (glDiagonal K g₀)⁻¹ * x)⁻¹ :
            Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
            Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) * matDiagonal K γ
            = ((x⁻¹ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
                Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
              ((glDiagonal K g₀ : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
                ((u⁻¹ : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
                  ((((glDiagonal K g₀)⁻¹ :
                    Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
                    Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) * matDiagonal K γ))) := by
              rw [hGroupInv]
              simp [Matrix.mul_assoc]
        _ = ((x⁻¹ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
              Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
            ((glDiagonal K g₀ : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) *
              ((((glDiagonal K g₀)⁻¹ :
                Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
                Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) * matDiagonal K γ)) := by
              rw [← Matrix.coe_units_inv, hAbsInv]
        _ = ((x⁻¹ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
              Matrix (Fin n) (Fin n) (AdeleRing (𝓞 K) K)) * matDiagonal K γ := by
              simp [← Matrix.mul_assoc]
    have hAssoc :
        glDiagonal K g₀ * u * (glDiagonal K g₀)⁻¹ * x =
          glDiagonal K g₀ * (u * ((glDiagonal K g₀)⁻¹ * x)) := by simp [mul_assoc]
    have hPhiArg :
        φ (glDiagonal K g₀ * u * (glDiagonal K g₀)⁻¹ * x) =
          φ (u * ((glDiagonal K g₀)⁻¹ * x)) := by
      rw [hAssoc, hφ.1 g₀ (u * ((glDiagonal K g₀)⁻¹ * x))]
    dsimp only [u] at hMatArg hPhiArg
    rw [hMatArg, hPhiArg]
  simp_rw [hIntegrand]
  rw [MeasureTheory.integral_const_mul, hφ.2 γ.rank hr0 hrn ((glDiagonal K g₀)⁻¹ * x), mul_zero]

/-- **Rank-One Parabolic Vacuity ($\mathrm{GL}_1$, Tate's Thesis)**: at $n = 1$, there exists no
proper parabolic rank $0 < r < 1$. -/
theorem isEmpty_properParabolicRankOne : IsEmpty {r : ℕ // 0 < r ∧ r < 1} :=
  ⟨fun ⟨_, _hr0, _hr1⟩ ↦ by omega⟩

/-- `{r : ℕ // 0 < r ∧ r < n}` is empty if and only if $n \le 1$. -/
theorem isEmpty_properParabolicRank_iff {n : ℕ} :
    IsEmpty {r : ℕ // 0 < r ∧ r < n} ↔ n ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ ⟨fun ⟨_, _hr0, _hrn⟩ ↦ by omega⟩⟩
  by_contra hlt
  have hn2 : 2 ≤ n := by omega
  exact h.false ⟨1, zero_lt_one, lt_of_lt_of_le one_lt_two hn2⟩

/-- A proper maximal parabolic rank $0 < r < n$ exists if and only if $n \ge 2$. -/
theorem nonempty_properParabolicRank_iff {n : ℕ} :
    Nonempty {r : ℕ // 0 < r ∧ r < n} ↔ 2 ≤ n := by
  rw [← not_isEmpty_iff, isEmpty_properParabolicRank_iff]
  omega

/-- For $n \le 1$, there are no intermediate singular non-zero matrices:
`ParabolicRank.singularRankStrata n F = ∅`. -/
theorem singularRankStrata_eq_empty_of_le_one {n : ℕ} (hn : n ≤ 1) (F : Type*) [Field F] :
    ParabolicRank.singularRankStrata n F = ∅ := by
  ext γ
  simp only [ParabolicRank.mem_singularRankStrata_iff, Set.mem_empty_iff_false, iff_false]
  omega

/-- The zero function on $\mathrm{GL}_n(\mathbb{A}_K)$ has cuspidal unipotent periods for every
$n \in \mathbb{N}$ and family of unipotent measures $\mu_U$. -/
theorem hasCuspidalUnipotentPeriods_zero (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (μU : ∀ r : ℕ, Measure (AdelicUnipotentParam K n r)) :
    HasCuspidalUnipotentPeriods K μU (fun _ ↦ 0) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ by simp⟩

/-- Scalar multiplication preserves `HasCuspidalUnipotentPeriods`. -/
theorem hasCuspidalUnipotentPeriods_smul (K : Type*) [Field K] [NumberField K] {n : ℕ}
    (μU : ∀ r : ℕ, Measure (AdelicUnipotentParam K n r)) (c : ℂ)
    {φ : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K) → ℂ}
    (hφ : HasCuspidalUnipotentPeriods K μU φ) :
    HasCuspidalUnipotentPeriods K μU (fun g ↦ c * φ g) := by
  refine ⟨fun γ g ↦ ?_, fun r hr0 hrn x ↦ ?_⟩
  · dsimp only
    rw [hφ.1 γ g]
  · rw [MeasureTheory.integral_const_mul, hφ.2 r hr0 hrn x, mul_zero]

/-- At $n = 1$ ($\mathrm{GL}_1$, Tate's thesis), the unipotent-period condition in
`HasCuspidalUnipotentPeriods` is vacuous, so every left $K^\times$-invariant function (including
nonzero constants) satisfies `HasCuspidalUnipotentPeriods`. -/
theorem hasCuspidalUnipotentPeriods_rank_one_iff (K : Type*) [Field K] [NumberField K]
    (μU : ∀ r : ℕ, Measure (AdelicUnipotentParam K 1 r))
    (φ : Matrix.GeneralLinearGroup (Fin 1) (AdeleRing (𝓞 K) K) → ℂ) :
    HasCuspidalUnipotentPeriods K μU φ ↔ IsLeftGLRatInvariant K φ :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hr0 hr1 _ ↦ by omega⟩⟩

/-- At $n = 1$ ($\mathrm{GL}_1$), every complex modulus power $g \mapsto |\det g|_{\mathbb{A}_K}^s$
is left $K^\times$-invariant and nowhere vanishing, providing an uncountable family of non-constant
witnesses of `HasCuspidalUnipotentPeriods`. -/
theorem hasCuspidalUnipotentPeriods_normPower_rank_one (K : Type*) [Field K] [NumberField K]
    (μU : ∀ r : ℕ, Measure (AdelicUnipotentParam K 1 r)) (s : ℂ) :
    HasCuspidalUnipotentPeriods K μU
      (fun g : Matrix.GeneralLinearGroup (Fin 1) (AdeleRing (𝓞 K) K) ↦
        MellinContinuation.normPower (glAdelicModulus K g) s) :=
  (hasCuspidalUnipotentPeriods_rank_one_iff K μU _).mpr fun γ g ↦ by
    rw [glAdelicModulus_rat_mul_left]

/-- Every upper-block unipotent matrix $u \in U_{r, n-r}(\mathbb{A}_K)$ has determinant $1$, hence
preserves `glAdelicModulus K` upon left multiplication. -/
theorem glAdelicModulus_maximalUnipotentUnit_mul (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (r : ℕ) (B : AdelicUnipotentParam K n r)
    (x : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K)) :
    glAdelicModulus K (ParabolicRank.maximalUnipotentUnit n r (Matrix.of B) * x) =
      glAdelicModulus K x := by
  have hu_det :
      Matrix.GeneralLinearGroup.det (ParabolicRank.maximalUnipotentUnit n r (Matrix.of B)) = 1 := by
    apply Units.ext
    exact ParabolicRank.det_maximalUnipotentMatrix_eq_one n r (Matrix.of B)
  rw [glAdelicModulus_mul, glAdelicModulus_def, hu_det, map_one, Units.val_one, NNReal.coe_one,
    one_mul]

/-- For $n \ge 2$ and any finite non-zero unipotent period measure on $U_{1, n-1}(\mathbb{A}_K)$,
any 1-dimensional twist $\varphi(g) = F(|\det g|_{\mathbb{A}_K})$ factoring through the global
determinant modulus has cuspidal unipotent periods iff it vanishes identically. -/
theorem hasCuspidalUnipotentPeriods_comp_glAdelicModulus_iff_of_two_le
    (K : Type*) [Field K] [NumberField K] {n : ℕ} (hn : 2 ≤ n)
    (μU : ∀ r : ℕ, Measure (AdelicUnipotentParam K n r))
    (h_ne_zero : μU 1 Set.univ ≠ 0) (h_ne_top : μU 1 Set.univ ≠ ⊤)
    (F : ℝ → ℂ) :
    HasCuspidalUnipotentPeriods K μU (fun g ↦ F (glAdelicModulus K g)) ↔
      ∀ g : Matrix.GeneralLinearGroup (Fin n) (AdeleRing (𝓞 K) K),
        F (glAdelicModulus K g) = 0 := by
  refine ⟨fun hF g ↦ ?_, fun hF ↦ ?_⟩
  · have h_int := hF.2 1 zero_lt_one (lt_of_lt_of_le one_lt_two hn) g
    simp_rw [glAdelicModulus_maximalUnipotentUnit_mul] at h_int
    rw [MeasureTheory.integral_const, Complex.real_smul] at h_int
    have h_pos : (0 : ℝ) < (μU 1 Set.univ).toReal := ENNReal.toReal_pos h_ne_zero h_ne_top
    have h_cast_ne : (((μU 1 Set.univ).toReal : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr h_pos.ne'
    exact (mul_eq_zero.mp h_int).resolve_left h_cast_ne
  · have hzero : (fun g ↦ F (glAdelicModulus K g)) = fun _ ↦ (0 : ℂ) := funext hF
    rw [hzero]
    exact hasCuspidalUnipotentPeriods_zero K μU

/-- For $n \ge 2$ and any finite non-zero unipotent period measure on $U_{1, n-1}(\mathbb{A}_K)$,
a constant function $\varphi \equiv c$ satisfies `HasCuspidalUnipotentPeriods` iff $c = 0$. -/
theorem hasCuspidalUnipotentPeriods_const_iff_of_two_le (K : Type*) [Field K] [NumberField K]
    {n : ℕ} (hn : 2 ≤ n) (μU : ∀ r : ℕ, Measure (AdelicUnipotentParam K n r))
    (h_ne_zero : μU 1 Set.univ ≠ 0) (h_ne_top : μU 1 Set.univ ≠ ⊤) (c : ℂ) :
    HasCuspidalUnipotentPeriods K μU (fun _ ↦ c) ↔ c = 0 := by
  rw [hasCuspidalUnipotentPeriods_comp_glAdelicModulus_iff_of_two_le K hn μU h_ne_zero h_ne_top
    (fun _ ↦ c)]
  exact ⟨fun h ↦ h 1, fun hc _ ↦ hc⟩

end CuspidalSingularVanishing

end PaperLib.GodementJacquet.StandardL

end

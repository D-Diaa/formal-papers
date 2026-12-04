module

public import PaperLib.NumberTheory.WhittakerShimuraKummerEisenstein.HermitianConeGamma
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Basic
public import TauCeti.MeasureTheory.Measure.HermitianMatrix.Lebesgue

import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Shimura Confluent Hypergeometric Integral on Hermitian Tube Domains

This module defines Shimura's confluent hypergeometric integrand and integral $\Xi(Y, \beta; k, s)$
on the space $\mathrm{Herm}_n(\mathbb{C})$ of $n \times n$ complex Hermitian matrices, and proves
absolute integrability in the half-plane $k + 2 \mathrm{Re}(s) > 2n - 1$.

## Main declarations

* `SiegelEisenstein.det_add_I_herm_ne_zero`, `SiegelEisenstein.det_add_I_posDef_ne_zero`,
  `SiegelEisenstein.det_add_I_posDef_mul_sub_I`: nonvanishing and positivity of
  $\det(X + i Y) \det(X - i Y) = |\det(X + i Y)|^2$ for $Y \in \mathrm{Herm}_n^+(\mathbb{C})$.
* `SiegelEisenstein.shimuraXiIntegrand`, `SiegelEisenstein.shimuraXi`: Shimura's confluent
  hypergeometric integrand and integral over $\mathrm{Herm}_n(\mathbb{C})$.
* `SiegelEisenstein.integrable_shimuraXiIntegrand`: absolute integrability for
  $2n - 1 < k + 2 \mathrm{Re}(s)$.

## Source correspondence

* G. Shimura, *Confluent hypergeometric functions on tube domains*, Math. Ann. 260 (1982),
  269–302; G. Shimura, *Euler Products and Eisenstein Series*, CBMS 93, AMS, 1997.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Matrix Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal RealInnerProductSpace

namespace SiegelEisenstein

section DeterminantPositivity

private lemma unitary_conjTranspose_mul' {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2

private lemma unitary_mul_conjTranspose' {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private lemma det_unitary_conj_diag' {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (d : Fin n → ℂ) :
    ((U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal d *
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ).det = ∏ i : Fin n, d i := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hUU : (U : Matrix (Fin n) (Fin n) ℂ).det *
      (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det = 1 := by
    rw [← Matrix.det_mul, unitary_mul_conjTranspose' U, Matrix.det_one]
  calc (U : Matrix (Fin n) (Fin n) ℂ).det * (∏ i, d i) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det
      = ((U : Matrix (Fin n) (Fin n) ℂ).det * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det) *
          ∏ i, d i := by ring
    _ = ∏ i, d i := by rw [hUU, one_mul]

private lemma herm_add_I_spectral {n : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    let hW := isHermitian_coe W
    let U := hW.eigenvectorUnitary
    let eig := hW.eigenvalues
    ((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1) =
      (U : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i ↦ (eig i : ℂ) + Complex.I) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ ∧
    ((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det =
      ∏ i : Fin n, ((eig i : ℂ) + Complex.I) := by
  intro hW U eig
  have hspec : (W : Matrix (Fin n) (Fin n) ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i ↦ (eig i : ℂ)) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hs := hW.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
    exact hs
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ) * 1 * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [Matrix.mul_one, unitary_mul_conjTranspose' U]
  have hdiag : Matrix.diagonal (fun i ↦ (eig i : ℂ) + Complex.I) =
      Matrix.diagonal (fun i ↦ (eig i : ℂ)) + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hmat : ((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1) =
      (U : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i ↦ (eig i : ℂ) + Complex.I) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← h1, ← hspec]
  refine ⟨hmat, ?_⟩
  rw [hmat]
  exact det_unitary_conj_diag' U (fun i ↦ (eig i : ℂ) + Complex.I)

/-- For any Hermitian matrix $W$, $\det(W + i I_n) \ne 0$. -/
theorem det_add_I_herm_ne_zero {n : ℕ}
    (W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    ((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det ≠ 0 := by
  rw [(herm_add_I_spectral W).2, Finset.prod_ne_zero_iff]
  intro i _ h0
  have him := congrArg Complex.im h0
  simp at him

private lemma posDef_add_I_det_factor {n : ℕ}
    {Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} (hY : Y ∈ hermPosDefSet n) :
    ∃ (r : Fin n → ℝ) (U : Matrix.unitaryGroup (Fin n) ℂ),
      (∀ i, 0 < r i) ∧
      ∀ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
        let W := hermDiagCongr r ((Matrix.UnitaryGroup.hermitianConj U).symm X)
        ((X : Matrix (Fin n) (Fin n) ℂ) + Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det =
          (Y : Matrix (Fin n) (Fin n) ℂ).det *
            ((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det := by
  have hYpos : (Y : Matrix (Fin n) (Fin n) ℂ).PosDef := mem_hermPosDefSet_iff.mp hY
  let U := hYpos.1.eigenvectorUnitary
  let eig := hYpos.1.eigenvalues
  have heig_pos : ∀ i, 0 < eig i := hYpos.eigenvalues_pos
  let r : Fin n → ℝ := fun i ↦ (Real.sqrt (eig i))⁻¹
  have hr_pos : ∀ i, 0 < r i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (heig_pos i))
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (eig i) : ℂ))
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i ↦ (r i : ℂ))
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : (Real.sqrt (eig i) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (heig_pos i)).ne'
      simp [r, hne]
    · simp [hij]
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : (Real.sqrt (eig i) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (heig_pos i)).ne'
      simp [r, hne]
    · simp [hij]
  have hY_fact : (Y : Matrix (Fin n) (Fin n) ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ) * (Dinv * Dinv) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    have hsp := hYpos.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hsp
    have hD2 : Dinv * Dinv = Matrix.diagonal (RCLike.ofReal ∘ eig) := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Function.comp_apply, Matrix.diagonal_apply_eq]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (heig_pos i).le]
        rfl
      · simp [hij]
    rw [hD2]
    exact hsp
  have hY_det : (Y : Matrix (Fin n) (Fin n) ℂ).det = Dinv.det * Dinv.det := by
    rw [hY_fact, Matrix.det_mul, Matrix.det_mul]
    have hUU : (U : Matrix (Fin n) (Fin n) ℂ).det * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det = 1 := by
      rw [← Matrix.det_mul, unitary_mul_conjTranspose' U, Matrix.det_one]
    calc (U : Matrix (Fin n) (Fin n) ℂ).det * (Dinv * Dinv).det *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det
        = ((U : Matrix (Fin n) (Fin n) ℂ).det * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det) *
            (Dinv * Dinv).det := by ring
      _ = Dinv.det * Dinv.det := by rw [hUU, one_mul, Matrix.det_mul]
  refine ⟨r, U, hr_pos, fun X ↦ ?_⟩
  let W := hermDiagCongr r ((Matrix.UnitaryGroup.hermitianConj U).symm X)
  have hW_coe : (W : Matrix (Fin n) (Fin n) ℂ) =
      D * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (X : Matrix (Fin n) (Fin n) ℂ) *
        (U : Matrix (Fin n) (Fin n) ℂ) * D := by
    dsimp only [W]
    have hdiag : ((hermDiagCongr r ((Matrix.UnitaryGroup.hermitianConj U).symm X) :
        selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
        D * ((Matrix.UnitaryGroup.hermitianConj U).symm X : Matrix (Fin n) (Fin n) ℂ) * D := by
      ext i j
      simp [hermDiagCongr_apply, D, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]
    rw [hdiag, Matrix.UnitaryGroup.coe_hermitianConj_symm_apply]
    simp only [Matrix.mul_assoc]
  have hX_fact : (X : Matrix (Fin n) (Fin n) ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ) * (Dinv * (W : Matrix (Fin n) (Fin n) ℂ) * Dinv) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [hW_coe]
    symm
    calc (U : Matrix (Fin n) (Fin n) ℂ) * (Dinv * (D * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ *
            (X : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) * D) * Dinv) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ
        = ((U : Matrix (Fin n) (Fin n) ℂ) * (Dinv * D) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) *
            (X : Matrix (Fin n) (Fin n) ℂ) *
            ((U : Matrix (Fin n) (Fin n) ℂ) * (D * Dinv) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = (X : Matrix (Fin n) (Fin n) ℂ) := by
          rw [hDinvD, hDD, Matrix.mul_one, unitary_mul_conjTranspose' U,
            Matrix.one_mul, Matrix.mul_one]
  have hXY_fact : ((X : Matrix (Fin n) (Fin n) ℂ) +
      Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)) =
      (U : Matrix (Fin n) (Fin n) ℂ) *
        (Dinv * ((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1) * Dinv) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
    rw [hX_fact, hY_fact]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [hXY_fact, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
  have hUU : (U : Matrix (Fin n) (Fin n) ℂ).det * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det = 1 := by
    rw [← Matrix.det_mul, unitary_mul_conjTranspose' U, Matrix.det_one]
  calc (U : Matrix (Fin n) (Fin n) ℂ).det *
        (Dinv.det * ((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det * Dinv.det) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det
      = ((U : Matrix (Fin n) (Fin n) ℂ).det * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ.det) *
          (Dinv.det * Dinv.det) *
          ((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det := by ring
    _ = (Y : Matrix (Fin n) (Fin n) ℂ).det *
          ((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det := by
        rw [hUU, one_mul, ← hY_det]

/-- For $X \in \mathrm{Herm}_n(\mathbb{C})$ and $Y \in \mathrm{Herm}_n^+(\mathbb{C})$,
$\det(X + i Y) \ne 0$. -/
theorem det_add_I_posDef_ne_zero {n : ℕ}
    {Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} (hY : Y ∈ hermPosDefSet n)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    ((X : Matrix (Fin n) (Fin n) ℂ) + Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 := by
  obtain ⟨r, U, _, hfac⟩ := posDef_add_I_det_factor hY
  rw [hfac X]
  have hYdet_pos : 0 < (Y : Matrix (Fin n) (Fin n) ℂ).det.re := herm_posDef_det_re_pos hY
  have hYdet_ne : (Y : Matrix (Fin n) (Fin n) ℂ).det ≠ 0 := by
    intro h0; rw [h0] at hYdet_pos; simp at hYdet_pos
  exact mul_ne_zero hYdet_ne (det_add_I_herm_ne_zero _)

/-- For Hermitian matrices $X, Y$, $\det(X + i Y) \det(X - i Y) = |\det(X + i Y)|^2$
lies in $(0, \infty)$ when $Y \in \mathrm{Herm}_n^+(\mathbb{C})$. -/
theorem det_add_I_posDef_mul_sub_I {n : ℕ}
    (X Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    ((X : Matrix (Fin n) (Fin n) ℂ) + Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det *
      ((X : Matrix (Fin n) (Fin n) ℂ) - Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det =
    (Complex.normSq ((X : Matrix (Fin n) (Fin n) ℂ) +
      Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det : ℂ) := by
  have hconj : ((X : Matrix (Fin n) (Fin n) ℂ) - Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)) =
      ((X : Matrix (Fin n) (Fin n) ℂ) + Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ))ᴴ := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
    have hX := (isHermitian_coe X).eq
    have hY := (isHermitian_coe Y).eq
    simp only [hX, hY, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  rw [hconj, Matrix.det_conjTranspose, RCLike.star_def, Complex.mul_conj]

end DeterminantPositivity

/-! ### 2. Shimura confluent hypergeometric integrand and convergence -/

section ShimuraXi

/-- Shimura's confluent hypergeometric integrand on $\mathrm{Herm}_n(\mathbb{C})$ at integer
weight $k$, spectral parameter $s \in \mathbb{C}$, $Y \in \mathrm{Herm}_n^+(\mathbb{C})$, and
Fourier index $\beta \in \mathrm{Herm}_n(\mathbb{C})$:
$$
\det(X + i Y)^{-k} \bigl(\det(X + i Y)\det(X - i Y)\bigr)^{-s}
  e^{-2\pi i \mathrm{Tr}(\beta X)}.
$$
Because $\det(X + i Y)\det(X - i Y) = |\det(X + i Y)|^2 > 0$, the complex power is globally
analytic in $s$ and continuous in $X$ without branch cuts. -/
def shimuraXiIntegrand (n k : ℕ) (s : ℂ)
    (Y β X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) : ℂ :=
  (((X : Matrix (Fin n) (Fin n) ℂ) +
    Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det ^ k)⁻¹ *
    (((X : Matrix (Fin n) (Fin n) ℂ) +
      Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det *
      ((X : Matrix (Fin n) (Fin n) ℂ) -
        Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det) ^ (-s) *
    cexp (-2 * Real.pi * Complex.I *
      ((β : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace)

/-- Unfolding lemma for `shimuraXiIntegrand`. -/
theorem shimuraXiIntegrand_def (n k : ℕ) (s : ℂ)
    (Y β X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    shimuraXiIntegrand n k s Y β X =
      (((X : Matrix (Fin n) (Fin n) ℂ) +
        Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det ^ k)⁻¹ *
        (((X : Matrix (Fin n) (Fin n) ℂ) +
          Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det *
          ((X : Matrix (Fin n) (Fin n) ℂ) -
            Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det) ^ (-s) *
        cexp (-2 * Real.pi * Complex.I *
          ((β : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace) := by
  unfold shimuraXiIntegrand
  rfl

/-- At $s = 0$, `shimuraXiIntegrand` reduces to
$\det(X + i Y)^{-k} e^{-2\pi i \mathrm{Tr}(\beta X)}$. -/
@[simp]
theorem shimuraXiIntegrand_zero (n k : ℕ)
    (Y β X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    shimuraXiIntegrand n k 0 Y β X =
      (((X : Matrix (Fin n) (Fin n) ℂ) +
        Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det ^ k)⁻¹ *
        cexp (-2 * Real.pi * Complex.I *
          ((β : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace) := by
  simp [shimuraXiIntegrand_def]

/-- Norm of `shimuraXiIntegrand`: for $Y \in \mathrm{Herm}_n^+(\mathbb{C})$,
$\|\Xi_{\mathrm{integrand}}\| = \|\det(X + i Y)\|^{-(k + 2 \mathrm{Re}(s))}$. -/
theorem norm_shimuraXiIntegrand {n k : ℕ} (s : ℂ)
    {Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} (hY : Y ∈ hermPosDefSet n)
    (β X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    ‖shimuraXiIntegrand n k s Y β X‖ =
      ‖((X : Matrix (Fin n) (Fin n) ℂ) +
        Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-((k : ℝ) + 2 * s.re)) := by
  dsimp only [shimuraXiIntegrand]
  rw [norm_mul, norm_mul, norm_inv, norm_pow, det_add_I_posDef_mul_sub_I]
  have hdet_ne : ((X : Matrix (Fin n) (Fin n) ℂ) +
      Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 :=
    det_add_I_posDef_ne_zero hY X
  have hnorm_pos : 0 < ‖((X : Matrix (Fin n) (Fin n) ℂ) +
      Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ := norm_pos_iff.mpr hdet_ne
  have hns_eq : (Complex.normSq ((X : Matrix (Fin n) (Fin n) ℂ) +
      Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det : ℝ) =
      ‖((X : Matrix (Fin n) (Fin n) ℂ) +
        Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
  have hcpow_norm : ‖((Complex.normSq ((X : Matrix (Fin n) (Fin n) ℂ) +
      Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det : ℝ) : ℂ) ^ (-s)‖ =
      ‖((X : Matrix (Fin n) (Fin n) ℂ) +
        Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-2 * s.re) := by
    rw [hns_eq, Complex.norm_cpow_eq_rpow_re_of_pos (sq_pos_of_pos hnorm_pos), Complex.neg_re,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnorm_pos.le]
    congr 1; ring
  have hexp_norm : ‖cexp (-2 * Real.pi * Complex.I *
      ((β : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace)‖ = 1 := by
    rw [Complex.norm_exp]
    have him : ((β : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace.im = 0 :=
      herm_trace_mul_im β X
    have hre : (-2 * (Real.pi : ℂ) * Complex.I *
        ((β : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace).re = 0 := by
      have htr : ((β : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace =
          (((β : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace.re : ℂ) :=
        Complex.ext rfl him
      rw [htr]
      simp
    rw [hre, Real.exp_zero]
  rw [hcpow_norm, hexp_norm, mul_one, ← Real.rpow_natCast _ k, ← Real.rpow_neg hnorm_pos.le,
    ← Real.rpow_add hnorm_pos]
  congr 1; ring

/-- Shimura's confluent hypergeometric integral on $\mathrm{Herm}_n(\mathbb{C})$ with respect to
`TauCeti.hermitianLebesgue n`:
$$
\Xi(Y, \beta; k, s) = \int_{\mathrm{Herm}_n(\mathbb{C})}
  \det(X + i Y)^{-k} \bigl(\det(X + i Y)\det(X - i Y)\bigr)^{-s}
  e^{-2\pi i \mathrm{Tr}(\beta X)}\,dX.
$$ -/
def shimuraXi (n k : ℕ) (s : ℂ)
    (Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) : ℂ :=
  ∫ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
    shimuraXiIntegrand n k s Y β X ∂TauCeti.hermitianLebesgue n

/-- Unfolding lemma for `shimuraXi`. -/
theorem shimuraXi_def (n k : ℕ) (s : ℂ)
    (Y β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    shimuraXi n k s Y β =
      ∫ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
        shimuraXiIntegrand n k s Y β X ∂TauCeti.hermitianLebesgue n := by
  unfold shimuraXi
  rfl

/-- At rank $n = 0$, `shimuraXi 0 k s Y β = 1`. -/
@[simp]
theorem shimuraXi_zero_n (k : ℕ) (s : ℂ)
    (Y β : selfAdjoint.submodule ℝ (Matrix (Fin 0) (Fin 0) ℂ)) :
    shimuraXi 0 k s Y β = 1 := by
  rw [shimuraXi_def, TauCeti.hermitianLebesgue_zero, integral_dirac]
  simp [shimuraXiIntegrand_def]

private lemma measurable_rpow_const_of_pos {α : Type*} [MeasurableSpace α]
    {f : α → ℝ} (hf : Measurable f) (hpos : ∀ x, 0 < f x) (p : ℝ) :
    Measurable (fun x ↦ f x ^ p) := by
  have h : (fun x ↦ f x ^ p) = fun x ↦ Real.exp (p * Real.log (f x)) := by
    funext x; rw [Real.rpow_def_of_pos (hpos x), mul_comm]
  rw [h]
  exact Real.continuous_exp.measurable.comp (measurable_const.mul (Real.measurable_log.comp hf))

private lemma lintegral_one_add_sq_rpow_lt_top {σ : ℝ} (hσ : 1 < σ) :
    ∫⁻ x : ℝ, ENNReal.ofReal ((1 + x ^ 2) ^ (-(σ / 2))) < ⊤ := by
  have hint_pos : IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(σ / 2))) (Set.Ioi 1) := by
    have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-σ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hrpow.mono' ?_ ?_
    · have hm : Measurable (fun x : ℝ ↦ 1 + x ^ 2) :=
        measurable_const.add (measurable_id.pow_const 2)
      exact (measurable_rpow_const_of_pos hm (fun x ↦ by positivity) _).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := Set.mem_Ioi.mp hx
      have hx0 : 0 < x := by linarith
      have hpos : 0 < 1 + x ^ 2 := by positivity
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
      calc (1 + x ^ 2) ^ (-(σ / 2))
          ≤ (x ^ 2) ^ (-(σ / 2)) := by
            refine Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = x ^ (-σ) := by
            rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]
            congr 1; ring
  have hint_neg : IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(σ / 2))) (Set.Iio (-1)) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : ((fun x : ℝ ↦ -x) ⁻¹' Set.Iio (-1)) = Set.Ioi 1 := by
      ext x; simp
    have hcomp : IntegrableOn (fun x : ℝ ↦ (1 + (-x) ^ 2) ^ (-(σ / 2)))
        ((fun x : ℝ ↦ -x) ⁻¹' Set.Iio (-1)) := by
      simpa [hpre] using hint_pos
    exact (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mp hcomp
  have hint_mid : IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(σ / 2))) (Set.Icc (-1) 1) :=
    (Continuous.continuousOn ((continuous_const.add (continuous_pow 2)).rpow_const
      fun x ↦ Or.inl (by change 1 + x ^ 2 ≠ 0; positivity))).integrableOn_compact isCompact_Icc
  have huniv : Set.Iio (-1 : ℝ) ∪ (Set.Icc (-1) 1 ∪ Set.Ioi 1) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge x (-1) with h | h
    · exact Or.inl h
    · rcases le_or_gt x 1 with h1 | h1
      · exact Or.inr (Or.inl ⟨h, h1⟩)
      · exact Or.inr (Or.inr h1)
  have hint : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(σ / 2))) volume := by
    rw [← integrableOn_univ, ← huniv]
    exact hint_neg.union (hint_mid.union hint_pos)
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (by positivity) _)]
  exact ENNReal.ofReal_lt_top

private lemma lintegral_add_sq_sub_eq {σ a c : ℝ} (hc : 0 < c) :
    ∫⁻ y : ℝ, ENNReal.ofReal ((c ^ 2 + (y - a) ^ 2) ^ (-(σ / 2))) =
      ENNReal.ofReal (c ^ (1 - σ)) *
        ∫⁻ u : ℝ, ENNReal.ofReal ((1 + u ^ 2) ^ (-(σ / 2))) := by
  have hm_cy : Measurable (fun y : ℝ ↦ c ^ 2 + y ^ 2) :=
    measurable_const.add (measurable_id.pow_const 2)
  have hmeas : Measurable (fun y : ℝ ↦ ENNReal.ofReal ((c ^ 2 + y ^ 2) ^ (-(σ / 2)))) :=
    ENNReal.measurable_ofReal.comp (measurable_rpow_const_of_pos hm_cy (fun y ↦ by positivity) _)
  have htr : ∫⁻ y : ℝ, ENNReal.ofReal ((c ^ 2 + (y - a) ^ 2) ^ (-(σ / 2))) =
      ∫⁻ y : ℝ, ENNReal.ofReal ((c ^ 2 + y ^ 2) ^ (-(σ / 2))) := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) (-a)
    calc ∫⁻ y : ℝ, ENNReal.ofReal ((c ^ 2 + (y - a) ^ 2) ^ (-(σ / 2)))
        = ∫⁻ y : ℝ, ENNReal.ofReal ((c ^ 2 + (y + -a) ^ 2) ^ (-(σ / 2))) := by
            simp only [sub_eq_add_neg]
      _ = ∫⁻ y : ℝ, ENNReal.ofReal ((c ^ 2 + y ^ 2) ^ (-(σ / 2))) :=
            hmp.lintegral_comp' hmeas.aemeasurable
  rw [htr]
  have hsmul : Measure.map (c • ·) (volume : Measure ℝ) = ENNReal.ofReal c⁻¹ • volume := by
    simpa [abs_of_pos hc, Module.finrank_self] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne'
  have hmap : ∫⁻ u : ℝ, ENNReal.ofReal ((c ^ 2 + (c * u) ^ 2) ^ (-(σ / 2))) =
      ENNReal.ofReal c⁻¹ * ∫⁻ y : ℝ, ENNReal.ofReal ((c ^ 2 + y ^ 2) ^ (-(σ / 2))) := by
    calc ∫⁻ u : ℝ, ENNReal.ofReal ((c ^ 2 + (c * u) ^ 2) ^ (-(σ / 2)))
        = ∫⁻ y : ℝ, ENNReal.ofReal ((c ^ 2 + y ^ 2) ^ (-(σ / 2)))
            ∂(Measure.map (c • ·) volume) :=
          (lintegral_map hmeas (measurable_const_mul c)).symm
      _ = ENNReal.ofReal c⁻¹ * ∫⁻ y : ℝ, ENNReal.ofReal ((c ^ 2 + y ^ 2) ^ (-(σ / 2))) := by
          rw [hsmul, lintegral_smul_measure, smul_eq_mul]
  have hscale : ∫⁻ y : ℝ, ENNReal.ofReal ((c ^ 2 + y ^ 2) ^ (-(σ / 2))) =
      ENNReal.ofReal c * ∫⁻ u : ℝ, ENNReal.ofReal ((c ^ 2 + (c * u) ^ 2) ^ (-(σ / 2))) := by
    rw [hmap, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
      ENNReal.ofReal_one, one_mul]
  rw [hscale]
  let gu : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((1 + u ^ 2) ^ (-(σ / 2)))
  have hm_u : Measurable (fun u : ℝ ↦ 1 + u ^ 2) :=
    measurable_const.add (measurable_id.pow_const 2)
  have hgu : Measurable gu := ENNReal.measurable_ofReal.comp
    (measurable_rpow_const_of_pos hm_u (fun u ↦ by positivity) _)
  have hfactor : (fun u : ℝ ↦ ENNReal.ofReal ((c ^ 2 + (c * u) ^ 2) ^ (-(σ / 2)))) =
      fun u ↦ ENNReal.ofReal (c ^ (-σ)) * gu u := by
    funext u
    dsimp only [gu]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
    congr 1
    have hpow : (c ^ 2) ^ (-(σ / 2)) = c ^ (-σ) := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le]
      congr 1; ring
    rw [← hpow, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; ring
  rw [hfactor, lintegral_const_mul _ hgu, ← mul_assoc, ← ENNReal.ofReal_mul hc.le]
  congr 2
  calc c * c ^ (-σ) = c ^ (1 : ℝ) * c ^ (-σ) := by rw [Real.rpow_one]
    _ = c ^ (1 - σ) := by rw [← Real.rpow_add hc, sub_eq_add_neg]

private lemma lintegral_one_add_normSq_rpow_lt_top {α : ℝ} (hα : 1 < α) :
    ∫⁻ z : ℂ, ENNReal.ofReal ((1 + Complex.normSq z) ^ (-α)) < ⊤ := by
  have hpol := Complex.lintegral_comp_polarCoord_symm
    (fun z : ℂ ↦ ENNReal.ofReal ((1 + Complex.normSq z) ^ (-α)))
  rw [← hpol]
  have hnorm_pol : ∀ p : ℝ × ℝ, p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi →
      Complex.normSq (Complex.polarCoord.symm p) = p.1 ^ 2 := by
    intro ⟨r, θ⟩ hp
    have hr : 0 < r := hp.1
    rw [Complex.normSq_eq_norm_sq]
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      simp [Complex.polarCoord_symm_apply, abs_of_pos hr]
    rw [hnorm]
  rw [polarCoord_target]
  have hcongr : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • ENNReal.ofReal ((1 +
        Complex.normSq (Complex.polarCoord.symm p)) ^ (-α)) =
      ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (p.1 * (1 + p.1 ^ 2) ^ (-α)) := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
    have hr : 0 < p.1 := hp.1
    rw [hnorm_pol p hp]
    simp only [smul_eq_mul, ← ENNReal.ofReal_mul hr.le]
  rw [hcongr]
  have hprod : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (p.1 * (1 + p.1 ^ 2) ^ (-α)) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * (1 + r ^ 2) ^ (-α)) := by
    have hm_p : Measurable (fun p : ℝ × ℝ ↦ 1 + p.1 ^ 2) :=
      measurable_const.add (measurable_fst.pow_const 2)
    have hmp_p : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 * (1 + p.1 ^ 2) ^ (-α))) :=
      ENNReal.measurable_ofReal.comp
        (measurable_fst.mul (measurable_rpow_const_of_pos hm_p (fun p ↦ by positivity) _))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ hmp_p.aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    have h2pi : Real.pi - -Real.pi = 2 * Real.pi := by ring
    rw [h2pi, mul_comm]
  rw [hprod]
  have hint_mid : IntegrableOn (fun r : ℝ ↦ r * (1 + r ^ 2) ^ (-α)) (Set.Ioc 0 1) := by
    refine IntegrableOn.mono_set ?_ Set.Ioc_subset_Icc_self
    exact (Continuous.continuousOn (continuous_id.mul
      ((continuous_const.add (continuous_pow 2)).rpow_const
        fun r ↦ Or.inl (by change 1 + r ^ 2 ≠ 0; positivity)))).integrableOn_compact
      isCompact_Icc
  have hint_tail : IntegrableOn (fun r : ℝ ↦ r * (1 + r ^ 2) ^ (-α)) (Set.Ioi 1) := by
    have hrpow : IntegrableOn (fun r : ℝ ↦ r ^ (1 - 2 * α)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hrpow.mono' ?_ ?_
    · have hm_r : Measurable (fun r : ℝ ↦ 1 + r ^ 2) :=
        measurable_const.add (measurable_id.pow_const 2)
      exact (measurable_id.mul
        (measurable_rpow_const_of_pos hm_r (fun r ↦ by positivity) _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr1 : 1 < r := Set.mem_Ioi.mp hr
      have hr0 : 0 < r := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg hr0.le (Real.rpow_nonneg (by positivity) _))]
      calc r * (1 + r ^ 2) ^ (-α)
          ≤ r * (r ^ 2) ^ (-α) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr0) (by linarith) (by linarith)) hr0.le
        _ = r ^ (1 - 2 * α) := by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
            calc r * r ^ (2 * -α) = r ^ (1 : ℝ) * r ^ (2 * -α) := by rw [Real.rpow_one]
              _ = r ^ (1 - 2 * α) := by rw [← Real.rpow_add hr0]; congr 1; ring
  have hint_Ioi : IntegrableOn (fun r : ℝ ↦ r * (1 + r ^ 2) ^ (-α)) (Set.Ioi 0) := by
    have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi zero_le_one
    rw [← hunion]
    exact hint_mid.union hint_tail
  have hlt : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * (1 + r ^ 2) ^ (-α)) < ⊤ := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Ioi]
    · exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (Set.mem_Ioi.mp hr).le (Real.rpow_nonneg (by positivity) _)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt

private lemma lintegral_complex_add_normSq_eq {α c : ℝ} (hc : 0 < c) :
    ∫⁻ z : ℂ, ENNReal.ofReal ((c + Complex.normSq z) ^ (-α)) =
      ENNReal.ofReal (c ^ (1 - α)) *
        ∫⁻ u : ℂ, ENNReal.ofReal ((1 + Complex.normSq u) ^ (-α)) := by
  let r : ℝ := Real.sqrt c
  have hr : 0 < r := Real.sqrt_pos.mpr hc
  have hr2 : r ^ 2 = c := Real.sq_sqrt hc.le
  have hsmul : Measure.map (r • ·) (volume : Measure ℂ) = ENNReal.ofReal (r ^ 2)⁻¹ • volume := by
    simpa [Complex.finrank_real_complex, abs_of_pos (pow_pos hr 2)] using
      Measure.map_addHaar_smul (volume : Measure ℂ) hr.ne'
  have hm_cz : Measurable (fun z : ℂ ↦ c + Complex.normSq z) :=
    measurable_const.add Complex.continuous_normSq.measurable
  have hmeas : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((c + Complex.normSq z) ^ (-α))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_rpow_const_of_pos hm_cz (fun z ↦ by have := Complex.normSq_nonneg z; linarith) _)
  have hmap : ∫⁻ u : ℂ, ENNReal.ofReal ((c + Complex.normSq (r • u)) ^ (-α)) =
      ENNReal.ofReal c⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal ((c + Complex.normSq z) ^ (-α)) := by
    calc ∫⁻ u : ℂ, ENNReal.ofReal ((c + Complex.normSq (r • u)) ^ (-α))
        = ∫⁻ z : ℂ, ENNReal.ofReal ((c + Complex.normSq z) ^ (-α))
            ∂(Measure.map (r • ·) volume) :=
          (lintegral_map hmeas (measurable_const_smul r)).symm
      _ = ENNReal.ofReal c⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal ((c + Complex.normSq z) ^ (-α)) := by
          rw [hsmul, lintegral_smul_measure, smul_eq_mul, hr2]
  have hscale : ∫⁻ z : ℂ, ENNReal.ofReal ((c + Complex.normSq z) ^ (-α)) =
      ENNReal.ofReal c * ∫⁻ u : ℂ, ENNReal.ofReal ((c + Complex.normSq (r • u)) ^ (-α)) := by
    rw [hmap, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
      ENNReal.ofReal_one, one_mul]
  rw [hscale]
  let gu : ℂ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal ((1 + Complex.normSq u) ^ (-α))
  have hm_u : Measurable (fun u : ℂ ↦ 1 + Complex.normSq u) :=
    measurable_const.add Complex.continuous_normSq.measurable
  have hmeas_u : Measurable gu := ENNReal.measurable_ofReal.comp
    (measurable_rpow_const_of_pos hm_u (fun u ↦ by have := Complex.normSq_nonneg u; linarith) _)
  have hfactor : (fun u : ℂ ↦ ENNReal.ofReal ((c + Complex.normSq (r • u)) ^ (-α))) =
      fun u ↦ ENNReal.ofReal (c ^ (-α)) * gu u := by
    funext u
    dsimp only [gu]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]
    congr 1
    have hns : Complex.normSq (r • u) = c * Complex.normSq u := by
      rw [Complex.real_smul, map_mul, Complex.normSq_ofReal, ← sq, hr2]
    rw [hns, ← Real.mul_rpow hc.le (by nlinarith [Complex.normSq_nonneg u])]
    congr 1; ring
  rw [hfactor, lintegral_const_mul _ hmeas_u, ← mul_assoc, ← ENNReal.ofReal_mul hc.le]
  congr 2
  calc c * c ^ (-α) = c ^ (1 : ℝ) * c ^ (-α) := by rw [Real.rpow_one]
    _ = c ^ (1 - α) := by rw [← Real.rpow_add hc, sub_eq_add_neg]

private lemma lintegral_one_add_sum_normSq_rpow_eq :
    ∀ (m : ℕ) {α : ℝ} (_hα : (m : ℝ) < α),
      ∃ C : ℝ≥0∞, C < ⊤ ∧
        ∀ c : ℝ, 0 < c →
          ∫⁻ v : Fin m → ℂ, ENNReal.ofReal ((c + ∑ i : Fin m, Complex.normSq (v i)) ^ (-α)) =
            ENNReal.ofReal (c ^ ((m : ℝ) - α)) * C
  | 0, α, _ => by
    refine ⟨1, ENNReal.one_lt_top, fun c _ ↦ ?_⟩
    have hv : (volume : Measure (Fin 0 → ℂ)) Set.univ = 1 := by
      have hpi : (Set.univ : Set (Fin 0 → ℂ)) = Set.univ.pi (fun _ ↦ Set.univ) := by
        ext x; simp
      rw [MeasureTheory.volume_pi, hpi, MeasureTheory.Measure.pi_pi]
      simp
    simp [MeasureTheory.lintegral_unique, hv]
  | m + 1, α, hα => by
    have hα_tail : (m : ℝ) < α - 1 := by push_cast at hα; linarith
    have hα_one : 1 < α := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast at hα; linarith
    obtain ⟨C_m, hC_m_lt, hC_m⟩ := lintegral_one_add_sum_normSq_rpow_eq m hα_tail
    let C₁ : ℝ≥0∞ := ∫⁻ u : ℂ, ENNReal.ofReal ((1 + Complex.normSq u) ^ (-α))
    have hC₁_lt : C₁ < ⊤ := lintegral_one_add_normSq_rpow_lt_top hα_one
    refine ⟨C_m * C₁, ENNReal.mul_lt_top hC_m_lt hC₁_lt, fun c hc ↦ ?_⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)).symm e
    have hmeas_v : Measurable (fun v : Fin (m + 1) → ℂ ↦
        ENNReal.ofReal ((c + ∑ i : Fin (m + 1), Complex.normSq (v i)) ^ (-α))) := by
      refine ENNReal.measurable_ofReal.comp (measurable_rpow_const_of_pos ?_ (fun v ↦ ?_) _)
      · exact measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦
          Complex.continuous_normSq.measurable.comp (measurable_pi_apply i))
      · have hnn : 0 ≤ ∑ i : Fin (m + 1), Complex.normSq (v i) :=
          Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
        linarith
    rw [← hmp.lintegral_comp' hmeas_v.aemeasurable]
    have hsplit : ∀ p : ℂ × (Fin m → ℂ),
        ENNReal.ofReal ((c + ∑ i : Fin (m + 1), Complex.normSq ((e.symm p) i)) ^ (-α)) =
        ENNReal.ofReal (((c + ∑ i : Fin m, Complex.normSq (p.2 i)) +
          Complex.normSq p.1) ^ (-α)) := by
      intro ⟨z₀, w₀⟩
      congr 2
      have hlast : (e.symm (z₀, w₀)) (Fin.last m) = z₀ := by
        simp [e, MeasurableEquiv.piFinSuccAbove]
      have hcast : ∀ i : Fin m, (e.symm (z₀, w₀)) i.castSucc = w₀ i := by
        intro i; simp [e, MeasurableEquiv.piFinSuccAbove]
      rw [Fin.sum_univ_castSucc]
      simp only [hlast, hcast]
      ring
    simp_rw [hsplit]
    have hmeas_p : Measurable (fun p : ℂ × (Fin m → ℂ) ↦
        ENNReal.ofReal (((c + ∑ i : Fin m, Complex.normSq (p.2 i)) +
          Complex.normSq p.1) ^ (-α))) := by
      refine ENNReal.measurable_ofReal.comp (measurable_rpow_const_of_pos ?_ (fun p ↦ ?_) _)
      · exact (measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦
          Complex.continuous_normSq.measurable.comp
            ((measurable_pi_apply i).comp measurable_snd))).add
          (Complex.continuous_normSq.measurable.comp measurable_fst)
      · have hsum_nn : 0 ≤ ∑ i : Fin m, Complex.normSq (p.2 i) :=
          Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
        have hz_nn : 0 ≤ Complex.normSq p.1 := Complex.normSq_nonneg _
        linarith
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmeas_p.aemeasurable]
    have hinner : ∀ w₀ : Fin m → ℂ,
        ∫⁻ z₀ : ℂ, ENNReal.ofReal (((c + ∑ i : Fin m, Complex.normSq (w₀ i)) +
          Complex.normSq z₀) ^ (-α)) =
        ENNReal.ofReal ((c + ∑ i : Fin m, Complex.normSq (w₀ i)) ^ (-(α - 1))) * C₁ := by
      intro w₀
      have hc' : 0 < c + ∑ i : Fin m, Complex.normSq (w₀ i) := by
        have hsum_nn : 0 ≤ ∑ i : Fin m, Complex.normSq (w₀ i) :=
          Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
        linarith
      simpa [sub_eq_add_neg, neg_add, add_comm] using lintegral_complex_add_normSq_eq hc'
    simp_rw [hinner]
    have hmeas_w : Measurable (fun w₀ : Fin m → ℂ ↦
        ENNReal.ofReal ((c + ∑ i : Fin m, Complex.normSq (w₀ i)) ^ (-(α - 1)))) := by
      refine ENNReal.measurable_ofReal.comp (measurable_rpow_const_of_pos ?_ (fun w₀ ↦ ?_) _)
      · exact measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦
          Complex.continuous_normSq.measurable.comp (measurable_pi_apply i))
      · have hsum_nn : 0 ≤ ∑ i : Fin m, Complex.normSq (w₀ i) :=
          Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
        linarith
    rw [lintegral_mul_const _ hmeas_w, hC_m c hc]
    have hexp : (m : ℝ) - (α - 1) = ((m + 1 : ℕ) : ℝ) - α := by
      push_cast; ring
    rw [hexp, mul_assoc]

private lemma lintegral_fin_coord_scale :
    ∀ (m : ℕ) (d : Fin m → ℝ) (_hd : ∀ i, 0 < d i) (f : (Fin m → ℂ) → ℝ≥0∞) (_hf : Measurable f),
      ∫⁻ v : Fin m → ℂ, f v =
        ENNReal.ofReal (∏ i : Fin m, d i ^ 2) *
          ∫⁻ u : Fin m → ℂ, f (fun i ↦ (d i : ℂ) * u i)
  | 0, _, _, f, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one, one_mul]
    refine lintegral_congr fun x ↦ ?_
    congr 1; funext i; exact Fin.elim0 i
  | m + 1, d, hd, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)
    have hmp := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)).symm e
    have hfs : Measurable (fun u : Fin (m + 1) → ℂ ↦ f (fun i ↦ (d i : ℂ) * u i)) :=
      hf.comp (measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i))
    have h1 : ∫⁻ v : Fin (m + 1) → ℂ, f v =
        ∫⁻ p : ℂ × (Fin m → ℂ), f (e.symm p) := (hmp.lintegral_comp' hf.aemeasurable).symm
    have h2 : ∫⁻ u : Fin (m + 1) → ℂ, f (fun i ↦ (d i : ℂ) * u i) =
        ∫⁻ p : ℂ × (Fin m → ℂ), f (fun i ↦ (d i : ℂ) * (e.symm p) i) :=
      (hmp.lintegral_comp' hfs.aemeasurable).symm
    rw [h1, h2, Measure.volume_eq_prod]
    have hmeas1 : Measurable (fun p : ℂ × (Fin m → ℂ) ↦ f (e.symm p)) := hf.comp e.symm.measurable
    rw [lintegral_prod _ hmeas1.aemeasurable]
    let d₀ : Fin m → ℝ := fun i ↦ d i.castSucc
    let dm : ℝ := d (Fin.last m)
    have hd₀ : ∀ i, 0 < d₀ i := fun i ↦ hd i.castSucc
    have hdm : 0 < dm := hd (Fin.last m)
    have hinner : ∀ z₀ : ℂ,
        ∫⁻ w₀ : Fin m → ℂ, f (e.symm (z₀, w₀)) =
        ENNReal.ofReal (∏ i : Fin m, d₀ i ^ 2) *
          ∫⁻ u₀ : Fin m → ℂ, f (e.symm (z₀, fun i ↦ (d₀ i : ℂ) * u₀ i)) := by
      intro z₀
      exact lintegral_fin_coord_scale m d₀ hd₀ (fun w₀ ↦ f (e.symm (z₀, w₀)))
        (hf.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
    simp_rw [hinner]
    have hmeas_z : Measurable (fun p : ℂ × (Fin m → ℂ) ↦
        f (e.symm (p.1, fun i ↦ (d₀ i : ℂ) * p.2 i))) := by
      refine hf.comp (e.symm.measurable.comp (measurable_fst.prodMk ?_))
      exact measurable_pi_iff.mpr fun i ↦
        measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)
    rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' hmeas_z)]
    rw [← lintegral_prod
      (fun p : ℂ × (Fin m → ℂ) ↦ f (e.symm (p.1, fun i ↦ (d₀ i : ℂ) * p.2 i)))
      hmeas_z.aemeasurable, lintegral_prod_symm _ hmeas_z.aemeasurable]
    have hdm_scale : ∀ u₀ : Fin m → ℂ,
        ∫⁻ z₀ : ℂ, f (e.symm (z₀, fun i ↦ (d₀ i : ℂ) * u₀ i)) =
        ENNReal.ofReal (dm ^ 2) *
          ∫⁻ v₀ : ℂ, f (e.symm ((dm : ℂ) * v₀, fun i ↦ (d₀ i : ℂ) * u₀ i)) := by
      intro u₀
      let g : ℂ → ℝ≥0∞ := fun z₀ ↦ f (e.symm (z₀, fun i ↦ (d₀ i : ℂ) * u₀ i))
      have hg : Measurable g :=
        hf.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
      have hsmul : Measure.map (dm • ·) (volume : Measure ℂ) =
          ENNReal.ofReal (dm ^ 2)⁻¹ • volume := by
        simpa [Complex.finrank_real_complex, abs_of_pos (pow_pos hdm 2)] using
          Measure.map_addHaar_smul (volume : Measure ℂ) hdm.ne'
      have hmap : ∫⁻ v₀ : ℂ, g ((dm : ℂ) * v₀) = ENNReal.ofReal (dm ^ 2)⁻¹ * ∫⁻ z₀ : ℂ, g z₀ := by
        have heq : (fun v₀ : ℂ ↦ g ((dm : ℂ) * v₀)) = fun v₀ : ℂ ↦ g (dm • v₀) := by
          funext v₀; simp [Complex.real_smul]
        rw [heq, ← lintegral_map hg (measurable_const_smul dm), hsmul, lintegral_smul_measure,
          smul_eq_mul]
      rw [hmap, ← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hdm 2).le,
        mul_inv_cancel₀ (pow_pos hdm 2).ne', ENNReal.ofReal_one, one_mul]
    simp_rw [hdm_scale]
    have hmeas_v : Measurable (fun p : (Fin m → ℂ) × ℂ ↦
        f (e.symm ((dm : ℂ) * p.2, fun i ↦ (d₀ i : ℂ) * p.1 i))) := by
      refine hf.comp (e.symm.measurable.comp ((measurable_const.mul measurable_snd).prodMk ?_))
      exact measurable_pi_iff.mpr fun i ↦
        measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)
    rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' hmeas_v)]
    rw [← lintegral_prod
      (fun p : (Fin m → ℂ) × ℂ ↦ f (e.symm ((dm : ℂ) * p.2, fun i ↦ (d₀ i : ℂ) * p.1 i)))
      hmeas_v.aemeasurable, lintegral_prod_symm _ hmeas_v.aemeasurable]
    have hprod_eq : ENNReal.ofReal (∏ i : Fin m, d₀ i ^ 2) * ENNReal.ofReal (dm ^ 2) =
        ENNReal.ofReal (∏ i : Fin (m + 1), d i ^ 2) := by
      rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ sq_nonneg _), Fin.prod_univ_castSucc]
    have hfun_eq : ∫⁻ p : ℂ × (Fin m → ℂ),
        f (e.symm ((dm : ℂ) * p.1, fun i ↦ (d₀ i : ℂ) * p.2 i)) ∂(volume.prod volume) =
        ∫⁻ p : ℂ × (Fin m → ℂ),
          f (fun i ↦ (d i : ℂ) * (e.symm p) i) ∂(volume.prod volume) := by
      refine lintegral_congr fun ⟨v₀, u₀⟩ ↦ ?_
      congr 1
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [e, MeasurableEquiv.piFinSuccAbove, dm]
      · simp [e, MeasurableEquiv.piFinSuccAbove, d₀]
    have hmeas_p2 : Measurable (fun p : ℂ × (Fin m → ℂ) ↦
        f (e.symm ((dm : ℂ) * p.1, fun i ↦ (d₀ i : ℂ) * p.2 i))) := by
      refine hf.comp (e.symm.measurable.comp ((measurable_const.mul measurable_fst).prodMk ?_))
      exact measurable_pi_iff.mpr fun i ↦
        measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)
    rw [← mul_assoc, hprod_eq, ← lintegral_prod _ hmeas_p2.aemeasurable, hfun_eq]

private lemma lintegral_herm_add_I_det_norm_rpow_lt_top :
    ∀ (n : ℕ) {σ : ℝ} (_hσ : (2 * (n : ℝ) - 1) < σ),
      ∫⁻ W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
        ENNReal.ofReal (‖((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det‖ ^ (-σ))
        ∂TauCeti.hermitianLebesgue n < ⊤
  | 0, σ, _ => by
    rw [TauCeti.hermitianLebesgue_zero, lintegral_dirac]
    exact ENNReal.ofReal_lt_top
  | m + 1, σ, hσ => by
    have hσ_1 : 1 < σ := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast at hσ; linarith
    have hσ_tail : (2 * (m : ℝ) - 1) < σ - 2 := by push_cast at hσ; linarith
    have hσ_m : (m : ℝ) < σ - 1 := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast at hσ; linarith
    have ih := lintegral_herm_add_I_det_norm_rpow_lt_top m hσ_tail
    let eH := (hermBlockEquiv m).toHomeomorph.toMeasurableEquiv
    have hmp := (measurePreserving_hermBlockEquiv m).symm eH
    have hmeas_W_top : Measurable (fun W :
        selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ↦
        ENNReal.ofReal (‖((W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) +
          Complex.I • 1).det‖ ^ (-σ))) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have hcont : Continuous (fun W :
          selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ↦
          (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) + Complex.I • 1) :=
        (continuous_matrix fun i j ↦ selfAdjoint.continuous_coe_apply_complex i j).add
          continuous_const
      exact (hcont.matrix_det.norm.rpow_const
        fun W ↦ Or.inl (norm_ne_zero_iff.mpr (det_add_I_herm_ne_zero W))).measurable
    rw [← hmp.lintegral_comp' hmeas_W_top.aemeasurable]
    have hmeas_top : Measurable (fun p : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ) ×
        ((Fin m → ℂ) × ℝ) ↦
        ENNReal.ofReal (‖((((hermBlockEquiv m).symm p :
          selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) + Complex.I • 1).det‖ ^ (-σ))) :=
      hmeas_W_top.comp (hermBlockEquiv m).symm.continuous.measurable
    change ∫⁻ p : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ) × ((Fin m → ℂ) × ℝ),
        ENNReal.ofReal (‖((((hermBlockEquiv m).symm p :
          selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) + Complex.I • 1).det‖ ^ (-σ))
        ∂((TauCeti.hermitianLebesgue m).prod (volume.prod volume)) < ⊤
    rw [lintegral_prod _ hmeas_top.aemeasurable]
    have hschur : ∀ (W₀ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ))
        (w : Fin m → ℂ) (y : ℝ),
        (((hermBlockEquiv m).symm (W₀, w, y) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) + Complex.I • 1).det =
        ((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1).det *
          (((y : ℂ) + Complex.I) -
            star w ⬝ᵥ ((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1)⁻¹ *ᵥ w) := by
      intro W₀ w y
      let A : Matrix (Fin m) (Fin m) ℂ := (W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1
      let B : Matrix (Fin m) (Fin 1) ℂ := Matrix.of fun i _ ↦ w i
      let C : Matrix (Fin 1) (Fin m) ℂ := Matrix.of fun _ j ↦ star (w j)
      let D : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (y : ℂ) + Complex.I
      have hreindex : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
          (((hermBlockEquiv m).symm (W₀, w, y) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) + Complex.I • 1) =
          Matrix.fromBlocks A B C D := by
        ext i j
        have hc : ∀ k : Fin m, finSumFinEquiv (Sum.inl k) = k.castSucc := fun _ ↦ rfl
        have hl : finSumFinEquiv (Sum.inr (0 : Fin 1)) = Fin.last m := rfl
        rcases i with i | i <;> rcases j with j | j
        · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, Equiv.symm_symm, hc, Matrix.fromBlocks_apply₁₁, A,
            Matrix.one_apply, Fin.castSucc_inj]
          rw [hermBlockEquiv_symm_castSucc_castSucc]
        · have hj0 : j = 0 := Subsingleton.elim j 0
          subst hj0
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, Equiv.symm_symm, hc, hl, Matrix.fromBlocks_apply₁₂,
            B, Matrix.of_apply, Matrix.one_apply, Fin.castSucc_ne_last, ↓reduceIte, mul_zero,
            add_zero]
          exact hermBlockEquiv_symm_castSucc_last W₀ w y i
        · have hi0 : i = 0 := Subsingleton.elim i 0
          subst hi0
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, Equiv.symm_symm, hc, hl, Matrix.fromBlocks_apply₂₁,
            C, Matrix.of_apply, Matrix.one_apply, (Fin.castSucc_ne_last j).symm, ↓reduceIte,
            mul_zero, add_zero]
          exact hermBlockEquiv_symm_last_castSucc W₀ w y j
        · have hi0 : i = 0 := Subsingleton.elim i 0
          have hj0 : j = 0 := Subsingleton.elim j 0
          subst hi0; subst hj0
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, Equiv.symm_symm, hl, Matrix.fromBlocks_apply₂₂,
            D, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, mul_one]
          rw [hermBlockEquiv_symm_last_last]
      have hdet_eq : (((hermBlockEquiv m).symm (W₀, w, y) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) + Complex.I • 1).det =
          (Matrix.fromBlocks A B C D).det := by
        rw [← hreindex, Matrix.det_reindex_self]
      let : Invertible A :=
        Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr (det_add_I_herm_ne_zero W₀))
      rw [hdet_eq, Matrix.det_fromBlocks₁₁]
      congr 1
      rw [Matrix.det_fin_one]
      have hinvA : (⅟A : Matrix (Fin m) (Fin m) ℂ) = A⁻¹ := rfl
      have hquad : (C * ⅟A * B) 0 0 = star w ⬝ᵥ A⁻¹ *ᵥ w := by
        rw [hinvA]
        simp only [Matrix.mul_apply, C, B, Matrix.of_apply, _root_.dotProduct, Matrix.mulVec]
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        rfl
      simp only [Matrix.sub_apply, D, Matrix.of_apply, hquad, A]
    let Cy : ℝ≥0∞ := ∫⁻ u : ℝ, ENNReal.ofReal ((1 + u ^ 2) ^ (-(σ / 2)))
    have hCy_lt : Cy < ⊤ := lintegral_one_add_sq_rpow_lt_top hσ_1
    obtain ⟨Cv, hCv_lt, hCv⟩ := lintegral_one_add_sum_normSq_rpow_eq m hσ_m
    have hCv_one : ∫⁻ u : Fin m → ℂ, ENNReal.ofReal ((1 + ∑ i : Fin m, Complex.normSq (u i)) ^
        (-(σ - 1))) = Cv := by
      simpa using hCv 1 zero_lt_one
    have hwy_eq : ∀ W₀ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ),
        ∫⁻ p : (Fin m → ℂ) × ℝ,
          ENNReal.ofReal (‖((((hermBlockEquiv m).symm (W₀, p) :
            selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) + Complex.I • 1).det‖ ^ (-σ))
          ∂(volume.prod volume) =
        Cy * Cv *
          ENNReal.ofReal (‖((W₀ : Matrix (Fin m) (Fin m) ℂ) +
            Complex.I • 1).det‖ ^ (-(σ - 2))) := by
      intro W₀
      let hW₀ := isHermitian_coe W₀
      let U := hW₀.eigenvectorUnitary
      let eig := hW₀.eigenvalues
      obtain ⟨hA_spec, hA_det⟩ := herm_add_I_spectral W₀
      have hA_inv : ((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1)⁻¹ =
          (U : Matrix (Fin m) (Fin m) ℂ) *
            Matrix.diagonal (fun i ↦ ((eig i : ℂ) + Complex.I)⁻¹) *
            (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
        have hmul : ((U : Matrix (Fin m) (Fin m) ℂ) *
              Matrix.diagonal (fun i ↦ ((eig i : ℂ) + Complex.I)⁻¹) *
              (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) *
            ((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1) = 1 := by
          rw [hA_spec]
          calc ((U : Matrix (Fin m) (Fin m) ℂ) *
                Matrix.diagonal (fun i ↦ ((eig i : ℂ) + Complex.I)⁻¹) *
                (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) *
                ((U : Matrix (Fin m) (Fin m) ℂ) *
                  Matrix.diagonal (fun i ↦ (eig i : ℂ) + Complex.I) *
                  (U : Matrix (Fin m) (Fin m) ℂ)ᴴ)
              = (U : Matrix (Fin m) (Fin m) ℂ) *
                  (Matrix.diagonal (fun i ↦ ((eig i : ℂ) + Complex.I)⁻¹) *
                    Matrix.diagonal (fun i ↦ (eig i : ℂ) + Complex.I)) *
                  (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc ((U : Matrix (Fin m) (Fin m) ℂ)ᴴ)
                    (U : Matrix (Fin m) (Fin m) ℂ),
                  unitary_conjTranspose_mul' U, Matrix.one_mul]
            _ = (U : Matrix (Fin m) (Fin m) ℂ) * (U : Matrix (Fin m) (Fin m) ℂ)ᴴ := by
                rw [Matrix.diagonal_mul_diagonal]
                have h1 : Matrix.diagonal (fun i ↦
                    ((eig i : ℂ) + Complex.I)⁻¹ * ((eig i : ℂ) + Complex.I)) = 1 := by
                  ext i j
                  by_cases hij : i = j
                  · subst hij
                    have hne : (eig i : ℂ) + Complex.I ≠ 0 := by
                      intro h0; have := congrArg Complex.im h0; simp at this
                    simp [hne]
                  · simp [hij]
                rw [h1, Matrix.mul_one]
            _ = 1 := unitary_mul_conjTranspose' U
        exact Matrix.inv_eq_left_inv hmul
      let eU_lin : (Fin m → ℂ) ≃ₗ[ℝ] (Fin m → ℂ) :=
        { toFun := fun v ↦ (U : Matrix (Fin m) (Fin m) ℂ) *ᵥ v
          invFun := fun w ↦ (U : Matrix (Fin m) (Fin m) ℂ)ᴴ *ᵥ w
          map_add' := fun x y ↦ Matrix.mulVec_add _ x y
          map_smul' := fun r x ↦ by
            simp only [RingHom.id_apply]
            change (U : Matrix (Fin m) (Fin m) ℂ) *ᵥ ((r : ℂ) • x) =
              (r : ℂ) • ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ x)
            exact Matrix.mulVec_smul _ _ _
          left_inv := fun v ↦ by
            dsimp only
            rw [Matrix.mulVec_mulVec, unitary_conjTranspose_mul' U, Matrix.one_mulVec]
          right_inv := fun w ↦ by
            dsimp only
            rw [Matrix.mulVec_mulVec, unitary_mul_conjTranspose' U, Matrix.one_mulVec] }
      have hA_quad : ∀ v : Fin m → ℂ,
          star ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ v) ⬝ᵥ
            ((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1)⁻¹ *ᵥ
            ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ v) =
          ∑ i : Fin m, ((eig i : ℂ) + Complex.I)⁻¹ * (Complex.normSq (v i) : ℂ) := by
        intro v
        rw [hA_inv]
        let Um : Matrix (Fin m) (Fin m) ℂ := U
        let Dinv : Matrix (Fin m) (Fin m) ℂ :=
          Matrix.diagonal (fun i ↦ ((eig i : ℂ) + Complex.I)⁻¹)
        have hvec : (Um * Dinv * Umᴴ) *ᵥ (Um *ᵥ v) = Um *ᵥ (Dinv *ᵥ v) := by
          calc (Um * Dinv * Umᴴ) *ᵥ (Um *ᵥ v)
              = ((Um * Dinv * Umᴴ) * Um) *ᵥ v := by rw [Matrix.mulVec_mulVec]
            _ = (Um * Dinv * (Umᴴ * Um)) *ᵥ v := by simp only [Matrix.mul_assoc]
            _ = (Um * Dinv) *ᵥ v := by
              rw [unitary_conjTranspose_mul' U, Matrix.mul_one]
            _ = Um *ᵥ (Dinv *ᵥ v) := by rw [← Matrix.mulVec_mulVec]
        rw [Matrix.star_mulVec Um v, hvec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          unitary_conjTranspose_mul' U, Matrix.one_mulVec]
        simp only [_root_.dotProduct, Dinv, Matrix.mulVec_diagonal, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hst : star (v i) = conj (v i) := rfl
        rw [Complex.normSq_eq_conj_mul_self, hst]; ring
      have hquad_im : ∀ v : Fin m → ℂ,
          ((star ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ v) ⬝ᵥ
            ((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1)⁻¹ *ᵥ
            ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ v))).im =
          -∑ i : Fin m, Complex.normSq (v i) / (eig i ^ 2 + 1) := by
        intro v
        rw [hA_quad v, Complex.im_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hinv_c : ((eig i : ℂ) + Complex.I)⁻¹ =
            (((eig i : ℂ) - Complex.I) / ((eig i ^ 2 + 1 : ℝ) : ℂ)) := by
          have hden : ((eig i ^ 2 + 1 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (by positivity)
          rw [eq_div_iff hden]
          have hmul : ((eig i : ℂ) + Complex.I) * ((eig i : ℂ) - Complex.I) =
              ((eig i ^ 2 + 1 : ℝ) : ℂ) := by
            push_cast; ring_nf; simp [Complex.I_sq]; ring
          calc ((eig i : ℂ) + Complex.I)⁻¹ * ((eig i ^ 2 + 1 : ℝ) : ℂ)
              = ((eig i : ℂ) + Complex.I)⁻¹ * (((eig i : ℂ) + Complex.I) *
                  ((eig i : ℂ) - Complex.I)) := by rw [hmul]
            _ = (eig i : ℂ) - Complex.I := by
                rw [← mul_assoc, inv_mul_cancel₀ (by
                  intro h0; have := congrArg Complex.im h0; simp at this), one_mul]
        rw [hinv_c]
        have hre_ns : (Complex.normSq (v i) : ℂ) = ((Complex.normSq (v i) : ℝ) : ℂ) := rfl
        rw [Complex.mul_im]
        simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero]
        have him_div : (((eig i : ℂ) - Complex.I) / ((eig i ^ 2 + 1 : ℝ) : ℂ)).im =
            -(1 / (eig i ^ 2 + 1)) := by
          rw [Complex.div_ofReal_im]
          simp [neg_div, one_div]
        rw [him_div]
        ring
      have hmeas_wy : Measurable (fun p : (Fin m → ℂ) × ℝ ↦
          ENNReal.ofReal (‖((((hermBlockEquiv m).symm (W₀, p) :
            selfAdjoint.submodule ℝ (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) + Complex.I • 1).det‖ ^ (-σ))) :=
        hmeas_top.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hmeas_wy.aemeasurable]
      have hdetA_pos : 0 < ‖((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1).det‖ :=
        norm_pos_iff.mpr (det_add_I_herm_ne_zero W₀)
      have hy_step : ∀ w : Fin m → ℂ,
          ∫⁻ y : ℝ, ENNReal.ofReal (‖(((hermBlockEquiv m).symm (W₀, w, y) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) + Complex.I • 1).det‖ ^ (-σ)) =
          ENNReal.ofReal (‖((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1).det‖ ^ (-σ)) *
            (ENNReal.ofReal ((1 - (star w ⬝ᵥ
              ((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1)⁻¹ *ᵥ w).im) ^ (1 - σ)) * Cy) := by
        intro w
        let qz : ℂ := star w ⬝ᵥ ((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1)⁻¹ *ᵥ w
        have hqz_im : qz.im ≤ 0 := by
          have h := hquad_im (eU_lin.symm w)
          have hw_eq : (U : Matrix (Fin m) (Fin m) ℂ) *ᵥ eU_lin.symm w = w :=
            eU_lin.apply_symm_apply w
          rw [hw_eq] at h
          change qz.im = _ at h
          rw [h]
          have hnn : 0 ≤ ∑ i : Fin m, Complex.normSq (eU_lin.symm w i) / (eig i ^ 2 + 1) :=
            Finset.sum_nonneg fun i _ ↦ div_nonneg (Complex.normSq_nonneg _) (by positivity)
          linarith
        have hc_pos : 0 < 1 - qz.im := by linarith
        have hfn_y : ∀ y : ℝ,
            ENNReal.ofReal (‖(((hermBlockEquiv m).symm (W₀, w, y) :
              Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) + Complex.I • 1).det‖ ^ (-σ)) =
            ENNReal.ofReal (‖((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1).det‖ ^ (-σ)) *
              ENNReal.ofReal (((1 - qz.im) ^ 2 + (y - qz.re) ^ 2) ^ (-(σ / 2))) := by
          intro y
          rw [hschur W₀ w y, norm_mul,
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
            ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
          congr 2
          have hns : ‖((y : ℂ) + Complex.I) - qz‖ =
              Real.sqrt ((1 - qz.im) ^ 2 + (y - qz.re) ^ 2) := by
            rw [Complex.norm_eq_sqrt_sq_add_sq]
            congr 1
            simp [Complex.sub_re, Complex.sub_im]
            ring
          rw [hns, Real.sqrt_eq_rpow,
            ← Real.rpow_mul (by nlinarith [sq_nonneg (1 - qz.im), sq_nonneg (y - qz.re)])]
          congr 1; ring
        simp_rw [hfn_y]
        have hmeas_y : Measurable (fun y : ℝ ↦
            ENNReal.ofReal (((1 - qz.im) ^ 2 + (y - qz.re) ^ 2) ^ (-(σ / 2)))) := by
          refine ENNReal.measurable_ofReal.comp (measurable_rpow_const_of_pos ?_ (fun y ↦ ?_) _)
          · exact measurable_const.add ((measurable_id.sub measurable_const).pow_const 2)
          · nlinarith [sq_pos_iff.mpr hc_pos.ne', sq_nonneg (y - qz.re)]
        rw [lintegral_const_mul _ hmeas_y, lintegral_add_sq_sub_eq hc_pos]
      simp_rw [hy_step]
      have hmeas_w : Measurable (fun w : Fin m → ℂ ↦
          ENNReal.ofReal ((1 - (star w ⬝ᵥ
            ((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1)⁻¹ *ᵥ w).im) ^ (1 - σ))) := by
        refine ENNReal.measurable_ofReal.comp (measurable_rpow_const_of_pos ?_ (fun w ↦ ?_) _)
        · have hmq : Measurable (fun w : Fin m → ℂ ↦
              star w ⬝ᵥ ((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1)⁻¹ *ᵥ w) := by
            simp only [_root_.dotProduct, Matrix.mulVec]
            exact Finset.measurable_sum Finset.univ fun i _ ↦
              (Complex.continuous_conj.measurable.comp (measurable_pi_apply i)).mul
                (Finset.measurable_sum Finset.univ fun j _ ↦
                  measurable_const.mul (measurable_pi_apply j))
          exact measurable_const.sub (Complex.continuous_im.measurable.comp hmq)
        · have h := hquad_im (eU_lin.symm w)
          have hw_eq : (U : Matrix (Fin m) (Fin m) ℂ) *ᵥ eU_lin.symm w = w :=
            eU_lin.apply_symm_apply w
          rw [hw_eq] at h
          rw [h]
          have hnn : 0 ≤ ∑ i : Fin m, Complex.normSq (eU_lin.symm w i) / (eig i ^ 2 + 1) :=
            Finset.sum_nonneg fun i _ ↦ div_nonneg (Complex.normSq_nonneg _) (by positivity)
          linarith
      have hreord : (fun w : Fin m → ℂ ↦
          ENNReal.ofReal (‖((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1).det‖ ^ (-σ)) *
            (ENNReal.ofReal ((1 - (star w ⬝ᵥ
              ((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1)⁻¹ *ᵥ w).im) ^ (1 - σ)) * Cy)) =
          fun w ↦ (ENNReal.ofReal (‖((W₀ : Matrix (Fin m) (Fin m) ℂ) +
              Complex.I • 1).det‖ ^ (-σ)) * Cy) *
            ENNReal.ofReal ((1 - (star w ⬝ᵥ
              ((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1)⁻¹ *ᵥ w).im) ^ (1 - σ)) :=
        funext fun w ↦ by ring
      rw [hreord, lintegral_const_mul _ hmeas_w]
      have hunit_mp : MeasurePreserving
          eU_lin.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv volume volume := by
        let eC := TauCeti.complexToRealEuclidean (Fin m)
        let Ψ_lin : EuclideanSpace ℝ (Fin m ⊕ Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin m) :=
          eC.symm.toLinearEquiv.trans (eU_lin.trans eC.toLinearEquiv)
        have hnorm : ∀ x : EuclideanSpace ℝ (Fin m ⊕ Fin m), ‖Ψ_lin x‖ = ‖x‖ := by
          intro x
          let v : Fin m → ℂ := eC.symm x
          have hnorm_eC : ∀ z : Fin m → ℂ, ‖eC z‖ ^ 2 = (star z ⬝ᵥ z).re := by
            intro z
            rw [EuclideanSpace.norm_sq_eq]
            simp only [Real.norm_eq_abs, sq_abs, _root_.dotProduct, Pi.star_apply,
              Complex.star_def, Fintype.sum_sum_type]
            have hre : ∀ i : Fin m, ‖(eC z) (Sum.inl i)‖ ^ 2 = (z i).re ^ 2 := by
              intro i
              have hi : (eC z).ofLp (Sum.inl i) = (z i).re := by
                rw [TauCeti.ofLp_complexToRealEuclidean, TauCeti.complexToRealPi_apply]; rfl
              simp [eC, hi]
            have him : ∀ i : Fin m, ‖(eC z) (Sum.inr i)‖ ^ 2 = (z i).im ^ 2 := by
              intro i
              have hi : (eC z).ofLp (Sum.inr i) = (z i).im := by
                rw [TauCeti.ofLp_complexToRealEuclidean, TauCeti.complexToRealPi_apply]; rfl
              simp [eC, hi]
            simp only [Real.norm_eq_abs, sq_abs] at hre him
            simp only [hre, him, ← Finset.sum_add_distrib, Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Complex.mul_re]; ring
          have hdot : star (eU_lin v) ⬝ᵥ eU_lin v = star v ⬝ᵥ v := by
            simp only [eU_lin, LinearEquiv.coe_mk]
            calc star ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ v) ⬝ᵥ
                  ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ v)
                = (star v ᵥ* (U : Matrix (Fin m) (Fin m) ℂ)ᴴ) ⬝ᵥ
                    ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ v) := by
                  simp [Matrix.vecMul_conjTranspose]
              _ = star v ⬝ᵥ ((U : Matrix (Fin m) (Fin m) ℂ)ᴴ *ᵥ
                    ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ v)) :=
                  (Matrix.dotProduct_mulVec (star v) _ _).symm
              _ = star v ⬝ᵥ (((U : Matrix (Fin m) (Fin m) ℂ)ᴴ *
                    (U : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v) := by
                  rw [Matrix.mulVec_mulVec]
              _ = star v ⬝ᵥ v := by
                  rw [unitary_conjTranspose_mul' U, Matrix.one_mulVec]
          have hsq : ‖Ψ_lin x‖ ^ 2 = ‖x‖ ^ 2 := by
            have hx : x = eC v := (eC.apply_symm_apply x).symm
            calc ‖Ψ_lin x‖ ^ 2 = ‖eC (eU_lin v)‖ ^ 2 := rfl
              _ = (star (eU_lin v) ⬝ᵥ eU_lin v).re := hnorm_eC (eU_lin v)
              _ = (star v ⬝ᵥ v).re := by rw [hdot]
              _ = ‖eC v‖ ^ 2 := (hnorm_eC v).symm
              _ = ‖x‖ ^ 2 := by rw [← hx]
          nlinarith [sq_nonneg (‖Ψ_lin x‖ - ‖x‖), norm_nonneg (Ψ_lin x), norm_nonneg x]
        let Ψ_iso : EuclideanSpace ℝ (Fin m ⊕ Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin m) :=
          { Ψ_lin with norm_map' := hnorm }
        have hmp1 := TauCeti.volume_preserving_complexToRealEuclidean (ι := Fin m)
        have hmp2 := Ψ_iso.measurePreserving
        have hmp3 := (TauCeti.volume_preserving_complexToRealEuclidean (ι := Fin m)).symm
          eC.toHomeomorph.toMeasurableEquiv
        have hcomp : ⇑(eU_lin.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv) =
            ⇑eC.toHomeomorph.toMeasurableEquiv.symm ∘ ⇑Ψ_iso ∘ ⇑eC := by
          funext v
          rw [Function.comp_apply, Function.comp_apply]
          have hpsi : Ψ_iso (eC v) = eC (eU_lin v) := by
            change eC (eU_lin (eC.symm (eC v))) = eC (eU_lin v)
            rw [eC.symm_apply_apply]
          change eU_lin v = eC.symm (Ψ_iso (eC v))
          rw [hpsi, eC.symm_apply_apply]
        rw [hcomp]
        exact hmp3.comp (hmp2.comp hmp1)
      have hw_v : ∫⁻ w : Fin m → ℂ,
          ENNReal.ofReal ((1 - (star w ⬝ᵥ
            ((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1)⁻¹ *ᵥ w).im) ^ (1 - σ)) =
          ∫⁻ v : Fin m → ℂ,
            ENNReal.ofReal ((1 + ∑ i : Fin m, Complex.normSq (v i) / (eig i ^ 2 +
              1)) ^ (1 - σ)) := by
        rw [← hunit_mp.lintegral_comp' hmeas_w.aemeasurable]
        refine lintegral_congr fun v ↦ ?_
        have h := hquad_im v
        change ((star (eU_lin v) ⬝ᵥ _ *ᵥ (eU_lin v))).im = _ at h
        change ENNReal.ofReal ((1 - (star (eU_lin v) ⬝ᵥ _ *ᵥ (eU_lin v)).im) ^ (1 - σ)) = _
        rw [h]
        congr 2; ring
      let d : Fin m → ℝ := fun i ↦ Real.sqrt (eig i ^ 2 + 1)
      have hd : ∀ i, 0 < d i := fun i ↦ Real.sqrt_pos.mpr (by positivity)
      have hmeas_v : Measurable (fun v : Fin m → ℂ ↦
          ENNReal.ofReal ((1 + ∑ i : Fin m, Complex.normSq (v i) / (eig i ^ 2 +
            1)) ^ (1 - σ))) := by
        refine ENNReal.measurable_ofReal.comp (measurable_rpow_const_of_pos ?_ (fun v ↦ ?_) _)
        · exact measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦
            (Complex.continuous_normSq.measurable.comp (measurable_pi_apply i)).div_const _)
        · have hnn : 0 ≤ ∑ i : Fin m, Complex.normSq (v i) / (eig i ^ 2 + 1) :=
            Finset.sum_nonneg fun i _ ↦ div_nonneg (Complex.normSq_nonneg _) (by positivity)
          linarith
      have hcoord := lintegral_fin_coord_scale m d hd _ hmeas_v
      have hnorm_det : (∏ i : Fin m, d i ^ 2) =
          ‖((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1).det‖ ^ 2 := by
        have hsq : ∀ i : Fin m, d i ^ 2 = eig i ^ 2 + 1 := fun i ↦ Real.sq_sqrt (by positivity)
        have hnorm_sq : ‖((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1).det‖ ^ 2 =
            ∏ i : Fin m, (eig i ^ 2 + 1) := by
          rw [hA_det, norm_prod, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
            Complex.ofReal_im, Complex.I_im, zero_add, mul_one]
          ring
        rw [hnorm_sq]
        exact Finset.prod_congr rfl fun i _ ↦ hsq i
      have hsub_u : ∫⁻ u : Fin m → ℂ, ENNReal.ofReal ((1 + ∑ i : Fin m,
            Complex.normSq ((d i : ℂ) * u i) / (eig i ^ 2 + 1)) ^ (1 - σ)) = Cv := by
        have heq_u : (fun u : Fin m → ℂ ↦ ENNReal.ofReal ((1 + ∑ i : Fin m,
            Complex.normSq ((d i : ℂ) * u i) / (eig i ^ 2 + 1)) ^ (1 - σ))) =
            fun u : Fin m → ℂ ↦ ENNReal.ofReal ((1 + ∑ i : Fin m, Complex.normSq (u i)) ^
              (-(σ - 1))) := by
          funext u
          have hterm : ∀ i : Fin m,
              Complex.normSq ((d i : ℂ) * u i) / (eig i ^ 2 + 1) = Complex.normSq (u i) := by
            intro i
            rw [map_mul, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by positivity)]
            field_simp [show eig i ^ 2 + 1 ≠ 0 by positivity]
          simp_rw [hterm]
          congr 2; ring
        rw [heq_u, hCv_one]
      rw [hw_v, hcoord, hnorm_det, hsub_u]
      have hpow_comb : (ENNReal.ofReal (‖((W₀ : Matrix (Fin m) (Fin m) ℂ) +
        Complex.I • 1).det‖ ^ (-σ)) * Cy) *
          (ENNReal.ofReal (‖((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1).det‖ ^ 2) * Cv) =
          Cy * Cv * ENNReal.ofReal (‖((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1).det‖ ^
            (-(σ - 2))) := by
        calc (ENNReal.ofReal (‖((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1).det‖ ^ (-σ)) *
                Cy) *
              (ENNReal.ofReal (‖((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1).det‖ ^ 2) * Cv)
            = Cy * Cv * (ENNReal.ofReal (‖((W₀ : Matrix (Fin m) (Fin m) ℂ) +
                  Complex.I • 1).det‖ ^ (-σ)) *
                ENNReal.ofReal (‖((W₀ : Matrix (Fin m) (Fin m) ℂ) +
                  Complex.I • 1).det‖ ^ 2)) := by ring
          _ = Cy * Cv * ENNReal.ofReal (‖((W₀ : Matrix (Fin m) (Fin m) ℂ) +
                Complex.I • 1).det‖ ^ (-(σ - 2))) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hdetA_pos.le _),
                ← Real.rpow_natCast _ 2, ← Real.rpow_add hdetA_pos]
              congr 3; ring
      exact hpow_comb
    simp_rw [hwy_eq]
    have hmeas_W₀ : Measurable (fun W₀ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ) ↦
        ENNReal.ofReal (‖((W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1).det‖ ^ (-(σ - 2)))) := by
      refine ENNReal.measurable_ofReal.comp ?_
      have hcont : Continuous (fun W₀ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℂ) ↦
          (W₀ : Matrix (Fin m) (Fin m) ℂ) + Complex.I • 1) :=
        (continuous_matrix fun i j ↦ selfAdjoint.continuous_coe_apply_complex i j).add
          continuous_const
      exact (hcont.matrix_det.norm.rpow_const
        fun W₀ ↦ Or.inl (norm_ne_zero_iff.mpr (det_add_I_herm_ne_zero W₀))).measurable
    rw [lintegral_const_mul _ hmeas_W₀]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hCy_lt hCv_lt) ih

/-- Absolute integrability of `shimuraXiIntegrand` over $\mathrm{Herm}_n(\mathbb{C})$ whenever
$2n - 1 < k + 2 \mathrm{Re}(s)$ and $Y \in \mathrm{Herm}_n^+(\mathbb{C})$. -/
theorem integrable_shimuraXiIntegrand {n k : ℕ} {s : ℂ}
    (hs : (2 * (n : ℝ) - 1) < (k : ℝ) + 2 * s.re)
    {Y : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)} (hY : Y ∈ hermPosDefSet n)
    (β : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
    Integrable (shimuraXiIntegrand n k s Y β) (TauCeti.hermitianLebesgue n) := by
  have hcont : Continuous (shimuraXiIntegrand n k s Y β) := by
    have hcont_mat : Continuous (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        (X : Matrix (Fin n) (Fin n) ℂ)) :=
      continuous_matrix fun i j ↦ selfAdjoint.continuous_coe_apply_complex i j
    have hdet1 : Continuous (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        ((X : Matrix (Fin n) (Fin n) ℂ) +
          Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det) :=
      (hcont_mat.add continuous_const).matrix_det
    have hdet2 : Continuous (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        ((X : Matrix (Fin n) (Fin n) ℂ) -
          Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det) :=
      (hcont_mat.sub continuous_const).matrix_det
    have h1 : Continuous (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        (((X : Matrix (Fin n) (Fin n) ℂ) +
          Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det ^ k)⁻¹) :=
      (hdet1.pow k).inv₀ fun X ↦ pow_ne_zero k (det_add_I_posDef_ne_zero hY X)
    have h2 : Continuous (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        (((X : Matrix (Fin n) (Fin n) ℂ) +
          Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det *
          ((X : Matrix (Fin n) (Fin n) ℂ) -
            Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det) ^ (-s)) := by
      refine Continuous.cpow (hdet1.mul hdet2) continuous_const fun X ↦ ?_
      rw [det_add_I_posDef_mul_sub_I]
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
        simp [Complex.normSq_pos.mpr (det_add_I_posDef_ne_zero hY X)]))
    have h3 : Continuous (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        cexp (-2 * Real.pi * Complex.I *
          ((β : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace)) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.mul hcont_mat).matrix_trace)
    exact (h1.mul h2).mul h3
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have hnorm_eq : (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      (‖shimuraXiIntegrand n k s Y β X‖ₑ : ℝ≥0∞)) =
      fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
        ENNReal.ofReal (‖((X : Matrix (Fin n) (Fin n) ℂ) +
          Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-((k : ℝ) + 2 * s.re))) := by
    funext X
    rw [← ofReal_norm, norm_shimuraXiIntegrand s hY β X]
  rw [hasFiniteIntegral_iff_eNorm, hnorm_eq]
  obtain ⟨r, U, hr_pos, hfac⟩ := posDef_add_I_det_factor hY
  let eU :=
    (Matrix.UnitaryGroup.hermitianConj U).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmpU : MeasurePreserving eU (TauCeti.hermitianLebesgue n) (TauCeti.hermitianLebesgue n) :=
    Matrix.UnitaryGroup.measurePreserving_hermitianConj_hermitianLebesgue U
  have hmap_r : Measure.map (hermDiagCongr r) (TauCeti.hermitianLebesgue n) =
      ENNReal.ofReal |(∏ i : Fin n, r i) ^ (2 * n)|⁻¹ • TauCeti.hermitianLebesgue n :=
    map_hermDiagCongr_hermitianLebesgue fun i ↦ (hr_pos i).ne'
  have hmeas_X : Measurable (fun X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      ENNReal.ofReal (‖((X : Matrix (Fin n) (Fin n) ℂ) +
        Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-((k : ℝ) + 2 * s.re)))) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_matrix fun i j ↦ selfAdjoint.continuous_coe_apply_complex i j).add
        continuous_const).matrix_det.norm.rpow_const fun X ↦
          Or.inl (norm_ne_zero_iff.mpr (det_add_I_posDef_ne_zero hY X))).measurable
  let r_inv : Fin n → ℝ := fun i ↦ (r i)⁻¹
  have hcomp_eq : ∀ W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
      hermDiagCongr r ((Matrix.UnitaryGroup.hermitianConj U).symm
        (eU (hermDiagCongr r_inv W))) = W := by
    intro W
    ext i j
    have hU_coe : (eU (hermDiagCongr r_inv W) : Matrix (Fin n) (Fin n) ℂ) =
        (U : Matrix (Fin n) (Fin n) ℂ) *
          ((hermDiagCongr r_inv W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
            Matrix (Fin n) (Fin n) ℂ) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
      Matrix.UnitaryGroup.coe_hermitianConj_apply U _
    have hU_symm : (((Matrix.UnitaryGroup.hermitianConj U).symm
        (eU (hermDiagCongr r_inv W)) : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ) =
        ((hermDiagCongr r_inv W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
          Matrix (Fin n) (Fin n) ℂ) := by
      have h1 : (Matrix.UnitaryGroup.hermitianConj U).symm (eU (hermDiagCongr r_inv W)) =
          hermDiagCongr r_inv W :=
        (Matrix.UnitaryGroup.hermitianConj U).symm_apply_apply _
      rw [h1]
    change (((hermDiagCongr r ((Matrix.UnitaryGroup.hermitianConj U).symm
        (eU (hermDiagCongr r_inv W)))) :
        selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
        Matrix (Fin n) (Fin n) ℂ) i j = (W : Matrix (Fin n) (Fin n) ℂ) i j
    rw [hermDiagCongr_apply, hU_symm, hermDiagCongr_apply]
    have hri : (r i : ℂ) * (r_inv i : ℂ) = 1 := by
      simp [r_inv, Complex.ofReal_ne_zero.mpr (hr_pos i).ne']
    have hrj : (r_inv j : ℂ) * (r j : ℂ) = 1 := by
      simp [r_inv, Complex.ofReal_ne_zero.mpr (hr_pos j).ne']
    calc (r i : ℂ) * ((r_inv i : ℂ) * (W : Matrix (Fin n) (Fin n) ℂ) i j * (r_inv j : ℂ)) *
          (r j : ℂ)
        = ((r i : ℂ) * (r_inv i : ℂ)) * (W : Matrix (Fin n) (Fin n) ℂ) i j *
            ((r_inv j : ℂ) * (r j : ℂ)) := by ring
      _ = (W : Matrix (Fin n) (Fin n) ℂ) i j := by rw [hri, hrj, one_mul, mul_one]
  have hr_inv_pos : ∀ i, 0 < r_inv i := fun i ↦ inv_pos.mpr (hr_pos i)
  have hmap_rinv : Measure.map (hermDiagCongr r_inv) (TauCeti.hermitianLebesgue n) =
      ENNReal.ofReal |(∏ i : Fin n, r_inv i) ^ (2 * n)|⁻¹ • TauCeti.hermitianLebesgue n :=
    map_hermDiagCongr_hermitianLebesgue fun i ↦ (hr_inv_pos i).ne'
  let σ : ℝ := (k : ℝ) + 2 * s.re
  have hdetY_pos : 0 < ‖(Y : Matrix (Fin n) (Fin n) ℂ).det‖ :=
    norm_pos_iff.mpr (by
      have hp := herm_posDef_det_re_pos hY
      intro h0; rw [h0] at hp; simp at hp)
  have hmeas_W : Measurable (fun W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
      ENNReal.ofReal (‖((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det‖ ^ (-σ))) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_matrix fun i j ↦ selfAdjoint.continuous_coe_apply_complex i j).add
        continuous_const).matrix_det.norm.rpow_const fun W ↦
          Or.inl (norm_ne_zero_iff.mpr (det_add_I_herm_ne_zero W))).measurable
  have hscale_Y : ∫⁻ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
      ENNReal.ofReal (‖((X : Matrix (Fin n) (Fin n) ℂ) +
        Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-σ))
      ∂TauCeti.hermitianLebesgue n =
      ENNReal.ofReal |(∏ i : Fin n, r_inv i) ^ (2 * n)| *
        ENNReal.ofReal (‖(Y : Matrix (Fin n) (Fin n) ℂ).det‖ ^ (-σ)) *
        ∫⁻ W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
          ENNReal.ofReal (‖((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det‖ ^ (-σ))
          ∂TauCeti.hermitianLebesgue n := by
    have h1 : ∫⁻ W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
        ENNReal.ofReal (‖(((eU (hermDiagCongr r_inv W) :
          selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
          Matrix (Fin n) (Fin n) ℂ) +
          Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-σ))
        ∂TauCeti.hermitianLebesgue n =
        ENNReal.ofReal |(∏ i : Fin n, r_inv i) ^ (2 * n)|⁻¹ *
          ∫⁻ X : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
            ENNReal.ofReal (‖((X : Matrix (Fin n) (Fin n) ℂ) +
              Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-σ))
            ∂TauCeti.hermitianLebesgue n := by
      have hmeas1 : Measurable (fun A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ) ↦
          ENNReal.ofReal (‖(((eU A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
            Matrix (Fin n) (Fin n) ℂ) +
            Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-σ))) :=
        hmeas_X.comp eU.measurable
      calc ∫⁻ W, ENNReal.ofReal (‖(((eU (hermDiagCongr r_inv W) :
              selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
              Matrix (Fin n) (Fin n) ℂ) +
              Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-σ))
            ∂TauCeti.hermitianLebesgue n
          = ∫⁻ A, ENNReal.ofReal (‖(((eU A :
                selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
                Matrix (Fin n) (Fin n) ℂ) +
                Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-σ))
              ∂(Measure.map (hermDiagCongr r_inv) (TauCeti.hermitianLebesgue n)) :=
            (lintegral_map hmeas1
              (LinearMap.continuous_of_finiteDimensional (hermDiagCongr r_inv)).measurable).symm
        _ = ENNReal.ofReal |(∏ i : Fin n, r_inv i) ^ (2 * n)|⁻¹ *
              ∫⁻ A, ENNReal.ofReal (‖(((eU A :
                selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
                Matrix (Fin n) (Fin n) ℂ) +
                Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-σ))
              ∂TauCeti.hermitianLebesgue n := by
            rw [hmap_rinv, lintegral_smul_measure, smul_eq_mul]
        _ = ENNReal.ofReal |(∏ i : Fin n, r_inv i) ^ (2 * n)|⁻¹ *
              ∫⁻ X, ENNReal.ofReal (‖((X : Matrix (Fin n) (Fin n) ℂ) +
                Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-σ))
              ∂TauCeti.hermitianLebesgue n := by
            congr 1
            exact hmpU.lintegral_comp' hmeas_X.aemeasurable
    have hc_pos : 0 < |(∏ i : Fin n, r_inv i) ^ (2 * n)| :=
      abs_pos.mpr (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hr_inv_pos i).ne'))
    have hmul_inv : ENNReal.ofReal |(∏ i : Fin n, r_inv i) ^ (2 * n)| *
        ENNReal.ofReal |(∏ i : Fin n, r_inv i) ^ (2 * n)|⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one]
    have h2 : ∫⁻ W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
        ENNReal.ofReal (‖(((eU (hermDiagCongr r_inv W) :
          selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
          Matrix (Fin n) (Fin n) ℂ) +
          Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-σ))
        ∂TauCeti.hermitianLebesgue n =
        ENNReal.ofReal (‖(Y : Matrix (Fin n) (Fin n) ℂ).det‖ ^ (-σ)) *
          ∫⁻ W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
            ENNReal.ofReal (‖((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det‖ ^ (-σ))
            ∂TauCeti.hermitianLebesgue n := by
      have hfn : ∀ W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ),
          ENNReal.ofReal (‖(((eU (hermDiagCongr r_inv W) :
            selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) :
            Matrix (Fin n) (Fin n) ℂ) +
            Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-σ)) =
          ENNReal.ofReal (‖(Y : Matrix (Fin n) (Fin n) ℂ).det‖ ^ (-σ)) *
            ENNReal.ofReal (‖((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det‖ ^ (-σ)) := by
        intro W
        rw [hfac (eU (hermDiagCongr r_inv W)), hcomp_eq W, norm_mul,
          Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
          ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
      simp_rw [hfn]
      exact lintegral_const_mul _ hmeas_W
    calc ∫⁻ X, ENNReal.ofReal (‖((X : Matrix (Fin n) (Fin n) ℂ) +
            Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-σ)) ∂TauCeti.hermitianLebesgue n
        = (ENNReal.ofReal |(∏ i : Fin n, r_inv i) ^ (2 * n)| *
            ENNReal.ofReal |(∏ i : Fin n, r_inv i) ^ (2 * n)|⁻¹) *
            ∫⁻ X, ENNReal.ofReal (‖((X : Matrix (Fin n) (Fin n) ℂ) +
              Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-σ))
            ∂TauCeti.hermitianLebesgue n := by
          rw [hmul_inv, one_mul]
      _ = ENNReal.ofReal |(∏ i : Fin n, r_inv i) ^ (2 * n)| *
            (ENNReal.ofReal |(∏ i : Fin n, r_inv i) ^ (2 * n)|⁻¹ *
              ∫⁻ X, ENNReal.ofReal (‖((X : Matrix (Fin n) (Fin n) ℂ) +
                Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-σ))
              ∂TauCeti.hermitianLebesgue n) := by
          rw [mul_assoc]
      _ = ENNReal.ofReal |(∏ i : Fin n, r_inv i) ^ (2 * n)| *
            (ENNReal.ofReal (‖(Y : Matrix (Fin n) (Fin n) ℂ).det‖ ^ (-σ)) *
              ∫⁻ W, ENNReal.ofReal (‖((W : Matrix (Fin n) (Fin n) ℂ) + Complex.I • 1).det‖ ^ (-σ))
              ∂TauCeti.hermitianLebesgue n) := by
          rw [← h1, h2]
      _ = _ := by rw [mul_assoc]
  change ∫⁻ X, ENNReal.ofReal (‖((X : Matrix (Fin n) (Fin n) ℂ) +
      Complex.I • (Y : Matrix (Fin n) (Fin n) ℂ)).det‖ ^ (-σ)) ∂TauCeti.hermitianLebesgue n < ⊤
  rw [hscale_Y]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    (lintegral_herm_add_I_det_norm_rpow_lt_top n hs)

end ShimuraXi

end SiegelEisenstein

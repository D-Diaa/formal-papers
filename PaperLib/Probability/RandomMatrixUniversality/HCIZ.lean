/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.GueEigenvalueDensity
public import PaperLib.Probability.RandomMatrixUniversality.GueJointDensity
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.RepresentationTheory.SU2.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Harish-Chandra--Itzykson--Zuber (HCIZ) Orbital Integral Formula

Pure-proof under standard Lean axioms of the Harish-Chandra--Itzykson--Zuber orbital integral
formula over `U(N)`
(`Matrix.unitaryGroup (Fin N) ℂ`) and its `SU(2)` specialization (`TauCeti.SU2`), combining
`GueJointDensity`, `GueEigenvalueDensity`, and unitary invariance of GUE.

## Main declarations

* `ProbabilityTheory.hcizIntegral`, `hcizIntegral_def`: `U(N)` HCIZ orbital integral against
  `TauCeti.haarProb`.
* `ProbabilityTheory.trace_hermitian_mul_im_eq_zero`, `ofReal_trace_hermitian_mul_re`: reality
  of `Tr (A * B)` for Hermitian `A, B`.
* `ProbabilityTheory.hcizIntegral_comm`, `hcizIntegral_comp_perm_left`,
  `hcizIntegral_comp_perm_right`, `continuous_hcizIntegral`, `continuous_hcizIntegral_left`,
  `hcizIntegral_pos`: symmetries, continuity, and strict positivity.
* `ProbabilityTheory.hcizIntegral_eq_det_div_vandermonde`,
  `hcizIntegral_eq_det_div_det_vandermonde`, `hcizIntegral_eq_sum_perm`,
  `integral_exp_smul_trace_unitaryGroup`, `integral_complex_exp_trace_unitaryGroup`,
  `integral_exp_trace_unitaryGroup_of_isHermitian`: unconditional `U(N)` HCIZ formulas.
* `ProbabilityTheory.hcizIntegral_fin_zero`, `hcizIntegral_fin_one`, `hcizIntegral_fin_two`,
  `hcizIntegral_fin_two_symm`: low-dimensional evaluations (`N = 0, 1, 2`).
* `ProbabilityTheory.circleMulSU2`, `integral_exp_trace_su2_eq_unitaryGroup`,
  `integral_exp_trace_su2_diag_symm`: `U(2) = S¹ · SU(2)` reduction and the `SU(2)` integral
  `sinh (2 x y) / (2 x y)`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Hermitian trace reality and basic properties of the HCIZ orbital integral -/

private abbrev diagℂ {N : ℕ} (a : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i ↦ (a i : ℂ)

private abbrev UMat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

private abbrev UGroup (N : ℕ) := Matrix.unitaryGroup (Fin N) ℂ

/-- The trace of a product of two Hermitian complex matrices has zero imaginary part. -/
theorem trace_hermitian_mul_im_eq_zero {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  have hstar : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hstar; simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- For Hermitian matrices `A, B`, `(A * B).trace` equals its real part coerced to `ℂ`. -/
theorem ofReal_trace_hermitian_mul_re {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace :=
  Complex.ext (by simp) (by simp [trace_hermitian_mul_im_eq_zero hA hB])

/-- The **Harish-Chandra--Itzykson--Zuber (HCIZ) orbital integral** over `U(N)` for real diagonal
spectra `a, b : Fin N → ℝ`: `∫ U ∈ U(N), exp (Re Tr (U * diag(a) * Uᴴ * diag(b))) dU`. -/
def hcizIntegral {N : ℕ} (a b : Fin N → ℝ) : ℝ :=
  ∫ U : Matrix.unitaryGroup (Fin N) ℂ, Real.exp (((U : Matrix (Fin N) (Fin N) ℂ) *
      (Matrix.diagonal fun i ↦ (a i : ℂ)) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ *
      (Matrix.diagonal fun i ↦ (b i : ℂ))).trace.re)
    ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)

/-- Definitional expansion of `ProbabilityTheory.hcizIntegral`. -/
theorem hcizIntegral_def {N : ℕ} (a b : Fin N → ℝ) :
    hcizIntegral a b = ∫ U : Matrix.unitaryGroup (Fin N) ℂ, Real.exp (((U : Matrix (Fin N) (Fin N)
        ℂ) * (Matrix.diagonal fun i ↦ (a i : ℂ)) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ *
        (Matrix.diagonal fun i ↦ (b i : ℂ))).trace.re)
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) := (rfl)

private def permUnitary {N : ℕ} (σ : Equiv.Perm (Fin N)) : UGroup N :=
  ⟨Matrix.of fun i j ↦ if j = σ i then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff']; ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm a) (fun i _ hi ↦ by
      simp [show a ≠ σ i from fun h ↦ hi (σ.symm_apply_eq.mpr h).symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [eq_comm]⟩

private lemma permUnitary_conj_diagonal {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℂ) :
    (permUnitary σ : UMat N) * Matrix.diagonal x * (permUnitary σ : UMat N)ᴴ =
      Matrix.diagonal (x ∘ σ) := by
  ext a b; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have hrow (k : Fin N) : ((permUnitary σ : UMat N) * Matrix.diagonal x) a k =
      if k = σ a then x (σ a) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp only [permUnitary, Matrix.of_apply, Matrix.diagonal_apply, ↓reduceIte]
    split_ifs with h <;> simp [h]
  simp_rw [hrow, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (σ a) (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [permUnitary, σ.injective.eq_iff]

private lemma continuous_hcizIntegrand {N : ℕ} (a b : Fin N → ℝ) : Continuous (fun U : UGroup N ↦
    Real.exp (((U : UMat N) * diagℂ a * (U : UMat N)ᴴ * diagℂ b).trace.re)) :=
  Real.continuous_exp.comp (Complex.continuous_re.comp (Continuous.matrix_trace
    (((continuous_subtype_val.mul continuous_const).mul
      continuous_subtype_val.matrix_conjTranspose).mul continuous_const)))

private lemma continuous_hcizIntegrand_joint (N : ℕ) :
    Continuous (fun p : UGroup N × (Fin N → ℝ) × (Fin N → ℝ) ↦
      Real.exp (((p.1 : UMat N) * diagℂ p.2.1 * (p.1 : UMat N)ᴴ * diagℂ p.2.2).trace.re)) :=
  Real.continuous_exp.comp (Complex.continuous_re.comp (Continuous.matrix_trace
    ((((continuous_subtype_val.comp continuous_fst).mul (Continuous.matrix_diagonal
        (continuous_pi fun i ↦ Complex.continuous_ofReal.comp
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd))))).mul
      (continuous_subtype_val.comp continuous_fst).matrix_conjTranspose).mul
      (Continuous.matrix_diagonal (continuous_pi fun i ↦ Complex.continuous_ofReal.comp
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))))))

/-- Symmetry of the HCIZ orbital integral: `hcizIntegral a b = hcizIntegral b a`. -/
theorem hcizIntegral_comm {N : ℕ} (a b : Fin N → ℝ) : hcizIntegral a b = hcizIntegral b a := by
  rw [hcizIntegral_def, hcizIntegral_def, ← integral_inv_eq_self (μ := TauCeti.haarProb (UGroup N))]
  refine integral_congr_ae (ae_of_all _ fun U ↦ congrArg (fun z : ℂ ↦ Real.exp z.re) ?_)
  change (((U : UMat N)ᴴ * diagℂ a * (U : UMat N)ᴴᴴ * diagℂ b).trace) = _
  rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm (diagℂ a)]; simp only [Matrix.mul_assoc]

/-- Left permutation invariance of `hcizIntegral`. -/
theorem hcizIntegral_comp_perm_left {N : ℕ} (σ : Equiv.Perm (Fin N)) (a b : Fin N → ℝ) :
    hcizIntegral (a ∘ σ) b = hcizIntegral a b := by
  rw [hcizIntegral_def, hcizIntegral_def]
  let f : UGroup N → ℝ := fun U ↦ Real.exp (((U : UMat N) * diagℂ a * (U : UMat N)ᴴ *
    diagℂ b).trace.re)
  rw [show (fun U : UGroup N ↦ Real.exp (((U : UMat N) * diagℂ (a ∘ σ) * (U : UMat N)ᴴ *
        diagℂ b).trace.re)) = fun U ↦ f (U * permUnitary σ) from funext fun U ↦ by
      dsimp only [f, diagℂ]
      rw [show (fun i ↦ ((a ∘ σ) i : ℂ)) = (fun i ↦ (a i : ℂ)) ∘ σ from rfl,
        ← permUnitary_conj_diagonal σ fun i ↦ (a i : ℂ)]
      simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]]
  exact integral_mul_right_eq_self f (permUnitary σ)

/-- Right permutation invariance of `hcizIntegral`. -/
theorem hcizIntegral_comp_perm_right {N : ℕ} (σ : Equiv.Perm (Fin N)) (a b : Fin N → ℝ) :
    hcizIntegral a (b ∘ σ) = hcizIntegral a b := by
  rw [hcizIntegral_comm, hcizIntegral_comp_perm_left, hcizIntegral_comm]

/-- Joint continuity of `hcizIntegral` on `(Fin N → ℝ) × (Fin N → ℝ)`. -/
theorem continuous_hcizIntegral (N : ℕ) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ hcizIntegral p.1 p.2) := by
  rw [continuous_iff_continuousAt]; intro p₀
  obtain ⟨C, hC⟩ := (isCompact_univ.prod (isCompact_closedBall p₀ 1)).exists_bound_of_continuousOn
    (continuous_hcizIntegrand_joint N).continuousOn
  refine continuousAt_of_dominated (bound := fun _ : UGroup N ↦ C)
    (Filter.Eventually.of_forall fun p ↦ (continuous_hcizIntegrand p.1 p.2).aestronglyMeasurable)
    ?_ (integrable_const C) (ae_of_all _ fun U ↦ ((continuous_hcizIntegrand_joint N).comp
      ((continuous_const (y := U)).prodMk continuous_id)).continuousAt)
  filter_upwards [Metric.closedBall_mem_nhds p₀ zero_lt_one] with p hp
  exact ae_of_all _ fun U ↦ hC (U, p) ⟨Set.mem_univ U, hp⟩

/-- Continuity of `a ↦ hcizIntegral a b` for fixed `b`. -/
theorem continuous_hcizIntegral_left {N : ℕ} (b : Fin N → ℝ) :
    Continuous (fun a : Fin N → ℝ ↦ hcizIntegral a b) :=
  (continuous_hcizIntegral N).comp (g := fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ hcizIntegral p.1 p.2)
    (f := fun a : Fin N → ℝ ↦ (a, b)) (by fun_prop)

/-- The HCIZ orbital integral is strictly positive for all real spectra `a, b`. -/
theorem hcizIntegral_pos {N : ℕ} (a b : Fin N → ℝ) : 0 < hcizIntegral a b := by
  rw [hcizIntegral_def]; have hf := continuous_hcizIntegrand a b
  obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨1, Set.mem_univ _⟩ hf.continuousOn
  have hle : Real.exp (((U₀ : UMat N) * diagℂ a * (U₀ : UMat N)ᴴ * diagℂ b).trace.re) ≤
      ∫ U, Real.exp (((U : UMat N) * diagℂ a * (U : UMat N)ᴴ * diagℂ b).trace.re)
        ∂TauCeti.haarProb (UGroup N) :=
    (by simp : _ = ∫ _U, Real.exp (((U₀ : UMat N) * diagℂ a * (U₀ : UMat N)ᴴ * diagℂ b).trace.re)
        ∂TauCeti.haarProb (UGroup N)).trans_le (integral_mono (integrable_const _)
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun U ↦ hmin (Set.mem_univ U))
  exact lt_of_lt_of_le (Real.exp_pos _) hle

/-- Evaluating `hcizIntegral` at `a = 0` gives `1`. -/
@[simp] theorem hcizIntegral_zero_left {N : ℕ} (b : Fin N → ℝ) :
    hcizIntegral 0 b = 1 := by simp [hcizIntegral_def]

/-- Evaluating `hcizIntegral` at `b = 0` gives `1`. -/
@[simp] theorem hcizIntegral_zero_right {N : ℕ} (a : Fin N → ℝ) :
    hcizIntegral a 0 = 1 := by simp [hcizIntegral_def]

/-- Base case `N = 0`: the `U(0)` HCIZ orbital integral equals `1`. -/
@[simp] theorem hcizIntegral_fin_zero (a b : Fin 0 → ℝ) :
    hcizIntegral a b = 1 := by simp [hcizIntegral_def, Matrix.trace]

/-- Base case `N = 1`: the `U(1)` HCIZ orbital integral equals `exp (a 0 * b 0)`. -/
@[simp] theorem hcizIntegral_fin_one (a b : Fin 1 → ℝ) :
    hcizIntegral a b = Real.exp (a 0 * b 0) := by
  rw [hcizIntegral_def]
  simp_rw [show ∀ U : UGroup 1, Real.exp (((U : UMat 1) * diagℂ a * (U : UMat 1)ᴴ *
      diagℂ b).trace.re) = Real.exp (a 0 * b 0) from fun U ↦ by
    have hu0 : (U : UMat 1) 0 0 * star ((U : UMat 1) 0 0) = 1 := by
      have hUu : (U : UMat 1) * (U : UMat 1)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUu 0) 0
    congr 1; simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one, Matrix.mul_apply, diagℂ,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply, ↓reduceIte]
    rw [show (U : UMat 1) 0 0 * (a 0 : ℂ) * star ((U : UMat 1) 0 0) * (b 0 : ℂ) =
      ((U : UMat 1) 0 0 * star ((U : UMat 1) 0 0)) * ((a 0 * b 0 : ℝ) : ℂ) by push_cast; ring,
      hu0, one_mul, Complex.ofReal_re]]; simp

private lemma exists_unitary_conj_diagonal_eigenvalues₀ {N : ℕ} {A : UMat N} (hA : A.IsHermitian) :
    ∃ V : UGroup N, A = (V : UMat N) * diagℂ (fun i : Fin N ↦
        hA.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) * (V : UMat N)ᴴ := by
  have hchar : (diagℂ fun i : Fin N ↦
      hA.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)).charpoly = A.charpoly := by
    rw [Matrix.charpoly_diagonal, hA.charpoly_eq, Fintype.prod_equiv (finCongr (Fintype.card_fin
      N).symm) _ (fun k ↦ Polynomial.X - Polynomial.C (hA.eigenvalues₀ k : ℂ)) fun _ ↦ rfl]
    have hms : (Finset.univ.val.map fun k ↦ (hA.eigenvalues₀ k : ℂ)) =
        Finset.univ.val.map fun i ↦ (hA.eigenvalues i : ℂ) := by
      simpa [RCLike.ofReal_eq_complex_ofReal] using
        hA.roots_charpoly_eq_eigenvalues₀.symm.trans hA.roots_charpoly_eq_eigenvalues
    simp only [RCLike.ofReal_eq_complex_ofReal]
    rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod,
      show (Finset.univ.val.map fun k ↦ Polynomial.X - Polynomial.C (hA.eigenvalues₀ k : ℂ)) =
        (Finset.univ.val.map fun k ↦ (hA.eigenvalues₀ k : ℂ)).map
          (fun z ↦ Polynomial.X - Polynomial.C z) by rw [Multiset.map_map]; rfl,
      hms, Multiset.map_map]; rfl
  exact (exists_unitary_conj_of_charpoly_eq (isHermitian_diag_ofReal _) hA hchar).imp fun _ ↦
    Eq.symm

/-- Reduction of the orbital integral of arbitrary Hermitian matrices `A, B` to `hcizIntegral` on
their descending eigenvalue vectors. -/
theorem integral_exp_trace_unitaryGroup_eq_hcizIntegral {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ, Real.exp (((U : Matrix (Fin N) (Fin N) ℂ) * A *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * B).trace.re)
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      hcizIntegral (fun i : Fin N ↦ hA.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
        (fun i : Fin N ↦ hB.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) := by
  obtain ⟨V, hV⟩ := exists_unitary_conj_diagonal_eigenvalues₀ hA
  obtain ⟨W, hW⟩ := exists_unitary_conj_diagonal_eigenvalues₀ hB
  let DA := diagℂ (fun i : Fin N ↦ hA.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
  let DB := diagℂ (fun i : Fin N ↦ hB.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
  let f : UGroup N → ℝ := fun U ↦ Real.exp (((U : UMat N) * DA * (U : UMat N)ᴴ * DB).trace.re)
  rw [hcizIntegral_def]
  simp_rw [show ∀ U : UGroup N, Real.exp (((U : UMat N) * A * (U : UMat N)ᴴ * B).trace.re) =
      f (W⁻¹ * (U * V)) from fun U ↦ by
    congr 2; rw [hV, hW]; have hWinv : ((W⁻¹ : UGroup N) : UMat N) = (W : UMat N)ᴴ := rfl
    simp only [DA, DB, Submonoid.coe_mul, hWinv, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (W : UMat N)ᴴ]; simp only [Matrix.mul_assoc]]
  change ∫ U, f (W⁻¹ * (U * V)) ∂TauCeti.haarProb _ = ∫ U, f U ∂TauCeti.haarProb _
  rw [integral_mul_right_eq_self (f := fun U ↦ f (W⁻¹ * U)) V, integral_mul_left_eq_self f W⁻¹]

/-! ### Section 2: Girsanov shift and Haar averaging for the unscaled GUE -/

private abbrev eigVec {N : ℕ} (h : Fin N × Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ (isHermitian_unscaledGueMatrix N h).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)

private lemma continuous_eigVec (N : ℕ) : Continuous (eigVec (N := N)) :=
  continuous_pi fun _ ↦ (continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
    ((continuous_unscaledGueMatrix N).subtype_mk (isHermitian_unscaledGueMatrix N)))

private lemma unscaledGueMatrix_eq_smul_gaussianEnsemble {N : ℕ} (hN : 0 < N)
    (g : Fin N × Fin N → ℝ) :
    ((Real.sqrt N : ℝ) : ℂ) • gaussianEnsemble 2 N g = unscaledGueMatrix N g := by
  rw [gaussianEnsemble_two_eq_smul_unscaled N g]
  have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hsN, Complex.ofReal_one, one_mul]

private lemma unscaledGueMatrix_add_diag {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    (g : Fin N × Fin N → ℝ) : diagℂ a + unscaledGueMatrix N g =
      unscaledGueMatrix N ((fun p : Fin N × Fin N ↦ if p.1 = p.2 then a p.1 else 0) + g) := by
  let a₀ : Fin N × Fin N → ℝ := fun p ↦ if p.1 = p.2 then a p.1 else 0
  have hdiag : diagCoord N a = Real.sqrt N • a₀ := by
    ext ⟨i, j⟩; rw [diagCoord_apply]; simp only [Pi.smul_apply, smul_eq_mul, a₀]; split_ifs <;> simp
  dsimp only [diagℂ]
  rw [← unscaledGueMatrix_eq_smul_gaussianEnsemble hN,
    ← unscaledGueMatrix_eq_smul_gaussianEnsemble hN, gaussianEnsemble_two_add, smul_add,
    ← gaussianEnsemble_diagCoord hN a, hdiag, gaussianEnsemble_two_smul]
  ext i j; simp [Complex.real_smul, a₀]

private lemma trace_unscaledGueMatrix_mul_diagonal {N : ℕ} (hN : 0 < N) (h : Fin N × Fin N → ℝ)
    (a : Fin N → ℝ) : (unscaledGueMatrix N h * diagℂ a).trace.re = ∑ i : Fin N, h (i, i) * a i := by
  have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  rw [← unscaledGueMatrix_eq_smul_gaussianEnsemble hN, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
    gaussianEnsemble_apply_self_of_ne_one (β := 2) h (by decide) i, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp [hsN]

private lemma gaussianMatrixMeasure_eq_withDensity (N : ℕ) : gaussianMatrixMeasure N =
    volume.withDensity (fun g : Fin N × Fin N → ℝ ↦ ∏ p, gaussianPDF 0 1 (g p)) := by
  rw [gaussianMatrixMeasure_def]
  refine Measure.pi_eq (μ := fun _ : Fin N × Fin N ↦ gaussianReal 0 1) fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hEq : (Set.univ.pi s).indicator (fun g : Fin N × Fin N → ℝ ↦ ∏ p, gaussianPDF 0 1 (g p)) =
      fun g ↦ ENNReal.ofReal (∏ p, (s p).indicator (gaussianPDFReal 0 1) (g p)) := by
    ext g; by_cases hg : g ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hg]
      simp_rw [show ∀ p, (s p).indicator (gaussianPDFReal 0 1) (g p) = gaussianPDFReal 0 1 (g p)
          from fun p ↦ Set.indicator_of_mem (hg p trivial) _, gaussianPDF_def]
      exact (ENNReal.ofReal_prod_of_nonneg fun p _ ↦ gaussianPDFReal_nonneg 0 1 (g p)).symm
    · rw [Set.indicator_of_notMem hg]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hg; obtain ⟨p₀, hp₀⟩ := hg
      rw [Finset.prod_eq_zero (Finset.mem_univ p₀) (Set.indicator_of_notMem hp₀ _),
        ENNReal.ofReal_zero]
  have hint : Integrable (fun g : Fin N × Fin N → ℝ ↦
      ∏ p, (s p).indicator (gaussianPDFReal 0 1) (g p)) volume :=
    Integrable.fintype_prod fun p ↦ (integrable_gaussianPDFReal 0 1).indicator (hs p)
  rw [hEq]; dsimp only
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun g ↦ Finset.prod_nonneg fun p _ ↦
        Set.indicator_nonneg (fun x _ ↦ gaussianPDFReal_nonneg 0 1 x) _),
    integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg fun p _ ↦
      integral_nonneg fun x ↦ Set.indicator_nonneg (fun y _ ↦ gaussianPDFReal_nonneg 0 1 y) _]
  exact Finset.prod_congr rfl fun p _ ↦ by
    rw [integral_indicator (hs p), ← gaussianReal_apply_eq_integral 0 one_ne_zero (s p)]

private lemma integral_shift_gaussianMatrixMeasure {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    (F : (Fin N × Fin N → ℝ) → ℝ) :
    ∫ g, F ((fun p : Fin N × Fin N ↦ if p.1 = p.2 then a p.1 else 0) + g)
      ∂gaussianMatrixMeasure N = Real.exp (-(∑ i : Fin N, a i ^ 2) / 2) *
      ∫ h, F h * Real.exp ((unscaledGueMatrix N h * diagℂ a).trace.re)
        ∂gaussianMatrixMeasure N := by
  let a₀ : Fin N × Fin N → ℝ := fun p ↦ if p.1 = p.2 then a p.1 else 0
  let ρ : (Fin N × Fin N → ℝ) → ℝ≥0∞ := fun g ↦ ∏ p, gaussianPDF 0 1 (g p)
  have hρm : Measurable ρ :=
    Finset.measurable_prod _ fun p _ ↦ (measurable_gaussianPDF 0 1).comp (measurable_pi_apply p)
  have hρf : ∀ᵐ g ∂volume, ρ g < ⊤ := .of_forall fun _ ↦
    ENNReal.prod_lt_top fun _ _ ↦ by rw [gaussianPDF_def]; exact ENNReal.ofReal_lt_top
  have hρR (g) : (ρ g).toReal = ∏ p, gaussianPDFReal 0 1 (g p) := by
    simp only [ρ, gaussianPDF_def]
    rw [← ENNReal.ofReal_prod_of_nonneg fun p _ ↦ gaussianPDFReal_nonneg 0 1 (g p),
      ENNReal.toReal_ofReal (Finset.prod_nonneg fun p _ ↦ gaussianPDFReal_nonneg 0 1 (g p))]
  rw [gaussianMatrixMeasure_eq_withDensity N, integral_withDensity_eq_integral_toReal_smul hρm hρf,
    integral_withDensity_eq_integral_toReal_smul hρm hρf]
  simp_rw [smul_eq_mul, hρR]
  rw [← integral_sub_right_eq_self (fun g ↦ (∏ p, gaussianPDFReal 0 1 (g p)) * F (a₀ + g)) a₀,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only; rw [add_sub_cancel a₀ h]
  have hfac (p : Fin N × Fin N) : gaussianPDFReal 0 1 (h p - a₀ p) =
      gaussianPDFReal 0 1 (h p) * Real.exp (-(a₀ p ^ 2) / 2 + h p * a₀ p) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hdiag (φ : Fin N × Fin N → ℝ) (h0 : ∀ i j, i ≠ j → φ (i, j) = 0) :
      ∑ p : Fin N × Fin N, φ p = ∑ i : Fin N, φ (i, i) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i
      (fun j _ hji ↦ h0 i j (Ne.symm hji)) (fun hi ↦ absurd (Finset.mem_univ i) hi)
  have hsq : ∑ p : Fin N × Fin N, a₀ p ^ 2 = ∑ i : Fin N, a i ^ 2 :=
    (hdiag (fun p ↦ a₀ p ^ 2) fun i j hij ↦ by simp [a₀, hij]).trans (by simp [a₀])
  have hdot : ∑ p : Fin N × Fin N, h p * a₀ p = ∑ i : Fin N, h (i, i) * a i :=
    (hdiag (fun p ↦ h p * a₀ p) fun i j hij ↦ by simp [a₀, hij]).trans (by simp [a₀])
  change (∏ p, gaussianPDFReal 0 1 (h p - a₀ p)) * F h = _
  simp_rw [hfac, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_neg_distrib, hsq, hdot, trace_unscaledGueMatrix_mul_diagonal hN, Real.exp_add]; ring

private lemma abs_trace_unitary_conj_mul_diagonal_le {N : ℕ}
    (U : UGroup N) {H : UMat N} (hH : H.IsHermitian) (a : Fin N → ℝ) :
    |((U : UMat N) * H * (U : UMat N)ᴴ * diagℂ a).trace.re| ≤ Real.sqrt (∑ i : Fin N,
      hH.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i) ^ 2) * ∑ i : Fin N, |a i| := by
  let M : UMat N := (U : UMat N) * H * (U : UMat N)ᴴ
  obtain ⟨V, hV⟩ := exists_unitary_conj_diagonal_eigenvalues₀ hH
  let W : UGroup N := U * V; let lam : Fin N → ℝ := fun i ↦
    hH.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i); let D : UMat N := diagℂ lam
  have hM : M = (W : UMat N) * D * (W : UMat N)ᴴ := by
    change (U : UMat N) * H * (U : UMat N)ᴴ = _
    rw [hV]; simp only [W, D, lam, Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hfrob : ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2 = ∑ i : Fin N, lam i ^ 2 := by
    rw [show ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2 = (Mᴴ * M).trace.re by
      rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Matrix.diag_apply, Matrix.mul_apply,
        Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re], hM]
    have hWu : (W : UMat N)ᴴ * (W : UMat N) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp W.2
    have hD : Dᴴ = D := (isHermitian_diag_ofReal lam).eq
    rw [show (((W : UMat N) * D * (W : UMat N)ᴴ)ᴴ *
        ((W : UMat N) * D * (W : UMat N)ᴴ)).trace = (D * D).trace by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD, Matrix.mul_assoc]
      rw [show (W : UMat N)ᴴ * ((W : UMat N) * (D * (W : UMat N)ᴴ)) = D * (W : UMat N)ᴴ by
        rw [← Matrix.mul_assoc, hWu, Matrix.one_mul],
        Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hWu, Matrix.mul_one]]
    simp only [D, diagℂ, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag_apply,
      Matrix.diagonal_apply_eq, Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  have hdiag_le (i : Fin N) : ‖M i i‖ ≤ Real.sqrt (∑ k : Fin N, lam k ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt <| hfrob ▸
      (Finset.single_le_sum (f := fun j ↦ ‖M i j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun r ↦ ∑ j : Fin N, ‖M r j‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)))
  change |(M * diagℂ a).trace.re| ≤ _
  rw [show (M * diagℂ a).trace.re = ∑ i : Fin N, (M i i).re * a i by
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.diag_apply, Matrix.mul_diagonal]; simp,
    Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_); rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm (M i i)).trans (hdiag_le i))
    (abs_nonneg _)

private lemma isOpen_strictAnti (N : ℕ) : IsOpen {x : Fin N → ℝ | StrictAnti x} := by
  rw [show {x : Fin N → ℝ | StrictAnti x} =
      ⋂ i : Fin N, ⋂ j : Fin N, if i < j then {x | x j < x i} else Set.univ by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i j ↦ by split_ifs with hij <;> [exact h hij; exact Set.mem_univ _],
      fun h i j hij ↦ by have := h i j; rwa [ite_eq_left hij] at this⟩]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
  split_ifs <;> [exact isOpen_lt (continuous_apply j) (continuous_apply i); exact isOpen_univ]

private lemma integral_unscaledGue_haar_avg {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {φ : (Fin N → ℝ) → ℝ} (hφ_cont : Continuous φ) {M R : ℝ} (hM : 0 ≤ M)
    (hφ_bdd : ∀ x, |φ x| ≤ M) (hφ_supp : ∀ x, R < ‖x‖ → φ x = 0) :
    ∫ h, φ (eigVec h) * Real.exp ((unscaledGueMatrix N h * diagℂ a).trace.re)
      ∂gaussianMatrixMeasure N =
      ∫ h, φ (eigVec h) * hcizIntegral (eigVec h) a ∂gaussianMatrixMeasure N := by
  let haar := TauCeti.haarProb (UGroup N); let μG := gaussianMatrixMeasure N
  let K : UGroup N → (Fin N × Fin N → ℝ) → ℝ := fun U h ↦ φ (eigVec h) *
    Real.exp (((U : UMat N) * unscaledGueMatrix N h * (U : UMat N)ᴴ * diagℂ a).trace.re)
  have hK_int : Integrable (Function.uncurry K) (haar.prod μG) := by
    refine Integrable.of_bound ((hφ_cont.comp ((continuous_eigVec N).comp continuous_snd)).mul
        (Real.continuous_exp.comp (Complex.continuous_re.comp (Continuous.matrix_trace
          ((((continuous_subtype_val.comp continuous_fst).mul ((continuous_unscaledGueMatrix
            N).comp continuous_snd)).mul (continuous_subtype_val.comp
            continuous_fst).matrix_conjTranspose).mul continuous_const))))).aestronglyMeasurable
      (M * Real.exp (Real.sqrt ((N : ℝ) * R ^ 2) * ∑ i : Fin N, |a i|))
      (.of_forall fun ⟨U, h⟩ ↦ ?_)
    dsimp only [Function.uncurry, K]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases hnorm : R < ‖eigVec h‖
    · rw [hφ_supp (eigVec h) hnorm, abs_zero, zero_mul]; exact mul_nonneg hM (Real.exp_nonneg _)
    · push Not at hnorm
      have hsum_le : ∑ i : Fin N, eigVec h i ^ 2 ≤ (N : ℝ) * R ^ 2 := by
        calc ∑ i : Fin N, eigVec h i ^ 2 ≤ ∑ _i : Fin N, R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm (eigVec h) i).trans hnorm) 2
          _ = (N : ℝ) * R ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul (hφ_bdd (eigVec h)) (Real.exp_le_exp.mpr <| (le_abs_self _).trans <|
        (abs_trace_unitary_conj_mul_diagonal_le U (isHermitian_unscaledGueMatrix N h) a).trans <|
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsum_le)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (Real.exp_nonneg _) hM
  have hU_inv (U : UGroup N) : ∫ h, K U h ∂μG = ∫ h, K 1 h ∂μG := by
    let T := (gueConjLinearEquiv hN U).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    rw [← (measurePreserving_gueConj hN U).integral_comp' (g := K 1)]
    refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
    have hconj :
        unscaledGueMatrix N (T h) = (U : UMat N) * unscaledGueMatrix N h * (U : UMat N)ᴴ := by
      rw [← unscaledGueMatrix_eq_smul_gaussianEnsemble hN,
        ← unscaledGueMatrix_eq_smul_gaussianEnsemble hN]
      change ((Real.sqrt N : ℝ) : ℂ) • gaussianEnsemble 2 N (gueConjLinearEquiv hN U h) = _
      rw [gaussianEnsemble_gueConjLinearEquiv hN U h, Matrix.mul_smul, Matrix.smul_mul]
    have heig_eq : eigVec (T h) = eigVec h := funext fun _ ↦ congr_fun
      (eigenvalues₀_eq_of_charpoly_eq (isHermitian_unscaledGueMatrix N (T h))
        (isHermitian_unscaledGueMatrix N h) (by
          rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
            show (U : UMat N)ᴴ * (U : UMat N) = 1 from by
              simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2,
            Matrix.one_mul])) _
    change K U h = K 1 (T h); dsimp only [K]; rw [heig_eq, hconj]
    simp only [OneMemClass.coe_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  rw [show (∫ h, φ (eigVec h) * Real.exp ((unscaledGueMatrix N h * diagℂ a).trace.re) ∂μG) =
      ∫ h, K 1 h ∂μG from integral_congr_ae (ae_of_all _ fun h ↦ by simp [K])]
  calc ∫ h, K 1 h ∂μG = ∫ _U, (∫ h, K 1 h ∂μG) ∂haar := by simp [haar]
    _ = ∫ U, (∫ h, K U h ∂μG) ∂haar := integral_congr_ae (ae_of_all _ fun U ↦ (hU_inv U).symm)
    _ = ∫ h, (∫ U, K U h ∂haar) ∂μG := integral_integral_swap hK_int
    _ = ∫ h, φ (eigVec h) * hcizIntegral (eigVec h) a ∂μG :=
        integral_congr_ae (ae_of_all _ fun h ↦ by
          simp only [K, integral_const_mul]; congr 1
          obtain ⟨σ, hσ⟩ := exists_perm_eigenvalues₀_diagonal a
          rw [integral_exp_trace_unitaryGroup_eq_hcizIntegral
            (isHermitian_unscaledGueMatrix N h) (isHermitian_diag_ofReal a),
            show (fun i : Fin N ↦ (isHermitian_diag_ofReal a).eigenvalues₀
              (finCongr (Fintype.card_fin N).symm i)) = a ∘ σ from funext fun i ↦ congr_fun hσ i,
            hcizIntegral_comp_perm_right])

private lemma integral_unscaledGue_hciz_eq_ordered {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ)
    {φ : (Fin N → ℝ) → ℝ} (hφ_cont : Continuous φ) :
    ∫ h, φ (eigVec h) * hcizIntegral (eigVec h) a ∂gaussianMatrixMeasure N =
      ∫ x in {x : Fin N → ℝ | StrictAnti x},
        φ x * hcizIntegral x a * gueUnscaledOrderedDensity N x ∂volume := by
  rw [← integral_map (f := fun x ↦ φ x * hcizIntegral x a)
      (continuous_eigVec N).measurable.aemeasurable
      (hφ_cont.mul (continuous_hcizIntegral_left a)).aestronglyMeasurable,
    map_eigenvalues₀_unscaledGueMatrix_eq_withDensity N hN]
  have hS : MeasurableSet {x : Fin N → ℝ | StrictAnti x} := (isOpen_strictAnti N).measurableSet
  have hw_meas : Measurable (fun x : Fin N → ℝ ↦ {x : Fin N → ℝ | StrictAnti x}.indicator
      (fun x ↦ ENNReal.ofReal (gueUnscaledOrderedDensity N x)) x) :=
    (ENNReal.measurable_ofReal.comp (measurable_gueUnscaledOrderedDensity N)).indicator hS
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas
      (.of_forall fun x ↦ by by_cases hx : StrictAnti x <;> simp [hx]), ← integral_indicator hS]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : StrictAnti x
  · simp only [Set.mem_ofPred_eq, hx, Set.indicator_of_mem, smul_eq_mul,
      ENNReal.toReal_ofReal (gueUnscaledOrderedDensity_nonneg N x)]; ring
  · simp [hx]

/-! ### Section 3: The unconditional `U(N)` HCIZ integral formula -/

private lemma tmVdmProd_eq_vandermondeProd {N : ℕ} (x : Fin N → ℝ) :
    tmVdmProd x = vandermondeProd x := by
  rw [vandermondeProd_eq_prod_Ioi, vandermondeProd_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [show Finset.Ioi i = Finset.univ.filter (i < ·) by ext j; simp]

private lemma det_exp_sub_sq_div_two {N : ℕ} (x a : Fin N → ℝ) :
    (Matrix.of fun i j : Fin N ↦ Real.exp (-(N : ℝ) / (2 * (N : ℝ)) * (x i - a j) ^ 2)).det =
      if N = 0 then 1
      else Real.exp (-(∑ i : Fin N, x i ^ 2) / 2) * Real.exp (-(∑ j : Fin N, a j ^ 2) / 2) *
        (Matrix.of fun i j : Fin N ↦ Real.exp (x i * a j)).det := by
  by_cases hN : N = 0
  · subst hN; simp
  · rw [ite_eq_right hN]; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    let D₁ : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun i ↦ Real.exp (-(x i ^ 2) / 2)
    let D₂ : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal fun j ↦ Real.exp (-(a j ^ 2) / 2)
    let E : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ Real.exp (x i * a j)
    rw [show (Matrix.of fun i j : Fin N ↦
          Real.exp (-(N : ℝ) / (2 * (N : ℝ)) * (x i - a j) ^ 2)) = D₁ * E * D₂ by
        ext i j; simp only [D₁, D₂, E, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hN0]; ring,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      ← Real.exp_sum, ← Real.exp_sum]
    simp only [← Finset.sum_div, Finset.sum_neg_distrib]; ring

private lemma eq_of_setIntegral_tent_eq {N : ℕ} {W : Set (Fin N → ℝ)} (hW : IsOpen W)
    {F₁ F₂ : (Fin N → ℝ) → ℝ} (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) {x₀ : Fin N → ℝ}
    (hx₀ : x₀ ∈ W) (heq : ∀ {δ : ℝ}, 0 < δ → Metric.closedBall x₀ δ ⊆ W →
      ∫ x in W, max 0 (δ - dist x x₀) * F₁ x ∂volume =
        ∫ x in W, max 0 (δ - dist x x₀) * F₂ x ∂volume) : F₁ x₀ = F₂ x₀ := by
  by_contra hne; obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hW x₀ hx₀
  obtain ⟨s, hs_pos⟩ : ∃ s : ℝ, 0 < s * (F₁ x₀ - F₂ x₀) :=
    (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨-1, by linarith⟩) (fun h ↦ ⟨1, by linarith⟩)
  have hs_cont : Continuous (fun x ↦ s * (F₁ x - F₂ x)) := continuous_const.mul (hF₁.sub hF₂)
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hs_cont) x₀ hs_pos
  let δ : ℝ := min (r₁ / 2) (r₂ / 2); have hδ : 0 < δ := lt_min (half_pos hr₁) (half_pos hr₂)
  have hcb_W : Metric.closedBall x₀ δ ⊆ W := fun x hx ↦ hr₁_sub <|
    (Metric.mem_closedBall.mp hx).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁))
  have hcb_pos : ∀ x ∈ Metric.closedBall x₀ δ, 0 < s * (F₁ x - F₂ x) := fun x hx ↦ hr₂_sub <|
    (Metric.mem_closedBall.mp hx).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂))
  let ψ : (Fin N → ℝ) → ℝ := fun x ↦ max 0 (δ - dist x x₀)
  have hψ_cont : Continuous ψ :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hcs (g : (Fin N → ℝ) → ℝ) (hg : Continuous g) : IntegrableOn (fun x ↦ ψ x * g x) W volume :=
    ((hψ_cont.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall x₀ δ) fun x hx ↦ by
        by_contra hnot; rw [Metric.mem_closedBall, not_le] at hnot
        exact hx (by simp [ψ, max_eq_left (by linarith : δ - dist x x₀ ≤ 0)]))).integrableOn
  have hzero : ∫ x in W, ψ x * (s * (F₁ x - F₂ x)) ∂volume = 0 := by
    rw [show (fun x ↦ ψ x * (s * (F₁ x - F₂ x))) = fun x ↦ s * (ψ x * F₁ x - ψ x * F₂ x) from
      funext fun x ↦ by ring, integral_const_mul, integral_sub (hcs F₁ hF₁) (hcs F₂ hF₂),
      heq hδ hcb_W, sub_self, mul_zero]
  obtain ⟨r₃, hr₃, hr₃_sub⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt continuous_const hs_cont) x₀ (half_lt_self hs_pos)
  let r : ℝ := min (δ / 2) r₃; have hr : 0 < r := lt_min (half_pos hδ) hr₃
  have hbr_W : Metric.ball x₀ r ⊆ W := fun x hx ↦ hcb_W (Metric.ball_subset_closedBall
    (Metric.ball_subset_ball ((min_le_left _ _).trans (half_lt_self hδ).le) hx))
  have hgt : 0 < ∫ x in W, ψ x * (s * (F₁ x - F₂ x)) ∂volume := by
    calc 0 < ∫ _x in Metric.ball x₀ r, (δ / 2) * ((s * (F₁ x₀ - F₂ x₀)) / 2) ∂volume := by
          rw [setIntegral_const, smul_eq_mul]
          exact mul_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr).ne'
            measure_ball_lt_top.ne) (mul_pos (half_pos hδ) (half_pos hs_pos))
      _ ≤ ∫ x in Metric.ball x₀ r, ψ x * (s * (F₁ x - F₂ x)) ∂volume :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            ((hcs _ hs_cont).mono_set hbr_W) Metric.isOpen_ball.measurableSet fun x hx ↦ by
              have hd : dist x x₀ < δ / 2 := (Metric.mem_ball.mp hx).trans_le (min_le_left _ _)
              exact mul_le_mul (le_trans (by linarith) (le_max_right _ _))
                (hr₃_sub ((Metric.mem_ball.mp hx).trans_le (min_le_right _ _))).le
                (half_pos hs_pos).le (le_max_left 0 _)
      _ ≤ _ := setIntegral_mono_set (hcs _ hs_cont) (ae_of_all _ fun x ↦ by
          by_cases hmem : x ∈ Metric.closedBall x₀ δ
          · exact mul_nonneg (le_max_left _ _) (hcb_pos x hmem).le
          · rw [Metric.mem_closedBall, not_le] at hmem
            simp [ψ, max_eq_left (by linarith : δ - dist x x₀ ≤ 0)]) hbr_W.eventuallySubset
  linarith

private lemma hcizIntegral_eq_of_strictAnti {N : ℕ} (hN : 0 < N)
    {a x₀ : Fin N → ℝ} (ha : Function.Injective a) (hx₀ : StrictAnti x₀) :
    hcizIntegral x₀ a = (∏ k : Fin N, (k.val.factorial : ℝ)) *
        (Matrix.of fun i j : Fin N ↦ Real.exp (x₀ i * a j)).det /
        (vandermondeProd x₀ * vandermondeProd a) := by
  let W : Set (Fin N → ℝ) := {x | StrictAnti x}
  let Kmat (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ Real.exp (-(N : ℝ) / (2 * (N : ℝ)) * (x i - a j) ^ 2)
  let F₁ : (Fin N → ℝ) → ℝ := fun x ↦
    Real.exp (-(∑ i : Fin N, a i ^ 2) / 2) * hcizIntegral x a * gueUnscaledOrderedDensity N x
  let F₂ : (Fin N → ℝ) → ℝ := fun x ↦
    (vandermondeProd a)⁻¹ * ((Real.sqrt (2 * Real.pi)) ^ N)⁻¹ * vandermondeProd x * (Kmat x).det
  have hgd_cont : Continuous (gueUnscaledOrderedDensity N) := by
    rw [show gueUnscaledOrderedDensity N = fun lam ↦ gueUnscaledNormConst N *
        Real.exp (-(∑ i : Fin N, lam i ^ 2) / 2) * (tmVdmProd lam) ^ 2
      from funext (gueUnscaledOrderedDensity_def N)]
    exact (continuous_const.mul (Real.continuous_exp.comp (((continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).pow 2).neg).div_const 2))).mul ((continuous_tm_vdmProd N).pow 2)
  have hv_cont : Continuous (vandermondeProd (N := N)) := by
    rw [show vandermondeProd (N := N) = tmVdmProd from
      funext fun x ↦ (tmVdmProd_eq_vandermondeProd x).symm]; exact continuous_tm_vdmProd N
  have hKdet_cont : Continuous (fun x ↦ (Kmat x).det) :=
    Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ by fun_prop)
  have hF_eq : F₁ x₀ = F₂ x₀ := by
    refine eq_of_setIntegral_tent_eq (isOpen_strictAnti N)
      ((continuous_const.mul (continuous_hcizIntegral_left a)).mul hgd_cont)
      ((continuous_const.mul hv_cont).mul hKdet_cont) hx₀ fun {δ} hδ hsub ↦ ?_
    let ψ : (Fin N → ℝ) → ℝ := fun x ↦ max 0 (δ - dist x x₀)
    have hψ_cont : Continuous ψ :=
      continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
    have hψ_zero {x : Fin N → ℝ} (hx : x ∉ Metric.closedBall x₀ δ) : ψ x = 0 :=
      max_eq_left (by linarith [not_le.mp (Metric.mem_closedBall.not.mp hx)])
    let φ : (Fin N → ℝ) → ℝ := fun x ↦ ∑ σ : Equiv.Perm (Fin N), ψ (x ∘ σ)
    have hφ_cont : Continuous φ := continuous_finsetSum _ fun σ _ ↦
      hψ_cont.comp (continuous_pi fun i ↦ continuous_apply (σ i))
    have hφ_symm (τ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : φ (x ∘ τ) = φ x :=
      Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl
    have hφ_bdd (x : Fin N → ℝ) : |φ x| ≤ (N.factorial : ℝ) * δ := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)]
      refine (Finset.sum_le_sum fun σ _ ↦
        max_le hδ.le (by linarith [dist_nonneg (x := x ∘ σ) (y := x₀)])).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hφ_supp (x : Fin N → ℝ) (hx : ‖x₀‖ + δ < ‖x‖) : φ x = 0 :=
      Finset.sum_eq_zero fun σ _ ↦ hψ_zero <| by
        rw [Metric.mem_closedBall, not_le]
        have h1 : ‖x‖ ≤ ‖x ∘ σ‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
          simpa using norm_le_pi_norm (x ∘ σ) (σ.symm i)
        linarith [dist_eq_norm (x ∘ σ) x₀ ▸ norm_le_norm_sub_add (x ∘ σ) x₀]
    have hφ_on_W {x : Fin N → ℝ} (hx : x ∈ W) : φ x = ψ x := by
      refine Finset.sum_eq_single (1 : Equiv.Perm (Fin N)) (fun σ _ hσ ↦ hψ_zero fun hmem ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)
      have hcard (τ : Equiv.Perm (Fin N)) (hτ : StrictAnti (x ∘ τ)) (i : Fin N) :
          (Finset.univ.filter fun k : Fin N ↦ x (τ i) < x k).card = i.1 := by
        rw [show Finset.univ.filter (fun k : Fin N ↦ x (τ i) < x k) = (Finset.Iio i).image τ by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_Iio]
          exact ⟨fun hk ↦ ⟨τ.symm k, hτ.lt_iff_gt.mp (by simpa using hk), τ.apply_symm_apply k⟩,
            fun ⟨j, hj, hjk⟩ ↦ hjk ▸ hτ hj⟩,
          Finset.card_image_of_injective _ τ.injective, Fin.card_Iio]
      apply hσ; ext i; simp only [Equiv.Perm.coe_one, id_eq]
      rw [← hcard 1 hx (σ i), ← hcard σ (hsub hmem) i]; rfl
    let eigAdd (g : Fin N × Fin N → ℝ) : Fin N → ℝ := fun j ↦
      ((isHermitian_diag_ofReal a).add ((isHermitian_gaussianEnsemble 2 N g).smul
        (Complex.conj_ofReal (Real.sqrt N)))).eigenvalues₀ (j.cast (Fintype.card_fin N).symm)
    have hLHS : ∫ g, φ (eigAdd g) ∂gaussianMatrixMeasure N = ∫ x in W, ψ x * F₁ x ∂volume := by
      simp_rw [show ∀ g, eigAdd g =
          eigVec ((fun p : Fin N × Fin N ↦ if p.1 = p.2 then a p.1 else 0) + g) from fun g ↦
        funext fun _ ↦ congr_fun (eigenvalues₀_eq_of_charpoly_eq _ _ (congrArg Matrix.charpoly (by
          change diagℂ a + ((Real.sqrt N : ℝ) : ℂ) • gaussianEnsemble 2 N g = _
          rw [unscaledGueMatrix_eq_smul_gaussianEnsemble hN, unscaledGueMatrix_add_diag hN]))) _]
      rw [integral_shift_gaussianMatrixMeasure hN a (fun h ↦ φ (eigVec h)),
        integral_unscaledGue_haar_avg hN a hφ_cont (mul_nonneg (Nat.cast_nonneg _) hδ.le) hφ_bdd
          hφ_supp, integral_unscaledGue_hciz_eq_ordered hN a hφ_cont, ← integral_const_mul]
      refine setIntegral_congr_fun (isOpen_strictAnti N).measurableSet fun x hx ↦ ?_
      rw [hφ_on_W hx]; dsimp only [F₁]; ring
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let G : (Fin N → ℝ) → ℝ := fun x ↦ vandermondeProd x * (Kmat x).det
    have hG_symm (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : G (x ∘ σ) = G x := by
      dsimp only [G]; rw [vandermondeProd_comp_perm, show Kmat (x ∘ σ) = (Kmat x).submatrix σ id
        from rfl, Matrix.det_permute]
      have hsq : ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ)) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      linear_combination (vandermondeProd x * (Kmat x).det) * hsq
    have hGψ_int : Integrable (fun x : Fin N → ℝ ↦ G x * ψ x) volume :=
      ((hv_cont.mul hKdet_cont).mul hψ_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ δ) fun x hx ↦ by
          by_contra hnot; exact hx (by simp [hψ_zero hnot]))
    let e (σ : Equiv.Perm (Fin N)) := MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ ℝ) σ.symm
    have hcoe (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) : e σ x = x ∘ σ :=
      funext fun j ↦ by simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]
    have hsymm_int : ∫ x : Fin N → ℝ, G x * φ x ∂volume =
        (N.factorial : ℝ) * ∫ x in W, ψ x * G x ∂volume := by
      have hmp (σ : Equiv.Perm (Fin N)) :=
        volume_measurePreserving_piCongrLeft (fun _ : Fin N ↦ ℝ) σ.symm
      calc ∫ x, G x * φ x ∂volume
          = ∫ x, ∑ σ : Equiv.Perm (Fin N), G x * ψ (x ∘ σ) ∂volume :=
            integral_congr_ae (ae_of_all _ fun x ↦ by simp only [φ, Finset.mul_sum])
        _ = ∑ σ : Equiv.Perm (Fin N), ∫ x, G x * ψ (x ∘ σ) ∂volume :=
            integral_finsetSum Finset.univ fun σ _ ↦
              (((hmp σ).integrable_comp_emb (e σ).measurableEmbedding).mpr hGψ_int).congr
                (ae_of_all _ fun x ↦ by change G (e σ x) * ψ (e σ x) = _; rw [hcoe, hG_symm σ])
        _ = ∑ _σ : Equiv.Perm (Fin N), ∫ x, G x * ψ x ∂volume :=
            Finset.sum_congr rfl fun σ _ ↦ by
              rw [← (hmp σ).integral_comp' (g := fun x ↦ G x * ψ x)]
              exact integral_congr_ae (ae_of_all _ fun x ↦ by
                change _ = G (e σ x) * ψ (e σ x); rw [hcoe, hG_symm σ])
        _ = (N.factorial : ℝ) * ∫ x, G x * ψ x ∂volume := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
        _ = (N.factorial : ℝ) * ∫ x in W, ψ x * G x ∂volume := by
            congr 1; rw [← integral_indicator (isOpen_strictAnti N).measurableSet]
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            by_cases hx : x ∈ W
            · rw [Set.indicator_of_mem hx]; ring
            · dsimp only; rw [Set.indicator_of_notMem hx, hψ_zero (fun h ↦ hx (hsub h)), mul_zero]
    have hRHS : ∫ g, φ (eigAdd g) ∂gaussianMatrixMeasure N = ∫ x in W, ψ x * F₂ x ∂volume := by
      have hpow : ((N : ℝ) / (2 * Real.pi * (N : ℝ))) ^ ((N : ℝ) / 2) =
          ((Real.sqrt (2 * Real.pi)) ^ N)⁻¹ := by
        have h2pi : 0 < 2 * Real.pi := by positivity
        rw [show (N : ℝ) / (2 * Real.pi * (N : ℝ)) = (2 * Real.pi)⁻¹ by
            field_simp [hNpos.ne', Real.pi_ne_zero], Real.inv_rpow h2pi.le, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast, ← Real.rpow_mul h2pi.le, one_div_mul_eq_div]
      rw [integral_symmetric_eigenvalues_add_gue_diagonal_of_injective hN ha hNpos
        hφ_cont hφ_symm hφ_bdd, hpow]
      change ((N.factorial : ℝ) * vandermondeProd a)⁻¹ * ((Real.sqrt (2 * Real.pi)) ^ N)⁻¹ *
        (∫ x : Fin N → ℝ, G x * φ x ∂volume) = _
      rw [hsymm_int, ← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_fun (isOpen_strictAnti N).measurableSet fun x _ ↦ ?_
      dsimp only [F₂, G]; rw [← mul_assoc, mul_inv]
      field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N) : (N.factorial : ℝ) ≠ 0)]
    exact hLHS.symm.trans hRHS
  simp only [F₁, F₂, Kmat, gueUnscaledOrderedDensity_def, gueUnscaledNormConst_def,
    tmVdmProd_eq_vandermondeProd, det_exp_sub_sq_div_two, hN.ne', ↓reduceIte] at hF_eq
  field_simp [(Real.exp_pos _).ne', pow_ne_zero N (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) <
      2 * Real.pi)).ne', Finset.prod_ne_zero_iff.mpr fun (k : Fin N) _ ↦
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k.1) : (k.1.factorial : ℝ) ≠ 0),
    tmVdmProd_eq_vandermondeProd x₀ ▸ (vandermondeProd_pos_of_strictAnti hx₀).ne',
    tmVdmProd_eq_vandermondeProd a ▸ vandermondeProd_ne_zero_iff.mpr ha] at hF_eq ⊢; linarith

/-- Product of two `vandermondeProd` factors equals the product of the two Mathlib Vandermonde
determinants `(Matrix.vandermonde a).det * (Matrix.vandermonde b).det`. -/
theorem vandermondeProd_mul_vandermondeProd_eq_det_vandermonde {N : ℕ} (a b : Fin N → ℝ) :
    vandermondeProd a * vandermondeProd b =
      (Matrix.vandermonde a).det * (Matrix.vandermonde b).det := by
  rw [vandermondeProd_eq_neg_one_pow_mul_det_vandermonde,
    vandermondeProd_eq_neg_one_pow_mul_det_vandermonde]
  set k : ℕ := ∑ i : Fin N, (Finset.univ.filter (i < ·)).card
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((Matrix.vandermonde a).det * (Matrix.vandermonde b).det) * hsq

/-- **Harish-Chandra--Itzykson--Zuber (HCIZ) integral formula** over `U(N)`: for all `N : ℕ` and
all injective real spectra `a, b : Fin N → ℝ`, `hcizIntegral a b` equals
`(∏_{k < N} k!) · det(e^{a_i b_j}) / (Δ(a) Δ(b))`. -/
theorem hcizIntegral_eq_det_div_vandermonde {N : ℕ} {a b : Fin N → ℝ}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    hcizIntegral a b = (∏ k : Fin N, (k.val.factorial : ℝ)) *
        (Matrix.of fun i j : Fin N ↦ Real.exp (a i * b j)).det /
        (vandermondeProd a * vandermondeProd b) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [← tmVdmProd_eq_vandermondeProd a, ← tmVdmProd_eq_vandermondeProd b]; simp
  · let σ : Equiv.Perm (Fin N) := (Fin.revPerm (n := N)).trans (Tuple.sort a)
    have hcore := hcizIntegral_eq_of_strictAnti (x₀ := a ∘ σ) hN hb
      (Antitone.strictAnti_of_injective (fun _ _ hij ↦ Tuple.monotone_sort a
        (Fin.rev_le_rev.mpr hij)) (ha.comp σ.injective))
    rw [hcizIntegral_comp_perm_left, show (Matrix.of fun i j : Fin N ↦ Real.exp ((a ∘ σ) i * b j)) =
      (Matrix.of fun i j : Fin N ↦ Real.exp (a i * b j)).submatrix σ id from rfl,
      Matrix.det_permute, vandermondeProd_comp_perm] at hcore
    have hsgn : (Equiv.Perm.sign σ : ℝ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hcore]; field_simp [hsgn,
      tmVdmProd_eq_vandermondeProd a ▸ vandermondeProd_ne_zero_iff.mpr ha,
      tmVdmProd_eq_vandermondeProd b ▸ vandermondeProd_ne_zero_iff.mpr hb]

/-- **HCIZ integral formula** stated directly with Mathlib's Vandermonde determinant. -/
theorem hcizIntegral_eq_det_div_det_vandermonde {N : ℕ} {a b : Fin N → ℝ}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    hcizIntegral a b = (∏ k : Fin N, (k.val.factorial : ℝ)) *
        (Matrix.of fun i j : Fin N ↦ Real.exp (a i * b j)).det /
        ((Matrix.vandermonde a).det * (Matrix.vandermonde b).det) := by
  rw [← vandermondeProd_mul_vandermondeProd_eq_det_vandermonde,
    hcizIntegral_eq_det_div_vandermonde ha hb]

/-- **HCIZ integral formula** in Weyl-group signed-sum form over `Equiv.Perm (Fin N)`. -/
theorem hcizIntegral_eq_sum_perm {N : ℕ} {a b : Fin N → ℝ}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    hcizIntegral a b = (∏ k : Fin N, (k.val.factorial : ℝ)) *
        (∑ σ : Equiv.Perm (Fin N),
          (Equiv.Perm.sign σ : ℝ) * Real.exp (∑ i : Fin N, a (σ i) * b i)) /
        (vandermondeProd a * vandermondeProd b) := by
  rw [hcizIntegral_eq_det_div_vandermonde ha hb]; congr 2; rw [Matrix.det_apply]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, ← Real.exp_sum]

/-- **Rescaled HCIZ integral formula** with arbitrary nonzero coupling parameter `t ≠ 0`. -/
theorem integral_exp_smul_trace_unitaryGroup {N : ℕ} {a b : Fin N → ℝ}
    (ha : Function.Injective a) (hb : Function.Injective b) {t : ℝ} (ht : t ≠ 0) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      Real.exp (t * (((U : Matrix (Fin N) (Fin N) ℂ) * (Matrix.diagonal fun i ↦ (a i : ℂ)) *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (Matrix.diagonal fun i ↦ (b i : ℂ))).trace.re))
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      (∏ k : Fin N, (k.val.factorial : ℝ)) *
        (Matrix.of fun i j : Fin N ↦ Real.exp (t * a i * b j)).det /
        (t ^ (N.choose 2) * (vandermondeProd a * vandermondeProd b)) := by
  have h1 := hcizIntegral_eq_det_div_vandermonde (fun i j h ↦ ha (mul_left_cancel₀ ht h)) hb
  have hlhs : hcizIntegral (fun i ↦ t * a i) b = ∫ U : UGroup N,
      Real.exp (t * (((U : UMat N) * diagℂ a * (U : UMat N)ᴴ * diagℂ b).trace.re))
      ∂TauCeti.haarProb (UGroup N) := by
    rw [hcizIntegral_def]; refine integral_congr_ae (ae_of_all _ fun U ↦ ?_); dsimp only
    rw [show (Matrix.diagonal fun i ↦ ((t * a i : ℝ) : ℂ)) = (t : ℂ) • diagℂ a by
        ext i j; simp [diagℂ, Matrix.diagonal_apply], Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [hlhs] at h1; rw [h1, ← tmVdmProd_eq_vandermondeProd (fun i ↦ t * a i), vandermondeProd_smul,
    tmVdmProd_eq_vandermondeProd, mul_assoc]

/-- **Complex-exponential HCIZ integral formula** over `U(N)`. -/
theorem integral_complex_exp_trace_unitaryGroup {N : ℕ} {a b : Fin N → ℝ}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      Complex.exp (((U : Matrix (Fin N) (Fin N) ℂ) * (Matrix.diagonal fun i ↦ (a i : ℂ)) *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * (Matrix.diagonal fun i ↦ (b i : ℂ))).trace)
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      (((∏ k : Fin N, (k.val.factorial : ℝ)) *
        (Matrix.of fun i j : Fin N ↦ Real.exp (a i * b j)).det /
        (vandermondeProd a * vandermondeProd b) : ℝ) : ℂ) := by
  simp_rw [show ∀ U : UGroup N, Complex.exp (((U : UMat N) * diagℂ a * (U : UMat N)ᴴ *
      diagℂ b).trace) = ((Real.exp (((U : UMat N) * diagℂ a * (U : UMat N)ᴴ *
      diagℂ b).trace.re) : ℝ) : ℂ) from fun U ↦ by
    rw [Complex.ofReal_exp]; congr 1
    exact (ofReal_trace_hermitian_mul_re
      (isHermitian_conj_unitary (U : UMat N) (isHermitian_diag_ofReal a))
      (isHermitian_diag_ofReal b)).symm]
  simpa only [Complex.ofRealCLM_apply, ← hcizIntegral_def,
    hcizIntegral_eq_det_div_vandermonde ha hb] using Complex.ofRealCLM.integral_comp_comm
    ((continuous_hcizIntegrand a b).integrable_of_hasCompactSupport
      (μ := TauCeti.haarProb (UGroup N)) (HasCompactSupport.of_compactSpace _))

/-- **General Hermitian HCIZ integral formula** for Hermitian matrices `A, B` with distinct
eigenvalues. -/
theorem integral_exp_trace_unitaryGroup_of_isHermitian {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ha : Function.Injective fun i : Fin N ↦
      hA.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
    (hb : Function.Injective fun i : Fin N ↦
      hB.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ, Real.exp (((U : Matrix (Fin N) (Fin N) ℂ) * A *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * B).trace.re)
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      (∏ k : Fin N, (k.val.factorial : ℝ)) *
        (Matrix.of fun i j : Fin N ↦
          Real.exp (hA.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i) *
            hB.eigenvalues₀ (finCongr (Fintype.card_fin N).symm j))).det /
        (vandermondeProd (fun i : Fin N ↦ hA.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) *
          vandermondeProd (fun i : Fin N ↦
            hB.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))) := by
  rw [integral_exp_trace_unitaryGroup_eq_hcizIntegral hA hB,
    hcizIntegral_eq_det_div_vandermonde ha hb]

/-- Explicit `N = 2` HCIZ evaluation for distinct pairs `a 0 ≠ a 1` and `b 0 ≠ b 1`. -/
theorem hcizIntegral_fin_two {a b : Fin 2 → ℝ} (ha : a 0 ≠ a 1) (hb : b 0 ≠ b 1) :
    hcizIntegral a b = (Real.exp (a 0 * b 0 + a 1 * b 1) - Real.exp (a 0 * b 1 + a 1 * b 0)) /
        ((a 0 - a 1) * (b 0 - b 1)) := by
  have hv (c : Fin 2 → ℝ) : vandermondeProd c = c 0 - c 1 := by
    rw [← tmVdmProd_eq_vandermondeProd, vandermondeProd_eq_prod_Ioi, Fin.prod_univ_two]
    simp [show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide]
  rw [hcizIntegral_eq_det_div_vandermonde
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [ha.symm])
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [hb.symm]),
    show (∏ k : Fin 2, (k.val.factorial : ℝ)) = 1 by simp [Fin.prod_univ_two],
    one_mul, hv a, hv b, Matrix.det_fin_two]; simp only [Matrix.of_apply, ← Real.exp_add]

/-- Explicit symmetric `N = 2` HCIZ evaluation: for nonzero `x, y ∈ ℝ`,
`hcizIntegral ![x, -x] ![y, -y] = sinh (2 x y) / (2 x y)`. -/
theorem hcizIntegral_fin_two_symm {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    hcizIntegral ![x, -x] ![y, -y] = Real.sinh (2 * x * y) / (2 * x * y) := by
  rw [hcizIntegral_fin_two (a := ![x, -x]) (b := ![y, -y])
      (fun h ↦ hx (by simp at h; linarith)) (fun h ↦ hy (by simp at h; linarith)), Real.sinh_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show x * y + -x * -y = 2 * x * y by ring, show x * -y + -x * y = -(2 * x * y) by ring]
  field_simp [hx, hy]; ring

/-! ### Section 4: The `SU(2)` Harish-Chandra orbital integral -/

private lemma circle_mul_star_coe (z : Circle) : (z : ℂ) * star (z : ℂ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', Circle.norm_coe]; simp

private lemma circle_star_mul_coe (z : Circle) : star (z : ℂ) * (z : ℂ) = 1 := by
  rw [mul_comm, circle_mul_star_coe]

/-- The continuous surjective group homomorphism `S¹ × SU(2) →* U(2)` given by `(z, g) ↦ z • g`. -/
def circleMulSU2 : Circle × TauCeti.SU2 →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun p := ⟨(p.1 : ℂ) • (p.2 : UMat 2), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, circle_star_mul_coe p.1,
      show (p.2 : UMat 2) * (p.2 : UMat 2)ᴴ = 1 from by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup p.2.2),
      one_smul]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' p q := Subtype.ext (by
    simp only [Prod.fst_mul, Prod.snd_mul, Submonoid.coe_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, Circle.coe_mul, mul_comm])

@[simp] theorem coe_circleMulSU2 (z : Circle) (g : TauCeti.SU2) :
    (circleMulSU2 (z, g) : Matrix (Fin 2) (Fin 2) ℂ) = (z : ℂ) • (g : Matrix (Fin 2) (Fin 2) ℂ) :=
  (rfl)

theorem continuous_circleMulSU2 : Continuous circleMulSU2 :=
  continuous_induced_rng.mpr ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd))

theorem surjective_circleMulSU2 : Function.Surjective circleMulSU2 := by
  intro U; let M : UMat 2 := U
  have hUu : M * Mᴴ = 1 := by
    simpa [M, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  have hdet_norm : ‖M.det‖ = 1 := by
    have h := congrArg (fun X ↦ ‖X.det‖) hUu
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, norm_mul, norm_star,
      norm_one] at h; nlinarith [norm_nonneg M.det]
  let z : Circle := Circle.exp (Complex.arg M.det / 2)
  have hz_sq : (z : ℂ) ^ 2 = M.det := by
    simp only [z, Circle.coe_exp, sq, ← Complex.exp_add]
    rw [show (Complex.arg M.det / 2 : ℝ) * Complex.I + (Complex.arg M.det / 2 : ℝ) * Complex.I =
        (Complex.arg M.det : ℂ) * Complex.I by push_cast; ring]
    simpa [hdet_norm] using Complex.norm_mul_exp_arg_mul_I M.det
  refine ⟨(z, ⟨((z⁻¹ : Circle) : ℂ) • M, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul, circle_star_mul_coe z⁻¹, hUu, one_smul], by
      simp only [Matrix.det_smul, Fintype.card_fin, Circle.coe_inv_eq_conj, ← Complex.star_def,
        ← hz_sq, ← mul_pow, circle_star_mul_coe z, one_pow]⟩⟩), Subtype.ext ?_⟩
  simp only [coe_circleMulSU2, M, smul_smul, Circle.coe_inv_eq_conj, ← Complex.star_def,
    circle_mul_star_coe z, one_smul]

/-- Conjugation by scalar phases cancels in `g * A * gᴴ`, so the `SU(2)` Haar orbital integral of
any pair of `2 × 2` matrices equals the `U(2)` Haar orbital integral. -/
theorem integral_exp_trace_su2_eq_unitaryGroup (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∫ g : TauCeti.SU2, Real.exp (((g : Matrix (Fin 2) (Fin 2) ℂ) * A *
        (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * B).trace.re) ∂TauCeti.haarProb TauCeti.SU2 =
    ∫ U : Matrix.unitaryGroup (Fin 2) ℂ, Real.exp (((U : Matrix (Fin 2) (Fin 2) ℂ) * A *
        (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * B).trace.re)
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin 2) ℂ) := by
  let _ : MeasurableSpace Circle := borel Circle; have _ : BorelSpace Circle := ⟨rfl⟩
  let μP := (TauCeti.haarProb Circle).prod (TauCeti.haarProb TauCeti.SU2)
  let μ := μP.map circleMulSU2; have hmeas : Measurable circleMulSU2 :=
    continuous_circleMulSU2.measurable
  have hmap : μ = TauCeti.haarProb (UGroup 2) := by
    have _ : μ.IsMulLeftInvariant := ⟨fun U ↦ by
      obtain ⟨⟨z₀, g₀⟩, rfl⟩ := surjective_circleMulSU2 U
      have hcomp : (fun V ↦ circleMulSU2 (z₀, g₀) * V) ∘ circleMulSU2 =
          circleMulSU2 ∘ (Prod.map (z₀ * ·) (g₀ * ·)) := by
        ext ⟨z, g⟩ i j; simp only [Function.comp_apply, Prod.map_apply, Submonoid.coe_mul,
          coe_circleMulSU2, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
          Circle.coe_mul]; ring
      have hmp : MeasurePreserving (Prod.map (z₀ * ·) (g₀ * ·)) μP μP := MeasurePreserving.prod
        ⟨(continuous_const_mul z₀).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self z₀⟩
        ⟨(continuous_const_mul g₀).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self g₀⟩
      change μ.map (circleMulSU2 (z₀, g₀) * ·) = μ
      rw [show μ = μP.map circleMulSU2 from rfl,
        Measure.map_map (continuous_const_mul _).measurable hmeas, hcomp,
        ← Measure.map_map hmeas hmp.measurable, hmp.map_eq]⟩
    refine Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ (TauCeti.haarProb (UGroup 2)) ?_
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ, measure_univ]
  let f : UGroup 2 → ℝ := fun U ↦ Real.exp (((U : UMat 2) * A * (U : UMat 2)ᴴ * B).trace.re)
  have hf_cont : Continuous f := Real.continuous_exp.comp (Complex.continuous_re.comp
    (Continuous.matrix_trace (((continuous_subtype_val.mul continuous_const).mul
      continuous_subtype_val.matrix_conjTranspose).mul continuous_const)))
  rw [← hmap, integral_map hmeas.aemeasurable hf_cont.aestronglyMeasurable]
  simp_rw [show ∀ p : Circle × TauCeti.SU2, f (circleMulSU2 p) =
      Real.exp (((p.2 : UMat 2) * A * (p.2 : UMat 2)ᴴ * B).trace.re) from fun ⟨z, g⟩ ↦ by
    simp only [f, coe_circleMulSU2, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, circle_star_mul_coe z, one_smul]]
  have hint_prod : Integrable (fun p : Circle × TauCeti.SU2 ↦
      Real.exp (((p.2 : UMat 2) * A * (p.2 : UMat 2)ᴴ * B).trace.re)) μP :=
    (Real.continuous_exp.comp (Complex.continuous_re.comp (Continuous.matrix_trace
      ((((continuous_subtype_val.comp continuous_snd).mul continuous_const).mul
        (continuous_subtype_val.comp continuous_snd).matrix_conjTranspose).mul continuous_const))))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hint_prod]; simp

/-- **Harish-Chandra orbital integral for `SU(2)`**: for all nonzero `x, y ∈ ℝ`,
`∫ g ∈ SU(2), exp (Re Tr (g diag(x, -x) gᴴ diag(y, -y))) dμ = sinh (2 x y) / (2 x y)`. -/
theorem integral_exp_trace_su2_diag_symm {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∫ g : TauCeti.SU2, Real.exp (((g : Matrix (Fin 2) (Fin 2) ℂ) *
        (Matrix.diagonal fun i : Fin 2 ↦ ((![x, -x] i : ℝ) : ℂ)) *
        (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (Matrix.diagonal fun i : Fin 2 ↦ ((![y, -y] i : ℝ) : ℂ))
      ).trace.re) ∂TauCeti.haarProb TauCeti.SU2 = Real.sinh (2 * x * y) / (2 * x * y) := by
  rw [integral_exp_trace_su2_eq_unitaryGroup, ← hcizIntegral_def, hcizIntegral_fin_two_symm hx hy]

/-- Degenerate `x = 0` case of the `SU(2)` Harish-Chandra orbital integral. -/
@[simp] theorem integral_exp_trace_su2_diag_symm_zero_left (y : ℝ) :
    ∫ g : TauCeti.SU2, Real.exp (((g : Matrix (Fin 2) (Fin 2) ℂ) *
        (Matrix.diagonal fun i : Fin 2 ↦ ((![(0 : ℝ), 0] i : ℝ) : ℂ)) *
        (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (Matrix.diagonal fun i : Fin 2 ↦ ((![y, -y] i : ℝ) : ℂ))
      ).trace.re) ∂TauCeti.haarProb TauCeti.SU2 = 1 := by
  rw [show (Matrix.diagonal fun i : Fin 2 ↦ ((![(0 : ℝ), 0] i : ℝ) : ℂ)) = 0 by
    ext i j; fin_cases i <;> fin_cases j <;> simp]; simp

/-- Degenerate `y = 0` case of the `SU(2)` Harish-Chandra orbital integral. -/
@[simp] theorem integral_exp_trace_su2_diag_symm_zero_right (x : ℝ) :
    ∫ g : TauCeti.SU2, Real.exp (((g : Matrix (Fin 2) (Fin 2) ℂ) *
        (Matrix.diagonal fun i : Fin 2 ↦ ((![x, -x] i : ℝ) : ℂ)) *
        (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
        (Matrix.diagonal fun i : Fin 2 ↦ ((![(0 : ℝ), 0] i : ℝ) : ℂ))).trace.re)
      ∂TauCeti.haarProb TauCeti.SU2 = 1 := by
  rw [show (Matrix.diagonal fun i : Fin 2 ↦ ((![(0 : ℝ), 0] i : ℝ) : ℂ)) = 0 by
    ext i j; fin_cases i <;> fin_cases j <;> simp]; simp

end ProbabilityTheory

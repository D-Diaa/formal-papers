/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Resolvent Representation and Plancherel Identity for Hurwitz Controllability Gramians

This module develops the imaginary-axis resolvent `(i ω I_n - A_ℂ)⁻¹`, $L^1 \cap L^2$
Laplace--Fourier semigroup identities, uniform $L^\infty$ and $L^2$ resolvent estimates, and the
Parseval--Plancherel frequency-domain representation for infinite-horizon continuous-time
controllability Gramians of Hurwitz-stable real matrices.

## Main declarations

- `Matrix.hurwitzResolvent`, `_def`, `_apply`, `hurwitzResolvent_transpose`,
  `conjTranspose_hurwitzResolvent`.
- `Matrix.IsHurwitzStable.isUnit_I_smul_sub_map`, `det_I_smul_sub_map_ne_zero`,
  `mul_hurwitzResolvent`, `hurwitzResolvent_mul`, `isUnit_hurwitzResolvent`,
  `continuous_hurwitzResolvent`.
- `Matrix.l2_opNorm_map_ofReal`,
  `Matrix.IsHurwitzStable.integrableOn_exp_smul_map`, `integrable_indicator_exp_smul_apply`,
  `memLp_indicator_exp_smul_apply`, `integrable_indicator_exp_smul_mul_apply`,
  `memLp_indicator_exp_smul_mul_apply`.
- `Matrix.IsHurwitzStable.integral_exp_neg_I_mul_eq_hurwitzResolvent`,
  `integral_exp_neg_I_mul_apply_eq_hurwitzResolvent`,
  `integral_exp_neg_I_mul_mul_eq_hurwitzResolvent_mul`, `integral_exp_neg_I_mul_mul_apply_eq`,
  `fourier_indicator_exp_smul_eq`, `fourier_indicator_exp_smul_mul_eq`.
- `Matrix.IsHurwitzStable.l2_opNorm_hurwitzResolvent_le_of_exp_le`,
  `exists_l2_opNorm_hurwitzResolvent_le`, `memLp_hurwitzResolvent_apply_two`,
  `integral_norm_sq_hurwitzResolvent_apply`, `memLp_hurwitzResolvent_two`.
- `Matrix.IsHurwitzStable.integrable_hurwitzResolvent_mul_conjTranspose`,
  `integrable_hurwitzResolvent_mul_conjTranspose_matrix`,
  `infiniteControllabilityGramian_eq_integral_hurwitzResolvent`,
  `map_infiniteControllabilityGramian_eq_integral_hurwitzResolvent`.
- `Matrix.hurwitzResolvent_hurwitzControllableAFinTwo_eq`,
  `Matrix.integral_hurwitzResolvent_hurwitzControllableFinTwo_eq`,
  `Matrix.integral_hurwitzResolvent_hurwitzControllableFinTwo_one_one`,
  `Matrix.not_isHurwitzStable_zero_finTwo_and_not_isUnit_resolvent`,
  `Matrix.not_isHurwitzStable_harmonicOscillator_and_not_isUnit_resolvent`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Imaginary-Axis Invertibility and Resolvent API -/

section ResolventAPI

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The imaginary-axis resolvent `(\mathrm{i}\omega I_n - A_{\mathbb{C}})^{-1}` of a real
square matrix `A` at angular frequency `ω : ℝ`. -/
def hurwitzResolvent (A : Matrix n n ℝ) (ω : ℝ) : Matrix n n ℂ :=
  ((Complex.I * ω) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹

/-- Definitional expansion of `Matrix.hurwitzResolvent`. -/
theorem hurwitzResolvent_def (A : Matrix n n ℝ) (ω : ℝ) :
    hurwitzResolvent A ω = ((Complex.I * ω) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ :=
  rfl

/-- Entrywise evaluation of `Matrix.hurwitzResolvent`. -/
@[simp, grind =]
theorem hurwitzResolvent_apply (A : Matrix n n ℝ) (ω : ℝ) (i j : n) :
    hurwitzResolvent A ω i j =
      ((Complex.I * ω) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ i j :=
  rfl

/-- Transposing `A` transposes `Matrix.hurwitzResolvent A ω`. -/
theorem hurwitzResolvent_transpose (A : Matrix n n ℝ) (ω : ℝ) :
    hurwitzResolvent Aᵀ ω = (hurwitzResolvent A ω)ᵀ := by
  rw [hurwitzResolvent_def, hurwitzResolvent_def, Matrix.transpose_nonsing_inv]
  congr 1
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_map]

/-- Taking the conjugate transpose of `Matrix.hurwitzResolvent A ω` negates the frequency and
transposes `A`: `(hurwitzResolvent A ω)ᴴ = hurwitzResolvent Aᵀ (-ω)`. -/
theorem conjTranspose_hurwitzResolvent (A : Matrix n n ℝ) (ω : ℝ) :
    (hurwitzResolvent A ω)ᴴ = hurwitzResolvent Aᵀ (-ω) := by
  rw [hurwitzResolvent_def, hurwitzResolvent_def, Matrix.conjTranspose_nonsing_inv]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_comm]
  · simp [hij, Ne.symm hij]

/-- For a Hurwitz-stable real matrix `A` and every `ω : ℝ`, the shifted complex matrix
`(Complex.I * ω) • 1 - A.map Complex.ofReal` is a unit in `Matrix n n ℂ`. -/
theorem IsHurwitzStable.isUnit_I_smul_sub_map {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (ω : ℝ) :
    IsUnit ((Complex.I * ω) • (1 : Matrix n n ℂ) - A.map Complex.ofReal) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hv₁₂
  rw [← sub_eq_zero]
  set v : n → ℂ := v₁ - v₂
  by_contra hv
  have hMv : ((Complex.I * ω) • (1 : Matrix n n ℂ) - A.map Complex.ofReal) *ᵥ v = 0 := by
    dsimp [v]; rw [Matrix.mulVec_sub, hv₁₂, sub_self]
  have heig : A.map (algebraMap ℝ ℂ) *ᵥ v = (Complex.I * ω) • v := by
    have hmap : A.map Complex.ofReal = A.map (algebraMap ℝ ℂ) := rfl
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmap, sub_eq_zero] at hMv
    exact hMv.symm
  have hre : (Complex.I * (ω : ℂ)).re < 0 :=
    (Matrix.isHurwitzStable_iff_forall_eigenvector A).mp hA (Complex.I * ω) v hv heig
  simp at hre

/-- Under Hurwitz stability, `det ((Complex.I * ω) • 1 - A.map Complex.ofReal) ≠ 0` for all
`ω : ℝ`. -/
theorem IsHurwitzStable.det_I_smul_sub_map_ne_zero {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (ω : ℝ) :
    ((Complex.I * ω) • (1 : Matrix n n ℂ) - A.map Complex.ofReal).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isUnit_I_smul_sub_map ω)).ne_zero

/-- Right inverse identity for `Matrix.hurwitzResolvent` under Hurwitz stability. -/
theorem IsHurwitzStable.mul_hurwitzResolvent {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (ω : ℝ) :
    ((Complex.I * ω) • (1 : Matrix n n ℂ) - A.map Complex.ofReal) * hurwitzResolvent A ω = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isUnit_I_smul_sub_map ω))

/-- Left inverse identity for `Matrix.hurwitzResolvent` under Hurwitz stability. -/
theorem IsHurwitzStable.hurwitzResolvent_mul {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (ω : ℝ) :
    hurwitzResolvent A ω * ((Complex.I * ω) • (1 : Matrix n n ℂ) - A.map Complex.ofReal) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isUnit_I_smul_sub_map ω))

/-- Under Hurwitz stability, `hurwitzResolvent A ω` is invertible for every `ω : ℝ`. -/
theorem IsHurwitzStable.isUnit_hurwitzResolvent {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (ω : ℝ) : IsUnit (hurwitzResolvent A ω) :=
  ⟨⟨hurwitzResolvent A ω, (Complex.I * ω) • (1 : Matrix n n ℂ) - A.map Complex.ofReal,
    hA.hurwitzResolvent_mul ω, hA.mul_hurwitzResolvent ω⟩, rfl⟩

/-- Under Hurwitz stability, `ω ↦ hurwitzResolvent A ω` is continuous on `ℝ`. -/
theorem IsHurwitzStable.continuous_hurwitzResolvent {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    Continuous (hurwitzResolvent A) := by
  let M : ℝ → Matrix n n ℂ :=
    fun ω ↦ (Complex.I * ω) • (1 : Matrix n n ℂ) - A.map Complex.ofReal
  have hM_cont : Continuous M :=
    ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const).sub continuous_const
  refine continuous_iff_continuousAt.mpr fun ω ↦ ?_
  have hinv_cont : ContinuousAt Ring.inverse (M ω).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hA.det_I_smul_sub_map_ne_zero ω)
  exact (_root_.continuousAt_matrix_inv (M ω) hinv_cont).comp (hM_cont.continuousAt)

end ResolventAPI

/-! ### 2. Complexified Norm, $L^1 \cap L^2$ Semigroup Bounds, and Laplace--Fourier Resolvent -/

section LaplaceFourierResolvent

open scoped Matrix.Norms.L2Operator

variable {n m : Type*} [Fintype n] [DecidableEq n]

private lemma exp_map_ofReal (B : Matrix n n ℝ) :
    (NormedSpace.exp B).map Complex.ofReal = NormedSpace.exp (B.map Complex.ofReal) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.map_exp (RingHom.mapMatrix Complex.ofRealHom)
    (continuous_id.matrix_map Complex.continuous_ofReal) B

/-- Real-to-complex complexification preserves the `ℓ²` operator norm of a finite matrix. -/
theorem l2_opNorm_map_ofReal' [Fintype m] (M : Matrix m n ℝ) :
    ‖M.map Complex.ofReal‖ = ‖M‖ := by
  let T := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap
  let TR := (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
    let xr : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (x j).re)
    let xi : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (x j).im)
    have hre : ∀ i : m, (T (M.map Complex.ofReal) x i).re = (TR M xr) i := fun i ↦ by
      simp [T, TR, Matrix.mulVec, dotProduct, xr, Complex.re_sum, Complex.mul_re]
    have him : ∀ i : m, (T (M.map Complex.ofReal) x i).im = (TR M xi) i := fun i ↦ by
      simp [T, TR, Matrix.mulVec, dotProduct, xi, Complex.im_sum, Complex.mul_im]
    have hx_sq : ‖x‖ ^ 2 = ‖xr‖ ^ 2 + ‖xi‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs, sq, sq]
    have hTx_sq : ‖T (M.map Complex.ofReal) x‖ ^ 2 = ‖TR M xr‖ ^ 2 + ‖TR M xi‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre i, him i, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs, sq, sq]
    have hle : ‖T (M.map Complex.ofReal) x‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
      have hr : ‖TR M xr‖ ≤ ‖M‖ * ‖xr‖ := M.l2_opNorm_mulVec xr
      have hi : ‖TR M xi‖ ≤ ‖M‖ * ‖xi‖ := M.l2_opNorm_mulVec xi
      have hr2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
      have hi2 := pow_le_pow_left₀ (norm_nonneg _) hi 2
      rw [hTx_sq, mul_pow, hx_sq]; nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg x))).mp hle
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (M.map Complex.ofReal)) fun xr ↦ ?_
    let xc : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j ↦ (xr j : ℂ))
    have hxc : ‖xc‖ = ‖xr‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [xc]
    have hT : ‖T (M.map Complex.ofReal) xc‖ = ‖TR M xr‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by
          have hcoord : (T (M.map Complex.ofReal) xc) i = ((TR M xr) i : ℂ) := by
            simp [T, TR, Matrix.mulVec, dotProduct, xc]
          rw [hcoord, Complex.norm_real]
    rw [← hT, ← hxc]; exact (M.map Complex.ofReal).l2_opNorm_mulVec xc

private lemma continuous_exp_smul_map (A : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ (NormedSpace.exp (t • A)).map Complex.ofReal := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).matrix_map
    Complex.continuous_ofReal

private lemma hasDerivAt_exp_smul_map (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • A)).map Complex.ofReal)
      (A.map Complex.ofReal * (NormedSpace.exp (t • A)).map Complex.ofReal) t := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  let L : Matrix n n ℝ →L[ℝ] Matrix n n ℂ := LinearMap.mkContinuous
    { toFun := fun M ↦ M.map Complex.ofReal, map_add' := fun M N ↦ by ext i j; simp
      map_smul' := fun c M ↦ by ext i j; simp }
    1 fun M ↦ by change ‖M.map Complex.ofReal‖ ≤ 1 * ‖M‖; rw [one_mul, l2_opNorm_map_ofReal']
  refine (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)).congr_deriv ?_
  change (A * NormedSpace.exp (t • A)).map Complex.ofReal =
    A.map Complex.ofReal * (NormedSpace.exp (t • A)).map Complex.ofReal
  ext i j; simp [Matrix.mul_apply]

private lemma norm_exp_neg_I_mul (ω t : ℝ) : ‖Complex.exp (-Complex.I * ω * t)‖ = 1 := by
  rw [Complex.norm_exp, show (-Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 by simp [Complex.mul_re],
    Real.exp_zero]

private lemma integrableOn_exp_neg_I_mul_map {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (ω : ℝ) :
    IntegrableOn (fun t : ℝ ↦
        Complex.exp (-Complex.I * ω * t) • (NormedSpace.exp (t • A)).map Complex.ofReal)
      (Set.Ici (0 : ℝ)) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := hA.exists_l2_opNorm_exp_smul_le
  have hcont : Continuous fun t : ℝ ↦
      Complex.exp (-Complex.I * ω * t) • (NormedSpace.exp (t • A)).map Complex.ofReal :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).smul (continuous_exp_smul_map A)
  have hdom : IntegrableOn (fun t : ℝ ↦ K * Real.exp (-α * t)) (Set.Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (a := -α) (by linarith) 0).const_mul K)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [norm_smul, norm_exp_neg_I_mul, one_mul, l2_opNorm_map_ofReal']; exact hdecay t ht

/-- Under Hurwitz stability, `t ↦ (NormedSpace.exp (t • A)).map Complex.ofReal` is Bochner
integrable on `Set.Ici (0 : ℝ)`. -/
theorem IsHurwitzStable.integrableOn_exp_smul_map {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    IntegrableOn (fun t : ℝ ↦ (NormedSpace.exp (t • A)).map Complex.ofReal)
      (Set.Ici (0 : ℝ)) := by
  simpa using integrableOn_exp_neg_I_mul_map hA 0

private lemma continuous_exp_smul_mul_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (j : n) (a : m) :
    Continuous fun t : ℝ ↦ ((NormedSpace.exp (t • A) * B) j a : ℂ) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  have hexp : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact Complex.continuous_ofReal.comp ((hexp.matrix_mul continuous_const).matrix_elem j a)

private lemma exp_smul_mul_apply_norm_le {A : Matrix n n ℝ} (B : Matrix n m ℝ)
    {K α : ℝ} (hdecay : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ K * Real.exp (-α * t))
    (j : n) (a : m) {t : ℝ} (ht : 0 ≤ t) :
    ‖((NormedSpace.exp (t • A) * B) j a : ℂ)‖ ≤
      (K * ∑ l : n, ‖B l a‖) * Real.exp (-α * t) := by
  rw [Complex.norm_real, Matrix.mul_apply]
  calc ‖∑ l : n, NormedSpace.exp (t • A) j l * B l a‖
      ≤ ∑ l : n, ‖NormedSpace.exp (t • A) j l * B l a‖ := norm_sum_le _ _
    _ = ∑ l : n, ‖NormedSpace.exp (t • A) j l‖ * ‖B l a‖ :=
        Finset.sum_congr rfl fun l _ ↦ norm_mul _ _
    _ ≤ ∑ l : n, (K * Real.exp (-α * t)) * ‖B l a‖ :=
        Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
          ((Matrix.norm_apply_le_l2_opNorm (NormedSpace.exp (t • A)) j l).trans (hdecay t ht))
          (norm_nonneg _)
    _ = (K * ∑ l : n, ‖B l a‖) * Real.exp (-α * t) := by rw [← Finset.mul_sum]; ring

/-- Under Hurwitz stability, every entry `t ↦ 1_{[0, ∞)}(t) ((exp (t • A) * B) j a : ℂ)` of
the causal semigroup kernel belongs to `L¹(ℝ, ℂ)`. -/
theorem IsHurwitzStable.integrable_indicator_exp_smul_mul_apply {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (j : n) (a : m) :
    Integrable (Set.indicator (Set.Ici (0 : ℝ))
      fun t ↦ ((NormedSpace.exp (t • A) * B) j a : ℂ)) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := hA.exists_l2_opNorm_exp_smul_le
  rw [integrable_indicator_iff measurableSet_Ici]
  let C : ℝ := K * ∑ l : n, ‖B l a‖
  have hdom : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-α * t)) (Set.Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (a := -α) (by linarith) 0).const_mul C)
  refine hdom.mono' (continuous_exp_smul_mul_apply A B j a).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  exact exp_smul_mul_apply_norm_le B hdecay j a ht

/-- Under Hurwitz stability, every entry `t ↦ 1_{[0, ∞)}(t) ((exp (t • A) * B) j a : ℂ)` of
the causal semigroup kernel belongs to `L²(ℝ, ℂ)`. -/
theorem IsHurwitzStable.memLp_indicator_exp_smul_mul_apply {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (j : n) (a : m) :
    MemLp (Set.indicator (Set.Ici (0 : ℝ))
      fun t ↦ ((NormedSpace.exp (t • A) * B) j a : ℂ)) 2 := by
  obtain ⟨K, α, _, hα, hdecay⟩ := hA.exists_l2_opNorm_exp_smul_le
  have hcont := continuous_exp_smul_mul_apply A B j a
  rw [memLp_two_iff_integrable_sq_norm (hcont.aestronglyMeasurable.indicator measurableSet_Ici)]
  have heq : (fun t : ℝ ↦ ‖Set.indicator (Set.Ici (0 : ℝ))
      (fun s ↦ ((NormedSpace.exp (s • A) * B) j a : ℂ)) t‖ ^ 2) =
      Set.indicator (Set.Ici (0 : ℝ))
        (fun t ↦ ‖((NormedSpace.exp (t • A) * B) j a : ℂ)‖ ^ 2) := by
    ext t; by_cases ht : t ∈ Set.Ici (0 : ℝ) <;> simp [ht]
  rw [heq, integrable_indicator_iff measurableSet_Ici]
  let C : ℝ := K * ∑ l : n, ‖B l a‖
  have hdom : IntegrableOn (fun t : ℝ ↦ C ^ 2 * Real.exp (-(2 * α) * t)) (Set.Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0).const_mul (C ^ 2))
  refine hdom.mono' (hcont.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (exp_smul_mul_apply_norm_le B hdecay j a ht) 2
  have hexp : Real.exp (-α * t) ^ 2 = Real.exp (-(2 * α) * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [mul_pow, hexp] at hsq
  rwa [Real.norm_of_nonneg (sq_nonneg _)]

/-- Under Hurwitz stability, every entry `t ↦ 1_{[0, ∞)}(t) (exp (t • A) j k : ℂ)` belongs to
`L¹(ℝ, ℂ)`. -/
theorem IsHurwitzStable.integrable_indicator_exp_smul_apply {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (j k : n) :
    Integrable (Set.indicator (Set.Ici (0 : ℝ)) fun t ↦ (NormedSpace.exp (t • A) j k : ℂ)) := by
  simpa only [Matrix.mul_one] using
    hA.integrable_indicator_exp_smul_mul_apply (1 : Matrix n n ℝ) j k

/-- Under Hurwitz stability, every entry `t ↦ 1_{[0, ∞)}(t) (exp (t • A) j k : ℂ)` belongs to
`L²(ℝ, ℂ)`. -/
theorem IsHurwitzStable.memLp_indicator_exp_smul_apply {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (j k : n) :
    MemLp (Set.indicator (Set.Ici (0 : ℝ)) fun t ↦ (NormedSpace.exp (t • A) j k : ℂ)) 2 := by
  simpa only [Matrix.mul_one] using hA.memLp_indicator_exp_smul_mul_apply (1 : Matrix n n ℝ) j k

/-- **Laplace--Fourier resolvent formula**: for Hurwitz-stable `A` and `ω : ℝ`,
`∫ t in Set.Ici 0, Complex.exp (-Complex.I * ω * t) • (NormedSpace.exp (t • A)).map Complex.ofReal`
equals `hurwitzResolvent A ω`. -/
theorem IsHurwitzStable.integral_exp_neg_I_mul_eq_hurwitzResolvent {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (ω : ℝ) :
    ∫ t in Set.Ici (0 : ℝ),
        Complex.exp (-Complex.I * ω * t) • (NormedSpace.exp (t • A)).map Complex.ofReal =
      hurwitzResolvent A ω := by
  let φ : ℝ → Matrix n n ℂ :=
    fun t ↦ Complex.exp (-Complex.I * ω * t) • (NormedSpace.exp (t • A)).map Complex.ofReal
  have hφ_cont : Continuous φ :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).smul (continuous_exp_smul_map A)
  have hφ_int_ioi : IntegrableOn φ (Set.Ioi (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp (integrableOn_exp_neg_I_mul_map hA ω)
  have hlim_int : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, φ t) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), φ t)) :=
    intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hφ_int_ioi tendsto_id
  let R := hurwitzResolvent A ω
  let Mω := (Complex.I * ω) • (1 : Matrix n n ℂ) - A.map Complex.ofReal
  have hderiv_φ : ∀ t : ℝ, HasDerivAt φ (-(Mω * φ t)) t := fun t ↦ by
    have harg : HasDerivAt (fun s : ℝ ↦ -Complex.I * ω * (s : ℂ)) (-Complex.I * ω * 1) t :=
      (Complex.ofRealCLM.hasDerivAt).const_mul (-Complex.I * ω)
    have hscalar : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * ω * s))
        ((-Complex.I * ω) * Complex.exp (-Complex.I * ω * t)) t := by
      simpa only [mul_one, mul_comm] using harg.cexp
    refine (hscalar.smul (hasDerivAt_exp_smul_map A t)).congr_deriv ?_
    dsimp only [Mω, φ]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul, neg_sub]
    simp only [sub_eq_add_neg, neg_mul, neg_smul]
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := LinearMap.mkContinuous
    { toFun := fun X ↦ -(R * X), map_add' := fun X Y ↦ by rw [Matrix.mul_add, neg_add]
      map_smul' := fun c X ↦ by
        rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul, ← smul_neg,
          RCLike.real_smul_eq_coe_smul (K := ℂ)] }
    ‖R‖ fun X ↦ by change ‖-(R * X)‖ ≤ ‖R‖ * ‖X‖; rw [norm_neg]; exact Matrix.l2_opNorm_mul R X
  have hftc : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, φ t = R - R * φ T := fun T ↦ by
    have hderiv_L : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun s ↦ -(R * φ s)) (φ t) t :=
      fun t _ ↦ (L.hasFDerivAt.comp_hasDerivAt t (hderiv_φ t)).congr_deriv <| by
        dsimp [L]
        rw [Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, hA.hurwitzResolvent_mul ω, Matrix.one_mul]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_L
      (hφ_cont.intervalIntegrable 0 T)
    have hφ0 : φ 0 = 1 := by simp [φ]
    rw [h, hφ0, Matrix.mul_one]; abel
  have hφ_lim : Tendsto φ atTop (𝓝 0) := by
    obtain ⟨K, α, _, hα, hdecay⟩ := hA.exists_l2_opNorm_exp_smul_le
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [norm_smul, norm_exp_neg_I_mul, one_mul, l2_opNorm_map_ofReal']; exact hdecay t ht
    · simpa [mul_zero] using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα))).const_mul K
  have hrhs_lim : Tendsto (fun T : ℝ ↦ R - R * φ T) atTop (𝓝 R) := by
    simpa [Matrix.mul_zero, sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hφ_lim)
  rw [show (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, φ t) = fun T : ℝ ↦ R - R * φ T from funext hftc]
    at hlim_int
  rw [integral_Ici_eq_integral_Ioi]
  exact tendsto_nhds_unique hlim_int hrhs_lim

private def complexEntryCLM (j k : n) : Matrix n n ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M j k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by change ‖M j k‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm M j k

/-- Entrywise Laplace--Fourier resolvent identity for Hurwitz-stable matrices. -/
theorem IsHurwitzStable.integral_exp_neg_I_mul_apply_eq_hurwitzResolvent {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (ω : ℝ) (j k : n) :
    ∫ t in Set.Ici (0 : ℝ),
        Complex.exp (-Complex.I * ω * t) * (NormedSpace.exp (t • A) j k : ℂ) =
      hurwitzResolvent A ω j k := by
  have hcomm := (complexEntryCLM j k).integral_comp_comm (integrableOn_exp_neg_I_mul_map hA ω)
  have hL : (fun t : ℝ ↦ complexEntryCLM j k
      (Complex.exp (-Complex.I * ω * t) • (NormedSpace.exp (t • A)).map Complex.ofReal)) =
      fun t : ℝ ↦ Complex.exp (-Complex.I * ω * t) * (NormedSpace.exp (t • A) j k : ℂ) := by
    funext t
    change (Complex.exp (-Complex.I * ω * t) • (NormedSpace.exp (t • A)).map Complex.ofReal) j k =
      _
    simp [smul_eq_mul]
  rw [hL] at hcomm
  rw [hcomm, hA.integral_exp_neg_I_mul_eq_hurwitzResolvent ω]; rfl

/-- Matrix-`B` Laplace--Fourier resolvent identity for Hurwitz-stable matrices. -/
theorem IsHurwitzStable.integral_exp_neg_I_mul_mul_eq_hurwitzResolvent_mul
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (ω : ℝ) :
    ∫ t in Set.Ici (0 : ℝ),
        Complex.exp (-Complex.I * ω * t) • ((NormedSpace.exp (t • A) * B).map Complex.ofReal) =
      hurwitzResolvent A ω * B.map Complex.ofReal := by
  let L : Matrix n n ℂ →L[ℝ] Matrix n m ℂ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M * B.map Complex.ofReal
        map_add' := fun M N ↦ Matrix.add_mul M N _
        map_smul' := fun c M ↦ by
          rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_mul,
            RCLike.real_smul_eq_coe_smul (K := ℂ)] }
      ‖B.map Complex.ofReal‖ fun M ↦
        (Matrix.l2_opNorm_mul M (B.map Complex.ofReal)).trans_eq (mul_comm _ _)
  have hcomm := L.integral_comp_comm (integrableOn_exp_neg_I_mul_map hA ω)
  have hcongr : (fun t : ℝ ↦ L
      (Complex.exp (-Complex.I * ω * t) • (NormedSpace.exp (t • A)).map Complex.ofReal)) =
      fun t : ℝ ↦
        Complex.exp (-Complex.I * ω * t) • ((NormedSpace.exp (t • A) * B).map Complex.ofReal) := by
    funext t
    change (Complex.exp (-Complex.I * ω * t) • (NormedSpace.exp (t • A)).map Complex.ofReal) *
        B.map Complex.ofReal = _
    rw [Matrix.smul_mul]; congr 1; ext i a; simp [Matrix.mul_apply]
  rw [hcongr] at hcomm
  rw [hcomm, hA.integral_exp_neg_I_mul_eq_hurwitzResolvent ω]; rfl

/-- Entrywise matrix-`B` Laplace--Fourier resolvent identity for Hurwitz-stable matrices. -/
theorem IsHurwitzStable.integral_exp_neg_I_mul_mul_apply_eq
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (ω : ℝ) (j : n) (a : m) :
    ∫ t in Set.Ici (0 : ℝ),
        Complex.exp (-Complex.I * ω * t) * ((NormedSpace.exp (t • A) * B) j a : ℂ) =
      (hurwitzResolvent A ω * B.map Complex.ofReal) j a := by
  have hint : ∀ l : n, IntegrableOn (fun t : ℝ ↦
      Complex.exp (-Complex.I * ω * t) * (NormedSpace.exp (t • A) j l : ℂ) * (B l a : ℂ))
      (Set.Ici (0 : ℝ)) := fun l ↦ by
    have h1 := (complexEntryCLM j l).integrable_comp (integrableOn_exp_neg_I_mul_map hA ω)
    refine (h1.congr (Filter.Eventually.of_forall fun t ↦ ?_)).mul_const (B l a : ℂ)
    change (Complex.exp (-Complex.I * ω * t) • (NormedSpace.exp (t • A)).map Complex.ofReal) j l =
      _
    simp [smul_eq_mul]
  have hsplit : (fun t : ℝ ↦
      Complex.exp (-Complex.I * ω * t) * ((NormedSpace.exp (t • A) * B) j a : ℂ)) =
      fun t : ℝ ↦ ∑ l : n,
        Complex.exp (-Complex.I * ω * t) * (NormedSpace.exp (t • A) j l : ℂ) * (B l a : ℂ) := by
    funext t; rw [Matrix.mul_apply, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Complex.ofReal_mul, ← mul_assoc]
  rw [hsplit, integral_finsetSum _ fun l _ ↦ hint l, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [integral_mul_const, hA.integral_exp_neg_I_mul_apply_eq_hurwitzResolvent ω j l,
      Matrix.map_apply]

/-- Unitary `Real.fourierIntegral` evaluation of the causal semigroup kernel
`t ↦ 1_{[0, ∞)}(t) ((exp (t • A) * B) j a : ℂ)`. -/
theorem IsHurwitzStable.fourier_indicator_exp_smul_mul_eq
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (j : n) (a : m) (ξ : ℝ) :
    𝓕 (Set.indicator (Set.Ici (0 : ℝ)) fun t ↦ ((NormedSpace.exp (t • A) * B) j a : ℂ)) ξ =
      (hurwitzResolvent A (2 * Real.pi * ξ) * B.map Complex.ofReal) j a := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hcongr : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) •
      Set.indicator (Set.Ici (0 : ℝ))
        (fun t ↦ ((NormedSpace.exp (t • A) * B) j a : ℂ)) v) =
      Set.indicator (Set.Ici (0 : ℝ)) fun t : ℝ ↦
        Complex.exp (-Complex.I * (2 * Real.pi * ξ : ℝ) * t) *
          ((NormedSpace.exp (t • A) * B) j a : ℂ) := by
    ext v
    by_cases hv : v ∈ Set.Ici (0 : ℝ)
    · simp only [Set.indicator_of_mem hv, smul_eq_mul]; congr 2; push_cast; ring
    · simp [hv]
  rw [hcongr, integral_indicator measurableSet_Ici]
  exact hA.integral_exp_neg_I_mul_mul_apply_eq B (2 * Real.pi * ξ) j a

/-- Unitary `Real.fourierIntegral` evaluation of the causal semigroup matrix entry
`t ↦ 1_{[0, ∞)}(t) (exp (t • A) j k : ℂ)`. -/
theorem IsHurwitzStable.fourier_indicator_exp_smul_eq {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (j k : n) (ξ : ℝ) :
    𝓕 (Set.indicator (Set.Ici (0 : ℝ)) fun t ↦ (NormedSpace.exp (t • A) j k : ℂ)) ξ =
      hurwitzResolvent A (2 * Real.pi * ξ) j k := by
  have h := hA.fourier_indicator_exp_smul_mul_eq (1 : Matrix n n ℝ) j k ξ
  have hmap1 : (1 : Matrix n n ℝ).map Complex.ofReal = (1 : Matrix n n ℂ) := by
    ext i l; by_cases hil : i = l <;> simp [Matrix.one_apply, hil]
  simpa only [Matrix.mul_one, hmap1] using h

/-- Explicit uniform `ℓ²` operator-norm bound `‖hurwitzResolvent A ω‖ ≤ K / α` from any
exponential semigroup decay estimate `‖exp (t • A)‖ ≤ K * Real.exp (-α * t)`. -/
theorem IsHurwitzStable.l2_opNorm_hurwitzResolvent_le_of_exp_le {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) {K α : ℝ} (hα : 0 < α)
    (hdecay : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ K * Real.exp (-α * t)) (ω : ℝ) :
    ‖hurwitzResolvent A ω‖ ≤ K / α := by
  rw [← hA.integral_exp_neg_I_mul_eq_hurwitzResolvent ω]
  have hbound : ∫ t in Set.Ici (0 : ℝ),
      ‖Complex.exp (-Complex.I * ω * t) • (NormedSpace.exp (t • A)).map Complex.ofReal‖ ≤
      ∫ t in Set.Ici (0 : ℝ), K * Real.exp (-α * t) := by
    refine setIntegral_mono_on (integrableOn_exp_neg_I_mul_map hA ω).norm ?_ measurableSet_Ici
      fun t ht ↦ ?_
    · exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr
        ((integrableOn_exp_mul_Ioi (a := -α) (by linarith) 0).const_mul K)
    · rw [norm_smul, norm_exp_neg_I_mul, one_mul, l2_opNorm_map_ofReal']; exact hdecay t ht
  have hint : ∫ t in Set.Ici (0 : ℝ), K * Real.exp (-α * t) = K / α := by
    rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
      integral_exp_mul_Ioi (a := -α) (by linarith) 0]
    simp [div_eq_mul_inv, mul_neg]
  exact (norm_integral_le_integral_norm _).trans (hbound.trans_eq hint)

/-- Uniform `L^∞` operator-norm boundedness of `ω ↦ hurwitzResolvent A ω` for Hurwitz-stable
`A`. -/
theorem IsHurwitzStable.exists_l2_opNorm_hurwitzResolvent_le {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) :
    ∃ C : ℝ, 0 < C ∧ ∀ ω : ℝ, ‖hurwitzResolvent A ω‖ ≤ C := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := hA.exists_l2_opNorm_exp_smul_le
  exact ⟨K / α, div_pos hK hα, fun ω ↦
    hA.l2_opNorm_hurwitzResolvent_le_of_exp_le hα hdecay ω⟩

/-- Every entry `ω ↦ hurwitzResolvent A ω j k` belongs to `L²(ℝ, ℂ)`. -/
theorem IsHurwitzStable.memLp_hurwitzResolvent_apply_two {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (j k : n) :
    MemLp (fun ω : ℝ ↦ hurwitzResolvent A ω j k) 2 := by
  let f : ℝ → ℂ := Set.indicator (Set.Ici (0 : ℝ)) fun t ↦ (NormedSpace.exp (t • A) j k : ℂ)
  have hf1 := hA.integrable_indicator_exp_smul_apply j k
  have hf2 := hA.memLp_indicator_exp_smul_apply j k
  have hsq : Integrable fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2 := (hf1.memLp_fourier_two hf2).norm.integrable_sq
  have hsq_scaled : Integrable fun ω : ℝ ↦ ‖hurwitzResolvent A ω j k‖ ^ 2 := by
    refine (hsq.comp_mul_left' (R := (2 * Real.pi)⁻¹) (by positivity)).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [hA.fourier_indicator_exp_smul_eq j k, ← mul_assoc, mul_inv_cancel₀ (by positivity),
      one_mul]
  exact (memLp_two_iff_integrable_sq_norm
    ((continuous_apply_apply j k).comp hA.continuous_hurwitzResolvent).aestronglyMeasurable).mpr
    hsq_scaled

private lemma integral_norm_sq_eq_toReal_eLpNorm_sq {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : MemLp g 2) :
    ∫ ξ : ℝ, ‖g ξ‖ ^ 2 = (eLpNorm g 2 volume).toReal ^ 2 := by
  have h := hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  rw [show (2 : ℝ≥0∞).toReal = 2 by simp] at h
  have hreal : (∫ ξ : ℝ, ‖g ξ‖ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ = (eLpNorm g 2 volume).toReal := by
    have ht := congrArg ENNReal.toReal h.symm
    rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)] at ht
  calc ∫ ξ : ℝ, ‖g ξ‖ ^ 2 = ∫ ξ : ℝ, ‖g ξ‖ ^ (2 : ℝ) := by simp
    _ = ((∫ ξ : ℝ, ‖g ξ‖ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]; norm_num
    _ = (eLpNorm g 2 volume).toReal ^ 2 := by rw [hreal]

/-- Entrywise `L²` Plancherel energy identity for `Matrix.hurwitzResolvent`:
`(2 * π)⁻¹ * ∫ ω, ‖hurwitzResolvent A ω j k‖ ^ 2 = ∫ t in Set.Ici 0, ‖exp (t • A) j k‖ ^ 2`. -/
theorem IsHurwitzStable.integral_norm_sq_hurwitzResolvent_apply {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (j k : n) :
    (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖hurwitzResolvent A ω j k‖ ^ 2 =
      ∫ t in Set.Ici (0 : ℝ), ‖NormedSpace.exp (t • A) j k‖ ^ 2 := by
  let f : ℝ → ℂ := Set.indicator (Set.Ici (0 : ℝ)) fun t ↦ (NormedSpace.exp (t • A) j k : ℂ)
  have hf1 := hA.integrable_indicator_exp_smul_apply j k
  have hf2 := hA.memLp_indicator_exp_smul_apply j k
  have hnorm_eq : ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
    rw [integral_norm_sq_eq_toReal_eLpNorm_sq (hf1.memLp_fourier_two hf2),
      integral_norm_sq_eq_toReal_eLpNorm_sq hf2, hf1.eLpNorm_fourier_two_eq hf2]
  have hcov : ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ ω : ℝ, ‖hurwitzResolvent A ω j k‖ ^ 2 := by
    have hcongr : (fun ξ : ℝ ↦ ‖𝓕 f ξ‖ ^ 2) =
        fun ξ : ℝ ↦ ‖hurwitzResolvent A (2 * Real.pi * ξ) j k‖ ^ 2 := by
      ext ξ; rw [hA.fourier_indicator_exp_smul_eq j k ξ]
    rw [hcongr, Measure.integral_comp_mul_left (fun ω ↦ ‖hurwitzResolvent A ω j k‖ ^ 2)
      (2 * Real.pi), abs_inv, abs_of_pos (by positivity), smul_eq_mul]
  have hrhs : ∫ t : ℝ, ‖f t‖ ^ 2 = ∫ t in Set.Ici (0 : ℝ), ‖NormedSpace.exp (t • A) j k‖ ^ 2 := by
    have hcongr : (fun t : ℝ ↦ ‖f t‖ ^ 2) =
        Set.indicator (Set.Ici (0 : ℝ)) fun t ↦ ‖NormedSpace.exp (t • A) j k‖ ^ 2 := by
      ext t; by_cases ht : t ∈ Set.Ici (0 : ℝ) <;> simp [f, ht]
    rw [hcongr, integral_indicator measurableSet_Ici]
  rw [← hcov, hnorm_eq, hrhs]

private lemma l2_opNorm_sq_le_sum_sq (M : Matrix n n ℂ) :
    ‖M‖ ^ 2 ≤ ∑ j : n, ∑ k : n, ‖M j k‖ ^ 2 := by
  rw [Matrix.l2_opNorm_def]
  let T := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := n) (n := n)).trans
    LinearMap.toContinuousLinearMap M
  have hT : ‖T‖ ≤ Real.sqrt (∑ j : n, ∑ k : n, ‖M j k‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _), EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ j : n, ‖(T x) j‖ ^ 2 ≤ (∑ k : n, ‖M j k‖ ^ 2) * ‖x‖ ^ 2 := fun j ↦ by
      have hsum : (T x) j = ∑ k : n, M j k * x k := by simp [T, Matrix.mulVec, dotProduct]
      rw [hsum]
      calc ‖∑ k : n, M j k * x k‖ ^ 2
          ≤ (∑ k : n, ‖M j k * x k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ k : n, ‖M j k‖ * ‖x k‖) ^ 2 := by
            congr 1; exact Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
        _ ≤ (∑ k : n, ‖M j k‖ ^ 2) * (∑ k : n, ‖x k‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖M j k‖) (fun k ↦ ‖x k‖)
        _ = (∑ k : n, ‖M j k‖ ^ 2) * ‖x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j : n, ‖(T x) j‖ ^ 2
        ≤ ∑ j : n, (∑ k : n, ‖M j k‖ ^ 2) * ‖x‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (∑ j : n, ∑ k : n, ‖M j k‖ ^ 2) * ‖x‖ ^ 2 := by rw [← Finset.sum_mul]
  calc ‖T‖ ^ 2 ≤ (Real.sqrt (∑ j : n, ∑ k : n, ‖M j k‖ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hT 2
    _ = ∑ j : n, ∑ k : n, ‖M j k‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For Hurwitz-stable `A`, the matrix-valued resolvent `ω ↦ hurwitzResolvent A ω` lies in
`L²(ℝ, Matrix n n ℂ)`. -/
theorem IsHurwitzStable.memLp_hurwitzResolvent_two {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    MemLp (hurwitzResolvent A) 2 := by
  have hcont := hA.continuous_hurwitzResolvent
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hint_sum : Integrable fun ω : ℝ ↦ ∑ j : n, ∑ k : n, ‖hurwitzResolvent A ω j k‖ ^ 2 :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      (hA.memLp_hurwitzResolvent_apply_two j k).norm.integrable_sq
  refine hint_sum.mono' (hcont.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact l2_opNorm_sq_le_sum_sq (hurwitzResolvent A ω)

end LaplaceFourierResolvent

/-! ### 3. Parseval--Plancherel Formula for `Matrix.infiniteControllabilityGramian` -/

section PlancherelGramian

variable {n m : Type*} [Fintype n] [DecidableEq n]

private lemma integrable_and_plancherel_entry {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (j k : n) (a : m) :
    Integrable (fun ω : ℝ ↦
      (hurwitzResolvent A ω * B.map Complex.ofReal) j a *
        star ((hurwitzResolvent A ω * B.map Complex.ofReal) k a)) ∧
      ((2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ,
        (hurwitzResolvent A ω * B.map Complex.ofReal) j a *
          star ((hurwitzResolvent A ω * B.map Complex.ofReal) k a)) =
        ∫ t in Set.Ici (0 : ℝ),
          ((NormedSpace.exp (t • A) * B) j a : ℂ) * ((NormedSpace.exp (t • A) * B) k a : ℂ) := by
  let f : ℝ → ℂ := Set.indicator (Set.Ici (0 : ℝ)) fun t ↦ ((NormedSpace.exp (t • A) * B) j a : ℂ)
  let g : ℝ → ℂ := Set.indicator (Set.Ici (0 : ℝ)) fun t ↦ ((NormedSpace.exp (t • A) * B) k a : ℂ)
  have hf1 := hA.integrable_indicator_exp_smul_mul_apply B j a
  have hf2 := hA.memLp_indicator_exp_smul_mul_apply B j a
  have hg1 := hA.integrable_indicator_exp_smul_mul_apply B k a
  have hg2 := hA.memLp_indicator_exp_smul_mul_apply B k a
  have h_ae_f := hf1.coeFn_fourier_toLp hf2
  have h_ae_g := hg1.coeFn_fourier_toLp hg2
  have h_int_fourier : Integrable fun ξ : ℝ ↦
      (hurwitzResolvent A (2 * Real.pi * ξ) * B.map Complex.ofReal) j a *
        star ((hurwitzResolvent A (2 * Real.pi * ξ) * B.map Complex.ofReal) k a) := by
    refine (MeasureTheory.L2.integrable_inner (𝓕 (hg2.toLp g)) (𝓕 (hf2.toLp f))).congr ?_
    filter_upwards [h_ae_f, h_ae_g] with ξ hξf hξg
    rw [hξf, hξg, RCLike.inner_apply', hA.fourier_indicator_exp_smul_mul_eq B j a ξ,
      hA.fourier_indicator_exp_smul_mul_eq B k a ξ, mul_comm]; rfl
  refine ⟨(integrable_comp_mul_left_iff (g := fun ω : ℝ ↦
      (hurwitzResolvent A ω * B.map Complex.ofReal) j a *
        star ((hurwitzResolvent A ω * B.map Complex.ofReal) k a)) (by positivity)).mp h_int_fourier,
    ?_⟩
  have hL : ⟪𝓕 (hg2.toLp g), 𝓕 (hf2.toLp f)⟫_ℂ =
      (2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ, (hurwitzResolvent A ω * B.map Complex.ofReal) j a *
        star ((hurwitzResolvent A ω * B.map Complex.ofReal) k a) := by
    rw [MeasureTheory.L2.inner_def]
    have hcongr : ∫ ξ : ℝ, ⟪(𝓕 (hg2.toLp g)) ξ, (𝓕 (hf2.toLp f)) ξ⟫_ℂ =
        ∫ ξ : ℝ, (hurwitzResolvent A (2 * Real.pi * ξ) * B.map Complex.ofReal) j a *
          star ((hurwitzResolvent A (2 * Real.pi * ξ) * B.map Complex.ofReal) k a) := by
      refine integral_congr_ae ?_
      filter_upwards [h_ae_f, h_ae_g] with ξ hξf hξg
      rw [hξf, hξg, RCLike.inner_apply', hA.fourier_indicator_exp_smul_mul_eq B j a ξ,
        hA.fourier_indicator_exp_smul_mul_eq B k a ξ, mul_comm]; rfl
    rw [hcongr, Measure.integral_comp_mul_left (fun ω ↦
      (hurwitzResolvent A ω * B.map Complex.ofReal) j a *
        star ((hurwitzResolvent A ω * B.map Complex.ofReal) k a)) (2 * Real.pi),
      abs_inv, abs_of_pos (by positivity), RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    push_cast; rfl
  have hR : ⟪hg2.toLp g, hf2.toLp f⟫_ℂ =
      ∫ t in Set.Ici (0 : ℝ),
        ((NormedSpace.exp (t • A) * B) j a : ℂ) * ((NormedSpace.exp (t • A) * B) k a : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    have hcongr : ∫ t : ℝ, ⟪(hg2.toLp g) t, (hf2.toLp f) t⟫_ℂ =
        ∫ t : ℝ, Set.indicator (Set.Ici (0 : ℝ)) (fun t ↦
          ((NormedSpace.exp (t • A) * B) j a : ℂ) * ((NormedSpace.exp (t • A) * B) k a : ℂ)) t := by
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp, hg2.coeFn_toLp] with t htf htg
      rw [htf, htg, RCLike.inner_apply']
      by_cases ht : t ∈ Set.Ici (0 : ℝ) <;> simp [ht, mul_comm]
    rw [hcongr, integral_indicator measurableSet_Ici]
  rw [← hL, MeasureTheory.Lp.inner_fourier_eq, hR]

variable [Fintype m]

private lemma resolvent_mul_conjTranspose_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (ω : ℝ)
    (j k : n) :
    (hurwitzResolvent A ω * B.map Complex.ofReal *
        (B.map Complex.ofReal)ᴴ * (hurwitzResolvent A ω)ᴴ) j k =
      ∑ a : m, (hurwitzResolvent A ω * B.map Complex.ofReal) j a *
        star ((hurwitzResolvent A ω * B.map Complex.ofReal) k a) := by
  have hconj : (hurwitzResolvent A ω * B.map Complex.ofReal) *
      (hurwitzResolvent A ω * B.map Complex.ofReal)ᴴ =
      hurwitzResolvent A ω * B.map Complex.ofReal *
        (B.map Complex.ofReal)ᴴ * (hurwitzResolvent A ω)ᴴ := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [← hconj, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Matrix.conjTranspose_apply]

/-- For Hurwitz-stable `A` and any `B : Matrix n m ℝ`, every entry of
`ω ↦ hurwitzResolvent A ω * B_ℂ * B_ℂᴴ * (hurwitzResolvent A ω)ᴴ` is Lebesgue integrable on
`ℝ`. -/
theorem IsHurwitzStable.integrable_hurwitzResolvent_mul_conjTranspose {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (j k : n) :
    Integrable fun ω : ℝ ↦
      (hurwitzResolvent A ω * B.map Complex.ofReal *
        (B.map Complex.ofReal)ᴴ * (hurwitzResolvent A ω)ᴴ) j k := by
  simp_rw [resolvent_mul_conjTranspose_apply]
  exact integrable_finsetSum _ fun a _ ↦ (integrable_and_plancherel_entry hA B j k a).1

open scoped Matrix.Norms.L2Operator in
/-- Matrix-valued Lebesgue integrability on `ℝ` of
`ω ↦ hurwitzResolvent A ω * B_ℂ * B_ℂᴴ * (hurwitzResolvent A ω)ᴴ`. -/
theorem IsHurwitzStable.integrable_hurwitzResolvent_mul_conjTranspose_matrix {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    Integrable fun ω : ℝ ↦
      hurwitzResolvent A ω * B.map Complex.ofReal *
        (B.map Complex.ofReal)ᴴ * (hurwitzResolvent A ω)ᴴ := by
  have hsum : (fun ω : ℝ ↦ hurwitzResolvent A ω * B.map Complex.ofReal *
      (B.map Complex.ofReal)ᴴ * (hurwitzResolvent A ω)ᴴ) =
      fun ω : ℝ ↦ ∑ j : n, ∑ k : n,
        ((hurwitzResolvent A ω * B.map Complex.ofReal *
          (B.map Complex.ofReal)ᴴ * (hurwitzResolvent A ω)ᴴ) j k) •
          Matrix.single j k (1 : ℂ) := by
    ext ω i l
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, ite_and]
    simp [Finset.sum_ite_eq']
  rw [hsum]
  exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    (hA.integrable_hurwitzResolvent_mul_conjTranspose B j k).smul_const _

/-- **Parseval--Plancherel representation of the infinite-horizon controllability Gramian**:
for Hurwitz-stable `A : Matrix n n ℝ`, `B : Matrix n m ℝ`, and all `j k : n`,
`((infiniteControllabilityGramian A B j k : ℝ) : ℂ) = (2 * π)⁻¹ * ∫ ω, (R(ω) B_ℂ B_ℂᴴ R(ω)ᴴ)_{j k}`.
-/
theorem IsHurwitzStable.infiniteControllabilityGramian_eq_integral_hurwitzResolvent
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (j k : n) :
    ((infiniteControllabilityGramian A B j k : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ,
        (hurwitzResolvent A ω * B.map Complex.ofReal *
          (B.map Complex.ofReal)ᴴ * (hurwitzResolvent A ω)ᴴ) j k := by
  rw [hA.infiniteControllabilityGramian_apply B j k]
  have hint_real : IntegrableOn (fun v : ℝ ↦
      (NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) j k) (Set.Ici (0 : ℝ)) := by
    open scoped Matrix.Norms.L2Operator in
    let E : Matrix n n ℝ →L[ℝ] ℝ := LinearMap.mkContinuous
      { toFun := fun M ↦ M j k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun M ↦ by
        change ‖M j k‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm M j k
    open scoped Matrix.Norms.L2Operator in
    exact E.integrable_comp (hA.integrableOn_exp_smul_mul_exp_smul_transpose (B * Bᵀ))
  have hcast : ((∫ v in Set.Ici (0 : ℝ),
      (NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) j k : ℝ) : ℂ) =
      ∫ v in Set.Ici (0 : ℝ),
        ((NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) j k : ℂ) :=
    (Complex.ofRealCLM.integral_comp_comm hint_real).symm
  have htime : ∀ v : ℝ,
      ((NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) j k : ℂ) =
      ∑ a : m, ((NormedSpace.exp (v • A) * B) j a : ℂ) *
        ((NormedSpace.exp (v • A) * B) k a : ℂ) := fun v ↦ by
    have hfac : NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ) =
        (NormedSpace.exp (v • A) * B) * (NormedSpace.exp (v • A) * B)ᵀ := by
      rw [Matrix.transpose_mul, ← Matrix.exp_transpose, Matrix.transpose_smul]
      simp only [Matrix.mul_assoc]
    rw [hfac, Matrix.mul_apply]; simp [Complex.ofReal_sum, Complex.ofReal_mul]
  have h_int_prod : ∀ a : m, IntegrableOn (fun t : ℝ ↦
      ((NormedSpace.exp (t • A) * B) j a : ℂ) * ((NormedSpace.exp (t • A) * B) k a : ℂ))
      (Set.Ici (0 : ℝ)) := fun a ↦ by
    have hprod := (hA.memLp_indicator_exp_smul_mul_apply B j a).integrable_mul
      (hA.memLp_indicator_exp_smul_mul_apply B k a)
    have heq : ((Set.indicator (Set.Ici (0 : ℝ))
          fun s ↦ ((NormedSpace.exp (s • A) * B) j a : ℂ)) *
        (Set.indicator (Set.Ici (0 : ℝ))
          fun s ↦ ((NormedSpace.exp (s • A) * B) k a : ℂ))) =
        Set.indicator (Set.Ici (0 : ℝ)) fun t ↦
          ((NormedSpace.exp (t • A) * B) j a : ℂ) * ((NormedSpace.exp (t • A) * B) k a : ℂ) := by
      ext t; rw [Pi.mul_apply]; by_cases ht : t ∈ Set.Ici (0 : ℝ) <;> simp [ht]
    rwa [heq, integrable_indicator_iff measurableSet_Ici] at hprod
  rw [hcast]; simp_rw [htime]; rw [integral_finsetSum _ fun a _ ↦ h_int_prod a]
  have hsum_pl : (∑ a : m, ∫ t in Set.Ici (0 : ℝ),
      ((NormedSpace.exp (t • A) * B) j a : ℂ) * ((NormedSpace.exp (t • A) * B) k a : ℂ)) =
      (2 * Real.pi : ℂ)⁻¹ * ∑ a : m, ∫ ω : ℝ,
        (hurwitzResolvent A ω * B.map Complex.ofReal) j a *
          star ((hurwitzResolvent A ω * B.map Complex.ofReal) k a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (integrable_and_plancherel_entry hA B j k a).2.symm
  rw [hsum_pl, ← integral_finsetSum _ fun a _ ↦ (integrable_and_plancherel_entry hA B j k a).1]
  exact congrArg _ <| integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    (resolvent_mul_conjTranspose_apply A B ω j k).symm)

open scoped Matrix.Norms.L2Operator in
/-- Matrix-valued Parseval--Plancherel formula for `Matrix.infiniteControllabilityGramian`. -/
theorem IsHurwitzStable.map_infiniteControllabilityGramian_eq_integral_hurwitzResolvent
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    (infiniteControllabilityGramian A B).map Complex.ofReal =
      (2 * Real.pi : ℂ)⁻¹ • ∫ ω : ℝ,
        hurwitzResolvent A ω * B.map Complex.ofReal *
          (B.map Complex.ofReal)ᴴ * (hurwitzResolvent A ω)ᴴ := by
  ext j k
  have hcomm := (complexEntryCLM j k).integral_comp_comm
    (hA.integrable_hurwitzResolvent_mul_conjTranspose_matrix B)
  have hL : complexEntryCLM j k (∫ ω : ℝ, hurwitzResolvent A ω * B.map Complex.ofReal *
      (B.map Complex.ofReal)ᴴ * (hurwitzResolvent A ω)ᴴ) =
      (∫ ω : ℝ, hurwitzResolvent A ω * B.map Complex.ofReal *
        (B.map Complex.ofReal)ᴴ * (hurwitzResolvent A ω)ᴴ) j k := rfl
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← hL, ← hcomm]
  exact hA.infiniteControllabilityGramian_eq_integral_hurwitzResolvent B j k

end PlancherelGramian

/-! ### 4. Concrete `Fin 2` Controllable Witness and Non-Hurwitz Sharpness Witness -/

section Witnesses

/-- Closed-form resolvent of the `2 × 2` controllable Jordan block
`hurwitzControllableAFinTwo = [[-1, 1], [0, -1]]`:
`R(ω) = [[(i ω + 1)⁻¹, (i ω + 1)⁻²], [0, (i ω + 1)⁻¹]]`. -/
theorem hurwitzResolvent_hurwitzControllableAFinTwo_eq (ω : ℝ) :
    hurwitzResolvent hurwitzControllableAFinTwo ω =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (Complex.I * ω + 1)⁻¹
        | 0, 1 => ((Complex.I * ω + 1) ^ 2)⁻¹
        | 1, 0 => 0
        | 1, 1 => (Complex.I * ω + 1)⁻¹ := by
  have hA_eq : hurwitzControllableAFinTwo = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => (-1 : ℝ) | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hne : Complex.I * (ω : ℂ) + 1 ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp [Complex.mul_re] at hre
  let R₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => (Complex.I * ω + 1)⁻¹
      | 0, 1 => ((Complex.I * ω + 1) ^ 2)⁻¹
      | 1, 0 => 0
      | 1, 1 => (Complex.I * ω + 1)⁻¹
  have hmul : ((Complex.I * ω) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      hurwitzControllableAFinTwo.map Complex.ofReal) * R₀ = 1 := by
    rw [hA_eq]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      field_simp [hne]; ring
  have hleft := isHurwitzStable_hurwitzControllableAFinTwo.hurwitzResolvent_mul ω
  rw [← Matrix.mul_one (hurwitzResolvent hurwitzControllableAFinTwo ω), ← hmul,
    ← Matrix.mul_assoc, hleft, Matrix.one_mul]

/-- **Non-vacuity `Fin 2` resolvent-Plancherel witness**: for `hurwitzControllableAFinTwo` and
`hurwitzWitnessBFinTwo`, the frequency-domain resolvent integral evaluates entrywise to
`hurwitzControllableGramianFinTwo = [[1/2, 1/2], [1/2, 1]]`, matching
`infiniteControllabilityGramian_hurwitzControllable_eq`. -/
theorem integral_hurwitzResolvent_hurwitzControllableFinTwo_eq (j k : Fin 2) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ,
        (hurwitzResolvent hurwitzControllableAFinTwo ω *
          hurwitzWitnessBFinTwo.map Complex.ofReal *
          (hurwitzWitnessBFinTwo.map Complex.ofReal)ᴴ *
          (hurwitzResolvent hurwitzControllableAFinTwo ω)ᴴ) j k =
      (hurwitzControllableGramianFinTwo j k : ℂ) := by
  have hpl := isHurwitzStable_hurwitzControllableAFinTwo
    |>.infiniteControllabilityGramian_eq_integral_hurwitzResolvent hurwitzWitnessBFinTwo j k
  rw [← hpl, infiniteControllabilityGramian_hurwitzControllable_eq]

/-- Direct frequency-domain Cauchy/arctangent verification of the `(1, 1)` entry of the `Fin 2`
witness: `(2 * π)⁻¹ * ∫ ω, 2 / (1 + ω ^ 2) = 1`. -/
theorem integral_hurwitzResolvent_hurwitzControllableFinTwo_one_one :
    (2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ,
        (hurwitzResolvent hurwitzControllableAFinTwo ω *
          hurwitzWitnessBFinTwo.map Complex.ofReal *
          (hurwitzWitnessBFinTwo.map Complex.ofReal)ᴴ *
          (hurwitzResolvent hurwitzControllableAFinTwo ω)ᴴ) 1 1 = 1 := by
  have hB0 : hurwitzWitnessBFinTwo 0 0 = 0 := rfl
  have hB1 : hurwitzWitnessBFinTwo 1 0 = Real.sqrt 2 := rfl
  have hintegrand : ∀ ω : ℝ,
      (hurwitzResolvent hurwitzControllableAFinTwo ω *
        hurwitzWitnessBFinTwo.map Complex.ofReal *
        (hurwitzWitnessBFinTwo.map Complex.ofReal)ᴴ *
        (hurwitzResolvent hurwitzControllableAFinTwo ω)ᴴ) 1 1 =
      (((2 : ℝ) * (1 + ω ^ 2)⁻¹ : ℝ) : ℂ) := fun ω ↦ by
    rw [resolvent_mul_conjTranspose_apply, Fin.sum_univ_one]
    have hmul10 : (hurwitzResolvent hurwitzControllableAFinTwo ω *
        hurwitzWitnessBFinTwo.map Complex.ofReal) 1 0 =
        (Complex.I * ω + 1)⁻¹ * (Real.sqrt 2 : ℂ) := by
      rw [hurwitzResolvent_hurwitzControllableAFinTwo_eq, Matrix.mul_apply, Fin.sum_univ_two]
      simp [hB0, hB1]
    rw [hmul10, star_mul, star_inv₀, Complex.star_def, map_add, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal, map_one]
    have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt zero_le_two
    have hdenom : (Complex.I * (ω : ℂ) + 1) * (-Complex.I * (ω : ℂ) + 1) = (1 + ω ^ 2 : ℝ) := by
      push_cast; linear_combination -ω ^ 2 * Complex.I_sq
    have h12 : (Complex.I * (ω : ℂ) + 1)⁻¹ * (Real.sqrt 2 : ℂ) *
        ((Real.sqrt 2 : ℂ) * (-Complex.I * (ω : ℂ) + 1)⁻¹) =
        2 * ((Complex.I * (ω : ℂ) + 1) * (-Complex.I * (ω : ℂ) + 1))⁻¹ := by
      rw [mul_inv]
      linear_combination ((Complex.I * (ω : ℂ) + 1)⁻¹ * (-Complex.I * (ω : ℂ) + 1)⁻¹) * hsq2
    rw [h12, hdenom]; push_cast; ring
  simp_rw [hintegrand]
  have hcom := Complex.ofRealCLM.integral_comp_comm (integrable_inv_one_add_sq.const_mul 2)
  simp only [Complex.ofRealCLM_apply] at hcom
  rw [hcom, integral_const_mul, integral_univ_inv_one_add_sq]
  push_cast
  exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

/-- **Non-Hurwitz sharpness witness (zero matrix)**: `(0 : Matrix (Fin 2) (Fin 2) ℝ)` is not
Hurwitz stable, and at `ω = 0` its shifted complex matrix `(I * 0) • 1 - 0 = 0` is not a unit. -/
theorem not_isHurwitzStable_zero_finTwo_and_not_isUnit_resolvent :
    ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitzStable ∧
      ¬ IsUnit ((Complex.I * (0 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (0 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal) := by
  refine ⟨fun h ↦ ?_, by simp⟩
  have hre := (Matrix.isHurwitzStable_iff_forall_eigenvector
    (0 : Matrix (Fin 2) (Fin 2) ℝ)).mp h 0 (fun _ ↦ 1)
    (fun h0 ↦ one_ne_zero (congrFun h0 0)) (by simp)
  simp at hre

/-- **Non-Hurwitz sharpness witness (undamped harmonic oscillator)**: `harmonicOscillatorMatrix`
has purely imaginary eigenvalues `±i`, is not Hurwitz stable, and fails imaginary-axis
invertibility at `ω = 1`. -/
theorem not_isHurwitzStable_harmonicOscillator_and_not_isUnit_resolvent :
    ¬ harmonicOscillatorMatrix.IsHurwitzStable ∧
      ¬ IsUnit ((Complex.I * (1 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        harmonicOscillatorMatrix.map Complex.ofReal) := by
  refine ⟨not_isHurwitzStable_harmonicOscillator, ?_⟩
  intro hunit
  apply ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, harmonicOscillatorMatrix_apply, smul_eq_mul, Complex.ofReal_one,
    mul_one, Fin.isValue]
  norm_num

end Witnesses

end Matrix

end

module

public import PaperLib.Probability.RandomMatrixUniversality.OUMomentBound

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

/-!
# Uniform Bulk Resolvent Moment Bounds for GOE

Completes the Stein Gaussian integration by parts Ward-identity induction using the smooth
cutoffs, GOE elementary trace sums, and spectral trace bounds from `OUMomentBound`, proving
`goe_bulk_resolvent_moment_bound` matching the `hMoment` hypothesis of `BulkPoissonLimit`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

section GoeResolventIBP

/-- Resolvent of GOE(`1`, `N`) at `z`. -/
def goeRes (N : ℕ) (z : ℂ) (g : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (gaussianEnsemble 1 N g - z • 1)⁻¹

/-- Normalized Stieltjes transform of GOE(`1`, `N`) at `z`. -/
def goeM (N : ℕ) (z : ℂ) (g : Fin N × Fin N → ℝ) : ℂ :=
  (N : ℂ)⁻¹ * (goeRes N z g).trace

/-- Imaginary part of `goeM N z g`. -/
def goeX (N : ℕ) (z : ℂ) (g : Fin N × Fin N → ℝ) : ℝ :=
  (goeM N z g).im

@[simp] theorem goeM_zero (z : ℂ) (g : Fin 0 × Fin 0 → ℝ) : goeM 0 z g = 0 := by
  simp [goeM]

@[simp] theorem goeX_zero (z : ℂ) (g : Fin 0 × Fin 0 → ℝ) : goeX 0 z g = 0 := by
  simp [goeX]

theorem goeRes_transpose {N : ℕ} (z : ℂ) (g : Fin N × Fin N → ℝ) :
    (goeRes N z g)ᵀ = goeRes N z g := by
  rw [goeRes, Matrix.transpose_nonsing_inv, Matrix.transpose_sub,
    gaussianEnsemble_one_transpose, Matrix.transpose_smul, Matrix.transpose_one]

theorem goeRes_conjTranspose_transpose {N : ℕ} (z : ℂ) (g : Fin N × Fin N → ℝ) :
    ((goeRes N z g)ᴴ)ᵀ = (goeRes N z g)ᴴ := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply]
  have h := congr_fun (congr_fun (goeRes_transpose z g) i) j
  simpa only [Matrix.transpose_apply] using (congrArg star h).symm

theorem goeM_eq_resolventTransform {N : ℕ} [NeZero N] (z : ℂ) (hz : z.im ≠ 0)
    (g : Fin N × Fin N → ℝ) :
    goeM N z g = resolventTransform
      (((gaussianEnsemble 1 N g).spectralMeasure
        (isHermitian_gaussianEnsemble 1 N g) : ProbabilityMeasure ℝ) : Measure ℝ) z := by
  have hA := isHermitian_gaussianEnsemble 1 N g
  have hspec := hA.notMem_spectrum_of_im_ne_zero hz
  rw [Matrix.resolventTransform_spectralMeasure _ hA hspec, Fintype.card_fin]
  rfl

theorem goeX_pos {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) (g : Fin N × Fin N → ℝ) :
    0 < goeX N z g := by
  have hA := isHermitian_gaussianEnsemble 1 N g
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [goeX, goeM, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.natCast_re,
    Complex.natCast_im, neg_zero, zero_div, zero_mul, add_zero, Complex.normSq_natCast]
  have him : 0 < (goeRes N z g).trace.im := by
    rw [goeRes, im_trace_inv_sub_smul_one hA hz.ne']
    have h0 : Fin N := ⟨0, hN⟩
    have hsum_pos : 0 < ∑ j : Fin N, (‖(hA.eigenvalues j : ℂ) - z‖ ^ 2)⁻¹ :=
      Finset.sum_pos' (fun j _ ↦ by positivity) ⟨h0, Finset.mem_univ h0, by
        have hne : (hA.eigenvalues h0 : ℂ) - z ≠ 0 := by
          intro h
          have him0 := congrArg Complex.im h
          simp [hz.ne'] at him0
        positivity⟩
    exact mul_pos hz hsum_pos
  have hinv : 0 < (N : ℝ) / ((N : ℝ) * (N : ℝ)) := by positivity
  exact mul_pos hinv him

theorem goeX_le_inv_im {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) (g : Fin N × Fin N → ℝ) :
    goeX N z g ≤ z.im⁻¹ := by
  have hA := isHermitian_gaussianEnsemble 1 N g
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [goeX, goeM, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.natCast_re,
    Complex.natCast_im, neg_zero, zero_div, zero_mul, add_zero, Complex.normSq_natCast,
    show (N : ℝ) / ((N : ℝ) * (N : ℝ)) = (N : ℝ)⁻¹ by field_simp [hNpos.ne'],
    goeRes, im_trace_inv_sub_smul_one hA hz.ne']
  have hterm : ∀ j : Fin N, z.im * (‖(hA.eigenvalues j : ℂ) - z‖ ^ 2)⁻¹ ≤ z.im⁻¹ := by
    intro j
    have hge : z.im ≤ ‖(hA.eigenvalues j : ℂ) - z‖ := by
      have h1 : z.im = |((hA.eigenvalues j : ℂ) - z).im| := by simp [abs_of_pos hz]
      rw [h1]; exact Complex.abs_im_le_norm _
    have hsq : z.im ^ 2 ≤ ‖(hA.eigenvalues j : ℂ) - z‖ ^ 2 := by nlinarith [hz.le]
    have hinv : (‖(hA.eigenvalues j : ℂ) - z‖ ^ 2)⁻¹ ≤ (z.im ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hz) hsq
    calc z.im * (‖(hA.eigenvalues j : ℂ) - z‖ ^ 2)⁻¹
        ≤ z.im * (z.im ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hz.le
      _ = z.im⁻¹ := by field_simp [hz.ne']
  calc (N : ℝ)⁻¹ * (z.im * ∑ j : Fin N, (‖(hA.eigenvalues j : ℂ) - z‖ ^ 2)⁻¹)
      = (N : ℝ)⁻¹ * ∑ j : Fin N, z.im * (‖(hA.eigenvalues j : ℂ) - z‖ ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, z.im⁻¹ := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
    _ = z.im⁻¹ := by simp [Finset.sum_const, hNpos.ne']

theorem norm_inv_add_goeM_le {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im)
    (g : Fin N × Fin N → ℝ) :
    ‖(z + goeM N z g)⁻¹‖ ≤ (goeX N z g)⁻¹ := by
  have hx : 0 < goeX N z g := goeX_pos hN hz g
  have him : goeX N z g ≤ (z + goeM N z g).im := by
    change goeX N z g ≤ z.im + goeX N z g
    linarith [hz.le]
  have hnorm : goeX N z g ≤ ‖z + goeM N z g‖ :=
    him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  rw [norm_inv]
  exact inv_anti₀ hx hnorm

theorem norm_inv_add_goeM_le_inv_im {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im)
    (g : Fin N × Fin N → ℝ) :
    ‖(z + goeM N z g)⁻¹‖ ≤ z.im⁻¹ := by
  have hx : 0 < goeX N z g := goeX_pos hN hz g
  have him : z.im ≤ (z + goeM N z g).im := by
    change z.im ≤ z.im + goeX N z g
    linarith [hx.le]
  have hnorm : z.im ≤ ‖z + goeM N z g‖ :=
    him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  rw [norm_inv]
  exact inv_anti₀ hz hnorm

theorem norm_goeRes_le {N : ℕ} {z : ℂ} (hz : 0 < z.im) (g : Fin N × Fin N → ℝ) :
    ‖goeRes N z g‖ ≤ z.im⁻¹ := by
  have hA := isHermitian_gaussianEnsemble 1 N g
  simpa [goeRes, abs_of_pos hz] using hA.l2_opNorm_inv_sub_smul_one_le (z := z) hz.ne'

theorem continuous_gaussianEnsemble_one (N : ℕ) : Continuous (gaussianEnsemble 1 N) := by
  have heq : gaussianEnsemble 1 N =
      fun g ↦ ∑ p : Fin N × Fin N, (goeScale1 N p * g p) • Matrix.symmElementary p.1 p.2 :=
    funext gaussianEnsemble_one_eq_sum_symmElementary
  rw [heq]
  have hsum : ∀ s : Finset (Fin N × Fin N),
      Continuous (fun g : Fin N × Fin N → ℝ ↦
        ∑ p ∈ s, (goeScale1 N p * g p) • Matrix.symmElementary p.1 p.2) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp [continuous_const]
    | @insert p s hp ih =>
      have hterm : Continuous (fun g : Fin N × Fin N → ℝ ↦
          (goeScale1 N p * g p) • Matrix.symmElementary p.1 p.2) :=
        (continuous_const.mul (continuous_apply p)).smul continuous_const
      have heq_ins : (fun g : Fin N × Fin N → ℝ ↦ ∑ q ∈ insert p s,
            (goeScale1 N q * g q) • Matrix.symmElementary q.1 q.2) =
          fun g ↦ (goeScale1 N p * g p) • Matrix.symmElementary p.1 p.2 +
            ∑ q ∈ s, (goeScale1 N q * g q) • Matrix.symmElementary q.1 q.2 := by
        ext g i j
        rw [Finset.sum_insert hp, Matrix.add_apply]
      rw [heq_ins]
      exact hterm.add ih
  exact hsum Finset.univ

theorem continuous_goeRes {N : ℕ} {z : ℂ} (hz : 0 < z.im) :
    Continuous (goeRes N z) := by
  rw [continuous_iff_continuousAt]
  intro g
  have hA := isHermitian_gaussianEnsemble 1 N g
  obtain ⟨u, hu⟩ := hA.isUnit_sub_smul_one_of_im_ne_zero hz.ne'
  have hlin : Continuous
      (fun g' ↦ gaussianEnsemble 1 N g' - z • (1 : Matrix (Fin N) (Fin N) ℂ)) :=
    (continuous_gaussianEnsemble_one N).sub continuous_const
  have hinv : ContinuousAt Ring.inverse
      (gaussianEnsemble 1 N g - z • (1 : Matrix (Fin N) (Fin N) ℂ)) :=
    hu ▸ (contDiffAt_ringInverse (n := (⊤ : ℕ∞)) ℝ u).continuousAt
  have heq : (Ring.inverse ∘
        fun g' ↦ gaussianEnsemble 1 N g' - z • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      goeRes N z := by
    funext g'
    rw [Function.comp_apply, goeRes, Matrix.nonsing_inv_eq_ringInverse]
  exact heq ▸ ContinuousAt.comp (g := Ring.inverse) hinv (hlin.continuousAt (x := g))

private def goeNormalizedTraceCLM (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  ((N : ℂ)⁻¹ • Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap

theorem continuous_goeM {N : ℕ} {z : ℂ} (hz : 0 < z.im) : Continuous (goeM N z) := by
  have heq : goeM N z = goeNormalizedTraceCLM N ∘ goeRes N z := by
    ext g; simp [goeM, goeNormalizedTraceCLM]
  rw [heq]
  exact (goeNormalizedTraceCLM N).continuous.comp (continuous_goeRes hz)

theorem continuous_goeX {N : ℕ} {z : ℂ} (hz : 0 < z.im) : Continuous (goeX N z) :=
  Complex.continuous_im.comp (continuous_goeM hz)

private lemma gaussianEnsemble_one_update {N : ℕ} (g : Fin N × Fin N → ℝ) (p : Fin N × Fin N)
    (s : ℝ) :
    gaussianEnsemble 1 N (Function.update g p s) =
      gaussianEnsemble 1 N (Function.update g p 0) +
        (s * goeScale1 N p) • Matrix.symmElementary p.1 p.2 := by
  rw [gaussianEnsemble_one_eq_sum_symmElementary, gaussianEnsemble_one_eq_sum_symmElementary]
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ p),
    ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ p)]
  have hrest :
      ∑ q ∈ Finset.univ.erase p,
        (goeScale1 N q * Function.update g p s q) • Matrix.symmElementary q.1 q.2 =
      ∑ q ∈ Finset.univ.erase p,
        (goeScale1 N q * Function.update g p 0 q) • Matrix.symmElementary q.1 q.2 := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hq),
      Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [hrest, Function.update_self, Function.update_self, mul_zero, zero_smul, add_zero, mul_comm]

theorem hasDerivAt_goeRes_update {N : ℕ} {z : ℂ} (hz : z.im ≠ 0)
    (g : Fin N × Fin N → ℝ) (p : Fin N × Fin N) (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ goeRes N z (Function.update g p s))
      (-(goeScale1 N p • (goeRes N z (Function.update g p y) *
        Matrix.symmElementary p.1 p.2 * goeRes N z (Function.update g p y)))) y := by
  let A₀ := gaussianEnsemble 1 N (Function.update g p 0)
  let B := Matrix.symmElementary p.1 p.2
  have hA₀ : A₀.IsHermitian := isHermitian_gaussianEnsemble 1 N _
  have hB : B.IsHermitian := Matrix.isHermitian_symmElementary p.1 p.2
  have hp : HasDerivAt (Matrix.perturbedResolvent A₀ B z)
      (-(Matrix.perturbedResolvent A₀ B z (y * goeScale1 N p) * B *
        Matrix.perturbedResolvent A₀ B z (y * goeScale1 N p))) (y * goeScale1 N p) :=
    Matrix.hasDerivAt_perturbedResolvent hA₀ hB hz (y * goeScale1 N p)
  have hs : HasDerivAt (fun s : ℝ ↦ s * goeScale1 N p) (goeScale1 N p) y := by
    simpa using (hasDerivAt_id y).mul_const (goeScale1 N p)
  have hcomp := hp.hasFDerivAt.comp_hasDerivAt y hs
  have heq : (Matrix.perturbedResolvent A₀ B z ∘ fun s : ℝ ↦ s * goeScale1 N p) =
      fun s : ℝ ↦ goeRes N z (Function.update g p s) := by
    funext s
    rw [Function.comp_apply, Matrix.perturbedResolvent_def, goeRes, ← gaussianEnsemble_one_update]
  have hres_y : Matrix.perturbedResolvent A₀ B z (y * goeScale1 N p) =
      goeRes N z (Function.update g p y) := by
    rw [Matrix.perturbedResolvent_def, goeRes, ← gaussianEnsemble_one_update]
  rw [heq, hres_y] at hcomp
  refine hcomp.congr_deriv ?_
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_neg]
  rfl

theorem hasDerivAt_goeM_update {N : ℕ} {z : ℂ} (hz : z.im ≠ 0)
    (g : Fin N × Fin N → ℝ) (p : Fin N × Fin N) (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ goeM N z (Function.update g p s))
      (-(((goeScale1 N p : ℂ) * (N : ℂ)⁻¹) *
        (Matrix.symmElementary p.1 p.2 *
          (goeRes N z (Function.update g p y) * goeRes N z (Function.update g p y))).trace)) y := by
  have hcomp := (goeNormalizedTraceCLM N).hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_goeRes_update hz g p y)
  have heq : (goeNormalizedTraceCLM N ∘
        fun s : ℝ ↦ goeRes N z (Function.update g p s)) =
      fun s : ℝ ↦ goeM N z (Function.update g p s) := by
    funext s; simp [goeNormalizedTraceCLM, goeM]
  rw [heq] at hcomp
  refine hcomp.congr_deriv ?_
  simp only [goeNormalizedTraceCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply,
    Matrix.traceLinearMap_apply, Matrix.trace_neg, Matrix.trace_smul, Complex.real_smul,
    smul_eq_mul]
  have hcyc : (goeRes N z (Function.update g p y) * Matrix.symmElementary p.1 p.2 *
      goeRes N z (Function.update g p y)).trace =
      (Matrix.symmElementary p.1 p.2 *
        (goeRes N z (Function.update g p y) * goeRes N z (Function.update g p y))).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [hcyc]; ring

theorem hasDerivAt_goeX_update {N : ℕ} {z : ℂ} (hz : z.im ≠ 0)
    (g : Fin N × Fin N → ℝ) (p : Fin N × Fin N) (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ goeX N z (Function.update g p s))
      (-(goeScale1 N p * (N : ℝ)⁻¹ *
        (Matrix.symmElementary p.1 p.2 *
          (goeRes N z (Function.update g p y) * goeRes N z (Function.update g p y))).trace.im))
      y := by
  have hcomp := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_goeM_update hz g p y)
  refine hcomp.congr_deriv ?_
  simp only [Complex.imCLM_apply, Complex.neg_im]
  have hr : ((goeScale1 N p : ℂ) * (N : ℂ)⁻¹) = ((goeScale1 N p * (N : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hr, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

theorem hasDerivAt_inv_add_goeM_update {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im)
    (g : Fin N × Fin N → ℝ) (p : Fin N × Fin N) (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (z + goeM N z (Function.update g p s))⁻¹)
      (((goeScale1 N p : ℂ) * (N : ℂ)⁻¹) *
        (Matrix.symmElementary p.1 p.2 *
          (goeRes N z (Function.update g p y) * goeRes N z (Function.update g p y))).trace *
        (z + goeM N z (Function.update g p y))⁻¹ ^ 2) y := by
  have hsum : HasDerivAt (fun s : ℝ ↦ z + goeM N z (Function.update g p s))
      (-(((goeScale1 N p : ℂ) * (N : ℂ)⁻¹) *
        (Matrix.symmElementary p.1 p.2 *
          (goeRes N z (Function.update g p y) * goeRes N z (Function.update g p y))).trace)) y :=
    (hasDerivAt_goeM_update hz.ne' g p y).const_add z
  have hne : z + goeM N z (Function.update g p y) ≠ 0 := by
    intro h0
    have him0 := congrArg Complex.im h0
    have hpos : 0 < (z + goeM N z (Function.update g p y)).im := by
      change 0 < z.im + goeX N z (Function.update g p y)
      linarith [goeX_pos hN hz (Function.update g p y)]
    linarith [him0, Complex.zero_im]
  refine (hsum.inv hne).congr_deriv ?_
  rw [neg_neg, div_eq_mul_inv, ← inv_pow]

private def symmMulTraceCLM {N : ℕ} (p : Fin N × Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  ((Matrix.traceLinearMap (Fin N) ℝ ℂ).comp
    ((LinearMap.mulLeft ℂ (Matrix.symmElementary p.1 p.2)).restrictScalars ℝ)).toContinuousLinearMap

theorem hasDerivAt_trace_symm_mul_goeRes_update {N : ℕ} {z : ℂ} (hz : z.im ≠ 0)
    (g : Fin N × Fin N → ℝ) (p : Fin N × Fin N) (y : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (Matrix.symmElementary p.1 p.2 * goeRes N z (Function.update g p s)).trace)
      (-((goeScale1 N p : ℂ) *
        (Matrix.symmElementary p.1 p.2 * goeRes N z (Function.update g p y) *
          Matrix.symmElementary p.1 p.2 * goeRes N z (Function.update g p y)).trace)) y := by
  have hcomp :=
    (symmMulTraceCLM p).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_goeRes_update hz g p y)
  refine hcomp.congr_deriv ?_
  simp only [symmMulTraceCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearMap.coe_restrictScalars, LinearMap.mulLeft_apply, Matrix.traceLinearMap_apply,
    Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
    Matrix.mul_assoc]

/-- Test function `F_p(g)` used in Stein's Gaussian IBP for GOE bulk resolvent moments. -/
def goeIBPFn (N k : ℕ) (z : ℂ) (p : Fin N × Fin N) (g : Fin N × Fin N → ℝ) : ℂ :=
  ((goeScale1 N p : ℂ) * (N : ℂ)⁻¹) *
    (Matrix.symmElementary p.1 p.2 * goeRes N z g).trace *
    (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ)

/-- Coordinate derivative `∂_{g_p} goeIBPFn N k z p g`. -/
def goeIBPDeriv (N k : ℕ) (z : ℂ) (p : Fin N × Fin N) (g : Fin N × Fin N → ℝ) : ℂ :=
  -((goeScale1 N p ^ 2 : ℝ) : ℂ) * (N : ℂ)⁻¹ *
      (Matrix.symmElementary p.1 p.2 * goeRes N z g *
        Matrix.symmElementary p.1 p.2 * goeRes N z g).trace *
      (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) +
    ((goeScale1 N p ^ 2 : ℝ) : ℂ) * (N : ℂ)⁻¹ ^ 2 *
      (Matrix.symmElementary p.1 p.2 * goeRes N z g).trace *
      (Matrix.symmElementary p.1 p.2 * (goeRes N z g * goeRes N z g)).trace *
      (z + goeM N z g)⁻¹ ^ 2 * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) -
    ((goeScale1 N p ^ 2 : ℝ) : ℂ) * (N : ℂ)⁻¹ ^ 2 *
      (Matrix.symmElementary p.1 p.2 * goeRes N z g).trace *
      (((Matrix.symmElementary p.1 p.2 *
        (goeRes N z g * goeRes N z g)).trace.im : ℝ) : ℂ) *
      (z + goeM N z g)⁻¹ * ((cutoffPowDeriv k (goeX N z g) : ℝ) : ℂ)

theorem hasDerivAt_goeIBPFn_update {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ} (hz : 0 < z.im)
    (g : Fin N × Fin N → ℝ) (p : Fin N × Fin N) (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ goeIBPFn N k z p (Function.update g p s))
      (goeIBPDeriv N k z p (Function.update g p y)) y := by
  have hd1 := (hasDerivAt_const y ((goeScale1 N p : ℂ) * (N : ℂ)⁻¹)).mul
    (hasDerivAt_trace_symm_mul_goeRes_update hz.ne' g p y)
  have hd2 := hd1.mul (hasDerivAt_inv_add_goeM_update hN hz g p y)
  have hd_cut_real := (hasDerivAt_cutoffPow k (goeX N z (Function.update g p y))).comp y
    (hasDerivAt_goeX_update hz.ne' g p y)
  have hd_cut : HasDerivAt
      (fun s : ℝ ↦ ((cutoffPow k (goeX N z (Function.update g p s)) : ℝ) : ℂ))
      (((cutoffPowDeriv k (goeX N z (Function.update g p y)) *
        (-(goeScale1 N p * (N : ℝ)⁻¹ *
          (Matrix.symmElementary p.1 p.2 *
            (goeRes N z (Function.update g p y) * goeRes N z (Function.update g p y))).trace.im))
          : ℝ) : ℂ)) y := by
    refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd_cut_real).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, mul_comm]
  have hd3 := hd2.mul hd_cut
  have heq :
      ((((fun _ : ℝ ↦ (goeScale1 N p : ℂ) * (N : ℂ)⁻¹) *
            fun s ↦ (Matrix.symmElementary p.1 p.2 * goeRes N z (Function.update g p s)).trace) *
          fun s ↦ (z + goeM N z (Function.update g p s))⁻¹) *
        fun s ↦ ((cutoffPow k (goeX N z (Function.update g p s)) : ℝ) : ℂ)) =
      fun s ↦ goeIBPFn N k z p (Function.update g p s) := rfl
  rw [heq] at hd3
  refine hd3.congr_deriv ?_
  dsimp only [goeIBPDeriv, Pi.mul_apply]
  simp only [Matrix.mul_assoc]
  push_cast
  ring

private lemma norm_trace_le_mul_l2OpNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖A.trace‖ ≤ (N : ℝ) * ‖A‖ := by
  rw [Matrix.trace]
  calc ‖∑ i : Fin N, A i i‖
      ≤ ∑ i : Fin N, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, ‖A‖ := Finset.sum_le_sum fun i _ ↦ Matrix.norm_apply_le_l2_opNorm A i i
    _ = (N : ℝ) * ‖A‖ := by simp [Finset.sum_const]

private lemma measurable_smoothStepOneTwo : Measurable smoothStepOneTwo := by
  have heq : smoothStepOneTwo = fun x ↦
      if x ≤ 1 then 0 else if x < 2 then 3 * (x - 1) ^ 2 - 2 * (x - 1) ^ 3 else 1 := rfl
  rw [heq]
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_ measurable_const
  exact (((measurable_const.mul ((measurable_id.sub measurable_const).pow_const 2))).sub
    (measurable_const.mul ((measurable_id.sub measurable_const).pow_const 3)))

private lemma measurable_smoothStepOneTwoDeriv : Measurable smoothStepOneTwoDeriv := by
  have heq : smoothStepOneTwoDeriv = fun x ↦
      if x ≤ 1 then 0 else if x < 2 then 6 * (x - 1) * (2 - x) else 0 := rfl
  rw [heq]
  refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_ measurable_const
  exact (measurable_const.mul (measurable_id.sub measurable_const)).mul
    (measurable_const.sub measurable_id)

private lemma measurable_cutoffPow (k : ℕ) : Measurable (cutoffPow k) :=
  measurable_smoothStepOneTwo.mul (measurable_id.pow_const k)

private lemma measurable_cutoffPowDeriv (k : ℕ) : Measurable (cutoffPowDeriv k) := by
  by_cases hk : k = 0
  · subst hk
    have heq : cutoffPowDeriv 0 = fun x ↦ smoothStepOneTwoDeriv x * x ^ 0 + 0 := by
      ext x; simp [cutoffPowDeriv_def]
    rw [heq]
    exact (measurable_smoothStepOneTwoDeriv.mul (measurable_id.pow_const 0)).add measurable_const
  · have heq : cutoffPowDeriv k = fun x ↦
        smoothStepOneTwoDeriv x * x ^ k +
          smoothStepOneTwo x * ((k : ℝ) * x ^ (k - 1)) := by
      ext x; simp [cutoffPowDeriv_def, hk]
    rw [heq]
    exact (measurable_smoothStepOneTwoDeriv.mul (measurable_id.pow_const k)).add
      (measurable_smoothStepOneTwo.mul (measurable_const.mul (measurable_id.pow_const (k - 1))))

private lemma integrable_abs_eval_gaussianMatrixMeasure {N : ℕ} (p : Fin N × Fin N) :
    Integrable (fun g : Fin N × Fin N → ℝ ↦ |g p|) (gaussianMatrixMeasure N) := by
  have hlaw : HasLaw (fun g : Fin N × Fin N → ℝ ↦ g p) (gaussianReal 0 1)
      (gaussianMatrixMeasure N) := hasLaw_eval_gaussianMatrixMeasure N p
  have hexp1 : Integrable (fun x : ℝ ↦ Real.exp x) (gaussianReal 0 1) := by
    simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1
  have hexp2 : Integrable (fun x : ℝ ↦ Real.exp (-x)) (gaussianReal 0 1) := by
    simpa [neg_mul, one_mul] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-1)
  have hid : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) := by
    refine Integrable.mono' (hexp1.add hexp2) (continuous_abs.measurable.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg x)]
    change |x| ≤ Real.exp x + Real.exp (-x)
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]
      linarith [Real.add_one_le_exp (-x), Real.exp_pos x]
  have hmap : Integrable (fun x : ℝ ↦ |x|)
      ((gaussianMatrixMeasure N).map (fun g : Fin N × Fin N → ℝ ↦ g p)) := by
    rwa [hlaw.map_eq]
  exact (integrable_map_measure continuous_abs.measurable.aestronglyMeasurable
    (measurable_pi_apply p).aemeasurable).mp hmap

private lemma norm_goeIBPFn_le {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ} (hz : 0 < z.im)
    (p : Fin N × Fin N) (g : Fin N × Fin N → ℝ) :
    ‖goeIBPFn N k z p g‖ ≤
      (|goeScale1 N p| * (N : ℝ)⁻¹) * ((N : ℝ) * (‖Matrix.symmElementary p.1 p.2‖ * z.im⁻¹)) *
        z.im⁻¹ * (z.im⁻¹) ^ k := by
  rw [goeIBPFn, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, norm_inv, Complex.norm_natCast]
  have htr : ‖(Matrix.symmElementary p.1 p.2 * goeRes N z g).trace‖ ≤
      (N : ℝ) * (‖Matrix.symmElementary p.1 p.2‖ * z.im⁻¹) :=
    (norm_trace_le_mul_l2OpNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_goeRes_le hz g) (norm_nonneg _)))
      (Nat.cast_nonneg N))
  have hm : ‖(z + goeM N z g)⁻¹‖ ≤ z.im⁻¹ := norm_inv_add_goeM_le_inv_im hN hz g
  have hcut : |cutoffPow k (goeX N z g)| ≤ (z.im⁻¹) ^ k := by
    rw [abs_of_nonneg (cutoffPow_nonneg (goeX_pos hN hz g).le)]
    exact (cutoffPow_le_pow (goeX_pos hN hz g).le).trans
      (pow_le_pow_left₀ (goeX_pos hN hz g).le (goeX_le_inv_im hN hz g) k)
  gcongr

private lemma integrable_goeIBPFn_mul {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ} (hz : 0 < z.im)
    (p : Fin N × Fin N) :
    Integrable (fun g ↦ (g p : ℂ) * goeIBPFn N k z p g) (gaussianMatrixMeasure N) := by
  have hmeas_tr : Measurable fun g ↦ (Matrix.symmElementary p.1 p.2 * goeRes N z g).trace := by
    have hclm := (symmMulTraceCLM p).continuous.measurable
    exact hclm.comp (continuous_goeRes hz).measurable
  have hmeas_m : Measurable fun g ↦ (z + goeM N z g)⁻¹ :=
    (measurable_const.add (continuous_goeM hz).measurable).inv
  have hmeas_cut : Measurable fun g ↦ ((cutoffPow k (goeX N z g) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_cutoffPow k).comp (continuous_goeX hz).measurable)
  have hmeas_fn : Measurable (goeIBPFn N k z p) :=
    ((measurable_const.mul hmeas_tr).mul hmeas_m).mul hmeas_cut
  have hmeas_full : Measurable fun g ↦ (g p : ℂ) * goeIBPFn N k z p g :=
    (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply p)).mul hmeas_fn
  set C := (|goeScale1 N p| * (N : ℝ)⁻¹) *
    ((N : ℝ) * (‖Matrix.symmElementary p.1 p.2‖ * z.im⁻¹)) * z.im⁻¹ * (z.im⁻¹) ^ k
  refine Integrable.mono' ((integrable_abs_eval_gaussianMatrixMeasure p).const_mul C)
    hmeas_full.aestronglyMeasurable (ae_of_all _ fun g ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm C |g p|]
  exact mul_le_mul_of_nonneg_left (norm_goeIBPFn_le hN k hz p g) (abs_nonneg _)

private lemma integrable_goeIBPDeriv {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ} (hz : 0 < z.im)
    (p : Fin N × Fin N) :
    Integrable (goeIBPDeriv N k z p) (gaussianMatrixMeasure N) := by
  have hmeas_res : Measurable (goeRes N z) := (continuous_goeRes hz).measurable
  have hmeas_tr1 : Measurable fun g ↦ (Matrix.symmElementary p.1 p.2 * goeRes N z g).trace :=
    (symmMulTraceCLM p).continuous.measurable.comp hmeas_res
  have hmeas_sq : Measurable fun g ↦ goeRes N z g * goeRes N z g := hmeas_res.mul hmeas_res
  have hmeas_tr2 : Measurable fun g ↦
      (Matrix.symmElementary p.1 p.2 * (goeRes N z g * goeRes N z g)).trace :=
    (symmMulTraceCLM p).continuous.measurable.comp hmeas_sq
  have hmeas_tr4 : Measurable fun g ↦
      (Matrix.symmElementary p.1 p.2 * goeRes N z g *
        Matrix.symmElementary p.1 p.2 * goeRes N z g).trace := by
    have h4 : Measurable fun g ↦
        Matrix.symmElementary p.1 p.2 * goeRes N z g *
          Matrix.symmElementary p.1 p.2 * goeRes N z g :=
      (((measurable_const.mul hmeas_res).mul measurable_const).mul hmeas_res)
    exact ((Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap.continuous.measurable).comp
      h4
  have hmeas_m : Measurable fun g ↦ (z + goeM N z g)⁻¹ :=
    (measurable_const.add (continuous_goeM hz).measurable).inv
  have hmeas_cut : Measurable fun g ↦ ((cutoffPow k (goeX N z g) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_cutoffPow k).comp (continuous_goeX hz).measurable)
  have hmeas_dcut : Measurable fun g ↦ ((cutoffPowDeriv k (goeX N z g) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_cutoffPowDeriv k).comp (continuous_goeX hz).measurable)
  have hmeas_full : Measurable (goeIBPDeriv N k z p) :=
    (((((measurable_const.mul hmeas_tr4).mul hmeas_m).mul hmeas_cut).add
      ((((((measurable_const.mul hmeas_tr1).mul hmeas_tr2).mul
        (hmeas_m.pow_const 2))).mul hmeas_cut))).sub
      ((((((measurable_const.mul hmeas_tr1).mul
        (Complex.continuous_ofReal.measurable.comp
          (Complex.continuous_im.measurable.comp hmeas_tr2))).mul hmeas_m)).mul hmeas_dcut)))
  let E := Matrix.symmElementary p.1 p.2
  set C1 := (goeScale1 N p ^ 2 * (N : ℝ)⁻¹) *
    ((N : ℝ) * (‖E‖ * z.im⁻¹ * ‖E‖ * z.im⁻¹)) * z.im⁻¹ * (z.im⁻¹) ^ k
  set C2 := (goeScale1 N p ^ 2 * (N : ℝ)⁻¹ ^ 2) *
    ((N : ℝ) * (‖E‖ * z.im⁻¹)) * ((N : ℝ) * (‖E‖ * (z.im⁻¹ * z.im⁻¹))) *
    (z.im⁻¹) ^ 2 * (z.im⁻¹) ^ k
  set C3 := (goeScale1 N p ^ 2 * (N : ℝ)⁻¹ ^ 2) *
    ((N : ℝ) * (‖E‖ * z.im⁻¹)) * ((N : ℝ) * (‖E‖ * (z.im⁻¹ * z.im⁻¹))) *
    z.im⁻¹ * (2 ^ (k + 1) + (k : ℝ) * (z.im⁻¹) ^ (k - 1))
  refine Integrable.of_bound hmeas_full.aestronglyMeasurable (C1 + C2 + C3) (ae_of_all _ fun g ↦ ?_)
  have htr1 : ‖(E * goeRes N z g).trace‖ ≤ (N : ℝ) * (‖E‖ * z.im⁻¹) :=
    (norm_trace_le_mul_l2OpNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_goeRes_le hz g) (norm_nonneg _)))
      (Nat.cast_nonneg N))
  have htr2 : ‖(E * (goeRes N z g * goeRes N z g)).trace‖ ≤
      (N : ℝ) * (‖E‖ * (z.im⁻¹ * z.im⁻¹)) :=
    (norm_trace_le_mul_l2OpNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_mul_le _ _).trans (mul_le_mul (norm_goeRes_le hz g) (norm_goeRes_le hz g)
          (norm_nonneg _) (by positivity))) (norm_nonneg _)))
      (Nat.cast_nonneg N))
  have htr4 : ‖(E * goeRes N z g * E * goeRes N z g).trace‖ ≤
      (N : ℝ) * (‖E‖ * z.im⁻¹ * ‖E‖ * z.im⁻¹) :=
    (norm_trace_le_mul_l2OpNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_goeRes_le hz g)
            (norm_nonneg _)))
          le_rfl (norm_nonneg _) (by positivity)))
        (norm_goeRes_le hz g) (norm_nonneg _) (by positivity)))
      (Nat.cast_nonneg N))
  have hm : ‖(z + goeM N z g)⁻¹‖ ≤ z.im⁻¹ := norm_inv_add_goeM_le_inv_im hN hz g
  have hcut : ‖((cutoffPow k (goeX N z g) : ℝ) : ℂ)‖ ≤ (z.im⁻¹) ^ k := by
    rw [Complex.norm_real, Real.norm_of_nonneg (cutoffPow_nonneg (goeX_pos hN hz g).le)]
    exact (cutoffPow_le_pow (goeX_pos hN hz g).le).trans
      (pow_le_pow_left₀ (goeX_pos hN hz g).le (goeX_le_inv_im hN hz g) k)
  have hdcut : ‖((cutoffPowDeriv k (goeX N z g) : ℝ) : ℂ)‖ ≤
      2 ^ (k + 1) + (k : ℝ) * (z.im⁻¹) ^ (k - 1) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (abs_cutoffPowDeriv_le (goeX_pos hN hz g).le).trans ?_
    gcongr
    · exact (goeX_pos hN hz g).le
    · exact goeX_le_inv_im hN hz g
  have him_tr2 : ‖(((E * (goeRes N z g * goeRes N z g)).trace.im : ℝ) : ℂ)‖ ≤
      (N : ℝ) * (‖E‖ * (z.im⁻¹ * z.im⁻¹)) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans htr2
  have hsc1 : ‖-((goeScale1 N p ^ 2 : ℝ) : ℂ)‖ = goeScale1 N p ^ 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hsc2 : ‖((goeScale1 N p ^ 2 : ℝ) : ℂ)‖ = goeScale1 N p ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hN1 : ‖(N : ℂ)⁻¹‖ = (N : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
  dsimp only [goeIBPDeriv]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, hsc1, hN1]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left htr4 (by positivity))
      hm (norm_nonneg _) (by positivity)) hcut (norm_nonneg _) (by positivity)
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hsc2, norm_pow, hN1, norm_pow]
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left htr1 (by positivity))
      htr2 (norm_nonneg _) (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) hm 2) (by positivity) (by positivity))
      hcut (norm_nonneg _) (by positivity)
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hsc2, norm_pow, hN1]
    exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left htr1 (by positivity))
      him_tr2 (norm_nonneg _) (by positivity)) hm (norm_nonneg _) (by positivity))
      hdcut (norm_nonneg _) (by positivity)

private lemma sum_goeIBPFn_mul {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ} (hz : z.im ≠ 0)
    (g : Fin N × Fin N → ℝ) :
    ∑ p : Fin N × Fin N, (g p : ℂ) * goeIBPFn N k z p g =
      (1 + z * goeM N z g) * (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) := by
  have hsum :
      ∑ p : Fin N × Fin N, (g p : ℂ) * goeIBPFn N k z p g =
        ((N : ℂ)⁻¹ * (∑ p : Fin N × Fin N,
          ((goeScale1 N p * g p) • Matrix.symmElementary p.1 p.2) * goeRes N z g).trace) *
          (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) := by
    rw [Matrix.trace_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [goeIBPFn, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul]
    push_cast
    ring
  rw [hsum, ← Finset.sum_mul, ← gaussianEnsemble_one_eq_sum_symmElementary]
  have hres_id : gaussianEnsemble 1 N g * goeRes N z g = 1 + z • goeRes N z g := by
    have hA := isHermitian_gaussianEnsemble 1 N g
    obtain ⟨u, hu⟩ := hA.isUnit_sub_smul_one_of_im_ne_zero hz
    have hinv : (gaussianEnsemble 1 N g - z • 1) * goeRes N z g = 1 := by
      rw [goeRes, Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit u]
      exact Units.mul_inv u
    calc gaussianEnsemble 1 N g * goeRes N z g
        = (gaussianEnsemble 1 N g - z • 1) * goeRes N z g + z • goeRes N z g := by
          rw [sub_mul, smul_mul_assoc, one_mul, sub_add_cancel]
      _ = 1 + z • goeRes N z g := by rw [hinv]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [hres_id, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul,
    smul_eq_mul, mul_add, inv_mul_cancel₀ hN0, mul_left_comm (N : ℂ)⁻¹ z, ← goeM]

private lemma sum_goeIBPDeriv {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ} (_hz : z.im ≠ 0)
    (g : Fin N × Fin N → ℝ) :
    ∑ p : Fin N × Fin N, goeIBPDeriv N k z p g =
      -(goeM N z g ^ 2 + (N : ℂ)⁻¹ ^ 2 * (goeRes N z g * goeRes N z g).trace) *
          (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) +
        2 * (N : ℂ)⁻¹ ^ 3 * (goeRes N z g * goeRes N z g * goeRes N z g).trace *
          (z + goeM N z g)⁻¹ ^ 2 * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) -
        (Complex.I * (N : ℂ) ^ 3)⁻¹ *
          ((goeRes N z g * goeRes N z g * goeRes N z g).trace -
            (goeRes N z g * (goeRes N z g)ᴴ * (goeRes N z g)ᴴ).trace) *
          (z + goeM N z g)⁻¹ * ((cutoffPowDeriv k (goeX N z g) : ℝ) : ℂ) := by
  have hGt := goeRes_transpose z g
  have hGsq_t : (goeRes N z g * goeRes N z g)ᵀ = goeRes N z g * goeRes N z g := by
    rw [Matrix.transpose_mul, hGt]
  have hGcsq_t : ((goeRes N z g)ᴴ * (goeRes N z g)ᴴ)ᵀ = (goeRes N z g)ᴴ * (goeRes N z g)ᴴ := by
    rw [Matrix.transpose_mul, goeRes_conjTranspose_transpose]
  have hsplit : ∑ p : Fin N × Fin N, goeIBPDeriv N k z p g =
      (∑ p : Fin N × Fin N, -((goeScale1 N p ^ 2 : ℝ) : ℂ) * (N : ℂ)⁻¹ *
        (Matrix.symmElementary p.1 p.2 * goeRes N z g *
          Matrix.symmElementary p.1 p.2 * goeRes N z g).trace *
        (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ)) +
      (∑ p : Fin N × Fin N, ((goeScale1 N p ^ 2 : ℝ) : ℂ) * (N : ℂ)⁻¹ ^ 2 *
        (Matrix.symmElementary p.1 p.2 * goeRes N z g).trace *
        (Matrix.symmElementary p.1 p.2 * (goeRes N z g * goeRes N z g)).trace *
        (z + goeM N z g)⁻¹ ^ 2 * ((cutoffPow k (goeX N z g) : ℝ) : ℂ)) -
      (∑ p : Fin N × Fin N, ((goeScale1 N p ^ 2 : ℝ) : ℂ) * (N : ℂ)⁻¹ ^ 2 *
        (Matrix.symmElementary p.1 p.2 * goeRes N z g).trace *
        (((Matrix.symmElementary p.1 p.2 *
          (goeRes N z g * goeRes N z g)).trace.im : ℝ) : ℂ) *
        (z + goeM N z g)⁻¹ * ((cutoffPowDeriv k (goeX N z g) : ℝ) : ℂ)) := by
    simp only [goeIBPDeriv, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hS1 : (∑ p : Fin N × Fin N, -((goeScale1 N p ^ 2 : ℝ) : ℂ) * (N : ℂ)⁻¹ *
        (Matrix.symmElementary p.1 p.2 * goeRes N z g *
          Matrix.symmElementary p.1 p.2 * goeRes N z g).trace *
        (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ)) =
      -(goeM N z g ^ 2 + (N : ℂ)⁻¹ ^ 2 * (goeRes N z g * goeRes N z g).trace) *
        (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) := by
    have hfac : (∑ p : Fin N × Fin N, -((goeScale1 N p ^ 2 : ℝ) : ℂ) * (N : ℂ)⁻¹ *
          (Matrix.symmElementary p.1 p.2 * goeRes N z g *
            Matrix.symmElementary p.1 p.2 * goeRes N z g).trace *
          (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ)) =
        -(N : ℂ)⁻¹ * (∑ p : Fin N × Fin N, ((goeScale1 N p ^ 2 : ℝ) : ℂ) *
          (Matrix.symmElementary p.1 p.2 * goeRes N z g *
            Matrix.symmElementary p.1 p.2 * goeRes N z g).trace) *
          (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hfac, sum_goeScale1_sq_trace_symmElementary_mul_mul hN hGt, goeM]
    ring
  have hS2 : (∑ p : Fin N × Fin N, ((goeScale1 N p ^ 2 : ℝ) : ℂ) * (N : ℂ)⁻¹ ^ 2 *
        (Matrix.symmElementary p.1 p.2 * goeRes N z g).trace *
        (Matrix.symmElementary p.1 p.2 * (goeRes N z g * goeRes N z g)).trace *
        (z + goeM N z g)⁻¹ ^ 2 * ((cutoffPow k (goeX N z g) : ℝ) : ℂ)) =
      2 * (N : ℂ)⁻¹ ^ 3 * (goeRes N z g * goeRes N z g * goeRes N z g).trace *
        (z + goeM N z g)⁻¹ ^ 2 * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) := by
    have hfac : (∑ p : Fin N × Fin N, ((goeScale1 N p ^ 2 : ℝ) : ℂ) * (N : ℂ)⁻¹ ^ 2 *
          (Matrix.symmElementary p.1 p.2 * goeRes N z g).trace *
          (Matrix.symmElementary p.1 p.2 * (goeRes N z g * goeRes N z g)).trace *
          (z + goeM N z g)⁻¹ ^ 2 * ((cutoffPow k (goeX N z g) : ℝ) : ℂ)) =
        (N : ℂ)⁻¹ ^ 2 * (∑ p : Fin N × Fin N, ((goeScale1 N p ^ 2 : ℝ) : ℂ) *
          (Matrix.symmElementary p.1 p.2 * goeRes N z g).trace *
          (Matrix.symmElementary p.1 p.2 * (goeRes N z g * goeRes N z g)).trace) *
          (z + goeM N z g)⁻¹ ^ 2 * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hfac, sum_goeScale1_sq_trace_symmElementary_mul_mul_trace hN hGt hGsq_t, Matrix.mul_assoc]
    ring
  have hS3 : (∑ p : Fin N × Fin N, ((goeScale1 N p ^ 2 : ℝ) : ℂ) * (N : ℂ)⁻¹ ^ 2 *
        (Matrix.symmElementary p.1 p.2 * goeRes N z g).trace *
        (((Matrix.symmElementary p.1 p.2 *
          (goeRes N z g * goeRes N z g)).trace.im : ℝ) : ℂ) *
        (z + goeM N z g)⁻¹ * ((cutoffPowDeriv k (goeX N z g) : ℝ) : ℂ)) =
      (Complex.I * (N : ℂ) ^ 3)⁻¹ *
        ((goeRes N z g * goeRes N z g * goeRes N z g).trace -
          (goeRes N z g * (goeRes N z g)ᴴ * (goeRes N z g)ᴴ).trace) *
        (z + goeM N z g)⁻¹ * ((cutoffPowDeriv k (goeX N z g) : ℝ) : ℂ) := by
    have him_eq (p : Fin N × Fin N) :
        (((Matrix.symmElementary p.1 p.2 *
          (goeRes N z g * goeRes N z g)).trace.im : ℝ) : ℂ) =
          (2 * Complex.I)⁻¹ *
            ((Matrix.symmElementary p.1 p.2 * (goeRes N z g * goeRes N z g)).trace -
             (Matrix.symmElementary p.1 p.2 *
               ((goeRes N z g)ᴴ * (goeRes N z g)ᴴ)).trace) := by
      have hconj : star (Matrix.symmElementary p.1 p.2 * (goeRes N z g * goeRes N z g)).trace =
          (Matrix.symmElementary p.1 p.2 * ((goeRes N z g)ᴴ * (goeRes N z g)ᴴ)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          (Matrix.isHermitian_symmElementary p.1 p.2).eq, Matrix.trace_mul_comm]
      rw [← hconj]
      apply Complex.ext
      · simp [Complex.inv_re, Complex.inv_im]
        ring
      · simp [Complex.inv_re, Complex.inv_im]
    simp_rw [him_eq]
    have hfac :
        (∑ p : Fin N × Fin N, ((goeScale1 N p ^ 2 : ℝ) : ℂ) * (N : ℂ)⁻¹ ^ 2 *
          (Matrix.symmElementary p.1 p.2 * goeRes N z g).trace *
          ((2 * Complex.I)⁻¹ *
            ((Matrix.symmElementary p.1 p.2 * (goeRes N z g * goeRes N z g)).trace -
             (Matrix.symmElementary p.1 p.2 *
               ((goeRes N z g)ᴴ * (goeRes N z g)ᴴ)).trace)) *
          (z + goeM N z g)⁻¹ * ((cutoffPowDeriv k (goeX N z g) : ℝ) : ℂ)) =
        (N : ℂ)⁻¹ ^ 2 * (2 * Complex.I)⁻¹ *
          ((∑ p : Fin N × Fin N, ((goeScale1 N p ^ 2 : ℝ) : ℂ) *
            (Matrix.symmElementary p.1 p.2 * goeRes N z g).trace *
            (Matrix.symmElementary p.1 p.2 * (goeRes N z g * goeRes N z g)).trace) -
           (∑ p : Fin N × Fin N, ((goeScale1 N p ^ 2 : ℝ) : ℂ) *
            (Matrix.symmElementary p.1 p.2 * goeRes N z g).trace *
            (Matrix.symmElementary p.1 p.2 * ((goeRes N z g)ᴴ * (goeRes N z g)ᴴ)).trace)) *
          (z + goeM N z g)⁻¹ * ((cutoffPowDeriv k (goeX N z g) : ℝ) : ℂ) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hfac, sum_goeScale1_sq_trace_symmElementary_mul_mul_trace hN hGt hGsq_t,
      sum_goeScale1_sq_trace_symmElementary_mul_mul_trace hN hGt hGcsq_t, Matrix.mul_assoc,
      Matrix.mul_assoc]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hN0, Complex.I_ne_zero]
  rw [hsplit, hS1, hS2, hS3]

private def goeWardErr (N k : ℕ) (z : ℂ) (g : Fin N × Fin N → ℝ) : ℂ :=
  -(N : ℂ)⁻¹ ^ 2 * (goeRes N z g * goeRes N z g).trace *
      (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) +
    2 * (N : ℂ)⁻¹ ^ 3 * (goeRes N z g * goeRes N z g * goeRes N z g).trace *
      (z + goeM N z g)⁻¹ ^ 2 * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) -
    (Complex.I * (N : ℂ) ^ 3)⁻¹ *
      ((goeRes N z g * goeRes N z g * goeRes N z g).trace -
        (goeRes N z g * (goeRes N z g)ᴴ * (goeRes N z g)ᴴ).trace) *
      (z + goeM N z g)⁻¹ * ((cutoffPowDeriv k (goeX N z g) : ℝ) : ℂ)

private lemma norm_goeM_le_inv_im {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im)
    (g : Fin N × Fin N → ℝ) : ‖goeM N z g‖ ≤ z.im⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [goeM, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖(goeRes N z g).trace‖
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ‖goeRes N z g‖) :=
        mul_le_mul_of_nonneg_left (norm_trace_le_mul_l2OpNorm _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * z.im⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_goeRes_le hz g) (Nat.cast_nonneg N)) (by positivity)
    _ = z.im⁻¹ := by field_simp [hNpos.ne']

private lemma measurable_inv_add_goeM {N : ℕ} {z : ℂ} (hz : 0 < z.im) :
    Measurable fun g ↦ (z + goeM N z g)⁻¹ :=
  (measurable_const.add (continuous_goeM hz).measurable).inv

private lemma measurable_cutoffPow_goeX {N : ℕ} (k : ℕ) {z : ℂ} (hz : 0 < z.im) :
    Measurable fun g ↦ ((cutoffPow k (goeX N z g) : ℝ) : ℂ) :=
  Complex.continuous_ofReal.measurable.comp
    ((measurable_cutoffPow k).comp (continuous_goeX hz).measurable)

private lemma norm_cutoffPow_goeX_le {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ} (hz : 0 < z.im)
    (g : Fin N × Fin N → ℝ) :
    ‖((cutoffPow k (goeX N z g) : ℝ) : ℂ)‖ ≤ (z.im⁻¹) ^ k := by
  rw [Complex.norm_real, Real.norm_of_nonneg (cutoffPow_nonneg (goeX_pos hN hz g).le)]
  exact (cutoffPow_le_pow (goeX_pos hN hz g).le).trans
    (pow_le_pow_left₀ (goeX_pos hN hz g).le (goeX_le_inv_im hN hz g) k)

private lemma integrable_goeX_pow {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) (p : ℕ) :
    Integrable (fun g ↦ goeX N z g ^ p) (gaussianMatrixMeasure N) :=
  Integrable.of_bound ((continuous_goeX hz).measurable.pow_const _).aestronglyMeasurable
    ((z.im⁻¹) ^ p) (ae_of_all _ fun g ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (goeX_pos hN hz g).le _)]
      exact pow_le_pow_left₀ (goeX_pos hN hz g).le (goeX_le_inv_im hN hz g) _)

private lemma integrable_goeM_mul_cutoffPow {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ}
    (hz : 0 < z.im) :
    Integrable (fun g ↦ (goeM N z g + (z + goeM N z g)⁻¹) * ((cutoffPow k (goeX N z g) : ℝ) : ℂ))
      (gaussianMatrixMeasure N) := by
  refine Integrable.of_bound (((continuous_goeM hz).measurable.add
    (measurable_inv_add_goeM hz)).mul (measurable_cutoffPow_goeX k hz)).aestronglyMeasurable
    ((z.im⁻¹ + z.im⁻¹) * (z.im⁻¹) ^ k) (ae_of_all _ fun g ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul ((norm_add_le _ _).trans (add_le_add (norm_goeM_le_inv_im hN hz g)
    (norm_inv_add_goeM_le_inv_im hN hz g))) (norm_cutoffPow_goeX_le hN k hz g)
    (norm_nonneg _) (by positivity)

private lemma integrable_goeM_sq_mul_inv_cutoffPow {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ}
    (hz : 0 < z.im) :
    Integrable
      (fun g ↦ goeM N z g ^ 2 * (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ))
      (gaussianMatrixMeasure N) := by
  refine Integrable.of_bound ((((continuous_goeM hz).measurable.pow_const 2).mul
    (measurable_inv_add_goeM hz)).mul (measurable_cutoffPow_goeX k hz)).aestronglyMeasurable
    ((z.im⁻¹) ^ 2 * z.im⁻¹ * (z.im⁻¹) ^ k) (ae_of_all _ fun g ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_goeM_le_inv_im hN hz g) 2)
    (norm_inv_add_goeM_le_inv_im hN hz g) (norm_nonneg _) (by positivity))
    (norm_cutoffPow_goeX_le hN k hz g) (norm_nonneg _) (by positivity)

private lemma integrable_finset_sum_c {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      funext a; exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_c {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      funext a; exact Finset.sum_insert hi
    rw [heq, integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_c s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_goeM_add_inv_mul_cutoffPow {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ}
    (hz : 0 < z.im) :
    ∫ g, (goeM N z g + (z + goeM N z g)⁻¹) * ((cutoffPow k (goeX N z g) : ℝ) : ℂ)
        ∂(gaussianMatrixMeasure N) =
      ∫ g, goeWardErr N k z g ∂(gaussianMatrixMeasure N) := by
  have hibp : ∀ p : Fin N × Fin N,
      ∫ g, (g p : ℂ) * goeIBPFn N k z p g ∂(gaussianMatrixMeasure N) =
        ∫ g, goeIBPDeriv N k z p g ∂(gaussianMatrixMeasure N) := fun p ↦
    integral_coord_mul_eq_integral_deriv_gaussianMatrixMeasure_complex p
      (hasDerivAt_goeIBPFn_update hN k hz · p)
      (integrable_goeIBPFn_mul hN k hz p) (integrable_goeIBPDeriv hN k hz p)
  have hsum_eq :
      ∑ p : Fin N × Fin N, ∫ g, (g p : ℂ) * goeIBPFn N k z p g ∂(gaussianMatrixMeasure N) =
        ∑ p : Fin N × Fin N, ∫ g, goeIBPDeriv N k z p g ∂(gaussianMatrixMeasure N) :=
    Finset.sum_congr rfl fun p _ ↦ hibp p
  rw [← integral_finset_sum_c _ fun p _ ↦ integrable_goeIBPFn_mul hN k hz p,
    ← integral_finset_sum_c _ fun p _ ↦ integrable_goeIBPDeriv hN k hz p] at hsum_eq
  have hL : (fun g ↦ ∑ p : Fin N × Fin N, (g p : ℂ) * goeIBPFn N k z p g) =
      fun g ↦ (goeM N z g + (z + goeM N z g)⁻¹) * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) -
        goeM N z g ^ 2 * (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) := by
    funext g
    rw [sum_goeIBPFn_mul hN k hz.ne' g]
    have hne : z + goeM N z g ≠ 0 := by
      intro h0
      have him0 := congrArg Complex.im h0
      have hpos : 0 < (z + goeM N z g).im := by
        change 0 < z.im + goeX N z g
        linarith [goeX_pos hN hz g]
      linarith [him0, Complex.zero_im]
    calc (1 + z * goeM N z g) * (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ)
        = (goeM N z g * (z + goeM N z g) + 1 - goeM N z g ^ 2) * (z + goeM N z g)⁻¹ *
            ((cutoffPow k (goeX N z g) : ℝ) : ℂ) := by
          congr 2; ring
      _ = (goeM N z g + (z + goeM N z g)⁻¹ - goeM N z g ^ 2 * (z + goeM N z g)⁻¹) *
            ((cutoffPow k (goeX N z g) : ℝ) : ℂ) := by
          congr 1; field_simp [hne]
      _ = (goeM N z g + (z + goeM N z g)⁻¹) * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) -
            goeM N z g ^ 2 * (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) := by
          ring
  have hR : (fun g ↦ ∑ p : Fin N × Fin N, goeIBPDeriv N k z p g) =
      fun g ↦ goeWardErr N k z g -
        goeM N z g ^ 2 * (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) := by
    funext g
    rw [sum_goeIBPDeriv hN k hz.ne' g, goeWardErr]
    ring
  rw [hL, hR] at hsum_eq
  have hint_m := integrable_goeM_mul_cutoffPow hN k hz
  have hint_sq := integrable_goeM_sq_mul_inv_cutoffPow hN k hz
  have hint_rhs_sub : Integrable (fun g ↦ goeWardErr N k z g -
        goeM N z g ^ 2 * (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ))
      (gaussianMatrixMeasure N) :=
    (integrable_finset_sum_c _ fun p _ ↦ integrable_goeIBPDeriv hN k hz p).congr
      (ae_of_all _ fun g ↦ congr_fun hR g)
  have hsum_fn : (fun g ↦ (goeWardErr N k z g -
        goeM N z g ^ 2 * (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ)) +
        goeM N z g ^ 2 * (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ)) =
      goeWardErr N k z := by
    funext g; ring
  have hint_err : Integrable (goeWardErr N k z) (gaussianMatrixMeasure N) :=
    hsum_fn ▸ hint_rhs_sub.add hint_sq
  rw [integral_sub hint_m hint_sq, integral_sub hint_err hint_sq] at hsum_eq
  exact sub_left_inj.mp hsum_eq

private lemma norm_goeWardErr_le {N : ℕ} (hN : 0 < N) (k : ℕ) {z : ℂ} (hz : 0 < z.im)
    (hNz : ((N : ℝ) * z.im)⁻¹ ≤ 1) (g : Fin N × Fin N → ℝ) :
    ‖goeWardErr N k z g‖ ≤ (2 ^ (k + 2) : ℝ) + (3 + 2 * (k : ℝ)) * goeX N z g ^ k := by
  have hx_pos := goeX_pos hN hz g
  rcases le_or_gt (goeX N z g) 1 with hx1 | hx1
  · rw [goeWardErr, cutoffPow_eq_zero_of_le_one hx1, cutoffPowDeriv_eq_zero_of_le_one hx1]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_zero, norm_zero]
    positivity
  · have hA := isHermitian_gaussianEnsemble 1 N g
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    set α : ℝ := ((N : ℝ) * z.im)⁻¹
    have hα_pos : 0 < α := by positivity
    have htr_im : (goeRes N z g).trace.im = (N : ℝ) * goeX N z g := by
      rw [goeX, goeM, Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.natCast_re,
        Complex.natCast_im, neg_zero, zero_div, zero_mul, add_zero, Complex.normSq_natCast]
      field_simp [hNpos.ne']
    have hinv_m : ‖(z + goeM N z g)⁻¹‖ ≤ (goeX N z g)⁻¹ := norm_inv_add_goeM_le hN hz g
    have hinv_m1 : ‖(z + goeM N z g)⁻¹‖ ≤ 1 := hinv_m.trans (inv_le_one_of_one_le₀ hx1.le)
    have hsq_tr : ‖(N : ℂ)⁻¹ ^ 2 * (goeRes N z g * goeRes N z g).trace‖ ≤ α * goeX N z g := by
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ ^ 2 * ‖(goeRes N z g * goeRes N z g).trace‖
          ≤ (N : ℝ)⁻¹ ^ 2 * ((goeRes N z g).trace.im / z.im) :=
            mul_le_mul_of_nonneg_left (norm_trace_inv_sq_le hA hz) (by positivity)
        _ = α * goeX N z g := by
            rw [htr_im]; dsimp only [α]; field_simp [hNpos.ne', hz.ne']
    have hcube_tr : ‖(N : ℂ)⁻¹ ^ 3 * (goeRes N z g * goeRes N z g * goeRes N z g).trace‖ ≤
        α ^ 2 * goeX N z g := by
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ ^ 3 * ‖(goeRes N z g * goeRes N z g * goeRes N z g).trace‖
          ≤ (N : ℝ)⁻¹ ^ 3 * ((goeRes N z g).trace.im / z.im ^ 2) :=
            mul_le_mul_of_nonneg_left (norm_trace_inv_cube_le hA hz) (by positivity)
        _ = α ^ 2 * goeX N z g := by
            rw [htr_im]; dsimp only [α]; field_simp [hNpos.ne', hz.ne']
    have hconj_tr :
        ‖(N : ℂ)⁻¹ ^ 3 * (goeRes N z g * (goeRes N z g)ᴴ * (goeRes N z g)ᴴ).trace‖ ≤
          α ^ 2 * goeX N z g := by
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ ^ 3 * ‖(goeRes N z g * (goeRes N z g)ᴴ * (goeRes N z g)ᴴ).trace‖
          ≤ (N : ℝ)⁻¹ ^ 3 * ((goeRes N z g).trace.im / z.im ^ 2) :=
            mul_le_mul_of_nonneg_left (norm_trace_inv_mul_conj_sq_le hA hz) (by positivity)
        _ = α ^ 2 * goeX N z g := by
            rw [htr_im]; dsimp only [α]; field_simp [hNpos.ne', hz.ne']
    have hcut : ‖((cutoffPow k (goeX N z g) : ℝ) : ℂ)‖ ≤ goeX N z g ^ k := by
      rw [Complex.norm_real, Real.norm_of_nonneg (cutoffPow_nonneg hx_pos.le)]
      exact cutoffPow_le_pow hx_pos.le
    have hdcut : ‖((cutoffPowDeriv k (goeX N z g) : ℝ) : ℂ)‖ ≤
        (2 : ℝ) ^ (k + 1) + (k : ℝ) * goeX N z g ^ k := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine (abs_cutoffPowDeriv_le hx_pos.le).trans ?_
      gcongr
      · exact hx1.le
      · exact Nat.sub_le k 1
    have hXinv : α * goeX N z g * ‖(z + goeM N z g)⁻¹‖ ≤ α := by
      calc α * goeX N z g * ‖(z + goeM N z g)⁻¹‖
          ≤ α * goeX N z g * (goeX N z g)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_m (by positivity)
        _ = α := by field_simp [hx_pos.ne']
    have ht1 : ‖-(N : ℂ)⁻¹ ^ 2 * (goeRes N z g * goeRes N z g).trace * (z + goeM N z g)⁻¹ *
          ((cutoffPow k (goeX N z g) : ℝ) : ℂ)‖ ≤ goeX N z g ^ k := by
      rw [norm_mul, norm_mul, show -(N : ℂ)⁻¹ ^ 2 * (goeRes N z g * goeRes N z g).trace =
        -((N : ℂ)⁻¹ ^ 2 * (goeRes N z g * goeRes N z g).trace) by ring, norm_neg]
      calc ‖(N : ℂ)⁻¹ ^ 2 * (goeRes N z g * goeRes N z g).trace‖ * ‖(z + goeM N z g)⁻¹‖ *
            ‖((cutoffPow k (goeX N z g) : ℝ) : ℂ)‖
          ≤ (α * goeX N z g * ‖(z + goeM N z g)⁻¹‖) * goeX N z g ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsq_tr (norm_nonneg _)) hcut (norm_nonneg _)
              (by positivity)
        _ ≤ α * goeX N z g ^ k := mul_le_mul_of_nonneg_right hXinv (pow_nonneg hx_pos.le k)
        _ ≤ 1 * goeX N z g ^ k := mul_le_mul_of_nonneg_right hNz (pow_nonneg hx_pos.le k)
        _ = goeX N z g ^ k := one_mul _
    have hα2 : α ^ 2 ≤ 1 := by nlinarith
    have ht2 : ‖2 * (N : ℂ)⁻¹ ^ 3 * (goeRes N z g * goeRes N z g * goeRes N z g).trace *
          (z + goeM N z g)⁻¹ ^ 2 * ((cutoffPow k (goeX N z g) : ℝ) : ℂ)‖ ≤
        2 * goeX N z g ^ k := by
      rw [norm_mul, norm_mul, norm_pow,
        show (2 : ℂ) * (N : ℂ)⁻¹ ^ 3 * (goeRes N z g * goeRes N z g * goeRes N z g).trace =
          2 * ((N : ℂ)⁻¹ ^ 3 * (goeRes N z g * goeRes N z g * goeRes N z g).trace) by ring,
        norm_mul, Complex.norm_ofNat]
      have hsq_m : ‖(z + goeM N z g)⁻¹‖ ^ 2 ≤ (goeX N z g)⁻¹ := by
        calc ‖(z + goeM N z g)⁻¹‖ ^ 2 = ‖(z + goeM N z g)⁻¹‖ * ‖(z + goeM N z g)⁻¹‖ := sq _
          _ ≤ 1 * (goeX N z g)⁻¹ := mul_le_mul hinv_m1 hinv_m (norm_nonneg _) zero_le_one
          _ = (goeX N z g)⁻¹ := one_mul _
      calc (2 : ℝ) * ‖(N : ℂ)⁻¹ ^ 3 * (goeRes N z g * goeRes N z g * goeRes N z g).trace‖ *
            ‖(z + goeM N z g)⁻¹‖ ^ 2 * ‖((cutoffPow k (goeX N z g) : ℝ) : ℂ)‖
          ≤ (2 * (α ^ 2 * goeX N z g) * (goeX N z g)⁻¹) * goeX N z g ^ k :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hcube_tr zero_le_two)
              hsq_m (by positivity) (by positivity)) hcut (norm_nonneg _) (by positivity)
        _ = 2 * α ^ 2 * goeX N z g ^ k := by field_simp [hx_pos.ne']
        _ ≤ 2 * 1 * goeX N z g ^ k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα2 zero_le_two)
              (pow_nonneg hx_pos.le k)
        _ = 2 * goeX N z g ^ k := by ring
    have ht3 : ‖(Complex.I * (N : ℂ) ^ 3)⁻¹ *
          ((goeRes N z g * goeRes N z g * goeRes N z g).trace -
            (goeRes N z g * (goeRes N z g)ᴴ * (goeRes N z g)ᴴ).trace) *
          (z + goeM N z g)⁻¹ * ((cutoffPowDeriv k (goeX N z g) : ℝ) : ℂ)‖ ≤
        (2 : ℝ) ^ (k + 2) + 2 * (k : ℝ) * goeX N z g ^ k := by
      have hdiff : ‖(Complex.I * (N : ℂ) ^ 3)⁻¹ *
          ((goeRes N z g * goeRes N z g * goeRes N z g).trace -
            (goeRes N z g * (goeRes N z g)ᴴ * (goeRes N z g)ᴴ).trace)‖ ≤
          2 * α ^ 2 * goeX N z g := by
        have heq : (Complex.I * (N : ℂ) ^ 3)⁻¹ *
              ((goeRes N z g * goeRes N z g * goeRes N z g).trace -
                (goeRes N z g * (goeRes N z g)ᴴ * (goeRes N z g)ᴴ).trace) =
            (-Complex.I) * ((N : ℂ)⁻¹ ^ 3 * (goeRes N z g * goeRes N z g * goeRes N z g).trace -
              (N : ℂ)⁻¹ ^ 3 * (goeRes N z g * (goeRes N z g)ᴴ * (goeRes N z g)ᴴ).trace) := by
          have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          field_simp [hN0, Complex.I_ne_zero]
          simp [Complex.I_sq]
        rw [heq, norm_mul, norm_neg, Complex.norm_I, one_mul]
        exact (norm_sub_le _ _).trans (by linarith [hcube_tr, hconj_tr])
      rw [norm_mul, norm_mul]
      calc ‖(Complex.I * (N : ℂ) ^ 3)⁻¹ *
              ((goeRes N z g * goeRes N z g * goeRes N z g).trace -
                (goeRes N z g * (goeRes N z g)ᴴ * (goeRes N z g)ᴴ).trace)‖ *
            ‖(z + goeM N z g)⁻¹‖ * ‖((cutoffPowDeriv k (goeX N z g) : ℝ) : ℂ)‖
          ≤ ((2 * α ^ 2 * goeX N z g) * (goeX N z g)⁻¹) *
              ((2 : ℝ) ^ (k + 1) + (k : ℝ) * goeX N z g ^ k) :=
            mul_le_mul (mul_le_mul hdiff hinv_m (norm_nonneg _) (by positivity)) hdcut
              (norm_nonneg _) (by positivity)
        _ = 2 * α ^ 2 * ((2 : ℝ) ^ (k + 1) + (k : ℝ) * goeX N z g ^ k) := by
            field_simp [hx_pos.ne']
        _ ≤ 2 * 1 * ((2 : ℝ) ^ (k + 1) + (k : ℝ) * goeX N z g ^ k) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα2 zero_le_two) (by positivity)
        _ = (2 : ℝ) ^ (k + 2) + 2 * (k : ℝ) * goeX N z g ^ k := by
            rw [pow_succ' 2 (k + 1)]; ring
    dsimp only [goeWardErr]
    refine (norm_sub_le _ _).trans ?_
    calc ‖_ + _‖ + ‖_‖
        ≤ (goeX N z g ^ k + 2 * goeX N z g ^ k) +
            ((2 : ℝ) ^ (k + 2) + 2 * (k : ℝ) * goeX N z g ^ k) :=
          add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3
      _ = (2 : ℝ) ^ (k + 2) + (3 + 2 * (k : ℝ)) * goeX N z g ^ k := by ring

private lemma half_pow_succ_le_two_pow_add_im_mul_cutoffPow {N : ℕ} (hN : 0 < N) (k : ℕ)
    {z : ℂ} (hz : 0 < z.im) (g : Fin N × Fin N → ℝ) :
    (1 / 2 : ℝ) * goeX N z g ^ (k + 1) ≤
      (2 : ℝ) ^ (k + 1) +
        (goeM N z g + (z + goeM N z g)⁻¹).im * cutoffPow k (goeX N z g) := by
  set X := goeX N z g
  have hX_pos : 0 < X := goeX_pos hN hz g
  have him_ge : X - X⁻¹ ≤ (goeM N z g + (z + goeM N z g)⁻¹).im := by
    have hab : |((z + goeM N z g)⁻¹).im| ≤ X⁻¹ :=
      (Complex.abs_im_le_norm _).trans (norm_inv_add_goeM_le hN hz g)
    rw [Complex.add_im]
    change X + ((z + goeM N z g)⁻¹).im ≥ X - X⁻¹
    linarith [(abs_le.mp hab).1]
  rcases le_or_gt X 1 with hX1 | hX1
  · rw [cutoffPow_eq_zero_of_le_one hX1, mul_zero, add_zero]
    have hpow : X ^ (k + 1) ≤ (1 : ℝ) := pow_le_one₀ hX_pos.le hX1
    have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    linarith
  · rcases lt_or_ge X 2 with hX2 | hX2
    · have him_pos : 0 < (goeM N z g + (z + goeM N z g)⁻¹).im := by
        have : 1 < X * X := by nlinarith
        have hlt : X⁻¹ < X := (inv_lt_iff_one_lt_mul₀ hX_pos).mpr this
        linarith
      have hmul_nn : 0 ≤ (goeM N z g + (z + goeM N z g)⁻¹).im * cutoffPow k X :=
        mul_nonneg him_pos.le (cutoffPow_nonneg hX_pos.le)
      have hpow : X ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_left₀ hX_pos.le hX2.le (k + 1)
      have hpow_nn : 0 ≤ X ^ (k + 1) := pow_nonneg hX_pos.le (k + 1)
      linarith
    · rw [cutoffPow_def, smoothStepOneTwo_eq_one_of_two_le hX2, one_mul]
      have hX_inv : X⁻¹ ≤ (1 / 2 : ℝ) * X := by
        have h1 : (2 : ℝ) * X⁻¹ ≤ 1 := by
          calc (2 : ℝ) * X⁻¹ ≤ X * X⁻¹ := mul_le_mul_of_nonneg_right hX2 (by positivity)
            _ = 1 := mul_inv_cancel₀ hX_pos.ne'
        linarith
      have hprod : (1 / 2 : ℝ) * X ^ (k + 1) ≤
          (goeM N z g + (z + goeM N z g)⁻¹).im * X ^ k := by
        calc (1 / 2 : ℝ) * X ^ (k + 1)
            = ((1 / 2 : ℝ) * X) * X ^ k := by rw [pow_succ']; ring
          _ ≤ (X - X⁻¹) * X ^ k :=
              mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hX_pos.le k)
          _ ≤ (goeM N z g + (z + goeM N z g)⁻¹).im * X ^ k :=
              mul_le_mul_of_nonneg_right him_ge (pow_nonneg hX_pos.le k)
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (k + 1)]

private theorem goeX_pow_moment_bound (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ) (_hN : 0 < N) (z : ℂ) (_hz : 0 < z.im),
      ((N : ℝ) * z.im)⁻¹ ≤ 1 →
      ∫ g, goeX N z g ^ k ∂(gaussianMatrixMeasure N) ≤ C := by
  induction k with
  | zero =>
    refine ⟨1, zero_lt_one, fun N _ z _ _ ↦ ?_⟩
    simp
  | succ k ih =>
    obtain ⟨C_k, hCk_pos, hCk⟩ := ih
    refine ⟨2 * ((2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 2) + (3 + 2 * (k : ℝ)) * C_k),
      by positivity, fun N hN z hz hNz ↦ ?_⟩
    have hint_succ : Integrable (fun g ↦ goeX N z g ^ (k + 1)) (gaussianMatrixMeasure N) :=
      integrable_goeX_pow hN hz (k + 1)
    have hint_k : Integrable (fun g ↦ goeX N z g ^ k) (gaussianMatrixMeasure N) :=
      integrable_goeX_pow hN hz k
    have hint_m : Integrable
        (fun g ↦ (goeM N z g + (z + goeM N z g)⁻¹) * ((cutoffPow k (goeX N z g) : ℝ) : ℂ))
        (gaussianMatrixMeasure N) := integrable_goeM_mul_cutoffPow hN k hz
    have hint_im : Integrable
        (fun g ↦ (goeM N z g + (z + goeM N z g)⁻¹).im * cutoffPow k (goeX N z g))
        (gaussianMatrixMeasure N) := by
      refine (Complex.imCLM.integrable_comp hint_m).congr (ae_of_all _ fun g ↦ ?_)
      simp [Complex.imCLM_apply, Complex.mul_im]
    have him_eq : ∫ g, (goeM N z g + (z + goeM N z g)⁻¹).im * cutoffPow k (goeX N z g)
          ∂(gaussianMatrixMeasure N) =
        (∫ g, goeWardErr N k z g ∂(gaussianMatrixMeasure N)).im := by
      have h1 : (fun g ↦ (goeM N z g + (z + goeM N z g)⁻¹).im * cutoffPow k (goeX N z g)) =
          fun g ↦ Complex.imCLM
            ((goeM N z g + (z + goeM N z g)⁻¹) * ((cutoffPow k (goeX N z g) : ℝ) : ℂ)) := by
        ext g; simp [Complex.imCLM_apply, Complex.mul_im]
      rw [h1, Complex.imCLM.integral_comp_comm hint_m, Complex.imCLM_apply,
        integral_goeM_add_inv_mul_cutoffPow hN k hz]
    have hint_err : Integrable (goeWardErr N k z) (gaussianMatrixMeasure N) := by
      have hmeas_res : Measurable (goeRes N z) := (continuous_goeRes hz).measurable
      have hmeas_m : Measurable (goeM N z) := (continuous_goeM hz).measurable
      have hmeas_inv : Measurable fun g ↦ (z + goeM N z g)⁻¹ := (measurable_const.add hmeas_m).inv
      have hmeas_cut : Measurable fun g ↦ ((cutoffPow k (goeX N z g) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.measurable.comp
          ((measurable_cutoffPow k).comp (continuous_goeX hz).measurable)
      have hmeas_dcut : Measurable fun g ↦ ((cutoffPowDeriv k (goeX N z g) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.measurable.comp
          ((measurable_cutoffPowDeriv k).comp (continuous_goeX hz).measurable)
      have htr : Measurable (fun A : Matrix (Fin N) (Fin N) ℂ ↦ A.trace) :=
        (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap.continuous.measurable
      have hmeas_err : Measurable (goeWardErr N k z) := by
        have h1 : Measurable fun g ↦ -(N : ℂ)⁻¹ ^ 2 * (goeRes N z g * goeRes N z g).trace *
            (z + goeM N z g)⁻¹ * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) :=
          ((measurable_const.mul (htr.comp (hmeas_res.mul hmeas_res))).mul hmeas_inv).mul hmeas_cut
        have h2 : Measurable fun g ↦ 2 * (N : ℂ)⁻¹ ^ 3 *
            (goeRes N z g * goeRes N z g * goeRes N z g).trace *
            (z + goeM N z g)⁻¹ ^ 2 * ((cutoffPow k (goeX N z g) : ℝ) : ℂ) :=
          ((measurable_const.mul (htr.comp ((hmeas_res.mul hmeas_res).mul hmeas_res))).mul
            (hmeas_inv.pow_const 2)).mul hmeas_cut
        have h3 : Measurable fun g ↦ (Complex.I * (N : ℂ) ^ 3)⁻¹ *
            ((goeRes N z g * goeRes N z g * goeRes N z g).trace -
              (goeRes N z g * (goeRes N z g)ᴴ * (goeRes N z g)ᴴ).trace) *
            (z + goeM N z g)⁻¹ * ((cutoffPowDeriv k (goeX N z g) : ℝ) : ℂ) := by
          have hconj_res : Measurable fun g ↦ (goeRes N z g)ᴴ := by
            have hcont : Continuous fun g ↦ (goeRes N z g)ᴴ := by
              refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
              exact continuous_star.comp
                (((continuous_apply i).comp (continuous_apply j)).comp (continuous_goeRes hz))
            exact hcont.measurable
          exact ((measurable_const.mul ((htr.comp ((hmeas_res.mul hmeas_res).mul hmeas_res)).sub
            (htr.comp ((hmeas_res.mul hconj_res).mul hconj_res)))).mul hmeas_inv).mul hmeas_dcut
        exact (h1.add h2).sub h3
      refine Integrable.of_bound hmeas_err.aestronglyMeasurable
        ((2 : ℝ) ^ (k + 2) + (3 + 2 * (k : ℝ)) * (z.im⁻¹) ^ k) (ae_of_all _ fun g ↦ ?_)
      refine (norm_goeWardErr_le hN k hz hNz g).trans ?_
      gcongr
      · exact (goeX_pos hN hz g).le
      · exact goeX_le_inv_im hN hz g
    have herr_bd : |(∫ g, goeWardErr N k z g ∂(gaussianMatrixMeasure N)).im| ≤
        (2 : ℝ) ^ (k + 2) + (3 + 2 * (k : ℝ)) * C_k := by
      calc |(∫ g, goeWardErr N k z g ∂(gaussianMatrixMeasure N)).im|
          ≤ ‖∫ g, goeWardErr N k z g ∂(gaussianMatrixMeasure N)‖ := Complex.abs_im_le_norm _
        _ ≤ ∫ g, ‖goeWardErr N k z g‖ ∂(gaussianMatrixMeasure N) := norm_integral_le_integral_norm _
        _ ≤ ∫ g, ((2 : ℝ) ^ (k + 2) + (3 + 2 * (k : ℝ)) * goeX N z g ^ k)
              ∂(gaussianMatrixMeasure N) :=
            integral_mono hint_err.norm ((integrable_const _).add (hint_k.const_mul _))
              (fun g ↦ norm_goeWardErr_le hN k hz hNz g)
        _ = (2 : ℝ) ^ (k + 2) + (3 + 2 * (k : ℝ)) * ∫ g, goeX N z g ^ k
              ∂(gaussianMatrixMeasure N) := by
            change ∫ g, (fun _ ↦ (2 : ℝ) ^ (k + 2)) g +
                ((3 + 2 * (k : ℝ)) * goeX N z g ^ k) ∂(gaussianMatrixMeasure N) = _
            rw [integral_add (integrable_const _) (hint_k.const_mul _), integral_const,
              probReal_univ, one_smul, integral_const_mul]
        _ ≤ (2 : ℝ) ^ (k + 2) + (3 + 2 * (k : ℝ)) * C_k := by
            gcongr; exact hCk N hN z hz hNz
    have hmain : (1 / 2 : ℝ) * ∫ g, goeX N z g ^ (k + 1) ∂(gaussianMatrixMeasure N) ≤
        (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 2) + (3 + 2 * (k : ℝ)) * C_k := by
      have h1 := integral_mono (hint_succ.const_mul (1 / 2 : ℝ)) ((integrable_const _).add hint_im)
        (half_pow_succ_le_two_pow_add_im_mul_cutoffPow hN k hz)
      change _ ≤ ∫ g, (fun _ ↦ (2 : ℝ) ^ (k + 1)) g +
          (goeM N z g + (z + goeM N z g)⁻¹).im * cutoffPow k (goeX N z g)
          ∂(gaussianMatrixMeasure N) at h1
      rw [integral_const_mul, integral_add (integrable_const _) hint_im,
        integral_const, probReal_univ, one_smul, him_eq] at h1
      linarith [(abs_le.mp herr_bd).2]
    linarith

/-- Uniform in `N` bulk resolvent moment bound for `GOE(N)` at `z = bulkScaledZ E N 0 1`,
directly discharging `BulkPoissonLimit.hMoment`. -/
theorem goe_bulk_resolvent_moment_bound {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2) :
    ∀ (k : ℕ), 1 ≤ k → ∃ C > (0 : ℝ), ∀ᶠ n in Filter.atTop,
      ∫ g, ((resolventTransform
          (((gaussianEnsemble 1 (n + 1) g).spectralMeasure
            (isHermitian_gaussianEnsemble 1 (n + 1) g) : ProbabilityMeasure ℝ) : Measure ℝ)
          (bulkScaledZ E (n + 1) 0 1)).im) ^ k ∂(gaussianMatrixMeasure (n + 1)) ≤ C := by
  intro k _
  obtain ⟨C, hC_pos, hC⟩ := goeX_pow_moment_bound k
  refine ⟨C, hC_pos, Filter.Eventually.of_forall fun n ↦ ?_⟩
  have hN : 0 < n + 1 := Nat.succ_pos n
  have hρ_pos : 0 < stdSemicircleDensity E := by
    rw [stdSemicircleDensity_def]
    have hsub : 0 < 4 - E ^ 2 := by nlinarith [hE.1, hE.2]
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr hsub)
  have hρ_le : stdSemicircleDensity E ≤ 1 := by
    rw [stdSemicircleDensity_def]
    have hsq : Real.sqrt (4 - E ^ 2) ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg E])
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    calc (2 * Real.pi)⁻¹ * Real.sqrt (4 - E ^ 2)
        ≤ (2 * Real.pi)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 1 / Real.pi := by field_simp
      _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hz_im : 0 < (bulkScaledZ E (n + 1) 0 1).im := by
    rw [bulkScaledZ_im]
    positivity
  have hNz : (((n + 1 : ℕ) : ℝ) * (bulkScaledZ E (n + 1) 0 1).im)⁻¹ ≤ 1 := by
    rw [bulkScaledZ_im]
    have hN0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have heq : (((n + 1 : ℕ) : ℝ) * (1 / (((n + 1 : ℕ) : ℝ) * stdSemicircleDensity E)))⁻¹ =
        stdSemicircleDensity E := by
      field_simp [hN0, hρ_pos.ne']
    rw [heq]
    exact hρ_le
  have hcongr : (fun g ↦ ((resolventTransform
      (((gaussianEnsemble 1 (n + 1) g).spectralMeasure
        (isHermitian_gaussianEnsemble 1 (n + 1) g) : ProbabilityMeasure ℝ) : Measure ℝ)
      (bulkScaledZ E (n + 1) 0 1)).im) ^ k) =
      fun g ↦ goeX (n + 1) (bulkScaledZ E (n + 1) 0 1) g ^ k := by
    funext g
    rw [goeX, goeM_eq_resolventTransform _ hz_im.ne']
  rw [hcongr]
  exact hC (n + 1) hN (bulkScaledZ E (n + 1) 0 1) hz_im hNz

end GoeResolventIBP

end ProbabilityTheory

end

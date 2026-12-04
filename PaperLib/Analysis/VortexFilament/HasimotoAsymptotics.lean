module

public import PaperLib.Analysis.VortexFilament.Defs
public import PaperLib.Analysis.VortexFilament.SobolevSpaces

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hasimoto Frame Conservation, Two-Sided Spatial Asymptotics, and Plancherel Bounds

Global non-circular conservation of frame orthonormality and right-handed orientation along convex
spatial and temporal intervals for the Hasimoto and $t = 0$ trace differential systems, existence of
two-sided spatial asymptotic limits $\lim_{x \to \pm\infty} T(x)$ and
$\lim_{x \to \pm\infty} e^{i \Phi(a, t, x)} N(x)$ for pseudo-conformal profiles with
$u(1 / t) \in H^1(\mathbb{R})$ via oscillatory normal-form subtraction, and Plancherel weighted
$H^1$ Fourier identities together with non-vacuous Gaussian witnesses in $H^{4,2}(\mathbb{R})$.

## Main declarations

- **Global conservation of frame orthonormality and orientation**:
  `VortexFilament.isOrthonormalFrame_of_satisfiesHasimotoSpaceSystem_convex`,
  `VortexFilament.isOrthonormalFrame_of_satisfiesHasimotoSpaceSystem`,
  `VortexFilament.isOrientedOrthonormalFrame_of_satisfiesHasimotoSpaceSystem_convex`,
  `VortexFilament.isOrientedOrthonormalFrame_of_satisfiesHasimotoSpaceSystem`,
  `VortexFilament.isOrthonormalFrame_of_satisfiesHasimotoTimeSystem_convex`,
  `VortexFilament.isOrientedOrthonormalFrame_of_satisfiesHasimotoTimeSystem_convex`,
  `VortexFilament.isOrthonormalFrame_of_satisfiesTraceSystem_Ioi`,
  `VortexFilament.isOrthonormalFrame_of_satisfiesTraceSystem_Iio`,
  `VortexFilament.isOrientedOrthonormalFrame_of_satisfiesTraceSystem_Ioi`,
  `VortexFilament.isOrientedOrthonormalFrame_of_satisfiesTraceSystem_Iio`.
- **Two-sided spatial asymptotic limits of Hasimoto frames**:
  `VortexFilament.exists_tendsto_hasimoto_frame_atTop_atBot`,
  `VortexFilament.exists_tendsto_oriented_hasimoto_frame_atTop_atBot`.
- **Plancherel weighted $H^1$ Fourier identities and $H^{4,2}(\mathbb{R})$ Gaussian witnesses**:
  `VortexFilament.spatialFourierTransform_deriv_of_integrable`,
  `VortexFilament.integrable_norm_spatialFourierTransform_sq`,
  `VortexFilament.integral_norm_spatialFourierTransform_sq`,
  `VortexFilament.integrable_one_add_sq_mul_norm_spatialFourierTransform_sq`,
  `VortexFilament.integral_one_add_sq_mul_norm_spatialFourierTransform_sq`,
  `VortexFilament.integrable_norm_spatialFourierTransform_div_two`,
  `VortexFilament.integral_norm_spatialFourierTransform_div_two_le`,
  `VortexFilament.IsWeightedSobolevH4.integrable`,
  `VortexFilament.IsWeightedSobolevH4.integrable_deriv`,
  `VortexFilament.IsWeightedSobolevH4.integrable_one_add_sq_mul_norm_spatialFourierTransform_sq`,
  `VortexFilament.IsWeightedSobolevH4.integral_one_add_sq_mul_norm_spatialFourierTransform_sq_le`,
  `VortexFilament.IsWeightedSobolevH4.integrable_norm_spatialFourierTransform_div_two`,
  `VortexFilament.IsWeightedSobolevH4.integral_norm_spatialFourierTransform_div_two_le`,
  `VortexFilament.isWeightedSobolevH4_const_mul_gaussian`,
  `VortexFilament.weightedSobolevH4Norm_const_mul_gaussian`,
  `VortexFilament.exists_isWeightedSobolevH4_ne_zero_norm_lt`.
-/

@[expose] public section

namespace VortexFilament

/-! ### 1. Global Conservation of Orthonormality and Orientation -/

section FrameConservation

open Complex Filter Matrix Set Topology

private def frameColMatrix (T : Fin 3 → ℝ) (N : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match j with | 0 => T i | 1 => reVec N i | 2 => imVec N i

private lemma isOrthonormalFrame_iff_transpose_mul_self {T : Fin 3 → ℝ} {N : Fin 3 → ℂ} :
    IsOrthonormalFrame T N ↔ (frameColMatrix T N)ᵀ * frameColMatrix T N = 1 := by
  rw [isOrthonormalFrame_iff]
  constructor
  · rintro ⟨hTT, hRR, hII, hTR, hTI, hRI⟩
    have hRT : reVec N ⬝ᵥ T = 0 := by rw [dotProduct_comm, hTR]
    have hIT : imVec N ⬝ᵥ T = 0 := by rw [dotProduct_comm, hTI]
    have hIR : imVec N ⬝ᵥ reVec N = 0 := by rw [dotProduct_comm, hRI]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [frameColMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.one_apply, ↓reduceIte]
    exacts [hTT, hTR, hTI, hRT, hRR, hRI, hIT, hIR, hII]
  · intro h
    have hij := fun i j ↦ congr_fun (congr_fun h i) j
    exact ⟨by simpa [frameColMatrix, Matrix.mul_apply, dotProduct] using hij 0 0,
      by simpa [frameColMatrix, Matrix.mul_apply, dotProduct] using hij 1 1,
      by simpa [frameColMatrix, Matrix.mul_apply, dotProduct] using hij 2 2,
      by simpa [frameColMatrix, Matrix.mul_apply, dotProduct] using hij 0 1,
      by simpa [frameColMatrix, Matrix.mul_apply, dotProduct] using hij 0 2,
      by simpa [frameColMatrix, Matrix.mul_apply, dotProduct] using hij 1 2⟩

private lemma isOrthonormalFrame_iff_mul_transpose_self {T : Fin 3 → ℝ} {N : Fin 3 → ℂ} :
    IsOrthonormalFrame T N ↔ frameColMatrix T N * (frameColMatrix T N)ᵀ = 1 :=
  isOrthonormalFrame_iff_transpose_mul_self.trans mul_eq_one_comm

private lemma frameColMatrix_mul_transpose_apply (T : Fin 3 → ℝ) (N : Fin 3 → ℂ) (i k : Fin 3) :
    (frameColMatrix T N * (frameColMatrix T N)ᵀ) i k =
      T i * T k + reVec N i * reVec N k + imVec N i * imVec N k := by
  simp [frameColMatrix, Matrix.mul_apply, Fin.sum_univ_three]

private lemma det_frameColMatrix (T : Fin 3 → ℝ) (N : Fin 3 → ℂ) :
    (frameColMatrix T N).det = T ⬝ᵥ (reVec N ⨯₃ imVec N) := by
  simp only [frameColMatrix, Matrix.det_fin_three, Matrix.of_apply, dotProduct,
    Fin.sum_univ_three, cross_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma det_frameColMatrix_sq_eq_one {T : Fin 3 → ℝ} {N : Fin 3 → ℂ}
    (h : IsOrthonormalFrame T N) : (frameColMatrix T N).det ^ 2 = 1 := by
  have hm := congrArg Matrix.det (isOrthonormalFrame_iff_transpose_mul_self.mp h)
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at hm

private lemma isOrientedOrthonormalFrame_iff_det_eq_one {T : Fin 3 → ℝ} {N : Fin 3 → ℂ} :
    IsOrientedOrthonormalFrame T N ↔ IsOrthonormalFrame T N ∧ (frameColMatrix T N).det = 1 := by
  refine ⟨fun hor ↦ ⟨hor.isOrthonormalFrame, ?_⟩, fun ⟨horth, hdet⟩ ↦ ?_⟩
  · rw [det_frameColMatrix, hor.reVec_cross_imVec, hor.isOrthonormalFrame.dotProduct_self]
  · rw [isOrientedOrthonormalFrame_iff]
    rw [det_frameColMatrix] at hdet
    set u := reVec N; set v := imVec N
    have h1_dot : (T ⨯₃ u - v) ⬝ᵥ (T ⨯₃ u - v) = 0 := by
      have hid : (T ⨯₃ u - v) ⬝ᵥ (T ⨯₃ u - v) =
          (T ⬝ᵥ T) * (u ⬝ᵥ u) - (T ⬝ᵥ u) ^ 2 - 2 * (T ⬝ᵥ (u ⨯₃ v)) + v ⬝ᵥ v := by
        simp only [dotProduct, Fin.sum_univ_three, cross_apply, Pi.sub_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]; ring
      rw [hid, horth.dotProduct_self, horth.re_dotProduct_re, horth.dotProduct_reVec, hdet,
        horth.im_dotProduct_im]; norm_num
    have h2_dot : (T ⨯₃ v + u) ⬝ᵥ (T ⨯₃ v + u) = 0 := by
      have hid : (T ⨯₃ v + u) ⬝ᵥ (T ⨯₃ v + u) =
          (T ⬝ᵥ T) * (v ⬝ᵥ v) - (T ⬝ᵥ v) ^ 2 - 2 * (T ⬝ᵥ (u ⨯₃ v)) + u ⬝ᵥ u := by
        simp only [dotProduct, Fin.sum_univ_three, cross_apply, Pi.add_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]; ring
      rw [hid, horth.dotProduct_self, horth.im_dotProduct_im, horth.dotProduct_imVec, hdet,
        horth.re_dotProduct_re]; norm_num
    have hn1 : ‖WithLp.toLp 2 (T ⨯₃ u - v)‖ = 0 := by rw [norm_toLp_real, h1_dot, Real.sqrt_zero]
    have hn2 : ‖WithLp.toLp 2 (T ⨯₃ v + u)‖ = 0 := by rw [norm_toLp_real, h2_dot, Real.sqrt_zero]
    exact ⟨horth, sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp hn1)),
      eq_neg_of_add_eq_zero_left (congrArg WithLp.ofLp (norm_eq_zero.mp hn2))⟩

private lemma eq_of_hasDerivAt_zero_convex {I : Set ℝ} (hI : Convex ℝ I) {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    {f : ℝ → ℝ} (hf : ∀ x ∈ I, HasDerivAt f 0 x) {x : ℝ} (hx : x ∈ I) : f x = f x₀ := by
  have hsub : uIcc x₀ x ⊆ I := hI.ordConnected.uIcc_subset hx₀ hx
  rcases lt_trichotomy x₀ x with hlt | rfl | hgt
  · have hIcc : Icc x₀ x ⊆ I := by rwa [uIcc_of_le hlt.le] at hsub
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
      (fun y hy ↦ (hf y (hIcc hy)).continuousAt.continuousWithinAt)
      fun y hy ↦ hf y (hIcc (Ioo_subset_Icc_self hy))
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))
  · rfl
  · have hIcc : Icc x x₀ ⊆ I := by rwa [uIcc_of_ge hgt.le] at hsub
    obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hgt
      (fun y hy ↦ (hf y (hIcc hy)).continuousAt.continuousWithinAt)
      fun y hy ↦ hf y (hIcc (Ioo_subset_Icc_self hy))
    exact (sub_eq_zero.mp
      ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hgt.ne'))).symm

private lemma hasDerivAt_gramRow {T : ℝ → Fin 3 → ℝ} {N : ℝ → Fin 3 → ℂ}
    {T' : Fin 3 → ℝ} {N' : Fin 3 → ℂ} {x : ℝ}
    (hT : HasDerivAt T T' x) (hN : HasDerivAt N N' x) (i k : Fin 3) :
    HasDerivAt
      (fun y ↦ T y i * T y k + reVec (N y) i * reVec (N y) k + imVec (N y) i * imVec (N y) k)
      ((T' i * T x k + T x i * T' k) +
        (reVec N' i * reVec (N x) k + reVec (N x) i * reVec N' k) +
        (imVec N' i * imVec (N x) k + imVec (N x) i * imVec N' k)) x :=
  ((((hasDerivAt_pi.mp hT) i).mul ((hasDerivAt_pi.mp hT) k)).add
    (((hasDerivAt_pi.mp (hasDerivAt_reVec hN)) i).mul
      ((hasDerivAt_pi.mp (hasDerivAt_reVec hN)) k))).add
    (((hasDerivAt_pi.mp (hasDerivAt_imVec hN)) i).mul
      ((hasDerivAt_pi.mp (hasDerivAt_imVec hN)) k))

private lemma isOrientedOrthonormalFrame_of_orthonormal_convex {I : Set ℝ} (hI : Convex ℝ I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) {T : ℝ → Fin 3 → ℝ} {N : ℝ → Fin 3 → ℂ}
    (horth : ∀ y ∈ I, IsOrthonormalFrame (T y) (N y))
    (hT_cont : ContinuousOn T I) (hN_cont : ContinuousOn N I)
    (h₀ : IsOrientedOrthonormalFrame (T x₀) (N x₀)) {x : ℝ} (hx : x ∈ I) :
    IsOrientedOrthonormalFrame (T x) (N x) := by
  rw [isOrientedOrthonormalFrame_iff_det_eq_one] at h₀ ⊢
  refine ⟨horth x hx, ?_⟩
  let d : ℝ → ℝ := fun y ↦ (frameColMatrix (T y) (N y)).det
  have hd_sq : ∀ y ∈ I, d y ^ 2 = 1 := fun y hy ↦ det_frameColMatrix_sq_eq_one (horth y hy)
  have hsub : uIcc x₀ x ⊆ I := hI.ordConnected.uIcc_subset hx₀ hx
  have hre_cont : ContinuousOn (fun y ↦ reVec (N y)) I :=
    continuousOn_pi.mpr fun i ↦
      Complex.continuous_re.comp_continuousOn ((continuous_apply i).comp_continuousOn hN_cont)
  have him_cont : ContinuousOn (fun y ↦ imVec (N y)) I :=
    continuousOn_pi.mpr fun i ↦
      Complex.continuous_im.comp_continuousOn ((continuous_apply i).comp_continuousOn hN_cont)
  have hd_cont : ContinuousOn d (uIcc x₀ x) := by
    refine (?_ : ContinuousOn d I).mono hsub
    rw [show d = fun y ↦ T y ⬝ᵥ (reVec (N y) ⨯₃ imVec (N y)) from
      funext fun y ↦ det_frameColMatrix (T y) (N y)]
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hTi := fun i : Fin 3 ↦ (continuous_apply i).comp_continuousOn hT_cont
    have hRi := fun i : Fin 3 ↦ (continuous_apply i).comp_continuousOn hre_cont
    have hIi := fun i : Fin 3 ↦ (continuous_apply i).comp_continuousOn him_cont
    exact (((hTi 0).mul (((hRi 1).mul (hIi 2)).sub ((hRi 2).mul (hIi 1)))).add
      ((hTi 1).mul (((hRi 2).mul (hIi 0)).sub ((hRi 0).mul (hIi 2))))).add
      ((hTi 2).mul (((hRi 0).mul (hIi 1)).sub ((hRi 1).mul (hIi 0))))
  rcases sq_eq_one_iff.mp (hd_sq x hx) with hdx | hdx
  · exact hdx
  · exfalso
    have hmem : (0 : ℝ) ∈ uIcc (d x₀) (d x) := by
      rw [show d x₀ = 1 from h₀.2, hdx, uIcc_comm, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact ⟨by norm_num, by norm_num⟩
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_uIcc hd_cont hmem
    have hcsq := hd_sq c (hsub hc_mem)
    rw [hc0] at hcsq; norm_num at hcsq

/-- Non-circular conservation of `IsOrthonormalFrame` along any convex set `I ⊆ ℝ` for solutions
of the spatial Hasimoto ODE system. -/
theorem isOrthonormalFrame_of_satisfiesHasimotoSpaceSystem_convex {I : Set ℝ} (hI : Convex ℝ I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) {ψ : ℝ → ℂ} {T : ℝ → Fin 3 → ℝ} {N : ℝ → Fin 3 → ℂ}
    (hsys : ∀ x ∈ I, SatisfiesHasimotoSpaceSystem ψ T N x)
    (h₀ : IsOrthonormalFrame (T x₀) (N x₀)) {x : ℝ} (hx : x ∈ I) :
    IsOrthonormalFrame (T x) (N x) := by
  rw [isOrthonormalFrame_iff_mul_transpose_self] at h₀ ⊢
  rw [← h₀]; ext i k; simp only [frameColMatrix_mul_transpose_apply]
  refine eq_of_hasDerivAt_zero_convex (f := fun y ↦
    T y i * T y k + reVec (N y) i * reVec (N y) k + imVec (N y) i * imVec (N y) k)
    hI hx₀ (fun y hy ↦ ?_) hx
  rcases satisfiesHasimotoSpaceSystem_iff.mp (hsys y hy) with ⟨hT, hN⟩
  refine (hasDerivAt_gramRow hT hN i k).congr_deriv ?_
  rw [tangentSpaceRHS_eq, reVec_normalSpaceRHS, imVec_normalSpaceRHS]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Global conservation of `IsOrthonormalFrame` on `ℝ` for solutions of the spatial Hasimoto ODE
system. -/
theorem isOrthonormalFrame_of_satisfiesHasimotoSpaceSystem {x₀ : ℝ} {ψ : ℝ → ℂ}
    {T : ℝ → Fin 3 → ℝ} {N : ℝ → Fin 3 → ℂ}
    (hsys : ∀ x : ℝ, SatisfiesHasimotoSpaceSystem ψ T N x)
    (h₀ : IsOrthonormalFrame (T x₀) (N x₀)) (x : ℝ) : IsOrthonormalFrame (T x) (N x) :=
  isOrthonormalFrame_of_satisfiesHasimotoSpaceSystem_convex convex_univ (mem_univ x₀)
    (fun y _ ↦ hsys y) h₀ (mem_univ x)

/-- Non-circular conservation of `IsOrientedOrthonormalFrame` along any convex set `I ⊆ ℝ` for
solutions of the spatial Hasimoto ODE system. -/
theorem isOrientedOrthonormalFrame_of_satisfiesHasimotoSpaceSystem_convex {I : Set ℝ}
    (hI : Convex ℝ I) {x₀ : ℝ} (hx₀ : x₀ ∈ I) {ψ : ℝ → ℂ} {T : ℝ → Fin 3 → ℝ}
    {N : ℝ → Fin 3 → ℂ} (hsys : ∀ x ∈ I, SatisfiesHasimotoSpaceSystem ψ T N x)
    (h₀ : IsOrientedOrthonormalFrame (T x₀) (N x₀)) {x : ℝ} (hx : x ∈ I) :
    IsOrientedOrthonormalFrame (T x) (N x) :=
  isOrientedOrthonormalFrame_of_orthonormal_convex hI hx₀
    (fun _ hy ↦ isOrthonormalFrame_of_satisfiesHasimotoSpaceSystem_convex hI hx₀ hsys
      h₀.isOrthonormalFrame hy)
    (fun y hy ↦ (satisfiesHasimotoSpaceSystem_iff.mp (hsys y hy)).1.continuousAt.continuousWithinAt)
    (fun y hy ↦ (satisfiesHasimotoSpaceSystem_iff.mp (hsys y hy)).2.continuousAt.continuousWithinAt)
    h₀ hx

/-- Global conservation of `IsOrientedOrthonormalFrame` on `ℝ` for solutions of the spatial
Hasimoto ODE system. -/
theorem isOrientedOrthonormalFrame_of_satisfiesHasimotoSpaceSystem {x₀ : ℝ} {ψ : ℝ → ℂ}
    {T : ℝ → Fin 3 → ℝ} {N : ℝ → Fin 3 → ℂ}
    (hsys : ∀ x : ℝ, SatisfiesHasimotoSpaceSystem ψ T N x)
    (h₀ : IsOrientedOrthonormalFrame (T x₀) (N x₀)) (x : ℝ) :
    IsOrientedOrthonormalFrame (T x) (N x) :=
  isOrientedOrthonormalFrame_of_satisfiesHasimotoSpaceSystem_convex convex_univ (mem_univ x₀)
    (fun y _ ↦ hsys y) h₀ (mem_univ x)

/-- Non-circular conservation of `IsOrthonormalFrame` along any convex time interval `I ⊆ ℝ` for
solutions of the temporal Hasimoto ODE system. -/
theorem isOrthonormalFrame_of_satisfiesHasimotoTimeSystem_convex {I : Set ℝ} (hI : Convex ℝ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {a : ℝ} {ψ ψ_x : ℝ → ℂ} {T : ℝ → Fin 3 → ℝ}
    {N : ℝ → Fin 3 → ℂ} (hsys : ∀ t ∈ I, SatisfiesHasimotoTimeSystem a ψ ψ_x T N t)
    (h₀ : IsOrthonormalFrame (T t₀) (N t₀)) {t : ℝ} (ht : t ∈ I) :
    IsOrthonormalFrame (T t) (N t) := by
  rw [isOrthonormalFrame_iff_mul_transpose_self] at h₀ ⊢
  rw [← h₀]; ext i k; simp only [frameColMatrix_mul_transpose_apply]
  refine eq_of_hasDerivAt_zero_convex (f := fun s ↦
    T s i * T s k + reVec (N s) i * reVec (N s) k + imVec (N s) i * imVec (N s) k)
    hI ht₀ (fun s hs ↦ ?_) ht
  rcases satisfiesHasimotoTimeSystem_iff.mp (hsys s hs) with ⟨_, hT, hN⟩
  refine (hasDerivAt_gramRow hT hN i k).congr_deriv ?_
  rw [tangentTimeRHS_eq, reVec_normalTimeRHS, imVec_normalTimeRHS]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Non-circular conservation of `IsOrientedOrthonormalFrame` along any convex time interval
`I ⊆ ℝ` for solutions of the temporal Hasimoto ODE system. -/
theorem isOrientedOrthonormalFrame_of_satisfiesHasimotoTimeSystem_convex {I : Set ℝ}
    (hI : Convex ℝ I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {a : ℝ} {ψ ψ_x : ℝ → ℂ}
    {T : ℝ → Fin 3 → ℝ} {N : ℝ → Fin 3 → ℂ}
    (hsys : ∀ t ∈ I, SatisfiesHasimotoTimeSystem a ψ ψ_x T N t)
    (h₀ : IsOrientedOrthonormalFrame (T t₀) (N t₀)) {t : ℝ} (ht : t ∈ I) :
    IsOrientedOrthonormalFrame (T t) (N t) :=
  isOrientedOrthonormalFrame_of_orthonormal_convex hI ht₀
    (fun _ hs ↦ isOrthonormalFrame_of_satisfiesHasimotoTimeSystem_convex hI ht₀ hsys
      h₀.isOrthonormalFrame hs)
    (fun s hs ↦
      (satisfiesHasimotoTimeSystem_iff.mp (hsys s hs)).2.1.continuousAt.continuousWithinAt)
    (fun s hs ↦
      (satisfiesHasimotoTimeSystem_iff.mp (hsys s hs)).2.2.continuousAt.continuousWithinAt)
    h₀ ht

/-- Conservation of `IsOrthonormalFrame` on `(0, +∞)` for solutions of the $t = 0$ trace ODE
system. -/
theorem isOrthonormalFrame_of_satisfiesTraceSystem_Ioi {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioi (0 : ℝ))
    {a : ℝ} {f_hat : ℝ → ℂ} {T₀ : ℝ → Fin 3 → ℝ} {tildeN₀ : ℝ → Fin 3 → ℂ}
    (hsys : ∀ x ∈ Set.Ioi (0 : ℝ), SatisfiesTraceSystem a f_hat T₀ tildeN₀ x)
    (h₀ : IsOrthonormalFrame (T₀ x₀) (tildeN₀ x₀)) {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    IsOrthonormalFrame (T₀ x) (tildeN₀ x) :=
  isOrthonormalFrame_of_satisfiesHasimotoSpaceSystem_convex (convex_Ioi 0) hx₀
    (fun y hy ↦ (satisfiesTraceSystem_iff_satisfiesHasimotoSpaceSystem a f_hat T₀ tildeN₀
      hy.ne').mp (hsys y hy)) h₀ hx

/-- Conservation of `IsOrthonormalFrame` on `(-∞, 0)` for solutions of the $t = 0$ trace ODE
system. -/
theorem isOrthonormalFrame_of_satisfiesTraceSystem_Iio {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Iio (0 : ℝ))
    {a : ℝ} {f_hat : ℝ → ℂ} {T₀ : ℝ → Fin 3 → ℝ} {tildeN₀ : ℝ → Fin 3 → ℂ}
    (hsys : ∀ x ∈ Set.Iio (0 : ℝ), SatisfiesTraceSystem a f_hat T₀ tildeN₀ x)
    (h₀ : IsOrthonormalFrame (T₀ x₀) (tildeN₀ x₀)) {x : ℝ} (hx : x ∈ Set.Iio (0 : ℝ)) :
    IsOrthonormalFrame (T₀ x) (tildeN₀ x) :=
  isOrthonormalFrame_of_satisfiesHasimotoSpaceSystem_convex (convex_Iio 0) hx₀
    (fun y hy ↦ (satisfiesTraceSystem_iff_satisfiesHasimotoSpaceSystem a f_hat T₀ tildeN₀
      hy.ne).mp (hsys y hy)) h₀ hx

/-- Conservation of `IsOrientedOrthonormalFrame` on `(0, +∞)` for solutions of the $t = 0$ trace
ODE system. -/
theorem isOrientedOrthonormalFrame_of_satisfiesTraceSystem_Ioi {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioi (0 : ℝ)) {a : ℝ} {f_hat : ℝ → ℂ} {T₀ : ℝ → Fin 3 → ℝ}
    {tildeN₀ : ℝ → Fin 3 → ℂ}
    (hsys : ∀ x ∈ Set.Ioi (0 : ℝ), SatisfiesTraceSystem a f_hat T₀ tildeN₀ x)
    (h₀ : IsOrientedOrthonormalFrame (T₀ x₀) (tildeN₀ x₀)) {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    IsOrientedOrthonormalFrame (T₀ x) (tildeN₀ x) :=
  isOrientedOrthonormalFrame_of_satisfiesHasimotoSpaceSystem_convex (convex_Ioi 0) hx₀
    (fun y hy ↦ (satisfiesTraceSystem_iff_satisfiesHasimotoSpaceSystem a f_hat T₀ tildeN₀
      hy.ne').mp (hsys y hy)) h₀ hx

/-- Conservation of `IsOrientedOrthonormalFrame` on `(-∞, 0)` for solutions of the $t = 0$ trace
ODE system. -/
theorem isOrientedOrthonormalFrame_of_satisfiesTraceSystem_Iio {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Iio (0 : ℝ)) {a : ℝ} {f_hat : ℝ → ℂ} {T₀ : ℝ → Fin 3 → ℝ}
    {tildeN₀ : ℝ → Fin 3 → ℂ}
    (hsys : ∀ x ∈ Set.Iio (0 : ℝ), SatisfiesTraceSystem a f_hat T₀ tildeN₀ x)
    (h₀ : IsOrientedOrthonormalFrame (T₀ x₀) (tildeN₀ x₀)) {x : ℝ} (hx : x ∈ Set.Iio (0 : ℝ)) :
    IsOrientedOrthonormalFrame (T₀ x) (tildeN₀ x) :=
  isOrientedOrthonormalFrame_of_satisfiesHasimotoSpaceSystem_convex (convex_Iio 0) hx₀
    (fun y hy ↦ (satisfiesTraceSystem_iff_satisfiesHasimotoSpaceSystem a f_hat T₀ tildeN₀
      hy.ne).mp (hsys y hy)) h₀ hx

end FrameConservation

/-! ### 2. Two-Sided Spatial Asymptotic Limits of Hasimoto Frames -/

section SpatialAsymptotics

open Complex Filter MeasureTheory Set Topology

private lemma exists_tendsto_atTop_of_hasDerivAt_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F F' : ℝ → E} {g : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioi (1 : ℝ), HasDerivAt F (F' x) x)
    (hg_int : IntegrableOn g (Ioi (1 : ℝ)) volume)
    (hbound : ∀ x ∈ Ioi (1 : ℝ), ‖F' x‖ ≤ g x) : ∃ L : E, Tendsto F atTop (𝓝 L) := by
  have hmeas : AEStronglyMeasurable F' (volume.restrict (Ioi (1 : ℝ))) :=
    (aestronglyMeasurable_deriv F _).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (hderiv x hx).deriv)
  exact ⟨_, tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hderiv
    (hg_int.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono hbound))⟩

private lemma integrableOn_Ioi_inv_sq : IntegrableOn (fun x : ℝ ↦ (x ^ 2)⁻¹) (Ioi (1 : ℝ)) := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).congr_fun
    (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only; rw [Real.rpow_neg (zero_le_one.trans (mem_Ioi.mp hx).le), Real.rpow_two]

private lemma integrableOn_Ioi_norm_div_x_of_memLp {q : ℝ → ℂ} (hq : MemLp q 2 volume) :
    IntegrableOn (fun x : ℝ ↦ ‖q x‖ / x) (Ioi (1 : ℝ)) := by
  have hq2 := ((memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq).integrableOn
    (s := Ioi (1 : ℝ))
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ‖q x‖ / x) (volume.restrict (Ioi (1 : ℝ))) :=
    ((hq.aestronglyMeasurable.norm.mul measurable_id.inv.aestronglyMeasurable).congr
      (ae_of_all _ fun x ↦ (div_eq_mul_inv ‖q x‖ x).symm)).restrict
  refine ((hq2.add integrableOn_Ioi_inv_sq).const_mul (1 / 2 : ℝ)).mono' hmeas
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (zero_lt_one.trans hx).le), div_eq_mul_inv]
  nlinarith [sq_nonneg (‖q x‖ - x⁻¹), inv_pow x 2]

private lemma integrableOn_Ioi_norm_sq_div_x_of_memLp {q : ℝ → ℂ} (hq : MemLp q 2 volume) :
    IntegrableOn (fun x : ℝ ↦ ‖q x‖ ^ 2 / x) (Ioi (1 : ℝ)) := by
  have hq2 := ((memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq).integrableOn
    (s := Ioi (1 : ℝ))
  have hsq_meas : AEStronglyMeasurable (fun x : ℝ ↦ ‖q x‖ ^ 2) volume :=
    (hq.aestronglyMeasurable.norm.mul hq.aestronglyMeasurable.norm).congr
      (ae_of_all _ fun x ↦ (sq ‖q x‖).symm)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ ‖q x‖ ^ 2 / x) (volume.restrict (Ioi (1 : ℝ))) :=
    ((hsq_meas.mul measurable_id.inv.aestronglyMeasurable).congr
      (ae_of_all _ fun x ↦ (div_eq_mul_inv (‖q x‖ ^ 2) x).symm)).restrict
  refine hq2.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (zero_lt_one.trans hx).le)]
  exact div_le_self (sq_nonneg _) (mem_Ioi.mp hx).le

private lemma norm_tangent_and_normal_le_one {T : Fin 3 → ℝ} {N : Fin 3 → ℂ}
    (h : IsOrthonormalFrame T N) (j : Fin 3) : |T j| ≤ 1 ∧ ‖N j‖ ≤ 1 := by
  have hrow := h.sq_add_normSq_eq_one j
  have hnsq : 0 ≤ Complex.normSq (N j) := Complex.normSq_nonneg _
  have hNsq : ‖N j‖ ^ 2 ≤ 1 := by rw [← Complex.normSq_eq_norm_sq]; linarith [sq_nonneg (T j)]
  exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, by nlinarith [norm_nonneg (N j)]⟩

private lemma norm_cexp_I_mul_real (θ : ℝ) : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ

private lemma norm_quadPhase_pos (t x : ℝ) :
    ‖Complex.exp (I * ((x : ℂ) ^ 2 / (4 * (t : ℂ))))‖ = 1 := by
  rw [show I * ((x : ℂ) ^ 2 / (4 * (t : ℂ))) = ((x ^ 2 / (4 * t) : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_quadPhase_neg (t x : ℝ) :
    ‖Complex.exp (-I * ((x : ℂ) ^ 2 / (4 * (t : ℂ))))‖ = 1 := by
  rw [show -I * ((x : ℂ) ^ 2 / (4 * (t : ℂ))) = ((-(x ^ 2 / (4 * t)) : ℝ) : ℂ) * I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma hasDerivAt_quadPhase_pos (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (I * ((y : ℂ) ^ 2 / (4 * (t : ℂ)))))
      ((I * (x : ℂ) / (2 * (t : ℂ))) *
        Complex.exp (I * ((x : ℂ) ^ 2 / (4 * (t : ℂ))))) x := by
  have hcoe : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have harg : HasDerivAt (fun y : ℝ ↦ I * ((y : ℂ) ^ 2 / (4 * (t : ℂ))))
      (I * (x : ℂ) / (2 * (t : ℂ))) x :=
    (((hcoe.fun_pow 2).div_const (4 * (t : ℂ))).const_mul I).congr_deriv (by ring)
  simpa [mul_comm] using harg.cexp

private lemma hasDerivAt_quadPhase_neg (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (-I * ((y : ℂ) ^ 2 / (4 * (t : ℂ)))))
      ((-I * (x : ℂ) / (2 * (t : ℂ))) *
        Complex.exp (-I * ((x : ℂ) ^ 2 / (4 * (t : ℂ))))) x := by
  have hcoe : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have harg : HasDerivAt (fun y : ℝ ↦ -I * ((y : ℂ) ^ 2 / (4 * (t : ℂ))))
      (-I * (x : ℂ) / (2 * (t : ℂ))) x :=
    (((hcoe.fun_pow 2).div_const (4 * (t : ℂ))).const_mul (-I)).congr_deriv (by ring)
  simpa [mul_comm] using harg.cexp

private lemma hasDerivAt_const_mul_inv (c : ℂ) {x : ℝ} (hx : (x : ℂ) ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)⁻¹) (-(c * ((x : ℂ) ^ 2)⁻¹)) x := by
  have hcoe : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  exact ((hcoe.fun_inv hx).const_mul c).congr_deriv (by ring)

private lemma hasDerivAt_const_mul_inv_sq (c : ℂ) {x : ℝ} (hx : (x : ℂ) ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ c * ((y : ℂ) ^ 2)⁻¹) (-(2 * c * ((x : ℂ) ^ 3)⁻¹)) x := by
  have hcoe : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  exact (((hcoe.fun_pow 2).fun_inv (pow_ne_zero 2 hx)).const_mul c).congr_deriv
    (by field_simp [hx]; ring)

private lemma quadPhase_pos_mul_neg (t x : ℝ) :
    Complex.exp (I * ((x : ℂ) ^ 2 / (4 * (t : ℂ)))) *
      Complex.exp (-I * ((x : ℂ) ^ 2 / (4 * (t : ℂ)))) = 1 := by
  rw [← Complex.exp_add,
    show I * ((x : ℂ) ^ 2 / (4 * (t : ℂ))) + -I * ((x : ℂ) ^ 2 / (4 * (t : ℂ))) = 0 by ring,
    Complex.exp_zero]

private lemma norm_scaled_term_le (c : ℂ) (C_r : ℝ) {B C x : ℝ} (hc : ‖c‖ ≤ C_r) (hx : 0 < x)
    (hB : 0 ≤ B) (_hC : 0 ≤ C) {p q r : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ ≤ B) (hr : ‖r‖ ≤ C) (k : ℕ) :
    ‖(c * ((x : ℂ) ^ k)⁻¹) * p * q * r‖ ≤ C_r * B * C * (x ^ k)⁻¹ := by
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hp, mul_one, norm_inv, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hx.le]
  have hqr : ‖q‖ * ‖r‖ ≤ B * C := mul_le_mul hq hr (norm_nonneg _) hB
  have hcBC : ‖c‖ * (‖q‖ * ‖r‖) ≤ C_r * (B * C) :=
    mul_le_mul hc hqr (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg c |>.trans hc)
  have hinv0 : 0 ≤ (x ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg hx.le k)
  linarith [mul_le_mul_of_nonneg_right hcBC hinv0]

private lemma norm_neg_sum4_add_sum4_le (a1 a2 a3 a4 b1 b2 b3 b4 : ℂ) :
    ‖-(a1 + a2 + a3 + a4) + (b1 + b2 + b3 + b4)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖b1‖ + ‖b2‖ + ‖b3‖ + ‖b4‖ := by
  have h0 := norm_add_le (-(a1 + a2 + a3 + a4)) (b1 + b2 + b3 + b4)
  rw [norm_neg] at h0
  linarith [norm_add_le (a1 + a2 + a3) a4, norm_add_le (a1 + a2) a3, norm_add_le a1 a2,
    norm_add_le (b1 + b2 + b3) b4, norm_add_le (b1 + b2) b3, norm_add_le b1 b2]

private lemma exists_tendsto_tangent_atTop {a t : ℝ} (ht : 0 < t)
    {u : ℝ → ℝ → ℂ} {v : ℝ → ℂ} (hv_eq : v = fun x ↦ u (1 / t) (x / t)) (hv : IsSobolevH1 v)
    {M : ℝ} (hM0 : 0 ≤ M) (hv_le : ∀ x, ‖v x‖ ≤ M)
    {T : ℝ → Fin 3 → ℝ} {N : ℝ → Fin 3 → ℂ}
    (hsys : ∀ x : ℝ, SatisfiesHasimotoSpaceSystem (pseudoConformalNLS a u t) T N x)
    (hframe : ∀ x : ℝ, IsOrthonormalFrame (T x) (N x)) :
    ∃ T_plus : Fin 3 → ℝ, Tendsto T atTop (𝓝 T_plus) := by
  let st : ℝ := Real.sqrt t
  have hst_pos : 0 < st := Real.sqrt_pos.mpr ht
  have hst_ne : (st : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hst_pos.ne'
  have ht_eq_sq : (t : ℂ) = (st : ℂ) ^ 2 := by norm_cast; exact (Real.sq_sqrt ht.le).symm
  let E_neg : ℝ → ℂ := fun x ↦ Complex.exp (-I * ((x : ℂ) ^ 2 / (4 * (t : ℂ))))
  suffices hcoord : ∀ j : Fin 3, ∃ L : ℝ, Tendsto (fun x ↦ T x j) atTop (𝓝 L) by
    choose T_plus hT_plus using hcoord; exact ⟨T_plus, tendsto_pi_nhds.mpr hT_plus⟩
  intro j
  let C_B : ℝ → ℂ := fun x ↦
    ((2 * I * (st : ℂ) * ((x : ℂ) ^ 1)⁻¹) * E_neg x * ((a : ℂ) + v x)) * N x j
  let B : ℝ → ℝ := fun x ↦ (C_B x).re
  let R_C : ℝ → ℂ := fun x ↦
    (-(2 * I * (st : ℂ)) * ((x : ℂ) ^ 2)⁻¹) * E_neg x * ((a : ℂ) + v x) * N x j +
      (2 * I * (st : ℂ) * ((x : ℂ) ^ 1)⁻¹) * E_neg x * deriv v x * N x j
  have hderiv : ∀ x ∈ Ioi (1 : ℝ),
      HasDerivAt (fun y ↦ T y j - B y) (-(R_C x).re) x := fun x hx ↦ by
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
    have hvx : u (1 / t) (x / t) = v x := congrFun hv_eq.symm x
    rcases satisfiesHasimotoSpaceSystem_iff.mp (hsys x) with ⟨hTx, hNx⟩
    have hinv : HasDerivAt (fun y : ℝ ↦ 2 * I * (st : ℂ) * ((y : ℂ) ^ 1)⁻¹)
        (-(2 * I * (st : ℂ) * ((x : ℂ) ^ 2)⁻¹)) x := by
      simpa only [pow_one] using hasDerivAt_const_mul_inv (2 * I * (st : ℂ)) hx_ne
    have hCB_d := (((hinv.fun_mul (hasDerivAt_quadPhase_neg t x)).fun_mul
      ((hv.hasDerivAt_deriv x).const_add (a : ℂ))).fun_mul ((hasDerivAt_pi.mp hNx) j))
    have hB_d : HasDerivAt B (tangentSpaceRHS (pseudoConformalNLS a u t x) (N x) j + (R_C x).re)
        x := by
      refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hCB_d).congr_deriv ?_
      dsimp only [Complex.reCLM_apply]
      have hterm2 :
          (2 * I * (st : ℂ) * ((x : ℂ) ^ 1)⁻¹ *
              ((-I * (x : ℂ) / (2 * (t : ℂ))) * E_neg x)) * ((a : ℂ) + v x) * N x j =
            starRingEnd ℂ (pseudoConformalNLS a u t x) * N x j := by
        rw [conj_pseudoConformalNLS, hvx]; dsimp only [E_neg, st]
        set En := Complex.exp (-I * ((x : ℂ) ^ 2 / (4 * (t : ℂ))))
        rw [ht_eq_sq]; dsimp only [st]
        field_simp [hx_ne, hst_ne]; ring_nf; rw [Complex.I_sq]; ring
      have hterm4 :
          ((2 * I * (st : ℂ) * ((x : ℂ) ^ 1)⁻¹ * E_neg x * ((a : ℂ) + v x)) *
            normalSpaceRHS (pseudoConformalNLS a u t x) (T x) j).re = 0 := by
        rw [normalSpaceRHS_def]
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ofRealVec_apply, pow_one]
        rw [pseudoConformalNLS_def, hvx]
        have hphase : E_neg x * Complex.exp (I * ((x : ℂ) ^ 2 / (4 * (t : ℂ)))) = 1 := by
          rw [mul_comm]; exact quadPhase_pos_mul_neg t x
        have hnormSq : ((a : ℂ) + v x) * ((a : ℂ) + starRingEnd ℂ (v x)) =
            (Complex.normSq ((a : ℂ) + v x) : ℂ) := by
          rw [show (a : ℂ) + starRingEnd ℂ (v x) = starRingEnd ℂ ((a : ℂ) + v x) by simp,
            Complex.mul_conj]
        have halg : (2 * I * (st : ℂ) * (x : ℂ)⁻¹ * E_neg x * ((a : ℂ) + v x)) *
            -((Complex.exp (I * ((x : ℂ) ^ 2 / (4 * (t : ℂ)))) / (st : ℂ)) *
              ((a : ℂ) + starRingEnd ℂ (v x)) * (T x j : ℂ)) =
            I * ((-2 * x⁻¹ * Complex.normSq ((a : ℂ) + v x) * T x j : ℝ) : ℂ) := by
          calc _ = -(2 * I * (x : ℂ)⁻¹) * ((st : ℂ) / (st : ℂ)) *
                (E_neg x * Complex.exp (I * ((x : ℂ) ^ 2 / (4 * (t : ℂ))))) *
                (((a : ℂ) + v x) * ((a : ℂ) + starRingEnd ℂ (v x))) * (T x j : ℂ) := by ring
            _ = _ := by rw [div_self hst_ne, hphase, hnormSq]; push_cast; ring
        rw [halg]; simp
      have hsplit :
          ((-(2 * I * (st : ℂ) * ((x : ℂ) ^ 2)⁻¹) * E_neg x +
              2 * I * (st : ℂ) * ((x : ℂ) ^ 1)⁻¹ * ((-I * (x : ℂ) / (2 * (t : ℂ))) * E_neg x)) *
              ((a : ℂ) + v x) +
              2 * I * (st : ℂ) * ((x : ℂ) ^ 1)⁻¹ * E_neg x * deriv v x) * N x j +
            2 * I * (st : ℂ) * ((x : ℂ) ^ 1)⁻¹ * E_neg x * ((a : ℂ) + v x) *
              normalSpaceRHS (pseudoConformalNLS a u t x) (T x) j =
          (starRingEnd ℂ (pseudoConformalNLS a u t x) * N x j) + R_C x +
            (2 * I * (st : ℂ) * ((x : ℂ) ^ 1)⁻¹ * E_neg x * ((a : ℂ) + v x)) *
              normalSpaceRHS (pseudoConformalNLS a u t x) (T x) j := by
        rw [← hterm2]; dsimp only [R_C]; ring
      rw [tangentSpaceRHS_def, reVec_apply, Pi.smul_apply, smul_eq_mul, hsplit, Complex.add_re,
        Complex.add_re, hterm4, add_zero]
    exact (((hasDerivAt_pi.mp hTx) j).sub hB_d).congr_deriv (by ring)
  let g_dom : ℝ → ℝ := fun x ↦ 2 * st * (|a| + M) * (x ^ 2)⁻¹ + 2 * st * (‖deriv v x‖ / x)
  have hg_int : IntegrableOn g_dom (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_inv_sq.const_mul (2 * st * (|a| + M))).add
      ((integrableOn_Ioi_norm_div_x_of_memLp hv.memLp_deriv).const_mul (2 * st))
  have hc_st : ‖2 * I * (st : ℂ)‖ ≤ 2 * st := by
    simp [Real.norm_of_nonneg hst_pos.le]
  have hbound : ∀ x ∈ Ioi (1 : ℝ), ‖-(R_C x).re‖ ≤ g_dom x := fun x hx ↦ by
    have hx_pos : 0 < x := zero_lt_one.trans hx
    have hNj : ‖N x j‖ ≤ 1 := (norm_tangent_and_normal_le_one (hframe x) j).2
    have haw : ‖(a : ℂ) + v x‖ ≤ |a| + M :=
      (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hv_le x])
    have hb1 := norm_scaled_term_le (-(2 * I * (st : ℂ))) (2 * st) (by rwa [norm_neg]) hx_pos
      (by positivity) zero_le_one (norm_quadPhase_neg t x) haw hNj 2
    have hb2 := norm_scaled_term_le (2 * I * (st : ℂ)) (2 * st) hc_st hx_pos
      (norm_nonneg (deriv v x)) zero_le_one (norm_quadPhase_neg t x) le_rfl hNj 1
    calc ‖-(R_C x).re‖ = |(R_C x).re| := by rw [norm_neg, Real.norm_eq_abs]
      _ ≤ ‖R_C x‖ := Complex.abs_re_le_norm _
      _ ≤ _ + _ := norm_add_le _ _
      _ ≤ g_dom x := by
        dsimp only [g_dom, R_C, E_neg]
        simp only [pow_one] at hb2 ⊢
        rw [div_eq_mul_inv ‖deriv v x‖ x]; linarith
  obtain ⟨L, hL⟩ := exists_tendsto_atTop_of_hasDerivAt_of_norm_le hderiv hg_int hbound
  have hB_zero : Tendsto B atTop (𝓝 0) := by
    have hinv_0 : Tendsto (fun x : ℝ ↦ 2 * st * (|a| + M) * x⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (2 * st * (|a| + M))
    refine squeeze_zero_norm' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_) hinv_0
    have hNj : ‖N x j‖ ≤ 1 := (norm_tangent_and_normal_le_one (hframe x) j).2
    have haw : ‖(a : ℂ) + v x‖ ≤ |a| + M :=
      (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hv_le x])
    have hb := norm_scaled_term_le (2 * I * (st : ℂ)) (2 * st) hc_st hx (by positivity)
      zero_le_one (norm_quadPhase_neg t x) haw hNj 1
    simp only [pow_one, mul_one] at hb
    refine (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans ?_)
    dsimp only [C_B, E_neg]
    simpa only [pow_one] using hb
  exact ⟨L, by simpa using hL.add hB_zero⟩

private noncomputable def normalPhase1 (a t x : ℝ) : ℂ :=
  Complex.exp (I * ((x : ℂ) ^ 2 / (4 * (t : ℂ)))) * Complex.exp (I * (modulationPhase a t x : ℂ))

private noncomputable def normalPhase2 (a t x : ℝ) : ℂ :=
  Complex.exp (I * ((x : ℂ) ^ 2 / (4 * (t : ℂ)))) * normalPhase1 a t x

private lemma norm_normalPhase1 (a t x : ℝ) : ‖normalPhase1 a t x‖ = 1 := by
  rw [normalPhase1, norm_mul, norm_quadPhase_pos, norm_cexp_I_mul_real, mul_one]

private lemma norm_normalPhase2 (a t x : ℝ) : ‖normalPhase2 a t x‖ = 1 := by
  rw [normalPhase2, norm_mul, norm_quadPhase_pos, norm_normalPhase1, mul_one]

private noncomputable def normalCorrector1 (a t : ℝ) (v : ℝ → ℂ) (T : ℝ → Fin 3 → ℝ)
    (j : Fin 3) (x : ℝ) : ℂ :=
  (2 * I * (Real.sqrt t : ℂ) * ((x : ℂ) ^ 1)⁻¹) * normalPhase1 a t x *
    ((a : ℂ) + starRingEnd ℂ (v x)) * (T x j : ℂ)

private noncomputable def normalCorrector2 (a t : ℝ) (v : ℝ → ℂ) (N : ℝ → Fin 3 → ℂ)
    (j : Fin 3) (x : ℝ) : ℂ :=
  ((t : ℂ) * ((x : ℂ) ^ 2)⁻¹) * normalPhase2 a t x *
    ((a : ℂ) + starRingEnd ℂ (v x)) ^ 2 * starRingEnd ℂ (N x j)

private noncomputable def normalRemainder (a t : ℝ) (u : ℝ → ℝ → ℂ) (v : ℝ → ℂ)
    (T : ℝ → Fin 3 → ℝ) (N : ℝ → Fin 3 → ℂ) (j : Fin 3) (x : ℝ) : ℂ :=
  let st : ℂ := (Real.sqrt t : ℂ)
  let w : ℂ := (a : ℂ) + starRingEnd ℂ (v x)
  let M_ph : ℂ := Complex.exp (I * (modulationPhase a t x : ℂ));
  -(((-(2 * I * st) * ((x : ℂ) ^ 2)⁻¹) * normalPhase1 a t x * w * (T x j : ℂ)) +
    ((-(2 * (a : ℂ) ^ 2 * st) * ((x : ℂ) ^ 2)⁻¹) * normalPhase1 a t x * w * (T x j : ℂ)) +
    ((2 * I * st * ((x : ℂ) ^ 1)⁻¹) * normalPhase1 a t x * starRingEnd ℂ (deriv v x) *
      (T x j : ℂ)) +
    ((I * (x : ℂ)⁻¹) * ((a : ℂ) * (v x + starRingEnd ℂ (v x)) + v x * starRingEnd ℂ (v x)) *
      (M_ph * N x j))) +
    (((-(2 * (t : ℂ)) * ((x : ℂ) ^ 3)⁻¹) * normalPhase2 a t x * w ^ 2 * starRingEnd ℂ (N x j)) +
      (((I * (a : ℂ) ^ 2 * (t : ℂ)) * ((x : ℂ) ^ 3)⁻¹) * normalPhase2 a t x * w ^ 2 *
        starRingEnd ℂ (N x j)) +
      ((2 * (t : ℂ) * ((x : ℂ) ^ 2)⁻¹) * normalPhase2 a t x * (w * starRingEnd ℂ (deriv v x)) *
        starRingEnd ℂ (N x j)) +
      (((t : ℂ) * ((x : ℂ) ^ 2)⁻¹) * normalPhase2 a t x * w ^ 2 *
        (-(starRingEnd ℂ (pseudoConformalNLS a u t x) * (T x j : ℂ)))))

private lemma hasDerivAt_normal_corrected {a t : ℝ} (ht : 0 < t)
    {u : ℝ → ℝ → ℂ} {v : ℝ → ℂ} (hv_eq : v = fun x ↦ u (1 / t) (x / t)) (hv : IsSobolevH1 v)
    {T : ℝ → Fin 3 → ℝ} {N : ℝ → Fin 3 → ℂ}
    (hsys : ∀ x : ℝ, SatisfiesHasimotoSpaceSystem (pseudoConformalNLS a u t) T N x)
    (j : Fin 3) {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun y ↦ modulatedNormal a t y (N y) j - normalCorrector1 a t v T j y +
        normalCorrector2 a t v N j y)
      (normalRemainder a t u v T N j x) x := by
  have hx_ne_r : x ≠ 0 := hx.ne'
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_ne_r
  have hst_ne : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have ht_eq_sq : (t : ℂ) = (Real.sqrt t : ℂ) ^ 2 := by norm_cast; exact (Real.sq_sqrt ht.le).symm
  rcases satisfiesHasimotoSpaceSystem_iff.mp (hsys x) with ⟨hTx, hNx⟩
  let M_ph : ℂ := Complex.exp (I * (modulationPhase a t x : ℂ))
  let w : ℝ → ℂ := fun y ↦ (a : ℂ) + starRingEnd ℂ (v y)
  have hNmod_d : HasDerivAt (fun y ↦ modulatedNormal a t y (N y) j)
      (-(M_ph * pseudoConformalNLS a u t x * (T x j : ℂ)) +
        (I * (a : ℂ) ^ 2 * (x : ℂ)⁻¹) * (M_ph * N x j)) x := by
    refine ((hasDerivAt_pi.mp (hasDerivAt_modulatedNormal_x a ht hx_ne_r hNx)) j).congr_deriv ?_
    rw [normalSpaceRHS_def]
    simp only [M_ph, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, ofRealVec_apply]
    push_cast; ring
  have hF₁_d : HasDerivAt (normalPhase1 a t)
      ((I * (x : ℂ) / (2 * (t : ℂ)) + I * ((a ^ 2 / x : ℝ) : ℂ)) * normalPhase1 a t x) x :=
    ((hasDerivAt_quadPhase_pos t x).fun_mul
      (hasDerivAt_cexp_modulationPhase_x a ht hx_ne_r)).congr_deriv
      (by simp only [normalPhase1]; ring)
  have hF₂_d : HasDerivAt (normalPhase2 a t)
      ((I * (x : ℂ) / (t : ℂ) + I * ((a ^ 2 / x : ℝ) : ℂ)) * normalPhase2 a t x) x :=
    ((hasDerivAt_quadPhase_pos t x).fun_mul hF₁_d).congr_deriv (by simp only [normalPhase2]; ring)
  have hw_d : HasDerivAt w (starRingEnd ℂ (deriv v x)) x :=
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hv.hasDerivAt_deriv x)).const_add (a : ℂ)
  have hw2_d : HasDerivAt (fun y ↦ w y ^ 2) (2 * w x * starRingEnd ℂ (deriv v x)) x :=
    (hw_d.fun_pow 2).congr_deriv (by ring)
  have hTc_d : HasDerivAt (fun y : ℝ ↦ (T y j : ℂ))
      ((tangentSpaceRHS (pseudoConformalNLS a u t x) (N x) j : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_pi.mp hTx) j)
  have hNc_d : HasDerivAt (fun y : ℝ ↦ starRingEnd ℂ (N y j))
      (-(starRingEnd ℂ (pseudoConformalNLS a u t x) * (T x j : ℂ))) x :=
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_pi.mp hNx) j)).congr_deriv
      (by rw [normalSpaceRHS_def]; simp [Complex.conj_ofReal])
  have hinv1 : HasDerivAt (fun y : ℝ ↦ 2 * I * (Real.sqrt t : ℂ) * ((y : ℂ) ^ 1)⁻¹)
      (-(2 * I * (Real.sqrt t : ℂ) * ((x : ℂ) ^ 2)⁻¹)) x := by
    simpa only [pow_one] using hasDerivAt_const_mul_inv (2 * I * (Real.sqrt t : ℂ)) hx_ne
  have hW₁_d : HasDerivAt (normalCorrector1 a t v T j) _ x :=
    (((hinv1.fun_mul hF₁_d).fun_mul hw_d).fun_mul hTc_d)
  have hW₂_d : HasDerivAt (normalCorrector2 a t v N j) _ x :=
    ((((hasDerivAt_const_mul_inv_sq (t : ℂ) hx_ne).fun_mul hF₂_d).fun_mul hw2_d).fun_mul hNc_d)
  refine ((hNmod_d.sub hW₁_d).add hW₂_d).congr_deriv ?_
  have hvx : u (1 / t) (x / t) = v x := congrFun hv_eq.symm x
  have hTre_eq : ((tangentSpaceRHS (pseudoConformalNLS a u t x) (N x) j : ℝ) : ℂ) =
      (starRingEnd ℂ (pseudoConformalNLS a u t x) * N x j +
        pseudoConformalNLS a u t x * starRingEnd ℂ (N x j)) / 2 := by
    rw [tangentSpaceRHS_def, reVec_apply, Pi.smul_apply, smul_eq_mul]
    set z : ℂ := starRingEnd ℂ (pseudoConformalNLS a u t x) * N x j
    rw [show pseudoConformalNLS a u t x * starRingEnd ℂ (N x j) = starRingEnd ℂ z by simp [z]]
    apply Complex.ext <;> simp [div_eq_mul_inv]; ring
  have hW1_main :
      (2 * I * (Real.sqrt t : ℂ) * ((x : ℂ) ^ 1)⁻¹) *
        ((I * (x : ℂ) / (2 * (t : ℂ)) + I * ((a ^ 2 / x : ℝ) : ℂ)) * normalPhase1 a t x) *
        w x * (T x j : ℂ) =
      -(M_ph * pseudoConformalNLS a u t x * (T x j : ℂ)) +
        (-(2 * (a : ℂ) ^ 2 * (Real.sqrt t : ℂ)) * ((x : ℂ) ^ 2)⁻¹) *
          normalPhase1 a t x * w x * (T x j : ℂ) := by
    rw [pseudoConformalNLS_def, hvx, normalPhase1, ht_eq_sq]
    dsimp only [M_ph, w]; push_cast; field_simp [hx_ne, hst_ne]; ring_nf; rw [Complex.I_sq]; ring
  have hW1_T :
      (2 * I * (Real.sqrt t : ℂ) * ((x : ℂ) ^ 1)⁻¹) * normalPhase1 a t x * w x *
        ((tangentSpaceRHS (pseudoConformalNLS a u t x) (N x) j : ℝ) : ℂ) =
      (I * (x : ℂ)⁻¹) * (a : ℂ) ^ 2 * (M_ph * N x j) +
        (I * (x : ℂ)⁻¹) *
          ((a : ℂ) * (v x + starRingEnd ℂ (v x)) + v x * starRingEnd ℂ (v x)) *
          (M_ph * N x j) +
        (I * (x : ℂ)⁻¹) * normalPhase2 a t x * w x ^ 2 * starRingEnd ℂ (N x j) := by
    rw [hTre_eq, conj_pseudoConformalNLS, pseudoConformalNLS_def, hvx, normalPhase2, normalPhase1]
    have hpeq := quadPhase_pos_mul_neg t x
    dsimp only [M_ph, w]
    set Ep := Complex.exp (I * ((x : ℂ) ^ 2 / (4 * (t : ℂ))))
    set En := Complex.exp (-I * ((x : ℂ) ^ 2 / (4 * (t : ℂ))))
    field_simp [hx_ne, hst_ne]
    linear_combination (((a : ℂ) + starRingEnd ℂ (v x)) * ((a : ℂ) + v x) * N x j) * hpeq
  have hW2_main :
      ((t : ℂ) * ((x : ℂ) ^ 2)⁻¹) *
        ((I * (x : ℂ) / (t : ℂ) + I * ((a ^ 2 / x : ℝ) : ℂ)) * normalPhase2 a t x) *
        w x ^ 2 * starRingEnd ℂ (N x j) =
      (I * (x : ℂ)⁻¹) * normalPhase2 a t x * w x ^ 2 * starRingEnd ℂ (N x j) +
        ((I * (a : ℂ) ^ 2 * (t : ℂ)) * ((x : ℂ) ^ 3)⁻¹) * normalPhase2 a t x * w x ^ 2 *
          starRingEnd ℂ (N x j) := by
    push_cast; field_simp [hx_ne, ht_ne]
  dsimp only [normalRemainder, M_ph, w]
  linear_combination -hW1_main - hW1_T + hW2_main

private lemma norm_normalRemainder_le {a t : ℝ} (ht : 0 < t)
    {u : ℝ → ℝ → ℂ} {v : ℝ → ℂ} (hv_eq : v = fun x ↦ u (1 / t) (x / t))
    {M : ℝ} (hM0 : 0 ≤ M) (hv_le : ∀ x, ‖v x‖ ≤ M)
    {T : ℝ → Fin 3 → ℝ} {N : ℝ → Fin 3 → ℂ}
    (hframe : ∀ x, IsOrthonormalFrame (T x) (N x)) (j : Fin 3) {x : ℝ} (hx : x ∈ Ioi (1 : ℝ)) :
    ‖normalRemainder a t u v T N j x‖ ≤
      (2 * Real.sqrt t * (|a| + M) + 2 * a ^ 2 * Real.sqrt t * (|a| + M) +
          2 * t * (|a| + M) ^ 2 + a ^ 2 * t * (|a| + M) ^ 2 + Real.sqrt t * (|a| + M) ^ 3) *
        (x ^ 2)⁻¹ + (2 * Real.sqrt t + 2 * t * (|a| + M)) * (‖deriv v x‖ / x) +
      2 * |a| * (‖v x‖ / x) + ‖v x‖ ^ 2 / x := by
  have hx1 : 1 < x := hx
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  let st : ℝ := Real.sqrt t
  have hst_pos : 0 < st := Real.sqrt_pos.mpr ht
  let K : ℝ := |a| + M
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨hTj_abs, hNj⟩ := norm_tangent_and_normal_le_one (hframe x) j
  have hTj : ‖(T x j : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using hTj_abs
  have hNconj : ‖starRingEnd ℂ (N x j)‖ ≤ 1 := by simpa using hNj
  have hWx : ‖(a : ℂ) + starRingEnd ℂ (v x)‖ ≤ K :=
    (norm_add_le _ _).trans (by
      rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]; linarith [hv_le x])
  have hWx2 : ‖((a : ℂ) + starRingEnd ℂ (v x)) ^ 2‖ ≤ K ^ 2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hWx 2
  have hx3_le : (x ^ 3)⁻¹ ≤ (x ^ 2)⁻¹ := inv_anti₀ (pow_pos hx_pos 2) (by nlinarith [sq_nonneg x])
  have hx2_le_x1 : (x ^ 2)⁻¹ ≤ x⁻¹ := inv_anti₀ hx_pos (by nlinarith)
  have hWdv : ‖((a : ℂ) + starRingEnd ℂ (v x)) * starRingEnd ℂ (deriv v x)‖ ≤ K * ‖deriv v x‖ := by
    rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right hWx (norm_nonneg _)
  have hψT_le : ‖-(starRingEnd ℂ (pseudoConformalNLS a u t x) * (T x j : ℂ))‖ ≤ K / st := by
    rw [norm_neg, norm_mul, conj_pseudoConformalNLS, congrFun hv_eq.symm x, norm_mul, norm_div,
      norm_quadPhase_neg, Complex.norm_real, Real.norm_of_nonneg hst_pos.le, one_div,
      inv_mul_eq_div]
    have hav : ‖(a : ℂ) + v x‖ ≤ K :=
      (norm_add_le _ _).trans (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hv_le x])
    calc (‖(a : ℂ) + v x‖ / st) * ‖(T x j : ℂ)‖ ≤ (K / st) * 1 :=
          mul_le_mul (div_le_div_of_nonneg_right hav hst_pos.le) hTj (norm_nonneg _) (by positivity)
      _ = K / st := mul_one _
  have hb1 := norm_scaled_term_le (-(2 * I * (st : ℂ))) (2 * st)
    (by simp [Real.norm_of_nonneg hst_pos.le]) hx_pos hK0 zero_le_one
    (norm_normalPhase1 a t x) hWx hTj 2
  have hb2 := norm_scaled_term_le (-(2 * (a : ℂ) ^ 2 * (st : ℂ))) (2 * a ^ 2 * st)
    (by simp [sq_abs, Real.norm_of_nonneg hst_pos.le]) hx_pos hK0 zero_le_one
    (norm_normalPhase1 a t x) hWx hTj 2
  have hb3 := norm_scaled_term_le (2 * I * (st : ℂ)) (2 * st)
    (by simp [Real.norm_of_nonneg hst_pos.le]) hx_pos (norm_nonneg (deriv v x))
    zero_le_one (norm_normalPhase1 a t x) (by rw [Complex.norm_conj]) hTj 1
  have hb5 := norm_scaled_term_le (-(2 * (t : ℂ))) (2 * t)
    (by simp [Real.norm_of_nonneg ht.le]) hx_pos (sq_nonneg K) zero_le_one
    (norm_normalPhase2 a t x) hWx2 hNconj 3
  have hb6 := norm_scaled_term_le (I * (a : ℂ) ^ 2 * (t : ℂ)) (a ^ 2 * t)
    (by simp [sq_abs, Real.norm_of_nonneg ht.le]) hx_pos (sq_nonneg K) zero_le_one
    (norm_normalPhase2 a t x) hWx2 hNconj 3
  have hb7 := norm_scaled_term_le (2 * (t : ℂ)) (2 * t)
    (by simp [Real.norm_of_nonneg ht.le]) hx_pos
    (mul_nonneg hK0 (norm_nonneg (deriv v x))) zero_le_one (norm_normalPhase2 a t x) hWdv hNconj 2
  have hb8 := norm_scaled_term_le (t : ℂ) t
    (by simp [Real.norm_of_nonneg ht.le]) hx_pos (sq_nonneg K) (div_nonneg hK0 hst_pos.le)
    (norm_normalPhase2 a t x) hWx2 hψT_le 2
  have hb4 : ‖(I * (x : ℂ)⁻¹) *
        ((a : ℂ) * (v x + starRingEnd ℂ (v x)) + v x * starRingEnd ℂ (v x)) *
        (Complex.exp (I * (modulationPhase a t x : ℂ)) * N x j)‖ ≤
      2 * |a| * (‖v x‖ / x) + ‖v x‖ ^ 2 / x := by
    have hmid : ‖(a : ℂ) * (v x + starRingEnd ℂ (v x)) + v x * starRingEnd ℂ (v x)‖ ≤
        2 * |a| * ‖v x‖ + ‖v x‖ ^ 2 := by
      calc _ ≤ ‖(a : ℂ) * (v x + starRingEnd ℂ (v x))‖ + ‖v x * starRingEnd ℂ (v x)‖ :=
            norm_add_le _ _
        _ ≤ |a| * (‖v x‖ + ‖starRingEnd ℂ (v x)‖) + ‖v x‖ * ‖starRingEnd ℂ (v x)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg a)) le_rfl
        _ = 2 * |a| * ‖v x‖ + ‖v x‖ ^ 2 := by rw [Complex.norm_conj]; ring
    have hNmod : ‖Complex.exp (I * (modulationPhase a t x : ℂ)) * N x j‖ ≤ 1 := by
      rw [norm_mul, norm_cexp_I_mul_real, one_mul]; exact hNj
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hx_pos.le]
    have hp := mul_le_mul (mul_le_mul_of_nonneg_left hmid (inv_nonneg.mpr hx_pos.le)) hNmod
      (norm_nonneg _) (by positivity)
    linarith [show x⁻¹ * (2 * |a| * ‖v x‖ + ‖v x‖ ^ 2) * 1 =
      2 * |a| * (‖v x‖ / x) + ‖v x‖ ^ 2 / x by ring]
  have hb5' := mul_le_mul_of_nonneg_left hx3_le (by positivity : 0 ≤ 2 * t * K ^ 2 * 1)
  have hb6' := mul_le_mul_of_nonneg_left hx3_le (by positivity : 0 ≤ a ^ 2 * t * K ^ 2 * 1)
  have hb7' : 2 * t * (K * ‖deriv v x‖) * 1 * (x ^ 2)⁻¹ ≤ 2 * t * K * (‖deriv v x‖ / x) := by
    rw [div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_left hx2_le_x1 (by positivity : 0 ≤ 2 * t * K * ‖deriv v x‖)]
  have hb8_eq : t * K ^ 2 * (K / st) * (x ^ 2)⁻¹ = st * K ^ 3 * (x ^ 2)⁻¹ := by
    calc t * K ^ 2 * (K / st) * (x ^ 2)⁻¹
        = st ^ 2 * K ^ 2 * (K / st) * (x ^ 2)⁻¹ := by rw [Real.sq_sqrt ht.le]
      _ = st * K ^ 3 * (x ^ 2)⁻¹ := by field_simp [hst_pos.ne']
  have hb3_eq : 2 * st * ‖deriv v x‖ * 1 * (x ^ 1)⁻¹ = 2 * st * (‖deriv v x‖ / x) := by
    rw [pow_one, div_eq_mul_inv]; ring
  dsimp only [normalRemainder]
  refine (norm_neg_sum4_add_sum4_le _ _ _ _ _ _ _ _).trans ?_
  linarith

private lemma exists_tendsto_atTop_pair {a t : ℝ} (ht : 0 < t)
    {u : ℝ → ℝ → ℂ} (hu : IsSobolevH1 (u (1 / t)))
    {T : ℝ → Fin 3 → ℝ} {N : ℝ → Fin 3 → ℂ}
    (hsys : ∀ x : ℝ, SatisfiesHasimotoSpaceSystem (pseudoConformalNLS a u t) T N x)
    (hframe : ∀ x : ℝ, IsOrthonormalFrame (T x) (N x)) :
    (∃ T_plus : Fin 3 → ℝ, Tendsto T atTop (𝓝 T_plus)) ∧
      (∃ N_plus : Fin 3 → ℂ, Tendsto (fun x ↦ modulatedNormal a t x (N x)) atTop (𝓝 N_plus)) := by
  let v : ℝ → ℂ := fun x ↦ u (1 / t) (x / t)
  have hv : IsSobolevH1 v := by
    simpa only [v, div_eq_inv_mul] using hu.comp_mul_left (inv_ne_zero ht.ne')
  obtain ⟨M, hM0, hv_le⟩ := hv.exists_norm_le
  refine ⟨exists_tendsto_tangent_atTop ht rfl hv hM0 hv_le hsys hframe, ?_⟩
  let st : ℝ := Real.sqrt t
  have hst_pos : 0 < st := Real.sqrt_pos.mpr ht
  let K : ℝ := |a| + M
  have hK0 : 0 ≤ K := by positivity
  suffices hcoord : ∀ j : Fin 3,
      ∃ L : ℂ, Tendsto (fun x ↦ modulatedNormal a t x (N x) j) atTop (𝓝 L) by
    choose N_plus hN_plus using hcoord; exact ⟨N_plus, tendsto_pi_nhds.mpr hN_plus⟩
  intro j
  let C_inv2 : ℝ :=
    2 * st * K + 2 * a ^ 2 * st * K + 2 * t * K ^ 2 + a ^ 2 * t * K ^ 2 + st * K ^ 3
  let C_dv : ℝ := 2 * st + 2 * t * K
  let g_dom : ℝ → ℝ := fun x ↦
    C_inv2 * (x ^ 2)⁻¹ + C_dv * (‖deriv v x‖ / x) + 2 * |a| * (‖v x‖ / x) + ‖v x‖ ^ 2 / x
  have hg_int : IntegrableOn g_dom (Ioi (1 : ℝ)) :=
    (((integrableOn_Ioi_inv_sq.const_mul C_inv2).add
      ((integrableOn_Ioi_norm_div_x_of_memLp hv.memLp_deriv).const_mul C_dv)).add
      ((integrableOn_Ioi_norm_div_x_of_memLp hv.memLp).const_mul (2 * |a|))).add
      (integrableOn_Ioi_norm_sq_div_x_of_memLp hv.memLp)
  obtain ⟨L, hL⟩ := exists_tendsto_atTop_of_hasDerivAt_of_norm_le
    (fun x hx ↦ hasDerivAt_normal_corrected ht (v := v) rfl hv hsys j (zero_lt_one.trans hx))
    hg_int (fun x hx ↦ norm_normalRemainder_le ht (v := v) rfl hM0 hv_le hframe j hx)
  have hW₁_zero : Tendsto (normalCorrector1 a t v T j) atTop (𝓝 0) := by
    have hinv1_0 : Tendsto (fun x : ℝ ↦ 2 * st * K * x⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (2 * st * K)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero_norm' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_) hinv1_0
    have hTj : ‖(T x j : ℂ)‖ ≤ 1 := by
      simpa [Complex.norm_real] using (norm_tangent_and_normal_le_one (hframe x) j).1
    have hWx : ‖(a : ℂ) + starRingEnd ℂ (v x)‖ ≤ K :=
      (norm_add_le _ _).trans (by
        rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]; linarith [hv_le x])
    have hb := norm_scaled_term_le (2 * I * (st : ℂ)) (2 * st)
      (by simp [Real.norm_of_nonneg hst_pos.le]) hx hK0 zero_le_one
      (norm_normalPhase1 a t x) hWx hTj 1
    simp only [pow_one, mul_one] at hb
    refine (Real.norm_of_nonneg (norm_nonneg _)).trans_le ?_
    dsimp only [normalCorrector1]
    simpa only [pow_one] using hb
  have hW₂_zero : Tendsto (normalCorrector2 a t v N j) atTop (𝓝 0) := by
    have hinv2_0 : Tendsto (fun x : ℝ ↦ t * K ^ 2 * (x ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa [inv_pow] using (tendsto_inv_atTop_zero.pow 2).const_mul (t * K ^ 2)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero_norm' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_) hinv2_0
    have hNconj : ‖starRingEnd ℂ (N x j)‖ ≤ 1 := by
      simpa using (norm_tangent_and_normal_le_one (hframe x) j).2
    have hWx2 : ‖((a : ℂ) + starRingEnd ℂ (v x)) ^ 2‖ ≤ K ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by
        rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]; linarith [hv_le x])) 2
    have hb := norm_scaled_term_le (t : ℂ) t (by simp [Real.norm_of_nonneg ht.le]) hx
      (sq_nonneg K) zero_le_one (norm_normalPhase2 a t x) hWx2 hNconj 2
    rw [mul_one] at hb
    exact (Real.norm_of_nonneg (norm_nonneg _)).trans_le hb
  refine ⟨L, ?_⟩
  have hcomb := ((hL.add hW₁_zero).sub hW₂_zero).congr fun x ↦ by ring
  simpa only [add_zero, sub_zero] using hcomb

/-- **Two-Sided Spatial Asymptotic Limits of Hasimoto Frames**: for $t > 0$, $a \in \mathbb{R}$,
and $u(1 / t) \in H^1(\mathbb{R})$, every global solution $(T, N)$ of the spatial Hasimoto system
for `pseudoConformalNLS a u t` that is an orthonormal frame at some $x_0 \in \mathbb{R}$ admits
limits $(T^{+\infty}, N^{+\infty})$ as $x \to +\infty$ and $(T^{-\infty}, N^{-\infty})$ as
$x \to -\infty$ (after $e^{i \Phi(a, t, x)}$ normal modulation), both of which are orthonormal
frames. -/
theorem exists_tendsto_hasimoto_frame_atTop_atBot {a t : ℝ} (ht : 0 < t)
    {u : ℝ → ℝ → ℂ} (hu : IsSobolevH1 (u (1 / t)))
    {T : ℝ → Fin 3 → ℝ} {N : ℝ → Fin 3 → ℂ}
    (hsys : ∀ x : ℝ, SatisfiesHasimotoSpaceSystem (pseudoConformalNLS a u t) T N x)
    {x₀ : ℝ} (hframe₀ : IsOrthonormalFrame (T x₀) (N x₀)) :
    ∃ (T_plus T_minus : Fin 3 → ℝ) (N_plus N_minus : Fin 3 → ℂ),
      IsOrthonormalFrame T_plus N_plus ∧ IsOrthonormalFrame T_minus N_minus ∧
      Tendsto T atTop (𝓝 T_plus) ∧ Tendsto T atBot (𝓝 T_minus) ∧
      Tendsto (fun x ↦ modulatedNormal a t x (N x)) atTop (𝓝 N_plus) ∧
      Tendsto (fun x ↦ modulatedNormal a t x (N x)) atBot (𝓝 N_minus) := by
  have hframe : ∀ x : ℝ, IsOrthonormalFrame (T x) (N x) :=
    isOrthonormalFrame_of_satisfiesHasimotoSpaceSystem hsys hframe₀
  obtain ⟨⟨T_plus, hT_plus⟩, ⟨N_plus, hN_plus⟩⟩ := exists_tendsto_atTop_pair ht hu hsys hframe
  let u_ref : ℝ → ℝ → ℂ := fun τ y ↦ -u τ (-y)
  let T_ref : ℝ → Fin 3 → ℝ := fun x ↦ T (-x)
  let N_ref : ℝ → Fin 3 → ℂ := fun x ↦ N (-x)
  have hu_ref : IsSobolevH1 (u_ref (1 / t)) := by
    simpa [u_ref] using (hu.comp_mul_left (by norm_num : (-1 : ℝ) ≠ 0)).neg
  have hψ_ref : ∀ x : ℝ, pseudoConformalNLS (-a) u_ref t x = -pseudoConformalNLS a u t (-x) :=
    fun x ↦ by
      rw [pseudoConformalNLS_def, pseudoConformalNLS_def]
      simp only [u_ref, neg_div, map_neg, Complex.ofReal_neg, neg_sq]; ring
  have hsys_ref : ∀ x : ℝ, SatisfiesHasimotoSpaceSystem (pseudoConformalNLS (-a) u_ref t)
      T_ref N_ref x := fun x ↦ by
    rcases satisfiesHasimotoSpaceSystem_iff.mp (hsys (-x)) with ⟨hTnx, hNnx⟩
    rw [satisfiesHasimotoSpaceSystem_iff, hψ_ref x]
    have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1 : ℝ) x := (hasDerivAt_id x).neg
    refine ⟨hasDerivAt_pi.mpr fun j ↦ ?_, hasDerivAt_pi.mpr fun j ↦ ?_⟩
    · exact (((hasDerivAt_pi.mp hTnx) j).scomp x hneg).congr_deriv
        (by rw [tangentSpaceRHS_def, tangentSpaceRHS_def]; simp [N_ref])
    · exact (((hasDerivAt_pi.mp hNnx) j).scomp x hneg).congr_deriv
        (by rw [normalSpaceRHS_def, normalSpaceRHS_def]; simp [T_ref])
  obtain ⟨⟨T_minus, hT_ref_top⟩, ⟨N_minus, hN_ref_top⟩⟩ :=
    exists_tendsto_atTop_pair ht hu_ref hsys_ref (fun x ↦ hframe (-x))
  have hT_minus : Tendsto T atBot (𝓝 T_minus) := by
    simpa [Function.comp_def, T_ref] using hT_ref_top.comp tendsto_neg_atBot_atTop
  have hmod_ref : ∀ x : ℝ, modulatedNormal (-a) t x (N_ref x) =
      modulatedNormal a t (-x) (N (-x)) := fun x ↦ by
    ext j; simp only [modulatedNormal_apply, modulationPhase_def, N_ref, neg_sq, abs_neg]
  have hN_minus : Tendsto (fun x ↦ modulatedNormal a t x (N x)) atBot (𝓝 N_minus) := by
    have h1 : Tendsto (fun x ↦ modulatedNormal a t (-x) (N (-x))) atTop (𝓝 N_minus) := by
      simpa [hmod_ref] using hN_ref_top
    simpa [Function.comp_def] using h1.comp tendsto_neg_atBot_atTop
  have hmod_frame : ∀ x : ℝ, IsOrthonormalFrame (T x) (modulatedNormal a t x (N x)) := fun x ↦
    (isOrthonormalFrame_modulatedNormal_iff a t x (T x) (N x)).mpr (hframe x)
  exact ⟨T_plus, T_minus, N_plus, N_minus,
    IsOrthonormalFrame.of_tendsto hT_plus hN_plus (Eventually.of_forall hmod_frame),
    IsOrthonormalFrame.of_tendsto hT_minus hN_minus (Eventually.of_forall hmod_frame),
    hT_plus, hT_minus, hN_plus, hN_minus⟩

/-- Oriented refinement of `exists_tendsto_hasimoto_frame_atTop_atBot`: when `(T x₀, N x₀)` is a
right-handed oriented orthonormal frame, both asymptotic limit frames $(T^{+\infty}, N^{+\infty})$
and $(T^{-\infty}, N^{-\infty})$ are right-handed oriented orthonormal frames. -/
theorem exists_tendsto_oriented_hasimoto_frame_atTop_atBot {a t : ℝ} (ht : 0 < t)
    {u : ℝ → ℝ → ℂ} (hu : IsSobolevH1 (u (1 / t)))
    {T : ℝ → Fin 3 → ℝ} {N : ℝ → Fin 3 → ℂ}
    (hsys : ∀ x : ℝ, SatisfiesHasimotoSpaceSystem (pseudoConformalNLS a u t) T N x)
    {x₀ : ℝ} (hframe₀ : IsOrientedOrthonormalFrame (T x₀) (N x₀)) :
    ∃ (T_plus T_minus : Fin 3 → ℝ) (N_plus N_minus : Fin 3 → ℂ),
      IsOrientedOrthonormalFrame T_plus N_plus ∧ IsOrientedOrthonormalFrame T_minus N_minus ∧
      Tendsto T atTop (𝓝 T_plus) ∧ Tendsto T atBot (𝓝 T_minus) ∧
      Tendsto (fun x ↦ modulatedNormal a t x (N x)) atTop (𝓝 N_plus) ∧
      Tendsto (fun x ↦ modulatedNormal a t x (N x)) atBot (𝓝 N_minus) := by
  have horient : ∀ x : ℝ, IsOrientedOrthonormalFrame (T x) (N x) :=
    isOrientedOrthonormalFrame_of_satisfiesHasimotoSpaceSystem hsys hframe₀
  obtain ⟨T_plus, T_minus, N_plus, N_minus, _, _, hT_plus, hT_minus, hN_plus, hN_minus⟩ :=
    exists_tendsto_hasimoto_frame_atTop_atBot ht hu hsys hframe₀.isOrthonormalFrame
  have hmod_orient : ∀ x : ℝ, IsOrientedOrthonormalFrame (T x) (modulatedNormal a t x (N x)) :=
    fun x ↦ by
      rw [show modulatedNormal a t x (N x) =
        Complex.exp (I * (modulationPhase a t x : ℂ)) • N x from
        funext (modulatedNormal_apply a t x (N x))]
      exact (horient x).cexp_I_mul_smul (modulationPhase a t x)
  exact ⟨T_plus, T_minus, N_plus, N_minus,
    IsOrientedOrthonormalFrame.of_tendsto hT_plus hN_plus (Eventually.of_forall hmod_orient),
    IsOrientedOrthonormalFrame.of_tendsto hT_minus hN_minus (Eventually.of_forall hmod_orient),
    hT_plus, hT_minus, hN_plus, hN_minus⟩

end SpatialAsymptotics

/-! ### 3. Plancherel Weighted $H^1$ Fourier Identity and $H^{4,2}(\mathbb{R})$ Gaussian Witness -/

section PlancherelAndGaussian

open Complex Filter MeasureTheory SchwartzMap Set
open scoped ContDiff ComplexInnerProductSpace FourierTransform Real Topology

/-- Differentiation-to-multiplication law $\widehat{f'}(\xi) = i \xi \widehat{f}(\xi)$ for
$f \in H^1(\mathbb{R})$ with $f, f' \in L^1(\mathbb{R})$. -/
theorem spatialFourierTransform_deriv_of_integrable {f : ℝ → ℂ} (hf : IsSobolevH1 f)
    (hf_int : Integrable f) (hf'_int : Integrable (deriv f)) (ξ : ℝ) :
    spatialFourierTransform (deriv f) ξ = Complex.I * (ξ : ℂ) * spatialFourierTransform f ξ := by
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-I * (x : ℂ) * (ξ : ℂ)) * f x
  let g' : ℝ → ℂ := fun x ↦ (-I * (ξ : ℂ)) * (Complex.exp (-I * (x : ℂ) * (ξ : ℂ)) * f x) +
    Complex.exp (-I * (x : ℂ) * (ξ : ℂ)) * deriv f x
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    have hcoe : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun y : ℝ ↦ -I * (y : ℂ) * (ξ : ℂ)) (-I * (ξ : ℂ)) x :=
      ((hcoe.const_mul (-I)).mul_const (ξ : ℂ)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (-I * (y : ℂ) * (ξ : ℂ)))
        ((-I * (ξ : ℂ)) * Complex.exp (-I * (x : ℂ) * (ξ : ℂ))) x := by
      simpa [mul_comm] using hlin.cexp
    exact (hexp.fun_mul (hf.hasDerivAt_deriv x)).congr_deriv (by dsimp only [g']; ring)
  have hg_int : Integrable g := (integrable_cexp_neg_I_mul_iff ξ).mpr hf_int
  have hg'_int1 := hg_int.const_mul (-I * (ξ : ℂ))
  have hg'_int2 := (integrable_cexp_neg_I_mul_iff ξ).mpr hf'_int
  have hzero : ∫ x : ℝ, g' x = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hg_deriv (hg'_int1.add hg'_int2) hg_int
  have hg'_split : g' = fun x : ℝ ↦
      (-I * (ξ : ℂ)) * (Complex.exp (-I * (x : ℂ) * (ξ : ℂ)) * f x) +
        Complex.exp (-I * (x : ℂ) * (ξ : ℂ)) * deriv f x := rfl
  rw [hg'_split, integral_add hg'_int1 hg'_int2, integral_const_mul,
    ← spatialFourierTransform_def, ← spatialFourierTransform_def] at hzero
  linear_combination hzero

private lemma coeFn_fourier_toLp_ae_eq {f : ℝ → ℂ} (hf_lp : MemLp f 2 volume)
    (hf_int : Integrable f) :
    ((𝓕 (hf_lp.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 f := by
  let F₂ : Lp ℂ 2 (volume : Measure ℝ) := hf_lp.toLp f
  let G₂ : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 F₂
  have hcont_Ff : Continuous (𝓕 f) := by
    rw [show 𝓕 f = fun η ↦ spatialFourierTransform f (2 * π * η) by
      ext η; rw [spatialFourierTransform_eq_fourier, mul_div_cancel_left₀ η Real.two_pi_pos.ne']]
    exact (continuous_spatialFourierTransform hf_int).comp (continuous_const.mul continuous_id)
  have hloc : LocallyIntegrable ((G₂ : ℝ → ℂ) - 𝓕 f) volume :=
    ((Lp.memLp G₂).locallyIntegrable one_le_two).sub hcont_Ff.locallyIntegrable
  have hzero : (G₂ : ℝ → ℂ) - 𝓕 f =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg_smooth hg_cpt ↦ ?_
    let φ : 𝓢(ℝ, ℂ) := (hg_cpt.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap (by fun_prop)
    have hφ_apply : ∀ x : ℝ, φ x = (g x : ℂ) := fun _ ↦ rfl
    have hint1 : Integrable (fun x : ℝ ↦ φ x • (G₂ : ℝ → ℂ) x) volume :=
      (((Lp.memLp G₂).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
        hg_smooth.continuous hg_cpt).congr
        (ae_of_all _ fun x ↦ by simp [hφ_apply, Complex.real_smul])
    have hint2 : Integrable (fun x : ℝ ↦ φ x • 𝓕 f x) volume :=
      (hcont_Ff.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        hg_smooth.continuous hg_cpt).congr
        (ae_of_all _ fun x ↦ by simp [hφ_apply, Complex.real_smul])
    have hG₂_int : ∫ x : ℝ, φ x • (G₂ : ℝ → ℂ) x = ∫ x : ℝ, (𝓕 φ) x • f x := by
      rw [← Lp.toTemperedDistribution_apply G₂ φ,
        (Lp.fourier_toTemperedDistribution_eq F₂).symm, TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply F₂ (𝓕 φ)]
      exact integral_congr_ae (hf_lp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    have hFf_int : ∫ x : ℝ, φ x • 𝓕 f x = ∫ x : ℝ, (𝓕 φ) x • f x := by
      have hflip := VectorFourier.integral_bilin_fourierIntegral_eq_flip
        (ContinuousLinearMap.lsmul ℂ ℂ) (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner (φ.integrable (μ := volume)) hf_int
      symm
      simpa using! hflip
    have hsub_int : ∫ x : ℝ, g x • ((G₂ : ℝ → ℂ) x - 𝓕 f x) =
        (∫ x : ℝ, φ x • (G₂ : ℝ → ℂ) x) - ∫ x : ℝ, φ x • 𝓕 f x := by
      rw [← integral_sub hint1 hint2]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [hφ_apply, Complex.real_smul, mul_sub])
    rw [Pi.sub_def]
    exact hsub_int.trans (by rw [hG₂_int, hFf_int, sub_self])
  exact hzero.mono fun x hx ↦ sub_eq_zero.mp hx

/-- $L^2(\mathbb{R})$ integrability of $\xi \mapsto \|\widehat{f}(\xi)\|^2$ for
$f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem integrable_norm_spatialFourierTransform_sq {f : ℝ → ℂ}
    (hf_lp : MemLp f 2 volume) (hf_int : Integrable f) :
    Integrable (fun ξ : ℝ ↦ ‖spatialFourierTransform f ξ‖ ^ 2) := by
  let G₂ : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (hf_lp.toLp f)
  have hG₂_sq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G₂)).mp (Lp.memLp G₂)
  have hFf_sq : Integrable (fun η : ℝ ↦ ‖𝓕 f η‖ ^ 2) :=
    hG₂_sq.congr ((coeFn_fourier_toLp_ae_eq hf_lp hf_int).mono fun η hη ↦ by dsimp only; rw [hη])
  exact (hFf_sq.comp_div Real.two_pi_pos.ne').congr
    (ae_of_all _ fun ξ ↦ by dsimp only; rw [← spatialFourierTransform_eq_fourier])

/-- Plancherel $L^2(\mathbb{R})$ identity
$\int_{\mathbb{R}} \|\widehat{f}(\xi)\|^2\,d\xi = 2\pi \int_{\mathbb{R}} \|f(x)\|^2\,dx$ for
$f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$. -/
theorem integral_norm_spatialFourierTransform_sq {f : ℝ → ℂ}
    (hf_lp : MemLp f 2 volume) (hf_int : Integrable f) :
    ∫ ξ : ℝ, ‖spatialFourierTransform f ξ‖ ^ 2 = 2 * Real.pi * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  let F₂ : Lp ℂ 2 (volume : Measure ℝ) := hf_lp.toLp f
  let G₂ : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 F₂
  have hplanch_inner : Complex.re ⟪G₂, G₂⟫ = Complex.re ⟪F₂, F₂⟫ :=
    congrArg Complex.re (Lp.inner_fourier_eq F₂ F₂)
  have hinner_eq : ∀ H : Lp ℂ 2 (volume : Measure ℝ),
      Complex.re ⟪H, H⟫ = ∫ x : ℝ, ‖(H : ℝ → ℂ) x‖ ^ 2 := fun H ↦ by
    rw [L2.inner_def]
    have hH_int : Integrable (fun a : ℝ ↦ ‖(H : ℝ → ℂ) a‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable H)).mp (Lp.memLp H)
    have hfun : (fun a : ℝ ↦ (⟪(H : ℝ → ℂ) a, (H : ℝ → ℂ) a⟫ : ℂ)) =
        fun a : ℝ ↦ Complex.ofRealCLM (‖(H : ℝ → ℂ) a‖ ^ 2) := by
      ext a; rw [inner_self_eq_norm_sq_to_K]; simp
    rw [hfun, Complex.ofRealCLM.integral_comp_comm hH_int, Complex.ofRealCLM_apply,
      Complex.ofReal_re]
  rw [hinner_eq G₂, hinner_eq F₂] at hplanch_inner
  have hFf_eq : ∫ η : ℝ, ‖𝓕 f η‖ ^ 2 = ∫ η : ℝ, ‖(G₂ : ℝ → ℂ) η‖ ^ 2 :=
    integral_congr_ae ((coeFn_fourier_toLp_ae_eq hf_lp hf_int).mono fun η hη ↦ by
      dsimp only; rw [hη])
  have hf_eq : ∫ x : ℝ, ‖(F₂ : ℝ → ℂ) x‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 :=
    integral_congr_ae (hf_lp.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  simp_rw [spatialFourierTransform_eq_fourier]
  rw [Measure.integral_comp_div (fun η : ℝ ↦ ‖𝓕 f η‖ ^ 2) (2 * π), smul_eq_mul,
    abs_of_pos Real.two_pi_pos, hFf_eq, hplanch_inner, hf_eq]

/-- Integrability of the weighted $H^1$ Fourier energy
$(1 + \xi^2)\|\widehat{f}(\xi)\|^2$ for $f \in H^1(\mathbb{R})$ with $f, f' \in L^1(\mathbb{R})$. -/
theorem integrable_one_add_sq_mul_norm_spatialFourierTransform_sq {f : ℝ → ℂ}
    (hf : IsSobolevH1 f) (hf_int : Integrable f) (hf'_int : Integrable (deriv f)) :
    Integrable (fun ξ : ℝ ↦ (1 + ξ ^ 2) * ‖spatialFourierTransform f ξ‖ ^ 2) := by
  refine ((integrable_norm_spatialFourierTransform_sq hf.memLp hf_int).add
    (integrable_norm_spatialFourierTransform_sq hf.memLp_deriv hf'_int)).congr
    (ae_of_all _ fun ξ ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [spatialFourierTransform_deriv_of_integrable hf hf_int hf'_int ξ, norm_mul, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Plancherel weighted $H^1$ Fourier identity
$\int_{\mathbb{R}} (1 + \xi^2)\|\widehat{f}(\xi)\|^2\,d\xi =
2\pi (\int \|f\|^2 + \int \|f'\|^2)$. -/
theorem integral_one_add_sq_mul_norm_spatialFourierTransform_sq {f : ℝ → ℂ}
    (hf : IsSobolevH1 f) (hf_int : Integrable f) (hf'_int : Integrable (deriv f)) :
    ∫ ξ : ℝ, (1 + ξ ^ 2) * ‖spatialFourierTransform f ξ‖ ^ 2 =
      2 * Real.pi * ((∫ x : ℝ, ‖f x‖ ^ 2) + ∫ x : ℝ, ‖deriv f x‖ ^ 2) := by
  have h1 := integrable_norm_spatialFourierTransform_sq hf.memLp hf_int
  have h2 := integrable_norm_spatialFourierTransform_sq hf.memLp_deriv hf'_int
  have heq : (fun ξ : ℝ ↦ (1 + ξ ^ 2) * ‖spatialFourierTransform f ξ‖ ^ 2) =
      fun ξ ↦ ‖spatialFourierTransform f ξ‖ ^ 2 + ‖spatialFourierTransform (deriv f) ξ‖ ^ 2 := by
    ext ξ
    rw [spatialFourierTransform_deriv_of_integrable hf hf_int hf'_int ξ, norm_mul, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [heq, integral_add h1 h2, integral_norm_spatialFourierTransform_sq hf.memLp hf_int,
    integral_norm_spatialFourierTransform_sq hf.memLp_deriv hf'_int, mul_add]

/-- Rescaled $L^1(\mathbb{R})$ integrability of $x \mapsto \|\widehat{f}(x / 2)\|$ for
$f \in H^1(\mathbb{R})$ with $f, f' \in L^1(\mathbb{R})$. -/
theorem integrable_norm_spatialFourierTransform_div_two {f : ℝ → ℂ}
    (hf : IsSobolevH1 f) (hf_int : Integrable f) (hf'_int : Integrable (deriv f)) :
    Integrable (fun x : ℝ ↦ ‖spatialFourierTransform f (x / 2)‖) :=
  (integrable_comp_div_two_of_integrable_one_add_sq_mul_norm_sq
    (continuous_spatialFourierTransform hf_int).aestronglyMeasurable
    (integrable_one_add_sq_mul_norm_spatialFourierTransform_sq hf hf_int hf'_int)).norm

/-- Sharp weighted Cauchy–Schwarz Plancherel bound
$\int_{\mathbb{R}} \|\widehat{f}(x / 2)\|\,dx \le
2\sqrt{2}\,\pi \sqrt{\int \|f\|^2 + \int \|f'\|^2}$ for $f \in H^1(\mathbb{R})$ with
$f, f' \in L^1(\mathbb{R})$. -/
theorem integral_norm_spatialFourierTransform_div_two_le {f : ℝ → ℂ}
    (hf : IsSobolevH1 f) (hf_int : Integrable f) (hf'_int : Integrable (deriv f)) :
    ∫ x : ℝ, ‖spatialFourierTransform f (x / 2)‖ ≤
      2 * Real.sqrt 2 * Real.pi *
        Real.sqrt ((∫ x : ℝ, ‖f x‖ ^ 2) + ∫ x : ℝ, ‖deriv f x‖ ^ 2) := by
  have hcs := integral_norm_comp_div_two_le
    (continuous_spatialFourierTransform hf_int).aestronglyMeasurable
    (integrable_one_add_sq_mul_norm_spatialFourierTransform_sq hf hf_int hf'_int)
  rw [integral_one_add_sq_mul_norm_spatialFourierTransform_sq hf hf_int hf'_int,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * π), Real.sqrt_mul zero_le_two] at hcs
  refine hcs.trans_eq ?_
  linear_combination 2 * Real.sqrt 2 *
    Real.sqrt ((∫ x : ℝ, ‖f x‖ ^ 2) + ∫ x : ℝ, ‖deriv f x‖ ^ 2) *
    Real.mul_self_sqrt Real.pi_pos.le

namespace IsWeightedSobolevH4

private lemma integrable_of_norm_sq_le {g : ℝ → ℂ} {W : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hW_int : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ 2 * W x))
    (hle : ∀ x, ‖g x‖ ^ 2 ≤ W x) : Integrable g := by
  refine integrable_of_integrable_one_add_sq_mul_norm_sq hg_meas (hW_int.mono' ?_ (ae_of_all _ ?_))
  · exact ((continuous_const.add (continuous_pow 2)).aestronglyMeasurable).mul
      ((hg_meas.norm.mul hg_meas.norm).congr (ae_of_all _ fun x ↦ (sq ‖g x‖).symm))
  · intro x
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : 1 + x ^ 2 ≤ (1 + x ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
    have hW0 : 0 ≤ W x := (sq_nonneg ‖g x‖).trans (hle x)
    exact (mul_le_mul_of_nonneg_left (hle x) (by positivity)).trans
      (mul_le_mul_of_nonneg_right h1 hW0)

/-- Every $f \in H^{4,2}(\mathbb{R})$ belongs to $L^1(\mathbb{R})$. -/
theorem integrable {f : ℝ → ℂ} (hf : IsWeightedSobolevH4 f) : Integrable f := by
  rcases (isWeightedSobolevH4_iff f).mp hf with ⟨hf4, hw⟩
  exact integrable_of_norm_sq_le hf4.isSobolevH1.memLp.aestronglyMeasurable hw fun x ↦ by
    linarith [sq_nonneg ‖deriv f x‖, sq_nonneg ‖deriv (deriv f) x‖,
      sq_nonneg ‖deriv (deriv (deriv f)) x‖, sq_nonneg ‖deriv (deriv (deriv (deriv f))) x‖]

/-- For every $f \in H^{4,2}(\mathbb{R})$, `deriv f` belongs to $L^1(\mathbb{R})$. -/
theorem integrable_deriv {f : ℝ → ℂ} (hf : IsWeightedSobolevH4 f) : Integrable (deriv f) := by
  rcases (isWeightedSobolevH4_iff f).mp hf with ⟨hf4, hw⟩
  exact integrable_of_norm_sq_le hf4.isSobolevH1.memLp_deriv.aestronglyMeasurable hw fun x ↦ by
    linarith [sq_nonneg ‖f x‖, sq_nonneg ‖deriv (deriv f) x‖,
      sq_nonneg ‖deriv (deriv (deriv f)) x‖, sq_nonneg ‖deriv (deriv (deriv (deriv f))) x‖]

/-- For every $f \in H^{4,2}(\mathbb{R})$, $(1 + \xi^2)\|\widehat{f}(\xi)\|^2$ is integrable on
$\mathbb{R}$. -/
theorem integrable_one_add_sq_mul_norm_spatialFourierTransform_sq {f : ℝ → ℂ}
    (hf : IsWeightedSobolevH4 f) :
    Integrable (fun ξ : ℝ ↦ (1 + ξ ^ 2) * ‖spatialFourierTransform f ξ‖ ^ 2) :=
  VortexFilament.integrable_one_add_sq_mul_norm_spatialFourierTransform_sq
    ((isWeightedSobolevH4_iff f).mp hf).1.isSobolevH1 hf.integrable hf.integrable_deriv

/-- Plancherel weighted $H^{4,2}$ bound
$\int_{\mathbb{R}} (1 + \xi^2)\|\widehat{f}(\xi)\|^2\,d\xi \le 2\pi \|f\|_{H^{4,2}}^2$. -/
theorem integral_one_add_sq_mul_norm_spatialFourierTransform_sq_le {f : ℝ → ℂ}
    (hf : IsWeightedSobolevH4 f) :
    ∫ ξ : ℝ, (1 + ξ ^ 2) * ‖spatialFourierTransform f ξ‖ ^ 2 ≤
      2 * Real.pi * weightedSobolevH4Norm f ^ 2 := by
  rcases (isWeightedSobolevH4_iff f).mp hf with ⟨hf4, hw⟩
  have hh1 := hf4.isSobolevH1
  rw [VortexFilament.integral_one_add_sq_mul_norm_spatialFourierTransform_sq hh1 hf.integrable
      hf.integrable_deriv,
    weightedSobolevH4Norm_def, Real.sq_sqrt (integral_nonneg fun x ↦ by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
  have hf2 := (memLp_two_iff_integrable_sq_norm hh1.memLp.aestronglyMeasurable).mp hh1.memLp
  have hdf2 :=
    (memLp_two_iff_integrable_sq_norm hh1.memLp_deriv.aestronglyMeasurable).mp hh1.memLp_deriv
  rw [← integral_add hf2 hdf2]
  refine integral_mono (hf2.add hdf2) hw fun x ↦ ?_
  dsimp only [Pi.add_apply]
  have h1 : 1 ≤ (1 + x ^ 2) ^ 2 := by nlinarith [sq_nonneg x]
  have hextra : 0 ≤ ‖deriv (deriv f) x‖ ^ 2 + ‖deriv (deriv (deriv f)) x‖ ^ 2 +
      ‖deriv (deriv (deriv (deriv f))) x‖ ^ 2 := by positivity
  nlinarith [sq_nonneg ‖f x‖, sq_nonneg ‖deriv f x‖, sq_nonneg (1 + x ^ 2)]

/-- Rescaled $L^1(\mathbb{R})$ integrability of $x \mapsto \|\widehat{f}(x / 2)\|$ for
$f \in H^{4,2}(\mathbb{R})$. -/
theorem integrable_norm_spatialFourierTransform_div_two {f : ℝ → ℂ} (hf : IsWeightedSobolevH4 f) :
    Integrable (fun x : ℝ ↦ ‖spatialFourierTransform f (x / 2)‖) :=
  VortexFilament.integrable_norm_spatialFourierTransform_div_two
    ((isWeightedSobolevH4_iff f).mp hf).1.isSobolevH1 hf.integrable hf.integrable_deriv

/-- Sharp weighted Cauchy–Schwarz Plancherel bound
$\int_{\mathbb{R}} \|\widehat{f}(x / 2)\|\,dx \le 2\sqrt{2}\,\pi \|f\|_{H^{4,2}}$ for
$f \in H^{4,2}(\mathbb{R})$. -/
theorem integral_norm_spatialFourierTransform_div_two_le {f : ℝ → ℂ} (hf : IsWeightedSobolevH4 f) :
    ∫ x : ℝ, ‖spatialFourierTransform f (x / 2)‖ ≤
      2 * Real.sqrt 2 * Real.pi * weightedSobolevH4Norm f := by
  have hcs := integral_norm_comp_div_two_le
    (continuous_spatialFourierTransform hf.integrable).aestronglyMeasurable
    hf.integrable_one_add_sq_mul_norm_spatialFourierTransform_sq
  have hle := Real.sqrt_le_sqrt hf.integral_one_add_sq_mul_norm_spatialFourierTransform_sq_le
  have hrhs : 2 * Real.sqrt π * Real.sqrt (2 * π * weightedSobolevH4Norm f ^ 2) =
      2 * Real.sqrt 2 * π * weightedSobolevH4Norm f := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * π),
      Real.sqrt_sq (weightedSobolevH4Norm_nonneg f), Real.sqrt_mul zero_le_two]
    linear_combination 2 * Real.sqrt 2 * weightedSobolevH4Norm f *
      Real.mul_self_sqrt Real.pi_pos.le
  exact hcs.trans ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq hrhs)

end IsWeightedSobolevH4

private lemma memLp_two_pow_mul_gaussian (k : ℕ) :
    MemLp (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (-(x : ℂ) ^ 2)) 2 volume := by
  have hcont : Continuous (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (-(x : ℂ) ^ 2)) := by fun_prop
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
  have hbase := integrable_rpow_mul_exp_neg_mul_sq (b := 2) two_pos
    (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)] : (-1 : ℝ) < (2 * k : ℕ))
  refine hbase.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    show ‖Complex.exp (-(x : ℂ) ^ 2)‖ = Real.exp (-x ^ 2) by
      simpa using norm_cexp_neg_mul_sq (1 : ℂ) x,
    mul_pow, ← pow_mul, mul_comm k 2, Real.rpow_natCast, ← Real.exp_nat_mul,
    show |x| ^ (2 * k) = x ^ (2 * k) by rw [pow_mul, sq_abs, ← pow_mul]]
  congr 2; ring

private lemma hasDerivAt_pow_mul_gaussian (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ k * Complex.exp (-(y : ℂ) ^ 2))
      ((k : ℂ) * ((x : ℂ) ^ (k - 1) * Complex.exp (-(x : ℂ) ^ 2)) +
        (-2 : ℂ) * ((x : ℂ) ^ (k + 1) * Complex.exp (-(x : ℂ) ^ 2))) x := by
  have hcoe : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hpow : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ k) ((k : ℂ) * (x : ℂ) ^ (k - 1)) x := by
    simpa using hcoe.fun_pow k
  have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2))
      (Complex.exp (-(x : ℂ) ^ 2) * (-(2 * (x : ℂ)))) x :=
    (by simpa using (hcoe.fun_pow 2).fun_neg : HasDerivAt (fun y : ℝ ↦ -(y : ℂ) ^ 2) _ x).cexp
  exact (hpow.fun_mul hexp).congr_deriv (by ring)

private inductive IsGaussianPoly : (ℝ → ℂ) → Prop
  | term (k : ℕ) : IsGaussianPoly (fun x ↦ (x : ℂ) ^ k * Complex.exp (-(x : ℂ) ^ 2))
  | const_mul (c : ℂ) {f : ℝ → ℂ} : IsGaussianPoly f → IsGaussianPoly (fun x ↦ c * f x)
  | add {f g : ℝ → ℂ} : IsGaussianPoly f → IsGaussianPoly g → IsGaussianPoly (fun x ↦ f x + g x)

private lemma IsGaussianPoly.continuous {f : ℝ → ℂ} (hf : IsGaussianPoly f) : Continuous f := by
  induction hf with
  | term _ => fun_prop
  | const_mul _ _ ih => exact continuous_const.mul ih
  | add _ _ ihf ihg => exact ihf.add ihg

private lemma IsGaussianPoly.memLp {f : ℝ → ℂ} (hf : IsGaussianPoly f) : MemLp f 2 volume := by
  induction hf with
  | term k => exact memLp_two_pow_mul_gaussian k
  | const_mul c _ ih => exact ih.const_mul c
  | add _ _ ihf ihg => exact ihf.add ihg

private lemma IsGaussianPoly.memLp_weight {f : ℝ → ℂ} (hf : IsGaussianPoly f) :
    MemLp (fun x : ℝ ↦ ((1 + x ^ 2 : ℝ) : ℂ) * f x) 2 volume := by
  induction hf with
  | term k =>
    refine ((memLp_two_pow_mul_gaussian k).add (memLp_two_pow_mul_gaussian (k + 2))).congr_norm
      (((Complex.continuous_ofReal.comp (continuous_const.add (continuous_pow 2))).mul
        (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; congr 1; push_cast; ring)
  | @const_mul c g hg ih =>
    refine (ih.const_mul c).congr_norm
      (((Complex.continuous_ofReal.comp (continuous_const.add (continuous_pow 2))).mul
        (continuous_const.mul hg.continuous)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by dsimp only; congr 1; ring)
  | @add g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
    refine (ih₁.add ih₂).congr_norm
      (((Complex.continuous_ofReal.comp (continuous_const.add (continuous_pow 2))).mul
        (hg₁.continuous.add hg₂.continuous)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; congr 1; ring)

private lemma IsGaussianPoly.integrable_weight_sq {f : ℝ → ℂ} (hf : IsGaussianPoly f) :
    Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ 2 * ‖f x‖ ^ 2) :=
  ((memLp_two_iff_integrable_sq_norm hf.memLp_weight.aestronglyMeasurable).mp
    hf.memLp_weight).congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow])

private lemma deriv_const_mul_eq {g : ℝ → ℂ} (hg : Differentiable ℝ g) (c : ℂ) :
    deriv (fun x : ℝ ↦ c * g x) = fun x ↦ c * deriv g x :=
  funext fun x ↦ ((hg x).hasDerivAt.const_mul c).deriv

private lemma IsGaussianPoly.differentiable_and_deriv {f : ℝ → ℂ} (hf : IsGaussianPoly f) :
    Differentiable ℝ f ∧ IsGaussianPoly (deriv f) := by
  induction hf with
  | term k =>
    refine ⟨fun x ↦ (hasDerivAt_pow_mul_gaussian k x).differentiableAt, ?_⟩
    rw [show deriv (fun x : ℝ ↦ (x : ℂ) ^ k * Complex.exp (-(x : ℂ) ^ 2)) = _ from
      funext fun x ↦ (hasDerivAt_pow_mul_gaussian k x).deriv]
    exact .add (.const_mul (k : ℂ) (.term (k - 1))) (.const_mul (-2) (.term (k + 1)))
  | const_mul c _ ih =>
    exact ⟨fun x ↦ (ih.1 x).const_mul c, by rw [deriv_const_mul_eq ih.1 c]; exact .const_mul c ih.2⟩
  | @add g₁ g₂ _ _ ihf ihg =>
    refine ⟨fun x ↦ (ihf.1 x).add (ihg.1 x), ?_⟩
    rw [show deriv (fun x : ℝ ↦ g₁ x + g₂ x) = fun x ↦ deriv g₁ x + deriv g₂ x from
      funext fun x ↦ ((ihf.1 x).hasDerivAt.add (ihg.1 x).hasDerivAt).deriv]
    exact .add ihf.2 ihg.2

private lemma IsGaussianPoly.isSobolevH1 {f : ℝ → ℂ} (hf : IsGaussianPoly f) : IsSobolevH1 f :=
  (isSobolevH1_iff f).mpr ⟨hf.differentiable_and_deriv.1, hf.memLp,
    hf.differentiable_and_deriv.2.memLp⟩

private lemma IsGaussianPoly.isSobolevH2 {f : ℝ → ℂ} (hf : IsGaussianPoly f) : IsSobolevH2 f :=
  (isSobolevH2_iff f).mpr ⟨hf.differentiable_and_deriv.1, hf.memLp,
    hf.differentiable_and_deriv.2.isSobolevH1⟩

private lemma IsGaussianPoly.isSobolevH3 {f : ℝ → ℂ} (hf : IsGaussianPoly f) : IsSobolevH3 f :=
  (isSobolevH3_iff f).mpr ⟨hf.differentiable_and_deriv.1, hf.memLp,
    hf.differentiable_and_deriv.2.isSobolevH2⟩

private lemma IsGaussianPoly.isSobolevH4 {f : ℝ → ℂ} (hf : IsGaussianPoly f) : IsSobolevH4 f :=
  (isSobolevH4_iff f).mpr ⟨hf.differentiable_and_deriv.1, hf.memLp,
    hf.differentiable_and_deriv.2.isSobolevH3⟩

private lemma IsGaussianPoly.isWeightedSobolevH4 {f : ℝ → ℂ} (hf : IsGaussianPoly f) :
    IsWeightedSobolevH4 f := by
  have hd1 := hf.differentiable_and_deriv.2
  have hd2 := hd1.differentiable_and_deriv.2
  have hd3 := hd2.differentiable_and_deriv.2
  have hd4 := hd3.differentiable_and_deriv.2
  rw [isWeightedSobolevH4_iff]
  exact ⟨hf.isSobolevH4, ((((hf.integrable_weight_sq.add hd1.integrable_weight_sq).add
    hd2.integrable_weight_sq).add hd3.integrable_weight_sq).add
    hd4.integrable_weight_sq).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring)⟩

private lemma isGaussianPoly_gaussian :
    IsGaussianPoly (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) := by simpa using IsGaussianPoly.term 0

/-- Every scalar multiple $x \mapsto c e^{-x^2}$ of the standard Gaussian belongs to
$H^{4,2}(\mathbb{R})$. -/
theorem isWeightedSobolevH4_const_mul_gaussian (c : ℂ) :
    IsWeightedSobolevH4 (fun x : ℝ ↦ c * Complex.exp (-(x : ℂ) ^ 2)) :=
  (isGaussianPoly_gaussian.const_mul c).isWeightedSobolevH4

/-- Exact homogeneity of `weightedSobolevH4Norm` on scaled Gaussians
$x \mapsto c e^{-x^2}$. -/
theorem weightedSobolevH4Norm_const_mul_gaussian (c : ℂ) :
    weightedSobolevH4Norm (fun x : ℝ ↦ c * Complex.exp (-(x : ℂ) ^ 2)) =
      ‖c‖ * weightedSobolevH4Norm (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) := by
  have hg4 := isGaussianPoly_gaussian.isSobolevH4
  have e1 := deriv_const_mul_eq hg4.isSobolevH1.differentiable c
  have e2 := (congrArg deriv e1).trans
    (deriv_const_mul_eq hg4.isSobolevH3_deriv.isSobolevH1.differentiable c)
  have e3 := (congrArg deriv e2).trans
    (deriv_const_mul_eq hg4.isSobolevH3_deriv.isSobolevH2_deriv.isSobolevH1.differentiable c)
  have e4 := (congrArg deriv e3).trans
    (deriv_const_mul_eq
      hg4.isSobolevH3_deriv.isSobolevH2_deriv.isSobolevH1_deriv.differentiable c)
  rw [weightedSobolevH4Norm_def, weightedSobolevH4Norm_def, e4, e3, e2, e1]
  have heq : ∀ x : ℝ,
      (1 + x ^ 2) ^ 2 *
        (‖c * Complex.exp (-(x : ℂ) ^ 2)‖ ^ 2 +
          ‖c * deriv (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2)) x‖ ^ 2 +
          ‖c * deriv (deriv (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2))) x‖ ^ 2 +
          ‖c * deriv (deriv (deriv (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2)))) x‖ ^ 2 +
          ‖c * deriv (deriv (deriv (deriv (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2))))) x‖ ^ 2) =
      ‖c‖ ^ 2 * ((1 + x ^ 2) ^ 2 *
        (‖Complex.exp (-(x : ℂ) ^ 2)‖ ^ 2 +
          ‖deriv (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2)) x‖ ^ 2 +
          ‖deriv (deriv (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2))) x‖ ^ 2 +
          ‖deriv (deriv (deriv (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2)))) x‖ ^ 2 +
          ‖deriv (deriv (deriv (deriv (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2))))) x‖ ^ 2)) :=
    fun _ ↦ by simp only [norm_mul, mul_pow]; ring
  simp_rw [heq]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

/-- Non-vacuity witness: for every $\varepsilon > 0$, there exists a nonzero function
$f \in H^{4,2}(\mathbb{R})$ with $\widehat{f}(0) \neq 0$ and $\|f\|_{H^{4,2}} < \varepsilon$. -/
theorem exists_isWeightedSobolevH4_ne_zero_norm_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → ℂ, f ≠ 0 ∧ spatialFourierTransform f 0 ≠ 0 ∧
      IsWeightedSobolevH4 f ∧ weightedSobolevH4Norm f < ε := by
  let g0 : ℝ → ℂ := fun x ↦ Complex.exp (-(x : ℂ) ^ 2)
  let W : ℝ := weightedSobolevH4Norm g0
  have hW_nonneg : 0 ≤ W := weightedSobolevH4Norm_nonneg g0
  let c : ℝ := ε / (2 * (W + 1))
  have hc_pos : 0 < c := div_pos hε (by linarith)
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  let f : ℝ → ℂ := fun x ↦ (c : ℂ) * g0 x
  refine ⟨f, ?_, ?_, isWeightedSobolevH4_const_mul_gaussian (c : ℂ), ?_⟩
  · intro hf0
    have h0 : f 0 = 0 := congrFun hf0 0
    simp [f, g0, hc_ne] at h0
  · rw [show f = fun x : ℝ ↦ (c : ℂ) * g0 x from rfl, spatialFourierTransform_const_mul]
    refine mul_ne_zero hc_ne ?_
    rw [spatialFourierTransform_def]
    have hint_real : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
    have hg0_eq : (fun x : ℝ ↦ Complex.exp (-I * (x : ℂ) * ((0 : ℝ) : ℂ)) * g0 x) =
        fun x : ℝ ↦ Complex.ofRealCLM (Real.exp (-x ^ 2)) := by
      ext x; simp [g0, Complex.ofReal_exp]
    rw [hg0_eq, Complex.ofRealCLM.integral_comp_comm hint_real, Complex.ofRealCLM_apply,
      Complex.ofReal_ne_zero, show (∫ x : ℝ, Real.exp (-x ^ 2)) = Real.sqrt π by
        simpa using integral_gaussian (1 : ℝ)]
    exact (Real.sqrt_pos.mpr Real.pi_pos).ne'
  · rw [show f = fun x : ℝ ↦ (c : ℂ) * Complex.exp (-(x : ℂ) ^ 2) from rfl,
      weightedSobolevH4Norm_const_mul_gaussian, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le]
    have hle : c * W ≤ ε / 2 := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) zero_lt_two]
      nlinarith
    linarith

end PlancherelAndGaussian

end VortexFilament

end

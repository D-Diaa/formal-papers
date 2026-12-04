module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.AnalyticLojasiewicz
public import PaperLib.Analysis.SeveralComplexVariablesDbar.NormalForm
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Plurisubharmonic Bumping Calculus for Real-Analytic Pseudoconvex Boundaries

This module develops the quantitative Levi-form bumping calculus for real-analytic graph defining
functions `r w = (w.ofLp 0).re + φ ((w.ofLp 0).im, euclideanTail w)` in dimensions `m = 0` (`ℂ²`)
and `m = 1` (`ℂ³`):

1. **Complex tangent lift and reduced Levi form** (`liftZeroCLM`, `tailEmb`, `tangLift`,
   `redLevi`) parametrizing `H_{1,0}(bΩ)` real-analytically over `Q_m = ℝ × ℂ^{m+1}`, together with
   the scalar invariants `leviScalar` (`m = 0`), `leviTrace`, `leviDet`, `leviNull₁`, `leviNull₂`
   (`m = 1`), and `2 × 2` Hermitian Sylvester, Loewner, adjugate, and Cauchy–Binet identities.
2. **Core bumping perturbation inequality**: for `B = S^{2M} ((S^4 - G)^2 + (1/2) G^2)` where
   `G = ∑ F_ℓ^2 ≤ S = ∑ h_α^2`, subtracting `ε * B` from `φ` yields a positive `+ (1/4) ε S^{2M+4}
   Q_F - C_in ε S^{2M+6} I` inner-zone Levi gain (`G ≤ (1/20) S^4`) and `- C_out ε S^{2M} I`
   outer-zone control.
3. **Single-step and final bumping theorems**:
   - `bumping_step_dim0` (`ℂ²`),
   - `bumping_step_dim1_rank1` (`ℂ³` Rank-1 via `S = G + R^2 * Ψ_F`),
   - `bumping_step_dim1_rank0` (`ℂ³` Rank-0 via `S = G + R^2 * det Q_F`),
   - `bumping_final_origin` (isolated Levi degeneracy at `0`, feeding directly into
     `Complex.hasDFModel_of_outward_bumping`).
-/

open Set Filter Topology Metric Real Complex
open scoped ComplexInnerProductSpace ComplexConjugate

namespace Complex

@[expose] public section

/-! ### Complex Tangent Lift and Reduced Levi Form -/

section TangentLiftSec

/-- Real-linear embedding `q = (y, z') ↦ (i * y, z')` into `ℂ^{m+2}`. -/
noncomputable def liftZeroCLM (m : ℕ) :
    (ℝ × EuclideanSpace ℂ (Fin (m + 1))) →L[ℝ] EuclideanSpace ℂ (Fin (m + 2)) :=
  ((normalSplitCLE (m + 1)).symm.toContinuousLinearMap.restrictScalars ℝ).comp
    ((((ContinuousLinearMap.id ℝ ℝ).smulRight (I : ℂ)).comp
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℂ (Fin (m + 1))))).prod
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℂ (Fin (m + 1)))))

/-- Unfolding of `liftZeroCLM` on coordinates. -/
@[simp] theorem liftZeroCLM_apply_zero (m : ℕ) (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) :
    (liftZeroCLM m q).ofLp 0 = (q.1 : ℂ) * I := by
  change (normalSplitCLE (m + 1) ((normalSplitCLE (m + 1)).symm ((q.1 : ℝ) • I, q.2))).1 = _
  rw [(normalSplitCLE (m + 1)).apply_symm_apply, Complex.real_smul]

/-- Unfolding of `euclideanTail (liftZeroCLM m q)`. -/
@[simp] theorem euclideanTail_liftZeroCLM (m : ℕ) (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) :
    euclideanTail (liftZeroCLM m q) = q.2 :=
  euclideanTail_normalSplitCLE_symm (m + 1) _

/-- `imTailCLM m (liftZeroCLM m q) = q`. -/
theorem imTailCLM_liftZeroCLM (m : ℕ) (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) :
    imTailCLM m (liftZeroCLM m q) = q := by
  apply Prod.ext
  · simp [imTailCLM_apply, liftZeroCLM_apply_zero]
  · simp [imTailCLM_apply]

/-- Norm bound `‖liftZeroCLM m q‖ ≤ 2 * ‖q‖`. -/
theorem norm_liftZeroCLM_le (m : ℕ) (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) :
    ‖liftZeroCLM m q‖ ≤ 2 * ‖q‖ := by
  have hsq := norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq (liftZeroCLM m q)
  rw [liftZeroCLM_apply_zero, euclideanTail_liftZeroCLM] at hsq
  have h0 : ‖(q.1 : ℂ) * I‖ = ‖q.1‖ := by simp
  rw [h0] at hsq
  have h1 : ‖q.1‖ ≤ ‖q‖ := le_max_left _ _
  have h2 : ‖q.2‖ ≤ ‖q‖ := le_max_right _ _
  have hsq2 : ‖liftZeroCLM m q‖ ^ 2 ≤ (2 * ‖q‖) ^ 2 := by
    nlinarith [sq_nonneg (‖q‖ - ‖q.1‖), sq_nonneg (‖q‖ - ‖q.2‖), norm_nonneg q.1, norm_nonneg q.2]
  nlinarith [norm_nonneg (liftZeroCLM m q), norm_nonneg q]

/-- `liftZeroCLM m` maps `ball 0 (ρ / 2)` into `ball 0 ρ`. -/
theorem liftZeroCLM_mem_ball {m : ℕ} {ρ : ℝ} {q : ℝ × EuclideanSpace ℂ (Fin (m + 1))}
    (hq : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2)) :
    liftZeroCLM m q ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ := by
  rw [mem_ball_zero_iff] at hq ⊢
  linarith [norm_liftZeroCLM_le m q]

/-- Complex-linear embedding `v' ↦ (0, v')` from `ℂ^{m+1}` into `ℂ^{m+2}`. -/
noncomputable def tailEmb (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (m + 2)) :=
  (normalSplitCLE (m + 1)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ ℂ (EuclideanSpace ℂ (Fin (m + 1))))

/-- Zero coordinate of `tailEmb`. -/
@[simp] theorem tailEmb_apply_zero (m : ℕ) (v' : EuclideanSpace ℂ (Fin (m + 1))) :
    (tailEmb m v').ofLp 0 = 0 := by
  change (normalSplitCLE (m + 1) ((normalSplitCLE (m + 1)).symm (0, v'))).1 = 0
  rw [(normalSplitCLE (m + 1)).apply_symm_apply]

/-- Tail of `tailEmb`. -/
@[simp] theorem euclideanTail_tailEmb (m : ℕ) (v' : EuclideanSpace ℂ (Fin (m + 1))) :
    euclideanTail (tailEmb m v') = v' :=
  euclideanTail_normalSplitCLE_symm (m + 1) _

/-- `tailEmb m` is isometric: `‖tailEmb m v'‖ = ‖v'‖`. -/
@[simp] theorem norm_tailEmb (m : ℕ) (v' : EuclideanSpace ℂ (Fin (m + 1))) :
    ‖tailEmb m v'‖ = ‖v'‖ := by
  have hsq := norm_sq_eq_norm_zero_sq_add_norm_euclideanTail_sq (tailEmb m v')
  rw [tailEmb_apply_zero, euclideanTail_tailEmb, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
  nlinarith [norm_nonneg (tailEmb m v'), norm_nonneg v']

/-- Decomposition of any `v ∈ ℂ^{m+2}` into `v_0 • e_0 + tailEmb m (euclideanTail v)`. -/
theorem eq_single_zero_add_tailEmb {m : ℕ} (v : EuclideanSpace ℂ (Fin (m + 2))) :
    v = (v.ofLp 0) • EuclideanSpace.single 0 1 + tailEmb m (euclideanTail v) := by
  apply (normalSplitCLE (m + 1)).injective
  apply Prod.ext
  · change v.ofLp 0 = ((v.ofLp 0) • EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ) +
      tailEmb m (euclideanTail v)).ofLp 0
    simp [PiLp.add_apply, PiLp.smul_apply]
  · change euclideanTail v = euclideanTail ((v.ofLp 0) • EuclideanSpace.single 0 1 +
      tailEmb m (euclideanTail v))
    rw [euclideanTail_add, euclideanTail_smul, euclideanTail_single_zero, smul_zero, zero_add,
      euclideanTail_tailEmb]

/-- Complex-linear differential `∂f(w)(v) = StrongDual.extendRCLike (fderiv ℝ f w) v`. -/
noncomputable def cdiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : V → ℝ) (w : V) : V →L[ℂ] ℂ :=
  StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f w)

/-- Unfolding of `cdiff`. -/
@[simp] theorem cdiff_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : V → ℝ) (w v : V) :
    cdiff f w v = (fderiv ℝ f w v : ℂ) - I * (fderiv ℝ f w (I • v) : ℂ) := by
  simp [cdiff, StrongDual.extendRCLike_apply]

/-- Norm bound `‖cdiff f w v‖ ≤ 2 * ‖fderiv ℝ f w‖ * ‖v‖`. -/
theorem norm_cdiff_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : V → ℝ) (w v : V) :
    ‖cdiff f w v‖ ≤ 2 * ‖fderiv ℝ f w‖ * ‖v‖ := by
  rw [cdiff_apply]
  have h1 : ‖(fderiv ℝ f w v : ℂ)‖ ≤ ‖fderiv ℝ f w‖ * ‖v‖ := by
    rw [Complex.norm_real]; exact (fderiv ℝ f w).le_opNorm v
  have h2 : ‖I * (fderiv ℝ f w (I • v) : ℂ)‖ ≤ ‖fderiv ℝ f w‖ * ‖v‖ := by
    rw [norm_mul, norm_I, one_mul, Complex.norm_real]
    simpa [norm_smul, norm_I] using (fderiv ℝ f w).le_opNorm (I • v)
  exact (norm_sub_le _ _).trans (by linarith)

/-- `cdiff` is real-analytic in `w` whenever `f` is real-analytic at `w`. -/
theorem analyticAt_cdiff_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℝ} {w : V} (hf : AnalyticAt ℝ f w) (v : V) :
    AnalyticAt ℝ (fun z ↦ cdiff f z v) w := by
  have hfd : AnalyticAt ℝ (fderiv ℝ f) w := hf.fderiv
  have h1 : AnalyticAt ℝ (fun z ↦ (fderiv ℝ f z v : ℂ)) w :=
    (Complex.ofRealCLM.analyticAt _).comp
      (((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp hfd)
  have h2 : AnalyticAt ℝ (fun z ↦ I * (fderiv ℝ f z (I • v) : ℂ)) w :=
    analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp
      (((ContinuousLinearMap.apply ℝ ℝ (I • v)).analyticAt _).comp hfd))
  have hsub : AnalyticAt ℝ (fun z ↦ (fderiv ℝ f z v : ℂ) - I * (fderiv ℝ f z (I • v) : ℂ)) w :=
    h1.sub h2
  simpa only [cdiff_apply] using hsub

/-- Canonical decomposition `w = liftZeroCLM m (imTailCLM m w) + Re(w₀) • e₀`. -/
theorem eq_liftZero_add_re_single_zero {m : ℕ} (w : EuclideanSpace ℂ (Fin (m + 2))) :
    w = liftZeroCLM m (imTailCLM m w) + ((w.ofLp 0).re : ℂ) • EuclideanSpace.single 0 1 := by
  apply (normalSplitCLE (m + 1)).injective
  apply Prod.ext
  · change w.ofLp 0 = (liftZeroCLM m (imTailCLM m w) +
      ((w.ofLp 0).re : ℂ) • EuclideanSpace.single 0 1).ofLp 0
    have h0 : (EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)).ofLp 0 = 1 := by simp
    simp only [PiLp.add_apply, PiLp.smul_apply, liftZeroCLM_apply_zero, imTailCLM_apply, h0,
      smul_eq_mul, mul_one]
    exact (Complex.re_add_im (w.ofLp 0)).symm.trans (add_comm _ _)
  · change euclideanTail w = euclideanTail (liftZeroCLM m (imTailCLM m w) +
      ((w.ofLp 0).re : ℂ) • EuclideanSpace.single 0 1)
    rw [euclideanTail_add, euclideanTail_smul, euclideanTail_single_zero, smul_zero, add_zero,
      euclideanTail_liftZeroCLM, imTailCLM_apply]

/-- Normal derivative coefficient `a₀ φ q = ∂(graphDefFn φ)(liftZeroCLM m q)(e₀)`. -/
noncomputable def normalCoeff {m : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) : ℂ :=
  cdiff (graphDefFn φ) (liftZeroCLM m q) (EuclideanSpace.single 0 1)

/-- The real part of `normalCoeff φ q` equals `1`, hence `normalCoeff φ q ≠ 0` and
`1 ≤ ‖normalCoeff φ q‖`. -/
theorem re_normalCoeff_eq_one {m : ℕ} {ρ : ℝ} {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {q : ℝ × EuclideanSpace ℂ (Fin (m + 1))}
    (hq : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2)) :
    (normalCoeff φ q).re = 1 := by
  have hw := liftZeroCLM_mem_ball hq
  simp [normalCoeff, cdiff_apply, fderiv_graphDefFn_single_zero hφ hw]

/-- `normalCoeff φ q ≠ 0` and `1 ≤ ‖normalCoeff φ q‖`. -/
theorem one_le_norm_normalCoeff {m : ℕ} {ρ : ℝ} {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {q : ℝ × EuclideanSpace ℂ (Fin (m + 1))}
    (hq : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2)) :
    1 ≤ ‖normalCoeff φ q‖ := by
  have hre := re_normalCoeff_eq_one hφ hq
  calc (1 : ℝ) = |(normalCoeff φ q).re| := by rw [hre, abs_one]
    _ ≤ ‖normalCoeff φ q‖ := Complex.abs_re_le_norm _

/-- Complex-linear lift `v' ↦ tangLift φ q v' ∈ H_{1,0}({graphDefFn φ = 0})`
at `liftZeroCLM m q`. -/
noncomputable def tangLift {m : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) :
    EuclideanSpace ℂ (Fin (m + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (m + 2)) :=
  tailEmb m -
    ((normalCoeff φ q)⁻¹ • ((cdiff (graphDefFn φ) (liftZeroCLM m q)).comp (tailEmb m))).smulRight
      (EuclideanSpace.single 0 1)

/-- Explicit formula for `tangLift φ q v'`. -/
@[simp] theorem tangLift_apply {m : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (v' : EuclideanSpace ℂ (Fin (m + 1))) :
    tangLift φ q v' = tailEmb m v' -
      ((normalCoeff φ q)⁻¹ * cdiff (graphDefFn φ) (liftZeroCLM m q) (tailEmb m v')) •
        EuclideanSpace.single 0 1 := by
  simp [tangLift]

/-- `tangLift φ q v'` lies in the complex tangent kernel of `graphDefFn φ` at any point `w` with
`imTailCLM m w = q`. -/
theorem cdiff_graphDefFn_tangLift {m : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {w : EuclideanSpace ℂ (Fin (m + 2))}
    (hq : imTailCLM m w ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2))
    (v' : EuclideanSpace ℂ (Fin (m + 1))) :
    cdiff (graphDefFn φ) w (tangLift φ (imTailCLM m w) v') = 0 := by
  have hfd_eq : fderiv ℝ (graphDefFn φ) w =
      fderiv ℝ (graphDefFn φ) (liftZeroCLM m (imTailCLM m w)) := by
    conv_lhs => rw [eq_liftZero_add_re_single_zero w]
    exact fderiv_graphDefFn_add_real_single_zero _ _
  have hcd_eq : cdiff (graphDefFn φ) w = cdiff (graphDefFn φ) (liftZeroCLM m (imTailCLM m w)) := by
    ext v; simp [cdiff, hfd_eq]
  have ha0 : normalCoeff φ (imTailCLM m w) ≠ 0 := by
    intro h0; have := one_le_norm_normalCoeff hφ hq; rw [h0, norm_zero] at this; linarith
  rw [hcd_eq, tangLift_apply, map_sub, map_smul, smul_eq_mul]
  change _ - ((normalCoeff φ (imTailCLM m w))⁻¹ * _) * normalCoeff φ (imTailCLM m w) = 0
  rw [mul_comm ((normalCoeff φ (imTailCLM m w))⁻¹), mul_assoc, inv_mul_cancel₀ ha0, mul_one,
    sub_self]

/-- Every complex tangent vector `v` of `graphDefFn φ` at `w` equals
`tangLift φ (imTailCLM m w) (euclideanTail v)`. -/
theorem eq_tangLift_of_cdiff_eq_zero {m : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {w : EuclideanSpace ℂ (Fin (m + 2))}
    (hq : imTailCLM m w ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2))
    {v : EuclideanSpace ℂ (Fin (m + 2))} (hv : cdiff (graphDefFn φ) w v = 0) :
    v = tangLift φ (imTailCLM m w) (euclideanTail v) := by
  have hfd_eq : fderiv ℝ (graphDefFn φ) w =
      fderiv ℝ (graphDefFn φ) (liftZeroCLM m (imTailCLM m w)) := by
    conv_lhs => rw [eq_liftZero_add_re_single_zero w]
    exact fderiv_graphDefFn_add_real_single_zero _ _
  have hcd_eq : cdiff (graphDefFn φ) w = cdiff (graphDefFn φ) (liftZeroCLM m (imTailCLM m w)) := by
    ext u; simp [cdiff, hfd_eq]
  have ha0 : normalCoeff φ (imTailCLM m w) ≠ 0 := by
    intro h0; have := one_le_norm_normalCoeff hφ hq; rw [h0, norm_zero] at this; linarith
  have hv_split := eq_single_zero_add_tailEmb v
  rw [hcd_eq, hv_split, map_add, map_smul, smul_eq_mul] at hv
  have hv0 : v.ofLp 0 = -((normalCoeff φ (imTailCLM m w))⁻¹ *
      cdiff (graphDefFn φ) (liftZeroCLM m (imTailCLM m w)) (tailEmb m (euclideanTail v))) := by
    have hmul : v.ofLp 0 * normalCoeff φ (imTailCLM m w) =
        -cdiff (graphDefFn φ) (liftZeroCLM m (imTailCLM m w)) (tailEmb m (euclideanTail v)) :=
      eq_neg_of_add_eq_zero_left hv
    calc v.ofLp 0 = (v.ofLp 0 * normalCoeff φ (imTailCLM m w)) *
            (normalCoeff φ (imTailCLM m w))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ ha0, mul_one]
      _ = _ := by rw [hmul]; ring
  rw [tangLift_apply]
  conv_lhs => rw [hv_split, hv0]
  rw [neg_smul]
  abel

/-- Reduced boundary Levi form on `ℂ^{m+1}` at `q ∈ Q_m`. -/
noncomputable def redLevi {m : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (v' w' : EuclideanSpace ℂ (Fin (m + 1))) : ℂ :=
  TauCeti.leviForm (graphDefFn φ) (liftZeroCLM m q) (tangLift φ q v') (tangLift φ q w')

/-- Unfolding of `redLevi`. -/
@[simp] theorem redLevi_apply {m : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (v' w' : EuclideanSpace ℂ (Fin (m + 1))) :
    redLevi φ q v' w' =
      TauCeti.leviForm (graphDefFn φ) (liftZeroCLM m q) (tangLift φ q v') (tangLift φ q w') :=
  rfl

/-- `redLevi φ q` matches `TauCeti.leviForm (graphDefFn φ) w` at any `w` with
`imTailCLM m w = q`. -/
theorem leviForm_graphDefFn_eq_redLevi {m : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {w : EuclideanSpace ℂ (Fin (m + 2))}
    (hq : imTailCLM m w ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2))
    {v : EuclideanSpace ℂ (Fin (m + 2))} (hv : cdiff (graphDefFn φ) w v = 0) :
    TauCeti.leviForm (graphDefFn φ) w v v =
      redLevi φ (imTailCLM m w) (euclideanTail v) (euclideanTail v) := by
  have hL : TauCeti.leviForm (graphDefFn φ) w =
      TauCeti.leviForm (graphDefFn φ) (liftZeroCLM m (imTailCLM m w)) := by
    conv_lhs => rw [eq_liftZero_add_re_single_zero w]
    exact leviForm_graphDefFn_add_real_single_zero _ _
  conv_lhs => rw [hL, eq_tangLift_of_cdiff_eq_zero hφ hq hv]
  rfl

/-- `redLevi φ q` is real-analytic in `q` on `ball 0 (ρ / 2)` for fixed `v', w'`. -/
theorem analyticOnNhd_redLevi {m : ℕ} {ρ : ℝ} {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (v' w' : EuclideanSpace ℂ (Fin (m + 1))) :
    AnalyticOnNhd ℝ (fun q ↦ redLevi φ q v' w')
      (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2)) := by
  intro q hq
  have hr_an : AnalyticAt ℝ (graphDefFn φ) (liftZeroCLM m q) :=
    analyticOnNhd_graphDefFn hφ _ (liftZeroCLM_mem_ball hq)
  have hfd2 : AnalyticAt ℝ (fun x ↦ fderiv ℝ (fderiv ℝ (graphDefFn φ)) (liftZeroCLM m x)) q :=
    hr_an.fderiv.fderiv.comp ((liftZeroCLM m).analyticAt q)
  have ha0_an : AnalyticAt ℝ (normalCoeff φ) q :=
    (analyticAt_cdiff_apply hr_an (EuclideanSpace.single 0 1)).comp ((liftZeroCLM m).analyticAt q)
  have ha0_ne : normalCoeff φ q ≠ 0 := by
    intro h0; have := one_le_norm_normalCoeff hφ hq; rw [h0, norm_zero] at this; linarith
  have hlift_an : ∀ u' : EuclideanSpace ℂ (Fin (m + 1)),
      AnalyticAt ℝ (fun x ↦ tangLift φ x u') q := fun u' ↦ by
    have hcd : AnalyticAt ℝ
        (fun x ↦ cdiff (graphDefFn φ) (liftZeroCLM m x) (tailEmb m u')) q :=
      (analyticAt_cdiff_apply hr_an (tailEmb m u')).comp ((liftZeroCLM m).analyticAt q)
    have hsc : AnalyticAt ℝ (fun x ↦ (normalCoeff φ x)⁻¹ *
        cdiff (graphDefFn φ) (liftZeroCLM m x) (tailEmb m u')) q :=
      (ha0_an.inv ha0_ne).mul hcd
    have hsm : AnalyticAt ℝ (fun x ↦ ((normalCoeff φ x)⁻¹ *
        cdiff (graphDefFn φ) (liftZeroCLM m x) (tailEmb m u')) •
          EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)) q :=
      (((ContinuousLinearMap.id ℂ ℂ).smulRight
        (EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ))).restrictScalars ℝ).analyticAt _ |>.comp
          hsc
    have hsub : AnalyticAt ℝ (fun x ↦ tailEmb m u' - ((normalCoeff φ x)⁻¹ *
        cdiff (graphDefFn φ) (liftZeroCLM m x) (tailEmb m u')) •
          EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)) q :=
      analyticAt_const.sub hsm
    simpa only [tangLift_apply] using hsub
  have hbilin : ∀ (a b : (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → EuclideanSpace ℂ (Fin (m + 2))),
      AnalyticAt ℝ a q → AnalyticAt ℝ b q →
      AnalyticAt ℝ (fun x ↦ fderiv ℝ (fderiv ℝ (graphDefFn φ)) (liftZeroCLM m x) (a x) (b x)) q :=
    fun a b ha hb ↦ by
      let ev1 := ContinuousLinearMap.id ℝ
        (EuclideanSpace ℂ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℂ (Fin (m + 2)) →L[ℝ] ℝ)
      let ev2 := ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin (m + 2)) →L[ℝ] ℝ)
      have h1 : AnalyticAt ℝ
          (fun x ↦ fderiv ℝ (fderiv ℝ (graphDefFn φ)) (liftZeroCLM m x) (a x)) q :=
        (ev1.analyticAt_bilinear _).comp (hfd2.prod ha)
      exact (ev2.analyticAt_bilinear _).comp (h1.prod hb)
  have hv_an := hlift_an v'
  have hw_an := hlift_an w'
  have hIv_an : AnalyticAt ℝ (fun x ↦ I • tangLift φ x v') q :=
    (((I : ℂ) • ContinuousLinearMap.id ℂ _).restrictScalars ℝ).analyticAt _ |>.comp hv_an
  have hIw_an : AnalyticAt ℝ (fun x ↦ I • tangLift φ x w') q :=
    (((I : ℂ) • ContinuousLinearMap.id ℂ _).restrictScalars ℝ).analyticAt _ |>.comp hw_an
  have hre_an : AnalyticAt ℝ (fun x ↦ (redLevi φ x v' w').re) q := by
    have h : AnalyticAt ℝ (fun x ↦
        (fderiv ℝ (fderiv ℝ (graphDefFn φ)) (liftZeroCLM m x) (tangLift φ x v') (tangLift φ x w') +
         fderiv ℝ (fderiv ℝ (graphDefFn φ)) (liftZeroCLM m x)
          (I • tangLift φ x v') (I • tangLift φ x w')) / 4) q :=
      ((hbilin _ _ hv_an hw_an).add (hbilin _ _ hIv_an hIw_an)).div analyticAt_const
        (by norm_num : (4 : ℝ) ≠ 0)
    simpa only [redLevi_apply, TauCeti.re_leviForm_apply] using h
  have him_an : AnalyticAt ℝ (fun x ↦ (redLevi φ x v' w').im) q := by
    have h : AnalyticAt ℝ (fun x ↦
        (fderiv ℝ (fderiv ℝ (graphDefFn φ)) (liftZeroCLM m x)
          (I • tangLift φ x v') (tangLift φ x w') -
         fderiv ℝ (fderiv ℝ (graphDefFn φ)) (liftZeroCLM m x)
          (tangLift φ x v') (I • tangLift φ x w')) / 4) q :=
      ((hbilin _ _ hIv_an hw_an).sub (hbilin _ _ hv_an hIw_an)).div analyticAt_const
        (by norm_num : (4 : ℝ) ≠ 0)
    simpa only [redLevi_apply, TauCeti.im_leviForm_apply] using h
  have hcomb : AnalyticAt ℝ
      (fun x ↦ ((redLevi φ x v' w').re : ℂ) + ((redLevi φ x v' w').im : ℂ) * I) q :=
    ((Complex.ofRealCLM.analyticAt _).comp hre_an).add
      (((Complex.ofRealCLM.analyticAt _).comp him_an).mul analyticAt_const)
  simpa only [Complex.re_add_im] using hcomb

/-- Boundary Levi pseudoconvexity of `graphDefFn φ` on `ball 0 ρ` implies
`0 ≤ (redLevi φ q v' v').re` for `q` near `0`. -/
theorem re_redLevi_nonneg_of_hlevi {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hφ0 : φ (0, 0) = 0)
    (hlevi : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ, graphDefFn φ w = 0 →
      ∀ v : EuclideanSpace ℂ (Fin (m + 2)), cdiff (graphDefFn φ) w v = 0 →
        0 ≤ (TauCeti.leviForm (graphDefFn φ) w v v).re) :
    ∃ r > 0, r ≤ ρ / 2 ∧ ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r,
      ∀ v' : EuclideanSpace ℂ (Fin (m + 1)), 0 ≤ (redLevi φ q v' v').re := by
  have hcont : ContinuousAt φ (0, 0) := (hφ (0, 0) (mem_ball_self hρ)).continuousAt
  have hev : ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))), |φ q| < ρ / 4 := by
    have := hcont.eventually (Metric.ball_mem_nhds (φ (0, 0)) (show 0 < ρ / 4 by linarith))
    filter_upwards [this] with q hq
    simpa [hφ0, Real.dist_eq] using hq
  obtain ⟨r₀, hr₀_pos, hr₀_prop⟩ := Metric.eventually_nhds_iff_ball.mp hev
  set r : ℝ := min r₀ (ρ / 4)
  refine ⟨r, lt_min hr₀_pos (by linarith), (min_le_right _ _).trans (by linarith), fun q hq v' ↦ ?_⟩
  have hq_r0 : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀ :=
    Metric.ball_subset_ball (min_le_left _ _) hq
  have hq_half : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2) :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (by linarith)) hq
  let w : EuclideanSpace ℂ (Fin (m + 2)) :=
    liftZeroCLM m q + ((-φ q : ℝ) : ℂ) • EuclideanSpace.single 0 1
  have hw_ball : w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ := by
    rw [mem_ball_zero_iff]
    have h1 : ‖liftZeroCLM m q‖ ≤ 2 * ‖q‖ := norm_liftZeroCLM_le m q
    have hq_lt : ‖q‖ < ρ / 4 := (mem_ball_zero_iff.mp hq).trans_le (min_le_right _ _)
    have h2 : ‖((-φ q : ℝ) : ℂ) • EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)‖ = |φ q| := by
      have hsn : ‖EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)‖ = 1 := by simp
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg, hsn, mul_one]
    have h3 : |φ q| < ρ / 4 := hr₀_prop q hq_r0
    calc ‖w‖ ≤ ‖liftZeroCLM m q‖ + ‖((-φ q : ℝ) : ℂ) • EuclideanSpace.single 0 1‖ :=
          norm_add_le _ _
      _ < 2 * (ρ / 4) + ρ / 4 := by linarith
      _ < ρ := by linarith
  have hw_im : imTailCLM m w = q := by
    apply Prod.ext
    · have h0 : (EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)).ofLp 0 = 1 := by simp
      simp only [w, imTailCLM_apply, PiLp.add_apply, PiLp.smul_apply, liftZeroCLM_apply_zero, h0,
        smul_eq_mul, mul_one, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re]
      ring
    · simp only [w, imTailCLM_apply, euclideanTail_add, euclideanTail_smul,
        euclideanTail_single_zero, smul_zero, add_zero, euclideanTail_liftZeroCLM]
  have hw_zero : graphDefFn φ w = 0 := by
    rw [graphDefFn_add_real_single_zero, graphDefFn_apply, liftZeroCLM_apply_zero,
      euclideanTail_liftZeroCLM]
    simp
  have hcd : cdiff (graphDefFn φ) w (tangLift φ q v') = 0 := by
    have h := cdiff_graphDefFn_tangLift hφ (w := w) (by rwa [hw_im]) v'
    rwa [hw_im] at h
  have hL := hlevi w hw_ball hw_zero (tangLift φ q v') hcd
  have hLeq : TauCeti.leviForm (graphDefFn φ) w (tangLift φ q v') (tangLift φ q v') =
      redLevi φ q v' v' := by
    rw [redLevi_apply, leviForm_graphDefFn_add_real_single_zero]
  rwa [hLeq] at hL

/-- Converse: nonnegativity of `redLevi φ` on `ball 0 r` implies boundary Levi pseudoconvexity
of `graphDefFn φ` on `ball 0 (min r (ρ / 2))`. -/
theorem hlevi_of_re_redLevi_nonneg {m : ℕ} {ρ r : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hnonneg : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r,
      ∀ v' : EuclideanSpace ℂ (Fin (m + 1)), 0 ≤ (redLevi φ q v' v').re) :
    ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) (min r (ρ / 2)),
      graphDefFn φ w = 0 → ∀ v : EuclideanSpace ℂ (Fin (m + 2)),
        cdiff (graphDefFn φ) w v = 0 →
        0 ≤ (TauCeti.leviForm (graphDefFn φ) w v v).re := by
  intro w hw _ v hv
  have hq_r : imTailCLM m w ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r :=
    imTail_mem_ball (Metric.ball_subset_ball (min_le_left _ _) hw)
  have hq_half : imTailCLM m w ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2) :=
    imTail_mem_ball (Metric.ball_subset_ball (min_le_right _ _) hw)
  rw [leviForm_graphDefFn_eq_redLevi hφ hq_half hv]
  exact hnonneg _ hq_r (euclideanTail v)

end TangentLiftSec

/-! ### Scalar Levi Invariants and `2 × 2` Hermitian Linear Algebra -/

section HermInvariantsSec

/-- Canonical basis vector `e₁` in `ℂ¹`. -/
noncomputable def e10 : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1

/-- Canonical basis vector `e₁` in `ℂ²`. -/
noncomputable def e11 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1

/-- Canonical basis vector `e₂` in `ℂ²`. -/
noncomputable def e21 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

/-- Scalar Levi invariant `λ_φ(q) = Re(redLevi φ q e₁ e₁)` in dimension `m = 0` (`ℂ²`). -/
noncomputable def leviScalar (φ : ℝ × EuclideanSpace ℂ (Fin 1) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin 1)) : ℝ :=
  (redLevi φ q e10 e10).re

/-- Unfolding of `leviScalar`. -/
@[simp] theorem leviScalar_eq (φ : ℝ × EuclideanSpace ℂ (Fin 1) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin 1)) :
    leviScalar φ q = (redLevi φ q e10 e10).re := rfl

/-- Trace of the `2 × 2` reduced Levi matrix `H_φ` in dimension `m = 1` (`ℂ³`). -/
noncomputable def leviTrace (φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin 2)) : ℝ :=
  (redLevi φ q e11 e11).re + (redLevi φ q e21 e21).re

/-- Unfolding of `leviTrace`. -/
@[simp] theorem leviTrace_eq (φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin 2)) :
    leviTrace φ q = (redLevi φ q e11 e11).re + (redLevi φ q e21 e21).re := rfl

/-- Determinant of the `2 × 2` reduced Levi matrix `H_φ` in dimension `m = 1` (`ℂ³`). -/
noncomputable def leviDet (φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin 2)) : ℝ :=
  (redLevi φ q e11 e11).re * (redLevi φ q e21 e21).re -
    Complex.normSq (redLevi φ q e11 e21)

/-- Unfolding of `leviDet`. -/
@[simp] theorem leviDet_eq (φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin 2)) :
    leviDet φ q = (redLevi φ q e11 e11).re * (redLevi φ q e21 e21).re -
      Complex.normSq (redLevi φ q e11 e21) := rfl

/-- First adjugate-column vector `W₁ = (-H₀₁, H₀₀)` in `ℂ²`. -/
noncomputable def leviNull₁ (φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  (-redLevi φ q e11 e21) • e11 + ((redLevi φ q e11 e11).re : ℂ) • e21

/-- Second adjugate-column vector `W₂ = (H₁₁, -conj H₀₁)` in `ℂ²`. -/
noncomputable def leviNull₂ (φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  ((redLevi φ q e21 e21).re : ℂ) • e11 + (-conj (redLevi φ q e11 e21)) • e21

/-- Unfolding of `leviNull₁`. -/
@[simp] theorem leviNull₁_eq (φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin 2)) :
    leviNull₁ φ q = (-redLevi φ q e11 e21) • e11 + ((redLevi φ q e11 e11).re : ℂ) • e21 := rfl

/-- Unfolding of `leviNull₂`. -/
@[simp] theorem leviNull₂_eq (φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin 2)) :
    leviNull₂ φ q = ((redLevi φ q e21 e21).re : ℂ) • e11 +
      (-conj (redLevi φ q e11 e21)) • e21 := rfl

/-- Real-analyticity of `leviScalar φ` on `ball 0 (ρ / 2)`. -/
theorem analyticOnNhd_leviScalar {ρ : ℝ} {φ : ℝ × EuclideanSpace ℂ (Fin 1) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ)) :
    AnalyticOnNhd ℝ (leviScalar φ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (ρ / 2)) :=
  fun q hq ↦ (Complex.reCLM.analyticAt _).comp (analyticOnNhd_redLevi hφ e10 e10 q hq)

/-- Real-analyticity of `leviTrace φ` on `ball 0 (ρ / 2)`. -/
theorem analyticOnNhd_leviTrace {ρ : ℝ} {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ)) :
    AnalyticOnNhd ℝ (leviTrace φ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2)) :=
  fun q hq ↦ ((Complex.reCLM.analyticAt _).comp (analyticOnNhd_redLevi hφ e11 e11 q hq)).add
    ((Complex.reCLM.analyticAt _).comp (analyticOnNhd_redLevi hφ e21 e21 q hq))

/-- Real-analyticity of `leviDet φ` on `ball 0 (ρ / 2)`. -/
theorem analyticOnNhd_leviDet {ρ : ℝ} {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ)) :
    AnalyticOnNhd ℝ (leviDet φ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2)) := by
  intro q hq
  have h00 := (Complex.reCLM.analyticAt _).comp (analyticOnNhd_redLevi hφ e11 e11 q hq)
  have h11 := (Complex.reCLM.analyticAt _).comp (analyticOnNhd_redLevi hφ e21 e21 q hq)
  have h01r := (Complex.reCLM.analyticAt _).comp (analyticOnNhd_redLevi hφ e11 e21 q hq)
  have h01i := (Complex.imCLM.analyticAt _).comp (analyticOnNhd_redLevi hφ e11 e21 q hq)
  have hns : AnalyticAt ℝ (fun x ↦ Complex.normSq (redLevi φ x e11 e21)) q := by
    have h : AnalyticAt ℝ (fun x ↦ (redLevi φ x e11 e21).re * (redLevi φ x e11 e21).re +
        (redLevi φ x e11 e21).im * (redLevi φ x e11 e21).im) q :=
      (h01r.mul h01r).add (h01i.mul h01i)
    simpa only [Complex.normSq_apply] using h
  exact (h00.mul h11).sub hns

/-- Quadratic evaluation of a `1 × 1` Hermitian form on `ℂ¹`. -/
theorem re_redLevi_dim0_eq {ρ : ℝ} {φ : ℝ × EuclideanSpace ℂ (Fin 1) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) ρ))
    {q : ℝ × EuclideanSpace ℂ (Fin 1)}
    (hq : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 1)) (ρ / 2))
    (v' : EuclideanSpace ℂ (Fin 1)) :
    (redLevi φ q v' v').re = Complex.normSq (v'.ofLp 0) * leviScalar φ q := by
  have hv' : v' = (v'.ofLp 0) • e10 := by
    ext i; fin_cases i; simp [e10, PiLp.smul_apply]
  have hr_c2 : ContDiffAt ℝ 2 (graphDefFn φ) (liftZeroCLM 0 q) :=
    (analyticOnNhd_graphDefFn hφ _ (liftZeroCLM_mem_ball hq)).contDiffAt.of_le le_top
  have hcm : conj (v'.ofLp 0) * v'.ofLp 0 = (Complex.normSq (v'.ofLp 0) : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  have hself : TauCeti.leviForm (graphDefFn φ) (liftZeroCLM 0 q) (tangLift φ q e10)
      (tangLift φ q e10) = ((leviScalar φ q : ℝ) : ℂ) := by
    rw [leviScalar_eq, redLevi_apply, TauCeti.leviForm_apply_self hr_c2]
    simp
  have htv : tangLift φ q v' = (v'.ofLp 0) • tangLift φ q e10 := by
    conv_lhs => rw [hv']
    exact map_smul _ _ _
  simp only [redLevi_apply, htv, LinearMap.map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply,
    smul_eq_mul]
  rw [← mul_assoc, mul_comm (v'.ofLp 0), hcm, hself, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Decomposition of any `v' ∈ ℂ²` as `v₀ • e₁₁ + v₁ • e₂₁`. -/
theorem eq_coord_e11_add_e21 (v' : EuclideanSpace ℂ (Fin 2)) :
    v' = (v'.ofLp 0) • e11 + (v'.ofLp 1) • e21 := by
  ext i; fin_cases i <;> simp [e11, e21, PiLp.add_apply, PiLp.smul_apply]

/-- Quadratic expansion of a `2 × 2` Hermitian sesquilinear form `H`. -/
theorem herm2x2_quad_expand (h00 h11 : ℝ) (h01 : ℂ) (v0 v1 : ℂ) :
    (conj v0 * v0 * (h00 : ℂ) + conj v0 * v1 * h01 + conj v1 * v0 * conj h01 +
      conj v1 * v1 * (h11 : ℂ)).re =
    h00 * Complex.normSq v0 + 2 * (conj v0 * v1 * h01).re + h11 * Complex.normSq v1 := by
  have hconj : (conj v1 * v0 * conj h01).re = (conj v0 * v1 * h01).re := by
    have : conj (conj v0 * v1 * h01) = conj v1 * v0 * conj h01 := by
      simp [map_mul, mul_comm, mul_left_comm]
    rw [← this, Complex.conj_re]
  have hc0 : conj v0 * v0 = (Complex.normSq v0 : ℂ) := by rw [mul_comm, Complex.mul_conj]
  have hc1 : conj v1 * v1 = (Complex.normSq v1 : ℂ) := by rw [mul_comm, Complex.mul_conj]
  rw [Complex.add_re, Complex.add_re, Complex.add_re, hconj, hc0, hc1, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  ring

/-- Expansion of `(redLevi φ q v' v').re` in the basis `{e11, e21}` for `m = 1`. -/
theorem re_redLevi_dim1_eq {ρ : ℝ} {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    {q : ℝ × EuclideanSpace ℂ (Fin 2)}
    (hq : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2))
    (v' : EuclideanSpace ℂ (Fin 2)) :
    (redLevi φ q v' v').re =
      (redLevi φ q e11 e11).re * Complex.normSq (v'.ofLp 0) +
      2 * (conj (v'.ofLp 0) * v'.ofLp 1 * redLevi φ q e11 e21).re +
      (redLevi φ q e21 e21).re * Complex.normSq (v'.ofLp 1) := by
  have hr_c2 : ContDiffAt ℝ 2 (graphDefFn φ) (liftZeroCLM 1 q) :=
    (analyticOnNhd_graphDefFn hφ _ (liftZeroCLM_mem_ball hq)).contDiffAt.of_le le_top
  have hsymm := TauCeti.isSymm_leviForm hr_c2
  have h21 : redLevi φ q e21 e11 = conj (redLevi φ q e11 e21) := by
    rw [redLevi_apply, redLevi_apply]
    exact (hsymm.eq (tangLift φ q e11) (tangLift φ q e21)).symm
  have h00 : redLevi φ q e11 e11 = ((redLevi φ q e11 e11).re : ℂ) := by
    rw [redLevi_apply, TauCeti.leviForm_apply_self hr_c2]; simp
  have h11 : redLevi φ q e21 e21 = ((redLevi φ q e21 e21).re : ℂ) := by
    rw [redLevi_apply, TauCeti.leviForm_apply_self hr_c2]; simp
  have hexp : redLevi φ q v' v' =
      conj (v'.ofLp 0) * v'.ofLp 0 * ((redLevi φ q e11 e11).re : ℂ) +
      conj (v'.ofLp 0) * v'.ofLp 1 * redLevi φ q e11 e21 +
      conj (v'.ofLp 1) * v'.ofLp 0 * conj (redLevi φ q e11 e21) +
      conj (v'.ofLp 1) * v'.ofLp 1 * ((redLevi φ q e21 e21).re : ℂ) := by
    let L := TauCeti.leviForm (graphDefFn φ) (liftZeroCLM 1 q)
    let u0 := tangLift φ q e11
    let u1 := tangLift φ q e21
    have htv : tangLift φ q v' = (v'.ofLp 0) • u0 + (v'.ofLp 1) • u1 := by
      conv_lhs => rw [eq_coord_e11_add_e21 v']
      simp [u0, u1, map_add, map_smul]
    change L (tangLift φ q v') (tangLift φ q v') = _
    simp only [htv, map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    have hl00 : L u0 u0 = ((redLevi φ q e11 e11).re : ℂ) := h00
    have hl11 : L u1 u1 = ((redLevi φ q e21 e21).re : ℂ) := h11
    have hl10 : L u1 u0 = conj (redLevi φ q e11 e21) := h21
    have hl01 : L u0 u1 = redLevi φ q e11 e21 := rfl
    rw [hl00, hl11, hl10, hl01]
    ring
  rw [hexp]
  exact herm2x2_quad_expand _ _ _ _ _

/-- **2×2 Hermitian Sylvester criterion**: a `2 × 2` Hermitian quadratic form is positive
semidefinite if and only if its trace and determinant are nonnegative. -/
theorem herm2x2_psd_iff (h00 h11 : ℝ) (h01 : ℂ) :
    (∀ v0 v1 : ℂ, 0 ≤ h00 * Complex.normSq v0 + 2 * (conj v0 * v1 * h01).re +
        h11 * Complex.normSq v1) ↔
      0 ≤ h00 + h11 ∧ 0 ≤ h00 * h11 - Complex.normSq h01 := by
  constructor
  · intro hpsd
    have ha : 0 ≤ h00 := by simpa using hpsd 1 0
    have hb : 0 ≤ h11 := by simpa using hpsd 0 1
    refine ⟨add_nonneg ha hb, ?_⟩
    by_cases ha0 : h00 = 0
    · by_cases h01z : h01 = 0
      · simp [ha0, h01z]
      · have hpos : 0 < Complex.normSq h01 := Complex.normSq_pos.mpr h01z
        set t : ℝ := h11 / Complex.normSq h01 + 1
        have htest := hpsd (-((t : ℝ) : ℂ) * h01) (1 : ℂ)
        have hre : (conj (-((t : ℝ) : ℂ) * h01) * 1 * h01).re = -t * Complex.normSq h01 := by
          have hc : conj (-((t : ℝ) : ℂ) * h01) * 1 * h01 =
              -((t : ℂ) * (h01 * conj h01)) := by
            simp only [map_mul, map_neg, Complex.conj_ofReal, mul_one]
            ring
          rw [hc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
          ring
        rw [ha0, zero_mul, zero_add, hre, Complex.normSq_one, mul_one] at htest
        have ht : t * Complex.normSq h01 = h11 + Complex.normSq h01 := by
          dsimp only [t]; field_simp [hpos.ne']
        nlinarith
    · have ha_pos : 0 < h00 := lt_of_le_of_ne ha (Ne.symm ha0)
      have htest := hpsd (-h01) (h00 : ℂ)
      have hre : (conj (-h01) * (h00 : ℂ) * h01).re = -h00 * Complex.normSq h01 := by
        have hc : conj (-h01) * (h00 : ℂ) * h01 = -((h00 : ℂ) * (h01 * conj h01)) := by
          simp only [map_neg]; ring
        rw [hc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re]
        ring
      rw [hre, Complex.normSq_neg, Complex.normSq_ofReal] at htest
      nlinarith
  · rintro ⟨htr, hdet⟩ v0 v1
    have hprod : 0 ≤ h00 * h11 := by linarith [Complex.normSq_nonneg h01]
    have ha : 0 ≤ h00 := by
      by_contra h; push Not at h
      have hb : 0 < h11 := by linarith
      nlinarith
    have hb : 0 ≤ h11 := by
      by_contra h; push Not at h
      have ha' : 0 < h00 := by linarith
      nlinarith
    have hcs : |(conj v0 * v1 * h01).re| ^ 2 ≤
        (h00 * Complex.normSq v0) * (h11 * Complex.normSq v1) := by
      have h1 : |(conj v0 * v1 * h01).re| ^ 2 ≤ Complex.normSq (conj v0 * v1 * h01) := by
        rw [Complex.normSq_apply]
        nlinarith [sq_nonneg (conj v0 * v1 * h01).im, sq_abs (conj v0 * v1 * h01).re]
      have h2 : Complex.normSq (conj v0 * v1 * h01) =
          Complex.normSq v0 * Complex.normSq v1 * Complex.normSq h01 := by
        simp [map_mul]
      rw [h2] at h1
      calc |(conj v0 * v1 * h01).re| ^ 2
          ≤ Complex.normSq v0 * Complex.normSq v1 * Complex.normSq h01 := h1
        _ ≤ Complex.normSq v0 * Complex.normSq v1 * (h00 * h11) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
        _ = (h00 * Complex.normSq v0) * (h11 * Complex.normSq v1) := by ring
    have hnn_a : 0 ≤ h00 * Complex.normSq v0 := mul_nonneg ha (Complex.normSq_nonneg _)
    have hnn_b : 0 ≤ h11 * Complex.normSq v1 := mul_nonneg hb (Complex.normSq_nonneg _)
    have habs : 2 * |(conj v0 * v1 * h01).re| ≤
        h00 * Complex.normSq v0 + h11 * Complex.normSq v1 := by
      nlinarith [sq_nonneg (h00 * Complex.normSq v0 - h11 * Complex.normSq v1),
        sq_nonneg (2 * |(conj v0 * v1 * h01).re| -
          (h00 * Complex.normSq v0 + h11 * Complex.normSq v1)),
        abs_nonneg (conj v0 * v1 * h01).re]
    linarith [neg_abs_le (conj v0 * v1 * h01).re]

/-- **2×2 Hermitian Loewner monotonicity**: if `0 ≤ M ≤ H` as `2 × 2` Hermitian forms, then
`tr M ≤ tr H` and `det M ≤ det H`. -/
theorem herm2x2_loewner_mono {m00 m11 h00 h11 : ℝ} {m01 h01 : ℂ}
    (hm_tr : 0 ≤ m00 + m11) (hm_det : 0 ≤ m00 * m11 - Complex.normSq m01)
    (hle : ∀ v0 v1 : ℂ,
      m00 * Complex.normSq v0 + 2 * (conj v0 * v1 * m01).re + m11 * Complex.normSq v1 ≤
      h00 * Complex.normSq v0 + 2 * (conj v0 * v1 * h01).re + h11 * Complex.normSq v1) :
    m00 + m11 ≤ h00 + h11 ∧
      m00 * m11 - Complex.normSq m01 ≤ h00 * h11 - Complex.normSq h01 := by
  have hdiff_psd : ∀ v0 v1 : ℂ, 0 ≤ (h00 - m00) * Complex.normSq v0 +
      2 * (conj v0 * v1 * (h01 - m01)).re + (h11 - m11) * Complex.normSq v1 := fun v0 v1 ↦ by
    have h := hle v0 v1
    have hsub : (conj v0 * v1 * (h01 - m01)).re =
        (conj v0 * v1 * h01).re - (conj v0 * v1 * m01).re := by
      rw [mul_sub, Complex.sub_re]
    linarith
  obtain ⟨hd_tr, hd_det⟩ := (herm2x2_psd_iff (h00 - m00) (h11 - m11) (h01 - m01)).mp hdiff_psd
  refine ⟨by linarith, ?_⟩
  have hm_a : 0 ≤ m00 := by
    have := (herm2x2_psd_iff m00 m11 m01).mpr ⟨hm_tr, hm_det⟩ 1 0; simpa using this
  have hm_b : 0 ≤ m11 := by
    have := (herm2x2_psd_iff m00 m11 m01).mpr ⟨hm_tr, hm_det⟩ 0 1; simpa using this
  have hd_a : 0 ≤ h00 - m00 := by simpa using hdiff_psd 1 0
  have hd_b : 0 ≤ h11 - m11 := by simpa using hdiff_psd 0 1
  have hcross_sq : |(m01 * conj (h01 - m01)).re| ^ 2 ≤
      (m00 * (h11 - m11)) * (m11 * (h00 - m00)) := by
    have h1 : |(m01 * conj (h01 - m01)).re| ^ 2 ≤ Complex.normSq (m01 * conj (h01 - m01)) := by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg (m01 * conj (h01 - m01)).im, sq_abs (m01 * conj (h01 - m01)).re]
    have h2 : Complex.normSq (m01 * conj (h01 - m01)) =
        Complex.normSq m01 * Complex.normSq (h01 - m01) := by
      rw [map_mul, Complex.normSq_conj]
    rw [h2] at h1
    calc |(m01 * conj (h01 - m01)).re| ^ 2
        ≤ Complex.normSq m01 * Complex.normSq (h01 - m01) := h1
      _ ≤ (m00 * m11) * ((h00 - m00) * (h11 - m11)) :=
          mul_le_mul (by linarith) (by linarith) (Complex.normSq_nonneg _) (mul_nonneg hm_a hm_b)
      _ = (m00 * (h11 - m11)) * (m11 * (h00 - m00)) := by ring
  have hcross : 2 * (m01 * conj (h01 - m01)).re ≤ m00 * (h11 - m11) + m11 * (h00 - m00) := by
    have hnn1 : 0 ≤ m00 * (h11 - m11) := mul_nonneg hm_a hd_b
    have hnn2 : 0 ≤ m11 * (h00 - m00) := mul_nonneg hm_b hd_a
    have habs : 2 * |(m01 * conj (h01 - m01)).re| ≤ m00 * (h11 - m11) + m11 * (h00 - m00) := by
      nlinarith [sq_nonneg (m00 * (h11 - m11) - m11 * (h00 - m00)),
        abs_nonneg (m01 * conj (h01 - m01)).re]
    linarith [le_abs_self (m01 * conj (h01 - m01)).re]
  have hns_split : Complex.normSq h01 = Complex.normSq m01 + Complex.normSq (h01 - m01) +
      2 * (m01 * conj (h01 - m01)).re := by
    have heq : h01 = m01 + (h01 - m01) := by ring
    conv_lhs => rw [heq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  nlinarith

/-- **Exact `2 × 2` adjugate identity**:
`(h00 + h11) * (h11 * q00 + h00 * q11 - 2 * Re(h01 * conj q01)) = Q(W₁, W₁) + Q(W₂, W₂) +
det(H) * (q00 + q11)`. -/
theorem herm2x2_adj_identity (h00 h11 q00 q11 : ℝ) (h01 q01 : ℂ) :
    (h00 + h11) * (h11 * q00 + h00 * q11 - 2 * (h01 * conj q01).re) =
      (q00 * Complex.normSq (-h01) + 2 * (conj (-h01) * (h00 : ℂ) * q01).re +
        q11 * Complex.normSq (h00 : ℂ)) +
      (q00 * Complex.normSq (h11 : ℂ) + 2 * (conj (h11 : ℂ) * (-conj h01) * q01).re +
        q11 * Complex.normSq (-conj h01)) +
      (h00 * h11 - Complex.normSq h01) * (q00 + q11) := by
  have h1 : (conj (-h01) * (h00 : ℂ) * q01).re = -h00 * (h01 * conj q01).re := by
    simp only [map_neg, neg_mul, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2 : (conj (h11 : ℂ) * (-conj h01) * q01).re = -h11 * (h01 * conj q01).re := by
    simp only [Complex.conj_ofReal, mul_neg, neg_mul, Complex.neg_re, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h1, h2, Complex.normSq_neg, Complex.normSq_neg, Complex.normSq_conj, Complex.normSq_ofReal,
    Complex.normSq_ofReal]
  ring

/-- Determinant expansion `det(H + α Q)` for `2 × 2` Hermitian matrices. -/
theorem herm2x2_det_add_smul (h00 h11 q00 q11 α : ℝ) (h01 q01 : ℂ) :
    (h00 + α * q00) * (h11 + α * q11) - Complex.normSq (h01 + (α : ℂ) * q01) =
      (h00 * h11 - Complex.normSq h01) +
      α * (h11 * q00 + h00 * q11 - 2 * (h01 * conj q01).re) +
      α ^ 2 * (q00 * q11 - Complex.normSq q01) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

end HermInvariantsSec

/-! ### Sum-of-Squares Levi Calculus, `Q_F`, `Ψ_F`, `det Q_F`, and Bump Function -/

section BumpCalculusSec

/-- Radial square `R²(y, z') = y² + ‖z'‖²` on `Q_m = ℝ × ℂ^{m+1}`. -/
noncomputable def radSq {m : ℕ} (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) : ℝ :=
  q.1 ^ 2 + ‖q.2‖ ^ 2

/-- Unfolding of `radSq`. -/
@[simp] theorem radSq_eq {m : ℕ} (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) :
    radSq q = q.1 ^ 2 + ‖q.2‖ ^ 2 := rfl

/-- `radSq q = q.1² + ∑ j, ((q.2 j).re² + (q.2 j).im²)`. -/
theorem radSq_eq_sum_sq {m : ℕ} (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) :
    radSq q = q.1 ^ 2 + ∑ j : Fin (m + 1), (((q.2.ofLp j).re) ^ 2 + ((q.2.ofLp j).im) ^ 2) := by
  simp only [radSq_eq, EuclideanSpace.norm_sq_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Real-analyticity of `radSq` everywhere on `Q_m`. -/
theorem analyticOnNhd_radSq (m : ℕ) :
    AnalyticOnNhd ℝ (radSq (m := m)) univ := by
  intro q _
  have heq : (radSq (m := m)) = fun x ↦ x.1 ^ 2 +
      ∑ j : Fin (m + 1), (((x.2.ofLp j).re) ^ 2 + ((x.2.ofLp j).im) ^ 2) :=
    funext radSq_eq_sum_sq
  rw [heq]
  refine ((ContinuousLinearMap.fst ℝ ℝ _).analyticAt q).pow 2 |>.add ?_
  refine Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
  have hpj : AnalyticAt ℝ (fun x : ℝ × EuclideanSpace ℂ (Fin (m + 1)) ↦ x.2.ofLp j) q :=
    (((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ _)).analyticAt q
  exact ((Complex.reCLM.analyticAt _).comp hpj).pow 2 |>.add
    (((Complex.imCLM.analyticAt _).comp hpj).pow 2)

/-- `radSq q ≤ 2 * ‖q‖ ^ 2` and `‖q‖ ^ 2 ≤ radSq q`. -/
theorem norm_sq_le_radSq_and_le {m : ℕ} (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) :
    ‖q‖ ^ 2 ≤ radSq q ∧ radSq q ≤ 2 * ‖q‖ ^ 2 := by
  have h1 : |q.1| ≤ ‖q‖ := le_max_left _ _
  have h2 : ‖q.2‖ ≤ ‖q‖ := le_max_right _ _
  constructor
  · rw [Prod.norm_def, radSq_eq]
    rcases le_total ‖q.1‖ ‖q.2‖ with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg q.1]
    · rw [max_eq_left h, Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg ‖q.2‖]
  · rw [radSq_eq]
    have h1sq : q.1 ^ 2 ≤ ‖q‖ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg q.1, norm_nonneg q]
    have h2sq : ‖q.2‖ ^ 2 ≤ ‖q‖ ^ 2 := by nlinarith [norm_nonneg q.2, norm_nonneg q]
    linarith

/-- `cdiff` of a sum of real-differentiable functions. -/
theorem cdiff_finset_sum {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (s : Finset ι) {f : ι → V → ℝ} {x : V} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (v : V) :
    cdiff (fun y ↦ ∑ i ∈ s, f i y) x v = ∑ i ∈ s, cdiff (f i) x v := by
  have hfd : fderiv ℝ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, fderiv ℝ (f i) x :=
    (HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt).fderiv
  simp only [cdiff_apply, hfd, FunLike.coe_sum, Finset.sum_apply, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_sub_distrib]

/-- `cdiff` of a product `f * g`. -/
theorem cdiff_mul_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f g : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : V) :
    cdiff (f * g) x v = (f x : ℂ) * cdiff g x v + (g x : ℂ) * cdiff f x v := by
  have hfd : fderiv ℝ (f * g) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp only [cdiff_apply, hfd, add_apply, smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_mul]
  ring

/-- `cdiff` of a power `fun y ↦ f y ^ n`. -/
theorem cdiff_pow_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℝ} {x : V} (hf : DifferentiableAt ℝ f x) (n : ℕ) (v : V) :
    cdiff (fun y ↦ f y ^ n) x v = ((n : ℝ) * f x ^ (n - 1) : ℂ) * cdiff f x v := by
  have hfd : fderiv ℝ (fun y ↦ f y ^ n) x = ((n : ℝ) * f x ^ (n - 1)) • fderiv ℝ f x := by
    have hp := (hf.hasFDerivAt).pow n
    simpa [Nat.cast_comm] using hp.fderiv
  simp only [cdiff_apply, hfd, smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_pow]
  ring

/-- Levi form of a power `fun y ↦ f y ^ n` (`n ≥ 2`). -/
theorem leviForm_pow_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) {n : ℕ} (hn : 2 ≤ n) (v w : V) :
    TauCeti.leviForm (fun y ↦ f y ^ n) x v w =
      ((n : ℝ) * f x ^ (n - 1) : ℂ) * TauCeti.leviForm f x v w +
      ((n : ℝ) * ((n : ℝ) - 1) * f x ^ (n - 2) : ℂ) *
        ((4 : ℂ)⁻¹ * (conj (cdiff f x v) * cdiff f x w)) := by
  have hφ : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ n) (f x) :=
    (contDiff_id.pow n).contDiffAt
  have h1 := TauCeti.leviForm_scalar_comp_apply (φ := fun t : ℝ ↦ t ^ n) hφ hf v w
  have hd1 : deriv (fun t : ℝ ↦ t ^ n) (f x) = (n : ℝ) * f x ^ (n - 1) := by
    simp
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ n) (f x) =
      (n : ℝ) * ((n : ℝ) - 1) * f x ^ (n - 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hfn : deriv (fun t : ℝ ↦ t ^ n) = fun t : ℝ ↦ (n : ℝ) * t ^ (n - 1) :=
      funext fun t ↦ by simp
    rw [hfn, deriv_const_mul _ ((hasDerivAt_pow (n - 1) (f x)).differentiableAt)]
    have hd_sub : deriv (fun t : ℝ ↦ t ^ (n - 1)) (f x) =
        ((n - 1 : ℕ) : ℝ) * f x ^ (n - 1 - 1) := by
      simp
    rw [hd_sub, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hsub : n - 1 - 1 = n - 2 := by omega
    rw [hsub]; ring
  change TauCeti.leviForm ((fun t : ℝ ↦ t ^ n) ∘ f) x v w = _
  rw [h1, hd1, hd2, cdiff]
  push_cast; rfl

/-- Cauchy–Schwarz bound for `cdiff` of a sum of squares `G = ∑ ℓ, (F ℓ)^2`:
`‖cdiff G x v‖ ^ 2 ≤ 4 * G x * ∑ ℓ, ‖cdiff (F ℓ) x v‖ ^ 2`. -/
theorem norm_sq_cdiff_sum_sq_le {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (s : Finset ι) {F : ι → V → ℝ} {x : V} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) (v : V) :
    ‖cdiff (fun y ↦ ∑ i ∈ s, (F i y) ^ 2) x v‖ ^ 2 ≤
      4 * (∑ i ∈ s, (F i x) ^ 2) * ∑ i ∈ s, ‖cdiff (F i) x v‖ ^ 2 := by
  have hcd : cdiff (fun y ↦ ∑ i ∈ s, (F i y) ^ 2) x v =
      2 * ∑ i ∈ s, (F i x : ℂ) * cdiff (F i) x v := by
    rw [cdiff_finset_sum s (f := fun i y ↦ (F i y) ^ 2) (fun i hi ↦ (hF i hi).pow 2) v,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [cdiff_pow_apply (hF i hi) 2 v]
    simp; ring
  rw [hcd, norm_mul, mul_pow, show ‖(2 : ℂ)‖ ^ 2 = 4 by norm_num]
  have htri : ‖∑ i ∈ s, (F i x : ℂ) * cdiff (F i) x v‖ ≤
      ∑ i ∈ s, |F i x| * ‖cdiff (F i) x v‖ := by
    calc ‖∑ i ∈ s, (F i x : ℂ) * cdiff (F i) x v‖
        ≤ ∑ i ∈ s, ‖(F i x : ℂ) * cdiff (F i) x v‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, |F i x| * ‖cdiff (F i) x v‖ := Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ |F i x|) (fun i ↦ ‖cdiff (F i) x v‖)
  have hsq_abs : ∑ i ∈ s, |F i x| ^ 2 = ∑ i ∈ s, (F i x) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ sq_abs _
  rw [hsq_abs] at hcs
  have hsq : ‖∑ i ∈ s, (F i x : ℂ) * cdiff (F i) x v‖ ^ 2 ≤
      (∑ i ∈ s, |F i x| * ‖cdiff (F i) x v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith

/-- Real part of the diagonal Levi form of a sum of squares `G = ∑ ℓ, (F ℓ)^2`:
`(leviForm G x v v).re = 2 * ∑ ℓ, F ℓ x * (leviForm (F ℓ) x v v).re +
(1 / 2) * ∑ ℓ, ‖cdiff (F ℓ) x v‖ ^ 2`. -/
theorem re_leviForm_sum_sq_self {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (s : Finset ι) {F : ι → V → ℝ} {x : V} (hF : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) x) (v : V) :
    (TauCeti.leviForm (fun y ↦ ∑ i ∈ s, (F i y) ^ 2) x v v).re =
      2 * ∑ i ∈ s, F i x * (TauCeti.leviForm (F i) x v v).re +
      (1 / 2) * ∑ i ∈ s, ‖cdiff (F i) x v‖ ^ 2 := by
  have hsum : (fun y ↦ ∑ i ∈ s, (F i y) ^ 2) = ∑ i ∈ s, (fun y ↦ (F i y) ^ 2) := by
    funext y; simp
  rw [hsum, TauCeti.leviForm_sum s (fun i hi ↦ (hF i hi).pow 2)]
  simp only [LinearMap.sum_apply, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [leviForm_pow_apply (hF i hi) le_rfl v v]
  have hconj : conj (cdiff (F i) x v) * cdiff (F i) x v = ((‖cdiff (F i) x v‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hconj]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, pow_zero, mul_one, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  norm_num [Complex.inv_re, Complex.inv_im]
  ring

/-- Quadratic form `Q_F(q)(v', w') = ∑ ℓ, conj(∂(F_ℓ ∘ imTail)(lift q)(tangLift φ q v')) *
∂(F_ℓ ∘ imTail)(lift q)(tangLift φ q w')`. -/
noncomputable def quadFormF {m s : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (F : Fin s → (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin (m + 1)))
    (v' w' : EuclideanSpace ℂ (Fin (m + 1))) : ℂ :=
  ∑ ℓ : Fin s,
    conj (cdiff (fun z ↦ F ℓ (imTailCLM m z)) (liftZeroCLM m q) (tangLift φ q v')) *
      cdiff (fun z ↦ F ℓ (imTailCLM m z)) (liftZeroCLM m q) (tangLift φ q w')

/-- Diagonal real part of `quadFormF` equals the sum of squared norms. -/
theorem re_quadFormF_self {m s : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (F : Fin s → (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (v' : EuclideanSpace ℂ (Fin (m + 1))) :
    (quadFormF φ F q v' v').re =
      ∑ ℓ : Fin s,
        ‖cdiff (fun z ↦ F ℓ (imTailCLM m z)) (liftZeroCLM m q) (tangLift φ q v')‖ ^ 2 := by
  simp only [quadFormF, Complex.re_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- `0 ≤ (quadFormF φ F q v' v').re`. -/
theorem re_quadFormF_self_nonneg {m s : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (F : Fin s → (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (v' : EuclideanSpace ℂ (Fin (m + 1))) :
    0 ≤ (quadFormF φ F q v' v').re := by
  rw [re_quadFormF_self]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Expansion of `(quadFormF φ F q v' v').re` in the basis `{e11, e21}` for `m = 1`. -/
theorem re_quadFormF_dim1_eq {s : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ)
    (F : Fin s → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin 2)) (v' : EuclideanSpace ℂ (Fin 2)) :
    (quadFormF φ F q v' v').re =
      (quadFormF φ F q e11 e11).re * Complex.normSq (v'.ofLp 0) +
      2 * (conj (v'.ofLp 0) * v'.ofLp 1 * quadFormF φ F q e11 e21).re +
      (quadFormF φ F q e21 e21).re * Complex.normSq (v'.ofLp 1) := by
  let a : Fin s → ℂ := fun ℓ ↦
    cdiff (fun z ↦ F ℓ (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e11)
  let b : Fin s → ℂ := fun ℓ ↦
    cdiff (fun z ↦ F ℓ (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e21)
  have hlin : ∀ ℓ : Fin s,
      cdiff (fun z ↦ F ℓ (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q v') =
        v'.ofLp 0 * a ℓ + v'.ofLp 1 * b ℓ := fun ℓ ↦ by
    conv_lhs => rw [eq_coord_e11_add_e21 v']
    simp [a, b, map_add, map_smul, smul_eq_mul]
  have hq00 : (quadFormF φ F q e11 e11).re = ∑ ℓ, Complex.normSq (a ℓ) := by
    simp only [quadFormF, a, Complex.re_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hq11 : (quadFormF φ F q e21 e21).re = ∑ ℓ, Complex.normSq (b ℓ) := by
    simp only [quadFormF, b, Complex.re_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hq01 : quadFormF φ F q e11 e21 = ∑ ℓ, conj (a ℓ) * b ℓ := rfl
  rw [hq00, hq11, hq01, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [quadFormF, Complex.re_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [hlin ℓ]
  have hconj : conj (v'.ofLp 0 * a ℓ + v'.ofLp 1 * b ℓ) * (v'.ofLp 0 * a ℓ + v'.ofLp 1 * b ℓ) =
      conj (v'.ofLp 0) * v'.ofLp 0 * (conj (a ℓ) * a ℓ) +
      conj (v'.ofLp 0) * v'.ofLp 1 * (conj (a ℓ) * b ℓ) +
      conj (v'.ofLp 1) * v'.ofLp 0 * conj (conj (a ℓ) * b ℓ) +
      conj (v'.ofLp 1) * v'.ofLp 1 * (conj (b ℓ) * b ℓ) := by
    simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hca : conj (a ℓ) * a ℓ = (Complex.normSq (a ℓ) : ℂ) := by rw [mul_comm, Complex.mul_conj]
  have hcb : conj (b ℓ) * b ℓ = (Complex.normSq (b ℓ) : ℂ) := by rw [mul_comm, Complex.mul_conj]
  rw [hconj, hca, hcb]
  exact herm2x2_quad_expand (Complex.normSq (a ℓ)) (Complex.normSq (b ℓ))
    (conj (a ℓ) * b ℓ) (v'.ofLp 0) (v'.ofLp 1)

/-- Rank-1 adjugate-quadratic invariant `Ψ_F(q) = Q_F(W₁, W₁).re + Q_F(W₂, W₂).re`. -/
noncomputable def psiRank1 {s : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ)
    (F : Fin s → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin 2)) : ℝ :=
  (quadFormF φ F q (leviNull₁ φ q) (leviNull₁ φ q)).re +
    (quadFormF φ F q (leviNull₂ φ q) (leviNull₂ φ q)).re

/-- Unfolding of `psiRank1`. -/
@[simp] theorem psiRank1_eq {s : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ)
    (F : Fin s → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin 2)) :
    psiRank1 φ F q = (quadFormF φ F q (leviNull₁ φ q) (leviNull₁ φ q)).re +
      (quadFormF φ F q (leviNull₂ φ q) (leviNull₂ φ q)).re := rfl

/-- Rank-0 determinant invariant `det Q_F(q)` in `ℂ³`. -/
noncomputable def detQuadFormF {s : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ)
    (F : Fin s → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin 2)) : ℝ :=
  (quadFormF φ F q e11 e11).re * (quadFormF φ F q e21 e21).re -
    Complex.normSq (quadFormF φ F q e11 e21)

/-- Unfolding of `detQuadFormF`. -/
@[simp] theorem detQuadFormF_eq {s : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ)
    (F : Fin s → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin 2)) :
    detQuadFormF φ F q = (quadFormF φ F q e11 e11).re * (quadFormF φ F q e21 e21).re -
      Complex.normSq (quadFormF φ F q e11 e21) := rfl

/-- **Cauchy–Binet / Lagrange identity**: `detQuadFormF φ F q` is a nonnegative sum of squares of
`2 × 2` minors `a_i b_j - a_j b_i`. -/
theorem detQuadFormF_eq_sum_sq {s : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ)
    (F : Fin s → (ℝ × EuclideanSpace ℂ (Fin 2)) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin 2)) :
    detQuadFormF φ F q =
      (1 / 2) * ∑ p : Fin s × Fin s,
        Complex.normSq (cdiff (fun z ↦ F p.1 (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e11) *
          cdiff (fun z ↦ F p.2 (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e21) -
        cdiff (fun z ↦ F p.2 (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e11) *
          cdiff (fun z ↦ F p.1 (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e21)) := by
  let a : Fin s → ℂ := fun ℓ ↦
    cdiff (fun z ↦ F ℓ (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e11)
  let b : Fin s → ℂ := fun ℓ ↦
    cdiff (fun z ↦ F ℓ (imTailCLM 1 z)) (liftZeroCLM 1 q) (tangLift φ q e21)
  have h1 : (quadFormF φ F q e11 e11).re = ∑ i : Fin s, Complex.normSq (a i) := by
    simp only [quadFormF, a, Complex.re_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have h2 : (quadFormF φ F q e21 e21).re = ∑ j : Fin s, Complex.normSq (b j) := by
    simp only [quadFormF, b, Complex.re_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have h3 : Complex.normSq (quadFormF φ F q e11 e21) =
      ∑ i : Fin s, ∑ j : Fin s, (a i * conj (b i) * (conj (a j) * b j)).re := by
    have hns : ((Complex.normSq (∑ j : Fin s, conj (a j) * b j) : ℝ) : ℂ) =
        conj (∑ i : Fin s, conj (a i) * b i) * (∑ j : Fin s, conj (a j) * b j) := by
      rw [mul_comm, Complex.mul_conj]
    have hre := congrArg Complex.re hns
    rw [Complex.ofReal_re] at hre
    rw [show quadFormF φ F q e11 e21 = ∑ j : Fin s, conj (a j) * b j from rfl, hre,
      map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, Complex.re_sum, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
  have hprod : (∑ i : Fin s, Complex.normSq (a i)) * (∑ j : Fin s, Complex.normSq (b j)) =
      ∑ i : Fin s, ∑ j : Fin s, Complex.normSq (a i) * Complex.normSq (b j) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hrhs : ∑ p : Fin s × Fin s, Complex.normSq (a p.1 * b p.2 - a p.2 * b p.1) =
      ∑ i : Fin s, ∑ j : Fin s,
        (Complex.normSq (a i) * Complex.normSq (b j) + Complex.normSq (a j) * Complex.normSq (b i) -
          2 * (a i * conj (b i) * (conj (a j) * b j)).re) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : Complex.normSq (a i * b j - a j * b i) =
        Complex.normSq (a i * b j) + Complex.normSq (a j * b i) -
          2 * (a i * b j * conj (a j * b i)).re := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [hexp, map_mul, map_mul]
    have hmul : a i * b j * conj (a j * b i) = a i * conj (b i) * (conj (a j) * b j) := by
      simp only [map_mul]; ring
    rw [hmul]
  rw [detQuadFormF_eq, h1, h2, h3, hprod, hrhs]
  have hswap : ∑ i : Fin s, ∑ j : Fin s, Complex.normSq (a j) * Complex.normSq (b i) =
      ∑ i : Fin s, ∑ j : Fin s, Complex.normSq (a i) * Complex.normSq (b j) := by
    rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
  ring

/-- The core bumping function `B(q) = S(q)^{2M} * ((S(q)^4 - G(q))^2 + (1 / 2) * G(q)^2)`. -/
noncomputable def bumpFun (M : ℕ) {E : Type*} (S G : E → ℝ) (q : E) : ℝ :=
  S q ^ (2 * M) * ((S q ^ 4 - G q) ^ 2 + (1 / 2) * G q ^ 2)

/-- Unfolding of `bumpFun`. -/
@[simp] theorem bumpFun_apply (M : ℕ) {E : Type*} (S G : E → ℝ) (q : E) :
    bumpFun M S G q = S q ^ (2 * M) * ((S q ^ 4 - G q) ^ 2 + (1 / 2) * G q ^ 2) := rfl

/-- Expanded polynomial form of `bumpFun`:
`B = S^{2M+8} - 2 S^{2M+4} G + (3/2) S^{2M} G^2`. -/
theorem bumpFun_expand (M : ℕ) {E : Type*} (S G : E → ℝ) (q : E) :
    bumpFun M S G q =
      S q ^ (2 * M + 8) - 2 * (S q ^ (2 * M + 4) * G q) + (3 / 2) * (S q ^ (2 * M) * G q ^ 2) := by
  simp only [bumpFun_apply, pow_add]
  ring

/-- Pointwise lower bound `(1 / 3) * S q ^ (2 * M + 8) ≤ bumpFun M S G q` when `0 ≤ S q`. -/
theorem one_third_pow_le_bumpFun (M : ℕ) {E : Type*} (S G : E → ℝ) {q : E} (hS : 0 ≤ S q) :
    (1 / 3) * S q ^ (2 * M + 8) ≤ bumpFun M S G q := by
  rw [bumpFun_apply, pow_add]
  have h1 : (1 / 3) * (S q ^ 4) ^ 2 ≤ (S q ^ 4 - G q) ^ 2 + (1 / 2) * G q ^ 2 := by
    nlinarith [sq_nonneg (G q - (2 / 3) * S q ^ 4)]
  have hpow : S q ^ 8 = (S q ^ 4) ^ 2 := by ring
  rw [hpow]
  have hnn : 0 ≤ S q ^ (2 * M) := pow_nonneg hS _
  nlinarith

/-- Nonnegativity of `bumpFun M S G q` when `0 ≤ S q`. -/
theorem bumpFun_nonneg (M : ℕ) {E : Type*} (S G : E → ℝ) {q : E} (hS : 0 ≤ S q) :
    0 ≤ bumpFun M S G q :=
  (mul_nonneg (by positivity) (pow_nonneg hS _)).trans (one_third_pow_le_bumpFun M S G hS)

end BumpCalculusSec

end

end Complex

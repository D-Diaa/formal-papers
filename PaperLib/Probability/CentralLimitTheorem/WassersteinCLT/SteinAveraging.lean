/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.CentralLimitTheorem.WassersteinCLT.SteinTransport

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Non-Isotropic Whitening and Independent Sample Averaging for Stein Kernels

Proves under standard Lean axioms:

1. **Non-isotropic whitening transport--Stein inequality** (M. Ledoux, I. Nourdin, and G. Peccati,
   *Geom. Funct. Anal.* **25** (2015), no. 1, 256–306): for symmetric positive definite $S \succ 0$
   and any Stein kernel $T$ for $X$ under $P$,
   $$W_2\bigl(X_\# P, \mathcal{N}(0, S)\bigr)^2
     \le \|S\|_{\mathrm{op}}\, \|S^{-1}\|_{\mathrm{op}}^2
         \int_\Omega \|T(\omega) - S\|_{\mathrm{HS}}^2 \,\mathrm{d}P(\omega).$$
2. **Independent sample averaging for Stein kernels**: if $T$ is a Stein kernel for $X$ under $P$
   with $\mathbb{E}[T] = S \succ 0$, then $k^{-1} \sum_{r=1}^k T(\omega_r)$ is a Stein kernel for
   $k^{-1/2} \sum_{r=1}^k X(\omega_r)$ under $P^{\otimes k}$, yielding
   $$W_2\bigl(S_k(X_\# P), \mathcal{N}(0, S)\bigr)^2
     \le \|S\|_{\mathrm{op}}\, \|S^{-1}\|_{\mathrm{op}}^2\,
         \frac{1}{k}\int_\Omega \|T(\omega) - S\|_{\mathrm{HS}}^2 \,\mathrm{d}P(\omega).$$

## Main results

- `PaperLib.Probability.HasSteinKernel.comp_symm_matrix`
- `PaperLib.Probability.wassersteinEDist_two_sq_multivariateGaussian_le_of_hasSteinKernel`
- `PaperLib.Probability.HasSteinKernel.iidScaledSum`
- `PaperLib.Probability.wassersteinEDist_two_sq_iidScaledSumLaw_le_of_hasSteinKernel`

## References

- M. Ledoux, I. Nourdin, and G. Peccati, *Stein's method, logarithmic Sobolev and transport
  inequalities*, Geom. Funct. Anal. **25** (2015), no. 1, 256–306, DOI:10.1007/s00039-015-0312-0.
- D. Mikulincer, *A CLT in Stein's distance for generalized Wishart matrices and higher-order
  tensors*, Int. Math. Res. Not. **2022**, no. 18, 14139–14169, DOI:10.1093/imrn/rnaa336.
- I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus: From Stein's Method
  to Universality*, Cambridge Tracts in Mathematics **192**, Cambridge University Press, 2012,
  DOI:10.1017/CBO9781139084659.
-/

public section

open MeasureTheory ProbabilityTheory Set Function Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

namespace PaperLib.Probability

/-! ### Private matrix and calculus helpers -/

section Helpers

variable {ι : Type*} [Fintype ι]

private lemma frobenius_sq_eq_sum (A : Matrix ι ι ℝ) :
    ‖A‖ ^ 2 = ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  simp only [Nat.cast_ofNat, one_div,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma frobenius_norm_mul_le_l2_opNorm_left [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    ‖A * B‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖B‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_pow, frobenius_sq_eq_sum, frobenius_sq_eq_sum, Finset.sum_comm]
  have hcol (j : ι) :
      ∑ i : ι, ((A * B) i j) ^ 2 ≤
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 * ∑ i : ι, (B i j) ^ 2 := by
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ B i j)
    have hv_sq : ‖v‖ ^ 2 = ∑ i : ι, (B i j) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    have hAv_sq :
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ ^ 2 = ∑ i : ι, ((A * B) i j) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.toEuclideanCLM_apply_apply, Matrix.mul_apply]
    rw [← hv_sq, ← hAv_sq, ← mul_pow]
    exact sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v)
  calc
    ∑ j : ι, ∑ i : ι, ((A * B) i j) ^ 2
      ≤ ∑ j : ι, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 * ∑ i : ι, (B i j) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hcol j
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 * ∑ j : ι, ∑ i : ι, (B i j) ^ 2 := by
          rw [← Finset.mul_sum]
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 * ∑ i : ι, ∑ j : ι, (B i j) ^ 2 := by
          rw [Finset.sum_comm]

private lemma frobenius_norm_transpose (A : Matrix ι ι ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_sq_eq_sum,
    frobenius_sq_eq_sum, Finset.sum_comm]
  rfl

private lemma frobenius_norm_mul_le_l2_opNorm_right [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ‖ := by
  rw [← frobenius_norm_transpose (A * B), Matrix.transpose_mul, mul_comm]
  simpa only [frobenius_norm_transpose] using frobenius_norm_mul_le_l2_opNorm_left Bᵀ Aᵀ

private lemma norm_toEuclideanCLM_symm_sq [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A * A)‖ := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let L2 := Matrix.toEuclideanCLM (𝕜 := ℝ) (A * A)
  have hcomp : L.comp L = L2 := by
    ext x i
    simp only [ContinuousLinearMap.comp_apply, L, L2, Matrix.toEuclideanCLM_apply_apply,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hge : ‖L2‖ ≤ ‖L‖ ^ 2 := by
    rw [← hcomp, sq]
    exact ContinuousLinearMap.opNorm_comp_le L L
  have hle : ‖L‖ ^ 2 ≤ ‖L2‖ := by
    have hbound : ∀ x : EuclideanSpace ℝ ι, ‖L x‖ ^ 2 ≤ ‖L2‖ * ‖x‖ ^ 2 := fun x ↦ by
      have hinner : ⟪L x, L x⟫ = ⟪x, L2 x⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, L, L2, Matrix.toEuclideanCLM_apply_apply,
          Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hji : A j i = A i j := by
          rw [← Matrix.transpose_apply A i j, hA.eq]
        rw [hji]
        ring
      calc
        ‖L x‖ ^ 2 = ⟪L x, L x⟫ := (real_inner_self_eq_norm_sq (L x)).symm
        _ = ⟪x, L2 x⟫ := hinner
        _ ≤ ‖x‖ * ‖L2 x‖ := real_inner_le_norm x (L2 x)
        _ ≤ ‖x‖ * (‖L2‖ * ‖x‖) := mul_le_mul_of_nonneg_left (L2.le_opNorm x) (norm_nonneg x)
        _ = ‖L2‖ * ‖x‖ ^ 2 := by ring
    have hsqrt : ‖L‖ ≤ Real.sqrt ‖L2‖ :=
      L.opNorm_le_bound (Real.sqrt_nonneg _) fun x ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
          mul_pow, Real.sq_sqrt (norm_nonneg _)]
        exact hbound x
    have hsq := sq_le_sq₀ (norm_nonneg L) (Real.sqrt_nonneg _) |>.mpr hsqrt
    rwa [Real.sq_sqrt (norm_nonneg _)] at hsq
  exact le_antisymm hle hge

private lemma fderiv_apply_eq_sum_single [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : EuclideanSpace ℝ ι →L[ℝ] E) (v : EuclideanSpace ℝ ι) :
    L v = ∑ i : ι, v.ofLp i • L (EuclideanSpace.single i 1) := by
  have hv : v = ∑ i : ι, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]

omit [Fintype ι] in
private lemma measurable_entry {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Matrix ι ι ℝ}
    (hTm : Measurable T) (i j : ι) : Measurable (fun ω ↦ T ω i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hTm)

private lemma integrable_entry_of_norm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T : Ω → Matrix ι ι ℝ} (hTm : Measurable T)
    (hTnorm : Integrable (fun ω ↦ ‖T ω‖) P) (i j : ι) :
    Integrable (fun ω ↦ T ω i j) P :=
  hTnorm.mono' (measurable_entry hTm i j).aestronglyMeasurable
    (.of_forall fun ω ↦ Matrix.norm_apply_le_frobenius_norm (T ω) i j)

private lemma integrable_frobenius_norm_of_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Matrix ι ι ℝ} (S : Matrix ι ι ℝ)
    (hTm : Measurable T) (hT2 : Integrable (fun ω ↦ ‖T ω - S‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖T ω‖) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ ‖T ω‖) P := by
    have hsq : Measurable (fun ω ↦ Real.sqrt (∑ i : ι, ∑ j : ι, (T ω i j) ^ 2)) :=
      Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ ↦
        Finset.measurable_sum _ fun j _ ↦ (measurable_entry hTm i j).pow_const 2)
    have heq : (fun ω ↦ ‖T ω‖) = fun ω ↦ Real.sqrt (∑ i : ι, ∑ j : ι, (T ω i j) ^ 2) :=
      funext fun ω ↦ by rw [← Real.sqrt_sq (norm_nonneg (T ω)), frobenius_sq_eq_sum]
    rw [heq]; exact hsq.aestronglyMeasurable
  refine (hT2.add (integrable_const (1 + ‖S‖))).mono' hm (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have htri : ‖T ω‖ ≤ ‖T ω - S‖ + ‖S‖ := by simpa using norm_add_le (T ω - S) S
  have hsq : ‖T ω - S‖ ≤ ‖T ω - S‖ ^ 2 + 1 := by nlinarith [norm_nonneg (T ω - S)]
  dsimp only [Pi.add_apply]; linarith

private lemma hasCompactSupport_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} (hψc : HasCompactSupport ψ) {c : ℝ} (hc : c ≠ 0) (a : E) :
    HasCompactSupport (fun x ↦ ψ (c • x + a)) :=
  hψc.comp_homeomorph ((Homeomorph.smulOfNeZero c hc).trans (Homeomorph.addRight a))

private lemma fderiv_affine_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : E → ℝ) (hψ : ContDiff ℝ 1 ψ) (c : ℝ) (a x v : E) :
    fderiv ℝ (fun y ↦ ψ (c • y + a)) x v = c * fderiv ℝ ψ (c • x + a) v := by
  have h1 : HasFDerivAt (fun y : E ↦ c • y + a) (c • ContinuousLinearMap.id ℝ E) x := by
    simpa using ((hasFDerivAt_id x).const_smul c).add_const a
  have hcomp : HasFDerivAt (fun y ↦ ψ (c • y + a))
      ((fderiv ℝ ψ (c • x + a)).comp (c • ContinuousLinearMap.id ℝ E)) x :=
    ((hψ.differentiable one_ne_zero _).hasFDerivAt).comp x h1
  rw [hcomp.fderiv]
  simp [smul_eq_mul]

private lemma aesm_clm_apply {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : α → E →L[ℝ] F} {v : α → E}
    (hL : AEStronglyMeasurable L μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x ↦ L x (v x)) μ :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hL.prodMk hv)

end Helpers

/-! ### Section 1: Non-isotropic whitening transport--Stein inequality -/

section NonIsotropic

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Linear transformation of a Stein kernel by an invertible symmetric matrix $A$: if $T$ is a
Stein kernel for $X$ under $P$, then $A T A$ is a Stein kernel for $A X$ under $P$. -/
theorem HasSteinKernel.comp_symm_matrix {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {T : Ω → Matrix ι ι ℝ}
    (hTm : Measurable T) (hX : Integrable X P) (hTnorm : Integrable (fun ω ↦ ‖T ω‖) P)
    (hStein : HasSteinKernel P X T) {A : Matrix ι ι ℝ} (hAsymm : A.IsSymm)
    (hAunit : IsUnit A) :
    HasSteinKernel P (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (X ω))
      (fun ω ↦ A * T ω * A) := by
  rw [hasSteinKernel_iff] at hStein ⊢
  intro i h hh hhc
  obtain ⟨u, hu⟩ := hAunit
  let B : Matrix ι ι ℝ := ((u⁻¹ : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ)
  let LA : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let LAinv : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) B
  have hBA : B * A = 1 := by rw [← hu]; exact Units.inv_mul u
  have hAB : A * B = 1 := by rw [← hu]; exact Units.mul_inv u
  have hcomp_l : ∀ x, LAinv (LA x) = x := fun x ↦ by
    ext k
    simp only [LA, LAinv, Matrix.toEuclideanCLM_apply_apply]
    have hmul : (∑ j : ι, B k j * ∑ l : ι, A j l * x.ofLp l) =
        ∑ l : ι, (B * A) k l * x.ofLp l := by
      simp_rw [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, hBA]; simp [Matrix.one_apply]
  have hcomp_r : ∀ x, LA (LAinv x) = x := fun x ↦ by
    ext k
    simp only [LA, LAinv, Matrix.toEuclideanCLM_apply_apply]
    have hmul : (∑ j : ι, A k j * ∑ l : ι, B j l * x.ofLp l) =
        ∑ l : ι, (A * B) k l * x.ofLp l := by
      simp_rw [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, hAB]; simp [Matrix.one_apply]
  let eA : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι :=
    { toFun := LA
      invFun := LAinv
      left_inv := hcomp_l
      right_inv := hcomp_r
      continuous_toFun := LA.continuous
      continuous_invFun := LAinv.continuous }
  have hcomp_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ h (LA x)) := hh.comp LA.contDiff
  have hcomp_cs : HasCompactSupport (fun x ↦ h (LA x)) := hhc.comp_homeomorph eA
  obtain ⟨Mh, hMh⟩ := hh.continuous.bounded_above_of_compact_support hhc
  obtain ⟨Mdh, hMdh⟩ := (hh.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hhc.fderiv ℝ)
  have hXa_int (a : ι) : Integrable (fun ω ↦ (X ω).ofLp a * h (LA (X ω))) P := by
    have hm : AEStronglyMeasurable (fun ω ↦ (X ω).ofLp a * h (LA (X ω))) P :=
      ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp_aestronglyMeasurable
        hX.aestronglyMeasurable).mul
        (hh.continuous.comp LA.continuous |>.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    refine (hX.norm.const_mul Mh).mono' hm (.of_forall fun ω ↦ ?_)
    rw [norm_mul, mul_comm Mh]
    exact mul_le_mul (PiLp.norm_apply_le (X ω) a) (hMh _) (norm_nonneg _) (norm_nonneg _)
  have hL_rew (ω : Ω) :
      (LA (X ω)).ofLp i * h (LA (X ω)) = ∑ a : ι, A i a * ((X ω).ofLp a * h (LA (X ω))) := by
    rw [Matrix.toEuclideanCLM_apply_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hfderiv_comp (x : EuclideanSpace ℝ ι) (b : ι) :
      fderiv ℝ (fun y ↦ h (LA y)) x (EuclideanSpace.single b 1) =
        ∑ j : ι, A b j * fderiv ℝ h (LA x) (EuclideanSpace.single j 1) := by
    have h1 : HasFDerivAt (fun y ↦ h (LA y)) ((fderiv ℝ h (LA x)).comp LA) x :=
      ((hh.differentiable (by simp) _).hasFDerivAt).comp x LA.hasFDerivAt
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_single]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.toEuclideanCLM_apply_apply]
    have hsingle : (∑ k : ι, A j k * (EuclideanSpace.single b (1 : ℝ)).ofLp k) = A j b := by
      rw [Finset.sum_eq_single b]
      · simp [EuclideanSpace.single]
      · intro k _ hkb; simp [EuclideanSpace.single, hkb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hsingle, smul_eq_mul, ← Matrix.transpose_apply A b j, hAsymm.eq]
  have hTterm_int (a b j : ι) : Integrable (fun ω ↦
      T ω a b * (A b j * fderiv ℝ h (LA (X ω)) (EuclideanSpace.single j 1))) P := by
    have hTab := integrable_entry_of_norm hTm hTnorm a b
    have hder : AEStronglyMeasurable (fun ω ↦
        fderiv ℝ h (LA (X ω)) (EuclideanSpace.single j 1)) P :=
      aesm_clm_apply
        (((hh.continuous_fderiv (by simp)).comp LA.continuous).comp_aestronglyMeasurable
          hX.aestronglyMeasurable)
        aestronglyMeasurable_const
    have hm : AEStronglyMeasurable (fun ω ↦
        T ω a b * (A b j * fderiv ℝ h (LA (X ω)) (EuclideanSpace.single j 1))) P :=
      hTab.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul hder)
    refine (hTab.norm.const_mul (‖A b j‖ * Mdh)).mono' hm (.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_mul, mul_comm (‖A b j‖ * Mdh)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa [PiLp.norm_single] using
      ((fderiv ℝ h (LA (X ω))).le_opNorm (EuclideanSpace.single j 1)).trans
        (by simpa [PiLp.norm_single] using hMdh (LA (X ω)))
  have hL_int : ∫ ω, (LA (X ω)).ofLp i * h (LA (X ω)) ∂P =
      ∑ a : ι, ∫ ω, A i a * ((X ω).ofLp a * h (LA (X ω))) ∂P := by
    rw [← integral_finsetSum _ fun a _ ↦ (hXa_int a).const_mul _]
    exact integral_congr_ae (.of_forall hL_rew)
  have hstep : (∑ a : ι, ∫ ω, A i a * ((X ω).ofLp a * h (LA (X ω))) ∂P) =
      ∑ a : ι, ∫ ω, A i a * ∑ b : ι, ∑ j : ι,
        T ω a b * (A b j * fderiv ℝ h (LA (X ω)) (EuclideanSpace.single j 1)) ∂P := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_const_mul, integral_const_mul,
      hStein a (fun x ↦ h (LA x)) hcomp_smooth hcomp_cs]
    congr 1
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hfderiv_comp, Finset.mul_sum]
  rw [hL_int, hstep, ← integral_finsetSum _ fun a _ ↦ (integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun j _ ↦ hTterm_int a b j).const_mul _]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  have hrhs :
      (∑ j : ι, (A * T ω * A) i j * fderiv ℝ h (LA (X ω)) (EuclideanSpace.single j 1)) =
      ∑ a : ι, A i a * ∑ b : ι, ∑ j : ι,
        T ω a b * (A b j * fderiv ℝ h (LA (X ω)) (EuclideanSpace.single j 1)) := by
    have hmul (j : ι) : (A * T ω * A) i j = ∑ a : ι, ∑ b : ι, A i a * T ω a b * A b j := by
      rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    simp_rw [hmul, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  exact hrhs.symm

/-- **Non-isotropic Ledoux--Nourdin--Peccati Transport--Stein Inequality**:
if $S$ is symmetric positive definite and $T$ is a Stein kernel for $X$ under $P$, then
$$W_2\bigl(X_\# P, \mathcal{N}(0, S)\bigr)^2
  \le \|S\|_{\mathrm{op}}\, \|S^{-1}\|_{\mathrm{op}}^2
      \int_\Omega \|T(\omega) - S\|_{\mathrm{HS}}^2 \,\mathrm{d}P(\omega),$$
where operator norms are expressed via `‖Matrix.toEuclideanCLM (𝕜 := ℝ) ·‖` and the integrand uses
the Frobenius norm. -/
theorem wassersteinEDist_two_sq_multivariateGaussian_le_of_hasSteinKernel
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {T : Ω → Matrix ι ι ℝ}
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hXm : Measurable X) (hTm : Measurable T)
    (hX1 : Integrable X P)
    (hT2 : Integrable (fun ω ↦ ‖T ω - S‖ ^ 2) P)
    (hStein : HasSteinKernel P X T) :
    TauCeti.wassersteinEDist 2 (P.map X) (multivariateGaussian 0 S) ^ (2 : ℝ) ≤
      ENNReal.ofReal (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ ^ 2 *
        ∫ ω, ‖T ω - S‖ ^ 2 ∂P) := by
  set R : Matrix ι ι ℝ := CFC.sqrt S
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
  have hR_symm : R.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial, hR_herm.eq]
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hR_unit : IsUnit R := isUnit_of_mul_isUnit_left (hR_sq.symm ▸ hS.isUnit)
  have hRinv_symm : R⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hR_symm.eq]
  have hRinv_mul_R : R⁻¹ * R = 1 :=
    Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit)
  have hR_mul_Rinv : R * R⁻¹ = 1 :=
    Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit)
  have hRinv_unit : IsUnit R⁻¹ := ⟨⟨R⁻¹, R, hRinv_mul_R, hR_mul_Rinv⟩, rfl⟩
  have hRinv_sq : R⁻¹ * R⁻¹ = S⁻¹ := by rw [← Matrix.mul_inv_rev, hR_sq]
  have hLR_sq :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R‖ ^ 2 = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ := by
    rw [norm_toEuclideanCLM_symm_sq hR_symm, hR_sq]
  have hLRinv_sq :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹‖ ^ 2 = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ := by
    rw [norm_toEuclideanCLM_symm_sq hRinv_symm, hRinv_sq]
  let LR := Matrix.toEuclideanCLM (𝕜 := ℝ) R
  let LRinv := Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹
  let Y : Ω → EuclideanSpace ℝ ι := fun ω ↦ LRinv (X ω)
  let T' : Ω → Matrix ι ι ℝ := fun ω ↦ R⁻¹ * T ω * R⁻¹
  have hYm : Measurable Y := LRinv.continuous.measurable.comp hXm
  have hT'm : Measurable T' := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    have hent :
        (fun ω ↦ T' ω i j) = fun ω ↦ ∑ a : ι, ∑ b : ι, R⁻¹ i a * T ω a b * R⁻¹ b j := by
      funext ω; simp only [T', Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hent]
    exact Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
      (measurable_const.mul (measurable_entry hTm a b)).mul measurable_const
  have hTnorm : Integrable (fun ω ↦ ‖T ω‖) P := integrable_frobenius_norm_of_sub_sq S hTm hT2
  have hStein' : HasSteinKernel P Y T' :=
    hStein.comp_symm_matrix hTm hX1 hTnorm hRinv_symm hRinv_unit
  have hT'_sub (ω : Ω) : T' ω - 1 = R⁻¹ * (T ω - S) * R⁻¹ := by
    have h1 : R⁻¹ * S * R⁻¹ = 1 := by
      rw [← hR_sq, ← Matrix.mul_assoc, hRinv_mul_R, Matrix.one_mul, hR_mul_Rinv]
    simp only [T', Matrix.mul_sub, Matrix.sub_mul, h1]
  have hT'_norm_sq (ω : Ω) :
      ‖T' ω - 1‖ ^ 2 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ ^ 2 * ‖T ω - S‖ ^ 2 := by
    have h1 : ‖T' ω - 1‖ ≤ ‖LRinv‖ ^ 2 * ‖T ω - S‖ := by
      rw [hT'_sub]
      calc
        ‖R⁻¹ * (T ω - S) * R⁻¹‖
          ≤ ‖R⁻¹ * (T ω - S)‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹ᵀ‖ :=
              frobenius_norm_mul_le_l2_opNorm_right (R⁻¹ * (T ω - S)) R⁻¹
        _ = ‖R⁻¹ * (T ω - S)‖ * ‖LRinv‖ := by rw [hRinv_symm.eq]
        _ ≤ (‖LRinv‖ * ‖T ω - S‖) * ‖LRinv‖ :=
              mul_le_mul_of_nonneg_right (frobenius_norm_mul_le_l2_opNorm_left R⁻¹ (T ω - S))
                (norm_nonneg _)
        _ = ‖LRinv‖ ^ 2 * ‖T ω - S‖ := by ring
    rw [hLRinv_sq] at h1; rw [← mul_pow]
    exact sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr h1
  have hT'2 : Integrable (fun ω ↦ ‖T' ω - 1‖ ^ 2) P := by
    have hm : AEStronglyMeasurable (fun ω ↦ ‖T' ω - 1‖ ^ 2) P := by
      have hsum_m : Measurable (fun ω ↦ ∑ i : ι, ∑ j : ι, ((T' ω - 1) i j) ^ 2) :=
        Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
          ((measurable_entry hT'm i j).sub measurable_const).pow_const 2
      have heq :
          (fun ω ↦ ‖T' ω - 1‖ ^ 2) = fun ω ↦ ∑ i : ι, ∑ j : ι, ((T' ω - 1) i j) ^ 2 :=
        funext fun ω ↦ frobenius_sq_eq_sum (T' ω - 1)
      rw [heq]; exact hsum_m.aestronglyMeasurable
    refine (hT2.const_mul (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ ^ 2)).mono' hm
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hT'_norm_sq ω
  have hiso := wassersteinEDist_two_sq_stdGaussian_le_of_hasSteinKernel
    hYm hT'm (LRinv.integrable_comp hX1) hT'2 hStein'
  have hmapX : P.map X = (P.map Y).map LR := by
    rw [Measure.map_map LR.continuous.measurable hYm]
    congr 1; funext ω; ext k
    simp only [Function.comp_apply, Y, LR, LRinv, Matrix.toEuclideanCLM_apply_apply]
    have hmul : (∑ j : ι, R k j * ∑ l : ι, R⁻¹ j l * (X ω).ofLp l) =
        ∑ l : ι, (R * R⁻¹) k l * (X ω).ofLp l := by
      simp_rw [Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, hR_mul_Rinv]; simp [Matrix.one_apply]
  have hmapG : multivariateGaussian 0 S = (stdGaussian (EuclideanSpace ℝ ι)).map LR := by
    simp only [multivariateGaussian, zero_add, LR, R]
  have hint_le : ∫ ω, ‖T' ω - 1‖ ^ 2 ∂P ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ ^ 2 * ∫ ω, ‖T ω - S‖ ^ 2 ∂P := by
    rw [← integral_const_mul]; exact integral_mono hT'2 (hT2.const_mul _) hT'_norm_sq
  rw [hmapX, hmapG]
  calc
    TauCeti.wassersteinEDist 2 ((P.map Y).map LR) ((stdGaussian (EuclideanSpace ℝ ι)).map LR) ^
        (2 : ℝ)
      ≤ ENNReal.ofReal (‖LR‖ ^ 2) *
          TauCeti.wassersteinEDist 2 (P.map Y) (stdGaussian (EuclideanSpace ℝ ι)) ^ (2 : ℝ) :=
        wassersteinEDist_two_sq_map_continuousLinearMap_le LR
          (P.map Y) (stdGaussian (EuclideanSpace ℝ ι))
    _ ≤ ENNReal.ofReal (‖LR‖ ^ 2) * ENNReal.ofReal (∫ ω, ‖T' ω - 1‖ ^ 2 ∂P) := by gcongr
    _ ≤ ENNReal.ofReal (‖LR‖ ^ 2) *
          ENNReal.ofReal (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ ^ 2 *
            ∫ ω, ‖T ω - S‖ ^ 2 ∂P) := by gcongr
    _ = ENNReal.ofReal (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ ^ 2 * ∫ ω, ‖T ω - S‖ ^ 2 ∂P) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), hLR_sq, mul_assoc]

end NonIsotropic

/-! ### Section 2: Independent sample averaging for Stein kernels -/

section IidAveraging

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

private lemma piSplitEquiv_measurePreserving {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℕ} (r : Fin k) :
    let p : Fin k → Prop := fun s ↦ s = r
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k ↦ Ω) p
    let e₁ : ({s // p s} → Ω) ≃ᵐ Ω := MeasurableEquiv.funUnique {s // p s} Ω
    let Φ : (Fin k → Ω) ≃ᵐ Ω × ({s // ¬ p s} → Ω) :=
      e.trans (e₁.prodCongr (MeasurableEquiv.refl _))
    MeasurePreserving Φ (Measure.pi fun _ : Fin k ↦ P)
      (P.prod (Measure.pi fun _ : {s // ¬ p s} ↦ P)) := by
  intro p e e₁ Φ
  have hmp_split : MeasurePreserving e (Measure.pi fun _ : Fin k ↦ P)
      ((@Measure.pi {s // p s} (fun _ ↦ Ω) (Subtype.fintype p) _ (fun _ ↦ P)).prod
        (Measure.pi fun _ : {s // ¬ p s} ↦ P)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin k ↦ P) p
  have hpi_eq : @Measure.pi {s // p s} (fun _ ↦ Ω) (Subtype.fintype p) _ (fun _ ↦ P) =
      @Measure.pi {s // p s} (fun _ ↦ Ω) (Unique.fintype) _ (fun _ ↦ P) := by
    congr 1; exact Subsingleton.elim _ _
  have hmp_e₁ : MeasurePreserving e₁
      (@Measure.pi {s // p s} (fun _ ↦ Ω) (Unique.fintype) _ (fun _ ↦ P)) P :=
    measurePreserving_funUnique P {s // p s}
  rw [hpi_eq] at hmp_split
  exact (hmp_e₁.prod (MeasurePreserving.id _)).comp hmp_split

/-- Independent sample averaging preserves Stein kernels: if $T$ is a Stein kernel for $X$ under
$P$, then $k^{-1} \sum_{r=1}^k T(\omega_r)$ is a Stein kernel for the normalized independent sum
$k^{-1/2} \sum_{r=1}^k X(\omega_r)$ under $P^{\otimes k}$ for every $k \ge 1$. -/
theorem HasSteinKernel.iidScaledSum {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {T : Ω → Matrix ι ι ℝ}
    (hXm : Measurable X) (hTm : Measurable T)
    (hX1 : Integrable X P) (hTnorm : Integrable (fun ω ↦ ‖T ω‖) P)
    (hStein : HasSteinKernel P X T) {k : ℕ} (hk : 1 ≤ k) :
    HasSteinKernel (Measure.pi fun _ : Fin k ↦ P)
      (fun ω ↦ (Real.sqrt (k : ℝ))⁻¹ • ∑ r : Fin k, X (ω r))
      (fun ω ↦ (k : ℝ)⁻¹ • ∑ r : Fin k, T (ω r)) := by
  rw [hasSteinKernel_iff] at hStein ⊢
  intro i h hh hhc
  set Pk : Measure (Fin k → Ω) := Measure.pi (fun _ : Fin k ↦ P)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set c : ℝ := (Real.sqrt (k : ℝ))⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hk_pos).ne'
  have hc_sq : c * c = (k : ℝ)⁻¹ := by
    rw [← sq, inv_pow, Real.sq_sqrt hk_pos.le]
  set S_X : (Fin k → Ω) → EuclideanSpace ℝ ι := fun ω ↦ c • ∑ r : Fin k, X (ω r)
  have hSX_meas : Measurable S_X :=
    (Finset.measurable_sum _ fun r _ ↦ hXm.comp (measurable_pi_apply r)).const_smul c
  obtain ⟨Mh, hMh⟩ := hh.continuous.bounded_above_of_compact_support hhc
  obtain ⟨Mdh, hMdh⟩ := (hh.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hhc.fderiv ℝ)
  have hXr_int (r : Fin k) :
      Integrable (fun ω : Fin k → Ω ↦ (X (ω r)).ofLp i * h (S_X ω)) Pk := by
    have hXcomp : Integrable (fun ω : Fin k → Ω ↦ X (ω r)) Pk :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ P) r).integrable_comp_of_integrable
        hX1
    have hm : AEStronglyMeasurable (fun ω : Fin k → Ω ↦ (X (ω r)).ofLp i * h (S_X ω)) Pk :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
        hXcomp.aestronglyMeasurable).mul
        (hh.continuous.measurable.comp hSX_meas).aestronglyMeasurable
    refine (hXcomp.norm.const_mul Mh).mono' hm (.of_forall fun ω ↦ ?_)
    rw [norm_mul, mul_comm Mh]
    exact mul_le_mul (PiLp.norm_apply_le _ i) (hMh _) (norm_nonneg _) (norm_nonneg _)
  have hTr_int (r : Fin k) (j : ι) :
      Integrable (fun ω : Fin k → Ω ↦
        T (ω r) i j * fderiv ℝ h (S_X ω) (EuclideanSpace.single j 1)) Pk := by
    have hTij : Integrable (fun ω : Fin k → Ω ↦ T (ω r) i j) Pk :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ P) r).integrable_comp_of_integrable
        (integrable_entry_of_norm hTm hTnorm i j)
    have hder : AEStronglyMeasurable
        (fun ω : Fin k → Ω ↦ fderiv ℝ h (S_X ω) (EuclideanSpace.single j 1)) Pk :=
      aesm_clm_apply
        ((hh.continuous_fderiv (by simp)).measurable.comp hSX_meas).aestronglyMeasurable
        aestronglyMeasurable_const
    refine (hTij.norm.const_mul Mdh).mono' (hTij.aestronglyMeasurable.mul hder)
      (.of_forall fun ω ↦ ?_)
    rw [norm_mul, mul_comm Mdh]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa [PiLp.norm_single] using
      ((fderiv ℝ h (S_X ω)).le_opNorm (EuclideanSpace.single j 1)).trans
        (by simpa [PiLp.norm_single] using hMdh (S_X ω))
  have hL_rew : (fun ω : Fin k → Ω ↦ (S_X ω).ofLp i * h (S_X ω)) =
      fun ω ↦ ∑ r : Fin k, c * ((X (ω r)).ofLp i * h (S_X ω)) := by
    funext ω
    have hsum_i : (∑ r : Fin k, X (ω r)).ofLp i = ∑ r : Fin k, (X (ω r)).ofLp i :=
      map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) (fun r ↦ X (ω r)) Finset.univ
    simp only [S_X, PiLp.smul_apply, smul_eq_mul, hsum_i, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hR_rew : (fun ω : Fin k → Ω ↦
        ∑ j : ι, (((k : ℝ)⁻¹ • ∑ r : Fin k, T (ω r)) i j) *
          fderiv ℝ h (S_X ω) (EuclideanSpace.single j 1)) =
      fun ω ↦ ∑ r : Fin k, (k : ℝ)⁻¹ *
        ∑ j : ι, T (ω r) i j * fderiv ℝ h (S_X ω) (EuclideanSpace.single j 1) := by
    funext ω
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hL_rew, hR_rew,
    integral_finsetSum _ fun r _ ↦ (hXr_int r).const_mul c,
    integral_finsetSum _ fun r _ ↦ (integrable_finsetSum _ fun j _ ↦ hTr_int r j).const_mul _]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let p : Fin k → Prop := fun s ↦ s = r
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k ↦ Ω) p
  let e₁ : ({s // p s} → Ω) ≃ᵐ Ω := MeasurableEquiv.funUnique {s // p s} Ω
  let Φ : (Fin k → Ω) ≃ᵐ Ω × ({s // ¬ p s} → Ω) :=
    e.trans (e₁.prodCongr (MeasurableEquiv.refl _))
  set Prest : Measure ({s // ¬ p s} → Ω) := Measure.pi (fun _ : {s // ¬ p s} ↦ P)
  have hmp : MeasurePreserving Φ Pk (P.prod Prest) := piSplitEquiv_measurePreserving r
  have hΦ_r (x : Ω) (y : {s // ¬ p s} → Ω) : Φ.symm (x, y) r = x := by
    simp [Φ, e, e₁, p]; rfl
  have hΦ_ne (x : Ω) (y : {s // ¬ p s} → Ω) (s : Fin k) (hs : s ≠ r) :
      Φ.symm (x, y) s = y ⟨s, hs⟩ := by
    simp [Φ, e, e₁, p, hs]; rfl
  have hSX_split (x : Ω) (y : {s // ¬ p s} → Ω) :
      S_X (Φ.symm (x, y)) = c • X x + c • ∑ s : {s // ¬ p s}, X (y s) := by
    simp only [S_X, ← smul_add]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hΦ_r]
    congr 1
    refine Finset.sum_bij (fun s hs ↦ ⟨s, (Finset.mem_erase.mp hs).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using h)
      (fun s _ ↦ ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩, rfl⟩)
      (fun s hs ↦ by rw [hΦ_ne x y s (Finset.mem_erase.mp hs).1])
  have hL_pull : ∫ ω, c * ((X (ω r)).ofLp i * h (S_X ω)) ∂Pk =
      ∫ q : Ω × ({s // ¬ p s} → Ω),
        c * ((X q.1).ofLp i * h (c • X q.1 + c • ∑ s : {s // ¬ p s}, X (q.2 s)))
        ∂(P.prod Prest) := by
    rw [← hmp.symm.integral_comp Φ.symm.measurableEmbedding]
    refine integral_congr_ae (.of_forall fun ⟨x, y⟩ ↦ ?_)
    simp [hΦ_r, hSX_split]
  have hR_pull : ∫ ω, (k : ℝ)⁻¹ *
        ∑ j : ι, T (ω r) i j * fderiv ℝ h (S_X ω) (EuclideanSpace.single j 1) ∂Pk =
      ∫ q : Ω × ({s // ¬ p s} → Ω), (k : ℝ)⁻¹ *
        ∑ j : ι, T q.1 i j *
          fderiv ℝ h (c • X q.1 + c • ∑ s : {s // ¬ p s}, X (q.2 s))
            (EuclideanSpace.single j 1) ∂(P.prod Prest) := by
    rw [← hmp.symm.integral_comp Φ.symm.measurableEmbedding]
    refine integral_congr_ae (.of_forall fun ⟨x, y⟩ ↦ ?_)
    simp [hΦ_r, hSX_split]
  have hL_int_prod : Integrable (fun q : Ω × ({s // ¬ p s} → Ω) ↦
      c * ((X q.1).ofLp i * h (c • X q.1 + c • ∑ s : {s // ¬ p s}, X (q.2 s))))
      (P.prod Prest) :=
    ((hmp.symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr
      ((hXr_int r).const_mul c)).congr (.of_forall fun ⟨x, y⟩ ↦ by simp [hΦ_r, hSX_split])
  have hR_int_prod : Integrable (fun q : Ω × ({s // ¬ p s} → Ω) ↦ (k : ℝ)⁻¹ *
      ∑ j : ι, T q.1 i j *
        fderiv ℝ h (c • X q.1 + c • ∑ s : {s // ¬ p s}, X (q.2 s))
          (EuclideanSpace.single j 1)) (P.prod Prest) :=
    ((hmp.symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr
      ((integrable_finsetSum Finset.univ fun j _ ↦ hTr_int r j).const_mul ((k : ℝ)⁻¹))).congr
      (.of_forall fun ⟨x, y⟩ ↦ by simp [hΦ_r, hSX_split])
  rw [hL_pull, hR_pull, integral_prod_symm _ hL_int_prod, integral_prod_symm _ hR_int_prod]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  set a : EuclideanSpace ℝ ι := c • ∑ s : {s // ¬ p s}, X (y s)
  have hst := hStein i (fun z ↦ h (c • z + a))
    (hh.comp (((contDiff_const (c := c)).smul contDiff_id).add (contDiff_const (c := a))))
    (hasCompactSupport_affine hhc hc_ne a)
  dsimp only
  rw [integral_const_mul, hst, integral_const_mul]
  have hrew : (fun x : Ω ↦ ∑ j : ι, T x i j *
      fderiv ℝ (fun z ↦ h (c • z + a)) (X x) (EuclideanSpace.single j 1)) =
      fun x ↦ c * ∑ j : ι, T x i j * fderiv ℝ h (c • X x + a) (EuclideanSpace.single j 1) := by
    funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_affine_apply h (hh.of_le (by simp))]
    ring
  rw [hrew, integral_const_mul, ← mul_assoc, hc_sq]

/-- **Independent Sample Averaging Transport--Stein CLT**: if $T$ is a Stein kernel for $X$ under
$P$ with mean $\mathbb{E}[T] = S \succ 0$, then for every $k \ge 1$ the normalized $k$-sample
independent sum law $S_k(X_\# P)$ satisfies
$$W_2\bigl(S_k(X_\# P), \mathcal{N}(0, S)\bigr)^2
  \le \|S\|_{\mathrm{op}}\, \|S^{-1}\|_{\mathrm{op}}^2\,
      \frac{1}{k} \int_\Omega \|T(\omega) - S\|_{\mathrm{HS}}^2 \,\mathrm{d}P(\omega).$$ -/
theorem wassersteinEDist_two_sq_iidScaledSumLaw_le_of_hasSteinKernel
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {T : Ω → Matrix ι ι ℝ}
    {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hXm : Measurable X) (hTm : Measurable T)
    (hX1 : Integrable X P)
    (hT2 : Integrable (fun ω ↦ ‖T ω - S‖ ^ 2) P)
    (hTmean : ∀ i j : ι, ∫ ω, T ω i j ∂P = S i j)
    (hStein : HasSteinKernel P X T) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.wassersteinEDist 2 (iidScaledSumLaw (P.map X) k)
        (multivariateGaussian 0 S) ^ (2 : ℝ) ≤
      ENNReal.ofReal (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ *
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ ^ 2 *
        ((∫ ω, ‖T ω - S‖ ^ 2 ∂P) / (k : ℝ))) := by
  set Pk : Measure (Fin k → Ω) := Measure.pi (fun _ : Fin k ↦ P)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  set Xk : (Fin k → Ω) → EuclideanSpace ℝ ι :=
    fun ω ↦ (Real.sqrt (k : ℝ))⁻¹ • ∑ r : Fin k, X (ω r)
  set Tk : (Fin k → Ω) → Matrix ι ι ℝ := fun ω ↦ (k : ℝ)⁻¹ • ∑ r : Fin k, T (ω r)
  have hTnorm : Integrable (fun ω ↦ ‖T ω‖) P := integrable_frobenius_norm_of_sub_sq S hTm hT2
  have hXkm : Measurable Xk :=
    (continuous_const_smul _).measurable.comp
      (Finset.measurable_sum _ fun r _ ↦ hXm.comp (measurable_pi_apply r))
  have hTkm : Measurable Tk := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    have hent : (fun ω ↦ Tk ω i j) = fun ω ↦ (k : ℝ)⁻¹ * ∑ r : Fin k, T (ω r) i j := by
      funext ω; simp [Tk, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [hent]
    exact (Finset.measurable_sum _ fun r _ ↦
      (measurable_entry hTm i j).comp (measurable_pi_apply r)).const_mul _
  have hXk1 : Integrable Xk Pk := by
    have hsum : Integrable (fun ω : Fin k → Ω ↦ ∑ r : Fin k, X (ω r)) Pk :=
      integrable_finsetSum Finset.univ fun r _ ↦
        (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ P) r).integrable_comp_of_integrable
          hX1
    exact hsum.smul ((Real.sqrt (k : ℝ))⁻¹)
  have hSteink : HasSteinKernel Pk Xk Tk :=
    hStein.iidScaledSum hXm hTm hX1 hTnorm hk
  have hD_sq_int (i j : ι) : Integrable (fun ω : Ω ↦ (T ω i j - S i j) ^ 2) P := by
    have hm : AEStronglyMeasurable (fun ω ↦ (T ω i j - S i j) ^ 2) P :=
      ((measurable_entry hTm i j).sub measurable_const).pow_const 2 |>.aestronglyMeasurable
    refine hT2.mono' hm (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : |T ω i j - S i j| ≤ ‖T ω - S‖ := by
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm (T ω - S) i j
    simpa [sq_abs] using sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.mpr hle
  have hD_mean (i j : ι) : ∫ ω, (T ω i j - S i j) ∂P = 0 := by
    rw [integral_sub (integrable_entry_of_norm hTm hTnorm i j) (integrable_const _),
      hTmean i j, integral_const, probReal_univ, one_smul, sub_self]
  have hcross_int (i j : ι) (r s : Fin k) :
      Integrable (fun ω : Fin k → Ω ↦ (T (ω r) i j - S i j) * (T (ω s) i j - S i j)) Pk := by
    have h1 :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ P) r).integrable_comp_of_integrable
        (hD_sq_int i j)
    have h2 :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ P) s).integrable_comp_of_integrable
        (hD_sq_int i j)
    have hm : AEStronglyMeasurable
        (fun ω : Fin k → Ω ↦ (T (ω r) i j - S i j) * (T (ω s) i j - S i j)) Pk :=
      (((measurable_entry hTm i j).comp (measurable_pi_apply r)).sub measurable_const).mul
        (((measurable_entry hTm i j).comp (measurable_pi_apply s)).sub measurable_const)
          |>.aestronglyMeasurable
    refine (h1.add h2).mono' hm (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    change |T (ω r) i j - S i j| * |T (ω s) i j - S i j| ≤
      (T (ω r) i j - S i j) ^ 2 + (T (ω s) i j - S i j) ^ 2
    nlinarith [sq_abs (T (ω r) i j - S i j), sq_abs (T (ω s) i j - S i j),
      sq_nonneg (|T (ω r) i j - S i j| - |T (ω s) i j - S i j|)]
  have hcross_eq (i j : ι) (r s : Fin k) (hrs : r ≠ s) :
      ∫ ω, (T (ω r) i j - S i j) * (T (ω s) i j - S i j) ∂Pk = 0 := by
    let p : Fin k → Prop := fun t ↦ t = r
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin k ↦ Ω) p
    let e₁ : ({t // p t} → Ω) ≃ᵐ Ω := MeasurableEquiv.funUnique {t // p t} Ω
    let Φ : (Fin k → Ω) ≃ᵐ Ω × ({t // ¬ p t} → Ω) :=
      e.trans (e₁.prodCongr (MeasurableEquiv.refl _))
    set Prest : Measure ({t // ¬ p t} → Ω) := Measure.pi (fun _ : {t // ¬ p t} ↦ P)
    have hmp : MeasurePreserving Φ Pk (P.prod Prest) := piSplitEquiv_measurePreserving r
    have hΦ_r (x : Ω) (y : {t // ¬ p t} → Ω) : Φ.symm (x, y) r = x := by
      simp [Φ, e, e₁, p]; rfl
    have hΦ_s (x : Ω) (y : {t // ¬ p t} → Ω) : Φ.symm (x, y) s = y ⟨s, hrs.symm⟩ := by
      simp [Φ, e, e₁, p, hrs.symm]; rfl
    rw [← hmp.symm.integral_comp Φ.symm.measurableEmbedding]
    have hrew : (fun q : Ω × ({t // ¬ p t} → Ω) ↦
          (T (Φ.symm q r) i j - S i j) * (T (Φ.symm q s) i j - S i j)) =
        fun q ↦ (T q.1 i j - S i j) * (T (q.2 ⟨s, hrs.symm⟩) i j - S i j) := by
      funext ⟨x, y⟩; simp [hΦ_r, hΦ_s]
    rw [hrew, integral_prod_mul (f := fun x : Ω ↦ T x i j - S i j)
      (g := fun y : {t // ¬ p t} → Ω ↦ T (y ⟨s, hrs.symm⟩) i j - S i j),
      hD_mean i j, zero_mul]
  have hTk_sub_entry (ω : Fin k → Ω) (i j : ι) :
      ((Tk ω - S) i j) ^ 2 =
        ((k : ℝ) ^ 2)⁻¹ * ∑ r : Fin k, ∑ s : Fin k,
          (T (ω r) i j - S i j) * (T (ω s) i j - S i j) := by
    have hsub : (Tk ω - S) i j = (k : ℝ)⁻¹ * ∑ r : Fin k, (T (ω r) i j - S i j) := by
      simp only [Tk, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hsub, mul_pow, inv_pow, sq (∑ r : Fin k, (T (ω r) i j - S i j)), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.mul_sum]
  have hTk2 : Integrable (fun ω ↦ ‖Tk ω - S‖ ^ 2) Pk := by
    have heq : (fun ω ↦ ‖Tk ω - S‖ ^ 2) = fun ω ↦ ∑ i : ι, ∑ j : ι, ((Tk ω - S) i j) ^ 2 :=
      funext fun ω ↦ frobenius_sq_eq_sum (Tk ω - S)
    rw [heq]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    simp_rw [hTk_sub_entry]
    exact (integrable_finsetSum _ fun r _ ↦
      integrable_finsetSum _ fun s _ ↦ hcross_int i j r s).const_mul _
  have hTk_int_eq : ∫ ω, ‖Tk ω - S‖ ^ 2 ∂Pk = (∫ ω, ‖T ω - S‖ ^ 2 ∂P) / (k : ℝ) := by
    have heq_k : (fun ω ↦ ‖Tk ω - S‖ ^ 2) = fun ω ↦ ∑ i : ι, ∑ j : ι, ((Tk ω - S) i j) ^ 2 :=
      funext fun ω ↦ frobenius_sq_eq_sum (Tk ω - S)
    have heq_1 : (fun ω ↦ ‖T ω - S‖ ^ 2) = fun ω ↦ ∑ i : ι, ∑ j : ι, (T ω i j - S i j) ^ 2 :=
      funext fun ω ↦ frobenius_sq_eq_sum (T ω - S)
    rw [heq_k, heq_1,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ by
        simp_rw [hTk_sub_entry]
        exact (integrable_finsetSum _ fun r _ ↦
          integrable_finsetSum _ fun s _ ↦ hcross_int i j r s).const_mul _,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hD_sq_int i j,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ by
        simp_rw [hTk_sub_entry]
        exact (integrable_finsetSum _ fun r _ ↦
          integrable_finsetSum _ fun s _ ↦ hcross_int i j r s).const_mul _,
      integral_finsetSum _ fun j _ ↦ hD_sq_int i j, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [hTk_sub_entry]
    rw [integral_const_mul,
      integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ hcross_int i j r s]
    have hdiag : ∀ r : Fin k,
        ∫ ω, (∑ s : Fin k, (T (ω r) i j - S i j) * (T (ω s) i j - S i j)) ∂Pk =
          ∫ ω, (T ω i j - S i j) ^ 2 ∂P := fun r ↦ by
      rw [integral_finsetSum _ fun s _ ↦ hcross_int i j r s,
        Finset.sum_eq_single r (fun s _ hsr ↦ hcross_eq i j r s hsr.symm)
          (fun hr ↦ absurd (Finset.mem_univ r) hr)]
      simp_rw [← sq]
      have hmp_r := (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ P) r).map_eq
      rw [← hmp_r]
      exact (integral_map (measurable_pi_apply r).aemeasurable
        (by rw [hmp_r]; exact (hD_sq_int i j).aestronglyMeasurable)).symm
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hlaw : Pk.map Xk = iidScaledSumLaw (P.map X) k := by
    rw [iidScaledSumLaw_def, ← Measure.pi_map_pi (fun _ : Fin k ↦ hXm.aemeasurable),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [← hlaw, ← hTk_int_eq]
  exact wassersteinEDist_two_sq_multivariateGaussian_le_of_hasSteinKernel
    hS hXkm hTkm hXk1 hTk2 hSteink

end IidAveraging

end PaperLib.Probability

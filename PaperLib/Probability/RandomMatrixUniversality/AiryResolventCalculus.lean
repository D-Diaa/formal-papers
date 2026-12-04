module

public import PaperLib.Probability.RandomMatrixUniversality.AiryHankelOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Airy Resolvent Calculus, Blowup Threshold, and Parameter Derivatives

This module builds the differential calculus on $H_+ = L^2((0, \infty); \mathbb{R})$ for the
shifted Airy integral operator $\widetilde{K}_s$ and its Neumann resolvent
$R_{\lambda, s} = (I - \lambda \widetilde{K}_s)^{-1}$:

1. Concrete Airy vectors $\mathbf{a}_s, \mathbf{a}'_s, \mathbf{b}_s, M_x \mathbf{a}_s \in H_+$
   and the bounded $x$-multiplication operator $L_s$ with commutator
   $L_s - L_s^\dagger = \mathbf{a}_s \otimes \mathbf{a}'_s - \mathbf{a}'_s \otimes \mathbf{a}_s$.
2. Parameter derivatives in $H_+$ and $\mathcal{L}(H_+)$, including
   $\frac{d}{ds} \widetilde{K}_s = -\mathbf{a}_s \otimes \mathbf{a}_s$.
3. Continuity of $\nu(s) = \|\widetilde{K}_s\|$ and its continuous strictly increasing inverse
   `airyBlowupPoint` on $(1, \infty)$.
4. Neumann-series resolvent $R_{\lambda, s}$, Hankel factorization
   $R_{\lambda, s} = I + \lambda B_s R_{\lambda, s} B_s$, joint continuity, and
   $\frac{d}{ds} R_{\lambda, s} = -\lambda (R_{\lambda, s} \mathbf{a}_s) \otimes
   (R_{\lambda, s} \mathbf{a}_s)$.
-/

public section
noncomputable section

open MeasureTheory Filter Topology Real Complex InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

private lemma abs_mul_exp_le_exp {c : ℝ} (hc : 0 < c) (x : ℝ) (_hx : 0 ≤ x) :
    x * Real.exp (-c * x) ≤ c⁻¹ * Real.exp (-1) := by
  have h1 : c * x * Real.exp (-(c * x)) ≤ Real.exp (-1) := by
    have hle := Real.add_one_le_exp (c * x - 1)
    have hmul : c * x ≤ Real.exp (c * x - 1) := by linarith
    calc c * x * Real.exp (-(c * x))
        ≤ Real.exp (c * x - 1) * Real.exp (-(c * x)) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : x * Real.exp (-c * x) = c⁻¹ * (c * x * Real.exp (-(c * x))) := by
    have hc' : c ≠ 0 := hc.ne'
    rw [show -c * x = -(c * x) by ring]
    field_simp [hc']
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)

private lemma norm_toLp_le_of_ae_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (h : ∀ᵐ x ∂μ, |f x| ≤ g x) :
    ‖hf.toLp f‖ ≤ ‖hg.toLp g‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  refine ENNReal.toReal_mono hg.eLpNorm_ne_top ?_
  refine eLpNorm_mono_ae hf.aestronglyMeasurable ?_
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact hx.trans (le_abs_self _)

private lemma hasDerivAt_toLp_of_second_deriv_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F F' F'' : ℝ → α → ℝ} {G : α → ℝ} {s₀ δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ s, MemLp (F s) 2 μ) (hF' : MemLp (F' s₀) 2 μ) (hG : MemLp G 2 μ)
    (hd1 : ∀ s ∈ Set.Icc (s₀ - δ) (s₀ + δ), ∀ x, HasDerivAt (fun t ↦ F t x) (F' s x) s)
    (hd2 : ∀ s ∈ Set.Icc (s₀ - δ) (s₀ + δ), ∀ x, HasDerivAt (fun t ↦ F' t x) (F'' s x) s)
    (hbound : ∀ᵐ x ∂μ, ∀ s ∈ Set.Icc (s₀ - δ) (s₀ + δ), |F'' s x| ≤ G x) :
    HasDerivAt (fun s ↦ (hF s).toLp (F s)) (hF'.toLp (F' s₀)) s₀ := by
  rw [hasDerivAt_iff_tendsto]
  have hrem : ∀ s ∈ Set.Icc (s₀ - δ) (s₀ + δ),
      ‖(hF s).toLp (F s) - (hF s₀).toLp (F s₀) - (s - s₀) • hF'.toLp (F' s₀)‖ ≤
        ‖s - s₀‖ ^ 2 * ‖hG.toLp G‖ := by
    intro s hs
    have hsub : Set.uIcc s₀ s ⊆ Set.Icc (s₀ - δ) (s₀ + δ) := by
      refine Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩ hs
    have hpt : ∀ᵐ x ∂μ,
        |F s x - F s₀ x - (s - s₀) * F' s₀ x| ≤ ‖s - s₀‖ ^ 2 * G x := by
      filter_upwards [hbound] with x hx
      have hG0 : 0 ≤ G x := (abs_nonneg _).trans (hx s₀ ⟨by linarith, by linarith⟩)
      have hF'diff : ∀ t ∈ Set.uIcc s₀ s, ‖F' t x - F' s₀ x‖ ≤ G x * ‖s - s₀‖ := fun t ht ↦ by
        have h1 : ‖F' t x - F' s₀ x‖ ≤ G x * ‖t - s₀‖ :=
          (convex_uIcc s₀ s).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun u hu ↦ (hd2 u (hsub hu) x).hasDerivWithinAt)
            (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hx u (hsub hu))
            Set.left_mem_uIcc ht
        have hts : ‖t - s₀‖ ≤ ‖s - s₀‖ := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          rcases le_total s₀ s with hle | hle
          · rw [Set.uIcc_of_le hle] at ht
            rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [ht.2]
          · rw [Set.uIcc_of_ge hle] at ht
            rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [ht.1]
        exact h1.trans (mul_le_mul_of_nonneg_left hts hG0)
      let g : ℝ → ℝ := fun t ↦ F t x - (t - s₀) * F' s₀ x
      have hg_deriv : ∀ t ∈ Set.uIcc s₀ s, HasDerivWithinAt g (F' t x - F' s₀ x)
          (Set.uIcc s₀ s) t := fun t ht ↦ by
        have hlin : HasDerivAt (fun t ↦ (t - s₀) * F' s₀ x) (F' s₀ x) t := by
          simpa using ((hasDerivAt_id t).sub_const s₀).mul_const (F' s₀ x)
        exact ((hd1 t (hsub ht) x).sub hlin).hasDerivWithinAt
      have hg_bound := (convex_uIcc s₀ s).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv
        hF'diff Set.left_mem_uIcc Set.right_mem_uIcc
      have hgeq : g s - g s₀ = F s x - F s₀ x - (s - s₀) * F' s₀ x := by
        simp [g]; ring
      rw [hgeq, Real.norm_eq_abs] at hg_bound
      calc |F s x - F s₀ x - (s - s₀) * F' s₀ x|
          ≤ G x * ‖s - s₀‖ * ‖s - s₀‖ := hg_bound
        _ = ‖s - s₀‖ ^ 2 * G x := by ring
    have hmem_lhs : MemLp (fun x ↦ F s x - F s₀ x - (s - s₀) * F' s₀ x) 2 μ :=
      ((hF s).sub (hF s₀)).sub (hF'.const_mul (s - s₀))
    have hmem_rhs : MemLp (fun x ↦ ‖s - s₀‖ ^ 2 * G x) 2 μ := hG.const_mul (‖s - s₀‖ ^ 2)
    have hlhs_eq : (hF s).toLp (F s) - (hF s₀).toLp (F s₀) - (s - s₀) • hF'.toLp (F' s₀) =
        hmem_lhs.toLp (fun x ↦ F s x - F s₀ x - (s - s₀) * F' s₀ x) := by
      rw [← MemLp.toLp_sub, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]
      rfl
    have hrhs_eq : ‖hmem_rhs.toLp (fun x ↦ ‖s - s₀‖ ^ 2 * G x)‖ = ‖s - s₀‖ ^ 2 * ‖hG.toLp G‖ := by
      have : hmem_rhs.toLp (fun x ↦ ‖s - s₀‖ ^ 2 * G x) = (‖s - s₀‖ ^ 2) • hG.toLp G := by
        rw [← MemLp.toLp_const_smul]; rfl
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hlhs_eq, ← hrhs_eq]
    exact norm_toLp_le_of_ae_abs_le hmem_lhs hmem_rhs hpt
  have hlim : Tendsto (fun s : ℝ ↦ ‖s - s₀‖ * ‖hG.toLp G‖) (𝓝 s₀) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ ↦ ‖s - s₀‖) (𝓝 s₀) (𝓝 0) := by
      simpa using (continuous_id.sub (continuous_const (y := s₀))).norm.tendsto s₀
    simpa using h0.mul_const ‖hG.toLp G‖
  refine squeeze_zero_norm' (a := fun s ↦ ‖s - s₀‖ * ‖hG.toLp G‖) ?_ hlim
  have hmem_nhds : Set.Icc (s₀ - δ) (s₀ + δ) ∈ 𝓝 s₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [hmem_nhds] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hne : s = s₀
  · simp [hne]
  · have hpos : 0 < ‖s - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    calc ‖s - s₀‖⁻¹ * ‖(hF s).toLp (F s) - (hF s₀).toLp (F s₀) - (s - s₀) • hF'.toLp (F' s₀)‖
        ≤ ‖s - s₀‖⁻¹ * (‖s - s₀‖ ^ 2 * ‖hG.toLp G‖) :=
          mul_le_mul_of_nonneg_left (hrem s hs) (inv_nonneg.mpr hpos.le)
      _ = ‖s - s₀‖ * ‖hG.toLp G‖ := by
          rw [sq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]


/-! ### Concrete $H_+$ Airy vectors, bounded $x$-multiplication, and parameter derivatives -/

/-- The Airy vector $\mathbf{a}_s(x) = \mathrm{Ai}(x + s)$ in $H_+$. -/
def airyVec (s : ℝ) : AirySpace :=
  (memLp_of_abs_le_exp_Ioi
    (Real.continuous_airyAi.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    zero_lt_one
    (C := (exists_abs_real_airyAi_le_exp zero_lt_one).choose * Real.exp (-s))
    fun x _ ↦ by
      have hAi := (exists_abs_real_airyAi_le_exp zero_lt_one).choose_spec.2
      calc |Real.airyAi (x + s)|
          ≤ (exists_abs_real_airyAi_le_exp zero_lt_one).choose * Real.exp (-1 * (x + s)) := hAi _
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring).toLp
    (fun x ↦ Real.airyAi (x + s))

/-- Almost-everywhere evaluation of `airyVec s`. -/
theorem coeFn_airyVec (s : ℝ) :
    airyVec s =ᵐ[airyPosMeasure] fun x : ℝ ↦ Real.airyAi (x + s) :=
  MemLp.coeFn_toLp _

/-- The Airy derivative vector $\mathbf{a}'_s(x) = \mathrm{Ai}'(x + s)$ in $H_+$. -/
def airyDerivVec (s : ℝ) : AirySpace :=
  (memLp_of_abs_le_exp_Ioi
    ((Real.contDiff_airyAi.continuous_deriv (by simp)).comp
      (continuous_id.add continuous_const)).aestronglyMeasurable
    zero_lt_one
    (C := (exists_abs_deriv_real_airyAi_le_exp zero_lt_one).choose * Real.exp (-s))
    fun x _ ↦ by
      have hdAi := (exists_abs_deriv_real_airyAi_le_exp zero_lt_one).choose_spec.2
      calc |deriv Real.airyAi (x + s)|
          ≤ (exists_abs_deriv_real_airyAi_le_exp zero_lt_one).choose *
              Real.exp (-1 * (x + s)) := hdAi _
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring).toLp
    (fun x ↦ deriv Real.airyAi (x + s))

/-- Almost-everywhere evaluation of `airyDerivVec s`. -/
theorem coeFn_airyDerivVec (s : ℝ) :
    airyDerivVec s =ᵐ[airyPosMeasure] fun x : ℝ ↦ deriv Real.airyAi (x + s) :=
  MemLp.coeFn_toLp _

/-- The boundary Airy kernel vector $\mathbf{b}_s(x) = K_{\mathrm{Ai}}(x + s, s)$ in $H_+$. -/
def airyBVec (s : ℝ) : AirySpace :=
  (memLp_of_abs_le_exp_Ioi
    (Complex.continuous_re.comp (continuous_uncurry_airyKernel.comp
      ((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).prodMk
        continuous_const))).aestronglyMeasurable
    zero_lt_one
    (C := (exists_abs_re_airyKernel_le_exp zero_lt_one).choose * Real.exp (-2 * s))
    fun x _ ↦ by
      have hK := (exists_abs_re_airyKernel_le_exp zero_lt_one).choose_spec.2
      calc |(airyKernel ((x + s : ℝ) : ℂ) (s : ℂ)).re|
          ≤ (exists_abs_re_airyKernel_le_exp zero_lt_one).choose *
              Real.exp (-1 * ((x + s) + s)) := hK (x + s) s
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring).toLp
    (fun x ↦ (airyKernel ((x + s : ℝ) : ℂ) (s : ℂ)).re)

/-- Almost-everywhere evaluation of `airyBVec s`. -/
theorem coeFn_airyBVec (s : ℝ) :
    airyBVec s =ᵐ[airyPosMeasure] fun x : ℝ ↦ (airyKernel ((x + s : ℝ) : ℂ) (s : ℂ)).re :=
  MemLp.coeFn_toLp _

/-- The weighted Airy vector $(M_x \mathbf{a}_s)(x) = x\,\mathrm{Ai}(x + s)$ in $H_+$. -/
def airyMulXVec (s : ℝ) : AirySpace :=
  (memLp_of_abs_le_exp_Ioi
    (show Continuous fun x : ℝ ↦ x * Real.airyAi (x + s) from
      continuous_id.mul
        (Real.continuous_airyAi.comp (continuous_id.add continuous_const))).aestronglyMeasurable
    zero_lt_one
    (C := (exists_abs_real_airyAi_le_exp two_pos).choose * Real.exp (-2 * s) * Real.exp (-1))
    fun x hx ↦ by
      have hAi := (exists_abs_real_airyAi_le_exp two_pos).choose_spec.2
      have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
      rw [abs_mul, abs_of_nonneg hx0]
      calc x * |Real.airyAi (x + s)|
          ≤ x * ((exists_abs_real_airyAi_le_exp two_pos).choose * Real.exp (-2 * (x + s))) :=
            mul_le_mul_of_nonneg_left (hAi _) hx0
        _ = (exists_abs_real_airyAi_le_exp two_pos).choose * Real.exp (-2 * s) *
              (x * Real.exp (-1 * x)) * Real.exp (-1 * x) := by
            rw [show Real.exp (-2 * (x + s)) =
              Real.exp (-2 * s) * Real.exp (-1 * x) * Real.exp (-1 * x) by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
            ring
        _ ≤ (exists_abs_real_airyAi_le_exp two_pos).choose * Real.exp (-2 * s) *
              (1⁻¹ * Real.exp (-1)) * Real.exp (-1 * x) := by
            have hC0 := (exists_abs_real_airyAi_le_exp two_pos).choose_spec.1.le
            have h1 := abs_mul_exp_le_exp zero_lt_one x hx0
            have hfac : 0 ≤ (exists_abs_real_airyAi_le_exp two_pos).choose * Real.exp (-2 * s) :=
              by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hfac) (Real.exp_pos _).le
        _ = _ := by rw [inv_one, one_mul]).toLp
    (fun x ↦ x * Real.airyAi (x + s))

/-- Almost-everywhere evaluation of `airyMulXVec s`. -/
theorem coeFn_airyMulXVec (s : ℝ) :
    airyMulXVec s =ᵐ[airyPosMeasure] fun x : ℝ ↦ x * Real.airyAi (x + s) :=
  MemLp.coeFn_toLp _

/-- Hankel action identity $B_s \mathbf{a}_s = \mathbf{b}_s$. -/
@[simp]
theorem airyHankelOp_airyVec (s : ℝ) : airyHankelOp s (airyVec s) = airyBVec s := by
  refine Lp.ext ?_
  filter_upwards [coeFn_airyHankelOp s (airyVec s), coeFn_airyBVec s] with x hx hb
  rw [hx, hb, re_airyKernel_eq_integral_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_airyVec s] with y hy
  rw [hy]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- The inner product $\langle \mathbf{a}_s, \mathbf{a}_s \rangle = K_{\mathrm{Ai}}(s, s)$. -/
theorem inner_airyVec_self (s : ℝ) :
    ⟪airyVec s, airyVec s⟫_ℝ = (airyKernel (s : ℂ) (s : ℂ)).re := by
  rw [L2.inner_def, re_airyKernel_eq_integral_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_airyVec s] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, add_comm s x]

/-- Kernel $(x, y) \mapsto x\,K_{\mathrm{Ai}}(x + s, y + s)$ of the bounded operator $L_s$. -/
@[expose] def airyMulXKernelFun (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * airyShiftedKernelFun s p

/-- Definitional unfolding of `airyMulXKernelFun`. -/
theorem airyMulXKernelFun_def (s : ℝ) (p : ℝ × ℝ) :
    airyMulXKernelFun s p = p.1 * airyShiftedKernelFun s p := rfl

/-- Square-integrability of `airyMulXKernelFun s` on `(0, ∞)^2`. -/
theorem memLp_airyMulXKernelFun (s : ℝ) :
    MemLp (airyMulXKernelFun s) 2 (airyPosMeasure.prod airyPosMeasure) := by
  obtain ⟨C, hC, hK⟩ := exists_abs_re_airyKernel_le_exp two_pos
  have hcont : Continuous (airyMulXKernelFun s) := by
    have h1 : Continuous fun p : ℝ × ℝ ↦
        (((p.1 + s : ℝ) : ℂ), ((p.2 + s : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.comp (continuous_fst.add continuous_const)).prodMk
        (Complex.continuous_ofReal.comp (continuous_snd.add continuous_const))
    exact continuous_fst.mul (Complex.continuous_re.comp (continuous_uncurry_airyKernel.comp h1))
  refine memLp_of_abs_le_exp_prod_Ioi hcont.aestronglyMeasurable zero_lt_one
    (C := C * Real.exp (-4 * s) * Real.exp (-1)) fun x hx y hy ↦ ?_
  have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
  have hy0 : 0 ≤ y := (Set.mem_Ioi.mp hy).le
  rw [airyMulXKernelFun_def, airyShiftedKernelFun_def, abs_mul, abs_of_nonneg hx0]
  have hexp_y : Real.exp (-2 * y) ≤ Real.exp (-1 * y) := Real.exp_le_exp.mpr (by linarith)
  calc x * |(airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ)).re|
      ≤ x * (C * Real.exp (-2 * ((x + s) + (y + s)))) :=
        mul_le_mul_of_nonneg_left (hK (x + s) (y + s)) hx0
    _ = C * Real.exp (-4 * s) * (x * Real.exp (-1 * x)) *
          (Real.exp (-1 * x) * Real.exp (-2 * y)) := by
        rw [show Real.exp (-2 * ((x + s) + (y + s))) =
          Real.exp (-4 * s) * Real.exp (-1 * x) * (Real.exp (-1 * x) * Real.exp (-2 * y)) by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring]
        ring
    _ ≤ C * Real.exp (-4 * s) * (1⁻¹ * Real.exp (-1)) *
          (Real.exp (-1 * x) * Real.exp (-1 * y)) := by
        have h1 := abs_mul_exp_le_exp zero_lt_one x hx0
        have h2 : Real.exp (-1 * x) * Real.exp (-2 * y) ≤
            Real.exp (-1 * x) * Real.exp (-1 * y) :=
          mul_le_mul_of_nonneg_left hexp_y (Real.exp_pos _).le
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity)
          (by positivity)
    _ = C * Real.exp (-4 * s) * Real.exp (-1) * Real.exp (-1 * (x + y)) := by
        rw [inv_one, one_mul, ← Real.exp_add]; congr 2; ring

/-- Bounded integral operator $L_s$ with kernel $x\,K_{\mathrm{Ai}}(x + s, y + s)$. -/
@[expose] def airyMulXOp (s : ℝ) : AirySpace →L[ℝ] AirySpace :=
  hilbertSchmidtIntegralCLM ((memLp_airyMulXKernelFun s).toLp (airyMulXKernelFun s))

/-- Definitional unfolding of `airyMulXOp`. -/
theorem airyMulXOp_def (s : ℝ) :
    airyMulXOp s =
      hilbertSchmidtIntegralCLM ((memLp_airyMulXKernelFun s).toLp (airyMulXKernelFun s)) := rfl

/-- Almost-everywhere relation `(airyMulXOp s v) x = x * (airyShiftedOp s v) x`. -/
theorem coeFn_airyMulXOp (s : ℝ) (v : AirySpace) :
    airyMulXOp s v =ᵐ[airyPosMeasure] fun x ↦ x * airyShiftedOp s v x := by
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM
      ((memLp_airyMulXKernelFun s).toLp (airyMulXKernelFun s)) v,
    Measure.ae_ae_of_ae_prod (memLp_airyMulXKernelFun s).coeFn_toLp,
    coeFn_airyShiftedOp s v] with x hx hkx hshift
  rw [airyMulXOp_def, hx, hshift, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hkx] with y hy
  rw [hy, airyMulXKernelFun_def, mul_assoc]

/-- If `w =ᵐ x ↦ x * v x` on `(0, ∞)`, then $\widetilde{K}_s w = L_s^\dagger v$. -/
theorem airyShiftedOp_mulX (s : ℝ) {v w : AirySpace}
    (hw : w =ᵐ[airyPosMeasure] fun x ↦ x * v x) :
    airyShiftedOp s w = ContinuousLinearMap.adjoint (airyMulXOp s) v := by
  rw [airyMulXOp_def, adjoint_hilbertSchmidtIntegralCLM]
  refine Lp.ext ?_
  filter_upwards [coeFn_airyShiftedOp s w,
    coeFn_hilbertSchmidtIntegralCLM
      (adjointKernelL2 ((memLp_airyMulXKernelFun s).toLp (airyMulXKernelFun s))) v,
    Measure.ae_ae_of_ae_prod (coeFn_adjointKernelL2
      ((memLp_airyMulXKernelFun s).toLp (airyMulXKernelFun s))),
    Measure.ae_ae_of_ae_prod <|
      (Measure.measurePreserving_swap (μ := airyPosMeasure)
        (ν := airyPosMeasure)).quasiMeasurePreserving.ae_eq_comp
        (memLp_airyMulXKernelFun s).coeFn_toLp] with x h1 h2 hadj hswap
  rw [h1, h2]
  refine integral_congr_ae ?_
  filter_upwards [hw, hadj, hswap] with y hwy hyadj hyswap
  have hyswap' : (memLp_airyMulXKernelFun s).toLp (airyMulXKernelFun s) (y, x) =
      airyMulXKernelFun s (y, x) := hyswap
  rw [hwy, hyadj, conj_trivial, Prod.swap_prod_mk, hyswap', airyMulXKernelFun_def,
    show airyShiftedKernelFun s (y, x) = airyShiftedKernelFun s (x, y) from
      airyShiftedKernelFun_swap s (x, y)]
  ring

/-- Commutator identity
$L_s - L_s^\dagger = \mathbf{a}_s \otimes \mathbf{a}'_s - \mathbf{a}'_s \otimes \mathbf{a}_s$. -/
theorem airyMulXOp_sub_adjoint (s : ℝ) :
    airyMulXOp s - ContinuousLinearMap.adjoint (airyMulXOp s) =
      rankOne ℝ (airyVec s) (airyDerivVec s) - rankOne ℝ (airyDerivVec s) (airyVec s) := by
  refine ContinuousLinearMap.ext fun v ↦ Lp.ext ?_
  have hrank : (rankOne ℝ (airyVec s) (airyDerivVec s) -
      rankOne ℝ (airyDerivVec s) (airyVec s)) v =
      ⟪airyDerivVec s, v⟫_ℝ • airyVec s - ⟪airyVec s, v⟫_ℝ • airyDerivVec s := by
    simp [rankOne_apply]
  rw [FunLike.coe_sub, Pi.sub_apply, hrank, airyMulXOp_def,
    adjoint_hilbertSchmidtIntegralCLM]
  have h1 := coeFn_hilbertSchmidtIntegralCLM
    ((memLp_airyMulXKernelFun s).toLp (airyMulXKernelFun s)) v
  have h2 := coeFn_hilbertSchmidtIntegralCLM
    (adjointKernelL2 ((memLp_airyMulXKernelFun s).toLp (airyMulXKernelFun s))) v
  have hsub_ae := Lp.coeFn_sub
    (hilbertSchmidtIntegralCLM ((memLp_airyMulXKernelFun s).toLp (airyMulXKernelFun s)) v)
    (hilbertSchmidtIntegralCLM
      (adjointKernelL2 ((memLp_airyMulXKernelFun s).toLp (airyMulXKernelFun s))) v)
  have hrhs_ae := Lp.coeFn_sub (⟪airyDerivVec s, v⟫_ℝ • airyVec s)
    (⟪airyVec s, v⟫_ℝ • airyDerivVec s)
  have hint1 := ae_integrable_kernel_mul
    ((memLp_airyMulXKernelFun s).toLp (airyMulXKernelFun s)) v
  have hint2 := ae_integrable_kernel_mul
    (adjointKernelL2 ((memLp_airyMulXKernelFun s).toLp (airyMulXKernelFun s))) v
  filter_upwards [hsub_ae, hrhs_ae, h1, h2, hint1, hint2,
    Lp.coeFn_smul ⟪airyDerivVec s, v⟫_ℝ (airyVec s),
    Lp.coeFn_smul ⟪airyVec s, v⟫_ℝ (airyDerivVec s),
    coeFn_airyVec s, coeFn_airyDerivVec s,
    Measure.ae_ae_of_ae_prod (memLp_airyMulXKernelFun s).coeFn_toLp,
    Measure.ae_ae_of_ae_prod (coeFn_adjointKernelL2
      ((memLp_airyMulXKernelFun s).toLp (airyMulXKernelFun s))),
    Measure.ae_ae_of_ae_prod <|
      (Measure.measurePreserving_swap (μ := airyPosMeasure)
        (ν := airyPosMeasure)).quasiMeasurePreserving.ae_eq_comp
        (memLp_airyMulXKernelFun s).coeFn_toLp]
    with x hsub hrhs hx1 hx2 hi1 hi2 hsm1 hsm2 ha hda hkx hadj hswap
  rw [hsub, hrhs, Pi.sub_apply, Pi.sub_apply, hx1, hx2, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, ha, hda, ← integral_sub hi1 hi2]
  have hin1 : ⟪airyDerivVec s, v⟫_ℝ =
      ∫ y in Set.Ioi (0 : ℝ), deriv Real.airyAi (y + s) * v y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_airyDerivVec s] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
  have hin2 : ⟪airyVec s, v⟫_ℝ =
      ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (y + s) * v y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_airyVec s] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
  have hterm1 : Integrable (fun y : ℝ ↦ deriv Real.airyAi (y + s) * v y) airyPosMeasure :=
    ((Lp.memLp (airyDerivVec s)).ae_eq (coeFn_airyDerivVec s)).integrable_mul (Lp.memLp v)
  have hterm2 : Integrable (fun y : ℝ ↦ Real.airyAi (y + s) * v y) airyPosMeasure :=
    ((Lp.memLp (airyVec s)).ae_eq (coeFn_airyVec s)).integrable_mul (Lp.memLp v)
  rw [hin1, hin2, mul_comm _ (Real.airyAi (x + s)), mul_comm _ (deriv Real.airyAi (x + s)),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hterm1.const_mul _) (hterm2.const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [hkx, hadj, hswap] with y hky hyadj hyswap
  have hyswap' : (memLp_airyMulXKernelFun s).toLp (airyMulXKernelFun s) (y, x) =
      airyMulXKernelFun s (y, x) := hyswap
  rw [hky, hyadj, conj_trivial, Prod.swap_prod_mk, hyswap', airyMulXKernelFun_def,
    airyMulXKernelFun_def,
    show airyShiftedKernelFun s (y, x) = airyShiftedKernelFun s (x, y) from
      airyShiftedKernelFun_swap s (x, y)]
  have hsubK := congrArg Complex.re (sub_mul_airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ))
  simp only [← Complex.ofReal_sub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, TauCeti.airyAi_ofReal, TauCeti.deriv_airyAi_ofReal, ← Complex.ofReal_mul] at hsubK
  have hxy : x + s - (y + s) = x - y := by ring
  rw [hxy] at hsubK
  rw [airyShiftedKernelFun_def]
  calc x * (airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ)).re * v y -
          y * (airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ)).re * v y
      = ((x - y) * (airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ)).re) * v y := by ring
    _ = (Real.airyAi (x + s) * deriv Real.airyAi (y + s) -
          deriv Real.airyAi (x + s) * Real.airyAi (y + s)) * v y := by rw [hsubK]
    _ = Real.airyAi (x + s) * (deriv Real.airyAi (y + s) * v y) -
          deriv Real.airyAi (x + s) * (Real.airyAi (y + s) * v y) := by ring

/-- Boundary weighted pairing
$\langle \mathbf{b}_s, M_x v \rangle = \mathrm{Ai}'(s)\langle \mathbf{a}_s, v\rangle -
\mathrm{Ai}(s)\langle \mathbf{a}'_s, v\rangle$. -/
theorem inner_airyBVec_mulX (s : ℝ) {v w : AirySpace}
    (hw : w =ᵐ[airyPosMeasure] fun x ↦ x * v x) :
    ⟪airyBVec s, w⟫_ℝ =
      deriv Real.airyAi s * ⟪airyVec s, v⟫_ℝ - Real.airyAi s * ⟪airyDerivVec s, v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_const_mul, ← integral_const_mul]
  have hint1 : Integrable (fun x ↦ deriv Real.airyAi s * ⟪airyVec s x, v x⟫_ℝ) airyPosMeasure :=
    (L2.integrable_inner (airyVec s) v).const_mul _
  have hint2 : Integrable (fun x ↦ Real.airyAi s * ⟪airyDerivVec s x, v x⟫_ℝ) airyPosMeasure :=
    (L2.integrable_inner (airyDerivVec s) v).const_mul _
  rw [← integral_sub hint1 hint2]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_airyBVec s, hw, coeFn_airyVec s, coeFn_airyDerivVec s] with x hb hwx ha hda
  rw [hb, hwx, ha, hda]
  simp only [RCLike.inner_apply, conj_trivial]
  have hsubK := congrArg Complex.re (sub_mul_airyKernel ((x + s : ℝ) : ℂ) (s : ℂ))
  simp only [← Complex.ofReal_sub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, TauCeti.airyAi_ofReal, TauCeti.deriv_airyAi_ofReal, ← Complex.ofReal_mul] at hsubK
  have hx : x + s - s = x := by ring
  rw [hx] at hsubK
  calc x * v x * (airyKernel ((x + s : ℝ) : ℂ) (s : ℂ)).re
      = (x * (airyKernel ((x + s : ℝ) : ℂ) (s : ℂ)).re) * v x := by ring
    _ = (Real.airyAi (x + s) * deriv Real.airyAi s -
          deriv Real.airyAi (x + s) * Real.airyAi s) * v x := by rw [hsubK]
    _ = deriv Real.airyAi s * (v x * Real.airyAi (x + s)) -
          Real.airyAi s * (v x * deriv Real.airyAi (x + s)) := by ring

private lemma hasDerivAt_real_airyAi_add (x s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.airyAi (x + t)) (deriv Real.airyAi (x + s)) s := by
  simpa [Function.comp_def] using
    (Real.contDiff_airyAi.differentiable (by simp) (x + s)).hasDerivAt.comp s
      ((hasDerivAt_id s).const_add x)

private lemma hasDerivAt_deriv_real_airyAi_add (x s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ deriv Real.airyAi (x + t)) ((x + s) * Real.airyAi (x + s)) s := by
  have hd : HasDerivAt (deriv Real.airyAi) ((x + s) * Real.airyAi (x + s)) (x + s) := by
    have h1 : ContDiff ℝ ((1 : ℕ∞) + 1) Real.airyAi := Real.contDiff_airyAi.of_le (by simp)
    have h2 : DifferentiableAt ℝ (deriv Real.airyAi) (x + s) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp h1).2.2.differentiable one_ne_zero (x + s)
    simpa [Real.deriv_deriv_airyAi] using h2.hasDerivAt
  simpa [Function.comp_def] using hd.comp s ((hasDerivAt_id s).const_add x)

private lemma hasDerivAt_re_airyKernel_shift (x y s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (airyKernel ((x + t : ℝ) : ℂ) ((y + t : ℝ) : ℂ)).re)
      (-(Real.airyAi (x + s) * Real.airyAi (y + s))) s := by
  have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_airyKernel_shift (x : ℂ) (y : ℂ) s)
  have heq : (fun t : ℝ ↦ (airyKernel ((x + t : ℝ) : ℂ) ((y + t : ℝ) : ℂ)).re) =
      (fun t : ℝ ↦ Complex.reCLM (airyKernel ((x : ℂ) + (t : ℂ)) ((y : ℂ) + (t : ℂ)))) := by
    ext t; simp [Complex.reCLM_apply]
  rw [heq]
  refine h1.congr_deriv ?_
  simp only [Complex.reCLM_apply, ← Complex.ofReal_add, TauCeti.airyAi_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]

/-- Parameter derivative $\frac{d}{ds} \mathbf{a}_s = \mathbf{a}'_s$ in $H_+$. -/
theorem hasDerivAt_airyVec (s₀ : ℝ) : HasDerivAt airyVec (airyDerivVec s₀) s₀ := by
  obtain ⟨C, hC, hAi⟩ := exists_abs_real_airyAi_le_exp two_pos
  let G : ℝ → ℝ := fun x ↦
    (C * Real.exp (-2 * (s₀ - 1)) * (Real.exp (-1) + (|s₀| + 1))) * Real.exp (-1 * x)
  have hG : MemLp G 2 airyPosMeasure := (memLp_exp_neg_Ioi zero_lt_one).const_mul _
  have hF : ∀ s, MemLp (fun x : ℝ ↦ Real.airyAi (x + s)) 2 airyPosMeasure := fun s ↦
    (Lp.memLp (airyVec s)).ae_eq (coeFn_airyVec s)
  have hF' : MemLp (fun x : ℝ ↦ deriv Real.airyAi (x + s₀)) 2 airyPosMeasure :=
    (Lp.memLp (airyDerivVec s₀)).ae_eq (coeFn_airyDerivVec s₀)
  have hres := hasDerivAt_toLp_of_second_deriv_bound (δ := 1) zero_lt_one hF hF' hG
    (F'' := fun s x ↦ (x + s) * Real.airyAi (x + s))
    (fun s _ x ↦ hasDerivAt_real_airyAi_add x s)
    (fun s _ x ↦ hasDerivAt_deriv_real_airyAi_add x s)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
      have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
      have hxs : |x + s| ≤ x + (|s₀| + 1) := by
        calc |x + s| ≤ |x| + |s| := abs_add_le x s
          _ = x + |s| := by rw [abs_of_nonneg hx0]
          _ ≤ x + (|s₀| + 1) := by
              have : |s| ≤ |s₀| + 1 := by
                have := abs_sub_abs_le_abs_sub s s₀
                have hs' : |s - s₀| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
                linarith
              linarith
      rw [abs_mul]
      calc |x + s| * |Real.airyAi (x + s)|
          ≤ (x + (|s₀| + 1)) * (C * Real.exp (-2 * (x + s))) :=
            mul_le_mul hxs (hAi _) (abs_nonneg _) (by positivity)
        _ ≤ (x + (|s₀| + 1)) * (C * Real.exp (-2 * (s₀ - 1)) * Real.exp (-2 * x)) := by
            rw [mul_assoc C, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hs.1])) hC.le)
              (by positivity)
        _ = C * Real.exp (-2 * (s₀ - 1)) *
              (x * Real.exp (-1 * x) + (|s₀| + 1) * Real.exp (-1 * x)) * Real.exp (-1 * x) := by
            rw [show Real.exp (-2 * x) = Real.exp (-1 * x) * Real.exp (-1 * x) by
              rw [← Real.exp_add]; congr 1; ring]
            ring
        _ ≤ C * Real.exp (-2 * (s₀ - 1)) *
              (Real.exp (-1) + (|s₀| + 1) * 1) * Real.exp (-1 * x) := by
            have h1 : x * Real.exp (-1 * x) ≤ Real.exp (-1) := by
              simpa using abs_mul_exp_le_exp zero_lt_one x hx0
            have h2 : Real.exp (-1 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hsum : x * Real.exp (-1 * x) + (|s₀| + 1) * Real.exp (-1 * x) ≤
                Real.exp (-1) + (|s₀| + 1) * 1 :=
              add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum (by positivity)) (Real.exp_pos _).le
        _ = G x := by simp [G])
  have heq : (fun s ↦ (hF s).toLp (fun x ↦ Real.airyAi (x + s))) = airyVec := by
    ext1 s; exact Lp.ext ((hF s).coeFn_toLp.trans (coeFn_airyVec s).symm)
  have heq' : hF'.toLp (fun x ↦ deriv Real.airyAi (x + s₀)) = airyDerivVec s₀ :=
    Lp.ext (hF'.coeFn_toLp.trans (coeFn_airyDerivVec s₀).symm)
  rwa [heq, heq'] at hres

/-- Parameter derivative $\frac{d}{ds} \mathbf{a}'_s = M_x \mathbf{a}_s + s \mathbf{a}_s$. -/
theorem hasDerivAt_airyDerivVec (s₀ : ℝ) :
    HasDerivAt airyDerivVec (airyMulXVec s₀ + s₀ • airyVec s₀) s₀ := by
  obtain ⟨C₀, hC₀, hAi⟩ := exists_abs_real_airyAi_le_exp two_pos
  obtain ⟨C₁, hC₁, hdAi⟩ := exists_abs_deriv_real_airyAi_le_exp two_pos
  let G : ℝ → ℝ := fun x ↦
    (C₀ * Real.exp (-2 * (s₀ - 1)) +
      C₁ * Real.exp (-2 * (s₀ - 1)) * (Real.exp (-1) + (|s₀| + 1))) * Real.exp (-1 * x)
  have hG : MemLp G 2 airyPosMeasure := (memLp_exp_neg_Ioi zero_lt_one).const_mul _
  have hF : ∀ s, MemLp (fun x : ℝ ↦ deriv Real.airyAi (x + s)) 2 airyPosMeasure := fun s ↦
    (Lp.memLp (airyDerivVec s)).ae_eq (coeFn_airyDerivVec s)
  have hF' : MemLp (fun x : ℝ ↦ (x + s₀) * Real.airyAi (x + s₀)) 2 airyPosMeasure := by
    refine ((Lp.memLp (airyMulXVec s₀)).add ((Lp.memLp (airyVec s₀)).const_smul s₀)).ae_eq ?_
    filter_upwards [coeFn_airyMulXVec s₀, coeFn_airyVec s₀] with x hx1 hx2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx1, hx2]; ring
  have hres := hasDerivAt_toLp_of_second_deriv_bound (δ := 1) zero_lt_one hF hF' hG
    (F'' := fun s x ↦ Real.airyAi (x + s) + (x + s) * deriv Real.airyAi (x + s))
    (fun s _ x ↦ hasDerivAt_deriv_real_airyAi_add x s)
    (fun s _ x ↦ by
      have h1 := ((hasDerivAt_id s).const_add x).mul (hasDerivAt_real_airyAi_add x s)
      simpa [Pi.mul_def, one_mul] using h1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
      have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
      have hxs : |x + s| ≤ x + (|s₀| + 1) := by
        have hs' : |s - s₀| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have := abs_sub_abs_le_abs_sub s s₀
        calc |x + s| ≤ |x| + |s| := abs_add_le x s
          _ = x + |s| := by rw [abs_of_nonneg hx0]
          _ ≤ x + (|s₀| + 1) := by linarith
      have hterm1 : |Real.airyAi (x + s)| ≤
          C₀ * Real.exp (-2 * (s₀ - 1)) * Real.exp (-1 * x) := by
        calc |Real.airyAi (x + s)| ≤ C₀ * Real.exp (-2 * (x + s)) := hAi _
          _ ≤ C₀ * Real.exp (-2 * (s₀ - 1) + -1 * x) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hs.1])) hC₀.le
          _ = C₀ * Real.exp (-2 * (s₀ - 1)) * Real.exp (-1 * x) := by
              rw [Real.exp_add, mul_assoc]
      have hterm2 : |(x + s) * deriv Real.airyAi (x + s)| ≤
          C₁ * Real.exp (-2 * (s₀ - 1)) * (Real.exp (-1) + (|s₀| + 1)) * Real.exp (-1 * x) := by
        rw [abs_mul]
        calc |x + s| * |deriv Real.airyAi (x + s)|
            ≤ (x + (|s₀| + 1)) * (C₁ * Real.exp (-2 * (x + s))) :=
              mul_le_mul hxs (hdAi _) (abs_nonneg _) (by positivity)
          _ ≤ (x + (|s₀| + 1)) * (C₁ * Real.exp (-2 * (s₀ - 1)) * Real.exp (-2 * x)) := by
              rw [mul_assoc C₁, ← Real.exp_add]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hs.1])) hC₁.le)
                (by positivity)
          _ = C₁ * Real.exp (-2 * (s₀ - 1)) *
                (x * Real.exp (-1 * x) + (|s₀| + 1) * Real.exp (-1 * x)) * Real.exp (-1 * x) := by
              rw [show Real.exp (-2 * x) = Real.exp (-1 * x) * Real.exp (-1 * x) by
                rw [← Real.exp_add]; congr 1; ring]
              ring
          _ ≤ C₁ * Real.exp (-2 * (s₀ - 1)) *
                (Real.exp (-1) + (|s₀| + 1) * 1) * Real.exp (-1 * x) := by
              have h1 : x * Real.exp (-1 * x) ≤ Real.exp (-1) := by
                simpa using abs_mul_exp_le_exp zero_lt_one x hx0
              have h2 : Real.exp (-1 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity))
                (Real.exp_pos _).le
          _ = _ := by ring
      calc |Real.airyAi (x + s) + (x + s) * deriv Real.airyAi (x + s)|
          ≤ |Real.airyAi (x + s)| + |(x + s) * deriv Real.airyAi (x + s)| := abs_add_le _ _
        _ ≤ C₀ * Real.exp (-2 * (s₀ - 1)) * Real.exp (-1 * x) +
              C₁ * Real.exp (-2 * (s₀ - 1)) * (Real.exp (-1) + (|s₀| + 1)) *
                Real.exp (-1 * x) := add_le_add hterm1 hterm2
        _ = G x := by simp only [G]; ring)
  have heq : (fun s ↦ (hF s).toLp (fun x ↦ deriv Real.airyAi (x + s))) = airyDerivVec := by
    ext1 s; exact Lp.ext ((hF s).coeFn_toLp.trans (coeFn_airyDerivVec s).symm)
  have heq' : hF'.toLp (fun x ↦ (x + s₀) * Real.airyAi (x + s₀)) =
      airyMulXVec s₀ + s₀ • airyVec s₀ := by
    refine Lp.ext ?_
    filter_upwards [hF'.coeFn_toLp, Lp.coeFn_add (airyMulXVec s₀) (s₀ • airyVec s₀),
      Lp.coeFn_smul s₀ (airyVec s₀), coeFn_airyMulXVec s₀, coeFn_airyVec s₀]
      with x hx hadd hsm hm ha
    rw [hx, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hm, ha]; ring
  rwa [heq, heq'] at hres

/-- Parameter derivative $\frac{d}{ds} \mathbf{b}_s = -\mathrm{Ai}(s)\,\mathbf{a}_s$ in $H_+$. -/
theorem hasDerivAt_airyBVec (s₀ : ℝ) :
    HasDerivAt airyBVec (-(Real.airyAi s₀) • airyVec s₀) s₀ := by
  obtain ⟨C₀, hC₀, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
  obtain ⟨C₁, hC₁, hdAi⟩ := exists_abs_deriv_real_airyAi_le_exp zero_lt_one
  let G : ℝ → ℝ := fun x ↦
    (2 * C₀ * C₁ * Real.exp (-2 * (s₀ - 1))) * Real.exp (-1 * x)
  have hG : MemLp G 2 airyPosMeasure := (memLp_exp_neg_Ioi zero_lt_one).const_mul _
  have hF : ∀ s, MemLp (fun x : ℝ ↦ (airyKernel ((x + s : ℝ) : ℂ) (s : ℂ)).re) 2 airyPosMeasure :=
    fun s ↦ (Lp.memLp (airyBVec s)).ae_eq (coeFn_airyBVec s)
  have hF' : MemLp (fun x : ℝ ↦ -(Real.airyAi (x + s₀) * Real.airyAi s₀)) 2 airyPosMeasure := by
    refine ((Lp.memLp (airyVec s₀)).const_smul (-Real.airyAi s₀)).ae_eq ?_
    filter_upwards [coeFn_airyVec s₀] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx]; ring
  have hres := hasDerivAt_toLp_of_second_deriv_bound (δ := 1) zero_lt_one hF hF' hG
    (F'' := fun s x ↦ -(deriv Real.airyAi (x + s) * Real.airyAi s +
      Real.airyAi (x + s) * deriv Real.airyAi s))
    (fun s _ x ↦ by simpa using hasDerivAt_re_airyKernel_shift x 0 s)
    (fun s _ x ↦ ((hasDerivAt_real_airyAi_add x s).mul
      (by simpa using hasDerivAt_real_airyAi_add 0 s)).neg)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ s hs
      rw [abs_neg]
      calc |deriv Real.airyAi (x + s) * Real.airyAi s +
              Real.airyAi (x + s) * deriv Real.airyAi s|
          ≤ |deriv Real.airyAi (x + s)| * |Real.airyAi s| +
              |Real.airyAi (x + s)| * |deriv Real.airyAi s| := by
            simpa only [abs_mul] using
              abs_add_le (deriv Real.airyAi (x + s) * Real.airyAi s)
                (Real.airyAi (x + s) * deriv Real.airyAi s)
        _ ≤ (C₁ * Real.exp (-1 * (x + s))) * (C₀ * Real.exp (-1 * s)) +
              (C₀ * Real.exp (-1 * (x + s))) * (C₁ * Real.exp (-1 * s)) :=
            add_le_add (mul_le_mul (hdAi _) (hAi _) (abs_nonneg _) (by positivity))
              (mul_le_mul (hAi _) (hdAi _) (abs_nonneg _) (by positivity))
        _ = 2 * C₀ * C₁ * Real.exp (-2 * s) * Real.exp (-1 * x) := by
            have hsplit : Real.exp (-1 * (x + s)) * Real.exp (-1 * s) =
                Real.exp (-2 * s) * Real.exp (-1 * x) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc (C₁ * Real.exp (-1 * (x + s))) * (C₀ * Real.exp (-1 * s)) +
                    (C₀ * Real.exp (-1 * (x + s))) * (C₁ * Real.exp (-1 * s))
                = 2 * C₀ * C₁ * (Real.exp (-1 * (x + s)) * Real.exp (-1 * s)) := by ring
              _ = 2 * C₀ * C₁ * Real.exp (-2 * s) * Real.exp (-1 * x) := by
                  rw [hsplit]; ring
        _ ≤ G x := by
            simp only [G]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hs.1]))
                (by positivity))
              (Real.exp_pos _).le)
  have heq : (fun s ↦ (hF s).toLp (fun x ↦ (airyKernel ((x + s : ℝ) : ℂ) (s : ℂ)).re)) =
      airyBVec := by
    ext1 s; exact Lp.ext ((hF s).coeFn_toLp.trans (coeFn_airyBVec s).symm)
  have heq' : hF'.toLp (fun x ↦ -(Real.airyAi (x + s₀) * Real.airyAi s₀)) =
      -(Real.airyAi s₀) • airyVec s₀ := by
    refine Lp.ext ?_
    filter_upwards [hF'.coeFn_toLp, Lp.coeFn_smul (-Real.airyAi s₀) (airyVec s₀),
      coeFn_airyVec s₀] with x hx hsm ha
    rw [hx, hsm, Pi.smul_apply, smul_eq_mul, ha]; ring
  rw [heq] at hres
  change HasDerivAt airyBVec (hF'.toLp (fun x ↦ -(Real.airyAi (x + s₀) * Real.airyAi s₀))) s₀
    at hres
  rwa [heq'] at hres

/-- Parameter derivative $\frac{d}{ds} \widetilde{K}_s = -\mathbf{a}_s \otimes \mathbf{a}_s$
in $\mathcal{L}(H_+)$. -/
theorem hasDerivAt_airyShiftedOp (s₀ : ℝ) :
    HasDerivAt airyShiftedOp (-rankOne ℝ (airyVec s₀) (airyVec s₀)) s₀ := by
  obtain ⟨C₀, hC₀, hAi⟩ := exists_abs_real_airyAi_le_exp zero_lt_one
  obtain ⟨C₁, hC₁, hdAi⟩ := exists_abs_deriv_real_airyAi_le_exp zero_lt_one
  let G : ℝ × ℝ → ℝ := fun p ↦
    (2 * C₀ * C₁ * Real.exp (-2 * (s₀ - 1))) * Real.exp (-1 * (p.1 + p.2))
  have hG : MemLp G 2 (airyPosMeasure.prod airyPosMeasure) :=
    (memLp_exp_neg_prod_Ioi zero_lt_one).const_mul _
  have hF' : MemLp (fun p : ℝ × ℝ ↦ -(Real.airyAi (p.1 + s₀) * Real.airyAi (p.2 + s₀))) 2
      (airyPosMeasure.prod airyPosMeasure) := by
    have h1 := ((Lp.memLp (airyVec s₀)).ae_eq (coeFn_airyVec s₀))
    exact (MemLp.mul_prod h1 h1).neg
  have hKderiv : HasDerivAt airyShiftedKernelL2
      (hF'.toLp (fun p : ℝ × ℝ ↦ -(Real.airyAi (p.1 + s₀) * Real.airyAi (p.2 + s₀)))) s₀ := by
    have hres := hasDerivAt_toLp_of_second_deriv_bound (δ := 1) zero_lt_one
      memLp_airyShiftedKernelFun hF' hG
      (F'' := fun s p ↦ -(deriv Real.airyAi (p.1 + s) * Real.airyAi (p.2 + s) +
        Real.airyAi (p.1 + s) * deriv Real.airyAi (p.2 + s)))
      (fun s _ p ↦ hasDerivAt_re_airyKernel_shift p.1 p.2 s)
      (fun s _ p ↦ ((hasDerivAt_real_airyAi_add p.1 s).mul
        (hasDerivAt_real_airyAi_add p.2 s)).neg)
      (by
        filter_upwards with p s hs
        rw [abs_neg]
        calc |deriv Real.airyAi (p.1 + s) * Real.airyAi (p.2 + s) +
                Real.airyAi (p.1 + s) * deriv Real.airyAi (p.2 + s)|
            ≤ |deriv Real.airyAi (p.1 + s)| * |Real.airyAi (p.2 + s)| +
                |Real.airyAi (p.1 + s)| * |deriv Real.airyAi (p.2 + s)| := by
              simpa only [abs_mul] using
                abs_add_le (deriv Real.airyAi (p.1 + s) * Real.airyAi (p.2 + s))
                  (Real.airyAi (p.1 + s) * deriv Real.airyAi (p.2 + s))
          _ ≤ (C₁ * Real.exp (-1 * (p.1 + s))) * (C₀ * Real.exp (-1 * (p.2 + s))) +
                (C₀ * Real.exp (-1 * (p.1 + s))) * (C₁ * Real.exp (-1 * (p.2 + s))) :=
              add_le_add (mul_le_mul (hdAi _) (hAi _) (abs_nonneg _) (by positivity))
                (mul_le_mul (hAi _) (hdAi _) (abs_nonneg _) (by positivity))
          _ = 2 * C₀ * C₁ * Real.exp (-2 * s) * Real.exp (-1 * (p.1 + p.2)) := by
              have hsplit : Real.exp (-1 * (p.1 + s)) * Real.exp (-1 * (p.2 + s)) =
                  Real.exp (-2 * s) * Real.exp (-1 * (p.1 + p.2)) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              calc (C₁ * Real.exp (-1 * (p.1 + s))) * (C₀ * Real.exp (-1 * (p.2 + s))) +
                      (C₀ * Real.exp (-1 * (p.1 + s))) * (C₁ * Real.exp (-1 * (p.2 + s)))
                  = 2 * C₀ * C₁ * (Real.exp (-1 * (p.1 + s)) * Real.exp (-1 * (p.2 + s))) := by ring
                _ = 2 * C₀ * C₁ * Real.exp (-2 * s) * Real.exp (-1 * (p.1 + p.2)) := by
                    rw [hsplit]; ring
          _ ≤ G p := by
              simp only [G]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hs.1]))
                  (by positivity))
                (Real.exp_pos _).le)
    exact hres
  have hop_deriv := (hilbertSchmidtIntegralCLM (𝕜 := ℝ) (μ := airyPosMeasure)
    (ν := airyPosMeasure)).hasFDerivAt.comp_hasDerivAt s₀ hKderiv
  refine hop_deriv.congr_deriv ?_
  refine ContinuousLinearMap.ext fun v ↦ Lp.ext ?_
  rw [FunLike.coe_neg, Pi.neg_apply, rankOne_apply]
  filter_upwards [coeFn_hilbertSchmidtIntegralCLM
      (hF'.toLp (fun p : ℝ × ℝ ↦ -(Real.airyAi (p.1 + s₀) * Real.airyAi (p.2 + s₀)))) v,
    Measure.ae_ae_of_ae_prod hF'.coeFn_toLp,
    Lp.coeFn_neg (⟪airyVec s₀, v⟫_ℝ • airyVec s₀),
    Lp.coeFn_smul ⟪airyVec s₀, v⟫_ℝ (airyVec s₀),
    coeFn_airyVec s₀] with x hx hkx hneg hsm ha
  rw [hx, hneg, Pi.neg_apply, hsm, Pi.smul_apply, smul_eq_mul, ha]
  have hinner : ⟪airyVec s₀, v⟫_ℝ =
      ∫ y in Set.Ioi (0 : ℝ), Real.airyAi (y + s₀) * v y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_airyVec s₀] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner, mul_comm _ (Real.airyAi (x + s₀)), ← neg_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hkx] with y hy
  rw [hy]; ring

/-- Continuity of `airyShiftedOp : ℝ → (AirySpace →L[ℝ] AirySpace)`. -/
theorem continuous_airyShiftedOp : Continuous airyShiftedOp :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_airyShiftedOp s).continuousAt

/-- Continuity of `airyOpNorm : ℝ → ℝ`. -/
theorem continuous_airyOpNorm : Continuous airyOpNorm :=
  continuous_norm.comp continuous_airyShiftedOp

/-! ### Blowup threshold $s_*(\lambda) = \nu^{-1}(1/\lambda)$ for $\lambda > 1$ -/

private lemma exists_airyOpNorm_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ∃ s : ℝ, airyOpNorm s = y := by
  obtain ⟨s₁, hs₁⟩ := (tendsto_order.mp tendsto_airyOpNorm_atBot).1 y hy1 |> eventually_atBot.mp
  obtain ⟨s₂, hs₂⟩ := (tendsto_order.mp tendsto_airyOpNorm_atTop).2 y hy0 |> eventually_atTop.mp
  let a := min s₁ s₂
  let b := max s₁ s₂
  have hab : a ≤ b := min_le_max
  have hne : s₂ ≠ s₁ := fun heq ↦ by linarith [hs₁ s₁ le_rfl, hs₂ s₁ heq.le]
  have ha : y < airyOpNorm a := by
    rcases le_total s₁ s₂ with h | h
    · simpa [a, min_eq_left h] using hs₁ s₁ le_rfl
    · rw [show a = s₂ from min_eq_right h]
      exact (hs₁ s₁ le_rfl).trans (strictAnti_airyOpNorm (lt_of_le_of_ne h hne))
  have hb : airyOpNorm b < y := by
    rcases le_total s₁ s₂ with h | h
    · simpa [b, max_eq_right h] using hs₂ s₂ le_rfl
    · rw [show b = s₁ from max_eq_left h]
      exact (strictAnti_airyOpNorm (lt_of_le_of_ne h hne)).trans (hs₂ s₂ le_rfl)
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc' hab continuous_airyOpNorm.continuousOn ⟨hb.le, ha.le⟩
  exact ⟨s, hs⟩

/-- For `1 < lam`, the unique blowup threshold `s_*(lam)` with `airyOpNorm (s_*(lam)) = lam⁻¹`. -/
def airyBlowupPoint (lam : ℝ) : ℝ :=
  if h : 1 < lam then
    Classical.choose (exists_airyOpNorm_eq (inv_pos.mpr (by linarith)) (inv_lt_one_of_one_lt₀ h))
  else 0

/-- Defining equation `airyOpNorm (airyBlowupPoint lam) = lam⁻¹` for `1 < lam`. -/
@[simp]
theorem airyOpNorm_airyBlowupPoint {lam : ℝ} (hlam : 1 < lam) :
    airyOpNorm (airyBlowupPoint lam) = lam⁻¹ := by
  unfold airyBlowupPoint
  rw [dite_eq_left hlam]
  exact Classical.choose_spec
    (exists_airyOpNorm_eq (inv_pos.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hlam))

/-- Characterization `lam * airyOpNorm s < 1 ↔ airyBlowupPoint lam < s` for `1 < lam`. -/
theorem mul_airyOpNorm_lt_one_iff {lam s : ℝ} (hlam : 1 < lam) :
    lam * airyOpNorm s < 1 ↔ airyBlowupPoint lam < s := by
  have hpos : 0 < lam := by linarith
  calc lam * airyOpNorm s < 1
      ↔ airyOpNorm s < lam⁻¹ := by
        rw [← lt_div_iff₀' hpos, one_div]
    _ ↔ airyOpNorm s < airyOpNorm (airyBlowupPoint lam) := by
        rw [airyOpNorm_airyBlowupPoint hlam]
    _ ↔ airyBlowupPoint lam < s := strictAnti_airyOpNorm.lt_iff_gt

/-- `airyBlowupPoint` is strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_airyBlowupPoint : StrictMonoOn airyBlowupPoint (Set.Ioi (1 : ℝ)) := by
  intro lam₁ h1 lam₂ h2 hlt
  have hinv : lam₂⁻¹ < lam₁⁻¹ := inv_strictAnti₀ (by linarith [Set.mem_Ioi.mp h1]) hlt
  rw [← airyOpNorm_airyBlowupPoint h1, ← airyOpNorm_airyBlowupPoint h2] at hinv
  exact strictAnti_airyOpNorm.lt_iff_gt.mp hinv

/-- `airyBlowupPoint` is continuous on `(1, ∞)`. -/
theorem continuousOn_airyBlowupPoint : ContinuousOn airyBlowupPoint (Set.Ioi (1 : ℝ)) := by
  intro lam₀ hlam₀
  refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  let s₀ := airyBlowupPoint lam₀
  have hlam₀' : 1 < lam₀ := Set.mem_Ioi.mp hlam₀
  have hlam₀_pos : 0 < lam₀ := by linarith
  have h1 : airyOpNorm (s₀ + ε) < lam₀⁻¹ := by
    rw [← airyOpNorm_airyBlowupPoint hlam₀']
    exact strictAnti_airyOpNorm (by linarith)
  have h2 : lam₀⁻¹ < airyOpNorm (s₀ - ε) := by
    rw [← airyOpNorm_airyBlowupPoint hlam₀']
    exact strictAnti_airyOpNorm (by linarith)
  have hlo : (airyOpNorm (s₀ - ε))⁻¹ < lam₀ :=
    (inv_lt_comm₀ hlam₀_pos (airyOpNorm_pos _)).mp h2
  have hhi : lam₀ < (airyOpNorm (s₀ + ε))⁻¹ :=
    (lt_inv_comm₀ (airyOpNorm_pos _) hlam₀_pos).mp h1
  let δ := min (lam₀ - (airyOpNorm (s₀ - ε))⁻¹) ((airyOpNorm (s₀ + ε))⁻¹ - lam₀)
  refine ⟨δ, lt_min (by linarith) (by linarith), fun lam hlam hdist ↦ ?_⟩
  have hlam' : 1 < lam := Set.mem_Ioi.mp hlam
  have hlam_pos : 0 < lam := by linarith
  rw [Real.dist_eq] at hdist ⊢
  have hlo' : (airyOpNorm (s₀ - ε))⁻¹ < lam := by
    linarith [(abs_lt.mp hdist).1, min_le_left (lam₀ - (airyOpNorm (s₀ - ε))⁻¹)
      ((airyOpNorm (s₀ + ε))⁻¹ - lam₀)]
  have hhi' : lam < (airyOpNorm (s₀ + ε))⁻¹ := by
    linarith [(abs_lt.mp hdist).2, min_le_right (lam₀ - (airyOpNorm (s₀ - ε))⁻¹)
      ((airyOpNorm (s₀ + ε))⁻¹ - lam₀)]
  have hs_lo : s₀ - ε < airyBlowupPoint lam := by
    refine strictAnti_airyOpNorm.lt_iff_gt.mp ?_
    rw [airyOpNorm_airyBlowupPoint hlam']
    exact (inv_lt_comm₀ (airyOpNorm_pos _) hlam_pos).mp hlo'
  have hs_hi : airyBlowupPoint lam < s₀ + ε := by
    refine strictAnti_airyOpNorm.lt_iff_gt.mp ?_
    rw [airyOpNorm_airyBlowupPoint hlam']
    exact (lt_inv_comm₀ hlam_pos (airyOpNorm_pos _)).mp hhi'
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- `airyBlowupPoint lam → +∞` as `lam → +∞`. -/
theorem tendsto_airyBlowupPoint_atTop : Tendsto airyBlowupPoint atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨max 2 ((airyOpNorm M)⁻¹ + 1), fun lam hlam ↦ ?_⟩
  have hlam1 : 1 < lam := by linarith [le_of_max_le_left hlam]
  have hlam_pos : 0 < lam := by linarith
  have hlamM : (airyOpNorm M)⁻¹ < lam := by linarith [le_of_max_le_right hlam]
  have hlt : airyOpNorm (airyBlowupPoint lam) < airyOpNorm M := by
    rw [airyOpNorm_airyBlowupPoint hlam1]
    exact (inv_lt_comm₀ (airyOpNorm_pos M) hlam_pos).mp hlamM
  exact (strictAnti_airyOpNorm.lt_iff_gt.mp hlt).le

/-! ### Neumann-series resolvent $R_{\lambda, s} = (I - \lambda \widetilde{K}_s)^{-1}$ -/

/-- The Neumann-series resolvent $R_{\lambda, s} = \sum_{m=0}^\infty (\lambda \widetilde{K}_s)^m$
in $\mathcal{L}(H_+)$, valid whenever $|\lambda|\,\nu(s) < 1$. -/
@[expose] def airyResolventOp (lam s : ℝ) : AirySpace →L[ℝ] AirySpace :=
  ∑' m : ℕ, (lam • airyShiftedOp s) ^ m

/-- Definitional unfolding of `airyResolventOp`. -/
theorem airyResolventOp_def (lam s : ℝ) :
    airyResolventOp lam s = ∑' m : ℕ, (lam • airyShiftedOp s) ^ m := rfl

private lemma norm_smul_airyShiftedOp (lam s : ℝ) :
    ‖lam • airyShiftedOp s‖ = |lam| * airyOpNorm s := by
  rw [norm_smul, Real.norm_eq_abs, airyOpNorm_def]

/-- Norm-summability of the Neumann series for `|lam| * airyOpNorm s < 1`. -/
theorem summable_airyResolventOp_terms {lam s : ℝ} (h : |lam| * airyOpNorm s < 1) :
    Summable fun m : ℕ ↦ (lam • airyShiftedOp s) ^ m := by
  have hr : ‖lam • airyShiftedOp s‖ < 1 := by rwa [norm_smul_airyShiftedOp]
  refine Summable.of_norm_bounded (g := fun m : ℕ ↦ ‖lam • airyShiftedOp s‖ ^ m)
    (summable_geometric_of_lt_one (norm_nonneg _) hr) fun m ↦ ?_
  cases m with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k =>
    exact norm_pow_le' _ (Nat.succ_pos k)

/-- Left resolvent equation `(1 - lam • K_s) * R_{lam, s} = 1`. -/
theorem one_sub_mul_airyResolventOp {lam s : ℝ} (h : |lam| * airyOpNorm s < 1) :
    (1 - lam • airyShiftedOp s) * airyResolventOp lam s = 1 := by
  set T : AirySpace →L[ℝ] AirySpace := lam • airyShiftedOp s
  have hsum : Summable fun m : ℕ ↦ T ^ m := summable_airyResolventOp_terms h
  have hmul : T * ∑' m : ℕ, T ^ m = ∑' m : ℕ, T ^ (m + 1) := by
    have h1 := hsum.hasSum.mul_left T
    simpa only [pow_succ'] using h1.tsum_eq.symm
  rw [airyResolventOp_def, sub_mul, one_mul, hmul]
  rw [hsum.tsum_eq_zero_add, pow_zero, add_sub_cancel_right]

/-- Right resolvent equation `R_{lam, s} * (1 - lam • K_s) = 1`. -/
theorem airyResolventOp_mul_one_sub {lam s : ℝ} (h : |lam| * airyOpNorm s < 1) :
    airyResolventOp lam s * (1 - lam • airyShiftedOp s) = 1 := by
  set T : AirySpace →L[ℝ] AirySpace := lam • airyShiftedOp s
  have hsum : Summable fun m : ℕ ↦ T ^ m := summable_airyResolventOp_terms h
  have hmul : (∑' m : ℕ, T ^ m) * T = ∑' m : ℕ, T ^ (m + 1) := by
    have h1 := hsum.hasSum.mul_right T
    simpa only [pow_succ] using h1.tsum_eq.symm
  rw [airyResolventOp_def, mul_sub, mul_one, hmul]
  rw [hsum.tsum_eq_zero_add, pow_zero, add_sub_cancel_right]

/-- Resolvent expansion `R = 1 + lam • (K_s * R)`. -/
theorem airyResolventOp_eq_one_add_left {lam s : ℝ} (h : |lam| * airyOpNorm s < 1) :
    airyResolventOp lam s = 1 + (lam • airyShiftedOp s) * airyResolventOp lam s := by
  have h1 := one_sub_mul_airyResolventOp h
  rw [sub_mul, one_mul] at h1
  exact eq_add_of_sub_eq h1

/-- Resolvent expansion `R = 1 + lam • (R * K_s)`. -/
theorem airyResolventOp_eq_one_add_right {lam s : ℝ} (h : |lam| * airyOpNorm s < 1) :
    airyResolventOp lam s = 1 + airyResolventOp lam s * (lam • airyShiftedOp s) := by
  have h1 := airyResolventOp_mul_one_sub h
  rw [mul_sub, mul_one] at h1
  exact eq_add_of_sub_eq h1

/-- `airyResolventOp lam s` commutes with `airyHankelOp s`. -/
theorem airyResolventOp_mul_airyHankelOp {lam s : ℝ} (h : |lam| * airyOpNorm s < 1) :
    airyResolventOp lam s * airyHankelOp s = airyHankelOp s * airyResolventOp lam s := by
  have hsum := summable_airyResolventOp_terms h
  have hcomm : ∀ m : ℕ, (lam • airyShiftedOp s) ^ m * airyHankelOp s =
      airyHankelOp s * (lam • airyShiftedOp s) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, show (lam • airyShiftedOp s) * airyHankelOp s =
          airyHankelOp s * (lam • airyShiftedOp s) by
        rw [smul_mul_assoc, mul_smul_comm]
        congr 1
        exact (airyHankelOp_comp_airyShiftedOp s).symm]
      rw [← mul_assoc, ih, mul_assoc]
  rw [airyResolventOp_def]
  have hl := hsum.hasSum.mul_right (airyHankelOp s)
  have hr := hsum.hasSum.mul_left (airyHankelOp s)
  exact hl.tsum_eq.symm.trans ((tsum_congr hcomm).trans hr.tsum_eq)

/-- Hankel factorization of the resolvent:
`R_{lam, s} = 1 + lam • (B_s * R_{lam, s} * B_s)`. -/
theorem airyResolventOp_eq_one_add_hankel {lam s : ℝ} (h : |lam| * airyOpNorm s < 1) :
    airyResolventOp lam s =
      1 + lam • (airyHankelOp s * airyResolventOp lam s * airyHankelOp s) := by
  calc airyResolventOp lam s
      = 1 + (lam • airyShiftedOp s) * airyResolventOp lam s := airyResolventOp_eq_one_add_left h
    _ = 1 + lam • (airyHankelOp s * airyHankelOp s * airyResolventOp lam s) := by
        rw [smul_mul_assoc, airyShiftedOp_eq_comp]
        rfl
    _ = 1 + lam • (airyHankelOp s * (airyHankelOp s * airyResolventOp lam s)) := by
        rw [mul_assoc]
    _ = 1 + lam • (airyHankelOp s * (airyResolventOp lam s * airyHankelOp s)) := by
        rw [airyResolventOp_mul_airyHankelOp h]
    _ = 1 + lam • (airyHankelOp s * airyResolventOp lam s * airyHankelOp s) := by
        rw [mul_assoc]

/-- Self-adjointness of `airyResolventOp lam s`. -/
theorem isSelfAdjoint_airyResolventOp {lam s : ℝ} (h : |lam| * airyOpNorm s < 1) :
    IsSelfAdjoint (airyResolventOp lam s) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  have hsum := summable_airyResolventOp_terms h
  have hadj_K : ContinuousLinearMap.adjoint (airyShiftedOp s) = airyShiftedOp s :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_airyShiftedOp s)
  have hadj_pow : ∀ m : ℕ, ContinuousLinearMap.adjoint ((lam • airyShiftedOp s) ^ m) =
      (lam • airyShiftedOp s) ^ m := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero]
      exact ContinuousLinearMap.adjoint_id
    | succ k ih =>
      rw [pow_succ]
      change ContinuousLinearMap.adjoint
        (((lam • airyShiftedOp s) ^ k).comp (lam • airyShiftedOp s)) = _
      rw [ContinuousLinearMap.adjoint_comp, ih, map_smul, hadj_K]
      change (lam • airyShiftedOp s) * (lam • airyShiftedOp s) ^ k = _
      rw [← pow_succ', pow_succ]
  have hcont : Continuous
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := AirySpace) (F := AirySpace)) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := AirySpace) (F := AirySpace)).continuous
  rw [airyResolventOp_def]
  have h1 := (hsum.hasSum.map ContinuousLinearMap.adjoint hcont).tsum_eq.symm
  exact h1.trans (tsum_congr hadj_pow)

/-- Operator-norm bound `‖airyResolventOp lam s‖ ≤ (1 - |lam| * airyOpNorm s)⁻¹`. -/
theorem norm_airyResolventOp_le {lam s : ℝ} (h : |lam| * airyOpNorm s < 1) :
    ‖airyResolventOp lam s‖ ≤ (1 - |lam| * airyOpNorm s)⁻¹ := by
  have hr : ‖lam • airyShiftedOp s‖ < 1 := by rwa [norm_smul_airyShiftedOp]
  have hgeom := summable_geometric_of_lt_one (norm_nonneg (lam • airyShiftedOp s)) hr
  have hle : ∀ m : ℕ, ‖(lam • airyShiftedOp s) ^ m‖ ≤ ‖lam • airyShiftedOp s‖ ^ m := fun m ↦ by
    cases m with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ k => exact norm_pow_le' _ (Nat.succ_pos k)
  have hsum_norm : Summable fun m : ℕ ↦ ‖(lam • airyShiftedOp s) ^ m‖ :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  rw [airyResolventOp_def]
  calc ‖∑' m : ℕ, (lam • airyShiftedOp s) ^ m‖
      ≤ ∑' m : ℕ, ‖(lam • airyShiftedOp s) ^ m‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : ℕ, ‖lam • airyShiftedOp s‖ ^ m := hsum_norm.tsum_le_tsum hle hgeom
    _ = (1 - |lam| * airyOpNorm s)⁻¹ := by
        rw [tsum_geometric_of_lt_one (norm_nonneg _) hr, norm_smul_airyShiftedOp]

/-- Resolvent difference identity
`R(lam₁, s₁) - R(lam₂, s₂) = R(lam₁, s₁) * (lam₁ K_{s₁} - lam₂ K_{s₂}) * R(lam₂, s₂)`. -/
theorem airyResolventOp_sub {lam₁ s₁ lam₂ s₂ : ℝ}
    (h₁ : |lam₁| * airyOpNorm s₁ < 1) (h₂ : |lam₂| * airyOpNorm s₂ < 1) :
    airyResolventOp lam₁ s₁ - airyResolventOp lam₂ s₂ =
      airyResolventOp lam₁ s₁ * (lam₁ • airyShiftedOp s₁ - lam₂ • airyShiftedOp s₂) *
        airyResolventOp lam₂ s₂ := by
  have hl := one_sub_mul_airyResolventOp h₂
  have hr := airyResolventOp_mul_one_sub h₁
  calc airyResolventOp lam₁ s₁ - airyResolventOp lam₂ s₂
      = airyResolventOp lam₁ s₁ * ((1 - lam₂ • airyShiftedOp s₂) * airyResolventOp lam₂ s₂) -
          (airyResolventOp lam₁ s₁ * (1 - lam₁ • airyShiftedOp s₁)) * airyResolventOp lam₂ s₂ := by
        rw [hl, hr, mul_one, one_mul]
    _ = airyResolventOp lam₁ s₁ * (lam₁ • airyShiftedOp s₁ - lam₂ • airyShiftedOp s₂) *
          airyResolventOp lam₂ s₂ := by
        noncomm_ring

/-- Joint continuity of `(lam, s) ↦ airyResolventOp lam s` where `|lam| * airyOpNorm s < 1`. -/
theorem continuousAt_airyResolventOp {p : ℝ × ℝ} (hp : |p.1| * airyOpNorm p.2 < 1) :
    ContinuousAt (fun q : ℝ × ℝ ↦ airyResolventOp q.1 q.2) p := by
  let δ : ℝ := (1 - |p.1| * airyOpNorm p.2) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hcont_r : Continuous fun q : ℝ × ℝ ↦ |q.1| * airyOpNorm q.2 :=
    (continuous_abs.comp continuous_fst).mul (continuous_airyOpNorm.comp continuous_snd)
  have hopen : ∀ᶠ q in 𝓝 p, |q.1| * airyOpNorm q.2 < 1 - δ :=
    (hcont_r.tendsto p).eventually (gt_mem_nhds (by dsimp only [δ]; linarith))
  have hcont_T : Continuous fun q : ℝ × ℝ ↦ q.1 • airyShiftedOp q.2 :=
    continuous_fst.smul (continuous_airyShiftedOp.comp continuous_snd)
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hlim_T : Tendsto (fun q : ℝ × ℝ ↦ ‖q.1 • airyShiftedOp q.2 - p.1 • airyShiftedOp p.2‖)
      (𝓝 p) (𝓝 0) := by
    simpa using (hcont_T.tendsto p).sub_const (p.1 • airyShiftedOp p.2) |>.norm
  let C : ℝ := δ⁻¹ * ‖airyResolventOp p.1 p.2‖ + 1
  have hC : 0 < C := by positivity
  have hsmall := hlim_T.eventually (gt_mem_nhds (div_pos hε hC))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hopen.and hsmall)
  refine ⟨r, hr, fun q hq ↦ ?_⟩
  obtain ⟨hq_rad, hq_T⟩ := hball hq
  have hq1 : |q.1| * airyOpNorm q.2 < 1 := by linarith
  rw [dist_eq_norm, airyResolventOp_sub hq1 hp]
  have hR_bound : ‖airyResolventOp q.1 q.2‖ ≤ δ⁻¹ :=
    (norm_airyResolventOp_le hq1).trans (inv_anti₀ hδ (by linarith))
  calc ‖airyResolventOp q.1 q.2 * (q.1 • airyShiftedOp q.2 - p.1 • airyShiftedOp p.2) *
          airyResolventOp p.1 p.2‖
      ≤ ‖airyResolventOp q.1 q.2‖ * ‖q.1 • airyShiftedOp q.2 - p.1 • airyShiftedOp p.2‖ *
          ‖airyResolventOp p.1 p.2‖ := by
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ δ⁻¹ * ‖q.1 • airyShiftedOp q.2 - p.1 • airyShiftedOp p.2‖ *
          ‖airyResolventOp p.1 p.2‖ := by
        gcongr
    _ = (δ⁻¹ * ‖airyResolventOp p.1 p.2‖) *
          ‖q.1 • airyShiftedOp q.2 - p.1 • airyShiftedOp p.2‖ := by ring
    _ ≤ C * ‖q.1 • airyShiftedOp q.2 - p.1 • airyShiftedOp p.2‖ := by
        gcongr; simp [C]
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hq_T hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Parameter derivative
$\frac{d}{ds} R_{\lambda, s} = -\lambda (R_{\lambda, s} \mathbf{a}_s) \otimes
(R_{\lambda, s} \mathbf{a}_s)$ in $\mathcal{L}(H_+)$. -/
theorem hasDerivAt_airyResolventOp {lam s₀ : ℝ} (h : |lam| * airyOpNorm s₀ < 1) :
    HasDerivAt (airyResolventOp lam)
      (-lam • rankOne ℝ (airyResolventOp lam s₀ (airyVec s₀))
        (airyResolventOp lam s₀ (airyVec s₀))) s₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont_R : ContinuousAt (airyResolventOp lam) s₀ :=
    ContinuousAt.comp (g := fun q : ℝ × ℝ ↦ airyResolventOp q.1 q.2) (f := fun s : ℝ ↦ (lam, s))
      (continuousAt_airyResolventOp (p := (lam, s₀)) h) (continuousAt_const.prodMk continuousAt_id)
  have hslope_K : Tendsto (slope airyShiftedOp s₀) (𝓝[≠] s₀)
      (𝓝 (-rankOne ℝ (airyVec s₀) (airyVec s₀))) :=
    hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_airyShiftedOp s₀)
  have hopen : ∀ᶠ s in 𝓝[≠] s₀, |lam| * airyOpNorm s < 1 :=
    nhdsWithin_le_nhds (((continuous_const.mul continuous_airyOpNorm).tendsto s₀).eventually
      (gt_mem_nhds h))
  have hprod : Tendsto (fun s ↦ airyResolventOp lam s * (lam • slope airyShiftedOp s₀ s) *
      airyResolventOp lam s₀) (𝓝[≠] s₀)
      (𝓝 (airyResolventOp lam s₀ * (lam • -rankOne ℝ (airyVec s₀) (airyVec s₀)) *
        airyResolventOp lam s₀)) :=
    ((hcont_R.tendsto.mono_left nhdsWithin_le_nhds).mul (hslope_K.const_smul lam)).mul
      tendsto_const_nhds
  have htarget : airyResolventOp lam s₀ * (lam • -rankOne ℝ (airyVec s₀) (airyVec s₀)) *
      airyResolventOp lam s₀ =
      -lam • rankOne ℝ (airyResolventOp lam s₀ (airyVec s₀))
        (airyResolventOp lam s₀ (airyVec s₀)) := by
    have hadj : ContinuousLinearMap.adjoint (airyResolventOp lam s₀) = airyResolventOp lam s₀ :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_airyResolventOp h)
    refine ContinuousLinearMap.ext fun v ↦ ?_
    change airyResolventOp lam s₀
      ((lam • -rankOne ℝ (airyVec s₀) (airyVec s₀)) (airyResolventOp lam s₀ v)) = _
    simp only [FunLike.coe_smul, FunLike.coe_neg, Pi.smul_apply, Pi.neg_apply, rankOne_apply,
      map_smul, map_neg]
    have hinner : ⟪airyVec s₀, airyResolventOp lam s₀ v⟫_ℝ =
        ⟪airyResolventOp lam s₀ (airyVec s₀), v⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
    rw [hinner, smul_neg, neg_smul, smul_smul]
  rw [← htarget]
  refine hprod.congr' ?_
  filter_upwards [hopen, self_mem_nhdsWithin] with s hs hne
  simp only [slope_def_module, airyResolventOp_sub hs h, ← smul_sub]
  rw [smul_comm lam (s - s₀)⁻¹, mul_smul_comm, smul_mul_assoc]

end ProbabilityTheory

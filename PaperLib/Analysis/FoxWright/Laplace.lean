module

public import PaperLib.Analysis.FoxWright.Residue
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Laplace Transforms and Fractional Calculus of Fox–Wright Kernels

Develops the causal inverse-Laplace Fox–Wright kernel
$$f_{\nu, \beta}(t; a) = t^{-(\nu + 1)} W_{-\beta, -\nu}(-a t^{-\beta}) \quad (t > 0),$$
its identification with $H_{1,1}^{1,0}$, small-time super-polynomial decay at $0^+$, global
continuity on $\mathbb{R}$, exact partial derivatives in $t$ and $a$ (solving the 1D diffusion
equation $\partial_t f_{\nu, 1/2} = \partial_a^2 f_{\nu, 1/2}$), complex Mellin transform,
unilateral Laplace transform
$\mathcal{L}[f_{\nu, \beta}(\cdot; a)](s) = s^\nu \mathrm{e}^{-a s^\beta}$,
closed forms and Laplace transforms for $\mathrm{erfc}$ at $\beta = 1/2$, Riemann–Liouville
fractional integral/derivative shifts, and large-time heavy-tail asymptotics at $\nu = 0$.

## Main declarations

* `Real.wrightInvLaplace`, `Real.wrightInvLaplace_def`, `Real.wrightInvLaplace_of_pos`,
  `Real.wrightInvLaplace_of_nonpos`, `Real.wrightInvLaplace_eq_foxH1110`,
  `Real.wrightInvLaplace_zero_arg`
* `Real.continuousOn_wrightInvLaplace`, `Real.isBigO_wrightInvLaplace_atTop`,
  `Real.wrightInvLaplace_bound_zero`, `Real.tendsto_wrightInvLaplace_nhdsGT_zero`,
  `Real.continuous_wrightInvLaplace`
* `Real.hasDerivAt_wrightInvLaplace_t`, `Real.hasDerivAt_wrightInvLaplace_a`,
  `Real.hasDerivAt_two_a_wrightInvLaplace_half`
* `Real.hasMellin_wrightInvLaplace`, `Real.integrableOn_exp_neg_mul_wrightInvLaplace`,
  `Real.integral_exp_neg_mul_wrightInvLaplace`
* `Real.wrightInvLaplace_neg_half_half`, `Real.wrightInvLaplace_zero_half`,
  `Real.wrightInvLaplace_neg_one_half`, `Real.integral_exp_neg_mul_erfc_div_sqrt`,
  `Real.integral_exp_neg_mul_exp_mul_erfc_sqrt`, `Real.riemannLiouvilleIntegral_wrightInvLaplace`,
  `Real.riemannLiouvilleDeriv_wrightInvLaplace`, `Real.tendsto_rpow_mul_wrightInvLaplace_zero`,
  `Real.neg_div_gamma_neg_eq`, `Real.wrightInvLaplace_zero_half_one_one`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Definition, Fox H Identification, and Regularity -/

/-- Causal Fox–Wright inverse-Laplace kernel
$f_{\nu, \beta}(t; a) = t^{-(\nu + 1)} W_{-\beta, -\nu}(-a t^{-\beta})$ for $t > 0$,
and $0$ for $t \le 0$. -/
@[expose] def wrightInvLaplace (ν β a t : ℝ) : ℝ :=
  if 0 < t then t ^ (-(ν + 1)) * Real.wright (-β) (-ν) (-a * t ^ (-β)) else 0

/-- Definitional unfolding of `Real.wrightInvLaplace`. -/
lemma wrightInvLaplace_def (ν β a t : ℝ) :
    wrightInvLaplace ν β a t =
      if 0 < t then t ^ (-(ν + 1)) * Real.wright (-β) (-ν) (-a * t ^ (-β)) else 0 := rfl

/-- Evaluation of `Real.wrightInvLaplace` on `t > 0`. -/
@[simp, grind =]
theorem wrightInvLaplace_of_pos (ν β a : ℝ) {t : ℝ} (ht : 0 < t) :
    wrightInvLaplace ν β a t = t ^ (-(ν + 1)) * Real.wright (-β) (-ν) (-a * t ^ (-β)) := by
  simp [wrightInvLaplace_def, ht]

/-- Vanishing of `Real.wrightInvLaplace` on `t ≤ 0`. -/
@[simp, grind =]
theorem wrightInvLaplace_of_nonpos (ν β a : ℝ) {t : ℝ} (ht : t ≤ 0) :
    wrightInvLaplace ν β a t = 0 := by
  simp [wrightInvLaplace_def, not_lt.mpr ht]

/-- Identification of `Real.wrightInvLaplace` with `Real.foxH1110` for `0 < β < 1`, `0 < a`,
and `0 < t`. -/
theorem wrightInvLaplace_eq_foxH1110 (ν : ℝ) {β a t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 0 < a) (ht : 0 < t) :
    wrightInvLaplace ν β a t = t ^ (-(ν + 1)) * Real.foxH1110 (-ν) β 0 1 (a * t ^ (-β)) := by
  have hx : 0 < a * t ^ (-β) := mul_pos ha (Real.rpow_pos_of_pos ht _)
  have hfx := Real.foxH1110_eq_wright (a₁ := -ν) (A₁ := β) (b₁ := 0) (B₁ := 1) hβ0 hβ1 hx
  simp only [inv_one, Real.rpow_zero, mul_one, one_mul, div_one, Real.rpow_one,
    mul_zero, sub_zero] at hfx
  rw [wrightInvLaplace_of_pos ν β a ht, hfx, neg_mul]

/-- Specialization of `Real.wrightInvLaplace` at `a = 0` for `t > 0`. -/
theorem wrightInvLaplace_zero_arg (ν β : ℝ) {t : ℝ} (ht : 0 < t) :
    wrightInvLaplace ν β 0 t = t ^ (-(ν + 1)) / Real.Gamma (-ν) := by
  rw [wrightInvLaplace_of_pos ν β 0 ht, neg_zero, zero_mul, Real.wright_zero, div_eq_mul_inv]

/-- Continuity of `t ↦ Real.wrightInvLaplace ν β a t` on `(0, ∞)` whenever `β < 1`. -/
theorem continuousOn_wrightInvLaplace {β : ℝ} (hβ : β < 1) (ν a : ℝ) :
    ContinuousOn (wrightInvLaplace ν β a) (Ioi 0) := by
  have h_eq : EqOn (wrightInvLaplace ν β a)
      (fun t ↦ t ^ (-(ν + 1)) * Real.wright (-β) (-ν) (-a * t ^ (-β))) (Ioi 0) :=
    fun _ ht ↦ wrightInvLaplace_of_pos ν β a ht
  refine ContinuousOn.congr ?_ h_eq
  have hw := Real.continuous_wright (lam := -β) (by linarith) (-ν)
  have h1 : ContinuousOn (fun t : ℝ ↦ t ^ (-(ν + 1))) (Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (ne_of_gt ht)
  have h2 : ContinuousOn (fun t : ℝ ↦ -a * t ^ (-β)) (Ioi 0) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (ne_of_gt ht))
  exact h1.mul (hw.comp_continuousOn h2)

/-- Large-time power bound: for `0 ≤ β < 1`, `|wrightInvLaplace ν β a t| ≤ M * t ^ (-(ν + 1))`
for all `t ≥ 1`. -/
theorem isBigO_wrightInvLaplace_atTop {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (ν a : ℝ) :
    ∃ M > 0, ∀ t : ℝ, 1 ≤ t → |wrightInvLaplace ν β a t| ≤ M * t ^ (-(ν + 1)) := by
  have hw := Real.continuous_wright (lam := -β) (by linarith) (-ν)
  have hc : IsCompact (Icc (min (-a) 0) (max (-a) 0)) := isCompact_Icc
  obtain ⟨u₀, _, hu₀⟩ := hc.exists_isMaxOn
    (nonempty_Icc.mpr (min_le_max : min (-a) 0 ≤ max (-a) 0)) hw.abs.continuousOn
  let M : ℝ := max |Real.wright (-β) (-ν) u₀| 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M, hM, fun t ht1 ↦ ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  rw [wrightInvLaplace_of_pos ν β a ht0, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos ht0 (-(ν + 1)))]
  have h_rpow : t ^ (-β) ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.rpow_pos_of_pos ht0 _).le, Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)⟩
  have h_arg : -a * t ^ (-β) ∈ Icc (min (-a) 0) (max (-a) 0) := by
    rcases le_total 0 (-a) with ha | ha
    · exact ⟨le_trans (min_le_right _ _) (mul_nonneg ha h_rpow.1),
        le_trans (mul_le_of_le_one_right ha h_rpow.2) (le_max_left _ _)⟩
    · exact ⟨le_trans (min_le_left _ _) (by nlinarith [h_rpow.2]),
        le_trans (mul_nonpos_of_nonpos_of_nonneg ha h_rpow.1) (le_max_right _ _)⟩
  have hw_le : |Real.wright (-β) (-ν) (-a * t ^ (-β))| ≤ M :=
    (hu₀ h_arg).trans (le_max_left _ _)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hw_le (Real.rpow_pos_of_pos ht0 _).le

/-- Small-time super-polynomial bound: for `0 < β < 1`, `a > 0`, and any `σ > 0`, there exists
`C > 0` such that `|wrightInvLaplace ν β a t| ≤ C * t ^ (σ * β - ν - 1)` for all `t > 0`. -/
theorem wrightInvLaplace_bound_zero {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a)
    (ν : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ t : ℝ, 0 < t → |wrightInvLaplace ν β a t| ≤ C * t ^ (σ * β - ν - 1) := by
  have hvi := Complex.verticalIntegrable_foxHKernel (a₁ := -ν) (A₁ := β) (b₁ := 0) (B₁ := 1)
    hβ0 hβ1 (c := σ) (by simpa using hσ)
  let I : ℝ := ∫ y : ℝ, ‖Complex.foxHKernel (-ν) β 0 1 ((σ : ℂ) + (y : ℂ) * Complex.I)‖
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  let K : ℝ := max ((2 * Real.pi)⁻¹ * I) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨K * a ^ (-σ), mul_pos hK (Real.rpow_pos_of_pos ha _), fun t ht ↦ ?_⟩
  have hu : 0 < a * t ^ (-β) := mul_pos ha (Real.rpow_pos_of_pos ht _)
  have hm := MeasureTheory.norm_mellinInv_le σ (Complex.foxHKernel (-ν) β 0 1) hu
  have hfx : (Real.foxH1110 (-ν) β 0 1 (a * t ^ (-β)) : ℂ) =
      mellinInv σ (Complex.foxHKernel (-ν) β 0 1) (a * t ^ (-β)) :=
    Real.foxH1110_eq_mellinInv hβ0 hβ1 (by simpa using hσ) hu
  have hnorm_fx : |Real.foxH1110 (-ν) β 0 1 (a * t ^ (-β))| ≤
      K * (a * t ^ (-β)) ^ (-σ) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hfx]
    refine hm.trans ?_
    have hrearr : (2 * Real.pi)⁻¹ * (a * t ^ (-β)) ^ (-σ) * I =
        ((2 * Real.pi)⁻¹ * I) * (a * t ^ (-β)) ^ (-σ) := by ring
    rw [hrearr]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hu _).le
  rw [wrightInvLaplace_eq_foxH1110 ν hβ0 hβ1 ha ht, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos ht _)]
  have hexp : t ^ (-(ν + 1)) * (K * (a * t ^ (-β)) ^ (-σ)) =
      (K * a ^ (-σ)) * t ^ (σ * β - ν - 1) := by
    rw [Real.mul_rpow ha.le (Real.rpow_pos_of_pos ht _).le, ← Real.rpow_mul ht.le]
    have hp : t ^ (-(ν + 1)) * t ^ (-β * -σ) = t ^ (σ * β - ν - 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    calc t ^ (-(ν + 1)) * (K * (a ^ (-σ) * t ^ (-β * -σ)))
        = (K * a ^ (-σ)) * (t ^ (-(ν + 1)) * t ^ (-β * -σ)) := by ring
      _ = (K * a ^ (-σ)) * t ^ (σ * β - ν - 1) := by rw [hp]
  calc t ^ (-(ν + 1)) * |Real.foxH1110 (-ν) β 0 1 (a * t ^ (-β))|
      ≤ t ^ (-(ν + 1)) * (K * (a * t ^ (-β)) ^ (-σ)) :=
        mul_le_mul_of_nonneg_left hnorm_fx (Real.rpow_pos_of_pos ht _).le
    _ = (K * a ^ (-σ)) * t ^ (σ * β - ν - 1) := hexp

/-- Small-time vanishing `f_{ν, β}(t; a) → 0` as `t → 0⁺` for `0 < β < 1` and `a > 0`. -/
theorem tendsto_wrightInvLaplace_nhdsGT_zero {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 0 < a) (ν : ℝ) :
    Tendsto (wrightInvLaplace ν β a) (𝓝[>] 0) (𝓝 0) := by
  let σ : ℝ := max 1 ((ν + 2) / β)
  have hσ : 0 < σ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp_pos : 0 < σ * β - ν - 1 := by
    have h1 : (ν + 2) / β ≤ σ := le_max_right _ _
    have h2 : ν + 2 ≤ σ * β := (div_le_iff₀ hβ0).mp h1
    linarith
  obtain ⟨C, _, hbd⟩ := wrightInvLaplace_bound_zero hβ0 hβ1 ha ν hσ
  have hlim : Tendsto (fun t : ℝ ↦ C * t ^ (σ * β - ν - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hr := (Real.continuousAt_rpow_const (0 : ℝ) (σ * β - ν - 1)
      (Or.inr hexp_pos.le)).continuousWithinAt.tendsto.mono_left
      (nhdsWithin_mono (0 : ℝ) (Ioi_subset_Ici_self (a := (0 : ℝ))))
    rw [Real.zero_rpow hexp_pos.ne'] at hr
    simpa using hr.const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim ?_ ?_)
  · exact Eventually.of_forall fun _ ↦ norm_nonneg _
  · exact eventually_nhdsWithin_of_forall fun t ht ↦ by rw [Real.norm_eq_abs]; exact hbd t ht

/-- Global continuity of `t ↦ Real.wrightInvLaplace ν β a t` on `ℝ` for `0 < β < 1` and `a > 0`. -/
theorem continuous_wrightInvLaplace {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a)
    (ν : ℝ) : Continuous (wrightInvLaplace ν β a) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : wrightInvLaplace ν β a =ᶠ[𝓝 t] 0 := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      exact wrightInvLaplace_of_nonpos ν β a hu.le
    exact continuousAt_const.congr hev.symm
  · have hleft : ContinuousWithinAt (wrightInvLaplace ν β a) (Iic 0) 0 := by
      refine continuousWithinAt_const.congr ?_ (wrightInvLaplace_of_nonpos ν β a le_rfl)
      intro u hu; exact wrightInvLaplace_of_nonpos ν β a hu
    have hright : ContinuousWithinAt (wrightInvLaplace ν β a) (Ioi 0) 0 := by
      rw [ContinuousWithinAt, wrightInvLaplace_of_nonpos ν β a le_rfl]
      exact tendsto_wrightInvLaplace_nhdsGT_zero hβ0 hβ1 ha ν
    have hunion := hleft.union hright
    rw [Iic_union_Ioi, continuousWithinAt_univ] at hunion
    exact hunion
  · exact (continuousOn_wrightInvLaplace hβ1 ν a).continuousAt (Ioi_mem_nhds ht)

/-! ### Partial Derivatives in `t` and `a` and the 1D Diffusion Equation -/

/-- Time derivative $\frac{\partial}{\partial t} f_{\nu, \beta}(t; a) = f_{\nu + 1, \beta}(t; a)$
for $\beta < 1$, $\nu, a \in \mathbb{R}$, and $t > 0$. -/
theorem hasDerivAt_wrightInvLaplace_t {β : ℝ} (hβ : β < 1) (ν a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ wrightInvLaplace ν β a u) (wrightInvLaplace (ν + 1) β a t) t := by
  have hev : (fun u ↦ wrightInvLaplace ν β a u) =ᶠ[𝓝 t]
      fun u ↦ u ^ (-(ν + 1)) * Real.wright (-β) (-ν) (-a * u ^ (-β)) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact wrightInvLaplace_of_pos ν β a hu
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ (-(ν + 1))) (-(ν + 1) * t ^ (-(ν + 1) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h2 : HasDerivAt (fun u : ℝ ↦ -a * u ^ (-β)) (-a * (-β * t ^ (-β - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (-a)
  have hw := (Real.hasDerivAt_wright (lam := -β) (by linarith) (-ν) (-a * t ^ (-β))).comp t h2
  refine (h1.mul hw).congr_deriv ?_
  rw [wrightInvLaplace_of_pos (ν + 1) β a ht]
  have hp1 : t ^ (-(ν + 1) - 1) = t ^ (-(ν + 1 + 1)) := by congr 1; ring
  have hp2 : t ^ (-(ν + 1)) * t ^ (-β - 1) = t ^ (-(ν + 1 + 1)) * t ^ (-β) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  have hrec := Real.wright_recurrence (lam := -β) (by linarith) (-ν) (-a * t ^ (-β))
  calc (-(ν + 1) * t ^ (-(ν + 1) - 1)) * Real.wright (-β) (-ν) (-a * t ^ (-β)) +
        t ^ (-(ν + 1)) * (Real.wright (-β) (-β + -ν) (-a * t ^ (-β)) *
          (-a * (-β * t ^ (-β - 1))))
      = t ^ (-(ν + 1 + 1)) *
          ((-β) * (-a * t ^ (-β)) * Real.wright (-β) (-β + -ν) (-a * t ^ (-β)) +
            (-ν - 1) * Real.wright (-β) (-ν) (-a * t ^ (-β))) := by
        rw [hp1]
        have hstep : t ^ (-(ν + 1)) * (Real.wright (-β) (-β + -ν) (-a * t ^ (-β)) *
              (-a * (-β * t ^ (-β - 1)))) =
            (t ^ (-(ν + 1)) * t ^ (-β - 1)) * (-β) * (-a) *
              Real.wright (-β) (-β + -ν) (-a * t ^ (-β)) := by ring
        rw [hstep, hp2]; ring
    _ = t ^ (-(ν + 1 + 1)) * Real.wright (-β) (-(ν + 1)) (-a * t ^ (-β)) := by
        rw [hrec, show -ν - 1 = -(ν + 1) by ring]

/-- Parameter derivative $\frac{\partial}{\partial a} f_{\nu, \beta}(t; a) =
-f_{\nu + \beta, \beta}(t; a)$ for $\beta < 1$, $\nu, a \in \mathbb{R}$, and $t > 0$. -/
theorem hasDerivAt_wrightInvLaplace_a {β : ℝ} (hβ : β < 1) (ν a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun b ↦ wrightInvLaplace ν β b t) (-wrightInvLaplace (ν + β) β a t) a := by
  have heq : (fun b ↦ wrightInvLaplace ν β b t) =
      fun b ↦ t ^ (-(ν + 1)) * Real.wright (-β) (-ν) (-b * t ^ (-β)) :=
    funext fun b ↦ wrightInvLaplace_of_pos ν β b ht
  rw [heq]
  have h1 : HasDerivAt (fun b : ℝ ↦ -b * t ^ (-β)) (-1 * t ^ (-β)) a :=
    ((hasDerivAt_id a).neg.mul_const (t ^ (-β)))
  have hw := (Real.hasDerivAt_wright (lam := -β) (by linarith) (-ν) (-a * t ^ (-β))).comp a h1
  refine (hw.const_mul (t ^ (-(ν + 1)))).congr_deriv ?_
  rw [wrightInvLaplace_of_pos (ν + β) β a ht]
  have hp : t ^ (-(ν + 1)) * t ^ (-β) = t ^ (-(ν + β + 1)) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  calc t ^ (-(ν + 1)) * (Real.wright (-β) (-β + -ν) (-a * t ^ (-β)) * (-1 * t ^ (-β)))
      = -(t ^ (-(ν + 1)) * t ^ (-β) * Real.wright (-β) (-β + -ν) (-a * t ^ (-β))) := by ring
    _ = -(t ^ (-(ν + β + 1)) * Real.wright (-β) (-(ν + β)) (-a * t ^ (-β))) := by
        rw [hp, show -β + -ν = -(ν + β) by ring]

/-- Second spatial derivative at $\beta = 1/2$:
$\partial_a (-f_{\nu + 1/2, 1/2}(t; a)) = f_{\nu + 1, 1/2}(t; a) =
\partial_t f_{\nu, 1/2}(t; a)$ for all $t > 0$ and $\nu, a \in \mathbb{R}$. -/
theorem hasDerivAt_two_a_wrightInvLaplace_half (ν a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun b ↦ -wrightInvLaplace (ν + 1 / 2) (1 / 2) b t)
      (wrightInvLaplace (ν + 1) (1 / 2) a t) a := by
  have h := (hasDerivAt_wrightInvLaplace_a (by norm_num : (1 / 2 : ℝ) < 1) (ν + 1 / 2) a ht).neg
  refine h.congr_deriv ?_
  rw [neg_neg, show ν + 1 / 2 + 1 / 2 = ν + 1 by ring]

/-! ### Mellin and Unilateral Laplace Transforms -/

private lemma ofReal_wrightInvLaplace_eq_cpow_mul_foxH {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 0 < a) (ν : ℝ) :
    EqOn (fun t : ℝ ↦ (wrightInvLaplace ν β a t : ℂ))
      (fun t : ℝ ↦ (t : ℂ) ^ (-(ν : ℂ) - 1) *
        (Real.foxH1110 (-ν) β 0 1 (a * t ^ (-β)) : ℂ)) (Ioi 0) := by
  intro t ht
  dsimp only
  rw [wrightInvLaplace_eq_foxH1110 ν hβ0 hβ1 ha ht, Complex.ofReal_mul,
    Complex.ofReal_cpow (le_of_lt ht)]
  push_cast
  congr 2
  ring

/-- Complex Mellin transform of `t ↦ (Real.wrightInvLaplace ν β a t : ℂ)` for `0 < β < 1`,
`a > 0`, and `z.re < ν + 1`:
$\mathcal{M}[f_{\nu, \beta}(\cdot; a)](z) =
a^{(z - \nu - 1)/\beta} \beta^{-1} \Gamma((\nu + 1 - z)/\beta) / \Gamma(1 - z)$. -/
theorem hasMellin_wrightInvLaplace {β a : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (ha : 0 < a)
    (ν : ℝ) {z : ℂ} (hz : z.re < ν + 1) :
    HasMellin (fun t : ℝ ↦ (wrightInvLaplace ν β a t : ℂ)) z
      ((a : ℂ) ^ ((z - (ν : ℂ) - 1) / (β : ℂ)) / (β : ℂ) *
        (Complex.Gamma (((ν : ℂ) + 1 - z) / (β : ℂ)) / Complex.Gamma (1 - z))) := by
  let w : ℂ := (z - (ν : ℂ) - 1) / (-(β : ℂ))
  have hw_re : -0 / 1 < w.re := by
    dsimp [w]
    rw [show (z - (ν : ℂ) - 1) / (-(β : ℂ)) = (z - (ν : ℂ) - 1) / ((-β : ℝ) : ℂ) by
      push_cast; rfl, Complex.div_ofReal_re]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, zero_div, neg_zero]
    rw [div_neg, neg_pos]
    exact div_neg_of_neg_of_pos (by linarith) hβ0
  have hfox := Real.hasMellin_foxH1110 (a₁ := -ν) (A₁ := β) (b₁ := 0) (B₁ := 1) hβ0 hβ1 hw_re
  have hβ_ne : -β ≠ 0 := by linarith
  have hβc_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0.ne'
  have hconv0 : MellinConvergent (fun t : ℝ ↦ (t : ℂ) ^ (-(ν : ℂ) - 1) •
      (Real.foxH1110 (-ν) β 0 1 (a * t ^ (-β)) : ℂ)) z := by
    rw [MellinConvergent.cpow_smul]
    have hrpow : MellinConvergent
        (fun t : ℝ ↦ (Real.foxH1110 (-ν) β 0 1 (a * t ^ (-β)) : ℂ))
        (z + (-(ν : ℂ) - 1)) ↔
        MellinConvergent (fun u : ℝ ↦ (Real.foxH1110 (-ν) β 0 1 (a * u) : ℂ))
          ((z + (-(ν : ℂ) - 1)) / (-β : ℝ)) :=
      MellinConvergent.comp_rpow (f := fun u : ℝ ↦ (Real.foxH1110 (-ν) β 0 1 (a * u) : ℂ)) hβ_ne
    rw [hrpow, MellinConvergent.comp_mul_left
      (f := fun u : ℝ ↦ (Real.foxH1110 (-ν) β 0 1 u : ℂ)) ha]
    have hw_eq : (z + (-(ν : ℂ) - 1)) / (-β : ℝ) = w := by dsimp [w]; push_cast; ring
    rw [hw_eq]
    exact hfox.1
  have hcongr := ofReal_wrightInvLaplace_eq_cpow_mul_foxH hβ0 hβ1 ha ν
  have hconv : MellinConvergent (fun t : ℝ ↦ (wrightInvLaplace ν β a t : ℂ)) z := by
    rw [MellinConvergent] at hconv0 ⊢
    refine hconv0.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have hct := hcongr ht
    dsimp only at hct
    simp only [smul_eq_mul, hct]
  refine ⟨hconv, ?_⟩
  have hm_eq : mellin (fun t : ℝ ↦ (wrightInvLaplace ν β a t : ℂ)) z =
      mellin (fun t : ℝ ↦ (t : ℂ) ^ (-(ν : ℂ) - 1) •
        (Real.foxH1110 (-ν) β 0 1 (a * t ^ (-β)) : ℂ)) z :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      have hct := hcongr ht
      dsimp only at hct
      simp only [smul_eq_mul, hct]
  rw [hm_eq, mellin_cpow_smul,
    mellin_comp_rpow (f := fun u : ℝ ↦ (Real.foxH1110 (-ν) β 0 1 (a * u) : ℂ)),
    mellin_comp_mul_left (f := fun u : ℝ ↦ (Real.foxH1110 (-ν) β 0 1 u : ℂ)) _ ha]
  have hw_eq : (z + (-(ν : ℂ) - 1)) / (-β : ℝ) = w := by dsimp [w]; push_cast; ring
  rw [hw_eq, hfox.2, abs_neg, abs_of_pos hβ0]
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.foxHKernel_apply,
    Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul]
  have hexp1 : -w = (z - (ν : ℂ) - 1) / (β : ℂ) := by dsimp [w]; field_simp
  have hexp3 : ((-ν : ℝ) : ℂ) + (β : ℂ) * w = 1 - z := by
    dsimp [w]; push_cast; field_simp; ring
  have hexp2 : w = ((ν : ℂ) + 1 - z) / (β : ℂ) := by dsimp [w]; field_simp; ring
  rw [hexp1, hexp3, hexp2]
  ring

/-- Exponential Laplace integrability on `(0, ∞)` of `t ↦ Real.wrightInvLaplace ν β a t` for
`0 < β < 1`, `a > 0`, and `s > 0`. -/
theorem integrableOn_exp_neg_mul_wrightInvLaplace {β a s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 0 < a) (ν : ℝ) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * wrightInvLaplace ν β a t) (Ioi 0) := by
  have h_union : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [h_union]
  refine IntegrableOn.union ?_ ?_
  · have hcont : Continuous (fun t : ℝ ↦ Real.exp (-s * t) * wrightInvLaplace ν β a t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_wrightInvLaplace hβ0 hβ1 ha ν)
    exact hcont.integrableOn_Ioc
  · obtain ⟨M, _, hbd⟩ := isBigO_wrightInvLaplace_atTop hβ0.le hβ1 ν a
    let k : ℕ := Nat.ceil (max 0 (-(ν + 1)))
    have hk_ge : -(ν + 1) ≤ (k : ℝ) :=
      (le_max_right 0 (-(ν + 1))).trans (Nat.le_ceil _)
    have hk_gt : (-1 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k)
    have hdom0 : IntegrableOn (fun t : ℝ ↦ M * (Real.exp (-(s * t)) * t ^ (k : ℝ))) (Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow_Ioi hk_gt hs).const_mul M
    have hdom : IntegrableOn (fun t : ℝ ↦ M * (Real.exp (-(s * t)) * t ^ (k : ℝ))) (Ioi 1) :=
      hdom0.mono_set (Ioi_subset_Ioi zero_le_one)
    refine hdom.mono' (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_wrightInvLaplace hβ0 hβ1 ha ν)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), show -s * t = -(s * t) by ring]
    calc Real.exp (-(s * t)) * |wrightInvLaplace ν β a t|
        ≤ Real.exp (-(s * t)) * (M * t ^ (-(ν + 1))) :=
          mul_le_mul_of_nonneg_left (hbd t ht.le) (Real.exp_pos _).le
      _ ≤ Real.exp (-(s * t)) * (M * t ^ (k : ℝ)) := by
          gcongr; exact ht.le
      _ = M * (Real.exp (-(s * t)) * t ^ (k : ℝ)) := by ring

private lemma hasMellin_cexp_neg {w : ℂ} (hw : 0 < w.re) :
    HasMellin (fun u : ℝ ↦ Complex.exp (-(u : ℂ))) w (Complex.Gamma w) := by
  have hconv : MellinConvergent (fun u : ℝ ↦ Complex.exp (-(u : ℂ))) w := by
    refine (Complex.GammaIntegral_convergent hw).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp [Complex.ofReal_exp, mul_comm]
  refine ⟨hconv, ?_⟩
  rw [Complex.Gamma_eq_integral hw, Complex.GammaIntegral, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp [Complex.ofReal_exp, mul_comm]

private lemma integral_exp_neg_mul_wrightInvLaplace_of_pos {β a s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 0 < a) {ν : ℝ} (hν : 0 < ν) (hs : 0 < s) :
    (∫ t : ℝ in Ioi 0, Real.exp (-s * t) * wrightInvLaplace ν β a t) =
      s ^ ν * Real.exp (-a * s ^ β) := by
  let F : ℝ → ℂ := fun u ↦ (∫ t : ℝ in Ioi 0, Real.exp (-u * t) * wrightInvLaplace ν β a t : ℝ)
  let G : ℝ → ℂ := fun u ↦ (u ^ ν * Real.exp (-a * u ^ β) : ℝ)
  have hGc : ContinuousOn G (Ioi 0) := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (ContinuousOn.rpow_const continuousOn_id fun _ hu ↦ Or.inl (ne_of_gt hu)).mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ hu ↦
          Or.inl (ne_of_gt hu))))
  have hFc : ContinuousOn F (Ioi 0) := by
    intro u₀ (hu₀ : 0 < u₀)
    have hhalf : 0 < u₀ / 2 := half_pos hu₀
    have hdom := (integrableOn_exp_neg_mul_wrightInvLaplace hβ0 hβ1 ha ν hhalf).norm
    have hcont_at : ContinuousAt (fun u : ℝ ↦
        ∫ t : ℝ in Ioi 0, Real.exp (-u * t) * wrightInvLaplace ν β a t) u₀ := by
      refine continuousAt_of_dominated (bound := fun t : ℝ ↦
          ‖Real.exp (-(u₀ / 2) * t) * wrightInvLaplace ν β a t‖) ?_ ?_ hdom ?_
      · filter_upwards [Ioi_mem_nhds (by linarith : u₀ / 2 < u₀)] with u _
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_wrightInvLaplace hβ0 hβ1 ha ν)).aestronglyMeasurable
      · filter_upwards [Ioi_mem_nhds (by linarith : u₀ / 2 < u₀)] with u (hu : u₀ / 2 < u)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        gcongr
      · exact Eventually.of_forall fun t ↦
          (((continuous_id.neg.mul continuous_const).rexp.mul continuous_const).continuousAt)
    exact (Complex.continuous_ofReal.continuousAt.comp hcont_at).continuousWithinAt
  have hG_mellin : ∀ y : ℝ, HasMellin G ((1 / 2 : ℝ) + (y : ℂ) * Complex.I)
      ((a : ℂ) ^ (-(((1 / 2 : ℝ) + (y : ℂ) * Complex.I + (ν : ℂ)) / (β : ℂ))) / (β : ℂ) *
        Complex.Gamma (((1 / 2 : ℝ) + (y : ℂ) * Complex.I + (ν : ℂ)) / (β : ℂ))) := by
    intro y
    let w : ℂ := (1 / 2 : ℝ) + (y : ℂ) * Complex.I
    have hw_re : 0 < (w + (ν : ℂ)).re := by dsimp [w]; simp; linarith
    have hexp := hasMellin_cexp_neg (w := (w + (ν : ℂ)) / (β : ℂ)) (by
      rw [Complex.div_ofReal_re]; exact div_pos hw_re hβ0)
    have hcongr_G : EqOn G (fun u : ℝ ↦ (u : ℂ) ^ (ν : ℂ) *
        Complex.exp (-((a * u ^ β : ℝ) : ℂ))) (Ioi 0) := by
      intro u (hu : 0 < u)
      dsimp [G]
      rw [show -a * u ^ β = -(a * u ^ β) by ring, Complex.ofReal_mul,
        Complex.ofReal_cpow hu.le, Complex.ofReal_exp, Complex.ofReal_neg]
    have hconvG : MellinConvergent G w := by
      have h1 : MellinConvergent (fun u : ℝ ↦ (u : ℂ) ^ (ν : ℂ) •
          Complex.exp (-((a * u ^ β : ℝ) : ℂ))) w := by
        rw [MellinConvergent.cpow_smul]
        rw [MellinConvergent.comp_rpow (f := fun v : ℝ ↦ Complex.exp (-((a * v : ℝ) : ℂ))) hβ0.ne']
        have h0 : MellinConvergent (fun v : ℝ ↦ Complex.exp (-((a * v : ℝ) : ℂ)))
            ((w + (ν : ℂ)) / (β : ℝ)) := by
          rw [MellinConvergent.comp_mul_left (f := fun u : ℝ ↦ Complex.exp (-(u : ℂ))) ha]
          exact hexp.1
        exact h0
      rw [MellinConvergent] at h1 ⊢
      refine h1.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
      have hcu := hcongr_G hu
      dsimp only at hcu
      simp only [smul_eq_mul, hcu]
    refine ⟨hconvG, ?_⟩
    have hm_G : mellin G w = mellin (fun u : ℝ ↦ (u : ℂ) ^ (ν : ℂ) •
        Complex.exp (-((a * u ^ β : ℝ) : ℂ))) w :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        have hcu := hcongr_G hu
        dsimp only at hcu
        simp only [smul_eq_mul, hcu]
    rw [hm_G, mellin_cpow_smul,
      mellin_comp_rpow (f := fun v : ℝ ↦ Complex.exp (-((a * v : ℝ) : ℂ))),
      mellin_comp_mul_left (f := fun v : ℝ ↦ Complex.exp (-(v : ℂ))) _ ha,
      hexp.2, abs_of_pos hβ0]
    simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_inv]
    dsimp [w]
    ring
  have hF_mellin : ∀ y : ℝ, HasMellin F ((1 / 2 : ℝ) + (y : ℂ) * Complex.I)
      ((a : ℂ) ^ (-(((1 / 2 : ℝ) + (y : ℂ) * Complex.I + (ν : ℂ)) / (β : ℂ))) / (β : ℂ) *
        Complex.Gamma (((1 / 2 : ℝ) + (y : ℂ) * Complex.I + (ν : ℂ)) / (β : ℂ))) := by
    intro y
    let w : ℂ := (1 / 2 : ℝ) + (y : ℂ) * Complex.I
    have hw_re : w.re = 1 / 2 := by dsimp [w]; simp
    have h1w_re : (1 - w).re < ν + 1 := by rw [Complex.sub_re, Complex.one_re, hw_re]; linarith
    have hm_f := hasMellin_wrightInvLaplace hβ0 hβ1 ha ν h1w_re
    let H : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) ^ (w - 1) *
      ((Real.exp (-p.1 * p.2) * wrightInvLaplace ν β a p.2 : ℝ) : ℂ)
    have hH_meas : AEStronglyMeasurable H ((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioi (0 : ℝ)))) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (w - 1))
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := fun p hp ↦
        ((Complex.continuousAt_ofReal_cpow_const p.1 (w - 1)
          (Or.inr (ne_of_gt hp.1))).comp continuousAt_fst).continuousWithinAt
      have h2 : Continuous (fun p : ℝ × ℝ ↦
          ((Real.exp (-p.1 * p.2) * wrightInvLaplace ν β a p.2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((Real.continuous_exp.comp (continuous_fst.neg.mul continuous_snd)).mul
            ((continuous_wrightInvLaplace hβ0 hβ1 ha ν).comp continuous_snd))
      have hprod_meas : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
        measurableSet_Ioi.prod measurableSet_Ioi
      have hmeas_on : AEStronglyMeasurable H (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :=
        (h1.mul h2.continuousOn).aestronglyMeasurable hprod_meas
      rw [Measure.prod_restrict]
      exact hmeas_on
    have hH_int : Integrable H ((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [integrable_prod_iff' hH_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have h_s : IntegrableOn (fun u : ℝ ↦ |wrightInvLaplace ν β a t| *
            (Real.exp (-(t * u)) * u ^ (-(1 / 2 : ℝ)))) (Ioi 0) :=
          (integrableOn_exp_neg_mul_rpow_Ioi
            (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)) ht).const_mul |wrightInvLaplace ν β a t|
        have h_u_meas : AEStronglyMeasurable (fun u : ℝ ↦ H (u, t)) (volume.restrict (Ioi 0)) := by
          have h1u : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (w - 1)) (Ioi 0) := fun u hu ↦
            (Complex.continuousAt_ofReal_cpow_const u (w - 1)
              (Or.inr (ne_of_gt hu))).continuousWithinAt
          have h2u : Continuous (fun u : ℝ ↦
              ((Real.exp (-u * t) * wrightInvLaplace ν β a t : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp
              ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul
                continuous_const)
          exact (h1u.mul h2u.continuousOn).aestronglyMeasurable measurableSet_Ioi
        refine h_s.mono' h_u_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        dsimp [H]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re, Complex.one_re,
          hw_re, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_eq : -u * t = -(t * u) := by ring
        have hexp_sub : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
        rw [hexp_eq, hexp_sub]
        exact le_of_eq (by ring)
      · have ht_int : IntegrableOn (fun t : ℝ ↦ (Real.Gamma (1 / 2) * |wrightInvLaplace ν β a t|) *
            t ^ (-(1 / 2 : ℝ))) (Ioi 0) := by
          have hm1 : IntegrableOn (fun t : ℝ ↦ ‖(t : ℂ) ^ (1 - w - 1) •
              (wrightInvLaplace ν β a t : ℂ)‖) (Ioi 0) := hm_f.1.norm
          have hm2 : IntegrableOn (fun t : ℝ ↦ Real.Gamma (1 / 2) *
              ‖(t : ℂ) ^ (1 - w - 1) • (wrightInvLaplace ν β a t : ℂ)‖) (Ioi 0) :=
            hm1.const_mul (Real.Gamma (1 / 2))
          refine hm2.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
          simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
            Complex.sub_re, Complex.one_re, hw_re, Complex.norm_real, Real.norm_eq_abs]
          have hexp_sub : 1 - (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
          rw [hexp_sub]; ring
        refine ht_int.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
        dsimp only
        have h_inner : (∫ u : ℝ in Ioi 0, ‖H (u, t)‖) =
            |wrightInvLaplace ν β a t| * (Real.Gamma (1 / 2) / t ^ (1 / 2 : ℝ)) := by
          have hcongr_u : EqOn (fun u : ℝ ↦ ‖H (u, t)‖)
              (fun u : ℝ ↦ |wrightInvLaplace ν β a t| *
                (Real.exp (-(t * u)) * u ^ (-(1 / 2 : ℝ)))) (Ioi 0) := by
            intro u (hu : 0 < u)
            dsimp [H]
            rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re, Complex.one_re,
              hw_re, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hexp_eq : -u * t = -(t * u) := by ring
            have hexp_sub : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
            rw [hexp_eq, hexp_sub]; ring
          rw [setIntegral_congr_fun measurableSet_Ioi hcongr_u, integral_const_mul,
            integral_exp_neg_mul_rpow_Ioi (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)) ht]
          have hGhalf : Real.Gamma (-(1 / 2 : ℝ) + 1) = Real.Gamma (1 / 2) := by congr 1; norm_num
          have hpow : t ^ (-(1 / 2 : ℝ) + 1) = t ^ (1 / 2 : ℝ) := by congr 1; norm_num
          rw [hGhalf, hpow]
        rw [h_inner, Real.rpow_neg ht.le, div_eq_mul_inv]; ring
    have hconvF : MellinConvergent F w := by
      rw [MellinConvergent]
      have h_fst : IntegrableOn (fun u : ℝ ↦ ∫ t : ℝ in Ioi 0, H (u, t)) (Ioi 0) :=
        hH_int.integral_prod_left
      refine h_fst.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      dsimp [F, H]
      change (∫ t : ℝ in Ioi 0, (u : ℂ) ^ (w - 1) *
          (Real.exp (-u * t) * wrightInvLaplace ν β a t : ℝ)) =
        (u : ℂ) ^ (w - 1) * Complex.ofRealCLM
          (∫ t : ℝ in Ioi 0, Real.exp (-u * t) * wrightInvLaplace ν β a t)
      rw [← Complex.ofRealCLM.integral_comp_comm
          (integrableOn_exp_neg_mul_wrightInvLaplace hβ0 hβ1 ha ν hu),
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp [Complex.ofRealCLM_apply]
    refine ⟨hconvF, ?_⟩
    have h_fub1 : mellin F w = ∫ p : ℝ × ℝ, H p ∂((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [MeasureTheory.integral_prod H hH_int, mellin]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      dsimp [F, H]
      change (u : ℂ) ^ (w - 1) * Complex.ofRealCLM
          (∫ t : ℝ in Ioi 0, Real.exp (-u * t) * wrightInvLaplace ν β a t) =
        ∫ t : ℝ in Ioi 0, (u : ℂ) ^ (w - 1) *
          (Real.exp (-u * t) * wrightInvLaplace ν β a t : ℝ)
      rw [← Complex.ofRealCLM.integral_comp_comm
          (integrableOn_exp_neg_mul_wrightInvLaplace hβ0 hβ1 ha ν hu),
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp [Complex.ofRealCLM_apply]
    have h_fub2 : (∫ p : ℝ × ℝ, H p ∂((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioi (0 : ℝ))))) =
        Complex.Gamma w * mellin (fun t : ℝ ↦ (wrightInvLaplace ν β a t : ℂ)) (1 - w) := by
      rw [MeasureTheory.integral_prod_symm H hH_int, mellin, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have h_inner_c : (∫ u : ℝ in Ioi 0, H (u, t)) =
          (wrightInvLaplace ν β a t : ℂ) * (Complex.Gamma w * (t : ℂ) ^ (-w)) := by
        have hcongr_u : EqOn (fun u : ℝ ↦ H (u, t))
            (fun u : ℝ ↦ (wrightInvLaplace ν β a t : ℂ) *
              (Complex.exp (-(t : ℂ) * (u : ℂ)) * (u : ℂ) ^ (w - 1))) (Ioi 0) := by
          intro u _
          dsimp [H]
          rw [Complex.ofReal_mul, Complex.ofReal_exp]
          have hexp_eq : ((-u * t : ℝ) : ℂ) = -(t : ℂ) * (u : ℂ) := by push_cast; ring
          rw [hexp_eq]; ring
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr_u, integral_const_mul,
          Complex.integral_cexp_neg_mul_cpow_Ioi (by rw [hw_re]; norm_num)
            (by simp only [Complex.ofReal_re]; exact ht)]
      rw [h_inner_c, smul_eq_mul]
      have hexp_w : (1 - w) - 1 = -w := by ring
      rw [hexp_w]; ring
    rw [h_fub1, h_fub2, hm_f.2]
    have hΓw : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [hw_re]; norm_num)
    have h1w_sub : 1 - (1 - w) = w := by ring
    rw [h1w_sub]
    have hexp1 : (1 - w - (ν : ℂ) - 1) / (β : ℂ) = -(w + (ν : ℂ)) / (β : ℂ) := by ring
    have hexp2 : ((ν : ℂ) + 1 - (1 - w)) / (β : ℂ) = (w + (ν : ℂ)) / (β : ℂ) := by ring
    rw [hexp1, hexp2]
    field_simp [hΓw]
    dsimp [w]
  have heqOn := MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq (σ := 1 / 2)
    (by simpa using (hF_mellin 0).1) (by simpa using (hG_mellin 0).1) hFc hGc
    (fun y ↦ by rw [(hF_mellin y).2, (hG_mellin y).2])
  exact Complex.ofReal_injective (heqOn hs)

private lemma integral_exp_neg_mul_wrightInvLaplace_succ {β a s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 0 < a) (ν : ℝ) (hs : 0 < s) :
    (∫ t : ℝ in Ioi 0, Real.exp (-s * t) * wrightInvLaplace (ν + 1) β a t) =
      s * ∫ t : ℝ in Ioi 0, Real.exp (-s * t) * wrightInvLaplace ν β a t := by
  have hu : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ Real.exp (-s * x)) (-s * Real.exp (-s * t)) t := fun t _ ↦ by
    have h1 := ((hasDerivAt_id t).const_mul (-s)).exp
    simp only [id_eq, mul_one] at h1
    refine h1.congr_deriv ?_
    ring
  have hv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (wrightInvLaplace ν β a) (wrightInvLaplace (ν + 1) β a t) t :=
    fun t ht ↦ hasDerivAt_wrightInvLaplace_t hβ1 ν a ht
  have huv' : IntegrableOn ((fun x : ℝ ↦ Real.exp (-s * x)) * wrightInvLaplace (ν + 1) β a)
      (Ioi 0) :=
    integrableOn_exp_neg_mul_wrightInvLaplace hβ0 hβ1 ha (ν + 1) hs
  have hv_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * wrightInvLaplace ν β a t) (Ioi 0) :=
    integrableOn_exp_neg_mul_wrightInvLaplace hβ0 hβ1 ha ν hs
  have hu'v : IntegrableOn ((fun x : ℝ ↦ -s * Real.exp (-s * x)) * wrightInvLaplace ν β a)
      (Ioi 0) := by
    have hmul : IntegrableOn (fun t : ℝ ↦ -s * (Real.exp (-s * t) * wrightInvLaplace ν β a t))
        (Ioi 0) := hv_int.const_mul (-s)
    refine hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp [Pi.mul_apply]; ring
  have hlim0 :
      Tendsto ((fun x : ℝ ↦ Real.exp (-s * x)) * wrightInvLaplace ν β a) (𝓝[>] 0) (𝓝 0) := by
    have he : Tendsto (fun x : ℝ ↦ Real.exp (-s * x)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun x : ℝ ↦ Real.exp (-s * x)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      simpa using (hc.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto
    simpa [Pi.mul_def] using he.mul (tendsto_wrightInvLaplace_nhdsGT_zero hβ0 hβ1 ha ν)
  have hlim_top : Tendsto ((fun x : ℝ ↦ Real.exp (-s * x)) * wrightInvLaplace ν β a) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (fun t ht ↦ (hu t ht).mul (hv t ht)) (hu'v.add huv') hv_int
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hlim0 hlim_top
  simp only [sub_zero, zero_sub] at hibp
  rw [hibp]
  have hcongr : (∫ t : ℝ in Ioi 0, (-s * Real.exp (-s * t)) * wrightInvLaplace ν β a t) =
      -s * ∫ t : ℝ in Ioi 0, Real.exp (-s * t) * wrightInvLaplace ν β a t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hcongr]
  ring

/-- Unilateral Laplace transform of `Real.wrightInvLaplace`:
$\int_0^\infty \mathrm{e}^{-s t} f_{\nu, \beta}(t; a)\,\mathrm{d}t = s^\nu \mathrm{e}^{-a s^\beta}$
for all $0 < \beta < 1$, $a > 0$, $\nu \in \mathbb{R}$, and $s > 0$. -/
theorem integral_exp_neg_mul_wrightInvLaplace {β a s : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 0 < a) (ν : ℝ) (hs : 0 < s) :
    (∫ t : ℝ in Ioi 0, Real.exp (-s * t) * wrightInvLaplace ν β a t) =
      s ^ ν * Real.exp (-a * s ^ β) := by
  suffices h : ∀ (n : ℕ) (μ : ℝ), 0 < μ + (n : ℝ) →
      (∫ t : ℝ in Ioi 0, Real.exp (-s * t) * wrightInvLaplace μ β a t) =
        s ^ μ * Real.exp (-a * s ^ β) by
    obtain ⟨n, hn⟩ := exists_nat_gt (-ν)
    exact h n ν (by linarith)
  intro n
  induction n with
  | zero =>
    intro μ hμ
    simp only [Nat.cast_zero, add_zero] at hμ
    exact integral_exp_neg_mul_wrightInvLaplace_of_pos hβ0 hβ1 ha hμ hs
  | succ n ih =>
    intro μ hμ
    have hμ1 : 0 < (μ + 1) + (n : ℝ) := by push_cast at hμ ⊢; linarith
    have hstep := integral_exp_neg_mul_wrightInvLaplace_succ hβ0 hβ1 ha μ hs
    rw [ih (μ + 1) hμ1] at hstep
    have hpow : s ^ (μ + 1) = s * s ^ μ := by
      rw [Real.rpow_add hs, Real.rpow_one]; ring
    rw [hpow, mul_assoc] at hstep
    exact mul_left_cancel₀ hs.ne' hstep.symm

/-! ### Order-`1/2` Closed Forms, `erfc` Laplace Transforms, Fractional Calculus, and Heavy Tails -/

/-- Closed form $f_{-1/2, 1/2}(t; a) = (\pi t)^{-1/2} \mathrm{e}^{-a^2 / (4t)}$ for $t > 0$. -/
theorem wrightInvLaplace_neg_half_half (a : ℝ) {t : ℝ} (ht : 0 < t) :
    wrightInvLaplace (-1 / 2) (1 / 2) a t =
      (1 / Real.sqrt (Real.pi * t)) * Real.exp (-a ^ 2 / (4 * t)) := by
  rw [wrightInvLaplace_of_pos (-1 / 2) (1 / 2) a ht]
  have hm : Real.wright (-(1 / 2)) (-(-1 / 2 : ℝ)) (-a * t ^ (-(1 / 2 : ℝ))) =
      Real.mainardi (1 / 2) (a * t ^ (-(1 / 2 : ℝ))) := by
    rw [Real.mainardi_def, neg_mul]
    congr 1; norm_num
  rw [hm, Real.mainardi_one_half]
  have hpow_half : t ^ (-(-1 / 2 + 1 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [show -(-1 / 2 + 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht.le,
      ← Real.sqrt_eq_rpow]
  have harg : -(a * t ^ (-(1 / 2 : ℝ))) ^ 2 / 4 = -a ^ 2 / (4 * t) := by
    rw [mul_pow, ← Real.rpow_natCast (t ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul ht.le]
    norm_num
    rw [Real.rpow_neg_one]
    field_simp
  rw [hpow_half, harg, Real.sqrt_mul Real.pi_pos.le t, one_div, mul_inv,
    mul_comm (Real.sqrt Real.pi)⁻¹]
  ring

/-- Closed form $f_{0, 1/2}(t; a) = \frac{a}{2 \sqrt{\pi} t^{3/2}} \mathrm{e}^{-a^2 / (4t)}$
for $t > 0$. -/
theorem wrightInvLaplace_zero_half (a : ℝ) {t : ℝ} (ht : 0 < t) :
    wrightInvLaplace 0 (1 / 2) a t =
      a / (2 * Real.sqrt Real.pi * t ^ (3 / 2 : ℝ)) * Real.exp (-a ^ 2 / (4 * t)) := by
  rw [wrightInvLaplace_of_pos 0 (1 / 2) a ht, neg_zero]
  have hw : Real.wright (-(1 / 2)) 0 (-a * t ^ (-(1 / 2 : ℝ))) =
      (1 / 2) * (a * t ^ (-(1 / 2 : ℝ))) * Real.mainardi (1 / 2) (a * t ^ (-(1 / 2 : ℝ))) := by
    simpa [neg_mul] using
      Real.wright_neg_zero_eq_mul_mainardi (β := 1 / 2) (by norm_num) (a * t ^ (-(1 / 2 : ℝ)))
  rw [hw, Real.mainardi_one_half]
  have hpow1 : t ^ (-(0 + 1 : ℝ)) = t⁻¹ := by
    rw [show -(0 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hpow32 : t ^ (3 / 2 : ℝ) = t * t ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one]
  have harg : -(a * t ^ (-(1 / 2 : ℝ))) ^ 2 / 4 = -a ^ 2 / (4 * t) := by
    rw [mul_pow, ← Real.rpow_natCast (t ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul ht.le]
    norm_num
    rw [Real.rpow_neg_one]
    field_simp
  rw [hpow1, hpow32, harg, Real.rpow_neg ht.le]
  field_simp

/-- Closed form $f_{-1, 1/2}(t; a) = \mathrm{erfc}\bigl(a / (2\sqrt{t})\bigr)$ for $a > 0$ and
$t > 0$. -/
theorem wrightInvLaplace_neg_one_half {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    wrightInvLaplace (-1) (1 / 2) a t = TauCeti.Real.erfc (a / (2 * Real.sqrt t)) := by
  let h : ℝ → ℝ := fun u ↦ if 0 < u then
    wrightInvLaplace (-1) (1 / 2) a u - TauCeti.Real.erfc (a / (2 * Real.sqrt u)) else 0
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt h 0 u := by
    intro u (hu : 0 < u)
    have hev : h =ᶠ[𝓝 u] fun x ↦ wrightInvLaplace (-1) (1 / 2) a x -
        TauCeti.Real.erfc (a / (2 * Real.sqrt x)) := by
      filter_upwards [Ioi_mem_nhds hu] with x (hx : 0 < x)
      simp [h, hx]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have h1 := hasDerivAt_wrightInvLaplace_t (by norm_num : (1 / 2 : ℝ) < 1) (-1) a hu
    rw [show (-1 : ℝ) + 1 = 0 by norm_num] at h1
    have hinv : HasDerivAt (fun x : ℝ ↦ (a / 2) * (Real.sqrt x)⁻¹)
        ((a / 2) * (-((1 / (2 * Real.sqrt u)) / (Real.sqrt u) ^ 2))) u :=
      (((Real.hasDerivAt_sqrt hu.ne').inv (Real.sqrt_pos.mpr hu).ne').const_mul (a / 2)).congr_deriv
        (by ring)
    have hquot : HasDerivAt (fun x : ℝ ↦ a / (2 * Real.sqrt x))
        ((a / 2) * (-((1 / (2 * Real.sqrt u)) / (Real.sqrt u) ^ 2))) u := by
      refine hinv.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      ring
    have h2 := (TauCeti.Real.hasDerivAt_erfc (a / (2 * Real.sqrt u))).comp u hquot
    refine (h1.sub h2).congr_deriv ?_
    rw [wrightInvLaplace_zero_half a hu]
    have harg : -(a / (2 * Real.sqrt u)) ^ 2 = -a ^ 2 / (4 * u) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hu.le]; ring
    have hpow32 : u ^ (3 / 2 : ℝ) = u * Real.sqrt u := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hu, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [harg, hpow32, Real.sq_sqrt hu.le]
    have hsqrt_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hu.ne', hsqrt_ne, hpi_ne]
    ring
  have hlim : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_wrightInvLaplace_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) ha (-1)
    have harg_lim : Tendsto (fun u : ℝ ↦ a / (2 * Real.sqrt u)) (𝓝[>] 0) atTop := by
      have hs0 : Tendsto (fun u : ℝ ↦ 2 * Real.sqrt u) (𝓝[>] 0) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦
          mul_pos two_pos (Real.sqrt_pos.mpr hu)⟩
        simpa using ((Real.continuous_sqrt.continuousWithinAt (x := (0 : ℝ))
          (s := Ioi 0)).tendsto.const_mul 2)
      have hinv_lim := Tendsto.const_mul_atTop ha (tendsto_inv_nhdsGT_zero.comp hs0)
      refine hinv_lim.congr fun u ↦ ?_
      dsimp only [Function.comp_apply]
      ring
    have h2 := TauCeti.Real.tendsto_erfc_atTop.comp harg_lim
    refine ((h1.sub h2).congr' ?_).trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    simp [h, hu]
  have hcont_Ici : ContinuousOn h (Ici 0) := by
    intro u (hu : 0 ≤ u)
    rcases eq_or_lt_of_le hu with rfl | hpos
    · have h_union : Ici (0 : ℝ) = {0} ∪ Ioi 0 := by
        ext x; simp [le_iff_eq_or_lt, eq_comm]
      rw [h_union]
      refine continuousWithinAt_singleton.union ?_
      rw [ContinuousWithinAt, show h 0 = 0 by simp [h]]
      exact hlim
    · exact ((hderiv u hpos).continuousAt).continuousWithinAt
  have hdiff_int : DifferentiableOn ℝ h (interior (Ici 0)) := by
    rw [interior_Ici]
    exact fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont_Ici hdiff_int fun u hu ↦ by
    rw [interior_Ici] at hu
    rw [(hderiv u hu).deriv]
  have hanti := antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont_Ici hdiff_int fun u hu ↦ by
    rw [interior_Ici] at hu
    rw [(hderiv u hu).deriv]
  have h0 : h 0 = 0 := by simp [h]
  have hle : h t ≤ 0 := by simpa [h0] using hanti (le_refl 0) ht.le ht.le
  have hge : 0 ≤ h t := by simpa [h0] using hmono (le_refl 0) ht.le ht.le
  have hht : h t = 0 := le_antisymm hle hge
  simp only [h, ht, ↓reduceIte] at hht
  exact sub_eq_zero.mp hht

/-- Unilateral Laplace transform of $\mathrm{erfc}\bigl(a / (2\sqrt{t})\bigr)$:
$\int_0^\infty \mathrm{e}^{-s t} \mathrm{erfc}\bigl(a / (2\sqrt{t})\bigr)\,\mathrm{d}t =
\mathrm{e}^{-a \sqrt{s}} / s$ for $a \ge 0$ and $s > 0$. -/
theorem integral_exp_neg_mul_erfc_div_sqrt {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    (∫ t : ℝ in Ioi 0, Real.exp (-s * t) * TauCeti.Real.erfc (a / (2 * Real.sqrt t))) =
      Real.exp (-a * Real.sqrt s) / s := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_div, TauCeti.Real.erfc_zero, mul_one, neg_zero]
    have h := integral_exp_neg_mul_rpow_Ioi (by norm_num : (-1 : ℝ) < 0) hs
    simp only [zero_add, Real.rpow_one, Real.Gamma_one, Real.rpow_zero] at h
    rw [zero_mul, Real.exp_zero]
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans h
    rw [show -s * t = -(s * t) by ring, mul_one]
  · have hcongr : EqOn (fun t : ℝ ↦ Real.exp (-s * t) * TauCeti.Real.erfc (a / (2 * Real.sqrt t)))
        (fun t : ℝ ↦ Real.exp (-s * t) * wrightInvLaplace (-1) (1 / 2) a t) (Ioi 0) :=
      fun t ht ↦ by dsimp only; rw [wrightInvLaplace_neg_one_half ha_pos ht]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_exp_neg_mul_wrightInvLaplace (by norm_num) (by norm_num) ha_pos (-1) hs,
      Real.rpow_neg_one, Real.sqrt_eq_rpow]
    ring

private lemma exp_sq_mul_erfc_le_one {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (u ^ 2) * TauCeti.Real.erfc u ≤ 1 := by
  let F : ℝ → ℝ := fun v ↦ Real.exp (u ^ 2) * TauCeti.Real.erfc (u + v) -
    Real.exp (-2 * u * v) * TauCeti.Real.erfc v
  have hderiv : ∀ v : ℝ,
      HasDerivAt F (2 * u * Real.exp (-2 * u * v) * TauCeti.Real.erfc v) v := by
    intro v
    have h1 := ((TauCeti.Real.hasDerivAt_erfc (u + v)).comp v
      ((hasDerivAt_id v).const_add u)).const_mul (Real.exp (u ^ 2))
    have h2e :
        HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * u * x)) (-2 * u * Real.exp (-2 * u * v)) v := by
      have h' := ((hasDerivAt_id v).const_mul (-2 * u)).exp
      simp only [id_eq, mul_one] at h'
      refine h'.congr_deriv ?_
      ring
    have h2 := h2e.mul (TauCeti.Real.hasDerivAt_erfc v)
    refine (h1.sub h2).congr_deriv ?_
    have hexp : Real.exp (u ^ 2) * Real.exp (-(u + v) ^ 2) =
        Real.exp (-2 * u * v) * Real.exp (-v ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc Real.exp (u ^ 2) * (-(2 / Real.sqrt Real.pi * Real.exp (-(u + v) ^ 2)) * 1) -
          (-2 * u * Real.exp (-2 * u * v) * TauCeti.Real.erfc v +
            Real.exp (-2 * u * v) * -(2 / Real.sqrt Real.pi * Real.exp (-v ^ 2)))
        = 2 * u * Real.exp (-2 * u * v) * TauCeti.Real.erfc v -
            (2 / Real.sqrt Real.pi) * (Real.exp (u ^ 2) * Real.exp (-(u + v) ^ 2) -
              Real.exp (-2 * u * v) * Real.exp (-v ^ 2)) := by ring
      _ = 2 * u * Real.exp (-2 * u * v) * TauCeti.Real.erfc v := by
          rw [hexp, sub_self, mul_zero, sub_zero]
  have hmono : Monotone F :=
      monotone_of_deriv_nonneg (fun v ↦ (hderiv v).differentiableAt) fun v ↦ by
    rw [(hderiv v).deriv]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (TauCeti.Real.erfc_pos v).le
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ ↦ Real.exp (u ^ 2) * TauCeti.Real.erfc (u + v)) atTop (𝓝 0) := by
      have h_add : Tendsto (fun v : ℝ ↦ u + v) atTop atTop :=
        tendsto_atTop_add_const_left atTop u tendsto_id
      simpa using (TauCeti.Real.tendsto_erfc_atTop.comp h_add).const_mul (Real.exp (u ^ 2))
    have h2 : Tendsto (fun v : ℝ ↦ Real.exp (-2 * u * v) * TauCeti.Real.erfc v) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds TauCeti.Real.tendsto_erfc_atTop ?_ ?_)
      · exact Eventually.of_forall fun _ ↦ norm_nonneg _
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (TauCeti.Real.erfc_pos v)]
        have hexp_le : Real.exp (-2 * u * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        nlinarith [TauCeti.Real.erfc_pos v]
    simpa [F] using h1.sub h2
  have hF0 : F 0 ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono fun v hv ↦ hmono hv)
  have hF0_eq : F 0 = Real.exp (u ^ 2) * TauCeti.Real.erfc u - 1 := by
    simp [F, TauCeti.Real.erfc_zero]
  linarith

/-- Unilateral Laplace transform of $\mathrm{e}^{a^2 t}\mathrm{erfc}(a\sqrt{t})$:
$\int_0^\infty \mathrm{e}^{-s t} \mathrm{e}^{a^2 t}\mathrm{erfc}(a\sqrt{t})\,\mathrm{d}t =
\frac{1}{\sqrt{s}(\sqrt{s} + a)}$ for $a \ge 0$ and $s > 0$. -/
theorem integral_exp_neg_mul_exp_mul_erfc_sqrt {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) :
    (∫ t : ℝ in Ioi 0, Real.exp (-s * t) *
      (Real.exp (a ^ 2 * t) * TauCeti.Real.erfc (a * Real.sqrt t))) =
      1 / (Real.sqrt s * (Real.sqrt s + a)) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (a ^ 2 * t) * TauCeti.Real.erfc (a * Real.sqrt t)
  have hg_bounds : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t ∧ g t ≤ 1 := by
    intro t ht
    refine ⟨mul_nonneg (Real.exp_pos _).le (TauCeti.Real.erfc_pos _).le, ?_⟩
    dsimp [g]
    have hsq : (a * Real.sqrt t) ^ 2 = a ^ 2 * t := by rw [mul_pow, Real.sq_sqrt ht]
    rw [← hsq]
    exact exp_sq_mul_erfc_le_one (mul_nonneg ha (Real.sqrt_nonneg t))
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (TauCeti.Real.continuous_erfc.comp (continuous_const.mul Real.continuous_sqrt))
  have hint_g : ∀ u > 0, IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * g t) (Ioi 0) := by
    intro u hu
    have hdom : IntegrableOn (fun t : ℝ ↦ Real.exp (-(u * t)) * t ^ (0 : ℝ)) (Ioi 0) :=
      integrableOn_exp_neg_mul_rpow_Ioi (by norm_num) hu
    refine hdom.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      hg_cont).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hg_bounds t ht.le).1,
      Real.rpow_zero, mul_one, show -u * t = -(u * t) by ring]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (hg_bounds t ht.le).2
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hg0 : g = fun _ ↦ 1 := by ext t; simp [g, TauCeti.Real.erfc_zero]
    rw [show (fun t : ℝ ↦ Real.exp (-s * t) * (Real.exp (0 ^ 2 * t) *
        TauCeti.Real.erfc (0 * Real.sqrt t))) = fun t : ℝ ↦ Real.exp (-s * t) * g t by rfl, hg0]
    have h := integral_exp_neg_mul_rpow_Ioi (by norm_num : (-1 : ℝ) < 0) hs
    simp only [zero_add, Real.rpow_one, Real.Gamma_one] at h
    have h_eq : (∫ t : ℝ in Ioi 0, Real.exp (-s * t) * (1 : ℝ)) = 1 / s :=
      (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [show -s * t = -(s * t) by ring, Real.rpow_zero]).trans h
    rw [h_eq, add_zero, Real.mul_self_sqrt hs.le]
  · have h_sqrt_int : ∀ u > 0, (∫ t : ℝ in Ioi 0, Real.exp (-u * t) *
        (1 / Real.sqrt (Real.pi * t))) = 1 / Real.sqrt u := by
      intro u hu
      have h := integral_exp_neg_mul_rpow_Ioi (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)) hu
      rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h
      have hcongr : EqOn (fun t : ℝ ↦ Real.exp (-u * t) * (1 / Real.sqrt (Real.pi * t)))
          (fun t : ℝ ↦ (Real.sqrt Real.pi)⁻¹ *
            (Real.exp (-(u * t)) * t ^ (-(1 / 2 : ℝ)))) (Ioi 0) := by
        intro t (ht : 0 < t)
        dsimp only
        rw [Real.sqrt_mul Real.pi_pos.le t, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, one_div,
          mul_inv, show -u * t = -(u * t) by ring]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, h,
        ← Real.sqrt_eq_rpow]
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi_ne]
    have hg_deriv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt g (a ^ 2 * g t - a / Real.sqrt (Real.pi * t)) t := by
      intro t (ht : 0 < t)
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (a ^ 2 * x)) (a ^ 2 * Real.exp (a ^ 2 * t)) t := by
        have h' := ((hasDerivAt_id t).const_mul (a ^ 2)).exp
        simp only [id_eq, mul_one] at h'
        refine h'.congr_deriv ?_
        ring
      have h2 : HasDerivAt (fun x : ℝ ↦ TauCeti.Real.erfc (a * Real.sqrt x))
          (-(2 / Real.sqrt Real.pi * Real.exp (-(a * Real.sqrt t) ^ 2)) *
            (a * (1 / (2 * Real.sqrt t)))) t :=
        (TauCeti.Real.hasDerivAt_erfc (a * Real.sqrt t)).comp t
          (((hasDerivAt_id t).sqrt ht.ne').const_mul a)
      refine (h1.mul h2).congr_deriv ?_
      dsimp [g]
      have hexp : Real.exp (a ^ 2 * t) * Real.exp (-(a * Real.sqrt t) ^ 2) = 1 := by
        rw [mul_pow, Real.sq_sqrt ht.le, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [Real.sqrt_mul Real.pi_pos.le t]
      have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      calc a ^ 2 * Real.exp (a ^ 2 * t) * TauCeti.Real.erfc (a * Real.sqrt t) +
            Real.exp (a ^ 2 * t) * (-(2 / Real.sqrt Real.pi * Real.exp (-(a * Real.sqrt t) ^ 2)) *
              (a * (1 / (2 * Real.sqrt t))))
          = a ^ 2 * (Real.exp (a ^ 2 * t) * TauCeti.Real.erfc (a * Real.sqrt t)) -
              (Real.exp (a ^ 2 * t) * Real.exp (-(a * Real.sqrt t) ^ 2)) *
                (2 / Real.sqrt Real.pi * (a * (1 / (2 * Real.sqrt t)))) := by ring
        _ = a ^ 2 * (Real.exp (a ^ 2 * t) * TauCeti.Real.erfc (a * Real.sqrt t)) -
              a / (Real.sqrt Real.pi * Real.sqrt t) := by
              rw [hexp, one_mul]; field_simp [hsqrt_ne, hpi_ne]
    have h_ne : ∀ u > 0, u ≠ a ^ 2 →
        (∫ t : ℝ in Ioi 0, Real.exp (-u * t) * g t) = 1 / (Real.sqrt u * (Real.sqrt u + a)) := by
      intro u hu hne
      have hu_d : ∀ t ∈ Ioi (0 : ℝ),
          HasDerivAt (fun x : ℝ ↦ Real.exp (-u * x)) (-u * Real.exp (-u * t)) t := fun t _ ↦ by
        have h' := ((hasDerivAt_id t).const_mul (-u)).exp
        simp only [id_eq, mul_one] at h'
        refine h'.congr_deriv ?_
        ring
      have h_sqrt_integrable : IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) *
          (1 / Real.sqrt (Real.pi * t))) (Ioi 0) := by
        have h : IntegrableOn (fun t : ℝ ↦ (Real.sqrt Real.pi)⁻¹ *
            (Real.exp (-(u * t)) * t ^ (-(1 / 2 : ℝ)))) (Ioi 0) :=
          (integrableOn_exp_neg_mul_rpow_Ioi
            (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)) hu).const_mul (Real.sqrt Real.pi)⁻¹
        refine h.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
        dsimp only
        rw [Real.sqrt_mul Real.pi_pos.le t, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, one_div,
          mul_inv, show -u * t = -(u * t) by ring]
        ring
      have huv' : IntegrableOn ((fun x : ℝ ↦ Real.exp (-u * x)) *
          fun t : ℝ ↦ a ^ 2 * g t - a / Real.sqrt (Real.pi * t)) (Ioi 0) := by
        have hsum : IntegrableOn (fun t : ℝ ↦ a ^ 2 * (Real.exp (-u * t) * g t) -
            a * (Real.exp (-u * t) * (1 / Real.sqrt (Real.pi * t)))) (Ioi 0) :=
          ((hint_g u hu).const_mul (a ^ 2)).sub (h_sqrt_integrable.const_mul a)
        refine hsum.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
        simp [Pi.mul_apply]; ring
      have hu'v : IntegrableOn ((fun x : ℝ ↦ -u * Real.exp (-u * x)) * g) (Ioi 0) := by
        have hmul : IntegrableOn (fun t : ℝ ↦ -u * (Real.exp (-u * t) * g t)) (Ioi 0) :=
          (hint_g u hu).const_mul (-u)
        refine hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
        simp [Pi.mul_apply]; ring
      have hlim0 : Tendsto ((fun x : ℝ ↦ Real.exp (-u * x)) * g) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun x : ℝ ↦ Real.exp (-u * x) * g x) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hg_cont
        simpa [Pi.mul_def, g, TauCeti.Real.erfc_zero] using
          (hc.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto
      have hlim_top : Tendsto ((fun x : ℝ ↦ Real.exp (-u * x)) * g) atTop (𝓝 0) :=
        tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
          (fun t ht ↦ (hu_d t ht).mul (hg_deriv t ht)) (hu'v.add huv') (hint_g u hu)
      have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu_d hg_deriv huv' hu'v
        hlim0 hlim_top
      simp only [zero_sub] at hibp
      have h_lhs : (∫ t : ℝ in Ioi 0, Real.exp (-u * t) *
          (a ^ 2 * g t - a / Real.sqrt (Real.pi * t))) =
          a ^ 2 * (∫ t : ℝ in Ioi 0, Real.exp (-u * t) * g t) - a / Real.sqrt u := by
        have hcongr1 : EqOn (fun t : ℝ ↦ Real.exp (-u * t) *
            (a ^ 2 * g t - a / Real.sqrt (Real.pi * t)))
            (fun t : ℝ ↦ a ^ 2 * (Real.exp (-u * t) * g t) -
              a * (Real.exp (-u * t) * (1 / Real.sqrt (Real.pi * t)))) (Ioi 0) := fun _ _ ↦ by ring
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr1,
          integral_sub ((hint_g u hu).const_mul (a ^ 2)) (h_sqrt_integrable.const_mul a),
          integral_const_mul, integral_const_mul, h_sqrt_int u hu]
        ring
      have h_rhs : (∫ t : ℝ in Ioi 0, (-u * Real.exp (-u * t)) * g t) =
          -u * ∫ t : ℝ in Ioi 0, Real.exp (-u * t) * g t := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
      rw [h_lhs, h_rhs] at hibp
      have hsqrt_ne : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
      have hsum_ne : Real.sqrt u + a ≠ 0 := by positivity
      have hdiff_ne : Real.sqrt u - a ≠ 0 := by
        intro h0
        apply hne
        have hsq : (Real.sqrt u) ^ 2 = a ^ 2 := by linear_combination (Real.sqrt u + a) * h0
        rwa [Real.sq_sqrt hu.le] at hsq
      have hfac : u - a ^ 2 = (Real.sqrt u - a) * (Real.sqrt u + a) := by
        calc u - a ^ 2 = (Real.sqrt u) ^ 2 - a ^ 2 := by rw [Real.sq_sqrt hu.le]
          _ = (Real.sqrt u - a) * (Real.sqrt u + a) := by ring
      have hI : (u - a ^ 2) * (∫ t : ℝ in Ioi 0, Real.exp (-u * t) * g t) =
          1 - a / Real.sqrt u := by linarith
      rw [hfac] at hI
      field_simp [hsqrt_ne, hsum_ne, hdiff_ne] at hI ⊢
      linarith
    by_cases hs_eq : s = a ^ 2
    · subst hs_eq
      have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha_pos
      have hhalf : 0 < a ^ 2 / 2 := half_pos ha2
      have hdom : IntegrableOn (fun t : ℝ ↦ ‖Real.exp (-(a ^ 2 / 2) * t) * g t‖) (Ioi 0) :=
        (hint_g (a ^ 2 / 2) hhalf).norm
      have hcont_L :
          ContinuousAt (fun u : ℝ ↦ ∫ t : ℝ in Ioi 0, Real.exp (-u * t) * g t) (a ^ 2) := by
        refine continuousAt_of_dominated (bound := fun t : ℝ ↦
            ‖Real.exp (-(a ^ 2 / 2) * t) * g t‖) ?_ ?_ hdom ?_
        · filter_upwards [Ioi_mem_nhds (by linarith : a ^ 2 / 2 < a ^ 2)] with u _
          exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            hg_cont).aestronglyMeasurable
        · filter_upwards [Ioi_mem_nhds (by linarith : a ^ 2 / 2 < a ^ 2)] with
            u (hu : a ^ 2 / 2 < u)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          have hg0 : 0 ≤ g t := (hg_bounds t ht.le).1
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg hg0, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.exp_pos _), abs_of_nonneg hg0]
          gcongr
        · exact Eventually.of_forall fun t ↦
            (((continuous_id.neg.mul continuous_const).rexp.mul continuous_const).continuousAt)
      have hcont_R : ContinuousAt (fun u : ℝ ↦ 1 / (Real.sqrt u * (Real.sqrt u + a))) (a ^ 2) := by
        have hden_ne : Real.sqrt (a ^ 2) * (Real.sqrt (a ^ 2) + a) ≠ 0 := by
          rw [Real.sqrt_sq ha_pos.le]; positivity
        exact continuousAt_const.div
          (Real.continuous_sqrt.continuousAt.mul
            (Real.continuous_sqrt.continuousAt.add continuousAt_const))
          hden_ne
      have hev : (fun u : ℝ ↦ ∫ t : ℝ in Ioi 0, Real.exp (-u * t) * g t) =ᶠ[𝓝[≠] (a ^ 2)]
          fun u : ℝ ↦ 1 / (Real.sqrt u * (Real.sqrt u + a)) := by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha2), self_mem_nhdsWithin] with u hu hne
        exact h_ne u hu hne
      exact tendsto_nhds_unique (hcont_L.continuousWithinAt.tendsto.congr' hev)
        hcont_R.continuousWithinAt.tendsto
    · exact h_ne s hs hs_eq

/-- Left-sided Riemann–Liouville fractional integral of `Real.wrightInvLaplace`:
$(I_{0^+}^\gamma f_{\nu, \beta}(\cdot; a))(t) = f_{\nu - \gamma, \beta}(t; a)$
for $0 < \beta < 1$, $a > 0$, $\gamma > 0$, and $t > 0$. -/
theorem riemannLiouvilleIntegral_wrightInvLaplace {β a γ t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 0 < a) (hγ : 0 < γ) (ν : ℝ) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral γ 0 (wrightInvLaplace ν β a) t =
      wrightInvLaplace (ν - γ) β a t := by
  let k : ℝ → ℝ := fun u ↦ if 0 < u then u ^ (γ - 1) / Real.Gamma γ else 0
  let f : ℝ → ℝ := wrightInvLaplace ν β a
  let conv : ℝ → ℝ := posConvolution k f (ContinuousLinearMap.mul ℝ ℝ) volume
  have hconv_eq : EqOn (MeasureTheory.riemannLiouvilleIntegral γ 0 f) conv (Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp [conv]
    have hlhs : (∫ u : ℝ in (0 : ℝ)..x, ((x - u) ^ (γ - 1) / Real.Gamma γ) • f u) =
        ∫ u : ℝ in (0 : ℝ)..x,
          ((fun v : ℝ ↦ (v ^ (γ - 1) / Real.Gamma γ) • f (x - v)) (x - u)) :=
      intervalIntegral.integral_congr fun u _ ↦ by dsimp only; rw [sub_sub_cancel]
    rw [MeasureTheory.riemannLiouvilleIntegral_def, posConvolution, Set.indicator_of_mem hx,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le,
      hlhs, intervalIntegral.integral_comp_sub_left
        (fun v : ℝ ↦ (v ^ (γ - 1) / Real.Gamma γ) • f (x - v)) x,
      sub_self, sub_zero,
      intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u (hu : u ∈ Ioo 0 x) ↦ ?_
    simp only [ContinuousLinearMap.mul_apply', k, hu.1, ↓reduceIte, smul_eq_mul]
  have hcont_L : ContinuousOn (MeasureTheory.riemannLiouvilleIntegral γ 0 f) (Ioi 0) := by
    intro x (hx : 0 < x)
    have hcont_Icc := MeasureTheory.continuousOn_riemannLiouvilleIntegral (a := 0) (b := x + 1)
      hγ (by linarith) (continuous_wrightInvLaplace hβ0 hβ1 ha ν).continuousOn
    exact (hcont_Icc.continuousAt (Icc_mem_nhds hx (by linarith))).continuousWithinAt
  have hcont_R : ContinuousOn (wrightInvLaplace (ν - γ) β a) (Ioi 0) :=
    continuousOn_wrightInvLaplace hβ1 (ν - γ) a
  have hk_int : ∀ s ≥ (1 : ℝ), IntegrableOn (fun u : ℝ ↦ Real.exp (-(s * u)) * k u) (Ioi 0) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have h :
        IntegrableOn (fun u : ℝ ↦ (Real.exp (-(s * u)) * u ^ (γ - 1)) / Real.Gamma γ) (Ioi 0) :=
      (integrableOn_exp_neg_mul_rpow_Ioi (by linarith : -1 < γ - 1) hs0).div_const (Real.Gamma γ)
    refine h.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    simp [k, hu, mul_div_assoc]
  have hf_int : ∀ s ≥ (1 : ℝ), IntegrableOn (fun u : ℝ ↦ Real.exp (-(s * u)) * f u) (Ioi 0) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
    refine (integrableOn_exp_neg_mul_wrightInvLaplace hβ0 hβ1 ha ν hs0).congr_fun
      (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp [f]; ring_nf
  have hL_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-((1 : ℝ) * u)) *
      MeasureTheory.riemannLiouvilleIntegral γ 0 f u) (Ioi 0) := by
    have hpc : IntegrableOn (posConvolution (fun v ↦ Real.exp (-((1 : ℝ) * v)) * k v)
        (fun v ↦ Real.exp (-((1 : ℝ) * v)) * f v) (ContinuousLinearMap.mul ℝ ℝ) volume) (Ioi 0) :=
      (MeasureTheory.integrable_posConvolution (hk_int 1 le_rfl) (hf_int 1 le_rfl)
        (ContinuousLinearMap.mul ℝ ℝ)).integrableOn
    refine hpc.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    rw [hconv_eq hu]
    dsimp [conv]
    rw [posConvolution, posConvolution, Set.indicator_of_mem hu, Set.indicator_of_mem hu,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    simp only [ContinuousLinearMap.mul_apply']
    have hexp : Real.exp (-(1 * u)) = Real.exp (-(1 * v)) * Real.exp (-(1 * (u - v))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hR_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-((1 : ℝ) * u)) *
      wrightInvLaplace (ν - γ) β a u) (Ioi 0) := by
    refine (integrableOn_exp_neg_mul_wrightInvLaplace hβ0 hβ1 ha (ν - γ) zero_lt_one).congr_fun
      (fun u _ ↦ ?_) measurableSet_Ioi
    ring_nf
  have hlap : ∀ s ≥ (1 : ℝ),
      (∫ u : ℝ in Ioi 0, Real.exp (-(s * u)) * MeasureTheory.riemannLiouvilleIntegral γ 0 f u) =
        ∫ u : ℝ in Ioi 0, Real.exp (-(s * u)) * wrightInvLaplace (ν - γ) β a u := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hpc := MeasureTheory.integral_posConvolution (hk_int s hs) (hf_int s hs)
      (ContinuousLinearMap.mul ℝ ℝ)
    rw [ContinuousLinearMap.mul_apply'] at hpc
    have h_lhs : (∫ u : ℝ in Ioi 0, Real.exp (-(s * u)) *
        MeasureTheory.riemannLiouvilleIntegral γ 0 f u) =
        ∫ u : ℝ in Ioi 0, ∫ v : ℝ in (0 : ℝ)..u,
          ((ContinuousLinearMap.mul ℝ ℝ) (Real.exp (-(s * v)) * k v))
            (Real.exp (-(s * (u - v))) * f (u - v)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      rw [hconv_eq hu]
      dsimp [conv]
      rw [posConvolution, Set.indicator_of_mem hu, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      simp only [ContinuousLinearMap.mul_apply']
      have hexp : Real.exp (-(s * u)) = Real.exp (-(s * v)) * Real.exp (-(s * (u - v))) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [h_lhs, hpc]
    have hk_lap : (∫ u : ℝ in Ioi 0, Real.exp (-(s * u)) * k u) = s ^ (-γ) := by
      have h := integral_exp_neg_mul_rpow_Ioi (by linarith : -1 < γ - 1) hs0
      have hcongr : EqOn (fun u : ℝ ↦ Real.exp (-(s * u)) * k u)
          (fun u : ℝ ↦ (Real.Gamma γ)⁻¹ * (Real.exp (-(s * u)) * u ^ (γ - 1))) (Ioi 0) := by
        intro u (hu : 0 < u)
        simp [k, hu]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, h,
        sub_add_cancel, Real.rpow_neg hs0.le]
      have hΓ : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
      field_simp [hΓ]
    have hf_lap :
        (∫ u : ℝ in Ioi 0, Real.exp (-(s * u)) * f u) = s ^ ν * Real.exp (-a * s ^ β) := by
      have h := integral_exp_neg_mul_wrightInvLaplace hβ0 hβ1 ha ν hs0
      refine (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_).trans h
      dsimp [f]; ring_nf
    have hR_lap : (∫ u : ℝ in Ioi 0, Real.exp (-(s * u)) * wrightInvLaplace (ν - γ) β a u) =
        s ^ (ν - γ) * Real.exp (-a * s ^ β) := by
      have h := integral_exp_neg_mul_wrightInvLaplace hβ0 hβ1 ha (ν - γ) hs0
      refine (setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_).trans h
      ring_nf
    rw [hk_lap, hf_lap, hR_lap, ← mul_assoc, ← Real.rpow_add hs0, add_comm (-γ) ν, ← sub_eq_add_neg]
  exact eq_of_laplace_eq_of_continuousOn hcont_L hcont_R hL_int hR_int hlap ht

/-- Left-sided Riemann–Liouville fractional derivative of `Real.wrightInvLaplace`:
$(D_{0^+}^\gamma f_{\nu, \beta}(\cdot; a))(t) = f_{\nu + \gamma, \beta}(t; a)$
for $0 < \beta < 1$, $a > 0$, $\gamma < 1$, and $t > 0$. -/
theorem riemannLiouvilleDeriv_wrightInvLaplace {β a γ t : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (ha : 0 < a) (hγ1 : γ < 1) (ν : ℝ) (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleDeriv γ 0 (wrightInvLaplace ν β a) t =
      wrightInvLaplace (ν + γ) β a t := by
  rw [MeasureTheory.riemannLiouvilleDeriv_def]
  have hev : MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (wrightInvLaplace ν β a) =ᶠ[𝓝 t]
      wrightInvLaplace (ν - (1 - γ)) β a := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact riemannLiouvilleIntegral_wrightInvLaplace hβ0 hβ1 ha (by linarith) ν hu
  rw [hev.deriv_eq, (hasDerivAt_wrightInvLaplace_t hβ1 (ν - (1 - γ)) a ht).deriv]
  congr 1
  ring

/-- Large-time heavy-tail limit at $\nu = 0$:
$\lim_{t \to \infty} t^{\beta + 1} f_{0, \beta}(t; a) = -a / \Gamma(-\beta)$
for $0 < \beta < 1$ and $a \in \mathbb{R}$. -/
theorem tendsto_rpow_mul_wrightInvLaplace_zero {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (a : ℝ) :
    Tendsto (fun t : ℝ ↦ t ^ (β + 1) * wrightInvLaplace 0 β a t) atTop
      (𝓝 (-a / Real.Gamma (-β))) := by
  let c : ℕ → ℝ := fun m ↦ (((m + 1).factorial : ℝ) * Real.Gamma (-β * ((m + 1 : ℕ) : ℝ)))⁻¹
  let g : ℝ → ℝ := fun x ↦ ∑' m : ℕ, x ^ m * c m
  have hsum_wright : ∀ x : ℝ, Summable (fun n : ℕ ↦
      x ^ n / ((n.factorial : ℝ) * Real.Gamma (-β * (n : ℝ)))) := by
    intro x
    simpa [div_eq_mul_inv] using
      (Real.summable_norm_wright_term (by linarith : -1 < -β) 0 x).of_norm
  have hsum_g : ∀ x : ℝ, Summable (fun m : ℕ ↦ x ^ m * c m) := by
    intro x
    have hshift := (summable_nat_add_iff 1).mpr (hsum_wright x)
    rcases eq_or_ne x 0 with rfl | hx
    · refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      simp only [Finset.mem_singleton] at hm
      simp [zero_pow hm]
    · have hmul := hshift.mul_left x⁻¹
      refine hmul.congr fun m ↦ ?_
      dsimp [c]
      rw [pow_succ', div_eq_mul_inv]
      field_simp [hx]
  have hwright_factor : ∀ x : ℝ, Real.wright (-β) 0 x = x * g x := by
    intro x
    rw [Real.wright_def]
    simp only [add_zero]
    rw [(hsum_wright x).tsum_eq_zero_add]
    simp only [Nat.cast_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_zero,
      Real.Gamma_zero, div_zero, zero_add]
    dsimp [g, c]
    rw [← tsum_mul_left]
    congr 1; ext m
    rw [pow_succ', div_eq_mul_inv]
    ring
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (u := fun m : ℕ ↦ |c m|)
      (fun m ↦ (continuous_pow m |>.mul continuous_const).continuousOn) ?_ fun m x hx ↦ ?_
    · have h1 := (hsum_g 1).norm
      refine h1.congr fun m ↦ ?_
      simp [Real.norm_eq_abs]
    · simp only [Real.norm_eq_abs, abs_mul, abs_pow]
      have hx1 : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
      nlinarith [abs_nonneg (c m)]
  have harg_lim : Tendsto (fun t : ℝ ↦ -a * t ^ (-β)) atTop (𝓝 0) := by
    have hr : Tendsto (fun t : ℝ ↦ t ^ (-β)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hβ0
    simpa using hr.const_mul (-a)
  have hg0 : g 0 = (Real.Gamma (-β))⁻¹ := by
    dsimp [g, c]
    rw [tsum_eq_single 0]
    · simp
    · intro m hm; simp [zero_pow hm]
  have hlim_g :
      Tendsto (fun t : ℝ ↦ -a * g (-a * t ^ (-β))) atTop (𝓝 (-a / Real.Gamma (-β))) := by
    have hcont0 : ContinuousAt g 0 :=
      hg_cont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    simpa [hg0, div_eq_mul_inv] using (hcont0.tendsto.comp harg_lim).const_mul (-a)
  refine hlim_g.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
  rw [wrightInvLaplace_of_pos 0 β a ht, neg_zero, hwright_factor]
  have hp1 : t ^ (β + 1) * t ^ (-(0 + 1 : ℝ)) = t ^ β := by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hp2 : t ^ β * t ^ (-β) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  calc -a * g (-a * t ^ (-β))
      = (-a * (t ^ β * t ^ (-β))) * g (-a * t ^ (-β)) := by rw [hp2, mul_one]
    _ = (t ^ (β + 1) * t ^ (-(0 + 1 : ℝ))) * (-a * t ^ (-β) * g (-a * t ^ (-β))) := by
          rw [hp1]
          ring
    _ = t ^ (β + 1) * (t ^ (-(0 + 1 : ℝ)) * (-a * t ^ (-β) * g (-a * t ^ (-β)))) := by
          ring

/-- Euler functional equation identity $-a / \Gamma(-\beta) = a \beta / \Gamma(1 - \beta)$
for $\beta \ne 0$. -/
theorem neg_div_gamma_neg_eq {β : ℝ} (hβ : β ≠ 0) (a : ℝ) :
    -a / Real.Gamma (-β) = a * β / Real.Gamma (1 - β) := by
  rw [show 1 - β = -β + 1 by ring, Real.Gamma_add_one (neg_ne_zero.mpr hβ)]
  field_simp

/-- Non-vanishing benchmark evaluation $f_{0, 1/2}(1; 1) > 0$. -/
theorem wrightInvLaplace_zero_half_one_one : 0 < wrightInvLaplace 0 (1 / 2) 1 1 := by
  rw [wrightInvLaplace_zero_half 1 zero_lt_one]
  positivity

end Real

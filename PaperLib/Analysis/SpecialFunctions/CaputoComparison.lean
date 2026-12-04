module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Caputo Fractional Comparison Principle and $L^s$-Norm Inequality

Develops constant-shift invariance and an integrable-time-derivative predicate for left-sided
Caputo fractional calculus, and establishes two core reusable estimates for orders
$\alpha \in (0, 1)$ on finite time intervals $[0, T]$:

- **Continuous Caputo fractional comparison principle**: for absolutely continuous functions
  $u, w : \mathbb{R} \to \mathbb{R}$ on $[0, T]$ with $u(0) \le w(0)$ and a time-dependent
  monotone nonlinearity $g(t, \cdot)$, the a.e. differential inequality
  ${}^C D_{0^+}^\alpha u(t) + g(t, u(t)) \le {}^C D_{0^+}^\alpha w(t) + g(t, w(t))$ on
  $(0, T)$ forces $u(t) \le w(t)$ everywhere on $[0, T]$ (proved via regularized kernels
  $k_\varepsilon(r) = (r + \varepsilon)^{-\alpha} / \Gamma(1 - \alpha)$, integration by parts
  against $(u - w)_+$, Fubini symmetry, and dominated convergence as $\varepsilon \to 0^+$),
  together with the subsolution/supersolution and autonomous specializations.
- **Continuous Caputo $L^s$-norm inequality**: for $1 < s < \infty$ and a path
  $u : \mathbb{R} \to L^s(\mu)$ with integrable time derivative $u'$ on $(0, T)$, for a.e.
  $t \in (0, T)$,
  $\|u(t)\|_{L^s}^{s - 1}\,{}^C D_{0^+}^\alpha (\|u(\cdot)\|_{L^s})(t) \le
  \int_X |u(t, x)|^{s - 2} u(t, x)\,({}^C D_{0^+}^\alpha u(t))(x)\,\mathrm{d}\mu(x)$,
  together with its simplified form for nonnegative paths $u(t) \ge 0$ a.e.

## Main declarations

- `MeasureTheory.caputoDeriv_sub_const`, `MeasureTheory.caputoDeriv_add_const`: invariance of
  `caputoDeriv` under constant shifts.
- `MeasureTheory.HasIntegrableTimeDerivOn`, `MeasureTheory.hasIntegrableTimeDerivOn_def`,
  `MeasureTheory.hasIntegrableTimeDerivOn_iff`,
  `MeasureTheory.HasIntegrableTimeDerivOn.continuousOn`,
  `MeasureTheory.AbsolutelyContinuousOnInterval.hasIntegrableTimeDerivOn`,
  `MeasureTheory.HasIntegrableTimeDerivOn.of_contDiffOn`,
  `MeasureTheory.HasIntegrableTimeDerivOn.norm_absolutelyContinuousOnInterval`: Banach-space
  integrable time-derivative predicate and bridges to `AbsolutelyContinuousOnInterval` and
  `ContDiffOn ℝ 1`.
- `MeasureTheory.caputoDeriv_le_of_monotone_sub_super`,
  `MeasureTheory.caputoDeriv_comparison_on`,
  `MeasureTheory.caputoDeriv_comparison_autonomous`: continuous Caputo comparison principle and
  its subsolution/supersolution and autonomous forms.
- `MeasureTheory.caputoDeriv_norm_Lp_le`,
  `MeasureTheory.caputoDeriv_norm_Lp_le_of_nonneg`: continuous Caputo $L^s$-norm inequality for
  $1 < s < \infty$.
- `MeasureTheory.hasIntegrableTimeDerivOn_id`,
  `MeasureTheory.not_exists_hasIntegrableTimeDerivOn_indicator`,
  `MeasureTheory.caputoDeriv_comparison_linear_witness`,
  `MeasureTheory.exists_not_caputoDeriv_le_without_monotone`,
  `MeasureTheory.caputoDeriv_norm_Lp_dirac_witness`: positive and negative sharpness witnesses.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Constant-Shift Invariance and Integrable Time Derivatives -/

section ShiftAndTimeDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shifting a function by subtracting a constant leaves its Caputo fractional derivative
unchanged. -/
@[simp] theorem caputoDeriv_sub_const (α a : ℝ) (f : ℝ → E) (c : E) (x : ℝ) :
    caputoDeriv α a (fun t ↦ f t - c) x = caputoDeriv α a f x := by
  rw [caputoDeriv_def, caputoDeriv_def, deriv_sub_const_fun]

/-- Shifting a function by adding a constant leaves its Caputo fractional derivative unchanged. -/
@[simp] theorem caputoDeriv_add_const (α a : ℝ) (f : ℝ → E) (c : E) (x : ℝ) :
    caputoDeriv α a (fun t ↦ f t + c) x = caputoDeriv α a f x := by
  rw [caputoDeriv_def, caputoDeriv_def, deriv_add_const']

/-- Predicate expressing that `u : ℝ → E` has integrable time derivative `u' : ℝ → E` on
`(a, b)`: `u'` is Bochner integrable on `(a, b)`, `u` satisfies the integral representation
`u t = u a + ∫ s in Ioo a t, u' s` for all `t ∈ [a, b]`, and `HasDerivAt u (u' t) t` holds for
a.e. `t ∈ (a, b)`. -/
def HasIntegrableTimeDerivOn (u u' : ℝ → E) (a b : ℝ) : Prop :=
  IntegrableOn u' (Ioo a b) ∧
    (∀ t ∈ Icc a b, u t = u a + ∫ s in Ioo a t, u' s) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo a b)), HasDerivAt u (u' t) t)

/-- Definitional unfolding of `MeasureTheory.HasIntegrableTimeDerivOn`. -/
lemma hasIntegrableTimeDerivOn_def (u u' : ℝ → E) (a b : ℝ) :
    HasIntegrableTimeDerivOn u u' a b ↔
      IntegrableOn u' (Ioo a b) ∧
        (∀ t ∈ Icc a b, u t = u a + ∫ s in Ioo a t, u' s) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo a b)), HasDerivAt u (u' t) t) :=
  Iff.rfl

/-- Unfolding equivalence for `MeasureTheory.HasIntegrableTimeDerivOn`. -/
@[simp, grind =] theorem hasIntegrableTimeDerivOn_iff {u u' : ℝ → E} {a b : ℝ} :
    HasIntegrableTimeDerivOn u u' a b ↔
      IntegrableOn u' (Ioo a b) ∧
        (∀ t ∈ Icc a b, u t = u a + ∫ s in Ioo a t, u' s) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo a b)), HasDerivAt u (u' t) t) :=
  Iff.rfl

/-- Every path with an integrable time derivative on `(a, b)` is continuous on `[a, b]`. -/
theorem HasIntegrableTimeDerivOn.continuousOn {u u' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hu : HasIntegrableTimeDerivOn u u' a b) : ContinuousOn u (Icc a b) := by
  have hint : IntervalIntegrable u' volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hu.1
  have hcont : ContinuousOn (fun t ↦ u a + ∫ s in a..t, u' s) (Icc a b) := by
    refine continuousOn_const.add ?_
    simpa [uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  refine hcont.congr fun t ht ↦ ?_
  dsimp only
  rw [hu.2.1 t ht, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]

/-- Every real-valued absolutely continuous function on `[a, b]` ($a \le b$) satisfies
`HasIntegrableTimeDerivOn u (deriv u) a b`. -/
theorem AbsolutelyContinuousOnInterval.hasIntegrableTimeDerivOn {u : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hu : AbsolutelyContinuousOnInterval u a b) :
    HasIntegrableTimeDerivOn u (deriv u) a b := by
  refine ⟨?_, ?_, ?_⟩
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hu.intervalIntegrable_deriv
  · intro t ht
    have hu_t : AbsolutelyContinuousOnInterval u a t := by
      refine hu.mono ?_
      rw [uIcc_of_le hab, uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    have hftc := hu_t.integral_deriv_eq_sub
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo] at hftc
    linarith
  · rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hu.ae_differentiableAt] with t ht_diff ht_mem
    exact (ht_diff (uIcc_of_le hab ▸ Ioo_subset_Icc_self ht_mem)).hasDerivAt

/-- A $C^1$ path `u : ℝ → E` on `[a, b]` satisfies
`HasIntegrableTimeDerivOn u (derivWithin u (Icc a b)) a b`. -/
theorem HasIntegrableTimeDerivOn.of_contDiffOn [CompleteSpace E] {u : ℝ → E} {a b : ℝ}
    (hu : ContDiffOn ℝ 1 u (Icc a b)) :
    HasIntegrableTimeDerivOn u (derivWithin u (Icc a b)) a b := by
  rcases le_or_gt b a with hle | hab
  · refine ⟨by rw [Ioo_eq_empty_of_le hle]; exact integrableOn_empty, fun t ht ↦ ?_,
      by rw [Ioo_eq_empty_of_le hle]; simp⟩
    have hta : t = a := le_antisymm (ht.2.trans hle) ht.1
    subst hta
    simp
  · have hcont : ContinuousOn (derivWithin u (Icc a b)) (Icc a b) :=
      hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
    have heq_Ioo : ∀ t ∈ Ioo a b, derivWithin u (Icc a b) t = deriv u t := fun t ht ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    refine ⟨hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self, fun t ht ↦ ?_, ?_⟩
    · have hcongr : ∫ s in Ioo a t, derivWithin u (Icc a b) s = ∫ s in Ioo a t, deriv u s :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          heq_Ioo s ⟨hs.1, hs.2.trans_le ht.2⟩
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_deriv_of_contDiffOn_Icc (hu.mono (Icc_subset_Icc_right ht.2))
          ht.1]
      abel
    · rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun t ht ↦ ?_
      rw [heq_Ioo t ht]
      exact ((hu.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivAt

/-- If `u : ℝ → E` has an integrable time derivative on `(a, b)` with $a \le b$, then the norm
profile `t ↦ ‖u t‖` is absolutely continuous on `[a, b]`. -/
theorem HasIntegrableTimeDerivOn.norm_absolutelyContinuousOnInterval {u u' : ℝ → E} {a b : ℝ}
    (hab : a ≤ b) (hu : HasIntegrableTimeDerivOn u u' a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ‖u t‖) a b := by
  have hint_norm : IntervalIntegrable (fun s ↦ ‖u' s‖) volume a b :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hu.1).norm
  have hprim : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in a..t, ‖u' s‖) a b :=
    hint_norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  unfold AbsolutelyContinuousOnInterval at hprim ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    ?_ hprim
  rw [eventually_inf_principal]
  filter_upwards with E_part hE
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hx : (E_part.2 i).1 ∈ Icc a b := uIcc_of_le hab ▸ (hE.1 i hi).1
  have hy : (E_part.2 i).2 ∈ Icc a b := uIcc_of_le hab ▸ (hE.1 i hi).2
  have hu_eq : ∀ {t : ℝ}, t ∈ Icc a b → u t = u a + ∫ s in a..t, u' s := fun {t} ht ↦ by
    rw [hu.2.1 t ht, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
  have hint_u' : ∀ {t : ℝ}, t ∈ uIcc a b → IntervalIntegrable u' volume a t := fun ht ↦
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hu.1).mono_set
      (uIcc_subset_uIcc left_mem_uIcc ht)
  have hsub_u : u (E_part.2 i).1 - u (E_part.2 i).2 =
      ∫ s in (E_part.2 i).2..(E_part.2 i).1, u' s := by
    rw [hu_eq hx, hu_eq hy, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hint_u' (hE.1 i hi).1) (hint_u' (hE.1 i hi).2)]
  have hsub_norm : (∫ s in a..(E_part.2 i).1, ‖u' s‖) - (∫ s in a..(E_part.2 i).2, ‖u' s‖) =
      ∫ s in (E_part.2 i).2..(E_part.2 i).1, ‖u' s‖ :=
    intervalIntegral.integral_interval_sub_left
      (hint_norm.mono_set (uIcc_subset_uIcc left_mem_uIcc (hE.1 i hi).1))
      (hint_norm.mono_set (uIcc_subset_uIcc left_mem_uIcc (hE.1 i hi).2))
  calc dist ‖u (E_part.2 i).1‖ ‖u (E_part.2 i).2‖
      ≤ ‖u (E_part.2 i).1 - u (E_part.2 i).2‖ := by
        rw [Real.dist_eq]; exact abs_norm_sub_norm_le _ _
    _ = ‖∫ s in (E_part.2 i).2..(E_part.2 i).1, u' s‖ := by rw [hsub_u]
    _ ≤ |∫ s in (E_part.2 i).2..(E_part.2 i).1, ‖u' s‖| :=
        intervalIntegral.norm_integral_le_abs_integral_norm
    _ = dist (∫ s in a..(E_part.2 i).1, ‖u' s‖) (∫ s in a..(E_part.2 i).2, ‖u' s‖) := by
        rw [Real.dist_eq, hsub_norm]

end ShiftAndTimeDeriv

/-! ### Regularized Fractional Kernels and Shared Triangle-Fubini / DCT Tools -/

section KernelAndTonelli

private noncomputable def caputoApproxKernel (α ε r : ℝ) : ℝ :=
  (r + ε) ^ (-α) / Real.Gamma (1 - α)

private noncomputable def caputoApproxKernelNegDeriv (α ε r : ℝ) : ℝ :=
  α * (r + ε) ^ (-α - 1) / Real.Gamma (1 - α)

private lemma caputoApproxKernel_nonneg {α ε r : ℝ} (hα1 : α < 1) (hε : 0 < ε) (hr : 0 ≤ r) :
    0 ≤ caputoApproxKernel α ε r :=
  div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.Gamma_pos_of_pos (by linarith)).le

private lemma caputoApproxKernel_pos {α ε r : ℝ} (hα1 : α < 1) (hε : 0 < ε) (hr : 0 ≤ r) :
    0 < caputoApproxKernel α ε r :=
  div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.Gamma_pos_of_pos (by linarith))

private lemma caputoApproxKernel_mono_eps {α ε₁ ε₂ r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε₂ : 0 < ε₂) (hε : ε₂ ≤ ε₁) (hr : 0 ≤ r) :
    caputoApproxKernel α ε₁ r ≤ caputoApproxKernel α ε₂ r :=
  div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith))
    (Real.Gamma_pos_of_pos (by linarith)).le

private lemma caputoApproxKernel_le_rpow {α ε r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε : 0 < ε) (hr : 0 < r) :
    caputoApproxKernel α ε r ≤ r ^ (-α) / Real.Gamma (1 - α) :=
  div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr (by linarith) (by linarith))
    (Real.Gamma_pos_of_pos (by linarith)).le

private lemma caputoApproxKernel_antitone_r {α ε r₁ r₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε : 0 < ε) (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    caputoApproxKernel α ε r₂ ≤ caputoApproxKernel α ε r₁ :=
  div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith))
    (Real.Gamma_pos_of_pos (by linarith)).le

private lemma caputoApproxKernelNegDeriv_nonneg {α ε r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε : 0 < ε) (hr : 0 ≤ r) : 0 ≤ caputoApproxKernelNegDeriv α ε r :=
  div_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg (by linarith) _))
    (Real.Gamma_pos_of_pos (by linarith)).le

private lemma caputoApproxKernelNegDeriv_antitone_r {α ε r₁ r₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε : 0 < ε) (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    caputoApproxKernelNegDeriv α ε r₂ ≤ caputoApproxKernelNegDeriv α ε r₁ :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)) hα0.le)
    (Real.Gamma_pos_of_pos (by linarith)).le

private lemma hasDerivAt_caputoApproxKernel_sub_left {α ε t s : ℝ} (hε : 0 < ε) (hst : s ≤ t) :
    HasDerivAt (fun y ↦ caputoApproxKernel α ε (t - y))
      (caputoApproxKernelNegDeriv α ε (t - s)) s := by
  have hlin : HasDerivAt (fun y : ℝ ↦ t - y + ε) (-1) s := by
    simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).add_const ε
  have hrpow := hlin.rpow_const (p := -α) (Or.inl (by linarith : (0 : ℝ) < t - s + ε).ne')
  refine (hrpow.div_const (Real.Gamma (1 - α))).congr_deriv ?_
  rw [caputoApproxKernelNegDeriv]; ring

private lemma hasDerivAt_caputoApproxKernel_sub_right {α ε t s : ℝ} (hε : 0 < ε) (hst : s ≤ t) :
    HasDerivAt (fun y ↦ caputoApproxKernel α ε (y - s))
      (-caputoApproxKernelNegDeriv α ε (t - s)) t := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y - s + ε) 1 t := by
    simpa using ((hasDerivAt_id t).sub_const s).add_const ε
  have hrpow := hlin.rpow_const (p := -α) (Or.inl (by linarith : (0 : ℝ) < t - s + ε).ne')
  refine (hrpow.div_const (Real.Gamma (1 - α))).congr_deriv ?_
  rw [caputoApproxKernelNegDeriv]; ring

private lemma continuousOn_caputoApproxKernel_id {α ε a b : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) :
    ContinuousOn (fun t ↦ caputoApproxKernel α ε t) (Icc a b) :=
  ContinuousOn.div_const (ContinuousOn.rpow_const (f := fun t ↦ t + ε)
    (continuousOn_id.add continuousOn_const) fun _ ht ↦ Or.inl (by linarith [ht.1])) _

private lemma continuousOn_caputoApproxKernel_sub_left {α ε t a b : ℝ} (hε : 0 < ε)
    (hbt : b ≤ t) : ContinuousOn (fun s ↦ caputoApproxKernel α ε (t - s)) (Icc a b) :=
  ContinuousOn.div_const (ContinuousOn.rpow_const (f := fun s ↦ t - s + ε)
    ((continuousOn_const.sub continuousOn_id).add continuousOn_const)
    fun _ hs ↦ Or.inl (by linarith [hs.2])) _

private lemma continuousOn_caputoApproxKernelNegDeriv_sub_left {α ε t a b : ℝ} (hε : 0 < ε)
    (hbt : b ≤ t) :
    ContinuousOn (fun s ↦ caputoApproxKernelNegDeriv α ε (t - s)) (Icc a b) :=
  ContinuousOn.div_const (ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const
    (f := fun s ↦ t - s + ε) ((continuousOn_const.sub continuousOn_id).add continuousOn_const)
    fun _ hs ↦ Or.inl (by linarith [hs.2]))) _

private lemma continuousOn_caputoApproxKernelNegDeriv_sub_right {α ε s a b : ℝ} (hε : 0 < ε)
    (hsa : s ≤ a) :
    ContinuousOn (fun t ↦ caputoApproxKernelNegDeriv α ε (t - s)) (Icc a b) :=
  ContinuousOn.div_const (ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const
    (f := fun t ↦ t - s + ε) ((continuousOn_id.sub continuousOn_const).add continuousOn_const)
    fun _ ht ↦ Or.inl (by linarith [ht.1]))) _

private lemma integral_caputoApproxKernelNegDeriv_left {α ε r t : ℝ} (hε : 0 < ε)
    (hr : 0 ≤ r) (hrt : r ≤ t) :
    ∫ s in Ioo 0 r, caputoApproxKernelNegDeriv α ε (t - s) =
      caputoApproxKernel α ε (t - r) - caputoApproxKernel α ε t := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hasDerivAt_caputoApproxKernel_sub_left hε ((uIcc_of_le hr ▸ hs).2.trans hrt))
    ((continuousOn_caputoApproxKernelNegDeriv_sub_left hε hrt).intervalIntegrable_of_Icc
      hr)).trans (by simp)

private lemma integral_caputoApproxKernelNegDeriv_right {α ε s T : ℝ} (hε : 0 < ε) (hsT : s ≤ T) :
    ∫ t in Ioo s T, caputoApproxKernelNegDeriv α ε (t - s) =
      caputoApproxKernel α ε 0 - caputoApproxKernel α ε (T - s) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsT]
  have hd : ∀ t ∈ uIcc s T, HasDerivAt (fun y ↦ -caputoApproxKernel α ε (y - s))
      (caputoApproxKernelNegDeriv α ε (t - s)) t := fun t ht ↦
    (hasDerivAt_caputoApproxKernel_sub_right hε (uIcc_of_le hsT ▸ ht).1).fun_neg.congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuousOn_caputoApproxKernelNegDeriv_sub_right hε le_rfl).intervalIntegrable_of_Icc hsT)]
  simp only [sub_self]; ring

private lemma measurableSet_triangle : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
  (isOpen_lt continuous_snd continuous_fst).measurableSet

private lemma triangle_slice_left_eq {E : Type*} {a t : ℝ} (f : ℝ → ℝ → E) [Zero E]
    {s : ℝ} (ha : a < s) :
    {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.1 p.2) (t, s) =
      (Ioo a t).indicator (f t) s := by
  by_cases hst : s < t
  · rw [indicator_of_mem hst, indicator_of_mem (⟨ha, hst⟩ : s ∈ Ioo a t)]
  · rw [indicator_of_notMem hst, indicator_of_notMem (fun h : s ∈ Ioo a t ↦ hst h.2)]

private lemma triangle_slice_right_eq {E : Type*} {b s : ℝ} (f : ℝ → ℝ → E) [Zero E]
    {t : ℝ} (hb : t < b) :
    {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.1 p.2) (t, s) =
      (Ioo s b).indicator (fun r ↦ f r s) t := by
  by_cases hst : s < t
  · rw [indicator_of_mem hst, indicator_of_mem (⟨hst, hb⟩ : t ∈ Ioo s b)]
  · rw [indicator_of_notMem hst, indicator_of_notMem (fun h : t ∈ Ioo s b ↦ hst h.1)]

private lemma triangle_aestronglyMeasurable_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {f : ℝ → ℝ → E}
    (hf : AEStronglyMeasurable ({p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.1 p.2))
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)))) :
    AEStronglyMeasurable (fun t ↦ ∫ s in Ioo a t, f t s) (volume.restrict (Ioo a b)) := by
  refine hf.integral_prod_right'.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  calc ∫ s, {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.1 p.2) (t, s)
        ∂(volume.restrict (Ioo a b))
      = ∫ s, (Ioo a t).indicator (f t) s ∂(volume.restrict (Ioo a b)) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact triangle_slice_left_eq f hs.1
    _ = ∫ s in Ioo a t, f t s := by
        rw [integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le)]

private lemma triangle_integrable_and_swap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {f : ℝ → ℝ → E}
    (hf : Integrable ({p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.1 p.2))
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)))) :
    IntegrableOn (fun t ↦ ∫ s in Ioo a t, f t s) (Ioo a b) ∧
      (∫ t in Ioo a b, ∫ s in Ioo a t, f t s) =
        ∫ s in Ioo a b, ∫ t in Ioo s b, f t s := by
  have hL : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      ∫ s, {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.1 p.2) (t, s)
          ∂(volume.restrict (Ioo a b)) =
        ∫ s in Ioo a t, f t s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    calc ∫ s, {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.1 p.2) (t, s)
          ∂(volume.restrict (Ioo a b))
        = ∫ s, (Ioo a t).indicator (f t) s ∂(volume.restrict (Ioo a b)) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact triangle_slice_left_eq f hs.1
      _ = ∫ s in Ioo a t, f t s := by
          rw [integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le)]
  have hR : ∀ᵐ s ∂(volume.restrict (Ioo a b)),
      ∫ t, {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.1 p.2) (t, s)
          ∂(volume.restrict (Ioo a b)) =
        ∫ t in Ioo s b, f t s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    calc ∫ t, {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.1 p.2) (t, s)
          ∂(volume.restrict (Ioo a b))
        = ∫ t, (Ioo s b).indicator (fun r ↦ f r s) t ∂(volume.restrict (Ioo a b)) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact triangle_slice_right_eq f ht.2
      _ = ∫ t in Ioo s b, f t s := by
          rw [integral_indicator measurableSet_Ioo,
            Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)]
  refine ⟨hf.integral_prod_left.congr hL, ?_⟩
  rw [← integral_congr_ae hL,
    integral_integral_swap (f := fun t s ↦ {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.1 p.2)
      (t, s)) hf, ← integral_congr_ae hR]

private lemma integrableOn_rpow_sub_const_Ioo {β s b : ℝ} (hβ : 0 < β) (hsb : s ≤ b) :
    IntegrableOn (fun t : ℝ ↦ (t - s) ^ (β - 1)) (Ioo s b) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β - 1)) volume 0 (b - s) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (t - s) ^ (β - 1)) volume s b := by
    simpa [sub_self] using (h0.comp_sub_right s)
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hsb).mp h1

private lemma integral_rpow_sub_const_Ioo {β s b : ℝ} (hβ : 0 < β) (hsb : s ≤ b) :
    ∫ t in Ioo s b, (t - s) ^ (β - 1) = (b - s) ^ β / β := by
  rcases eq_or_lt_of_le hsb with rfl | _
  · simp [Real.zero_rpow hβ.ne']
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hsb,
      intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ (β - 1)) s, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero]

private lemma riemannLiouvilleIntegral_ae_integrable_of_integrableOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {β a b : ℝ} {f : ℝ → E}
    (hβ : 0 < β) (hf : IntegrableOn f (Ioo a b)) :
    (∀ᵐ t ∂(volume.restrict (Ioo a b)), RiemannLiouvilleIntegrable β a f t) ∧
      IntegrableOn (riemannLiouvilleIntegral β a f) (Ioo a b) := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let K0 : ℝ → ℝ → E := fun t s ↦ ((t - s) ^ (β - 1) / Real.Gamma β) • f s
  let K : ℝ × ℝ → E := {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ K0 p.1 p.2)
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ measurableSet_triangle
    have hm : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (β - 1) / Real.Gamma β :=
      ((measurable_fst.sub measurable_snd).pow_const _).div_const _
    exact hm.aestronglyMeasurable.smul hf.aestronglyMeasurable.comp_snd
  have hK_prod : Integrable K (μ.prod μ) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Ioo s b ⊆ Ioo a b := Ioo_subset_Ioo_left hs.1.le
      have hint_s : Integrable ((Ioo s b).indicator (fun t ↦ K0 t s)) μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact ((integrableOn_rpow_sub_const_Ioo hβ hs.2.le).div_const _).smul_const (f s)
      exact hint_s.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact (triangle_slice_right_eq K0 ht.2).symm)
    · have hdom : Integrable (fun s ↦ ((b - a) ^ β / Real.Gamma (β + 1)) * ‖f s‖) μ :=
        hf.norm.const_mul _
      have hmeas_prod : AEStronglyMeasurable (fun s ↦ ∫ t, ‖K (t, s)‖ ∂μ) μ := by
        simpa [Prod.swap] using hK_meas.norm.prod_swap.integral_prod_right'
      refine hdom.mono' hmeas_prod ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsub : Ioo s b ⊆ Ioo a b := Ioo_subset_Ioo_left hs.1.le
      have hnn : 0 ≤ ∫ t, ‖K (t, s)‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have heq : ∫ t, ‖K (t, s)‖ ∂μ =
          (∫ t in Ioo s b, (t - s) ^ (β - 1) / Real.Gamma β) * ‖f s‖ := by
        calc ∫ t, ‖K (t, s)‖ ∂μ
            = ∫ t, (Ioo s b).indicator
                (fun t ↦ ((t - s) ^ (β - 1) / Real.Gamma β) * ‖f s‖) t ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              dsimp only [K]
              rw [triangle_slice_right_eq K0 ht.2, norm_indicator_eq_indicator_norm]
              by_cases hts : t ∈ Ioo s b
              · have hts_pos : 0 < t - s := sub_pos.mpr hts.1
                simp [K0, indicator_of_mem hts, norm_smul,
                  abs_of_pos (Real.rpow_pos_of_pos hts_pos _), abs_of_pos hG]
              · simp [indicator_of_notMem hts]
          _ = ∫ t in Ioo s b, ((t - s) ^ (β - 1) / Real.Gamma β) * ‖f s‖ := by
              rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
          _ = _ := integral_mul_const _ _
      rw [heq, integral_div, integral_rpow_sub_const_Ioo hβ hs.2.le]
      have hle_len : (b - s) ^ β ≤ (b - a) ^ β :=
        Real.rpow_le_rpow (sub_nonneg.mpr hs.2.le) (by linarith [hs.1]) hβ.le
      calc (b - s) ^ β / β / Real.Gamma β * ‖f s‖
          = (b - s) ^ β / (β * Real.Gamma β) * ‖f s‖ := by ring
        _ ≤ (b - a) ^ β / (β * Real.Gamma β) * ‖f s‖ := by
            have hden : 0 ≤ β * Real.Gamma β := mul_nonneg hβ.le hG.le
            gcongr
        _ = (b - a) ^ β / Real.Gamma (β + 1) * ‖f s‖ := by rw [← Real.Gamma_add_one hβ.ne']
  obtain ⟨hslice_t, -⟩ := (integrable_prod_iff hK_meas).mp hK_prod
  obtain ⟨hint_left, -⟩ := triangle_integrable_and_swap hK_prod
  refine ⟨?_, ?_⟩
  · filter_upwards [hslice_t, ae_restrict_mem measurableSet_Ioo] with t ht_int ht_mem
    have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht_mem.2.le
    have hind : Integrable ((Ioo a t).indicator (K0 t)) μ := by
      refine ht_int.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact triangle_slice_left_eq K0 hs.1
    rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
      Measure.restrict_restrict_of_subset hsub] at hind
    exact (riemannLiouvilleIntegrable_iff).mpr hind
  · refine hint_left.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    rw [riemannLiouvilleIntegral_def]

private lemma tendsto_caputoApprox_of_integrableOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α a b t : ℝ} {f : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : t ∈ Ioo a b) (hf : IntegrableOn f (Ioo a b))
    (hdom : RiemannLiouvilleIntegrable (1 - α) a (fun s ↦ ‖f s‖) t) :
    (∀ ε > 0, ‖∫ s in Ioo a t, caputoApproxKernel α ε (t - s) • f s‖ ≤
        riemannLiouvilleIntegral (1 - α) a (fun s ↦ ‖f s‖) t) ∧
      Tendsto (fun n : ℕ ↦
          ∫ s in Ioo a t, caputoApproxKernel α (((n : ℝ) + 1)⁻¹) (t - s) • f s)
        atTop (𝓝 (riemannLiouvilleIntegral (1 - α) a f t)) := by
  have hsub : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2.le
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo a t)) :=
    hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)
  rw [riemannLiouvilleIntegrable_iff] at hdom
  change Integrable _ (volume.restrict (Ioo a t)) at hdom
  have hdom_int : Integrable (fun s ↦ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * ‖f s‖)
      (volume.restrict (Ioo a t)) := by
    simpa [smul_eq_mul] using hdom
  have hmeas_eps : ∀ ε > 0, AEStronglyMeasurable
      (fun s ↦ caputoApproxKernel α ε (t - s) • f s) (volume.restrict (Ioo a t)) := by
    intro ε _
    have hm : Measurable fun s ↦ caputoApproxKernel α ε (t - s) :=
      (((measurable_const.sub measurable_id).add measurable_const).pow_const _).div_const _
    exact hm.aestronglyMeasurable.smul hf_meas
  have hbound : ∀ ε > 0, ∀ᵐ s ∂(volume.restrict (Ioo a t)),
      ‖caputoApproxKernel α ε (t - s) • f s‖ ≤
        ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * ‖f s‖ := by
    intro ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hk_nn : 0 ≤ caputoApproxKernel α ε (t - s) :=
      caputoApproxKernel_nonneg hα1 hε hts.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk_nn]
    have hkle : caputoApproxKernel α ε (t - s) ≤ (t - s) ^ (-α) / Real.Gamma (1 - α) :=
      caputoApproxKernel_le_rpow hα0 hα1 hε hts
    rw [show (1 - α) - 1 = -α by ring]
    exact mul_le_mul_of_nonneg_right hkle (norm_nonneg _)
  refine ⟨?_, ?_⟩
  · intro ε hε
    have hle := norm_integral_le_of_norm_le hdom_int (hbound ε hε)
    simpa only [riemannLiouvilleIntegral_def, smul_eq_mul] using hle
  · rw [riemannLiouvilleIntegral_def]
    refine tendsto_integral_of_dominated_convergence
      (fun s ↦ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * ‖f s‖)
      (fun n ↦ hmeas_eps (((n : ℝ) + 1)⁻¹) (by positivity))
      hdom_int (fun n ↦ hbound (((n : ℝ) + 1)⁻¹) (by positivity)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [← one_div] using tendsto_one_div_add_atTop_nhds_zero_nat
    have hadd : Tendsto (fun n : ℕ ↦ t - s + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (t - s + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at hadd
    have hrpow : Tendsto (fun n : ℕ ↦ (t - s + ((n : ℝ) + 1)⁻¹) ^ (-α))
        atTop (𝓝 ((t - s) ^ (-α))) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl hts.ne')).tendsto.comp hadd
    have hlim_k : Tendsto (fun n : ℕ ↦ caputoApproxKernel α (((n : ℝ) + 1)⁻¹) (t - s))
        atTop (𝓝 ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α))) := by
      rw [show (1 - α) - 1 = -α by ring]
      exact hrpow.div_const (Real.Gamma (1 - α))
    exact hlim_k.smul_const (f s)

end KernelAndTonelli

/-! ### Continuous Caputo Fractional Comparison Principle -/

section ComparisonPrinciple

private lemma caputoDeriv_sub_ae_of_absolutelyContinuous {α T : ℝ} {u w : ℝ → ℝ}
    (hα1 : α < 1) (hT : 0 < T)
    (hu : AbsolutelyContinuousOnInterval u 0 T) (hw : AbsolutelyContinuousOnInterval w 0 T) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      caputoDeriv α 0 (fun s ↦ u s - w s) t = caputoDeriv α 0 u t - caputoDeriv α 0 w t := by
  have hu_int : IntegrableOn (deriv u) (Ioo 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hu.intervalIntegrable_deriv
  have hw_int : IntegrableOn (deriv w) (Ioo 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hw.intervalIntegrable_deriv
  obtain ⟨hu_rl, -⟩ :=
    riemannLiouvilleIntegral_ae_integrable_of_integrableOn (β := 1 - α) (by linarith) hu_int
  obtain ⟨hw_rl, -⟩ :=
    riemannLiouvilleIntegral_ae_integrable_of_integrableOn (β := 1 - α) (by linarith) hw_int
  have hderiv_sub : deriv (fun s ↦ u s - w s) =ᵐ[volume.restrict (Ioo 0 T)]
      fun s ↦ deriv u s - deriv w s := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hu.ae_differentiableAt, hw.ae_differentiableAt] with s hsu hsw hs_mem
    have hs_uIcc : s ∈ uIcc 0 T := uIcc_of_le hT.le ▸ Ioo_subset_Icc_self hs_mem
    exact ((hsu hs_uIcc).hasDerivAt.sub (hsw hs_uIcc).hasDerivAt).deriv
  filter_upwards [hu_rl, hw_rl, ae_restrict_mem measurableSet_Ioo] with t htu htw ht_mem
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht_mem.2.le
  have hderiv_sub_t : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)),
      ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv (fun r ↦ u r - w r) s =
        ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • (deriv u s - deriv w s) := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hderiv_sub] with s hs
    rw [hs]
  have hsub_rl : riemannLiouvilleIntegral (1 - α) 0 (fun r ↦ deriv u r - deriv w r) t =
      riemannLiouvilleIntegral (1 - α) 0 (deriv u) t -
        riemannLiouvilleIntegral (1 - α) 0 (deriv w) t :=
    riemannLiouvilleIntegral_sub htu htw
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def, integral_congr_ae hderiv_sub_t,
    ← riemannLiouvilleIntegral_def (1 - α) 0 (fun r ↦ deriv u r - deriv w r) t,
    hsub_rl, caputoDeriv_def, caputoDeriv_def]

private lemma caputoApprox_ibp_of_hasIntegrableTimeDerivOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {α T t ε : ℝ} {u u' : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hu : HasIntegrableTimeDerivOn u u' 0 T)
    (ht : t ∈ Ioo 0 T) (hε : 0 < ε) :
    (∫ r in Ioo 0 t, caputoApproxKernel α ε (t - r) • u' r) =
      caputoApproxKernel α ε 0 • u t - caputoApproxKernel α ε t • u 0 -
        ∫ r in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - r) • u r := by
  let μt : Measure ℝ := volume.restrict (Ioo 0 t)
  have hu'_t : IntegrableOn u' (Ioo 0 t) := hu.1.mono_set (Ioo_subset_Ioo_right ht.2.le)
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    (hu.continuousOn hT.le).mono (Icc_subset_Icc_right ht.2.le)
  have hk_neg_cont : ContinuousOn (fun r ↦ caputoApproxKernelNegDeriv α ε (t - r)) (Icc 0 t) :=
    continuousOn_caputoApproxKernelNegDeriv_sub_left hε le_rfl
  have hint_ku : IntegrableOn (fun r ↦ caputoApproxKernelNegDeriv α ε (t - r) • u r) (Ioo 0 t) :=
    (hk_neg_cont.smul hu_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_ku' : IntegrableOn (fun r ↦ caputoApproxKernel α ε (t - r) • u' r) (Ioo 0 t) := by
    have hk_meas : AEStronglyMeasurable (fun r ↦ caputoApproxKernel α ε (t - r) • u' r) μt :=
      (((continuousOn_caputoApproxKernel_sub_left hε le_rfl).mono
        Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).smul
        hu'_t.aestronglyMeasurable
    refine (hu'_t.norm.const_mul (caputoApproxKernel α ε 0)).mono' hk_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have htr : 0 ≤ t - r := (sub_pos.mpr hr.2).le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (caputoApproxKernel_nonneg hα1 hε htr)]
    exact mul_le_mul_of_nonneg_right (caputoApproxKernel_antitone_r hα0 hα1 hε le_rfl htr)
      (norm_nonneg _)
  have hint_const_u' : IntegrableOn (fun r ↦ caputoApproxKernel α ε t • u' r) (Ioo 0 t) :=
    hu'_t.smul _
  have hsplit_k : ∀ r ∈ Ioo 0 t,
      caputoApproxKernel α ε (t - r) • u' r =
        caputoApproxKernel α ε t • u' r +
          ∫ s in Ioo 0 r, caputoApproxKernelNegDeriv α ε (t - s) • u' r := by
    intro r hr
    have hk_int := integral_caputoApproxKernelNegDeriv_left (α := α) hε hr.1.le hr.2.le
    rw [integral_smul_const, hk_int, sub_smul, add_sub_cancel]
  have hint_dbl : IntegrableOn
      (fun r ↦ ∫ s in Ioo 0 r, caputoApproxKernelNegDeriv α ε (t - s) • u' r) (Ioo 0 t) :=
    (hint_ku'.sub hint_const_u').congr_fun (fun r hr ↦ by
      change caputoApproxKernel α ε (t - r) • u' r - caputoApproxKernel α ε t • u' r = _
      rw [hsplit_k r hr, add_sub_cancel_left]) measurableSet_Ioo
  let f : ℝ → ℝ → E := fun r s ↦ caputoApproxKernelNegDeriv α ε (t - s) • u' r
  let F : ℝ × ℝ → E := {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ f p.1 p.2)
  have hF_meas : AEStronglyMeasurable F (μt.prod μt) := by
    refine AEStronglyMeasurable.indicator ?_ measurableSet_triangle
    have hm : Measurable fun p : ℝ × ℝ ↦ caputoApproxKernelNegDeriv α ε (t - p.2) :=
      (((measurable_const.sub measurable_snd).add measurable_const).pow_const _).const_mul _
        |>.div_const _
    exact hm.aestronglyMeasurable.smul hu'_t.aestronglyMeasurable.comp_fst
  have hF_prod : Integrable F (μt.prod μt) := by
    rw [integrable_prod_iff hF_meas]
    have hslice_int : ∀ r ∈ Ioo 0 t, Integrable (fun s ↦ F (r, s)) μt := by
      intro r hr
      have hsub : Ioo 0 r ⊆ Ioo 0 t := Ioo_subset_Ioo_right hr.2.le
      have hind : Integrable ((Ioo 0 r).indicator (f r)) μt := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact ((hk_neg_cont.mono (Icc_subset_Icc_right hr.2.le)).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self).smul_const (u' r)
      exact hind.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact (triangle_slice_left_eq f hs.1).symm)
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr; exact hslice_int r hr,
      ?_⟩
    have hdom : Integrable (fun r ↦ (t * caputoApproxKernelNegDeriv α ε 0) * ‖u' r‖) μt :=
      hu'_t.norm.const_mul _
    refine hdom.mono' hF_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hconst_int : Integrable (fun _ : ℝ ↦ caputoApproxKernelNegDeriv α ε 0 * ‖u' r‖) μt :=
      integrableOn_const measure_Ioo_lt_top.ne
    have hle_slice : ∫ s, ‖F (r, s)‖ ∂μt ≤
        ∫ _ in Ioo 0 t, caputoApproxKernelNegDeriv α ε 0 * ‖u' r‖ := by
      refine integral_mono_ae (hslice_int r hr).norm hconst_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [F]
      rw [triangle_slice_left_eq f hs.1]
      by_cases hsr : s < r
      · have hts : 0 ≤ t - s := (sub_pos.mpr hs.2).le
        rw [indicator_of_mem (⟨hs.1, hsr⟩ : s ∈ Ioo 0 r)]
        dsimp only [f]
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (caputoApproxKernelNegDeriv_nonneg hα0 hα1 hε hts)]
        exact mul_le_mul_of_nonneg_right
          (caputoApproxKernelNegDeriv_antitone_r hα0 hα1 hε le_rfl hts) (norm_nonneg _)
      · rw [indicator_of_notMem (fun h : s ∈ Ioo 0 r ↦ hsr h.2), norm_zero]
        exact mul_nonneg (caputoApproxKernelNegDeriv_nonneg hα0 hα1 hε le_rfl) (norm_nonneg _)
    calc ∫ s, ‖F (r, s)‖ ∂μt
        ≤ ∫ _ in Ioo 0 t, caputoApproxKernelNegDeriv α ε 0 * ‖u' r‖ := hle_slice
      _ = (t * caputoApproxKernelNegDeriv α ε 0) * ‖u' r‖ := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht.1.le, sub_zero]; ring
  obtain ⟨-, hswap⟩ := triangle_integrable_and_swap hF_prod
  have h1 : ∫ r in Ioo 0 t, caputoApproxKernel α ε t • u' r =
      caputoApproxKernel α ε t • (u t - u 0) := by
    rw [integral_smul, hu.2.1 t (Ioo_subset_Icc_self ht), add_sub_cancel_left]
  have h2 : ∫ r in Ioo 0 t, ∫ s in Ioo 0 r, caputoApproxKernelNegDeriv α ε (t - s) • u' r =
      (caputoApproxKernel α ε 0 - caputoApproxKernel α ε t) • u t -
        ∫ s in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - s) • u s := by
    have hR : ∫ s in Ioo 0 t, ∫ r in Ioo s t, f r s =
        ∫ s in Ioo 0 t, (caputoApproxKernelNegDeriv α ε (t - s) • u t -
          caputoApproxKernelNegDeriv α ε (t - s) • u s) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      dsimp only [f]
      rw [integral_smul]
      have hi0T : IntervalIntegrable u' volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hu.1
      have hs_uIcc : s ∈ uIcc 0 T :=
        uIcc_of_le hT.le ▸ ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
      have ht_uIcc : t ∈ uIcc 0 T := uIcc_of_le hT.le ▸ Ioo_subset_Icc_self ht
      have h_int_st : ∫ r in Ioo s t, u' r = u t - u s := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le,
          ← intervalIntegral.integral_interval_sub_left
            (hi0T.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_uIcc))
            (hi0T.mono_set (uIcc_subset_uIcc left_mem_uIcc hs_uIcc)),
          intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le hs.1.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
          hu.2.1 t (Ioo_subset_Icc_self ht), hu.2.1 s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩]
        abel
      rw [h_int_st, smul_sub]
    have hint_ut : IntegrableOn (fun s ↦ caputoApproxKernelNegDeriv α ε (t - s) • u t) (Ioo 0 t) :=
      (hk_neg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).smul_const (u t)
    calc ∫ r in Ioo 0 t, ∫ s in Ioo 0 r, caputoApproxKernelNegDeriv α ε (t - s) • u' r
        = ∫ s in Ioo 0 t, ∫ r in Ioo s t, f r s := hswap
      _ = ∫ s in Ioo 0 t, (caputoApproxKernelNegDeriv α ε (t - s) • u t -
            caputoApproxKernelNegDeriv α ε (t - s) • u s) := hR
      _ = (caputoApproxKernel α ε 0 - caputoApproxKernel α ε t) • u t -
            ∫ s in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - s) • u s := by
          rw [integral_sub hint_ut hint_ku, integral_smul_const,
            integral_caputoApproxKernelNegDeriv_left hε ht.1.le le_rfl, sub_self]
  calc ∫ r in Ioo 0 t, caputoApproxKernel α ε (t - r) • u' r
      = ∫ r in Ioo 0 t, (caputoApproxKernel α ε t • u' r +
          ∫ s in Ioo 0 r, caputoApproxKernelNegDeriv α ε (t - s) • u' r) :=
        setIntegral_congr_fun measurableSet_Ioo hsplit_k
    _ = (∫ r in Ioo 0 t, caputoApproxKernel α ε t • u' r) +
          ∫ r in Ioo 0 t, ∫ s in Ioo 0 r, caputoApproxKernelNegDeriv α ε (t - s) • u' r :=
        integral_add hint_const_u' hint_dbl
    _ = caputoApproxKernel α ε 0 • u t - caputoApproxKernel α ε t • u 0 -
          ∫ r in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - r) • u r := by
        rw [h1, h2, smul_sub, sub_smul]; abel

private lemma caputoApprox_posPart_lower_bound {α T ε : ℝ} {v : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hv : AbsolutelyContinuousOnInterval v 0 T)
    (hv0 : v 0 ≤ 0) (hε : 0 < ε) :
    (1 / 2 : ℝ) * ∫ t in Ioo 0 T, caputoApproxKernel α ε t * (max (v t) 0) ^ 2 ≤
      ∫ t in Ioo 0 T, max (v t) 0 *
        ∫ s in Ioo 0 t, caputoApproxKernel α ε (t - s) * deriv v s := by
  let vPlus : ℝ → ℝ := fun t ↦ max (v t) 0
  let D : ℝ → ℝ := fun t ↦ ∫ s in Ioo 0 t, caputoApproxKernel α ε (t - s) * deriv v s
  have hv_der : HasIntegrableTimeDerivOn v (deriv v) 0 T :=
    AbsolutelyContinuousOnInterval.hasIntegrableTimeDerivOn hT.le hv
  have hv_cont : ContinuousOn v (Icc 0 T) := uIcc_of_le hT.le ▸ hv.continuousOn
  have hvPlus_cont : ContinuousOn vPlus (Icc 0 T) := hv_cont.sup continuousOn_const
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hvPlus_cont
  have hpt : ∀ t ∈ Ioo 0 T,
      (1 / 2 : ℝ) * caputoApproxKernel α ε 0 * (vPlus t) ^ 2 +
          (1 / 2 : ℝ) * caputoApproxKernel α ε t * (vPlus t) ^ 2 -
          (1 / 2 : ℝ) * (∫ s in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - s) * (vPlus s) ^ 2) ≤
        vPlus t * D t := by
    intro t ht
    have hibp := caputoApprox_ibp_of_hasIntegrableTimeDerivOn hα0 hα1 hT hv_der ht hε
    simp only [smul_eq_mul] at hibp
    have hk_neg_cont : ContinuousOn (fun s ↦ caputoApproxKernelNegDeriv α ε (t - s)) (Icc 0 t) :=
      continuousOn_caputoApproxKernelNegDeriv_sub_left hε le_rfl
    have hv_t_cont := hv_cont.mono (Icc_subset_Icc_right ht.2.le)
    have hvP_t_cont := hvPlus_cont.mono (Icc_subset_Icc_right ht.2.le)
    have hint_s_sq : IntegrableOn
        (fun s ↦ caputoApproxKernelNegDeriv α ε (t - s) * (vPlus s) ^ 2) (Ioo 0 t) :=
      (hk_neg_cont.mul (hvP_t_cont.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_t_sq : IntegrableOn
        (fun s ↦ caputoApproxKernelNegDeriv α ε (t - s) * (vPlus t) ^ 2) (Ioo 0 t) :=
      (hk_neg_cont.mul continuousOn_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hv_mul_vPlus : v t * vPlus t = (vPlus t) ^ 2 := by
      rcases le_total (v t) 0 with h | h <;> simp [vPlus, h, sq]
    have h0_nn : 0 ≤ -(caputoApproxKernel α ε t * v 0 * vPlus t) := by
      have hkv := mul_nonneg (caputoApproxKernel_nonneg hα1 hε ht.1.le) (le_max_right (v t) 0)
      linarith [mul_nonpos_of_nonneg_of_nonpos hkv hv0]
    have hint_le : ∫ s in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - s) * (v s * vPlus t) ≤
        (1 / 2 : ℝ) * (∫ s in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - s) * (vPlus s) ^ 2) +
          (1 / 2 : ℝ) * caputoApproxKernel α ε 0 * (vPlus t) ^ 2 -
          (1 / 2 : ℝ) * caputoApproxKernel α ε t * (vPlus t) ^ 2 := by
      have hmono : ∫ s in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - s) * (v s * vPlus t) ≤
          ∫ s in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - s) *
            (((vPlus s) ^ 2 + (vPlus t) ^ 2) / 2) := by
        refine setIntegral_mono_on
          ((hk_neg_cont.mul (hv_t_cont.mul continuousOn_const)).integrableOn_Icc.mono_set
            Ioo_subset_Icc_self)
          ((hk_neg_cont.mul (((hvP_t_cont.pow 2).add continuousOn_const).div_const
            2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo fun s hs ↦ ?_
        have h1 : v s * vPlus t ≤ vPlus s * vPlus t :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (le_max_right _ _)
        have h2 : vPlus s * vPlus t ≤ ((vPlus s) ^ 2 + (vPlus t) ^ 2) / 2 := by
          nlinarith [sq_nonneg (vPlus s - vPlus t)]
        exact mul_le_mul_of_nonneg_left (h1.trans h2)
          (caputoApproxKernelNegDeriv_nonneg hα0 hα1 hε (sub_pos.mpr hs.2).le)
      have hcongr : EqOn (fun s ↦ caputoApproxKernelNegDeriv α ε (t - s) *
            (((vPlus s) ^ 2 + (vPlus t) ^ 2) / 2))
          (fun s ↦ (1 / 2 : ℝ) * (caputoApproxKernelNegDeriv α ε (t - s) * (vPlus s) ^ 2) +
            (1 / 2 : ℝ) * (caputoApproxKernelNegDeriv α ε (t - s) * (vPlus t) ^ 2))
          (Ioo 0 t) := fun s _ ↦ by ring
      have hsplit : ∫ s in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - s) *
            (((vPlus s) ^ 2 + (vPlus t) ^ 2) / 2) =
          (1 / 2 : ℝ) * (∫ s in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - s) * (vPlus s) ^ 2) +
            (1 / 2 : ℝ) * caputoApproxKernel α ε 0 * (vPlus t) ^ 2 -
            (1 / 2 : ℝ) * caputoApproxKernel α ε t * (vPlus t) ^ 2 := by
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
          integral_add (hint_s_sq.const_mul _) (hint_t_sq.const_mul _), integral_const_mul,
          integral_const_mul, integral_mul_const,
          integral_caputoApproxKernelNegDeriv_left hε ht.1.le le_rfl, sub_self]; ring
      exact hmono.trans_eq hsplit
    have hmul : vPlus t * D t = caputoApproxKernel α ε 0 * (vPlus t) ^ 2 -
        caputoApproxKernel α ε t * v 0 * vPlus t -
        ∫ s in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - s) * (v s * vPlus t) := by
      have hcongr : ∫ s in Ioo 0 t, vPlus t * (caputoApproxKernelNegDeriv α ε (t - s) * v s) =
          ∫ s in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - s) * (v s * vPlus t) :=
        setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
      dsimp only [D]; rw [hibp, mul_sub, mul_sub, ← integral_const_mul, hcongr]
      linear_combination (caputoApproxKernel α ε 0) * hv_mul_vPlus
    linarith
  have hfin_μT : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp⟩
  have hhae : ∀ᵐ p ∂((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))),
      p.1 ∈ Ioo 0 T ∧ p.2 ∈ Ioo 0 T := by
    rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  let G0 : ℝ → ℝ → ℝ := fun t s ↦ caputoApproxKernelNegDeriv α ε (t - s) * (vPlus s) ^ 2
  have hG_meas : AEStronglyMeasurable
      ({p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ G0 p.1 p.2))
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
    refine AEStronglyMeasurable.indicator ?_ measurableSet_triangle
    have hm1 : Measurable fun p : ℝ × ℝ ↦ caputoApproxKernelNegDeriv α ε (p.1 - p.2) :=
      (((measurable_fst.sub measurable_snd).add measurable_const).pow_const _).const_mul _
        |>.div_const _
    have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (vPlus p.2) ^ 2)
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) :=
      (((hvPlus_cont.pow 2).mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo).comp_snd
    exact hm1.aestronglyMeasurable.mul hm2
  have hG_int : Integrable ({p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ G0 p.1 p.2))
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
    refine (integrable_const (caputoApproxKernelNegDeriv α ε 0 * M ^ 2)).mono' hG_meas ?_
    filter_upwards [hhae] with p hp
    by_cases hlt : p.2 < p.1
    · have h12 : 0 ≤ p.1 - p.2 := (sub_pos.mpr hlt).le
      have hv_le : (vPlus p.2) ^ 2 ≤ M ^ 2 := by
        have hM2 := hM p.2 (Ioo_subset_Icc_self hp.2); rw [Real.norm_eq_abs] at hM2
        nlinarith [sq_abs (vPlus p.2), abs_nonneg (vPlus p.2)]
      rw [indicator_of_mem hlt]; dsimp only [G0]
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (caputoApproxKernelNegDeriv_nonneg hα0 hα1 hε h12),
        abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (caputoApproxKernelNegDeriv_antitone_r hα0 hα1 hε le_rfl h12) hv_le
        (sq_nonneg _) (caputoApproxKernelNegDeriv_nonneg hα0 hα1 hε le_rfl)
    · rw [indicator_of_notMem hlt, norm_zero]
      exact mul_nonneg (caputoApproxKernelNegDeriv_nonneg hα0 hα1 hε le_rfl) (sq_nonneg _)
  let H0 : ℝ → ℝ → ℝ := fun t s ↦ caputoApproxKernel α ε (t - s) * deriv v s
  have hH_meas : AEStronglyMeasurable
      ({p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ H0 p.1 p.2))
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
    refine AEStronglyMeasurable.indicator ?_ measurableSet_triangle
    have hm1 : Measurable fun p : ℝ × ℝ ↦ caputoApproxKernel α ε (p.1 - p.2) :=
      (((measurable_fst.sub measurable_snd).add measurable_const).pow_const _).div_const _
    exact hm1.aestronglyMeasurable.mul hv_der.1.aestronglyMeasurable.comp_snd
  have hH_int : Integrable ({p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ H0 p.1 p.2))
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) := by
    refine ((hv_der.1.norm.const_mul (caputoApproxKernel α ε 0)).comp_snd
      (volume.restrict (Ioo 0 T))).mono' hH_meas ?_
    filter_upwards [hhae] with p _
    by_cases hlt : p.2 < p.1
    · have h12 : 0 ≤ p.1 - p.2 := (sub_pos.mpr hlt).le
      rw [indicator_of_mem hlt]; dsimp only [H0]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (caputoApproxKernel_nonneg hα1 hε h12)]
      exact mul_le_mul_of_nonneg_right (caputoApproxKernel_antitone_r hα0 hα1 hε le_rfl h12)
        (abs_nonneg _)
    · rw [indicator_of_notMem hlt, norm_zero]
      exact mul_nonneg (caputoApproxKernel_nonneg hα1 hε le_rfl) (norm_nonneg _)
  obtain ⟨hD_int, -⟩ := triangle_integrable_and_swap hH_int
  obtain ⟨hG_left_int, hfubini_G⟩ := triangle_integrable_and_swap hG_int
  have hvD_int : IntegrableOn (fun t ↦ vPlus t * D t) (Ioo 0 T) :=
    hD_int.bdd_mul (c := M)
      ((hvPlus_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact hM t (Ioo_subset_Icc_self ht))
  have hint_0 : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * caputoApproxKernel α ε 0 * (vPlus t) ^ 2)
      (Ioo 0 T) :=
    (continuousOn_const.mul (hvPlus_cont.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_t : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * caputoApproxKernel α ε t * (vPlus t) ^ 2)
      (Ioo 0 T) :=
    ((continuousOn_const.mul (continuousOn_caputoApproxKernel_id hε le_rfl)).mul
      (hvPlus_cont.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_G_left : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * (∫ s in Ioo 0 t, G0 t s)) (Ioo 0 T) :=
    hG_left_int.const_mul (1 / 2 : ℝ)
  have hmono_T : ∫ t in Ioo 0 T,
        ((1 / 2 : ℝ) * caputoApproxKernel α ε 0 * (vPlus t) ^ 2 +
          (1 / 2 : ℝ) * caputoApproxKernel α ε t * (vPlus t) ^ 2 -
          (1 / 2 : ℝ) * (∫ s in Ioo 0 t, G0 t s)) ≤
      ∫ t in Ioo 0 T, vPlus t * D t :=
    setIntegral_mono_on ((hint_0.add hint_t).sub hint_G_left) hvD_int measurableSet_Ioo hpt
  have hfubini : ∫ t in Ioo 0 T, ∫ s in Ioo 0 t, G0 t s =
      ∫ s in Ioo 0 T,
        (caputoApproxKernel α ε 0 - caputoApproxKernel α ε (T - s)) * (vPlus s) ^ 2 := by
    rw [hfubini_G]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    dsimp only [G0]; rw [integral_mul_const, integral_caputoApproxKernelNegDeriv_right hε hs.2.le]
  have hint_a : IntegrableOn (fun s ↦ caputoApproxKernel α ε 0 * (vPlus s) ^ 2) (Ioo 0 T) :=
    (continuousOn_const.mul (hvPlus_cont.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_b : IntegrableOn (fun s ↦ caputoApproxKernel α ε (T - s) * (vPlus s) ^ 2) (Ioo 0 T) :=
    ((continuousOn_caputoApproxKernel_sub_left hε le_rfl).mul
      (hvPlus_cont.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hcancel : (∫ t in Ioo 0 T, (1 / 2 : ℝ) * caputoApproxKernel α ε 0 * (vPlus t) ^ 2) -
      (∫ t in Ioo 0 T, (1 / 2 : ℝ) * (∫ s in Ioo 0 t, G0 t s)) =
      (1 / 2 : ℝ) * ∫ s in Ioo 0 T, caputoApproxKernel α ε (T - s) * (vPlus s) ^ 2 := by
    have h1 : ∫ t in Ioo 0 T, (1 / 2 : ℝ) * caputoApproxKernel α ε 0 * (vPlus t) ^ 2 =
        (1 / 2 : ℝ) * (∫ s in Ioo 0 T, caputoApproxKernel α ε 0 * (vPlus s) ^ 2) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
    have h2 : ∫ t in Ioo 0 T, (1 / 2 : ℝ) * (∫ s in Ioo 0 t, G0 t s) =
        (1 / 2 : ℝ) * ((∫ s in Ioo 0 T, caputoApproxKernel α ε 0 * (vPlus s) ^ 2) -
          (∫ s in Ioo 0 T, caputoApproxKernel α ε (T - s) * (vPlus s) ^ 2)) := by
      rw [integral_const_mul, hfubini, ← integral_sub hint_a hint_b]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
    rw [h1, h2]; ring
  have hrem_nn : 0 ≤ (1 / 2 : ℝ) * ∫ s in Ioo 0 T, caputoApproxKernel α ε (T - s) * (vPlus s) ^ 2 :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      mul_nonneg (caputoApproxKernel_nonneg hα1 hε (sub_pos.mpr hs.2).le) (sq_nonneg _))
  have hlhs_split : ∫ t in Ioo 0 T,
        ((1 / 2 : ℝ) * caputoApproxKernel α ε 0 * (vPlus t) ^ 2 +
          (1 / 2 : ℝ) * caputoApproxKernel α ε t * (vPlus t) ^ 2 -
          (1 / 2 : ℝ) * (∫ s in Ioo 0 t, G0 t s)) =
      ((∫ t in Ioo 0 T, (1 / 2 : ℝ) * caputoApproxKernel α ε 0 * (vPlus t) ^ 2) -
        (∫ t in Ioo 0 T, (1 / 2 : ℝ) * (∫ s in Ioo 0 t, G0 t s))) +
        (1 / 2 : ℝ) * (∫ t in Ioo 0 T, caputoApproxKernel α ε t * (vPlus t) ^ 2) := by
    have hsub1 := integral_sub (hint_0.add hint_t) hint_G_left
    have hadd1 := integral_add hint_0 hint_t
    simp only [Pi.add_apply] at hsub1 hadd1
    have hsplit_t : ∫ t in Ioo 0 T, (1 / 2 : ℝ) * caputoApproxKernel α ε t * (vPlus t) ^ 2 =
        (1 / 2 : ℝ) * (∫ t in Ioo 0 T, caputoApproxKernel α ε t * (vPlus t) ^ 2) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
    rw [hsub1, hadd1, hsplit_t]; ring
  rw [hlhs_split, hcancel] at hmono_T; dsimp only [D] at hmono_T; linarith

/-- **Continuous Caputo fractional comparison principle**: for $0 < \alpha < 1$, $T > 0$,
a time-dependent nonlinearity $g : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ monotone in its
second argument for each $t \in (0, T)$, and absolutely continuous functions
$u, w : \mathbb{R} \to \mathbb{R}$ on $[0, T]$ with $u(0) \le w(0)$ and
${}^C D_{0^+}^\alpha u(t) + g(t, u(t)) \le {}^C D_{0^+}^\alpha w(t) + g(t, w(t))$ a.e. on
$(0, T)$, we have $u(t) \le w(t)$ for all $t \in [0, T]$. -/
theorem caputoDeriv_le_of_monotone_sub_super {α T : ℝ} {g : ℝ → ℝ → ℝ} {u w : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hg : ∀ t ∈ Ioo 0 T, Monotone (g t))
    (hu : AbsolutelyContinuousOnInterval u 0 T) (hw : AbsolutelyContinuousOnInterval w 0 T)
    (h0 : u 0 ≤ w 0)
    (hle : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      caputoDeriv α 0 u t + g t (u t) ≤ caputoDeriv α 0 w t + g t (w t)) :
    ∀ t ∈ Icc 0 T, u t ≤ w t := by
  let v : ℝ → ℝ := fun t ↦ u t - w t
  let vPlus : ℝ → ℝ := fun t ↦ max (v t) 0
  have hv_ac : AbsolutelyContinuousOnInterval v 0 T := hu.sub hw
  have hv0 : v 0 ≤ 0 := sub_nonpos.mpr h0
  have hv_cont : ContinuousOn v (Icc 0 T) := uIcc_of_le hT.le ▸ hv_ac.continuousOn
  have hvPlus_cont : ContinuousOn vPlus (Icc 0 T) := hv_cont.sup continuousOn_const
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hvPlus_cont
  have hv_deriv_int : IntegrableOn (deriv v) (Ioo 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hv_ac.intervalIntegrable_deriv
  obtain ⟨hdom_ae, hdom_int⟩ :=
    riemannLiouvilleIntegral_ae_integrable_of_integrableOn (β := 1 - α) (by linarith)
      hv_deriv_int.norm
  have hsub_ae := caputoDeriv_sub_ae_of_absolutelyContinuous hα1 hT hu hw
  have hvPlus_cap_nonpos : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      vPlus t * caputoDeriv α 0 v t ≤ 0 := by
    filter_upwards [hle, hsub_ae, ae_restrict_mem measurableSet_Ioo] with t ht_le ht_sub ht_mem
    rw [ht_sub]
    rcases le_total (v t) 0 with hle0 | hgt0
    · simp [vPlus, hle0]
    · have hwu : w t ≤ u t := by linarith [show v t = u t - w t from rfl]
      have hg_le : g t (w t) ≤ g t (u t) := hg t ht_mem hwu
      exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (by linarith)
  let D : ℕ → ℝ → ℝ := fun n t ↦
    ∫ s in Ioo 0 t, caputoApproxKernel α (((n : ℝ) + 1)⁻¹) (t - s) * deriv v s
  have h_lower : ∀ n : ℕ,
      (1 / 2 : ℝ) * ∫ t in Ioo 0 T, caputoApproxKernel α 1 t * (vPlus t) ^ 2 ≤
        ∫ t in Ioo 0 T, vPlus t * D n t := by
    intro n
    have hε : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hε_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hmono_k : ∫ t in Ioo 0 T, caputoApproxKernel α 1 t * (vPlus t) ^ 2 ≤
        ∫ t in Ioo 0 T, caputoApproxKernel α (((n : ℝ) + 1)⁻¹) t * (vPlus t) ^ 2 :=
      setIntegral_mono_on
        (((continuousOn_caputoApproxKernel_id one_pos le_rfl).mul
          (hvPlus_cont.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (((continuousOn_caputoApproxKernel_id hε le_rfl).mul
          (hvPlus_cont.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        measurableSet_Ioo fun t ht ↦ mul_le_mul_of_nonneg_right
          (caputoApproxKernel_mono_eps hα0 hα1 hε hε_le ht.1.le) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hmono_k (by positivity)).trans
      (caputoApprox_posPart_lower_bound hα0 hα1 hT hv_ac hv0 hε)
  have hD_meas : ∀ n : ℕ, AEStronglyMeasurable (fun t ↦ vPlus t * D n t)
      (volume.restrict (Ioo 0 T)) := by
    intro n
    let μT : Measure ℝ := volume.restrict (Ioo 0 T)
    have hH_meas : AEStronglyMeasurable
        ({p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦
          caputoApproxKernel α (((n : ℝ) + 1)⁻¹) (p.1 - p.2) * deriv v p.2) (μT.prod μT) := by
      refine AEStronglyMeasurable.indicator ?_ measurableSet_triangle
      have hm1 : Measurable fun p : ℝ × ℝ ↦
          caputoApproxKernel α (((n : ℝ) + 1)⁻¹) (p.1 - p.2) :=
        (((measurable_fst.sub measurable_snd).add measurable_const).pow_const _).div_const _
      exact hm1.aestronglyMeasurable.mul hv_deriv_int.aestronglyMeasurable.comp_snd
    exact ((hvPlus_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      (triangle_aestronglyMeasurable_left hH_meas)
  have hM_nn : 0 ≤ M := (norm_nonneg (vPlus 0)).trans (hM 0 ⟨le_rfl, hT.le⟩)
  have hdom_T : Integrable (fun t ↦ M * riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ |deriv v s|) t)
      (volume.restrict (Ioo 0 T)) :=
    hdom_int.const_mul M
  have hbound_T : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ‖vPlus t * D n t‖ ≤ M * riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ |deriv v s|) t := by
    intro n
    filter_upwards [hdom_ae, ae_restrict_mem measurableSet_Ioo] with t ht_dom ht_mem
    obtain ⟨hb, -⟩ := tendsto_caputoApprox_of_integrableOn hα0 hα1 ht_mem hv_deriv_int
      (by simpa [Real.norm_eq_abs] using ht_dom)
    have hb_n := hb (((n : ℝ) + 1)⁻¹) (by positivity)
    simp only [smul_eq_mul, Real.norm_eq_abs] at hb_n
    rw [Real.norm_eq_abs, abs_mul]
    have hvP_le : |vPlus t| ≤ M := by
      simpa [Real.norm_eq_abs] using hM t (Ioo_subset_Icc_self ht_mem)
    exact mul_le_mul hvP_le hb_n (abs_nonneg _) hM_nn
  have hlim_pt : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      Tendsto (fun n : ℕ ↦ vPlus t * D n t) atTop (𝓝 (vPlus t * caputoDeriv α 0 v t)) := by
    filter_upwards [hdom_ae, ae_restrict_mem measurableSet_Ioo] with t ht_dom ht_mem
    obtain ⟨-, hlim⟩ := tendsto_caputoApprox_of_integrableOn hα0 hα1 ht_mem hv_deriv_int
      (by simpa [Real.norm_eq_abs] using ht_dom)
    rw [← caputoDeriv_def] at hlim
    simpa [D, smul_eq_mul] using tendsto_const_nhds.mul hlim
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ t in Ioo 0 T, vPlus t * D n t) atTop
      (𝓝 (∫ t in Ioo 0 T, vPlus t * caputoDeriv α 0 v t)) :=
    tendsto_integral_of_dominated_convergence _ hD_meas hdom_T hbound_T hlim_pt
  have hlhs_le : (1 / 2 : ℝ) * ∫ t in Ioo 0 T, caputoApproxKernel α 1 t * (vPlus t) ^ 2 ≤ 0 :=
    (ge_of_tendsto hlim_int (Eventually.of_forall h_lower)).trans
      (integral_nonpos_of_ae hvPlus_cap_nonpos)
  have hlhs_zero : ∫ t in Ioo 0 T, caputoApproxKernel α 1 t * (vPlus t) ^ 2 = 0 :=
    le_antisymm (by linarith) (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      mul_nonneg (caputoApproxKernel_nonneg hα1 one_pos ht.1.le) (sq_nonneg _))
  have hvPlus_zero_Ioo : ∀ t ∈ Ioo 0 T, vPlus t = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨t₀, ht₀, ht₀_ne⟩ := hne
    let f : ℝ → ℝ := fun t ↦ caputoApproxKernel α 1 t * (vPlus t) ^ 2
    have hf_cont : ContinuousOn f (Icc 0 T) :=
      (continuousOn_caputoApproxKernel_id one_pos le_rfl).mul (hvPlus_cont.pow 2)
    have hf_pos : 0 < f t₀ :=
      mul_pos (caputoApproxKernel_pos hα1 one_pos ht₀.1.le) (sq_pos_iff.mpr ht₀_ne)
    have hcontAt : ContinuousAt f t₀ :=
      (hf_cont.continuousWithinAt (Ioo_subset_Icc_self ht₀)).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.eventually_nhds_iff.mp (hcontAt.eventually (Ioi_mem_nhds (half_lt_self hf_pos)))
    let r := min (δ / 2) (min (t₀ / 2) ((T - t₀) / 2))
    have hr_pos : 0 < r := lt_min (half_pos hδ_pos)
      (lt_min (half_pos ht₀.1) (half_pos (sub_pos.mpr ht₀.2)))
    have hsub_ab : Ioo (t₀ - r) (t₀ + r) ⊆ Ioo 0 T := fun t ht ↦
      ⟨by linarith [ht.1, min_le_right (δ / 2) (min (t₀ / 2) ((T - t₀) / 2)),
          min_le_left (t₀ / 2) ((T - t₀) / 2)],
        by linarith [ht.2, min_le_right (δ / 2) (min (t₀ / 2) ((T - t₀) / 2)),
          min_le_right (t₀ / 2) ((T - t₀) / 2)]⟩
    have hf_int_Ioo : IntegrableOn f (Ioo 0 T) :=
      hf_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hmono1 : ∫ t in Ioo (t₀ - r) (t₀ + r), (f t₀ / 2) ≤ ∫ t in Ioo (t₀ - r) (t₀ + r), f t := by
      refine setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
        (hf_int_Ioo.mono_set hsub_ab) measurableSet_Ioo fun t ht ↦ ?_
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have hr_le : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      exact (hδ_ball hdist).le
    have hmono2 : ∫ t in Ioo (t₀ - r) (t₀ + r), f t ≤ ∫ t in Ioo 0 T, f t := by
      refine setIntegral_mono_set hf_int_Ioo ?_ hsub_ab.eventuallySubset
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t ht ↦
        mul_nonneg (caputoApproxKernel_nonneg hα1 one_pos ht.1.le) (sq_nonneg _)
    have hpos_int : 0 < ∫ t in Ioo (t₀ - r) (t₀ + r), (f t₀ / 2) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
      have hlen : 0 < (t₀ + r) - (t₀ - r) := by linarith
      positivity
    linarith
  intro t ht
  have hvPlus_t : vPlus t = 0 := by
    by_cases ht0 : t = 0
    · subst ht0; simp [vPlus, hv0]
    · by_cases htT : t = T
      · rw [htT]
        have hne : (𝓝[Ioo 0 T] T).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hT.ne]; exact ⟨hT.le, le_rfl⟩)
        have hlim0 : Tendsto vPlus (𝓝[Ioo 0 T] T) (𝓝 0) :=
          tendsto_const_nhds.congr'
            (eventually_nhdsWithin_of_forall fun y hy ↦ (hvPlus_zero_Ioo y hy).symm)
        exact tendsto_nhds_unique
          ((hvPlus_cont.continuousWithinAt ⟨hT.le, le_rfl⟩).mono Ioo_subset_Icc_self) hlim0
      · exact hvPlus_zero_Ioo t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htT⟩
  exact sub_nonpos.mp ((le_max_left (v t) 0).trans_eq hvPlus_t)

/-- **Caputo fractional comparison principle (subsolution/supersolution form)**: if $u$ is a
subsolution (${}^C D_{0^+}^\alpha u + g(t, u) \le 0$ a.e. on $(0, T)$) and $w$ is a supersolution
(${}^C D_{0^+}^\alpha w + g(t, w) \ge 0$ a.e. on $(0, T)$) with $u(0) \le w(0)$ and $g(t, \cdot)$
monotone for all $t \in (0, T)$, then $u(t) \le w(t)$ for all $t \in [0, T]$. -/
theorem caputoDeriv_comparison_on {α T : ℝ} {g : ℝ → ℝ → ℝ} {u w : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hg : ∀ t ∈ Ioo 0 T, Monotone (g t))
    (hu : AbsolutelyContinuousOnInterval u 0 T) (hw : AbsolutelyContinuousOnInterval w 0 T)
    (h0 : u 0 ≤ w 0)
    (hsub : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), caputoDeriv α 0 u t + g t (u t) ≤ 0)
    (hsup : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 ≤ caputoDeriv α 0 w t + g t (w t)) :
    ∀ t ∈ Icc 0 T, u t ≤ w t := by
  refine caputoDeriv_le_of_monotone_sub_super hα0 hα1 hT hg hu hw h0 ?_
  filter_upwards [hsub, hsup] with t h1 h2
  exact h1.trans h2

/-- **Autonomous Caputo fractional comparison principle**: for a time-independent monotone
nonlinearity $g : \mathbb{R} \to \mathbb{R}$ and absolutely continuous functions
$u, w : \mathbb{R} \to \mathbb{R}$ on $[0, T]$ with $u(0) \le w(0)$ and
${}^C D_{0^+}^\alpha u(t) + g(u(t)) \le {}^C D_{0^+}^\alpha w(t) + g(w(t))$ a.e. on $(0, T)$, we
have $u(t) \le w(t)$ for all $t \in [0, T]$. -/
theorem caputoDeriv_comparison_autonomous {α T : ℝ} {g : ℝ → ℝ} {u w : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hg : Monotone g)
    (hu : AbsolutelyContinuousOnInterval u 0 T) (hw : AbsolutelyContinuousOnInterval w 0 T)
    (h0 : u 0 ≤ w 0)
    (hle : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      caputoDeriv α 0 u t + g (u t) ≤ caputoDeriv α 0 w t + g (w t)) :
    ∀ t ∈ Icc 0 T, u t ≤ w t :=
  caputoDeriv_le_of_monotone_sub_super hα0 hα1 hT (fun _ _ ↦ hg) hu hw h0 hle

end ComparisonPrinciple

/-! ### Continuous Caputo $L^s$-Norm Inequality -/

section LpNormInequality

private lemma abs_rpow_sub_two_mul_self_abs {s y : ℝ} (hs : 1 < s) :
    ‖|y| ^ (s - 2) * y‖ = |y| ^ (s - 1) := by
  rw [Real.norm_eq_abs]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [Real.zero_rpow (by linarith : s - 1 ≠ 0)]
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
    nth_rw 2 [← Real.rpow_one |y|]
    rw [← Real.rpow_add (abs_pos.mpr hy)]
    ring_nf

private lemma abs_rpow_sub_two_mul_self_mul_self {s y : ℝ} (hs : 1 < s) :
    |y| ^ (s - 2) * y * y = |y| ^ s := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [Real.zero_rpow (by linarith : s ≠ 0)]
  · calc |y| ^ (s - 2) * y * y
        = |y| ^ (s - 2) * (y ^ 2) := by ring
      _ = |y| ^ (s - 2) * |y| ^ (2 : ℝ) := by rw [← sq_abs, Real.rpow_two]
      _ = |y| ^ ((s - 2) + 2) := by rw [← Real.rpow_add (abs_pos.mpr hy)]
      _ = |y| ^ s := by ring_nf

private lemma abs_rpow_sub_two_mul_self_of_nonneg {s y : ℝ} (hs : 1 < s) (hy : 0 ≤ y) :
    |y| ^ (s - 2) * y = y ^ (s - 1) := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [Real.zero_rpow (by linarith : s - 1 ≠ 0)]
  · rw [abs_of_pos hy_pos]
    nth_rw 2 [← Real.rpow_one y]
    rw [← Real.rpow_add hy_pos]
    ring_nf

private lemma lp_norm_rpow_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : ℝ} (hs : 0 < s) (g : Lp ℝ (ENNReal.ofReal s) μ) :
    ‖g‖ ^ s = ∫ x, |(g : X → ℝ) x| ^ s ∂μ := by
  have hnorm : ‖g‖ = (∫ x, |(g : X → ℝ) x| ^ s ∂μ) ^ s⁻¹ := by
    rw [Lp.norm_def, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
      (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable g),
      ENNReal.toReal_ofReal hs.le]
    simp_rw [Real.norm_eq_abs]
  rw [hnorm]
  exact Real.rpow_inv_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hs.ne'

private lemma caputoDeriv_Lp_eq_riemannLiouvilleIntegral_deriv {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {α T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u u' : ℝ → Lp ℝ p μ}
    (hu : HasIntegrableTimeDerivOn u u' 0 T) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    caputoDeriv α 0 u t = riemannLiouvilleIntegral (1 - α) 0 u' t := by
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl) hu.2.2]
    with r hr
  rw [hr.deriv]

/-- **Continuous Caputo $L^s$-norm inequality**: for $0 < \alpha < 1$, $T > 0$, $1 < s < \infty$,
and a path $u : \mathbb{R} \to L^s(\mu)$ with integrable time derivative $u'$ on $(0, T)$,
for a.e. $t \in (0, T)$,
$$\|u(t)\|_{L^s}^{s - 1}\,{}^C D_{0^+}^\alpha (\|u(\cdot)\|_{L^s})(t) \le
\int_X |u(t, x)|^{s - 2} u(t, x)\,({}^C D_{0^+}^\alpha u(t))(x)\,\mathrm{d}\mu(x).$$ -/
theorem caputoDeriv_norm_Lp_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {α T s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hs : 1 < s)
    [Fact (1 ≤ ENNReal.ofReal s)]
    {u u' : ℝ → Lp ℝ (ENNReal.ofReal s) μ} (hu : HasIntegrableTimeDerivOn u u' 0 T) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ‖u t‖ ^ (s - 1) * caputoDeriv α 0 (fun r ↦ ‖u r‖) t ≤
        ∫ x, |(u t : X → ℝ) x| ^ (s - 2) * (u t : X → ℝ) x *
          (caputoDeriv α 0 u t : Lp ℝ (ENNReal.ofReal s) μ) x ∂μ := by
  let p : ℝ≥0∞ := ENNReal.ofReal s
  let q : ℝ := Real.conjExponent s
  let q_enn : ℝ≥0∞ := ENNReal.ofReal q
  have hpq : s.HolderConjugate q := Real.HolderConjugate.conjExponent hs
  have hs0 : 0 < s := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  let φ : ℝ → ℝ := fun r ↦ ‖u r‖
  have hφ_ac := hu.norm_absolutelyContinuousOnInterval hT.le
  have hφ_der := AbsolutelyContinuousOnInterval.hasIntegrableTimeDerivOn hT.le hφ_ac
  obtain ⟨hφ_dom, -⟩ :=
    riemannLiouvilleIntegral_ae_integrable_of_integrableOn (β := 1 - α) (by linarith) hφ_der.1.norm
  obtain ⟨hu'_dom, -⟩ :=
    riemannLiouvilleIntegral_ae_integrable_of_integrableOn (β := 1 - α) (by linarith) hu.1.norm
  filter_upwards [hφ_dom, hu'_dom, ae_restrict_mem measurableSet_Ioo] with t ht_φ ht_u' ht_mem
  let ψ : X → ℝ := fun x ↦ |(u t : X → ℝ) x| ^ (s - 2) * (u t : X → ℝ) x
  have hψ_meas : AEStronglyMeasurable ψ μ :=
    (((continuous_abs.measurable.pow_const (s - 2)).mul measurable_id).comp_aemeasurable
      (Lp.aestronglyMeasurable (u t)).aemeasurable).aestronglyMeasurable
  have hψ_pow : ∀ x : X, |ψ x| ^ q = |(u t : X → ℝ) x| ^ s := fun x ↦ by
    have h1 : |ψ x| = |(u t : X → ℝ) x| ^ (s - 1) := by
      simpa [ψ, Real.norm_eq_abs] using abs_rpow_sub_two_mul_self_abs hs (y := (u t : X → ℝ) x)
    rw [h1, ← Real.rpow_mul (abs_nonneg _), hpq.sub_one_mul_conj]
  have hψ_memLp : MemLp ψ q_enn μ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top hψ_meas, ENNReal.toReal_ofReal hq0.le]
    have hcongr : ∫⁻ x, ‖ψ x‖ₑ ^ q ∂μ = ∫⁻ x, ‖(u t : X → ℝ) x‖ₑ ^ s ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs0.le, hψ_pow x]
    have hpow_u : ∫⁻ x, ‖(u t : X → ℝ) x‖ₑ ^ s ∂μ = (eLpNorm (u t) p μ) ^ s := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hs0).ne'
        ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable (u t)), ENNReal.toReal_ofReal hs0.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one]
    rw [hcongr, hpow_u]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.rpow_ne_top_of_nonneg hs0.le (Lp.eLpNorm_ne_top (u t)))
  have hψ_lpNorm : (∫ x, ‖ψ x‖ ^ q ∂μ) ^ (1 / q) = ‖u t‖ ^ (s - 1) := by
    have h1 : (∫ x, ‖ψ x‖ ^ q ∂μ) ^ (1 / q) = (∫ x, |(u t : X → ℝ) x| ^ s ∂μ) ^ (1 / q) := by
      congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp [Real.norm_eq_abs, hψ_pow x])
    rw [h1, ← lp_norm_rpow_eq_integral hs0 (u t), ← Real.rpow_mul (norm_nonneg _),
      mul_one_div, hpq.div_conj_eq_sub_one]
  let ψ_lp : Lp ℝ q_enn μ := hψ_memLp.toLp ψ
  have : Fact (1 ≤ q_enn) := ⟨ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hpq.symm.lt.le⟩
  have : ENNReal.HolderConjugate q_enn p := hpq.symm.ennrealOfReal
  let Λ : Lp ℝ p μ →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q_enn p ψ_lp
  have hΛ_eq : ∀ g : Lp ℝ p μ, Λ g = ∫ x, ψ x * (g : X → ℝ) x ∂μ := fun g ↦ by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hψ_memLp] with x hx
    simp [ψ_lp, hx]
  have hΛ_bound : ∀ g : Lp ℝ p μ, |Λ g| ≤ ‖u t‖ ^ (s - 1) * ‖g‖ := fun g ↦ by
    rw [hΛ_eq g]
    have hnorm_g : (∫ x, ‖(g : X → ℝ) x‖ ^ s ∂μ) ^ (1 / s) = ‖g‖ := by
      simp_rw [Real.norm_eq_abs]
      rw [one_div, ← lp_norm_rpow_eq_integral hs0 g, ← Real.rpow_mul (norm_nonneg _),
        mul_inv_cancel₀ hs0.ne', Real.rpow_one]
    calc |∫ x, ψ x * (g : X → ℝ) x ∂μ|
        ≤ ∫ x, |ψ x * (g : X → ℝ) x| ∂μ := abs_integral_le_integral_abs
      _ = ∫ x, ‖ψ x‖ * ‖(g : X → ℝ) x‖ ∂μ :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by simp_rw [Real.norm_eq_abs, abs_mul])
      _ ≤ (∫ x, ‖ψ x‖ ^ q ∂μ) ^ (1 / q) * (∫ x, ‖(g : X → ℝ) x‖ ^ s ∂μ) ^ (1 / s) :=
          integral_mul_norm_le_Lp_mul_Lq hpq.symm hψ_memLp (Lp.memLp g)
      _ = ‖u t‖ ^ (s - 1) * ‖g‖ := by rw [hψ_lpNorm, hnorm_g]
  have hΛ_self : Λ (u t) = ‖u t‖ ^ (s - 1) * φ t := by
    rw [hΛ_eq (u t), integral_congr_ae (Eventually.of_forall fun x ↦
      abs_rpow_sub_two_mul_self_mul_self hs), ← lp_norm_rpow_eq_integral hs0 (u t)]
    dsimp only [φ]
    rcases eq_or_lt_of_le (norm_nonneg (u t)) with h0 | hpos
    · rw [← h0, Real.zero_rpow hs0.ne', mul_zero]
    · nth_rw 3 [← Real.rpow_one ‖u t‖]; rw [← Real.rpow_add hpos, sub_add_cancel]
  have hε_le : ∀ ε > 0,
      ‖u t‖ ^ (s - 1) * (∫ r in Ioo 0 t, caputoApproxKernel α ε (t - r) * deriv φ r) ≤
        Λ (∫ r in Ioo 0 t, caputoApproxKernel α ε (t - r) • u' r) := by
    intro ε hε
    have hibp_u := caputoApprox_ibp_of_hasIntegrableTimeDerivOn hα0 hα1 hT hu ht_mem hε
    have hibp_φ := caputoApprox_ibp_of_hasIntegrableTimeDerivOn hα0 hα1 hT hφ_der ht_mem hε
    simp only [smul_eq_mul] at hibp_φ
    have hu_cont : ContinuousOn u (Icc 0 t) :=
      (hu.continuousOn hT.le).mono (Icc_subset_Icc_right ht_mem.2.le)
    have hk_neg_cont : ContinuousOn (fun r ↦ caputoApproxKernelNegDeriv α ε (t - r)) (Icc 0 t) :=
      continuousOn_caputoApproxKernelNegDeriv_sub_left hε le_rfl
    have hint_ku : IntegrableOn (fun r ↦ caputoApproxKernelNegDeriv α ε (t - r) • u r) (Ioo 0 t) :=
      (hk_neg_cont.smul hu_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_kΛu : IntegrableOn
        (fun r ↦ caputoApproxKernelNegDeriv α ε (t - r) * Λ (u r)) (Ioo 0 t) :=
      (hk_neg_cont.mul (Λ.continuous.comp_continuousOn hu_cont)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hint_kφ : IntegrableOn
        (fun r ↦ caputoApproxKernelNegDeriv α ε (t - r) * (‖u t‖ ^ (s - 1) * φ r)) (Ioo 0 t) :=
      (hk_neg_cont.mul (continuousOn_const.mul hu_cont.norm)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hΛ_ibp : Λ (∫ r in Ioo 0 t, caputoApproxKernel α ε (t - r) • u' r) =
        caputoApproxKernel α ε 0 * Λ (u t) - caputoApproxKernel α ε t * Λ (u 0) -
          ∫ r in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - r) * Λ (u r) := by
      rw [hibp_u, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← Λ.integral_comp_comm hint_ku]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by rw [map_smul, smul_eq_mul]
    have h0_le : -(caputoApproxKernel α ε t * (‖u t‖ ^ (s - 1) * φ 0)) ≤
        -(caputoApproxKernel α ε t * Λ (u 0)) := by
      have h1 : Λ (u 0) ≤ ‖u t‖ ^ (s - 1) * φ 0 := (le_abs_self _).trans (hΛ_bound (u 0))
      linarith [mul_le_mul_of_nonneg_left h1 (caputoApproxKernel_nonneg hα1 hε ht_mem.1.le)]
    have hint_r_le : ∫ r in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - r) * Λ (u r) ≤
        ∫ r in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - r) * (‖u t‖ ^ (s - 1) * φ r) :=
      setIntegral_mono_on hint_kΛu hint_kφ measurableSet_Ioo fun r hr ↦
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hΛ_bound (u r)))
          (caputoApproxKernelNegDeriv_nonneg hα0 hα1 hε (sub_pos.mpr hr.2).le)
    have hpull_φ : ∫ r in Ioo 0 t,
          caputoApproxKernelNegDeriv α ε (t - r) * (‖u t‖ ^ (s - 1) * φ r) =
        ‖u t‖ ^ (s - 1) * (∫ r in Ioo 0 t, caputoApproxKernelNegDeriv α ε (t - r) * φ r) := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by ring
    rw [hΛ_ibp, hΛ_self, hibp_φ]; linarith
  obtain ⟨-, hlim_φ⟩ := tendsto_caputoApprox_of_integrableOn hα0 hα1 ht_mem hφ_der.1
    (by simpa [Real.norm_eq_abs] using ht_φ)
  obtain ⟨-, hlim_u⟩ := tendsto_caputoApprox_of_integrableOn hα0 hα1 ht_mem hu.1 ht_u'
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦ ‖u t‖ ^ (s - 1) *
        ∫ r in Ioo 0 t, caputoApproxKernel α (((n : ℝ) + 1)⁻¹) (t - r) * deriv φ r)
      atTop (𝓝 (‖u t‖ ^ (s - 1) * caputoDeriv α 0 φ t)) := by
    rw [caputoDeriv_def]; simpa [smul_eq_mul] using tendsto_const_nhds.mul hlim_φ
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ Λ (∫ r in Ioo 0 t, caputoApproxKernel α (((n : ℝ) + 1)⁻¹) (t - r) • u' r))
      atTop (𝓝 (Λ (caputoDeriv α 0 u t))) := by
    rw [caputoDeriv_Lp_eq_riemannLiouvilleIntegral_deriv hu ht_mem]
    exact Λ.continuous.continuousAt.tendsto.comp hlim_u
  have hfinal := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Eventually.of_forall fun n ↦ hε_le (((n : ℝ) + 1)⁻¹) (by positivity))
  simpa [hΛ_eq (caputoDeriv α 0 u t), ψ, φ] using hfinal

/-- Nonnegative-path specialization of `MeasureTheory.caputoDeriv_norm_Lp_le`: if additionally
$u(t) \ge 0$ $\mu$-a.e. for a.e. $t \in (0, T)$, the factor $|u(t, x)|^{s - 2} u(t, x)$
simplifies to $u(t, x)^{s - 1}$. -/
theorem caputoDeriv_norm_Lp_le_of_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {α T s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T) (hs : 1 < s)
    [Fact (1 ≤ ENNReal.ofReal s)]
    {u u' : ℝ → Lp ℝ (ENNReal.ofReal s) μ} (hu : HasIntegrableTimeDerivOn u u' 0 T)
    (hu_nn : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 ≤ᵐ[μ] (u t : X → ℝ)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ‖u t‖ ^ (s - 1) * caputoDeriv α 0 (fun r ↦ ‖u r‖) t ≤
        ∫ x, ((u t : X → ℝ) x) ^ (s - 1) *
          (caputoDeriv α 0 u t : Lp ℝ (ENNReal.ofReal s) μ) x ∂μ := by
  filter_upwards [caputoDeriv_norm_Lp_le hα0 hα1 hT hs hu, hu_nn] with t ht_le ht_nn
  refine ht_le.trans_eq (integral_congr_ae ?_)
  filter_upwards [ht_nn] with x hx
  rw [abs_rpow_sub_two_mul_self_of_nonneg hs hx]

end LpNormInequality

/-! ### Benchmark Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Positive witness for `HasIntegrableTimeDerivOn`: the identity map `t ↦ t` has integrable time
derivative `1` on `(a, b)` for all $a, b \in \mathbb{R}$. -/
theorem hasIntegrableTimeDerivOn_id (a b : ℝ) :
    HasIntegrableTimeDerivOn (fun t : ℝ ↦ t) (fun _ ↦ 1) a b := by
  refine ⟨integrableOn_const measure_Ioo_lt_top.ne, fun t ht ↦ ?_, ?_⟩
  · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht.1, mul_one]; linarith
  · exact Eventually.of_forall fun t ↦ hasDerivAt_id t

/-- Negative witness for `HasIntegrableTimeDerivOn`: the step indicator on $[1/2, \infty)$ admits
no integrable time derivative on $(0, 1)$, as every path satisfying `HasIntegrableTimeDerivOn` is
continuous on $[0, 1]$. -/
theorem not_exists_hasIntegrableTimeDerivOn_indicator :
    ¬ ∃ u' : ℝ → ℝ, HasIntegrableTimeDerivOn
      (Set.indicator (Ici (1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ))) u' 0 1 := by
  rintro ⟨u', hu'⟩
  have hcont := (hu'.continuousOn zero_le_one).continuousWithinAt
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
  have htend : Tendsto (Set.indicator (Ici (1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ)))
      (𝓝[Ico (0 : ℝ) (1 / 2)] (1 / 2)) (𝓝 1) := by
    have hsub : Ico (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := fun x hx ↦ ⟨hx.1, hx.2.le.trans (by norm_num)⟩
    have hval : Set.indicator (Ici (1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ)) (1 / 2) = 1 :=
      indicator_of_mem (mem_Ici.mpr le_rfl) _
    have htend' : Tendsto (Set.indicator (Ici (1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ)))
        (𝓝[Ico (0 : ℝ) (1 / 2)] (1 / 2))
        (𝓝 (Set.indicator (Ici (1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ)) (1 / 2))) := hcont.mono hsub
    rw [hval] at htend'
    exact htend'
  have htend0 : Tendsto (Set.indicator (Ici (1 / 2 : ℝ)) (fun _ ↦ (1 : ℝ)))
      (𝓝[Ico (0 : ℝ) (1 / 2)] (1 / 2)) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦
      (indicator_of_notMem (not_le.mpr hx.2) _).symm)
  have hne : (𝓝[Ico (0 : ℝ) (1 / 2)] (1 / 2)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1 / 2)]; exact ⟨by norm_num, le_rfl⟩)
  exact one_ne_zero (tendsto_nhds_unique htend htend0)

/-- Positive benchmark witness for `caputoDeriv_le_of_monotone_sub_super`: on $[0, 1]$ with
$g(t, y) = y$, $u(t) = 0$ and $w(t) = t$ satisfy all hypotheses of the comparison principle and
$u \le w$ on $[0, 1]$. -/
theorem caputoDeriv_comparison_linear_witness {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ t := by
  refine caputoDeriv_le_of_monotone_sub_super hα0 hα1 zero_lt_one (g := fun _ y ↦ y)
    (fun _ _ ↦ monotone_id) (contDiffOn_const.absolutelyContinuousOnInterval)
    (contDiffOn_id.absolutelyContinuousOnInterval) le_rfl ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun t ht ↦ ?_
  have h1 : caputoDeriv α 0 (fun _ : ℝ ↦ (0 : ℝ)) t = 0 := caputoDeriv_const α 0 0 t
  have h2 : 0 ≤ caputoDeriv α 0 (fun s : ℝ ↦ s) t := by
    have hpow := caputoDeriv_sub_rpow hα1 one_pos ht.1
    have hid_eq : caputoDeriv α 0 (fun s : ℝ ↦ s) t =
        caputoDeriv α 0 (fun s : ℝ ↦ (s - 0) ^ (1 : ℝ)) t := by
      rw [caputoDeriv_def, caputoDeriv_def]
      exact riemannLiouvilleIntegral_congr fun s _ ↦ by simp [Real.rpow_one]
    rw [hid_eq, hpow]
    have hG2 : 0 < Real.Gamma (1 + 1) := Real.Gamma_pos_of_pos (by norm_num)
    have hG2α : 0 < Real.Gamma (1 + 1 - α) := Real.Gamma_pos_of_pos (by linarith)
    have htnn : 0 ≤ (t - 0) ^ (1 - α) := Real.rpow_nonneg (sub_pos.mpr ht.1).le _
    positivity
  linarith [ht.1]

/-- Negative sharpness witness showing monotonicity of $g(t, \cdot)$ cannot be omitted in
`caputoDeriv_le_of_monotone_sub_super`: for $g(y) = -\frac{2}{\Gamma(3 - \alpha)}\sqrt{\max(y, 0)}$
(continuous, non-monotone), $u(t) = t^2$ and $w(t) = 0$ satisfy $u(0) \le w(0)$ and
${}^C D_{0^+}^\alpha u(t) + g(u(t)) \le {}^C D_{0^+}^\alpha w(t) + g(w(t))$ on $(0, 1)$, yet
$u(1) = 1 > 0 = w(1)$. -/
theorem exists_not_caputoDeriv_le_without_monotone {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (g : ℝ → ℝ) (u w : ℝ → ℝ), Continuous g ∧
      AbsolutelyContinuousOnInterval u 0 1 ∧ AbsolutelyContinuousOnInterval w 0 1 ∧
      u 0 ≤ w 0 ∧
      (∀ t ∈ Ioo 0 1, caputoDeriv α 0 u t + g (u t) ≤ caputoDeriv α 0 w t + g (w t)) ∧
      ¬ (∀ t ∈ Icc (0 : ℝ) 1, u t ≤ w t) := by
  let c : ℝ := 2 / Real.Gamma (3 - α)
  let g : ℝ → ℝ := fun y ↦ -c * Real.sqrt (max y 0)
  let u : ℝ → ℝ := fun t ↦ t ^ 2
  let w : ℝ → ℝ := fun _ ↦ 0
  refine ⟨g, u, w, continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.max
    continuous_const)), (contDiffOn_id.pow 2).absolutelyContinuousOnInterval,
    contDiffOn_const.absolutelyContinuousOnInterval, by norm_num [u, w], fun t ht ↦ ?_, fun h ↦ ?_⟩
  · have hpow : caputoDeriv α 0 u t = c * t ^ (2 - α) := by
      have hu_eq : caputoDeriv α 0 u t = caputoDeriv α 0 (fun s : ℝ ↦ (s - 0) ^ (2 : ℝ)) t := by
        rw [caputoDeriv_def, caputoDeriv_def]
        refine riemannLiouvilleIntegral_congr fun s _ ↦ ?_
        have hderiv1 : deriv (fun r : ℝ ↦ r ^ 2) s = 2 * s := by simp
        have hderiv2 : deriv (fun r : ℝ ↦ (r - 0) ^ (2 : ℝ)) s = 2 * s := by
          have : (fun r : ℝ ↦ (r - 0) ^ (2 : ℝ)) = fun r : ℝ ↦ r ^ 2 := by ext r; simp
          rw [this, hderiv1]
        rw [hderiv1, hderiv2]
      rw [hu_eq, caputoDeriv_sub_rpow hα1 zero_lt_two ht.1]
      have hG3 : Real.Gamma (2 + 1) = 2 := by norm_num [Real.Gamma_add_one]
      rw [show (2 : ℝ) + 1 - α = 3 - α by ring, hG3, sub_zero]
    have hgut : g (u t) = -c * t := by
      dsimp only [g, u]; rw [max_eq_left (sq_nonneg t), Real.sqrt_sq ht.1.le]
    have hgw : caputoDeriv α 0 w t + g (w t) = 0 := by simp [w, g, caputoDeriv_const]
    have hc_nn : 0 ≤ c := div_nonneg zero_le_two (Real.Gamma_pos_of_pos (by linarith)).le
    have ht_le : t ^ (2 - α) ≤ t :=
      (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2.le (by linarith)).trans_eq (Real.rpow_one t)
    rw [hpow, hgut, hgw]; nlinarith
  · have h1 := h 1 ⟨zero_le_one, le_rfl⟩; norm_num [u, w] at h1

/-- Positive benchmark witness for `caputoDeriv_norm_Lp_le`: on the one-point Dirac space
`Unit` with exponent $s = 2$ and linear trajectory `t ↦ t • 1`, the $L^2$-norm inequality holds
identically for a.e. $t \in (0, 1)$. -/
theorem caputoDeriv_norm_Lp_dirac_witness {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let p : ℝ≥0∞ := ENNReal.ofReal 2
    let _ : Fact (1 ≤ p) := ⟨by simp [p]⟩
    let e : Lp ℝ p (Measure.dirac ()) := (memLp_const (1 : ℝ)).toLp _
    let u : ℝ → Lp ℝ p (Measure.dirac ()) := fun t ↦ t • e
    ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ‖u t‖ ^ ((2 : ℝ) - 1) * caputoDeriv α 0 (fun r ↦ ‖u r‖) t ≤
        ∫ x, |(u t : Unit → ℝ) x| ^ ((2 : ℝ) - 2) * (u t : Unit → ℝ) x *
          (caputoDeriv α 0 u t : Lp ℝ p (Measure.dirac ())) x ∂(Measure.dirac ()) := by
  intro p _ e u
  have hu : HasIntegrableTimeDerivOn u (fun _ ↦ e) 0 1 := by
    refine ⟨integrableOn_const measure_Ioo_lt_top.ne, fun t ht ↦ ?_, ?_⟩
    · simp only [u, zero_smul, zero_add, setIntegral_const, Real.volume_real_Ioo_of_le ht.1,
        sub_zero]
    · exact Eventually.of_forall fun t ↦ by simpa using ((hasDerivAt_id t).smul_const e)
  exact caputoDeriv_norm_Lp_le hα0 hα1 zero_lt_one one_lt_two hu

end Witnesses

end MeasureTheory

module

public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generalized Bernstein--Orlicz Norms and Unit-Normalized $g$-Orlicz Gauge Norms

Theory of the Generalized Bernstein--Orlicz (GBO) profile and norm
(Kuchibhotla and Chakrabortty 2022) and the unit-normalized $g$-Orlicz gauge norm
$\|X\|_g = \inf\{\eta > 0 : \mathbb{E}[g(|X|/\eta)] \le 2\}$ on general measure and
probability spaces, together with exact bridges to `ProbabilityTheory.eOrliczPsiNorm`
and `ProbabilityTheory.psiOrliczNorm`.

## Axioms

All results in this module rely only on standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Inverse GBO function `gboInv` and GBO function `gboFun` -/

section GBOProfile

/-- The inverse Generalized Bernstein--Orlicz (GBO) function
$\Psi_{\theta, L}^{-1}(t) = \sqrt{\log(t + 1)} + L (\log(t + 1))^{1/\theta}$. -/
def gboInv (θ L t : ℝ) : ℝ :=
  √(Real.log (t + 1)) + L * (Real.log (t + 1)) ^ (1 / θ)

/-- Definitional expansion of `ProbabilityTheory.gboInv`. -/
lemma gboInv_def (θ L t : ℝ) :
    gboInv θ L t = √(Real.log (t + 1)) + L * (Real.log (t + 1)) ^ (1 / θ) := by rfl

/-- For $\theta > 0$ and any $L \in \mathbb{R}$, $\Psi_{\theta, L}^{-1}(0) = 0$. -/
@[simp, grind =] theorem gboInv_zero (θ : ℝ) (hθ : 0 < θ) (L : ℝ) : gboInv θ L 0 = 0 := by
  rw [gboInv_def, zero_add, Real.log_one, Real.sqrt_zero,
    Real.zero_rpow (one_div_ne_zero hθ.ne'), mul_zero, add_zero]

/-- For $L \ge 0$ and $t \ge 0$, $\Psi_{\theta, L}^{-1}(t) \ge 0$. -/
theorem gboInv_nonneg {θ L t : ℝ} (hL : 0 ≤ L) (ht : 0 ≤ t) : 0 ≤ gboInv θ L t := by
  rw [gboInv_def]
  have hlog : 0 ≤ Real.log (t + 1) := Real.log_nonneg (by linarith)
  exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hL (Real.rpow_nonneg hlog _))

/-- For $\theta > 0$ and $L \ge 0$, $\Psi_{\theta, L}^{-1}$ is strictly increasing on
$[0, \infty)$. -/
theorem gboInv_strictMonoOn {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) :
    StrictMonoOn (gboInv θ L) (Set.Ici 0) := by
  intro s hs t _ hst
  rw [gboInv_def, gboInv_def]
  have hs0 : 0 ≤ s := Set.mem_Ici.mp hs
  have hs1 : 0 < s + 1 := by linarith
  have hlog_nonneg : 0 ≤ Real.log (s + 1) := Real.log_nonneg (by linarith)
  have hlog_lt : Real.log (s + 1) < Real.log (t + 1) :=
    Real.log_lt_log hs1 (by linarith)
  have hsqrt : √(Real.log (s + 1)) < √(Real.log (t + 1)) :=
    Real.sqrt_lt_sqrt hlog_nonneg hlog_lt
  have hrpow : (Real.log (s + 1)) ^ (1 / θ) ≤ (Real.log (t + 1)) ^ (1 / θ) :=
    Real.rpow_le_rpow hlog_nonneg hlog_lt.le (one_div_nonneg.mpr hθ.le)
  exact add_lt_add_of_lt_of_le hsqrt (mul_le_mul_of_nonneg_left hrpow hL)

/-- For $\theta > 0$, $L \ge 0$, and $t > 0$, $\Psi_{\theta, L}^{-1}(t) > 0$. -/
theorem gboInv_pos {θ L t : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) (ht : 0 < t) : 0 < gboInv θ L t :=
  gboInv_zero θ hθ L ▸ gboInv_strictMonoOn hθ hL (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht

/-- For $\theta > 0$, $\Psi_{\theta, L}^{-1}$ is continuous on $[0, \infty)$. -/
theorem gboInv_continuousOn {θ L : ℝ} (hθ : 0 < θ) :
    ContinuousOn (gboInv θ L) (Set.Ici 0) := by
  have hlog : ContinuousOn (fun t : ℝ ↦ Real.log (t + 1)) (Set.Ici 0) :=
    (continuousOn_id.add continuousOn_const).log fun t ht ↦ by
      have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
      simp only [Pi.add_apply, id_eq]
      linarith
  have hsqrt : ContinuousOn (fun t : ℝ ↦ √(Real.log (t + 1))) (Set.Ici 0) :=
    Real.continuous_sqrt.comp_continuousOn hlog
  have hrpow : ContinuousOn (fun t : ℝ ↦ L * (Real.log (t + 1)) ^ (1 / θ)) (Set.Ici 0) :=
    continuousOn_const.mul (hlog.rpow_const fun _ _ ↦ Or.inr (one_div_nonneg.mpr hθ.le))
  have heq : gboInv θ L = fun t ↦ √(Real.log (t + 1)) + L * (Real.log (t + 1)) ^ (1 / θ) :=
    funext (gboInv_def θ L)
  rw [heq]
  exact hsqrt.add hrpow

/-- For $\theta > 0$ and $L \ge 0$, $\Psi_{\theta, L}^{-1}(t) \to \infty$ as $t \to \infty$. -/
theorem tendsto_gboInv_atTop {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) :
    Filter.Tendsto (gboInv θ L) Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun t : ℝ ↦ Real.log (t + 1)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hsqrt : Filter.Tendsto (fun t : ℝ ↦ √(Real.log (t + 1))) Filter.atTop Filter.atTop := by
    have hsq : Filter.Tendsto (fun x : ℝ ↦ √x) Filter.atTop Filter.atTop := by
      simpa only [Real.sqrt_eq_rpow] using tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    exact hsq.comp hlog
  rcases hL.eq_or_lt with rfl | hLpos
  · have heq : gboInv θ 0 = fun t ↦ √(Real.log (t + 1)) := funext fun t ↦ by
      rw [gboInv_def, zero_mul, add_zero]
    rwa [heq]
  · have hrpow : Filter.Tendsto (fun t : ℝ ↦ L * (Real.log (t + 1)) ^ (1 / θ))
        Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop (one_div_pos.mpr hθ)).comp hlog).const_mul_atTop hLpos
    rw [Filter.tendsto_atTop]
    intro b
    exact ((Filter.tendsto_atTop.mp hsqrt b).and (Filter.tendsto_atTop.mp hrpow 0)).mono
      fun t ⟨h1, h2⟩ ↦ by rw [gboInv_def]; linarith

/-- Monotonicity of $\Psi_{\theta, L}^{-1}(t)$ in $L$ for $t \ge 0$. -/
theorem gboInv_mono_L {θ L₁ L₂ t : ℝ} (hL : L₁ ≤ L₂) (ht : 0 ≤ t) :
    gboInv θ L₁ t ≤ gboInv θ L₂ t := by
  rw [gboInv_def, gboInv_def]
  have hlog : 0 ≤ Real.log (t + 1) := Real.log_nonneg (by linarith)
  exact add_le_add_right (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hlog _)) _

/-- At $L = 0$, $\Psi_{\theta, 0}^{-1}(t) = \sqrt{\log(t + 1)}$. -/
@[simp, grind =] theorem gboInv_zero_L {θ t : ℝ} : gboInv θ 0 t = √(Real.log (t + 1)) := by
  simp [gboInv_def]

/-- For $\theta > 0$, $L \ge 0$, and $x \ge 0$, there is a unique $t \ge 0$ with
$\Psi_{\theta, L}^{-1}(t) = x$. -/
theorem existsUnique_gboInv_eq {θ L x : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) (hx : 0 ≤ x) :
    ∃! t : ℝ, 0 ≤ t ∧ gboInv θ L t = x := by
  obtain ⟨M, hMx, hM0⟩ := ((Filter.tendsto_atTop.mp (tendsto_gboInv_atTop hθ hL) x).and
    (Filter.eventually_ge_atTop (0 : ℝ))).exists
  have hcont : ContinuousOn (gboInv θ L) (Set.Icc 0 M) :=
    (gboInv_continuousOn hθ).mono fun _ h ↦ h.1
  have hx_mem : x ∈ Set.Icc (gboInv θ L 0) (gboInv θ L M) := by
    rw [gboInv_zero θ hθ L]
    exact ⟨hx, hMx⟩
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hM0 hcont hx_mem
  refine ⟨t, ⟨ht_mem.1, ht_eq⟩, fun s ⟨hs0, hs_eq⟩ ↦ ?_⟩
  exact (gboInv_strictMonoOn hθ hL).injOn hs0 ht_mem.1 (hs_eq.trans ht_eq.symm)

/-- The Generalized Bernstein--Orlicz (GBO) function $\Psi_{\theta, L}(x)$, defined on
$x \ge 0$ (for $\theta > 0$ and $L \ge 0$) as the unique $t \ge 0$ solving
$\Psi_{\theta, L}^{-1}(t) = x$, and $0$ outside the parameter domain. -/
def gboFun (θ L x : ℝ) : ℝ :=
  if h : 0 < θ ∧ 0 ≤ L ∧ 0 ≤ x then
    (existsUnique_gboInv_eq h.1 h.2.1 h.2.2).choose
  else 0

/-- Definitional expansion of `ProbabilityTheory.gboFun`. -/
lemma gboFun_def (θ L x : ℝ) :
    gboFun θ L x =
      if h : 0 < θ ∧ 0 ≤ L ∧ 0 ≤ x then
        (existsUnique_gboInv_eq h.1 h.2.1 h.2.2).choose
      else 0 := by rfl

/-- The GBO function is globally nonnegative. -/
theorem gboFun_nonneg (θ L x : ℝ) : 0 ≤ gboFun θ L x := by
  rw [gboFun_def]
  split_ifs with h
  · exact (existsUnique_gboInv_eq h.1 h.2.1 h.2.2).choose_spec.1.1
  · exact le_rfl

/-- Right-inverse identity $\Psi_{\theta, L}^{-1}(\Psi_{\theta, L}(x)) = x$ for $x \ge 0$. -/
theorem gboInv_gboFun {θ L x : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) (hx : 0 ≤ x) :
    gboInv θ L (gboFun θ L x) = x := by
  rw [gboFun_def]
  split_ifs with h
  · exact (existsUnique_gboInv_eq h.1 h.2.1 h.2.2).choose_spec.1.2
  · exact (h ⟨hθ, hL, hx⟩).elim

/-- Left-inverse identity $\Psi_{\theta, L}(\Psi_{\theta, L}^{-1}(t)) = t$ for $t \ge 0$. -/
theorem gboFun_gboInv {θ L t : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    gboFun θ L (gboInv θ L t) = t := by
  have hx : 0 ≤ gboInv θ L t := gboInv_nonneg hL ht
  exact (gboInv_strictMonoOn hθ hL).injOn (gboFun_nonneg θ L _) ht
    (gboInv_gboFun hθ hL hx)

/-- For $\theta > 0$ and $L \ge 0$, $\Psi_{\theta, L}(0) = 0$. -/
@[simp, grind =] theorem gboFun_zero {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) :
    gboFun θ L 0 = 0 :=
  calc gboFun θ L 0 = gboFun θ L (gboInv θ L 0) := by rw [gboInv_zero θ hθ L]
    _ = 0 := gboFun_gboInv hθ hL le_rfl

/-- For $\theta > 0$ and $L \ge 0$, $\Psi_{\theta, L}$ is strictly increasing on $[0, \infty)$. -/
theorem gboFun_strictMonoOn {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) :
    StrictMonoOn (gboFun θ L) (Set.Ici 0) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have hinv := (gboInv_strictMonoOn hθ hL).monotoneOn
    (gboFun_nonneg θ L y) (gboFun_nonneg θ L x) hle
  rw [gboInv_gboFun hθ hL hy, gboInv_gboFun hθ hL hx] at hinv
  linarith

/-- For $\theta > 0$, $L \ge 0$, and $x > 0$, $\Psi_{\theta, L}(x) > 0$. -/
theorem gboFun_pos {θ L x : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) (hx : 0 < x) :
    0 < gboFun θ L x :=
  gboFun_zero hθ hL ▸
    gboFun_strictMonoOn hθ hL (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx

/-- For $\theta > 0$ and $L \ge 0$, $\Psi_{\theta, L}$ is monotone on $[0, \infty)$. -/
theorem gboFun_mono {θ L x y : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) (hx : 0 ≤ x) (hxy : x ≤ y) :
    gboFun θ L x ≤ gboFun θ L y :=
  (gboFun_strictMonoOn hθ hL).monotoneOn hx (hx.trans hxy) hxy

/-- Antitonicity of $\Psi_{\theta, L}(x)$ in $L$ for $x \ge 0$. -/
theorem gboFun_anti_L {θ L₁ L₂ x : ℝ} (hθ : 0 < θ) (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂) (hx : 0 ≤ x) :
    gboFun θ L₂ x ≤ gboFun θ L₁ x := by
  have hL₂ : 0 ≤ L₂ := hL₁.trans hL
  by_contra hgt
  push Not at hgt
  have hinv_lt : gboInv θ L₁ (gboFun θ L₁ x) < gboInv θ L₁ (gboFun θ L₂ x) :=
    gboInv_strictMonoOn hθ hL₁ (gboFun_nonneg θ L₁ x) (gboFun_nonneg θ L₂ x) hgt
  have hinv_le : gboInv θ L₁ (gboFun θ L₂ x) ≤ gboInv θ L₂ (gboFun θ L₂ x) :=
    gboInv_mono_L hL (gboFun_nonneg θ L₂ x)
  rw [gboInv_gboFun hθ hL₁ hx] at hinv_lt
  rw [gboInv_gboFun hθ hL₂ hx] at hinv_le
  linarith

/-- Continuity of $\Psi_{\theta, L}$ on $[0, \infty)$ for $\theta > 0$ and $L \ge 0$. -/
theorem gboFun_continuousOn {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) :
    ContinuousOn (gboFun θ L) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  have hx₀' : 0 ≤ x₀ := Set.mem_Ici.mp hx₀
  set t₀ := gboFun θ L x₀
  have ht₀ : 0 ≤ t₀ := gboFun_nonneg θ L x₀
  have ht_hi_nonneg : 0 ≤ t₀ + ε := by linarith
  set x_hi := gboInv θ L (t₀ + ε)
  have hx_hi : x₀ < x_hi := by
    have hlt := gboInv_strictMonoOn hθ hL (Set.mem_Ici.mpr ht₀) (Set.mem_Ici.mpr ht_hi_nonneg)
      (by linarith : t₀ < t₀ + ε)
    rwa [gboInv_gboFun hθ hL hx₀'] at hlt
  by_cases ht₀_zero : t₀ = 0
  · refine ⟨x_hi - x₀, sub_pos.mpr hx_hi, fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hx_lt : x < x_hi := by linarith [(abs_lt.mp hdist).2]
    have hhi : gboFun θ L x < t₀ + ε := by
      have := gboFun_strictMonoOn hθ hL hx (Set.mem_Ici.mpr (hx₀'.trans hx_hi.le)) hx_lt
      rwa [gboFun_gboInv hθ hL ht_hi_nonneg] at this
    have hlo : 0 ≤ gboFun θ L x := gboFun_nonneg θ L x
    rw [abs_lt]
    constructor <;> linarith
  · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀ (Ne.symm ht₀_zero)
    set t_lo := max 0 (t₀ - ε)
    have ht_lo_nonneg : 0 ≤ t_lo := le_max_left _ _
    have ht_lo_lt : t_lo < t₀ := max_lt ht₀_pos (by linarith)
    set x_lo := gboInv θ L t_lo
    have hx_lo : x_lo < x₀ := by
      have hlt := gboInv_strictMonoOn hθ hL (Set.mem_Ici.mpr ht_lo_nonneg) (Set.mem_Ici.mpr ht₀)
        ht_lo_lt
      rwa [gboInv_gboFun hθ hL hx₀'] at hlt
    refine ⟨min (x_hi - x₀) (x₀ - x_lo), lt_min (sub_pos.mpr hx_hi) (sub_pos.mpr hx_lo),
      fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h1 : x < x_hi := by linarith [(abs_lt.mp hdist).2, min_le_left (x_hi - x₀) (x₀ - x_lo)]
    have h2 : x_lo < x := by linarith [(abs_lt.mp hdist).1, min_le_right (x_hi - x₀) (x₀ - x_lo)]
    have hhi : gboFun θ L x < t₀ + ε := by
      have := gboFun_strictMonoOn hθ hL hx (Set.mem_Ici.mpr (hx₀'.trans hx_hi.le)) h1
      rwa [gboFun_gboInv hθ hL ht_hi_nonneg] at this
    have hlo : t_lo < gboFun θ L x := by
      have := gboFun_strictMonoOn hθ hL (Set.mem_Ici.mpr (gboInv_nonneg hL ht_lo_nonneg)) hx h2
      rwa [gboFun_gboInv hθ hL ht_lo_nonneg] at this
    have hlo' : t₀ - ε < gboFun θ L x := lt_of_le_of_lt (le_max_right _ _) hlo
    rw [abs_lt]
    constructor <;> linarith

/-- Measurability of $\Psi_{\theta, L} : \mathbb{R} \to \mathbb{R}$ for $\theta > 0$ and
$L \ge 0$. -/
theorem gboFun_measurable {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) :
    Measurable (gboFun θ L) := by
  have hmono : Monotone (gboFun θ L) := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · exact gboFun_mono hθ hL hx hxy
    · have hfx : gboFun θ L x = 0 := by
        rw [gboFun_def]
        split_ifs with h
        · exact (hx h.2.2).elim
        · rfl
      rw [hfx]
      exact gboFun_nonneg θ L y
  exact hmono.measurable

/-- Divergence $\Psi_{\theta, L}(x) \to \infty$ as $x \to \infty$ for $\theta > 0$ and
$L \ge 0$. -/
theorem tendsto_gboFun_atTop {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) :
    Filter.Tendsto (gboFun θ L) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  set t := max 0 M
  refine ⟨gboInv θ L t, fun x hx ↦ ?_⟩
  have h1 := gboFun_mono hθ hL (gboInv_nonneg hL (le_max_left 0 M)) hx
  rw [gboFun_gboInv hθ hL (le_max_left 0 M)] at h1
  exact (le_max_right 0 M).trans h1

/-- At $L = 0$, $\Psi_{\theta, 0}(x) = \exp(x^2) - 1$ for all $x \ge 0$ and $\theta > 0$. -/
theorem gboFun_zero_L {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    gboFun θ 0 x = Real.exp (x ^ 2) - 1 := by
  have ht : 0 ≤ Real.exp (x ^ 2) - 1 := sub_nonneg.mpr (Real.one_le_exp (sq_nonneg x))
  have hinv : gboInv θ 0 (Real.exp (x ^ 2) - 1) = x := by
    rw [gboInv_zero_L, sub_add_cancel, Real.log_exp, Real.sqrt_sq hx]
  calc gboFun θ 0 x = gboFun θ 0 (gboInv θ 0 (Real.exp (x ^ 2) - 1)) := by rw [hinv]
    _ = Real.exp (x ^ 2) - 1 := gboFun_gboInv hθ le_rfl ht

end GBOProfile

/-! ### Extended and real Generalized Bernstein--Orlicz norms -/

section GBONormAPI

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The extended Generalized Bernstein--Orlicz norm of $X$ under $\mu$:
$\|X\|_{\Psi_{\theta, L}} = \inf\{\eta > 0 : \int \Psi_{\theta, L}(|X|/\eta)\,d\mu \le 1\}$. -/
def eGBONorm (θ L : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨅ (η : ℝ≥0) (_ : 0 < η)
    (_ : ∫⁻ ω, ENNReal.ofReal (gboFun θ L (|X ω| / η)) ∂μ ≤ 1), (η : ℝ≥0∞)

/-- Definitional expansion of `ProbabilityTheory.eGBONorm`. -/
lemma eGBONorm_def (θ L : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    eGBONorm θ L X μ =
      ⨅ (η : ℝ≥0) (_ : 0 < η)
        (_ : ∫⁻ ω, ENNReal.ofReal (gboFun θ L (|X ω| / η)) ∂μ ≤ 1), (η : ℝ≥0∞) := by rfl

/-- The real-valued Generalized Bernstein--Orlicz norm of $X$ under $\mu$. -/
def gboNorm (θ L : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (eGBONorm θ L X μ).toReal

/-- Definitional expansion of `ProbabilityTheory.gboNorm`. -/
lemma gboNorm_def (θ L : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    gboNorm θ L X μ = (eGBONorm θ L X μ).toReal := by rfl

/-- Membership in the Generalized Bernstein--Orlicz space $L^{\Psi_{\theta, L}}(\mu)$. -/
def MemGBO (θ L : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  eGBONorm θ L X μ ≠ ⊤

/-- Definitional expansion of `ProbabilityTheory.MemGBO`. -/
lemma memGBO_def (θ L : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    MemGBO θ L X μ = (eGBONorm θ L X μ ≠ ⊤) := by rfl

/-- Characterization of `ProbabilityTheory.MemGBO` as finiteness of `eGBONorm`. -/
@[simp, grind =] theorem memGBO_iff {θ L : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    MemGBO θ L X μ ↔ eGBONorm θ L X μ ≠ ⊤ := by rfl

/-- `MemGBO` is equivalent to `eGBONorm θ L X μ < ⊤`. -/
theorem memGBO_iff_lt_top {θ L : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    MemGBO θ L X μ ↔ eGBONorm θ L X μ < ⊤ := lt_top_iff_ne_top.symm

/-- Nonnegativity of `gboNorm`. -/
theorem gboNorm_nonneg (θ L : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    0 ≤ gboNorm θ L X μ := ENNReal.toReal_nonneg

/-- For $\theta > 0$ and $L \ge 0$, the zero variable has extended GBO norm $0$. -/
@[simp, grind =] theorem eGBONorm_zero {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) (μ : Measure Ω) :
    eGBONorm θ L (0 : Ω → ℝ) μ = 0 := by
  refine nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ ?_
  rw [zero_add, eGBONorm_def]
  refine iInf₂_le_of_le c hc (iInf_le _ ?_)
  simp [gboFun_zero hθ hL]

/-- For $\theta > 0$ and $L \ge 0$, the zero variable has real GBO norm $0$. -/
@[simp, grind =] theorem gboNorm_zero {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) (μ : Measure Ω) :
    gboNorm θ L (0 : Ω → ℝ) μ = 0 := by
  simp [gboNorm_def, eGBONorm_zero hθ hL]

/-- Negation invariance of `eGBONorm`. -/
@[simp, grind =] theorem eGBONorm_neg (θ L : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    eGBONorm θ L (-X) μ = eGBONorm θ L X μ := by
  simp [eGBONorm_def]

/-- Negation invariance of `gboNorm`. -/
@[simp, grind =] theorem gboNorm_neg (θ L : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    gboNorm θ L (-X) μ = gboNorm θ L X μ := by
  simp [gboNorm_def]

/-- Absolute-value invariance of `eGBONorm`. -/
@[simp] theorem eGBONorm_abs (θ L : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    eGBONorm θ L (fun ω ↦ |X ω|) μ = eGBONorm θ L X μ := by
  simp [eGBONorm_def]

/-- Absolute-value invariance of `gboNorm`. -/
@[simp] theorem gboNorm_abs (θ L : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    gboNorm θ L (fun ω ↦ |X ω|) μ = gboNorm θ L X μ := by
  simp [gboNorm_def]

/-- Almost-everywhere congruence invariance of `eGBONorm`. -/
theorem eGBONorm_congr_ae {θ L : ℝ} {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    eGBONorm θ L X μ = eGBONorm θ L Y μ := by
  simp_rw [eGBONorm_def, show ∀ η : ℝ≥0,
    ∫⁻ ω, ENNReal.ofReal (gboFun θ L (|X ω| / η)) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (gboFun θ L (|Y ω| / η)) ∂μ from fun η ↦
    lintegral_congr_ae (hXY.mono fun _ hω ↦ by dsimp only; rw [hω])]

/-- Almost-everywhere congruence invariance of `gboNorm`. -/
theorem gboNorm_congr_ae {θ L : ℝ} {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    gboNorm θ L X μ = gboNorm θ L Y μ := by
  rw [gboNorm_def, gboNorm_def, eGBONorm_congr_ae hXY]

/-- Almost-everywhere monotonicity of `eGBONorm` for $\theta > 0$ and $L \ge 0$. -/
theorem eGBONorm_mono_ae {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) {X Y : Ω → ℝ} {μ : Measure Ω}
    (hXY : ∀ᵐ ω ∂μ, |X ω| ≤ |Y ω|) : eGBONorm θ L X μ ≤ eGBONorm θ L Y μ := by
  rw [eGBONorm_def, eGBONorm_def]
  refine le_iInf₂ fun η hη ↦ le_iInf fun hint ↦ ?_
  refine iInf₂_le_of_le η hη (iInf_le _ (le_trans ?_ hint))
  refine lintegral_mono_ae (hXY.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal ?_)
  exact gboFun_mono hθ hL (div_nonneg (abs_nonneg _) η.coe_nonneg)
    (div_le_div_of_nonneg_right hω η.coe_nonneg)

/-- Almost-everywhere monotonicity of `gboNorm` when $Y \in L^{\Psi_{\theta, L}}(\mu)$. -/
theorem gboNorm_mono_ae {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) {X Y : Ω → ℝ} {μ : Measure Ω}
    (hY : MemGBO θ L Y μ) (hXY : ∀ᵐ ω ∂μ, |X ω| ≤ |Y ω|) :
    gboNorm θ L X μ ≤ gboNorm θ L Y μ :=
  ENNReal.toReal_mono hY (eGBONorm_mono_ae hθ hL hXY)

/-- Positive homogeneity of `eGBONorm` for $\theta > 0$ and $L \ge 0$. -/
theorem eGBONorm_const_mul {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) (a : ℝ) (X : Ω → ℝ)
    (μ : Measure Ω) :
    eGBONorm θ L (fun ω ↦ a * X ω) μ = ENNReal.ofReal |a| * eGBONorm θ L X μ := by
  by_cases ha : a = 0
  · subst ha
    have hfn : (fun ω : Ω ↦ (0 : ℝ) * X ω) = (0 : Ω → ℝ) := funext fun _ ↦ zero_mul _
    rw [hfn, eGBONorm_zero hθ hL, abs_zero, ENNReal.ofReal_zero, zero_mul]
  · set r : ℝ≥0 := ⟨|a|, abs_nonneg a⟩
    have hr : 0 < r := NNReal.coe_pos.mp (abs_pos.mpr ha)
    have hr_ne : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hr.ne'
    have hof : ENNReal.ofReal |a| = (r : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (abs_nonneg a)
    have hr_coe : (r : ℝ) = |a| := rfl
    rw [hof]
    refine le_antisymm ?_ ?_
    · rw [mul_comm (r : ℝ≥0∞),
        ← ENNReal.div_le_iff_le_mul (Or.inl hr_ne) (Or.inl ENNReal.coe_ne_top)]
      conv_rhs => rw [eGBONorm_def]
      refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl hr_ne) (Or.inl ENNReal.coe_ne_top), eGBONorm_def]
      refine (iInf₂_le_of_le (r * c) (mul_pos hr hc) (iInf_le _ ?_)).trans_eq
        (by rw [ENNReal.coe_mul, mul_comm])
      convert hint using 2
      ext ω
      congr 2
      rw [abs_mul, NNReal.coe_mul, hr_coe, mul_div_mul_left _ _ (abs_pos.mpr ha).ne']
    · conv_rhs => rw [eGBONorm_def]
      refine le_iInf₂ fun η hη ↦ le_iInf fun hint ↦ ?_
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hr_ne) (Or.inl ENNReal.coe_ne_top),
        eGBONorm_def]
      refine (iInf₂_le_of_le (η / r) (div_pos hη hr) (iInf_le _ ?_)).trans_eq
        (ENNReal.coe_div hr.ne')
      convert hint using 2
      ext ω
      congr 2
      rw [abs_mul, NNReal.coe_div, hr_coe, div_div_eq_mul_div, mul_comm (|X ω|)]

/-- Positive homogeneity of `gboNorm` for $\theta > 0$ and $L \ge 0$. -/
theorem gboNorm_const_mul {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) (a : ℝ) (X : Ω → ℝ)
    (μ : Measure Ω) :
    gboNorm θ L (fun ω ↦ a * X ω) μ = |a| * gboNorm θ L X μ := by
  rw [gboNorm_def, gboNorm_def, eGBONorm_const_mul hθ hL, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg a)]

/-- Antitonicity of `eGBONorm` in $L$ for $\theta > 0$ and $0 \le L_1 \le L_2$. -/
theorem eGBONorm_anti_L {θ L₁ L₂ : ℝ} (hθ : 0 < θ) (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂)
    (X : Ω → ℝ) (μ : Measure Ω) :
    eGBONorm θ L₂ X μ ≤ eGBONorm θ L₁ X μ := by
  rw [eGBONorm_def, eGBONorm_def]
  refine le_iInf₂ fun η hη ↦ le_iInf fun hint ↦ ?_
  refine iInf₂_le_of_le η hη (iInf_le _ (le_trans ?_ hint))
  refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
  exact gboFun_anti_L hθ hL₁ hL (div_nonneg (abs_nonneg _) η.coe_nonneg)

/-- Antitonicity of `gboNorm` in $L$ when $X \in L^{\Psi_{\theta, L_1}}(\mu)$. -/
theorem gboNorm_anti_L {θ L₁ L₂ : ℝ} (hθ : 0 < θ) (hL₁ : 0 ≤ L₁) (hL : L₁ ≤ L₂)
    {X : Ω → ℝ} {μ : Measure Ω} (hX : MemGBO θ L₁ X μ) :
    gboNorm θ L₂ X μ ≤ gboNorm θ L₁ X μ :=
  ENNReal.toReal_mono hX (eGBONorm_anti_L hθ hL₁ hL X μ)

/-- At $L = 0$, the extended GBO norm coincides with the sub-Gaussian $\psi_2$ Orlicz norm. -/
theorem eGBONorm_zero_L_eq_eOrliczPsiNorm_two {θ : ℝ} (hθ : 0 < θ) (X : Ω → ℝ) (μ : Measure Ω) :
    eGBONorm θ 0 X μ = eOrliczPsiNorm 2 X μ := by
  simp only [eGBONorm_def, eOrliczPsiNorm_def]
  congr 1; funext η; congr 1; funext _
  simp_rw [show ∀ ω, gboFun θ 0 (|X ω| / (η : ℝ)) = psiOrlicz 2 (|X ω| / (η : ℝ)) from
    fun ω ↦ by
      rw [gboFun_zero_L hθ (div_nonneg (abs_nonneg _) η.coe_nonneg), psiOrlicz_def,
        Real.rpow_two]]

/-- At $L = 0$, the real GBO norm coincides with the sub-Gaussian $\psi_2$ Orlicz norm. -/
theorem gboNorm_zero_L_eq_psiOrliczNorm_two {θ : ℝ} (hθ : 0 < θ) (X : Ω → ℝ) (μ : Measure Ω) :
    gboNorm θ 0 X μ = psiOrliczNorm 2 X μ := by
  rw [gboNorm_def, psiOrliczNorm_def, eGBONorm_zero_L_eq_eOrliczPsiNorm_two hθ]

/-- **Threshold attainment for `eGBONorm`**: for $\theta > 0$, $L \ge 0$, a.e.-strongly-measurable
$X$, and $\eta > 0$, `eGBONorm θ L X μ ≤ η` iff
`∫⁻ ω, ENNReal.ofReal (gboFun θ L (|X ω| / η)) ∂μ ≤ 1`. -/
theorem eGBONorm_le_coe_iff {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) {X : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) {η : ℝ≥0} (hη : 0 < η) :
    eGBONorm θ L X μ ≤ (η : ℝ≥0∞) ↔
      ∫⁻ ω, ENNReal.ofReal (gboFun θ L (|X ω| / (η : ℝ))) ∂μ ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun hint ↦ iInf₂_le_of_le η hη (iInf_le _ hint)⟩
  set ηSeq : ℕ → ℝ≥0 := fun n ↦ η * (1 + ((n : ℝ≥0) + 1)⁻¹)
  have hη_lt : ∀ n, η < ηSeq n := fun n ↦
    lt_mul_of_one_lt_right hη (lt_add_of_pos_right 1 (inv_pos.2 (by positivity)))
  have hseq_le : ∀ n, ∫⁻ ω, ENNReal.ofReal (gboFun θ L (|X ω| / (ηSeq n : ℝ))) ∂μ ≤ 1 := fun n ↦ by
    have hlt := hle.trans_lt (ENNReal.coe_lt_coe.2 (hη_lt n))
    simp only [eGBONorm_def, iInf_lt_iff, exists_prop] at hlt
    obtain ⟨d, hd0, hd_int, hdη⟩ := hlt
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_).trans hd_int
    exact gboFun_mono hθ hL (div_nonneg (abs_nonneg _) (ηSeq n).coe_nonneg)
      (div_le_div_of_nonneg_left (abs_nonneg _) (NNReal.coe_pos.2 hd0)
        (NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 hdη.le)))
  have hae_meas : ∀ n,
      AEMeasurable (fun ω ↦ ENNReal.ofReal (gboFun θ L (|X ω| / (ηSeq n : ℝ)))) μ := fun n ↦ by
    have h1 : AEMeasurable (fun ω ↦ |X ω| / (ηSeq n : ℝ)) μ := by
      simpa only [Real.norm_eq_abs] using hX.norm.aemeasurable.div_const (ηSeq n : ℝ)
    exact (ENNReal.continuous_ofReal.measurable.comp (gboFun_measurable hθ hL)).comp_aemeasurable h1
  have hmono : ∀ ω, Monotone (fun n ↦ ENNReal.ofReal (gboFun θ L (|X ω| / (ηSeq n : ℝ)))) :=
    fun ω m n hmn ↦ ENNReal.ofReal_le_ofReal <|
      gboFun_mono hθ hL (div_nonneg (abs_nonneg _) (ηSeq m).coe_nonneg) <|
        div_le_div_of_nonneg_left (abs_nonneg _)
          (NNReal.coe_pos.2 (hη.trans (hη_lt n))) <|
          NNReal.coe_le_coe.2 <| mul_le_mul_of_nonneg_left
            (add_le_add_right
              (inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.2 hmn) 1)) 1)
            zero_le
  have hsup : ∀ ω, (⨆ n, ENNReal.ofReal (gboFun θ L (|X ω| / (ηSeq n : ℝ)))) =
      ENNReal.ofReal (gboFun θ L (|X ω| / (η : ℝ))) := fun ω ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ (η : ℝ) * (1 + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 ((η : ℝ) * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    have htend_η : Tendsto (fun n : ℕ ↦ (ηSeq n : ℝ)) atTop (𝓝 (η : ℝ)) := by
      simpa [ηSeq, one_div] using h1
    have hmem : ∀ n, |X ω| / (ηSeq n : ℝ) ∈ Set.Ici (0 : ℝ) := fun n ↦
      div_nonneg (abs_nonneg _) (ηSeq n).coe_nonneg
    have hle_pt : ∀ n, |X ω| / (ηSeq n : ℝ) ≤ |X ω| / (η : ℝ) := fun n ↦
      div_le_div_of_nonneg_left (abs_nonneg _) (NNReal.coe_pos.2 hη)
        (NNReal.coe_le_coe.2 (hη_lt n).le)
    have htend_within : Tendsto (fun n ↦ |X ω| / (ηSeq n : ℝ)) atTop
        (𝓝[Set.Ici 0] (|X ω| / (η : ℝ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div htend_η (NNReal.coe_pos.2 hη).ne') (Eventually.of_forall hmem)
    have hcont : ContinuousWithinAt (fun x ↦ ENNReal.ofReal (gboFun θ L x))
        (Set.Ici 0) (|X ω| / (η : ℝ)) :=
      ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (gboFun_continuousOn hθ hL (|X ω| / (η : ℝ)) (div_nonneg (abs_nonneg _) η.coe_nonneg))
    exact tendsto_nhds_unique
      (tendsto_atTop_ciSup (hmono ω) ⟨ENNReal.ofReal (gboFun θ L (|X ω| / (η : ℝ))), by
        rintro _ ⟨n, rfl⟩
        exact ENNReal.ofReal_le_ofReal (gboFun_mono hθ hL (hmem n) (hle_pt n))⟩)
      (hcont.tendsto.comp htend_within)
  have hmct := lintegral_iSup' hae_meas (Eventually.of_forall hmono)
  simp_rw [hsup] at hmct
  exact hmct ▸ iSup_le hseq_le

/-- **Infimum attainment**: for $\theta > 0$, $L \ge 0$, a.e.-strongly-measurable
$X \in L^{\Psi_{\theta, L}}(\mu)$ with $\|X\|_{\Psi_{\theta, L}} > 0$, the modular bound
$\le 1$ holds at $\|X\|_{\Psi_{\theta, L}}$. -/
theorem lintegral_gboFun_div_gboNorm_le_one {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L)
    {X : Ω → ℝ} {μ : Measure Ω} (hX : AEStronglyMeasurable X μ)
    (hmem : MemGBO θ L X μ) (hpos : 0 < gboNorm θ L X μ) :
    ∫⁻ ω, ENNReal.ofReal (gboFun θ L (|X ω| / gboNorm θ L X μ)) ∂μ ≤ 1 := by
  have hne0 : eGBONorm θ L X μ ≠ 0 := fun h0 ↦ by
    rw [gboNorm_def, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  exact (eGBONorm_le_coe_iff hθ hL hX (ENNReal.toNNReal_pos hne0 hmem)).mp
    (ENNReal.coe_toNNReal hmem).symm.le

/-- **Nullity characterization**: for $\theta > 0$, $L \ge 0$, and a.e.-strongly-measurable $X$,
`eGBONorm θ L X μ = 0 ↔ X =ᵐ[μ] 0`. -/
theorem eGBONorm_eq_zero_iff {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) {X : Ω → ℝ} {μ : Measure Ω}
    (hX : AEStronglyMeasurable X μ) :
    eGBONorm θ L X μ = 0 ↔ X =ᵐ[μ] 0 := by
  constructor
  · intro h0
    have h_eps : ∀ ε : ℝ≥0, 0 < ε → μ {ω | (ε : ℝ) ≤ |X ω|} = 0 := fun ε hε ↦ by
      by_contra hμ_ne
      obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, 1 < (M : ℝ≥0∞) * μ {ω | (ε : ℝ) ≤ |X ω|} := by
        rcases eq_or_ne (μ {ω | (ε : ℝ) ≤ |X ω|}) ⊤ with htop | hfin
        · exact ⟨1, by rw [htop, ENNReal.coe_one, one_mul]; exact ENNReal.one_lt_top⟩
        · lift μ {ω | (ε : ℝ) ≤ |X ω|} to ℝ≥0 using hfin with m
          have hm0 : 0 < m := pos_iff_ne_zero.2 (by exact_mod_cast hμ_ne)
          exact ⟨2 / m, by rw [← ENNReal.coe_mul, div_mul_cancel₀ 2 hm0.ne']; norm_cast⟩
      obtain ⟨u, huM, hu0⟩ := ((Filter.tendsto_atTop.mp (tendsto_gboFun_atTop hθ hL) (M : ℝ)).and
        (Filter.eventually_gt_atTop (0 : ℝ))).exists
      set uNN : ℝ≥0 := ⟨u, hu0.le⟩
      have huNN : 0 < uNN := NNReal.coe_pos.2 hu0
      have hc : 0 < ε / uNN := div_pos hε huNN
      have hint := (eGBONorm_le_coe_iff hθ hL hX hc).1 (h0 ▸ zero_le)
      have hsub : {ω | (ε : ℝ) ≤ |X ω|} ⊆
          {ω | ENNReal.ofReal (gboFun θ L u) ≤
            ENNReal.ofReal (gboFun θ L (|X ω| / ((ε / uNN : ℝ≥0) : ℝ)))} := by
        intro ω hω
        refine ENNReal.ofReal_le_ofReal (gboFun_mono hθ hL hu0.le ?_)
        rw [NNReal.coe_div, show (uNN : ℝ) = u from rfl,
          le_div_iff₀ (div_pos (NNReal.coe_pos.2 hε) hu0)]
        have : u * ((ε : ℝ) / u) = (ε : ℝ) := mul_div_cancel₀ _ hu0.ne'
        exact this.le.trans hω
      have hmeas : AEMeasurable
          (fun ω ↦ ENNReal.ofReal (gboFun θ L (|X ω| / ((ε / uNN : ℝ≥0) : ℝ)))) μ := by
        have h1 : AEMeasurable (fun ω ↦ |X ω| / ((ε / uNN : ℝ≥0) : ℝ)) μ := by
          simpa only [Real.norm_eq_abs] using hX.norm.aemeasurable.div_const _
        have hmeas_g : Measurable (fun x ↦ ENNReal.ofReal (gboFun θ L x)) :=
          ENNReal.continuous_ofReal.measurable.comp (gboFun_measurable hθ hL)
        exact hmeas_g.comp_aemeasurable h1
      have hM_le : (M : ℝ≥0∞) ≤ ENNReal.ofReal (gboFun θ L u) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal huM
      have hge := (mul_le_mul_of_nonneg_right hM_le zero_le).trans <|
        (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans <|
          mul_meas_ge_le_lintegral₀ hmeas (ENNReal.ofReal (gboFun θ L u))
      exact (hM.trans_le (hge.trans hint)).false
    have hae : ∀ᵐ ω ∂μ, ∀ n : ℕ, |X ω| < 1 / ((n : ℝ) + 1) :=
      ae_all_iff.2 fun n ↦ ae_iff.2 <| by
        have hpos : (0 : ℝ≥0) < (1 / ((n : ℝ≥0) + 1)) := by positivity
        simpa only [not_lt, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast]
          using h_eps (1 / ((n : ℝ≥0) + 1)) hpos
    filter_upwards [hae] with ω hω
    change X ω = 0
    exact abs_eq_zero.mp <| le_antisymm
      (le_of_tendsto_of_tendsto' (b := atTop) tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ (hω n).le) (abs_nonneg _)
  · intro hae
    rw [eGBONorm_congr_ae hae, eGBONorm_zero hθ hL]

end GBONormAPI

/-! ### Unit-normalized $g$-Orlicz gauge norm and Rademacher example -/

section UnitOrliczNormAPI

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The extended unit-normalized $g$-Orlicz gauge norm of $X$ under $\mu$:
$\|X\|_g = \inf\{\eta > 0 : \int g(|X|/\eta)\,d\mu \le 2\}$. -/
def eUnitOrliczNorm (g : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨅ (η : ℝ≥0) (_ : 0 < η)
    (_ : ∫⁻ ω, ENNReal.ofReal (g (|X ω| / η)) ∂μ ≤ 2), (η : ℝ≥0∞)

/-- Definitional expansion of `ProbabilityTheory.eUnitOrliczNorm`. -/
lemma eUnitOrliczNorm_def (g : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    eUnitOrliczNorm g X μ =
      ⨅ (η : ℝ≥0) (_ : 0 < η)
        (_ : ∫⁻ ω, ENNReal.ofReal (g (|X ω| / η)) ∂μ ≤ 2), (η : ℝ≥0∞) := by rfl

/-- The real-valued unit-normalized $g$-Orlicz gauge norm of $X$ under $\mu$. -/
def unitOrliczNorm (g : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (eUnitOrliczNorm g X μ).toReal

/-- Definitional expansion of `ProbabilityTheory.unitOrliczNorm`. -/
lemma unitOrliczNorm_def (g : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    unitOrliczNorm g X μ = (eUnitOrliczNorm g X μ).toReal := by rfl

/-- Membership in the unit-normalized $g$-Orlicz space $L^g(\mu)$. -/
def MemUnitOrlicz (g : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  eUnitOrliczNorm g X μ ≠ ⊤

/-- Definitional expansion of `ProbabilityTheory.MemUnitOrlicz`. -/
lemma memUnitOrlicz_def (g : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    MemUnitOrlicz g X μ = (eUnitOrliczNorm g X μ ≠ ⊤) := by rfl

/-- Characterization of `ProbabilityTheory.MemUnitOrlicz` as finiteness of `eUnitOrliczNorm`. -/
@[simp, grind =] theorem memUnitOrlicz_iff {g : ℝ → ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    MemUnitOrlicz g X μ ↔ eUnitOrliczNorm g X μ ≠ ⊤ := by rfl

/-- `MemUnitOrlicz` is equivalent to `eUnitOrliczNorm g X μ < ⊤`. -/
theorem memUnitOrlicz_iff_lt_top {g : ℝ → ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    MemUnitOrlicz g X μ ↔ eUnitOrliczNorm g X μ < ⊤ := lt_top_iff_ne_top.symm

/-- Nonnegativity of `unitOrliczNorm`. -/
theorem unitOrliczNorm_nonneg (g : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    0 ≤ unitOrliczNorm g X μ := ENNReal.toReal_nonneg

/-- On a probability space, if $g(0) \le 2$ then the zero variable has extended
unit-normalized $g$-Orlicz norm $0$. -/
@[simp, grind =] theorem eUnitOrliczNorm_zero {g : ℝ → ℝ} (hg0 : g 0 ≤ 2) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : eUnitOrliczNorm g (0 : Ω → ℝ) μ = 0 := by
  refine nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ ?_
  rw [zero_add, eUnitOrliczNorm_def]
  refine iInf₂_le_of_le c hc (iInf_le _ ?_)
  simp only [Pi.zero_apply, abs_zero, zero_div, lintegral_const, measure_univ, mul_one]
  exact (ENNReal.ofReal_le_ofReal hg0).trans_eq (by norm_num)

/-- On a probability space, if $g(0) \le 2$ then the zero variable has real
unit-normalized $g$-Orlicz norm $0$. -/
@[simp, grind =] theorem unitOrliczNorm_zero {g : ℝ → ℝ} (hg0 : g 0 ≤ 2) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : unitOrliczNorm g (0 : Ω → ℝ) μ = 0 := by
  simp [unitOrliczNorm_def, eUnitOrliczNorm_zero hg0]

/-- Negation invariance of `eUnitOrliczNorm`. -/
@[simp, grind =] theorem eUnitOrliczNorm_neg (g : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    eUnitOrliczNorm g (-X) μ = eUnitOrliczNorm g X μ := by
  simp [eUnitOrliczNorm_def]

/-- Negation invariance of `unitOrliczNorm`. -/
@[simp, grind =] theorem unitOrliczNorm_neg (g : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    unitOrliczNorm g (-X) μ = unitOrliczNorm g X μ := by
  simp [unitOrliczNorm_def]

/-- Absolute-value invariance of `eUnitOrliczNorm`. -/
@[simp] theorem eUnitOrliczNorm_abs (g : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    eUnitOrliczNorm g (fun ω ↦ |X ω|) μ = eUnitOrliczNorm g X μ := by
  simp [eUnitOrliczNorm_def]

/-- Absolute-value invariance of `unitOrliczNorm`. -/
@[simp] theorem unitOrliczNorm_abs (g : ℝ → ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    unitOrliczNorm g (fun ω ↦ |X ω|) μ = unitOrliczNorm g X μ := by
  simp [unitOrliczNorm_def]

/-- Almost-everywhere congruence invariance of `eUnitOrliczNorm`. -/
theorem eUnitOrliczNorm_congr_ae {g : ℝ → ℝ} {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    eUnitOrliczNorm g X μ = eUnitOrliczNorm g Y μ := by
  simp_rw [eUnitOrliczNorm_def, show ∀ η : ℝ≥0,
    ∫⁻ ω, ENNReal.ofReal (g (|X ω| / η)) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (g (|Y ω| / η)) ∂μ from fun η ↦
    lintegral_congr_ae (hXY.mono fun _ hω ↦ by dsimp only; rw [hω])]

/-- Almost-everywhere congruence invariance of `unitOrliczNorm`. -/
theorem unitOrliczNorm_congr_ae {g : ℝ → ℝ} {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    unitOrliczNorm g X μ = unitOrliczNorm g Y μ := by
  rw [unitOrliczNorm_def, unitOrliczNorm_def, eUnitOrliczNorm_congr_ae hXY]

/-- Positive homogeneity of `eUnitOrliczNorm` on a probability space when $g(0) \le 2$. -/
theorem eUnitOrliczNorm_const_mul {g : ℝ → ℝ} (hg0 : g 0 ≤ 2) (a : ℝ) (X : Ω → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    eUnitOrliczNorm g (fun ω ↦ a * X ω) μ = ENNReal.ofReal |a| * eUnitOrliczNorm g X μ := by
  by_cases ha : a = 0
  · subst ha
    have hfn : (fun ω : Ω ↦ (0 : ℝ) * X ω) = (0 : Ω → ℝ) := funext fun _ ↦ zero_mul _
    rw [hfn, eUnitOrliczNorm_zero hg0, abs_zero, ENNReal.ofReal_zero, zero_mul]
  · set r : ℝ≥0 := ⟨|a|, abs_nonneg a⟩
    have hr : 0 < r := NNReal.coe_pos.mp (abs_pos.mpr ha)
    have hr_ne : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hr.ne'
    have hof : ENNReal.ofReal |a| = (r : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (abs_nonneg a)
    have hr_coe : (r : ℝ) = |a| := rfl
    rw [hof]
    refine le_antisymm ?_ ?_
    · rw [mul_comm (r : ℝ≥0∞),
        ← ENNReal.div_le_iff_le_mul (Or.inl hr_ne) (Or.inl ENNReal.coe_ne_top)]
      conv_rhs => rw [eUnitOrliczNorm_def]
      refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl hr_ne) (Or.inl ENNReal.coe_ne_top),
        eUnitOrliczNorm_def]
      refine (iInf₂_le_of_le (r * c) (mul_pos hr hc) (iInf_le _ ?_)).trans_eq
        (by rw [ENNReal.coe_mul, mul_comm])
      convert hint using 2
      ext ω
      congr 2
      rw [abs_mul, NNReal.coe_mul, hr_coe, mul_div_mul_left _ _ (abs_pos.mpr ha).ne']
    · conv_rhs => rw [eUnitOrliczNorm_def]
      refine le_iInf₂ fun η hη ↦ le_iInf fun hint ↦ ?_
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hr_ne) (Or.inl ENNReal.coe_ne_top),
        eUnitOrliczNorm_def]
      refine (iInf₂_le_of_le (η / r) (div_pos hη hr) (iInf_le _ ?_)).trans_eq
        (ENNReal.coe_div hr.ne')
      convert hint using 2
      ext ω
      congr 2
      rw [abs_mul, NNReal.coe_div, hr_coe, div_div_eq_mul_div, mul_comm (|X ω|)]

/-- Positive homogeneity of `unitOrliczNorm` on a probability space when $g(0) \le 2$. -/
theorem unitOrliczNorm_const_mul {g : ℝ → ℝ} (hg0 : g 0 ≤ 2) (a : ℝ) (X : Ω → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    unitOrliczNorm g (fun ω ↦ a * X ω) μ = |a| * unitOrliczNorm g X μ := by
  rw [unitOrliczNorm_def, unitOrliczNorm_def, eUnitOrliczNorm_const_mul hg0, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg a)]

/-- Exact bridge between the unit-normalized gauge norm with $g(x) = \exp(x^\theta)$ and the
extended $\psi_\theta$ Orlicz quasi-norm on a probability space. -/
theorem eUnitOrliczNorm_exp_rpow_eq_eOrliczPsiNorm {θ : ℝ} (hθ : 0 < θ) {X : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) :
    eUnitOrliczNorm (fun x ↦ Real.exp (x ^ θ)) X μ = eOrliczPsiNorm θ X μ := by
  simp only [eUnitOrliczNorm_def, eOrliczPsiNorm_def]
  congr 1; funext η; congr 1; funext _
  have hmeas : AEMeasurable (fun ω ↦ ENNReal.ofReal (psiOrlicz θ (|X ω| / (η : ℝ)))) μ := by
    have h1 : AEMeasurable (fun ω ↦ (|X ω| / (η : ℝ)) ^ θ) μ := by
      simpa only [Real.norm_eq_abs] using (hX.norm.aemeasurable.div_const (η : ℝ)).pow_const θ
    have h2 : AEMeasurable (fun ω ↦ Real.exp ((|X ω| / (η : ℝ)) ^ θ) - 1) μ :=
      (Real.continuous_exp.measurable.comp_aemeasurable h1).sub_const 1
    simp_rw [psiOrlicz_def]
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable h2
  have hadd :
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / (η : ℝ)) ^ θ)) ∂μ =
        (∫⁻ ω, ENNReal.ofReal (psiOrlicz θ (|X ω| / (η : ℝ))) ∂μ) + 1 := by
    have hpt : ∀ ω, ENNReal.ofReal (Real.exp ((|X ω| / (η : ℝ)) ^ θ)) =
        ENNReal.ofReal (psiOrlicz θ (|X ω| / (η : ℝ))) + 1 := fun ω ↦ by
      have h0 : 0 ≤ psiOrlicz θ (|X ω| / (η : ℝ)) :=
        psiOrlicz_zero hθ ▸ psiOrlicz_mono hθ le_rfl (div_nonneg (abs_nonneg _) η.coe_nonneg)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add h0 zero_le_one, psiOrlicz_def, sub_add_cancel]
    simp_rw [hpt]
    rw [lintegral_add_left' hmeas, lintegral_const, measure_univ, one_mul]
  have hiff :
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((|X ω| / (η : ℝ)) ^ θ)) ∂μ ≤ 2) ↔
        (∫⁻ ω, ENNReal.ofReal (psiOrlicz θ (|X ω| / (η : ℝ))) ∂μ ≤ 1) := by
    rw [hadd, show (2 : ℝ≥0∞) = 1 + 1 from one_add_one_eq_two.symm]
    exact ENNReal.add_le_add_iff_right ENNReal.one_ne_top
  exact iInf_congr_Prop hiff fun _ ↦ rfl

/-- Exact bridge between the real unit-normalized gauge norm with $g(x) = \exp(x^\theta)$ and
`psiOrliczNorm θ` on a probability space. -/
theorem unitOrliczNorm_exp_rpow_eq_psiOrliczNorm {θ : ℝ} (hθ : 0 < θ) {X : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : AEStronglyMeasurable X μ) :
    unitOrliczNorm (fun x ↦ Real.exp (x ^ θ)) X μ = psiOrliczNorm θ X μ := by
  rw [unitOrliczNorm_def, psiOrliczNorm_def, eUnitOrliczNorm_exp_rpow_eq_eOrliczPsiNorm hθ hX]

/-- The identity on the Rademacher probability space lies in
$L^{\Psi_{\theta, L}}$ for every $\theta > 0$ and $L \ge 0$, with GBO norm at most
$1 / \sqrt{\log 2}$. -/
theorem memGBO_id_rademacherMeasure {θ L : ℝ} (hθ : 0 < θ) (hL : 0 ≤ L) :
    MemGBO θ L (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure ∧
      gboNorm θ L (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure ≤ 1 / √(Real.log 2) := by
  have hrad := memOrliczPsi_id_rademacherMeasure zero_lt_two
  have hmem0 : MemGBO θ 0 (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure := by
    rw [memGBO_iff, eGBONorm_zero_L_eq_eOrliczPsiNorm_two hθ]
    exact hrad.1
  have hmem : MemGBO θ L (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure := by
    rw [memGBO_iff_lt_top]
    exact (eGBONorm_anti_L hθ le_rfl hL _ _).trans_lt (memGBO_iff_lt_top.mp hmem0)
  refine ⟨hmem, ?_⟩
  calc gboNorm θ L (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure
      ≤ gboNorm θ 0 (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure :=
        gboNorm_anti_L hθ le_rfl hL hmem0
    _ = psiOrliczNorm 2 (id : ℝ → ℝ) TauCeti.Probability.rademacherMeasure :=
        gboNorm_zero_L_eq_psiOrliczNorm_two hθ _ _
    _ = 1 / (Real.log 2) ^ (1 / (2 : ℝ)) := hrad.2
    _ = 1 / √(Real.log 2) := by rw [Real.sqrt_eq_rpow]

end UnitOrliczNormAPI

end ProbabilityTheory

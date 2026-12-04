module

public import PaperLib.Probability.Diffusion.AdditiveNoise

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Osgood and Yamada–Watanabe Moduli and Bihari–Osgood Pathwise Comparison

Formalizes Osgood drift moduli and Yamada–Watanabe volatility moduli, sharp power-law
classifications, Peano's sublinear branching non-uniqueness counterexample, the Bihari–Osgood
zero-forcing integral comparison lemma, pathwise additive-noise uniqueness under Osgood drift
moduli, and Cox–Ingersoll–Ross square-root volatility modulus witnesses.

## Main declarations

* `ProbabilityTheory.IsOsgoodModulus`, `ProbabilityTheory.IsYamadaWatanabeModulus`,
  `ProbabilityTheory.isYamadaWatanabeModulus_iff_isOsgoodModulus_sq`.
* `ProbabilityTheory.powerModulus`, `ProbabilityTheory.isYamadaWatanabeModulus_powerModulus_iff`,
  `ProbabilityTheory.isOsgoodModulus_powerModulus_iff`, `ProbabilityTheory.peanoBranching`,
  `ProbabilityTheory.solvesPathwiseAdditiveSDE_peanoBranching`,
  `ProbabilityTheory.not_unique_solvesPathwiseAdditiveSDE_powerModulus`.
* `ProbabilityTheory.eq_zero_of_le_integral_isOsgoodModulus`,
  `ProbabilityTheory.SolvesPathwiseAdditiveSDE.unique_of_isOsgoodModulus`.
* `ProbabilityTheory.isYamadaWatanabeModulus_powerModulus_half`,
  `ProbabilityTheory.not_isOsgoodModulus_powerModulus_half`,
  `ProbabilityTheory.not_isYamadaWatanabeModulus_powerModulus_quarter`,
  `ProbabilityTheory.isOsgoodModulus_powerModulus_one`,
  `ProbabilityTheory.isYamadaWatanabeModulus_sqrt_max`,
  `ProbabilityTheory.abs_sqrt_max_sub_le`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Set Real
open scoped NNReal ENNReal Topology

section Moduli

/-- $\kappa : \mathbb{R} \to \mathbb{R}$ is an Osgood modulus on $(0, \delta_0]$ ($\delta_0 > 0$)
if $\kappa(0) = 0$, $\kappa$ is continuous and nondecreasing on $[0, \infty)$, strictly positive on
$(0, \infty)$, and $\lim_{r \to 0^+} \int_r^{\delta_0} \kappa(u)^{-1}\,\mathrm{d}u = +\infty$. -/
def IsOsgoodModulus (κ : ℝ → ℝ) (δ₀ : ℝ) : Prop :=
  0 < δ₀ ∧ κ 0 = 0 ∧ ContinuousOn κ (Ici 0) ∧ MonotoneOn κ (Ici 0) ∧
    (∀ u > 0, 0 < κ u) ∧ Tendsto (fun r : ℝ ↦ ∫ u in r..δ₀, (κ u)⁻¹) (𝓝[>] 0) atTop

/-- Definitional characterization of `IsOsgoodModulus`. -/
@[simp, grind =] lemma isOsgoodModulus_iff {κ : ℝ → ℝ} {δ₀ : ℝ} :
    IsOsgoodModulus κ δ₀ ↔ 0 < δ₀ ∧ κ 0 = 0 ∧ ContinuousOn κ (Ici 0) ∧ MonotoneOn κ (Ici 0) ∧
      (∀ u > 0, 0 < κ u) ∧ Tendsto (fun r : ℝ ↦ ∫ u in r..δ₀, (κ u)⁻¹) (𝓝[>] 0) atTop := Iff.rfl

namespace IsOsgoodModulus

variable {κ : ℝ → ℝ} {δ₀ : ℝ}

/-- Strict positivity $0 < \delta_0$ of the upper cutoff of an Osgood modulus. -/
protected lemma delta_pos (h : IsOsgoodModulus κ δ₀) : 0 < δ₀ := h.1

/-- Vanishing at zero $\kappa(0) = 0$ of an Osgood modulus. -/
protected lemma apply_zero (h : IsOsgoodModulus κ δ₀) : κ 0 = 0 := h.2.1

/-- Continuity of an Osgood modulus on $[0, \infty)$. -/
protected lemma continuousOn (h : IsOsgoodModulus κ δ₀) : ContinuousOn κ (Ici 0) := h.2.2.1

/-- Monotonicity of an Osgood modulus on $[0, \infty)$. -/
protected lemma monotoneOn (h : IsOsgoodModulus κ δ₀) : MonotoneOn κ (Ici 0) := h.2.2.2.1

/-- Strict positivity $\kappa(u) > 0$ for all $u > 0$. -/
protected lemma pos (h : IsOsgoodModulus κ δ₀) {u : ℝ} (hu : 0 < u) : 0 < κ u := h.2.2.2.2.1 u hu

/-- Divergence $\lim_{r \to 0^+} \int_r^{\delta_0} \kappa(u)^{-1}\,\mathrm{d}u = +\infty$. -/
protected lemma tendsto_integral_inv (h : IsOsgoodModulus κ δ₀) :
    Tendsto (fun r : ℝ ↦ ∫ u in r..δ₀, (κ u)⁻¹) (𝓝[>] 0) atTop := h.2.2.2.2.2

/-- Nonnegativity $0 \le \kappa(u)$ for all $u \ge 0$. -/
protected lemma nonneg_of_nonneg (h : IsOsgoodModulus κ δ₀) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ κ u := by
  simpa [h.apply_zero] using h.monotoneOn (by simp : (0 : ℝ) ∈ Ici 0) hu hu

/-- Interval integrability of $u \mapsto \kappa(u)^{-1}$ on $[a, b]$ for any $a, b > 0$. -/
lemma intervalIntegrable_inv (h : IsOsgoodModulus κ δ₀) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun u ↦ (κ u)⁻¹) volume a b := by
  refine (ContinuousOn.inv₀ (h.continuousOn.mono ?_) ?_).intervalIntegrable
  · exact fun _ hu ↦ (lt_of_lt_of_le (lt_min ha hb) hu.1).le
  · exact fun _ hu ↦ (h.pos (lt_of_lt_of_le (lt_min ha hb) hu.1)).ne'

/-- Cutoff-independence of the Osgood integral divergence: $\int_r^\varepsilon \kappa(u)^{-1}\,
\mathrm{d}u \to +\infty$ as $r \to 0^+$ for any $\varepsilon > 0$. -/
lemma tendsto_integral_inv_of_pos (h : IsOsgoodModulus κ δ₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r : ℝ ↦ ∫ u in r..ε, (κ u)⁻¹) (𝓝[>] 0) atTop := by
  have hev : (fun r : ℝ ↦ (∫ u in r..δ₀, (κ u)⁻¹) - ∫ u in ε..δ₀, (κ u)⁻¹) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ ∫ u in r..ε, (κ u)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    linarith [(intervalIntegral.integral_add_adjacent_intervals
      (h.intervalIntegrable_inv hr hε) (h.intervalIntegrable_inv hε h.delta_pos)).symm]
  exact (tendsto_atTop_add_const_right _ (-(∫ u in ε..δ₀, (κ u)⁻¹)) h.tendsto_integral_inv).congr'
    (by simpa [sub_eq_add_neg] using hev)

/-- Congruence of `IsOsgoodModulus` under pointwise agreement on $[0, \infty)$. -/
lemma congr {κ' : ℝ → ℝ} (h : IsOsgoodModulus κ δ₀) (h_eq : EqOn κ κ' (Ici 0)) :
    IsOsgoodModulus κ' δ₀ := by
  refine ⟨h.delta_pos, h_eq (by simp : (0 : ℝ) ∈ Ici 0) ▸ h.apply_zero,
    h.continuousOn.congr h_eq.symm, h.monotoneOn.congr h_eq,
    fun u hu ↦ h_eq hu.le ▸ h.pos hu, h.tendsto_integral_inv.congr' ?_⟩
  filter_upwards [Ioc_mem_nhdsGT h.delta_pos] with r hr
  exact intervalIntegral.integral_congr fun u hu ↦ by
    rw [uIcc_of_le hr.2] at hu; rw [h_eq (hr.1.le.trans hu.1)]

end IsOsgoodModulus

/-- $\rho : \mathbb{R} \to \mathbb{R}$ is a Yamada–Watanabe modulus on $(0, \delta_0]$
($\delta_0 > 0$) if $\rho(0) = 0$, $\rho$ is continuous and nondecreasing on $[0, \infty)$,
strictly positive on $(0, \infty)$, and $\lim_{r \to 0^+} \int_r^{\delta_0}
\rho(u)^{-2}\,\mathrm{d}u = +\infty$. -/
def IsYamadaWatanabeModulus (ρ : ℝ → ℝ) (δ₀ : ℝ) : Prop :=
  0 < δ₀ ∧ ρ 0 = 0 ∧ ContinuousOn ρ (Ici 0) ∧ MonotoneOn ρ (Ici 0) ∧
    (∀ u > 0, 0 < ρ u) ∧ Tendsto (fun r : ℝ ↦ ∫ u in r..δ₀, (ρ u ^ 2)⁻¹) (𝓝[>] 0) atTop

/-- Definitional characterization of `IsYamadaWatanabeModulus`. -/
@[simp, grind =] lemma isYamadaWatanabeModulus_iff {ρ : ℝ → ℝ} {δ₀ : ℝ} :
    IsYamadaWatanabeModulus ρ δ₀ ↔ 0 < δ₀ ∧ ρ 0 = 0 ∧ ContinuousOn ρ (Ici 0) ∧
      MonotoneOn ρ (Ici 0) ∧ (∀ u > 0, 0 < ρ u) ∧
      Tendsto (fun r : ℝ ↦ ∫ u in r..δ₀, (ρ u ^ 2)⁻¹) (𝓝[>] 0) atTop := Iff.rfl

namespace IsYamadaWatanabeModulus

variable {ρ : ℝ → ℝ} {δ₀ : ℝ}

/-- Strict positivity $0 < \delta_0$ of the upper cutoff of a Yamada–Watanabe modulus. -/
protected lemma delta_pos (h : IsYamadaWatanabeModulus ρ δ₀) : 0 < δ₀ := h.1

/-- Vanishing at zero $\rho(0) = 0$ of a Yamada–Watanabe modulus. -/
protected lemma apply_zero (h : IsYamadaWatanabeModulus ρ δ₀) : ρ 0 = 0 := h.2.1

/-- Continuity of a Yamada–Watanabe modulus on $[0, \infty)$. -/
protected lemma continuousOn (h : IsYamadaWatanabeModulus ρ δ₀) : ContinuousOn ρ (Ici 0) := h.2.2.1

/-- Monotonicity of a Yamada–Watanabe modulus on $[0, \infty)$. -/
protected lemma monotoneOn (h : IsYamadaWatanabeModulus ρ δ₀) : MonotoneOn ρ (Ici 0) := h.2.2.2.1

/-- Strict positivity $\rho(u) > 0$ for all $u > 0$. -/
protected lemma pos (h : IsYamadaWatanabeModulus ρ δ₀) {u : ℝ} (hu : 0 < u) : 0 < ρ u :=
  h.2.2.2.2.1 u hu

/-- Divergence $\lim_{r \to 0^+} \int_r^{\delta_0} \rho(u)^{-2}\,\mathrm{d}u = +\infty$. -/
protected lemma tendsto_integral_inv_sq (h : IsYamadaWatanabeModulus ρ δ₀) :
    Tendsto (fun r : ℝ ↦ ∫ u in r..δ₀, (ρ u ^ 2)⁻¹) (𝓝[>] 0) atTop := h.2.2.2.2.2

/-- Nonnegativity $0 \le \rho(u)$ for all $u \ge 0$. -/
protected lemma nonneg_of_nonneg (h : IsYamadaWatanabeModulus ρ δ₀) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ρ u := by simpa [h.apply_zero] using h.monotoneOn (by simp : (0 : ℝ) ∈ Ici 0) hu hu

/-- The square $u \mapsto \rho(u)^2$ of a Yamada–Watanabe modulus is an Osgood modulus. -/
lemma isOsgoodModulus_sq (h : IsYamadaWatanabeModulus ρ δ₀) :
    IsOsgoodModulus (fun u ↦ ρ u ^ 2) δ₀ :=
  ⟨h.delta_pos, by simp [h.apply_zero], h.continuousOn.pow 2,
    fun _ hx _ hy hxy ↦ pow_le_pow_left₀ (h.nonneg_of_nonneg hx) (h.monotoneOn hx hy hxy) 2,
    fun _ hu ↦ sq_pos_of_pos (h.pos hu), h.tendsto_integral_inv_sq⟩

/-- Congruence of `IsYamadaWatanabeModulus` under pointwise agreement on $[0, \infty)$. -/
lemma congr {ρ' : ℝ → ℝ} (h : IsYamadaWatanabeModulus ρ δ₀) (h_eq : EqOn ρ ρ' (Ici 0)) :
    IsYamadaWatanabeModulus ρ' δ₀ := by
  refine ⟨h.delta_pos, h_eq (by simp : (0 : ℝ) ∈ Ici 0) ▸ h.apply_zero,
    h.continuousOn.congr h_eq.symm, h.monotoneOn.congr h_eq,
    fun u hu ↦ h_eq hu.le ▸ h.pos hu, h.tendsto_integral_inv_sq.congr' ?_⟩
  filter_upwards [Ioc_mem_nhdsGT h.delta_pos] with r hr
  exact intervalIntegral.integral_congr fun u hu ↦ by
    rw [uIcc_of_le hr.2] at hu; rw [h_eq (hr.1.le.trans hu.1)]

end IsYamadaWatanabeModulus

/-- For $\rho : \mathbb{R} \to \mathbb{R}$ nonnegative on $[0, \infty)$, $\rho$ is a
Yamada–Watanabe modulus on $(0, \delta_0]$ iff $u \mapsto \rho(u)^2$ is an Osgood modulus on
$(0, \delta_0]$. -/
theorem isYamadaWatanabeModulus_iff_isOsgoodModulus_sq {ρ : ℝ → ℝ} {δ₀ : ℝ}
    (hρ_nonneg : ∀ u ≥ 0, 0 ≤ ρ u) :
    IsYamadaWatanabeModulus ρ δ₀ ↔ IsOsgoodModulus (fun u ↦ ρ u ^ 2) δ₀ := by
  refine ⟨IsYamadaWatanabeModulus.isOsgoodModulus_sq, fun h ↦ ?_⟩
  have h_eq : EqOn (fun u ↦ Real.sqrt (ρ u ^ 2)) ρ (Ici 0) :=
    fun u hu ↦ Real.sqrt_sq (hρ_nonneg u hu)
  exact ⟨h.delta_pos, sq_eq_zero_iff.mp h.apply_zero,
    (Real.continuous_sqrt.comp_continuousOn h.continuousOn).congr h_eq.symm,
    fun x hx y hy hxy ↦ h_eq hx ▸ h_eq hy ▸ Real.sqrt_le_sqrt (h.monotoneOn hx hy hxy),
    fun u hu ↦ lt_of_le_of_ne (hρ_nonneg u hu.le) (fun h0 ↦ (h.pos hu).ne' (by simp [← h0])),
    h.tendsto_integral_inv⟩

end Moduli

section PowerLawAndBihariOsgood

/-- Canonical power modulus $\rho_\alpha(u) = \max(u, 0)^\alpha$ on $\mathbb{R}$. -/
noncomputable def powerModulus (α u : ℝ) : ℝ := max u 0 ^ α

/-- Function-level definition of `powerModulus`. -/
lemma powerModulus_def (α : ℝ) : powerModulus α = fun u ↦ max u 0 ^ α := rfl

/-- Pointwise evaluation formula for `powerModulus`. -/
@[simp, grind =] lemma powerModulus_apply (α u : ℝ) : powerModulus α u = max u 0 ^ α := rfl

/-- For $u \ge 0$, `powerModulus α u` equals $u^\alpha$. -/
lemma powerModulus_of_nonneg {α u : ℝ} (hu : 0 ≤ u) : powerModulus α u = u ^ α := by
  simp [powerModulus_apply, max_eq_left hu]

/-- Sharp power-law classification of Osgood moduli on $(0, 1]$: for $\beta > 0$,
`powerModulus β` is an Osgood modulus on $(0, 1]$ if and only if $1 \le \beta$. -/
theorem isOsgoodModulus_powerModulus_iff {β : ℝ} (hβ : 0 < β) :
    IsOsgoodModulus (powerModulus β) 1 ↔ 1 ≤ β := by
  have hint : ∀ r > 0, r ≤ 1 → (∫ u in r..1, (powerModulus β u)⁻¹) = ∫ u in r..1, u ^ (-β) :=
    fun r hr hr1 ↦ intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hr1] at hu
      have hu0 : 0 < u := lt_of_lt_of_le hr hu.1
      rw [powerModulus_of_nonneg hu0.le, rpow_neg hu0.le]
  refine ⟨fun h ↦ ?_, fun hle ↦ ⟨zero_lt_one, by simp [powerModulus_apply, zero_rpow hβ.ne'],
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hβ.le).congr fun _ ↦ powerModulus_of_nonneg,
    fun x hx y hy hxy ↦ by
      rw [powerModulus_of_nonneg hx, powerModulus_of_nonneg hy]; exact rpow_le_rpow hx hxy hβ.le,
    fun u hu ↦ by rw [powerModulus_of_nonneg hu.le]; exact rpow_pos_of_pos hu β, ?_⟩⟩
  · by_contra! hlt
    have hp : 0 < -β + 1 := by linarith
    have hpow0 : Tendsto (fun r : ℝ ↦ r ^ (-β + 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa [zero_rpow hp.ne'] using
        ((continuousAt_id (x := (0 : ℝ))).rpow_const (Or.inr hp.le)).tendsto.mono_left
          nhdsWithin_le_nhds
    have hconv := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow0).div_const (-β + 1)
    have hev : (fun r : ℝ ↦ ∫ u in r..1, (powerModulus β u)⁻¹) =ᶠ[𝓝[>] 0]
        fun r : ℝ ↦ (1 - r ^ (-β + 1)) / (-β + 1) := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
      rw [hint r hr.1 hr.2, integral_rpow (Or.inl (by linarith)), one_rpow]
    exact not_tendsto_nhds_of_tendsto_atTop h.tendsto_integral_inv _ (hconv.congr' hev.symm)
  · rcases eq_or_lt_of_le hle with rfl | hgt
    · refine (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).congr' ?_
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
      dsimp only [Function.comp_def]
      rw [hint r hr.1 hr.2, intervalIntegral.integral_congr fun u _ ↦ rpow_neg_one u,
        integral_inv_of_pos hr.1 zero_lt_one, Real.log_div one_ne_zero hr.1.ne', Real.log_one,
        zero_sub]
    · refine ((tendsto_atTop_add_const_right _ (-1)
        (tendsto_rpow_neg_nhdsGT_zero (by linarith : -β + 1 < 0))).atTop_div_const
          (by linarith : 0 < β - 1)).congr' ?_
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
      have h0not : (0 : ℝ) ∉ uIcc r 1 := by
        rw [uIcc_of_le hr.2]; exact fun hm ↦ by linarith [hm.1, hr.1]
      rw [hint r hr.1 hr.2, integral_rpow (Or.inr ⟨by linarith, h0not⟩), one_rpow]
      field_simp [show -β + 1 ≠ 0 by linarith, show β - 1 ≠ 0 by linarith]; ring

/-- Sharp power-law classification of Yamada–Watanabe moduli on $(0, 1]$: for $\alpha > 0$,
`powerModulus α` is a Yamada–Watanabe modulus on $(0, 1]$ if and only if $1 / 2 \le \alpha$. -/
theorem isYamadaWatanabeModulus_powerModulus_iff {α : ℝ} (hα : 0 < α) :
    IsYamadaWatanabeModulus (powerModulus α) 1 ↔ 1 / 2 ≤ α := by
  have hnn : ∀ u ≥ 0, 0 ≤ powerModulus α u := fun _ _ ↦ rpow_nonneg (le_max_right _ _) α
  have hsq : EqOn (fun u ↦ powerModulus α u ^ 2) (powerModulus (2 * α)) (Ici 0) := fun u hu ↦ by
    dsimp only; rw [powerModulus_of_nonneg hu, powerModulus_of_nonneg hu, ← rpow_natCast _ 2,
      ← rpow_mul hu]; push_cast; ring_nf
  have hiff : IsOsgoodModulus (fun u ↦ powerModulus α u ^ 2) 1 ↔
      IsOsgoodModulus (powerModulus (2 * α)) 1 := ⟨fun h ↦ h.congr hsq, fun h ↦ h.congr hsq.symm⟩
  rw [isYamadaWatanabeModulus_iff_isOsgoodModulus_sq hnn, hiff,
    isOsgoodModulus_powerModulus_iff (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Peano's strictly positive branching trajectory
$Y_t^{(1)} = ((1 - \beta) t)^{1 / (1 - \beta)}$ ($t \ge 0$) for $0 < \beta < 1$. -/
noncomputable def peanoBranching (β : ℝ) (t : ℝ≥0) : ℝ :=
  ((1 - β) * (t : ℝ)) ^ ((1 - β)⁻¹)

/-- Function-level definition of `peanoBranching`. -/
lemma peanoBranching_def (β : ℝ) :
    peanoBranching β = fun t : ℝ≥0 ↦ ((1 - β) * (t : ℝ)) ^ ((1 - β)⁻¹) := rfl

/-- Pointwise evaluation formula for `peanoBranching`. -/
@[simp, grind =] lemma peanoBranching_apply (β : ℝ) (t : ℝ≥0) :
    peanoBranching β t = ((1 - β) * (t : ℝ)) ^ ((1 - β)⁻¹) := rfl

/-- For $\beta > 0$, the zero trajectory solves $Y_t = \int_0^t \max(Y_s, 0)^\beta\,\mathrm{d}s$. -/
theorem solvesPathwiseAdditiveSDE_zero_powerModulus {β : ℝ} (hβ : 0 < β) :
    SolvesPathwiseAdditiveSDE (powerModulus β) 0 0 0 := by
  rw [solvesPathwiseAdditiveSDE_iff]
  exact ⟨continuous_const, fun _ ↦ by simp [powerModulus_apply, zero_rpow hβ.ne']⟩

/-- For $0 < \beta < 1$, `peanoBranching β` solves
$Y_t = \int_0^t \max(Y_s, 0)^\beta\,\mathrm{d}s$ on $[0, \infty)$. -/
theorem solvesPathwiseAdditiveSDE_peanoBranching {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    SolvesPathwiseAdditiveSDE (powerModulus β) 0 0 (peanoBranching β) := by
  rw [solvesPathwiseAdditiveSDE_iff]
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hp_pos : 0 < (1 - β)⁻¹ := inv_pos.mpr h1β
  refine ⟨Continuous.rpow_const (continuous_const.mul NNReal.continuous_coe)
    fun _ ↦ Or.inr hp_pos.le, fun t ↦ ?_⟩
  let q : ℝ := (1 - β)⁻¹ * β
  have hq_pos : 0 < q := mul_pos hp_pos hβ₀
  have hq_add : q + 1 = (1 - β)⁻¹ := by dsimp [q]; field_simp [h1β.ne']; ring
  have hcongr : ∫ s in (0 : ℝ)..(t : ℝ), powerModulus β (peanoBranching β s.toNNReal) =
      ∫ s in (0 : ℝ)..(t : ℝ), (1 - β) ^ q * s ^ q :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le t.coe_nonneg] at hs
      have hprod_nn : 0 ≤ (1 - β) * s := mul_nonneg h1β.le hs.1
      simp only [powerModulus_apply, peanoBranching_apply, Real.coe_toNNReal s hs.1,
        max_eq_left (rpow_nonneg hprod_nn _)]
      rw [← rpow_mul hprod_nn, mul_rpow h1β.le hs.1]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    hq_add, zero_rpow hp_pos.ne', sub_zero]
  simp only [Pi.zero_apply, sub_self, add_zero, zero_add, peanoBranching_apply,
    mul_rpow h1β.le t.coe_nonneg]
  have hexp : (1 - β) ^ q / (1 - β)⁻¹ = (1 - β) ^ ((1 - β)⁻¹) := by
    rw [div_inv_eq_mul, mul_comm, ← rpow_one_add' h1β.le (by linarith), add_comm, hq_add]
  rw [← hexp]; ring

/-- Strict positivity of Peano's branching trajectory at $t = 1$ for $0 < \beta < 1$. -/
theorem peanoBranching_one_pos {β : ℝ} (hβ₁ : β < 1) : 0 < peanoBranching β 1 := by
  rw [peanoBranching_apply, NNReal.coe_one, mul_one]; exact rpow_pos_of_pos (sub_pos.mpr hβ₁) _

/-- Non-uniqueness of `ProbabilityTheory.SolvesPathwiseAdditiveSDE` for sub-Lipschitz power drift
$b(y) = \max(y, 0)^\beta$ ($0 < \beta < 1$) started at $0$ with zero noise. -/
theorem not_unique_solvesPathwiseAdditiveSDE_powerModulus {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) :
    ¬ ∀ Y₁ Y₂ : ℝ≥0 → ℝ,
      SolvesPathwiseAdditiveSDE (powerModulus β) 0 0 Y₁ →
      SolvesPathwiseAdditiveSDE (powerModulus β) 0 0 Y₂ → Y₁ = Y₂ := fun huniq ↦
  (peanoBranching_one_pos hβ₁).ne (by
    simpa using congrFun (huniq 0 (peanoBranching β)
      (solvesPathwiseAdditiveSDE_zero_powerModulus hβ₀)
      (solvesPathwiseAdditiveSDE_peanoBranching hβ₀ hβ₁)) 1)

/-- Bihari–Osgood zero-forcing uniqueness lemma: if $\kappa$ is an Osgood modulus on
$(0, \delta_0]$ and $v : \mathbb{R} \to \mathbb{R}$ is continuous and nonnegative on $[0, T]$
($T \ge 0$) with $v(t) \le \int_0^t \kappa(v(s))\,\mathrm{d}s$ for all $t \in [0, T]$, then
$v(t) = 0$ for every $t \in [0, T]$. -/
theorem eq_zero_of_le_integral_isOsgoodModulus {κ : ℝ → ℝ} {δ₀ : ℝ}
    (hκ : IsOsgoodModulus κ δ₀) {v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hv_cont : ContinuousOn v (Icc 0 T)) (hv_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ v t)
    (hv_le : ∀ t ∈ Icc 0 T, v t ≤ ∫ s in (0 : ℝ)..t, κ (v s)) :
    ∀ t ∈ Icc 0 T, v t = 0 := by
  let w : ℝ → ℝ := fun s ↦ v (max 0 (min s T))
  have hw_cont : Continuous w :=
    hv_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      fun s ↦ ⟨le_max_left 0 _, max_le hT (min_le_right s T)⟩
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ hv_nonneg _ ⟨le_max_left 0 _, max_le hT (min_le_right s T)⟩
  have hw_eq : ∀ s ∈ Icc 0 T, w s = v s := fun s hs ↦ by
    simp [w, min_eq_left hs.2, max_eq_right hs.1]
  have hκw_cont : Continuous (fun s ↦ κ (w s)) := hκ.continuousOn.comp_continuous hw_cont hw_nn
  let U : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, κ (w s)
  have hU_cont : Continuous U :=
    intervalIntegral.continuous_primitive (fun a b ↦ hκw_cont.intervalIntegrable a b) 0
  have hv_le_U : ∀ t ∈ Icc 0 T, v t ≤ U t := fun t ht ↦
    (hv_le t ht).trans_eq (intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; rw [hw_eq s ⟨hs.1, hs.2.trans ht.2⟩]).symm
  have hU_nn : ∀ t ∈ Icc 0 T, 0 ≤ U t := fun t ht ↦ (hv_nonneg t ht).trans (hv_le_U t ht)
  have hU_mono : MonotoneOn U (Icc 0 T) := fun a ha b _ hab ↦
    intervalIntegral.integral_mono_interval le_rfl ha.1 hab
      (Eventually.of_forall fun s ↦ hκ.nonneg_of_nonneg (hw_nn s)) (hκw_cont.intervalIntegrable 0 b)
  by_contra! hnot; rcases hnot with ⟨t_star, ht_star, hvt_ne⟩
  have hUT_pos : 0 < U T := (lt_of_le_of_ne (hv_nonneg t_star ht_star) (Ne.symm hvt_ne)).trans_le
    ((hv_le_U t_star ht_star).trans (hU_mono ht_star ⟨hT, le_rfl⟩ ht_star.2))
  let Z : Set ℝ := {t ∈ Icc 0 T | U t = 0}
  have hZ_bdd : BddAbove Z := ⟨T, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup Z
  have ht₀_mem : t₀ ∈ Z := (isClosed_Icc.inter (isClosed_eq hU_cont continuous_const)).csSup_mem
    ⟨0, ⟨le_rfl, hT⟩, by simp [U]⟩ hZ_bdd
  have ht₀_lt_T : t₀ < T := lt_of_le_of_ne ht₀_mem.1.2 fun h_eq ↦ hUT_pos.ne' (h_eq ▸ ht₀_mem.2)
  have hU_pos_gt : ∀ t ∈ Ioc t₀ T, 0 < U t := fun t ht ↦
    lt_of_le_of_ne (hU_nn t ⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩) fun hzero ↦
      ht.1.not_ge (le_csSup hZ_bdd ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, hzero.symm⟩)
  let t₁ : ℝ := (t₀ + T) / 2
  have ht₁ : t₁ ∈ Ioc t₀ T := ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
  have h_int_bound : ∀ t ∈ Ioc t₀ t₁, ∫ u in U t..U t₁, (κ u)⁻¹ ≤ T := fun t ht ↦ by
    have ht_Icc : t ∈ Icc 0 T := ⟨ht₀_mem.1.1.trans ht.1.le, ht.2.trans ht₁.2⟩
    have hU_pos_sub : ∀ s ∈ uIcc t t₁, 0 < U s := by
      rw [uIcc_of_le ht.2]
      exact fun s hs ↦ hU_pos_gt s ⟨lt_of_lt_of_le ht.1 hs.1, hs.2.trans ht₁.2⟩
    have h_inv_contOn : ContinuousOn (fun u ↦ (κ u)⁻¹) (U '' uIcc t t₁) :=
      (hκ.continuousOn.mono (by rintro _ ⟨s, hs, rfl⟩; exact (hU_pos_sub s hs).le)).inv₀
        (by rintro _ ⟨s, hs, rfl⟩; exact (hκ.pos (hU_pos_sub s hs)).ne')
    rw [(intervalIntegral.integral_comp_mul_deriv'
      (fun s _ ↦ (hκw_cont.integral_hasStrictDerivAt 0 s).hasDerivAt)
      hκw_cont.continuousOn h_inv_contOn).symm]; dsimp only [Function.comp_def]
    have h_integrand_cont : ContinuousOn (fun s ↦ (κ (U s))⁻¹ * κ (w s)) (Icc t t₁) :=
      ((hκ.continuousOn.comp hU_cont.continuousOn
        fun s hs ↦ (hU_pos_sub s (by rwa [uIcc_of_le ht.2])).le).inv₀
        fun s hs ↦ (hκ.pos (hU_pos_sub s (by rwa [uIcc_of_le ht.2]))).ne').mul hκw_cont.continuousOn
    have hmono := intervalIntegral.integral_mono_on ht.2
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr h_integrand_cont.integrableOn_Icc)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) fun s hs ↦ by
        have hs_Icc : s ∈ Icc 0 T := ⟨ht_Icc.1.trans hs.1, hs.2.trans ht₁.2⟩
        have hUs_pos : 0 < U s := hU_pos_sub s (by rwa [uIcc_of_le ht.2])
        rw [hw_eq s hs_Icc]
        exact (inv_mul_le_iff₀ (hκ.pos hUs_pos)).mpr
          (by simpa using hκ.monotoneOn (hv_nonneg s hs_Icc) hUs_pos.le (hv_le_U s hs_Icc))
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
    linarith [ht_Icc.1, ht₁.2]
  have hU_tendsto : Tendsto U (𝓝[>] t₀) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(by simpa [ht₀_mem.2] using (hU_cont.continuousAt (x := t₀)).tendsto :
      Tendsto U (𝓝 t₀) (𝓝 0)).mono_left nhdsWithin_le_nhds,
      by filter_upwards [Ioc_mem_nhdsGT ht₁.1] with t ht using hU_pos_gt t ⟨ht.1, ht.2.trans ht₁.2⟩⟩
  have h_div_t := (hκ.tendsto_integral_inv_of_pos (hU_pos_gt t₁ ht₁)).comp hU_tendsto
  have h_ev_le : ∀ᶠ t in 𝓝[>] t₀, ∫ u in U t..U t₁, (κ u)⁻¹ ≤ T := by
    filter_upwards [Ioc_mem_nhdsGT ht₁.1] with t ht using h_int_bound t ht
  rcases (h_ev_le.and (h_div_t.eventually (eventually_ge_atTop (T + 1)))).exists with ⟨_, hle, hge⟩
  dsimp only [Function.comp_def] at hge; linarith

/-- Osgood pathwise uniqueness for `ProbabilityTheory.SolvesPathwiseAdditiveSDE`: if $\kappa$ is an
Osgood modulus on $(0, 1]$ and $|b(x) - b(y)| \le \kappa(|x - y|)$ for all $x, y \in \mathbb{R}$,
then any two pathwise additive-noise SDE solutions with the same initial state $y_0$ and driving
trajectory $w$ coincide everywhere on $\mathbb{R}_{\ge 0}$. -/
theorem SolvesPathwiseAdditiveSDE.unique_of_isOsgoodModulus {b κ : ℝ → ℝ}
    (hκ : IsOsgoodModulus κ 1) (hb : ∀ x y, |b x - b y| ≤ κ |x - y|)
    {y₀ : ℝ} {w Y₁ Y₂ : ℝ≥0 → ℝ}
    (hY₁ : SolvesPathwiseAdditiveSDE b y₀ w Y₁)
    (hY₂ : SolvesPathwiseAdditiveSDE b y₀ w Y₂) : Y₁ = Y₂ := by
  have hb_cont : Continuous b := by
    rw [Metric.continuous_iff]; intro y ε hε
    have hκ_at0 : Tendsto κ (𝓝[≥] 0) (𝓝 0) := by
      simpa [hκ.apply_zero] using (hκ.continuousOn 0 (by simp : (0 : ℝ) ∈ Ici 0)).tendsto
    rcases Metric.tendsto_nhdsWithin_nhds.mp hκ_at0 ε hε with ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩; rw [Real.dist_eq] at hx ⊢
    rcases eq_or_lt_of_le (abs_nonneg (x - y)) with h0 | hpos
    · have hxy : x = y := sub_eq_zero.mp (abs_eq_zero.mp h0.symm); subst hxy; simpa using hε
    · have hlt := hball (abs_nonneg (x - y)) (by simpa [Real.dist_eq] using hx)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hκ.nonneg_of_nonneg (abs_nonneg _))] at hlt
      exact (hb x y).trans_lt hlt
  ext T
  let b₁ : ℝ → ℝ := fun s ↦ b (Y₁ s.toNNReal)
  let b₂ : ℝ → ℝ := fun s ↦ b (Y₂ s.toNNReal)
  have hb₁ : Continuous b₁ := hb_cont.comp (hY₁.continuous.comp continuous_real_toNNReal)
  have hb₂ : Continuous b₂ := hb_cont.comp (hY₂.continuous.comp continuous_real_toNNReal)
  let v : ℝ → ℝ := fun t ↦ |Y₁ t.toNNReal - Y₂ t.toNNReal|
  have hv_cont : Continuous v := continuous_abs.comp
    ((hY₁.continuous.comp continuous_real_toNNReal).sub
      (hY₂.continuous.comp continuous_real_toNNReal))
  have hv_le : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), v t ≤ ∫ s in (0 : ℝ)..t, κ (v s) := fun t ht ↦ by
    have h1 := hY₁.eq_at t.toNNReal; have h2 := hY₂.eq_at t.toNNReal
    rw [Real.coe_toNNReal t ht.1] at h1 h2
    have hdiff : Y₁ t.toNNReal - Y₂ t.toNNReal = ∫ s in (0 : ℝ)..t, (b₁ s - b₂ s) := by
      rw [intervalIntegral.integral_sub (hb₁.intervalIntegrable 0 t) (hb₂.intervalIntegrable 0 t)]
      dsimp [b₁, b₂]; linarith
    have hκv_int : IntervalIntegrable (fun s : ℝ ↦ κ (v s)) volume 0 t :=
      (hκ.continuousOn.comp_continuous hv_cont fun _ ↦ abs_nonneg _).intervalIntegrable 0 t
    calc v t = |∫ s in (0 : ℝ)..t, (b₁ s - b₂ s)| := by dsimp [v]; rw [hdiff]
      _ ≤ ∫ s in (0 : ℝ)..t, |b₁ s - b₂ s| := intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, κ (v s) := intervalIntegral.integral_mono_on ht.1
            ((continuous_abs.comp (hb₁.sub hb₂)).intervalIntegrable 0 t) hκv_int fun _ _ ↦ hb _ _
  have hzero := eq_zero_of_le_integral_isOsgoodModulus hκ T.coe_nonneg hv_cont.continuousOn
    (fun _ _ ↦ abs_nonneg _) hv_le (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
  dsimp [v] at hzero; rw [Real.toNNReal_coe] at hzero; exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

end PowerLawAndBihariOsgood

section Witnesses

/-- Positive witness: `powerModulus (1 / 2)` is a Yamada–Watanabe modulus on $(0, 1]$. -/
theorem isYamadaWatanabeModulus_powerModulus_half :
    IsYamadaWatanabeModulus (powerModulus (1 / 2)) 1 :=
  (isYamadaWatanabeModulus_powerModulus_iff (by norm_num)).mpr le_rfl

/-- Separating negative witness: `powerModulus (1 / 2)` is NOT an Osgood modulus on $(0, 1]$. -/
theorem not_isOsgoodModulus_powerModulus_half :
    ¬ IsOsgoodModulus (powerModulus (1 / 2)) 1 := by
  rw [isOsgoodModulus_powerModulus_iff (by norm_num)]; norm_num

/-- Separating negative witness: `powerModulus (1 / 4)` is NOT a Yamada–Watanabe modulus on
$(0, 1]$. -/
theorem not_isYamadaWatanabeModulus_powerModulus_quarter :
    ¬ IsYamadaWatanabeModulus (powerModulus (1 / 4)) 1 := by
  rw [isYamadaWatanabeModulus_powerModulus_iff (by norm_num)]; norm_num

/-- Positive witness for Osgood moduli: the linear modulus `powerModulus 1` is an Osgood modulus
on $(0, 1]$. -/
theorem isOsgoodModulus_powerModulus_one :
    IsOsgoodModulus (powerModulus 1) 1 :=
  (isOsgoodModulus_powerModulus_iff zero_lt_one).mpr le_rfl

/-- Square-root modulus witness: $u \mapsto \sqrt{\max(u, 0)}$ is a Yamada–Watanabe modulus on
$(0, 1]$. -/
theorem isYamadaWatanabeModulus_sqrt_max :
    IsYamadaWatanabeModulus (fun u ↦ Real.sqrt (max u 0)) 1 :=
  isYamadaWatanabeModulus_powerModulus_half.congr fun u _ ↦ by
    rw [powerModulus_apply, Real.sqrt_eq_rpow]

/-- Cox–Ingersoll–Ross / Feller branching volatility Hölder-$1/2$ bound:
$|\sqrt{\max(x, 0)} - \sqrt{\max(y, 0)}| \le \sqrt{|x - y|}$ for all $x, y \in \mathbb{R}$. -/
theorem abs_sqrt_max_sub_le (x y : ℝ) :
    |Real.sqrt (max x 0) - Real.sqrt (max y 0)| ≤ Real.sqrt |x - y| := by
  have hmax_lip : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b ↦ by
    cases le_total a 0 <;> cases le_total b 0
    · rw [max_eq_right ‹_›, max_eq_right ‹_›, sub_self, abs_zero]; exact abs_nonneg _
    · rw [max_eq_right ‹_›, max_eq_left ‹_›, zero_sub, abs_neg, abs_of_nonneg ‹_›,
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ‹_›, max_eq_right ‹_›, sub_zero, abs_of_nonneg ‹_›,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ‹_›, max_eq_left ‹_›]
  wlog hle : max y 0 ≤ max x 0 generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x (le_of_not_ge hle)
  have hdiff_nn : 0 ≤ Real.sqrt (max x 0) - Real.sqrt (max y 0) :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt hle)
  rw [abs_of_nonneg hdiff_nn, ← Real.sqrt_sq hdiff_nn]
  refine Real.sqrt_le_sqrt ?_
  have hsq_x : Real.sqrt (max x 0) ^ 2 = max x 0 := Real.sq_sqrt (le_max_right x 0)
  have hsq_y : Real.sqrt (max y 0) ^ 2 = max y 0 := Real.sq_sqrt (le_max_right y 0)
  have hmul : Real.sqrt (max y 0) ^ 2 ≤ Real.sqrt (max x 0) * Real.sqrt (max y 0) := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)
  exact (by nlinarith : (Real.sqrt (max x 0) - Real.sqrt (max y 0)) ^ 2 ≤ max x 0 - max y 0).trans
    ((le_abs_self _).trans (hmax_lip x y))

end Witnesses

end ProbabilityTheory

end

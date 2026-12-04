module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# General Barotropic Potentials, Effective Flux Antiderivatives, and Quotient Bounds

General barotropic thermodynamic laws for $P, \mu, \lambda : \mathbb{R} \to \mathbb{R}$ anchored
at $\tilde{\rho} > 0$: generalized Hoff potential $H_l(\rho)$ ($l \ge 1$), effective flux
antiderivative $f(\rho)$, positivity and two-sided comparison bounds on
$[a_*, a^*] \subset (0, \infty)$, Cauchy mean-value quotient bounds relative to $f$, and Young
absorption for the $H_l$ transport integrand.

## Main declarations

- `genHoffPotential`, `genHoffPotential_def`, `genHoffPotential_apply`, `genHoffPotential_self`,
  `continuousOn_genHoffPotential`, `hasDerivAt_genHoffPotential`, `mul_deriv_genHoffPotential_sub`
- `effectiveFluxAntideriv`, `effectiveFluxAntideriv_def`, `effectiveFluxAntideriv_apply`,
  `effectiveFluxAntideriv_self`, `continuousOn_effectiveFluxAntideriv`,
  `hasDerivAt_effectiveFluxAntideriv`, `strictMonoOn_effectiveFluxAntideriv`
- `genHoffPotential_nonneg`, `genHoffPotential_pos_of_ne`, `exists_genHoffPotential_rpow_bounds`,
  `genHoffPotential_ge_rpow`, `genHoffPotential_one_ge_sq`, `genHoffPotential_le_rpow`,
  `rpow_four_le_genHoffPotential_one`, `genHoffPotential_three_le_one`,
  `exists_pressure_sub_bounds`, `exists_effectiveFluxAntideriv_sub_bounds`,
  `exists_pressure_and_effectiveFluxAntideriv_bounds`
- `exists_pressure_div_effectiveFluxAntideriv_bounds`, `exists_div_effectiveFluxAntideriv_bound`,
  `exists_viscosity_div_effectiveFluxAntideriv_bound`,
  `exists_bulkViscosity_div_effectiveFluxAntideriv_bound`, `exists_cauchy_quotient_bounds`
- `neg_mul_rpow_add_le_young`, `genHoffPotential_id_one_eq`,
  `effectiveFluxAntideriv_const_one_zero_eq`, `genHoffPotential_id_one_pos_of_ne`,
  `not_pressure_div_effectiveFluxAntideriv_pos_lower_bound`
-/

namespace CompressibleNavierStokes

open Set Filter Topology MeasureTheory
open scoped ContDiff

section DefinitionsAndCalculus

/-- Generalized Hoff relative potential $H_l(\rho) = \rho \int_{\tilde{\rho}}^{\rho} s^{-2}
|P(s) - P(\tilde{\rho})|^{l - 1}(P(s) - P(\tilde{\rho}))\,ds$ anchored at $\tilde{\rho} > 0$. -/
@[expose] public noncomputable def genHoffPotential (P : ℝ → ℝ) (ρTilde l ρ : ℝ) : ℝ :=
  ρ * ∫ s in ρTilde..ρ, s ^ (-2 : ℝ) * |P s - P ρTilde| ^ (l - 1) * (P s - P ρTilde)

public theorem genHoffPotential_def (P : ℝ → ℝ) (ρTilde l : ℝ) :
    genHoffPotential P ρTilde l = fun ρ ↦
      ρ * ∫ s in ρTilde..ρ, s ^ (-2 : ℝ) * |P s - P ρTilde| ^ (l - 1) * (P s - P ρTilde) := rfl

public theorem genHoffPotential_apply (P : ℝ → ℝ) (ρTilde l ρ : ℝ) :
    genHoffPotential P ρTilde l ρ =
      ρ * ∫ s in ρTilde..ρ, s ^ (-2 : ℝ) * |P s - P ρTilde| ^ (l - 1) * (P s - P ρTilde) := rfl

/-- Diagonal vanishing $H_l(\tilde{\rho}) = 0$ of the generalized Hoff potential. -/
@[simp, grind =]
public theorem genHoffPotential_self (P : ℝ → ℝ) (ρTilde l : ℝ) :
    genHoffPotential P ρTilde l ρTilde = 0 := by simp [genHoffPotential_apply]

/-- Effective flux antiderivative $f(\rho) = \int_{\tilde{\rho}}^{\rho}
\frac{2\mu(s) + \lambda(s)}{s}\,ds$ anchored at $\tilde{\rho} > 0$. -/
@[expose] public noncomputable def effectiveFluxAntideriv (μ lam : ℝ → ℝ) (ρTilde ρ : ℝ) : ℝ :=
  ∫ s in ρTilde..ρ, (2 * μ s + lam s) / s

public theorem effectiveFluxAntideriv_def (μ lam : ℝ → ℝ) (ρTilde : ℝ) :
    effectiveFluxAntideriv μ lam ρTilde = fun ρ ↦ ∫ s in ρTilde..ρ, (2 * μ s + lam s) / s := rfl

public theorem effectiveFluxAntideriv_apply (μ lam : ℝ → ℝ) (ρTilde ρ : ℝ) :
    effectiveFluxAntideriv μ lam ρTilde ρ = ∫ s in ρTilde..ρ, (2 * μ s + lam s) / s := rfl

/-- Diagonal vanishing $f(\tilde{\rho}) = 0$ of the effective flux antiderivative. -/
@[simp, grind =]
public theorem effectiveFluxAntideriv_self (μ lam : ℝ → ℝ) (ρTilde : ℝ) :
    effectiveFluxAntideriv μ lam ρTilde ρTilde = 0 := by simp [effectiveFluxAntideriv_apply]

private noncomputable def hoffIntegrand (P : ℝ → ℝ) (ρTilde l s : ℝ) : ℝ :=
  s ^ (-2 : ℝ) * |P s - P ρTilde| ^ (l - 1) * (P s - P ρTilde)

private lemma continuousOn_hoffIntegrand {P : ℝ → ℝ} {s : Set ℝ} {ρTilde l : ℝ}
    (hP : ContinuousOn P s) (hs : ∀ x ∈ s, x ≠ 0) (hl : 1 ≤ l) :
    ContinuousOn (hoffIntegrand P ρTilde l) s :=
  ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (hs x hx)).mul
    ((Real.continuous_rpow_const (sub_nonneg.mpr hl)).comp_continuousOn
      ((hP.sub continuousOn_const).abs))).mul (hP.sub continuousOn_const)

private lemma hasDerivAt_integral_of_continuousOn_Ioi {g : ℝ → ℝ} {a ρ : ℝ}
    (hg_cont : ContinuousOn g (Ioi 0)) (ha : 0 < a) (hρ : 0 < ρ) :
    HasDerivAt (fun x ↦ ∫ s in a..x, g s) (g ρ) ρ :=
  intervalIntegral.integral_hasDerivAt_right
    (hg_cont.mono fun _ (hx : _ ∈ uIcc a ρ) ↦ (lt_min ha hρ).trans_le hx.1).intervalIntegrable
    (hg_cont.stronglyMeasurableAtFilter isOpen_Ioi (μ := volume) ρ hρ)
    (hg_cont.continuousAt (isOpen_Ioi.mem_nhds hρ))

private lemma continuousOn_effIntegrand {μ lam : ℝ → ℝ} {S : Set ℝ}
    (hμ : ContinuousOn μ S) (hlam : ContinuousOn lam S) (hS : ∀ s ∈ S, s ≠ 0) :
    ContinuousOn (fun s ↦ (2 * μ s + lam s) / s) S :=
  ((continuousOn_const.mul hμ).add hlam).div continuousOn_id hS

/-- Continuity of $H_l$ on $(0, \infty)$ when $P$ is continuous on $(0, \infty)$,
$\tilde{\rho} > 0$, and $l \ge 1$. -/
public theorem continuousOn_genHoffPotential {P : ℝ → ℝ} {ρTilde l : ℝ}
    (hP : ContinuousOn P (Ioi 0)) (hρTilde : 0 < ρTilde) (hl : 1 ≤ l) :
    ContinuousOn (genHoffPotential P ρTilde l) (Ioi 0) :=
  continuousOn_id.mul fun _ hx ↦ (hasDerivAt_integral_of_continuousOn_Ioi
    (continuousOn_hoffIntegrand hP (fun _ hy ↦ hy.ne') hl) hρTilde hx).continuousAt
    |>.continuousWithinAt

/-- Pointwise derivative of $H_l$ on $(0, \infty)$ when $P$ is continuous on $(0, \infty)$,
$\tilde{\rho} > 0$, and $l \ge 1$. -/
public theorem hasDerivAt_genHoffPotential {P : ℝ → ℝ} {ρTilde l ρ : ℝ}
    (hP : ContinuousOn P (Ioi 0)) (hρTilde : 0 < ρTilde) (hl : 1 ≤ l) (hρ : 0 < ρ) :
    HasDerivAt (genHoffPotential P ρTilde l)
      ((∫ s in ρTilde..ρ, s ^ (-2 : ℝ) * |P s - P ρTilde| ^ (l - 1) * (P s - P ρTilde)) +
        ρ * (ρ ^ (-2 : ℝ) * |P ρ - P ρTilde| ^ (l - 1) * (P ρ - P ρTilde))) ρ := by
  have hd := hasDerivAt_integral_of_continuousOn_Ioi
    (continuousOn_hoffIntegrand (ρTilde := ρTilde) hP (fun _ hx ↦ hx.ne') hl) hρTilde hρ
  exact ((hasDerivAt_id' ρ).mul hd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    |>.congr_deriv (by simp [one_mul, add_comm, hoffIntegrand])

/-- Euler–Lagrange ODE $\rho H_l'(\rho) - H_l(\rho) = |P(\rho) - P(\tilde{\rho})|^{l - 1}
(P(\rho) - P(\tilde{\rho}))$ on $(0, \infty)$. -/
public theorem mul_deriv_genHoffPotential_sub {P : ℝ → ℝ} {ρTilde l ρ : ℝ}
    (hP : ContinuousOn P (Ioi 0)) (hρTilde : 0 < ρTilde) (hl : 1 ≤ l) (hρ : 0 < ρ) :
    ρ * deriv (genHoffPotential P ρTilde l) ρ - genHoffPotential P ρTilde l ρ =
      |P ρ - P ρTilde| ^ (l - 1) * (P ρ - P ρTilde) := by
  rw [(hasDerivAt_genHoffPotential hP hρTilde hl hρ).deriv, genHoffPotential_apply]
  have hrpow : ρ * (ρ * ρ ^ (-2 : ℝ)) = 1 := by
    rw [← mul_assoc, ← sq, Real.rpow_neg hρ.le, Real.rpow_two]
    exact mul_inv_cancel₀ (pow_ne_zero 2 hρ.ne')
  calc _ = (ρ * (ρ * ρ ^ (-2 : ℝ))) * (|P ρ - P ρTilde| ^ (l - 1) * (P ρ - P ρTilde)) := by ring
    _ = |P ρ - P ρTilde| ^ (l - 1) * (P ρ - P ρTilde) := by rw [hrpow, one_mul]

/-- Continuity of $f$ on $(0, \infty)$ when $\mu, \lambda$ are continuous on $(0, \infty)$ and
$\tilde{\rho} > 0$. -/
public theorem continuousOn_effectiveFluxAntideriv {μ lam : ℝ → ℝ} {ρTilde : ℝ}
    (hμ : ContinuousOn μ (Ioi 0)) (hlam : ContinuousOn lam (Ioi 0)) (hρTilde : 0 < ρTilde) :
    ContinuousOn (effectiveFluxAntideriv μ lam ρTilde) (Ioi 0) := fun _ hx ↦
  (hasDerivAt_integral_of_continuousOn_Ioi
    (continuousOn_effIntegrand hμ hlam fun _ hy ↦ hy.ne') hρTilde hx).continuousAt
    |>.continuousWithinAt

/-- Pointwise derivative $f'(\rho) = \frac{2\mu(\rho) + \lambda(\rho)}{\rho}$ on $(0, \infty)$. -/
public theorem hasDerivAt_effectiveFluxAntideriv {μ lam : ℝ → ℝ} {ρTilde ρ : ℝ}
    (hμ : ContinuousOn μ (Ioi 0)) (hlam : ContinuousOn lam (Ioi 0))
    (hρTilde : 0 < ρTilde) (hρ : 0 < ρ) :
    HasDerivAt (effectiveFluxAntideriv μ lam ρTilde) ((2 * μ ρ + lam ρ) / ρ) ρ :=
  hasDerivAt_integral_of_continuousOn_Ioi
    (continuousOn_effIntegrand hμ hlam fun _ hx ↦ hx.ne') hρTilde hρ

/-- Strict monotonicity of $f$ on $[a_*, a^*] \subset (0, \infty)$ when $\mu, \lambda$ are
continuous on $(0, \infty)$, $\tilde{\rho} > 0$, and $2\mu + \lambda > 0$ on $[a_*, a^*]$. -/
public theorem strictMonoOn_effectiveFluxAntideriv {μ lam : ℝ → ℝ} {ρTilde a_lo a_hi : ℝ}
    (ha_lo : 0 < a_lo) (hρTilde : 0 < ρTilde)
    (hμ : ContinuousOn μ (Ioi 0)) (hlam : ContinuousOn lam (Ioi 0))
    (hpos : ∀ s ∈ Icc a_lo a_hi, 0 < 2 * μ s + lam s) :
    StrictMonoOn (effectiveFluxAntideriv μ lam ρTilde) (Icc a_lo a_hi) := by
  intro x hx y hy hxy; rw [effectiveFluxAntideriv_apply, effectiveFluxAntideriv_apply]
  have hx_pos : 0 < x := ha_lo.trans_le hx.1
  have hcont := continuousOn_effIntegrand hμ hlam fun _ (hs : _ ∈ Ioi 0) ↦ hs.ne'
  have hint_xy : 0 < ∫ s in x..y, (2 * μ s + lam s) / s :=
    intervalIntegral.integral_pos hxy (hcont.mono fun _ (hs : _ ∈ Icc x y) ↦ hx_pos.trans_le hs.1)
      (fun s hs ↦ div_nonneg (hpos s (Icc_subset_Icc hx.1 hy.2 ⟨hs.1.le, hs.2⟩)).le
        (hx_pos.trans_le hs.1.le).le)
      ⟨x, left_mem_Icc.mpr hxy.le, div_pos (hpos x hx) hx_pos⟩
  have h_rx : IntervalIntegrable (fun s ↦ (2 * μ s + lam s) / s) volume ρTilde x :=
    (hcont.mono fun _ (hs : _ ∈ uIcc ρTilde x) ↦
      (lt_min hρTilde hx_pos).trans_le hs.1).intervalIntegrable
  have h_xy : IntervalIntegrable (fun s ↦ (2 * μ s + lam s) / s) volume x y :=
    (hcont.mono fun _ (hs : _ ∈ uIcc x y) ↦
      (lt_min hx_pos (hx_pos.trans hxy)).trans_le hs.1).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h_rx h_xy]; linarith

end DefinitionsAndCalculus

section PositivityAndComparisons

private lemma c1_of_contDiffOn {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContDiffOn ℝ 1 g (Icc a b)) :
    ContinuousOn g (Icc a b) ∧ (∀ z ∈ Ioo a b, HasDerivAt g (derivWithin g (Icc a b) z) z) ∧
      ContinuousOn (derivWithin g (Icc a b)) (Icc a b) :=
  let h1 := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hg
  ⟨hg.continuousOn, fun z hz ↦
    (h1.1 z (Ioo_subset_Icc_self hz)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hz.1 hz.2), h1.2⟩

private lemma exists_slope_mem_Icc {f f' : ℝ → ℝ} {a b x y : ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_hd : ∀ z ∈ Ioo a b, HasDerivAt f (f' z) z)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
    ∃ c ∈ Icc a b, f y - f x = f' c * (y - x) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hxy
    (hf_cont.mono (Icc_subset_Icc hx.1 hy.2)) fun z hz ↦ hf_hd z (Ioo_subset_Ioo hx.1 hy.2 hz)
  refine ⟨c, Icc_subset_Icc hx.1 hy.2 (Ioo_subset_Icc_self hc), ?_⟩
  rw [eq_div_iff (sub_pos.mpr hxy).ne'] at hslope; linarith

private lemma exists_derivWithin_abs_bounds {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContDiffOn ℝ 1 g (Icc a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ M * |x - y| := by
  obtain ⟨hg_cont, hg_hd, hg'_cont⟩ := c1_of_contDiffOn hab hg
  obtain ⟨xmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hg'_cont.abs
  refine ⟨|derivWithin g (Icc a b) xmax|, abs_nonneg _, fun x hx y hy ↦ ?_⟩
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (g x) (g y)]; exact this y hy x hx (le_of_not_ge hle)
  rcases hle.eq_or_lt with rfl | hxy; · simp
  obtain ⟨c, hc, hdiff⟩ := exists_slope_mem_Icc hg_cont hg_hd hx hy hxy
  rw [abs_sub_comm x y, abs_sub_comm (g x) (g y), hdiff, abs_mul, abs_of_pos (sub_pos.mpr hxy)]
  exact mul_le_mul_of_nonneg_right (hmax hc) (sub_pos.mpr hxy).le

private lemma exists_deriv_pos_bounds {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b)) (hf_hd : ∀ z ∈ Ioo a b, HasDerivAt f (f' z) z)
    (hf'_cont : ContinuousOn f' (Icc a b)) (hf'_pos : ∀ x ∈ Icc a b, 0 < f' x) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ (∀ x ∈ Icc a b, m ≤ f' x ∧ f' x ≤ M) ∧
      StrictMonoOn f (Icc a b) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, m * |x - y| ≤ |f x - f y| ∧ |f x - f y| ≤ M * |x - y| := by
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab.le⟩
  obtain ⟨xmin, hmin_mem, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf'_cont
  obtain ⟨xmax, hmax_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf'_cont
  refine ⟨f' xmin, f' xmax, hf'_pos xmin hmin_mem, hf'_pos xmax hmax_mem,
    fun x hx ↦ ⟨hmin hx, hmax hx⟩, fun x hx y hy hxy ↦ ?_, fun x hx y hy ↦ ?_⟩
  · obtain ⟨c, hc, hdiff⟩ := exists_slope_mem_Icc hf_cont hf_hd hx hy hxy
    linarith [mul_pos (hf'_pos c hc) (sub_pos.mpr hxy)]
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm x y, abs_sub_comm (f x) (f y)]; exact this y hy x hx (le_of_not_ge hle)
  rcases hle.eq_or_lt with rfl | hxy; · simp
  obtain ⟨c, hc, hdiff⟩ := exists_slope_mem_Icc hf_cont hf_hd hx hy hxy
  have hpos_xy : 0 < y - x := sub_pos.mpr hxy
  rw [abs_sub_comm x y, abs_sub_comm (f x) (f y), hdiff,
    abs_of_pos (mul_pos (hf'_pos c hc) hpos_xy), abs_of_pos hpos_xy]
  exact ⟨mul_le_mul_of_nonneg_right (hmin hc) hpos_xy.le,
    mul_le_mul_of_nonneg_right (hmax hc) hpos_xy.le⟩

private lemma effIntegrand_deriv_pos_bounds {μ lam : ℝ → ℝ} {ρTilde a_lo a_hi : ℝ}
    (ha_lo : 0 < a_lo) (h_lt : a_lo < a_hi) (hρTilde : 0 < ρTilde)
    (hμ : ContinuousOn μ (Ioi 0)) (hlam : ContinuousOn lam (Ioi 0))
    (hpos : ∀ s ∈ Icc a_lo a_hi, 0 < 2 * μ s + lam s) :
    let f := effectiveFluxAntideriv μ lam ρTilde
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      (∀ x ∈ Icc a_lo a_hi, m ≤ (2 * μ x + lam x) / x ∧ (2 * μ x + lam x) / x ≤ M) ∧
      StrictMonoOn f (Icc a_lo a_hi) ∧ ∀ ρ₁ ∈ Icc a_lo a_hi, ∀ ρ₂ ∈ Icc a_lo a_hi,
        m * |ρ₁ - ρ₂| ≤ |f ρ₁ - f ρ₂| ∧ |f ρ₁ - f ρ₂| ≤ M * |ρ₁ - ρ₂| :=
  exists_deriv_pos_bounds h_lt
    ((continuousOn_effectiveFluxAntideriv hμ hlam hρTilde).mono fun _ hs ↦ ha_lo.trans_le hs.1)
    (fun _ hz ↦ hasDerivAt_effectiveFluxAntideriv hμ hlam hρTilde (ha_lo.trans_le hz.1.le))
    ((continuousOn_effIntegrand hμ hlam fun _ (hs : _ ∈ Ioi 0) ↦ hs.ne').mono
      fun _ hs ↦ ha_lo.trans_le hs.1)
    (fun x hx ↦ div_pos (hpos x hx) (ha_lo.trans_le hx.1))

/-- Nonnegativity $H_l(\rho) \ge 0$ on $[a_*, a^*] \subset (0, \infty)$ when $P$ is monotone on
$[a_*, a^*]$ and $\tilde{\rho} \in [a_*, a^*]$. -/
public theorem genHoffPotential_nonneg {P : ℝ → ℝ} {a_lo a_hi ρTilde l ρ : ℝ}
    (ha_lo : 0 < a_lo) (hρTilde : ρTilde ∈ Icc a_lo a_hi) (hρ : ρ ∈ Icc a_lo a_hi)
    (hP_mono : MonotoneOn P (Icc a_lo a_hi)) : 0 ≤ genHoffPotential P ρTilde l ρ := by
  rw [genHoffPotential_apply]; refine mul_nonneg (ha_lo.trans_le hρ.1).le ?_
  rcases le_total ρTilde ρ with hle | hle
  · exact intervalIntegral.integral_nonneg hle fun s hs ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (ha_lo.trans_le (hρTilde.1.trans hs.1)).le _)
        (Real.rpow_nonneg (abs_nonneg _) _))
      (sub_nonneg.mpr (hP_mono hρTilde ⟨hρTilde.1.trans hs.1, hs.2.trans hρ.2⟩ hs.1))
  · rw [intervalIntegral.integral_symm, neg_nonneg]
    have hnn : 0 ≤ ∫ s in ρ..ρTilde, -(hoffIntegrand P ρTilde l s) :=
      intervalIntegral.integral_nonneg hle fun s hs ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.rpow_nonneg (ha_lo.trans_le (hρ.1.trans hs.1)).le _)
          (Real.rpow_nonneg (abs_nonneg _) _))
        (sub_nonpos.mpr (hP_mono ⟨hρ.1.trans hs.1, hs.2.trans hρTilde.2⟩ hρTilde hs.2)))
    rw [intervalIntegral.integral_neg] at hnn; simpa only [hoffIntegrand, neg_nonneg] using hnn

/-- Strict positivity $H_l(\rho) > 0$ for $\rho \ne \tilde{\rho}$ in $[a_*, a^*]$ when $P$ is
continuous and strictly increasing on $[a_*, a^*]$, $\tilde{\rho} \in [a_*, a^*]$, and $l \ge 1$. -/
public theorem genHoffPotential_pos_of_ne {P : ℝ → ℝ} {a_lo a_hi ρTilde l ρ : ℝ}
    (ha_lo : 0 < a_lo) (hρTilde : ρTilde ∈ Icc a_lo a_hi) (hρ : ρ ∈ Icc a_lo a_hi)
    (hP_cont : ContinuousOn P (Icc a_lo a_hi)) (hP_mono : StrictMonoOn P (Icc a_lo a_hi))
    (hl : 1 ≤ l) (hne : ρ ≠ ρTilde) : 0 < genHoffPotential P ρTilde l ρ := by
  rw [genHoffPotential_apply]; have hρ_pos : 0 < ρ := ha_lo.trans_le hρ.1; refine mul_pos hρ_pos ?_
  have hint_cont : ∀ u ∈ Icc a_lo a_hi, ∀ v ∈ Icc a_lo a_hi,
      ContinuousOn (hoffIntegrand P ρTilde l) (Icc u v) := fun u hu v hv ↦
    continuousOn_hoffIntegrand (hP_cont.mono (Icc_subset_Icc hu.1 hv.2))
      (fun _ hx ↦ (ha_lo.trans_le (hu.1.trans hx.1)).ne') hl
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [intervalIntegral.integral_symm, neg_pos]
    have hpos : 0 < ∫ s in ρ..ρTilde, -(hoffIntegrand P ρTilde l s) :=
      intervalIntegral.integral_pos hlt (hint_cont ρ hρ ρTilde hρTilde).neg
        (fun s hs ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (Real.rpow_nonneg (ha_lo.trans_le (hρ.1.trans hs.1.le)).le _)
            (Real.rpow_nonneg (abs_nonneg _) _))
          (sub_nonpos.mpr (hP_mono.monotoneOn ⟨hρ.1.trans hs.1.le, hs.2.trans hρTilde.2⟩
            hρTilde hs.2))))
        ⟨ρ, left_mem_Icc.mpr hlt.le, neg_pos.mpr (mul_neg_of_pos_of_neg
          (mul_pos (Real.rpow_pos_of_pos hρ_pos _)
            (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hP_mono hρ hρTilde hlt).ne)) _))
          (sub_neg.mpr (hP_mono hρ hρTilde hlt)))⟩
    rw [intervalIntegral.integral_neg] at hpos; simpa only [hoffIntegrand, neg_pos] using hpos
  · exact intervalIntegral.integral_pos hgt (hint_cont ρTilde hρTilde ρ hρ)
      (fun s hs ↦ mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (ha_lo.trans_le (hρTilde.1.trans hs.1.le)).le _)
        (Real.rpow_nonneg (abs_nonneg _) _))
        (sub_nonneg.mpr (hP_mono.monotoneOn hρTilde
          ⟨hρTilde.1.trans hs.1.le, hs.2.trans hρ.2⟩ hs.1.le)))
      ⟨ρ, right_mem_Icc.mpr hgt.le, mul_pos (mul_pos (Real.rpow_pos_of_pos hρ_pos _)
        (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hP_mono hρTilde hρ hgt).ne')) _))
        (sub_pos.mpr (hP_mono hρTilde hρ hgt))⟩

private lemma rpow_abs_mul_eq_of_nonneg {l u : ℝ} (hl : 1 ≤ l) (hu : 0 ≤ u) :
    |u| ^ (l - 1) * u = u ^ l := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · rw [mul_zero, Real.zero_rpow (zero_lt_one.trans_le hl).ne']
  · rw [abs_of_pos hu_pos, ← Real.rpow_add_one hu_pos.ne', sub_add_cancel]

private lemma integral_rpow_deriv_eq {P : ℝ → ℝ} {a_lo a_hi ρTilde l u v c : ℝ}
    (h_lt : a_lo < a_hi) (hu : u ∈ Icc a_lo a_hi) (hv : v ∈ Icc a_lo a_hi) (huv : u ≤ v)
    (hl : 1 ≤ l) (hP : ContDiffOn ℝ 1 P (Icc a_lo a_hi)) :
    ∫ s in u..v, (c * (P s - P ρTilde)) ^ l * (c * derivWithin P (Icc a_lo a_hi) s) =
      (c * (P v - P ρTilde)) ^ (l + 1) / (l + 1) -
        (c * (P u - P ρTilde)) ^ (l + 1) / (l + 1) := by
  obtain ⟨hP_cont, hP_hd, hP'_cont⟩ := c1_of_contDiffOn h_lt hP
  have hl1_pos : 0 < l + 1 := by linarith
  have hsub : Icc u v ⊆ Icc a_lo a_hi := Icc_subset_Icc hu.1 hv.2
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
    (((Real.continuous_rpow_const hl1_pos.le).comp_continuousOn
      (continuousOn_const.mul ((hP_cont.mono hsub).sub continuousOn_const))).div_const (l + 1))
    (fun s hs ↦ ?_)
    ((((Real.continuous_rpow_const (zero_le_one.trans hl)).comp_continuousOn
      (continuousOn_const.mul ((hP_cont.mono hsub).sub continuousOn_const))).mul
      (continuousOn_const.mul (hP'_cont.mono hsub))).intervalIntegrable_of_Icc huv)
  have hlin := ((hP_hd s (Ioo_subset_Ioo hu.1 hv.2 hs)).sub_const (P ρTilde)).const_mul c
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (l + 1))
      ((l + 1) * (c * (P s - P ρTilde)) ^ l) (c * (P s - P ρTilde)) := by
    simpa only [add_sub_cancel_right] using
      Real.hasDerivAt_rpow_const (p := l + 1) (x := c * (P s - P ρTilde)) (Or.inr (by linarith))
  refine ((hpow.comp s hlin).div_const (l + 1)).congr_deriv ?_; field_simp [hl1_pos.ne']

private lemma genHoffPotential_bounds_oriented {P : ℝ → ℝ} {a_lo a_hi ρTilde l m M ρ u v σ : ℝ}
    (ha_lo : 0 < a_lo) (h_lt : a_lo < a_hi) (hρ : ρ ∈ Icc a_lo a_hi) (huv : u ≤ v)
    (hu : u ∈ Icc a_lo a_hi) (hv : v ∈ Icc a_lo a_hi) (hl : 1 ≤ l)
    (hP : ContDiffOn ℝ 1 P (Icc a_lo a_hi)) (hm : 0 < m) (hM : 0 < M)
    (hderiv_bd : ∀ x ∈ Icc a_lo a_hi,
      m ≤ derivWithin P (Icc a_lo a_hi) x ∧ derivWithin P (Icc a_lo a_hi) x ≤ M)
    (hσ_sq : σ * σ = 1) (h_sign : ∀ s ∈ Icc u v, 0 ≤ σ * (P s - P ρTilde))
    (h_int_eq : ∫ s in ρTilde..ρ, hoffIntegrand P ρTilde l s =
      σ * ∫ s in u..v, hoffIntegrand P ρTilde l s)
    (h_term_eq : σ * ((σ * (P v - P ρTilde)) ^ (l + 1) / (l + 1) -
        (σ * (P u - P ρTilde)) ^ (l + 1) / (l + 1)) = |P ρ - P ρTilde| ^ (l + 1) / (l + 1)) :
    (a_lo / (a_hi ^ 2 * (l + 1) * M)) * |P ρ - P ρTilde| ^ (l + 1) ≤
      genHoffPotential P ρTilde l ρ ∧
    genHoffPotential P ρTilde l ρ ≤
      (a_hi / (a_lo ^ 2 * (l + 1) * m)) * |P ρ - P ρTilde| ^ (l + 1) := by
  obtain ⟨hP_cont, _, hP'_cont⟩ := c1_of_contDiffOn h_lt hP
  have ha_hi : 0 < a_hi := ha_lo.trans h_lt; have hl1_pos : 0 < l + 1 := by linarith
  have hsub : Icc u v ⊆ Icc a_lo a_hi := Icc_subset_Icc hu.1 hv.2
  have hP_int : IntervalIntegrable (fun s ↦ σ * hoffIntegrand P ρTilde l s) volume u v :=
    ((continuousOn_hoffIntegrand (hP_cont.mono hsub)
      (fun _ hx ↦ (ha_lo.trans_le (hsub hx).1).ne') hl).const_mul σ).intervalIntegrable_of_Icc huv
  have h_deriv_eq : ∫ s in u..v, (σ * (P s - P ρTilde)) ^ l * derivWithin P (Icc a_lo a_hi) s =
      |P ρ - P ρTilde| ^ (l + 1) / (l + 1) := by
    have h_ftc := congrArg (σ * ·) (integral_rpow_deriv_eq (ρTilde := ρTilde) (c := σ)
      h_lt hu hv huv hl hP)
    rw [← intervalIntegral.integral_const_mul, h_term_eq] at h_ftc
    refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans h_ftc
    calc _ = (σ * σ) * ((σ * (P s - P ρTilde)) ^ l * derivWithin P (Icc a_lo a_hi) s) := by
          rw [hσ_sq, one_mul]
      _ = σ * ((σ * (P s - P ρTilde)) ^ l * (σ * derivWithin P (Icc a_lo a_hi) s)) := by ring
  have h_deriv_int : IntervalIntegrable
      (fun s ↦ (σ * (P s - P ρTilde)) ^ l * derivWithin P (Icc a_lo a_hi) s) volume u v :=
    (((Real.continuous_rpow_const (zero_le_one.trans hl)).comp_continuousOn
      (continuousOn_const.mul ((hP_cont.mono hsub).sub continuousOn_const))).mul
      (hP'_cont.mono hsub)).intervalIntegrable_of_Icc huv
  have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  have h_hoff_eq : ∀ s ∈ Icc u v,
      σ * hoffIntegrand P ρTilde l s = (s ^ (2 : ℕ))⁻¹ * (σ * (P s - P ρTilde)) ^ l := by
    intro s hs; simp only [hoffIntegrand, Real.rpow_neg (ha_lo.trans_le (hsub hs).1).le,
      Real.rpow_two, ← rpow_abs_mul_eq_of_nonneg hl (h_sign s hs), abs_mul, hσ_abs, one_mul]
    ring
  have h_low_int : (1 / (a_hi ^ 2 * M)) * (|P ρ - P ρTilde| ^ (l + 1) / (l + 1)) ≤
      ∫ s in ρTilde..ρ, hoffIntegrand P ρTilde l s := by
    rw [h_int_eq, ← intervalIntegral.integral_const_mul, ← h_deriv_eq,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on huv (h_deriv_int.const_mul _) hP_int fun s hs ↦ ?_
    have hs_mem := hsub hs; have hs_pos : 0 < s := ha_lo.trans_le hs_mem.1; rw [h_hoff_eq s hs]
    have h1 : (1 : ℝ) / a_hi ^ 2 ≤ (s ^ (2 : ℕ))⁻¹ := by
      rw [one_div]; exact inv_anti₀ (sq_pos_of_pos hs_pos) (pow_le_pow_left₀ hs_pos.le hs_mem.2 2)
    have h12 := mul_le_mul h1 ((div_le_one hM).mpr (hderiv_bd s hs_mem).2)
      (div_nonneg (hm.le.trans (hderiv_bd s hs_mem).1) hM.le) (inv_nonneg.mpr (sq_nonneg s))
    calc _ = ((1 / a_hi ^ 2) * (derivWithin P (Icc a_lo a_hi) s / M)) *
            (σ * (P s - P ρTilde)) ^ l := by ring
      _ ≤ ((s ^ (2 : ℕ))⁻¹ * 1) * (σ * (P s - P ρTilde)) ^ l :=
          mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg (h_sign s hs) l)
      _ = (s ^ (2 : ℕ))⁻¹ * (σ * (P s - P ρTilde)) ^ l := by ring
  have h_upp_int : ∫ s in ρTilde..ρ, hoffIntegrand P ρTilde l s ≤
      (1 / (a_lo ^ 2 * m)) * (|P ρ - P ρTilde| ^ (l + 1) / (l + 1)) := by
    rw [h_int_eq, ← intervalIntegral.integral_const_mul, ← h_deriv_eq,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on huv hP_int (h_deriv_int.const_mul _) fun s hs ↦ ?_
    have hs_mem := hsub hs; rw [h_hoff_eq s hs]
    have h1 : (s ^ (2 : ℕ))⁻¹ ≤ 1 / a_lo ^ 2 := by
      rw [one_div]; exact inv_anti₀ (sq_pos_of_pos ha_lo) (pow_le_pow_left₀ ha_lo.le hs_mem.1 2)
    have h12 := mul_le_mul h1 ((one_le_div hm).mpr (hderiv_bd s hs_mem).1) zero_le_one
      (by positivity)
    calc _ = ((s ^ (2 : ℕ))⁻¹ * 1) * (σ * (P s - P ρTilde)) ^ l := by ring
      _ ≤ ((1 / a_lo ^ 2) * (derivWithin P (Icc a_lo a_hi) s / m)) *
            (σ * (P s - P ρTilde)) ^ l :=
          mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg (h_sign s hs) l)
      _ = (1 / (a_lo ^ 2 * m)) *
            ((σ * (P s - P ρTilde)) ^ l * derivWithin P (Icc a_lo a_hi) s) := by ring
  have hpt : 0 ≤ |P ρ - P ρTilde| ^ (l + 1) / (l + 1) :=
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hl1_pos.le
  rw [genHoffPotential_apply]; refine ⟨?_, ?_⟩
  · calc _ = a_lo * ((1 / (a_hi ^ 2 * M)) * (|P ρ - P ρTilde| ^ (l + 1) / (l + 1))) := by
          field_simp [ha_hi.ne', hl1_pos.ne', hM.ne']
      _ ≤ ρ * ((1 / (a_hi ^ 2 * M)) * (|P ρ - P ρTilde| ^ (l + 1) / (l + 1))) :=
          mul_le_mul_of_nonneg_right hρ.1 (mul_nonneg (by positivity) hpt)
      _ ≤ ρ * ∫ s in ρTilde..ρ, hoffIntegrand P ρTilde l s :=
          mul_le_mul_of_nonneg_left h_low_int (ha_lo.trans_le hρ.1).le
  · calc _ ≤ ρ * ((1 / (a_lo ^ 2 * m)) * (|P ρ - P ρTilde| ^ (l + 1) / (l + 1))) :=
          mul_le_mul_of_nonneg_left h_upp_int (ha_lo.trans_le hρ.1).le
      _ ≤ a_hi * ((1 / (a_lo ^ 2 * m)) * (|P ρ - P ρTilde| ^ (l + 1) / (l + 1))) :=
          mul_le_mul_of_nonneg_right hρ.2 (mul_nonneg (by positivity) hpt)
      _ = (a_hi / (a_lo ^ 2 * (l + 1) * m)) * |P ρ - P ρTilde| ^ (l + 1) := by
          field_simp [ha_lo.ne', hl1_pos.ne', hm.ne']

/-- Two-sided polynomial comparison bounds
$c_1 |P(\rho) - P(\tilde{\rho})|^{l + 1} \le H_l(\rho) \le c_2 |P(\rho) - P(\tilde{\rho})|^{l + 1}$
on $[a_*, a^*] \subset (0, \infty)$ for $l \ge 1$ and $P \in C^1([a_*, a^*])$ with $P' > 0$. -/
public theorem exists_genHoffPotential_rpow_bounds {P : ℝ → ℝ} {a_lo a_hi ρTilde l : ℝ}
    (ha_lo : 0 < a_lo) (h_le : a_lo ≤ a_hi) (hρTilde : ρTilde ∈ Icc a_lo a_hi) (hl : 1 ≤ l)
    (hP : ContDiffOn ℝ 1 P (Icc a_lo a_hi))
    (hP' : ∀ x ∈ Icc a_lo a_hi, 0 < derivWithin P (Icc a_lo a_hi) x) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ ρ ∈ Icc a_lo a_hi,
      c₁ * |P ρ - P ρTilde| ^ (l + 1) ≤ genHoffPotential P ρTilde l ρ ∧
        genHoffPotential P ρTilde l ρ ≤ c₂ * |P ρ - P ρTilde| ^ (l + 1) := by
  have hl1 : 0 < l + 1 := by linarith
  rcases h_le.eq_or_lt with rfl | h_lt
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun ρ hρ ↦ by
      simp [le_antisymm hρ.2 hρ.1, le_antisymm hρTilde.2 hρTilde.1, Real.zero_rpow hl1.ne']⟩
  obtain ⟨hP_cont, hP_hd, hP'_cont⟩ := c1_of_contDiffOn h_lt hP
  obtain ⟨m, M, hm, hM, hderiv_bd, hmono, _⟩ :=
    exists_deriv_pos_bounds h_lt hP_cont hP_hd hP'_cont hP'
  have ha_hi : 0 < a_hi := ha_lo.trans h_lt
  refine ⟨a_lo / (a_hi ^ 2 * (l + 1) * M), a_hi / (a_lo ^ 2 * (l + 1) * m),
    div_pos ha_lo (by positivity), div_pos ha_hi (by positivity), fun ρ hρ ↦ ?_⟩
  have h0 : (0 : ℝ) ^ (l + 1) / (l + 1) = 0 := by rw [Real.zero_rpow hl1.ne', zero_div]
  rcases eq_or_ne ρ ρTilde with rfl | hne; · simp [Real.zero_rpow hl1.ne']
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine genHoffPotential_bounds_oriented (σ := -1) ha_lo h_lt hρ hlt.le hρ hρTilde hl hP
      hm hM hderiv_bd (by norm_num)
      (fun s hs ↦ by linarith [hmono.monotoneOn (Icc_subset_Icc hρ.1 hρTilde.2 hs) hρTilde hs.2])
      (by rw [intervalIntegral.integral_symm]; ring) ?_
    simp only [sub_self, mul_zero, h0, zero_sub, neg_mul, one_mul, neg_neg]
    rw [abs_of_neg (sub_neg.mpr (hmono hρ hρTilde hlt)), neg_sub]
  · refine genHoffPotential_bounds_oriented (σ := 1) ha_lo h_lt hρ hgt.le hρTilde hρ hl hP
      hm hM hderiv_bd (by norm_num)
      (fun s hs ↦ by linarith [hmono.monotoneOn hρTilde (Icc_subset_Icc hρTilde.1 hρ.2 hs) hs.1])
      (one_mul _).symm ?_
    simp only [sub_self, mul_zero, h0, sub_zero, one_mul]
    rw [abs_of_pos (sub_pos.mpr (hmono hρTilde hρ hgt))]

/-- Lower bound $c_1 |P(\rho) - P(\tilde{\rho})|^{l + 1} \le H_l(\rho)$ on $[a_*, a^*]$. -/
public theorem genHoffPotential_ge_rpow {P : ℝ → ℝ} {a_lo a_hi ρTilde l : ℝ}
    (ha_lo : 0 < a_lo) (h_le : a_lo ≤ a_hi) (hρTilde : ρTilde ∈ Icc a_lo a_hi) (hl : 1 ≤ l)
    (hP : ContDiffOn ℝ 1 P (Icc a_lo a_hi))
    (hP' : ∀ x ∈ Icc a_lo a_hi, 0 < derivWithin P (Icc a_lo a_hi) x) :
    ∃ c₁ > 0, ∀ ρ ∈ Icc a_lo a_hi,
      c₁ * |P ρ - P ρTilde| ^ (l + 1) ≤ genHoffPotential P ρTilde l ρ :=
  let ⟨c₁, _, hc₁, _, hbd⟩ := exists_genHoffPotential_rpow_bounds ha_lo h_le hρTilde hl hP hP'
  ⟨c₁, hc₁, fun ρ hρ ↦ (hbd ρ hρ).1⟩

/-- Lower quadratic bound $c_1 (P(\rho) - P(\tilde{\rho}))^2 \le H_1(\rho)$ on $[a_*, a^*]$. -/
theorem genHoffPotential_one_ge_sq {P : ℝ → ℝ} {a_lo a_hi ρTilde : ℝ}
    (ha_lo : 0 < a_lo) (h_le : a_lo ≤ a_hi) (hρTilde : ρTilde ∈ Icc a_lo a_hi)
    (hP : ContDiffOn ℝ 1 P (Icc a_lo a_hi))
    (hP' : ∀ x ∈ Icc a_lo a_hi, 0 < derivWithin P (Icc a_lo a_hi) x) :
    ∃ c₁ > 0, ∀ ρ ∈ Icc a_lo a_hi,
      c₁ * (P ρ - P ρTilde) ^ 2 ≤ genHoffPotential P ρTilde 1 ρ := by
  obtain ⟨c₁, hc₁, hbd⟩ := genHoffPotential_ge_rpow ha_lo h_le hρTilde le_rfl hP hP'
  exact ⟨c₁, hc₁, fun ρ hρ ↦ by
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, sq_abs] using hbd ρ hρ⟩

/-- Upper bound $H_l(\rho) \le c_2 |P(\rho) - P(\tilde{\rho})|^{l + 1}$ on $[a_*, a^*]$. -/
theorem genHoffPotential_le_rpow {P : ℝ → ℝ} {a_lo a_hi ρTilde l : ℝ}
    (ha_lo : 0 < a_lo) (h_le : a_lo ≤ a_hi) (hρTilde : ρTilde ∈ Icc a_lo a_hi) (hl : 1 ≤ l)
    (hP : ContDiffOn ℝ 1 P (Icc a_lo a_hi))
    (hP' : ∀ x ∈ Icc a_lo a_hi, 0 < derivWithin P (Icc a_lo a_hi) x) :
    ∃ c₂ > 0, ∀ ρ ∈ Icc a_lo a_hi,
      genHoffPotential P ρTilde l ρ ≤ c₂ * |P ρ - P ρTilde| ^ (l + 1) :=
  let ⟨_, c₂, _, hc₂, hbd⟩ := exists_genHoffPotential_rpow_bounds ha_lo h_le hρTilde hl hP hP'
  ⟨c₂, hc₂, fun ρ hρ ↦ (hbd ρ hρ).2⟩

/-- Quartic pressure-difference bound $|P(\rho) - P(\tilde{\rho})|^4 \le C H_1(\rho)$ on
$[a_*, a^*]$ for $P \in C^1([a_*, a^*])$ with $P' > 0$. -/
theorem rpow_four_le_genHoffPotential_one {P : ℝ → ℝ} {a_lo a_hi ρTilde : ℝ}
    (ha_lo : 0 < a_lo) (h_le : a_lo ≤ a_hi) (hρTilde : ρTilde ∈ Icc a_lo a_hi)
    (hP : ContDiffOn ℝ 1 P (Icc a_lo a_hi))
    (hP' : ∀ x ∈ Icc a_lo a_hi, 0 < derivWithin P (Icc a_lo a_hi) x) :
    ∃ C > 0, ∀ ρ ∈ Icc a_lo a_hi,
      |P ρ - P ρTilde| ^ (4 : ℕ) ≤ C * genHoffPotential P ρTilde 1 ρ := by
  rcases h_le.eq_or_lt with rfl | h_lt
  · exact ⟨1, zero_lt_one, fun ρ hρ ↦ by
      simp [le_antisymm hρ.2 hρ.1, le_antisymm hρTilde.2 hρTilde.1]⟩
  obtain ⟨c₁, hc₁, h_low⟩ := genHoffPotential_one_ge_sq ha_lo h_lt.le hρTilde hP hP'
  obtain ⟨hP_cont, hP_hd, hP'_cont⟩ := c1_of_contDiffOn h_lt hP
  obtain ⟨_, _, _, _, _, hmono, _⟩ := exists_deriv_pos_bounds h_lt hP_cont hP_hd hP'_cont hP'
  let B : ℝ := max (P a_hi - P a_lo) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨B ^ 2 / c₁, by positivity, fun ρ hρ ↦ ?_⟩
  have hB : |P ρ - P ρTilde| ≤ B := (abs_sub_le_iff.mpr
    ⟨by linarith [hmono.monotoneOn hρ (right_mem_Icc.mpr h_lt.le) hρ.2,
        hmono.monotoneOn (left_mem_Icc.mpr h_lt.le) hρTilde hρTilde.1],
     by linarith [hmono.monotoneOn hρTilde (right_mem_Icc.mpr h_lt.le) hρTilde.2,
        hmono.monotoneOn (left_mem_Icc.mpr h_lt.le) hρ hρ.1]⟩).trans (le_max_left _ _)
  calc _ = |P ρ - P ρTilde| ^ 2 * (P ρ - P ρTilde) ^ 2 := by rw [← sq_abs (P ρ - P ρTilde)]; ring
    _ ≤ B ^ 2 * (P ρ - P ρTilde) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hB 2) (sq_nonneg _)
    _ = (B ^ 2 / c₁) * (c₁ * (P ρ - P ρTilde) ^ 2) := by field_simp [hc₁.ne']
    _ ≤ (B ^ 2 / c₁) * genHoffPotential P ρTilde 1 ρ :=
        mul_le_mul_of_nonneg_left (h_low ρ hρ) (by positivity)

/-- Comparison $H_3(\rho) \le C H_1(\rho)$ on $[a_*, a^*]$ for $P \in C^1([a_*, a^*])$ with
$P' > 0$. -/
theorem genHoffPotential_three_le_one {P : ℝ → ℝ} {a_lo a_hi ρTilde : ℝ}
    (ha_lo : 0 < a_lo) (h_le : a_lo ≤ a_hi) (hρTilde : ρTilde ∈ Icc a_lo a_hi)
    (hP : ContDiffOn ℝ 1 P (Icc a_lo a_hi))
    (hP' : ∀ x ∈ Icc a_lo a_hi, 0 < derivWithin P (Icc a_lo a_hi) x) :
    ∃ C > 0, ∀ ρ ∈ Icc a_lo a_hi,
      genHoffPotential P ρTilde 3 ρ ≤ C * genHoffPotential P ρTilde 1 ρ := by
  obtain ⟨c₂, hc₂, h_upp⟩ := genHoffPotential_le_rpow ha_lo h_le hρTilde
    (by norm_num : (1 : ℝ) ≤ 3) hP hP'
  obtain ⟨C, hC, h_pow4⟩ := rpow_four_le_genHoffPotential_one ha_lo h_le hρTilde hP hP'
  refine ⟨c₂ * C, mul_pos hc₂ hC, fun ρ hρ ↦ ?_⟩
  calc genHoffPotential P ρTilde 3 ρ ≤ c₂ * |P ρ - P ρTilde| ^ ((3 : ℝ) + 1) := h_upp ρ hρ
    _ = c₂ * |P ρ - P ρTilde| ^ (4 : ℕ) := by
        rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]
    _ ≤ c₂ * (C * genHoffPotential P ρTilde 1 ρ) := mul_le_mul_of_nonneg_left (h_pow4 ρ hρ) hc₂.le
    _ = (c₂ * C) * genHoffPotential P ρTilde 1 ρ := by ring

/-- Two-sided bounds comparing $|\rho_1 - \rho_2|$ and $|P(\rho_1) - P(\rho_2)|$ on $[a_*, a^*]$. -/
theorem exists_pressure_sub_bounds {P : ℝ → ℝ} {a_lo a_hi : ℝ} (h_le : a_lo ≤ a_hi)
    (hP : ContDiffOn ℝ 1 P (Icc a_lo a_hi))
    (hP' : ∀ x ∈ Icc a_lo a_hi, 0 < derivWithin P (Icc a_lo a_hi) x) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ ρ₁ ∈ Icc a_lo a_hi, ∀ ρ₂ ∈ Icc a_lo a_hi,
      m * |ρ₁ - ρ₂| ≤ |P ρ₁ - P ρ₂| ∧ |P ρ₁ - P ρ₂| ≤ M * |ρ₁ - ρ₂| := by
  rcases h_le.eq_or_lt with rfl | h_lt
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun ρ₁ hρ₁ ρ₂ hρ₂ ↦ by
      simp [le_antisymm hρ₁.2 hρ₁.1, le_antisymm hρ₂.2 hρ₂.1]⟩
  obtain ⟨hP_cont, hP_hd, hP'_cont⟩ := c1_of_contDiffOn h_lt hP
  obtain ⟨m, M, hm, hM, _, _, hbd⟩ := exists_deriv_pos_bounds h_lt hP_cont hP_hd hP'_cont hP'
  exact ⟨m, M, hm, hM, hbd⟩

/-- Two-sided bounds comparing $|\rho_1 - \rho_2|$ and $|f(\rho_1) - f(\rho_2)|$ on $[a_*, a^*]$. -/
theorem exists_effectiveFluxAntideriv_sub_bounds {μ lam : ℝ → ℝ} {ρTilde a_lo a_hi : ℝ}
    (ha_lo : 0 < a_lo) (h_le : a_lo ≤ a_hi) (hρTilde : 0 < ρTilde)
    (hμ : ContinuousOn μ (Ioi 0)) (hlam : ContinuousOn lam (Ioi 0))
    (hpos : ∀ s ∈ Icc a_lo a_hi, 0 < 2 * μ s + lam s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ρ₁ ∈ Icc a_lo a_hi, ∀ ρ₂ ∈ Icc a_lo a_hi,
      c * |ρ₁ - ρ₂| ≤
          |effectiveFluxAntideriv μ lam ρTilde ρ₁ - effectiveFluxAntideriv μ lam ρTilde ρ₂| ∧
        |effectiveFluxAntideriv μ lam ρTilde ρ₁ - effectiveFluxAntideriv μ lam ρTilde ρ₂| ≤
          C * |ρ₁ - ρ₂| := by
  rcases h_le.eq_or_lt with rfl | h_lt
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun ρ₁ hρ₁ ρ₂ hρ₂ ↦ by
      simp [le_antisymm hρ₁.2 hρ₁.1, le_antisymm hρ₂.2 hρ₂.1]⟩
  obtain ⟨c, C, hc, hC, _, _, hbd⟩ := effIntegrand_deriv_pos_bounds ha_lo h_lt hρTilde hμ hlam hpos
  exact ⟨c, C, hc, hC, hbd⟩

/-- Combined two-sided equivalence comparing $|\rho - \tilde{\rho}|$, $|P(\rho) - P(\tilde{\rho})|$,
and $|f(\rho)|$ on $[a_*, a^*] \subset (0, \infty)$. -/
theorem exists_pressure_and_effectiveFluxAntideriv_bounds {P μ lam : ℝ → ℝ} {a_lo a_hi ρTilde : ℝ}
    (ha_lo : 0 < a_lo) (h_le : a_lo ≤ a_hi) (hρTilde : ρTilde ∈ Icc a_lo a_hi)
    (hP : ContDiffOn ℝ 1 P (Icc a_lo a_hi))
    (hP' : ∀ x ∈ Icc a_lo a_hi, 0 < derivWithin P (Icc a_lo a_hi) x)
    (hμ : ContinuousOn μ (Ioi 0)) (hlam : ContinuousOn lam (Ioi 0))
    (hpos : ∀ s ∈ Icc a_lo a_hi, 0 < 2 * μ s + lam s) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ρ ∈ Icc a_lo a_hi,
      c * |ρ - ρTilde| ≤ |P ρ - P ρTilde| ∧ |P ρ - P ρTilde| ≤ C * |ρ - ρTilde| ∧
      c * |ρ - ρTilde| ≤ |effectiveFluxAntideriv μ lam ρTilde ρ| ∧
      |effectiveFluxAntideriv μ lam ρTilde ρ| ≤ C * |ρ - ρTilde| := by
  obtain ⟨mP, MP, hmP, hMP, hP_bd⟩ := exists_pressure_sub_bounds h_le hP hP'
  obtain ⟨mf, Mf, hmf, hMf, hf_bd⟩ :=
    exists_effectiveFluxAntideriv_sub_bounds ha_lo h_le (ha_lo.trans_le hρTilde.1) hμ hlam hpos
  refine ⟨min mP mf, max MP Mf, lt_min hmP hmf, lt_of_lt_of_le hMP (le_max_left _ _), fun ρ hρ ↦ ?_⟩
  have h1 := hP_bd ρ hρ ρTilde hρTilde; have h2 := hf_bd ρ hρ ρTilde hρTilde
  rw [effectiveFluxAntideriv_self, sub_zero] at h2
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans h1.1,
    h1.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)),
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans h2.1,
    h2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩

end PositivityAndComparisons

section CauchyQuotientsAndYoung

/-- Cauchy mean-value quotient bounds for the pressure relative to $f$ on $[a_*, a^*]$:
$0 < \nu_{\mathrm{low}} \le (P(\rho_1) - P(\rho_2)) / (f(\rho_1) - f(\rho_2))
\le \nu_{\mathrm{high}}$ for all $\rho_1 \ne \rho_2 \in [a_*, a^*]$. -/
theorem exists_pressure_div_effectiveFluxAntideriv_bounds {P μ lam : ℝ → ℝ} {ρTilde a_lo a_hi : ℝ}
    (ha_lo : 0 < a_lo) (h_le : a_lo ≤ a_hi) (hρTilde : 0 < ρTilde)
    (hP : ContDiffOn ℝ 1 P (Icc a_lo a_hi))
    (hP' : ∀ x ∈ Icc a_lo a_hi, 0 < derivWithin P (Icc a_lo a_hi) x)
    (hμ : ContinuousOn μ (Ioi 0)) (hlam : ContinuousOn lam (Ioi 0))
    (hpos : ∀ s ∈ Icc a_lo a_hi, 0 < 2 * μ s + lam s) :
    ∃ ν_low ν_high : ℝ, 0 < ν_low ∧ 0 < ν_high ∧
      ∀ ρ₁ ∈ Icc a_lo a_hi, ∀ ρ₂ ∈ Icc a_lo a_hi, ρ₁ ≠ ρ₂ →
        ν_low ≤ (P ρ₁ - P ρ₂) /
            (effectiveFluxAntideriv μ lam ρTilde ρ₁ - effectiveFluxAntideriv μ lam ρTilde ρ₂) ∧
          (P ρ₁ - P ρ₂) /
            (effectiveFluxAntideriv μ lam ρTilde ρ₁ - effectiveFluxAntideriv μ lam ρTilde ρ₂) ≤
            ν_high := by
  rcases h_le.eq_or_lt with rfl | h_lt
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun ρ₁ hρ₁ ρ₂ hρ₂ hne ↦
      False.elim (hne (by linarith [hρ₁.1, hρ₁.2, hρ₂.1, hρ₂.2]))⟩
  obtain ⟨hP_cont, hP_hd, hP'_cont⟩ := c1_of_contDiffOn h_lt hP
  obtain ⟨mP, MP, hmP, hMP, hP_bd, _, _⟩ := exists_deriv_pos_bounds h_lt hP_cont hP_hd hP'_cont hP'
  obtain ⟨mf, Mf, hmf, hMf, hf_bd, hf_mono, _⟩ :=
    effIntegrand_deriv_pos_bounds ha_lo h_lt hρTilde hμ hlam hpos
  refine ⟨mP / Mf, MP / mf, div_pos hmP hMf, div_pos hMP hmf, fun ρ₁ hρ₁ ρ₂ hρ₂ hne_ρ ↦ ?_⟩
  wlog hlt : ρ₁ < ρ₂ generalizing ρ₁ ρ₂
  · have h_sw := this ρ₂ hρ₂ ρ₁ hρ₁ hne_ρ.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne_ρ.symm)
    rwa [← neg_div_neg_eq (P ρ₂ - P ρ₁), neg_sub, neg_sub] at h_sw
  have hsub : Icc ρ₁ ρ₂ ⊆ Icc a_lo a_hi := Icc_subset_Icc hρ₁.1 hρ₂.2
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope P
    (derivWithin P (Icc a_lo a_hi)) hlt (hP_cont.mono hsub)
    (fun z hz ↦ hP_hd z (Ioo_subset_Ioo hρ₁.1 hρ₂.2 hz))
    (effectiveFluxAntideriv μ lam ρTilde) (fun z ↦ (2 * μ z + lam z) / z)
    ((continuousOn_effectiveFluxAntideriv hμ hlam hρTilde).mono
      fun _ hs ↦ ha_lo.trans_le (hsub hs).1)
    fun z hz ↦ hasDerivAt_effectiveFluxAntideriv hμ hlam hρTilde
      (ha_lo.trans_le (hsub (Ioo_subset_Icc_self hz)).1)
  have hc_mem : c ∈ Icc a_lo a_hi := hsub (Ioo_subset_Icc_self hc)
  have hf_diff_ne := (sub_pos.mpr (hf_mono hρ₁ hρ₂ hlt)).ne'
  have hc_f_pos : 0 < (2 * μ c + lam c) / c := div_pos (hpos c hc_mem) (ha_lo.trans_le hc_mem.1)
  suffices hquot : (P ρ₁ - P ρ₂) /
      (effectiveFluxAntideriv μ lam ρTilde ρ₁ - effectiveFluxAntideriv μ lam ρTilde ρ₂) =
      derivWithin P (Icc a_lo a_hi) c / ((2 * μ c + lam c) / c) by
    rw [hquot]
    exact ⟨div_le_div₀ (hmP.le.trans (hP_bd c hc_mem).1) (hP_bd c hc_mem).1 hc_f_pos
      (hf_bd c hc_mem).2, div_le_div₀ hMP.le (hP_bd c hc_mem).2 hmf (hf_bd c hc_mem).1⟩
  rw [← neg_div_neg_eq, neg_sub, neg_sub, div_eq_div_iff hf_diff_ne hc_f_pos.ne']; linarith

/-- Upper Cauchy mean-value quotient bound $|g(\rho_1) - g(\rho_2)| / |f(\rho_1) - f(\rho_2)|
\le \nu$ for any $g \in C^1([a_*, a^*])$ relative to $f$ on $[a_*, a^*]$. -/
theorem exists_div_effectiveFluxAntideriv_bound {g μ lam : ℝ → ℝ} {ρTilde a_lo a_hi : ℝ}
    (ha_lo : 0 < a_lo) (h_le : a_lo ≤ a_hi) (hρTilde : 0 < ρTilde)
    (hg : ContDiffOn ℝ 1 g (Icc a_lo a_hi))
    (hμ : ContinuousOn μ (Ioi 0)) (hlam : ContinuousOn lam (Ioi 0))
    (hpos : ∀ s ∈ Icc a_lo a_hi, 0 < 2 * μ s + lam s) :
    ∃ ν_high > 0, ∀ ρ₁ ∈ Icc a_lo a_hi, ∀ ρ₂ ∈ Icc a_lo a_hi, ρ₁ ≠ ρ₂ →
      |(g ρ₁ - g ρ₂) /
        (effectiveFluxAntideriv μ lam ρTilde ρ₁ - effectiveFluxAntideriv μ lam ρTilde ρ₂)| ≤
        ν_high := by
  rcases h_le.eq_or_lt with rfl | h_lt
  · exact ⟨1, zero_lt_one, fun ρ₁ hρ₁ ρ₂ hρ₂ hne ↦
      False.elim (hne (by linarith [hρ₁.1, hρ₁.2, hρ₂.1, hρ₂.2]))⟩
  obtain ⟨Mg, hMg_nn, hg_lip⟩ := exists_derivWithin_abs_bounds h_lt hg
  obtain ⟨cf, _, hcf, _, hf_bd⟩ :=
    exists_effectiveFluxAntideriv_sub_bounds ha_lo h_lt.le hρTilde hμ hlam hpos
  refine ⟨max (Mg / cf) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun ρ₁ hρ₁ ρ₂ hρ₂ hne_ρ ↦ ?_⟩
  have hf_mono := strictMonoOn_effectiveFluxAntideriv ha_lo hρTilde hμ hlam hpos
  have hf_pos : 0 < |effectiveFluxAntideriv μ lam ρTilde ρ₁ -
      effectiveFluxAntideriv μ lam ρTilde ρ₂| :=
    abs_pos.mpr (sub_ne_zero.mpr (hf_mono.injOn.ne hρ₁ hρ₂ hne_ρ))
  rw [abs_div, div_le_iff₀ hf_pos]
  calc |g ρ₁ - g ρ₂| ≤ Mg * |ρ₁ - ρ₂| := hg_lip ρ₁ hρ₁ ρ₂ hρ₂
    _ = (Mg / cf) * (cf * |ρ₁ - ρ₂|) := by field_simp [hcf.ne']
    _ ≤ (Mg / cf) * |effectiveFluxAntideriv μ lam ρTilde ρ₁ -
          effectiveFluxAntideriv μ lam ρTilde ρ₂| :=
        mul_le_mul_of_nonneg_left (hf_bd ρ₁ hρ₁ ρ₂ hρ₂).1 (div_nonneg hMg_nn hcf.le)
    _ ≤ max (Mg / cf) 1 * |effectiveFluxAntideriv μ lam ρTilde ρ₁ -
          effectiveFluxAntideriv μ lam ρTilde ρ₂| :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hf_pos.le

/-- Cauchy mean-value quotient bound for shear viscosity $\mu$ relative to $f$ on $[a_*, a^*]$. -/
theorem exists_viscosity_div_effectiveFluxAntideriv_bound {μ lam : ℝ → ℝ} {ρTilde a_lo a_hi : ℝ}
    (ha_lo : 0 < a_lo) (h_le : a_lo ≤ a_hi) (hρTilde : 0 < ρTilde)
    (hμ_c1 : ContDiffOn ℝ 1 μ (Icc a_lo a_hi))
    (hμ : ContinuousOn μ (Ioi 0)) (hlam : ContinuousOn lam (Ioi 0))
    (hpos : ∀ s ∈ Icc a_lo a_hi, 0 < 2 * μ s + lam s) :
    ∃ ν_high > 0, ∀ ρ₁ ∈ Icc a_lo a_hi, ∀ ρ₂ ∈ Icc a_lo a_hi, ρ₁ ≠ ρ₂ →
      |(μ ρ₁ - μ ρ₂) /
        (effectiveFluxAntideriv μ lam ρTilde ρ₁ - effectiveFluxAntideriv μ lam ρTilde ρ₂)| ≤
        ν_high :=
  exists_div_effectiveFluxAntideriv_bound ha_lo h_le hρTilde hμ_c1 hμ hlam hpos

/-- Cauchy quotient bound for bulk viscosity $\lambda$ relative to $f$ on $[a_*, a^*]$. -/
theorem exists_bulkViscosity_div_effectiveFluxAntideriv_bound {μ lam : ℝ → ℝ} {ρTilde a_lo a_hi : ℝ}
    (ha_lo : 0 < a_lo) (h_le : a_lo ≤ a_hi) (hρTilde : 0 < ρTilde)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Icc a_lo a_hi))
    (hμ : ContinuousOn μ (Ioi 0)) (hlam : ContinuousOn lam (Ioi 0))
    (hpos : ∀ s ∈ Icc a_lo a_hi, 0 < 2 * μ s + lam s) :
    ∃ ν_high > 0, ∀ ρ₁ ∈ Icc a_lo a_hi, ∀ ρ₂ ∈ Icc a_lo a_hi, ρ₁ ≠ ρ₂ →
      |(lam ρ₁ - lam ρ₂) /
        (effectiveFluxAntideriv μ lam ρTilde ρ₁ - effectiveFluxAntideriv μ lam ρTilde ρ₂)| ≤
        ν_high :=
  exists_div_effectiveFluxAntideriv_bound ha_lo h_le hρTilde hlam_c1 hμ hlam hpos

/-- Joint Cauchy mean-value quotient bounds for $(P, \mu, \lambda)$ relative to $f$ on
$[a_*, a^*] \subset (0, \infty)$. -/
theorem exists_cauchy_quotient_bounds {P μ lam : ℝ → ℝ} {ρTilde a_lo a_hi : ℝ}
    (ha_lo : 0 < a_lo) (h_le : a_lo ≤ a_hi) (hρTilde : 0 < ρTilde)
    (hP : ContDiffOn ℝ 1 P (Icc a_lo a_hi))
    (hP' : ∀ x ∈ Icc a_lo a_hi, 0 < derivWithin P (Icc a_lo a_hi) x)
    (hμ_c1 : ContDiffOn ℝ 1 μ (Icc a_lo a_hi)) (hlam_c1 : ContDiffOn ℝ 1 lam (Icc a_lo a_hi))
    (hμ : ContinuousOn μ (Ioi 0)) (hlam : ContinuousOn lam (Ioi 0))
    (hpos : ∀ s ∈ Icc a_lo a_hi, 0 < 2 * μ s + lam s) :
    ∃ ν_low ν_high : ℝ, 0 < ν_low ∧ 0 < ν_high ∧
      ∀ ρ₁ ∈ Icc a_lo a_hi, ∀ ρ₂ ∈ Icc a_lo a_hi, ρ₁ ≠ ρ₂ →
        ν_low ≤ (P ρ₁ - P ρ₂) /
            (effectiveFluxAntideriv μ lam ρTilde ρ₁ - effectiveFluxAntideriv μ lam ρTilde ρ₂) ∧
          (P ρ₁ - P ρ₂) /
            (effectiveFluxAntideriv μ lam ρTilde ρ₁ - effectiveFluxAntideriv μ lam ρTilde ρ₂) ≤
            ν_high ∧
          |(μ ρ₁ - μ ρ₂) /
            (effectiveFluxAntideriv μ lam ρTilde ρ₁ - effectiveFluxAntideriv μ lam ρTilde ρ₂)| ≤
            ν_high ∧
          |(lam ρ₁ - lam ρ₂) /
            (effectiveFluxAntideriv μ lam ρTilde ρ₁ - effectiveFluxAntideriv μ lam ρTilde ρ₂)| ≤
            ν_high := by
  obtain ⟨ν_low, νP_high, h_low, hP_high, hP_bd⟩ :=
    exists_pressure_div_effectiveFluxAntideriv_bounds ha_lo h_le hρTilde hP hP' hμ hlam hpos
  obtain ⟨νμ_high, _, hμ_bd⟩ :=
    exists_viscosity_div_effectiveFluxAntideriv_bound ha_lo h_le hρTilde hμ_c1 hμ hlam hpos
  obtain ⟨νlam_high, _, hlam_bd⟩ :=
    exists_bulkViscosity_div_effectiveFluxAntideriv_bound ha_lo h_le hρTilde hlam_c1 hμ hlam hpos
  refine ⟨ν_low, max νP_high (max νμ_high νlam_high), h_low,
    lt_of_lt_of_le hP_high (le_max_left _ _), fun ρ₁ hρ₁ ρ₂ hρ₂ hne ↦ ?_⟩
  have h1 := hP_bd ρ₁ hρ₁ ρ₂ hρ₂ hne
  exact ⟨h1.1, h1.2.trans (le_max_left _ _),
    (hμ_bd ρ₁ hρ₁ ρ₂ hρ₂ hne).trans (le_max_of_le_right (le_max_left _ _)),
    (hlam_bd ρ₁ hρ₁ ρ₂ hρ₂ hne).trans (le_max_of_le_right (le_max_right _ _))⟩

/-- Algebraic Young absorption inequality for the $H_l$ transport integrand ($l > 1$):
$-(c |q|^{l - 1} q (F + q)) \le -\frac{1}{l + 1} c |q|^{l + 1} + \frac{1}{l + 1} c |F|^{l + 1}$. -/
theorem neg_mul_rpow_add_le_young {l c q F : ℝ} (hl : 1 < l) (hc : 0 ≤ c) :
    -(c * |q| ^ (l - 1) * q * (F + q)) ≤
      -(1 / (l + 1)) * c * |q| ^ (l + 1) + (1 / (l + 1)) * c * |F| ^ (l + 1) := by
  have hl_pos : 0 < l := zero_lt_one.trans hl; have hl1_pos : 0 < l + 1 := by linarith
  have hconj : Real.HolderConjugate ((l + 1) / l) (l + 1) :=
    Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div hl_pos]; linarith, by field_simp [hl1_pos.ne']⟩
  have h_young := Real.young_inequality_of_nonneg (Real.rpow_nonneg (abs_nonneg q) l)
    (abs_nonneg F) hconj
  rw [← Real.rpow_mul (abs_nonneg q), mul_div_cancel₀ _ hl_pos.ne', div_div_eq_mul_div] at h_young
  have h_prod_q : |q| ^ (l - 1) * q * q = |q| ^ (l + 1) := by
    rcases eq_or_ne q 0 with rfl | hq; · simp [Real.zero_rpow hl1_pos.ne']
    rw [mul_assoc, ← sq, ← sq_abs q, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hq)]; ring_nf
  have h_cross : -(|q| ^ (l - 1) * q * F) ≤ |q| ^ l * |F| := by
    calc -(|q| ^ (l - 1) * q * F) ≤ |-(|q| ^ (l - 1) * q * F)| := le_abs_self _
      _ = |q| ^ (l - 1) * |q| * |F| := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg q) _)]
      _ = |q| ^ l * |F| := by
          rcases eq_or_ne q 0 with rfl | hq; · simp [Real.zero_rpow hl_pos.ne']
          rw [← Real.rpow_add_one (abs_pos.mpr hq).ne', sub_add_cancel]
  have h_main : -(|q| ^ (l - 1) * q * (F + q)) ≤
      -(1 / (l + 1)) * |q| ^ (l + 1) + (1 / (l + 1)) * |F| ^ (l + 1) := by
    have h_coeff : |q| ^ (l + 1) * l / (l + 1) - |q| ^ (l + 1) =
        -(1 / (l + 1)) * |q| ^ (l + 1) := by field_simp [hl1_pos.ne']; ring
    have h_split : -(|q| ^ (l - 1) * q * (F + q)) =
        -(|q| ^ (l - 1) * q * F) - |q| ^ (l + 1) := by rw [← h_prod_q]; ring
    have h_f : |F| ^ (l + 1) / (l + 1) = (1 / (l + 1)) * |F| ^ (l + 1) := by ring
    linarith
  calc -(c * |q| ^ (l - 1) * q * (F + q)) = c * (-(|q| ^ (l - 1) * q * (F + q))) := by ring
    _ ≤ c * (-(1 / (l + 1)) * |q| ^ (l + 1) + (1 / (l + 1)) * |F| ^ (l + 1)) :=
        mul_le_mul_of_nonneg_left h_main hc
    _ = -(1 / (l + 1)) * c * |q| ^ (l + 1) + (1 / (l + 1)) * c * |F| ^ (l + 1) := by ring

end CauchyQuotientsAndYoung

section WitnessesAndSharpness

/-- Closed form $H_1(\rho) = \rho \log \rho - (\rho - 1)$ for $P(s) = s$ and $\tilde{\rho} = 1$
on $(0, \infty)$. -/
theorem genHoffPotential_id_one_eq {ρ : ℝ} (hρ : 0 < ρ) :
    genHoffPotential id 1 1 ρ = ρ * Real.log ρ - (ρ - 1) := by
  rw [genHoffPotential_apply]
  have hcongr : ∫ s in (1 : ℝ)..ρ, s ^ (-2 : ℝ) * |id s - id 1| ^ ((1 : ℝ) - 1) * (id s - id 1) =
      ∫ s in (1 : ℝ)..ρ, (s⁻¹ - s ^ (-2 : ℝ)) := by
    refine intervalIntegral.integral_congr fun s (hs : s ∈ uIcc 1 ρ) ↦ ?_
    have hs_pos : 0 < s := (lt_min zero_lt_one hρ).trans_le hs.1
    simp only [id_eq, sub_self, Real.rpow_zero, mul_one]
    rw [mul_sub, mul_one, show s ^ (-2 : ℝ) * s = s⁻¹ by
      rw [Real.rpow_neg hs_pos.le, Real.rpow_two]; field_simp [hs_pos.ne']]
  have hint_inv : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume 1 ρ :=
    (continuousOn_inv₀.mono fun s (hs : s ∈ uIcc 1 ρ) ↦
      ((lt_min zero_lt_one hρ).trans_le hs.1).ne').intervalIntegrable
  have hint_pow : IntervalIntegrable (fun s : ℝ ↦ s ^ (-2 : ℝ)) volume 1 ρ :=
    (continuousOn_id.rpow_const fun s (hs : s ∈ uIcc 1 ρ) ↦
      Or.inl ((lt_min zero_lt_one hρ).trans_le hs.1).ne').intervalIntegrable
  rw [hcongr, intervalIntegral.integral_sub hint_inv hint_pow, integral_inv_of_pos zero_lt_one hρ,
    div_one, integral_rpow (Or.inr ⟨by norm_num, notMem_uIcc_of_lt zero_lt_one hρ⟩),
    show ρ ^ (-2 + 1 : ℝ) = ρ⁻¹ by
      rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one], Real.one_rpow]
  field_simp [hρ.ne']; ring

/-- Closed form $f(\rho) = 2 \log \rho$ for $\mu \equiv 1$, $\lambda \equiv 0$, $\tilde{\rho} = 1$
on $(0, \infty)$. -/
theorem effectiveFluxAntideriv_const_one_zero_eq {ρ : ℝ} (hρ : 0 < ρ) :
    effectiveFluxAntideriv (fun _ ↦ 1) (fun _ ↦ 0) 1 ρ = 2 * Real.log ρ := by
  rw [effectiveFluxAntideriv_apply]
  have hcongr : ∫ s in (1 : ℝ)..ρ, (2 * 1 + 0) / s = ∫ s in (1 : ℝ)..ρ, (2 : ℝ) * s⁻¹ :=
    intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hcongr, intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hρ, div_one]

/-- Non-vacuity witness: for $P(s) = s$, $\tilde{\rho} = 1$, and $l = 1$, $H_1(\rho) > 0$ for every
$\rho > 0$ with $\rho \ne 1$. -/
theorem genHoffPotential_id_one_pos_of_ne {ρ : ℝ} (hρ : 0 < ρ) (hne : ρ ≠ 1) :
    0 < genHoffPotential id 1 1 ρ :=
  genHoffPotential_pos_of_ne (a_lo := min ρ 1) (a_hi := max ρ 1) (lt_min hρ zero_lt_one)
    right_mem_uIcc left_mem_uIcc continuous_id.continuousOn
    (strictMono_id.strictMonoOn _) le_rfl hne

/-- Sharpness witness: when $P \equiv 0$ (dropping $P' > 0$) with $\mu \equiv 1$,
$\lambda \equiv 0$, $\tilde{\rho} = 1$ on $[1, 2]$, the quotient $(P(\rho_1) - P(\rho_2)) /
(f(\rho_1) - f(\rho_2))$ vanishes identically, refuting every $\nu_{\mathrm{low}} > 0$. -/
theorem not_pressure_div_effectiveFluxAntideriv_pos_lower_bound :
    let P : ℝ → ℝ := fun _ ↦ 0
    let μ : ℝ → ℝ := fun _ ↦ 1
    let lam : ℝ → ℝ := fun _ ↦ 0
    ContDiffOn ℝ 1 P (Icc 1 2) ∧ ContinuousOn μ (Ioi 0) ∧ ContinuousOn lam (Ioi 0) ∧
      (∀ s ∈ Icc (1 : ℝ) 2, 0 < 2 * μ s + lam s) ∧
      ∀ ν_low : ℝ, 0 < ν_low →
        ¬ (∀ ρ₁ ∈ Icc (1 : ℝ) 2, ∀ ρ₂ ∈ Icc (1 : ℝ) 2, ρ₁ ≠ ρ₂ →
          ν_low ≤ (P ρ₁ - P ρ₂) /
            (effectiveFluxAntideriv μ lam 1 ρ₁ - effectiveFluxAntideriv μ lam 1 ρ₂)) := by
  refine ⟨contDiffOn_const, continuousOn_const, continuousOn_const, fun _ _ ↦ by norm_num,
    fun ν_low hν hbd ↦ ?_⟩
  have h0 := hbd 1 (left_mem_Icc.mpr one_le_two) 2 (right_mem_Icc.mpr one_le_two) (by norm_num)
  norm_num at h0; linarith

end WitnessesAndSharpness

end CompressibleNavierStokes

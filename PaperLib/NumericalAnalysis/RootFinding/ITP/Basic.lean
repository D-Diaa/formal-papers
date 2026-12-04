module

public import PaperLib.NumericalAnalysis.RootFinding.Multisection.Basic
public import PaperLib.Optimization.FirstOrder.ExactLineSearch
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# ITP Root-Finding Method: Core Step, Invariants, and Minmax Bounds

This module formalizes the core bracketing step, invariants, and worst-case minmax complexity
bounds of the Interpolate--Truncate--Project (ITP) scalar root-finding method (Oliveira and
Takahashi, 2020) on compact real intervals $[a, b]$:

- **Interpolation (`PaperLib.NumericalAnalysis.itpRegulaFalsi`)**: total-value-guarded Regula Falsi
  point via `Optimization.secantStep` (defaulting to the midpoint when $f(a) = f(b)$), with
  algebraic sign and scale invariance, exact affine root recovery, and open/closed bracket
  containment.
- **Truncation (`PaperLib.NumericalAnalysis.itpTruncate`)**: overshoot perturbation toward the
  midpoint bounded by $\delta = \kappa_1 (b - a)^{\kappa_2}$, with exact midpoint-distance formulas
  and bracket containment.
- **Projection (`PaperLib.NumericalAnalysis.itpProject`)**: clamping onto the minmax ball
  $[x_{\mathrm{mid}} - r_+, x_{\mathrm{mid}} + r_+]$ with $r_+ = \max(r, 0)$, with exact
  radius bounds and bracket containment.
- **Minmax parameters & iteration (`PaperLib.NumericalAnalysis.itpMinmaxSteps`,
  `PaperLib.NumericalAnalysis.itpRadius`, `PaperLib.NumericalAnalysis.itpQueryPoint`,
  `PaperLib.NumericalAnalysis.itpStep`, `PaperLib.NumericalAnalysis.itpBracket`,
  `PaperLib.NumericalAnalysis.itpStopStep`)**: worst-case step count
  $n_{1/2} = \lceil \log_2((b - a)/\mu) \rceil$, dynamic projection radius
  $r_k = (\mu/2) 2^{n_{\max} - k} - (b_k - a_k)/2$, bracket updates, invariants, strict
  sign-change or exact-root preservation, exponential width bound
  $b_k - a_k \le \mu 2^{n_{\max} - k}$, minmax worst-case termination in at most
  $n_{1/2} + \lceil n_0 \rceil$ steps (and $n_{1/2}$ when $n_0 = 0$), intermediate-value root
  containment, and concrete linear witnesses on $f(x) = x - 1/3$ over $[0, 1]$.

## Main declarations

- **Regula Falsi**: `PaperLib.NumericalAnalysis.itpRegulaFalsi`,
  `PaperLib.NumericalAnalysis.itpRegulaFalsi_def`,
  `PaperLib.NumericalAnalysis.itpRegulaFalsi_self`,
  `PaperLib.NumericalAnalysis.itpRegulaFalsi_zero_fun`,
  `PaperLib.NumericalAnalysis.itpRegulaFalsi_eq_secantStep`,
  `PaperLib.NumericalAnalysis.itpRegulaFalsi_eq_weighted_avg`,
  `PaperLib.NumericalAnalysis.itpRegulaFalsi_eq_midpoint`,
  `PaperLib.NumericalAnalysis.itpRegulaFalsi_congr`,
  `PaperLib.NumericalAnalysis.itpRegulaFalsi_symm`,
  `PaperLib.NumericalAnalysis.itpRegulaFalsi_mem_Ioo`,
  `PaperLib.NumericalAnalysis.itpRegulaFalsi_mem_Icc`,
  `PaperLib.NumericalAnalysis.itpRegulaFalsi_neg`,
  `PaperLib.NumericalAnalysis.itpRegulaFalsi_const_mul`,
  `PaperLib.NumericalAnalysis.itpRegulaFalsi_affine`.
- **Truncation & projection**: `PaperLib.NumericalAnalysis.itpTruncate`,
  `PaperLib.NumericalAnalysis.itpTruncate_def`,
  `PaperLib.NumericalAnalysis.itpTruncate_zero_left`,
  `PaperLib.NumericalAnalysis.itpTruncate_eq_midpoint`,
  `PaperLib.NumericalAnalysis.itpTruncate_midpoint`,
  `PaperLib.NumericalAnalysis.itpTruncate_abs_sub_midpoint_eq`,
  `PaperLib.NumericalAnalysis.itpTruncate_abs_sub_midpoint_le`,
  `PaperLib.NumericalAnalysis.itpTruncate_abs_sub_regulaFalsi_le`,
  `PaperLib.NumericalAnalysis.itpTruncate_mem_Icc`,
  `PaperLib.NumericalAnalysis.itpTruncate_mem_Ioo`,
  `PaperLib.NumericalAnalysis.itpProject`, `PaperLib.NumericalAnalysis.itpProject_def`,
  `PaperLib.NumericalAnalysis.itpProject_zero_right`,
  `PaperLib.NumericalAnalysis.itpProject_midpoint`,
  `PaperLib.NumericalAnalysis.itpProject_of_abs_le`,
  `PaperLib.NumericalAnalysis.itpProject_of_nonpos`,
  `PaperLib.NumericalAnalysis.itpProject_abs_sub_midpoint_le`,
  `PaperLib.NumericalAnalysis.itpProject_abs_sub_midpoint_le_abs`,
  `PaperLib.NumericalAnalysis.itpProject_mem_Icc`,
  `PaperLib.NumericalAnalysis.itpProject_mem_Ioo`.
- **Minmax parameters & iteration**: `PaperLib.NumericalAnalysis.itpMinmaxSteps`,
  `PaperLib.NumericalAnalysis.itpMinmaxSteps_def`,
  `PaperLib.NumericalAnalysis.itpMinmaxSteps_eq_logb`,
  `PaperLib.NumericalAnalysis.itpMinmaxSteps_of_sub_le`,
  `PaperLib.NumericalAnalysis.itpMinmaxSteps_lt_logb_add_one`,
  `PaperLib.NumericalAnalysis.b_sub_a_le_of_itpMinmaxSteps_le`,
  `PaperLib.NumericalAnalysis.itpRadius`, `PaperLib.NumericalAnalysis.itpRadius_def`,
  `PaperLib.NumericalAnalysis.itpRadius_two_mul`,
  `PaperLib.NumericalAnalysis.itpRadius_nonneg_iff`,
  `PaperLib.NumericalAnalysis.itpQueryPoint`, `PaperLib.NumericalAnalysis.itpQueryPoint_def`,
  `PaperLib.NumericalAnalysis.itpQueryPoint_self`,
  `PaperLib.NumericalAnalysis.itpQueryPoint_mem_Icc`,
  `PaperLib.NumericalAnalysis.itpQueryPoint_mem_Ioo`,
  `PaperLib.NumericalAnalysis.itpQueryPoint_abs_sub_midpoint_le`,
  `PaperLib.NumericalAnalysis.itpStep`, `PaperLib.NumericalAnalysis.itpStep_def`,
  `PaperLib.NumericalAnalysis.itpStep_of_eq_zero`,
  `PaperLib.NumericalAnalysis.itpStep_of_zero_lt`,
  `PaperLib.NumericalAnalysis.itpStep_of_lt_zero`,
  `PaperLib.NumericalAnalysis.itpStep_of_lt_zero_lt`,
  `PaperLib.NumericalAnalysis.itpStep_of_le_zero_lt`,
  `PaperLib.NumericalAnalysis.itpBracket`, `PaperLib.NumericalAnalysis.itpBracket_zero`,
  `PaperLib.NumericalAnalysis.itpBracket_succ`, `PaperLib.NumericalAnalysis.itpStopStep`,
  `PaperLib.NumericalAnalysis.itpStopStep_def`.
- **Invariants, minmax bounds, and root containment**:
  `PaperLib.NumericalAnalysis.itpBracket_invariants`,
  `PaperLib.NumericalAnalysis.itpBracket_nested`,
  `PaperLib.NumericalAnalysis.itpBracket_strict_sign_or_root`,
  `PaperLib.NumericalAnalysis.itpBracket_width_le_rpow`,
  `PaperLib.NumericalAnalysis.itpBracket_minmax_bound`,
  `PaperLib.NumericalAnalysis.itpBracket_minmax_bound_zero`,
  `PaperLib.NumericalAnalysis.itpBracket_itpStopStep_width_le`,
  `PaperLib.NumericalAnalysis.itpStopStep_lt_logb_add_one_of_zero`,
  `PaperLib.NumericalAnalysis.exists_root_mem_itpBracket`.
- **Witnesses**: `PaperLib.NumericalAnalysis.itpBracket_linear_one_step`,
  `PaperLib.NumericalAnalysis.itpBracket_zero_slack_bisection_eq`,
  `PaperLib.NumericalAnalysis.itpStopStep_zero_slack_bisection_eq`.
-/

public section

namespace PaperLib.NumericalAnalysis

section RegulaFalsi

/-- Total-value-guarded Regula Falsi (secant interpolation) point on $[a, b]$: uses
`Optimization.secantStep f a b` when $f(b) \ne f(a)$, and falls back to the midpoint
$(a + b)/2$ when $f(b) = f(a)$. -/
noncomputable def itpRegulaFalsi (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if f b = f a then (a + b) / 2 else Optimization.secantStep f a b

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.itpRegulaFalsi`. -/
lemma itpRegulaFalsi_def (f : ℝ → ℝ) (a b : ℝ) :
    itpRegulaFalsi f a b =
      if f b = f a then (a + b) / 2 else Optimization.secantStep f a b := by rfl

/-- On a degenerate bracket $[a, a]$, `PaperLib.NumericalAnalysis.itpRegulaFalsi` evaluates to $a$.
-/
@[simp, grind =]
theorem itpRegulaFalsi_self (f : ℝ → ℝ) (a : ℝ) : itpRegulaFalsi f a a = a := by
  rw [itpRegulaFalsi_def]
  simp only [↓reduceIte]
  ring

/-- For the identically zero function, `PaperLib.NumericalAnalysis.itpRegulaFalsi` evaluates to the
midpoint $(a + b) / 2$. -/
@[simp, grind =]
theorem itpRegulaFalsi_zero_fun (a b : ℝ) : itpRegulaFalsi 0 a b = (a + b) / 2 := by
  simp [itpRegulaFalsi_def]

/-- When $f(b) \ne f(a)$, `PaperLib.NumericalAnalysis.itpRegulaFalsi` coincides with
`Optimization.secantStep`. -/
theorem itpRegulaFalsi_eq_secantStep {f : ℝ → ℝ} {a b : ℝ} (h : f b ≠ f a) :
    itpRegulaFalsi f a b = Optimization.secantStep f a b := by
  rw [itpRegulaFalsi_def, ite_eq_right_iff]
  exact fun heq ↦ absurd heq h

/-- Weighted-average representation $(a f(b) - b f(a)) / (f(b) - f(a))$ of
`PaperLib.NumericalAnalysis.itpRegulaFalsi` whenever $f(b) \ne f(a)$. -/
theorem itpRegulaFalsi_eq_weighted_avg {f : ℝ → ℝ} {a b : ℝ} (h : f b ≠ f a) :
    itpRegulaFalsi f a b = (a * f b - b * f a) / (f b - f a) := by
  rw [itpRegulaFalsi_eq_secantStep h, Optimization.secantStep_eq_weighted_avg h]

/-- Midpoint fallback of `PaperLib.NumericalAnalysis.itpRegulaFalsi` when $f(b) = f(a)$. -/
theorem itpRegulaFalsi_eq_midpoint {f : ℝ → ℝ} {a b : ℝ} (h : f b = f a) :
    itpRegulaFalsi f a b = (a + b) / 2 := by
  rw [itpRegulaFalsi_def, ite_eq_left_iff]
  exact fun hne ↦ absurd h hne

/-- Congruence of `PaperLib.NumericalAnalysis.itpRegulaFalsi` with respect to the values of $f$ at
$a$ and $b$. -/
theorem itpRegulaFalsi_congr {f₁ f₂ : ℝ → ℝ} {a b : ℝ} (ha : f₁ a = f₂ a) (hb : f₁ b = f₂ b) :
    itpRegulaFalsi f₁ a b = itpRegulaFalsi f₂ a b := by
  rw [itpRegulaFalsi_def, itpRegulaFalsi_def, ha, hb, Optimization.secantStep_congr ha hb]

/-- Endpoint symmetry of `PaperLib.NumericalAnalysis.itpRegulaFalsi`. -/
theorem itpRegulaFalsi_symm (f : ℝ → ℝ) (a b : ℝ) :
    itpRegulaFalsi f a b = itpRegulaFalsi f b a := by
  by_cases h : f b = f a
  · rw [itpRegulaFalsi_eq_midpoint h, itpRegulaFalsi_eq_midpoint h.symm, add_comm]
  · rw [itpRegulaFalsi_eq_secantStep h, itpRegulaFalsi_eq_secantStep (Ne.symm h),
      Optimization.secantStep_symm h]

/-- Unconditional sign invariance of `PaperLib.NumericalAnalysis.itpRegulaFalsi`. -/
theorem itpRegulaFalsi_neg (f : ℝ → ℝ) (a b : ℝ) :
    itpRegulaFalsi (fun t ↦ -f t) a b = itpRegulaFalsi f a b := by
  by_cases h : f b = f a
  · have hneg : -f b = -f a := by rw [h]
    rw [itpRegulaFalsi_eq_midpoint (f := fun t ↦ -f t) hneg, itpRegulaFalsi_eq_midpoint h]
  · have hneg : -f b ≠ -f a := fun h' ↦ h (neg_inj.mp h')
    rw [itpRegulaFalsi_eq_secantStep (f := fun t ↦ -f t) hneg, itpRegulaFalsi_eq_secantStep h,
      Optimization.secantStep_neg]

/-- Nonzero scalar scale invariance of `PaperLib.NumericalAnalysis.itpRegulaFalsi`. -/
theorem itpRegulaFalsi_const_mul {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (a b : ℝ) :
    itpRegulaFalsi (fun t ↦ c * f t) a b = itpRegulaFalsi f a b := by
  by_cases h : f b = f a
  · have hmul : c * f b = c * f a := by rw [h]
    rw [itpRegulaFalsi_eq_midpoint (f := fun t ↦ c * f t) hmul, itpRegulaFalsi_eq_midpoint h]
  · have hmul : c * f b ≠ c * f a := fun h' ↦ h (mul_left_cancel₀ hc h')
    rw [itpRegulaFalsi_eq_secantStep (f := fun t ↦ c * f t) hmul, itpRegulaFalsi_eq_secantStep h,
      Optimization.secantStep_const_mul hc]

/-- Exact root recovery of `PaperLib.NumericalAnalysis.itpRegulaFalsi` on any non-constant affine
function $t \mapsto c t + d$ ($c \ne 0$) over distinct endpoints $a \ne b$. -/
theorem itpRegulaFalsi_affine {c d a b : ℝ} (hc : c ≠ 0) (hab : a ≠ b) :
    itpRegulaFalsi (fun t ↦ c * t + d) a b = -d / c := by
  have hne : c * b + d ≠ c * a + d := by
    intro h
    apply hab.symm
    exact mul_left_cancel₀ hc (by linarith)
  rw [itpRegulaFalsi_eq_secantStep (f := fun t ↦ c * t + d) hne,
    Optimization.secantStep_affine hc hab.symm]

/-- Open interval containment: under $a < b$ and strict sign change $f(a) f(b) < 0$, the Regula
Falsi point lies strictly in $(a, b)$. -/
theorem itpRegulaFalsi_mem_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hsign : f a * f b < 0) :
    itpRegulaFalsi f a b ∈ Set.Ioo a b := by
  have hmem : ∀ {g : ℝ → ℝ}, g a < 0 → 0 < g b → itpRegulaFalsi g a b ∈ Set.Ioo a b := by
    intro g hga hgb
    have hne : g b ≠ g a := by linarith
    have hden : 0 < g b - g a := sub_pos.mpr (hga.trans hgb)
    rw [itpRegulaFalsi_eq_weighted_avg hne]
    have hleft : (a * g b - b * g a) / (g b - g a) - a = (b - a) * (-g a) / (g b - g a) := by
      field_simp [hden.ne']
      ring
    have hright : b - (a * g b - b * g a) / (g b - g a) = (b - a) * g b / (g b - g a) := by
      field_simp [hden.ne']
      ring
    have hpos1 : 0 < (b - a) * (-g a) / (g b - g a) :=
      div_pos (mul_pos (sub_pos.mpr hab) (neg_pos.mpr hga)) hden
    have hpos2 : 0 < (b - a) * g b / (g b - g a) :=
      div_pos (mul_pos (sub_pos.mpr hab) hgb) hden
    exact ⟨by linarith, by linarith⟩
  rcases mul_neg_iff.mp hsign with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
  · rw [← itpRegulaFalsi_neg]
    exact hmem (neg_lt_zero.mpr hpos) (neg_pos.mpr hneg)
  · exact hmem hneg hpos

/-- Closed interval containment: under $a \le b$ and $f(a) f(b) \le 0$, the Regula Falsi point
lies in $[a, b]$. -/
theorem itpRegulaFalsi_mem_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hsign : f a * f b ≤ 0) :
    itpRegulaFalsi f a b ∈ Set.Icc a b := by
  by_cases heq : f b = f a
  · rw [itpRegulaFalsi_eq_midpoint heq]
    exact ⟨by linarith, by linarith⟩
  · have hmem : ∀ {g : ℝ → ℝ}, g b ≠ g a → g a ≤ 0 → 0 ≤ g b →
        itpRegulaFalsi g a b ∈ Set.Icc a b := by
      intro g hne hga hgb
      have hden : 0 < g b - g a := sub_pos.mpr (lt_of_le_of_ne (hga.trans hgb) hne.symm)
      rw [itpRegulaFalsi_eq_weighted_avg hne]
      have hleft : (a * g b - b * g a) / (g b - g a) - a = (b - a) * (-g a) / (g b - g a) := by
        field_simp [hden.ne']
        ring
      have hright : b - (a * g b - b * g a) / (g b - g a) = (b - a) * g b / (g b - g a) := by
        field_simp [hden.ne']
        ring
      have hnn1 : 0 ≤ (b - a) * (-g a) / (g b - g a) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hab) (neg_nonneg.mpr hga)) hden.le
      have hnn2 : 0 ≤ (b - a) * g b / (g b - g a) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hab) hgb) hden.le
      exact ⟨by linarith, by linarith⟩
    rcases mul_nonpos_iff.mp hsign with ⟨hnonneg, hnonpos⟩ | ⟨hnonpos, hnonneg⟩
    · rw [← itpRegulaFalsi_neg]
      exact hmem (fun h ↦ heq (neg_inj.mp h)) (neg_nonpos.mpr hnonneg) (neg_nonneg.mpr hnonpos)
    · exact hmem heq hnonpos hnonneg

end RegulaFalsi

section Truncation

/-- ITP truncation operator shifting `x_f` toward the midpoint $(a + b)/2$ by at most
$\delta = \kappa_1 (b - a)^{\kappa_2}$, clamping at the midpoint when
$|(a + b)/2 - x_f| \le \delta$. -/
noncomputable def itpTruncate (a b x_f κ₁ κ₂ : ℝ) : ℝ :=
  let x_mid := (a + b) / 2
  let δ := κ₁ * (b - a) ^ κ₂
  if |x_mid - x_f| ≤ δ then x_mid
  else if x_f ≤ x_mid then x_f + δ
  else x_f - δ

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.itpTruncate`. -/
lemma itpTruncate_def (a b x_f κ₁ κ₂ : ℝ) :
    itpTruncate a b x_f κ₁ κ₂ =
      let x_mid := (a + b) / 2
      let δ := κ₁ * (b - a) ^ κ₂
      if |x_mid - x_f| ≤ δ then x_mid
      else if x_f ≤ x_mid then x_f + δ
      else x_f - δ := by rfl

/-- Zero truncation gain $\kappa_1 = 0$ leaves `x_f` unchanged. -/
@[simp, grind =]
lemma itpTruncate_zero_left (a b x_f κ₂ : ℝ) : itpTruncate a b x_f 0 κ₂ = x_f := by
  rw [itpTruncate_def]
  dsimp only
  rw [zero_mul]
  split_ifs with h1 h2
  · have heq : (a + b) / 2 - x_f = 0 := abs_nonpos_iff.mp h1
    linarith
  · ring
  · ring

/-- When $|(a + b)/2 - x_f| \le \kappa_1 (b - a)^{\kappa_2}$, truncation lands directly on the
midpoint $(a + b)/2$. -/
theorem itpTruncate_eq_midpoint {a b x_f κ₁ κ₂ : ℝ}
    (hδ : |(a + b) / 2 - x_f| ≤ κ₁ * (b - a) ^ κ₂) :
    itpTruncate a b x_f κ₁ κ₂ = (a + b) / 2 := by
  rw [itpTruncate_def]
  dsimp only
  simp only [hδ, ↓reduceIte]

/-- Applying `PaperLib.NumericalAnalysis.itpTruncate` to the midpoint returns the midpoint whenever
$a \le b$ and $0 \le \kappa_1$. -/
theorem itpTruncate_midpoint {a b κ₁ κ₂ : ℝ} (hab : a ≤ b) (hκ₁ : 0 ≤ κ₁) :
    itpTruncate a b ((a + b) / 2) κ₁ κ₂ = (a + b) / 2 := by
  apply itpTruncate_eq_midpoint
  rw [sub_self, abs_zero]
  exact mul_nonneg hκ₁ (Real.rpow_nonneg (sub_nonneg.mpr hab) κ₂)

/-- Exact distance from the truncated point to the midpoint:
$|x_{\mathrm{trunc}} - (a + b)/2| = \max(|x_f - (a + b)/2| - \kappa_1 (b - a)^{\kappa_2}, 0)$. -/
theorem itpTruncate_abs_sub_midpoint_eq (a b x_f κ₁ κ₂ : ℝ) :
    |itpTruncate a b x_f κ₁ κ₂ - (a + b) / 2| =
      max (|x_f - (a + b) / 2| - κ₁ * (b - a) ^ κ₂) 0 := by
  rw [itpTruncate_def]
  dsimp only
  set x_mid := (a + b) / 2
  set δ := κ₁ * (b - a) ^ κ₂
  split_ifs with h1 h2
  · rw [abs_sub_comm] at h1
    rw [sub_self, abs_zero, max_eq_right (sub_nonpos.mpr h1)]
  · have hlt : δ < |x_mid - x_f| := lt_of_not_ge h1
    have habs : |x_f - x_mid| = x_mid - x_f := by
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr h2)
    have hsub_pos : 0 < x_mid - x_f - δ := by
      rw [abs_sub_comm, habs] at hlt
      linarith
    calc
      |x_f + δ - x_mid| = |-(x_mid - x_f - δ)| := by ring_nf
      _ = x_mid - x_f - δ := by rw [abs_neg, abs_of_pos hsub_pos]
      _ = max (|x_f - x_mid| - δ) 0 := by
        rw [habs]
        exact (max_eq_left hsub_pos.le).symm
  · have hlt : δ < |x_mid - x_f| := lt_of_not_ge h1
    have hxm : x_mid < x_f := lt_of_not_ge h2
    have habs : |x_f - x_mid| = x_f - x_mid := abs_of_pos (sub_pos.mpr hxm)
    have hsub_pos : 0 < x_f - x_mid - δ := by
      rw [abs_sub_comm, habs] at hlt
      linarith
    calc
      |x_f - δ - x_mid| = |x_f - x_mid - δ| := by ring_nf
      _ = x_f - x_mid - δ := abs_of_pos hsub_pos
      _ = max (|x_f - x_mid| - δ) 0 := by
        rw [habs]
        exact (max_eq_left hsub_pos.le).symm

/-- Truncation never increases distance to the midpoint when $a \le b$ and $0 \le \kappa_1$. -/
theorem itpTruncate_abs_sub_midpoint_le {a b : ℝ} (hab : a ≤ b) (x_f : ℝ)
    {κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁) (κ₂ : ℝ) :
    |itpTruncate a b x_f κ₁ κ₂ - (a + b) / 2| ≤ |x_f - (a + b) / 2| := by
  rw [itpTruncate_abs_sub_midpoint_eq]
  have hδ : 0 ≤ κ₁ * (b - a) ^ κ₂ :=
    mul_nonneg hκ₁ (Real.rpow_nonneg (sub_nonneg.mpr hab) κ₂)
  exact max_le (by linarith) (abs_nonneg _)

/-- Truncation perturbation bound: when $a \le b$ and $0 \le \kappa_1$, the truncated point lies
within $\delta = \kappa_1 (b - a)^{\kappa_2}$ of `x_f`. -/
theorem itpTruncate_abs_sub_regulaFalsi_le {a b : ℝ} (hab : a ≤ b) (x_f : ℝ)
    {κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁) (κ₂ : ℝ) :
    |itpTruncate a b x_f κ₁ κ₂ - x_f| ≤ κ₁ * (b - a) ^ κ₂ := by
  have hδ : 0 ≤ κ₁ * (b - a) ^ κ₂ :=
    mul_nonneg hκ₁ (Real.rpow_nonneg (sub_nonneg.mpr hab) κ₂)
  rw [itpTruncate_def]
  dsimp only
  split_ifs with h1 h2
  · exact h1
  · simp [abs_of_nonneg hδ]
  · simp [abs_of_nonneg hδ]

/-- Closed interval preservation under truncation when $a \le b$ and $0 \le \kappa_1$. -/
theorem itpTruncate_mem_Icc {a b x_f : ℝ} (hab : a ≤ b) (hx : x_f ∈ Set.Icc a b)
    {κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁) (κ₂ : ℝ) :
    itpTruncate a b x_f κ₁ κ₂ ∈ Set.Icc a b := by
  have hmid : |x_f - (a + b) / 2| ≤ (b - a) / 2 :=
    abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hle := (itpTruncate_abs_sub_midpoint_le hab x_f hκ₁ κ₂).trans hmid
  rw [abs_le] at hle
  exact ⟨by linarith, by linarith⟩

/-- Open interval preservation under truncation when $a < b$ and $0 \le \kappa_1$. -/
theorem itpTruncate_mem_Ioo {a b x_f : ℝ} (hab : a < b) (hx : x_f ∈ Set.Ioo a b)
    {κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁) (κ₂ : ℝ) :
    itpTruncate a b x_f κ₁ κ₂ ∈ Set.Ioo a b := by
  have hmid : |x_f - (a + b) / 2| < (b - a) / 2 :=
    abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlt := (itpTruncate_abs_sub_midpoint_le hab.le x_f hκ₁ κ₂).trans_lt hmid
  rw [abs_lt] at hlt
  exact ⟨by linarith, by linarith⟩

end Truncation

section Projection

/-- ITP projection operator clamping `x_t` onto the minmax ball
$[(a + b)/2 - \max(r, 0),\, (a + b)/2 + \max(r, 0)]$. -/
noncomputable def itpProject (a b x_t r : ℝ) : ℝ :=
  let x_mid := (a + b) / 2
  let r_pos := max r 0
  max (x_mid - r_pos) (min (x_mid + r_pos) x_t)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.itpProject`. -/
lemma itpProject_def (a b x_t r : ℝ) :
    itpProject a b x_t r =
      let x_mid := (a + b) / 2
      let r_pos := max r 0
      max (x_mid - r_pos) (min (x_mid + r_pos) x_t) := by rfl

/-- When $|x_t - (a + b)/2| \le r$, projection leaves `x_t` unchanged. -/
theorem itpProject_of_abs_le {a b x_t r : ℝ} (h : |x_t - (a + b) / 2| ≤ r) :
    itpProject a b x_t r = x_t := by
  have hr : 0 ≤ r := (abs_nonneg _).trans h
  rw [abs_le] at h
  rw [itpProject_def]
  dsimp only
  rw [max_eq_left hr, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- When $r \le 0$, projection collapses to the midpoint $(a + b)/2$. -/
theorem itpProject_of_nonpos {a b x_t r : ℝ} (hr : r ≤ 0) :
    itpProject a b x_t r = (a + b) / 2 := by
  rw [itpProject_def]
  dsimp only
  rw [max_eq_right hr, sub_zero, add_zero]
  rcases le_total ((a + b) / 2) x_t with h | h
  · rw [min_eq_left h, max_self]
  · rw [min_eq_right h, max_eq_left h]

/-- Projection with radius $r = 0$ evaluates to the midpoint $(a + b) / 2$. -/
@[simp, grind =]
lemma itpProject_zero_right (a b x_t : ℝ) : itpProject a b x_t 0 = (a + b) / 2 :=
  itpProject_of_nonpos le_rfl

/-- Projecting the midpoint leaves the midpoint fixed for every radius $r \in \mathbb{R}$. -/
@[simp, grind =]
lemma itpProject_midpoint (a b r : ℝ) : itpProject a b ((a + b) / 2) r = (a + b) / 2 := by
  rcases le_total r 0 with hr | hr
  · exact itpProject_of_nonpos hr
  · exact itpProject_of_abs_le (by simpa using hr)

/-- Minmax radius bound: $|x_{\mathrm{proj}} - (a + b)/2| \le \max(r, 0)$. -/
theorem itpProject_abs_sub_midpoint_le (a b x_t r : ℝ) :
    |itpProject a b x_t r - (a + b) / 2| ≤ max r 0 := by
  rw [itpProject_def]
  dsimp only
  have hr : 0 ≤ max r 0 := le_max_right r 0
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : (a + b) / 2 - max r 0 ≤
        max ((a + b) / 2 - max r 0) (min ((a + b) / 2 + max r 0) x_t) :=
      le_max_left _ _
    linarith
  · have h1 : min ((a + b) / 2 + max r 0) x_t ≤ (a + b) / 2 + max r 0 := min_le_left _ _
    have h2 : (a + b) / 2 - max r 0 ≤ (a + b) / 2 + max r 0 := by linarith
    have h3 : max ((a + b) / 2 - max r 0) (min ((a + b) / 2 + max r 0) x_t) ≤
        (a + b) / 2 + max r 0 :=
      max_le h2 h1
    linarith

/-- Projection never increases distance to the midpoint:
$|x_{\mathrm{proj}} - (a + b)/2| \le |x_t - (a + b)/2|$. -/
theorem itpProject_abs_sub_midpoint_le_abs (a b x_t r : ℝ) :
    |itpProject a b x_t r - (a + b) / 2| ≤ |x_t - (a + b) / 2| := by
  rcases le_total (max r 0) |x_t - (a + b) / 2| with h | h
  · exact (itpProject_abs_sub_midpoint_le a b x_t r).trans h
  · rcases le_total r 0 with hr | hr
    · rw [itpProject_of_nonpos hr, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_left hr] at h
      rw [itpProject_of_abs_le h]

/-- Closed interval preservation under projection. -/
theorem itpProject_mem_Icc {a b x_t : ℝ} (hx : x_t ∈ Set.Icc a b) (r : ℝ) :
    itpProject a b x_t r ∈ Set.Icc a b := by
  have hmid : |x_t - (a + b) / 2| ≤ (b - a) / 2 :=
    abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hle := (itpProject_abs_sub_midpoint_le_abs a b x_t r).trans hmid
  rw [abs_le] at hle
  exact ⟨by linarith, by linarith⟩

/-- Open interval preservation under projection. -/
theorem itpProject_mem_Ioo {a b x_t : ℝ} (hx : x_t ∈ Set.Ioo a b) (r : ℝ) :
    itpProject a b x_t r ∈ Set.Ioo a b := by
  have hmid : |x_t - (a + b) / 2| < (b - a) / 2 :=
    abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlt := (itpProject_abs_sub_midpoint_le_abs a b x_t r).trans_lt hmid
  rw [abs_lt] at hlt
  exact ⟨by linarith, by linarith⟩

end Projection

section MinmaxParameters

/-- Bisection minmax step count $n_{1/2} = \lceil \ln((b - a)/\mu) / \ln 2 \rceil$ on $[a, b]$
for interval-width tolerance $\mu$. -/
noncomputable def itpMinmaxSteps (a b μ : ℝ) : ℕ :=
  Nat.ceil (Real.log ((b - a) / μ) / Real.log 2)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.itpMinmaxSteps`. -/
lemma itpMinmaxSteps_def (a b μ : ℝ) :
    itpMinmaxSteps a b μ = Nat.ceil (Real.log ((b - a) / μ) / Real.log 2) := by rfl

/-- Base-2 logarithm expression for `PaperLib.NumericalAnalysis.itpMinmaxSteps`. -/
theorem itpMinmaxSteps_eq_logb (a b μ : ℝ) :
    itpMinmaxSteps a b μ = Nat.ceil (Real.logb 2 ((b - a) / μ)) := by
  rw [itpMinmaxSteps_def, Real.log_div_log]

/-- When $a \le b$, $\mu > 0$, and $b - a \le \mu$, `PaperLib.NumericalAnalysis.itpMinmaxSteps`
equals $0$. -/
theorem itpMinmaxSteps_of_sub_le {a b μ : ℝ} (hab : a ≤ b) (hμ : 0 < μ) (h : b - a ≤ μ) :
    itpMinmaxSteps a b μ = 0 := by
  rw [itpMinmaxSteps_eq_logb]
  refine Nat.ceil_eq_zero.mpr ?_
  exact Real.logb_nonpos (by norm_num) (div_nonneg (sub_nonneg.mpr hab) hμ.le)
    ((div_le_one hμ).mpr h)

/-- Non-clamping strict upper bound for `PaperLib.NumericalAnalysis.itpMinmaxSteps`: when
$0 < \mu \le b - a$, $n_{1/2} < \log_2((b - a)/\mu) + 1$. -/
theorem itpMinmaxSteps_lt_logb_add_one {a b μ : ℝ} (hμ : 0 < μ) (hμb : μ ≤ b - a) :
    (itpMinmaxSteps a b μ : ℝ) < Real.logb 2 ((b - a) / μ) + 1 := by
  rw [itpMinmaxSteps_def, ← Real.log_div_log]
  exact natCeil_log_div_lt_add_one_real hμ hμb (by norm_num)

/-- Real power width bound from `PaperLib.NumericalAnalysis.itpMinmaxSteps`: if $a < b$, $0 < \mu$,
and $n_{1/2} \le n_{\max}$, then $b - a \le \mu 2^{n_{\max}}$. -/
theorem b_sub_a_le_of_itpMinmaxSteps_le {a b μ nMax : ℝ} (hab : a < b) (hμ : 0 < μ)
    (hn : (itpMinmaxSteps a b μ : ℝ) ≤ nMax) :
    b - a ≤ μ * (2 : ℝ) ^ nMax := by
  have hlog : Real.log ((b - a) / μ) / Real.log 2 ≤ nMax :=
    (Nat.le_ceil _).trans (by simpa [itpMinmaxSteps_def] using hn)
  have hdiv : (b - a) / (2 : ℝ) ^ nMax ≤ μ :=
    (div_rpow_le_iff_log_div_le hab hμ (by norm_num) nMax).mpr hlog
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) nMax)).mp hdiv

/-- Dynamic ITP projection radius at step $k$:
$r_k = (\mu / 2) 2^{n_{\max} - k} - (b - a) / 2$. -/
noncomputable def itpRadius (μ nMax : ℝ) (k : ℕ) (a b : ℝ) : ℝ :=
  (μ / 2) * (2 : ℝ) ^ (nMax - (k : ℝ)) - (b - a) / 2

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.itpRadius`. -/
lemma itpRadius_def (μ nMax : ℝ) (k : ℕ) (a b : ℝ) :
    itpRadius μ nMax k a b = (μ / 2) * (2 : ℝ) ^ (nMax - (k : ℝ)) - (b - a) / 2 := by rfl

/-- Specialization of `PaperLib.NumericalAnalysis.itpRadius` to midpoint tolerance $\varepsilon$
with interval-width tolerance $\mu = 2 \varepsilon$: $r_k = \varepsilon 2^{n_{\max} - k} - (b - a) /
2$. -/
theorem itpRadius_two_mul (ε nMax : ℝ) (k : ℕ) (a b : ℝ) :
    itpRadius (2 * ε) nMax k a b = ε * (2 : ℝ) ^ (nMax - (k : ℝ)) - (b - a) / 2 := by
  rw [itpRadius_def, mul_div_cancel_left₀ ε two_ne_zero]

/-- Nonnegativity of `PaperLib.NumericalAnalysis.itpRadius` is equivalent to
$b - a \le \mu 2^{n_{\max} - k}$. -/
theorem itpRadius_nonneg_iff (μ nMax : ℝ) (k : ℕ) (a b : ℝ) :
    0 ≤ itpRadius μ nMax k a b ↔ b - a ≤ μ * (2 : ℝ) ^ (nMax - (k : ℝ)) := by
  rw [itpRadius_def]
  constructor <;> intro h <;> linarith

end MinmaxParameters

section Iteration

/-- ITP query point $x_{\mathrm{ITP}}$ at iteration $k$ on $[a, b]$, obtained by composing
`PaperLib.NumericalAnalysis.itpRegulaFalsi`, `PaperLib.NumericalAnalysis.itpTruncate`, and
`PaperLib.NumericalAnalysis.itpProject` with radius `PaperLib.NumericalAnalysis.itpRadius`. -/
noncomputable def itpQueryPoint (f : ℝ → ℝ) (κ₁ κ₂ μ nMax : ℝ) (k : ℕ) (a b : ℝ) : ℝ :=
  itpProject a b (itpTruncate a b (itpRegulaFalsi f a b) κ₁ κ₂) (itpRadius μ nMax k a b)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.itpQueryPoint`. -/
lemma itpQueryPoint_def (f : ℝ → ℝ) (κ₁ κ₂ μ nMax : ℝ) (k : ℕ) (a b : ℝ) :
    itpQueryPoint f κ₁ κ₂ μ nMax k a b =
      itpProject a b (itpTruncate a b (itpRegulaFalsi f a b) κ₁ κ₂)
        (itpRadius μ nMax k a b) := by rfl

/-- On a degenerate interval $[a, a]$ with $0 \le \kappa_1$,
`PaperLib.NumericalAnalysis.itpQueryPoint` equals $a$. -/
theorem itpQueryPoint_self (f : ℝ → ℝ) {κ₁ : ℝ} (κ₂ μ nMax : ℝ) (k : ℕ) (a : ℝ)
    (hκ₁ : 0 ≤ κ₁) :
    itpQueryPoint f κ₁ κ₂ μ nMax k a a = a := by
  have haa : (a + a) / 2 = a := by ring
  have htrunc : itpTruncate a a a κ₁ κ₂ = a := by
    calc
      itpTruncate a a a κ₁ κ₂ = itpTruncate a a ((a + a) / 2) κ₁ κ₂ := by rw [haa]
      _ = (a + a) / 2 := itpTruncate_midpoint le_rfl hκ₁
      _ = a := haa
  rw [itpQueryPoint_def, itpRegulaFalsi_self, htrunc]
  calc
    itpProject a a a (itpRadius μ nMax k a a)
        = itpProject a a ((a + a) / 2) (itpRadius μ nMax k a a) := by rw [haa]
    _ = (a + a) / 2 := itpProject_midpoint a a _
    _ = a := haa

/-- Closed interval containment for `PaperLib.NumericalAnalysis.itpQueryPoint` when $a \le b$,
$f(a) f(b) \le 0$, and $0 \le \kappa_1$. -/
theorem itpQueryPoint_mem_Icc {f : ℝ → ℝ} {κ₁ : ℝ} (κ₂ μ nMax : ℝ) (k : ℕ) {a b : ℝ}
    (hab : a ≤ b) (hsign : f a * f b ≤ 0) (hκ₁ : 0 ≤ κ₁) :
    itpQueryPoint f κ₁ κ₂ μ nMax k a b ∈ Set.Icc a b :=
  itpProject_mem_Icc
    (itpTruncate_mem_Icc hab (itpRegulaFalsi_mem_Icc hab hsign) hκ₁ κ₂) _

/-- Open interval containment for `PaperLib.NumericalAnalysis.itpQueryPoint` when $a < b$,
$f(a) f(b) < 0$, and $0 \le \kappa_1$. -/
theorem itpQueryPoint_mem_Ioo {f : ℝ → ℝ} {κ₁ : ℝ} (κ₂ μ nMax : ℝ) (k : ℕ) {a b : ℝ}
    (hab : a < b) (hsign : f a * f b < 0) (hκ₁ : 0 ≤ κ₁) :
    itpQueryPoint f κ₁ κ₂ μ nMax k a b ∈ Set.Ioo a b :=
  itpProject_mem_Ioo
    (itpTruncate_mem_Ioo hab (itpRegulaFalsi_mem_Ioo hab hsign) hκ₁ κ₂) _

/-- Minmax midpoint-distance bound for `PaperLib.NumericalAnalysis.itpQueryPoint`:
$|x_{\mathrm{ITP}} - (a + b)/2| \le \max(r_k, 0)$. -/
theorem itpQueryPoint_abs_sub_midpoint_le (f : ℝ → ℝ) (κ₁ κ₂ μ nMax : ℝ) (k : ℕ) (a b : ℝ) :
    |itpQueryPoint f κ₁ κ₂ μ nMax k a b - (a + b) / 2| ≤ max (itpRadius μ nMax k a b) 0 :=
  itpProject_abs_sub_midpoint_le a b _ _

/-- Single ITP bracket update on `ab : ℝ × ℝ` at iteration $k$: returns `(x, x)` if $f(x) = 0$,
`(x, ab.2)` if $f(x) \ne 0$ and either $0 < f(a) f(x)$ or ($f(a) = 0$ and $f(x) f(b) \le 0$), and
`(ab.1, x)` otherwise, where $x$ is `PaperLib.NumericalAnalysis.itpQueryPoint`. -/
noncomputable def itpStep (f : ℝ → ℝ) (κ₁ κ₂ μ nMax : ℝ) (k : ℕ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let x := itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2
  if f x = 0 then (x, x)
  else if 0 < f ab.1 * f x ∨ (f ab.1 = 0 ∧ f x * f ab.2 ≤ 0) then (x, ab.2)
  else (ab.1, x)

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.itpStep`. -/
lemma itpStep_def (f : ℝ → ℝ) (κ₁ κ₂ μ nMax : ℝ) (k : ℕ) (ab : ℝ × ℝ) :
    itpStep f κ₁ κ₂ μ nMax k ab =
      let x := itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2
      if f x = 0 then (x, x)
      else if 0 < f ab.1 * f x ∨ (f ab.1 = 0 ∧ f x * f ab.2 ≤ 0) then (x, ab.2)
      else (ab.1, x) := by rfl

/-- Exact-root branch of `PaperLib.NumericalAnalysis.itpStep`: when $f(x) = 0$, the step collapses
to `(x, x)`. -/
theorem itpStep_of_eq_zero {f : ℝ → ℝ} (κ₁ κ₂ μ nMax : ℝ) (k : ℕ) (ab : ℝ × ℝ)
    (hx : f (itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2) = 0) :
    itpStep f κ₁ κ₂ μ nMax k ab =
      (itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2, itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2) := by
  rw [itpStep_def]
  dsimp only
  simp only [hx, ↓reduceIte]

/-- Right-subinterval selection of `PaperLib.NumericalAnalysis.itpStep` when $0 < f(a) f(x)$. -/
theorem itpStep_of_zero_lt {f : ℝ → ℝ} (κ₁ κ₂ μ nMax : ℝ) (k : ℕ) (ab : ℝ × ℝ)
    (hx : 0 < f ab.1 * f (itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2)) :
    itpStep f κ₁ κ₂ μ nMax k ab = (itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2, ab.2) := by
  have hne : f (itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hx
    exact (lt_irrefl 0) hx
  rw [itpStep_def]
  dsimp only
  simp only [hne, hx, true_or, ↓reduceIte]

/-- Left-subinterval selection of `PaperLib.NumericalAnalysis.itpStep` when $f(a) f(x) < 0$. -/
theorem itpStep_of_lt_zero {f : ℝ → ℝ} (κ₁ κ₂ μ nMax : ℝ) (k : ℕ) (ab : ℝ × ℝ)
    (hx : f ab.1 * f (itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2) < 0) :
    itpStep f κ₁ κ₂ μ nMax k ab = (ab.1, itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2) := by
  have hne : f (itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hx
    exact (lt_irrefl 0) hx
  have ha_ne : f ab.1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hx
    exact (lt_irrefl 0) hx
  rw [itpStep_def]
  dsimp only
  split_ifs with h0 hcond
  · exact absurd h0 hne
  · rcases hcond with hpos | ⟨ha0, _⟩
    · exact absurd hpos (not_lt_of_gt hx)
    · exact absurd ha0 ha_ne
  · rfl

/-- Right-subinterval selection of `PaperLib.NumericalAnalysis.itpStep` under strict sign change
$f(a) f(b) < 0$ and $f(x) f(b) < 0$. -/
theorem itpStep_of_lt_zero_lt {f : ℝ → ℝ} (κ₁ κ₂ μ nMax : ℝ) (k : ℕ) (ab : ℝ × ℝ)
    (hsign : f ab.1 * f ab.2 < 0)
    (hright : f (itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2) * f ab.2 < 0) :
    itpStep f κ₁ κ₂ μ nMax k ab = (itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2, ab.2) := by
  set x := itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2
  have hb_sq : 0 < f ab.2 ^ 2 := by
    refine sq_pos_of_ne_zero fun hb0 ↦ ?_
    rw [hb0, mul_zero] at hsign
    exact (lt_irrefl 0) hsign
  have hprod : 0 < (f ab.1 * f x) * f ab.2 ^ 2 := by
    have heq : (f ab.1 * f x) * f ab.2 ^ 2 = (f ab.1 * f ab.2) * (f x * f ab.2) := by ring
    rw [heq]
    exact mul_pos_of_neg_of_neg hsign hright
  exact itpStep_of_zero_lt κ₁ κ₂ μ nMax k ab (pos_of_mul_pos_left hprod hb_sq.le)

/-- Left-subinterval selection of `PaperLib.NumericalAnalysis.itpStep` under $f(a) f(x) \le 0$ and
$0 < f(x) f(b)$. -/
theorem itpStep_of_le_zero_lt {f : ℝ → ℝ} (κ₁ κ₂ μ nMax : ℝ) (k : ℕ) (ab : ℝ × ℝ)
    (hleft : f ab.1 * f (itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2) ≤ 0)
    (hright : 0 < f (itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2) * f ab.2) :
    itpStep f κ₁ κ₂ μ nMax k ab = (ab.1, itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2) := by
  have hx_ne : f (itpQueryPoint f κ₁ κ₂ μ nMax k ab.1 ab.2) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hright
    exact (lt_irrefl 0) hright
  rw [itpStep_def]
  dsimp only
  split_ifs with h0 hcond
  · exact absurd h0 hx_ne
  · rcases hcond with hpos | ⟨_, hle⟩
    · exact absurd hpos (not_lt_of_ge hleft)
    · exact absurd hle (not_le_of_gt hright)
  · rfl

/-- Iterative ITP bracket sequence $(a_k, b_k)_{k \in \mathbb{N}}$ starting from $(a, b)$. -/
noncomputable def itpBracket (f : ℝ → ℝ) (κ₁ κ₂ μ nMax a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | k + 1 => itpStep f κ₁ κ₂ μ nMax k (itpBracket f κ₁ κ₂ μ nMax a b k)

/-- Initial ITP bracket $(a_0, b_0) = (a, b)$. -/
@[simp, grind =]
lemma itpBracket_zero (f : ℝ → ℝ) (κ₁ κ₂ μ nMax a b : ℝ) :
    itpBracket f κ₁ κ₂ μ nMax a b 0 = (a, b) := by rfl

/-- Recursive step identity for `PaperLib.NumericalAnalysis.itpBracket`. -/
lemma itpBracket_succ (f : ℝ → ℝ) (κ₁ κ₂ μ nMax a b : ℝ) (k : ℕ) :
    itpBracket f κ₁ κ₂ μ nMax a b (k + 1) =
      itpStep f κ₁ κ₂ μ nMax k (itpBracket f κ₁ κ₂ μ nMax a b k) := by rfl

/-- Least step $k \in \mathbb{N}$ at which the ITP bracket width satisfies $b_k - a_k \le \mu$
(defaulting to $0$ if no such $k$ exists). -/
noncomputable def itpStopStep (f : ℝ → ℝ) (κ₁ κ₂ μ nMax a b : ℝ) : ℕ :=
  sInf {k : ℕ | (itpBracket f κ₁ κ₂ μ nMax a b k).2 - (itpBracket f κ₁ κ₂ μ nMax a b k).1 ≤ μ}

/-- Definitional unfolding of `PaperLib.NumericalAnalysis.itpStopStep`. -/
lemma itpStopStep_def (f : ℝ → ℝ) (κ₁ κ₂ μ nMax a b : ℝ) :
    itpStopStep f κ₁ κ₂ μ nMax a b =
      sInf {k : ℕ |
        (itpBracket f κ₁ κ₂ μ nMax a b k).2 - (itpBracket f κ₁ κ₂ μ nMax a b k).1 ≤ μ} := by rfl

end Iteration

section InvariantsAndBounds

/-- ITP bracket invariants: under $a \le b$, $f(a) f(b) \le 0$, and $0 \le \kappa_1$, every
iterate satisfies $a \le a_k \le b_k \le b$ and $f(a_k) f(b_k) \le 0$. -/
theorem itpBracket_invariants {f : ℝ → ℝ} {κ₁ : ℝ} (κ₂ μ nMax : ℝ) {a b : ℝ}
    (hab : a ≤ b) (hsign : f a * f b ≤ 0) (hκ₁ : 0 ≤ κ₁) (k : ℕ) :
    a ≤ (itpBracket f κ₁ κ₂ μ nMax a b k).1 ∧
      (itpBracket f κ₁ κ₂ μ nMax a b k).1 ≤ (itpBracket f κ₁ κ₂ μ nMax a b k).2 ∧
      (itpBracket f κ₁ κ₂ μ nMax a b k).2 ≤ b ∧
      f (itpBracket f κ₁ κ₂ μ nMax a b k).1 * f (itpBracket f κ₁ κ₂ μ nMax a b k).2 ≤ 0 := by
  induction k with
  | zero => exact ⟨le_rfl, hab, le_rfl, hsign⟩
  | succ k ih =>
    obtain ⟨ha_k, hab_k, hb_k, hsign_k⟩ := ih
    set u := (itpBracket f κ₁ κ₂ μ nMax a b k).1
    set v := (itpBracket f κ₁ κ₂ μ nMax a b k).2
    set x := itpQueryPoint f κ₁ κ₂ μ nMax k u v
    have hx_mem : x ∈ Set.Icc u v :=
      itpQueryPoint_mem_Icc κ₂ μ nMax k hab_k hsign_k hκ₁
    rw [itpBracket_succ, itpStep_def]
    dsimp only
    split_ifs with hfx hcond
    · refine ⟨ha_k.trans hx_mem.1, le_rfl, hx_mem.2.trans hb_k, ?_⟩
      rw [hfx, mul_zero]
    · refine ⟨ha_k.trans hx_mem.1, hx_mem.2, hb_k, ?_⟩
      rcases hcond with hpos | ⟨_, hle⟩
      · have hfu_sq : 0 < f u ^ 2 := by
          refine sq_pos_of_ne_zero fun hu0 ↦ ?_
          rw [hu0, zero_mul] at hpos
          exact (lt_irrefl 0) hpos
        have hprod : (f x * f v) * f u ^ 2 ≤ 0 := by
          have heq : (f x * f v) * f u ^ 2 = (f u * f x) * (f u * f v) := by ring
          rw [heq]
          exact mul_nonpos_of_nonneg_of_nonpos hpos.le hsign_k
        exact nonpos_of_mul_nonpos_left hprod hfu_sq
      · exact hle
    · refine ⟨ha_k, hx_mem.1, hx_mem.2.trans hb_k, ?_⟩
      push Not at hcond
      exact hcond.1

/-- Nestedness of ITP brackets: when $a \le b$, $f(a) f(b) \le 0$, and $0 \le \kappa_1$,
$[a_{k+1}, b_{k+1}] \subseteq [a_k, b_k]$ for all $k \in \mathbb{N}$. -/
theorem itpBracket_nested {f : ℝ → ℝ} {κ₁ : ℝ} (κ₂ μ nMax : ℝ) {a b : ℝ}
    (hab : a ≤ b) (hsign : f a * f b ≤ 0) (hκ₁ : 0 ≤ κ₁) (k : ℕ) :
    (itpBracket f κ₁ κ₂ μ nMax a b k).1 ≤ (itpBracket f κ₁ κ₂ μ nMax a b (k + 1)).1 ∧
      (itpBracket f κ₁ κ₂ μ nMax a b (k + 1)).2 ≤ (itpBracket f κ₁ κ₂ μ nMax a b k).2 := by
  obtain ⟨_, hab_k, _, hsign_k⟩ := itpBracket_invariants κ₂ μ nMax hab hsign hκ₁ k
  set u := (itpBracket f κ₁ κ₂ μ nMax a b k).1
  set v := (itpBracket f κ₁ κ₂ μ nMax a b k).2
  set x := itpQueryPoint f κ₁ κ₂ μ nMax k u v
  have hx_mem : x ∈ Set.Icc u v :=
    itpQueryPoint_mem_Icc κ₂ μ nMax k hab_k hsign_k hκ₁
  rw [itpBracket_succ, itpStep_def]
  dsimp only
  split_ifs
  · exact ⟨hx_mem.1, hx_mem.2⟩
  · exact ⟨hx_mem.1, le_rfl⟩
  · exact ⟨le_rfl, hx_mem.2⟩

/-- Strict sign-change or exact-root preservation: when $a < b$, $f(a) f(b) < 0$, and
$0 \le \kappa_1$, every ITP iterate either preserves $a_k < b_k$ and $f(a_k) f(b_k) < 0$ or has
collapsed to an exact root $a_k = b_k$ with $f(a_k) = 0$. -/
theorem itpBracket_strict_sign_or_root {f : ℝ → ℝ} {κ₁ : ℝ} (κ₂ μ nMax : ℝ) {a b : ℝ}
    (hab : a < b) (hsign : f a * f b < 0) (hκ₁ : 0 ≤ κ₁) (k : ℕ) :
    let ab := itpBracket f κ₁ κ₂ μ nMax a b k
    (ab.1 < ab.2 ∧ f ab.1 * f ab.2 < 0) ∨ (ab.1 = ab.2 ∧ f ab.1 = 0) := by
  induction k with
  | zero => exact Or.inl ⟨hab, hsign⟩
  | succ k ih =>
    set u := (itpBracket f κ₁ κ₂ μ nMax a b k).1
    set v := (itpBracket f κ₁ κ₂ μ nMax a b k).2
    rw [itpBracket_succ]
    rcases ih with ⟨huv, hsign_k⟩ | ⟨huv_eq, hfu0⟩
    · set x := itpQueryPoint f κ₁ κ₂ μ nMax k u v
      have hx_mem : x ∈ Set.Ioo u v :=
        itpQueryPoint_mem_Ioo κ₂ μ nMax k huv hsign_k hκ₁
      by_cases hfx : f x = 0
      · rw [itpStep_of_eq_zero κ₁ κ₂ μ nMax k (u, v) hfx]
        exact Or.inr ⟨rfl, hfx⟩
      · have hfu_ne : f u ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hsign_k
          exact (lt_irrefl 0) hsign_k
        rcases lt_or_gt_of_ne (mul_ne_zero hfu_ne hfx) with hlt | hgt
        · rw [itpStep_of_lt_zero κ₁ κ₂ μ nMax k (u, v) hlt]
          exact Or.inl ⟨hx_mem.1, hlt⟩
        · rw [itpStep_of_zero_lt κ₁ κ₂ μ nMax k (u, v) hgt]
          have hfu_sq : 0 < f u ^ 2 := sq_pos_of_ne_zero hfu_ne
          have hprod : (f x * f v) * f u ^ 2 < 0 := by
            have heq : (f x * f v) * f u ^ 2 = (f u * f x) * (f u * f v) := by ring
            rw [heq]
            exact mul_neg_of_pos_of_neg hgt hsign_k
          exact Or.inl ⟨hx_mem.2, neg_of_mul_neg_left hprod hfu_sq.le⟩
    · have huv_eq' : u = v := huv_eq
      have hx_eq : itpQueryPoint f κ₁ κ₂ μ nMax k u v = u := by
        rw [← huv_eq']
        exact itpQueryPoint_self f κ₂ μ nMax k u hκ₁
      have hfx0 : f (itpQueryPoint f κ₁ κ₂ μ nMax k u v) = 0 := by
        rw [hx_eq]
        exact hfu0
      rw [itpStep_of_eq_zero κ₁ κ₂ μ nMax k (u, v) hfx0, hx_eq]
      exact Or.inr ⟨rfl, hfu0⟩

/-- Exponential minmax width decay: whenever $\mu > 0$ and $b - a \le \mu 2^{n_{\max}}$, every
ITP bracket satisfies $0 \le r_k$ and $b_k - a_k \le \mu 2^{n_{\max} - k}$ (for all
$\kappa_1, \kappa_2 \in \mathbb{R}$). -/
theorem itpBracket_width_le_rpow (f : ℝ → ℝ) (κ₁ κ₂ : ℝ) {μ nMax a b : ℝ}
    (hμ : 0 < μ) (hnMax : b - a ≤ μ * (2 : ℝ) ^ nMax) (k : ℕ) :
    0 ≤ itpRadius μ nMax k (itpBracket f κ₁ κ₂ μ nMax a b k).1
        (itpBracket f κ₁ κ₂ μ nMax a b k).2 ∧
      (itpBracket f κ₁ κ₂ μ nMax a b k).2 - (itpBracket f κ₁ κ₂ μ nMax a b k).1 ≤
        μ * (2 : ℝ) ^ (nMax - (k : ℝ)) := by
  have hwidth : ∀ j : ℕ,
      (itpBracket f κ₁ κ₂ μ nMax a b j).2 - (itpBracket f κ₁ κ₂ μ nMax a b j).1 ≤
        μ * (2 : ℝ) ^ (nMax - (j : ℝ)) := by
    intro j
    induction j with
    | zero => simpa using hnMax
    | succ j ih =>
      set u := (itpBracket f κ₁ κ₂ μ nMax a b j).1
      set v := (itpBracket f κ₁ κ₂ μ nMax a b j).2
      set x := itpQueryPoint f κ₁ κ₂ μ nMax j u v
      have hr : 0 ≤ itpRadius μ nMax j u v := (itpRadius_nonneg_iff μ nMax j u v).mpr ih
      have hx_dist : |x - (u + v) / 2| ≤ itpRadius μ nMax j u v := by
        simpa [max_eq_left hr] using
          itpQueryPoint_abs_sub_midpoint_le f κ₁ κ₂ μ nMax j u v
      rw [abs_le] at hx_dist
      have hhalf : (μ / 2) * (2 : ℝ) ^ (nMax - (j : ℝ)) =
          μ * (2 : ℝ) ^ (nMax - ((j + 1 : ℕ) : ℝ)) := by
        have hexp : nMax - ((j + 1 : ℕ) : ℝ) = (nMax - (j : ℝ)) + (-1 : ℝ) := by
          push_cast
          ring
        rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]
        ring
      have hr_eq : (v - u) / 2 + itpRadius μ nMax j u v =
          μ * (2 : ℝ) ^ (nMax - ((j + 1 : ℕ) : ℝ)) := by
        rw [← hhalf, itpRadius_def]
        ring
      rw [itpBracket_succ, itpStep_def]
      dsimp only
      split_ifs
      · rw [sub_self]
        exact mul_nonneg hμ.le (Real.rpow_nonneg (by norm_num) _)
      · linarith [hx_dist.1, hr_eq]
      · linarith [hx_dist.2, hr_eq]
  exact ⟨(itpRadius_nonneg_iff μ nMax k _ _).mpr (hwidth k), hwidth k⟩

/-- Worst-case minmax termination bound: for $a < b$, $0 < \mu$, and slack $0 \le n_0$, setting
$n_{1/2} = \mathrm{itpMinmaxSteps}\;a\;b\;\mu$, $n_{\max} = n_{1/2} + n_0$, and
$M = n_{1/2} + \lceil n_0 \rceil$ guarantees $b_M - a_M \le \mu$ and
`itpStopStep f κ₁ κ₂ μ nMax a b ≤ M`. -/
theorem itpBracket_minmax_bound (f : ℝ → ℝ) (κ₁ κ₂ : ℝ) {μ n₀ a b : ℝ}
    (hab : a < b) (hμ : 0 < μ) (hn₀ : 0 ≤ n₀) :
    let n₁₂ := itpMinmaxSteps a b μ
    let nMax := (n₁₂ : ℝ) + n₀
    let M := n₁₂ + Nat.ceil n₀
    (itpBracket f κ₁ κ₂ μ nMax a b M).2 - (itpBracket f κ₁ κ₂ μ nMax a b M).1 ≤ μ ∧
      itpStopStep f κ₁ κ₂ μ nMax a b ≤ M := by
  intro n₁₂ nMax M
  have hn₁₂_le : (n₁₂ : ℝ) ≤ nMax := by linarith
  have hinit : b - a ≤ μ * (2 : ℝ) ^ nMax :=
    b_sub_a_le_of_itpMinmaxSteps_le hab hμ hn₁₂_le
  have hM_bound := (itpBracket_width_le_rpow f κ₁ κ₂ hμ hinit M).2
  have hexp_nonpos : nMax - (M : ℝ) ≤ 0 := by
    have hceil : n₀ ≤ (Nat.ceil n₀ : ℝ) := Nat.le_ceil n₀
    simp only [M, nMax, Nat.cast_add]
    linarith
  have hrpow_le : (2 : ℝ) ^ (nMax - (M : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp_nonpos
  have hwidth_le : (itpBracket f κ₁ κ₂ μ nMax a b M).2 -
      (itpBracket f κ₁ κ₂ μ nMax a b M).1 ≤ μ :=
    hM_bound.trans (by nlinarith)
  refine ⟨hwidth_le, ?_⟩
  rw [itpStopStep_def]
  exact Nat.sInf_le hwidth_le

/-- Exact zero-slack minmax termination ($n_0 = 0$): setting $n_{\max} = n_{1/2}$ guarantees
$b_{n_{1/2}} - a_{n_{1/2}} \le \mu$ and `itpStopStep f κ₁ κ₂ μ n₁₂ a b ≤ n₁₂`. -/
theorem itpBracket_minmax_bound_zero (f : ℝ → ℝ) (κ₁ κ₂ : ℝ) {μ a b : ℝ}
    (hab : a < b) (hμ : 0 < μ) :
    let n₁₂ := itpMinmaxSteps a b μ
    (itpBracket f κ₁ κ₂ μ (n₁₂ : ℝ) a b n₁₂).2 -
        (itpBracket f κ₁ κ₂ μ (n₁₂ : ℝ) a b n₁₂).1 ≤ μ ∧
      itpStopStep f κ₁ κ₂ μ (n₁₂ : ℝ) a b ≤ n₁₂ := by
  simpa using itpBracket_minmax_bound f κ₁ κ₂ hab hμ le_rfl

/-- At `PaperLib.NumericalAnalysis.itpStopStep`, the bracket width satisfies $b_k - a_k \le \mu$
whenever $a < b$, $0 < \mu$, and $0 \le n_0$. -/
theorem itpBracket_itpStopStep_width_le (f : ℝ → ℝ) (κ₁ κ₂ : ℝ) {μ n₀ a b : ℝ}
    (hab : a < b) (hμ : 0 < μ) (hn₀ : 0 ≤ n₀) :
    let nMax := (itpMinmaxSteps a b μ : ℝ) + n₀
    let k := itpStopStep f κ₁ κ₂ μ nMax a b
    (itpBracket f κ₁ κ₂ μ nMax a b k).2 - (itpBracket f κ₁ κ₂ μ nMax a b k).1 ≤ μ := by
  intro nMax k
  have hM := (itpBracket_minmax_bound f κ₁ κ₂ hab hμ hn₀).1
  change (itpBracket f κ₁ κ₂ μ nMax a b (sInf {j : ℕ |
      (itpBracket f κ₁ κ₂ μ nMax a b j).2 - (itpBracket f κ₁ κ₂ μ nMax a b j).1 ≤ μ})).2 -
    (itpBracket f κ₁ κ₂ μ nMax a b (sInf {j : ℕ |
      (itpBracket f κ₁ κ₂ μ nMax a b j).2 - (itpBracket f κ₁ κ₂ μ nMax a b j).1 ≤ μ})).1 ≤ μ
  exact Nat.sInf_mem (s := {j : ℕ |
    (itpBracket f κ₁ κ₂ μ nMax a b j).2 - (itpBracket f κ₁ κ₂ μ nMax a b j).1 ≤ μ})
    ⟨itpMinmaxSteps a b μ + Nat.ceil n₀, hM⟩

/-- Strict logarithmic bound on `PaperLib.NumericalAnalysis.itpStopStep` in the zero-slack case
($n_0 = 0$) when $0 < \mu \le b - a$ and $a < b$: `itpStopStep < log_2((b - a)/\mu) + 1`. -/
theorem itpStopStep_lt_logb_add_one_of_zero (f : ℝ → ℝ) (κ₁ κ₂ : ℝ) {μ a b : ℝ}
    (hab : a < b) (hμ : 0 < μ) (hμb : μ ≤ b - a) :
    (itpStopStep f κ₁ κ₂ μ (itpMinmaxSteps a b μ : ℝ) a b : ℝ) <
      Real.logb 2 ((b - a) / μ) + 1 := by
  have hle : (itpStopStep f κ₁ κ₂ μ (itpMinmaxSteps a b μ : ℝ) a b : ℝ) ≤
      (itpMinmaxSteps a b μ : ℝ) :=
    Nat.cast_le.mpr (itpBracket_minmax_bound_zero f κ₁ κ₂ hab hμ).2
  exact hle.trans_lt (itpMinmaxSteps_lt_logb_add_one hμ hμb)

/-- Intermediate-value root containment: if $f$ is continuous on $[a, b]$ with $a \le b$,
$f(a) f(b) \le 0$, and $0 \le \kappa_1$, then every ITP bracket $[a_k, b_k]$ contains a root
$p$ of $f$. -/
theorem exists_root_mem_itpBracket {f : ℝ → ℝ} {κ₁ : ℝ} (κ₂ μ nMax : ℝ) {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hab : a ≤ b) (hsign : f a * f b ≤ 0)
    (hκ₁ : 0 ≤ κ₁) (k : ℕ) :
    ∃ p ∈ Set.Icc (itpBracket f κ₁ κ₂ μ nMax a b k).1 (itpBracket f κ₁ κ₂ μ nMax a b k).2,
      f p = 0 := by
  obtain ⟨ha_k, hab_k, hb_k, hsign_k⟩ := itpBracket_invariants κ₂ μ nMax hab hsign hκ₁ k
  have hf_sub : ContinuousOn f
      (Set.Icc (itpBracket f κ₁ κ₂ μ nMax a b k).1 (itpBracket f κ₁ κ₂ μ nMax a b k).2) :=
    hf.mono (Set.Icc_subset_Icc ha_k hb_k)
  rcases mul_nonpos_iff.mp hsign_k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact intermediate_value_Icc' hab_k hf_sub ⟨h2, h1⟩
  · exact intermediate_value_Icc hab_k hf_sub ⟨h1, h2⟩

end InvariantsAndBounds

section Witnesses

private lemma sub_one_third_sign :
    (fun x : ℝ ↦ x - 1 / 3) 0 * (fun x : ℝ ↦ x - 1 / 3) 1 ≤ 0 := by
  norm_num

private lemma nat_div_two_pow_ne_one_third (n j : ℕ) :
    (n : ℝ) / (2 : ℝ) ^ j ≠ 1 / 3 := by
  intro heq
  have hpow : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have hmul : 3 * (n : ℝ) = (2 : ℝ) ^ j := by
    field_simp [hpow] at heq
    linarith
  have hnat : 3 * n = 2 ^ j := by exact_mod_cast hmul
  have hdvd : 3 ∣ 2 ^ j := ⟨n, hnat.symm⟩
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
  norm_num at h32

private lemma sub_one_third_dyadic (k : ℕ) :
    let ab := multisectionBracket (fun x : ℝ ↦ x - 1 / 3) 2 0 1 k
    ∃ n : ℕ, ab.1 = (n : ℝ) / (2 : ℝ) ^ k ∧ ab.2 = ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  induction k with
  | zero =>
    refine ⟨0, ?_, ?_⟩ <;> simp [multisectionBracket_zero]
  | succ k ih =>
    obtain ⟨n, ha_k, hb_k⟩ := ih
    have hsucc := multisectionBracket_two_succ (f := fun x : ℝ ↦ x - 1 / 3)
      (by norm_num : (0 : ℝ) ≤ 1) sub_one_third_sign k
    dsimp only at hsucc
    rw [hsucc]
    split_ifs
    · refine ⟨2 * n, ?_, ?_⟩
      · rw [ha_k, pow_succ]
        push_cast
        ring
      · rw [ha_k, hb_k, pow_succ]
        push_cast
        ring
    · refine ⟨2 * n + 1, ?_, ?_⟩
      · rw [ha_k, hb_k, pow_succ]
        push_cast
        ring
      · rw [hb_k, pow_succ]
        push_cast
        ring

private lemma itpMinmaxSteps_zero_one_two_neg_zpow (m : ℕ) :
    itpMinmaxSteps 0 1 ((2 : ℝ) ^ (-(m : ℤ))) = m := by
  rw [itpMinmaxSteps_eq_logb, sub_zero, one_div, zpow_neg, inv_inv, zpow_natCast,
    ← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num), Nat.ceil_natCast]

private lemma itpBracket_zero_slack_bisection_forall (κ₁ κ₂ : ℝ) (m k : ℕ) :
    let f : ℝ → ℝ := fun x ↦ x - 1 / 3
    let μ : ℝ := (2 : ℝ) ^ (-(m : ℤ))
    let nMax : ℝ := (itpMinmaxSteps 0 1 μ : ℝ) + 0
    itpBracket f κ₁ κ₂ μ nMax 0 1 k = multisectionBracket f 2 0 1 k ∧
      (itpBracket f κ₁ κ₂ μ nMax 0 1 k).2 - (itpBracket f κ₁ κ₂ μ nMax 0 1 k).1 =
        (2 : ℝ) ^ (-(k : ℤ)) := by
  intro f μ nMax
  have hnMax : nMax = (m : ℝ) := by
    simp only [nMax, μ, itpMinmaxSteps_zero_one_two_neg_zpow, add_zero]
  have hbis_len : ∀ j : ℕ,
      (multisectionBracket f 2 0 1 j).2 - (multisectionBracket f 2 0 1 j).1 =
        (2 : ℝ) ^ (-(j : ℤ)) := by
    intro j
    rw [multisectionBracket_length f (by norm_num : 0 < 2) 0 1 j, sub_zero, one_div, zpow_neg,
      zpow_natCast]
    norm_num
  have heq_all : ∀ j : ℕ, itpBracket f κ₁ κ₂ μ nMax 0 1 j = multisectionBracket f 2 0 1 j := by
    intro j
    induction j with
    | zero => simp [itpBracket_zero, multisectionBracket_zero]
    | succ j ih =>
      set ab := multisectionBracket f 2 0 1 j
      have hlen_j : ab.2 - ab.1 = (2 : ℝ) ^ (-(j : ℤ)) := hbis_len j
      have hrad : itpRadius μ nMax j ab.1 ab.2 = 0 := by
        rw [itpRadius_def, hnMax, hlen_j]
        have hm_eq : μ = (2 : ℝ) ^ (-(m : ℝ)) := by
          simp only [μ]
          rw [← Real.rpow_intCast]
          norm_cast
        have hj_eq : (2 : ℝ) ^ (-(j : ℤ)) = (2 : ℝ) ^ (-(j : ℝ)) := by
          rw [← Real.rpow_intCast]
          norm_cast
        have hpow : (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ ((m : ℝ) - (j : ℝ)) =
            (2 : ℝ) ^ (-(j : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring
        calc
          μ / 2 * (2 : ℝ) ^ ((m : ℝ) - (j : ℝ)) - (2 : ℝ) ^ (-(j : ℤ)) / 2
              = ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ ((m : ℝ) - (j : ℝ))) / 2 -
                  (2 : ℝ) ^ (-(j : ℝ)) / 2 := by
                rw [hm_eq, hj_eq]
                ring
          _ = 0 := by
                rw [hpow]
                ring
      have hx_eq : itpQueryPoint f κ₁ κ₂ μ nMax j ab.1 ab.2 = (ab.1 + ab.2) / 2 := by
        rw [itpQueryPoint_def, hrad, itpProject_zero_right]
      obtain ⟨n, ha_eq, hb_eq⟩ := sub_one_third_dyadic j
      have hmid_eq : (ab.1 + ab.2) / 2 = ((2 * n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (j + 1) := by
        rw [ha_eq, hb_eq, pow_succ]
        push_cast
        ring
      have hfa_ne : f ab.1 ≠ 0 := by
        intro h0
        apply nat_div_two_pow_ne_one_third n j
        rw [← ha_eq]
        exact sub_eq_zero.mp h0
      have hfb_ne : f ab.2 ≠ 0 := by
        intro h0
        apply nat_div_two_pow_ne_one_third (n + 1) j
        rw [← hb_eq]
        exact sub_eq_zero.mp h0
      have hfm_ne : f ((ab.1 + ab.2) / 2) ≠ 0 := by
        intro h0
        apply nat_div_two_pow_ne_one_third (2 * n + 1) (j + 1)
        rw [← hmid_eq]
        exact sub_eq_zero.mp h0
      have hinv := multisectionBracket_invariants (f := f) (by norm_num : 0 < 2)
        (by norm_num : (0 : ℝ) ≤ 1) sub_one_third_sign j
      have hsign_j : f ab.1 * f ab.2 < 0 :=
        lt_of_le_of_ne hinv.2.2.2 (mul_ne_zero hfa_ne hfb_ne)
      have hbis_succ := multisectionBracket_two_succ (f := f) (by norm_num : (0 : ℝ) ≤ 1)
        sub_one_third_sign j
      dsimp only at hbis_succ
      rw [itpBracket_succ, ih, hbis_succ]
      split_ifs with hleft
      · have hright_pos : 0 < f ((ab.1 + ab.2) / 2) * f ab.2 := by
          have hfa_sq : 0 < f ab.1 ^ 2 := sq_pos_of_ne_zero hfa_ne
          have hprod : 0 < (f ((ab.1 + ab.2) / 2) * f ab.2) * f ab.1 ^ 2 := by
            have heq : (f ((ab.1 + ab.2) / 2) * f ab.2) * f ab.1 ^ 2 =
                (f ab.1 * f ((ab.1 + ab.2) / 2)) * (f ab.1 * f ab.2) := by ring
            rw [heq]
            have hleft_lt : f ab.1 * f ((ab.1 + ab.2) / 2) < 0 :=
              lt_of_le_of_ne hleft (mul_ne_zero hfa_ne hfm_ne)
            exact mul_pos_of_neg_of_neg hleft_lt hsign_j
          exact pos_of_mul_pos_left hprod hfa_sq.le
        have hitp := itpStep_of_le_zero_lt (f := f) κ₁ κ₂ μ nMax j ab
          (by simpa [hx_eq] using hleft) (by simpa [hx_eq] using hright_pos)
        simpa [hx_eq] using hitp
      · have hleft_pos : 0 < f ab.1 * f ((ab.1 + ab.2) / 2) := lt_of_not_ge hleft
        have hitp := itpStep_of_zero_lt (f := f) κ₁ κ₂ μ nMax j ab
          (by simpa [hx_eq] using hleft_pos)
        simpa [hx_eq] using hitp
  exact ⟨heq_all k, by rw [heq_all k, hbis_len k]⟩

/-- One-step affine witness on $f(x) = x - 1/3$ over $[0, 1]$: with $\kappa_1 = 0$, any
$\kappa_2 \in \mathbb{R}$, any $\mu > 0$, and slack $n_0 = 2$, the ITP method hits the exact root
$(1/3, 1/3)$ in a single iteration and hence satisfies `itpStopStep ≤ 1`. -/
theorem itpBracket_linear_one_step (κ₂ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    let f : ℝ → ℝ := fun x ↦ x - 1 / 3
    let nMax : ℝ := (itpMinmaxSteps 0 1 μ : ℝ) + 2
    itpBracket f 0 κ₂ μ nMax 0 1 1 = (1 / 3, 1 / 3) ∧
      itpStopStep f 0 κ₂ μ nMax 0 1 ≤ 1 := by
  intro f nMax
  have hf_eq : f = fun t : ℝ ↦ 1 * t + (-1 / 3) := by
    funext t
    simp only [f]
    ring
  have hrf : itpRegulaFalsi f 0 1 = 1 / 3 := by
    rw [hf_eq, itpRegulaFalsi_affine (by norm_num) (by norm_num)]
    norm_num
  have htrunc : itpTruncate 0 1 (itpRegulaFalsi f 0 1) 0 κ₂ = 1 / 3 := by
    rw [hrf, itpTruncate_zero_left]
  have hmin : 1 - 0 ≤ μ * (2 : ℝ) ^ (itpMinmaxSteps 0 1 μ : ℝ) :=
    b_sub_a_le_of_itpMinmaxSteps_le (by norm_num : (0 : ℝ) < 1) hμ le_rfl
  have hrad : 3 / 2 ≤ itpRadius μ nMax 0 0 1 := by
    rw [itpRadius_def]
    have hexp : nMax - (0 : ℕ) = (itpMinmaxSteps 0 1 μ : ℝ) + 2 := by
      simp only [nMax, Nat.cast_zero, sub_zero]
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have h2sq : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [h2sq]
    linarith
  have hq : itpQueryPoint f 0 κ₂ μ nMax 0 0 1 = 1 / 3 := by
    rw [itpQueryPoint_def, htrunc]
    exact itpProject_of_abs_le (by norm_num; linarith)
  have hf_root : f (itpQueryPoint f 0 κ₂ μ nMax 0 0 1) = 0 := by
    rw [hq]
    norm_num [f]
  have hstep1 : itpBracket f 0 κ₂ μ nMax 0 1 1 = (1 / 3, 1 / 3) := by
    rw [itpBracket_succ, itpBracket_zero, itpStep_of_eq_zero 0 κ₂ μ nMax 0 (0, 1) hf_root, hq]
  refine ⟨hstep1, ?_⟩
  rw [itpStopStep_def]
  exact Nat.sInf_le (s := {k : ℕ |
    (itpBracket f 0 κ₂ μ nMax 0 1 k).2 - (itpBracket f 0 κ₂ μ nMax 0 1 k).1 ≤ μ})
    (by change (itpBracket f 0 κ₂ μ nMax 0 1 1).2 - (itpBracket f 0 κ₂ μ nMax 0 1 1).1 ≤ μ
        rw [hstep1]; linarith)

/-- Zero-slack bisection collapse witness on $f(x) = x - 1/3$ over $[0, 1]$: for every
$\kappa_1, \kappa_2 \in \mathbb{R}$ and $m \in \mathbb{N}$, taking $\mu = 2^{-m}$ and $n_0 = 0$
makes the ITP brackets coincide with classical $N = 2$ bisection for all $k \le m$, with exact
width $b_k - a_k = 2^{-k}$. -/
theorem itpBracket_zero_slack_bisection_eq (κ₁ κ₂ : ℝ) (m : ℕ) :
    let f : ℝ → ℝ := fun x ↦ x - 1 / 3
    let μ : ℝ := (2 : ℝ) ^ (-(m : ℤ))
    let nMax : ℝ := (itpMinmaxSteps 0 1 μ : ℝ) + 0
    ∀ k ≤ m,
      itpBracket f κ₁ κ₂ μ nMax 0 1 k = multisectionBracket f 2 0 1 k ∧
        (itpBracket f κ₁ κ₂ μ nMax 0 1 k).2 - (itpBracket f κ₁ κ₂ μ nMax 0 1 k).1 =
          (2 : ℝ) ^ (-(k : ℤ)) :=
  fun k _ ↦ itpBracket_zero_slack_bisection_forall κ₁ κ₂ m k

/-- Exact tightness of the zero-slack stopping time on $f(x) = x - 1/3$ over $[0, 1]$: for
$\mu = 2^{-m}$ and $n_0 = 0$, `PaperLib.NumericalAnalysis.itpStopStep` equals $m = n_{1/2}$ for all
$\kappa_1, \kappa_2 \in \mathbb{R}$. -/
theorem itpStopStep_zero_slack_bisection_eq (κ₁ κ₂ : ℝ) (m : ℕ) :
    let f : ℝ → ℝ := fun x ↦ x - 1 / 3
    let μ : ℝ := (2 : ℝ) ^ (-(m : ℤ))
    let nMax : ℝ := (itpMinmaxSteps 0 1 μ : ℝ) + 0
    itpStopStep f κ₁ κ₂ μ nMax 0 1 = m := by
  intro f μ nMax
  have hmem : (itpBracket f κ₁ κ₂ μ nMax 0 1 m).2 -
      (itpBracket f κ₁ κ₂ μ nMax 0 1 m).1 ≤ μ :=
    (itpBracket_zero_slack_bisection_eq κ₁ κ₂ m m le_rfl).2.le
  rw [itpStopStep_def]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨m, hmem⟩ fun k hk ↦ ?_)
  by_contra! hkm
  have hwidth := (itpBracket_zero_slack_bisection_eq κ₁ κ₂ m k hkm.le).2
  change (itpBracket f κ₁ κ₂ μ nMax 0 1 k).2 - (itpBracket f κ₁ κ₂ μ nMax 0 1 k).1 ≤ μ at hk
  rw [hwidth] at hk
  have hpow_lt : (2 : ℝ) ^ (-(m : ℤ)) < (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) hkm)
  linarith

end Witnesses

end PaperLib.NumericalAnalysis

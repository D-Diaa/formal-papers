/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Donoho--Jin Higher Criticism Statistic and Asymptotic Powerlessness

Reusable foundational theory for the Donoho--Jin Higher Criticism (HC) test statistic, its
standardized binomial weights and scores, exact monotonicity and log-scaling sensitivity bounds,
block/window formulations, and general asymptotic powerlessness and full-power criteria for
sequences of hypothesis tests.

## Main declarations

- `PaperLib.Statistics.hcWeight` and API (`hcWeight_def`, `hcWeight_nonneg`, `hcWeight_pos`,
  `hcWeight_one_sub`, `hcWeight_half`, `two_le_hcWeight`, `strictAntiOn_hcWeight`,
  `strictMonoOn_hcWeight`, `hcWeight_le_of_le_half`, `hcWeight_ratio_le`, `hcWeight_le_mul_rpow`,
  `hasDerivAt_hcWeight`, `measurable_hcWeight`).
- `PaperLib.Statistics.hcScore` and API (`hcScore_def`, `hcScore_eq_sub`, `hcScore_mono_left`,
  `hcScore_strictMono_left`, `strictAntiOn_hcScore`, `antitoneOn_hcScore`, `measurable_hcScore`,
  `hasDerivAt_hcScore`, `hasDerivAt_hcScore_exp_mul`, `hcScore_exp_mul_sub_ge`).
- `PaperLib.Statistics.hcCutoff`, `PaperLib.Statistics.hcIndexScore`,
  `PaperLib.Statistics.hcBlockMax`, `PaperLib.Statistics.hcStat` and API
  (`hcIndexScore_le_hcBlockMax`, `hcBlockMax_le_iff`, `hcIndexScore_le_hcStat`, `hcStat_le_iff`,
  `hcBlockMax_eq_sup'_partition`, `hcBlockMax_comp_perm`, `hcStat_comp_perm`,
  `measurable_hcIndexScore`, `measurable_hcBlockMax`, `measurable_hcStat`,
  `hcBlockMax_antitoneOn`, `hcStat_antitoneOn`).
- `PaperLib.Statistics.sampleEmpCdf`, `PaperLib.Statistics.sampleEmpCdf_eq_empiricalCdfOfFintype`,
  `PaperLib.Statistics.hcWindowStat`, `PaperLib.Statistics.hcWindowSup`,
  `PaperLib.Statistics.hcWindowStat_eq_hcWindowSup_of_mem_left`.
- `PaperLib.Statistics.IsAsymptoticallyPowerless`, `PaperLib.Statistics.IsAsymptoticallyPowerful`,
  `PaperLib.Statistics.isAsymptoticallyPowerless_comm`,
  `PaperLib.Statistics.not_isAsymptoticallyPowerless_of_isAsymptoticallyPowerful`,
  `PaperLib.Statistics.isAsymptoticallyPowerful_of_tendsto_zero`,
  `PaperLib.Statistics.isAsymptoticallyPowerful_iff_exists_tendsto_zero`,
  `PaperLib.Statistics.abs_typeI_add_typeII_sub_one_le_of_coupling`,
  `PaperLib.Statistics.isAsymptoticallyPowerless_of_coupling_and_antiConcentration`,
  `PaperLib.Statistics.isAsymptoticallyPowerless_of_coupling_and_iSup_antiConcentration`,
  `PaperLib.Statistics.isAsymptoticallyPowerless_of_coupling_and_uniform_antiConcentration`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Statistics

/-! ### Standardized binomial weight -/

section HCWeight

/-- Standardized binomial inverse standard-deviation weight $t \mapsto (t(1 - t))^{-1/2}$. -/
def hcWeight (t : ℝ) : ℝ := (Real.sqrt (t * (1 - t)))⁻¹

theorem hcWeight_def (t : ℝ) : hcWeight t = (Real.sqrt (t * (1 - t)))⁻¹ := by rfl

/-- `hcWeight t` is nonnegative for every $t \in \mathbb{R}$. -/
theorem hcWeight_nonneg (t : ℝ) : 0 ≤ hcWeight t := inv_nonneg.mpr (Real.sqrt_nonneg _)

/-- `hcWeight t` is strictly positive for every $t \in (0, 1)$. -/
theorem hcWeight_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < hcWeight t :=
  inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2)))

@[simp, grind =]
theorem hcWeight_one_sub (t : ℝ) : hcWeight (1 - t) = hcWeight t := by
  rw [hcWeight_def, hcWeight_def, sub_sub_cancel, mul_comm]

@[simp] theorem hcWeight_zero : hcWeight 0 = 0 := by simp [hcWeight_def]

@[simp] theorem hcWeight_one : hcWeight 1 = 0 := by simp [hcWeight_def]

/-- Exact midpoint evaluation `hcWeight (1 / 2) = 2`. -/
theorem hcWeight_half : hcWeight (1 / 2) = 2 := by
  rw [hcWeight_def, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]; norm_num

/-- Universal lower bound `2 ≤ hcWeight t` for every $t \in (0, 1)$. -/
theorem two_le_hcWeight {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 2 ≤ hcWeight t := by
  rw [hcWeight_def]
  have hpos : 0 < Real.sqrt (t * (1 - t)) := Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2))
  have hle : Real.sqrt (t * (1 - t)) ≤ 1 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [sq_nonneg (t - 1 / 2)]⟩
  linarith [inv_anti₀ hpos hle, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]

/-- `hcWeight` is strictly antitone on $(0, 1 / 2]$. -/
theorem strictAntiOn_hcWeight : StrictAntiOn hcWeight (Ioc (0 : ℝ) (1 / 2)) := by
  intro s hs t ht hst
  rw [hcWeight_def, hcWeight_def]
  have hs_pos : 0 < s * (1 - s) := mul_pos hs.1 (by linarith [hs.2])
  have hlt : s * (1 - s) < t * (1 - t) := by
    nlinarith [sub_pos.mpr hst, show 0 < 1 - (t + s) by linarith [hs.2, ht.2]]
  exact inv_strictAnti₀ (Real.sqrt_pos.mpr hs_pos) (Real.sqrt_lt_sqrt hs_pos.le hlt)

/-- `hcWeight` is strictly monotone on $[1 / 2, 1)$. -/
theorem strictMonoOn_hcWeight : StrictMonoOn hcWeight (Ico (1 / 2 : ℝ) 1) := by
  intro s hs t ht hst
  rw [← hcWeight_one_sub s, ← hcWeight_one_sub t]
  exact strictAntiOn_hcWeight ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
    ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩ (sub_lt_sub_left hst 1)

/-- Pointwise antitonicity of `hcWeight` on $(0, 1 / 2]$. -/
theorem hcWeight_le_of_le_half {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 1 / 2) :
    hcWeight t ≤ hcWeight s :=
  strictAntiOn_hcWeight.antitoneOn ⟨hs, hst.trans ht⟩ ⟨hs.trans_le hst, ht⟩ hst

/-- Ratio bound: for $0 < s \le t < 1$, `hcWeight s / hcWeight t ≤ Real.sqrt (t / s)`. -/
theorem hcWeight_ratio_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    hcWeight s / hcWeight t ≤ Real.sqrt (t / s) := by
  have ht0 : 0 < t := hs.trans_le hst
  have h1s : 0 < 1 - s := by linarith
  rw [hcWeight_def, hcWeight_def, inv_div_inv,
    ← Real.sqrt_div (mul_nonneg ht0.le (sub_pos.mpr ht).le)]
  refine Real.sqrt_le_sqrt ?_
  rw [show (t * (1 - t)) / (s * (1 - s)) = (t / s) * ((1 - t) / (1 - s)) by field_simp]
  exact mul_le_of_le_one_right (div_nonneg ht0.le hs.le) ((div_le_one h1s).mpr (by linarith))

/-- Power-law bound away from $1$: for $0 < t \le t_1 < 1$,
`hcWeight t ≤ (Real.sqrt (1 - t₁))⁻¹ * t ^ (-(1 / 2 : ℝ))`. -/
theorem hcWeight_le_mul_rpow {t t₁ : ℝ} (ht : 0 < t) (htt₁ : t ≤ t₁) (ht₁ : t₁ < 1) :
    hcWeight t ≤ (Real.sqrt (1 - t₁))⁻¹ * t ^ (-(1 / 2 : ℝ)) := by
  rw [hcWeight_def, Real.sqrt_mul ht.le, mul_inv, mul_comm, Real.rpow_neg ht.le,
    ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right
    (inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr ht₁)) (Real.sqrt_le_sqrt (by linarith)))
    (inv_nonneg.mpr (Real.sqrt_nonneg t))

/-- Exact derivative of `hcWeight` on $(0, 1)$: $w'(t) = \frac{2t - 1}{2 t (1 - t)} w(t)$. -/
theorem hasDerivAt_hcWeight {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt hcWeight ((2 * t - 1) / (2 * t * (1 - t)) * hcWeight t) t := by
  have hprod : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hsqrt_pos : 0 < Real.sqrt (t * (1 - t)) := Real.sqrt_pos.mpr hprod
  have hu : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * t) t :=
    ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub (1 : ℝ))).congr_deriv (by dsimp; ring)
  refine ((hu.sqrt hprod.ne').inv hsqrt_pos.ne').congr_deriv ?_
  rw [hcWeight_def]
  field_simp [ht.1.ne', (sub_pos.mpr ht.2).ne', hsqrt_pos.ne']
  rw [Real.sq_sqrt hprod.le]; ring

/-- `hcWeight` is Borel measurable on $\mathbb{R}$. -/
@[fun_prop]
theorem measurable_hcWeight : Measurable hcWeight :=
  (Real.continuous_sqrt.measurable.comp
    (measurable_id.mul (measurable_const.sub measurable_id))).inv

end HCWeight

/-! ### Standardized score, monotonicity, and log-scaling sensitivity -/

section HCScore

/-- Standardized higher criticism score $\sqrt{n}(c - t) / \sqrt{t(1 - t)}$. -/
def hcScore (n : ℕ) (c t : ℝ) : ℝ := Real.sqrt n * (c - t) * hcWeight t

theorem hcScore_def (n : ℕ) (c t : ℝ) :
    hcScore n c t = Real.sqrt n * (c - t) * hcWeight t := by rfl

@[simp] theorem hcScore_zero (c t : ℝ) : hcScore 0 c t = 0 := by simp [hcScore_def]

@[simp] theorem hcScore_self (n : ℕ) (t : ℝ) : hcScore n t t = 0 := by simp [hcScore_def]

/-- Exact decomposition of `hcScore n c t` for $t \in (0, 1)$ via square-root odds ratios. -/
theorem hcScore_eq_sub {n : ℕ} {c t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    hcScore n c t =
      Real.sqrt n * (c * Real.sqrt ((1 - t) / t) - (1 - c) * Real.sqrt (t / (1 - t))) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [hcScore_def, hcWeight_def, Real.sqrt_mul ht.1.le, Real.sqrt_div h1t.le, Real.sqrt_div ht.1.le]
  field_simp [(Real.sqrt_pos.mpr ht.1).ne', (Real.sqrt_pos.mpr h1t).ne']
  rw [Real.sq_sqrt ht.1.le, Real.sq_sqrt h1t.le]; ring

/-- Monotonicity of `hcScore n c t` in the empirical proportion $c$. -/
theorem hcScore_mono_left (n : ℕ) (t : ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    hcScore n c₁ t ≤ hcScore n c₂ t := by
  rw [hcScore_def, hcScore_def]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hc t) (Real.sqrt_nonneg _)) (hcWeight_nonneg t)

/-- Strict monotonicity of `hcScore n c t` in $c$ when $1 \le n$ and $t \in (0, 1)$. -/
theorem hcScore_strictMono_left {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) :
    hcScore n c₁ t < hcScore n c₂ t := by
  rw [hcScore_def, hcScore_def]
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hc t) (Real.sqrt_pos.mpr (by exact_mod_cast hn)))
    (hcWeight_pos ht)

/-- For $1 \le n$ and $c \in [0, 1]$, `hcScore n c` is strictly antitone on $(0, 1)$. -/
theorem strictAntiOn_hcScore {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    StrictAntiOn (hcScore n c) (Ioo (0 : ℝ) 1) := by
  intro s hs t ht hst
  rw [hcScore_eq_sub hs, hcScore_eq_sub ht]
  refine mul_lt_mul_of_pos_left ?_ (Real.sqrt_pos.mpr (by exact_mod_cast hn))
  have h1 : (1 - t) / t < (1 - s) / s := by rw [div_lt_div_iff₀ ht.1 hs.1]; nlinarith
  have h2 : s / (1 - s) < t / (1 - t) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hs.2) (sub_pos.mpr ht.2)]; nlinarith
  have hsq1 := Real.sqrt_lt_sqrt (div_nonneg (sub_pos.mpr ht.2).le ht.1.le) h1
  have hsq2 := Real.sqrt_lt_sqrt (div_nonneg hs.1.le (sub_pos.mpr hs.2).le) h2
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · linarith
  · nlinarith [hc.2]

/-- For every $n \in \mathbb{N}$ and $c \in [0, 1]$, `hcScore n c` is antitone on $(0, 1)$. -/
theorem antitoneOn_hcScore (n : ℕ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    AntitoneOn (hcScore n c) (Ioo (0 : ℝ) 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro s _ t _ _; simp
  · exact (strictAntiOn_hcScore hn hc).antitoneOn

/-- For fixed $n \in \mathbb{N}$ and $c \in \mathbb{R}$, `hcScore n c` is Borel measurable. -/
@[fun_prop]
theorem measurable_hcScore (n : ℕ) (c : ℝ) : Measurable (hcScore n c) :=
  (measurable_const.mul (measurable_const.sub measurable_id)).mul measurable_hcWeight

/-- Exact derivative of `hcScore n c` at $t \in (0, 1)$. -/
theorem hasDerivAt_hcScore (n : ℕ) (c : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (hcScore n c)
      (-(Real.sqrt n * (c * (1 - t) + (1 - c) * t) / (2 * t * (1 - t)) * hcWeight t)) t := by
  have hf : HasDerivAt (fun x : ℝ ↦ Real.sqrt n * (c - x)) (Real.sqrt n * (-1)) t :=
    ((hasDerivAt_id t).const_sub c).const_mul (Real.sqrt n)
  refine (hf.mul (hasDerivAt_hcWeight ht)).congr_deriv ?_
  field_simp [ht.1.ne', (sub_pos.mpr ht.2).ne']; ring

/-- Exact derivative of $u \mapsto \mathrm{hcScore}(n, c, e^u w)$ whenever $e^z w \in (0, 1)$. -/
theorem hasDerivAt_hcScore_exp_mul (n : ℕ) (c w z : ℝ)
    (hzw : Real.exp z * w ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun u : ℝ ↦ hcScore n c (Real.exp u * w))
      (-(Real.sqrt n * (c * (1 - Real.exp z * w) + (1 - c) * (Real.exp z * w)) /
          (2 * (1 - Real.exp z * w)) * hcWeight (Real.exp z * w))) z := by
  refine ((hasDerivAt_hcScore n c hzw).comp z ((Real.hasDerivAt_exp z).mul_const w)).congr_deriv ?_
  field_simp [Real.exp_ne_zero z, right_ne_zero_of_mul hzw.1.ne', (sub_pos.mpr hzw.2).ne']

/-- Exact log-scaling sensitivity bound: for $n \in \mathbb{N}$, $c \in [0, 1]$, $w \in (0, 1)$,
and $z_1 \le z_2 \le 0$,
$\sqrt{n c (1 - c)} (z_2 - z_1) \le \mathrm{hcScore}(n, c, e^{z_1} w) -
\mathrm{hcScore}(n, c, e^{z_2} w)$. -/
theorem hcScore_exp_mul_sub_ge (n : ℕ) {c w z₁ z₂ : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) (hz₁₂ : z₁ ≤ z₂) (hz₂ : z₂ ≤ 0) :
    Real.sqrt ((n : ℝ) * c * (1 - c)) * (z₂ - z₁) ≤
      hcScore n c (Real.exp z₁ * w) - hcScore n c (Real.exp z₂ * w) := by
  rcases eq_or_lt_of_le hz₁₂ with rfl | hlt
  · simp
  let g : ℝ → ℝ := fun u ↦ hcScore n c (Real.exp u * w)
  let g' : ℝ → ℝ := fun u ↦
    -(Real.sqrt n * (c * (1 - Real.exp u * w) + (1 - c) * (Real.exp u * w)) /
        (2 * (1 - Real.exp u * w)) * hcWeight (Real.exp u * w))
  have hmem : ∀ u ∈ Icc z₁ z₂, Real.exp u * w ∈ Ioo (0 : ℝ) 1 := fun u hu ↦
    ⟨mul_pos (Real.exp_pos u) hw.1,
      (mul_le_of_le_one_left hw.1.le (Real.exp_le_one_iff.mpr (hu.2.trans hz₂))).trans_lt hw.2⟩
  have hderiv : ∀ u ∈ Icc z₁ z₂, HasDerivAt g (g' u) u :=
    fun u hu ↦ hasDerivAt_hcScore_exp_mul n c w u (hmem u hu)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ hderiv u (Ioo_subset_Icc_self hu))
  have hdiff_pos : 0 < z₂ - z₁ := sub_pos.mpr hlt
  change Real.sqrt ((n : ℝ) * c * (1 - c)) * (z₂ - z₁) ≤ g z₁ - g z₂
  rw [show g z₁ - g z₂ = (-g' ξ) * (z₂ - z₁) by linarith [(eq_div_iff hdiff_pos.ne').mp hslope]]
  refine mul_le_mul_of_nonneg_right ?_ hdiff_pos.le
  set t : ℝ := Real.exp ξ * w
  have ht : t ∈ Ioo (0 : ℝ) 1 := hmem ξ (Ioo_subset_Icc_self hξ)
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hsqrt_t : 0 < Real.sqrt (t * (1 - t)) := Real.sqrt_pos.mpr (mul_pos ht.1 h1t)
  have hc1c : 0 ≤ c * (1 - c) := mul_nonneg hc.1 (sub_nonneg.mpr hc.2)
  have hcore :
      Real.sqrt (c * (1 - c)) ≤ (c * (1 - t) + (1 - c) * t) / (2 * (1 - t)) * hcWeight t := by
    rw [hcWeight_def, ← div_eq_mul_inv, div_div, le_div_iff₀ (mul_pos (by linarith) hsqrt_t)]
    have ha : 0 ≤ c * (1 - t) := mul_nonneg hc.1 h1t.le
    have hb : 0 ≤ (1 - c) * t := mul_nonneg (sub_nonneg.mpr hc.2) ht.1.le
    have hamgm : 2 * Real.sqrt (c * (1 - t)) * Real.sqrt ((1 - c) * t) ≤
        c * (1 - t) + (1 - c) * t := by
      nlinarith [sq_nonneg (Real.sqrt (c * (1 - t)) - Real.sqrt ((1 - c) * t)),
        Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hprod_eq : Real.sqrt (c * (1 - c)) * Real.sqrt (t * (1 - t)) =
        Real.sqrt (c * (1 - t)) * Real.sqrt ((1 - c) * t) := by
      rw [← Real.sqrt_mul hc1c, ← Real.sqrt_mul ha]; congr 1; ring
    have hnn : 0 ≤ Real.sqrt (c * (1 - c)) * Real.sqrt (t * (1 - t)) :=
      mul_nonneg (Real.sqrt_nonneg _) hsqrt_t.le
    nlinarith [ht.1, hprod_eq, hamgm]
  rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg n), show -g' ξ =
    Real.sqrt n * ((c * (1 - t) + (1 - c) * t) / (2 * (1 - t)) * hcWeight t) by
      simp only [g', t, neg_neg]; ring]
  exact mul_le_mul_of_nonneg_left hcore (Real.sqrt_nonneg _)

end HCScore

/-! ### Donoho--Jin Higher Criticism statistic and block maxima -/

section HCStatistic

/-- Upper index cutoff $\min(n, \lfloor \gamma_0 n \rfloor)$ for the higher criticism statistic. -/
def hcCutoff (γ₀ : ℝ) (n : ℕ) : ℕ := min n (Nat.floor (γ₀ * n))

theorem hcCutoff_def (γ₀ : ℝ) (n : ℕ) : hcCutoff γ₀ n = min n (Nat.floor (γ₀ * n)) := by rfl

theorem hcCutoff_le (γ₀ : ℝ) (n : ℕ) : hcCutoff γ₀ n ≤ n := min_le_left _ _

theorem hcCutoff_le_floor (γ₀ : ℝ) (n : ℕ) : hcCutoff γ₀ n ≤ Nat.floor (γ₀ * n) := min_le_right _ _

@[simp] theorem hcCutoff_zero_left (n : ℕ) : hcCutoff 0 n = 0 := by simp [hcCutoff_def]

@[simp] theorem hcCutoff_zero_right (γ₀ : ℝ) : hcCutoff γ₀ 0 = 0 := by simp [hcCutoff_def]

/-- Whenever `γ₀ ≤ 1`, `hcCutoff γ₀ n = Nat.floor (γ₀ * n)`. -/
theorem hcCutoff_eq_floor {γ₀ : ℝ} (hγ : γ₀ ≤ 1) (n : ℕ) :
    hcCutoff γ₀ n = Nat.floor (γ₀ * n) := by
  rw [hcCutoff_def, min_eq_right]
  exact Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

/-- If `1 ≤ n` and `1 ≤ γ₀ * n`, then `0 < hcCutoff γ₀ n`. -/
theorem hcCutoff_pos {γ₀ : ℝ} {n : ℕ} (hn : 1 ≤ n) (h : 1 ≤ γ₀ * n) : 0 < hcCutoff γ₀ n :=
  lt_min hn (Nat.floor_pos.mpr h)

/-- Standardized higher criticism score at the $k$-th order statistic $x_{(k)}$ (0-indexed). -/
def hcIndexScore (n : ℕ) (k : Fin n) (x : Fin n → ℝ) : ℝ :=
  hcScore n (((k : ℕ) + 1 : ℝ) / n) (TauCeti.orderStatistic k x)

theorem hcIndexScore_def (n : ℕ) (k : Fin n) (x : Fin n → ℝ) :
    hcIndexScore n k x = hcScore n (((k : ℕ) + 1 : ℝ) / n) (TauCeti.orderStatistic k x) := by rfl

@[simp]
theorem hcIndexScore_comp_perm (n : ℕ) (k : Fin n) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hcIndexScore n k (x ∘ σ) = hcIndexScore n k x := by simp [hcIndexScore_def]

/-- `hcIndexScore n k` is Borel measurable on $\mathbb{R}^n$. -/
@[fun_prop]
theorem measurable_hcIndexScore (n : ℕ) (k : Fin n) : Measurable (hcIndexScore n k) :=
  (measurable_hcScore n _).comp (TauCeti.measurable_orderStatistic k)

private lemma orderStatistic_mono {n : ℕ} (k : Fin n) {x y : Fin n → ℝ} (hxy : x ≤ y) :
    TauCeti.orderStatistic k x ≤ TauCeti.orderStatistic k y := by
  rw [TauCeti.orderStatistic_le_iff]
  have hy : (k : ℕ) < (Finset.univ.filter fun i ↦ y i ≤ TauCeti.orderStatistic k y).card :=
    (TauCeti.orderStatistic_le_iff k y (TauCeti.orderStatistic k y)).mp le_rfl
  refine hy.trans_le (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (hxy i).trans hi

private lemma orderStatistic_mem_Ioo {n : ℕ} (k : Fin n) {x : Fin n → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1) :
    TauCeti.orderStatistic k x ∈ Ioo (0 : ℝ) 1 := by
  rw [TauCeti.orderStatistic_def]
  exact hx (Tuple.sort x k) (mem_univ _)

private lemma indexProp_mem_Icc {n : ℕ} (k : Fin n) :
    (((k : ℕ) + 1 : ℝ) / n) ∈ Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (Fin.pos k |>.ne')
  exact ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast Nat.succ_le_of_lt k.2)⟩

/-- Coordinatewise antitonicity of `hcIndexScore n k` on $(0, 1)^n$. -/
theorem hcIndexScore_antitoneOn (n : ℕ) (k : Fin n) :
    AntitoneOn (hcIndexScore n k) (Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [hcIndexScore_def, hcIndexScore_def]
  exact antitoneOn_hcScore n (indexProp_mem_Icc k)
    (orderStatistic_mem_Ioo k hx) (orderStatistic_mem_Ioo k hy) (orderStatistic_mono k hxy)

/-- Maximum of `hcIndexScore n k x` over $[a, b) \cap \{0, \dots, n - 1\}$, defaulting to $0$
when the index block is empty. -/
def hcBlockMax (n a b : ℕ) (x : Fin n → ℝ) : ℝ :=
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦ a ≤ k.1 ∧ k.1 < b
  if hS : S.Nonempty then S.sup' hS (fun k ↦ hcIndexScore n k x) else 0

theorem hcBlockMax_def (n a b : ℕ) (x : Fin n → ℝ) :
    hcBlockMax n a b x =
      if hS : (Finset.univ.filter fun k : Fin n ↦ a ≤ k.1 ∧ k.1 < b).Nonempty then
        (Finset.univ.filter fun k : Fin n ↦ a ≤ k.1 ∧ k.1 < b).sup' hS
          (fun k ↦ hcIndexScore n k x)
      else 0 := by rfl

private lemma hcBlockFinset_nonempty_iff (n a b : ℕ) :
    (Finset.univ.filter fun k : Fin n ↦ a ≤ k.1 ∧ k.1 < b).Nonempty ↔ a < min n b := by
  constructor
  · rintro ⟨k, hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact lt_min (hk.1.trans_lt k.2) (hk.1.trans_lt hk.2)
  · intro h
    exact ⟨⟨a, (lt_min_iff.mp h).1⟩, by simp [(lt_min_iff.mp h).2]⟩

@[simp]
theorem hcBlockMax_eq_zero_of_ge {n a b : ℕ} (h : min n b ≤ a) (x : Fin n → ℝ) :
    hcBlockMax n a b x = 0 := by
  rw [hcBlockMax_def, dite_eq_right ((hcBlockFinset_nonempty_iff n a b).not.mpr (not_lt.mpr h))]

/-- Every index score in the block $[a, b)$ is bounded above by `hcBlockMax n a b x`. -/
theorem hcIndexScore_le_hcBlockMax {n a b : ℕ} {k : Fin n} (ha : a ≤ k.1) (hb : k.1 < b)
    (x : Fin n → ℝ) : hcIndexScore n k x ≤ hcBlockMax n a b x := by
  have hk : k ∈ Finset.univ.filter fun j : Fin n ↦ a ≤ j.1 ∧ j.1 < b := by simp [ha, hb]
  rw [hcBlockMax_def, dite_eq_left ⟨k, hk⟩]
  exact Finset.le_sup' (fun j ↦ hcIndexScore n j x) hk

/-- Least-upper-bound characterization of `hcBlockMax n a b x` for `a < min n b`. -/
theorem hcBlockMax_le_iff {n a b : ℕ} {x : Fin n → ℝ} {M : ℝ} (h : a < min n b) :
    hcBlockMax n a b x ≤ M ↔ ∀ k : Fin n, a ≤ k.1 → k.1 < b → hcIndexScore n k x ≤ M := by
  rw [hcBlockMax_def, dite_eq_left ((hcBlockFinset_nonempty_iff n a b).mpr h), Finset.sup'_le_iff]
  exact ⟨fun hle k ha hb ↦ hle k (by simp [ha, hb]),
    fun hle k hk ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                      exact hle k hk.1 hk.2⟩

/-- Partition decomposition of `hcBlockMax` over strictly increasing cutpoints `cut 0 < ... < cut m`
with `0 < m` and `cut m ≤ n`. -/
theorem hcBlockMax_eq_sup'_partition {n m : ℕ} (hm : 0 < m) (cut : ℕ → ℕ)
    (hmono : ∀ j < m, cut j < cut (j + 1)) (hcut_le : cut m ≤ n) (x : Fin n → ℝ) :
    hcBlockMax n (cut 0) (cut m) x =
      (Finset.range m).sup' (Finset.nonempty_range_iff.mpr hm.ne')
        fun j ↦ hcBlockMax n (cut j) (cut (j + 1)) x := by
  have hle_step : ∀ i j, i ≤ j → j ≤ m → cut i ≤ cut j := by
    intro i j hij hjm
    induction j with
    | zero => rw [Nat.eq_zero_of_le_zero hij]
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hjm)).trans
          (hmono j (Nat.succ_le_iff.mp hjm)).le
  have hlt_all : cut 0 < min n (cut m) :=
    lt_min ((hmono 0 hm).trans_le ((hle_step 1 m hm le_rfl).trans hcut_le))
      ((hmono 0 hm).trans_le (hle_step 1 m hm le_rfl))
  apply le_antisymm
  · rw [hcBlockMax_le_iff hlt_all]
    intro k hk0 hkm
    let T : Finset ℕ := (Finset.range m).filter fun j ↦ cut j ≤ k.1
    have h0T : 0 ∈ T := by simp [T, hm, hk0]
    let j : ℕ := T.max' ⟨0, h0T⟩
    have hjT : j ∈ T := Finset.max'_mem T ⟨0, h0T⟩
    have hjm : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hjT).1
    have hkj1 : k.1 < cut (j + 1) := by
      by_cases hsucc : j + 1 = m
      · rwa [hsucc]
      · by_contra hge
        have hle_max := Finset.le_max' T (j + 1)
          (by simp [T, show j + 1 < m by omega, not_lt.mp hge])
        omega
    exact (hcIndexScore_le_hcBlockMax (Finset.mem_filter.mp hjT).2 hkj1 x).trans
      (Finset.le_sup' (fun i ↦ hcBlockMax n (cut i) (cut (i + 1)) x) (Finset.mem_range.mpr hjm))
  · rw [Finset.sup'_le_iff]
    intro j hj
    have hjm : j < m := Finset.mem_range.mp hj
    have hsub_ne : cut j < min n (cut (j + 1)) :=
      lt_min ((hmono j hjm).trans_le ((hle_step (j + 1) m hjm le_rfl).trans hcut_le)) (hmono j hjm)
    rw [hcBlockMax_le_iff hsub_ne]
    intro k hk1 hk2
    exact hcIndexScore_le_hcBlockMax ((hle_step 0 j (Nat.zero_le j) hjm.le).trans hk1)
      (hk2.trans_le (hle_step (j + 1) m hjm le_rfl)) x

@[simp]
theorem hcBlockMax_comp_perm (n a b : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hcBlockMax n a b (x ∘ σ) = hcBlockMax n a b x := by simp [hcBlockMax_def]

/-- `hcBlockMax n a b` is Borel measurable on $\mathbb{R}^n$. -/
@[fun_prop]
theorem measurable_hcBlockMax (n a b : ℕ) : Measurable (hcBlockMax n a b) := by
  by_cases hS : (Finset.univ.filter fun k : Fin n ↦ a ≤ k.1 ∧ k.1 < b).Nonempty
  · rw [show hcBlockMax n a b =
        (Finset.univ.filter fun k : Fin n ↦ a ≤ k.1 ∧ k.1 < b).sup' hS (hcIndexScore n) from
      funext fun x ↦ by rw [hcBlockMax_def, dite_eq_left hS, Finset.sup'_apply]]
    exact Finset.measurable_sup' hS fun k _ ↦ measurable_hcIndexScore n k
  · rw [show hcBlockMax n a b = fun _ ↦ 0 from
      funext fun x ↦ by rw [hcBlockMax_def, dite_eq_right hS]]
    exact measurable_const

/-- Coordinatewise antitonicity of `hcBlockMax n a b` on $(0, 1)^n$. -/
theorem hcBlockMax_antitoneOn (n a b : ℕ) :
    AntitoneOn (hcBlockMax n a b) (Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  by_cases h : a < min n b
  · exact (hcBlockMax_le_iff h).mpr fun k ha hb ↦
      (hcIndexScore_antitoneOn n k hx hy hxy).trans (hcIndexScore_le_hcBlockMax ha hb x)
  · rw [hcBlockMax_eq_zero_of_ge (not_lt.mp h), hcBlockMax_eq_zero_of_ge (not_lt.mp h)]

/-- The Donoho--Jin Higher Criticism statistic $\mathrm{HC}_n^*(\gamma_0; x)$ at upper cutoff
fraction $\gamma_0$, taking the maximum standardized score over indices below `hcCutoff γ₀ n`. -/
def hcStat {n : ℕ} (γ₀ : ℝ) (x : Fin n → ℝ) : ℝ := hcBlockMax n 0 (hcCutoff γ₀ n) x

theorem hcStat_def {n : ℕ} (γ₀ : ℝ) (x : Fin n → ℝ) :
    hcStat γ₀ x = hcBlockMax n 0 (hcCutoff γ₀ n) x := by rfl

/-- Every index score below `hcCutoff γ₀ n` is bounded above by `hcStat γ₀ x`. -/
theorem hcIndexScore_le_hcStat {n : ℕ} {γ₀ : ℝ} {k : Fin n} (hk : k.1 < hcCutoff γ₀ n)
    (x : Fin n → ℝ) : hcIndexScore n k x ≤ hcStat γ₀ x :=
  hcIndexScore_le_hcBlockMax (Nat.zero_le _) hk x

/-- Least-upper-bound characterization of `hcStat γ₀ x` whenever `0 < hcCutoff γ₀ n`. -/
theorem hcStat_le_iff {n : ℕ} {γ₀ : ℝ} {x : Fin n → ℝ} {M : ℝ} (hpos : 0 < hcCutoff γ₀ n) :
    hcStat γ₀ x ≤ M ↔ ∀ k : Fin n, k.1 < hcCutoff γ₀ n → hcIndexScore n k x ≤ M := by
  rw [hcStat_def, hcBlockMax_le_iff (by rwa [min_eq_right (hcCutoff_le γ₀ n)])]
  exact ⟨fun h k hk ↦ h k (Nat.zero_le _) hk, fun h k _ hk ↦ h k hk⟩

@[simp]
theorem hcStat_comp_perm {n : ℕ} (γ₀ : ℝ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    hcStat γ₀ (x ∘ σ) = hcStat γ₀ x := hcBlockMax_comp_perm n 0 (hcCutoff γ₀ n) x σ

/-- `hcStat γ₀` is Borel measurable on $\mathbb{R}^n$. -/
@[fun_prop]
theorem measurable_hcStat (n : ℕ) (γ₀ : ℝ) : Measurable (hcStat (n := n) γ₀) :=
  measurable_hcBlockMax n 0 (hcCutoff γ₀ n)

/-- Coordinatewise antitonicity of `hcStat γ₀` on the open unit hypercube $(0, 1)^n$. -/
theorem hcStat_antitoneOn (n : ℕ) (γ₀ : ℝ) :
    AntitoneOn (hcStat (n := n) γ₀) (Set.univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1) :=
  hcBlockMax_antitoneOn n 0 (hcCutoff γ₀ n)

end HCStatistic

/-! ### Value-thresholded Higher Criticism windows -/

section HCWindow

/-- Finite-sample empirical CDF $\hat{F}_n(t) = n^{-1} \#\{i : x_i \le t\}$ on `Fin n → ℝ`. -/
def sampleEmpCdf {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ x i ≤ t).card : ℝ) / n

theorem sampleEmpCdf_def {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    sampleEmpCdf x t = ((Finset.univ.filter fun i ↦ x i ≤ t).card : ℝ) / n := by rfl

/-- Bridge to `ProbabilityTheory.empiricalCdfOfFintype` for nonempty sample sizes `[NeZero n]`. -/
theorem sampleEmpCdf_eq_empiricalCdfOfFintype {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) :
    sampleEmpCdf x t = ProbabilityTheory.empiricalCdfOfFintype x t := by
  rw [sampleEmpCdf_def, ProbabilityTheory.empiricalCdfOfFintype_apply, Fintype.card_fin,
    div_eq_inv_mul]
  congr 1
  rw [Finset.sum_congr rfl fun i _ ↦ (by by_cases hi : x i ≤ t <;> simp [hi] :
    (Iic t).indicator (1 : ℝ → ℝ) (x i) = if x i ≤ t then (1 : ℝ) else 0), Finset.sum_boole]

/-- `sampleEmpCdf x t` is nonnegative for all $x$ and $t$. -/
theorem sampleEmpCdf_nonneg {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : 0 ≤ sampleEmpCdf x t :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `sampleEmpCdf x t ≤ 1` for all $x$ and $t$. -/
theorem sampleEmpCdf_le_one {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : sampleEmpCdf x t ≤ 1 := by
  rw [sampleEmpCdf_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (div_le_one (by exact_mod_cast hn)).mpr
      (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n))

/-- `sampleEmpCdf x t ∈ [0, 1]` for all $x$ and $t$. -/
theorem sampleEmpCdf_mem_Icc {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    sampleEmpCdf x t ∈ Icc (0 : ℝ) 1 := ⟨sampleEmpCdf_nonneg x t, sampleEmpCdf_le_one x t⟩

/-- `sampleEmpCdf x` is monotone nondecreasing on $\mathbb{R}$. -/
theorem monotone_sampleEmpCdf {n : ℕ} (x : Fin n → ℝ) : Monotone (sampleEmpCdf x) := by
  intro _ _ hst
  rw [sampleEmpCdf_def, sampleEmpCdf_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact_mod_cast Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.trans hst

@[simp]
theorem sampleEmpCdf_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (t : ℝ) :
    sampleEmpCdf (x ∘ σ) t = sampleEmpCdf x t := by
  rw [sampleEmpCdf_def, sampleEmpCdf_def]; congr 2; exact Finset.card_equiv σ (by simp)

/-- For fixed threshold $t \in \mathbb{R}$, `x ↦ sampleEmpCdf x t` is Borel measurable. -/
@[fun_prop]
theorem measurable_sampleEmpCdf (n : ℕ) (t : ℝ) :
    Measurable (fun x : Fin n → ℝ ↦ sampleEmpCdf x t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show (fun x : Fin 0 → ℝ ↦ sampleEmpCdf x t) = fun _ ↦ 0 from
      funext fun _ ↦ by simp [sampleEmpCdf_def]]
    exact measurable_const
  · let : NeZero n := ⟨hn.ne'⟩
    rw [show (fun x : Fin n → ℝ ↦ sampleEmpCdf x t) =
        fun x ↦ ProbabilityTheory.empiricalCdfOfFintype x t from
      funext fun x ↦ sampleEmpCdf_eq_empiricalCdfOfFintype x t]
    exact ProbabilityTheory.measurable_empiricalCdfOfFintype_apply t

/-- If no sample value lies in $(s, t]$ with $s \le t$, then `sampleEmpCdf x t = sampleEmpCdf x s`.
-/
theorem sampleEmpCdf_eq_of_no_mem_Ioc {n : ℕ} {x : Fin n → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hno : ∀ i, x i ∉ Ioc s t) :
    sampleEmpCdf x t = sampleEmpCdf x s := by
  have hfilt : (Finset.univ.filter fun i ↦ x i ≤ t) = Finset.univ.filter fun i ↦ x i ≤ s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hit ↦ by by_contra his; exact hno i ⟨lt_of_not_ge his, hit⟩,
      fun his ↦ his.trans hst⟩
  rw [sampleEmpCdf_def, sampleEmpCdf_def, hfilt]

/-- Value-thresholded Higher Criticism statistic on $D \subseteq \mathbb{R}$, taking the supremum
of standardized empirical-CDF scores over observed sample values in $D$. -/
def hcWindowStat {n : ℕ} (x : Fin n → ℝ) (D : Set ℝ) : ℝ :=
  sSup ((fun t ↦ hcScore n (sampleEmpCdf x t) t) '' ({t | (∃ i, x i = t) ∧ t ∈ D}))

theorem hcWindowStat_def {n : ℕ} (x : Fin n → ℝ) (D : Set ℝ) :
    hcWindowStat x D =
      sSup ((fun t ↦ hcScore n (sampleEmpCdf x t) t) '' ({t | (∃ i, x i = t) ∧ t ∈ D})) := by rfl

/-- Continuum window Higher Criticism supremum over all thresholds $t \in D$. -/
def hcWindowSup {n : ℕ} (x : Fin n → ℝ) (D : Set ℝ) : ℝ :=
  sSup ((fun t ↦ hcScore n (sampleEmpCdf x t) t) '' D)

theorem hcWindowSup_def {n : ℕ} (x : Fin n → ℝ) (D : Set ℝ) :
    hcWindowSup x D = sSup ((fun t ↦ hcScore n (sampleEmpCdf x t) t) '' D) := by rfl

@[simp]
theorem hcWindowStat_comp_perm {n : ℕ} (x : Fin n → ℝ) (D : Set ℝ) (σ : Equiv.Perm (Fin n)) :
    hcWindowStat (x ∘ σ) D = hcWindowStat x D := by
  rw [hcWindowStat_def, hcWindowStat_def]
  have hset : {t | (∃ i, (x ∘ σ) i = t) ∧ t ∈ D} = {t | (∃ i, x i = t) ∧ t ∈ D} := by
    ext t
    simp only [mem_ofPred_eq, Function.comp_apply]
    exact and_congr_left' ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩
  simp only [hset, sampleEmpCdf_comp_perm]

@[simp]
theorem hcWindowSup_comp_perm {n : ℕ} (x : Fin n → ℝ) (D : Set ℝ) (σ : Equiv.Perm (Fin n)) :
    hcWindowSup (x ∘ σ) D = hcWindowSup x D := by
  simp only [hcWindowSup_def, sampleEmpCdf_comp_perm]

/-- If $D$ contains a sample point and the continuum window scores are bounded above, then
`hcWindowStat x D ≤ hcWindowSup x D`. -/
theorem hcWindowStat_le_hcWindowSup {n : ℕ} (x : Fin n → ℝ) {D : Set ℝ}
    (hne : ({t | (∃ i, x i = t) ∧ t ∈ D}).Nonempty)
    (hbdd : BddAbove ((fun t ↦ hcScore n (sampleEmpCdf x t) t) '' D)) :
    hcWindowStat x D ≤ hcWindowSup x D :=
  csSup_le_csSup hbdd (hne.image _) (image_mono fun _ ht ↦ ht.2)

/-- Exact equality between the observed-point window statistic and the continuum window supremum
on $[a, b] \subset (0, 1)$ whenever the left endpoint $a$ is attained by the sample. -/
theorem hcWindowStat_eq_hcWindowSup_of_mem_left {n : ℕ} {x : Fin n → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (ha_mem : ∃ i, x i = a) :
    hcWindowStat x (Icc a b) = hcWindowSup x (Icc a b) := by
  set f : ℝ → ℝ := fun t ↦ hcScore n (sampleEmpCdf x t) t
  set A : Set ℝ := {t | (∃ i, x i = t) ∧ t ∈ Icc a b}
  have hneA : A.Nonempty := ⟨a, ha_mem, le_rfl, hab⟩
  have hbddB : BddAbove (f '' Icc a b) := ⟨hcScore n 1 a, by
    rintro _ ⟨t, ht, rfl⟩
    exact (hcScore_mono_left n t (sampleEmpCdf_le_one x t)).trans
      (antitoneOn_hcScore n ⟨zero_le_one, le_rfl⟩ ⟨ha, hab.trans_lt hb⟩
        ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩ ht.1)⟩
  have hbddA : BddAbove (f '' A) := hbddB.mono (image_mono fun _ ht ↦ ht.2)
  apply le_antisymm (hcWindowStat_le_hcWindowSup x hneA hbddB)
  rw [hcWindowSup_def, hcWindowStat_def]
  refine csSup_le ((nonempty_Icc.mpr hab).image f) ?_
  rintro _ ⟨t, ht, rfl⟩
  classical
  let S : Finset ℝ := (Finset.univ.image x).filter fun s ↦ a ≤ s ∧ s ≤ t
  have haS : a ∈ S := by
    obtain ⟨i, hi⟩ := ha_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩, le_rfl, ht.1⟩
  let s : ℝ := S.max' ⟨a, haS⟩
  have hsS : s ∈ S := Finset.max'_mem S ⟨a, haS⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hsS).1
  have hs_bounds : a ≤ s ∧ s ≤ t := (Finset.mem_filter.mp hsS).2
  have hno : ∀ i, x i ∉ Ioc s t := fun i hi ↦
    not_lt.mpr (Finset.le_max' S (x i) (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
        hs_bounds.1.trans hi.1.le, hi.2⟩)) hi.1
  have hft_le : f t ≤ f s := by
    change hcScore n (sampleEmpCdf x t) t ≤ hcScore n (sampleEmpCdf x s) s
    rw [sampleEmpCdf_eq_of_no_mem_Ioc hs_bounds.2 hno]
    exact antitoneOn_hcScore n (sampleEmpCdf_mem_Icc x s)
      ⟨ha.trans_le hs_bounds.1, (hs_bounds.2.trans ht.2).trans_lt hb⟩
      ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩ hs_bounds.2
  exact hft_le.trans (le_csSup hbddA ⟨s, ⟨⟨i₀, hi₀⟩, hs_bounds.1, hs_bounds.2.trans ht.2⟩, rfl⟩)

end HCWindow

/-! ### Asymptotic powerlessness and full power of hypothesis tests -/

section AsymptoticPower

variable {Ω₀ Ω₁ : ℕ → Type*} [∀ n, MeasurableSpace (Ω₀ n)] [∀ n, MeasurableSpace (Ω₁ n)]

/-- A sequence of right-tailed test statistics `T₀ n` (under `P₀ n`) and `T₁ n` (under `P₁ n`) is
**asymptotically powerless** if `P₀(T₀ > h n) + P₁(T₁ ≤ h n) → 1` for every `h : ℕ → ℝ`. -/
def IsAsymptoticallyPowerless (P₀ : ∀ n, Measure (Ω₀ n)) (P₁ : ∀ n, Measure (Ω₁ n))
    (T₀ : ∀ n, Ω₀ n → ℝ) (T₁ : ∀ n, Ω₁ n → ℝ) : Prop :=
  ∀ h : ℕ → ℝ,
    Tendsto (fun n ↦ (P₀ n).real {ω | h n < T₀ n ω} + (P₁ n).real {ω | T₁ n ω ≤ h n})
      atTop (𝓝 1)

theorem isAsymptoticallyPowerless_def (P₀ : ∀ n, Measure (Ω₀ n)) (P₁ : ∀ n, Measure (Ω₁ n))
    (T₀ : ∀ n, Ω₀ n → ℝ) (T₁ : ∀ n, Ω₁ n → ℝ) :
    IsAsymptoticallyPowerless P₀ P₁ T₀ T₁ ↔
      ∀ h : ℕ → ℝ,
        Tendsto (fun n ↦ (P₀ n).real {ω | h n < T₀ n ω} + (P₁ n).real {ω | T₁ n ω ≤ h n})
          atTop (𝓝 1) := Iff.rfl

/-- A sequence of right-tailed test statistics `T₀ n` (under `P₀ n`) and `T₁ n` (under `P₁ n`) is
**asymptotically powerful** if `P₀(T₀ > h n) + P₁(T₁ ≤ h n) → 0` for some `h : ℕ → ℝ`. -/
def IsAsymptoticallyPowerful (P₀ : ∀ n, Measure (Ω₀ n)) (P₁ : ∀ n, Measure (Ω₁ n))
    (T₀ : ∀ n, Ω₀ n → ℝ) (T₁ : ∀ n, Ω₁ n → ℝ) : Prop :=
  ∃ h : ℕ → ℝ,
    Tendsto (fun n ↦ (P₀ n).real {ω | h n < T₀ n ω} + (P₁ n).real {ω | T₁ n ω ≤ h n})
      atTop (𝓝 0)

theorem isAsymptoticallyPowerful_def (P₀ : ∀ n, Measure (Ω₀ n)) (P₁ : ∀ n, Measure (Ω₁ n))
    (T₀ : ∀ n, Ω₀ n → ℝ) (T₁ : ∀ n, Ω₁ n → ℝ) :
    IsAsymptoticallyPowerful P₀ P₁ T₀ T₁ ↔
      ∃ h : ℕ → ℝ,
        Tendsto (fun n ↦ (P₀ n).real {ω | h n < T₀ n ω} + (P₁ n).real {ω | T₁ n ω ≤ h n})
          atTop (𝓝 0) := Iff.rfl

/-- An asymptotically powerful test sequence cannot be asymptotically powerless. -/
theorem not_isAsymptoticallyPowerless_of_isAsymptoticallyPowerful
    {P₀ : ∀ n, Measure (Ω₀ n)} {P₁ : ∀ n, Measure (Ω₁ n)}
    {T₀ : ∀ n, Ω₀ n → ℝ} {T₁ : ∀ n, Ω₁ n → ℝ} (hpow : IsAsymptoticallyPowerful P₀ P₁ T₀ T₁) :
    ¬ IsAsymptoticallyPowerless P₀ P₁ T₀ T₁ := fun hless ↦
  let ⟨h, hh⟩ := hpow; zero_ne_one (tendsto_nhds_unique hh (hless h))

/-- Sufficient criterion for asymptotic full power from vanishing Type I and Type II errors. -/
theorem isAsymptoticallyPowerful_of_tendsto_zero
    {P₀ : ∀ n, Measure (Ω₀ n)} {P₁ : ∀ n, Measure (Ω₁ n)}
    {T₀ : ∀ n, Ω₀ n → ℝ} {T₁ : ∀ n, Ω₁ n → ℝ} (h : ℕ → ℝ)
    (h₀ : Tendsto (fun n ↦ (P₀ n).real {ω | h n < T₀ n ω}) atTop (𝓝 0))
    (h₁ : Tendsto (fun n ↦ (P₁ n).real {ω | T₁ n ω ≤ h n}) atTop (𝓝 0)) :
    IsAsymptoticallyPowerful P₀ P₁ T₀ T₁ :=
  ⟨h, by simpa using h₀.add h₁⟩

/-- Equivalence characterization of `IsAsymptoticallyPowerful` via separate error limits. -/
theorem isAsymptoticallyPowerful_iff_exists_tendsto_zero
    (P₀ : ∀ n, Measure (Ω₀ n)) (P₁ : ∀ n, Measure (Ω₁ n))
    (T₀ : ∀ n, Ω₀ n → ℝ) (T₁ : ∀ n, Ω₁ n → ℝ) :
    IsAsymptoticallyPowerful P₀ P₁ T₀ T₁ ↔
      ∃ h : ℕ → ℝ,
        Tendsto (fun n ↦ (P₀ n).real {ω | h n < T₀ n ω}) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ (P₁ n).real {ω | T₁ n ω ≤ h n}) atTop (𝓝 0) :=
  ⟨fun ⟨h, hh⟩ ↦ ⟨h,
      squeeze_zero (fun _ ↦ measureReal_nonneg)
        (fun _ ↦ le_add_of_nonneg_right measureReal_nonneg) hh,
      squeeze_zero (fun _ ↦ measureReal_nonneg)
        (fun _ ↦ le_add_of_nonneg_left measureReal_nonneg) hh⟩,
    fun ⟨h, h₀, h₁⟩ ↦ isAsymptoticallyPowerful_of_tendsto_zero h h₀ h₁⟩

/-- Symmetry of asymptotic powerlessness under swapping null and alternative probability spaces. -/
theorem isAsymptoticallyPowerless_comm
    {P₀ : ∀ n, Measure (Ω₀ n)} {P₁ : ∀ n, Measure (Ω₁ n)}
    [∀ n, IsProbabilityMeasure (P₀ n)] [∀ n, IsProbabilityMeasure (P₁ n)]
    {T₀ : ∀ n, Ω₀ n → ℝ} {T₁ : ∀ n, Ω₁ n → ℝ}
    (hT₀ : ∀ n, Measurable (T₀ n)) (hT₁ : ∀ n, Measurable (T₁ n)) :
    IsAsymptoticallyPowerless P₀ P₁ T₀ T₁ ↔ IsAsymptoticallyPowerless P₁ P₀ T₁ T₀ := by
  have hsum : ∀ (h : ℕ → ℝ) (n : ℕ),
      (P₁ n).real {ω | h n < T₁ n ω} + (P₀ n).real {ω | T₀ n ω ≤ h n} =
        2 - ((P₀ n).real {ω | h n < T₀ n ω} + (P₁ n).real {ω | T₁ n ω ≤ h n}) := fun h n ↦ by
    have hc₀ : {ω | h n < T₀ n ω} = {ω | T₀ n ω ≤ h n}ᶜ := by ext ω; simp [not_le]
    have hc₁ : {ω | h n < T₁ n ω} = {ω | T₁ n ω ≤ h n}ᶜ := by ext ω; simp [not_le]
    have hm₀ : MeasurableSet {ω | T₀ n ω ≤ h n} := (hT₀ n) measurableSet_Iic
    have hm₁ : MeasurableSet {ω | T₁ n ω ≤ h n} := (hT₁ n) measurableSet_Iic
    rw [hc₀, hc₁, measureReal_compl hm₀, measureReal_compl hm₁, probReal_univ, probReal_univ]; ring
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  refine ⟨fun hless h ↦ ?_, fun hless h ↦ ?_⟩
  · have h2 := (tendsto_const_nhds (x := (2 : ℝ))).sub (hless h)
    rw [h21] at h2; exact h2.congr fun n ↦ (hsum h n).symm
  · have h2 := (tendsto_const_nhds (x := (2 : ℝ))).sub (hless h)
    rw [h21] at h2; exact h2.congr fun n ↦ by linarith [hsum h n]

end AsymptoticPower

section Coupling

private lemma measureReal_preimage_eq_of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {μ : Measure β} {T : α → ℝ} {X : β → ℝ}
    (hT : Measurable T) (hX : Measurable X) (hlaw : μ.map X = P.map T)
    {s : Set ℝ} (hs : MeasurableSet s) :
    P.real (T ⁻¹' s) = μ.real (X ⁻¹' s) := by
  rw [← map_measureReal_apply hT hs, ← hlaw, map_measureReal_apply hX hs]

private lemma measurableSet_abs_sub_le (h δ : ℝ) : MeasurableSet {t : ℝ | |t - h| ≤ δ} :=
  (continuous_abs.comp (continuous_id.sub continuous_const)).measurable measurableSet_Iic

/-- Finite-sample coupling and anti-concentration inequality for the total testing error:
`|P₀(T₀ > h) + P₁(T₁ ≤ h) - 1| ≤ P₀(|T₀ - h| ≤ δ) + μ(|X₁ - X₀| > δ)`. -/
theorem abs_typeI_add_typeII_sub_one_le_of_coupling
    {Ω₀ Ω₁ Ω : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [MeasurableSpace Ω]
    {P₀ : Measure Ω₀} {P₁ : Measure Ω₁} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T₀ : Ω₀ → ℝ} {T₁ : Ω₁ → ℝ} {X₀ X₁ : Ω → ℝ}
    (hT₀ : Measurable T₀) (hT₁ : Measurable T₁) (hX₀ : Measurable X₀) (hX₁ : Measurable X₁)
    (hlaw₀ : μ.map X₀ = P₀.map T₀) (hlaw₁ : μ.map X₁ = P₁.map T₁) (h δ : ℝ) :
    |P₀.real {ω | h < T₀ ω} + P₁.real {ω | T₁ ω ≤ h} - 1| ≤
      P₀.real {ω | |T₀ ω - h| ≤ δ} + μ.real {ω | δ < |X₁ ω - X₀ ω|} := by
  have hp0 : P₀.real {ω | h < T₀ ω} = μ.real {ω | h < X₀ ω} :=
    measureReal_preimage_eq_of_map hT₀ hX₀ hlaw₀ measurableSet_Ioi
  have hp1 : P₁.real {ω | T₁ ω ≤ h} = μ.real {ω | X₁ ω ≤ h} :=
    measureReal_preimage_eq_of_map hT₁ hX₁ hlaw₁ measurableSet_Iic
  have hanti : P₀.real {ω | |T₀ ω - h| ≤ δ} = μ.real {ω | |X₀ ω - h| ≤ δ} :=
    measureReal_preimage_eq_of_map hT₀ hX₀ hlaw₀ (measurableSet_abs_sub_le h δ)
  have hcompl : {ω | h < X₀ ω} = {ω | X₀ ω ≤ h}ᶜ := by ext ω; simp [not_le]
  have hm₀ : MeasurableSet {ω | X₀ ω ≤ h} := hX₀ measurableSet_Iic
  rw [hp0, hp1, hanti, hcompl, measureReal_compl hm₀, probReal_univ,
    show 1 - μ.real {ω | X₀ ω ≤ h} + μ.real {ω | X₁ ω ≤ h} - 1 =
      μ.real {ω | X₁ ω ≤ h} - μ.real {ω | X₀ ω ≤ h} by ring, abs_sub_le_iff]
  have hu2 := measureReal_union_le (μ := μ)
    {ω | |X₀ ω - h| ≤ δ} {ω | δ < |X₁ ω - X₀ ω|}
  constructor
  · have hinc : {ω | X₁ ω ≤ h} ⊆
        {ω | X₀ ω ≤ h} ∪ ({ω | |X₀ ω - h| ≤ δ} ∪ {ω | δ < |X₁ ω - X₀ ω|}) := by
      intro ω hω; have hω' : X₁ ω ≤ h := hω
      by_cases hx0 : X₀ ω ≤ h
      · exact Or.inl hx0
      · right; have hx0' : h < X₀ ω := lt_of_not_ge hx0
        by_cases hband : X₀ ω - h ≤ δ
        · left; change |X₀ ω - h| ≤ δ; rwa [abs_of_pos (sub_pos.mpr hx0')]
        · right; change δ < |X₁ ω - X₀ ω|
          exact (show δ < X₀ ω - X₁ ω by linarith).trans_le
            (by rw [abs_sub_comm]; exact le_abs_self _)
    linarith [measureReal_mono (μ := μ) hinc,
      measureReal_union_le (μ := μ) {ω | X₀ ω ≤ h}
        ({ω | |X₀ ω - h| ≤ δ} ∪ {ω | δ < |X₁ ω - X₀ ω|})]
  · have hinc : {ω | X₀ ω ≤ h} ⊆
        {ω | X₁ ω ≤ h} ∪ ({ω | |X₀ ω - h| ≤ δ} ∪ {ω | δ < |X₁ ω - X₀ ω|}) := by
      intro ω hω; have hω' : X₀ ω ≤ h := hω
      by_cases hx1 : X₁ ω ≤ h
      · exact Or.inl hx1
      · right; have hx1' : h < X₁ ω := lt_of_not_ge hx1
        by_cases hband : h - X₀ ω ≤ δ
        · left; change |X₀ ω - h| ≤ δ
          rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hω')]
        · right; change δ < |X₁ ω - X₀ ω|
          exact (show δ < X₁ ω - X₀ ω by linarith).trans_le (le_abs_self _)
    linarith [measureReal_mono (μ := μ) hinc,
      measureReal_union_le (μ := μ) {ω | X₁ ω ≤ h}
        ({ω | |X₀ ω - h| ≤ δ} ∪ {ω | δ < |X₁ ω - X₀ ω|})]

variable {Ω₀ Ω₁ Ω : ℕ → Type*}
  [∀ n, MeasurableSpace (Ω₀ n)] [∀ n, MeasurableSpace (Ω₁ n)] [∀ n, MeasurableSpace (Ω n)]
  {P₀ : ∀ n, Measure (Ω₀ n)} {P₁ : ∀ n, Measure (Ω₁ n)}
  {T₀ : ∀ n, Ω₀ n → ℝ} {T₁ : ∀ n, Ω₁ n → ℝ}

/-- **Coupling-plus-anti-concentration criterion for asymptotic powerlessness** (`∀ h` form). -/
theorem isAsymptoticallyPowerless_of_coupling_and_antiConcentration
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (X₀ X₁ : ∀ n, Ω n → ℝ)
    (hT₀ : ∀ n, Measurable (T₀ n)) (hT₁ : ∀ n, Measurable (T₁ n))
    (hX₀ : ∀ n, Measurable (X₀ n)) (hX₁ : ∀ n, Measurable (X₁ n))
    (hlaw₀ : ∀ n, (μ n).map (X₀ n) = (P₀ n).map (T₀ n))
    (hlaw₁ : ∀ n, (μ n).map (X₁ n) = (P₁ n).map (T₁ n)) (δ : ℕ → ℝ)
    (hcoup : Tendsto (fun n ↦ (μ n).real {ω | δ n < |X₁ n ω - X₀ n ω|}) atTop (𝓝 0))
    (hanti : ∀ h : ℕ → ℝ,
      Tendsto (fun n ↦ (P₀ n).real {ω | |T₀ n ω - h n| ≤ δ n}) atTop (𝓝 0)) :
    IsAsymptoticallyPowerless P₀ P₁ T₀ T₁ := by
  intro h
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using (hanti h).add hcoup)
  simpa only [Real.norm_eq_abs] using
    abs_typeI_add_typeII_sub_one_le_of_coupling (hT₀ n) (hT₁ n) (hX₀ n) (hX₁ n)
      (hlaw₀ n) (hlaw₁ n) (h n) (δ n)

/-- **Coupling-plus-anti-concentration criterion for asymptotic powerlessness** (`iSup` form). -/
theorem isAsymptoticallyPowerless_of_coupling_and_iSup_antiConcentration
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (X₀ X₁ : ∀ n, Ω n → ℝ)
    (hT₀ : ∀ n, Measurable (T₀ n)) (hT₁ : ∀ n, Measurable (T₁ n))
    (hX₀ : ∀ n, Measurable (X₀ n)) (hX₁ : ∀ n, Measurable (X₁ n))
    (hlaw₀ : ∀ n, (μ n).map (X₀ n) = (P₀ n).map (T₀ n))
    (hlaw₁ : ∀ n, (μ n).map (X₁ n) = (P₁ n).map (T₁ n)) (δ : ℕ → ℝ)
    (hcoup : Tendsto (fun n ↦ (μ n).real {ω | δ n < |X₁ n ω - X₀ n ω|}) atTop (𝓝 0))
    (hanti : Tendsto (fun n ↦ ⨆ t : ℝ, (P₀ n).real {ω | |T₀ n ω - t| ≤ δ n}) atTop (𝓝 0)) :
    IsAsymptoticallyPowerless P₀ P₁ T₀ T₁ := by
  refine isAsymptoticallyPowerless_of_coupling_and_antiConcentration μ X₀ X₁
    hT₀ hT₁ hX₀ hX₁ hlaw₀ hlaw₁ δ hcoup fun h ↦
      squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hanti
  have hbdd : BddAbove (range fun t : ℝ ↦ (P₀ n).real {ω | |T₀ n ω - t| ≤ δ n}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    change (P₀ n).real (T₀ n ⁻¹' {u : ℝ | |u - t| ≤ δ n}) ≤ 1
    rw [measureReal_preimage_eq_of_map (hT₀ n) (hX₀ n) (hlaw₀ n) (measurableSet_abs_sub_le t (δ n))]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  exact le_ciSup hbdd (h n)

/-- **Coupling-plus-anti-concentration criterion for asymptotic powerlessness** (explicit uniform
dominating sequence `η n → 0` form). -/
theorem isAsymptoticallyPowerless_of_coupling_and_uniform_antiConcentration
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (X₀ X₁ : ∀ n, Ω n → ℝ)
    (hT₀ : ∀ n, Measurable (T₀ n)) (hT₁ : ∀ n, Measurable (T₁ n))
    (hX₀ : ∀ n, Measurable (X₀ n)) (hX₁ : ∀ n, Measurable (X₁ n))
    (hlaw₀ : ∀ n, (μ n).map (X₀ n) = (P₀ n).map (T₀ n))
    (hlaw₁ : ∀ n, (μ n).map (X₁ n) = (P₁ n).map (T₁ n)) (δ η : ℕ → ℝ)
    (hcoup : Tendsto (fun n ↦ (μ n).real {ω | δ n < |X₁ n ω - X₀ n ω|}) atTop (𝓝 0))
    (hη : Tendsto η atTop (𝓝 0))
    (hanti : ∀ n (t : ℝ), (P₀ n).real {ω | |T₀ n ω - t| ≤ δ n} ≤ η n) :
    IsAsymptoticallyPowerless P₀ P₁ T₀ T₁ :=
  isAsymptoticallyPowerless_of_coupling_and_antiConcentration μ X₀ X₁
    hT₀ hT₁ hX₀ hX₁ hlaw₀ hlaw₁ δ hcoup fun h ↦
      squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ hanti n (h n)) hη

end Coupling

/-! ### Concrete non-vacuity witness -/

section Witness

-- Non-vacuity witness evaluating `hcStat (1 / 2)` on `(1 / 10, 1 / 5, 1 / 2, 4 / 5) ∈ (0, 1)^4`:
-- cutoff is `2`, first two index scores are `1` and `3 / 2`, and `hcStat (1 / 2) x = 3 / 2`.
private theorem hcStat_four_witness :
    let x : Fin 4 → ℝ := ![1 / 10, 1 / 5, 1 / 2, 4 / 5]
    (∀ i, x i ∈ Ioo (0 : ℝ) 1) ∧ hcStat (1 / 2) x = 3 / 2 := by
  intro x
  have hx_mem : ∀ i, x i ∈ Ioo (0 : ℝ) 1 := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx_mono : Monotone x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [x] <;> norm_num
  have hord : ∀ k : Fin 4, TauCeti.orderStatistic k x = x k := fun k ↦ by
    rw [TauCeti.orderStatistic_def]
    exact congrFun
      (Tuple.unique_monotone (τ := Equiv.refl (Fin 4)) (Tuple.monotone_sort x) hx_mono) k
  have hcut : hcCutoff (1 / 2) 4 = 2 := by
    rw [hcCutoff_def, show Nat.floor ((1 / 2 : ℝ) * (4 : ℕ)) = 2 by norm_num]; norm_num
  have h4 : Real.sqrt (4 : ℕ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hscore0 : hcIndexScore 4 0 x = 1 := by
    rw [hcIndexScore_def, hord 0, hcScore_def, hcWeight_def, show x 0 = 1 / 10 from rfl, h4,
      show (1 / 10 : ℝ) * (1 - 1 / 10) = (3 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hscore1 : hcIndexScore 4 1 x = 3 / 2 := by
    rw [hcIndexScore_def, hord 1, hcScore_def, hcWeight_def, show x 1 = 1 / 5 from rfl, h4,
      show (1 / 5 : ℝ) * (1 - 1 / 5) = (2 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hx_mem, le_antisymm ?_ ?_⟩
  · rw [hcStat_le_iff (by omega : 0 < hcCutoff (1 / 2) 4)]
    intro k hk; rw [hcut] at hk
    fin_cases k <;> dsimp only at hk ⊢
    · change hcIndexScore 4 0 x ≤ 3 / 2; rw [hscore0]; norm_num
    · change hcIndexScore 4 1 x ≤ 3 / 2; rw [hscore1]
    · simp at hk
    · simp at hk
  · rw [← hscore1]; exact hcIndexScore_le_hcStat (by rw [hcut]; decide) x

end Witness

end PaperLib.Statistics

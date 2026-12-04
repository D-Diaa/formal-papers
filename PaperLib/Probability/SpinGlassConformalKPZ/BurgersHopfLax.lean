module

public import PaperLib.Probability.SpinGlassConformalKPZ.KPZSpaces

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hopf–Lax Potential, Rightmost Maximizer, and Explicit Burgers Density

Explicit Hopf–Lax variational construction for the one-dimensional inviscid Burgers / TASEP
hydrodynamic conservation law $\partial_t \rho + \partial_u(\rho(1 - \rho)) = 0$ with arbitrary
measurable initial density $\rho_0 : \mathbb{R} \to [0, 1]$:

1. Initial potential $U_0(x) = \int_0^x \rho_0(u)\,du$, step-initial kernel $\Psi_t(w)$,
   Hopf–Lax potential $U(t, x) = \sup_{|y - x| \le t}(U_0(y) - (t - (x - y))^2 / (4 t))$,
   rightmost maximizer $y^*(t, x)$, and density
   $\rho(t, x) = \frac{1}{2} - \frac{x - y^*(t, x)}{2 t}$.
2. Space-time continuity of $U$, joint Borel measurability of $\rho$, pointwise agreement with
   `tasepRarefactionDensity` on step initial data $\mathbf{1}_{\le 0}$, and exact fundamental
   theorem of calculus $U(t, b) - U(t, a) = \int_a^b \rho(t, u)\,du$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Hopf–Lax Potential, Rightmost Maximizer, and Explicit Density -/

section HopfLaxDef

/-- Cumulative initial mass potential $U_0(x) = \int_0^x \rho_0(u)\,du$. -/
noncomputable def burgersInitialPotential (ρ₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..x, ρ₀ u

lemma burgersInitialPotential_def (ρ₀ : ℝ → ℝ) (x : ℝ) :
    burgersInitialPotential ρ₀ x = ∫ u in (0 : ℝ)..x, ρ₀ u := rfl

@[simp] lemma burgersInitialPotential_zero (ρ₀ : ℝ → ℝ) :
    burgersInitialPotential ρ₀ 0 = 0 := by
  simp [burgersInitialPotential_def]

/-- Exact hydrodynamic step-initial height profile
$\Psi_t(w) = w$ ($w \le -t$), $-(t - w)^2 / (4 t)$ ($|w| \le t$), $0$ ($w \ge t$) for $t > 0$. -/
noncomputable def burgersHopfLaxKernel (t w : ℝ) : ℝ :=
  if 0 < t then
    if w ≤ -t then w else if w ≤ t then -((t - w) ^ 2) / (4 * t) else 0
  else min w 0

lemma burgersHopfLaxKernel_def (t w : ℝ) :
    burgersHopfLaxKernel t w =
      if 0 < t then
        if w ≤ -t then w else if w ≤ t then -((t - w) ^ 2) / (4 * t) else 0
      else min w 0 := rfl

lemma burgersHopfLaxKernel_of_le_neg {t w : ℝ} (ht : 0 < t) (hw : w ≤ -t) :
    burgersHopfLaxKernel t w = w := by
  simp [burgersHopfLaxKernel_def, ht, hw]

lemma burgersHopfLaxKernel_of_mem_Icc {t w : ℝ} (ht : 0 < t) (hw : w ∈ Icc (-t) t) :
    burgersHopfLaxKernel t w = -((t - w) ^ 2) / (4 * t) := by
  rw [burgersHopfLaxKernel_def, ite_eq_left ht]
  by_cases h1 : w ≤ -t
  · have hweq : w = -t := le_antisymm h1 hw.1
    rw [ite_eq_left h1, hweq]; field_simp [ht.ne']; ring
  · rw [ite_eq_right h1, ite_eq_left hw.2]

lemma burgersHopfLaxKernel_of_ge {t w : ℝ} (ht : 0 < t) (hw : t ≤ w) :
    burgersHopfLaxKernel t w = 0 := by
  rw [burgersHopfLaxKernel_def, ite_eq_left ht]
  have h1 : ¬ w ≤ -t := by linarith
  rw [ite_eq_right h1]
  by_cases h2 : w ≤ t
  · have hweq : w = t := le_antisymm h2 hw
    rw [ite_eq_left h2, hweq]; ring
  · rw [ite_eq_right h2]

lemma burgersHopfLaxKernel_le_zero (t w : ℝ) : burgersHopfLaxKernel t w ≤ 0 := by
  rw [burgersHopfLaxKernel_def]
  split_ifs with ht h1 h2
  · linarith
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith)
  · exact le_rfl
  · exact min_le_right _ _

lemma burgersHopfLaxKernel_le_self (t w : ℝ) : burgersHopfLaxKernel t w ≤ w := by
  rw [burgersHopfLaxKernel_def]
  split_ifs with ht h1 h2
  · exact le_rfl
  · have hsq : 0 ≤ (t + w) ^ 2 := sq_nonneg _
    rw [div_le_iff₀ (by linarith : 0 < 4 * t)]
    nlinarith
  · linarith
  · exact min_le_left _ _

lemma burgersHopfLaxKernel_nonneg_sub {t w₁ w₂ : ℝ} (ht : 0 < t) (h : w₁ ≤ w₂) :
    0 ≤ burgersHopfLaxKernel t w₂ - burgersHopfLaxKernel t w₁ ∧
      burgersHopfLaxKernel t w₂ - burgersHopfLaxKernel t w₁ ≤ w₂ - w₁ := by
  have h1 : ∀ a b : ℝ, a ≤ b → a ∈ Icc (-t) t → b ∈ Icc (-t) t →
      0 ≤ -((t - b) ^ 2) / (4 * t) - -((t - a) ^ 2) / (4 * t) ∧
        -((t - b) ^ 2) / (4 * t) - -((t - a) ^ 2) / (4 * t) ≤ b - a := by
    intro a b hab ha hb
    have hdiff : -((t - b) ^ 2) / (4 * t) - -((t - a) ^ 2) / (4 * t) =
        (b - a) * (2 * t - a - b) / (4 * t) := by
      field_simp [ht.ne']; ring
    rw [hdiff]
    have hnum0 : 0 ≤ 2 * t - a - b := by linarith [ha.2, hb.2]
    have hnum1 : 2 * t - a - b ≤ 4 * t := by linarith [ha.1, hb.1]
    refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hab) hnum0) (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith : 0 < 4 * t)]
    nlinarith [sub_nonneg.mpr hab]
  have hclamp : ∀ w : ℝ, burgersHopfLaxKernel t w =
      (w - max w (-t)) + -((t - min (max w (-t)) t) ^ 2) / (4 * t) := by
    intro w
    by_cases hw1 : w ≤ -t
    · rw [burgersHopfLaxKernel_of_le_neg ht hw1, max_eq_right hw1,
        min_eq_left (by linarith : -t ≤ t)]
      field_simp [ht.ne']; ring
    · have hw1' : -t ≤ w := le_of_not_ge hw1
      rw [max_eq_left hw1', sub_self, zero_add]
      by_cases hw2 : w ≤ t
      · rw [burgersHopfLaxKernel_of_mem_Icc ht ⟨hw1', hw2⟩, min_eq_left hw2]
      · rw [burgersHopfLaxKernel_of_ge ht (le_of_not_ge hw2), min_eq_right (le_of_not_ge hw2)]
        ring
  rw [hclamp w₁, hclamp w₂]
  set c₁ := min (max w₁ (-t)) t
  set c₂ := min (max w₂ (-t)) t
  have hc₁ : c₁ ∈ Icc (-t) t := ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
  have hc₂ : c₂ ∈ Icc (-t) t := ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
  have hmax12 : max w₁ (-t) ≤ max w₂ (-t) := max_le_max_right (-t) h
  have hc12 : c₁ ≤ c₂ := min_le_min_right t hmax12
  have hmid := h1 c₁ c₂ hc12 hc₁ hc₂
  have hl : 0 ≤ (w₂ - max w₂ (-t)) - (w₁ - max w₁ (-t)) ∧
      (w₂ - max w₂ (-t)) - (w₁ - max w₁ (-t)) ≤ (w₂ - w₁) - (max w₂ (-t) - max w₁ (-t)) := by
    have hmax : max w₂ (-t) - max w₁ (-t) ≤ w₂ - w₁ := by
      rcases le_total w₁ (-t) with h1 | h1 <;> rcases le_total w₂ (-t) with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2]; linarith
      · rw [max_eq_right h1, max_eq_left h2]; linarith
      · rw [max_eq_left h1, max_eq_right h2]; linarith
      · rw [max_eq_left h1, max_eq_left h2]
    constructor <;> linarith
  have htop : c₂ - c₁ ≤ max w₂ (-t) - max w₁ (-t) := by
    dsimp only [c₁, c₂]
    rcases le_total (max w₁ (-t)) t with h1 | h1 <;> rcases le_total (max w₂ (-t)) t with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
    · rw [min_eq_left h1, min_eq_right h2]; linarith
    · rw [min_eq_right h1, min_eq_left h2]; linarith
    · rw [min_eq_right h1, min_eq_right h2]; linarith
  constructor <;> linarith

lemma continuous_burgersHopfLaxKernel {t : ℝ} (ht : 0 < t) :
    Continuous (burgersHopfLaxKernel t) := by
  refine continuous_iff_continuousAt.mpr fun w ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun w' hw' ↦ ?_⟩
  rw [Real.dist_eq] at hw' ⊢
  rcases le_total w w' with h | h
  · have hb := burgersHopfLaxKernel_nonneg_sub ht h
    rw [abs_of_nonneg hb.1]
    exact hb.2.trans_lt (by rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hw')
  · have hb := burgersHopfLaxKernel_nonneg_sub ht h
    rw [← abs_neg, neg_sub, abs_of_nonneg hb.1]
    have hw'' : w - w' < ε := by
      rwa [← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr h)] at hw'
    exact hb.2.trans_lt hw''

/-- Hopf–Lax variational potential
$U(t, x) = \sup_{y \in [x - t, x + t]} (U_0(y) - (t - (x - y))^2 / (4 t))$ for $t > 0$. -/
noncomputable def burgersHopfLaxPotential (ρ₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if 0 < t then
    sSup ((fun y ↦ burgersInitialPotential ρ₀ y - (t - (x - y)) ^ 2 / (4 * t)) ''
      Icc (x - t) (x + t))
  else burgersInitialPotential ρ₀ x

lemma burgersHopfLaxPotential_def (ρ₀ : ℝ → ℝ) (t x : ℝ) :
    burgersHopfLaxPotential ρ₀ t x =
      if 0 < t then
        sSup ((fun y ↦ burgersInitialPotential ρ₀ y - (t - (x - y)) ^ 2 / (4 * t)) ''
          Icc (x - t) (x + t))
      else burgersInitialPotential ρ₀ x := rfl

/-- Rightmost maximizer $y^*(t, x) \in [x - t, x + t]$ in the Hopf–Lax variational formula. -/
noncomputable def burgersRightMaximizer (ρ₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  sSup {y ∈ Icc (x - t) (x + t) |
    burgersInitialPotential ρ₀ y - (t - (x - y)) ^ 2 / (4 * t) = burgersHopfLaxPotential ρ₀ t x}

/-- Explicit Hopf–Lax Burgers entropy density $\rho(t, x) = (1 - (x - y^*(t, x)) / t) / 2$
for $t > 0$ and $\rho_0(x)$ for $t \le 0$. -/
noncomputable def burgersHopfLaxDensity (ρ₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  if 0 < t then (1 - (x - burgersRightMaximizer ρ₀ t x) / t) / 2 else ρ₀ x

lemma burgersHopfLaxDensity_def (ρ₀ : ℝ → ℝ) (t x : ℝ) :
    burgersHopfLaxDensity ρ₀ t x =
      if 0 < t then (1 - (x - burgersRightMaximizer ρ₀ t x) / t) / 2 else ρ₀ x := rfl

lemma burgersHopfLaxDensity_zero (ρ₀ : ℝ → ℝ) (x : ℝ) :
    burgersHopfLaxDensity ρ₀ 0 x = ρ₀ x := by
  simp [burgersHopfLaxDensity_def]

section InitialPotentialProps

variable {ρ₀ : ℝ → ℝ}

lemma intervalIntegrable_of_mem_Icc (hmeas : Measurable ρ₀) (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1)
    (a b : ℝ) : IntervalIntegrable ρ₀ volume a b := by
  have hfin : volume (uIcc a b) ≠ ⊤ := (isCompact_uIcc.measure_lt_top (μ := volume)).ne
  refine MeasureTheory.IntegrableOn.intervalIntegrable
    ((integrableOn_const (C := (1 : ℝ)) (hs := hfin)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (hmem u).1]
  exact (hmem u).2

lemma burgersInitialPotential_sub_eq (hmeas : Measurable ρ₀) (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1)
    (a b : ℝ) :
    burgersInitialPotential ρ₀ b - burgersInitialPotential ρ₀ a = ∫ u in a..b, ρ₀ u := by
  rw [burgersInitialPotential_def, burgersInitialPotential_def, sub_eq_iff_eq_add']
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem_Icc hmeas hmem 0 a)
    (intervalIntegrable_of_mem_Icc hmeas hmem a b)).symm

lemma burgersInitialPotential_mono_lip (hmeas : Measurable ρ₀) (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1)
    {a b : ℝ} (hab : a ≤ b) :
    0 ≤ burgersInitialPotential ρ₀ b - burgersInitialPotential ρ₀ a ∧
      burgersInitialPotential ρ₀ b - burgersInitialPotential ρ₀ a ≤ b - a := by
  rw [burgersInitialPotential_sub_eq hmeas hmem a b]
  refine ⟨intervalIntegral.integral_nonneg hab fun u _ ↦ (hmem u).1, ?_⟩
  have hle := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_of_mem_Icc hmeas hmem a b) intervalIntegrable_const
    (fun u _ ↦ (hmem u).2)
  simpa using hle

lemma abs_burgersInitialPotential_sub_le (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    |burgersInitialPotential ρ₀ b - burgersInitialPotential ρ₀ a| ≤ |b - a| := by
  rcases le_total a b with h | h
  · have hb := burgersInitialPotential_mono_lip hmeas hmem h
    rw [abs_of_nonneg hb.1, abs_of_nonneg (sub_nonneg.mpr h)]; exact hb.2
  · have hb := burgersInitialPotential_mono_lip hmeas hmem h
    rw [← abs_neg, neg_sub, abs_of_nonneg hb.1, ← abs_neg (b - a), neg_sub,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact hb.2

lemma continuous_burgersInitialPotential (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) : Continuous (burgersInitialPotential ρ₀) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  exact ⟨ε, hε, fun y hy ↦ by
    rw [Real.dist_eq] at hy ⊢
    exact (abs_burgersInitialPotential_sub_le hmeas hmem x y).trans_lt hy⟩

lemma burgersInitialPotential_stepInitial (hstep : ∀ u : ℝ, ρ₀ u = if u ≤ 0 then 1 else 0)
    (x : ℝ) : burgersInitialPotential ρ₀ x = min x 0 := by
  rw [burgersInitialPotential_def]
  by_cases hx : 0 ≤ x
  · rw [min_eq_right hx, intervalIntegral.integral_of_le hx]
    have h0 : ∀ u ∈ Ioc (0 : ℝ) x, ρ₀ u = 0 := fun u hu ↦ by
      rw [hstep u, ite_eq_right (not_le.mpr hu.1)]
    rw [setIntegral_congr_fun measurableSet_Ioc h0, integral_zero]
  · have hxn : x < 0 := not_le.mp hx
    rw [min_eq_left hxn.le, intervalIntegral.integral_symm,
      intervalIntegral.integral_of_le hxn.le]
    have h1 : ∀ u ∈ Ioc x (0 : ℝ), ρ₀ u = 1 := fun u hu ↦ by
      rw [hstep u, ite_eq_left hu.2]
    rw [setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring

end InitialPotentialProps

section HopfLaxProperties

variable {ρ₀ : ℝ → ℝ}

private lemma hopfLaxObj_continuous (hmeas : Measurable ρ₀) (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1)
    (t x : ℝ) :
    Continuous (fun y ↦ burgersInitialPotential ρ₀ y - (t - (x - y)) ^ 2 / (4 * t)) := by
  have h1 := continuous_burgersInitialPotential hmeas hmem
  fun_prop

lemma exists_maximizer_burgersHopfLaxPotential (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∃ y ∈ Icc (x - t) (x + t),
      burgersInitialPotential ρ₀ y - (t - (x - y)) ^ 2 / (4 * t) =
        burgersHopfLaxPotential ρ₀ t x := by
  have hne : (Icc (x - t) (x + t)).Nonempty := ⟨x, by linarith, by linarith⟩
  obtain ⟨y₀, hy₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (hopfLaxObj_continuous hmeas hmem t x).continuousOn
  refine ⟨y₀, hy₀, ?_⟩
  rw [burgersHopfLaxPotential_def, ite_eq_left ht]
  symm
  refine IsGreatest.csSup_eq ⟨⟨y₀, hy₀, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy

lemma hopfLaxObj_le_burgersHopfLaxPotential (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    burgersInitialPotential ρ₀ y - (t - (x - y)) ^ 2 / (4 * t) ≤
      burgersHopfLaxPotential ρ₀ t x := by
  have hbdd : BddAbove ((fun y ↦ burgersInitialPotential ρ₀ y - (t - (x - y)) ^ 2 / (4 * t)) ''
      Icc (x - t) (x + t)) :=
    (isCompact_Icc.image (hopfLaxObj_continuous hmeas hmem t x)).bddAbove
  have hmem_le : ∀ z ∈ Icc (x - t) (x + t),
      burgersInitialPotential ρ₀ z - (t - (x - z)) ^ 2 / (4 * t) ≤
        burgersHopfLaxPotential ρ₀ t x := fun z hz ↦ by
    rw [burgersHopfLaxPotential_def, ite_eq_left ht]
    exact le_csSup hbdd ⟨z, hz, rfl⟩
  by_cases h1 : y < x - t
  · have hmono := (burgersInitialPotential_mono_lip hmeas hmem h1.le).1
    have hsq : 0 ≤ (t - (x - y)) ^ 2 / (4 * t) := div_nonneg (sq_nonneg _) (by linarith)
    have hleft := hmem_le (x - t) ⟨le_rfl, by linarith⟩
    have hzero : (t - (x - (x - t))) ^ 2 / (4 * t) = 0 := by ring
    rw [hzero, sub_zero] at hleft
    linarith
  · by_cases h2 : x + t < y
    · have hlip := (burgersInitialPotential_mono_lip hmeas hmem h2.le).2
      have hright := hmem_le (x + t) ⟨by linarith, le_rfl⟩
      have hval : (t - (x - (x + t))) ^ 2 / (4 * t) = t := by field_simp [ht.ne']; ring
      rw [hval] at hright
      have hquad : (y - (x + t)) - (t - (x - y)) ^ 2 / (4 * t) =
          -t - (y - (x + t)) ^ 2 / (4 * t) := by field_simp [ht.ne']; ring
      have hsq : 0 ≤ (y - (x + t)) ^ 2 / (4 * t) := div_nonneg (sq_nonneg _) (by linarith)
      linarith
    · exact hmem_le y ⟨not_lt.mp h1, not_lt.mp h2⟩

lemma hopfLaxKernel_add_le_burgersHopfLaxPotential (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    burgersInitialPotential ρ₀ y + burgersHopfLaxKernel t (x - y) ≤
      burgersHopfLaxPotential ρ₀ t x := by
  by_cases h1 : y < x - t
  · have hw : t ≤ x - y := by linarith
    rw [burgersHopfLaxKernel_of_ge ht hw, add_zero]
    have hmono := (burgersInitialPotential_mono_lip hmeas hmem h1.le).1
    have hleft := hopfLaxObj_le_burgersHopfLaxPotential hmeas hmem ht x (x - t)
    have hzero : (t - (x - (x - t))) ^ 2 / (4 * t) = 0 := by ring
    rw [hzero, sub_zero] at hleft
    linarith
  · by_cases h2 : x + t < y
    · have hw : x - y ≤ -t := by linarith
      rw [burgersHopfLaxKernel_of_le_neg ht hw]
      have hlip := (burgersInitialPotential_mono_lip hmeas hmem h2.le).2
      have hright := hopfLaxObj_le_burgersHopfLaxPotential hmeas hmem ht x (x + t)
      have hval : (t - (x - (x + t))) ^ 2 / (4 * t) = t := by field_simp [ht.ne']; ring
      rw [hval] at hright
      linarith
    · have hw : x - y ∈ Icc (-t) t := ⟨by linarith, by linarith⟩
      rw [burgersHopfLaxKernel_of_mem_Icc ht hw, neg_div, ← sub_eq_add_neg]
      exact hopfLaxObj_le_burgersHopfLaxPotential hmeas hmem ht x y

lemma burgersHopfLaxPotential_eq_sSup_kernel (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    burgersHopfLaxPotential ρ₀ t x =
      sSup (range fun y ↦ burgersInitialPotential ρ₀ y + burgersHopfLaxKernel t (x - y)) := by
  obtain ⟨y₀, hy₀, heq⟩ := exists_maximizer_burgersHopfLaxPotential hmeas hmem ht x
  symm
  refine IsGreatest.csSup_eq ⟨⟨y₀, ?_⟩, ?_⟩
  · dsimp only
    rw [burgersHopfLaxKernel_of_mem_Icc ht ⟨by linarith [hy₀.2], by linarith [hy₀.1]⟩,
      neg_div, ← sub_eq_add_neg, heq]
  · rintro _ ⟨y, rfl⟩
    exact hopfLaxKernel_add_le_burgersHopfLaxPotential hmeas hmem ht x y

lemma burgersHopfLaxPotential_eq_sSup_quad (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    burgersHopfLaxPotential ρ₀ t x =
      sSup (range fun y ↦ burgersInitialPotential ρ₀ y - (t - (x - y)) ^ 2 / (4 * t)) := by
  obtain ⟨y₀, _, heq⟩ := exists_maximizer_burgersHopfLaxPotential hmeas hmem ht x
  symm
  refine IsGreatest.csSup_eq ⟨⟨y₀, heq⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact hopfLaxObj_le_burgersHopfLaxPotential hmeas hmem ht x y

lemma burgersRightMaximizer_mem_and_eq (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    burgersRightMaximizer ρ₀ t x ∈ Icc (x - t) (x + t) ∧
      burgersInitialPotential ρ₀ (burgersRightMaximizer ρ₀ t x) -
        (t - (x - burgersRightMaximizer ρ₀ t x)) ^ 2 / (4 * t) =
        burgersHopfLaxPotential ρ₀ t x := by
  let S : Set ℝ := {y ∈ Icc (x - t) (x + t) |
    burgersInitialPotential ρ₀ y - (t - (x - y)) ^ 2 / (4 * t) = burgersHopfLaxPotential ρ₀ t x}
  obtain ⟨y₀, hy₀, heq⟩ := exists_maximizer_burgersHopfLaxPotential hmeas hmem ht x
  have hne : S.Nonempty := ⟨y₀, hy₀, heq⟩
  have hbdd : BddAbove S := ⟨x + t, fun _ hy ↦ hy.1.2⟩
  have hclosed : IsClosed S := isClosed_Icc.inter <|
    isClosed_eq (hopfLaxObj_continuous hmeas hmem t x) continuous_const
  exact hclosed.csSup_mem hne hbdd

lemma le_burgersRightMaximizer_of_max {t x y : ℝ}
    (hy : y ∈ Icc (x - t) (x + t))
    (heq : burgersInitialPotential ρ₀ y - (t - (x - y)) ^ 2 / (4 * t) =
      burgersHopfLaxPotential ρ₀ t x) :
    y ≤ burgersRightMaximizer ρ₀ t x :=
  le_csSup ⟨x + t, fun _ hz ↦ hz.1.2⟩ ⟨hy, heq⟩

lemma burgersHopfLaxDensity_mem_Icc (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) (t x : ℝ) :
    burgersHopfLaxDensity ρ₀ t x ∈ Icc (0 : ℝ) 1 := by
  rw [burgersHopfLaxDensity_def]
  split_ifs with ht
  · have hm := (burgersRightMaximizer_mem_and_eq hmeas hmem ht x).1
    have h1 : (x - burgersRightMaximizer ρ₀ t x) / t ≤ 1 :=
      (div_le_one ht).mpr (by linarith [hm.1])
    have h2 : -1 ≤ (x - burgersRightMaximizer ρ₀ t x) / t :=
      (le_div_iff₀ ht).mpr (by linarith [hm.2])
    exact ⟨by linarith, by linarith⟩
  · exact hmem x

/-- Monotonicity of the rightmost maximizer $x \mapsto y^*(t, x)$ by strict supermodularity. -/
lemma monotone_burgersRightMaximizer (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) :
    Monotone (burgersRightMaximizer ρ₀ t) := by
  intro x₁ x₂ hx
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact le_rfl
  by_contra hgt
  set y₁ := burgersRightMaximizer ρ₀ t x₁
  set y₂ := burgersRightMaximizer ρ₀ t x₂
  have h12 : y₂ < y₁ := not_le.mp hgt
  have hm₁ := burgersRightMaximizer_mem_and_eq hmeas hmem ht x₁
  have hm₂ := burgersRightMaximizer_mem_and_eq hmeas hmem ht x₂
  have hle₁ : burgersInitialPotential ρ₀ y₂ - (t - (x₁ - y₂)) ^ 2 / (4 * t) ≤
      burgersInitialPotential ρ₀ y₁ - (t - (x₁ - y₁)) ^ 2 / (4 * t) := by
    rw [hm₁.2]; exact hopfLaxObj_le_burgersHopfLaxPotential hmeas hmem ht x₁ y₂
  have hle₂ : burgersInitialPotential ρ₀ y₁ - (t - (x₂ - y₁)) ^ 2 / (4 * t) ≤
      burgersInitialPotential ρ₀ y₂ - (t - (x₂ - y₂)) ^ 2 / (4 * t) := by
    rw [hm₂.2]; exact hopfLaxObj_le_burgersHopfLaxPotential hmeas hmem ht x₂ y₁
  have hcross : ((t - (x₁ - y₁)) ^ 2 / (4 * t) + (t - (x₂ - y₂)) ^ 2 / (4 * t)) -
      ((t - (x₁ - y₂)) ^ 2 / (4 * t) + (t - (x₂ - y₁)) ^ 2 / (4 * t)) =
      (x₂ - x₁) * (y₁ - y₂) / (2 * t) := by
    field_simp [ht.ne']; ring
  have hpos : 0 < (x₂ - x₁) * (y₁ - y₂) / (2 * t) := by
    have : 0 < (x₂ - x₁) * (y₁ - y₂) := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h12)
    positivity
  linarith

lemma burgersHopfLaxPotential_mono_lip (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    0 ≤ burgersHopfLaxPotential ρ₀ t x₂ - burgersHopfLaxPotential ρ₀ t x₁ ∧
      burgersHopfLaxPotential ρ₀ t x₂ - burgersHopfLaxPotential ρ₀ t x₁ ≤ x₂ - x₁ := by
  obtain ⟨y₁, hy₁, heq₁⟩ := exists_maximizer_burgersHopfLaxPotential hmeas hmem ht x₁
  obtain ⟨y₂, hy₂, heq₂⟩ := exists_maximizer_burgersHopfLaxPotential hmeas hmem ht x₂
  have h1 : burgersInitialPotential ρ₀ y₁ + burgersHopfLaxKernel t (x₁ - y₁) =
      burgersHopfLaxPotential ρ₀ t x₁ := by
    rw [burgersHopfLaxKernel_of_mem_Icc ht ⟨by linarith [hy₁.2], by linarith [hy₁.1]⟩,
      neg_div, ← sub_eq_add_neg, heq₁]
  have h2 : burgersInitialPotential ρ₀ y₂ + burgersHopfLaxKernel t (x₂ - y₂) =
      burgersHopfLaxPotential ρ₀ t x₂ := by
    rw [burgersHopfLaxKernel_of_mem_Icc ht ⟨by linarith [hy₂.2], by linarith [hy₂.1]⟩,
      neg_div, ← sub_eq_add_neg, heq₂]
  have hlow := hopfLaxKernel_add_le_burgersHopfLaxPotential hmeas hmem ht x₂ y₁
  have hhigh := hopfLaxKernel_add_le_burgersHopfLaxPotential hmeas hmem ht x₁ y₂
  have hk₁ := burgersHopfLaxKernel_nonneg_sub ht (show x₁ - y₁ ≤ x₂ - y₁ by linarith)
  have hk₂ := burgersHopfLaxKernel_nonneg_sub ht (show x₁ - y₂ ≤ x₂ - y₂ by linarith)
  constructor <;> linarith

private lemma burgersHopfLaxKernel_le_affine {t : ℝ} (ht : 0 < t) (w p : ℝ)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    burgersHopfLaxKernel t w ≤ p * w - t * (p * (1 - p)) := by
  by_cases h1 : w ≤ -t
  · rw [burgersHopfLaxKernel_of_le_neg ht h1]
    have : 0 ≤ (1 - p) * (-t * p - w) := mul_nonneg (by linarith [hp.2]) (by nlinarith [hp.1, hp.2])
    nlinarith
  · by_cases h2 : w ≤ t
    · rw [burgersHopfLaxKernel_of_mem_Icc ht ⟨le_of_not_ge h1, h2⟩]
      have hsq : 0 ≤ (2 * t * p - (t - w)) ^ 2 := sq_nonneg _
      rw [div_le_iff₀ (by linarith : 0 < 4 * t)]
      nlinarith
    · have h2' : t < w := not_le.mp h2
      rw [burgersHopfLaxKernel_of_ge ht h2'.le]
      have hfac : p * w - t * (p * (1 - p)) = p * ((w - t) + t * p) := by ring
      rw [hfac]
      exact mul_nonneg hp.1 (by nlinarith [hp.1, h2'])

private lemma exists_mem_Icc_burgersHopfLaxKernel_eq {t : ℝ} (ht : 0 < t) (w : ℝ) :
    ∃ p ∈ Icc (0 : ℝ) 1, burgersHopfLaxKernel t w = p * w - t * (p * (1 - p)) := by
  by_cases h1 : w ≤ -t
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [burgersHopfLaxKernel_of_le_neg ht h1]; ring⟩
  · by_cases h2 : w ≤ t
    · refine ⟨(t - w) / (2 * t),
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      rw [burgersHopfLaxKernel_of_mem_Icc ht ⟨le_of_not_ge h1, h2⟩]
      field_simp [ht.ne']; ring
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩,
        by rw [burgersHopfLaxKernel_of_ge ht (le_of_not_ge h2)]; ring⟩

lemma burgersHopfLaxKernel_time_lip {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (w : ℝ) :
    0 ≤ burgersHopfLaxKernel a w - burgersHopfLaxKernel b w ∧
      burgersHopfLaxKernel a w - burgersHopfLaxKernel b w ≤ (b - a) / 4 := by
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨pa, hpa, heqa⟩ := exists_mem_Icc_burgersHopfLaxKernel_eq ha w
  obtain ⟨pb, hpb, heqb⟩ := exists_mem_Icc_burgersHopfLaxKernel_eq hb w
  have h1 := burgersHopfLaxKernel_le_affine hb w pa hpa
  have h2 := burgersHopfLaxKernel_le_affine ha w pb hpb
  have hpa_nn : 0 ≤ pa * (1 - pa) := mul_nonneg hpa.1 (by linarith [hpa.2])
  have hpb_le : pb * (1 - pb) ≤ 1 / 4 := by nlinarith [sq_nonneg (pb - 1 / 2)]
  constructor <;> nlinarith

lemma abs_burgersHopfLaxPotential_sub_time_le (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (x : ℝ) :
    |burgersHopfLaxPotential ρ₀ t₁ x - burgersHopfLaxPotential ρ₀ t₂ x| ≤ |t₁ - t₂| / 4 := by
  have hmono : ∀ a b : ℝ, 0 < a → a ≤ b →
      0 ≤ burgersHopfLaxPotential ρ₀ a x - burgersHopfLaxPotential ρ₀ b x ∧
        burgersHopfLaxPotential ρ₀ a x - burgersHopfLaxPotential ρ₀ b x ≤ (b - a) / 4 := by
    intro a b ha hab
    have hb : 0 < b := ha.trans_le hab
    obtain ⟨ya, hya, heqa⟩ := exists_maximizer_burgersHopfLaxPotential hmeas hmem ha x
    obtain ⟨yb, hyb, heqb⟩ := exists_maximizer_burgersHopfLaxPotential hmeas hmem hb x
    have hka : burgersInitialPotential ρ₀ ya + burgersHopfLaxKernel a (x - ya) =
        burgersHopfLaxPotential ρ₀ a x := by
      rw [burgersHopfLaxKernel_of_mem_Icc ha ⟨by linarith [hya.2], by linarith [hya.1]⟩,
        neg_div, ← sub_eq_add_neg, heqa]
    have hkb : burgersInitialPotential ρ₀ yb + burgersHopfLaxKernel b (x - yb) =
        burgersHopfLaxPotential ρ₀ b x := by
      rw [burgersHopfLaxKernel_of_mem_Icc hb ⟨by linarith [hyb.2], by linarith [hyb.1]⟩,
        neg_div, ← sub_eq_add_neg, heqb]
    have hle1 := hopfLaxKernel_add_le_burgersHopfLaxPotential hmeas hmem ha x yb
    have hle2 := hopfLaxKernel_add_le_burgersHopfLaxPotential hmeas hmem hb x ya
    have hda := burgersHopfLaxKernel_time_lip ha hab (x - ya)
    have hdb := burgersHopfLaxKernel_time_lip ha hab (x - yb)
    constructor <;> linarith
  rcases le_total t₁ t₂ with h | h
  · have hm := hmono t₁ t₂ ht₁ h
    rw [abs_of_nonneg hm.1, ← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hm.2
  · have hm := hmono t₂ t₁ ht₂ h
    rw [← abs_neg, neg_sub, abs_of_nonneg hm.1, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hm.2

lemma continuousOn_burgersHopfLaxPotential (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (Function.uncurry (burgersHopfLaxPotential ρ₀)) (Ioi (0 : ℝ) ×ˢ univ) := by
  intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min (t₀ / 2) (ε / 2), lt_min (half_pos ht₀) (half_pos hε), ?_⟩
  rintro ⟨t, x⟩ ⟨ht, _⟩ hdist
  have hdt : |t - t₀| < ε / 2 := ((le_max_left _ _).trans_lt hdist).trans_le (min_le_right _ _)
  have hdx : |x - x₀| < ε / 2 := ((le_max_right _ _).trans_lt hdist).trans_le (min_le_right _ _)
  have hLipX : |burgersHopfLaxPotential ρ₀ t x - burgersHopfLaxPotential ρ₀ t x₀| ≤ |x - x₀| := by
    rcases le_total x₀ x with h | h
    · have hb := burgersHopfLaxPotential_mono_lip hmeas hmem ht h
      rw [abs_of_nonneg hb.1, abs_of_nonneg (sub_nonneg.mpr h)]; exact hb.2
    · have hb := burgersHopfLaxPotential_mono_lip hmeas hmem ht h
      rw [← abs_neg, neg_sub, abs_of_nonneg hb.1, ← abs_neg (x - x₀), neg_sub,
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact hb.2
  have hLipT := abs_burgersHopfLaxPotential_sub_time_le hmeas hmem ht ht₀ x₀
  rw [Real.dist_eq]
  calc |burgersHopfLaxPotential ρ₀ t x - burgersHopfLaxPotential ρ₀ t₀ x₀|
      = |(burgersHopfLaxPotential ρ₀ t x - burgersHopfLaxPotential ρ₀ t x₀) +
          (burgersHopfLaxPotential ρ₀ t x₀ - burgersHopfLaxPotential ρ₀ t₀ x₀)| := by ring_nf
    _ ≤ |burgersHopfLaxPotential ρ₀ t x - burgersHopfLaxPotential ρ₀ t x₀| +
          |burgersHopfLaxPotential ρ₀ t x₀ - burgersHopfLaxPotential ρ₀ t₀ x₀| := abs_add_le _ _
    _ ≤ |x - x₀| + |t - t₀| / 4 := add_le_add hLipX hLipT
    _ < ε := by linarith

/-- Joint measurability of `Function.uncurry (burgersHopfLaxDensity ρ₀)` via upper
semicontinuity of `(t, x) ↦ burgersRightMaximizer ρ₀ t x` on `(0, ∞) × ℝ`. -/
lemma measurable_burgersHopfLaxDensity (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) :
    Measurable (Function.uncurry (burgersHopfLaxDensity ρ₀)) := by
  have hmeas_y : Measurable
      (fun p : ℝ × ℝ ↦ if 0 < p.1 then burgersRightMaximizer ρ₀ p.1 p.2 else 0) := by
    refine measurable_of_Ici fun a ↦ ?_
    have hpre : (fun p : ℝ × ℝ ↦ if 0 < p.1 then burgersRightMaximizer ρ₀ p.1 p.2 else 0) ⁻¹'
        Ici a =
        {p : ℝ × ℝ | 0 < p.1 ∧ a ≤ burgersRightMaximizer ρ₀ p.1 p.2} ∪
          {p : ℝ × ℝ | ¬ 0 < p.1 ∧ a ≤ 0} := by
      ext ⟨t, x⟩
      by_cases ht : 0 < t <;> by_cases ha : a ≤ 0 <;> simp [ht, ha, le_of_not_gt]
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · have hsub : {p : ℝ × ℝ | 0 < p.1 ∧ a ≤ burgersRightMaximizer ρ₀ p.1 p.2} =
          ⋃ n : ℕ, {p : ℝ × ℝ | (1 : ℝ) / ((n : ℝ) + 1) ≤ p.1 ∧
            a ≤ burgersRightMaximizer ρ₀ p.1 p.2} := by
        ext ⟨t, x⟩; simp only [mem_ofPred_eq, mem_iUnion]
        refine ⟨fun ⟨ht, ha⟩ ↦ ?_, fun ⟨n, htn, ha⟩ ↦
          ⟨(by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans_le htn, ha⟩⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
        exact ⟨n, hn.le, ha⟩
      rw [hsub]
      refine MeasurableSet.iUnion fun n ↦ IsClosed.measurableSet ?_
      rw [← isSeqClosed_iff_isClosed]
      intro u ⟨t, x⟩ hu hlim
      have hlim_t : Tendsto (fun k ↦ (u k).1) atTop (nhds t) :=
        continuous_fst.continuousAt.tendsto.comp hlim
      have hlim_x : Tendsto (fun k ↦ (u k).2) atTop (nhds x) :=
        continuous_snd.continuousAt.tendsto.comp hlim
      have htn : (1 : ℝ) / ((n : ℝ) + 1) ≤ t :=
        ge_of_tendsto hlim_t (Eventually.of_forall fun k ↦ (hu k).1)
      have ht : 0 < t := (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans_le htn
      refine ⟨htn, ?_⟩
      have hev : ∀ᶠ k in atTop, |(u k).2 - x| < 1 ∧ |(u k).1 - t| < 1 :=
        (hlim_x.eventually (Metric.ball_mem_nhds x zero_lt_one)).and
          (hlim_t.eventually (Metric.ball_mem_nhds t zero_lt_one))
      rw [eventually_atTop] at hev
      obtain ⟨K, hK⟩ := hev
      let u' : ℕ → ℝ × ℝ := fun k ↦ u (k + K)
      let yseq : ℕ → ℝ := fun k ↦ burgersRightMaximizer ρ₀ (u' k).1 (u' k).2
      have hpos' : ∀ k, 0 < (u' k).1 := fun k ↦
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)).trans_le (hu (k + K)).1
      have hB : ∀ k, yseq k ∈ Icc (-(|x| + |t| + 2)) (|x| + |t| + 2) := fun k ↦ by
        have hmem_k := (burgersRightMaximizer_mem_and_eq hmeas hmem (hpos' k) (u' k).2).1
        have hbound := hK (k + K) (Nat.le_add_left K k)
        have h1 : |(u' k).2| ≤ |x| + 1 := by
          have := abs_sub_abs_le_abs_sub (u' k).2 x; linarith [hbound.1]
        have h2 : |(u' k).1| ≤ |t| + 1 := by
          have := abs_sub_abs_le_abs_sub (u' k).1 t; linarith [hbound.2]
        have h3 := abs_le.mp h1
        have h4 := abs_le.mp h2
        exact ⟨by linarith [hmem_k.1], by linarith [hmem_k.2]⟩
      obtain ⟨y, _, φ, hφ_mono, hy_lim⟩ := isCompact_Icc.tendsto_subseq hB
      have hlim_u' : Tendsto (u' ∘ φ) atTop (nhds (t, x)) :=
        hlim.comp ((tendsto_add_atTop_nat K).comp hφ_mono.tendsto_atTop)
      have hlim_t' : Tendsto (fun k ↦ (u' (φ k)).1) atTop (nhds t) :=
        continuous_fst.continuousAt.tendsto.comp hlim_u'
      have hlim_x' : Tendsto (fun k ↦ (u' (φ k)).2) atTop (nhds x) :=
        continuous_snd.continuousAt.tendsto.comp hlim_u'
      have hay : a ≤ y := ge_of_tendsto hy_lim (Eventually.of_forall fun k ↦ (hu (φ k + K)).2)
      have hy_lo : x - t ≤ y := le_of_tendsto_of_tendsto (hlim_x'.sub hlim_t') hy_lim
        (Eventually.of_forall fun k ↦
          (burgersRightMaximizer_mem_and_eq hmeas hmem (hpos' (φ k)) (u' (φ k)).2).1.1)
      have hy_hi : y ≤ x + t := le_of_tendsto_of_tendsto hy_lim (hlim_x'.add hlim_t')
        (Eventually.of_forall fun k ↦
          (burgersRightMaximizer_mem_and_eq hmeas hmem (hpos' (φ k)) (u' (φ k)).2).1.2)
      have hLHS : Tendsto (fun k ↦ burgersInitialPotential ρ₀ (yseq (φ k)) -
            ((u' (φ k)).1 - ((u' (φ k)).2 - yseq (φ k))) ^ 2 / (4 * (u' (φ k)).1))
          atTop (nhds (burgersInitialPotential ρ₀ y - (t - (x - y)) ^ 2 / (4 * t))) := by
        refine ((continuous_burgersInitialPotential hmeas hmem).continuousAt.tendsto.comp
          hy_lim).sub ?_
        refine Tendsto.div ?_ (tendsto_const_nhds.mul hlim_t') (by positivity)
        exact (hlim_t'.sub (hlim_x'.sub hy_lim)).pow 2
      have hRHS : Tendsto (fun k ↦ burgersHopfLaxPotential ρ₀ (u' (φ k)).1 (u' (φ k)).2)
          atTop (nhds (burgersHopfLaxPotential ρ₀ t x)) := by
        have hwithin : Tendsto (u' ∘ φ) atTop (nhdsWithin (t, x) (Ioi (0 : ℝ) ×ˢ univ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_u'
            (Eventually.of_forall fun k ↦ ⟨hpos' (φ k), trivial⟩)
        exact (continuousOn_burgersHopfLaxPotential hmeas hmem (t, x) ⟨ht, trivial⟩).tendsto.comp
          hwithin
      have heq_seq : (fun k ↦ burgersInitialPotential ρ₀ (yseq (φ k)) -
            ((u' (φ k)).1 - ((u' (φ k)).2 - yseq (φ k))) ^ 2 / (4 * (u' (φ k)).1)) =
          (fun k ↦ burgersHopfLaxPotential ρ₀ (u' (φ k)).1 (u' (φ k)).2) :=
        funext fun k ↦ (burgersRightMaximizer_mem_and_eq hmeas hmem (hpos' (φ k)) (u' (φ k)).2).2
      rw [heq_seq] at hLHS
      have hmax_y : burgersInitialPotential ρ₀ y - (t - (x - y)) ^ 2 / (4 * t) =
          burgersHopfLaxPotential ρ₀ t x := tendsto_nhds_unique hLHS hRHS
      exact hay.trans (le_burgersRightMaximizer_of_max ⟨hy_lo, hy_hi⟩ hmax_y)
    · by_cases ha0 : a ≤ 0
      · have : {p : ℝ × ℝ | ¬ 0 < p.1 ∧ a ≤ 0} = (Prod.fst ⁻¹' Iic (0 : ℝ)) := by
          ext ⟨t, x⟩; simp [ha0]
        rw [this]
        exact measurableSet_Iic.preimage measurable_fst
      · have : {p : ℝ × ℝ | ¬ 0 < p.1 ∧ a ≤ 0} = ∅ := by
          ext ⟨t, x⟩; simp [ha0]
        rw [this]
        exact MeasurableSet.empty
  have heq : Function.uncurry (burgersHopfLaxDensity ρ₀) =
      fun p : ℝ × ℝ ↦ if 0 < p.1 then
        (1 - (p.2 - (if 0 < p.1 then burgersRightMaximizer ρ₀ p.1 p.2 else 0)) / p.1) / 2
      else ρ₀ p.2 := by
    ext ⟨t, x⟩
    simp only [Function.uncurry, burgersHopfLaxDensity_def]
    split_ifs <;> rfl
  rw [heq]
  refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst) ?_ (hmeas.comp measurable_snd)
  exact ((measurable_const.sub ((measurable_snd.sub hmeas_y).div measurable_fst)).div_const 2)

lemma burgersHopfLaxDensity_stepInitial {ρ₀ : ℝ → ℝ}
    (hstep : ∀ u : ℝ, ρ₀ u = if u ≤ 0 then 1 else 0) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    burgersHopfLaxDensity ρ₀ t u = tasepRarefactionDensity t u := by
  have hmeas : Measurable ρ₀ := by
    rw [show ρ₀ = fun v ↦ if v ≤ 0 then (1 : ℝ) else 0 from funext hstep]
    exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hmem : ∀ v, ρ₀ v ∈ Icc (0 : ℝ) 1 := fun v ↦ by
    rw [hstep v]; split_ifs <;> norm_num
  have hU0 : ∀ y, burgersInitialPotential ρ₀ y = min y 0 :=
    burgersInitialPotential_stepInitial hstep
  have hobj : ∀ y : ℝ, burgersInitialPotential ρ₀ y - (t - (u - y)) ^ 2 / (4 * t) =
      min y 0 - (t - (u - y)) ^ 2 / (4 * t) := fun y ↦ by rw [hU0 y]
  rw [burgersHopfLaxDensity_def, ite_eq_left ht, tasepRarefactionDensity_of_pos ht]
  by_cases h1 : u < -t
  · have hy : burgersRightMaximizer ρ₀ t u = u + t := by
      have hmax : ∀ y ∈ Icc (u - t) (u + t),
          burgersInitialPotential ρ₀ y - (t - (u - y)) ^ 2 / (4 * t) ≤
            burgersInitialPotential ρ₀ (u + t) - (t - (u - (u + t))) ^ 2 / (4 * t) := by
        intro y hy
        rw [hobj y, hobj (u + t), min_eq_left (by linarith [hy.2] : y ≤ 0),
          min_eq_left (by linarith : u + t ≤ 0)]
        have hsq : 0 ≤ (y - (u + t)) ^ 2 := sq_nonneg _
        have hid : (u + t - (t - (u - (u + t))) ^ 2 / (4 * t)) -
            (y - (t - (u - y)) ^ 2 / (4 * t)) = (y - (u + t)) ^ 2 / (4 * t) := by
          field_simp [ht.ne']; ring
        linarith [div_nonneg hsq (by linarith : 0 ≤ 4 * t)]
      have hUeq : burgersHopfLaxPotential ρ₀ t u =
          burgersInitialPotential ρ₀ (u + t) - (t - (u - (u + t))) ^ 2 / (4 * t) := by
        obtain ⟨y₀, hy₀, heq₀⟩ := exists_maximizer_burgersHopfLaxPotential hmeas hmem ht u
        exact le_antisymm (heq₀ ▸ hmax y₀ hy₀)
          (hopfLaxObj_le_burgersHopfLaxPotential hmeas hmem ht u (u + t))
      exact le_antisymm (burgersRightMaximizer_mem_and_eq hmeas hmem ht u).1.2
        (le_burgersRightMaximizer_of_max ⟨by linarith, le_rfl⟩ hUeq.symm)
    rw [hy]
    have hdiv : (1 - (u - (u + t)) / t) / 2 = 1 := by field_simp [ht.ne']; ring
    have h2 : 1 ≤ (1 - u / t) / 2 := by
      have : u / t < -1 := (div_lt_iff₀ ht).mpr (by linarith)
      linarith
    rw [hdiv, max_eq_right (by linarith), min_eq_left h2]
  · by_cases h2 : u ≤ t
    · have h0mem : (0 : ℝ) ∈ Icc (u - t) (u + t) := ⟨by linarith, by linarith⟩
      have hstrict : ∀ y ∈ Icc (u - t) (u + t), y ≠ 0 →
          burgersInitialPotential ρ₀ y - (t - (u - y)) ^ 2 / (4 * t) <
            burgersInitialPotential ρ₀ 0 - (t - (u - 0)) ^ 2 / (4 * t) := by
        intro y hy hne
        rw [hobj y, hobj 0, min_self]
        rcases lt_or_gt_of_ne hne with hyneg | hypos
        · rw [min_eq_left hyneg.le]
          have hid : (0 - (t - (u - 0)) ^ 2 / (4 * t)) - (y - (t - (u - y)) ^ 2 / (4 * t)) =
              (-y) * (2 * (t + u) - y) / (4 * t) := by field_simp [ht.ne']; ring
          have hpos : 0 < (-y) * (2 * (t + u) - y) / (4 * t) :=
            div_pos (mul_pos (by linarith) (by linarith [not_lt.mp h1])) (by linarith)
          linarith
        · rw [min_eq_right hypos.le]
          have hid : (0 - (t - (u - 0)) ^ 2 / (4 * t)) - (0 - (t - (u - y)) ^ 2 / (4 * t)) =
              y * (2 * (t - u) + y) / (4 * t) := by field_simp [ht.ne']; ring
          have hpos : 0 < y * (2 * (t - u) + y) / (4 * t) :=
            div_pos (mul_pos hypos (by linarith)) (by linarith)
          linarith
      have hy : burgersRightMaximizer ρ₀ t u = 0 := by
        have hm := burgersRightMaximizer_mem_and_eq hmeas hmem ht u
        by_contra hne
        have hlt := hstrict _ hm.1 hne
        have hle := hopfLaxObj_le_burgersHopfLaxPotential hmeas hmem ht u 0
        linarith [hm.2]
      rw [hy, sub_zero]
      have ha : 0 ≤ (1 - u / t) / 2 := by
        have : u / t ≤ 1 := (div_le_one ht).mpr h2; linarith
      have hb : (1 - u / t) / 2 ≤ 1 := by
        have : -1 ≤ u / t := (le_div_iff₀ ht).mpr (by linarith [not_lt.mp h1]); linarith
      rw [max_eq_right ha, min_eq_right hb]
    · have hgt : t < u := not_le.mp h2
      have hstrict : ∀ y ∈ Icc (u - t) (u + t), y ≠ u - t →
          burgersInitialPotential ρ₀ y - (t - (u - y)) ^ 2 / (4 * t) <
            burgersInitialPotential ρ₀ (u - t) - (t - (u - (u - t))) ^ 2 / (4 * t) := by
        intro y hy hne
        rw [hobj y, hobj (u - t), min_eq_right (by linarith [hy.1] : 0 ≤ y),
          min_eq_right (by linarith : 0 ≤ u - t)]
        have hpos : 0 < (y - (u - t)) ^ 2 / (4 * t) :=
          div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by linarith)
        have hid : (0 - (t - (u - (u - t))) ^ 2 / (4 * t)) - (0 - (t - (u - y)) ^ 2 / (4 * t)) =
            (y - (u - t)) ^ 2 / (4 * t) := by field_simp [ht.ne']; ring
        linarith
      have hy : burgersRightMaximizer ρ₀ t u = u - t := by
        have hm := burgersRightMaximizer_mem_and_eq hmeas hmem ht u
        by_contra hne
        have hlt := hstrict _ hm.1 hne
        have hle := hopfLaxObj_le_burgersHopfLaxPotential hmeas hmem ht u (u - t)
        linarith [hm.2]
      rw [hy]
      have hdiv : (1 - (u - (u - t)) / t) / 2 = 0 := by field_simp [ht.ne']; ring
      have hneg : (1 - u / t) / 2 ≤ 0 := by
        have : 1 < u / t := (one_lt_div ht).mpr hgt; linarith
      rw [hdiv, max_eq_left hneg, min_eq_right zero_le_one]

/-- Convex subgradient bounds for $G(x) = U(t, x) + x^2 / (4 t)$ with monotone slope
$g(x) = \rho(t, x) + x / (2 t) = \frac{1}{2} + y^*(t, x) / (2 t)$. -/
lemma burgersHopfLaxPotential_slope_bounds (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    (v - u) * (burgersHopfLaxDensity ρ₀ t u + u / (2 * t)) ≤
        (burgersHopfLaxPotential ρ₀ t v + v ^ 2 / (4 * t)) -
          (burgersHopfLaxPotential ρ₀ t u + u ^ 2 / (4 * t)) ∧
      (burgersHopfLaxPotential ρ₀ t v + v ^ 2 / (4 * t)) -
          (burgersHopfLaxPotential ρ₀ t u + u ^ 2 / (4 * t)) ≤
        (v - u) * (burgersHopfLaxDensity ρ₀ t v + v / (2 * t)) := by
  have hmu := burgersRightMaximizer_mem_and_eq hmeas hmem ht u
  have hmv := burgersRightMaximizer_mem_and_eq hmeas hmem ht v
  have hlow := hopfLaxObj_le_burgersHopfLaxPotential hmeas hmem ht v
    (burgersRightMaximizer ρ₀ t u)
  have hhigh := hopfLaxObj_le_burgersHopfLaxPotential hmeas hmem ht u
    (burgersRightMaximizer ρ₀ t v)
  have hgu : burgersHopfLaxDensity ρ₀ t u + u / (2 * t) =
      1 / 2 + burgersRightMaximizer ρ₀ t u / (2 * t) := by
    rw [burgersHopfLaxDensity_def, ite_eq_left ht]; field_simp [ht.ne']; ring
  have hgv : burgersHopfLaxDensity ρ₀ t v + v / (2 * t) =
      1 / 2 + burgersRightMaximizer ρ₀ t v / (2 * t) := by
    rw [burgersHopfLaxDensity_def, ite_eq_left ht]; field_simp [ht.ne']; ring
  rw [hgu, hgv]
  have hid1 : (v ^ 2 / (4 * t) - u ^ 2 / (4 * t)) -
      ((t - (v - burgersRightMaximizer ρ₀ t u)) ^ 2 / (4 * t) -
        (t - (u - burgersRightMaximizer ρ₀ t u)) ^ 2 / (4 * t)) =
      (v - u) * (1 / 2 + burgersRightMaximizer ρ₀ t u / (2 * t)) := by
    field_simp [ht.ne']; ring
  have hid2 : (v ^ 2 / (4 * t) - u ^ 2 / (4 * t)) -
      ((t - (v - burgersRightMaximizer ρ₀ t v)) ^ 2 / (4 * t) -
        (t - (u - burgersRightMaximizer ρ₀ t v)) ^ 2 / (4 * t)) =
      (v - u) * (1 / 2 + burgersRightMaximizer ρ₀ t v / (2 * t)) := by
    field_simp [ht.ne']; ring
  constructor <;> linarith

/-- Exact fundamental theorem of calculus for the Hopf–Lax potential:
$U(t, b) - U(t, a) = \int_a^b \rho(t, u)\,du$ for every $t > 0$ and $a, b \in \mathbb{R}$. -/
lemma burgersHopfLaxPotential_sub_eq_intervalIntegral (hmeas : Measurable ρ₀)
    (hmem : ∀ u, ρ₀ u ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    burgersHopfLaxPotential ρ₀ t b - burgersHopfLaxPotential ρ₀ t a =
      ∫ u in a..b, burgersHopfLaxDensity ρ₀ t u := by
  have hle_case : ∀ x₁ x₂ : ℝ, x₁ ≤ x₂ →
      burgersHopfLaxPotential ρ₀ t x₂ - burgersHopfLaxPotential ρ₀ t x₁ =
        ∫ u in x₁..x₂, burgersHopfLaxDensity ρ₀ t u := by
    intro x₁ x₂ hx12
    let G : ℝ → ℝ := fun x ↦ burgersHopfLaxPotential ρ₀ t x + x ^ 2 / (4 * t)
    let g : ℝ → ℝ := fun x ↦ burgersHopfLaxDensity ρ₀ t x + x / (2 * t)
    have hg_eq : ∀ u : ℝ, g u = 1 / 2 + burgersRightMaximizer ρ₀ t u / (2 * t) := fun u ↦ by
      dsimp only [g]
      rw [burgersHopfLaxDensity_def, ite_eq_left ht]
      field_simp [ht.ne']; ring
    have hg_mono : Monotone g := fun u v huv ↦ by
      rw [hg_eq u, hg_eq v]
      have hmy := monotone_burgersRightMaximizer hmeas hmem ht huv
      have hdiv := div_le_div_of_nonneg_right hmy (by positivity : (0 : ℝ) ≤ 2 * t)
      linarith
    have hG_bounds : ∀ u v : ℝ, u ≤ v →
        (v - u) * g u ≤ G v - G u ∧ G v - G u ≤ (v - u) * g v := fun u v _ ↦
      burgersHopfLaxPotential_slope_bounds hmeas hmem ht u v
    have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v ↦
      hg_mono.intervalIntegrable
    have hG_eq_int : G x₂ - G x₁ = ∫ u in x₁..x₂, g u := by
      rcases eq_or_lt_of_le hx12 with rfl | hlt
      · simp
      have hdiff_le : ∀ ε : ℝ, 0 < ε → |(G x₂ - G x₁) - ∫ u in x₁..x₂, g u| ≤ ε := by
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_gt ((x₂ - x₁) * (g x₂ - g x₁ + 1) / ε)
        have hn_pos : 0 < n := by
          by_contra h0
          have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
          subst hn0
          have hnn : 0 ≤ (x₂ - x₁) * (g x₂ - g x₁ + 1) / ε :=
            div_nonneg (mul_nonneg (sub_nonneg.mpr hx12) (by linarith [hg_mono hx12])) hε.le
          norm_num at hn; linarith
        have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        let h : ℝ := (x₂ - x₁) / (n : ℝ)
        have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) hn_r
        let x : ℕ → ℝ := fun k ↦ x₁ + (k : ℝ) * h
        have hx0 : x 0 = x₁ := by simp [x]
        have hxn : x n = x₂ := by
          dsimp only [x, h]; field_simp [hn_r.ne']; ring
        have hstep_x : ∀ k, x (k + 1) - x k = h := fun k ↦ by
          dsimp only [x]; push_cast; ring
        have hmono_x : ∀ k, x k ≤ x (k + 1) := fun k ↦ by linarith [hstep_x k]
        have hsum_G : G x₂ - G x₁ = ∑ k ∈ Finset.range n, (G (x (k + 1)) - G (x k)) := by
          rw [Finset.sum_range_sub (fun k ↦ G (x k)) n, hx0, hxn]
        have hsum_int : ∫ u in x₁..x₂, g u =
            ∑ k ∈ Finset.range n, ∫ u in (x k)..(x (k + 1)), g u := by
          rw [← hx0, ← hxn,
            intervalIntegral.sum_integral_adjacent_intervals (fun k _ ↦ hg_int _ _)]
        have hsum_err : ∑ k ∈ Finset.range n, h * (g (x (k + 1)) - g (x k)) =
            h * (g x₂ - g x₁) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ g (x k)) n, hx0, hxn]
        have hterm : ∀ k ∈ Finset.range n,
            |(G (x (k + 1)) - G (x k)) - ∫ u in (x k)..(x (k + 1)), g u| ≤
              h * (g (x (k + 1)) - g (x k)) := by
          intro k _
          have hbG := hG_bounds (x k) (x (k + 1)) (hmono_x k)
          rw [hstep_x k] at hbG
          have hlo_int : h * g (x k) ≤ ∫ u in (x k)..(x (k + 1)), g u := by
            have h1 := intervalIntegral.integral_mono_on (hmono_x k) intervalIntegrable_const
              (hg_int (x k) (x (k + 1))) (fun u hu ↦ hg_mono hu.1)
            simpa [hstep_x k, smul_eq_mul] using h1
          have hhi_int : ∫ u in (x k)..(x (k + 1)), g u ≤ h * g (x (k + 1)) := by
            have h1 := intervalIntegral.integral_mono_on (hmono_x k) (hg_int (x k) (x (k + 1)))
              intervalIntegrable_const (fun u hu ↦ hg_mono hu.2)
            simpa [hstep_x k, smul_eq_mul] using h1
          rw [abs_le]
          constructor <;> linarith [hbG.1, hbG.2]
        calc |(G x₂ - G x₁) - ∫ u in x₁..x₂, g u|
            = |∑ k ∈ Finset.range n,
                ((G (x (k + 1)) - G (x k)) - ∫ u in (x k)..(x (k + 1)), g u)| := by
                rw [hsum_G, hsum_int, ← Finset.sum_sub_distrib]
          _ ≤ ∑ k ∈ Finset.range n,
                |(G (x (k + 1)) - G (x k)) - ∫ u in (x k)..(x (k + 1)), g u| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range n, h * (g (x (k + 1)) - g (x k)) :=
                Finset.sum_le_sum hterm
          _ = h * (g x₂ - g x₁) := hsum_err
          _ ≤ (x₂ - x₁) * (g x₂ - g x₁ + 1) / (n : ℝ) := by
                dsimp only [h]
                rw [div_mul_eq_mul_div]
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hx12)) hn_r.le
          _ ≤ ε := by
                rw [div_le_iff₀ hn_r]
                have := (div_lt_iff₀ hε).mp hn
                linarith
      by_contra hne
      have hpos : 0 < |(G x₂ - G x₁) - ∫ u in x₁..x₂, g u| :=
        abs_pos.mpr (sub_ne_zero.mpr hne)
      have hle := hdiff_le (|(G x₂ - G x₁) - ∫ u in x₁..x₂, g u| / 2) (half_pos hpos)
      linarith
    have hρ_int : IntervalIntegrable (burgersHopfLaxDensity ρ₀ t) volume x₁ x₂ := by
      have hmeas_t : Measurable (burgersHopfLaxDensity ρ₀ t) :=
        (measurable_burgersHopfLaxDensity hmeas hmem).comp (measurable_const.prodMk measurable_id)
      exact intervalIntegrable_of_mem_Icc hmeas_t
        (fun u ↦ burgersHopfLaxDensity_mem_Icc hmeas hmem t u) x₁ x₂
    have hlin_int : IntervalIntegrable (fun u ↦ u / (2 * t)) volume x₁ x₂ :=
      (continuous_id.div_const (2 * t)).intervalIntegrable x₁ x₂
    have hlin_val : ∫ u in x₁..x₂, u / (2 * t) = (x₂ ^ 2 - x₁ ^ 2) / (4 * t) := by
      rw [intervalIntegral.integral_div, integral_id]
      field_simp [ht.ne']; ring
    have hsplit : ∫ u in x₁..x₂, g u =
        (∫ u in x₁..x₂, burgersHopfLaxDensity ρ₀ t u) + (x₂ ^ 2 - x₁ ^ 2) / (4 * t) := by
      dsimp only [g]
      rw [intervalIntegral.integral_add hρ_int hlin_int, hlin_val]
    dsimp only [G] at hG_eq_int
    linarith [hG_eq_int, hsplit,
      show x₂ ^ 2 / (4 * t) - x₁ ^ 2 / (4 * t) = (x₂ ^ 2 - x₁ ^ 2) / (4 * t) by ring]
  rcases le_total a b with hab | hba
  · exact hle_case a b hab
  · rw [intervalIntegral.integral_symm, ← hle_case b a hba]
    ring

end HopfLaxProperties

end HopfLaxDef

end ProbabilityTheory

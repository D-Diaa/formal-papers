module

public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import PaperLib.Probability.JumpDirichletHeatKernel.SubMarkovKernel

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Whole-Space Isotropic Stable Transition Density

This module constructs the whole-space isotropic $\alpha$-stable transition density
`ProbabilityTheory.isotropicStableKernel` on $\mathbb{R}^d$ ($d \ge 1$, $0 < \alpha \le 2$) by
Bochner subordination of `ProbabilityTheory.gaussianWholeSpaceKernel` against the
$(\alpha / 2)$-stable subordinator density `ProbabilityTheory.stableSubDensity` (reducing directly
to `ProbabilityTheory.gaussianWholeSpaceKernel` when $\alpha = 2$).

## Main declarations

* `ProbabilityTheory.isotropicStableKernel`: whole-space isotropic $\alpha$-stable transition
  density on $\mathbb{R}^d$.
* `ProbabilityTheory.isotropicStableKernel_eq_scaled_integral`: scaling representation via
  $\eta_\alpha(1, \cdot)$.
* `ProbabilityTheory.exists_isotropicStableKernel_le`,
  `ProbabilityTheory.exists_isotropicStableKernel_offDiag_le`: uniform on-diagonal (in time
  $[t, \infty)$) and off-diagonal (uniform across all $t \in \mathbb{R}$) upper bounds.
* `ProbabilityTheory.continuousOn_isotropicStableKernel`,
  `ProbabilityTheory.continuousOn_isotropicStableKernel_offDiag`: joint continuity on
  $(0, \infty) \times \mathbb{R}^d \times \mathbb{R}^d$ and across $t = 0$ off the diagonal.
* `ProbabilityTheory.integral_isotropicStableKernel_eq_one`,
  `ProbabilityTheory.chapmanKolmogorov_isotropicStableKernel`,
  `ProbabilityTheory.tendsto_integral_abs_sub_isotropicStableKernel`: conservativeness,
  Chapman–Kolmogorov semigroup identity, and $L^1$ continuity (Scheffé's lemma).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

/-- Whole-space isotropic $\alpha$-stable transition density on $\mathbb{R}^d$ ($d \ge 1$,
$0 < \alpha \le 2$): `gaussianWholeSpaceKernel` when $\alpha = 2$, and the Bochner subordination
$\int_0^\infty p^{\mathrm{BM}}_d(2 s, x, y)\,\eta_\alpha(t, s)\,ds$ for $t > 0$ (and $0$ for
$t \le 0$) when $\alpha < 2$. -/
noncomputable def isotropicStableKernel (d : ℕ) (α t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if α = 2 then gaussianWholeSpaceKernel t x y
  else if 0 < t then
    ∫ s in Ioi (0 : ℝ), gaussianWholeSpaceKernel (2 * s) x y * stableSubDensity α t s
  else 0

lemma isotropicStableKernel_def (d : ℕ) (α t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    isotropicStableKernel d α t x y =
      if α = 2 then gaussianWholeSpaceKernel t x y
      else if 0 < t then
        ∫ s in Ioi (0 : ℝ), gaussianWholeSpaceKernel (2 * s) x y * stableSubDensity α t s
      else 0 := rfl

@[simp]
lemma isotropicStableKernel_two (d : ℕ) :
    isotropicStableKernel d 2 = gaussianWholeSpaceKernel (d := d) := by
  ext t x y; simp [isotropicStableKernel]

lemma isotropicStableKernel_of_lt_two {d : ℕ} {α t : ℝ} (hα2 : α < 2) (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    isotropicStableKernel d α t x y =
      ∫ s in Ioi (0 : ℝ), gaussianWholeSpaceKernel (2 * s) x y * stableSubDensity α t s := by
  simp [isotropicStableKernel, hα2.ne, ht]

lemma isotropicStableKernel_of_nonpos {d : ℕ} (α : ℝ) {t : ℝ} (ht : t ≤ 0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    isotropicStableKernel d α t x y = 0 := by
  by_cases hα : α = 2
  · subst hα; simp [gaussianWholeSpaceKernel_of_nonpos ht]
  · simp [isotropicStableKernel, hα, not_lt.mpr ht]

@[simp]
lemma isotropicStableKernel_zero (d : ℕ) (α : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    isotropicStableKernel d α 0 x y = 0 :=
  isotropicStableKernel_of_nonpos α le_rfl x y

private lemma measurable_gaussianWholeSpaceKernel_uncurry {d : ℕ} :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianWholeSpaceKernel q.1 q.2.1 q.2.2) := by
  refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst) ?_ measurable_const
  simp_rw [TauCeti.heatKernel_apply]; fun_prop

private lemma gaussianWholeSpaceKernel_two_mul_le {d : ℕ} (s : ℝ) (hs : 0 < s)
    (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianWholeSpaceKernel (2 * s) x y ≤
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) := by
  calc gaussianWholeSpaceKernel (2 * s) x y
        ≤ gaussianWholeSpaceKernel (2 * s) x x := gaussianWholeSpaceKernel_le_onDiag (2 * s) x y
    _ = (4 * Real.pi * s) ^ (-(d : ℝ) / 2) := by
          rw [gaussianWholeSpaceKernel_of_pos (by positivity : 0 < 2 * s), sub_self,
            TauCeti.heatKernel_apply]
          simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
            zero_div, Real.exp_zero, mul_one, finrank_euclideanSpace_fin]
          congr 1; ring
    _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) :=
          Real.mul_rpow (by positivity) hs.le

private lemma gaussianWholeSpaceKernel_offDiag_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin d),
      δ ≤ ‖x - y‖ → gaussianWholeSpaceKernel t x y ≤ C := by
  have hCpos : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) * (1 + (d.factorial : ℝ)) *
      (2 / δ ^ 2) ^ ((d : ℝ) / 2) := by positivity
  refine ⟨(2 * Real.pi) ^ (-(d : ℝ) / 2) * (1 + (d.factorial : ℝ)) *
      (2 / δ ^ 2) ^ ((d : ℝ) / 2), hCpos, fun t x y hxy ↦ ?_⟩
  by_cases ht : 0 < t
  · rw [gaussianWholeSpaceKernel_of_pos ht, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
    have h4 : 4 * Real.pi * (t / 2) = 2 * Real.pi * t := by ring
    have h4' : 4 * (t / 2) = 2 * t := by ring
    rw [h4, h4', Real.mul_rpow (by positivity) ht.le]
    set u : ℝ := δ ^ 2 / (2 * t)
    have hu : 0 < u := by positivity
    have hpow_le : u ^ ((d : ℝ) / 2) ≤ (1 + (d.factorial : ℝ)) * Real.exp u := by
      have h1 : u ^ ((d : ℝ) / 2) ≤ 1 + u ^ d := by
        rcases le_or_gt u 1 with hu1 | hu1
        · calc u ^ ((d : ℝ) / 2) ≤ 1 := Real.rpow_le_one hu.le hu1 (by positivity)
            _ ≤ 1 + u ^ d := le_add_of_nonneg_right (pow_nonneg hu.le d)
        · calc u ^ ((d : ℝ) / 2) ≤ u ^ (d : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
            _ = u ^ d := Real.rpow_natCast u d
            _ ≤ 1 + u ^ d := le_add_of_nonneg_left zero_le_one
      have h2 : u ^ d ≤ Real.exp u * (d.factorial : ℝ) :=
        (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp u hu.le d)
      have h3 : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu.le
      nlinarith
    have hexp_le : Real.exp (-(‖x - y‖ ^ 2 / (2 * t))) ≤ Real.exp (-u) := by
      refine Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ?_ (by positivity)))
      exact pow_le_pow_left₀ hδ.le hxy 2
    have hinv_t : t ^ (-(d : ℝ) / 2) = u ^ ((d : ℝ) / 2) * (2 / δ ^ 2) ^ ((d : ℝ) / 2) := by
      have hmul : u * (2 / δ ^ 2) = t⁻¹ := by dsimp [u]; field_simp [hδ.ne', ht.ne']
      rw [← Real.mul_rpow hu.le (by positivity), hmul, Real.inv_rpow ht.le,
        ← Real.rpow_neg ht.le, neg_div]
    have hneg_div : -‖x - y‖ ^ 2 / (2 * t) = -(‖x - y‖ ^ 2 / (2 * t)) := neg_div _ _
    rw [hneg_div, hinv_t]
    calc (2 * Real.pi) ^ (-(d : ℝ) / 2) * (u ^ ((d : ℝ) / 2) * (2 / δ ^ 2) ^ ((d : ℝ) / 2)) *
            Real.exp (-(‖x - y‖ ^ 2 / (2 * t)))
          ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
              (((1 + (d.factorial : ℝ)) * Real.exp u) * (2 / δ ^ 2) ^ ((d : ℝ) / 2)) *
              Real.exp (-u) := by
            refine mul_le_mul ?_ hexp_le (Real.exp_pos _).le (by positivity)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_le (by positivity)) (by positivity)
      _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (1 + (d.factorial : ℝ)) *
            (2 / δ ^ 2) ^ ((d : ℝ) / 2) * (Real.exp u * Real.exp (-u)) := by ring
      _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (1 + (d.factorial : ℝ)) *
            (2 / δ ^ 2) ^ ((d : ℝ) / 2) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · rw [gaussianWholeSpaceKernel_of_nonpos (not_lt.mp ht)]; exact hCpos.le

private lemma gaussianWholeSpaceKernel_offDiag_le_mul_time {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ t > 0, ∀ x y : EuclideanSpace ℝ (Fin d),
      δ ≤ ‖x - y‖ → gaussianWholeSpaceKernel t x y ≤ C * t := by
  have hCpos : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) * (1 + ((d + 1).factorial : ℝ)) *
      (2 / δ ^ 2) ^ ((d : ℝ) / 2 + 1) := by positivity
  refine ⟨(2 * Real.pi) ^ (-(d : ℝ) / 2) * (1 + ((d + 1).factorial : ℝ)) *
      (2 / δ ^ 2) ^ ((d : ℝ) / 2 + 1), hCpos, fun t ht x y hxy ↦ ?_⟩
  rw [gaussianWholeSpaceKernel_of_pos ht, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
  have h4 : 4 * Real.pi * (t / 2) = 2 * Real.pi * t := by ring
  have h4' : 4 * (t / 2) = 2 * t := by ring
  rw [h4, h4', Real.mul_rpow (by positivity) ht.le]
  set u : ℝ := δ ^ 2 / (2 * t)
  have hu : 0 < u := by positivity
  have hpow_le : u ^ ((d : ℝ) / 2 + 1) ≤ (1 + ((d + 1).factorial : ℝ)) * Real.exp u := by
    have h1 : u ^ ((d : ℝ) / 2 + 1) ≤ 1 + u ^ (d + 1) := by
      rcases le_or_gt u 1 with hu1 | hu1
      · calc u ^ ((d : ℝ) / 2 + 1) ≤ 1 := Real.rpow_le_one hu.le hu1 (by positivity)
          _ ≤ 1 + u ^ (d + 1) := le_add_of_nonneg_right (pow_nonneg hu.le _)
      · calc u ^ ((d : ℝ) / 2 + 1) ≤ u ^ ((d + 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hu1.le (by push_cast; linarith)
          _ = u ^ (d + 1) := Real.rpow_natCast u (d + 1)
          _ ≤ 1 + u ^ (d + 1) := le_add_of_nonneg_left zero_le_one
    have h2 : u ^ (d + 1) ≤ Real.exp u * ((d + 1).factorial : ℝ) :=
      (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp u hu.le (d + 1))
    have h3 : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu.le
    nlinarith
  have hexp_le : Real.exp (-(‖x - y‖ ^ 2 / (2 * t))) ≤ Real.exp (-u) := by
    refine Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right ?_ (by positivity)))
    exact pow_le_pow_left₀ hδ.le hxy 2
  have hinv_t : t ^ (-(d : ℝ) / 2) =
      u ^ ((d : ℝ) / 2 + 1) * (2 / δ ^ 2) ^ ((d : ℝ) / 2 + 1) * t := by
    have hmul : u * (2 / δ ^ 2) = t⁻¹ := by dsimp [u]; field_simp [hδ.ne', ht.ne']
    rw [← Real.mul_rpow hu.le (by positivity), hmul, Real.inv_rpow ht.le,
      ← Real.rpow_neg ht.le, ← Real.rpow_add_one ht.ne']
    congr 1; ring
  have hneg_div : -‖x - y‖ ^ 2 / (2 * t) = -(‖x - y‖ ^ 2 / (2 * t)) := neg_div _ _
  rw [hneg_div, hinv_t]
  calc (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (u ^ ((d : ℝ) / 2 + 1) * (2 / δ ^ 2) ^ ((d : ℝ) / 2 + 1) * t) *
          Real.exp (-(‖x - y‖ ^ 2 / (2 * t)))
        ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) *
            (((1 + ((d + 1).factorial : ℝ)) * Real.exp u) *
              (2 / δ ^ 2) ^ ((d : ℝ) / 2 + 1) * t) *
            Real.exp (-u) := by
          refine mul_le_mul ?_ hexp_le (Real.exp_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow_le (by positivity)) ht.le) (by positivity)
    _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (1 + ((d + 1).factorial : ℝ)) *
          (2 / δ ^ 2) ^ ((d : ℝ) / 2 + 1) * t * (Real.exp u * Real.exp (-u)) := by ring
    _ = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (1 + ((d + 1).factorial : ℝ)) *
          (2 / δ ^ 2) ^ ((d : ℝ) / 2 + 1) * t := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma integrableOn_gaussian_mul_stableSubDensity {d : ℕ} {α t : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn
      (fun s : ℝ ↦ gaussianWholeSpaceKernel (2 * s) x y * stableSubDensity α t s)
      (Ioi 0) volume := by
  have hmeas : Measurable (fun s : ℝ ↦
      gaussianWholeSpaceKernel (2 * s) x y * stableSubDensity α t s) :=
    (measurable_gaussianWholeSpaceKernel_uncurry.comp
      ((measurable_const.mul measurable_id).prodMk (measurable_const (a := (x, y))))).mul
      (measurable_stableSubDensity α t)
  by_cases hd0 : d = 0
  · subst hd0
    refine ((integrableOn_stableSubDensity α t).const_mul 1).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hnn := mul_nonneg (gaussianWholeSpaceKernel_nonneg (2 * s) x y)
      (stableSubDensity_nonneg α t s)
    rw [Real.norm_of_nonneg hnn]
    have hle := gaussianWholeSpaceKernel_two_mul_le s hs x y
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one] at hle
    simpa [one_mul] using mul_le_mul_of_nonneg_right hle (stableSubDensity_nonneg α t s)
  · have hdpos : (0 : ℝ) < (d : ℝ) / 2 := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0); linarith
    refine ((integrableOn_rpow_neg_mul_stableSubDensity hα0 hα2 ht hdpos).const_mul
      ((4 * Real.pi) ^ (-(d : ℝ) / 2))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hnn := mul_nonneg (gaussianWholeSpaceKernel_nonneg (2 * s) x y)
      (stableSubDensity_nonneg α t s)
    rw [Real.norm_of_nonneg hnn, ← mul_assoc, ← neg_div]
    exact mul_le_mul_of_nonneg_right (gaussianWholeSpaceKernel_two_mul_le s hs x y)
      (stableSubDensity_nonneg α t s)

theorem isotropicStableKernel_eq_scaled_integral {d : ℕ} {α t : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    isotropicStableKernel d α t x y =
      ∫ s in Ioi (0 : ℝ),
        gaussianWholeSpaceKernel (2 * t ^ (2 / α) * s) x y * stableSubDensity α 1 s := by
  rw [isotropicStableKernel_of_lt_two hα2 ht,
    ← integral_stableSubMeasure_eq_setIntegral hα0 hα2 ht,
    ← stableSubMeasure_map_scale hα0 hα2 ht]
  have hscale_m : Measurable (fun s : ℝ ↦ t ^ (2 / α) * s) :=
    measurable_const.mul measurable_id
  have hmeas_g : Measurable (fun u : ℝ ↦ gaussianWholeSpaceKernel (2 * u) x y) :=
    measurable_gaussianWholeSpaceKernel_uncurry.comp
      ((measurable_const.mul measurable_id).prodMk (measurable_const (a := (x, y))))
  rw [integral_map hscale_m.aemeasurable hmeas_g.aestronglyMeasurable,
    integral_stableSubMeasure_eq_setIntegral hα0 hα2 one_pos]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [mul_assoc]

theorem isotropicStableKernel_nonneg {d : ℕ} (α t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ isotropicStableKernel d α t x y := by
  by_cases hα : α = 2
  · subst hα; rw [isotropicStableKernel_two]; exact gaussianWholeSpaceKernel_nonneg t x y
  · by_cases ht : 0 < t
    · simp only [isotropicStableKernel, hα, ht, ↓reduceIte]
      exact integral_nonneg fun s ↦
        mul_nonneg (gaussianWholeSpaceKernel_nonneg (2 * s) x y) (stableSubDensity_nonneg α t s)
    · rw [isotropicStableKernel_of_nonpos α (not_lt.mp ht)]

theorem isotropicStableKernel_pos {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 < isotropicStableKernel d α t x y := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · rw [isotropicStableKernel_two]; exact gaussianWholeSpaceKernel_pos ht x y
  · rw [isotropicStableKernel_of_lt_two hαlt ht]
    have hint := integrableOn_gaussian_mul_stableSubDensity hα0 hαlt ht x y
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun s ↦ mul_nonneg (gaussianWholeSpaceKernel_nonneg (2 * s) x y)
        (stableSubDensity_nonneg α t s)) hint]
    have hsupp : Ioi (0 : ℝ) ⊆ Function.support (fun s : ℝ ↦
        gaussianWholeSpaceKernel (2 * s) x y * stableSubDensity α t s) := fun s hs ↦
      (mul_pos (gaussianWholeSpaceKernel_pos (mul_pos two_pos hs) x y)
        ((stableSubDensity_pos_iff hα0 hαlt ht).mpr hs)).ne'
    have hvol : (0 : ℝ≥0∞) < volume.restrict (Ioi (0 : ℝ)) (Ioi 0) := by
      rw [Measure.restrict_apply_self]; simp
    exact lt_of_lt_of_le hvol (measure_mono hsupp)

theorem isotropicStableKernel_symm {d : ℕ} (α t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    isotropicStableKernel d α t x y = isotropicStableKernel d α t y x := by
  by_cases hα : α = 2
  · subst hα; rw [isotropicStableKernel_two]; exact gaussianWholeSpaceKernel_symm t x y
  · by_cases ht : 0 < t
    · simp only [isotropicStableKernel, hα, ht, ↓reduceIte]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [gaussianWholeSpaceKernel_symm]
    · rw [isotropicStableKernel_of_nonpos α (not_lt.mp ht),
        isotropicStableKernel_of_nonpos α (not_lt.mp ht)]

theorem isotropicStableKernel_translate {d : ℕ} (α t : ℝ)
    (x y v : EuclideanSpace ℝ (Fin d)) :
    isotropicStableKernel d α t (x + v) (y + v) = isotropicStableKernel d α t x y := by
  by_cases hα : α = 2
  · subst hα; rw [isotropicStableKernel_two]; exact gaussianWholeSpaceKernel_translate t x y v
  · by_cases ht : 0 < t
    · simp only [isotropicStableKernel, hα, ht, ↓reduceIte]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [gaussianWholeSpaceKernel_translate]
    · rw [isotropicStableKernel_of_nonpos α (not_lt.mp ht),
        isotropicStableKernel_of_nonpos α (not_lt.mp ht)]

theorem isotropicStableKernel_linearIsometryEquiv {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (α t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    isotropicStableKernel d α t (L x) (L y) = isotropicStableKernel d α t x y := by
  by_cases hα : α = 2
  · subst hα; rw [isotropicStableKernel_two]
    exact gaussianWholeSpaceKernel_linearIsometryEquiv L t x y
  · by_cases ht : 0 < t
    · simp only [isotropicStableKernel, hα, ht, ↓reduceIte]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [gaussianWholeSpaceKernel_linearIsometryEquiv]
    · rw [isotropicStableKernel_of_nonpos α (not_lt.mp ht),
        isotropicStableKernel_of_nonpos α (not_lt.mp ht)]

theorem isotropicStableKernel_le_onDiag {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    isotropicStableKernel d α t x y ≤ isotropicStableKernel d α t 0 0 := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · rw [isotropicStableKernel_two]
    calc gaussianWholeSpaceKernel t x y ≤ gaussianWholeSpaceKernel t x x :=
          gaussianWholeSpaceKernel_le_onDiag t x y
      _ = gaussianWholeSpaceKernel t (0 + x) (0 + x) := by simp
      _ = gaussianWholeSpaceKernel t 0 0 := gaussianWholeSpaceKernel_translate t 0 0 x
  · by_cases ht : 0 < t
    · rw [isotropicStableKernel_of_lt_two hαlt ht, isotropicStableKernel_of_lt_two hαlt ht]
      refine setIntegral_mono_on
        (integrableOn_gaussian_mul_stableSubDensity hα0 hαlt ht x y)
        (integrableOn_gaussian_mul_stableSubDensity hα0 hαlt ht 0 0) measurableSet_Ioi
        fun s _ ↦ mul_le_mul_of_nonneg_right ?_ (stableSubDensity_nonneg α t s)
      calc gaussianWholeSpaceKernel (2 * s) x y ≤ gaussianWholeSpaceKernel (2 * s) x x :=
            gaussianWholeSpaceKernel_le_onDiag (2 * s) x y
        _ = gaussianWholeSpaceKernel (2 * s) (0 + x) (0 + x) := by simp
        _ = gaussianWholeSpaceKernel (2 * s) 0 0 := gaussianWholeSpaceKernel_translate (2 * s) 0 0 x
    · rw [isotropicStableKernel_of_nonpos α (not_lt.mp ht),
        isotropicStableKernel_of_nonpos α (not_lt.mp ht)]

private lemma gaussianWholeSpaceKernel_onDiag_antitone {d : ℕ} {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    gaussianWholeSpaceKernel (d := d) t 0 0 ≤ gaussianWholeSpaceKernel (d := d) s 0 0 := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  rw [gaussianWholeSpaceKernel_of_pos ht, gaussianWholeSpaceKernel_of_pos hs, sub_self,
    TauCeti.heatKernel_apply, TauCeti.heatKernel_apply]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    zero_div, Real.exp_zero, mul_one, finrank_euclideanSpace_fin]
  rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  refine inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
  nlinarith [Real.pi_pos]

private lemma gaussianWholeSpaceKernel_onDiag_scale {d : ℕ} {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    gaussianWholeSpaceKernel (d := d) (2 * c * u) 0 0 =
      c ^ (-(d : ℝ) / 2) * gaussianWholeSpaceKernel (d := d) (2 * u) 0 0 := by
  rw [gaussianWholeSpaceKernel_of_pos (by positivity),
    gaussianWholeSpaceKernel_of_pos (by positivity), sub_self,
    TauCeti.heatKernel_apply, TauCeti.heatKernel_apply]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    zero_div, Real.exp_zero, mul_one, finrank_euclideanSpace_fin]
  rw [show 4 * Real.pi * (2 * c * u / 2) = c * (4 * Real.pi * (2 * u / 2)) by ring,
    Real.mul_rpow hc.le (by positivity)]

theorem isotropicStableKernel_onDiag_antitone {d : ℕ} {α s t : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hs : 0 < s) (hst : s ≤ t) :
    isotropicStableKernel d α t 0 0 ≤ isotropicStableKernel d α s 0 0 := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  rcases hα2.eq_or_lt with rfl | hαlt
  · rw [isotropicStableKernel_two]; exact gaussianWholeSpaceKernel_onDiag_antitone hs hst
  · rw [isotropicStableKernel_eq_scaled_integral hα0 hαlt ht,
      isotropicStableKernel_eq_scaled_integral hα0 hαlt hs]
    have hint_scaled (r : ℝ) (hr : 0 < r) : IntegrableOn (fun u : ℝ ↦
        gaussianWholeSpaceKernel (d := d) (2 * r ^ (2 / α) * u) 0 0 *
          stableSubDensity α 1 u) (Ioi 0) volume := by
      have hscale : 0 < r ^ (2 / α) := Real.rpow_pos_of_pos hr _
      refine IntegrableOn.congr_fun
        ((integrableOn_gaussian_mul_stableSubDensity hα0 hαlt one_pos
          (0 : EuclideanSpace ℝ (Fin d)) 0).const_mul ((r ^ (2 / α)) ^ (-(d : ℝ) / 2)))
        (fun u hu ↦ ?_) measurableSet_Ioi
      have hu' : 0 < u := hu
      rw [← mul_assoc, ← gaussianWholeSpaceKernel_onDiag_scale hscale hu']
    refine setIntegral_mono_on (hint_scaled t ht) (hint_scaled s hs) measurableSet_Ioi fun u hu ↦ ?_
    have hu' : 0 < u := hu
    refine mul_le_mul_of_nonneg_right ?_ (stableSubDensity_nonneg α 1 u)
    refine gaussianWholeSpaceKernel_onDiag_antitone (by positivity) ?_
    have hpow : s ^ (2 / α) ≤ t ^ (2 / α) :=
      Real.rpow_le_rpow hs.le hst (by positivity)
    nlinarith

theorem exists_isotropicStableKernel_le {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (ht : 0 < t) :
    ∃ M > 0, ∀ s ≥ t, ∀ x y : EuclideanSpace ℝ (Fin d),
      isotropicStableKernel d α s x y ≤ M :=
  ⟨isotropicStableKernel d α t 0 0, isotropicStableKernel_pos hα0 hα2 ht 0 0, fun s hs x y ↦
    (isotropicStableKernel_le_onDiag hα0 hα2 s x y).trans
      (isotropicStableKernel_onDiag_antitone hα0 hα2 ht hs)⟩

theorem exists_isotropicStableKernel_offDiag_le {d : ℕ} {α δ : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hδ : 0 < δ) :
    ∃ C > 0, ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin d),
      δ ≤ ‖x - y‖ → isotropicStableKernel d α t x y ≤ C := by
  obtain ⟨C, hC, hgauss⟩ := gaussianWholeSpaceKernel_offDiag_le (d := d) hδ
  refine ⟨C, hC, fun t x y hxy ↦ ?_⟩
  rcases hα2.eq_or_lt with rfl | hαlt
  · rw [isotropicStableKernel_two]; exact hgauss t x y hxy
  · by_cases ht : 0 < t
    · rw [isotropicStableKernel_of_lt_two hαlt ht]
      calc ∫ s in Ioi (0 : ℝ), gaussianWholeSpaceKernel (2 * s) x y * stableSubDensity α t s
            ≤ ∫ s in Ioi (0 : ℝ), C * stableSubDensity α t s :=
              setIntegral_mono_on (integrableOn_gaussian_mul_stableSubDensity hα0 hαlt ht x y)
                ((integrableOn_stableSubDensity α t).const_mul C) measurableSet_Ioi
                fun s _ ↦ mul_le_mul_of_nonneg_right (hgauss (2 * s) x y hxy)
                  (stableSubDensity_nonneg α t s)
        _ = C := by rw [integral_const_mul, setIntegral_stableSubDensity_Ioi hα0 hαlt ht, mul_one]
    · rw [isotropicStableKernel_of_nonpos α (not_lt.mp ht)]; exact hC.le

private lemma continuousOn_gaussianWholeSpaceKernel {d : ℕ} :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianWholeSpaceKernel q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ (univ ×ˢ univ)) := by
  have hcont : ContinuousOn (fun q :
      ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      TauCeti.heatKernel (q.1 / 2) (q.2.1 - q.2.2)) (Ioi 0 ×ˢ (univ ×ˢ univ)) := by
    simp_rw [TauCeti.heatKernel_apply]
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.rpow_const (by fun_prop) fun q hq ↦ Or.inl ?_
      have ht0 : 0 < q.1 := hq.1; positivity
    · refine Real.continuous_exp.comp_continuousOn ?_
      refine ContinuousOn.div ?_ (by fun_prop) fun q hq ↦ ?_
      · exact (((continuous_fst.comp continuous_snd).sub
          (continuous_snd.comp continuous_snd)).norm.pow 2).neg.continuousOn
      · have ht0 : 0 < q.1 := hq.1; positivity
  exact hcont.congr fun q hq ↦ gaussianWholeSpaceKernel_of_pos hq.1 _ _

theorem continuousOn_isotropicStableKernel {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      isotropicStableKernel d α q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ (univ ×ˢ univ)) := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · simpa only [isotropicStableKernel_two] using continuousOn_gaussianWholeSpaceKernel (d := d)
  · intro q₀ hq₀
    have ht₀ : 0 < q₀.1 := hq₀.1
    refine ContinuousAt.continuousWithinAt ?_
    let N : Set (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      Ioi (q₀.1 / 2) ×ˢ (univ ×ˢ univ)
    have hN_nhds : N ∈ 𝓝 q₀ :=
      (isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)).mem_nhds ⟨half_lt_self ht₀, trivial, trivial⟩
    have hscale_half : 0 < (q₀.1 / 2) ^ (2 / α) := Real.rpow_pos_of_pos (half_pos ht₀) _
    let bound : ℝ → ℝ := fun s ↦
      gaussianWholeSpaceKernel (d := d) (2 * (q₀.1 / 2) ^ (2 / α) * s) 0 0 *
        stableSubDensity α 1 s
    have hbound_int : IntegrableOn bound (Ioi 0) volume := by
      have hfac_int : IntegrableOn (fun s : ℝ ↦
          ((q₀.1 / 2) ^ (2 / α)) ^ (-(d : ℝ) / 2) *
            (gaussianWholeSpaceKernel (d := d) (2 * s) 0 0 * stableSubDensity α 1 s))
          (Ioi 0) volume :=
        (integrableOn_gaussian_mul_stableSubDensity hα0 hαlt one_pos 0 0).const_mul _
      refine hfac_int.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
      have hs' : 0 < s := hs
      dsimp only [bound]
      rw [← mul_assoc, ← gaussianWholeSpaceKernel_onDiag_scale hscale_half hs']
    have hcont_int : ContinuousAt (fun q :
        ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∫ s in Ioi (0 : ℝ),
          gaussianWholeSpaceKernel (2 * q.1 ^ (2 / α) * s) q.2.1 q.2.2 *
            stableSubDensity α 1 s) q₀ := by
      refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
      · filter_upwards [hN_nhds] with q _
        have hm : Measurable (fun s : ℝ ↦
            gaussianWholeSpaceKernel (2 * q.1 ^ (2 / α) * s) q.2.1 q.2.2) :=
          measurable_gaussianWholeSpaceKernel_uncurry.comp
            ((measurable_const.mul measurable_id).prodMk measurable_const)
        exact (hm.mul (measurable_stableSubDensity α 1)).aestronglyMeasurable
      · filter_upwards [hN_nhds] with q hq
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs' : 0 < s := hs
        have hq1 : q₀.1 / 2 < q.1 := hq.1
        have hnn := mul_nonneg
          (gaussianWholeSpaceKernel_nonneg (2 * q.1 ^ (2 / α) * s) q.2.1 q.2.2)
          (stableSubDensity_nonneg α 1 s)
        rw [Real.norm_of_nonneg hnn]
        refine mul_le_mul_of_nonneg_right ?_ (stableSubDensity_nonneg α 1 s)
        calc gaussianWholeSpaceKernel (2 * q.1 ^ (2 / α) * s) q.2.1 q.2.2
              ≤ gaussianWholeSpaceKernel (2 * q.1 ^ (2 / α) * s) 0 0 := by
                calc _ ≤ gaussianWholeSpaceKernel (2 * q.1 ^ (2 / α) * s) q.2.1 q.2.1 :=
                      gaussianWholeSpaceKernel_le_onDiag _ _ _
                  _ = gaussianWholeSpaceKernel (2 * q.1 ^ (2 / α) * s) (0 + q.2.1) (0 + q.2.1) :=
                      by simp
                  _ = _ := gaussianWholeSpaceKernel_translate _ 0 0 q.2.1
          _ ≤ gaussianWholeSpaceKernel (2 * (q₀.1 / 2) ^ (2 / α) * s) 0 0 := by
                refine gaussianWholeSpaceKernel_onDiag_antitone (by positivity) ?_
                have hpow : (q₀.1 / 2) ^ (2 / α) ≤ q.1 ^ (2 / α) :=
                  Real.rpow_le_rpow (half_pos ht₀).le hq1.le (by positivity)
                nlinarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs' : 0 < s := hs
        let g : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
            ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
          fun q ↦ (2 * q.1 ^ (2 / α) * s, q.2.1, q.2.2)
        have hmap : ContinuousAt g q₀ :=
          ((continuousAt_const.mul
            (continuousAt_fst.rpow_const (Or.inl ht₀.ne'))).mul continuousAt_const).prodMk
            ((continuous_fst.comp continuous_snd).continuousAt.prodMk
              (continuous_snd.comp continuous_snd).continuousAt)
        have hmem : g q₀ ∈ Ioi (0 : ℝ) ×ˢ (univ ×ˢ univ) :=
          ⟨mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos ht₀ _)) hs', trivial, trivial⟩
        have hgc : ContinuousAt (fun q :
            ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            gaussianWholeSpaceKernel q.1 q.2.1 q.2.2) (g q₀) :=
          continuousOn_gaussianWholeSpaceKernel.continuousAt
            ((isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)).mem_nhds hmem)
        exact (ContinuousAt.comp (f := g) hgc hmap).mul continuousAt_const
    refine hcont_int.congr ?_
    filter_upwards [hN_nhds] with q hq
    exact (isotropicStableKernel_eq_scaled_integral hα0 hαlt
      (lt_trans (half_pos ht₀) hq.1) q.2.1 q.2.2).symm

private lemma norm_sub_ge_half_of_mem_balls {d : ℕ} {x₀ y₀ x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.ball x₀ (‖x₀ - y₀‖ / 4)) (hy : y ∈ Metric.ball y₀ (‖x₀ - y₀‖ / 4)) :
    ‖x₀ - y₀‖ / 2 ≤ ‖x - y‖ := by
  have hdx : ‖x - x₀‖ < ‖x₀ - y₀‖ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hdy : ‖y - y₀‖ < ‖x₀ - y₀‖ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have htri : ‖x₀ - y₀‖ ≤ ‖x₀ - x‖ + ‖x - y‖ + ‖y - y₀‖ := by
    calc ‖x₀ - y₀‖
          = ‖(x₀ - x) + (x - y) + (y - y₀)‖ := by abel_nf
      _ ≤ ‖(x₀ - x) + (x - y)‖ + ‖y - y₀‖ := norm_add_le _ _
      _ ≤ ‖x₀ - x‖ + ‖x - y‖ + ‖y - y₀‖ := by gcongr; exact norm_add_le _ _
  rw [norm_sub_rev x₀ x] at htri
  linarith

private lemma continuousOn_gaussianWholeSpaceKernel_offDiag {d : ℕ} :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      gaussianWholeSpaceKernel q.1 q.2.1 q.2.2)
      (univ ×ˢ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 ≠ p.2}) := by
  intro q₀ hq₀
  refine ContinuousAt.continuousWithinAt ?_
  by_cases ht₀ : 0 < q₀.1
  · exact continuousOn_gaussianWholeSpaceKernel.continuousAt
      ((isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)).mem_nhds ⟨ht₀, trivial, trivial⟩)
  · have ht₀le : q₀.1 ≤ 0 := not_lt.mp ht₀
    have hval0 : gaussianWholeSpaceKernel q₀.1 q₀.2.1 q₀.2.2 = 0 :=
      gaussianWholeSpaceKernel_of_nonpos ht₀le _ _
    have hne : q₀.2.1 ≠ q₀.2.2 := hq₀.2
    have hnorm : 0 < ‖q₀.2.1 - q₀.2.2‖ := norm_sub_pos_iff.mpr hne
    set δ : ℝ := ‖q₀.2.1 - q₀.2.2‖ / 2
    have hδ : 0 < δ := half_pos hnorm
    obtain ⟨C, hC, hbound⟩ := gaussianWholeSpaceKernel_offDiag_le_mul_time (d := d) hδ
    rw [ContinuousAt, hval0, Metric.tendsto_nhds]
    intro ε hε
    have hnhds : Iio (ε / C) ×ˢ
        (Metric.ball q₀.2.1 (‖q₀.2.1 - q₀.2.2‖ / 4) ×ˢ
          Metric.ball q₀.2.2 (‖q₀.2.1 - q₀.2.2‖ / 4)) ∈ 𝓝 q₀ := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact Filter.prod_mem_prod
        (isOpen_Iio.mem_nhds (lt_of_le_of_lt ht₀le (div_pos hε hC)))
        (Filter.prod_mem_prod
          (Metric.ball_mem_nhds _ (by positivity))
          (Metric.ball_mem_nhds _ (by positivity)))
    filter_upwards [hnhds] with q hq
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _)]
    by_cases hqt : 0 < q.1
    · have hdist : δ ≤ ‖q.2.1 - q.2.2‖ := norm_sub_ge_half_of_mem_balls hq.2.1 hq.2.2
      calc gaussianWholeSpaceKernel q.1 q.2.1 q.2.2 ≤ C * q.1 := hbound q.1 hqt q.2.1 q.2.2 hdist
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hq.1 hC
        _ = ε := mul_div_cancel₀ ε hC.ne'
    · rw [gaussianWholeSpaceKernel_of_nonpos (not_lt.mp hqt)]; exact hε

theorem continuousOn_isotropicStableKernel_offDiag {d : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      isotropicStableKernel d α q.1 q.2.1 q.2.2)
      (univ ×ˢ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 ≠ p.2}) := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · simpa only [isotropicStableKernel_two] using
      continuousOn_gaussianWholeSpaceKernel_offDiag (d := d)
  · intro q₀ hq₀
    refine ContinuousAt.continuousWithinAt ?_
    by_cases ht₀ : 0 < q₀.1
    · exact (continuousOn_isotropicStableKernel hα0 hα2).continuousAt
        ((isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)).mem_nhds ⟨ht₀, trivial, trivial⟩)
    · have hne : q₀.2.1 ≠ q₀.2.2 := hq₀.2
      have hnorm : 0 < ‖q₀.2.1 - q₀.2.2‖ := norm_sub_pos_iff.mpr hne
      set δ : ℝ := ‖q₀.2.1 - q₀.2.2‖ / 2
      have hδ : 0 < δ := half_pos hnorm
      obtain ⟨C, _, hgauss⟩ := gaussianWholeSpaceKernel_offDiag_le (d := d) hδ
      let scale : ℝ → ℝ := fun t ↦ if 0 < t then t ^ (2 / α) else 0
      have hscale_cont : Continuous scale := by
        have hm : Continuous (fun t : ℝ ↦ (max t 0) ^ (2 / α)) :=
          (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)
        refine hm.congr fun t ↦ ?_
        by_cases ht : 0 < t
        · simp [scale, ht, max_eq_left ht.le]
        · simp [scale, ht, max_eq_right (not_lt.mp ht),
            Real.zero_rpow (by positivity : (2 / α) ≠ 0)]
      have hN_nhds : univ ×ˢ
          (Metric.ball q₀.2.1 (‖q₀.2.1 - q₀.2.2‖ / 4) ×ˢ
            Metric.ball q₀.2.2 (‖q₀.2.1 - q₀.2.2‖ / 4)) ∈ 𝓝 q₀ := by
        rw [nhds_prod_eq, nhds_prod_eq]
        exact Filter.prod_mem_prod Filter.univ_mem
          (Filter.prod_mem_prod
            (Metric.ball_mem_nhds _ (by positivity))
            (Metric.ball_mem_nhds _ (by positivity)))
      have hcont_int : ContinuousAt (fun q :
          ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ∫ s in Ioi (0 : ℝ),
            gaussianWholeSpaceKernel (2 * scale q.1 * s) q.2.1 q.2.2 *
              stableSubDensity α 1 s) q₀ := by
        refine continuousAt_of_dominated (bound := fun s ↦ C * stableSubDensity α 1 s) ?_ ?_
          ((integrableOn_stableSubDensity α 1).const_mul C) ?_
        · filter_upwards [hN_nhds] with q _
          have hm : Measurable (fun s : ℝ ↦
              gaussianWholeSpaceKernel (2 * scale q.1 * s) q.2.1 q.2.2) :=
            measurable_gaussianWholeSpaceKernel_uncurry.comp
              ((measurable_const.mul measurable_id).prodMk measurable_const)
          exact (hm.mul (measurable_stableSubDensity α 1)).aestronglyMeasurable
        · filter_upwards [hN_nhds] with q hq
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
          have hdist : δ ≤ ‖q.2.1 - q.2.2‖ := norm_sub_ge_half_of_mem_balls hq.2.1 hq.2.2
          rw [Real.norm_of_nonneg (mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _)
            (stableSubDensity_nonneg α 1 s))]
          exact mul_le_mul_of_nonneg_right (hgauss _ _ _ hdist) (stableSubDensity_nonneg α 1 s)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
          let g : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
              ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
            fun q ↦ (2 * scale q.1 * s, q.2.1, q.2.2)
          have hmap : ContinuousAt g q₀ :=
            ((continuousAt_const.mul (hscale_cont.continuousAt.comp continuousAt_fst)).mul
              continuousAt_const).prodMk
              ((continuous_fst.comp continuous_snd).continuousAt.prodMk
                (continuous_snd.comp continuous_snd).continuousAt)
          have hopen : IsOpen ((univ : Set ℝ) ×ˢ
              {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 ≠ p.2}) :=
            isOpen_univ.prod (isOpen_ne_fun continuous_fst continuous_snd)
          have hgc : ContinuousAt (fun q :
              ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              gaussianWholeSpaceKernel q.1 q.2.1 q.2.2) (g q₀) :=
            continuousOn_gaussianWholeSpaceKernel_offDiag.continuousAt
              (hopen.mem_nhds ⟨trivial, hne⟩)
          exact (ContinuousAt.comp (f := g) hgc hmap).mul continuousAt_const
      refine hcont_int.congr (Eventually.of_forall fun q ↦ ?_)
      by_cases hqt : 0 < q.1
      · simp only [scale, hqt, ↓reduceIte]
        exact (isotropicStableKernel_eq_scaled_integral hα0 hαlt hqt q.2.1 q.2.2).symm
      · simp only [scale, hqt, ↓reduceIte, mul_zero, zero_mul, gaussianWholeSpaceKernel_zero,
          integral_zero]
        exact (isotropicStableKernel_of_nonpos α (not_lt.mp hqt) q.2.1 q.2.2).symm

theorem measurable_isotropicStableKernel {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      isotropicStableKernel d α q.1 q.2.1 q.2.2) := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    Ioi 0 ×ˢ (univ ×ˢ univ)
  have hS : MeasurableSet S := measurableSet_Ioi.prod (MeasurableSet.univ.prod MeasurableSet.univ)
  classical
  have hpw := (continuousOn_isotropicStableKernel (d := d) hα0 hα2).measurable_piecewise
    (g := fun _ ↦ (0 : ℝ)) continuousOn_const hS
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        isotropicStableKernel d α q.1 q.2.1 q.2.2) =
      S.piecewise (fun q ↦ isotropicStableKernel d α q.1 q.2.1 q.2.2) (fun _ ↦ (0 : ℝ)) := by
    ext q
    by_cases hq : q ∈ S
    · simp [Set.piecewise, hq]
    · have hle : q.1 ≤ 0 := by
        by_contra hlt; exact hq ⟨not_le.mp hlt, trivial, trivial⟩
      simp [Set.piecewise, hq, isotropicStableKernel_of_nonpos α hle]
  rw [heq]
  exact hpw

private lemma lintegral_ofReal_isotropicStableKernel {d : ℕ} {α t : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, ENNReal.ofReal (isotropicStableKernel d α t x y) = 1 := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · rw [isotropicStableKernel_two]
    have hint : Integrable (fun y ↦ gaussianWholeSpaceKernel t x y) :=
      Integrable.of_integral_ne_zero
        (by rw [integral_gaussianWholeSpaceKernel_eq_one ht x]; norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y ↦ gaussianWholeSpaceKernel_nonneg t x y),
      integral_gaussianWholeSpaceKernel_eq_one ht x, ENNReal.ofReal_one]
  · have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ENNReal.ofReal (gaussianWholeSpaceKernel (2 * p.2) x p.1 * stableSubDensity α t p.2)) :=
      ((measurable_gaussianWholeSpaceKernel_uncurry.comp
        ((measurable_const.mul measurable_snd).prodMk
          (measurable_const.prodMk measurable_fst))).mul
        ((measurable_stableSubDensity α t).comp measurable_snd)).ennreal_ofReal
    have hstep : ∀ y : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (isotropicStableKernel d α t x y) =
          ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (gaussianWholeSpaceKernel (2 * s) x y * stableSubDensity α t s) := by
      intro y
      rw [isotropicStableKernel_of_lt_two hαlt ht,
        ofReal_integral_eq_lintegral_ofReal
          (integrableOn_gaussian_mul_stableSubDensity hα0 hαlt ht x y)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦
            mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) (stableSubDensity_nonneg α t s))]
    simp_rw [hstep]
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    have hinner : ∀ s ∈ Ioi (0 : ℝ),
        (∫⁻ y : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * s) x y * stableSubDensity α t s)) =
          ENNReal.ofReal (stableSubDensity α t s) := by
      intro s hs
      have hs2 : 0 < 2 * s := mul_pos two_pos hs
      have hmul : ∀ y, ENNReal.ofReal (gaussianWholeSpaceKernel (2 * s) x y *
            stableSubDensity α t s) =
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * s) x y) *
            ENNReal.ofReal (stableSubDensity α t s) := fun y ↦
        ENNReal.ofReal_mul (gaussianWholeSpaceKernel_nonneg _ _ _)
      simp_rw [hmul]
      have hm_y : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * s) x y)) :=
        (measurable_gaussianWholeSpaceKernel_uncurry.comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal
      rw [lintegral_mul_const _ hm_y]
      have hint_g : Integrable (fun y ↦ gaussianWholeSpaceKernel (2 * s) x y) :=
        Integrable.of_integral_ne_zero
          (by rw [integral_gaussianWholeSpaceKernel_eq_one hs2 x]; norm_num)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_g
          (ae_of_all _ fun y ↦ gaussianWholeSpaceKernel_nonneg _ _ _),
        integral_gaussianWholeSpaceKernel_eq_one hs2 x, ENNReal.ofReal_one, one_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_stableSubDensity α t)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ stableSubDensity_nonneg α t s),
      setIntegral_stableSubDensity_Ioi hα0 hαlt ht, ENNReal.ofReal_one]

theorem integrable_isotropicStableKernel {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ isotropicStableKernel d α t x y) := by
  have hm : Measurable (fun y ↦ isotropicStableKernel d α t x y) :=
    (measurable_isotropicStableKernel hα0 hα2).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun y ↦ ‖isotropicStableKernel d α t x y‖ₑ) =
      fun y ↦ ENNReal.ofReal (isotropicStableKernel d α t x y) := by
    ext y; exact Real.eNorm_eq_ofReal (isotropicStableKernel_nonneg α t x y)
  rw [heq, lintegral_ofReal_isotropicStableKernel hα0 hα2 ht x]
  exact ENNReal.one_lt_top

theorem integral_isotropicStableKernel_eq_one {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y, isotropicStableKernel d α t x y = 1 := by
  have h := lintegral_ofReal_isotropicStableKernel hα0 hα2 ht x
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_isotropicStableKernel hα0 hα2 ht x)
    (ae_of_all _ fun y ↦ isotropicStableKernel_nonneg α t x y)] at h
  have hnn : 0 ≤ ∫ y, isotropicStableKernel d α t x y :=
    integral_nonneg fun y ↦ isotropicStableKernel_nonneg α t x y
  exact (ENNReal.ofReal_eq_ofReal_iff hnn zero_le_one).mp (by simpa using h)

theorem chapmanKolmogorov_isotropicStableKernel {d : ℕ} {α s t : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hs : 0 < s) (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    isotropicStableKernel d α (s + t) x y =
      ∫ z, isotropicStableKernel d α s x z * isotropicStableKernel d α t z y := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · rw [isotropicStableKernel_two]
    exact chapmanKolmogorov_gaussianWholeSpaceKernel hs ht x y
  · have hprod_int : Integrable (fun z ↦
        isotropicStableKernel d α s x z * isotropicStableKernel d α t z y) := by
      obtain ⟨M, _, hM⟩ := exists_isotropicStableKernel_le (d := d) hα0 hα2 ht
      have hmt : Measurable (fun z ↦ isotropicStableKernel d α t z y) :=
        (measurable_isotropicStableKernel hα0 hα2).comp
          (measurable_const.prodMk (measurable_id.prodMk measurable_const))
      refine ((integrable_isotropicStableKernel hα0 hα2 hs x).mul_const M).mono'
        ((integrable_isotropicStableKernel hα0 hα2 hs x).aestronglyMeasurable.mul
          hmt.aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (isotropicStableKernel_nonneg α s x z)
        (isotropicStableKernel_nonneg α t z y))]
      exact mul_le_mul_of_nonneg_left (hM t le_rfl z y) (isotropicStableKernel_nonneg α s x z)
    have hnn_lhs : 0 ≤ isotropicStableKernel d α (s + t) x y :=
      isotropicStableKernel_nonneg α (s + t) x y
    have hnn_rhs : 0 ≤ ∫ z, isotropicStableKernel d α s x z * isotropicStableKernel d α t z y :=
      integral_nonneg fun z ↦ mul_nonneg (isotropicStableKernel_nonneg α s x z)
        (isotropicStableKernel_nonneg α t z y)
    refine (ENNReal.ofReal_eq_ofReal_iff hnn_lhs hnn_rhs).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hprod_int (ae_of_all _ fun z ↦
      mul_nonneg (isotropicStableKernel_nonneg α s x z) (isotropicStableKernel_nonneg α t z y))]
    have hm_g := measurable_gaussianWholeSpaceKernel_uncurry (d := d)
    have hstep_z (z : EuclideanSpace ℝ (Fin d)) :
        ENNReal.ofReal (isotropicStableKernel d α s x z * isotropicStableKernel d α t z y) =
          ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
            ENNReal.ofReal ((gaussianWholeSpaceKernel (2 * u) x z *
              gaussianWholeSpaceKernel (2 * v) z y) *
              (stableSubDensity α s u * stableSubDensity α t v)) := by
      rw [ENNReal.ofReal_mul (isotropicStableKernel_nonneg α s x z),
        isotropicStableKernel_of_lt_two hαlt hs, isotropicStableKernel_of_lt_two hαlt ht,
        ofReal_integral_eq_lintegral_ofReal
          (integrableOn_gaussian_mul_stableSubDensity hα0 hαlt hs x z)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦
            mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) (stableSubDensity_nonneg α s u)),
        ofReal_integral_eq_lintegral_ofReal
          (integrableOn_gaussian_mul_stableSubDensity hα0 hαlt ht z y)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun v _ ↦
            mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _) (stableSubDensity_nonneg α t v))]
      have hm_u : Measurable (fun u : ℝ ↦
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * u) x z * stableSubDensity α s u)) :=
        ((hm_g.comp ((measurable_const.mul measurable_id).prodMk
          (measurable_const (a := (x, z))))).mul
          (measurable_stableSubDensity α s)).ennreal_ofReal
      rw [← lintegral_mul_const _ hm_u]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      have hm_v : Measurable (fun v : ℝ ↦
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * v) z y * stableSubDensity α t v)) :=
        ((hm_g.comp ((measurable_const.mul measurable_id).prodMk
          (measurable_const (a := (z, y))))).mul
          (measurable_stableSubDensity α t)).ennreal_ofReal
      rw [← lintegral_const_mul _ hm_v]
      refine setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _)
        (stableSubDensity_nonneg α s u))]
      congr 1; ring
    simp_rw [hstep_z]
    have hm_zu : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ∫⁻ v in Ioi (0 : ℝ),
          ENNReal.ofReal ((gaussianWholeSpaceKernel (2 * p.2) x p.1 *
            gaussianWholeSpaceKernel (2 * v) p.1 y) *
            (stableSubDensity α s p.2 * stableSubDensity α t v))) := by
      have hm_all : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × ℝ) × ℝ ↦
          ENNReal.ofReal ((gaussianWholeSpaceKernel (2 * q.1.2) x q.1.1 *
            gaussianWholeSpaceKernel (2 * q.2) q.1.1 y) *
            (stableSubDensity α s q.1.2 * stableSubDensity α t q.2))) := by
        refine Measurable.ennreal_ofReal (Measurable.mul ?_ ?_)
        · exact (hm_g.comp ((measurable_const.mul (measurable_snd.comp measurable_fst)).prodMk
            (measurable_const.prodMk (measurable_fst.comp measurable_fst)))).mul
            (hm_g.comp ((measurable_const.mul measurable_snd).prodMk
              ((measurable_fst.comp measurable_fst).prodMk measurable_const)))
        · exact ((measurable_stableSubDensity α s).comp (measurable_snd.comp measurable_fst)).mul
            ((measurable_stableSubDensity α t).comp measurable_snd)
      exact hm_all.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
    rw [lintegral_lintegral_swap hm_zu.aemeasurable]
    have hswap_u : ∀ u ∈ Ioi (0 : ℝ),
        (∫⁻ z, ∫⁻ v in Ioi (0 : ℝ),
          ENNReal.ofReal ((gaussianWholeSpaceKernel (2 * u) x z *
            gaussianWholeSpaceKernel (2 * v) z y) *
            (stableSubDensity α s u * stableSubDensity α t v))) =
        ∫⁻ v in Ioi (0 : ℝ),
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * (u + v)) x y *
            (stableSubDensity α s u * stableSubDensity α t v)) := by
      intro u hu
      have hu' : 0 < u := hu
      have hm_zv : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          ENNReal.ofReal ((gaussianWholeSpaceKernel (2 * u) x p.1 *
            gaussianWholeSpaceKernel (2 * p.2) p.1 y) *
            (stableSubDensity α s u * stableSubDensity α t p.2))) := by
        refine Measurable.ennreal_ofReal (Measurable.mul ?_ ?_)
        · exact (hm_g.comp (measurable_const.prodMk (measurable_const.prodMk measurable_fst))).mul
            (hm_g.comp ((measurable_const.mul measurable_snd).prodMk
              (measurable_fst.prodMk measurable_const)))
        · exact measurable_const.mul ((measurable_stableSubDensity α t).comp measurable_snd)
      rw [lintegral_lintegral_swap hm_zv.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
      have hv' : 0 < v := hv
      have hmul_z (z : EuclideanSpace ℝ (Fin d)) :
          ENNReal.ofReal ((gaussianWholeSpaceKernel (2 * u) x z *
            gaussianWholeSpaceKernel (2 * v) z y) *
            (stableSubDensity α s u * stableSubDensity α t v)) =
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * u) x z *
            gaussianWholeSpaceKernel (2 * v) z y) *
            ENNReal.ofReal (stableSubDensity α s u * stableSubDensity α t v) :=
        ENNReal.ofReal_mul (mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _)
          (gaussianWholeSpaceKernel_nonneg _ _ _))
      simp_rw [hmul_z]
      have hm_z : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * u) x z *
            gaussianWholeSpaceKernel (2 * v) z y)) :=
        ((hm_g.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
          (hm_g.comp
            (measurable_const.prodMk (measurable_id.prodMk measurable_const)))).ennreal_ofReal
      rw [lintegral_mul_const _ hm_z]
      have hck := chapmanKolmogorov_gaussianWholeSpaceKernel (mul_pos two_pos hu')
        (mul_pos two_pos hv') x y
      have hint_ck : Integrable (fun z ↦ gaussianWholeSpaceKernel (2 * u) x z *
          gaussianWholeSpaceKernel (2 * v) z y) :=
        Integrable.of_integral_ne_zero (by
          rw [← hck]; exact (gaussianWholeSpaceKernel_pos (by positivity) x y).ne')
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ck (ae_of_all _ fun z ↦
            mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _)
              (gaussianWholeSpaceKernel_nonneg _ _ _)),
        ← hck, show 2 * u + 2 * v = 2 * (u + v) by ring,
        ← ENNReal.ofReal_mul (gaussianWholeSpaceKernel_nonneg _ _ _)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hswap_u]
    have hshift : ∀ u ∈ Ioi (0 : ℝ),
        (∫⁻ v in Ioi (0 : ℝ),
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * (u + v)) x y *
            (stableSubDensity α s u * stableSubDensity α t v))) =
        ∫⁻ w in Ioi (0 : ℝ),
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * w) x y *
            (stableSubDensity α s u * stableSubDensity α t (w - u))) := by
      intro u hu
      have hu' : 0 < u := hu
      have htrans := lintegral_add_left_eq_self (μ := volume)
        (fun w ↦ ENNReal.ofReal (gaussianWholeSpaceKernel (2 * w) x y *
          (stableSubDensity α s u * stableSubDensity α t (w - u)))) u
      have hsub1 : (∫⁻ v in Ioi (0 : ℝ),
            ENNReal.ofReal (gaussianWholeSpaceKernel (2 * (u + v)) x y *
              (stableSubDensity α s u * stableSubDensity α t v))) =
          ∫⁻ v : ℝ, ENNReal.ofReal (gaussianWholeSpaceKernel (2 * (u + v)) x y *
              (stableSubDensity α s u * stableSubDensity α t v)) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun v ↦ ?_
        by_cases hv : 0 < v
        · simp [hv]
        · simp [hv, stableSubDensity_of_nonpos_right hα0 hαlt t (not_lt.mp hv)]
      have hsub2 : (∫⁻ w in Ioi (0 : ℝ),
            ENNReal.ofReal (gaussianWholeSpaceKernel (2 * w) x y *
              (stableSubDensity α s u * stableSubDensity α t (w - u)))) =
          ∫⁻ w : ℝ, ENNReal.ofReal (gaussianWholeSpaceKernel (2 * w) x y *
              (stableSubDensity α s u * stableSubDensity α t (w - u))) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun w ↦ ?_
        by_cases hw : 0 < w
        · simp [hw]
        · have hwu : w - u ≤ 0 := by linarith [not_lt.mp hw]
          simp [hw, stableSubDensity_of_nonpos_right hα0 hαlt t hwu]
      rw [hsub1, hsub2, ← htrans]
      refine lintegral_congr fun v ↦ ?_
      simp [add_sub_cancel_left]
    rw [setLIntegral_congr_fun measurableSet_Ioi hshift]
    have hm_uw : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (gaussianWholeSpaceKernel (2 * p.2) x y *
          (stableSubDensity α s p.1 * stableSubDensity α t (p.2 - p.1)))) := by
      refine Measurable.ennreal_ofReal (Measurable.mul ?_ ?_)
      · exact hm_g.comp ((measurable_const.mul measurable_snd).prodMk
          (measurable_const (a := (x, y))))
      · exact ((measurable_stableSubDensity α s).comp measurable_fst).mul
          ((measurable_stableSubDensity α t).comp (measurable_snd.sub measurable_fst))
    rw [lintegral_lintegral_swap hm_uw.aemeasurable]
    have hconv_w : ∀ w ∈ Ioi (0 : ℝ),
        (∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * w) x y *
            (stableSubDensity α s u * stableSubDensity α t (w - u)))) =
        ENNReal.ofReal (gaussianWholeSpaceKernel (2 * w) x y *
          stableSubDensity α (s + t) w) := by
      intro w _
      have hmul_u (u : ℝ) :
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * w) x y *
            (stableSubDensity α s u * stableSubDensity α t (w - u))) =
          ENNReal.ofReal (gaussianWholeSpaceKernel (2 * w) x y) *
            ENNReal.ofReal (stableSubDensity α s u * stableSubDensity α t (w - u)) :=
        ENNReal.ofReal_mul (gaussianWholeSpaceKernel_nonneg _ _ _)
      simp_rw [hmul_u]
      have hm_u : Measurable (fun u : ℝ ↦
          ENNReal.ofReal (stableSubDensity α s u * stableSubDensity α t (w - u))) :=
        ((measurable_stableSubDensity α s).mul ((measurable_stableSubDensity α t).comp
          (measurable_const.sub measurable_id))).ennreal_ofReal
      rw [lintegral_const_mul _ hm_u]
      have hconv_eq := stableSubDensity_convolution hα0 hαlt hs ht w
      have hint_conv : Integrable (fun u : ℝ ↦
          stableSubDensity α s u * stableSubDensity α t (w - u)) := by
        have hbd : ∀ u, stableSubDensity α t (w - u) ≤
            Real.Gamma (α / 2)⁻¹ / (Real.pi * (α / 2) * stableSubScale α t) := fun u ↦
          stableSubDensity_le hα0 hαlt ht (w - u)
        refine ((integrable_stableSubDensity α s).mul_const
            (Real.Gamma (α / 2)⁻¹ / (Real.pi * (α / 2) * stableSubScale α t))).mono'
          (((measurable_stableSubDensity α s).mul
            ((measurable_stableSubDensity α t).comp
              (measurable_const.sub measurable_id))).aestronglyMeasurable)
          (ae_of_all _ fun u ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (stableSubDensity_nonneg α s u)
          (stableSubDensity_nonneg α t (w - u)))]
        exact mul_le_mul_of_nonneg_left (hbd u) (stableSubDensity_nonneg α s u)
      have hIoi_eq : (∫⁻ u in Ioi (0 : ℝ),
            ENNReal.ofReal (stableSubDensity α s u * stableSubDensity α t (w - u))) =
          ∫⁻ u : ℝ, ENNReal.ofReal (stableSubDensity α s u * stableSubDensity α t (w - u)) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : 0 < u
        · simp [hu]
        · simp [hu, stableSubDensity_of_nonpos_right hα0 hαlt s (not_lt.mp hu)]
      rw [hIoi_eq, ← ofReal_integral_eq_lintegral_ofReal hint_conv
          (ae_of_all _ fun u ↦ mul_nonneg (stableSubDensity_nonneg α s u)
            (stableSubDensity_nonneg α t (w - u))),
        hconv_eq, ← ENNReal.ofReal_mul (gaussianWholeSpaceKernel_nonneg _ _ _)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hconv_w,
      isotropicStableKernel_of_lt_two hαlt (add_pos hs ht),
      ofReal_integral_eq_lintegral_ofReal
        (integrableOn_gaussian_mul_stableSubDensity hα0 hαlt (add_pos hs ht) x y)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun w _ ↦
          mul_nonneg (gaussianWholeSpaceKernel_nonneg _ _ _)
            (stableSubDensity_nonneg α (s + t) w))]

/-- $L^1$ continuity of $(t, x) \mapsto p(t, x, \cdot)$ on $(0, \infty) \times \mathbb{R}^d$
(Scheffé's lemma), yielding the strong Feller property and joint continuity of killed kernels. -/
theorem tendsto_integral_abs_sub_isotropicStableKernel {d : ℕ} {α t₀ : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (ht₀ : 0 < t₀) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ∫ y, |isotropicStableKernel d α p.1 p.2 y - isotropicStableKernel d α t₀ x₀ y|)
      (𝓝 (t₀, x₀)) (𝓝 0) := by
  have hmin_tendsto : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ y, min (isotropicStableKernel d α p.1 p.2 y) (isotropicStableKernel d α t₀ x₀ y))
      (𝓝 (t₀, x₀)) (𝓝 (∫ y, isotropicStableKernel d α t₀ x₀ y)) := by
    have hcont : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ∫ y, min (isotropicStableKernel d α p.1 p.2 y) (isotropicStableKernel d α t₀ x₀ y))
        (t₀, x₀) := by
      refine continuousAt_of_dominated (bound := fun y ↦ isotropicStableKernel d α t₀ x₀ y)
        ?_ ?_ (integrable_isotropicStableKernel hα0 hα2 ht₀ x₀) ?_
      · refine Eventually.of_forall fun p ↦ ?_
        have h1 : Measurable (fun y ↦ isotropicStableKernel d α p.1 p.2 y) :=
          (measurable_isotropicStableKernel hα0 hα2).comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        have h2 : Measurable (fun y ↦ isotropicStableKernel d α t₀ x₀ y) :=
          (measurable_isotropicStableKernel hα0 hα2).comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id))
        exact (h1.min h2).aestronglyMeasurable
      · refine Eventually.of_forall fun p ↦ ae_of_all _ fun y ↦ ?_
        have hnn : 0 ≤ min (isotropicStableKernel d α p.1 p.2 y)
            (isotropicStableKernel d α t₀ x₀ y) :=
          le_min (isotropicStableKernel_nonneg α p.1 p.2 y)
            (isotropicStableKernel_nonneg α t₀ x₀ y)
        rw [Real.norm_of_nonneg hnn]
        exact min_le_right _ _
      · refine ae_of_all _ fun y ↦ ?_
        have hgc : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            isotropicStableKernel d α p.1 p.2 y) (t₀, x₀) := by
          let g : ℝ × EuclideanSpace ℝ (Fin d) →
              ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun p ↦ (p.1, p.2, y)
          have hmem : g (t₀, x₀) ∈ Ioi (0 : ℝ) ×ˢ (univ ×ˢ univ) := ⟨ht₀, trivial, trivial⟩
          have hc := (continuousOn_isotropicStableKernel (d := d) hα0 hα2).continuousAt
            ((isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)).mem_nhds hmem)
          exact ContinuousAt.comp (f := g) hc
            (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const))
        exact hgc.min continuousAt_const
    simpa only [min_self] using hcont.tendsto
  rw [integral_isotropicStableKernel_eq_one hα0 hα2 ht₀ x₀] at hmin_tendsto
  have hnhds : Ioi (0 : ℝ) ×ˢ univ ∈ 𝓝 (t₀, x₀) :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀, trivial⟩
  have hlim : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      2 - 2 * ∫ y, min (isotropicStableKernel d α p.1 p.2 y) (isotropicStableKernel d α t₀ x₀ y))
      (𝓝 (t₀, x₀)) (𝓝 0) := by
    have := (tendsto_const_nhds (x := (2 : ℝ))).sub (hmin_tendsto.const_mul 2)
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [hnhds] with p hp
  have hp1 : 0 < p.1 := hp.1
  have h1 := integrable_isotropicStableKernel hα0 hα2 hp1 p.2
  have h2 := integrable_isotropicStableKernel hα0 hα2 ht₀ x₀
  have hmin_int : Integrable (fun y ↦ min (isotropicStableKernel d α p.1 p.2 y)
      (isotropicStableKernel d α t₀ x₀ y)) := by
    refine h2.mono' ((h1.aestronglyMeasurable).inf h2.aestronglyMeasurable) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (isotropicStableKernel_nonneg _ _ _ _)
      (isotropicStableKernel_nonneg _ _ _ _))]
    exact min_le_right _ _
  have habs_eq : (fun y ↦ |isotropicStableKernel d α p.1 p.2 y -
        isotropicStableKernel d α t₀ x₀ y|) =
      fun y ↦ (isotropicStableKernel d α p.1 p.2 y + isotropicStableKernel d α t₀ x₀ y) -
        2 * min (isotropicStableKernel d α p.1 p.2 y) (isotropicStableKernel d α t₀ x₀ y) := by
    ext y
    rcases le_total (isotropicStableKernel d α p.1 p.2 y) (isotropicStableKernel d α t₀ x₀ y)
      with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  have h12 : Integrable (fun y ↦ isotropicStableKernel d α p.1 p.2 y +
      isotropicStableKernel d α t₀ x₀ y) := h1.add h2
  have h2m : Integrable (fun y ↦ 2 * min (isotropicStableKernel d α p.1 p.2 y)
      (isotropicStableKernel d α t₀ x₀ y)) := hmin_int.const_mul 2
  rw [habs_eq, integral_sub h12 h2m, integral_add h1 h2, integral_const_mul,
    integral_isotropicStableKernel_eq_one hα0 hα2 hp1 p.2,
    integral_isotropicStableKernel_eq_one hα0 hα2 ht₀ x₀]
  ring

end ProbabilityTheory

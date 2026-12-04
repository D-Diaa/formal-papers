module

public import PaperLib.Analysis.InnerFunctionRegularity.Basic
public import TauCeti.MeasureTheory.Group.Circle

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.Herglotz

/-!
# Blaschke Products, Derivative Bounds, and Inner-Function Herglotz Factorization

This module establishes the classical Blaschke–Herglotz factorization and Blaschke derivative
estimates on the open unit disc `Metric.ball (0 : ℂ) 1`:

1. Locally uniform convergence of Blaschke products `∏' k, diskBlaschkeFactor (z k) w` under
   `Complex.SatisfiesDiskBlaschkeCondition z`, together with the sharp derivative estimate
   `‖deriv B w‖ ≤ ∑' k, (1 - ‖z k‖ ^ 2) / ‖1 - star (z k) * w‖ ^ 2` and finite-subproduct modulus
   bound `‖B w‖ ≤ ∏ k ∈ F, diskPseudoDist w (z k)` for every `IsDiskBlaschkeProductWithZeros B z`.
2. Full inner-function factorization `Θ = B * S` on `Metric.ball (0 : ℂ) 1` into a Blaschke
   product `B` with the exact zero divisor of `Θ` and a zero-free singular inner factor `S`
   whose negative log-modulus is the Poisson integral of a finite Borel measure `μ` on `Circle`,
   reducing to a Blaschke product whenever `μ = 0`.

## Main declarations

- `PaperLib.Analysis.InnerFunctionRegularity.norm_deriv_blaschkeProduct_le`
- `PaperLib.Analysis.InnerFunctionRegularity.norm_blaschkeProduct_le_finset_prod`
- `PaperLib.Analysis.InnerFunctionRegularity.exists_blaschke_herglotz_factorization`

## References

- Peter L. Duren, *Theory of $H^p$ Spaces*, Pure and Applied Mathematics, Vol. 38,
  Academic Press, 1970, Chapter 2 (Theorems 2.3–2.5).
- John B. Garnett, *Bounded Analytic Functions*, Revised First Edition, Graduate Texts in
  Mathematics, Vol. 236, Springer, 2007, Chapter II (Sections 2 and 6).
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal ComplexConjugate

/-! ### 1. Elementary Estimates on Blaschke Factors and Finite Products -/

section BlaschkeFactors

private lemma real_finset_prod_le_one {α : Type*} (s : Finset α) {f : α → ℝ}
    (h0 : ∀ k ∈ s, 0 ≤ f k) (h1 : ∀ k ∈ s, f k ≤ 1) :
    ∏ k ∈ s, f k ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ k ∈ s, 0 ≤ f k := fun k hk ↦ h0 k (Finset.mem_insert_of_mem hk)
    have hs1 : ∀ k ∈ s, f k ≤ 1 := fun k hk ↦ h1 k (Finset.mem_insert_of_mem hk)
    exact (mul_le_mul_of_nonneg_left (ih hs0 hs1) ha0).trans (by linarith)

private lemma real_finset_prod_le_prod {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ k ∈ s, 0 ≤ f k) (hfg : ∀ k ∈ s, f k ≤ g k) :
    ∏ k ∈ s, f k ≤ ∏ k ∈ s, g k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : ∀ k ∈ s, 0 ≤ f k := fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hsg : ∀ k ∈ s, f k ≤ g k := fun k hk ↦ hfg k (Finset.mem_insert_of_mem hk)
    exact mul_le_mul hag (ih hs0 hsg) (Finset.prod_nonneg hs0) (ha0.trans hag)

private lemma hasDerivAt_finset_prod {α : Type*} [DecidableEq α] (s : Finset α)
    {f : α → ℂ → ℂ} {f' : α → ℂ} {w : ℂ} (hf : ∀ k ∈ s, HasDerivAt (f k) (f' k) w) :
    HasDerivAt (fun u ↦ ∏ k ∈ s, f k u)
      (∑ k ∈ s, (∏ j ∈ s.erase k, f j w) * f' k) w := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    have hfun : (fun u ↦ ∏ k ∈ insert a s, f k u) = fun u ↦ f a u * ∏ k ∈ s, f k u :=
      funext fun u ↦ Finset.prod_insert ha
    rw [hfun]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    refine (hfa.mul hfs).congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    have hterm : ∀ k ∈ s,
        f a w * ((∏ j ∈ s.erase k, f j w) * f' k) =
          (∏ j ∈ (insert a s).erase k, f j w) * f' k := fun k hk ↦ by
      have hne : a ≠ k := fun h ↦ ha (h ▸ hk)
      rw [Finset.erase_insert_of_ne hne,
        Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h)), mul_assoc]
    rw [Finset.sum_congr rfl hterm]
    ring

private lemma differentiableOn_finset_prod {α : Type*} (s : Finset α)
    {f : α → ℂ → ℂ} {U : Set ℂ} (hf : ∀ k ∈ s, DifferentiableOn ℂ (f k) U) :
    DifferentiableOn ℂ (fun u ↦ ∏ k ∈ s, f k u) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a s ha ih =>
    have hfun : (fun u ↦ ∏ k ∈ insert a s, f k u) = fun u ↦ f a u * ∏ k ∈ s, f k u :=
      funext fun u ↦ Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma one_sub_star_mul_ne_zero {a w : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    1 - star a * w ≠ 0 := by
  have h := norm_sub_norm_le (1 : ℂ) (star a * w)
  simp only [norm_one, norm_mul, norm_star] at h
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  exact norm_pos_iff.mp (by nlinarith [norm_nonneg a, norm_nonneg w])

private lemma one_sub_norm_le_norm_one_sub_star_mul {a w : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    1 - ‖w‖ ≤ ‖1 - star a * w‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (star a * w)
  simp only [norm_one, norm_mul, norm_star] at h
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  nlinarith [norm_nonneg a, norm_nonneg w]

private lemma norm_sub_one_diskBlaschkeFactor_le {a w : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖diskBlaschkeFactor a w - 1‖ ≤ ((1 + ‖w‖) / (1 - ‖w‖)) * (1 - ‖a‖) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr hw1
  by_cases ha0 : a = 0
  · subst ha0
    simp only [diskBlaschkeFactor_zero_left, norm_zero, sub_zero, mul_one]
    have h1 : ‖w - 1‖ ≤ 1 + ‖w‖ := by
      calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + ‖w‖ := by rw [norm_one, add_comm]
    have h2 : 1 + ‖w‖ ≤ (1 + ‖w‖) / (1 - ‖w‖) := by
      rw [le_div_iff₀ h1w]
      nlinarith [norm_nonneg w]
    exact h1.trans h2
  · have hden : 1 - star a * w ≠ 0 := one_sub_star_mul_ne_zero ha hw
    have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hstar : a * star a = ((‖a‖ : ℂ) ^ 2) := by
      rw [Complex.star_def, Complex.mul_conj', sq]
    have hident : 1 - diskBlaschkeFactor a w =
        (((1 - ‖a‖ : ℝ) : ℂ) * (a + (‖a‖ : ℂ) * w)) / (a * (1 - star a * w)) := by
      rw [diskBlaschkeFactor_def, ite_eq_right ha0]
      have hmul : a * (1 - star a * w) ≠ 0 := mul_ne_zero ha0 hden
      rw [eq_div_iff hmul]
      have h1 : (1 - (‖a‖ : ℂ) / a * ((a - w) / (1 - star a * w))) * (a * (1 - star a * w)) =
          a * (1 - star a * w) - (‖a‖ : ℂ) * (a - w) := by
        rw [sub_mul, one_mul, mul_comm a (1 - star a * w), ← mul_assoc]
        have hden' : 1 - w * star a ≠ 0 := by rwa [mul_comm w (star a)]
        have h2 : (‖a‖ : ℂ) / a * ((a - w) / (1 - star a * w)) * ((1 - star a * w) * a) =
            (‖a‖ : ℂ) * (a - w) := by
          field_simp [ha0, hden, hden']
        rw [mul_assoc, h2]
      rw [h1]
      calc a * (1 - star a * w) - (‖a‖ : ℂ) * (a - w)
          = a - (‖a‖ : ℂ) * a + ((‖a‖ : ℂ) - a * star a) * w := by ring
        _ = a - (‖a‖ : ℂ) * a + ((‖a‖ : ℂ) - (‖a‖ : ℂ) ^ 2) * w := by rw [hstar]
        _ = (1 - (‖a‖ : ℂ)) * (a + (‖a‖ : ℂ) * w) := by ring
        _ = (((1 - ‖a‖ : ℝ) : ℂ) * (a + (‖a‖ : ℂ) * w)) := by push_cast; rfl
    have hnum_le : ‖(((1 - ‖a‖ : ℝ) : ℂ) * (a + (‖a‖ : ℂ) * w))‖ ≤
        (1 - ‖a‖) * (‖a‖ * (1 + ‖w‖)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ha1.le)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ha1.le)
      calc ‖a + (‖a‖ : ℂ) * w‖
          ≤ ‖a‖ + ‖(‖a‖ : ℂ) * w‖ := norm_add_le _ _
        _ = ‖a‖ + ‖a‖ * ‖w‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a)]
        _ = ‖a‖ * (1 + ‖w‖) := by ring
    have hden_ge : ‖a‖ * (1 - ‖w‖) ≤ ‖a * (1 - star a * w)‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (one_sub_norm_le_norm_one_sub_star_mul ha)
        (norm_nonneg a)
    have hnum_nonneg : 0 ≤ (1 - ‖a‖) * (‖a‖ * (1 + ‖w‖)) :=
      mul_nonneg (sub_nonneg.mpr ha1.le) (mul_nonneg ha_pos.le (by linarith [norm_nonneg w]))
    calc ‖diskBlaschkeFactor a w - 1‖
        = ‖1 - diskBlaschkeFactor a w‖ := norm_sub_rev _ _
      _ = ‖(((1 - ‖a‖ : ℝ) : ℂ) * (a + (‖a‖ : ℂ) * w))‖ / ‖a * (1 - star a * w)‖ := by
          rw [hident, norm_div]
      _ ≤ ((1 - ‖a‖) * (‖a‖ * (1 + ‖w‖))) / (‖a‖ * (1 - ‖w‖)) :=
          div_le_div₀ hnum_nonneg hnum_le (mul_pos ha_pos h1w) hden_ge
      _ = ((1 + ‖w‖) / (1 - ‖w‖)) * (1 - ‖a‖) := by
          field_simp [ha_pos.ne', h1w.ne']

private lemma norm_finset_prod_sub_one_le {α : Type*} (s : Finset α) (f : α → ℂ)
    (hf : ∀ k ∈ s, ‖f k‖ ≤ 1) :
    ‖(∏ k ∈ s, f k) - 1‖ ≤ ∑ k ∈ s, ‖f k - 1‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha1 : ‖f a‖ ≤ 1 := hf a (Finset.mem_insert_self a s)
    have hs1 : ∀ k ∈ s, ‖f k‖ ≤ 1 := fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hsplit : f a * ∏ k ∈ s, f k - 1 = f a * ((∏ k ∈ s, f k) - 1) + (f a - 1) := by ring
    calc ‖f a * ∏ k ∈ s, f k - 1‖
        = ‖f a * ((∏ k ∈ s, f k) - 1) + (f a - 1)‖ := by rw [hsplit]
      _ ≤ ‖f a * ((∏ k ∈ s, f k) - 1)‖ + ‖f a - 1‖ := norm_add_le _ _
      _ = ‖f a‖ * ‖(∏ k ∈ s, f k) - 1‖ + ‖f a - 1‖ := by rw [norm_mul]
      _ ≤ 1 * (∑ k ∈ s, ‖f k - 1‖) + ‖f a - 1‖ := by
          gcongr
          exact ih hs1
      _ = ‖f a - 1‖ + ∑ k ∈ s, ‖f k - 1‖ := by ring

private lemma norm_finset_prod_sub_prod_le {α : Type*} [DecidableEq α] {t s : Finset α}
    (hts : t ⊆ s) (f : α → ℂ) (hf : ∀ k ∈ s, ‖f k‖ ≤ 1) :
    ‖(∏ k ∈ s, f k) - (∏ k ∈ t, f k)‖ ≤ ∑ k ∈ s \ t, ‖f k - 1‖ := by
  have hprod : ∏ k ∈ s, f k = (∏ k ∈ t, f k) * ∏ k ∈ s \ t, f k := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hts]
  have ht_le : ‖∏ k ∈ t, f k‖ ≤ 1 := by
    rw [norm_prod]
    exact real_finset_prod_le_one t (fun k _ ↦ norm_nonneg _) (fun k hk ↦ hf k (hts hk))
  calc ‖(∏ k ∈ s, f k) - (∏ k ∈ t, f k)‖
      = ‖(∏ k ∈ t, f k) * ((∏ k ∈ s \ t, f k) - 1)‖ := by rw [hprod]; ring_nf
    _ = ‖∏ k ∈ t, f k‖ * ‖(∏ k ∈ s \ t, f k) - 1‖ := norm_mul _ _
    _ ≤ 1 * ‖(∏ k ∈ s \ t, f k) - 1‖ := mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
    _ = ‖(∏ k ∈ s \ t, f k) - 1‖ := one_mul _
    _ ≤ ∑ k ∈ s \ t, ‖f k - 1‖ :=
        norm_finset_prod_sub_one_le (s \ t) f (fun k hk ↦ hf k (Finset.mem_sdiff.mp hk).1)

private lemma hasDerivAt_diskBlaschkeFactor {a w : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    HasDerivAt (diskBlaschkeFactor a)
      (if a = 0 then 1 else ((‖a‖ : ℂ) / a) * ((((‖a‖ ^ 2 - 1 : ℝ) : ℂ)) / (1 - star a * w) ^ 2))
      w := by
  by_cases ha0 : a = 0
  · subst ha0
    have hfun : diskBlaschkeFactor 0 = id := funext diskBlaschkeFactor_zero_left
    rw [hfun, ite_eq_left rfl]
    exact hasDerivAt_id w
  · rw [ite_eq_right ha0]
    have hfun : diskBlaschkeFactor a =
        fun z ↦ ((‖a‖ : ℂ) / a) * ((a - z) / (1 - star a * z)) :=
      funext fun z ↦ by rw [diskBlaschkeFactor_def, ite_eq_right ha0]
    rw [hfun]
    have hden : 1 - star a * w ≠ 0 := one_sub_star_mul_ne_zero ha hw
    have hnum : HasDerivAt (fun z ↦ a - z) (-1) w := (hasDerivAt_id w).const_sub a
    have hden_d : HasDerivAt (fun z ↦ 1 - star a * z) (-star a) w := by
      simpa using ((hasDerivAt_id w).const_mul (star a)).const_sub 1
    have hq := (hnum.div hden_d hden).const_mul ((‖a‖ : ℂ) / a)
    refine hq.congr_deriv ?_
    have hstar : a * star a = ((‖a‖ : ℂ) ^ 2) := by
      rw [Complex.star_def, Complex.mul_conj', sq]
    simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
    congr 1
    have hnum_eq : (-1 : ℂ) * (1 - star a * w) - (a - w) * (-star a) = (‖a‖ : ℂ) ^ 2 - 1 := by
      calc (-1 : ℂ) * (1 - star a * w) - (a - w) * (-star a)
          = a * star a - 1 := by ring
        _ = (‖a‖ : ℂ) ^ 2 - 1 := by rw [hstar]
    rw [hnum_eq]

private lemma differentiableOn_diskBlaschkeFactor {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (diskBlaschkeFactor a) (ball 0 1) := fun _ hw ↦
  (hasDerivAt_diskBlaschkeFactor ha hw).differentiableAt.differentiableWithinAt

private lemma norm_deriv_diskBlaschkeFactor {a w : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    ‖deriv (diskBlaschkeFactor a) w‖ = (1 - ‖a‖ ^ 2) / ‖1 - star a * w‖ ^ 2 := by
  rw [(hasDerivAt_diskBlaschkeFactor ha hw).deriv]
  by_cases ha0 : a = 0
  · subst ha0; simp
  · rw [ite_eq_right ha0, norm_mul, norm_div, norm_div, norm_pow, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have hu : |‖a‖| / ‖a‖ = 1 := by
      rw [abs_of_nonneg (norm_nonneg a), div_self (norm_ne_zero_iff.mpr ha0)]
    have hnum : |‖a‖ ^ 2 - 1| = 1 - ‖a‖ ^ 2 := by
      rw [abs_of_nonpos (by nlinarith [norm_nonneg a])]; ring
    rw [hu, one_mul, hnum]

end BlaschkeFactors

/-! ### 2. Locally Uniform Convergence and Derivative Bound for Blaschke Products -/

section BlaschkeConvergence

private lemma exists_finset_tail_sum_lt {ι : Type*} {u : ι → ℝ}
    (hu : Summable u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F₀ : Finset ι, ∀ s : Finset ι, Disjoint s F₀ → ∑ k ∈ s, u k < δ := by
  classical
  have hsum : Tendsto (fun F : Finset ι ↦ ∑ k ∈ F, u k) atTop (𝓝 (∑' k, u k)) := by
    simpa [HasSum, SummationFilter.unconditional_filter] using hu.hasSum
  obtain ⟨F₀, hF₀⟩ := (Metric.tendsto_atTop.mp hsum) (δ / 2) (half_pos hδ)
  refine ⟨F₀, fun s hs ↦ ?_⟩
  have h1 := hF₀ F₀ le_rfl
  have h2 := hF₀ (F₀ ∪ s) Finset.subset_union_left
  rw [Real.dist_eq] at h1 h2
  have hunion : ∑ k ∈ F₀ ∪ s, u k = (∑ k ∈ F₀, u k) + ∑ k ∈ s, u k :=
    Finset.sum_union hs.symm
  have hdiff : ∑ k ∈ s, u k =
      ((∑ k ∈ F₀ ∪ s, u k) - ∑' k, u k) - ((∑ k ∈ F₀, u k) - ∑' k, u k) := by
    rw [hunion]; ring
  rw [hdiff]
  linarith [le_abs_self ((∑ k ∈ F₀ ∪ s, u k) - ∑' k, u k),
    neg_le_abs ((∑ k ∈ F₀, u k) - ∑' k, u k)]

private lemma blaschke_tendstoLocallyUniformlyOn {ι : Type*} {z : ι → ℂ}
    (hz : SatisfiesDiskBlaschkeCondition z) :
    ∃ B : ℂ → ℂ,
      TendstoLocallyUniformlyOn
        (fun (F : Finset ι) (w : ℂ) ↦ ∏ k ∈ F, diskBlaschkeFactor (z k) w)
        B atTop (ball 0 1) ∧
      DifferentiableOn ℂ B (ball 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, HasProd (fun k ↦ diskBlaschkeFactor (z k) w) (B w)) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖B w‖ ≤ 1) := by
  classical
  let P : Finset ι → ℂ → ℂ := fun F w ↦ ∏ k ∈ F, diskBlaschkeFactor (z k) w
  have hfactor_le : ∀ k, ∀ w ∈ ball (0 : ℂ) 1, ‖diskBlaschkeFactor (z k) w‖ ≤ 1 := fun k w hw ↦ by
    rw [norm_diskBlaschkeFactor]
    exact (diskPseudoDist_lt_one hw (hz.mem_ball k)).le
  -- Uniform Cauchy property on every closed disc `closedBall 0 R` (`R < 1`).
  have hcauchy_ball : ∀ R : ℝ, 0 ≤ R → R < 1 →
      ∀ ε > 0, ∃ F₀ : Finset ι, ∀ F ≥ F₀, ∀ G ≥ F₀, ∀ w ∈ closedBall (0 : ℂ) R,
        ‖P F w - P G w‖ < ε := by
    intro R hR0 hR1 ε hε
    have h1R : 0 < 1 - R := sub_pos.mpr hR1
    set C : ℝ := (1 + R) / (1 - R) with hC_def
    have hC_pos : 0 < C := div_pos (by linarith) h1R
    obtain ⟨F₀, hF₀⟩ :=
      exists_finset_tail_sum_lt hz.summable (div_pos hε (by positivity : 0 < 2 * C))
    refine ⟨F₀, fun F hF G hG w hw ↦ ?_⟩
    have hw_norm : ‖w‖ ≤ R := by simpa only [mem_closedBall_zero_iff] using hw
    have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (lt_of_le_of_lt hw_norm hR1)
    have hcoeff : (1 + ‖w‖) / (1 - ‖w‖) ≤ C := by
      rw [hC_def]
      exact div_le_div₀ (by linarith) (by linarith) h1R (by linarith)
    have hstep : ∀ H : Finset ι, F₀ ≤ H → ‖P H w - P F₀ w‖ < ε / 2 := fun H hH ↦ by
      calc ‖P H w - P F₀ w‖
          ≤ ∑ k ∈ H \ F₀, ‖diskBlaschkeFactor (z k) w - 1‖ :=
            norm_finset_prod_sub_prod_le hH _ (fun k _ ↦ hfactor_le k w hw_ball)
        _ ≤ ∑ k ∈ H \ F₀, C * (1 - ‖z k‖) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact (norm_sub_one_diskBlaschkeFactor_le (hz.mem_ball k) hw_ball).trans
              (mul_le_mul_of_nonneg_right hcoeff
                (sub_nonneg.mpr (mem_ball_zero_iff.mp (hz.mem_ball k)).le))
        _ = C * ∑ k ∈ H \ F₀, (1 - ‖z k‖) := (Finset.mul_sum _ _ _).symm
        _ < C * (ε / (2 * C)) :=
            mul_lt_mul_of_pos_left (hF₀ (H \ F₀) Finset.sdiff_disjoint) hC_pos
        _ = ε / 2 := by field_simp [hC_pos.ne']
    calc ‖P F w - P G w‖
        = ‖(P F w - P F₀ w) - (P G w - P F₀ w)‖ := by ring_nf
      _ ≤ ‖P F w - P F₀ w‖ + ‖P G w - P F₀ w‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hstep F hF) (hstep G hG)
      _ = ε := add_halves ε
  -- Pointwise convergence on `ball 0 1` by completeness of `ℂ`.
  have hpoint : ∀ w ∈ ball (0 : ℂ) 1, ∃ L : ℂ, Tendsto (fun F ↦ P F w) atTop (𝓝 L) := by
    intro w hw
    have hcauchy : Cauchy (Filter.map (fun F ↦ P F w) atTop) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
      obtain ⟨F₀, hF₀⟩ := hcauchy_ball ‖w‖ (norm_nonneg w) (mem_ball_zero_iff.mp hw) ε hε
      refine ⟨(fun F ↦ P F w) '' {F : Finset ι | F₀ ≤ F}, ?_, ?_⟩
      · rw [Filter.mem_map]
        filter_upwards [Filter.Ici_mem_atTop F₀] with F hF
        exact ⟨F, hF, rfl⟩
      · rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
        rw [dist_eq_norm]
        exact hF₀ F hF G hG w (mem_closedBall_zero_iff.mpr le_rfl)
    exact CompleteSpace.complete hcauchy
  let B : ℂ → ℂ := fun w ↦ ∏' k : ι, diskBlaschkeFactor (z k) w
  have hhasProd : ∀ w ∈ ball (0 : ℂ) 1, HasProd (fun k ↦ diskBlaschkeFactor (z k) w) (B w) := by
    intro w hw
    obtain ⟨L, hL⟩ := hpoint w hw
    have hhp : HasProd (fun k ↦ diskBlaschkeFactor (z k) w) L := by
      simpa [HasProd, SummationFilter.unconditional_filter] using hL
    have hEq : B w = L := hhp.tprod_eq
    rwa [hEq]
  -- Upgrade to locally uniform convergence on `ball 0 1`.
  have hloc : TendstoLocallyUniformlyOn P B atTop (ball 0 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK_comp
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · exact Eventually.of_forall fun _ _ h ↦ h.elim
    obtain ⟨w₀, hw₀K, hw₀_max⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
    set R : ℝ := ‖w₀‖
    have hR0 : 0 ≤ R := norm_nonneg w₀
    have hR1 : R < 1 := mem_ball_zero_iff.mp (hK_sub hw₀K)
    obtain ⟨F₀, hF₀⟩ := hcauchy_ball R hR0 hR1 (ε / 2) (half_pos hε)
    rw [eventually_atTop]
    refine ⟨F₀, fun F hF w hwK ↦ ?_⟩
    have hw_cl : w ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr (hw₀_max hwK)
    have hclose : ‖B w - P F w‖ ≤ ε / 2 := by
      have hhp : Tendsto (fun G ↦ P G w) atTop (𝓝 (B w)) := by
        simpa [HasProd, SummationFilter.unconditional_filter] using hhasProd w (hK_sub hwK)
      have hlim : Tendsto (fun G ↦ ‖P G w - P F w‖) atTop (𝓝 ‖B w - P F w‖) :=
        (hhp.sub tendsto_const_nhds).norm
      refine le_of_tendsto hlim ?_
      rw [eventually_atTop]
      exact ⟨F₀, fun G hG ↦ (hF₀ G hG F hF w hw_cl).le⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hclose (half_lt_self hε)
  have hP_diff : ∀ F : Finset ι, DifferentiableOn ℂ (P F) (ball 0 1) := fun F ↦
    differentiableOn_finset_prod F fun k _ ↦ differentiableOn_diskBlaschkeFactor (hz.mem_ball k)
  have hB_diff : DifferentiableOn ℂ B (ball 0 1) :=
    hloc.differentiableOn (Eventually.of_forall hP_diff) isOpen_ball
  have hB_le : ∀ w ∈ ball (0 : ℂ) 1, ‖B w‖ ≤ 1 := fun w hw ↦ by
    have hhp : Tendsto (fun F ↦ P F w) atTop (𝓝 (B w)) := by
      simpa [HasProd, SummationFilter.unconditional_filter] using hhasProd w hw
    refine le_of_tendsto hhp.norm (Eventually.of_forall fun F ↦ ?_)
    rw [norm_prod]
    exact real_finset_prod_le_one F (fun k _ ↦ norm_nonneg _) (fun k _ ↦ hfactor_le k w hw)
  exact ⟨B, hloc, hB_diff, hhasProd, hB_le⟩

/-- **Blaschke product derivative bound**: for any Blaschke product `B` with zero family
`(z k)_{k ∈ ι}` on `Metric.ball (0 : ℂ) 1`,
`‖deriv B w‖ ≤ ∑' k, (1 - ‖z k‖ ^ 2) / ‖1 - star (z k) * w‖ ^ 2` at every `w ∈ Metric.ball 0 1`. -/
theorem norm_deriv_blaschkeProduct_le {B : ℂ → ℂ} {ι : Type*} {z : ι → ℂ}
    (hB : IsDiskBlaschkeProductWithZeros B z) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖deriv B w‖ ≤ ∑' k : ι, (1 - ‖z k‖ ^ 2) / ‖1 - star (z k) * w‖ ^ 2 := by
  classical
  rcases hB with ⟨hz, hB_inner, c, hc, hprod⟩
  obtain ⟨B₀, hloc, -, hhasProd₀, -⟩ := blaschke_tendstoLocallyUniformlyOn hz
  have hEq : EqOn B₀ (fun u ↦ c⁻¹ * B u) (ball 0 1) := fun u hu ↦
    (hhasProd₀ u hu).unique (hprod u hu)
  have hloc' : TendstoLocallyUniformlyOn
      (fun (F : Finset ι) (u : ℂ) ↦ ∏ k ∈ F, diskBlaschkeFactor (z k) u)
      (fun u ↦ c⁻¹ * B u) atTop (ball 0 1) := hloc.congr_right hEq
  have hP_diff : ∀ F : Finset ι,
      DifferentiableOn ℂ (fun u ↦ ∏ k ∈ F, diskBlaschkeFactor (z k) u) (ball 0 1) := fun F ↦
    differentiableOn_finset_prod F fun k _ ↦ differentiableOn_diskBlaschkeFactor (hz.mem_ball k)
  have hderiv_lim : Tendsto
      (fun F : Finset ι ↦ deriv (fun u ↦ ∏ k ∈ F, diskBlaschkeFactor (z k) u) w)
      atTop (𝓝 (deriv (fun u ↦ c⁻¹ * B u) w)) :=
    (hloc'.deriv (Eventually.of_forall hP_diff) isOpen_ball).tendsto_at hw
  -- Summability of the RHS series at `w`.
  have hterm_nonneg : ∀ k : ι, 0 ≤ (1 - ‖z k‖ ^ 2) / ‖1 - star (z k) * w‖ ^ 2 := fun k ↦ by
    have hk : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz.mem_ball k)
    exact div_nonneg (by nlinarith [norm_nonneg (z k)]) (sq_nonneg _)
  have hterm_summable : Summable (fun k : ι ↦ (1 - ‖z k‖ ^ 2) / ‖1 - star (z k) * w‖ ^ 2) := by
    have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
    refine Summable.of_nonneg_of_le hterm_nonneg (fun k ↦ ?_)
      (hz.summable.mul_left (2 / (1 - ‖w‖) ^ 2))
    have hk : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz.mem_ball k)
    have hden : (1 - ‖w‖) ^ 2 ≤ ‖1 - star (z k) * w‖ ^ 2 :=
      pow_le_pow_left₀ h1w.le (one_sub_norm_le_norm_one_sub_star_mul (hz.mem_ball k)) 2
    calc (1 - ‖z k‖ ^ 2) / ‖1 - star (z k) * w‖ ^ 2
        ≤ (2 * (1 - ‖z k‖)) / (1 - ‖w‖) ^ 2 :=
          div_le_div₀ (by linarith) (by nlinarith [norm_nonneg (z k)]) (sq_pos_of_pos h1w) hden
      _ = 2 / (1 - ‖w‖) ^ 2 * (1 - ‖z k‖) := by ring
  -- Finite-product derivative bound.
  have hfin_bound : ∀ F : Finset ι,
      ‖deriv (fun u ↦ ∏ k ∈ F, diskBlaschkeFactor (z k) u) w‖ ≤
        ∑' k : ι, (1 - ‖z k‖ ^ 2) / ‖1 - star (z k) * w‖ ^ 2 := by
    intro F
    have hhd := hasDerivAt_finset_prod F fun k _ ↦
      (hasDerivAt_diskBlaschkeFactor (hz.mem_ball k) hw).differentiableAt.hasDerivAt
    rw [hhd.deriv]
    calc ‖∑ k ∈ F, (∏ j ∈ F.erase k, diskBlaschkeFactor (z j) w) *
            deriv (diskBlaschkeFactor (z k)) w‖
        ≤ ∑ k ∈ F, ‖(∏ j ∈ F.erase k, diskBlaschkeFactor (z j) w) *
            deriv (diskBlaschkeFactor (z k)) w‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ F, (1 - ‖z k‖ ^ 2) / ‖1 - star (z k) * w‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, norm_deriv_diskBlaschkeFactor (hz.mem_ball k) hw]
          have hprod_le : ‖∏ j ∈ F.erase k, diskBlaschkeFactor (z j) w‖ ≤ 1 := by
            rw [norm_prod]
            refine real_finset_prod_le_one _ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_
            rw [norm_diskBlaschkeFactor]
            exact (diskPseudoDist_lt_one hw (hz.mem_ball j)).le
          exact (mul_le_mul_of_nonneg_right hprod_le (hterm_nonneg k)).trans_eq (one_mul _)
      _ ≤ ∑' k : ι, (1 - ‖z k‖ ^ 2) / ‖1 - star (z k) * w‖ ^ 2 :=
          hterm_summable.sum_le_tsum F (fun k _ ↦ hterm_nonneg k)
  have hnorm_lim : ‖deriv (fun u ↦ c⁻¹ * B u) w‖ ≤
      ∑' k : ι, (1 - ‖z k‖ ^ 2) / ‖1 - star (z k) * w‖ ^ 2 :=
    le_of_tendsto hderiv_lim.norm (Eventually.of_forall hfin_bound)
  have hderiv_const : deriv (fun u ↦ c⁻¹ * B u) w = c⁻¹ * deriv B w :=
    deriv_const_mul c⁻¹ (hB_inner.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw))
  rw [hderiv_const, norm_mul, norm_inv, hc, inv_one, one_mul] at hnorm_lim
  exact hnorm_lim

/-- **Finite subproduct modulus bound** for any Blaschke product `B` with zero family `(z k)`:
`‖B w‖ ≤ ∏ k ∈ F, diskPseudoDist w (z k)` for every finite `F : Finset ι` and `w ∈ ball 0 1`. -/
theorem norm_blaschkeProduct_le_finset_prod {B : ℂ → ℂ} {ι : Type*} {z : ι → ℂ}
    (hB : IsDiskBlaschkeProductWithZeros B z) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (F : Finset ι) :
    ‖B w‖ ≤ ∏ k ∈ F, diskPseudoDist w (z k) := by
  classical
  rcases hB with ⟨hz, -, c, hc, hprod⟩
  have hhp : Tendsto (fun G : Finset ι ↦ ∏ k ∈ G, diskBlaschkeFactor (z k) w)
      atTop (𝓝 (c⁻¹ * B w)) := by
    simpa [HasProd, SummationFilter.unconditional_filter] using hprod w hw
  have hle : ‖c⁻¹ * B w‖ ≤ ∏ k ∈ F, diskPseudoDist w (z k) := by
    refine le_of_tendsto hhp.norm ?_
    rw [eventually_atTop]
    refine ⟨F, fun G hFG ↦ ?_⟩
    have hsplit : ∏ k ∈ G, diskBlaschkeFactor (z k) w =
        (∏ k ∈ F, diskBlaschkeFactor (z k) w) * ∏ k ∈ G \ F, diskBlaschkeFactor (z k) w := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hFG]
    rw [hsplit, norm_mul, norm_prod, norm_prod]
    simp_rw [norm_diskBlaschkeFactor]
    have hrest : ∏ k ∈ G \ F, diskPseudoDist w (z k) ≤ 1 :=
      real_finset_prod_le_one (G \ F) (fun k _ ↦ diskPseudoDist_nonneg _ _)
        (fun k _ ↦ (diskPseudoDist_lt_one hw (hz.mem_ball k)).le)
    exact (mul_le_mul_of_nonneg_left hrest
      (Finset.prod_nonneg fun k _ ↦ diskPseudoDist_nonneg _ _)).trans_eq (mul_one _)
  rwa [norm_mul, norm_inv, hc, inv_one, one_mul] at hle

end BlaschkeConvergence

/-! ### 3. Blaschke–Herglotz Factorization of Inner Functions -/

section InnerFactorization

private lemma exists_ne_zero_of_isDiskInnerFunction {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    ∃ w ∈ ball (0 : ℂ) 1, Θ w ≠ 0 := by
  by_contra h
  push Not at h
  have hpos : volume (Ioc (0 : ℝ) (2 * Real.pi)) ≠ 0 := by
    rw [Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have hne_ae : (ae (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))).NeBot := by
    rw [ae_neBot]
    intro h0
    have := congrArg (fun ν ↦ ν Set.univ) h0
    simp only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] at this
    exact hpos this
  obtain ⟨θ, hθ⟩ := (hΘ.ae_tendsto_norm_one.and
    (ae_restrict_mem measurableSet_Ioc)).exists
  have hzero : Tendsto (fun r : ℝ ↦ ‖Θ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
      (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr_ball : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr.2
    rw [h _ hr_ball, norm_zero]
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hzero hθ.1
  norm_num at h01

private lemma analyticOrderAt_ne_top_of_isDiskInnerFunction {Θ : ℂ → ℂ}
    (hΘ : IsDiskInnerFunction Θ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    analyticOrderAt Θ w ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ Θ (ball 0 1) := hΘ.differentiableOn.analyticOnNhd isOpen_ball
  obtain ⟨u, hu, hu0⟩ := exists_ne_zero_of_isDiskInnerFunction hΘ
  intro htop
  have hzero_on := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected hw (analyticOrderAt_eq_top.mp htop)
  exact hu0 (hzero_on hu)

private lemma hasProd_tail_ne_zero {ι : Type*} {z : ι → ℂ} (hz : SatisfiesDiskBlaschkeCondition z)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hdisj : ∀ k : ι, z k ≠ w) :
    (∏' k : ι, diskBlaschkeFactor (z k) w) ≠ 0 := by
  classical
  obtain ⟨B, -, -, hhasProd, -⟩ := blaschke_tendstoLocallyUniformlyOn hz
  have hB : B w = ∏' k : ι, diskBlaschkeFactor (z k) w := (hhasProd w hw).tprod_eq.symm
  rw [← hB]
  have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
  set C : ℝ := (1 + ‖w‖) / (1 - ‖w‖)
  have hC : 0 < C := div_pos (by linarith [norm_nonneg w]) h1w
  obtain ⟨F₀, hF₀⟩ := exists_finset_tail_sum_lt hz.summable (by positivity : 0 < 1 / (2 * C))
  have htail_le : ∀ s : Finset ι, Disjoint s F₀ →
      ∑ k ∈ s, ‖diskBlaschkeFactor (z k) w - 1‖ ≤ 1 / 2 := by
    intro s hs
    calc ∑ k ∈ s, ‖diskBlaschkeFactor (z k) w - 1‖
        ≤ ∑ k ∈ s, C * (1 - ‖z k‖) :=
          Finset.sum_le_sum fun k _ ↦ norm_sub_one_diskBlaschkeFactor_le (hz.mem_ball k) hw
      _ = C * ∑ k ∈ s, (1 - ‖z k‖) := (Finset.mul_sum _ _ _).symm
      _ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left (hF₀ s hs).le hC.le
      _ = 1 / 2 := by field_simp [hC.ne']
  have hF₀_ne : ∏ k ∈ F₀, diskBlaschkeFactor (z k) w ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_
    rw [← norm_ne_zero_iff, norm_diskBlaschkeFactor]
    exact (diskPseudoDist_pos_of_ne hw (hz.mem_ball k) (hdisj k).symm).ne'
  have hF₀_pos : 0 < ‖∏ k ∈ F₀, diskBlaschkeFactor (z k) w‖ := norm_pos_iff.mpr hF₀_ne
  have hhp : Tendsto (fun F : Finset ι ↦ ∏ k ∈ F, diskBlaschkeFactor (z k) w)
      atTop (𝓝 (B w)) := by
    simpa [HasProd, SummationFilter.unconditional_filter] using hhasProd w hw
  have hge : (1 / 2) * ‖∏ k ∈ F₀, diskBlaschkeFactor (z k) w‖ ≤ ‖B w‖ := by
    refine ge_of_tendsto hhp.norm ?_
    rw [eventually_atTop]
    refine ⟨F₀, fun F hF ↦ ?_⟩
    have hsplit : ∏ k ∈ F, diskBlaschkeFactor (z k) w =
        (∏ k ∈ F₀, diskBlaschkeFactor (z k) w) * ∏ k ∈ F \ F₀, diskBlaschkeFactor (z k) w := by
      rw [← Finset.prod_union Finset.sdiff_disjoint.symm, Finset.union_sdiff_of_subset hF]
    have htail_norm : 1 / 2 ≤ ‖∏ k ∈ F \ F₀, diskBlaschkeFactor (z k) w‖ := by
      have hsub := norm_finset_prod_sub_one_le (F \ F₀) (fun k ↦ diskBlaschkeFactor (z k) w)
        (fun k _ ↦ by
          rw [norm_diskBlaschkeFactor]
          exact (diskPseudoDist_lt_one hw (hz.mem_ball k)).le)
      have htri := norm_sub_norm_le (1 : ℂ) (∏ k ∈ F \ F₀, diskBlaschkeFactor (z k) w)
      rw [norm_one, norm_sub_rev] at htri
      linarith [htail_le (F \ F₀) Finset.sdiff_disjoint]
    rw [hsplit, norm_mul, mul_comm (1 / 2)]
    exact mul_le_mul_of_nonneg_left htail_norm hF₀_pos.le
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hge)

private lemma analyticOrderAt_diskBlaschkeFactor_self {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    analyticOrderAt (diskBlaschkeFactor a) a = 1 := by
  have han : AnalyticAt ℂ (diskBlaschkeFactor a) a :=
    (differentiableOn_diskBlaschkeFactor ha).analyticAt (isOpen_ball.mem_nhds ha)
  have hfac : ∀ᶠ z in 𝓝 a, diskBlaschkeFactor a z =
      (z - a) ^ 1 * (if a = 0 then (1 : ℂ) else -((‖a‖ : ℂ) / a) / (1 - star a * z)) := by
    filter_upwards [isOpen_ball.mem_nhds ha] with z _
    by_cases ha0 : a = 0
    · subst ha0; simp
    · rw [diskBlaschkeFactor_def, ite_eq_right ha0, ite_eq_right ha0, pow_one]
      ring
  have hg_an : AnalyticAt ℂ
      (fun z ↦ if a = 0 then (1 : ℂ) else -((‖a‖ : ℂ) / a) / (1 - star a * z)) a := by
    by_cases ha0 : a = 0
    · simp only [ha0, ↓reduceIte]; exact analyticAt_const
    · simp only [ite_eq_right ha0]
      exact analyticAt_const.div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
        (one_sub_star_mul_ne_zero ha ha)
  have hg_ne : (if a = 0 then (1 : ℂ) else -((‖a‖ : ℂ) / a) / (1 - star a * a)) ≠ 0 := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · rw [ite_eq_right ha0]
      exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)) ha0))
        (one_sub_star_mul_ne_zero ha ha)
  exact han.analyticOrderAt_eq_natCast.mpr ⟨_, hg_an, hg_ne, by
    simpa [smul_eq_mul] using hfac⟩

private lemma circle_coe_sub_ne_zero {ζ : Circle} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (ζ : ℂ) - w ≠ 0 := by
  intro h
  have heq : (ζ : ℂ) = w := sub_eq_zero.mp h
  have hlt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [← heq, Circle.norm_coe] at hlt
  exact lt_irrefl 1 hlt

private lemma re_add_div_sub_circle {ζ : Circle} {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (((ζ : ℂ) + w) / ((ζ : ℂ) - w)).re = (1 - ‖w‖ ^ 2) / ‖(ζ : ℂ) - w‖ ^ 2 := by
  have hζ : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
  have hden : (ζ : ℂ) - w ≠ 0 := circle_coe_sub_ne_zero hw
  rw [Complex.div_re, Complex.normSq_eq_norm_sq]
  have hsq : ((ζ : ℂ).re ^ 2 + (ζ : ℂ).im ^ 2) = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hζ, one_pow]
  have hwsq : (w.re ^ 2 + w.im ^ 2) = ‖w‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  have hden2 : ‖(ζ : ℂ) - w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hden)
  field_simp [hden2]
  linarith

private lemma re_herglotzTransform_eq {μ : Measure Circle} [IsFiniteMeasure μ]
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (μ.herglotzTransform w).re =
      ∫ ζ : Circle, (1 - ‖w‖ ^ 2) / ‖(ζ : ℂ) - w‖ ^ 2 ∂μ := by
  rw [Measure.herglotzTransform_def]
  have hcont : Continuous (fun ζ : Circle ↦ ((ζ : ℂ) + w) / ((ζ : ℂ) - w)) :=
    (continuous_subtype_val.add continuous_const).div
      (continuous_subtype_val.sub continuous_const) (fun _ ↦ circle_coe_sub_ne_zero hw)
  have hint : Integrable (fun ζ : Circle ↦ ((ζ : ℂ) + w) / ((ζ : ℂ) - w)) μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : (∫ ζ : Circle, ((ζ : ℂ) + w) / ((ζ : ℂ) - w) ∂μ).re =
      ∫ ζ : Circle, (((ζ : ℂ) + w) / ((ζ : ℂ) - w)).re ∂μ :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  refine integral_congr_ae (ae_of_all _ fun _ ↦ re_add_div_sub_circle hw)

/-- **Blaschke–Herglotz factorization of inner functions**: every inner function `Θ` on
`Metric.ball (0 : ℂ) 1` factors as `Θ = B * S` on `Metric.ball (0 : ℂ) 1`, where `B` is a
Blaschke product with zero family `(z k)_{k ∈ ι}` satisfying the Blaschke condition, `S` is a
zero-free inner function whose negative log-modulus is the Poisson integral of a finite Borel
measure `μ` on `Circle`, and `μ = 0` implies `IsDiskBlaschkeProductWithZeros Θ z`. -/
theorem exists_blaschke_herglotz_factorization {Θ : ℂ → ℂ} (hΘ : IsDiskInnerFunction Θ) :
    ∃ (ι : Type) (z : ι → ℂ) (B S : ℂ → ℂ) (μ : Measure Circle),
      SatisfiesDiskBlaschkeCondition z ∧
      IsDiskBlaschkeProductWithZeros B z ∧
      IsDiskInnerFunction S ∧
      IsFiniteMeasure μ ∧
      (∀ w ∈ ball (0 : ℂ) 1, Θ w = B w * S w) ∧
      (∀ w ∈ ball (0 : ℂ) 1,
        -Real.log ‖S w‖ = ∫ ζ : Circle, (1 - ‖w‖ ^ 2) / ‖(ζ : ℂ) - w‖ ^ 2 ∂μ) ∧
      (μ = 0 → IsDiskBlaschkeProductWithZeros Θ z) := by
  classical
  have hΘ_an : AnalyticOnNhd ℂ Θ (ball 0 1) := hΘ.differentiableOn.analyticOnNhd isOpen_ball
  have hΘ_ne_top : ∀ w ∈ ball (0 : ℂ) 1, analyticOrderAt Θ w ≠ ⊤ := fun w hw ↦
    analyticOrderAt_ne_top_of_isDiskInnerFunction hΘ hw
  -- Step 1: Index the zeros of `Θ` in `ball 0 1` with multiplicity.
  let Z := {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ Θ w = 0}
  let ι : Type := Σ w : Z, Fin (analyticOrderNatAt Θ w.1)
  let z : ι → ℂ := fun k ↦ k.1.1
  have hz_ball : ∀ k : ι, z k ∈ ball (0 : ℂ) 1 := fun k ↦ k.1.2.1
  -- Step 2: Verify the Blaschke condition via Jensen's formula.
  have hz_cond : SatisfiesDiskBlaschkeCondition z := by
    refine ⟨hz_ball, ?_⟩
    set m : ℕ := analyticOrderNatAt Θ 0
    set c₀ : ℂ := meromorphicTrailingCoeffAt Θ 0
    have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have h0_ne_top : meromorphicOrderAt Θ 0 ≠ ⊤ := by
      rw [(hΘ_an 0 h0_ball).meromorphicOrderAt_eq]
      rcases h : analyticOrderAt Θ 0 with _ | n
      · exact False.elim (hΘ_ne_top 0 h0_ball h)
      · exact WithTop.coe_ne_top
    have hc₀_ne : c₀ ≠ 0 :=
      (hΘ_an 0 h0_ball).meromorphicAt.meromorphicTrailingCoeffAt_ne_zero h0_ne_top
    refine summable_of_sum_le (c := (m : ℝ) - Real.log ‖c₀‖)
      (fun k ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hz_ball k)).le) fun F ↦ ?_
    let F₀ := F.filter (fun k ↦ z k = 0)
    let Fpos := F.filter (fun k ↦ z k ≠ 0)
    have hsplit : ∑ k ∈ F, (1 - ‖z k‖) =
        (∑ k ∈ F₀, (1 - ‖z k‖)) + ∑ k ∈ Fpos, (1 - ‖z k‖) :=
      (Finset.sum_filter_add_sum_filter_not F (fun k ↦ z k = 0) _).symm
    -- Contribution of zeros at `0`.
    have hF₀_le : ∑ k ∈ F₀, (1 - ‖z k‖) ≤ (m : ℝ) := by
      have hcard : F₀.card ≤ m := by
        have hinj : Set.InjOn (fun k : ι ↦ k.2.val) (F₀ : Set ι) := by
          intro a ha b hb hval
          have ha0 : a.1.1 = 0 := (Finset.mem_filter.mp ha).2
          have hb0 : b.1.1 = 0 := (Finset.mem_filter.mp hb).2
          have h1 : a.1 = b.1 := Subtype.ext (ha0.trans hb0.symm)
          cases a with | mk a1 a2 =>
          cases b with | mk b1 b2 =>
          dsimp only at h1 hval
          subst h1
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
        have hsub : F₀.image (fun k : ι ↦ k.2.val) ⊆ Finset.range m := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
          have hk0 : k.1.1 = 0 := (Finset.mem_filter.mp hk).2
          rw [Finset.mem_range]
          have heq : analyticOrderNatAt Θ k.1.1 = m := congrArg (analyticOrderNatAt Θ) hk0
          exact heq ▸ k.2.isLt
        calc F₀.card = (F₀.image (fun k : ι ↦ k.2.val)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range m).card := Finset.card_le_card hsub
          _ = m := Finset.card_range m
      calc ∑ k ∈ F₀, (1 - ‖z k‖)
          ≤ ∑ _k ∈ F₀, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by linarith [norm_nonneg (z k)]
        _ = (F₀.card : ℝ) := by simp
        _ ≤ (m : ℝ) := Nat.cast_le.mpr hcard
    -- Contribution of nonzero zeros via Jensen's formula as `R ↑ 1`.
    have hFpos_le : ∑ k ∈ Fpos, (1 - ‖z k‖) ≤ -Real.log ‖c₀‖ := by
      have hlim_lhs : Tendsto (fun R : ℝ ↦ ∑ k ∈ Fpos, (1 - ‖z k‖ / R))
          (𝓝[<] 1) (𝓝 (∑ k ∈ Fpos, (1 - ‖z k‖))) := by
        induction Fpos using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          have hcont : ContinuousAt (fun R : ℝ ↦ 1 - ‖z a‖ / R) 1 :=
            continuousAt_const.sub (continuousAt_const.div continuousAt_id one_ne_zero)
          have ha_lim : Tendsto (fun R : ℝ ↦ 1 - ‖z a‖ / R) (𝓝[<] 1) (𝓝 (1 - ‖z a‖)) := by
            simpa only [div_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
          exact ha_lim.add ih
      have hlim_rhs : Tendsto (fun R : ℝ ↦ -(m : ℝ) * Real.log R - Real.log ‖c₀‖)
          (𝓝[<] 1) (𝓝 (-Real.log ‖c₀‖)) := by
        have hlog : Tendsto Real.log (𝓝[<] 1) (𝓝 0) := by
          simpa [Real.log_one] using
            (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
        simpa using ((tendsto_const_nhds (x := -(m : ℝ))).mul hlog).sub
          (tendsto_const_nhds (x := Real.log ‖c₀‖))
      let R₀ : ℝ := if hne : Fpos.Nonempty then Fpos.sup' hne (fun k ↦ ‖z k‖) else 0
      have hR₀_lt : R₀ < 1 := by
        dsimp only [R₀]
        split_ifs with hne
        · rw [Finset.sup'_lt_iff]
          intro k _
          exact mem_ball_zero_iff.mp (hz_ball k)
        · exact zero_lt_one
      have hR₀_nonneg : 0 ≤ R₀ := by
        dsimp only [R₀]
        split_ifs with hne
        · obtain ⟨k, hk⟩ := hne
          exact (norm_nonneg (z k)).trans (Finset.le_sup' (fun k ↦ ‖z k‖) hk)
        · exact le_rfl
      refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
      filter_upwards [Ioo_mem_nhdsLT hR₀_lt] with R hR
      have hR_pos : 0 < R := lt_of_le_of_lt hR₀_nonneg hR.1
      have hR_abs : |R| = R := abs_of_pos hR_pos
      have hcb_sub : closedBall (0 : ℂ) |R| ⊆ ball (0 : ℂ) 1 := by
        rw [hR_abs]
        exact closedBall_subset_ball hR.2
      have hΘ_cb : AnalyticOnNhd ℂ Θ (closedBall 0 |R|) := hΘ_an.mono hcb_sub
      have hjensen := hΘ_cb.meromorphicOn.circleAverage_log_norm hR_pos.ne'
      have havg_nonpos : Real.circleAverage (fun w ↦ Real.log ‖Θ w‖) 0 R ≤ 0 := by
        have hle_zero : ∀ θ : ℝ, Real.log ‖Θ (circleMap 0 R θ)‖ ≤ 0 := fun θ ↦ by
          have hw : circleMap (0 : ℂ) R θ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_circleMap_zero, hR_abs]
            exact hR.2
          exact Real.log_nonpos (norm_nonneg _) (hΘ.norm_le_one hw)
        rw [Real.circleAverage_def, smul_eq_mul]
        refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr Real.two_pi_pos.le) ?_
        have hneg : 0 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, -Real.log ‖Θ (circleMap 0 R θ)‖ :=
          intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦
            neg_nonneg.mpr (hle_zero θ)
        rw [intervalIntegral.integral_neg] at hneg
        linarith
      have hdiv0 : MeromorphicOn.divisor Θ (closedBall 0 |R|) 0 = (m : ℤ) := by
        have h0cb : (0 : ℂ) ∈ closedBall (0 : ℂ) |R| := mem_closedBall_self (abs_nonneg R)
        rw [MeromorphicOn.divisor_apply hΘ_cb.meromorphicOn h0cb,
          (hΘ_cb 0 h0cb).meromorphicOrderAt_eq]
        rcases h : analyticOrderAt Θ 0 with _ | n
        · exact False.elim (hΘ_ne_top 0 h0_ball h)
        · simp only [m, analyticOrderNatAt, h]
          rfl
      have hterm_nonneg : ∀ u : ℂ,
          0 ≤ (MeromorphicOn.divisor Θ (closedBall 0 |R|) u : ℝ) *
            Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
        intro u
        by_cases hu : u ∈ closedBall (0 : ℂ) |R|
        · have hdiv_u : (MeromorphicOn.divisor Θ (closedBall 0 |R|) u : ℝ) =
              (analyticOrderNatAt Θ u : ℝ) := by
            rw [MeromorphicOn.divisor_apply hΘ_cb.meromorphicOn hu,
              (hΘ_cb u hu).meromorphicOrderAt_eq]
            rcases h : analyticOrderAt Θ u with _ | n
            · exact False.elim (hΘ_ne_top u (hcb_sub hu) h)
            · simp only [analyticOrderNatAt, h]
              change ((n : ℤ) : ℝ) = (n : ℝ)
              norm_cast
          rw [hdiv_u]
          refine mul_nonneg (Nat.cast_nonneg _) ?_
          by_cases hu0 : u = 0
          · subst hu0; simp
          · have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
            have hunorm_le : ‖u‖ ≤ R := by
              simpa only [mem_closedBall_zero_iff, hR_abs] using hu
            rw [zero_sub, norm_neg, ← div_eq_mul_inv]
            exact Real.log_nonneg ((one_le_div hunorm_pos).mpr hunorm_le)
        · simp [hu]
      let U : Finset ℂ := Fpos.image z
      have hU_le_finsum : ∑ u ∈ U,
            (MeromorphicOn.divisor Θ (closedBall 0 |R|) u : ℝ) *
              Real.log (R * ‖(0 : ℂ) - u‖⁻¹) ≤
          ∑ᶠ u : ℂ, (MeromorphicOn.divisor Θ (closedBall 0 |R|) u : ℝ) *
            Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
        have hsupp : Function.HasFiniteSupport
            (fun u : ℂ ↦ (MeromorphicOn.divisor Θ (closedBall 0 |R|) u : ℝ) *
              Real.log (R * ‖(0 : ℂ) - u‖⁻¹)) := by
          refine ((MeromorphicOn.divisor Θ (closedBall 0 |R|)).finiteSupport
            (isCompact_closedBall 0 |R|)).subset fun u hu ↦ ?_
          intro h0
          exact hu (by simp [h0])
        rw [finsum_eq_sum_of_support_subset
          (f := fun u : ℂ ↦ (MeromorphicOn.divisor Θ (closedBall 0 |R|) u : ℝ) *
            Real.log (R * ‖(0 : ℂ) - u‖⁻¹))
          (s := U ∪ hsupp.toFinset)
          (fun u hu ↦ Finset.mem_union_right _ (hsupp.mem_toFinset.mpr hu))]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun u _ _ ↦ hterm_nonneg u)
      have hFpos_le_U : ∑ k ∈ Fpos, (1 - ‖z k‖ / R) ≤
          ∑ u ∈ U, (MeromorphicOn.divisor Θ (closedBall 0 |R|) u : ℝ) *
            Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := z) (t := U)
          (fun k hk ↦ Finset.mem_image_of_mem z hk)]
        refine Finset.sum_le_sum fun u hu ↦ ?_
        rcases Finset.mem_image.mp hu with ⟨k₀, hk₀, rfl⟩
        have hk₀_ne : z k₀ ≠ 0 := (Finset.mem_filter.mp hk₀).2
        have hk₀_norm_le : ‖z k₀‖ ≤ R₀ := by
          dsimp only [R₀]
          rw [dite_eq_left ⟨k₀, hk₀⟩]
          exact Finset.le_sup' (fun k ↦ ‖z k‖) hk₀
        have hk₀_cb : z k₀ ∈ closedBall (0 : ℂ) |R| := by
          rw [mem_closedBall_zero_iff, hR_abs]
          exact hk₀_norm_le.trans hR.1.le
        have hdiv_u : (MeromorphicOn.divisor Θ (closedBall 0 |R|) (z k₀) : ℝ) =
            (analyticOrderNatAt Θ (z k₀) : ℝ) := by
          rw [MeromorphicOn.divisor_apply hΘ_cb.meromorphicOn hk₀_cb,
            (hΘ_cb (z k₀) hk₀_cb).meromorphicOrderAt_eq]
          rcases h : analyticOrderAt Θ (z k₀) with _ | n
          · exact False.elim (hΘ_ne_top (z k₀) (hz_ball k₀) h)
          · simp only [analyticOrderNatAt, h]
            change ((n : ℤ) : ℝ) = (n : ℝ)
            norm_cast
        have hcard_fiber :
            (Fpos.filter fun k ↦ z k = z k₀).card ≤ analyticOrderNatAt Θ (z k₀) := by
          let fib := Fpos.filter fun k ↦ z k = z k₀
          have hinj : Set.InjOn (fun k : ι ↦ k.2.val) (fib : Set ι) := by
            intro a ha b hb hval
            have ha' : a.1.1 = z k₀ := (Finset.mem_filter.mp ha).2
            have hb' : b.1.1 = z k₀ := (Finset.mem_filter.mp hb).2
            have h1 : a.1 = b.1 := Subtype.ext (ha'.trans hb'.symm)
            cases a with | mk a1 a2 =>
            cases b with | mk b1 b2 =>
            dsimp only at h1 hval
            subst h1
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
          have hsub :
              fib.image (fun k : ι ↦ k.2.val) ⊆ Finset.range (analyticOrderNatAt Θ (z k₀)) := by
            intro n hn
            rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
            have hkz : k.1.1 = z k₀ := (Finset.mem_filter.mp hk).2
            rw [Finset.mem_range]
            have hlt : k.2.val < analyticOrderNatAt Θ k.1.1 := k.2.isLt
            exact hkz ▸ hlt
          calc fib.card = (fib.image (fun k : ι ↦ k.2.val)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (analyticOrderNatAt Θ (z k₀))).card := Finset.card_le_card hsub
            _ = analyticOrderNatAt Θ (z k₀) := Finset.card_range _
        have hlog_ge : 1 - ‖z k₀‖ / R ≤ Real.log (R * ‖(0 : ℂ) - z k₀‖⁻¹) := by
          have hpos : 0 < ‖z k₀‖ / R := div_pos (norm_pos_iff.mpr hk₀_ne) hR_pos
          have h1 := Real.log_le_sub_one_of_pos hpos
          have hinv : R * ‖(0 : ℂ) - z k₀‖⁻¹ = (‖z k₀‖ / R)⁻¹ := by
            rw [zero_sub, norm_neg, inv_div, div_eq_mul_inv]
          rw [hinv, Real.log_inv]
          linarith
        have h1sub_nonneg : 0 ≤ 1 - ‖z k₀‖ / R := by
          rw [sub_nonneg, div_le_one hR_pos]
          exact hk₀_norm_le.trans hR.1.le
        rw [hdiv_u]
        calc ∑ k ∈ Fpos.filter (fun k ↦ z k = z k₀), (1 - ‖z k‖ / R)
            = ((Fpos.filter (fun k ↦ z k = z k₀)).card : ℝ) * (1 - ‖z k₀‖ / R) := by
              rw [Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2],
                Finset.sum_const, nsmul_eq_mul]
          _ ≤ (analyticOrderNatAt Θ (z k₀) : ℝ) * Real.log (R * ‖(0 : ℂ) - z k₀‖⁻¹) :=
              mul_le_mul (Nat.cast_le.mpr hcard_fiber) hlog_ge h1sub_nonneg (Nat.cast_nonneg _)
      rw [hdiv0] at hjensen
      push_cast at hjensen
      dsimp only [c₀] at *
      linarith
    linarith
  -- Step 3: Build the Blaschke product `B` with zero family `z`.
  obtain ⟨B, -, hB_diff, hB_hasProd, hB_le⟩ := blaschke_tendstoLocallyUniformlyOn hz_cond
  have hB_an : AnalyticOnNhd ℂ B (ball 0 1) := hB_diff.analyticOnNhd isOpen_ball
  -- Step 4: Match divisors of `Θ` and `B` on `ball 0 1` and apply `DivisorFactorization`.
  have hB_order : ∀ w ∈ ball (0 : ℂ) 1,
      analyticOrderAt B w = analyticOrderAt Θ w := by
    intro w hw
    let Fw : Finset ι :=
      if h0 : Θ w = 0 then
        Finset.univ.image (fun j : Fin (analyticOrderNatAt Θ w) ↦ ⟨⟨w, hw, h0⟩, j⟩)
      else ∅
    have hFw_mem : ∀ k : ι, k ∈ Fw ↔ z k = w := by
      intro k
      by_cases h0 : Θ w = 0
      · simp only [Fw, dite_eq_left h0, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩; rfl
        · intro hkw
          refine ⟨k.2.cast (congrArg (analyticOrderNatAt Θ) hkw), ?_⟩
          cases k with | mk k1 k2 =>
          dsimp only [z] at hkw
          have h1 : (⟨w, hw, h0⟩ : Z) = k1 := Subtype.ext hkw.symm
          subst h1
          rfl
      · simp only [Fw, dite_eq_right h0, Finset.notMem_empty, false_iff]
        intro hkw
        exact h0 (hkw ▸ k.1.2.2)
    have hFw_card : Fw.card = analyticOrderNatAt Θ w := by
      by_cases h0 : Θ w = 0
      · simp only [Fw, dite_eq_left h0]
        rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
          simpa using (Sigma.mk.inj_iff.mp h).2), Finset.card_fin]
      · simp only [Fw, dite_eq_right h0, Finset.card_empty]
        have hord0 : analyticOrderAt Θ w = 0 :=
          (hΘ_an w hw).analyticOrderAt_eq_zero.mpr h0
        simp [analyticOrderNatAt, hord0]
    let ι' := {k : ι // k ∉ Fw}
    let z' : ι' → ℂ := fun k ↦ z k.1
    have hz'_cond : SatisfiesDiskBlaschkeCondition z' :=
      ⟨fun k ↦ hz_ball k.1, hz_cond.summable.subtype _⟩
    obtain ⟨Btail, -, hBtail_diff, hBtail_hasProd, -⟩ := blaschke_tendstoLocallyUniformlyOn hz'_cond
    have hBtail_ne : Btail w ≠ 0 := by
      rw [← (hBtail_hasProd w hw).tprod_eq]
      exact hasProd_tail_ne_zero hz'_cond hw (fun k ↦ by
        intro heq
        exact k.2 ((hFw_mem k.1).mpr heq))
    have hB_eq_mul : ∀ u ∈ ball (0 : ℂ) 1,
        B u = (∏ k ∈ Fw, diskBlaschkeFactor (z k) u) * Btail u := by
      intro u hu
      have hp1 : HasProd (fun k : ι ↦ diskBlaschkeFactor (z k) u) (B u) := hB_hasProd u hu
      have hp2 : Tendsto (fun G : Finset ι' ↦ ∏ x ∈ G, diskBlaschkeFactor (z' x) u)
          atTop (𝓝 (Btail u)) := by
        simpa [HasProd, SummationFilter.unconditional_filter] using hBtail_hasProd u hu
      have hlim : Tendsto (fun F : Finset ι ↦ ∏ k ∈ F, diskBlaschkeFactor (z k) u)
          atTop (𝓝 ((∏ k ∈ Fw, diskBlaschkeFactor (z k) u) * Btail u)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨G₀, hG₀⟩ := Metric.tendsto_atTop.mp
          (hp2.const_mul (∏ k ∈ Fw, diskBlaschkeFactor (z k) u)) ε hε
        refine ⟨Fw ∪ G₀.image Subtype.val, fun F hF ↦ ?_⟩
        let G : Finset ι' := (F \ Fw).attach.image fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
        have hG_ge : G₀ ≤ G := by
          intro x hx
          refine Finset.mem_image.mpr ⟨⟨x.1, Finset.mem_sdiff.mpr
            ⟨hF (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)), x.2⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        have hF_split : ∏ k ∈ F, diskBlaschkeFactor (z k) u =
            (∏ k ∈ Fw, diskBlaschkeFactor (z k) u) * ∏ x ∈ G, diskBlaschkeFactor (z' x) u := by
          have hsub : Fw ⊆ F := Finset.subset_union_left.trans hF
          rw [← Finset.union_sdiff_of_subset hsub, Finset.prod_union Finset.sdiff_disjoint.symm]
          congr 1
          refine (Finset.prod_nbij (s := G) (t := F \ Fw) (fun x : ι' ↦ x.1) ?_ ?_ ?_
            (fun _ _ ↦ rfl)).symm
          · intro x hx; rcases Finset.mem_image.mp hx with ⟨y, -, rfl⟩; exact y.2
          · intro x _ y _ hxy; exact Subtype.ext hxy
          · intro k hk
            exact ⟨⟨k, (Finset.mem_sdiff.mp hk).2⟩,
              Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
        rw [hF_split]
        exact hG₀ G hG_ge
      have hp1' : HasProd (fun k : ι ↦ diskBlaschkeFactor (z k) u)
          ((∏ k ∈ Fw, diskBlaschkeFactor (z k) u) * Btail u) := by
        simpa [HasProd, SummationFilter.unconditional_filter] using hlim
      exact hp1.unique hp1'
    have hB_ev : B =ᶠ[𝓝 w] fun u ↦ (∏ k ∈ Fw, diskBlaschkeFactor (z k) u) * Btail u := by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      exact hB_eq_mul u hu
    rw [analyticOrderAt_congr hB_ev]
    have hprod_an : AnalyticAt ℂ (fun u ↦ ∏ k ∈ Fw, diskBlaschkeFactor (z k) u) w :=
      (differentiableOn_finset_prod Fw fun k _ ↦
        differentiableOn_diskBlaschkeFactor (hz_ball k)).analyticAt (isOpen_ball.mem_nhds hw)
    have htail_an : AnalyticAt ℂ Btail w :=
      hBtail_diff.analyticAt (isOpen_ball.mem_nhds hw)
    change analyticOrderAt ((fun u ↦ ∏ k ∈ Fw, diskBlaschkeFactor (z k) u) * Btail) w = _
    rw [analyticOrderAt_mul hprod_an htail_an,
      htail_an.analyticOrderAt_eq_zero.mpr hBtail_ne, add_zero]
    have hord_prod : analyticOrderAt (fun u ↦ ∏ k ∈ Fw, diskBlaschkeFactor (z k) u) w =
        (Fw.card : ℕ∞) := by
      have hgen : ∀ s : Finset ι, (∀ k ∈ s, z k = w) →
          analyticOrderAt (fun u ↦ ∏ k ∈ s, diskBlaschkeFactor (z k) u) w = (s.card : ℕ∞) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp [analyticOrderAt_const]
        | insert a s ha ih =>
          have ha_eq : z a = w := hs a (Finset.mem_insert_self a s)
          have hs_eq : ∀ k ∈ s, z k = w := fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
          have hfn : (fun u ↦ ∏ k ∈ insert a s, diskBlaschkeFactor (z k) u) =
              diskBlaschkeFactor (z a) * fun u ↦ ∏ k ∈ s, diskBlaschkeFactor (z k) u :=
            funext fun u ↦ Finset.prod_insert ha
          have hs_an : AnalyticAt ℂ (fun u ↦ ∏ k ∈ s, diskBlaschkeFactor (z k) u) w :=
            (differentiableOn_finset_prod s fun k _ ↦
              differentiableOn_diskBlaschkeFactor (hz_ball k)).analyticAt (isOpen_ball.mem_nhds hw)
          rw [hfn, analyticOrderAt_mul
            ((differentiableOn_diskBlaschkeFactor (hz_ball a)).analyticAt (isOpen_ball.mem_nhds hw))
            hs_an, ha_eq, analyticOrderAt_diskBlaschkeFactor_self hw, ih hs_eq,
            Finset.card_insert_of_notMem ha]
          norm_cast
          ring
      exact hgen Fw fun k hk ↦ (hFw_mem k).mp hk
    rw [hord_prod, hFw_card, analyticOrderNatAt, ENat.natCast_toNat (hΘ_ne_top w hw)]
  have hB_ne_zero : ∃ w ∈ ball (0 : ℂ) 1, B w ≠ 0 := by
    obtain ⟨w, hw, hw0⟩ := exists_ne_zero_of_isDiskInnerFunction hΘ
    refine ⟨w, hw, ?_⟩
    have hord : analyticOrderAt B w = 0 := by
      rw [hB_order w hw]
      exact (hΘ_an w hw).analyticOrderAt_eq_zero.mpr hw0
    exact (hB_an w hw).analyticOrderAt_eq_zero.mp hord
  have hdiv_eq : MeromorphicOn.divisor Θ (ball 0 1) = MeromorphicOn.divisor B (ball 0 1) := by
    ext w
    by_cases hw : w ∈ ball (0 : ℂ) 1
    · rw [MeromorphicOn.divisor_apply hΘ_an.meromorphicOn hw,
        MeromorphicOn.divisor_apply hB_an.meromorphicOn hw,
        (hΘ_an w hw).meromorphicOrderAt_eq, (hB_an w hw).meromorphicOrderAt_eq,
        hB_order w hw]
    · simp [hw]
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) := Metric.contractibleSpace_ball zero_lt_one
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hL_diff, hΘ_eq_mul⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    hsc isOpen_ball
    hΘ_an hB_an (exists_ne_zero_of_isDiskInnerFunction hΘ) hB_ne_zero hdiv_eq
  let S : ℂ → ℂ := fun w ↦ Complex.exp (L w)
  have hS_diff : DifferentiableOn ℂ S (ball 0 1) := fun w hw ↦
    Complex.differentiableAt_exp.comp_differentiableWithinAt w (hL_diff w hw)
  -- Step 5: `‖S w‖ ≤ 1` on `ball 0 1` by maximum modulus on finite-subproduct quotients.
  have hS_le : ∀ w ∈ ball (0 : ℂ) 1, ‖S w‖ ≤ 1 := by
    intro w hw
    have htail_S_le : ∀ F : Finset ι,
        ‖(∏' k : {k : ι // k ∉ F}, diskBlaschkeFactor (z k.1) w) * S w‖ ≤ 1 := by
      intro F
      let ιF := {k : ι // k ∉ F}
      let zF : ιF → ℂ := fun k ↦ z k.1
      have hzF : SatisfiesDiskBlaschkeCondition zF :=
        ⟨fun k ↦ hz_ball k.1, hz_cond.summable.subtype _⟩
      obtain ⟨Btail, -, hBtail_diff, hBtail_hp, -⟩ := blaschke_tendstoLocallyUniformlyOn hzF
      have hBtail_eq : Btail w = ∏' k : ιF, diskBlaschkeFactor (z k.1) w :=
        (hBtail_hp w hw).tprod_eq.symm
      rw [← hBtail_eq]
      let H : ℂ → ℂ := fun u ↦ Btail u * S u
      have hH_diff : DifferentiableOn ℂ H (ball 0 1) := hBtail_diff.mul hS_diff
      have hΘ_split : ∀ u ∈ ball (0 : ℂ) 1,
          Θ u = (∏ k ∈ F, diskBlaschkeFactor (z k) u) * H u := by
        intro u hu
        have hB_split : B u = (∏ k ∈ F, diskBlaschkeFactor (z k) u) * Btail u := by
          have hp1 := hB_hasProd u hu
          have hp2 : Tendsto (fun G : Finset ιF ↦ ∏ x ∈ G, diskBlaschkeFactor (zF x) u)
              atTop (𝓝 (Btail u)) := by
            simpa [HasProd, SummationFilter.unconditional_filter] using hBtail_hp u hu
          have hlim : Tendsto (fun G : Finset ι ↦ ∏ k ∈ G, diskBlaschkeFactor (z k) u)
              atTop (𝓝 ((∏ k ∈ F, diskBlaschkeFactor (z k) u) * Btail u)) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨G₀, hG₀⟩ := Metric.tendsto_atTop.mp
              (hp2.const_mul (∏ k ∈ F, diskBlaschkeFactor (z k) u)) ε hε
            refine ⟨F ∪ G₀.image Subtype.val, fun G hG ↦ ?_⟩
            let G' : Finset ιF := (G \ F).attach.image fun x ↦ ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
            have hG'_ge : G₀ ≤ G' := fun x hx ↦ Finset.mem_image.mpr
              ⟨⟨x.1, Finset.mem_sdiff.mpr
                ⟨hG (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)), x.2⟩⟩,
                Finset.mem_attach _ _, rfl⟩
            have hG_eq : ∏ k ∈ G, diskBlaschkeFactor (z k) u =
                (∏ k ∈ F, diskBlaschkeFactor (z k) u) * ∏ x ∈ G', diskBlaschkeFactor (zF x) u := by
              have hsub : F ⊆ G := Finset.subset_union_left.trans hG
              rw [← Finset.union_sdiff_of_subset hsub, Finset.prod_union Finset.sdiff_disjoint.symm]
              congr 1
              refine (Finset.prod_nbij (s := G') (t := G \ F) (fun x : ιF ↦ x.1) ?_ ?_ ?_
                (fun _ _ ↦ rfl)).symm
              · intro x hx; rcases Finset.mem_image.mp hx with ⟨y, -, rfl⟩; exact y.2
              · intro x _ y _ hxy; exact Subtype.ext hxy
              · intro k hk
                exact ⟨⟨k, (Finset.mem_sdiff.mp hk).2⟩,
                  Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
            rw [hG_eq]
            exact hG₀ G' hG'_ge
          have hp1' : HasProd (fun k : ι ↦ diskBlaschkeFactor (z k) u)
              ((∏ k ∈ F, diskBlaschkeFactor (z k) u) * Btail u) := by
            simpa [HasProd, SummationFilter.unconditional_filter] using hlim
          exact hp1.unique hp1'
        calc Θ u = B u * S u := hΘ_eq_mul hu
          _ = (∏ k ∈ F, diskBlaschkeFactor (z k) u) * H u := by rw [hB_split]; ring
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hfactor_lim_gen : ∀ s : Finset ι, Tendsto
          (fun R : ℝ ↦ ∏ k ∈ s, Real.sqrt (1 - ((1 + ‖z k‖) / (1 - ‖z k‖)) * (1 - R ^ 2)))
          (𝓝[<] 1) (𝓝 1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          have ha_lim : Tendsto
              (fun R : ℝ ↦ Real.sqrt (1 - ((1 + ‖z a‖) / (1 - ‖z a‖)) * (1 - R ^ 2)))
              (𝓝[<] 1) (𝓝 1) := by
            have hcont : ContinuousAt
                (fun R : ℝ ↦ Real.sqrt (1 - ((1 + ‖z a‖) / (1 - ‖z a‖)) * (1 - R ^ 2))) 1 :=
              (continuousAt_const.sub (continuousAt_const.mul
                (continuousAt_const.sub (continuous_pow 2).continuousAt))).sqrt
            simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
          simpa only [one_mul] using ha_lim.mul ih
      have hfactor_lim := hfactor_lim_gen F
      have hlt_one : (1 + ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hev_R : ∀ᶠ R : ℝ in 𝓝[<] 1,
          (‖w‖ < R ∧ R < 1) ∧
          (1 + ε)⁻¹ < ∏ k ∈ F, Real.sqrt (1 - ((1 + ‖z k‖) / (1 - ‖z k‖)) * (1 - R ^ 2)) :=
        Filter.inter_mem (Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hw))
          (hfactor_lim.eventually (Ioi_mem_nhds hlt_one))
      obtain ⟨R, ⟨hRw, hR1⟩, hRprod⟩ := hev_R.exists
      have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg w) hRw
      have hcl_sub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hR1
      have hdiff_cl : DiffContOnCl ℂ H (ball (0 : ℂ) R) := by
        refine ⟨hH_diff.mono (ball_subset_closedBall.trans hcl_sub), ?_⟩
        rw [closure_ball (0 : ℂ) hR0.ne']
        exact (hH_diff.mono hcl_sub).continuousOn
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff_cl
        (fun ζ hζ ↦ ?_) (subset_closure (mem_ball_zero_iff.mpr hRw))
      have hζ_norm : ‖ζ‖ = R := by
        rw [frontier_ball (0 : ℂ) hR0.ne', mem_sphere_zero_iff_norm] at hζ
        exact hζ
      have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hζ_norm.symm ▸ hR1)
      have hfac_ge : ∀ k ∈ F,
          Real.sqrt (1 - ((1 + ‖z k‖) / (1 - ‖z k‖)) * (1 - R ^ 2)) ≤
            ‖diskBlaschkeFactor (z k) ζ‖ := by
        intro k _
        rw [norm_diskBlaschkeFactor, diskPseudoDist_def, diskMobiusSub_def, norm_div]
        have ha : z k ∈ ball (0 : ℂ) 1 := hz_ball k
        have ha1 : ‖z k‖ < 1 := mem_ball_zero_iff.mp ha
        have h1a : 0 < 1 - ‖z k‖ := sub_pos.mpr ha1
        have hden_ge : 1 - ‖z k‖ ≤ ‖1 - star (z k) * ζ‖ := by
          have h := norm_sub_norm_le (1 : ℂ) (star (z k) * ζ)
          simp only [norm_one, norm_mul, norm_star, hζ_norm] at h
          nlinarith [norm_nonneg (z k)]
        have hden_pos : 0 < ‖1 - star (z k) * ζ‖ := lt_of_lt_of_le h1a hden_ge
        have hsq_ge : 1 - ((1 + ‖z k‖) / (1 - ‖z k‖)) * (1 - R ^ 2) ≤
            (‖ζ - z k‖ / ‖1 - star (z k) * ζ‖) ^ 2 := by
          rw [div_pow]
          have hid : ‖ζ - z k‖ ^ 2 =
              ‖1 - star (z k) * ζ‖ ^ 2 - (1 - ‖z k‖ ^ 2) * (1 - R ^ 2) := by
            have := norm_one_sub_star_mul_sq_sub_norm_sub_sq (z k) ζ
            rw [hζ_norm] at this
            linarith
          rw [hid, sub_div, div_self (pow_ne_zero 2 hden_pos.ne')]
          have hsub_le : (1 - ‖z k‖ ^ 2) * (1 - R ^ 2) / ‖1 - star (z k) * ζ‖ ^ 2 ≤
              ((1 + ‖z k‖) / (1 - ‖z k‖)) * (1 - R ^ 2) := by
            have h1R2 : 0 ≤ 1 - R ^ 2 := by nlinarith
            have hnum_eq : 1 - ‖z k‖ ^ 2 = (1 - ‖z k‖) * (1 + ‖z k‖) := by ring
            have hden2 : (1 - ‖z k‖) ^ 2 ≤ ‖1 - star (z k) * ζ‖ ^ 2 :=
              pow_le_pow_left₀ h1a.le hden_ge 2
            calc (1 - ‖z k‖ ^ 2) * (1 - R ^ 2) / ‖1 - star (z k) * ζ‖ ^ 2
                ≤ ((1 - ‖z k‖) * (1 + ‖z k‖) * (1 - R ^ 2)) / (1 - ‖z k‖) ^ 2 := by
                  rw [hnum_eq]
                  exact div_le_div_of_nonneg_left
                    (mul_nonneg (mul_nonneg h1a.le (by linarith [norm_nonneg (z k)])) h1R2)
                    (sq_pos_of_pos h1a) hden2
              _ = ((1 + ‖z k‖) / (1 - ‖z k‖)) * (1 - R ^ 2) := by field_simp [h1a.ne']
          linarith
        exact Real.sqrt_le_iff.mpr ⟨div_nonneg (norm_nonneg _) hden_pos.le, hsq_ge⟩
      have hprod_ge : (1 + ε)⁻¹ ≤ ‖∏ k ∈ F, diskBlaschkeFactor (z k) ζ‖ := by
        rw [norm_prod]
        exact hRprod.le.trans (real_finset_prod_le_prod F (fun k _ ↦ Real.sqrt_nonneg _) hfac_ge)
      have hΘζ : ‖∏ k ∈ F, diskBlaschkeFactor (z k) ζ‖ * ‖H ζ‖ ≤ 1 := by
        rw [← norm_mul, ← hΘ_split ζ hζ_ball]
        exact hΘ.norm_le_one hζ_ball
      have h1 : (1 + ε)⁻¹ * ‖H ζ‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_right hprod_ge (norm_nonneg _)).trans hΘζ
      calc ‖H ζ‖ = (1 + ε) * ((1 + ε)⁻¹ * ‖H ζ‖) := by field_simp [show (1 + ε) ≠ 0 by linarith]
        _ ≤ (1 + ε) * 1 := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = 1 + ε := mul_one _
    -- Let `F → atTop`: the tail Blaschke product at `w` tends to `1`, so `‖S w‖ ≤ 1`.
    have htail_lim : Tendsto
        (fun F : Finset ι ↦ ∏' k : {k : ι // k ∉ F}, diskBlaschkeFactor (z k.1) w)
        atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
      set C : ℝ := (1 + ‖w‖) / (1 - ‖w‖)
      have hC : 0 < C := div_pos (by linarith [norm_nonneg w]) h1w
      obtain ⟨F₀, hF₀⟩ := exists_finset_tail_sum_lt hz_cond.summable
        (by positivity : 0 < ε / (2 * C))
      refine ⟨F₀, fun F hF ↦ ?_⟩
      let ιF := {k : ι // k ∉ F}
      let zF : ιF → ℂ := fun k ↦ z k.1
      have hzF : SatisfiesDiskBlaschkeCondition zF :=
        ⟨fun k ↦ hz_ball k.1, hz_cond.summable.subtype _⟩
      obtain ⟨Btail, -, -, hBtail_hp, -⟩ := blaschke_tendstoLocallyUniformlyOn hzF
      have hBtail_eq : Btail w = ∏' k : ιF, diskBlaschkeFactor (z k.1) w :=
        (hBtail_hp w hw).tprod_eq.symm
      rw [dist_eq_norm, ← hBtail_eq]
      have hhp : Tendsto (fun G : Finset ιF ↦ ∏ x ∈ G, diskBlaschkeFactor (zF x) w)
          atTop (𝓝 (Btail w)) := by
        simpa [HasProd, SummationFilter.unconditional_filter] using hBtail_hp w hw
      have hle : ‖Btail w - 1‖ ≤ ε / 2 := by
        refine le_of_tendsto (hhp.sub tendsto_const_nhds).norm
          (Eventually.of_forall fun G ↦ ?_)
        have hG_disj : Disjoint (G.image Subtype.val) F₀ := by
          rw [Finset.disjoint_left]
          intro k hkG hkF₀
          rcases Finset.mem_image.mp hkG with ⟨x, -, rfl⟩
          exact x.2 (hF hkF₀)
        have hsum_G : ∑ x ∈ G, (1 - ‖z x.1‖) ≤ ε / (2 * C) := by
          have himg : ∑ x ∈ G, (1 - ‖z x.1‖) = ∑ k ∈ G.image Subtype.val, (1 - ‖z k‖) :=
            (Finset.sum_image (f := fun k ↦ 1 - ‖z k‖) (g := Subtype.val)
              (fun a _ b _ h ↦ Subtype.ext h)).symm
          rw [himg]
          exact (hF₀ (G.image Subtype.val) hG_disj).le
        calc ‖(∏ x ∈ G, diskBlaschkeFactor (z x.1) w) - 1‖
            ≤ ∑ x ∈ G, ‖diskBlaschkeFactor (z x.1) w - 1‖ :=
              norm_finset_prod_sub_one_le G _ fun x _ ↦ by
                rw [norm_diskBlaschkeFactor]
                exact (diskPseudoDist_lt_one hw (hz_ball x.1)).le
          _ ≤ ∑ x ∈ G, C * (1 - ‖z x.1‖) :=
              Finset.sum_le_sum fun x _ ↦ norm_sub_one_diskBlaschkeFactor_le (hz_ball x.1) hw
          _ = C * ∑ x ∈ G, (1 - ‖z x.1‖) := (Finset.mul_sum _ _ _).symm
          _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hsum_G hC.le
          _ = ε / 2 := by field_simp [hC.ne']
      exact lt_of_le_of_lt hle (half_lt_self hε)
    have hlim : Tendsto
        (fun F : Finset ι ↦ ‖(∏' k : {k : ι // k ∉ F}, diskBlaschkeFactor (z k.1) w) * S w‖)
        atTop (𝓝 ‖S w‖) := by
      simpa [one_mul] using (htail_lim.mul tendsto_const_nhds).norm
    exact le_of_tendsto hlim (Eventually.of_forall htail_S_le)
  -- Step 6: Squeeze radial boundary limits so both `B` and `S` are inner functions.
  have hB_ae : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc 0 (2 * Real.pi)),
      Tendsto (fun r : ℝ ↦ ‖B ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
        (𝓝[<] 1) (𝓝 1) := by
    filter_upwards [hΘ.ae_tendsto_norm_one] with θ hθ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hθ tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hw : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr.2
      rw [hΘ_eq_mul hw, norm_mul]
      exact (mul_le_mul_of_nonneg_left (hS_le _ hw) (norm_nonneg _)).trans_eq (mul_one _)
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hw : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr.2
      exact hB_le _ hw
  have hS_ae : ∀ᵐ θ : ℝ ∂volume.restrict (Ioc 0 (2 * Real.pi)),
      Tendsto (fun r : ℝ ↦ ‖S ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖)
        (𝓝[<] 1) (𝓝 1) := by
    filter_upwards [hΘ.ae_tendsto_norm_one] with θ hθ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hθ tendsto_const_nhds ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hw : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr.2
      rw [hΘ_eq_mul hw, norm_mul]
      exact (mul_le_mul_of_nonneg_right (hB_le _ hw) (norm_nonneg _)).trans_eq (one_mul _)
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hw : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr.2
      exact hS_le _ hw
  have hB_inner : IsDiskInnerFunction B := ⟨hB_diff, hB_le, hB_ae⟩
  have hS_inner : IsDiskInnerFunction S := ⟨hS_diff, hS_le, hS_ae⟩
  have hB_bp : IsDiskBlaschkeProductWithZeros B z :=
    ⟨hz_cond, hB_inner, 1, norm_one, fun w hw ↦ by simpa using hB_hasProd w hw⟩
  -- Step 7: Herglotz representation of `-L`.
  have hnegL_re : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (-L w).re := fun w hw ↦ by
    have hnorm : Real.exp (L w).re ≤ 1 := by
      simpa [S, Complex.norm_exp] using hS_le w hw
    have hre : (L w).re ≤ 0 := by rwa [Real.exp_le_one_iff] at hnorm
    simp only [Complex.neg_re]
    linarith
  obtain ⟨μ, hμ_fin, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add
    hL_diff.neg hnegL_re
  refine ⟨ι, z, B, S, μ, hz_cond, hB_bp, hS_inner, hμ_fin, hΘ_eq_mul, ?_, ?_⟩
  · intro w hw
    have hlog : -Real.log ‖S w‖ = (-L w).re := by
      simp [S, Complex.norm_exp, Real.log_exp]
    have hr := hrep w hw
    simp only [Pi.neg_apply] at hr
    rw [hlog, hr, Complex.add_re, re_herglotzTransform_eq hw]
    simp
  · intro hμ0
    let c : ℂ := Complex.exp (-((-L 0).im : ℂ) * Complex.I)
    have hc : ‖c‖ = 1 := by
      dsimp only [c]
      rw [show -((-L 0).im : ℂ) * Complex.I = ((-(-L 0).im : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    refine ⟨hz_cond, hΘ, c, hc, fun w hw ↦ ?_⟩
    have hLw : L w = -((-L 0).im : ℂ) * Complex.I := by
      have hr := hrep w hw
      simp only [Pi.neg_apply] at hr
      rw [hμ0, Measure.herglotzTransform_def, integral_zero_measure, zero_add] at hr
      linear_combination -hr
    have hSw : S w = c := by simp [S, hLw, c]
    have hΘw : c⁻¹ * Θ w = B w := by
      have h1 : Θ w = B w * c := by simpa only [S, hSw] using hΘ_eq_mul hw
      rw [h1, mul_comm (B w) c, inv_mul_cancel_left₀ (norm_pos_iff.mp (by linarith))]
    rw [hΘw]
    exact hB_hasProd w hw

end InnerFactorization

end PaperLib.Analysis.InnerFunctionRegularity

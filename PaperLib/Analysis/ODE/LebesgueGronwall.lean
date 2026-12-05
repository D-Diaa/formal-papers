/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Almost-Everywhere Signed-$L^1$ Integral Grönwall Inequality, Smooth Cutoffs, and Differentiation

Measure-theoretic tools for evolution inequalities and weak formulations on open intervals:
a.e. signed-$L^1$-weight integral Grönwall bounds and two-time uniqueness, explicit $C^\infty$
approximations to piecewise-linear ramps and compactly supported bumps, right-sided Lebesgue
differentiation on open intervals, and non-vacuity / hypothesis-sharpness witnesses.

## Main declarations

* `MeasureTheory.ae_le_mul_exp_of_ae_le_add_setIntegral`,
  `MeasureTheory.ae_le_mul_exp_of_eLpNorm_top_lt_top`: a.e. signed-$L^1$ integral Grönwall bounds.
* `MeasureTheory.ae_eq_zero_of_ae_le_setIntegral`,
  `MeasureTheory.ae_eq_zero_of_exists_seq_ae_le_add_setIntegral`,
  `MeasureTheory.ae_eq_zero_of_tendsto_nhdsGT_inf_ae_le_add_setIntegral`: vanishing & uniqueness.
* `MeasureTheory.piecewiseLinearRamp`, `MeasureTheory.smoothCutoffRamp`,
  `MeasureTheory.piecewiseLinearBump`, `MeasureTheory.smoothBumpCutoff`: time cutoffs & convergence.
* `MeasureTheory.ae_tendsto_inv_smul_setIntegral_Ioo_right`,
  `MeasureTheory.ae_tendsto_inv_mul_setIntegral_Ioo_right`,
  `MeasureTheory.ae_tendsto_inv_mul_setIntegral_norm_sub_Ioo_right`: right Lebesgue differentiation.
* `MeasureTheory.gronwall_exp_equality_witness`, `MeasureTheory.gronwall_signed_weight_witness`,
  `MeasureTheory.gronwall_counterexample_inv_weight`,
  `MeasureTheory.gronwall_counterexample_signed_without_nonneg`: witnesses and counterexamples.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Metric Set Topology
open scoped BigOperators ENNReal ContDiff

/-! ### Section 1: Almost-everywhere signed-$L^1$-weight integral Grönwall inequality -/

section SignedL1Gronwall

private lemma integrableOn_mul_primitive_pow_left {w : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t)
    (hw : IntegrableOn w (Ioo a t) volume) (m : ℕ) :
    IntegrableOn (fun s ↦ w s * (∫ u in Ioo a s, w u) ^ m) (Ioo a t) volume := by
  have hpr := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (by rw [uIcc_of_le hat]; exact hw.congr_set_ae Ioo_ae_eq_Icc.symm : IntegrableOn w (uIcc a t))
  rw [uIcc_of_le hat] at hpr
  have hcont : ContinuousOn (fun r ↦ ∫ s in Ioo a r, w s) (Icc a t) := hpr.congr fun s hs ↦ by
    dsimp only; rw [intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
  refine Integrable.mono' (hw.norm.const_mul ((∫ u in Ioo a t, |w u|) ^ m))
    (hw.aestronglyMeasurable.mul (((hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)).pow m)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hM : |∫ u in Ioo a s, w u| ≤ ∫ u in Ioo a t, |w u| :=
    (by simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := volume.restrict (Ioo a s)) w :
      |∫ u in Ioo a s, w u| ≤ ∫ u in Ioo a s, |w u|).trans
      (setIntegral_mono_set hw.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Ioo_subset_Ioo_right hs.2.le).eventuallySubset)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hM m) (abs_nonneg _)

private lemma integral_Ioo_mul_primitive_pow_left {w : ℝ → ℝ} {a b : ℝ}
    (hw_int : IntegrableOn w (Ioo a b) volume) :
    ∀ (k : ℕ) (t : ℝ), a ≤ t → t ≤ b →
      (∫ s in Ioo a t, w s * (∫ u in Ioo a s, w u) ^ k) =
        (∫ u in Ioo a t, w u) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  intro k; induction k with
  | zero => intro t _ _; simp
  | succ k ih =>
    intro t hat htb
    let A : ℝ → ℝ := fun s ↦ ∫ u in Ioo a s, w u
    have hw_t := hw_int.mono_set (Ioo_subset_Ioo_right htb)
    have hAk := integrableOn_mul_primitive_pow_left hat hw_t
    have hsplit : ∀ u ∈ Ioo a t, (∫ s in Ioo a t, w s * A s ^ k) =
        (∫ s in Ioo a u, w s * A s ^ k) + ∫ s in Ioo u t, w s * A s ^ k := fun u hu ↦ by
      rw [← Ioo_union_Ico_eq_Ioo hu.1 hu.2.le, setIntegral_union
          (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo a u) (h2 : _ ∈ Ico u t) ↦ not_lt_of_ge h2.1 h1.2)
          measurableSet_Ico ((hAk k).mono_set (Ioo_subset_Ioo_right hu.2.le))
          ((hAk k).mono_set fun _ hx ↦ ⟨hu.1.trans_le hx.1, hx.2⟩), integral_Ico_eq_integral_Ioo]
    let μt := volume.restrict (Ioo a t)
    let F : ℝ → ℝ → ℝ := fun u s ↦
      ({p : ℝ × ℝ | p.1 < p.2}).indicator (fun p ↦ w p.1 * (w p.2 * A p.2 ^ k)) (u, s)
    have hF_int : Integrable (Function.uncurry F) (μt.prod μt) :=
      (hw_t.mul_prod (hAk k)).indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
    have hrow : ∀ u ∈ Ioo a t, (w u * ∫ s in Ioo u t, w s * A s ^ k) = ∫ s, F u s ∂μt :=
      fun u hu ↦ by
        rw [← integral_const_mul,
          show (fun s ↦ F u s) = (Ioi u).indicator (fun s ↦ w u * (w s * A s ^ k)) from by
            ext s; by_cases h : u < s <;> simp [F, h], setIntegral_indicator measurableSet_Ioi,
          Ioo_inter_Ioi, max_eq_right hu.1.le]
    have hswap : (∫ u in Ioo a t, w u * ∫ s in Ioo u t, w s * A s ^ k) =
        ∫ s in Ioo a t, w s * A s ^ (k + 1) := by
      rw [setIntegral_congr_fun measurableSet_Ioo hrow, integral_integral_swap hF_int]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [show (fun u ↦ F u s) = (Iio s).indicator (fun u ↦ w u * (w s * A s ^ k)) from by
            ext u; by_cases h : u < s <;> simp [F, h], setIntegral_indicator measurableSet_Iio,
        Ioo_inter_Iio, min_eq_right hs.2.le, integral_mul_const]
      dsimp [A]; rw [pow_succ]; ring
    have hprod_eq : A t * (∫ s in Ioo a t, w s * A s ^ k) =
        (∫ u in Ioo a t, w u * A u ^ (k + 1)) / ((k + 1 : ℕ) : ℝ) +
          ∫ s in Ioo a t, w s * A s ^ (k + 1) := by
      have hsub_l : EqOn (fun u ↦ w u * ∫ s in Ioo a u, w s * A s ^ k)
          (fun u ↦ (w u * A u ^ (k + 1)) / ((k + 1 : ℕ) : ℝ)) (Ioo a t) := fun u hu ↦ by
        dsimp only; rw [ih u hu.1.le (hu.2.le.trans htb), mul_div_assoc]
      rw [← integral_mul_const,
        setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ by rw [hsplit u hu, mul_add]),
        integral_add (IntegrableOn.congr_fun ((hAk (k + 1)).div_const _) hsub_l.symm
            measurableSet_Ioo)
          (IntegrableOn.congr_fun (Integrable.integral_prod_left hF_int)
            (fun u hu ↦ (hrow u hu).symm) measurableSet_Ioo),
        hswap, setIntegral_congr_fun measurableSet_Ioo hsub_l, integral_div]
    rw [ih t hat htb] at hprod_eq
    have hk1 : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hk2 : (((k + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp [hk1] at hprod_eq
    rw [eq_div_iff hk2, show (((k + 2 : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    nlinarith [pow_succ (A t) (k + 1)]

private lemma integral_mul_iter_bound_ae {w y : ℝ → ℝ} {a r C M : ℝ} {n : ℕ} (har : a ≤ r)
    (hw0 : ∀ s ∈ Ioo a r, 0 ≤ w s) (hw_r : IntegrableOn w (Ioo a r) volume)
    (hwy_r : IntegrableOn (fun s ↦ w s * y s) (Ioo a r) volume)
    (hy_le : ∀ᵐ s ∂volume.restrict (Ioo a r),
      y s ≤ C * (∑ k ∈ Finset.range n, (∫ u in Ioo a s, w u) ^ k / (k.factorial : ℝ)) +
        M * (∫ u in Ioo a s, w u) ^ n / (n.factorial : ℝ)) :
    (∫ s in Ioo a r, w s * y s) ≤
      C * (∑ k ∈ Finset.range n, (∫ u in Ioo a r, w u) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
        M * (∫ u in Ioo a r, w u) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  let A : ℝ → ℝ := fun s ↦ ∫ u in Ioo a s, w u
  have hA := integrableOn_mul_primitive_pow_left har hw_r
  have hsum : IntegrableOn
      (fun s ↦ ∑ k ∈ Finset.range n, w s * A s ^ k / (k.factorial : ℝ)) (Ioo a r) volume :=
    integrable_finsetSum _ fun k _ ↦ (hA k).div_const _
  have htail := ((hA n).const_mul M).div_const (n.factorial : ℝ)
  refine (integral_mono_ae hwy_r ((hsum.const_mul C).add htail) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hy_le] with s hs hys
    refine (mul_le_mul_of_nonneg_left hys (hw0 s hs)).trans_eq ?_
    rw [mul_add, mul_left_comm (w s) C, Finset.mul_sum]
    exact congrArg₂ (· + ·) (congrArg (C * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)) (by ring)
  · dsimp only [Pi.add_apply]
    rw [integral_add (hsum.const_mul C) htail, integral_const_mul,
      integral_finsetSum _ (fun k _ ↦ (hA k).div_const _), integral_div, integral_const_mul,
      integral_Ioo_mul_primitive_pow_left hw_r n r har le_rfl]
    refine congrArg₂ (· + ·) (congrArg (C * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)) ?_
    · rw [integral_div, integral_Ioo_mul_primitive_pow_left hw_r k r har le_rfl, div_div,
        Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ)]
    · rw [← mul_div_assoc, div_div, Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℝ)]

private lemma ae_le_mul_exp_of_ae_le_add_setIntegral_nonneg {y w : ℝ → ℝ} {a b C M : ℝ}
    (hw0 : ∀ s, 0 ≤ w s) (hyM : ∀ᵐ t ∂volume.restrict (Ioo a b), y t ≤ M)
    (hw : IntegrableOn w (Ioo a b) volume)
    (hwy : IntegrableOn (fun s ↦ w s * y s) (Ioo a b) volume)
    (hineq : ∀ᵐ t ∂volume.restrict (Ioo a b), y t ≤ C + ∫ s in Ioo a t, w s * y s) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), y t ≤ C * Real.exp (∫ s in Ioo a t, w s) := by
  let A : ℝ → ℝ := fun r ↦ ∫ s in Ioo a r, w s
  have hiter : ∀ n : ℕ, ∀ᵐ r ∂volume.restrict (Ioo a b),
      y r ≤ C * (∑ k ∈ Finset.range n, A r ^ k / (k.factorial : ℝ)) +
        M * A r ^ n / (n.factorial : ℝ) := by
    intro n; induction n with
    | zero => filter_upwards [hyM] with r hr; simpa using hr
    | succ n ih =>
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hineq] with r hr hrineq
      have hint_le := integral_mul_iter_bound_ae hr.1.le (fun s _ ↦ hw0 s)
        (hw.mono_set (Ioo_subset_Ioo_right hr.2.le)) (hwy.mono_set (Ioo_subset_Ioo_right hr.2.le))
        (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2.le) le_rfl) ih)
      have hshift : C + C * (∑ k ∈ Finset.range n, A r ^ (k + 1) / ((k + 1).factorial : ℝ)) =
          C * (∑ k ∈ Finset.range (n + 1), A r ^ k / (k.factorial : ℝ)) := by
        rw [Finset.sum_range_succ']; simp [mul_add, add_comm]
      linarith
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hineq] with r hr hrineq
  have hexp : HasSum (fun k : ℕ ↦ A r ^ k / (k.factorial : ℝ)) (Real.exp (A r)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (A r)
  have h1 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, A r ^ (k + 1) / ((k + 1).factorial : ℝ))
      atTop (𝓝 (Real.exp (A r) - 1)) := by
    simpa only [Function.comp_apply, Finset.sum_range_succ', pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, add_sub_cancel_right] using
      (hexp.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const (1 : ℝ)
  have h2 : Tendsto (fun n : ℕ ↦ M * (A r ^ (n + 1) / ((n + 1).factorial : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (hexp.summable.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).const_mul M
  have hwy_le : (∫ s in Ioo a r, w s * y s) ≤ C * (Real.exp (A r) - 1) :=
    ge_of_tendsto (by simpa only [add_zero, mul_div_assoc] using (h1.const_mul C).add h2) <|
      Eventually.of_forall fun n ↦ integral_mul_iter_bound_ae hr.1.le (fun s _ ↦ hw0 s)
        (hw.mono_set (Ioo_subset_Ioo_right hr.2.le)) (hwy.mono_set (Ioo_subset_Ioo_right hr.2.le))
        (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2.le) le_rfl) (hiter n))
  linarith

/-- **Almost-everywhere signed-$L^1$-weight integral Grönwall inequality.** If `0 ≤ C`,
`0 ≤ᵐ y ≤ M` on `(a, b)` (without requiring measurability of `y`), `w ∈ L¹(a, b)` (possibly
signed), and `y t ≤ C + ∫ s in Ioo a t, w s * y s` for a.e. `t ∈ (a, b)`, then
`y t ≤ C * Real.exp (∫ s in Ioo a t, max (w s) 0)` for a.e. `t ∈ (a, b)`. -/
theorem ae_le_mul_exp_of_ae_le_add_setIntegral {y w : ℝ → ℝ} {a b C : ℝ}
    (hC : 0 ≤ C) (hy_nn : 0 ≤ᵐ[volume.restrict (Ioo a b)] y)
    (hy_bdd : ∃ M, ∀ᵐ t ∂volume.restrict (Ioo a b), y t ≤ M)
    (hw : IntegrableOn w (Ioo a b) volume)
    (hineq : ∀ᵐ t ∂volume.restrict (Ioo a b), y t ≤ C + ∫ s in Ioo a t, w s * y s) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), y t ≤ C * Real.exp (∫ s in Ioo a t, max (w s) 0) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  obtain ⟨M, hyM⟩ := hy_bdd
  let wpos : ℝ → ℝ := fun s ↦ max (w s) 0
  let S : Set ℝ := {t ∈ Icc a b | IntegrableOn (fun s ↦ w s * y s) (Ioo a t) volume}
  have ha_mem : a ∈ S := ⟨⟨le_rfl, hab.le⟩, by simp [IntegrableOn]⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup S
  have hat₀ : a ≤ t₀ := le_csSup hS_bdd ha_mem
  have ht₀b : t₀ ≤ b := csSup_le ⟨a, ha_mem⟩ fun _ ht ↦ ht.1.2
  have hsub_left : Ioo a t₀ ⊆ Ioo a b := Ioo_subset_Ioo_right ht₀b
  have hwy_t₀ : IntegrableOn (fun s ↦ w s * y s) (Ioo a t₀) volume := by
    rcases hat₀.eq_or_lt with hEq | hlt
    · simp [← hEq, IntegrableOn]
    choose seq hseqS hseq_gt using fun n : ℕ ↦ exists_lt_of_lt_csSup ⟨a, ha_mem⟩
      (sub_lt_self t₀ (div_pos (sub_pos.mpr hlt) (by positivity : (0 : ℝ) < (n : ℝ) + 2)))
    have hUnion : Ioo a t₀ = ⋃ n : ℕ, Ioo a (seq n) := by
      ext s; simp only [mem_Ioo, mem_iUnion]
      refine ⟨fun ⟨has, hst₀⟩ ↦ ?_,
        fun ⟨n, has, hsn⟩ ↦ ⟨has, hsn.trans_le (le_csSup hS_bdd (hseqS n))⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ((t₀ - a) / (t₀ - s))
      have : (t₀ - a) / ((n : ℝ) + 2) < t₀ - s := (div_lt_iff₀ (by positivity)).mpr
        (by nlinarith [(div_lt_iff₀ (sub_pos.mpr hst₀)).mp hn])
      exact ⟨n, has, by linarith [hseq_gt n]⟩
    refine Integrable.mono' ((hw.mono_set hsub_left).norm.const_mul (max M 0))
      (by rw [hUnion]; exact (aestronglyMeasurable_sum_measure_iff.mpr fun n ↦
        (hseqS n).2.aestronglyMeasurable).mono_measure Measure.restrict_iUnion_le) ?_
    filter_upwards [ae_mono (Measure.restrict_mono hsub_left le_rfl) hy_nn,
      ae_mono (Measure.restrict_mono hsub_left le_rfl) hyM] with s hys0 hysM
    rw [norm_mul, Real.norm_of_nonneg hys0, mul_comm]
    exact mul_le_mul_of_nonneg_right (hysM.trans (le_max_left M 0)) (norm_nonneg _)
  have hwpos_y_t₀ : IntegrableOn (fun s ↦ wpos s * y s) (Ioo a t₀) volume := by
    refine (hwy_t₀.indicator (measurableSet_lt (measurable_const (a := (0 : ℝ)))
      hw.aestronglyMeasurable.stronglyMeasurable_mk.measurable)).congr ?_
    filter_upwards [ae_mono (Measure.restrict_mono hsub_left le_rfl)
      hw.aestronglyMeasurable.ae_eq_mk] with s hws
    by_cases hpos : 0 < hw.aestronglyMeasurable.mk w s
    · simp only [indicator, mem_ofPred_eq, hpos, ↓reduceIte, wpos,
        max_eq_left (hws ▸ hpos.le : 0 ≤ w s)]
    · simp only [indicator, mem_ofPred_eq, hpos, ↓reduceIte, wpos,
        max_eq_right (hws ▸ not_lt.mp hpos : w s ≤ 0), zero_mul]
  have hleft : ∀ᵐ t ∂volume.restrict (Ioo a t₀), y t ≤ C * Real.exp (∫ s in Ioo a t, wpos s) := by
    refine ae_le_mul_exp_of_ae_le_add_setIntegral_nonneg (fun s ↦ le_max_right (w s) 0)
      (ae_mono (Measure.restrict_mono hsub_left le_rfl) hyM)
      (IntegrableOn.mono_set hw.pos_part hsub_left) hwpos_y_t₀ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono hsub_left le_rfl) hineq] with t ht htle
    have hmono := integral_mono_ae (hwy_t₀.mono_set (Ioo_subset_Ioo_right ht.2.le))
      (hwpos_y_t₀.mono_set (Ioo_subset_Ioo_right ht.2.le)) <| by
        filter_upwards [ae_mono (Measure.restrict_mono
          (Ioo_subset_Ioo_right (ht.2.le.trans ht₀b)) le_rfl) hy_nn] with s hys0
        exact mul_le_mul_of_nonneg_right (le_max_left (w s) 0) hys0
    linarith
  have hright : ∀ᵐ t ∂volume.restrict (Ioo t₀ b), y t ≤ C * Real.exp (∫ s in Ioo a t, wpos s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hat₀) le_rfl) hineq] with t ht htle
    rw [integral_undef fun hint ↦ not_lt_of_ge
      (le_csSup hS_bdd ⟨⟨hat₀.trans ht.1.le, ht.2.le⟩, hint⟩) ht.1, add_zero] at htle
    have hexp : 1 ≤ Real.exp (∫ s in Ioo a t, wpos s) :=
      Real.one_le_exp (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ le_max_right (w s) 0)
    exact htle.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hC)
  have hset_ae : (Ioo a t₀ ∪ Ioo t₀ b : Set ℝ) =ᵐ[volume] Ioo a b :=
    ae_eq_set.mpr
      ⟨by
          rw [sdiff_eq_empty.mpr (union_subset hsub_left (Ioo_subset_Ioo_left hat₀)),
            measure_empty],
        measure_mono_null (fun t ⟨⟨hat, htb⟩, hnot⟩ ↦ by
          simp only [mem_union, mem_Ioo, not_or, not_and, not_lt] at hnot
          exact le_antisymm (not_lt.mp fun h ↦ not_le_of_gt htb (hnot.2 h)) (hnot.1 hat))
          (measure_singleton t₀)⟩
  rw [← Measure.restrict_congr_set hset_ae, ae_restrict_union_iff]; exact ⟨hleft, hright⟩

/-- **$L^\infty$ form of the a.e. signed-$L^1$ integral Grönwall inequality**, specializing
`ae_le_mul_exp_of_ae_le_add_setIntegral` to `eLpNorm y ⊤ (volume.restrict (Ioo a b)) < ⊤`. -/
theorem ae_le_mul_exp_of_eLpNorm_top_lt_top {y w : ℝ → ℝ} {a b C : ℝ}
    (hC : 0 ≤ C) (hy_nn : 0 ≤ᵐ[volume.restrict (Ioo a b)] y)
    (hy_ess : eLpNorm y ⊤ (volume.restrict (Ioo a b)) < ⊤)
    (hw : IntegrableOn w (Ioo a b) volume)
    (hineq : ∀ᵐ t ∂volume.restrict (Ioo a b), y t ≤ C + ∫ s in Ioo a t, w s * y s) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), y t ≤ C * Real.exp (∫ s in Ioo a t, max (w s) 0) := by
  have hmeas : AEStronglyMeasurable y (volume.restrict (Ioo a b)) := by
    by_contra hnot; rw [eLpNorm_of_not_aestronglyMeasurable hnot] at hy_ess
    exact lt_irrefl _ hy_ess
  refine ae_le_mul_exp_of_ae_le_add_setIntegral hC hy_nn
    ⟨(eLpNorm y ⊤ (volume.restrict (Ioo a b))).toReal, ?_⟩ hw hineq
  rw [eLpNorm_exponent_top hmeas] at hy_ess ⊢
  filter_upwards [ae_le_eLpNormEssSup (f := y) (μ := volume.restrict (Ioo a b))] with t ht
  exact (le_abs_self (y t)).trans <| by
    rw [← Real.norm_eq_abs, ← toReal_eNorm]; exact ENNReal.toReal_mono hy_ess.ne ht

/-- **A.e. vanishing (`C = 0`):** if `0 ≤ᵐ y ≤ M`, `w ∈ L¹(a, b)`, and
`y t ≤ ∫ s in Ioo a t, w s * y s` a.e. on `(a, b)`, then `y = 0` a.e. on `(a, b)`. -/
theorem ae_eq_zero_of_ae_le_setIntegral {y w : ℝ → ℝ} {a b : ℝ}
    (hy_nn : 0 ≤ᵐ[volume.restrict (Ioo a b)] y)
    (hy_bdd : ∃ M, ∀ᵐ t ∂volume.restrict (Ioo a b), y t ≤ M)
    (hw : IntegrableOn w (Ioo a b) volume)
    (hineq : ∀ᵐ t ∂volume.restrict (Ioo a b), y t ≤ ∫ s in Ioo a t, w s * y s) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), y t = 0 := by
  have hle := ae_le_mul_exp_of_ae_le_add_setIntegral le_rfl hy_nn hy_bdd hw
    (by simpa only [zero_add] using hineq)
  filter_upwards [hy_nn, hle] with t ht0 htle; rw [zero_mul] at htle; exact le_antisymm htle ht0

/-- **Two-time initial-limit Grönwall uniqueness (sequential form).** If `s n ∈ (a, b)` with
`s n → a`, `c n → 0`, and `y τ ≤ c n + ∫ t in Ioo (s n) τ, w t * y t` a.e. on `(s n, b)`, then
`y = 0` a.e. on `(a, b)`. -/
theorem ae_eq_zero_of_exists_seq_ae_le_add_setIntegral {y w : ℝ → ℝ} {a b : ℝ}
    (hy_nn : 0 ≤ᵐ[volume.restrict (Ioo a b)] y)
    (hy_bdd : ∃ M, ∀ᵐ t ∂volume.restrict (Ioo a b), y t ≤ M)
    (hw : IntegrableOn w (Ioo a b) volume)
    {s c : ℕ → ℝ} (hs_mem : ∀ n, s n ∈ Ioo a b) (hs_lim : Tendsto s atTop (𝓝 a))
    (hc_lim : Tendsto c atTop (𝓝 0))
    (hineq : ∀ n, ∀ᵐ τ ∂volume.restrict (Ioo (s n) b),
      y τ ≤ c n + ∫ t in Ioo (s n) τ, w t * y t) :
    ∀ᵐ τ ∂volume.restrict (Ioo a b), y τ = 0 := by
  let E : ℝ := Real.exp (∫ t in Ioo a b, max (w t) 0)
  have hgron : ∀ n : ℕ, ∀ᵐ τ ∂volume.restrict (Ioo a b), s n < τ → y τ ≤ max (c n) 0 * E := by
    intro n
    have hsub : Ioo (s n) b ⊆ Ioo a b := Ioo_subset_Ioo_left (hs_mem n).1.le
    have hbound := ae_le_mul_exp_of_ae_le_add_setIntegral (le_max_right (c n) 0)
      (ae_mono (Measure.restrict_mono hsub le_rfl) hy_nn)
      (hy_bdd.imp fun M hM ↦ ae_mono (Measure.restrict_mono hsub le_rfl) hM) (hw.mono_set hsub)
      (by filter_upwards [hineq n] with τ hτ; linarith [le_max_left (c n) 0])
    rw [ae_restrict_iff' measurableSet_Ioo] at hbound ⊢
    filter_upwards [hbound] with τ hτ hτab hsnτ
    exact (hτ ⟨hsnτ, hτab.2⟩).trans <| mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
      setIntegral_mono_set hw.pos_part (ae_of_all _ fun _ ↦ le_max_right _ _)
        (Ioo_subset_Ioo (hs_mem n).1.le hτab.2.le).eventuallySubset) (le_max_right (c n) 0)
  have hcmax : Tendsto (fun n ↦ max (c n) 0 * E) atTop (𝓝 0) := by
    simpa only [max_self, zero_mul] using
      (hc_lim.max (tendsto_const_nhds (x := (0 : ℝ)))).mul_const E
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hy_nn, ae_all_iff.mpr hgron] with τ hτ hτ0 hτn
  exact le_antisymm (ge_of_tendsto hcmax <| by
    filter_upwards [hs_lim.eventually (gt_mem_nhds hτ.1)] with n hn using hτn n hn) hτ0

/-- **Two-time initial-limit Grönwall uniqueness (essential right-limit filter form).** If
`y_init → 0` along `𝓝[>] a ⊓ ae (volume.restrict (Ioo a b))` and for a.e. `s ∈ (a, b)` one has
`y τ ≤ y_init s + ∫ t in Ioo s τ, w t * y t` a.e. on `(s, b)`, then `y = 0` a.e. on `(a, b)`. -/
theorem ae_eq_zero_of_tendsto_nhdsGT_inf_ae_le_add_setIntegral {y y_init w : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hy_nn : 0 ≤ᵐ[volume.restrict (Ioo a b)] y)
    (hy_bdd : ∃ M, ∀ᵐ t ∂volume.restrict (Ioo a b), y t ≤ M)
    (hw : IntegrableOn w (Ioo a b) volume)
    (hinit : Tendsto y_init (𝓝[>] a ⊓ ae (volume.restrict (Ioo a b))) (𝓝 0))
    (hineq : ∀ᵐ s ∂volume.restrict (Ioo a b),
      ∀ᵐ τ ∂volume.restrict (Ioo s b), y τ ≤ y_init s + ∫ t in Ioo s τ, w t * y t) :
    ∀ᵐ τ ∂volume.restrict (Ioo a b), y τ = 0 := by
  have hne : NeBot (𝓝[>] a ⊓ ae (volume.restrict (Ioo a b))) := inf_neBot_iff.mpr fun U hU V hV ↦ by
    obtain ⟨c, hc, hcU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
    have hne' : (Ioo a (min b c) ∩ V).Nonempty := by
      by_contra h
      have h0 : volume (Ioo a (min b c)) = 0 := le_antisymm
        (le_trans (measure_mono (t := Vᶜ ∩ Ioo a b) fun x hx ↦
          ⟨fun hV' ↦ h ⟨x, hx, hV'⟩, Ioo_subset_Ioo_right (min_le_left _ _) hx⟩)
          (by rw [← Measure.restrict_apply' measurableSet_Ioo]; exact (mem_ae_iff.mp hV).le)) bot_le
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at h0
      exact not_le_of_gt (lt_min hab hc) h0
    obtain ⟨x, hx1, hx2⟩ := hne'; exact ⟨x, hcU (Ioo_subset_Ioo_right (min_le_right _ _) hx1), hx2⟩
  have hex : ∀ n : ℕ, ∃ s ∈ Ioo a b, s < a + ((n : ℝ) + 1)⁻¹ ∧ |y_init s| < ((n : ℝ) + 1)⁻¹ ∧
      ∀ᵐ τ ∂volume.restrict (Ioo s b), y τ ≤ y_init s + ∫ t in Ioo s τ, w t * y t := fun n ↦ by
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have h2 : ∀ᶠ s in 𝓝[>] a ⊓ ae (volume.restrict (Ioo a b)), |y_init s| < ((n : ℝ) + 1)⁻¹ :=
      hinit.eventually <| by
        filter_upwards [ball_mem_nhds (0 : ℝ) hpos] with x hx
        simpa [mem_ball, Real.dist_eq] using hx
    obtain ⟨s, ⟨⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩⟩ :=
      ((((Eventually.filter_mono inf_le_left (nhdsWithin_le_nhds
          (gt_mem_nhds (by linarith : a < a + ((n : ℝ) + 1)⁻¹)))).and h2).and
        (Eventually.filter_mono inf_le_right (ae_restrict_mem measurableSet_Ioo))).and
        (Eventually.filter_mono inf_le_right hineq)).exists
    exact ⟨s, hs3, hs1, hs2, hs4⟩
  choose s hs_mem hs_lt hs_init hs_ineq using hex
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ae_eq_zero_of_exists_seq_ae_le_add_setIntegral hy_nn hy_bdd hw hs_mem
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add hinv)
      (fun n ↦ (hs_mem n).1.le) (fun n ↦ (hs_lt n).le))
    (tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa only [Function.comp_apply, Real.norm_eq_abs] using (hs_init n).le) hinv)
    hs_ineq

end SignedL1Gronwall

/-! ### Section 2: Smooth time-cutoff approximations of piecewise-linear ramps and bumps -/

section SmoothTimeCutoffs

/-- Piecewise-linear nonincreasing ramp equal to `1` on `(-∞, τ]`, `(τ - t) / δ + 1` on
`[τ, τ + δ]`, and `0` on `[τ + δ, ∞)` whenever `0 < δ`. -/
@[expose] def piecewiseLinearRamp (τ δ t : ℝ) : ℝ := max 0 (min 1 ((τ - t) / δ + 1))

lemma piecewiseLinearRamp_def (τ δ t : ℝ) :
    piecewiseLinearRamp τ δ t = max 0 (min 1 ((τ - t) / δ + 1)) := rfl

lemma piecewiseLinearRamp_nonneg (τ δ t : ℝ) : 0 ≤ piecewiseLinearRamp τ δ t := le_max_left 0 _

lemma piecewiseLinearRamp_le_one (τ δ t : ℝ) : piecewiseLinearRamp τ δ t ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

lemma piecewiseLinearRamp_of_le {τ δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ τ) :
    piecewiseLinearRamp τ δ t = 1 := by
  rw [piecewiseLinearRamp_def, min_eq_left (by linarith [div_nonneg (sub_nonneg.mpr ht) hδ.le]),
    max_eq_right zero_le_one]

@[simp] lemma piecewiseLinearRamp_self {τ δ : ℝ} (hδ : 0 < δ) : piecewiseLinearRamp τ δ τ = 1 :=
  piecewiseLinearRamp_of_le hδ le_rfl

lemma piecewiseLinearRamp_of_mem_Icc {τ δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc τ (τ + δ)) :
    piecewiseLinearRamp τ δ t = (τ - t) / δ + 1 := by
  have hle1 : (τ - t) / δ + 1 ≤ 1 := by
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1) hδ.le]
  have hge0 : 0 ≤ (τ - t) / δ + 1 := by
    linarith [((le_div_iff₀ hδ).mpr (by linarith [ht.2]) : -1 ≤ (τ - t) / δ)]
  rw [piecewiseLinearRamp_def, min_eq_right hle1, max_eq_right hge0]

lemma piecewiseLinearRamp_of_ge {τ δ t : ℝ} (hδ : 0 < δ) (ht : τ + δ ≤ t) :
    piecewiseLinearRamp τ δ t = 0 := by
  have hle0 : (τ - t) / δ + 1 ≤ 0 := by
    linarith [((div_le_iff₀ hδ).mpr (by linarith) : (τ - t) / δ ≤ -1)]
  rw [piecewiseLinearRamp_def, min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

@[simp] lemma piecewiseLinearRamp_add_self {τ δ : ℝ} (hδ : 0 < δ) :
    piecewiseLinearRamp τ δ (τ + δ) = 0 := piecewiseLinearRamp_of_ge hδ le_rfl

lemma antitone_piecewiseLinearRamp {τ δ : ℝ} (hδ : 0 < δ) : Antitone (piecewiseLinearRamp τ δ) :=
  fun _ _ hle ↦ max_le_max_left 0 (min_le_min_left 1 (by gcongr))

lemma continuous_piecewiseLinearRamp (τ δ : ℝ) : Continuous (piecewiseLinearRamp τ δ) := by
  unfold piecewiseLinearRamp; fun_prop

private def smoothWindow (τ δ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  let ε : ℝ := δ / (4 * ((j : ℝ) + 1))
  Real.smoothTransition ((t - τ) / ε) * Real.smoothTransition ((τ + δ - t) / ε)

private lemma smoothWindow_bounds (τ δ : ℝ) (j : ℕ) (t : ℝ) :
    0 ≤ smoothWindow τ δ j t ∧ smoothWindow τ δ j t ≤ 1 := by
  unfold smoothWindow
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), by
    simpa only [mul_one] using mul_le_mul (Real.smoothTransition.le_one _)
      (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) zero_le_one⟩

private lemma smoothWindow_eq_zero_of_notMem {τ δ : ℝ} (hδ : 0 < δ) (j : ℕ) {t : ℝ}
    (ht : t ∉ Ioo τ (τ + δ)) : smoothWindow τ δ j t = 0 := by
  have hε : 0 < δ / (4 * ((j : ℝ) + 1)) := by positivity
  rcases le_or_gt t τ with hle | hgt
  · simp [smoothWindow, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hε.le)]
  · simp [smoothWindow, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp fun h ↦ ht ⟨hgt, h⟩)) hε.le)]

private lemma smoothWindow_eq_one_of_mem {τ δ : ℝ} (hδ : 0 < δ) (j : ℕ) {t : ℝ}
    (ht1 : τ + δ / (4 * ((j : ℝ) + 1)) ≤ t) (ht2 : t ≤ τ + δ - δ / (4 * ((j : ℝ) + 1))) :
    smoothWindow τ δ j t = 1 := by
  have hε : 0 < δ / (4 * ((j : ℝ) + 1)) := by positivity
  have h1 : 1 ≤ (t - τ) / (δ / (4 * ((j : ℝ) + 1))) := (le_div_iff₀ hε).mpr (by linarith)
  have h2 : 1 ≤ (τ + δ - t) / (δ / (4 * ((j : ℝ) + 1))) := (le_div_iff₀ hε).mpr (by linarith)
  simp [smoothWindow, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2]

private lemma contDiff_smoothWindow {n : ℕ∞} (τ δ : ℝ) (j : ℕ) :
    ContDiff ℝ n (smoothWindow τ δ j) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))

private lemma tendsto_quarter_step (δ : ℝ) :
    Tendsto (fun j : ℕ ↦ δ / (4 * ((j : ℝ) + 1))) atTop (𝓝 0) :=
  (show Tendsto (fun j : ℕ ↦ (δ / 4) * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ / 4)).congr
    fun _ ↦ by field_simp

private def smoothWindowMass (τ δ : ℝ) (j : ℕ) : ℝ := ∫ u in τ..(τ + δ), smoothWindow τ δ j u

private lemma smoothWindowMass_ge {τ δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    δ - δ / (2 * ((j : ℝ) + 1)) ≤ smoothWindowMass τ δ j := by
  let ε : ℝ := δ / (4 * ((j : ℝ) + 1))
  have hε : 0 < ε := by positivity
  have h2ε : 2 * ε = δ / (2 * ((j : ℝ) + 1)) := by dsimp [ε]; field_simp; ring
  have hle2 : τ + ε ≤ τ + δ - ε := by
    have : 2 * ε ≤ δ / 2 := by rw [h2ε]; gcongr; linarith
    linarith
  have hint := fun a b : ℝ ↦
    (@contDiff_smoothWindow 0 τ δ j).continuous.intervalIntegrable (μ := volume) a b
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hint τ (τ + ε)) (hint (τ + ε) (τ + δ))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hint (τ + ε) (τ + δ - ε)) (hint (τ + δ - ε) (τ + δ))
  have hnn := fun a b (hab : a ≤ b) ↦ intervalIntegral.integral_nonneg (μ := volume) hab fun u _ ↦
    (smoothWindow_bounds τ δ j u).1
  have hmid : (∫ u in (τ + ε)..(τ + δ - ε), smoothWindow τ δ j u) = δ - 2 * ε := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun u hu ↦ by
      rw [uIcc_of_le hle2] at hu; exact smoothWindow_eq_one_of_mem hδ j hu.1 hu.2,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  change δ - δ / (2 * ((j : ℝ) + 1)) ≤ ∫ u in τ..(τ + δ), smoothWindow τ δ j u
  linarith [hnn τ (τ + ε) (by linarith), hnn (τ + δ - ε) (τ + δ) (by linarith)]

private lemma smoothWindowMass_ge_half {τ δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    δ / 2 ≤ smoothWindowMass τ δ j := by
  have : δ / (2 * ((j : ℝ) + 1)) ≤ δ / 2 := by gcongr; linarith
  linarith [smoothWindowMass_ge (τ := τ) hδ j]

private lemma tendsto_smoothWindowMass {τ δ : ℝ} (hδ : 0 < δ) :
    Tendsto (smoothWindowMass τ δ) atTop (𝓝 δ) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((show Tendsto (fun j : ℕ ↦ δ - (δ / 2) * (1 / ((j : ℝ) + 1))) atTop (𝓝 δ) by
      simpa only [sub_zero, mul_zero] using tendsto_const_nhds.sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ / 2))).congr
      fun _ ↦ by field_simp)
    tendsto_const_nhds (smoothWindowMass_ge hδ) fun j ↦ ?_
  simpa only [smoothWindowMass, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
    mul_one] using intervalIntegral.integral_mono_on (a := τ) (b := τ + δ) (by linarith)
      ((@contDiff_smoothWindow 0 τ δ j).continuous.intervalIntegrable (μ := volume) _ _)
      (intervalIntegrable_const (μ := volume)) (fun u _ ↦ (smoothWindow_bounds τ δ j u).2)

/-- Explicit $C^\infty$ nonincreasing cutoff ramp approximating `piecewiseLinearRamp τ δ` on `ℝ`.
For `0 < δ`, it equals `1` on `(-∞, τ]` and `0` on `[τ + δ, ∞)`, has derivative bounded in
absolute value by `2 / δ`, and satisfies `smoothCutoffRamp τ δ j → piecewiseLinearRamp τ δ`
pointwise on `ℝ` with derivatives converging everywhere to `-δ⁻¹ 1_{(τ, τ + δ)}`. -/
def smoothCutoffRamp (τ δ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  1 - (smoothWindowMass τ δ j)⁻¹ * ∫ u in τ..t, smoothWindow τ δ j u

private lemma hasDerivAt_smoothCutoffRamp (τ δ : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (smoothCutoffRamp τ δ j)
      (-((smoothWindowMass τ δ j)⁻¹ * smoothWindow τ δ j t)) t := by
  have hc := (@contDiff_smoothWindow 0 τ δ j).continuous
  have hFTC := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (μ := volume) τ t) (hc.stronglyMeasurableAtFilter volume (𝓝 t))
    hc.continuousAt
  convert (hasDerivAt_const t (1 : ℝ)).sub (hFTC.const_mul (smoothWindowMass τ δ j)⁻¹) using 1
  · ext x; rfl
  · ring

/-- Every `smoothCutoffRamp τ δ j` is $C^\infty$ on `ℝ`. -/
theorem contDiff_smoothCutoffRamp {n : ℕ∞} (τ δ : ℝ) (j : ℕ) :
    ContDiff ℝ n (smoothCutoffRamp τ δ j) := by
  suffices hinf : ContDiff ℝ (∞ : WithTop ℕ∞) (smoothCutoffRamp τ δ j) from
    hinf.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_smoothCutoffRamp τ δ j t).differentiableAt, ?_⟩
  rw [show deriv (smoothCutoffRamp τ δ j) =
      fun t ↦ -((smoothWindowMass τ δ j)⁻¹ * smoothWindow τ δ j t) from
    funext fun t ↦ (hasDerivAt_smoothCutoffRamp τ δ j t).deriv]
  exact (contDiff_const.mul (contDiff_smoothWindow (n := ⊤) τ δ j :
    ContDiff ℝ (∞ : WithTop ℕ∞) _)).neg

lemma smoothCutoffRamp_of_le {τ δ : ℝ} (hδ : 0 < δ) (j : ℕ) {t : ℝ} (ht : t ≤ τ) :
    smoothCutoffRamp τ δ j t = 1 := by
  have h0 : (∫ u in τ..t, smoothWindow τ δ j u) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
      rw [uIcc_of_ge ht] at hu
      exact smoothWindow_eq_zero_of_notMem hδ j fun h ↦ not_lt_of_ge hu.2 h.1,
      intervalIntegral.integral_zero]
  simp [smoothCutoffRamp, h0]

@[simp] lemma smoothCutoffRamp_self {τ δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    smoothCutoffRamp τ δ j τ = 1 := smoothCutoffRamp_of_le hδ j le_rfl

lemma smoothCutoffRamp_zero {τ δ : ℝ} (hτ : 0 ≤ τ) (hδ : 0 < δ) (j : ℕ) :
    smoothCutoffRamp τ δ j 0 = 1 := smoothCutoffRamp_of_le hδ j hτ

lemma smoothCutoffRamp_of_ge {τ δ : ℝ} (hδ : 0 < δ) (j : ℕ) {t : ℝ} (ht : τ + δ ≤ t) :
    smoothCutoffRamp τ δ j t = 0 := by
  have hint := fun a b : ℝ ↦
    (@contDiff_smoothWindow 0 τ δ j).continuous.intervalIntegrable (μ := volume) a b
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint τ (τ + δ)) (hint (τ + δ) t)
  have htail : (∫ u in (τ + δ)..t, smoothWindow τ δ j u) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
      rw [uIcc_of_le ht] at hu
      exact smoothWindow_eq_zero_of_notMem hδ j fun h ↦ not_lt_of_ge hu.1 h.2,
      intervalIntegral.integral_zero]
  unfold smoothCutoffRamp; rw [← hsplit, htail, add_zero]
  change 1 - (smoothWindowMass τ δ j)⁻¹ * smoothWindowMass τ δ j = 0
  rw [inv_mul_cancel₀ (lt_of_lt_of_le (half_pos hδ) (smoothWindowMass_ge_half hδ j)).ne', sub_self]

@[simp] lemma smoothCutoffRamp_add_self {τ δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    smoothCutoffRamp τ δ j (τ + δ) = 0 := smoothCutoffRamp_of_ge hδ j le_rfl

lemma deriv_smoothCutoffRamp_nonpos {τ δ : ℝ} (hδ : 0 < δ) (j : ℕ) (t : ℝ) :
    deriv (smoothCutoffRamp τ δ j) t ≤ 0 := by
  rw [(hasDerivAt_smoothCutoffRamp τ δ j t).deriv]
  exact neg_nonpos.mpr <| mul_nonneg
    (inv_nonneg.mpr (lt_of_lt_of_le (half_pos hδ) (smoothWindowMass_ge_half hδ j)).le)
    (smoothWindow_bounds τ δ j t).1

/-- Every `smoothCutoffRamp τ δ j` is nonincreasing on `ℝ` when `0 < δ`. -/
theorem antitone_smoothCutoffRamp {τ δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    Antitone (smoothCutoffRamp τ δ j) :=
  antitone_of_deriv_nonpos (fun t ↦ (hasDerivAt_smoothCutoffRamp τ δ j t).differentiableAt)
    (deriv_smoothCutoffRamp_nonpos hδ j)

lemma smoothCutoffRamp_nonneg {τ δ : ℝ} (hδ : 0 < δ) (j : ℕ) (t : ℝ) :
    0 ≤ smoothCutoffRamp τ δ j t := by
  rcases le_or_gt t (τ + δ) with ht | ht
  · rw [← smoothCutoffRamp_add_self hδ j]; exact antitone_smoothCutoffRamp hδ j ht
  · rw [smoothCutoffRamp_of_ge hδ j ht.le]

lemma smoothCutoffRamp_le_one {τ δ : ℝ} (hδ : 0 < δ) (j : ℕ) (t : ℝ) :
    smoothCutoffRamp τ δ j t ≤ 1 := by
  rcases le_or_gt t τ with ht | ht
  · rw [smoothCutoffRamp_of_le hδ j ht]
  · rw [← smoothCutoffRamp_self hδ j]; exact antitone_smoothCutoffRamp hδ j ht.le

/-- Uniform derivative bound `|deriv (smoothCutoffRamp τ δ j) t| ≤ 2 / δ` for all `j` and `t`. -/
theorem abs_deriv_smoothCutoffRamp_le {τ δ : ℝ} (hδ : 0 < δ) (j : ℕ) (t : ℝ) :
    |deriv (smoothCutoffRamp τ δ j) t| ≤ 2 / δ := by
  have hpos := lt_of_lt_of_le (half_pos hδ) (smoothWindowMass_ge_half (τ := τ) hδ j)
  rw [(hasDerivAt_smoothCutoffRamp τ δ j t).deriv, abs_neg,
    abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) (smoothWindow_bounds τ δ j t).1)]
  exact (mul_le_mul (inv_anti₀ (half_pos hδ) (smoothWindowMass_ge_half (τ := τ) hδ j))
    (smoothWindow_bounds τ δ j t).2 (smoothWindow_bounds τ δ j t).1
    (inv_nonneg.mpr (half_pos hδ).le)).trans_eq (by field_simp [hδ.ne'])

/-- Pointwise convergence of `smoothCutoffRamp τ δ j` to `piecewiseLinearRamp τ δ` on all of `ℝ`. -/
theorem tendsto_smoothCutoffRamp {τ δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Tendsto (fun j ↦ smoothCutoffRamp τ δ j t) atTop (𝓝 (piecewiseLinearRamp τ δ t)) := by
  rcases le_or_gt t τ with ht | ht1
  · simp [smoothCutoffRamp_of_le hδ _ ht, piecewiseLinearRamp_of_le hδ ht]
  rcases le_or_gt (τ + δ) t with ht2 | ht2
  · simp [smoothCutoffRamp_of_ge hδ _ ht2, piecewiseLinearRamp_of_ge hδ ht2]
  rw [piecewiseLinearRamp_of_mem_Icc hδ ⟨ht1.le, ht2.le⟩]
  have hint_lim : Tendsto (fun j : ℕ ↦ ∫ u in τ..t, smoothWindow τ δ j u) atTop (𝓝 (t - τ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_quarter_step δ))
      tendsto_const_nhds ?_ (Eventually.of_forall fun j ↦ by
        simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using
          intervalIntegral.integral_mono_on ht1.le
            ((@contDiff_smoothWindow 0 τ δ j).continuous.intervalIntegrable (μ := volume) _ _)
            (intervalIntegrable_const (μ := volume)) (fun u _ ↦ (smoothWindow_bounds τ δ j u).2))
    filter_upwards [(tendsto_quarter_step δ).eventually
      (gt_mem_nhds (lt_min (sub_pos.mpr ht1) (sub_pos.mpr ht2)))] with j hj
    let ε : ℝ := δ / (4 * ((j : ℝ) + 1))
    have hε : 0 < ε := by positivity
    have hε1 : τ + ε ≤ t := by linarith [min_le_left (t - τ) (τ + δ - t)]
    have hε2 : t ≤ τ + δ - ε := by linarith [min_le_right (t - τ) (τ + δ - t)]
    have hint := fun a b : ℝ ↦
      (@contDiff_smoothWindow 0 τ δ j).continuous.intervalIntegrable (μ := volume) a b
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint τ (τ + ε)) (hint (τ + ε) t)
    have hnn := intervalIntegral.integral_nonneg (μ := volume) (a := τ) (b := τ + ε) (by linarith)
      fun u _ ↦ (smoothWindow_bounds τ δ j u).1
    have hmid : (∫ u in (τ + ε)..t, smoothWindow τ δ j u) = t - τ - ε := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun u hu ↦ by
        rw [uIcc_of_le hε1] at hu; exact smoothWindow_eq_one_of_mem hδ j hu.1 (hu.2.trans hε2),
        intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    linarith
  rw [show (τ - t) / δ + 1 = 1 - δ⁻¹ * (t - τ) by field_simp [hδ.ne']; ring]
  exact tendsto_const_nhds.sub (((tendsto_smoothWindowMass (τ := τ) hδ).inv₀ hδ.ne').mul hint_lim)

/-- Everywhere convergence of `deriv (smoothCutoffRamp τ δ j) t` to
`-δ⁻¹ 1_{(τ, τ + δ)}(t)` for all `t : ℝ`. -/
theorem tendsto_deriv_smoothCutoffRamp {τ δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Tendsto (fun j ↦ deriv (smoothCutoffRamp τ δ j) t) atTop
      (𝓝 ((Ioo τ (τ + δ)).indicator (fun _ ↦ -δ⁻¹) t)) := by
  simp_rw [fun j ↦ (hasDerivAt_smoothCutoffRamp τ δ j t).deriv]
  by_cases hmem : t ∈ Ioo τ (τ + δ)
  · rw [indicator_of_mem hmem]
    refine (by simpa only [mul_one] using
      ((tendsto_smoothWindowMass (τ := τ) hδ).inv₀ hδ.ne').neg :
      Tendsto (fun j ↦ -((smoothWindowMass τ δ j)⁻¹ * 1)) atTop (𝓝 (-δ⁻¹))).congr' ?_
    filter_upwards [(tendsto_quarter_step δ).eventually
      (gt_mem_nhds (lt_min (sub_pos.mpr hmem.1) (sub_pos.mpr hmem.2)))] with j hj
    rw [smoothWindow_eq_one_of_mem hδ j (by linarith [min_le_left (t - τ) (τ + δ - t)])
      (by linarith [min_le_right (t - τ) (τ + δ - t)])]
  · simp [smoothWindow_eq_zero_of_notMem hδ _ hmem, indicator_of_notMem hmem]

/-- Almost-everywhere convergence of `deriv (smoothCutoffRamp τ δ j)` to
`-δ⁻¹ 1_{(τ, τ + δ)}`. -/
theorem ae_tendsto_deriv_smoothCutoffRamp {τ δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ t ∂volume, Tendsto (fun j ↦ deriv (smoothCutoffRamp τ δ j) t) atTop
      (𝓝 ((Ioo τ (τ + δ)).indicator (fun _ ↦ -δ⁻¹) t)) :=
  ae_of_all _ (tendsto_deriv_smoothCutoffRamp hδ)

/-- Two-sided piecewise-linear trapezoidal bump equal to `0` on `(-∞, s]`, `(t - s) / δ` on
`[s, s + δ]`, `1` on `[s + δ, τ]`, `(τ - t) / δ + 1` on `[τ, τ + δ]`, and `0` on `[τ + δ, ∞)`
whenever `0 < δ` and `s + δ ≤ τ`. -/
@[expose] def piecewiseLinearBump (s τ δ t : ℝ) : ℝ :=
  piecewiseLinearRamp τ δ t - piecewiseLinearRamp s δ t

lemma piecewiseLinearBump_def (s τ δ t : ℝ) :
    piecewiseLinearBump s τ δ t = piecewiseLinearRamp τ δ t - piecewiseLinearRamp s δ t := rfl

lemma piecewiseLinearBump_of_le {s τ δ t : ℝ} (hδ : 0 < δ) (hsτ : s ≤ τ) (ht : t ≤ s) :
    piecewiseLinearBump s τ δ t = 0 := by
  rw [piecewiseLinearBump_def, piecewiseLinearRamp_of_le hδ (ht.trans hsτ),
    piecewiseLinearRamp_of_le hδ ht, sub_self]

@[simp] lemma piecewiseLinearBump_self_left {s τ δ : ℝ} (hδ : 0 < δ) (hsτ : s ≤ τ) :
    piecewiseLinearBump s τ δ s = 0 := piecewiseLinearBump_of_le hδ hsτ le_rfl

lemma piecewiseLinearBump_of_mem_left {s τ δ t : ℝ} (hδ : 0 < δ) (hsep : s + δ ≤ τ)
    (ht : t ∈ Icc s (s + δ)) : piecewiseLinearBump s τ δ t = (t - s) / δ := by
  rw [piecewiseLinearBump_def, piecewiseLinearRamp_of_le hδ (ht.2.trans hsep),
    piecewiseLinearRamp_of_mem_Icc hδ ht]; ring

lemma piecewiseLinearBump_of_mem_mid {s τ δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc (s + δ) τ) :
    piecewiseLinearBump s τ δ t = 1 := by
  rw [piecewiseLinearBump_def, piecewiseLinearRamp_of_le hδ ht.2,
    piecewiseLinearRamp_of_ge hδ ht.1, sub_zero]

lemma piecewiseLinearBump_of_mem_right {s τ δ t : ℝ} (hδ : 0 < δ) (hsep : s + δ ≤ τ)
    (ht : t ∈ Icc τ (τ + δ)) : piecewiseLinearBump s τ δ t = (τ - t) / δ + 1 := by
  rw [piecewiseLinearBump_def, piecewiseLinearRamp_of_mem_Icc hδ ht,
    piecewiseLinearRamp_of_ge hδ (hsep.trans ht.1), sub_zero]

lemma piecewiseLinearBump_of_ge {s τ δ t : ℝ} (hδ : 0 < δ) (hsτ : s ≤ τ) (ht : τ + δ ≤ t) :
    piecewiseLinearBump s τ δ t = 0 := by
  rw [piecewiseLinearBump_def, piecewiseLinearRamp_of_ge hδ ht,
    piecewiseLinearRamp_of_ge hδ (by linarith), sub_self]

lemma continuous_piecewiseLinearBump (s τ δ : ℝ) : Continuous (piecewiseLinearBump s τ δ) :=
  (continuous_piecewiseLinearRamp τ δ).sub (continuous_piecewiseLinearRamp s δ)

/-- Explicit compactly supported $C^\infty$ two-sided bump cutoff approximating
`piecewiseLinearBump s τ δ` on `ℝ`, defined as the difference of two smooth cutoff ramps. -/
@[expose] def smoothBumpCutoff (s τ δ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  smoothCutoffRamp τ δ j t - smoothCutoffRamp s δ j t

lemma smoothBumpCutoff_def (s τ δ : ℝ) (j : ℕ) (t : ℝ) :
    smoothBumpCutoff s τ δ j t = smoothCutoffRamp τ δ j t - smoothCutoffRamp s δ j t := rfl

/-- Every `smoothBumpCutoff s τ δ j` is $C^\infty$ on `ℝ`. -/
theorem contDiff_smoothBumpCutoff {n : ℕ∞} (s τ δ : ℝ) (j : ℕ) :
    ContDiff ℝ n (smoothBumpCutoff s τ δ j) :=
  (contDiff_smoothCutoffRamp τ δ j).sub (contDiff_smoothCutoffRamp s δ j)

lemma smoothBumpCutoff_of_le {s τ δ : ℝ} (hδ : 0 < δ) (hsτ : s ≤ τ) (j : ℕ) {t : ℝ}
    (ht : t ≤ s) : smoothBumpCutoff s τ δ j t = 0 := by
  rw [smoothBumpCutoff_def, smoothCutoffRamp_of_le hδ j (ht.trans hsτ),
    smoothCutoffRamp_of_le hδ j ht, sub_self]

@[simp] lemma smoothBumpCutoff_self_left {s τ δ : ℝ} (hδ : 0 < δ) (hsτ : s ≤ τ) (j : ℕ) :
    smoothBumpCutoff s τ δ j s = 0 := smoothBumpCutoff_of_le hδ hsτ j le_rfl

lemma smoothBumpCutoff_zero {s τ δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) (hsτ : s ≤ τ) (j : ℕ) :
    smoothBumpCutoff s τ δ j 0 = 0 := smoothBumpCutoff_of_le hδ hsτ j hs

lemma smoothBumpCutoff_of_mem_Icc {s τ δ : ℝ} (hδ : 0 < δ) (j : ℕ) {t : ℝ}
    (ht : t ∈ Icc (s + δ) τ) : smoothBumpCutoff s τ δ j t = 1 := by
  rw [smoothBumpCutoff_def, smoothCutoffRamp_of_le hδ j ht.2,
    smoothCutoffRamp_of_ge hδ j ht.1, sub_zero]

lemma smoothBumpCutoff_of_ge {s τ δ : ℝ} (hδ : 0 < δ) (hsτ : s ≤ τ) (j : ℕ) {t : ℝ}
    (ht : τ + δ ≤ t) : smoothBumpCutoff s τ δ j t = 0 := by
  rw [smoothBumpCutoff_def, smoothCutoffRamp_of_ge hδ j ht,
    smoothCutoffRamp_of_ge hδ j (by linarith), sub_self]

/-- Every `smoothBumpCutoff s τ δ j` has compact support contained in `[s, τ + δ]`. -/
theorem hasCompactSupport_smoothBumpCutoff {s τ δ : ℝ} (hδ : 0 < δ) (hsτ : s ≤ τ) (j : ℕ) :
    HasCompactSupport (smoothBumpCutoff s τ δ j) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := s) (b := τ + δ)) fun _ ht ↦
    ⟨by by_contra h; exact ht (smoothBumpCutoff_of_le hδ hsτ j (le_of_not_ge h)),
     by by_contra h; exact ht (smoothBumpCutoff_of_ge hδ hsτ j (le_of_not_ge h))⟩

lemma smoothBumpCutoff_nonneg {s τ δ : ℝ} (hδ : 0 < δ) (hsep : s + δ ≤ τ) (j : ℕ) (t : ℝ) :
    0 ≤ smoothBumpCutoff s τ δ j t := by
  rw [smoothBumpCutoff_def]
  rcases le_or_gt t (s + δ) with ht | ht
  · rw [smoothCutoffRamp_of_le hδ j (ht.trans hsep)]
    linarith [smoothCutoffRamp_le_one (τ := s) hδ j t]
  · rw [smoothCutoffRamp_of_ge hδ j ht.le, sub_zero]; exact smoothCutoffRamp_nonneg hδ j t

lemma smoothBumpCutoff_le_one {s τ δ : ℝ} (hδ : 0 < δ) (j : ℕ) (t : ℝ) :
    smoothBumpCutoff s τ δ j t ≤ 1 := by
  rw [smoothBumpCutoff_def]
  linarith [smoothCutoffRamp_le_one (τ := τ) hδ j t, smoothCutoffRamp_nonneg (τ := s) hδ j t]

private lemma deriv_smoothBumpCutoff (s τ δ : ℝ) (j : ℕ) (t : ℝ) :
    deriv (smoothBumpCutoff s τ δ j) t =
      deriv (smoothCutoffRamp τ δ j) t - deriv (smoothCutoffRamp s δ j) t := by
  rw [(hasDerivAt_smoothCutoffRamp τ δ j t).deriv, (hasDerivAt_smoothCutoffRamp s δ j t).deriv]
  exact ((hasDerivAt_smoothCutoffRamp τ δ j t).sub (hasDerivAt_smoothCutoffRamp s δ j t)).deriv

/-- Uniform derivative bound `|deriv (smoothBumpCutoff s τ δ j) t| ≤ 2 / δ` when `s + δ ≤ τ`. -/
theorem abs_deriv_smoothBumpCutoff_le {s τ δ : ℝ} (hδ : 0 < δ) (hsep : s + δ ≤ τ) (j : ℕ)
    (t : ℝ) : |deriv (smoothBumpCutoff s τ δ j) t| ≤ 2 / δ := by
  rw [deriv_smoothBumpCutoff]
  rcases le_or_gt t τ with ht | ht
  · rw [(hasDerivAt_smoothCutoffRamp τ δ j t).deriv,
      smoothWindow_eq_zero_of_notMem hδ j fun h ↦ not_lt_of_ge ht h.1,
      mul_zero, neg_zero, zero_sub, abs_neg]
    exact abs_deriv_smoothCutoffRamp_le hδ j t
  · rw [(hasDerivAt_smoothCutoffRamp s δ j t).deriv,
      smoothWindow_eq_zero_of_notMem hδ j fun h ↦ not_lt_of_ge (hsep.trans ht.le) h.2,
      mul_zero, neg_zero, sub_zero]
    exact abs_deriv_smoothCutoffRamp_le hδ j t

/-- Pointwise convergence of `smoothBumpCutoff s τ δ j` to `piecewiseLinearBump s τ δ` on `ℝ`. -/
theorem tendsto_smoothBumpCutoff {s τ δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Tendsto (fun j ↦ smoothBumpCutoff s τ δ j t) atTop (𝓝 (piecewiseLinearBump s τ δ t)) :=
  (tendsto_smoothCutoffRamp hδ t).sub (tendsto_smoothCutoffRamp hδ t)

/-- Everywhere convergence of `deriv (smoothBumpCutoff s τ δ j) t` to
`δ⁻¹ 1_{(s, s + δ)}(t) - δ⁻¹ 1_{(τ, τ + δ)}(t)` for all `t : ℝ`. -/
theorem tendsto_deriv_smoothBumpCutoff {s τ δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Tendsto (fun j ↦ deriv (smoothBumpCutoff s τ δ j) t) atTop
      (𝓝 ((Ioo s (s + δ)).indicator (fun _ ↦ δ⁻¹) t -
        (Ioo τ (τ + δ)).indicator (fun _ ↦ δ⁻¹) t)) := by
  simp_rw [deriv_smoothBumpCutoff]
  rw [show (Ioo s (s + δ)).indicator (fun _ ↦ δ⁻¹) t - (Ioo τ (τ + δ)).indicator (fun _ ↦ δ⁻¹) t =
      (Ioo τ (τ + δ)).indicator (fun _ ↦ -δ⁻¹) t - (Ioo s (s + δ)).indicator (fun _ ↦ -δ⁻¹) t from
    by by_cases hs : t ∈ Ioo s (s + δ) <;> by_cases hτ : t ∈ Ioo τ (τ + δ) <;>
      simp [hs, hτ, sub_eq_add_neg, add_comm]]
  exact (tendsto_deriv_smoothCutoffRamp hδ t).sub (tendsto_deriv_smoothCutoffRamp hδ t)

/-- Almost-everywhere convergence of `deriv (smoothBumpCutoff s τ δ j)` to
`δ⁻¹ 1_{(s, s + δ)} - δ⁻¹ 1_{(τ, τ + δ)}`. -/
theorem ae_tendsto_deriv_smoothBumpCutoff {s τ δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ t ∂volume, Tendsto (fun j ↦ deriv (smoothBumpCutoff s τ δ j) t) atTop
      (𝓝 ((Ioo s (s + δ)).indicator (fun _ ↦ δ⁻¹) t -
        (Ioo τ (τ + δ)).indicator (fun _ ↦ δ⁻¹) t)) :=
  ae_of_all _ (tendsto_deriv_smoothBumpCutoff hδ)

end SmoothTimeCutoffs

/-! ### Section 3: Right-sided Lebesgue differentiation on open intervals -/

section RightLebesgueDifferentiation

private lemma tendsto_add_nhdsGT_zero (τ : ℝ) :
    Tendsto (fun δ : ℝ ↦ τ + δ) (𝓝[>] 0) (𝓝[>] τ) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_const.add continuous_id).tendsto' 0 τ (add_zero τ)).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with δ hδ using lt_add_of_pos_right τ hδ)

/-- **Right-sided Lebesgue differentiation on `(a, b)` (Banach-space form).** For `f ∈ L¹(a, b; E)`,
the right-sided averages `δ⁻¹ • ∫ t in Ioo τ (τ + δ), f t` tend to `f τ` as `δ → 0⁺` for a.e.
`τ ∈ (a, b)`. -/
theorem ae_tendsto_inv_smul_setIntegral_Ioo_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a b : ℝ} (hf : IntegrableOn f (Ioo a b) volume) :
    ∀ᵐ τ ∂volume.restrict (Ioo a b),
      Tendsto (fun δ : ℝ ↦ δ⁻¹ • ∫ t in Ioo τ (τ + δ), f t) (𝓝[>] 0) (𝓝 (f τ)) := by
  have hLDT := (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average
    (hf.integrable_indicator measurableSet_Ioo).locallyIntegrable
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hLDT] with τ hτ hτLDT
  have havg := (hτLDT.comp (Real.tendsto_Icc_vitaliFamily_right τ)).comp (tendsto_add_nhdsGT_zero τ)
  rw [indicator_of_mem hτ f] at havg
  refine havg.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hτ.2)] with δ hδ
  dsimp only [Function.comp_apply]
  rw [setAverage_eq, Measure.real, Real.volume_Icc, add_sub_cancel_left,
    ENNReal.toReal_ofReal hδ.1.le, integral_Icc_eq_integral_Ioo]
  exact congrArg (δ⁻¹ • ·) <| setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
    indicator_of_mem (s := Ioo a b) ⟨hτ.1.trans ht.1, ht.2.trans (by linarith [hδ.2])⟩ f

/-- **Right-sided Lebesgue differentiation on `(a, b)` (real-valued form).** -/
theorem ae_tendsto_inv_mul_setIntegral_Ioo_right {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) :
    ∀ᵐ τ ∂volume.restrict (Ioo a b),
      Tendsto (fun δ : ℝ ↦ δ⁻¹ * ∫ t in Ioo τ (τ + δ), f t) (𝓝[>] 0) (𝓝 (f τ)) := by
  simpa only [smul_eq_mul] using ae_tendsto_inv_smul_setIntegral_Ioo_right hf

/-- **Right-sided Lebesgue point theorem on `(a, b)`.** For `f ∈ L¹(a, b; E)`, one has
`δ⁻¹ * ∫ t in Ioo τ (τ + δ), ‖f t - f τ‖ → 0` as `δ → 0⁺` for a.e. `τ ∈ (a, b)`. -/
theorem ae_tendsto_inv_mul_setIntegral_norm_sub_Ioo_right
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a b : ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) :
    ∀ᵐ τ ∂volume.restrict (Ioo a b),
      Tendsto (fun δ : ℝ ↦ δ⁻¹ * ∫ t in Ioo τ (τ + δ), ‖f t - f τ‖) (𝓝[>] 0) (𝓝 0) := by
  have hLDT :=
    (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average_norm_sub
      (hf.integrable_indicator measurableSet_Ioo).locallyIntegrable
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hLDT] with τ hτ hτLDT
  refine ((hτLDT.comp (Real.tendsto_Icc_vitaliFamily_right τ)).comp
    (tendsto_add_nhdsGT_zero τ)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hτ.2)] with δ hδ
  dsimp only [Function.comp_apply]
  rw [setAverage_eq, Measure.real, Real.volume_Icc, add_sub_cancel_left,
    ENNReal.toReal_ofReal hδ.1.le, smul_eq_mul, integral_Icc_eq_integral_Ioo]
  refine congrArg (δ⁻¹ * ·) <| setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [indicator_of_mem (s := Ioo a b) ⟨hτ.1.trans ht.1, ht.2.trans (by linarith [hδ.2])⟩ f,
    indicator_of_mem hτ f]

end RightLebesgueDifferentiation

/-! ### Section 4: Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- **Equality-attainment witness.** For `a < b`, `0 ≤ C`, `0 ≤ c`, `y t = C * exp (c * (t - a))`
with `w = c` satisfies all Grönwall hypotheses on `(a, b)` and attains equality everywhere. -/
theorem gronwall_exp_equality_witness {a b C c : ℝ} (hab : a < b) (hC : 0 ≤ C) (hc : 0 ≤ c) :
    let y : ℝ → ℝ := fun t ↦ C * Real.exp (c * (t - a))
    let w : ℝ → ℝ := fun _ ↦ c
    (0 < volume (Ioo a b)) ∧ (0 ≤ᵐ[volume.restrict (Ioo a b)] y) ∧
    (∃ M, ∀ᵐ t ∂volume.restrict (Ioo a b), y t ≤ M) ∧ IntegrableOn w (Ioo a b) volume ∧
    (∀ t ∈ Ioo a b, y t = C + ∫ s in Ioo a t, w s * y s) ∧
    (∀ t ∈ Ioo a b, y t = C * Real.exp (∫ s in Ioo a t, max (w s) 0)) := by
  intro y w
  refine ⟨by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab),
    ae_of_all _ fun t ↦ mul_nonneg hC (Real.exp_pos _).le,
    ⟨C * Real.exp (c * (b - a)), by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2])) hC⟩,
    integrableOn_const (hs := by simp [Real.volume_Ioo]), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := y) (f' := fun s ↦ w s * y s)
      (fun s _ ↦ by
        convert ((((hasDerivAt_id' s).sub_const a).const_mul c).exp).const_mul C using 1
        dsimp only [y, w]; ring)
      (Continuous.intervalIntegrable (by fun_prop) a t)
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo] at hFTC
    have : y a = C := by simp [y]
    linarith
  · dsimp only [y, w]
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1.le), smul_eq_mul, max_eq_left hc, mul_comm (t - a)]

/-- **Active signed-weight witness.** On `(0, 1)`, `y t = exp (-t)` with negative weight `w = -1`
satisfies all hypotheses with `C = 1`, giving strict inequality `y t < 1` against `max w 0 = 0`. -/
theorem gronwall_signed_weight_witness :
    let y : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let w : ℝ → ℝ := fun _ ↦ -1
    (0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] y) ∧
    (∃ M, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), y t ≤ M) ∧
    IntegrableOn w (Ioo (0 : ℝ) 1) volume ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, y t = 1 + ∫ s in Ioo (0 : ℝ) t, w s * y s) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, y t < 1 * Real.exp (∫ s in Ioo (0 : ℝ) t, max (w s) 0)) := by
  intro y w
  refine ⟨ae_of_all _ fun t ↦ (Real.exp_pos _).le,
    ⟨1, by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
           exact Real.exp_le_one_iff.mpr (by linarith [ht.1])⟩,
    integrableOn_const (hs := by simp [Real.volume_Ioo]), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := y) (f' := fun s ↦ w s * y s)
      (fun s _ ↦ by simpa [y, w] using (hasDerivAt_neg s).exp)
      (Continuous.intervalIntegrable (by fun_prop) 0 t)
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo] at hFTC
    have : y 0 = 1 := by simp [y]
    linarith
  · simp [w, y, Real.exp_lt_one_iff, ht.1]

/-- The weight `s ↦ s⁻¹` is not Lebesgue integrable on `(0, 1)`. -/
theorem not_integrableOn_inv_Ioo_zero_one :
    ¬ IntegrableOn (fun s : ℝ ↦ s⁻¹) (Ioo (0 : ℝ) 1) volume := by
  intro hint
  let I : ℝ := ∫ s in Ioo (0 : ℝ) 1, s⁻¹
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioo fun s hs ↦ inv_nonneg.mpr hs.1.le
  let ε : ℝ := Real.exp (-(I + 1))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_lt : ε < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hle : (∫ s in Ioo ε 1, s⁻¹) ≤ I := setIntegral_mono_set hint
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ inv_nonneg.mpr hs.1.le)
    (Ioo_subset_Ioo_left hε_pos.le).eventuallySubset
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ by
      rw [uIcc_of_le hε_lt.le] at hs; exact Real.hasDerivAt_log (hε_pos.trans_le hs.1).ne')
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hε_lt.le).mpr
      (hint.mono_set (Ioo_subset_Ioo_left hε_pos.le)))
  rw [intervalIntegral.integral_of_le hε_lt.le, integral_Ioc_eq_integral_Ioo, Real.log_one,
    Real.log_exp] at hFTC
  linarith

/-- **Sharpness: dropping `w ∈ L¹`.** On `(0, 1)`, `y t = t` and `w s = s⁻¹ ∉ L¹(0, 1)` satisfy
`y t = ∫ s in Ioo 0 t, w s * y s` without vanishing a.e. -/
theorem gronwall_counterexample_inv_weight :
    let y : ℝ → ℝ := fun t ↦ t
    let w : ℝ → ℝ := fun s ↦ s⁻¹
    (0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] y) ∧
    (∃ M, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), y t ≤ M) ∧
    ¬ IntegrableOn w (Ioo (0 : ℝ) 1) volume ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, y t = ∫ s in Ioo (0 : ℝ) t, w s * y s) ∧
    ¬ (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), y t = 0) := by
  intro y w
  refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using ht.1.le,
    ⟨1, by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using ht.2.le⟩,
    not_integrableOn_inv_Ioo_zero_one, fun t ht ↦ ?_, fun hzero ↦ ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ inv_mul_cancel₀ hs.1.ne'),
      setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht.1.le,
      smul_eq_mul, mul_one]
  · have hcontra : ∀ᵐ t : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1), False := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hzero] with t ht ht0 using ht.1.ne' ht0
    rw [ae_iff] at hcontra; simp at hcontra

/-- **Sharpness: dropping `0 ≤ᵐ y` for a signed weight.** On `(0, 2)`, `w = -1_{(0, 1)}` and
`y = -1_{(0, 1)} + 1_{[1, 2)}` satisfy `y t ≤ 0 + ∫ s in Ioo 0 t, w s * y s`, yet `y = 1 > 0` on
`(1, 2)`. -/
theorem gronwall_counterexample_signed_without_nonneg :
    let y : ℝ → ℝ := fun t ↦ if t < 1 then -1 else 1
    let w : ℝ → ℝ := fun s ↦ if s < 1 then -1 else 0
    (∃ M, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2), y t ≤ M) ∧ IntegrableOn w (Ioo (0 : ℝ) 2) volume ∧
    (∀ t ∈ Ioo (0 : ℝ) 2, y t ≤ 0 + ∫ s in Ioo (0 : ℝ) t, w s * y s) ∧
    ¬ (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 2),
      y t ≤ 0 * Real.exp (∫ s in Ioo (0 : ℝ) t, max (w s) 0)) := by
  intro y w
  refine ⟨⟨1, ae_of_all _ fun t ↦ by dsimp [y]; split_ifs <;> norm_num⟩, ?_, fun t ht ↦ ?_, ?_⟩
  · rw [show w = (Iio (1 : ℝ)).indicator (fun _ ↦ (-1 : ℝ)) from by
      ext s; by_cases h : s < 1 <;> simp [w, h]]
    exact (integrableOn_const (hs := by simp [Real.volume_Ioo])).indicator measurableSet_Iio
  · rw [zero_add, show (fun s : ℝ ↦ w s * y s) = (Iio (1 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) from by
      ext s; by_cases h : s < 1 <;> simp [w, y, h], setIntegral_indicator measurableSet_Iio,
      Ioo_inter_Iio, setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, smul_eq_mul,
      mul_one, ENNReal.toReal_ofReal (le_min ht.1.le zero_le_one)]
    rcases lt_or_ge t 1 with hlt | hge
    · simp only [y, hlt, ↓reduceIte, min_eq_left hlt.le]; linarith [ht.1]
    · simp only [y, not_lt.mpr hge, ↓reduceIte, min_eq_right hge, le_rfl]
  · intro hle
    have hcontra : ∀ᵐ t : ℝ ∂volume.restrict (Ioo (1 : ℝ) 2), False := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left zero_le_one) le_rfl) hle] with t ht htle
      rw [zero_mul] at htle; simp only [y, not_lt.mpr ht.1.le, ↓reduceIte] at htle; linarith
    rw [ae_iff] at hcontra; simp at hcontra

end Witnesses

end MeasureTheory

module

public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Defs
public import PaperLib.Analysis.Nevanlinna.HalfPlane.CarlemanLogarithm
public import PaperLib.Analysis.Nevanlinna.HalfPlane.Characteristics
public import PaperLib.Analysis.Nevanlinna.HalfPlane.PolarIntegral
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.Nevanlinna.HalfPlane.Identities
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Upper Half-Plane Blaschke Condition and Blaschke Products

This module develops boundary integrability, the Blaschke summability condition, and convergent
Blaschke products on the upper half-plane $\mathbb{H} = \{z \in \mathbb{C} : \mathrm{Im}\, z > 0\}$
for functions of bounded Nevanlinna characteristic:

1. **Cayley disc coordinate `uhpDiscCoord`**: the Möbius map $z \mapsto (z - i) / (z + i)$ agreeing
   with `UpperHalfPlane.discCoordinate Complex.I` on $\mathbb{H}$ and mapping $\mathbb{R}$ onto
   $S^1 \setminus \{1\}$.
2. **Boundary integrability and Blaschke condition**: uniform upper bounds on
   `uhpCharacteristic f G r` (`1 ≤ r`) imply $\log^+|f(t)| / (1 + t^2) \in L^1(\mathbb{R})$,
   $\log|f(t)| / (1 + t^2) \in L^1(\mathbb{R})$, and summability of
   $\mathrm{Im}\, p / (1 + \|p\|^2)$ over poles in $\mathbb{H}$.
3. **Upper half-plane Blaschke products `uhpBlaschkeProd`**: convergence, holomorphy and unit bound
   on $\mathbb{H}$, exact interior zero orders, real-axis analyticity away from the closure of the
   zero locus, unimodular boundary values, series expansion
   $-\log|B(z)| = \sum_k -\mathrm{uhpConjLog}(p_k, z)$, and uniform semicircular arc-average bounds.

## Main declarations

* `ValueDistribution.uhpDiscCoord`, `ValueDistribution.uhpDiscCoord_def`,
  `ValueDistribution.uhpDiscCoord_eq_discCoordinate`,
  `ValueDistribution.norm_uhpDiscCoord_lt_one`, `ValueDistribution.norm_uhpDiscCoord_ofReal`.
* `ValueDistribution.integrable_posLog_norm_div_one_add_sq_of_uhpCharacteristic_bddAbove`,
  `ValueDistribution.integrable_log_norm_div_one_add_sq_of_uhpCharacteristic_bddAbove`,
  `ValueDistribution.sum_uhpPoleMult_mul_im_div_le_of_uhpCharacteristic_bddAbove`,
  `ValueDistribution.summable_uhpPoleMult_mul_im_div_of_uhpCharacteristic_bddAbove`.
* `ValueDistribution.uhpBlaschkeProd`, `ValueDistribution.uhpBlaschkeProd_def`,
  `ValueDistribution.uhpBlaschkeProd_empty`, `ValueDistribution.analyticOnNhd_uhpBlaschkeProd`,
  `ValueDistribution.norm_uhpBlaschkeProd_le_one`, `ValueDistribution.uhpBlaschkeProd_eq_zero_iff`,
  `ValueDistribution.analyticOrderNatAt_uhpBlaschkeProd`,
  `ValueDistribution.uhpBlaschkeProd_analyticAt_ofReal`,
  `ValueDistribution.neg_log_norm_uhpBlaschkeProd_hasSum`,
  `ValueDistribution.uhpArcAvg_neg_log_norm_uhpBlaschkeProd_le`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open PaperLib.ValueDistribution
open scoped ComplexConjugate Interval

namespace ValueDistribution

/-! ### Section 1: Cayley Disc Coordinate `(z - i) / (z + i)` -/

section DiscCoord

/-- Cayley coordinate mapping the closed upper half-plane to the closed unit disc (with `∞ ↦ 1`)
by `z ↦ (z - i) / (z + i)`. -/
def uhpDiscCoord (z : ℂ) : ℂ :=
  (z - Complex.I) / (z + Complex.I)

/-- Definitional formula for `ValueDistribution.uhpDiscCoord`. -/
theorem uhpDiscCoord_def (z : ℂ) :
    uhpDiscCoord z = (z - Complex.I) / (z + Complex.I) := by
  rw [uhpDiscCoord]

/-- On `UpperHalfPlane`, `uhpDiscCoord` agrees with
`UpperHalfPlane.discCoordinate ⟨Complex.I, by simp⟩`. -/
theorem uhpDiscCoord_eq_discCoordinate (p : UpperHalfPlane) :
    uhpDiscCoord (p : ℂ) = UpperHalfPlane.discCoordinate ⟨Complex.I, by simp⟩ p := by
  rw [uhpDiscCoord_def, UpperHalfPlane.discCoordinate_def]
  simp [sub_neg_eq_add]

/-- Every point `z` in the open upper half-plane satisfies `‖uhpDiscCoord z‖ < 1`. -/
theorem norm_uhpDiscCoord_lt_one {z : ℂ} (hz : 0 < z.im) : ‖uhpDiscCoord z‖ < 1 := by
  let p : UpperHalfPlane := ⟨z, hz⟩
  rw [show z = (p : ℂ) from rfl, uhpDiscCoord_eq_discCoordinate p]
  exact UpperHalfPlane.norm_discCoordinate_lt_one ⟨Complex.I, by simp⟩ p

/-- Every real point `t : ℝ` maps onto the unit circle under `uhpDiscCoord`. -/
theorem norm_uhpDiscCoord_ofReal (t : ℝ) : ‖uhpDiscCoord (t : ℂ)‖ = 1 := by
  rw [uhpDiscCoord_def, norm_div]
  have h1 : ‖(t : ℂ) - Complex.I‖ = ‖(t : ℂ) + Complex.I‖ := by
    have hs : starRingEnd ℂ ((t : ℂ) + Complex.I) = (t : ℂ) - Complex.I := by
      simp [sub_eq_add_neg]
    rw [← hs, Complex.norm_conj]
  have hne : ‖(t : ℂ) + Complex.I‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ by
    have him := congrArg Complex.im h
    simp at him
  rw [h1, div_self hne]

private lemma add_I_ne_zero_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : z + Complex.I ≠ 0 :=
  fun h ↦ by have him := congrArg Complex.im h; simp at him; linarith

private lemma ne_neg_I_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ≠ -Complex.I :=
  fun h ↦ by have him := congrArg Complex.im h; simp at him; linarith

private lemma analyticOnNhd_uhpDiscCoord :
    AnalyticOnNhd ℂ uhpDiscCoord {z : ℂ | z ≠ -Complex.I} := fun _ (hz : _ ≠ -Complex.I) ↦
  (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const)
    (fun h ↦ hz (eq_neg_of_add_eq_zero_left h))

private lemma uhpDiscCoord_injOn_uhp :
    Set.InjOn uhpDiscCoord UpperHalfPlane.upperHalfPlaneSet := fun z₁ hz₁ z₂ hz₂ heq ↦ by
  let p₁ : UpperHalfPlane := ⟨z₁, hz₁⟩
  let p₂ : UpperHalfPlane := ⟨z₂, hz₂⟩
  have h1 : uhpDiscCoord (p₁ : ℂ) = UpperHalfPlane.discCoordinate ⟨Complex.I, by simp⟩ p₁ :=
    uhpDiscCoord_eq_discCoordinate p₁
  have hinj : UpperHalfPlane.discCoordinate ⟨Complex.I, by simp⟩ p₁ =
      UpperHalfPlane.discCoordinate ⟨Complex.I, by simp⟩ p₂ := by
    rw [← h1]
    exact heq.trans (uhpDiscCoord_eq_discCoordinate p₂)
  exact congrArg (fun p : UpperHalfPlane ↦ (p : ℂ))
    (UpperHalfPlane.discCoordinate_injective ⟨Complex.I, by simp⟩ hinj)

private lemma one_sub_norm_uhpDiscCoord_le {p : ℂ} (hp : 0 < p.im) :
    1 - ‖uhpDiscCoord p‖ ≤ 4 * (p.im / (1 + ‖p‖ ^ 2)) := by
  have hlt1 : ‖uhpDiscCoord p‖ < 1 := norm_uhpDiscCoord_lt_one hp
  have hp_ne : p + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg hp.le
  have hden_pos : 0 < ‖p + Complex.I‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp_ne)
  have h1_le : 1 - ‖uhpDiscCoord p‖ ≤ 1 - ‖uhpDiscCoord p‖ ^ 2 := by
    nlinarith [norm_nonneg (uhpDiscCoord p), hlt1]
  have hid : 1 - ‖uhpDiscCoord p‖ ^ 2 = 4 * p.im / ‖p + Complex.I‖ ^ 2 := by
    rw [uhpDiscCoord_def, norm_div, div_pow, one_sub_div hden_pos.ne']
    congr 1
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.I_re, Complex.I_im, add_zero, sub_zero]
    ring
  have hden_ge : 1 + ‖p‖ ^ 2 ≤ ‖p + Complex.I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, add_zero]
    nlinarith [hp]
  have hdiv_le : 4 * p.im / ‖p + Complex.I‖ ^ 2 ≤ 4 * (p.im / (1 + ‖p‖ ^ 2)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
  exact (h1_le.trans_eq hid).trans hdiv_le

private lemma one_sub_conj_uhpDiscCoord_mul {p z : ℂ} (hp : p ≠ -Complex.I) (hz : z ≠ -Complex.I) :
    1 - starRingEnd ℂ (uhpDiscCoord p) * uhpDiscCoord z =
      (-2 * Complex.I * (z - starRingEnd ℂ p)) /
        ((starRingEnd ℂ p - Complex.I) * (z + Complex.I)) := by
  have hp1 : starRingEnd ℂ p - Complex.I ≠ 0 := fun h ↦ hp <| by
    have hs := congrArg (starRingEnd ℂ) h
    simpa [sub_eq_add_neg, add_eq_zero_iff_eq_neg] using hs
  have hz1 : z + Complex.I ≠ 0 := fun h ↦ hz (eq_neg_of_add_eq_zero_left h)
  have hconj : starRingEnd ℂ (uhpDiscCoord p) =
      (starRingEnd ℂ p + Complex.I) / (starRingEnd ℂ p - Complex.I) := by
    rw [uhpDiscCoord_def, map_div₀, map_sub, map_add, Complex.conj_I, sub_neg_eq_add,
      ← sub_eq_add_neg]
  rw [hconj, uhpDiscCoord_def]
  field_simp [hp1, hz1]
  ring

private lemma pseudoHyperbolicExpr_uhpDiscCoord {p z : ℂ} (hp : 0 < p.im) (hz : z ≠ -Complex.I) :
    TauCeti.pseudoHyperbolicExpr (uhpDiscCoord z) (uhpDiscCoord p) =
      ‖z - p‖ / ‖z - starRingEnd ℂ p‖ := by
  have hpI : p + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg hp.le
  have hpnI : p ≠ -Complex.I := ne_neg_I_of_im_pos hp
  have hzI : z + Complex.I ≠ 0 := fun h ↦ hz (eq_neg_of_add_eq_zero_left h)
  have hpc : starRingEnd ℂ p - Complex.I ≠ 0 := fun h ↦ hpnI <| by
    have hs := congrArg (starRingEnd ℂ) h
    simpa [sub_eq_add_neg, add_eq_zero_iff_eq_neg] using hs
  have hsub : uhpDiscCoord z - uhpDiscCoord p =
      (2 * Complex.I * (z - p)) / ((z + Complex.I) * (p + Complex.I)) := by
    rw [uhpDiscCoord_def, uhpDiscCoord_def]
    field_simp [hzI, hpI]
    ring
  have hden := one_sub_conj_uhpDiscCoord_mul hpnI hz
  have hnorm_pc : ‖starRingEnd ℂ p - Complex.I‖ = ‖p + Complex.I‖ := by
    have hs : starRingEnd ℂ (p + Complex.I) = starRingEnd ℂ p - Complex.I := by
      simp [sub_eq_add_neg]
    rw [← hs, Complex.norm_conj]
  have hnum_n : ‖2 * Complex.I * (z - p)‖ = 2 * ‖z - p‖ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have hden_n : ‖-2 * Complex.I * (z - starRingEnd ℂ p)‖ = 2 * ‖z - starRingEnd ℂ p‖ := by
    rw [norm_mul, show (-2 : ℂ) * Complex.I = -(2 * Complex.I) by ring, norm_neg, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one]
  rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, hsub, hden, norm_div, norm_div, hnum_n, hden_n,
    norm_mul, norm_mul, hnorm_pc]
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have hnz1 : ‖z + Complex.I‖ ≠ 0 := norm_ne_zero_iff.mpr hzI
  have hnz2 : ‖p + Complex.I‖ ≠ 0 := norm_ne_zero_iff.mpr hpI
  field_simp [h2, hnz1, hnz2]

end DiscCoord

/-! ### Section 2: Boundary Integrability and Blaschke Summability -/

section IntegrabilityAndBlaschke

/-- If `f` is meromorphic on an open neighborhood `G` of `{z : ℂ | 0 ≤ z.im}` and
`uhpCharacteristic f G r ≤ C` for all `r ≥ 1`, then `t ↦ Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)`
is integrable on `ℝ`. -/
theorem integrable_posLog_norm_div_one_add_sq_of_uhpCharacteristic_bddAbove
    {f : ℂ → ℂ} {G : Set ℂ} (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    (hf : MeromorphicOn f G) {C : ℝ} (hC : ∀ r : ℝ, 1 ≤ r → uhpCharacteristic f G r ≤ C) :
    Integrable (fun t : ℝ ↦ Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)) volume := by
  let g : ℝ → ℝ := fun t ↦ Real.posLog ‖f (t : ℂ)‖ / (1 + t ^ 2)
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t ↦ div_nonneg Real.posLog_nonneg (by positivity)
  have hg_meas : AEStronglyMeasurable g volume := by
    have huniv : (⋃ n : ℕ, Set.Ioc (-(n : ℝ)) n) = Set.univ := by
      ext t; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt |t|
      exact ⟨n, by linarith [neg_abs_le t], (le_abs_self t).trans hn.le⟩
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← huniv,
      aestronglyMeasurable_iUnion_iff]
    intro n
    have hle_n : (-(n : ℝ)) ≤ n := by linarith [show (0 : ℝ) ≤ n by positivity]
    have hae_num := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle_n).mp
      (intervalIntegrable_posLog_norm_ofReal hG hf (-n) n)).aestronglyMeasurable
    have hinv_m : AEStronglyMeasurable (fun t : ℝ ↦ (1 + t ^ 2)⁻¹)
        (volume.restrict (Set.Ioc (-(n : ℝ)) n)) :=
      (continuous_const.add (continuous_pow 2)).measurable.inv.aestronglyMeasurable
    exact (hae_num.mul hinv_m).congr (Eventually.of_forall fun t ↦ (div_eq_mul_inv _ _).symm)
  have hg_loc : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ by
    have hc : ContinuousOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Set.uIcc a b) :=
      ((continuous_const.add (continuous_pow 2)).inv₀ fun t ↦
        (by positivity : (0 : ℝ) < 1 + t ^ 2).ne').continuousOn
    exact ((intervalIntegrable_posLog_norm_ofReal hG hf a b).continuousOn_mul hc).congr
      fun t _ ↦ by dsimp [g]; ring
  have hg_neg_loc : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ g (-t)) volume a b := fun a b ↦ by
    have hc : ContinuousOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Set.uIcc a b) :=
      ((continuous_const.add (continuous_pow 2)).inv₀ fun t ↦
        (by positivity : (0 : ℝ) < 1 + t ^ 2).ne').continuousOn
    exact ((intervalIntegrable_posLog_norm_neg_ofReal hG hf a b).continuousOn_mul hc).congr
      fun t _ ↦ by dsimp [g]; rw [neg_sq]; ring
  let M₀ : ℝ := (∫ t in (-1 : ℝ)..1, g t) + (4 * Real.pi / 3) * max 0 C
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ∫⁻ t in Set.Ioc (-(n : ℝ)) n, ENNReal.ofReal (g t) ≤ ENNReal.ofReal M₀ := by
    intro n hn1
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h12n : (1 : ℝ) ≤ 2 * n := by linarith
    have hA_le : uhpProximityReal f (2 * n) ≤ C := by
      have h1 := uhpCharacteristic_def f G (2 * n)
      have h2 := uhpProximityArc_nonneg f (by linarith : (0 : ℝ) ≤ 2 * n)
      have h3 := uhpCounting_nonneg f G h12n
      linarith [hC (2 * n) h12n]
    have hint_A : IntervalIntegrable
        (fun t : ℝ ↦ (1 / t ^ 2 - 1 / (2 * (n : ℝ)) ^ 2) *
          (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖)) volume 1 (2 * n) :=
      intervalIntegrable_uhpProximityReal hG hf h12n
    have hint_A_sub : IntervalIntegrable
        (fun t : ℝ ↦ (1 / t ^ 2 - 1 / (2 * (n : ℝ)) ^ 2) *
          (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖)) volume 1 n :=
      hint_A.mono_set (Set.uIcc_subset_uIcc_left
        (by rw [uIcc_of_le h12n]; exact ⟨hn_ge, by linarith⟩))
    have hmono : ∫ t in (1 : ℝ)..n, (g t + g (-t)) ≤
        (4 / 3 : ℝ) * ∫ t in (1 : ℝ)..(2 * n),
          (1 / t ^ 2 - 1 / (2 * (n : ℝ)) ^ 2) *
            (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖) := by
      have h1 : ∫ t in (1 : ℝ)..n, (g t + g (-t)) ≤ ∫ t in (1 : ℝ)..n,
          (4 / 3 : ℝ) * ((1 / t ^ 2 - 1 / (2 * (n : ℝ)) ^ 2) *
            (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖)) := by
        refine intervalIntegral.integral_mono_on hn_ge ((hg_loc 1 n).add (hg_neg_loc 1 n))
          (hint_A_sub.const_mul _) fun t ht ↦ ?_
        have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
        have ht_le_n : t ≤ n := ht.2
        have hsq1 : t ^ 2 ≤ 1 + t ^ 2 := by linarith
        have hsq_ker : 3 / (4 * t ^ 2) ≤ 1 / t ^ 2 - 1 / (2 * (n : ℝ)) ^ 2 := by
          have h4n : 4 * t ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := by nlinarith
          have h1 : 1 / (2 * (n : ℝ)) ^ 2 ≤ 1 / (4 * t ^ 2) :=
            one_div_le_one_div_of_le (by positivity) h4n
          linarith [show 1 / t ^ 2 - 1 / (4 * t ^ 2) = 3 / (4 * t ^ 2) by ring]
        have hinv_le : 1 / (1 + t ^ 2) ≤
            (4 / 3 : ℝ) * (1 / t ^ 2 - 1 / (2 * (n : ℝ)) ^ 2) := by
          calc 1 / (1 + t ^ 2) ≤ 1 / t ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos ht_pos) hsq1
            _ = (4 / 3 : ℝ) * (3 / (4 * t ^ 2)) := by ring
            _ ≤ (4 / 3 : ℝ) * (1 / t ^ 2 - 1 / (2 * (n : ℝ)) ^ 2) := by gcongr
        calc g t + g (-t)
            = (1 / (1 + t ^ 2)) *
                (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖) := by
              dsimp [g]; push_cast; rw [neg_sq]; ring
          _ ≤ ((4 / 3 : ℝ) * (1 / t ^ 2 - 1 / (2 * (n : ℝ)) ^ 2)) *
                (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖) :=
              mul_le_mul_of_nonneg_right hinv_le
                (add_nonneg Real.posLog_nonneg Real.posLog_nonneg)
          _ = (4 / 3 : ℝ) * ((1 / t ^ 2 - 1 / (2 * (n : ℝ)) ^ 2) *
                (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖)) := by ring
      have h2 : ∫ t in (1 : ℝ)..n, (1 / t ^ 2 - 1 / (2 * (n : ℝ)) ^ 2) *
            (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖) ≤
          ∫ t in (1 : ℝ)..(2 * n), (1 / t ^ 2 - 1 / (2 * (n : ℝ)) ^ 2) *
            (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hint_A_sub
          (hint_A.mono_set (Set.uIcc_subset_uIcc_right
            (by rw [uIcc_of_le h12n]; exact ⟨hn_ge, by linarith⟩)))]
        refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ ?_)
        have ht_pos : 0 < t := zero_lt_one.trans_le (hn_ge.trans ht.1)
        have hker : 0 ≤ 1 / t ^ 2 - 1 / (2 * (n : ℝ)) ^ 2 := by
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le (sq_pos_of_pos ht_pos) (by nlinarith [ht.1, ht.2])
        exact mul_nonneg hker (add_nonneg Real.posLog_nonneg Real.posLog_nonneg)
      rw [intervalIntegral.integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    have hsplit : ∫ t in (-(n : ℝ))..n, g t ≤ M₀ := by
      have hid1 : ∫ t in (-(n : ℝ))..n, g t =
          (∫ t in (-(n : ℝ))..(-1), g t) + ((∫ t in (-1 : ℝ)..1, g t) +
            ∫ t in (1 : ℝ)..n, g t) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hg_loc (-1) 1) (hg_loc 1 n),
          intervalIntegral.integral_add_adjacent_intervals (hg_loc (-n) (-1)) (hg_loc (-1) n)]
      have hneg_eq : ∫ t in (-(n : ℝ))..(-1), g t = ∫ t in (1 : ℝ)..n, g (-t) := by
        rw [intervalIntegral.integral_comp_neg g]
      have hsum_tail : (∫ t in (1 : ℝ)..n, g (-t)) + ∫ t in (1 : ℝ)..n, g t =
          ∫ t in (1 : ℝ)..n, (g t + g (-t)) := by
        rw [← intervalIntegral.integral_add (hg_neg_loc 1 n) (hg_loc 1 n)]
        exact intervalIntegral.integral_congr fun t _ ↦ add_comm _ _
      have hA_eq : (4 / 3 : ℝ) * ∫ t in (1 : ℝ)..(2 * n),
            (1 / t ^ 2 - 1 / (2 * (n : ℝ)) ^ 2) *
              (Real.posLog ‖f (t : ℂ)‖ + Real.posLog ‖f ((-t : ℝ) : ℂ)‖) =
          (4 * Real.pi / 3) * uhpProximityReal f (2 * n) := by
        rw [uhpProximityReal_def]; field_simp [Real.pi_ne_zero]
      have htail : ∫ t in (1 : ℝ)..n, (g t + g (-t)) ≤ (4 * Real.pi / 3) * max 0 C :=
        (hmono.trans_eq hA_eq).trans
          (mul_le_mul_of_nonneg_left (hA_le.trans (le_max_right _ _)) (by positivity))
      dsimp [M₀]
      linarith
    have hIoc_nn : IntegrableOn g (Set.Ioc (-(n : ℝ)) n) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp (hg_loc (-n) n)
    rw [intervalIntegral.integral_of_le (by linarith : (-(n : ℝ)) ≤ n)] at hsplit
    rw [← ofReal_integral_eq_lintegral_ofReal hIoc_nn (.of_forall hg_nn)]
    exact ENNReal.ofReal_le_ofReal hsplit
  have hlint_le : ∫⁻ t : ℝ, ENNReal.ofReal (g t) ≤ ENNReal.ofReal M₀ := by
    let Φ : ℕ → ℝ → ENNReal :=
      fun n t ↦ (Set.Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1)).indicator (fun x ↦ ENNReal.ofReal (g x)) t
    have hmono : ∀ᵐ t : ℝ, Monotone (fun n ↦ Φ n t) := .of_forall fun t m n hmn ↦ by
      by_cases ht : t ∈ Set.Ioc (-(m : ℝ) - 1) ((m : ℝ) + 1)
      · have hle_mn : (m : ℝ) ≤ n := by exact_mod_cast hmn
        have h1 : t ∈ Set.Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1) :=
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        dsimp [Φ]
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem h1]
      · dsimp [Φ]; rw [Set.indicator_of_notMem ht]; exact bot_le
    have hsup : ∀ t : ℝ, (⨆ n : ℕ, Φ n t) = ENNReal.ofReal (g t) := fun t ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt |t|
      have htN : t ∈ Set.Ioc (-(N : ℝ) - 1) ((N : ℝ) + 1) :=
        ⟨by linarith [neg_abs_le t], by linarith [(le_abs_self t).trans hN.le]⟩
      refine le_antisymm (iSup_le fun n ↦ ?_)
        (le_iSup_of_le N (by dsimp [Φ]; rw [Set.indicator_of_mem htN]))
      by_cases ht : t ∈ Set.Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1)
      · dsimp [Φ]; rw [Set.indicator_of_mem ht]
      · dsimp [Φ]; rw [Set.indicator_of_notMem ht]; exact bot_le
    have hmeas_Φ : ∀ n : ℕ, AEMeasurable (Φ n) volume := fun n ↦
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hg_meas.aemeasurable).indicator
        measurableSet_Ioc
    calc ∫⁻ t : ℝ, ENNReal.ofReal (g t)
        = ∫⁻ t : ℝ, ⨆ n : ℕ, Φ n t := by simp_rw [hsup]
      _ = ⨆ n : ℕ, ∫⁻ t : ℝ, Φ n t := MeasureTheory.lintegral_iSup' hmeas_Φ hmono
      _ ≤ ENNReal.ofReal M₀ := iSup_le fun n ↦ by
          have heq : Set.Ioc (-(n : ℝ) - 1) ((n : ℝ) + 1) =
              Set.Ioc (-((n + 1 : ℕ) : ℝ)) (n + 1 : ℕ) := by
            push_cast; ring_nf
          dsimp [Φ]
          rw [MeasureTheory.lintegral_indicator measurableSet_Ioc, heq]
          exact hbound (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  exact ⟨hg_meas, (hasFiniteIntegral_iff_ofReal (.of_forall hg_nn)).mpr
    (hlint_le.trans_lt ENNReal.ofReal_lt_top)⟩

/-- If `f` is meromorphic on an open neighborhood `G` of `{z : ℂ | 0 ≤ z.im}` and
`uhpCharacteristic f G r ≤ C` for all `r ≥ 1`, then `t ↦ Real.log ‖f (t : ℂ)‖ / (1 + t ^ 2)`
is integrable on `ℝ`. -/
theorem integrable_log_norm_div_one_add_sq_of_uhpCharacteristic_bddAbove
    {f : ℂ → ℂ} {G : Set ℂ} (hGo : IsOpen G) (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    (hf : MeromorphicOn f G) {C : ℝ} (hC : ∀ r : ℝ, 1 ≤ r → uhpCharacteristic f G r ≤ C) :
    Integrable (fun t : ℝ ↦ Real.log ‖f (t : ℂ)‖ / (1 + t ^ 2)) volume := by
  obtain ⟨C₁, _, hC₁⟩ :=
    PaperLib.ValueDistribution.uhpCharacteristic_inv_abs_sub_le hGo hG hf
  have hint_pos := integrable_posLog_norm_div_one_add_sq_of_uhpCharacteristic_bddAbove hG hf hC
  have hint_neg := integrable_posLog_norm_div_one_add_sq_of_uhpCharacteristic_bddAbove hG hf.inv
    (C := C + C₁) fun r hr ↦ by linarith [hC r hr, (abs_le.mp (hC₁ r hr)).2]
  refine (hint_pos.sub hint_neg).congr (.of_forall fun t ↦ ?_)
  simp only [Pi.sub_apply, Pi.inv_apply, norm_inv]
  rw [← sub_div, Real.posLog_sub_posLog_inv]

/-- Finite-sum Blaschke condition for poles in `{w : ℂ // 0 < w.im}` with `1 < ‖w‖`: if
`uhpCharacteristic f G r ≤ C` for all `r ≥ 1`, then any finite collection of upper half-plane
points with `1 < ‖w‖` satisfies
`∑ w ∈ s, uhpPoleMult f G w * (w.im / (1 + ‖w‖ ^ 2)) ≤ (2 / 3) * C`. -/
theorem sum_uhpPoleMult_mul_im_div_le_of_uhpCharacteristic_bddAbove
    {f : ℂ → ℂ} {G : Set ℂ} (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    {C : ℝ} (hC : ∀ r : ℝ, 1 ≤ r → uhpCharacteristic f G r ≤ C)
    (s : Finset {w : ℂ // 0 < w.im}) (hs : ∀ w ∈ s, 1 < ‖w.1‖) :
    ∑ w ∈ s, (uhpPoleMult f G w.1 : ℝ) * (w.1.im / (1 + ‖w.1‖ ^ 2)) ≤ (2 / 3 : ℝ) * C := by
  classical
  have hC0 : 0 ≤ C := by
    have h1 := uhpCharacteristic_def f G 1
    have h2 := uhpProximityArc_nonneg f zero_le_one
    have h3 : uhpProximityReal f 1 = 0 := by simp [uhpProximityReal_def]
    have h4 : uhpCounting f G 1 = 0 := uhpCounting_one f G
    linarith [hC 1 le_rfl]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty]
    exact mul_nonneg (by positivity) hC0
  · let R₀ : ℝ := s.sup' hne fun w ↦ ‖w.1‖
    have hR₀ : 1 < R₀ := by
      obtain ⟨w, hw⟩ := hne
      exact (hs w hw).trans_le (Finset.le_sup' (fun w : {w : ℂ // 0 < w.im} ↦ ‖w.1‖) hw)
    let r : ℝ := 2 * R₀ + 2
    have hr1 : 1 ≤ r := by dsimp [r]; linarith
    have hCr : uhpCounting f G r ≤ C := by
      have h1 := uhpCharacteristic_def f G r
      have h2 := uhpProximityArc_nonneg f (zero_le_one.trans hr1)
      have h3 : 0 ≤ uhpProximityReal f r := by
        rw [uhpProximityReal_def]
        refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hr1 fun t ht ↦ ?_)
        have hker : 0 ≤ 1 / t ^ 2 - 1 / r ^ 2 := by
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le (sq_pos_of_pos (zero_lt_one.trans_le ht.1))
            (pow_le_pow_left₀ (zero_le_one.trans ht.1) ht.2 2)
        exact mul_nonneg hker (add_nonneg Real.posLog_nonneg Real.posLog_nonneg)
      linarith [hC r hr1]
    rw [uhpCounting_eq_finsum f hG hr1] at hCr
    let g : ℂ → ℝ := fun w ↦ if 0 < w.im ∧ 1 < ‖w‖ ∧ ‖w‖ < r
      then (uhpPoleMult f G w : ℝ) * ((1 / ‖w‖ - ‖w‖ / r ^ 2) * (w.im / ‖w‖)) else 0
    have hg_nn : ∀ w : ℂ, 0 ≤ g w := fun w ↦ by
      dsimp [g]
      split_ifs with h
      · have hw_pos : 0 < ‖w‖ := zero_lt_one.trans h.2.1
        have hr_pos : 0 < r := zero_lt_one.trans_le hr1
        have hdiff : 0 ≤ 1 / ‖w‖ - ‖w‖ / r ^ 2 := by
          rw [sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos hr_pos) hw_pos]
          nlinarith [h.2.2]
        exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hdiff (div_nonneg h.1.le hw_pos.le))
      · exact le_rfl
    have hsupp_fin : (Function.support g).Finite := by
      let K : Set ℂ := closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}
      have hK : IsCompact K := (isCompact_closedBall 0 r).inter_right
        (isClosed_le continuous_const Complex.continuous_im)
      refine (divisor_finite_inter_support_of_isCompact (f := f) (U := G) hK
        (fun z hz ↦ hG hz.2) subset_rfl).subset fun w hw ↦ ?_
      rw [Function.mem_support] at hw
      dsimp [g] at hw
      split_ifs at hw with hc
      · refine ⟨⟨by simpa [mem_closedBall, dist_zero_right] using hc.2.2.le, hc.1.le⟩, ?_⟩
        rw [Function.mem_support]; intro hdiv
        exact hw (by simp [uhpPoleMult_def, hdiv])
      · exact absurd rfl hw
    let U : Finset ℂ := s.image Subtype.val
    have hsum_U_eq : ∑ w ∈ U, g w = ∑ w ∈ U ∩ hsupp_fin.toFinset, g w := by
      rw [← Finset.sum_filter_add_sum_filter_not U (· ∈ hsupp_fin.toFinset)]
      have h1 : U.filter (· ∈ hsupp_fin.toFinset) = U ∩ hsupp_fin.toFinset := by
        ext w; simp
      have h2 : ∑ w ∈ U.filter (· ∉ hsupp_fin.toFinset), g w = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by
          by_contra hnz
          exact (Finset.mem_filter.mp hw).2 (hsupp_fin.mem_toFinset.mpr hnz)
      rw [h1, h2, add_zero]
    have hsum_le_finsum : ∑ w ∈ U, g w ≤ ∑ᶠ w : ℂ, g w := by
      rw [hsum_U_eq, finsum_eq_sum _ hsupp_fin]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun w _ _ ↦ hg_nn w
    have hsum_s_eq : ∑ w ∈ s, g w.1 = ∑ w ∈ U, g w := by
      dsimp [U]
      exact (Finset.sum_image (f := g) fun _ _ _ _ h ↦ Subtype.ext h).symm
    have hpt_le : ∀ w ∈ s,
        (uhpPoleMult f G w.1 : ℝ) * (w.1.im / (1 + ‖w.1‖ ^ 2)) ≤ (4 / 3 : ℝ) * g w.1 := by
      intro w hw
      have hw_gt1 : 1 < ‖w.1‖ := hs w hw
      have hw_le_R : ‖w.1‖ ≤ R₀ := Finset.le_sup' (fun x : {w : ℂ // 0 < w.im} ↦ ‖x.1‖) hw
      have hw_lt_r : ‖w.1‖ < r := by dsimp [r]; linarith
      have hr_ge : 2 * ‖w.1‖ ≤ r := by dsimp [r]; linarith
      have hw_pos : 0 < ‖w.1‖ := zero_lt_one.trans hw_gt1
      have hsq_ker : 3 / (4 * ‖w.1‖) ≤ 1 / ‖w.1‖ - ‖w.1‖ / r ^ 2 := by
        have h4w : 4 * ‖w.1‖ ^ 2 ≤ r ^ 2 := by nlinarith
        have h1 : ‖w.1‖ / r ^ 2 ≤ ‖w.1‖ / (4 * ‖w.1‖ ^ 2) :=
          div_le_div_of_nonneg_left hw_pos.le (by positivity) h4w
        have h2 : ‖w.1‖ / (4 * ‖w.1‖ ^ 2) = 1 / (4 * ‖w.1‖) := by
          field_simp [hw_pos.ne']
        linarith [show 1 / ‖w.1‖ - 1 / (4 * ‖w.1‖) = 3 / (4 * ‖w.1‖) by
          field_simp [hw_pos.ne']; ring]
      have hden : ‖w.1‖ ^ 2 ≤ 1 + ‖w.1‖ ^ 2 := by linarith
      have hg_eq : g w.1 =
          (uhpPoleMult f G w.1 : ℝ) * ((1 / ‖w.1‖ - ‖w.1‖ / r ^ 2) * (w.1.im / ‖w.1‖)) := by
        dsimp [g]; simp [w.2, hw_gt1, hw_lt_r]
      rw [hg_eq]
      have hcore : w.1.im / (1 + ‖w.1‖ ^ 2) ≤
          (4 / 3 : ℝ) * ((1 / ‖w.1‖ - ‖w.1‖ / r ^ 2) * (w.1.im / ‖w.1‖)) := by
        calc w.1.im / (1 + ‖w.1‖ ^ 2)
            ≤ w.1.im / ‖w.1‖ ^ 2 := div_le_div_of_nonneg_left w.2.le (sq_pos_of_pos hw_pos) hden
          _ = (4 / 3 : ℝ) * ((3 / (4 * ‖w.1‖)) * (w.1.im / ‖w.1‖)) := by
              field_simp [hw_pos.ne']
          _ ≤ (4 / 3 : ℝ) * ((1 / ‖w.1‖ - ‖w.1‖ / r ^ 2) * (w.1.im / ‖w.1‖)) := by
              gcongr; exact div_nonneg w.2.le hw_pos.le
      calc (uhpPoleMult f G w.1 : ℝ) * (w.1.im / (1 + ‖w.1‖ ^ 2))
          ≤ (uhpPoleMult f G w.1 : ℝ) *
              ((4 / 3 : ℝ) * ((1 / ‖w.1‖ - ‖w.1‖ / r ^ 2) * (w.1.im / ‖w.1‖))) :=
            mul_le_mul_of_nonneg_left hcore (Nat.cast_nonneg _)
        _ = (4 / 3 : ℝ) * ((uhpPoleMult f G w.1 : ℝ) *
              ((1 / ‖w.1‖ - ‖w.1‖ / r ^ 2) * (w.1.im / ‖w.1‖))) := by ring
    calc ∑ w ∈ s, (uhpPoleMult f G w.1 : ℝ) * (w.1.im / (1 + ‖w.1‖ ^ 2))
        ≤ ∑ w ∈ s, (4 / 3 : ℝ) * g w.1 := Finset.sum_le_sum hpt_le
      _ = (4 / 3 : ℝ) * ∑ w ∈ s, g w.1 := (Finset.mul_sum s _ _).symm
      _ = (4 / 3 : ℝ) * ∑ w ∈ U, g w := by rw [hsum_s_eq]
      _ ≤ (4 / 3 : ℝ) * ∑ᶠ w : ℂ, g w := mul_le_mul_of_nonneg_left hsum_le_finsum (by norm_num)
      _ = (2 / 3 : ℝ) * (2 * ∑ᶠ w : ℂ, g w) := by ring
      _ ≤ (2 / 3 : ℝ) * C := mul_le_mul_of_nonneg_left hCr (by norm_num)

/-- If `uhpCharacteristic f G r ≤ C` for all `r ≥ 1` (`{z : ℂ | 0 ≤ z.im} ⊆ G`), then the
Blaschke series `∑ w ∈ {0 < w.im}, uhpPoleMult f G w * (w.im / (1 + ‖w‖ ^ 2))` converges. -/
theorem summable_uhpPoleMult_mul_im_div_of_uhpCharacteristic_bddAbove
    {f : ℂ → ℂ} {G : Set ℂ} (hG : {z : ℂ | 0 ≤ z.im} ⊆ G)
    {C : ℝ} (hC : ∀ r : ℝ, 1 ≤ r → uhpCharacteristic f G r ≤ C) :
    Summable (fun w : {w : ℂ // 0 < w.im} ↦
      (uhpPoleMult f G w.1 : ℝ) * (w.1.im / (1 + ‖w.1‖ ^ 2))) := by
  classical
  let term : {w : ℂ // 0 < w.im} → ℝ := fun w ↦
    (uhpPoleMult f G w.1 : ℝ) * (w.1.im / (1 + ‖w.1‖ ^ 2))
  have hterm_nn : ∀ w, 0 ≤ term w := fun w ↦
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg w.2.le (by positivity))
  let K : Set ℂ := closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.im}
  have hK : IsCompact K := (isCompact_closedBall 0 1).inter_right
    (isClosed_le continuous_const Complex.continuous_im)
  have hfin_ball : (K ∩ Function.support (divisor f G)).Finite :=
    divisor_finite_inter_support_of_isCompact (f := f) (U := G) hK
      (fun z hz ↦ hG hz.2) subset_rfl
  let g₀ : ℂ → ℝ := fun w ↦ (uhpPoleMult f G w : ℝ) * (w.im / (1 + ‖w‖ ^ 2))
  let B₀ : ℝ := ∑ w ∈ hfin_ball.toFinset, g₀ w
  have hB₀ : ∀ s : Finset {w : ℂ // 0 < w.im},
      (∀ w ∈ s, ‖w.1‖ ≤ 1) → ∑ w ∈ s, term w ≤ B₀ := fun s hs ↦ by
    let U : Finset ℂ := s.image Subtype.val
    have hsum_s : ∑ w ∈ s, term w = ∑ w ∈ U, g₀ w := by
      dsimp [U, term, g₀]
      exact (Finset.sum_image (f := g₀) fun _ _ _ _ h ↦ Subtype.ext h).symm
    have hsum_int : ∑ w ∈ U, g₀ w = ∑ w ∈ U ∩ hfin_ball.toFinset, g₀ w := by
      rw [← Finset.sum_filter_add_sum_filter_not U (· ∈ hfin_ball.toFinset)]
      have h1 : U.filter (· ∈ hfin_ball.toFinset) = U ∩ hfin_ball.toFinset := by
        ext w; simp
      have hdiff : ∑ w ∈ U.filter (· ∉ hfin_ball.toFinset), g₀ w = 0 :=
        Finset.sum_eq_zero fun w hw ↦ by
          obtain ⟨hwU, hwnot⟩ := Finset.mem_filter.mp hw
          obtain ⟨⟨u, hu_im⟩, hu_s, rfl⟩ := Finset.mem_image.mp hwU
          by_cases hm0 : uhpPoleMult f G u = 0
          · simp [g₀, hm0]
          · exfalso
            refine hwnot (hfin_ball.mem_toFinset.mpr ⟨⟨by
              simpa [mem_closedBall, dist_zero_right] using hs ⟨u, hu_im⟩ hu_s, hu_im.le⟩, ?_⟩)
            rw [Function.mem_support]; intro hdiv
            exact hm0 (by simp [uhpPoleMult_def, hdiv])
      rw [h1, hdiff, add_zero]
    rw [hsum_s, hsum_int]
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun w hw _ ↦ ?_
    have hwK : w ∈ K := (hfin_ball.mem_toFinset.mp hw).1
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hwK.2 (by positivity))
  refine summable_of_sum_le hterm_nn (c := B₀ + (2 / 3 : ℝ) * C) fun s ↦ ?_
  let s₁ := s.filter fun w ↦ ‖w.1‖ ≤ 1
  let s₂ := s.filter fun w ↦ 1 < ‖w.1‖
  have hsplit : ∑ w ∈ s, term w = ∑ w ∈ s₁, term w + ∑ w ∈ s₂, term w := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun w ↦ ‖w.1‖ ≤ 1)]
    congr 1
    refine Finset.sum_congr (by ext w; simp [s₂, not_le]) fun _ _ ↦ rfl
  rw [hsplit]
  exact add_le_add (hB₀ s₁ fun w hw ↦ (Finset.mem_filter.mp hw).2)
    (sum_uhpPoleMult_mul_im_div_le_of_uhpCharacteristic_bddAbove hG hC s₂
      fun w hw ↦ (Finset.mem_filter.mp hw).2)

end IntegrabilityAndBlaschke

/-! ### Section 3: Upper Half-Plane Blaschke Products -/

section UHPBlaschkeProduct

private lemma isBlaschkeSeq_uhpDiscCoord {ι : Type*} {p : ι → ℂ} (hp : ∀ k, 0 < (p k).im)
    (hsum : Summable (fun k : ι ↦ (p k).im / (1 + ‖p k‖ ^ 2))) :
    Complex.IsBlaschkeSeq (fun k ↦ uhpDiscCoord (p k)) := by
  refine ⟨fun k ↦ mem_ball_zero_iff.mpr (norm_uhpDiscCoord_lt_one (hp k)), ?_⟩
  exact Summable.of_nonneg_of_le
    (fun k ↦ sub_nonneg.mpr (norm_uhpDiscCoord_lt_one (hp k)).le)
    (fun k ↦ one_sub_norm_uhpDiscCoord_le (hp k))
    (hsum.mul_left 4)

/-- Upper half-plane Blaschke product
`∏' k, normalizedBlaschkeFactor (uhpDiscCoord (p k)) (uhpDiscCoord z)`
for a Blaschke sequence `p : ι → ℂ` in `ℍ`. -/
def uhpBlaschkeProd {ι : Type*} (p : ι → ℂ) (z : ℂ) : ℂ :=
  blaschkeSeqMap 1 (fun k ↦ uhpDiscCoord (p k)) (uhpDiscCoord z)

/-- Definitional formula for `ValueDistribution.uhpBlaschkeProd`. -/
theorem uhpBlaschkeProd_def {ι : Type*} (p : ι → ℂ) (z : ℂ) :
    uhpBlaschkeProd p z =
      blaschkeSeqMap 1 (fun k ↦ uhpDiscCoord (p k)) (uhpDiscCoord z) := by
  rw [uhpBlaschkeProd]

/-- Over an empty index type, `uhpBlaschkeProd` is identically `1`. -/
theorem uhpBlaschkeProd_empty {ι : Type*} [IsEmpty ι] (p : ι → ℂ) (z : ℂ) :
    uhpBlaschkeProd p z = 1 := by
  simp [uhpBlaschkeProd_def, blaschkeSeqMap_def]

private lemma analyticOnNhd_uhpBlaschkeProd_of_isBlaschkeSeq {ι : Type*} {p : ι → ℂ}
    (ha : Complex.IsBlaschkeSeq (fun k ↦ uhpDiscCoord (p k))) :
    AnalyticOnNhd ℂ (uhpBlaschkeProd p) UpperHalfPlane.upperHalfPlaneSet := by
  have hball : AnalyticOnNhd ℂ (blaschkeSeqMap 1 (fun k ↦ uhpDiscCoord (p k)))
      (ball (0 : ℂ) 1) :=
    (isBoundedHolomorphicOn_blaschkeSeqMap 1 ha).1.analyticOnNhd isOpen_ball
  intro z hz
  have hz_ball : uhpDiscCoord z ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (norm_uhpDiscCoord_lt_one hz)
  have heq : uhpBlaschkeProd p =
      fun w ↦ blaschkeSeqMap 1 (fun k ↦ uhpDiscCoord (p k)) (uhpDiscCoord w) :=
    funext fun w ↦ uhpBlaschkeProd_def p w
  rw [heq]
  exact (hball (uhpDiscCoord z) hz_ball).comp
    (analyticOnNhd_uhpDiscCoord z (ne_neg_I_of_im_pos hz))

/-- An upper half-plane Blaschke product is analytic everywhere on
`UpperHalfPlane.upperHalfPlaneSet`. -/
theorem analyticOnNhd_uhpBlaschkeProd {ι : Type*} {p : ι → ℂ} (hp : ∀ k, 0 < (p k).im)
    (hsum : Summable (fun k : ι ↦ (p k).im / (1 + ‖p k‖ ^ 2))) :
    AnalyticOnNhd ℂ (uhpBlaschkeProd p) UpperHalfPlane.upperHalfPlaneSet :=
  analyticOnNhd_uhpBlaschkeProd_of_isBlaschkeSeq (isBlaschkeSeq_uhpDiscCoord hp hsum)

/-- An upper half-plane Blaschke product has modulus at most `1` everywhere on `ℍ`. -/
theorem norm_uhpBlaschkeProd_le_one {ι : Type*} {p : ι → ℂ} (hp : ∀ k, 0 < (p k).im)
    (hsum : Summable (fun k : ι ↦ (p k).im / (1 + ‖p k‖ ^ 2)))
    {z : ℂ} (hz : 0 < z.im) : ‖uhpBlaschkeProd p z‖ ≤ 1 := by
  have ha := isBlaschkeSeq_uhpDiscCoord hp hsum
  have hz_ball : uhpDiscCoord z ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (norm_uhpDiscCoord_lt_one hz)
  have hle : ‖(blaschkeSeqHInfty 1 ha).1 ⟨uhpDiscCoord z, hz_ball⟩‖ ≤ 1 :=
    (BoundedContinuousFunction.norm_coe_le_norm (blaschkeSeqHInfty 1 ha).1
      ⟨uhpDiscCoord z, hz_ball⟩).trans (norm_blaschkeSeqHInfty_le_one 1 ha)
  simpa [uhpBlaschkeProd_def, coe_blaschkeSeqHInfty_apply] using hle

/-- Zero locus characterization on `ℍ`: `uhpBlaschkeProd p z = 0` iff `z = p k` for some `k`. -/
theorem uhpBlaschkeProd_eq_zero_iff {ι : Type*} {p : ι → ℂ} (hp : ∀ k, 0 < (p k).im)
    (hsum : Summable (fun k : ι ↦ (p k).im / (1 + ‖p k‖ ^ 2)))
    {z : ℂ} (hz : 0 < z.im) : uhpBlaschkeProd p z = 0 ↔ ∃ k : ι, z = p k := by
  have ha := isBlaschkeSeq_uhpDiscCoord hp hsum
  have hz_ball : uhpDiscCoord z ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (norm_uhpDiscCoord_lt_one hz)
  have hiff := coe_blaschkeSeqHInfty_eq_zero_iff 1 ha ⟨uhpDiscCoord z, hz_ball⟩
  rw [coe_blaschkeSeqHInfty_apply, ← uhpBlaschkeProd_def] at hiff
  rw [hiff]
  exact exists_congr fun k ↦
    ⟨fun heq ↦ uhpDiscCoord_injOn_uhp hz (hp k) heq, fun heq ↦ congrArg uhpDiscCoord heq⟩

private lemma analyticOrderAt_normalizedBlaschkeFactor_uhpDiscCoord
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) :
    analyticOrderAt
      (fun z ↦ normalizedBlaschkeFactor (uhpDiscCoord z₀) (uhpDiscCoord z)) z₀ = 1 := by
  let a₀ : ℂ := uhpDiscCoord z₀
  have hz₀I : z₀ + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg hz₀.le
  have hUhp_mem : UpperHalfPlane.upperHalfPlaneSet ∈ 𝓝 z₀ :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz₀
  have hfac : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
      (fun z ↦ normalizedBlaschkeFactor a₀ (uhpDiscCoord z)) =ᶠ[𝓝 z₀]
        fun z ↦ (z - z₀) * g z := by
    by_cases ha0 : a₀ = 0
    · have hz₀_eq_I : z₀ = Complex.I := by
        have h1 : (z₀ - Complex.I) / (z₀ + Complex.I) = 0 := by
          simpa [a₀, uhpDiscCoord_def] using ha0
        rw [div_eq_zero_iff, or_iff_left hz₀I, sub_eq_zero] at h1
        exact h1
      refine ⟨fun z ↦ (z + Complex.I)⁻¹,
        (analyticAt_id.add analyticAt_const).inv hz₀I, inv_ne_zero hz₀I, ?_⟩
      filter_upwards [hUhp_mem] with z _
      rw [ha0, normalizedBlaschkeFactor_zero, uhpDiscCoord_def, hz₀_eq_I]
      ring
    · have hnorm_a₀ : ‖a₀‖ < 1 := norm_uhpDiscCoord_lt_one hz₀
      have hden0 : 1 - starRingEnd ℂ a₀ * a₀ ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hnorm_a₀.le hnorm_a₀
      let g : ℂ → ℂ := fun z ↦ (starRingEnd ℂ a₀ / (‖a₀‖ : ℂ)) *
        ((-2 * Complex.I) / ((z₀ + Complex.I) * (z + Complex.I) *
          (1 - starRingEnd ℂ a₀ * uhpDiscCoord z)))
      have han_u : AnalyticAt ℂ uhpDiscCoord z₀ :=
        analyticOnNhd_uhpDiscCoord z₀ (ne_neg_I_of_im_pos hz₀)
      have han_den : AnalyticAt ℂ
          (fun z ↦ (z₀ + Complex.I) * (z + Complex.I) *
            (1 - starRingEnd ℂ a₀ * uhpDiscCoord z)) z₀ :=
        ((analyticAt_const.mul (analyticAt_id.add analyticAt_const)).mul
          (analyticAt_const.sub (analyticAt_const.mul han_u)))
      have hden_ne : (z₀ + Complex.I) * (z₀ + Complex.I) *
          (1 - starRingEnd ℂ a₀ * a₀) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hz₀I hz₀I) hden0
      have han_g : AnalyticAt ℂ g z₀ :=
        analyticAt_const.mul (analyticAt_const.div han_den hden_ne)
      have hne_g : g z₀ ≠ 0 := by
        dsimp only [g]
        refine mul_ne_zero (div_ne_zero (star_ne_zero.mpr ha0)
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0))) ?_
        refine div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hden_ne
      refine ⟨g, han_g, hne_g, ?_⟩
      filter_upwards [hUhp_mem] with z hz
      have hzI : z + Complex.I ≠ 0 := add_I_ne_zero_of_im_nonneg (show 0 < z.im from hz).le
      have h1cz : 1 - starRingEnd ℂ a₀ * uhpDiscCoord z ≠ 0 := by
        have hz1 := (norm_uhpDiscCoord_lt_one hz).le
        exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1 hnorm_a₀
      have hsub_id : a₀ - uhpDiscCoord z =
          (-2 * Complex.I * (z - z₀)) / ((z₀ + Complex.I) * (z + Complex.I)) := by
        dsimp only [a₀]
        rw [uhpDiscCoord_def, uhpDiscCoord_def]
        field_simp [hz₀I, hzI]
        ring
      rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha0, hsub_id]
      dsimp only [g]
      field_simp [hz₀I, hzI, h1cz, norm_ne_zero_iff.mpr ha0]
  obtain ⟨g, hg_an, hg_ne, hev⟩ := hfac
  have hord1 : analyticOrderAt (fun z ↦ (z - z₀) * g z) z₀ = 1 := by
    have ha1 : AnalyticAt ℂ (· - z₀) z₀ := analyticAt_id.sub analyticAt_const
    change analyticOrderAt ((fun z ↦ z - z₀) * g) z₀ = 1
    rw [analyticOrderAt_mul ha1 hg_an, analyticOrderAt_id_sub_const_self,
      hg_an.analyticOrderAt_eq_zero.mpr hg_ne, add_zero]
  exact (analyticOrderAt_congr hev).trans hord1

/-- Exact interior vanishing order: if `z₀ ∈ ℍ` appears finitely many times in `p`, then
`analyticOrderNatAt (uhpBlaschkeProd p) z₀` equals `hfin.toFinset.card`. -/
theorem analyticOrderNatAt_uhpBlaschkeProd {ι : Type*} {p : ι → ℂ} (hp : ∀ k, 0 < (p k).im)
    (hsum : Summable (fun k : ι ↦ (p k).im / (1 + ‖p k‖ ^ 2)))
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) (hfin : ({k : ι | p k = z₀}).Finite) :
    analyticOrderNatAt (uhpBlaschkeProd p) z₀ = hfin.toFinset.card := by
  have ha := isBlaschkeSeq_uhpDiscCoord hp hsum
  let A : Set ι := {k : ι | p k = z₀}
  let B_A : ℂ → ℂ := uhpBlaschkeProd (fun j : A ↦ p j.1)
  let B_tail : ℂ → ℂ := uhpBlaschkeProd (fun j : (Aᶜ : Set ι) ↦ p j.1)
  have heq_mul : uhpBlaschkeProd p =ᶠ[𝓝 z₀] B_A * B_tail := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz₀] with z hz
    have hz_ball : uhpDiscCoord z ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (norm_uhpDiscCoord_lt_one hz)
    have hcomp := congrArg
      (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.1 ⟨uhpDiscCoord z, hz_ball⟩)
      (blaschkeSubProd_compl 1 ha A)
    simpa [uhpBlaschkeProd_def, B_A, B_tail, blaschkeSubProd_def, coe_blaschkeSeqHInfty_apply]
      using hcomp
  let f₁ : ℂ → ℂ := fun z ↦ normalizedBlaschkeFactor (uhpDiscCoord z₀) (uhpDiscCoord z)
  have hBA_pow : B_A = fun z ↦ f₁ z ^ hfin.toFinset.card := by
    ext z
    dsimp only [B_A]
    rw [uhpBlaschkeProd_def, blaschkeSeqMap_def, Circle.coe_one, one_mul]
    let e : hfin.toFinset ≃ A :=
      { toFun := fun j ↦ ⟨j.1, hfin.mem_toFinset.mp j.2⟩
        invFun := fun j ↦ ⟨j.1, hfin.mem_toFinset.mpr j.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← e.tprod_eq (fun j : A ↦ normalizedBlaschkeFactor (uhpDiscCoord (p j.1)) (uhpDiscCoord z)),
      tprod_fintype]
    have hconst : ∏ j : hfin.toFinset,
          normalizedBlaschkeFactor (uhpDiscCoord (p (e j).1)) (uhpDiscCoord z) =
        ∏ _ : hfin.toFinset, f₁ z :=
      Finset.prod_congr rfl fun j _ ↦ by
        have hpe : p (e j).1 = z₀ := (e j).2
        simp [f₁, hpe]
    rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hf₁_an : AnalyticAt ℂ f₁ z₀ := by
    have han_u : AnalyticAt ℂ uhpDiscCoord z₀ :=
      analyticOnNhd_uhpDiscCoord z₀ (ne_neg_I_of_im_pos hz₀)
    by_cases ha0 : uhpDiscCoord z₀ = 0
    · simpa [f₁, ha0, normalizedBlaschkeFactor_zero] using han_u
    · have hden_ne : 1 - starRingEnd ℂ (uhpDiscCoord z₀) * uhpDiscCoord z₀ ≠ 0 :=
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (norm_uhpDiscCoord_lt_one hz₀).le (norm_uhpDiscCoord_lt_one hz₀)
      have heq_f₁ : f₁ = fun z ↦
          (starRingEnd ℂ (uhpDiscCoord z₀) / (‖uhpDiscCoord z₀‖ : ℂ)) *
            ((uhpDiscCoord z₀ - uhpDiscCoord z) /
              (1 - starRingEnd ℂ (uhpDiscCoord z₀) * uhpDiscCoord z)) := by
        ext z
        dsimp only [f₁]
        rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
      rw [heq_f₁]
      exact analyticAt_const.mul ((analyticAt_const.sub han_u).div
        (analyticAt_const.sub (analyticAt_const.mul han_u)) hden_ne)
  have hBA_an : AnalyticAt ℂ B_A z₀ := by
    rw [hBA_pow]
    exact hf₁_an.pow hfin.toFinset.card
  have htail_an : AnalyticAt ℂ B_tail z₀ :=
    analyticOnNhd_uhpBlaschkeProd_of_isBlaschkeSeq (ha.subtype Aᶜ) z₀ hz₀
  have htail_ne : B_tail z₀ ≠ 0 := by
    intro h0
    have hz_ball : uhpDiscCoord z₀ ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (norm_uhpDiscCoord_lt_one hz₀)
    have h0' : (blaschkeSeqHInfty 1 (ha.subtype Aᶜ)).1 ⟨uhpDiscCoord z₀, hz_ball⟩ = 0 := by
      simpa [B_tail, uhpBlaschkeProd_def, coe_blaschkeSeqHInfty_apply] using h0
    obtain ⟨j, hj⟩ := (coe_blaschkeSeqHInfty_eq_zero_iff 1 (ha.subtype Aᶜ) _).mp h0'
    exact j.2 (uhpDiscCoord_injOn_uhp hz₀ (hp j.1) hj).symm
  have hpow_ord : ∀ m : ℕ, analyticOrderAt (fun z ↦ f₁ z ^ m) z₀ = (m : ℕ∞) := fun m ↦ by
    induction m with
    | zero => exact analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
    | succ k ih =>
      have heq_pow : (fun z ↦ f₁ z ^ (k + 1)) = (fun z ↦ f₁ z ^ k) * f₁ := by
        ext z; rw [Pi.mul_apply, pow_succ]
      rw [heq_pow, analyticOrderAt_mul (f := fun z ↦ f₁ z ^ k) (hf₁_an.pow k) hf₁_an, ih,
        analyticOrderAt_normalizedBlaschkeFactor_uhpDiscCoord hz₀, Nat.cast_add, Nat.cast_one]
  have hBA_ord : analyticOrderAt B_A z₀ = (hfin.toFinset.card : ℕ∞) := by
    rw [hBA_pow]
    exact hpow_ord hfin.toFinset.card
  have hprod_ord : analyticOrderAt (uhpBlaschkeProd p) z₀ = (hfin.toFinset.card : ℕ∞) := by
    rw [analyticOrderAt_congr heq_mul, analyticOrderAt_mul hBA_an htail_an, hBA_ord,
      htail_an.analyticOrderAt_eq_zero.mpr htail_ne, add_zero]
  have hnt : analyticOrderAt (uhpBlaschkeProd p) z₀ ≠ ⊤ := by
    rw [hprod_ord]
    exact WithTop.coe_ne_top
  exact Nat.cast_injective (R := ℕ∞) (by rw [Nat.cast_analyticOrderNatAt hnt, hprod_ord])

/-- If `p` avoids a Euclidean ball around `t₀ : ℝ`, then `uhpBlaschkeProd p` extends analytically
across `t₀` and satisfies `‖uhpBlaschkeProd p (t₀ : ℂ)‖ = 1`. -/
theorem uhpBlaschkeProd_analyticAt_ofReal {ι : Type*} {p : ι → ℂ} (hp : ∀ k, 0 < (p k).im)
    (hsum : Summable (fun k : ι ↦ (p k).im / (1 + ‖p k‖ ^ 2)))
    {t₀ : ℝ} (havoid : ∃ δ : ℝ, 0 < δ ∧ ∀ k : ι, p k ∉ Metric.ball (t₀ : ℂ) δ) :
    AnalyticAt ℂ (uhpBlaschkeProd p) (t₀ : ℂ) ∧ ‖uhpBlaschkeProd p (t₀ : ℂ)‖ = 1 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := havoid
  let r₀ : ℝ := min (δ / 2) (1 / 2) / 2
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_le_d2 : r₀ ≤ δ / 2 := (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans
    (div_le_self (by positivity) (by norm_num))
  have hr₀_le_q : r₀ ≤ 1 / 4 := by
    have h1 : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right (δ / 2) (1 / 2)
    dsimp only [r₀]
    linarith
  let K : Set ℂ := closedBall (t₀ : ℂ) r₀
  have hK_cpt : IsCompact K := isCompact_closedBall (t₀ : ℂ) r₀
  have hK_prop : ∀ z ∈ K,
      ‖z‖ ≤ |t₀| + 1 ∧ 3 / 4 ≤ ‖z + Complex.I‖ ∧ ‖z + Complex.I‖ ≤ |t₀| + 2 ∧
        ‖uhpDiscCoord z‖ ≤ (4 / 3 : ℝ) * (|t₀| + 2) ∧ z ≠ -Complex.I := fun z hz ↦ by
    have hdist : ‖z - (t₀ : ℂ)‖ ≤ r₀ := by simpa [K, mem_closedBall, dist_eq_norm] using hz
    have hzn : ‖z‖ ≤ |t₀| + 1 := by
      have h1 := norm_add_le (z - (t₀ : ℂ)) (t₀ : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h1
      linarith
    have hzim : |z.im| ≤ r₀ := by
      have h1 := Complex.abs_im_le_norm (z - (t₀ : ℂ))
      simpa using h1.trans hdist
    have hzI_im : 3 / 4 ≤ (z + Complex.I).im := by
      simp only [Complex.add_im, Complex.I_im]
      linarith [(neg_le_abs z.im).trans hzim]
    have hzI_lb : 3 / 4 ≤ ‖z + Complex.I‖ :=
      hzI_im.trans ((le_abs_self _).trans (Complex.abs_im_le_norm (z + Complex.I)))
    have hzI_ub : ‖z + Complex.I‖ ≤ |t₀| + 2 :=
      (norm_add_le z Complex.I).trans (by rw [Complex.norm_I]; linarith)
    have hz_mI_ub : ‖z - Complex.I‖ ≤ |t₀| + 2 :=
      (norm_sub_le z Complex.I).trans (by rw [Complex.norm_I]; linarith)
    have hu_ub : ‖uhpDiscCoord z‖ ≤ (4 / 3 : ℝ) * (|t₀| + 2) := by
      rw [uhpDiscCoord_def, norm_div]
      calc ‖z - Complex.I‖ / ‖z + Complex.I‖
          ≤ (|t₀| + 2) / (3 / 4 : ℝ) := by gcongr
        _ = (4 / 3 : ℝ) * (|t₀| + 2) := by ring
    have hz_ne : z ≠ -Complex.I := fun h ↦ by
      rw [h, neg_add_cancel, norm_zero] at hzI_lb
      norm_num at hzI_lb
    exact ⟨hzn, hzI_lb, hzI_ub, hu_ub, hz_ne⟩
  let R₁ : ℝ := max (2 * (|t₀| + 2)) 2
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let c₀ : ℝ := min (2 / (3 * (|t₀| + 2))) (δ / ((R₁ + 1) * (|t₀| + 2)))
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  let a : ι → ℂ := fun k ↦ uhpDiscCoord (p k)
  have ha : Complex.IsBlaschkeSeq a := isBlaschkeSeq_uhpDiscCoord hp hsum
  have hden_lb : ∀ k : ι, ∀ z ∈ K,
      c₀ ≤ ‖1 - starRingEnd ℂ (a k) * uhpDiscCoord z‖ := fun k z hz ↦ by
    obtain ⟨hzn, _, hzI_ub, _, hz_ne⟩ := hK_prop z hz
    have hp_ne : p k ≠ -Complex.I := ne_neg_I_of_im_pos (hp k)
    rw [show a k = uhpDiscCoord (p k) from rfl, one_sub_conj_uhpDiscCoord_mul hp_ne hz_ne,
      norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
      norm_mul]
    have hconj_eq : ‖starRingEnd ℂ (p k) - Complex.I‖ = ‖p k + Complex.I‖ := by
      have hs : starRingEnd ℂ (p k + Complex.I) = starRingEnd ℂ (p k) - Complex.I := by
        simp [sub_eq_add_neg]
      rw [← hs, Complex.norm_conj]
    rw [hconj_eq]
    have hzI_pos : 0 < ‖z + Complex.I‖ := by linarith [(hK_prop z hz).2.1]
    have hpI_pos : 0 < ‖p k + Complex.I‖ := norm_pos_iff.mpr (add_I_ne_zero_of_im_nonneg (hp k).le)
    rcases le_or_gt R₁ ‖p k‖ with hbig | hsmall
    · have h2p : 2 * (|t₀| + 2) ≤ ‖p k‖ := (le_max_left _ _).trans hbig
      have h2le : 2 ≤ ‖p k‖ := (le_max_right _ _).trans hbig
      have hnum_ge : ‖p k‖ / 2 ≤ ‖z - starRingEnd ℂ (p k)‖ := by
        have h1 := norm_sub_norm_le (starRingEnd ℂ (p k)) z
        rw [Complex.norm_conj, norm_sub_rev] at h1
        linarith
      have hden_le : ‖p k + Complex.I‖ ≤ (3 / 2 : ℝ) * ‖p k‖ :=
        (norm_add_le (p k) Complex.I).trans (by rw [Complex.norm_I]; linarith)
      have hfrac_ge : 2 / (3 * (|t₀| + 2)) ≤
          2 * ‖z - starRingEnd ℂ (p k)‖ / (‖p k + Complex.I‖ * ‖z + Complex.I‖) := by
        calc 2 / (3 * (|t₀| + 2))
            = 2 * (‖p k‖ / 2) / (((3 / 2 : ℝ) * ‖p k‖) * (|t₀| + 2)) := by
              field_simp [(by linarith : ‖p k‖ ≠ 0)]
          _ ≤ 2 * ‖z - starRingEnd ℂ (p k)‖ / (‖p k + Complex.I‖ * ‖z + Complex.I‖) := by
              gcongr
      exact (min_le_left _ _).trans hfrac_ge
    · have hδ_pk : δ ≤ ‖(t₀ : ℂ) - p k‖ := by
        have hk := hδ k
        simpa [mem_ball, dist_eq_norm, norm_sub_rev] using hk
      have hδ_conj : δ ≤ ‖(t₀ : ℂ) - starRingEnd ℂ (p k)‖ := by
        have hs : starRingEnd ℂ ((t₀ : ℂ) - p k) = (t₀ : ℂ) - starRingEnd ℂ (p k) := by
          simp
        rwa [← hs, Complex.norm_conj]
      have hdist : ‖z - (t₀ : ℂ)‖ ≤ r₀ := by simpa [K, mem_closedBall, dist_eq_norm] using hz
      have hnum_ge : δ / 2 ≤ ‖z - starRingEnd ℂ (p k)‖ := by
        have h1 := norm_add_le ((t₀ : ℂ) - z) (z - starRingEnd ℂ (p k))
        rw [sub_add_sub_cancel, norm_sub_rev (t₀ : ℂ) z] at h1
        linarith
      have hden_le : ‖p k + Complex.I‖ ≤ R₁ + 1 :=
        (norm_add_le (p k) Complex.I).trans (by rw [Complex.norm_I]; linarith)
      have hfrac_ge : δ / ((R₁ + 1) * (|t₀| + 2)) ≤
          2 * ‖z - starRingEnd ℂ (p k)‖ / (‖p k + Complex.I‖ * ‖z + Complex.I‖) := by
        calc δ / ((R₁ + 1) * (|t₀| + 2))
            = 2 * (δ / 2) / ((R₁ + 1) * (|t₀| + 2)) := by ring
          _ ≤ 2 * ‖z - starRingEnd ℂ (p k)‖ / (‖p k + Complex.I‖ * ‖z + Complex.I‖) := by
              gcongr
      exact (min_le_right _ _).trans hfrac_ge
  have hden_ne : ∀ k : ι, ∀ z ∈ K, 1 - starRingEnd ℂ (a k) * uhpDiscCoord z ≠ 0 := fun k z hz ↦
    norm_pos_iff.mp (hc₀_pos.trans_le (hden_lb k z hz))
  have hcts : ∀ k : ι, ContinuousOn
      (fun z ↦ normalizedBlaschkeFactor (a k) (uhpDiscCoord z) - 1) K := fun k ↦ by
    have hu_cts : ContinuousOn uhpDiscCoord K :=
      analyticOnNhd_uhpDiscCoord.continuousOn.mono fun z hz ↦ (hK_prop z hz).2.2.2.2
    refine ContinuousOn.sub ?_ continuousOn_const
    by_cases hak : a k = 0
    · simpa [hak, normalizedBlaschkeFactor_zero] using hu_cts
    · have heq : (fun z ↦ normalizedBlaschkeFactor (a k) (uhpDiscCoord z)) = fun z ↦
          (starRingEnd ℂ (a k) / (‖a k‖ : ℂ)) *
            ((a k - uhpDiscCoord z) / (1 - starRingEnd ℂ (a k) * uhpDiscCoord z)) := by
        ext z; rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hak]
      rw [heq]
      exact continuousOn_const.mul ((continuousOn_const.sub hu_cts).div
        (continuousOn_const.sub (continuousOn_const.mul hu_cts)) (hden_ne k))
  have hdiff_fac : ∀ k : ι, DifferentiableOn ℂ
      (fun z ↦ normalizedBlaschkeFactor (a k) (uhpDiscCoord z)) (ball (t₀ : ℂ) r₀) := fun k ↦ by
    have hu_d : DifferentiableOn ℂ uhpDiscCoord (ball (t₀ : ℂ) r₀) :=
      analyticOnNhd_uhpDiscCoord.differentiableOn.mono
        fun z hz ↦ (hK_prop z (Metric.ball_subset_closedBall hz)).2.2.2.2
    by_cases hak : a k = 0
    · simpa [hak, normalizedBlaschkeFactor_zero] using hu_d
    · have heq : (fun z ↦ normalizedBlaschkeFactor (a k) (uhpDiscCoord z)) = fun z ↦
          (starRingEnd ℂ (a k) / (‖a k‖ : ℂ)) *
            ((a k - uhpDiscCoord z) / (1 - starRingEnd ℂ (a k) * uhpDiscCoord z)) := by
        ext z; rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hak]
      rw [heq]
      exact (differentiableOn_const _).mul (((differentiableOn_const _).sub hu_d).div
        ((differentiableOn_const _).sub ((differentiableOn_const _).mul hu_d))
        fun z hz ↦ hden_ne k z (Metric.ball_subset_closedBall hz))
  let M_num : ℝ := 1 + (4 / 3 : ℝ) * (|t₀| + 2)
  have hM_num_pos : 0 < M_num := by positivity
  have hbound : ∀ᶠ k in cofinite, ∀ z ∈ K,
      ‖normalizedBlaschkeFactor (a k) (uhpDiscCoord z) - 1‖ ≤ (M_num / c₀) * (1 - ‖a k‖) := by
    filter_upwards [ha.2.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk z hz
    have hak0 : a k ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sub_zero] at hk; linarith
    have hak_pos : 0 < ‖a k‖ := norm_pos_iff.mpr hak0
    have hunit : ‖starRingEnd ℂ (a k) / (‖a k‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg hak_pos.le, div_self hak_pos.ne']
    have hnum_le : ‖1 + (starRingEnd ℂ (a k) / (‖a k‖ : ℂ)) * uhpDiscCoord z‖ ≤ M_num := by
      have hu := (hK_prop z hz).2.2.2.1
      calc ‖1 + (starRingEnd ℂ (a k) / (‖a k‖ : ℂ)) * uhpDiscCoord z‖
          ≤ 1 + ‖starRingEnd ℂ (a k) / (‖a k‖ : ℂ)‖ * ‖uhpDiscCoord z‖ := by
            simpa [norm_mul] using norm_add_le (1 : ℂ)
              ((starRingEnd ℂ (a k) / (‖a k‖ : ℂ)) * uhpDiscCoord z)
        _ ≤ 1 + 1 * ((4 / 3 : ℝ) * (|t₀| + 2)) := by rw [hunit]; gcongr
        _ = M_num := by ring
    have ha_nn : 0 ≤ 1 - ‖a k‖ := sub_nonneg.mpr (mem_ball_zero_iff.mp (ha.1 k)).le
    rw [norm_sub_rev, one_sub_normalizedBlaschkeFactor hak0 (hden_ne k z hz), norm_div, norm_mul,
      Complex.norm_of_nonneg ha_nn]
    calc (1 - ‖a k‖) * ‖1 + (starRingEnd ℂ (a k) / (‖a k‖ : ℂ)) * uhpDiscCoord z‖ /
          ‖1 - starRingEnd ℂ (a k) * uhpDiscCoord z‖
        ≤ (1 - ‖a k‖) * M_num / c₀ := by gcongr; exact hden_lb k z hz
      _ = (M_num / c₀) * (1 - ‖a k‖) := by ring
  have huni : HasProdUniformlyOn
      (fun k z ↦ normalizedBlaschkeFactor (a k) (uhpDiscCoord z))
      (uhpBlaschkeProd p) K := by
    have h1 := Summable.hasProdUniformlyOn_one_add hK_cpt (ha.2.mul_left (M_num / c₀)) hbound hcts
    simp_rw [add_sub_cancel] at h1
    have heq : (fun z ↦ ∏' k : ι, normalizedBlaschkeFactor (a k) (uhpDiscCoord z)) =
        uhpBlaschkeProd p := by
      ext z
      rw [uhpBlaschkeProd_def, blaschkeSeqMap_def, Circle.coe_one, one_mul]
    rwa [heq] at h1
  have hloc : HasProdLocallyUniformlyOn
      (fun k z ↦ normalizedBlaschkeFactor (a k) (uhpDiscCoord z))
      (uhpBlaschkeProd p) (ball (t₀ : ℂ) r₀) :=
    hasProdLocallyUniformlyOn_of_forall_compact isOpen_ball fun S hS _ ↦
      huni.mono (hS.trans Metric.ball_subset_closedBall)
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hloc
  have han : AnalyticAt ℂ (uhpBlaschkeProd p) (t₀ : ℂ) :=
    ((hloc.differentiableOn (Eventually.of_forall fun s ↦
      DifferentiableOn.fun_finsetProd fun k _ ↦ hdiff_fac k) isOpen_ball).analyticOnNhd
        isOpen_ball) (t₀ : ℂ) (mem_ball_self hr₀_pos)
  have hprod_t₀ : HasProd (fun k : ι ↦ normalizedBlaschkeFactor (a k) (uhpDiscCoord (t₀ : ℂ)))
      (uhpBlaschkeProd p (t₀ : ℂ)) := huni.hasProd (mem_closedBall_self hr₀_pos.le)
  have hnorm_tend : Tendsto (fun s : Finset ι ↦
        ‖∏ k ∈ s, normalizedBlaschkeFactor (a k) (uhpDiscCoord (t₀ : ℂ))‖)
      atTop (𝓝 ‖uhpBlaschkeProd p (t₀ : ℂ)‖) :=
    continuous_norm.continuousAt.tendsto.comp hprod_t₀
  have hconst_tend : Tendsto (fun s : Finset ι ↦
        ‖∏ k ∈ s, normalizedBlaschkeFactor (a k) (uhpDiscCoord (t₀ : ℂ))‖)
      atTop (𝓝 1) := by
    have h1 : ∀ s : Finset ι,
        ‖∏ k ∈ s, normalizedBlaschkeFactor (a k) (uhpDiscCoord (t₀ : ℂ))‖ = 1 := fun s ↦ by
      rw [norm_prod]
      exact Finset.prod_eq_one fun k _ ↦
        norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one (norm_uhpDiscCoord_lt_one (hp k))
          (norm_uhpDiscCoord_ofReal t₀)
    simp_rw [h1]
    exact tendsto_const_nhds
  exact ⟨han, tendsto_nhds_unique hnorm_tend hconst_tend⟩

/-- Pointwise series expansion `-log ‖uhpBlaschkeProd p z‖ = ∑' k, -uhpConjLog (p k) z`
at every point `z ∈ ℍ` outside the range of `p`. -/
theorem neg_log_norm_uhpBlaschkeProd_hasSum {ι : Type*} {p : ι → ℂ} (hp : ∀ k, 0 < (p k).im)
    (hsum : Summable (fun k : ι ↦ (p k).im / (1 + ‖p k‖ ^ 2)))
    {z : ℂ} (hz : 0 < z.im) (hne : ∀ k : ι, z ≠ p k) :
    HasSum (fun k : ι ↦ -uhpConjLog (p k) z) (-Real.log ‖uhpBlaschkeProd p z‖) := by
  have ha := isBlaschkeSeq_uhpDiscCoord hp hsum
  have hz_ball : uhpDiscCoord z ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (norm_uhpDiscCoord_lt_one hz)
  have hB_ne : uhpBlaschkeProd p z ≠ 0 := by
    rw [ne_eq, uhpBlaschkeProd_eq_zero_iff hp hsum hz]
    rintro ⟨k, rfl⟩
    exact hne k rfl
  have hm := multipliable_pseudoHyperbolicExpr ha hz_ball
  have hnorm_eq : ‖uhpBlaschkeProd p z‖ =
      ∏' k : ι, TauCeti.pseudoHyperbolicExpr (uhpDiscCoord z) (uhpDiscCoord (p k)) := by
    rw [uhpBlaschkeProd_def]
    exact norm_blaschkeSeqMap_eq_tprod 1 ha hz_ball
  have hhp : HasProd (fun k : ι ↦ ‖z - p k‖ / ‖z - starRingEnd ℂ (p k)‖)
      ‖uhpBlaschkeProd p z‖ := by
    rw [hnorm_eq]
    refine hm.hasProd.congr_fun fun k ↦ ?_
    exact (pseudoHyperbolicExpr_uhpDiscCoord (hp k) (ne_neg_I_of_im_pos hz)).symm
  have hlog := (Real.continuousAt_log (norm_pos_iff.mpr hB_ne).ne').tendsto.comp hhp
  have hlog_eq : HasSum (fun k : ι ↦ uhpConjLog (p k) z) (Real.log ‖uhpBlaschkeProd p z‖) := by
    refine hlog.congr fun s ↦ ?_
    dsimp only [Function.comp_def]
    rw [Real.log_prod fun k _ ↦ by
      have hzp : z - p k ≠ 0 := sub_ne_zero.mpr (hne k)
      have hzc : z - starRingEnd ℂ (p k) ≠ 0 := fun h ↦ by
        have him := congrArg Complex.im h
        simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, sub_neg_eq_add] at him
        linarith [hp k]
      exact div_ne_zero (norm_ne_zero_iff.mpr hzp) (norm_ne_zero_iff.mpr hzc)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne k)))
      (norm_ne_zero_iff.mpr fun h ↦ by
        have him := congrArg Complex.im h
        simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, sub_neg_eq_add] at him
        linarith [hp k]), uhpConjLog_def]
  exact hlog_eq.neg

private lemma uhpPolarPt_im_pos_local {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    0 < (uhpPolarPt r θ).im := by
  rw [uhpPolarPt_def, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

private lemma injOn_uhpPolarPt_local {r : ℝ} (hr : 0 < r) :
    Set.InjOn (uhpPolarPt r) (Set.Ioo 0 Real.pi) := fun x hx y hy heq ↦
  Real.strictAntiOn_cos.injOn ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩
    (mul_left_cancel₀ hr.ne' <| by
      simpa [uhpPolarPt_def, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re heq)

private lemma intervalIntegrable_neg_uhpConjLog_mul_sin_local (q : ℂ) (r : ℝ) :
    IntervalIntegrable
      (fun θ ↦ -uhpConjLog q (uhpPolarPt r θ) * Real.sin θ) volume 0 Real.pi := by
  have hc1 : IntervalIntegrable (fun θ ↦ Real.log ‖(r : ℂ) * Complex.exp (θ * Complex.I) - q‖)
      volume 0 (2 * Real.pi) := by
    simpa [CircleIntegrable, circleMap, mul_comm] using
      circleIntegrable_log_norm_sub_const (a := q) (c := (0 : ℂ)) r
  have hc2 : IntervalIntegrable
      (fun θ ↦ Real.log ‖(r : ℂ) * Complex.exp (θ * Complex.I) - starRingEnd ℂ q‖)
      volume 0 (2 * Real.pi) := by
    simpa [CircleIntegrable, circleMap, mul_comm] using
      circleIntegrable_log_norm_sub_const (a := starRingEnd ℂ q) (c := (0 : ℂ)) r
  have hsub : Set.uIcc 0 Real.pi ⊆ Set.uIcc 0 (2 * Real.pi) := Set.uIcc_subset_uIcc_left (by
    rw [uIcc_of_le Real.two_pi_pos.le]; exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩)
  have heq : (fun θ : ℝ ↦ -uhpConjLog q (uhpPolarPt r θ)) = fun θ : ℝ ↦
      Real.log ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - starRingEnd ℂ q‖ -
        Real.log ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - q‖ := by
    ext θ; simp [uhpConjLog_def, uhpPolarPt_def]
  exact (heq ▸ ((hc2.mono_set hsub).sub (hc1.mono_set hsub))).mul_continuousOn
    Real.continuous_sin.continuousOn

/-- For every radius `r ≥ 1`, `-log ‖uhpBlaschkeProd p (uhpPolarPt r θ)‖ * sin θ` is interval
integrable on `[0, π]`, and its semicircular arc average satisfies
`uhpArcAvg (fun z ↦ -Real.log ‖uhpBlaschkeProd p z‖) r ≤ 4 * ∑' k, (p k).im / (1 + ‖p k‖ ^ 2)`. -/
theorem uhpArcAvg_neg_log_norm_uhpBlaschkeProd_le {ι : Type*} {p : ι → ℂ} (hp : ∀ k, 0 < (p k).im)
    (hsum : Summable (fun k : ι ↦ (p k).im / (1 + ‖p k‖ ^ 2)))
    {r : ℝ} (hr : 1 ≤ r) :
    IntervalIntegrable (fun θ : ℝ ↦
      (-Real.log ‖uhpBlaschkeProd p (uhpPolarPt r θ)‖) * Real.sin θ) volume 0 Real.pi ∧
    uhpArcAvg (fun z : ℂ ↦ -Real.log ‖uhpBlaschkeProd p z‖) r ≤
      4 * ∑' k : ι, (p k).im / (1 + ‖p k‖ ^ 2) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hcount_ι : Countable ι := by
    have hsupp : Function.support (fun k : ι ↦ (p k).im / (1 + ‖p k‖ ^ 2)) = Set.univ := by
      ext k
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (div_pos (hp k) (by positivity)).ne'
    have hc := hsum.countable_support
    rw [hsupp] at hc
    exact Set.countable_univ_iff.mp hc
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 Real.pi)
  let H : ℝ → ℝ := fun θ ↦ (-Real.log ‖uhpBlaschkeProd p (uhpPolarPt r θ)‖) * Real.sin θ
  let g : ι → ℝ → ℝ := fun k θ ↦ (-uhpConjLog (p k) (uhpPolarPt r θ)) * Real.sin θ
  have hH_meas : AEStronglyMeasurable H μ := by
    have hcont_polar : Continuous (uhpPolarPt r) := by
      rw [show uhpPolarPt r = fun θ : ℝ ↦ (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) from
        funext (uhpPolarPt_def r)]
      exact continuous_const.mul (Complex.continuous_ofReal.mul continuous_const).cexp
    have hmaps : MapsTo (uhpPolarPt r) (Set.Ioo 0 Real.pi) UpperHalfPlane.upperHalfPlaneSet :=
      fun θ hθ ↦ uhpPolarPt_im_pos_local hr_pos hθ
    have hcont_B : ContinuousOn (fun θ ↦ uhpBlaschkeProd p (uhpPolarPt r θ))
        (Set.Ioo 0 Real.pi) :=
      (analyticOnNhd_uhpBlaschkeProd hp hsum).continuousOn.comp hcont_polar.continuousOn hmaps
    have hm_norm : AEStronglyMeasurable (fun θ ↦ ‖uhpBlaschkeProd p (uhpPolarPt r θ)‖)
        (volume.restrict (Set.Ioo 0 Real.pi)) :=
      hcont_B.norm.aestronglyMeasurable measurableSet_Ioo
    have hm_log : AEStronglyMeasurable
        (fun θ ↦ -Real.log ‖uhpBlaschkeProd p (uhpPolarPt r θ)‖)
        (volume.restrict (Set.Ioo 0 Real.pi)) :=
      (Real.measurable_log.comp_aemeasurable hm_norm.aemeasurable).aestronglyMeasurable.neg
    have hm_H := hm_log.mul Real.continuous_sin.aestronglyMeasurable
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hm_H
  have hg_meas : ∀ k : ι, AEMeasurable (fun θ ↦ ENNReal.ofReal (g k θ)) μ := fun k ↦ by
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
      (intervalIntegrable_neg_uhpConjLog_mul_sin_local (p k) r)
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      hi.aestronglyMeasurable.aemeasurable
  let bad : Set ℝ := (⋃ k : ι, Set.Ioo (0 : ℝ) Real.pi ∩ ((uhpPolarPt r) ⁻¹' {p k})) ∪ {Real.pi}
  have hbad_count : bad.Countable := by
    refine (Set.countable_iUnion fun k ↦ ?_).union (Set.countable_singleton _)
    exact Set.MapsTo.countable_of_injOn (f := uhpPolarPt r) (fun _ h ↦ h.2)
      ((injOn_uhpPolarPt_local hr_pos).mono Set.inter_subset_left) (Set.countable_singleton _)
  have hbad_m0 : μ bad = 0 :=
    le_bot_iff.mp ((Measure.restrict_le_self _).trans_eq (hbad_count.measure_zero _))
  have hgood : ∀ᵐ θ ∂μ, θ ∈ Set.Ioo 0 Real.pi ∧
      (∀ k : ι, uhpPolarPt r θ ≠ p k) ∧
      (∀ k : ι, 0 ≤ g k θ) ∧
      HasSum (fun k : ι ↦ g k θ) (H θ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      measure_eq_zero_iff_ae_notMem.mp hbad_m0] with θ hθ_ioc hθ_nbad
    have hθ_ne_pi : θ ≠ Real.pi := fun h ↦ hθ_nbad (Or.inr h)
    have hθ_oo : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ_ioc.1, lt_of_le_of_ne hθ_ioc.2 hθ_ne_pi⟩
    have hne_all : ∀ k : ι, uhpPolarPt r θ ≠ p k := fun k heq ↦
      hθ_nbad (Or.inl (Set.mem_iUnion.mpr ⟨k, hθ_oo, heq⟩))
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ_oo.1.le, hθ_oo.2.le⟩
    have hgk_nn : ∀ k : ι, 0 ≤ g k θ := fun k ↦ by
      have hz_im := uhpPolarPt_im_pos_local hr_pos hθ_oo
      have hsq : ‖uhpPolarPt r θ - starRingEnd ℂ (p k)‖ ^ 2 -
          ‖uhpPolarPt r θ - p k‖ ^ 2 = 4 * (uhpPolarPt r θ).im * (p k).im := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
        ring
      have hnorm_le : ‖uhpPolarPt r θ - p k‖ ≤ ‖uhpPolarPt r θ - starRingEnd ℂ (p k)‖ := by
        have h4pos : 0 < 4 * (uhpPolarPt r θ).im * (p k).im :=
          mul_pos (mul_pos (by norm_num) hz_im) (hp k)
        exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
      refine mul_nonneg ?_ hsin_nn
      rw [uhpConjLog_def, neg_sub, sub_nonneg]
      exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr (hne_all k))) hnorm_le
    have hhas := (neg_log_norm_uhpBlaschkeProd_hasSum hp hsum
      (uhpPolarPt_im_pos_local hr_pos hθ_oo) hne_all).mul_right (Real.sin θ)
    exact ⟨hθ_oo, hne_all, hgk_nn, hhas⟩
  have hH_ae_nn : ∀ᵐ θ ∂μ, 0 ≤ H θ := by
    filter_upwards [hgood] with θ ⟨_, _, hgk_nn, hhas⟩
    exact hhas.nonneg hgk_nn
  have hgk_bound : ∀ k : ι, -uhpArcAvg (uhpConjLog (p k)) r ≤
      4 * ((p k).im / (1 + ‖p k‖ ^ 2)) := fun k ↦ by
    have hpk_ne : p k ≠ 0 := fun h0 ↦ (hp k).ne' (by simp [h0])
    rw [uhpArcAvg_uhpConjLog hpk_ne hr_pos]
    by_cases hrp : r ≤ ‖p k‖
    · rw [ite_eq_left hrp,
        show -(-2 * (p k).im / ‖p k‖ ^ 2) = 2 * (p k).im / ‖p k‖ ^ 2 by ring]
      have hpk1 : 1 ≤ ‖p k‖ := hr.trans hrp
      have hden : 1 + ‖p k‖ ^ 2 ≤ 2 * ‖p k‖ ^ 2 := by nlinarith
      calc 2 * (p k).im / ‖p k‖ ^ 2
          = 4 * ((p k).im / (2 * ‖p k‖ ^ 2)) := by ring
        _ ≤ 4 * ((p k).im / (1 + ‖p k‖ ^ 2)) := by
            gcongr; exact (hp k).le
    · rw [ite_eq_right hrp, show -(-2 * (p k).im / r ^ 2) = 2 * (p k).im / r ^ 2 by ring]
      have hpr : ‖p k‖ ≤ r := (not_le.mp hrp).le
      have hden : 1 + ‖p k‖ ^ 2 ≤ 2 * r ^ 2 := by nlinarith [norm_nonneg (p k)]
      calc 2 * (p k).im / r ^ 2
          = 4 * ((p k).im / (2 * r ^ 2)) := by ring
        _ ≤ 4 * ((p k).im / (1 + ‖p k‖ ^ 2)) := by
            gcongr; exact (hp k).le
  have hlint_k : ∀ k : ι, ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal (g k θ) ≤
      ENNReal.ofReal ((Real.pi * r / 2) * (4 * ((p k).im / (1 + ‖p k‖ ^ 2)))) := fun k ↦ by
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp
      (intervalIntegrable_neg_uhpConjLog_mul_sin_local (p k) r)
    have hgk_ae_nn : ∀ᵐ θ ∂μ, 0 ≤ g k θ := by
      filter_upwards [hgood] with θ ⟨_, _, hgk_nn, _⟩
      exact hgk_nn k
    rw [← ofReal_integral_eq_lintegral_ofReal hi hgk_ae_nn,
      ← intervalIntegral.integral_of_le Real.pi_pos.le]
    have hint_eq : ∫ θ in (0 : ℝ)..Real.pi, g k θ =
        (Real.pi * r / 2) * (-uhpArcAvg (uhpConjLog (p k)) r) := by
      rw [uhpArcAvg_def]
      have hneg : ∫ θ in (0 : ℝ)..Real.pi, g k θ = -∫ θ in (0 : ℝ)..Real.pi,
          uhpConjLog (p k) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Real.sin θ := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [g]; rw [uhpPolarPt_def]; ring
      rw [hneg, mul_neg, ← mul_assoc]
      have hsc : (Real.pi * r / 2) * (2 / (Real.pi * r)) = 1 := by
        field_simp [Real.pi_pos.ne', hr_pos.ne']
      rw [hsc, one_mul]
    rw [hint_eq]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hgk_bound k) (by positivity))
  have hlint_H : ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal (H θ) ≤
      ENNReal.ofReal ((Real.pi * r / 2) * (4 * ∑' k : ι, (p k).im / (1 + ‖p k‖ ^ 2))) := by
    have hcongr : (fun θ ↦ ENNReal.ofReal (H θ)) =ᵐ[μ]
        fun θ ↦ ∑' k : ι, ENNReal.ofReal (g k θ) := by
      filter_upwards [hgood] with θ ⟨_, _, hgk_nn, hhas⟩
      have hof := ENNReal.ofReal_tsum_of_nonneg hgk_nn hhas.summable
      rw [hhas.tsum_eq] at hof
      exact hof
    calc ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal (H θ)
        = ∫⁻ θ in Set.Ioc 0 Real.pi, ∑' k : ι, ENNReal.ofReal (g k θ) := lintegral_congr_ae hcongr
      _ = ∑' k : ι, ∫⁻ θ in Set.Ioc 0 Real.pi, ENNReal.ofReal (g k θ) := lintegral_tsum hg_meas
      _ ≤ ∑' k : ι, ENNReal.ofReal ((Real.pi * r / 2) * (4 * ((p k).im / (1 + ‖p k‖ ^ 2)))) :=
          tsum_le_tsum hlint_k
      _ = ENNReal.ofReal (∑' k : ι, (Real.pi * r / 2) * (4 * ((p k).im / (1 + ‖p k‖ ^ 2)))) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun k ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity)
              (div_nonneg (hp k).le (by positivity))))
            ((hsum.mul_left 4).mul_left (Real.pi * r / 2))).symm
      _ = ENNReal.ofReal ((Real.pi * r / 2) * (4 * ∑' k : ι, (p k).im / (1 + ‖p k‖ ^ 2))) := by
          rw [tsum_mul_left, tsum_mul_left]
  have hH_intOn : IntegrableOn H (Set.Ioc 0 Real.pi) volume :=
    ⟨hH_meas, (hasFiniteIntegral_iff_ofReal hH_ae_nn).mpr (hlint_H.trans_lt ENNReal.ofReal_lt_top)⟩
  have hH_int : IntervalIntegrable H volume 0 Real.pi :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr hH_intOn
  have hH_le : ∫ θ in (0 : ℝ)..Real.pi, H θ ≤
      (Real.pi * r / 2) * (4 * ∑' k : ι, (p k).im / (1 + ‖p k‖ ^ 2)) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    rw [← ofReal_integral_eq_lintegral_ofReal hH_intOn hH_ae_nn] at hlint_H
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (tsum_nonneg fun k ↦ div_nonneg (hp k).le (by positivity))))).mp hlint_H
  refine ⟨hH_int, ?_⟩
  rw [uhpArcAvg_def]
  have heq_arc : ∫ θ in (0 : ℝ)..Real.pi,
        (-Real.log ‖uhpBlaschkeProd p ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) *
          Real.sin θ = ∫ θ in (0 : ℝ)..Real.pi, H θ :=
    intervalIntegral.integral_congr fun θ _ ↦ by simp only [H, uhpPolarPt_def]
  rw [heq_arc]
  calc (2 / (Real.pi * r)) * ∫ θ in (0 : ℝ)..Real.pi, H θ
      ≤ (2 / (Real.pi * r)) *
          ((Real.pi * r / 2) * (4 * ∑' k : ι, (p k).im / (1 + ‖p k‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hH_le (by positivity)
    _ = 4 * ∑' k : ι, (p k).im / (1 + ‖p k‖ ^ 2) := by
        field_simp [Real.pi_pos.ne', hr_pos.ne']

end UHPBlaschkeProduct

end ValueDistribution

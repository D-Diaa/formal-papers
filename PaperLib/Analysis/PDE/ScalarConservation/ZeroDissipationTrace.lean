/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ScalarConservationCauchy

import PaperLib.Analysis.PDE.KruzkovWellPosedness
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Zero-Dissipation Initial Trace Criterion for Scalar Conservation Laws

Establishes the zero-dissipation Dirac criterion for constant-trace kinetic transport limits of
one-dimensional scalar conservation laws: if a probability measure $\sigma$ supported on $[-B, B]$
with barycenter $u_0$ serves as the initial trace of a bounded measurable weak solution $\tilde u$
on $(0, \infty) \times \mathbb{R}$ satisfying all interior and boundary Kružkov entropy equalities
for a locally Lipschitz flux $f$, then $\sigma = \delta_{u_0}$, proved under standard Lean axioms.

## Main results

* `PaperLib.ScalarConservation.isDirac_of_zeroDissipation_constTrace`: zero-dissipation initial
  trace Dirac criterion for bounded weak and boundary Kružkov entropy equality solutions.

## References

* G.-Q. Chen and M. Rascle, *Initial layers and uniqueness of weak entropy solutions to hyperbolic
  conservation laws*, Arch. Ration. Mech. Anal. **153** (2000), no. 3, 205–220.
* E. Yu. Panov, *Existence of strong traces for generalized solutions of multidimensional scalar
  conservation laws*, J. Hyperbolic Differ. Equ. **2** (2005), no. 4, 885–908.
* B. Perthame, *Kinetic Formulation of Conservation Laws*, Oxford Lecture Series in Mathematics
  and Its Applications, Vol. 21, Oxford University Press, Oxford, 2002.
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 4th ed., Grundlehren der
  mathematischen Wissenschaften, Vol. 325, Springer-Verlag, Berlin, 2016.
-/

public section

noncomputable section

open Set Filter Topology MeasureTheory TauCeti.PDE ScalarConservation
open scoped ContDiff NNReal ENNReal

namespace PaperLib.ScalarConservation

section TraceHelpers

private abbrev posHalf : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)

private lemma contDiff_one_of_infty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ 1 g := hg.of_le (by simp)

private lemma deriv_snd_real {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun y ↦ φ (p.1, y)) p.2 = fderiv ℝ φ p (0, 1) :=
  ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 (by
    simpa using ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk
      (hasFDerivAt_id p.2)).hasDerivAt)).deriv

private lemma continuous_deriv_t {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
  have h1 := contDiff_one_of_infty hφ.contDiff
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) =
    fun p ↦ fderiv ℝ φ p (1, 0) from funext (deriv_fst_eq_fderiv h1)]; fun_prop

private lemma continuous_deriv_x {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
  have h1 := contDiff_one_of_infty hφ.contDiff
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) =
    fun p ↦ fderiv ℝ φ p (0, 1) from funext (deriv_snd_real h1)]; fun_prop

private lemma integrableOn_deriv_t {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) posHalf volume :=
  (integrable_deriv_t_smoothCompactTest hφ.isSmoothCompactTestOn_univ).integrableOn

private lemma integrableOn_deriv_x {φ : ℝ × ℝ → ℝ} (hφ : IsSpacetimeTest φ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) posHalf volume :=
  (integrable_deriv_x_smoothCompactTest hφ.isSmoothCompactTestOn_univ).integrableOn

private lemma integrableOn_bdd_mul {g ψ : ℝ × ℝ → ℝ} {C : ℝ}
    (hg_m : Measurable g) (hg_b : ∀ p, |g p| ≤ C) (hψ : IntegrableOn ψ posHalf volume) :
    IntegrableOn (fun p ↦ g p * ψ p) posHalf volume :=
  hψ.bdd_mul hg_m.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hg_b p)

private lemma exists_bound_continuousOn_Icc {f : ℝ → ℝ} (hf : Continuous f) (B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Icc (-B) B, |f y| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -B) (b :=
    B)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max M₀ 0, le_max_right _ _, fun y hy ↦ (Real.norm_eq_abs _ ▸ hM₀ y hy).trans
    (le_max_left _ _)⟩

end TraceHelpers

section ZeroDissipationDirac

private abbrev qPos (f : ℝ → ℝ) (k v : ℝ) : ℝ := if k < v then f v - f k else 0

private lemma measurable_qPos {f : ℝ → ℝ} (hf : Continuous f) (k : ℝ) : Measurable (qPos f k) :=
  Measurable.ite measurableSet_Ioi (hf.measurable.sub measurable_const) measurable_const

private lemma measurable_kruzkovFlux {f : ℝ → ℝ} (hf : Continuous f) (k : ℝ) :
    Measurable (kruzkovFlux f k) := by
  rw [show kruzkovFlux f k = fun v ↦ if k ≤ v then f v - f k else f k - f v from
    funext (kruzkovFlux_apply f k)]
  exact Measurable.ite measurableSet_Ici (hf.measurable.sub measurable_const)
    (measurable_const.sub hf.measurable)

private lemma posPart_add_eq (a : ℝ) : a + |a| = 2 * max a 0 := by
  rcases le_total a 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h]; ring
  · rw [abs_of_nonneg h, max_eq_left h]; ring

private lemma qPos_add_eq (f : ℝ → ℝ) (k v : ℝ) :
    (f v - f k) + kruzkovFlux f k v = 2 * qPos f k v := by
  rw [kruzkovFlux_apply]; dsimp only [qPos]
  split_ifs with h1 h2 h2
  · ring
  · simp [le_antisymm h1 (not_lt.mp h2)]
  · exact absurd h2.le h1
  · ring

private lemma zeroDissipation_posPart_eq
    {f : ℝ → ℝ} (hf_cont : Continuous f) {B : ℝ}
    {σ : Measure ℝ} [IsProbabilityMeasure σ] (hσ_supp : σ (Icc (-B) B)ᶜ = 0)
    {u₀_val : ℝ} (hu₀_bary : u₀_val = ∫ y : ℝ, y ∂σ)
    {u_tilde : ℝ → ℝ → ℝ} (hu_meas : Measurable (Function.uncurry u_tilde))
    (hu_bdd : ∀ t x, |u_tilde t x| ≤ B)
    (hweak : ∀ Φ : ℝ × ℝ → ℝ, IsSpacetimeTest Φ →
      (∫ p in posHalf,
        (u_tilde p.1 p.2 * deriv (fun s ↦ Φ (s, p.2)) p.1 +
          f (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
        u₀_val * ∫ x : ℝ, Φ (0, x) = 0)
    (hent_eq : ∀ (k : ℝ) (Φ : ℝ × ℝ → ℝ), IsSpacetimeTest Φ →
      (∫ p in posHalf,
        (|u_tilde p.1 p.2 - k| * deriv (fun s ↦ Φ (s, p.2)) p.1 +
          kruzkovFlux f k (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
        (∫ y : ℝ, |y - k| ∂σ) * ∫ x : ℝ, Φ (0, x) = 0)
    (k : ℝ) {Φ : ℝ × ℝ → ℝ} (hΦ : IsSpacetimeTest Φ) :
    (∫ p in posHalf,
      (max (u_tilde p.1 p.2 - k) 0 * deriv (fun s ↦ Φ (s, p.2)) p.1 +
        qPos f k (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
      (∫ y : ℝ, max (y - k) 0 ∂σ) * ∫ x : ℝ, Φ (0, x) = 0 := by
  obtain ⟨Mf, _, hMf⟩ := exists_bound_continuousOn_Icc hf_cont B
  have hdt := integrableOn_deriv_t hΦ; have hdx := integrableOn_deriv_x hΦ
  have h1 := integrableOn_bdd_mul (g := fun p : ℝ × ℝ ↦ u_tilde p.1 p.2) (C := B) hu_meas
    (fun p ↦ hu_bdd p.1 p.2) hdt
  have h2 := integrableOn_bdd_mul (g := fun p : ℝ × ℝ ↦ f (u_tilde p.1 p.2)) (C := Mf)
    (hf_cont.measurable.comp hu_meas) (fun p ↦ hMf _ (abs_le.mp (hu_bdd p.1 p.2))) hdx
  have h3 := integrableOn_bdd_mul (g := fun p : ℝ × ℝ ↦ |u_tilde p.1 p.2 - k|) (C := B + |k|)
    (continuous_abs.measurable.comp (hu_meas.sub measurable_const))
    (fun p ↦ by rw [abs_abs]; exact (abs_sub _ _).trans (add_le_add (hu_bdd p.1 p.2) le_rfl)) hdt
  have h4 := integrableOn_bdd_mul (g := fun p : ℝ × ℝ ↦ kruzkovFlux f k (u_tilde p.1 p.2))
    (C := Mf + |f k|) ((measurable_kruzkovFlux hf_cont k).comp hu_meas) (fun p ↦ by
      have hfv : |f (u_tilde p.1 p.2) - f k| ≤ Mf + |f k| :=
        (abs_sub _ _).trans (add_le_add (hMf _ (abs_le.mp (hu_bdd p.1 p.2))) le_rfl)
      rw [kruzkovFlux_apply]; split_ifs
      · exact hfv
      · rwa [abs_sub_comm]) hdx
  have h12 : IntegrableOn (fun p : ℝ × ℝ ↦ u_tilde p.1 p.2 * deriv (fun s ↦ Φ (s, p.2)) p.1 +
      f (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2) posHalf volume := h1.add h2
  have h34 : IntegrableOn (fun p : ℝ × ℝ ↦ |u_tilde p.1 p.2 - k| * deriv (fun s ↦ Φ (s, p.2)) p.1 +
      kruzkovFlux f k (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2) posHalf volume :=
    h3.add h4
  have h1234 : IntegrableOn (fun p : ℝ × ℝ ↦
      (u_tilde p.1 p.2 * deriv (fun s ↦ Φ (s, p.2)) p.1 +
        f (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2) +
      (|u_tilde p.1 p.2 - k| * deriv (fun s ↦ Φ (s, p.2)) p.1 +
        kruzkovFlux f k (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) posHalf volume :=
    h12.add h34
  have h1234t : IntegrableOn (fun p : ℝ × ℝ ↦
      ((u_tilde p.1 p.2 * deriv (fun s ↦ Φ (s, p.2)) p.1 +
        f (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2) +
      (|u_tilde p.1 p.2 - k| * deriv (fun s ↦ Φ (s, p.2)) p.1 +
        kruzkovFlux f k (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
      (-k) * deriv (fun s ↦ Φ (s, p.2)) p.1) posHalf volume :=
    h1234.add (hdt.const_mul (-k))
  have hσ_id : Integrable (fun y : ℝ ↦ y) σ :=
    Integrable.of_mem_Icc (-B) B aemeasurable_id (ae_iff.mpr hσ_supp)
  have hsum_st :
      (∫ p in posHalf, (u_tilde p.1 p.2 * deriv (fun s ↦ Φ (s, p.2)) p.1 +
        f (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
      (∫ p in posHalf, (|u_tilde p.1 p.2 - k| * deriv (fun s ↦ Φ (s, p.2)) p.1 +
        kruzkovFlux f k (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
      (∫ p in posHalf, (-k) * deriv (fun s ↦ Φ (s, p.2)) p.1) +
      (∫ p in posHalf, (-f k) * deriv (fun y ↦ Φ (p.1, y)) p.2) =
      2 * ∫ p in posHalf, (max (u_tilde p.1 p.2 - k) 0 * deriv (fun s ↦ Φ (s, p.2)) p.1 +
        qPos f k (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2) := by
    have ha1 := integral_add h12 h34
    have ha2 := integral_add h1234 (hdt.const_mul (-k))
    have ha3 := integral_add h1234t (hdx.const_mul (-f k))
    rw [← ha1, ← ha2, ← ha3, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
    linarith [congrArg (· * deriv (fun s ↦ Φ (s, p.2)) p.1) (posPart_add_eq (u_tilde p.1 p.2 - k)),
      congrArg (· * deriv (fun y ↦ Φ (p.1, y)) p.2) (qPos_add_eq f k (u_tilde p.1 p.2))]
  have hshift_t : ∫ p in posHalf, (-k) * deriv (fun s ↦ Φ (s, p.2)) p.1 =
      k * ∫ x : ℝ, Φ (0, x) := by rw [integral_const_mul, hΦ.setIntegral_deriv_t]; ring
  have hshift_x : ∫ p in posHalf, (-f k) * deriv (fun y ↦ Φ (p.1, y)) p.2 = 0 := by
    rw [integral_const_mul, hΦ.setIntegral_deriv_x, mul_zero]
  have hσ_eq : u₀_val + (∫ y : ℝ, |y - k| ∂σ) - k = 2 * ∫ y : ℝ, max (y - k) 0 ∂σ := by
    have hsub : (∫ y : ℝ, y ∂σ) - k = ∫ y : ℝ, (y - k) ∂σ := by
      have hs := integral_sub hσ_id (integrable_const k)
      rw [hs, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        one_mul]
    have hadd : ∫ y : ℝ, ((y - k) + |y - k|) ∂σ =
        (∫ y : ℝ, (y - k) ∂σ) + ∫ y : ℝ, |y - k| ∂σ :=
      integral_add (hσ_id.sub (integrable_const k)) (hσ_id.sub (integrable_const k)).abs
    rw [hu₀_bary, show (∫ y : ℝ, y ∂σ) + (∫ y : ℝ, |y - k| ∂σ) - k =
      ((∫ y : ℝ, y ∂σ) - k) + ∫ y : ℝ, |y - k| ∂σ by ring, hsub, ← hadd, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [← posPart_add_eq (y - k)])
  have hσ_mul := congrArg (· * ∫ x : ℝ, Φ (0, x)) hσ_eq
  rw [hshift_t, hshift_x, add_zero] at hsum_st
  linarith [hweak Φ hΦ, hent_eq k Φ hΦ, hσ_mul]

private lemma abs_diffQuot_posPart_le_one (v lam : ℝ) {h : ℝ} (hh : 0 < h) :
    |(max (v - lam) 0 - max (v - (lam + h)) 0) / h| ≤ 1 := by
  have h0 : 0 ≤ (max (v - lam) 0 - max (v - (lam + h)) 0) / h :=
    div_nonneg (sub_nonneg.mpr (max_le_max (by linarith) le_rfl)) hh.le
  rw [abs_of_nonneg h0, div_le_one hh]
  rcases le_total (v - (lam + h)) 0 with hle | hge
  · rw [max_eq_right hle, sub_zero]; exact max_le (by linarith) hh.le
  · rw [max_eq_left hge]; exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))

private lemma tendsto_diffQuot_posPart (v lam : ℝ) :
    Tendsto (fun m : ℕ ↦
      (max (v - lam) 0 - max (v - (lam + 1 / ((m : ℝ) + 2))) 0) / (1 / ((m : ℝ) + 2)))
      atTop (𝓝 (if lam < v then (1 : ℝ) else 0)) := by
  by_cases hv : lam < v
  · simp only [hv, ↓reduceIte]
    have ht0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.mp ht0).2 (v - lam) (sub_pos.mpr hv)] with m hm
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    rw [max_eq_left (sub_nonneg.mpr hv.le),
      max_eq_left (sub_nonneg.mpr (by linarith : lam + 1 / ((m : ℝ) + 2) ≤ v))]
    field_simp; ring
  · simp only [hv, ↓reduceIte]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ ?_)
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    dsimp only; rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hv)),
      max_eq_right (sub_nonpos.mpr (by linarith [not_lt.mp hv])), sub_self, zero_div]

private lemma abs_diffQuot_qPos_le {f : ℝ → ℝ} {B : ℝ} {K : ℝ≥0}
    (hfK : LipschitzOnWith K f (Icc (-B - 2) (B + 2)))
    {lam v h : ℝ} (hlam : lam ∈ Ioo (-B - 1) (B + 1)) (hv : |v| ≤ B) (hh0 : 0 < h) (hh1 : h < 1) :
    |(qPos f lam v - qPos f (lam + h) v) / h| ≤ (K : ℝ) := by
  have hlam_m : lam ∈ Icc (-B - 2) (B + 2) := ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
  have hlamh_m : lam + h ∈ Icc (-B - 2) (B + 2) := ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
  have hv_m : v ∈ Icc (-B - 2) (B + 2) :=
    ⟨by linarith [(abs_le.mp hv).1], by linarith [(abs_le.mp hv).2]⟩
  dsimp only [qPos]; by_cases h1 : lam < v
  · by_cases h2 : lam + h < v
    · simp only [h1, h2, ↓reduceIte]
      have hlip := hfK.dist_le_mul (lam + h) hlamh_m lam hlam_m
      rw [Real.dist_eq, Real.dist_eq, show lam + h - lam = h by ring, abs_of_pos hh0] at hlip
      rwa [show (f v - f lam - (f v - f (lam + h))) / h = (f (lam + h) - f lam) / h by ring,
        abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    · simp only [h1, h2, ↓reduceIte, sub_zero, abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
      have hlip := hfK.dist_le_mul v hv_m lam hlam_m
      rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr h1)] at hlip
      exact hlip.trans (mul_le_mul_of_nonneg_left (by linarith [not_lt.mp h2]) K.coe_nonneg)
  · have h2 : ¬(lam + h < v) := fun hlt ↦ h1 (by linarith)
    simp only [h1, h2, ↓reduceIte, sub_zero, zero_div, abs_zero]; exact K.coe_nonneg

private lemma tendsto_diffQuot_qPos {f : ℝ → ℝ} {lam : ℝ} (hf_diff : DifferentiableAt ℝ f lam)
    {v : ℝ} (hne : v ≠ lam) :
    Tendsto (fun m : ℕ ↦
      (qPos f lam v - qPos f (lam + 1 / ((m : ℝ) + 2)) v) / (1 / ((m : ℝ) + 2)))
      atTop (𝓝 ((if lam < v then (1 : ℝ) else 0) * deriv f lam)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [not_lt.mpr hlt.le, ↓reduceIte, zero_mul]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ ?_)
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    dsimp only [qPos]
    simp only [not_lt.mpr hlt.le, not_lt.mpr (by linarith : v ≤ lam + 1 / ((m : ℝ) + 2)),
      ↓reduceIte, sub_zero, zero_div]
  · simp only [hgt, ↓reduceIte, one_mul]
    have ht0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have harg : Tendsto (fun m : ℕ ↦ lam + 1 / ((m : ℝ) + 2)) atTop (𝓝[≠] lam) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.add ht0,
        Eventually.of_forall fun m ↦ ne_of_gt (lt_add_of_pos_right lam (by positivity))⟩
    refine ((hasDerivAt_iff_tendsto_slope.mp hf_diff.hasDerivAt).comp harg).congr' ?_
    filter_upwards [(tendsto_order.mp ht0).2 (v - lam) (sub_pos.mpr hgt)] with m hm
    dsimp only [qPos, Function.comp_apply]
    simp only [slope_def_field, hgt, (by linarith : lam + 1 / ((m : ℝ) + 2) < v), ↓reduceIte]
    ring

private lemma zeroDissipation_kinetic_slice
    {f : ℝ → ℝ} (hf_cont : Continuous f) {B : ℝ} (hB : 0 ≤ B) {K : ℝ≥0}
    (hfK : LipschitzOnWith K f (Icc (-B - 2) (B + 2)))
    {σ : Measure ℝ} [IsProbabilityMeasure σ] (hσ_supp : σ (Icc (-B) B)ᶜ = 0)
    {u₀_val : ℝ} (hu₀_bary : u₀_val = ∫ y : ℝ, y ∂σ)
    {u_tilde : ℝ → ℝ → ℝ} (hu_meas : Measurable (Function.uncurry u_tilde))
    (hu_bdd : ∀ t x, |u_tilde t x| ≤ B)
    (hweak : ∀ Φ : ℝ × ℝ → ℝ, IsSpacetimeTest Φ →
      (∫ p in posHalf,
        (u_tilde p.1 p.2 * deriv (fun s ↦ Φ (s, p.2)) p.1 +
          f (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
        u₀_val * ∫ x : ℝ, Φ (0, x) = 0)
    (hent_eq : ∀ (k : ℝ) (Φ : ℝ × ℝ → ℝ), IsSpacetimeTest Φ →
      (∫ p in posHalf,
        (|u_tilde p.1 p.2 - k| * deriv (fun s ↦ Φ (s, p.2)) p.1 +
          kruzkovFlux f k (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
        (∫ y : ℝ, |y - k| ∂σ) * ∫ x : ℝ, Φ (0, x) = 0)
    {lam : ℝ} (hlam : lam ∈ Ioo (-B - 1) (B + 1)) (hf_diff : DifferentiableAt ℝ f lam)
    (hnull : (volume.restrict posHalf) {p : ℝ × ℝ | u_tilde p.1 p.2 = lam} = 0)
    {Φ : ℝ × ℝ → ℝ} (hΦ : IsSpacetimeTest Φ) :
    (∫ p in posHalf,
      ((if lam < u_tilde p.1 p.2 then (1 : ℝ) else 0) * deriv (fun s ↦ Φ (s, p.2)) p.1 +
        (deriv f lam * (if lam < u_tilde p.1 p.2 then (1 : ℝ) else 0)) *
          deriv (fun y ↦ Φ (p.1, y)) p.2)) +
      (σ (Ioi lam)).toReal * ∫ x : ℝ, Φ (0, x) = 0 := by
  let h (m : ℕ) : ℝ := 1 / ((m : ℝ) + 2)
  have hh_pos : ∀ m, 0 < h m := fun m ↦ by dsimp only [h]; positivity
  have hh_lt1 : ∀ m, h m < 1 := fun m ↦ by
    dsimp only [h]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
  let w : ℝ → ℝ := fun v ↦ if lam < v then 1 else 0
  have hdt := integrableOn_deriv_t hΦ; have hdx := integrableOn_deriv_x hΦ
  have hae_ne : ∀ᵐ p ∂volume.restrict posHalf, u_tilde p.1 p.2 ≠ lam :=
    ae_iff.mpr (by simpa [ne_eq, not_not] using hnull)
  obtain ⟨Mf, _, hMf⟩ := exists_bound_continuousOn_Icc hf_cont B
  have hint_pos : ∀ k : ℝ, IntegrableOn (fun p : ℝ × ℝ ↦
      max (u_tilde p.1 p.2 - k) 0 * deriv (fun s ↦ Φ (s, p.2)) p.1 +
        qPos f k (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2) posHalf volume := fun k ↦
    (integrableOn_bdd_mul (g := fun p : ℝ × ℝ ↦ max (u_tilde p.1 p.2 - k) 0) (C := B + |k|)
      ((hu_meas.sub measurable_const).sup measurable_const)
      (fun p ↦ by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans ((abs_sub (u_tilde p.1 p.2) k).trans
          (add_le_add (hu_bdd p.1 p.2) le_rfl))) (by positivity))
      hdt).add
      (integrableOn_bdd_mul (g := fun p : ℝ × ℝ ↦ qPos f k (u_tilde p.1 p.2)) (C := Mf + |f k|)
        ((measurable_qPos hf_cont k).comp hu_meas) (fun p ↦ by
          dsimp only [qPos]; split_ifs
          · exact (abs_sub _ _).trans (add_le_add (hMf _ (abs_le.mp (hu_bdd p.1 p.2))) le_rfl)
          · rw [abs_zero]; positivity) hdx)
  have hσ_int : ∀ k : ℝ, Integrable (fun y : ℝ ↦ max (y - k) 0) σ := fun k ↦
    ((Integrable.of_mem_Icc (-B) B aemeasurable_id (ae_iff.mpr hσ_supp)).sub
      (integrable_const k)).sup (integrable_const 0)
  have hdiff_eq : ∀ m : ℕ,
      (∫ p in posHalf,
        (((max (u_tilde p.1 p.2 - lam) 0 - max (u_tilde p.1 p.2 - (lam + h m)) 0) / h m) *
          deriv (fun s ↦ Φ (s, p.2)) p.1 +
          ((qPos f lam (u_tilde p.1 p.2) - qPos f (lam + h m) (u_tilde p.1 p.2)) / h m) *
          deriv (fun y ↦ Φ (p.1, y)) p.2)) +
      (∫ y : ℝ, (max (y - lam) 0 - max (y - (lam + h m)) 0) / h m ∂σ) *
        ∫ x : ℝ, Φ (0, x) = 0 := fun m ↦ by
    have he1 := zeroDissipation_posPart_eq hf_cont hσ_supp hu₀_bary hu_meas hu_bdd
      hweak hent_eq lam hΦ
    have he2 := zeroDissipation_posPart_eq hf_cont hσ_supp hu₀_bary hu_meas hu_bdd
      hweak hent_eq (lam + h m) hΦ
    have hsub1 : (∫ p in posHalf,
        (((max (u_tilde p.1 p.2 - lam) 0 - max (u_tilde p.1 p.2 - (lam + h m)) 0) / h m) *
          deriv (fun s ↦ Φ (s, p.2)) p.1 +
          ((qPos f lam (u_tilde p.1 p.2) - qPos f (lam + h m) (u_tilde p.1 p.2)) / h m) *
          deriv (fun y ↦ Φ (p.1, y)) p.2)) = (h m)⁻¹ *
        ((∫ p in posHalf, (max (u_tilde p.1 p.2 - lam) 0 * deriv (fun s ↦ Φ (s, p.2)) p.1 +
            qPos f lam (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) -
          (∫ p in posHalf, (max (u_tilde p.1 p.2 - (lam + h m)) 0 * deriv (fun s ↦ Φ (s, p.2)) p.1 +
            qPos f (lam + h m) (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2))) := by
      rw [← integral_sub (hint_pos lam) (hint_pos (lam + h m)), ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only; ring
    have hsub2 : (∫ y : ℝ, (max (y - lam) 0 - max (y - (lam + h m)) 0) / h m ∂σ) =
        (h m)⁻¹ * ((∫ y : ℝ, max (y - lam) 0 ∂σ) - (∫ y : ℝ, max (y - (lam + h m)) 0 ∂σ)) := by
      rw [← integral_sub (hσ_int lam) (hσ_int (lam + h m)), ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only; ring
    rw [hsub1, hsub2]
    have hmul : (h m)⁻¹ * (((∫ p in posHalf, (max (u_tilde p.1 p.2 - lam) 0 *
          deriv (fun s ↦ Φ (s, p.2)) p.1 +
            qPos f lam (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
          (∫ y : ℝ, max (y - lam) 0 ∂σ) * ∫ x : ℝ, Φ (0, x)) -
        ((∫ p in posHalf, (max (u_tilde p.1 p.2 - (lam + h m)) 0 * deriv (fun s ↦ Φ (s, p.2)) p.1 +
            qPos f (lam + h m) (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
          (∫ y : ℝ, max (y - (lam + h m)) 0 ∂σ) * ∫ x : ℝ, Φ (0, x))) = 0 := by
      rw [he1, he2, sub_self, mul_zero]
    linarith
  have hlim_st : Tendsto (fun m : ℕ ↦ ∫ p in posHalf,
      (((max (u_tilde p.1 p.2 - lam) 0 - max (u_tilde p.1 p.2 - (lam + h m)) 0) / h m) *
        deriv (fun s ↦ Φ (s, p.2)) p.1 +
        ((qPos f lam (u_tilde p.1 p.2) - qPos f (lam + h m) (u_tilde p.1 p.2)) / h m) *
        deriv (fun y ↦ Φ (p.1, y)) p.2)) atTop
      (𝓝 (∫ p in posHalf, (w (u_tilde p.1 p.2) * deriv (fun s ↦ Φ (s, p.2)) p.1 +
        (deriv f lam * w (u_tilde p.1 p.2)) * deriv (fun y ↦ Φ (p.1, y)) p.2))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p ↦ |deriv (fun s ↦ Φ (s, p.2)) p.1| + (K : ℝ) * |deriv (fun y ↦ Φ (p.1, y)) p.2|)
      (fun m ↦ ((((((hu_meas.sub measurable_const).sup measurable_const).sub
        ((hu_meas.sub measurable_const).sup measurable_const)).div_const _).mul
        (continuous_deriv_t hΦ).measurable).add
        (((((measurable_qPos hf_cont lam).comp hu_meas).sub
        ((measurable_qPos hf_cont (lam + h m)).comp hu_meas)).div_const _).mul
        (continuous_deriv_x hΦ).measurable)).aestronglyMeasurable)
      (hdt.abs.add (hdx.abs.const_mul (K : ℝ))) (fun m ↦ Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _)
            (abs_diffQuot_posPart_le_one _ _ (hh_pos m))
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right
            (abs_diffQuot_qPos_le hfK hlam (hu_bdd p.1 p.2) (hh_pos m) (hh_lt1 m)) (abs_nonneg _))
      ?_
    filter_upwards [hae_ne] with p hp
    have ht1 := (tendsto_diffQuot_posPart (u_tilde p.1 p.2) lam).mul_const
      (deriv (fun s ↦ Φ (s, p.2)) p.1)
    have ht2 := (tendsto_diffQuot_qPos hf_diff hp).mul_const (deriv (fun y ↦ Φ (p.1, y)) p.2)
    simpa only [w, mul_comm (w _) (deriv f lam)] using ht1.add ht2
  have hlim_init : Tendsto (fun m : ℕ ↦
      ∫ y : ℝ, (max (y - lam) 0 - max (y - (lam + h m)) 0) / h m ∂σ) atTop
      (𝓝 (σ (Ioi lam)).toReal) := by
    have hlim_ind : Tendsto (fun m : ℕ ↦
        ∫ y : ℝ, (max (y - lam) 0 - max (y - (lam + h m)) 0) / h m ∂σ) atTop
        (𝓝 (∫ y : ℝ, (Ioi lam).indicator (1 : ℝ → ℝ) y ∂σ)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun m ↦ ((((measurable_id.sub measurable_const).sup measurable_const).sub
          ((measurable_id.sub measurable_const).sup measurable_const)).div_const
          _).aestronglyMeasurable) (integrable_const 1)
        (fun m ↦ Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs]; exact abs_diffQuot_posPart_le_one y lam (hh_pos m))
        (Filter.Eventually.of_forall fun y ↦ by
          simpa only [indicator, mem_Ioi, Pi.one_apply] using tendsto_diffQuot_posPart y lam)
    rwa [integral_indicator_one measurableSet_Ioi, Measure.real] at hlim_ind
  have ht0 : Tendsto (fun m : ℕ ↦ (∫ p in posHalf,
      (((max (u_tilde p.1 p.2 - lam) 0 - max (u_tilde p.1 p.2 - (lam + h m)) 0) / h m) *
        deriv (fun s ↦ Φ (s, p.2)) p.1 +
        ((qPos f lam (u_tilde p.1 p.2) - qPos f (lam + h m) (u_tilde p.1 p.2)) / h m) *
        deriv (fun y ↦ Φ (p.1, y)) p.2)) +
      (∫ y : ℝ, (max (y - lam) 0 - max (y - (lam + h m)) 0) / h m ∂σ) * ∫ x : ℝ, Φ (0, x))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ (hdiff_eq m).symm)
  exact tendsto_nhds_unique (hlim_st.add (hlim_init.mul_const (∫ x : ℝ, Φ (0, x)))) ht0

private lemma shear_isSpacetimeTest {Ψ : ℝ × ℝ → ℝ} (hΨ : IsSpacetimeTest Ψ) (c : ℝ) :
    IsSpacetimeTest (fun p : ℝ × ℝ ↦ Ψ (p.1, p.2 - c * p.1)) := by
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p ↦ (p.1, p.2 - c * p.1), invFun := fun q ↦ (q.1, q.2 + c * q.1)
      left_inv := fun p ↦ by ext <;> simp, right_inv := fun q ↦ by ext <;> simp
      continuous_toFun :=
        continuous_fst.prodMk (continuous_snd.sub (continuous_const.mul continuous_fst))
      continuous_invFun :=
        continuous_fst.prodMk (continuous_snd.add (continuous_const.mul continuous_fst)) }
  exact isSpacetimeTest_iff.mpr ⟨hΨ.contDiff.comp (contDiff_fst.prodMk
    (contDiff_snd.sub (contDiff_const.mul contDiff_fst))),
    HasCompactSupport.of_support_subset_isCompact
      (hΨ.hasCompactSupport.isCompact.image e.symm.continuous)
      fun p hp ↦ ⟨e p, subset_tsupport Ψ hp, e.left_inv p⟩⟩

private lemma shear_deriv_combo {Ψ : ℝ × ℝ → ℝ} (hΨ : IsSpacetimeTest Ψ) (c : ℝ) (p : ℝ × ℝ) :
    deriv (fun s ↦ Ψ (s, p.2 - c * s)) p.1 + c * deriv (fun y ↦ Ψ (p.1, y - c * p.1)) p.2 =
      deriv (fun s ↦ Ψ (s, p.2 - c * p.1)) p.1 := by
  have h1 := contDiff_one_of_infty hΨ.contDiff
  have hdΨ := (h1.differentiable one_ne_zero (p.1, p.2 - c * p.1)).hasFDerivAt
  have harg1 : HasDerivAt (fun s : ℝ ↦ (s, p.2 - c * s)) ((1 : ℝ), (-c : ℝ)) p.1 := by
    simpa using ((hasDerivAt_id p.1).hasFDerivAt.prodMk
      ((hasDerivAt_const p.1 p.2).sub ((hasDerivAt_id p.1).const_mul c)).hasFDerivAt).hasDerivAt
  have harg2 : HasDerivAt (fun y : ℝ ↦ (p.1, y - c * p.1)) ((0 : ℝ), (1 : ℝ)) p.2 := by
    simpa using ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk
      ((hasDerivAt_id p.2).sub (hasDerivAt_const p.2 (c * p.1))).hasFDerivAt).hasDerivAt
  have hvec : ((1 : ℝ), (-c : ℝ)) + c • ((0 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
  have hd1 : deriv (fun s ↦ Ψ (s, p.2 - c * s)) p.1 = fderiv ℝ Ψ (p.1, p.2 - c * p.1) (1, -c) :=
    (hdΨ.comp_hasDerivAt p.1 harg1).deriv
  have hd2 : deriv (fun y ↦ Ψ (p.1, y - c * p.1)) p.2 = fderiv ℝ Ψ (p.1, p.2 - c * p.1) (0, 1) :=
    (hdΨ.comp_hasDerivAt p.2 harg2).deriv
  have hs : c * fderiv ℝ Ψ (p.1, p.2 - c * p.1) (0, 1) =
      fderiv ℝ Ψ (p.1, p.2 - c * p.1) (c • (0, 1)) := by rw [map_smul, smul_eq_mul]
  rw [hd1, hd2, hs, ← (fderiv ℝ Ψ (p.1, p.2 - c * p.1)).map_add, hvec, ← deriv_fst_eq_fderiv h1]

private lemma theta_mem_zero_one_of_kinetic_slice
    {u_tilde : ℝ → ℝ → ℝ} (hu_meas : Measurable (Function.uncurry u_tilde)) (lam c θ : ℝ)
    (hslice : ∀ Φ : ℝ × ℝ → ℝ, IsSpacetimeTest Φ →
      (∫ p in posHalf,
        ((if lam < u_tilde p.1 p.2 then (1 : ℝ) else 0) * deriv (fun s ↦ Φ (s, p.2)) p.1 +
          (c * (if lam < u_tilde p.1 p.2 then (1 : ℝ) else 0)) *
            deriv (fun y ↦ Φ (p.1, y)) p.2)) +
        θ * ∫ x : ℝ, Φ (0, x) = 0) :
    θ = 0 ∨ θ = 1 := by
  let w : ℝ → ℝ → ℝ := fun t x ↦ if lam < u_tilde t x then 1 else 0
  let W : ℝ → ℝ → ℝ := fun t y ↦ w t (y + c * t)
  have hw_meas : Measurable (fun p : ℝ × ℝ ↦ w p.1 p.2) :=
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const).comp hu_meas
  have hW_meas : Measurable (fun q : ℝ × ℝ ↦ W q.1 q.2) :=
    hw_meas.comp (continuous_fst.prodMk (continuous_snd.add
      (continuous_const.mul continuous_fst))).measurable
  have hw_bdd : ∀ t x, |w t x| ≤ 1 := fun t x ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hW_bdd : ∀ t y, |W t y| ≤ 1 := fun t y ↦ hw_bdd t (y + c * t)
  have hW_weak : IsWeakCauchySolution (fun _ ↦ 0) (fun _ ↦ θ) W := by
    refine isWeakCauchySolution_iff.mpr ⟨memLp_top_of_bound hW_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hW_bdd q.1 q.2),
      locallyIntegrable_const θ, (locallyIntegrable_const 0).locallyIntegrableOn posHalf,
      fun Ψ hΨ ↦ ?_⟩
    let Φ : ℝ × ℝ → ℝ := fun p ↦ Ψ (p.1, p.2 - c * p.1)
    have hΦ := shear_isSpacetimeTest hΨ c
    have hW_int := integrableOn_bdd_mul hW_meas (fun q ↦ hW_bdd q.1 q.2) (integrableOn_deriv_t hΨ)
    have hw_int : IntegrableOn (fun p : ℝ × ℝ ↦
        w p.1 p.2 * (deriv (fun s ↦ Φ (s, p.2)) p.1 + c * deriv (fun y ↦ Φ (p.1, y)) p.2))
        posHalf volume :=
      ((integrableOn_bdd_mul hw_meas (fun p ↦ hw_bdd p.1 p.2) (integrableOn_deriv_t hΦ)).add
        ((integrableOn_bdd_mul hw_meas (fun p ↦ hw_bdd p.1 p.2) (integrableOn_deriv_x hΦ)).const_mul
          c)).congr_fun (fun p _ ↦ by dsimp only [Pi.add_apply]; ring)
        (measurableSet_Ioi.prod MeasurableSet.univ)
    have hshear_eq : ∫ q in posHalf, (W q.1 q.2 * deriv (fun s ↦ Ψ (s, q.2)) q.1 +
          (0 : ℝ) * deriv (fun y ↦ Ψ (q.1, y)) q.2) =
        ∫ p in posHalf, (w p.1 p.2 * deriv (fun s ↦ Φ (s, p.2)) p.1 +
          (c * w p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2) := by
      simp only [zero_mul, add_zero]
      have h_it := setIntegral_Ioi_prod_univ_eq_iterated_tx hw_int
      dsimp only at h_it
      rw [setIntegral_Ioi_prod_univ_eq_iterated_tx hW_int]
      have hinner : ∀ t : ℝ, ∫ y : ℝ, W t y * deriv (fun s ↦ Ψ (s, y)) t =
          ∫ x : ℝ, w t x * (deriv (fun s ↦ Φ (s, x)) t + c * deriv (fun y ↦ Φ (t, y)) x) :=
        fun t ↦ by
        rw [← integral_add_right_eq_self (fun x ↦ w t x *
            (deriv (fun s ↦ Φ (s, x)) t + c * deriv (fun y ↦ Φ (t, y)) x)) (c * t)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only [W, Φ]; rw [shear_deriv_combo hΨ c (t, y + c * t)]; simp [add_sub_cancel_right]
      rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hinner t, ← h_it]
      exact setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun p _ ↦ by ring
    have hinit : ∫ x : ℝ, θ * Ψ (0, x) = θ * ∫ x : ℝ, Φ (0, x) := by
      rw [integral_const_mul]; congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [Φ])
    rw [hshear_eq, hinit]; exact hslice Φ hΦ
  have hθ_top : MemLp (fun _ : ℝ ↦ θ) ∞ volume := memLp_top_const θ
  have h0_lip : LocallyLipschitz (fun _ : ℝ ↦ (0 : ℝ)) := fun _ ↦
    ⟨0, univ, Filter.univ_mem, fun _ _ _ _ ↦ by simp⟩
  have hae := boundaryEntropy_uniqueness_ae h0_lip hθ_top
    (isBoundaryEntropySolution_of_isWeakCauchySolution_zeroFlux (c :=
      0) (fun _ ↦ rfl) hθ_top hW_weak)
    (isBoundaryEntropySolution_const (fun _ ↦ 0) θ)
  let S : Set (ℝ × ℝ) := Ioc (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hS_pos : 0 < (volume.restrict posHalf) S := by
    rw [Measure.restrict_apply' (measurableSet_Ioi.prod MeasurableSet.univ),
      inter_eq_self_of_subset_left (Set.prod_mono Ioc_subset_Ioi_self (subset_univ _)),
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]; norm_num
  have hne_null : ¬ (S ⊆ {q : ℝ × ℝ | Function.uncurry W q ≠ θ}) := fun hsub ↦
    hS_pos.not_ge ((measure_mono hsub).trans_eq (ae_iff.mp hae))
  obtain ⟨q, _, hq⟩ := not_subset.mp hne_null
  have hq_eq : W q.1 q.2 = θ := by simpa [Function.uncurry] using hq
  dsimp only [W, w] at hq_eq; split_ifs at hq_eq
  · exact Or.inr hq_eq.symm
  · exact Or.inl hq_eq.symm

private lemma dirac_of_antitone_zero_one {B u₀_val : ℝ} {σ : Measure ℝ} [IsProbabilityMeasure σ]
    (hσ_supp : σ (Icc (-B) B)ᶜ = 0) (hu₀_bary : u₀_val = ∫ y : ℝ, y ∂σ)
    (hae_zero_one : ∀ᵐ lam ∂volume.restrict (Ioo (-B - 1) (B + 1)),
      (σ (Ioi lam)).toReal = 0 ∨ (σ (Ioi lam)).toReal = 1) :
    σ = Measure.dirac u₀_val := by
  let S : Set ℝ := {lam : ℝ | (σ (Ioi lam)).toReal = 1}
  have hlt_negB : ∀ lam < -B, lam ∈ S := fun lam hlam ↦ by
    have hsub : Iic lam ⊆ (Icc (-B) B)ᶜ := fun y (hy : y ≤ lam) (hm : y ∈ Icc (-B) B) ↦
      by linarith [hy, hm.1, hlam]
    have h0 : σ (Ioi lam)ᶜ = 0 := by rw [compl_Ioi]; exact measure_mono_null hsub hσ_supp
    have h1 : σ (Ioi lam) = 1 := by
      have hadd := measure_add_measure_compl (s := Ioi lam) measurableSet_Ioi (μ := σ)
      rwa [h0, add_zero, measure_univ] at hadd
    simp [S, h1]
  have hge_B : ∀ lam ≥ B, (σ (Ioi lam)).toReal = 0 := fun lam hlam ↦ by
    have hsub : Ioi lam ⊆ (Icc (-B) B)ᶜ := fun y (hy : lam < y) (hm : y ∈ Icc (-B) B) ↦
      by linarith [hy, hm.2, hlam]
    rw [measure_mono_null hsub hσ_supp, ENNReal.toReal_zero]
  have hS_ne : S.Nonempty := ⟨-B - 1 / 2, hlt_negB _ (by linarith)⟩
  have hS_bdd : BddAbove S := ⟨B, fun lam hlam ↦ by
    by_contra hgt; have := hge_B lam (not_le.mp hgt).le; simp_all [S]⟩
  let c : ℝ := sSup S
  have hc_ge : -B ≤ c := le_of_forall_pos_le_add fun ε hε ↦ by
    linarith [le_csSup hS_bdd (hlt_negB (-B - ε) (by linarith))]
  have hIio_null : σ (Iio c) = 0 := by
    have hEq : Iio c = ⋃ n : ℕ, Iic (c - 1 / ((n : ℝ) + 1)) := by
      ext x; simp only [mem_Iio, mem_iUnion, mem_Iic]
      refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨n, by linarith⟩
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hEq]; refine measure_iUnion_null fun n ↦ ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨lam, hlamS, hxlam⟩ :=
      exists_lt_of_lt_csSup hS_ne (by linarith : c - 1 / ((n : ℝ) + 1) < c)
    have hcompl : σ (Iic lam) = 0 := by
      rw [← compl_Ioi]
      exact (prob_compl_eq_zero_iff measurableSet_Ioi).mpr ((ENNReal.toReal_eq_one_iff _).mp hlamS)
    exact measure_mono_null (Iic_subset_Iic.mpr hxlam.le) hcompl
  have hIoi_null : σ (Ioi c) = 0 := by
    have hEq : Ioi c = ⋃ n : ℕ, Ici (c + 1 / ((n : ℝ) + 1)) := by
      ext y; simp only [mem_Ioi, mem_iUnion, mem_Ici]
      refine ⟨fun hy ↦ ?_, fun ⟨n, hy⟩ ↦ ?_⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
        exact ⟨n, by linarith⟩
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [hEq]; refine measure_iUnion_null fun n ↦ ?_
    let y : ℝ := c + 1 / ((n : ℝ) + 1)
    have hy_gt : c < y := lt_add_of_pos_right c (by positivity)
    rcases le_or_gt y B with hyB | hyB
    · have hsub_Ioo : Ioo c y ⊆ Ioo (-B - 1) (B + 1) := fun z hz ↦
        ⟨by linarith [hz.1, hc_ge], by linarith [hz.2, hyB]⟩
      have hIoo_pos : 0 < (volume.restrict (Ioo (-B - 1) (B + 1))) (Ioo c y) := by
        rw [Measure.restrict_apply' measurableSet_Ioo, inter_eq_self_of_subset_left hsub_Ioo,
          Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hy_gt)
      have hnot : ¬ (Ioo c y ⊆ {lam | ¬ ((σ (Ioi lam)).toReal = 0 ∨
          (σ (Ioi lam)).toReal = 1)}) := fun hsub ↦
        hIoo_pos.not_ge ((measure_mono hsub).trans_eq (ae_iff.mp hae_zero_one))
      obtain ⟨lam, hlam_mem, hlam_zo⟩ := not_subset.mp hnot
      rw [Set.mem_ofPred_eq, not_not] at hlam_zo
      have hlam0 : (σ (Ioi lam)).toReal = 0 := hlam_zo.resolve_right fun h1 ↦
        (lt_irrefl c) (lt_of_lt_of_le hlam_mem.1 (le_csSup hS_bdd h1))
      exact measure_mono_null (Ici_subset_Ioi.mpr hlam_mem.2)
        ((ENNReal.toReal_eq_zero_iff _).mp hlam0 |>.resolve_right (measure_ne_top σ _))
    · have hsub : Ici y ⊆ (Icc (-B) B)ᶜ := fun z (hz : y ≤ z) (hm : z ∈ Icc (-B) B) ↦
        by linarith [hz, hm.2, hyB]
      exact measure_mono_null hsub hσ_supp
  have hcompl_c : σ ({c}ᶜ) = 0 := by
    rw [show ({c}ᶜ : Set ℝ) = Iio c ∪ Ioi c by
      ext x; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
      exact ne_iff_lt_or_gt]
    exact measure_union_null hIio_null hIoi_null
  have hae_c : ∀ᵐ y ∂σ, y = c := ae_iff.mpr hcompl_c
  have hint_c : ∫ y : ℝ, y ∂σ = ∫ _ : ℝ, c ∂σ := integral_congr_ae hae_c
  have hc_u0 : c = u₀_val := by
    rw [hu₀_bary, hint_c, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul]
  rw [← hc_u0]
  ext s hs
  by_cases hcs : c ∈ s
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hcs, Pi.one_apply]
    have hsub : sᶜ ⊆ {c}ᶜ := fun y hy hcy ↦ hy (hcy ▸ hcs)
    have hadd := measure_add_measure_compl hs (μ := σ)
    rwa [measure_mono_null hsub hcompl_c, add_zero, measure_univ] at hadd
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hcs]
    have hsub : s ⊆ {c}ᶜ := fun y hy hcy ↦ hcs (hcy ▸ hy)
    exact measure_mono_null hsub hcompl_c

/-- **Zero-Dissipation Initial Trace Criterion**: if a probability measure $\sigma$ supported on
$[-B, B]$ with barycenter $u_0$ serves as the initial trace of a bounded measurable weak solution
$\tilde u$ satisfying all interior and boundary Kružkov entropy equalities for a locally Lipschitz
flux $f$, then $\sigma = \delta_{u_0}$. -/
theorem isDirac_of_zeroDissipation_constTrace
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) {B : ℝ} (hB : 0 ≤ B)
    {σ : Measure ℝ} [IsProbabilityMeasure σ] (hσ_supp : σ (Set.Icc (-B) B)ᶜ = 0)
    {u₀_val : ℝ} (hu₀_bary : u₀_val = ∫ y : ℝ, y ∂σ)
    {u_tilde : ℝ → ℝ → ℝ} (hu_meas : Measurable (Function.uncurry u_tilde))
    (hu_bdd : ∀ t x, |u_tilde t x| ≤ B)
    (hweak : ∀ Φ : ℝ × ℝ → ℝ, IsSpacetimeTest Φ →
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (u_tilde p.1 p.2 * deriv (fun s ↦ Φ (s, p.2)) p.1 +
          f (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
        u₀_val * ∫ x : ℝ, Φ (0, x) = 0)
    (hent_eq : ∀ (k : ℝ) (Φ : ℝ × ℝ → ℝ), IsSpacetimeTest Φ →
      (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (|u_tilde p.1 p.2 - k| * deriv (fun s ↦ Φ (s, p.2)) p.1 +
          TauCeti.PDE.kruzkovFlux f k (u_tilde p.1 p.2) * deriv (fun y ↦ Φ (p.1, y)) p.2)) +
        (∫ y : ℝ, |y - k| ∂σ) * ∫ x : ℝ, Φ (0, x) = 0) :
    σ = Measure.dirac u₀_val := by
  obtain ⟨K, hfK⟩ := hf_lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := -B - 2) (b := B + 2))
  have hf_ac : AbsolutelyContinuousOnInterval f (-B - 2) (B + 2) := by
    rw [← uIcc_of_le (by linarith : -B - 2 ≤ B + 2)] at hfK
    exact hfK.absolutelyContinuousOnInterval
  have hae_diff : ∀ᵐ lam ∂volume, lam ∈ Icc (-B - 2) (B + 2) → DifferentiableAt ℝ f lam := by
    simpa [uIcc_of_le (by linarith : -B - 2 ≤ B + 2)] using hf_ac.ae_differentiableAt
  have hae_null : ∀ᵐ lam ∂volume,
      (volume.restrict posHalf) {p : ℝ × ℝ | u_tilde p.1 p.2 = lam} = 0 :=
    ((Measure.countable_meas_level_set_pos hu_meas).ae_notMem volume).mono fun _ h ↦
      eq_bot_iff.mpr (not_lt.mp h)
  refine dirac_of_antitone_zero_one hσ_supp hu₀_bary ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_diff,
    ae_restrict_of_ae hae_null] with lam hlam hdiff hnull
  exact theta_mem_zero_one_of_kinetic_slice hu_meas lam (deriv f lam) (σ (Ioi lam)).toReal
    fun Φ hΦ ↦ zeroDissipation_kinetic_slice hf_lip.continuous hB hfK hσ_supp hu₀_bary
      hu_meas hu_bdd hweak hent_eq hlam (hdiff ⟨by linarith [hlam.1], by linarith [hlam.2]⟩)
      hnull hΦ

end ZeroDissipationDirac

end PaperLib.ScalarConservation

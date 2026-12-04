module

public import PaperLib.Geometry.HarmonicSurface.ConformalMetricHarmonic
public import TauCeti.Analysis.Complex.CauchyRiemann.UniqueContinuation
public import TauCeti.Analysis.Complex.Pompeiu.Weak

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Pompeiu.Lp
import TauCeti.Analysis.Complex.Wirtinger.Regularity
import TauCeti.Analysis.Sobolev.Local.Morrey
import TauCeti.Analysis.Sobolev.Local.Multiplication
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule

/-!
# Bochner Identities and Schoen–Yau Zero-Order Factorization for $\wp$-Harmonic Maps

This module complements `PaperLib.Geometry.HarmonicSurface.ConformalMetricHarmonic` (and pairs
with `PaperLib.Geometry.HarmonicSurface.WpMinimalGraph` and
`PaperLib.Geometry.HarmonicSurface.HarmonicSchwarz`) with:

1. **Exact Bochner formulas for $C^3$ $\wp$-harmonic maps**:
   - `Complex.laplacian_log_wpHolomorphicDerivSq`:
     `Δ (fun w ↦ Real.log (wpHolomorphicDerivSq ℘ f w)) z = -2 * K_℘(f z) * J_℘(f)(z)`.
   - `Complex.laplacian_log_wpAntiholomorphicDerivSq`:
     `Δ (fun w ↦ Real.log (wpAntiholomorphicDerivSq ℘ f w)) z = 2 * K_℘(f z) * J_℘(f)(z)`.
   - `Complex.wpBeltramiModulus`, `Complex.wpBeltramiSqrtModulus` (`m = ‖∂_{\bar z} f / ∂_z f‖`),
     `Complex.laplacian_log_wpBeltramiModulus` (`Δ (log m) = 2 * K_℘(f) * J_℘(f)`), and
     `Complex.laplacian_log_wpBeltramiSqrtModulus` (`Δ (log μ) = K_℘(f) * J_℘(f)`).
2. **Schoen–Yau (1997) zero-order factorization (`Proposition \ref{prop2}`)**:
   - `Complex.hasSimilarityFactorizationAt_of_planarWirtingerDerivBar_eq_mul`:
     Cauchy-transform + `W^{1,4}_loc` Morrey + weak Leibniz + Weyl lemma similarity principle for
     any `C¹` solution of `∂_{\bar z} u = a * u` with continuous coefficient `a`.
   - `Complex.hasSimilarityFactorizationAt_planarWirtingerDeriv_of_isWpHarmonicOn`,
     `Complex.hasSimilarityFactorizationAt_star_planarWirtingerDerivBar_of_isWpHarmonicOn`,
     and isolated-zero / exact asymptotic order consequences (`wpHolomorphicSection`,
     `wpAntiholomorphicSection`, `eqOn_zero_or_exists_analyticOrderAt_wpHolomorphicSection_...`).

## Main declarations

- `Complex.laplacian_log_wpHolomorphicDerivSq`, `Complex.laplacian_log_wpAntiholomorphicDerivSq`,
  `Complex.wpBeltramiModulus`, `Complex.wpBeltramiSqrtModulus`,
  `Complex.laplacian_log_wpBeltramiModulus`, `Complex.laplacian_log_wpBeltramiSqrtModulus`.
- `Complex.hasSimilarityFactorizationAt_of_planarWirtingerDerivBar_eq_mul`,
  `Complex.hasSimilarityFactorizationAt_planarWirtingerDeriv_of_isWpHarmonicOn`,
  `Complex.hasSimilarityFactorizationAt_star_planarWirtingerDerivBar_of_isWpHarmonicOn`,
  `Complex.wpHolomorphicSection`, `Complex.wpAntiholomorphicSection`,
  `Complex.exists_analyticOrderAt_wpHolomorphicSection_of_isWpHarmonicOn`,
  `Complex.exists_analyticOrderAt_wpAntiholomorphicSection_of_isWpHarmonicOn`.
-/

@[expose] public section

namespace Complex

open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff ENNReal Gradient NNReal Real Topology

/-! ### Part 3a: Exact Bochner formulas for `C³` `wp`-harmonic maps -/

section WpHarmonicBochner

theorem contDiffAt_planarWirtingerDeriv_of_contDiffAt {u : ℂ → ℂ} {z : ℂ} {m : ℕ∞ω}
    (hu : ContDiffAt ℝ (m + 1) u z) :
    ContDiffAt ℝ m (planarWirtingerDeriv u) z ∧ ContDiffAt ℝ m (planarWirtingerDerivBar u) z := by
  have hfd : ContDiffAt ℝ m (fderiv ℝ u) z := hu.fderiv_right le_rfl
  have h1 : ContDiffAt ℝ m (fun w ↦ fderiv ℝ u w 1) z := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.contDiffAt.comp z hfd
  have hI : ContDiffAt ℝ m (fun w ↦ fderiv ℝ u w Complex.I) z := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.contDiffAt.comp z hfd
  have hfz : planarWirtingerDeriv u =
      fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ u w 1 - Complex.I * fderiv ℝ u w Complex.I) :=
    funext (planarWirtingerDeriv_eq_fderiv u)
  have hfzb : planarWirtingerDerivBar u =
      fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ u w 1 + Complex.I * fderiv ℝ u w Complex.I) :=
    funext (planarWirtingerDerivBar_eq_fderiv u)
  rw [hfz, hfzb]
  exact ⟨contDiffAt_const.mul (h1.sub (contDiffAt_const.mul hI)),
    contDiffAt_const.mul (h1.add (contDiffAt_const.mul hI))⟩

private lemma planarWirtingerDeriv_ofReal_log_norm_sq {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℝ g z) (hg0 : g z ≠ 0) :
    planarWirtingerDeriv (fun w ↦ (Real.log (‖g w‖ ^ 2) : ℂ)) z =
      planarWirtingerDeriv g z / g z + star (planarWirtingerDerivBar g z) / star (g z) := by
  have hnorm2 : 0 < ‖g z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
  have hns : HasFDerivAt (fun w ↦ ‖g w‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (g z)).comp (fderiv ℝ g z))) z := by
    refine ((hasStrictFDerivAt_norm_sq (g z)).hasFDerivAt.comp z hg.hasFDerivAt).congr_fderiv ?_
    ext v
    simp [smul_eq_mul, mul_add]
  have hlog : HasFDerivAt (fun w ↦ Real.log (‖g w‖ ^ 2))
      ((‖g z‖ ^ 2)⁻¹ • ((2 : ℝ) • ((innerSL ℝ (g z)).comp (fderiv ℝ g z)))) z := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_log hnorm2.ne').comp_hasFDerivAt z hns
  have hc : fderiv ℝ (fun w ↦ (Real.log (‖g w‖ ^ 2) : ℂ)) z =
      ofRealCLM.comp (fderiv ℝ (fun w ↦ Real.log (‖g w‖ ^ 2)) z) := by
    have hfun : (fun w ↦ (Real.log (‖g w‖ ^ 2) : ℂ)) =
        ofRealCLM ∘ fun w ↦ Real.log (‖g w‖ ^ 2) := rfl
    rw [hfun, (ofRealCLM.hasFDerivAt.comp z hlog.differentiableAt.hasFDerivAt).fderiv]
  have hdir (v : ℂ) : fderiv ℝ (fun w ↦ (Real.log (‖g w‖ ^ 2) : ℂ)) z v =
      fderiv ℝ g z v / g z + star (fderiv ℝ g z v) / star (g z) := by
    rw [hc, ContinuousLinearMap.comp_apply, ofRealCLM_apply, hlog.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    have hre_inner : (inner ℝ (g z) (fderiv ℝ g z v) : ℝ) =
        (fderiv ℝ g z v * star (g z)).re := by
      simp [Complex.inner, mul_re, RCLike.star_def, conj_re, conj_im]
    rw [hre_inner]
    push_cast
    rw [Complex.re_eq_add_conj]
    have hmul_c : ((‖g z‖ ^ 2 : ℝ) : ℂ) = g z * star (g z) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, RCLike.star_def]
    have hgs_ne : star (g z) ≠ 0 := star_ne_zero.mpr hg0
    rw [show ((‖g z‖ : ℂ) ^ 2) = g z * star (g z) by simpa only [ofReal_pow] using hmul_c]
    field_simp [hg0, hgs_ne]
    simp only [RCLike.star_def, map_mul, starRingEnd_self_apply]
  rw [planarWirtingerDeriv_eq_fderiv, hdir 1, hdir Complex.I,
    planarWirtingerDeriv_eq_fderiv, planarWirtingerDerivBar_eq_fderiv]
  simp only [RCLike.star_def, map_mul, map_add, map_inv₀, map_ofNat, conj_I]
  field_simp [hg0, star_ne_zero.mpr hg0]
  ring

private lemma planarWirtingerDeriv_ofReal_log_comp {℘ : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (h℘ : DifferentiableAt ℝ ℘ (f z)) (h℘_pos : 0 < ℘ (f z)) :
    let α : ℂ → ℂ := fun w ↦ planarWirtingerDeriv (fun y ↦ (℘ y : ℂ)) w / (℘ w : ℂ)
    planarWirtingerDeriv (fun w ↦ (Real.log (℘ (f w)) : ℂ)) z =
      α (f z) * planarWirtingerDeriv f z +
        star (α (f z)) * star (planarWirtingerDerivBar f z) := by
  intro α
  have hlog : DifferentiableAt ℝ (fun w ↦ (Real.log (℘ w) : ℂ)) (f z) :=
    ofRealCLM.differentiableAt.comp (f z)
      (((Real.hasDerivAt_log h℘_pos.ne').comp_hasFDerivAt (f z) h℘.hasFDerivAt).differentiableAt)
  have hdir (v : ℂ) : fderiv ℝ (fun w ↦ (Real.log (℘ w) : ℂ)) (f z) v =
      (fderiv ℝ (fun w ↦ (℘ w : ℂ)) (f z) v) / (℘ (f z) : ℂ) := by
    have hc1 := (ofRealCLM.hasFDerivAt.comp (f z)
      ((Real.hasDerivAt_log h℘_pos.ne').comp_hasFDerivAt (f z) h℘.hasFDerivAt)).fderiv
    have hc2 := (ofRealCLM.hasFDerivAt.comp (f z) h℘.hasFDerivAt).fderiv
    have heq1 : (fun w ↦ (Real.log (℘ w) : ℂ)) = ofRealCLM ∘ (Real.log ∘ ℘) := rfl
    have heq2 : (fun w ↦ (℘ w : ℂ)) = ofRealCLM ∘ ℘ := rfl
    rw [heq1, hc1, heq2, hc2]
    simp [div_eq_inv_mul]
  have hα_eq : planarWirtingerDeriv (fun w ↦ (Real.log (℘ w) : ℂ)) (f z) = α (f z) := by
    rw [planarWirtingerDeriv_eq_fderiv, hdir 1, hdir Complex.I]
    simp only [α, planarWirtingerDeriv_eq_fderiv]
    ring
  have hαb_eq : planarWirtingerDerivBar (fun w ↦ (Real.log (℘ w) : ℂ)) (f z) =
      star (α (f z)) := by
    rw [planarWirtingerDerivBar_ofReal_eq_star, hα_eq]
  have hc1 := planarWirtingerDeriv_comp (g := fun w ↦ (Real.log (℘ w) : ℂ)) (F := f) hlog hf
  rw [hα_eq, hαb_eq] at hc1
  exact hc1

private lemma contDiffAt_real_div_complex {n : ℕ∞ω} {f g : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ n f z) (hg : ContDiffAt ℝ n g z) (hg0 : g z ≠ 0) :
    ContDiffAt ℝ n (fun w ↦ f w / g w) z := by
  have hinv : ContDiffAt ℝ n (fun w ↦ (g w)⁻¹) z :=
    ((contDiffAt_inv ℂ hg0).restrict_scalars ℝ).comp z hg
  simpa only [div_eq_mul_inv] using hf.mul hinv

private lemma differentiableAt_real_div_complex {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hg0 : g z ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ f w / g w) z := by
  have hinv : DifferentiableAt ℝ (fun w ↦ (g w)⁻¹) z :=
    ((differentiableAt_inv (𝕜 := ℂ) hg0).restrictScalars ℝ).comp z hg
  simpa only [div_eq_mul_inv] using hf.fun_mul hinv

private lemma bochner_core_algebra {℘ : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 3 f z) (h℘ : ContDiffAt ℝ 3 ℘ (f z)) (h℘_pos : 0 < ℘ (f z))
    (hfz0 : planarWirtingerDeriv f z ≠ 0)
    (hpde_nhds : ∀ᶠ w in 𝓝 z,
      planarWirtingerDeriv (planarWirtingerDerivBar f) w +
        (2 * planarWirtingerDeriv (fun y ↦ (℘ y : ℂ)) (f w) / (℘ (f w) : ℂ)) *
          planarWirtingerDeriv f w * planarWirtingerDerivBar f w = 0) :
    Δ (fun w ↦ Real.log (wpHolomorphicDerivSq ℘ f w)) z =
      -2 * conformalGaussCurvature ℘ (f z) * wpJacobian ℘ f z := by
  set α : ℂ → ℂ := fun w ↦ planarWirtingerDeriv (fun y ↦ (℘ y : ℂ)) w / (℘ w : ℂ)
  have hf2_ev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 f w :=
    (hf.of_le (by norm_num)).eventually (by norm_num)
  have h℘2_ev : ∀ᶠ w in 𝓝 (f z), ContDiffAt ℝ 2 ℘ w :=
    (h℘.of_le (by norm_num)).eventually (by norm_num)
  have h℘_pos_ev : ∀ᶠ w in 𝓝 (f z), 0 < ℘ w := h℘.continuousAt.eventually_const_lt h℘_pos
  have hf_cont : ContinuousAt f z := hf.continuousAt
  have hfz_cd2 : ContDiffAt ℝ 2 (planarWirtingerDeriv f) z :=
    (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 2) hf).1
  have hfz_ne_ev : ∀ᶠ w in 𝓝 z, planarWirtingerDeriv f w ≠ 0 :=
    hfz_cd2.continuousAt.eventually_ne hfz0
  have hα_cd2 : ContDiffAt ℝ 2 α (f z) := by
    have h℘c : ContDiffAt ℝ 3 (fun y ↦ (℘ y : ℂ)) (f z) :=
      ofRealCLM.contDiff.contDiffAt.comp (f z) h℘
    have h1 : ContDiffAt ℝ 2 (planarWirtingerDeriv (fun y ↦ (℘ y : ℂ))) (f z) :=
      (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 2) h℘c).1
    have h2 : ContDiffAt ℝ 2 (fun y ↦ (℘ y : ℂ)) (f z) :=
      ofRealCLM.contDiff.contDiffAt.comp (f z) (h℘.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num))
    exact contDiffAt_real_div_complex h1 h2 (ofReal_ne_zero.mpr h℘_pos.ne')
  have hαf_cd1 : ContDiffAt ℝ 1 (fun w ↦ α (f w)) z :=
    (hα_cd2.of_le (by norm_num)).comp z (hf.of_le (by norm_num))
  have hfz_cd1 : ContDiffAt ℝ 1 (planarWirtingerDeriv f) z := hfz_cd2.of_le (by norm_num)
  have hdz_fz_cd1 : ContDiffAt ℝ 1 (planarWirtingerDeriv (planarWirtingerDeriv f)) z :=
    (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 1) hfz_cd2).1
  have hlog_cd2 : ContDiffAt ℝ 2 (fun w ↦ Real.log (wpHolomorphicDerivSq ℘ f w)) z := by
    have hsq_pos : 0 < wpHolomorphicDerivSq ℘ f z := by
      rw [wpHolomorphicDerivSq_apply]
      exact mul_pos (sq_pos_of_pos h℘_pos) (sq_pos_of_pos (norm_pos_iff.mpr hfz0))
    have hcomp_cd : ContDiffAt ℝ 2 (fun w ↦ wpHolomorphicDerivSq ℘ f w) z := by
      have hpf2 : ContDiffAt ℝ 2 (fun w ↦ ℘ (f w) ^ 2) z :=
        ((h℘.of_le (by norm_num)).comp z (hf.of_le (by norm_num))).pow 2
      have hns : ContDiffAt ℝ 2 (fun w ↦ ‖planarWirtingerDeriv f w‖ ^ 2) z :=
        (contDiff_norm_sq ℝ).contDiffAt.comp z hfz_cd2
      exact hpf2.mul hns
    exact ContDiffAt.log hcomp_cd hsq_pos.ne'
  have hfirst_ev : (fun w ↦ planarWirtingerDeriv
        (fun y ↦ (Real.log (wpHolomorphicDerivSq ℘ f y) : ℂ)) w) =ᶠ[𝓝 z]
      (fun w ↦ planarWirtingerDeriv (planarWirtingerDeriv f) w / planarWirtingerDeriv f w +
        2 * α (f w) * planarWirtingerDeriv f w) := by
    filter_upwards [hf2_ev, hf_cont.eventually h℘2_ev, hf_cont.eventually h℘_pos_ev,
      hfz_ne_ev, hpde_nhds] with w hfw h℘w h℘pw hfzw hpdew
    have hfw1 : DifferentiableAt ℝ f w := hfw.differentiableAt (by norm_num)
    have h℘w1 : DifferentiableAt ℝ ℘ (f w) := h℘w.differentiableAt (by norm_num)
    have hfz_cd1w : ContDiffAt ℝ 1 (planarWirtingerDeriv f) w :=
      (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 1) hfw).1
    have hfz1 : DifferentiableAt ℝ (planarWirtingerDeriv f) w :=
      hfz_cd1w.differentiableAt one_ne_zero
    have hev_split : (fun y ↦ (Real.log (wpHolomorphicDerivSq ℘ f y) : ℂ)) =ᶠ[𝓝 w]
        (fun y ↦ 2 * (Real.log (℘ (f y)) : ℂ) +
          (Real.log (‖planarWirtingerDeriv f y‖ ^ 2) : ℂ)) := by
      filter_upwards [hfw.continuousAt.eventually (h℘w.continuousAt.eventually_const_lt h℘pw),
        hfz_cd1w.continuousAt.eventually_ne hfzw] with y hy℘ hyf
      rw [wpHolomorphicDerivSq_apply, Real.log_mul (sq_pos_of_pos hy℘).ne'
        (sq_pos_of_pos (norm_pos_iff.mpr hyf)).ne', Real.log_pow]
      push_cast; ring
    have hlog℘_diff : DifferentiableAt ℝ (fun y ↦ (Real.log (℘ (f y)) : ℂ)) w :=
      (ofRealCLM.differentiableAt.comp (f w)
        (((Real.hasDerivAt_log h℘pw.ne').comp_hasFDerivAt (f w)
          h℘w1.hasFDerivAt).differentiableAt)).comp w hfw1
    have hlogfz_diff : DifferentiableAt ℝ (fun y ↦ (Real.log (‖planarWirtingerDeriv f y‖ ^ 2) : ℂ))
        w := by
      have hn : DifferentiableAt ℝ (fun y ↦ ‖planarWirtingerDeriv f y‖ ^ 2) w :=
        (hasStrictFDerivAt_norm_sq (planarWirtingerDeriv f w)).differentiableAt.comp w hfz1
      have hrl : DifferentiableAt ℝ (fun y ↦ Real.log (‖planarWirtingerDeriv f y‖ ^ 2)) w := by
        simpa only [Function.comp_def] using
          ((Real.hasDerivAt_log (sq_pos_of_pos (norm_pos_iff.mpr hfzw)).ne').comp_hasFDerivAt w
            hn.hasFDerivAt).differentiableAt
      exact ofRealCLM.differentiableAt.comp w hrl
    rw [hev_split.planarWirtingerDeriv,
      planarWirtingerDeriv_add (hlog℘_diff.const_mul 2) hlogfz_diff,
      planarWirtingerDeriv_mul (differentiableAt_const (2 : ℂ)) hlog℘_diff,
      planarWirtingerDeriv_const, zero_mul, zero_add,
      planarWirtingerDeriv_ofReal_log_comp hfw1 h℘w1 h℘pw,
      planarWirtingerDeriv_ofReal_log_norm_sq hfz1 hfzw]
    have hcomm : planarWirtingerDerivBar (planarWirtingerDeriv f) w =
        -2 * α (f w) * planarWirtingerDeriv f w * planarWirtingerDerivBar f w := by
      rw [← planarWirtingerDeriv_planarWirtingerDerivBar_commAt hfw]
      have : 2 * planarWirtingerDeriv (fun y ↦ (℘ y : ℂ)) (f w) / (℘ (f w) : ℂ) = 2 * α (f w) := by
        simp only [α]; ring
      rw [this] at hpdew
      linear_combination hpdew
    rw [hcomm]
    simp only [α, RCLike.star_def, map_mul, map_neg, map_ofNat, map_div₀, conj_ofReal]
    have hfzs : (starRingEnd ℂ) (planarWirtingerDeriv f w) ≠ 0 := star_ne_zero.mpr hfzw
    field_simp [hfzs]
    ring
  have hpde_at_z : planarWirtingerDerivBar (planarWirtingerDeriv f) z =
      -2 * α (f z) * planarWirtingerDeriv f z * planarWirtingerDerivBar f z := by
    have h0 := hpde_nhds.self_of_nhds
    rw [← planarWirtingerDeriv_planarWirtingerDerivBar_commAt (hf.of_le (by norm_num))]
    have : 2 * planarWirtingerDeriv (fun y ↦ (℘ y : ℂ)) (f z) / (℘ (f z) : ℂ) = 2 * α (f z) := by
      simp only [α]; ring
    rw [this] at h0
    linear_combination h0
  have hdz_fz_bar : planarWirtingerDerivBar (planarWirtingerDeriv (planarWirtingerDeriv f)) z =
      -2 * planarWirtingerDeriv (fun w ↦ α (f w)) z * planarWirtingerDeriv f z *
        planarWirtingerDerivBar f z -
      2 * α (f z) * planarWirtingerDeriv (planarWirtingerDeriv f) z *
        planarWirtingerDerivBar f z -
      2 * α (f z) * planarWirtingerDeriv f z *
        planarWirtingerDeriv (planarWirtingerDerivBar f) z := by
    have hev_bar : (fun w ↦ planarWirtingerDerivBar (planarWirtingerDeriv f) w) =ᶠ[𝓝 z]
        fun w ↦ -2 * α (f w) * planarWirtingerDeriv f w * planarWirtingerDerivBar f w := by
      filter_upwards [hf2_ev, hpde_nhds] with w hfw hpdew
      rw [← planarWirtingerDeriv_planarWirtingerDerivBar_commAt hfw]
      have : 2 * planarWirtingerDeriv (fun y ↦ (℘ y : ℂ)) (f w) / (℘ (f w) : ℂ) = 2 * α (f w) := by
        simp only [α]; ring
      rw [this] at hpdew
      linear_combination hpdew
    have hαf_diff : DifferentiableAt ℝ (fun w ↦ α (f w)) z := hαf_cd1.differentiableAt one_ne_zero
    have hfz_diff : DifferentiableAt ℝ (planarWirtingerDeriv f) z :=
      hfz_cd1.differentiableAt one_ne_zero
    have hfzb_diff : DifferentiableAt ℝ (planarWirtingerDerivBar f) z :=
      (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 1)
        (hf.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num))).2.differentiableAt one_ne_zero
    rw [← planarWirtingerDeriv_planarWirtingerDerivBar_commAt hfz_cd2, hev_bar.planarWirtingerDeriv,
      show (fun w ↦ -2 * α (f w) * planarWirtingerDeriv f w * planarWirtingerDerivBar f w) =
        fun w ↦ (-2 * α (f w) * planarWirtingerDeriv f w) *
          planarWirtingerDerivBar f w from rfl,
      planarWirtingerDeriv_mul ((hαf_diff.const_mul (-2)).fun_mul hfz_diff) hfzb_diff,
      planarWirtingerDeriv_mul (hαf_diff.const_mul (-2)) hfz_diff,
      planarWirtingerDeriv_mul (differentiableAt_const (-2 : ℂ)) hαf_diff,
      planarWirtingerDeriv_const, zero_mul, zero_add]
    ring
  have hfz1_diff : DifferentiableAt ℝ (planarWirtingerDeriv f) z :=
    hfz_cd1.differentiableAt one_ne_zero
  have hdz_fz_diff : DifferentiableAt ℝ (planarWirtingerDeriv (planarWirtingerDeriv f)) z :=
    hdz_fz_cd1.differentiableAt one_ne_zero
  have hαf_diff : DifferentiableAt ℝ (fun w ↦ α (f w)) z := hαf_cd1.differentiableAt one_ne_zero
  have hf1_diff : DifferentiableAt ℝ f z :=
    (hf.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)).differentiableAt (by norm_num)
  have hα_diff : DifferentiableAt ℝ α (f z) :=
    (hα_cd2.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).differentiableAt one_ne_zero
  have hdiv_bar : planarWirtingerDerivBar
        (fun w ↦ planarWirtingerDeriv (planarWirtingerDeriv f) w / planarWirtingerDeriv f w) z =
      (planarWirtingerDerivBar (planarWirtingerDeriv (planarWirtingerDeriv f)) z *
          planarWirtingerDeriv f z -
        planarWirtingerDeriv (planarWirtingerDeriv f) z *
          planarWirtingerDerivBar (planarWirtingerDeriv f) z) /
        planarWirtingerDeriv f z ^ 2 := by
    have hinv : HasFDerivAt (fun w ↦ (planarWirtingerDeriv f w)⁻¹)
        (-(planarWirtingerDeriv f z ^ 2)⁻¹ • fderiv ℝ (planarWirtingerDeriv f) z) z :=
      (hasDerivAt_inv hfz0).comp_hasFDerivAt z hfz1_diff.hasFDerivAt
    have hinv_bar : planarWirtingerDerivBar (fun w ↦ (planarWirtingerDeriv f w)⁻¹) z =
        -(planarWirtingerDerivBar (planarWirtingerDeriv f) z) / planarWirtingerDeriv f z ^ 2 := by
      rw [planarWirtingerDerivBar_eq_fderiv, hinv.fderiv, planarWirtingerDerivBar_eq_fderiv]
      simp only [smul_apply, smul_eq_mul]
      ring
    have hm := planarWirtingerDerivBar_mul hdz_fz_diff hinv.differentiableAt
    rw [show (fun w ↦ planarWirtingerDeriv (planarWirtingerDeriv f) w / planarWirtingerDeriv f w) =
        fun w ↦ planarWirtingerDeriv (planarWirtingerDeriv f) w * (planarWirtingerDeriv f w)⁻¹ from
        rfl,
      hm, hinv_bar]
    field_simp [hfz0]
    ring
  have h4_bar : planarWirtingerDerivBar (planarWirtingerDeriv
        (fun w ↦ (Real.log (wpHolomorphicDerivSq ℘ f w) : ℂ))) z =
      2 * planarWirtingerDerivBar α (f z) *
        ((‖planarWirtingerDeriv f z‖ ^ 2 - ‖planarWirtingerDerivBar f z‖ ^ 2 : ℝ) : ℂ) := by
    rw [hfirst_ev.planarWirtingerDerivBar,
      planarWirtingerDerivBar_add (differentiableAt_real_div_complex hdz_fz_diff hfz1_diff hfz0)
        ((hαf_diff.const_mul 2).fun_mul hfz1_diff),
      hdiv_bar,
      show (fun w ↦ 2 * α (f w) * planarWirtingerDeriv f w) =
        fun w ↦ (2 * α (f w)) * planarWirtingerDeriv f w from rfl,
      planarWirtingerDerivBar_mul (hαf_diff.const_mul 2) hfz1_diff,
      planarWirtingerDerivBar_mul (differentiableAt_const (2 : ℂ)) hαf_diff,
      planarWirtingerDerivBar_const, zero_mul, zero_add]
    have hcα_dz : planarWirtingerDeriv (fun w ↦ α (f w)) z =
        planarWirtingerDeriv α (f z) * planarWirtingerDeriv f z +
          planarWirtingerDerivBar α (f z) * star (planarWirtingerDerivBar f z) :=
      planarWirtingerDeriv_comp (g := α) (F := f) hα_diff hf1_diff
    have hcα_bar : planarWirtingerDerivBar (fun w ↦ α (f w)) z =
        planarWirtingerDeriv α (f z) * planarWirtingerDerivBar f z +
          planarWirtingerDerivBar α (f z) * star (planarWirtingerDeriv f z) :=
      planarWirtingerDerivBar_comp (g := α) (F := f) hα_diff hf1_diff
    have hzzb_eq : planarWirtingerDeriv (planarWirtingerDerivBar f) z =
        -2 * α (f z) * planarWirtingerDeriv f z * planarWirtingerDerivBar f z := by
      rw [planarWirtingerDeriv_planarWirtingerDerivBar_commAt (hf.of_le (by norm_num)), hpde_at_z]
    rw [hdz_fz_bar, hpde_at_z, hzzb_eq, hcα_dz, hcα_bar]
    have hns1 : ((‖planarWirtingerDeriv f z‖ ^ 2 : ℝ) : ℂ) =
        planarWirtingerDeriv f z * star (planarWirtingerDeriv f z) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, RCLike.star_def]
    have hns2 : ((‖planarWirtingerDerivBar f z‖ ^ 2 : ℝ) : ℂ) =
        planarWirtingerDerivBar f z * star (planarWirtingerDerivBar f z) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, RCLike.star_def]
    rw [ofReal_sub, hns1, hns2]
    field_simp [hfz0]
    ring
  have hΔ_log℘ : 4 * planarWirtingerDerivBar α (f z) =
      ((Δ (fun w ↦ Real.log (℘ w)) (f z) : ℝ) : ℂ) := by
    have hev_log : (fun w ↦ planarWirtingerDeriv (fun y ↦ (Real.log (℘ y) : ℂ)) w) =ᶠ[𝓝 (f z)]
        α := by
      filter_upwards [h℘2_ev, h℘_pos_ev] with y hy℘ hyp
      have hy1 : DifferentiableAt ℝ ℘ y := hy℘.differentiableAt (by norm_num)
      have hdir (v : ℂ) : fderiv ℝ (fun w ↦ (Real.log (℘ w) : ℂ)) y v =
          (fderiv ℝ (fun w ↦ (℘ w : ℂ)) y v) / (℘ y : ℂ) := by
        have hc1 := (ofRealCLM.hasFDerivAt.comp y
          ((Real.hasDerivAt_log hyp.ne').comp_hasFDerivAt y hy1.hasFDerivAt)).fderiv
        have hc2 := (ofRealCLM.hasFDerivAt.comp y hy1.hasFDerivAt).fderiv
        have heq1 : (fun w ↦ (Real.log (℘ w) : ℂ)) = ofRealCLM ∘ (Real.log ∘ ℘) := rfl
        have heq2 : (fun w ↦ (℘ w : ℂ)) = ofRealCLM ∘ ℘ := rfl
        rw [heq1, hc1, heq2, hc2]
        simp [div_eq_inv_mul]
      rw [planarWirtingerDeriv_eq_fderiv, hdir 1, hdir Complex.I]
      simp only [α, planarWirtingerDeriv_eq_fderiv]
      ring
    have hcd_log : ContDiffAt ℝ 2 (fun w ↦ Real.log (℘ w)) (f z) :=
      ContDiffAt.log (h℘.of_le (by norm_num)) h℘_pos.ne'
    have hcd_logc : ContDiffAt ℝ 2 (fun w ↦ (Real.log (℘ w) : ℂ)) (f z) :=
      ofRealCLM.contDiff.contDiffAt.comp (f z) hcd_log
    rw [← hev_log.planarWirtingerDerivBar, ← four_mul_planarWirtingerDeriv_ofReal_laplacian hcd_log,
      planarWirtingerDeriv_planarWirtingerDerivBar_commAt hcd_logc]
  have hΔ_LHS : ((Δ (fun w ↦ Real.log (wpHolomorphicDerivSq ℘ f w)) z : ℝ) : ℂ) =
      4 * planarWirtingerDerivBar (planarWirtingerDeriv
        (fun w ↦ (Real.log (wpHolomorphicDerivSq ℘ f w) : ℂ))) z := by
    have hcd_c : ContDiffAt ℝ 2 (fun w ↦ (Real.log (wpHolomorphicDerivSq ℘ f w) : ℂ)) z :=
      ofRealCLM.contDiff.contDiffAt.comp z hlog_cd2
    rw [← four_mul_planarWirtingerDeriv_ofReal_laplacian hlog_cd2,
      planarWirtingerDeriv_planarWirtingerDerivBar_commAt hcd_c]
  have hfinal : ((Δ (fun w ↦ Real.log (wpHolomorphicDerivSq ℘ f w)) z : ℝ) : ℂ) =
      ((-2 * conformalGaussCurvature ℘ (f z) * wpJacobian ℘ f z : ℝ) : ℂ) := by
    rw [hΔ_LHS, h4_bar]
    have hK : conformalGaussCurvature ℘ (f z) * (℘ (f z) ^ 2) =
        -(Δ (fun w ↦ Real.log (℘ w)) (f z)) := by
      rw [conformalGaussCurvature_eq_laplacian]
      field_simp [h℘_pos.ne']
    have hcalc : (4 : ℂ) * (2 * planarWirtingerDerivBar α (f z) *
          ((‖planarWirtingerDeriv f z‖ ^ 2 - ‖planarWirtingerDerivBar f z‖ ^ 2 : ℝ) : ℂ)) =
        2 * (4 * planarWirtingerDerivBar α (f z)) *
          ((complexJacobian f z : ℝ) : ℂ) := by
      rw [complexJacobian_apply]
      ring
    rw [hcalc, hΔ_log℘, wpJacobian_apply,
      show (Δ (fun w ↦ Real.log (℘ w)) (f z) : ℂ) =
        -((conformalGaussCurvature ℘ (f z) * ℘ (f z) ^ 2 : ℝ) : ℂ) by rw [hK]; simp]
    push_cast
    ring
  exact ofReal_inj.mp hfinal

/-- **Bochner formula for `wpHolomorphicDerivSq`**: for a `C³` `wp`-harmonic map `f` on open `D`
with `℘` `C³` near `f z`, at any `z ∈ D` where `∂_z f(z) ≠ 0`,
`Δ (log (℘(f)^2 ‖∂_z f‖^2))(z) = -2 * K_℘(f z) * J_℘(f)(z)`. -/
theorem laplacian_log_wpHolomorphicDerivSq {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D : Set ℂ}
    (hf_harm : IsWpHarmonicOn ℘ f D) (hf3 : ContDiffOn ℝ 3 f D)
    {z : ℂ} (hz : z ∈ D) (h℘3 : ContDiffAt ℝ 3 ℘ (f z))
    (hfz : planarWirtingerDeriv f z ≠ 0) :
    Δ (fun w ↦ Real.log (wpHolomorphicDerivSq ℘ f w)) z =
      -2 * conformalGaussCurvature ℘ (f z) * wpJacobian ℘ f z :=
  bochner_core_algebra (hf3.contDiffAt (hf_harm.isOpen.mem_nhds hz)) h℘3 (hf_harm.pos hz) hfz
    (eventually_of_mem (hf_harm.isOpen.mem_nhds hz) fun w hw ↦ hf_harm.2.2.2 w hw)

/-- **Bochner formula for `wpAntiholomorphicDerivSq`**: for a `C³` `wp`-harmonic map `f` on open
`D` with `℘` `C³` near `f z`, at any `z ∈ D` where `∂_{\bar z} f(z) ≠ 0`,
`Δ (log (℘(f)^2 ‖∂_{\bar z} f‖^2))(z) = 2 * K_℘(f z) * J_℘(f)(z)`. -/
theorem laplacian_log_wpAntiholomorphicDerivSq {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D : Set ℂ}
    (hf_harm : IsWpHarmonicOn ℘ f D) (hf3 : ContDiffOn ℝ 3 f D)
    {z : ℂ} (hz : z ∈ D) (h℘3 : ContDiffAt ℝ 3 ℘ (f z))
    (hfzb : planarWirtingerDerivBar f z ≠ 0) :
    Δ (fun w ↦ Real.log (wpAntiholomorphicDerivSq ℘ f w)) z =
      2 * conformalGaussCurvature ℘ (f z) * wpJacobian ℘ f z := by
  let f_c : ℂ → ℂ := fun w ↦ star (f w)
  let ℘_c : ℂ → ℝ := fun w ↦ ℘ (star w)
  have hf_c3 : ContDiffAt ℝ 3 f_c z :=
    conjCLE.contDiff.contDiffAt.comp z (hf3.contDiffAt (hf_harm.isOpen.mem_nhds hz))
  have h℘_c3 : ContDiffAt ℝ 3 ℘_c (f_c z) := by
    have hcd : ContDiffAt ℝ 3 ℘ (conjCLE (f_c z)) := by simpa [f_c] using h℘3
    exact hcd.comp (f_c z) conjCLE.contDiff.contDiffAt
  have hfz_c0 : planarWirtingerDeriv f_c z ≠ 0 := by
    have hf1 := (hf_harm.contDiffOn.contDiffAt (hf_harm.isOpen.mem_nhds hz)).differentiableAt
      (by norm_num)
    rw [show planarWirtingerDeriv f_c z = star (planarWirtingerDerivBar f z) from
      planarWirtingerDeriv_star_comp hf1]
    exact star_ne_zero.mpr hfzb
  have hpde_nhds : ∀ᶠ w in 𝓝 z,
      planarWirtingerDeriv (planarWirtingerDerivBar f_c) w +
        (2 * planarWirtingerDeriv (fun y ↦ (℘_c y : ℂ)) (f_c w) / (℘_c (f_c w) : ℂ)) *
          planarWirtingerDeriv f_c w * planarWirtingerDerivBar f_c w = 0 := by
    filter_upwards [hf_harm.isOpen.mem_nhds hz] with w hw
    have hfw2 : ContDiffAt ℝ 2 f w := hf_harm.contDiffOn.contDiffAt (hf_harm.isOpen.mem_nhds hw)
    have hfw1 : DifferentiableAt ℝ f w := hfw2.differentiableAt (by norm_num)
    have h℘w1 : DifferentiableAt ℝ ℘ (f w) :=
      (hf_harm.contDiffAt_weight hw).differentiableAt one_ne_zero
    have hbar_ev : planarWirtingerDerivBar f_c =ᶠ[𝓝 w]
        fun y ↦ star (planarWirtingerDeriv f y) := by
      filter_upwards [hf_harm.isOpen.mem_nhds hw] with y hy
      exact planarWirtingerDerivBar_star_comp ((hf_harm.contDiffOn.contDiffAt
        (hf_harm.isOpen.mem_nhds hy)).differentiableAt (by norm_num))
    have hfz_diff : DifferentiableAt ℝ (planarWirtingerDeriv f) w :=
      (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 1) hfw2).1.differentiableAt one_ne_zero
    have hzzb_c : planarWirtingerDeriv (planarWirtingerDerivBar f_c) w =
        star (planarWirtingerDerivBar (planarWirtingerDeriv f) w) := by
      rw [hbar_ev.planarWirtingerDeriv]
      exact planarWirtingerDeriv_star_comp hfz_diff
    have h℘_c_dz : planarWirtingerDeriv (fun y ↦ (℘_c y : ℂ)) (f_c w) =
        star (planarWirtingerDeriv (fun y ↦ (℘ y : ℂ)) (f w)) := by
      have hc : fderiv ℝ (fun y ↦ (℘_c y : ℂ)) (f_c w) =
          (fderiv ℝ (fun y ↦ (℘ y : ℂ)) (f w)).comp conjCLE.toContinuousLinearMap := by
        have h1 : HasFDerivAt (fun y ↦ (℘ y : ℂ))
            (fderiv ℝ (fun y ↦ (℘ y : ℂ)) (f w)) (f w) :=
          (ofRealCLM.differentiableAt.comp (f w) h℘w1).hasFDerivAt
        have h2 : HasFDerivAt (conjCLE : ℂ → ℂ) conjCLE.toContinuousLinearMap (f_c w) :=
          conjCLE.hasFDerivAt
        have h2' : HasFDerivAt (conjCLE : ℂ → ℂ) conjCLE.toContinuousLinearMap (f_c w) := h2
        have h3 := (by simpa [f_c] using h1 : HasFDerivAt (fun y ↦ (℘ y : ℂ))
            (fderiv ℝ (fun y ↦ (℘ y : ℂ)) (f w)) (conjCLE (f_c w))).comp (f_c w) h2'
        have hfun : (fun y ↦ (℘_c y : ℂ)) = (fun y ↦ (℘ y : ℂ)) ∘ (conjCLE : ℂ → ℂ) := rfl
        rw [hfun, h3.fderiv]
      rw [planarWirtingerDeriv_eq_fderiv, ← planarWirtingerDerivBar_ofReal_eq_star,
        planarWirtingerDerivBar_eq_fderiv, hc]
      simp [conj_I]
    have hpde := congrArg star (hf_harm.2.2.2 w hw)
    rw [hzzb_c, h℘_c_dz, planarWirtingerDeriv_star_comp hfw1,
      planarWirtingerDerivBar_star_comp hfw1,
      show ℘_c (f_c w) = ℘ (f w) by simp [℘_c, f_c],
      ← planarWirtingerDeriv_planarWirtingerDerivBar_commAt hfw2]
    simp only [map_zero, map_add, map_mul, map_div₀, map_ofNat, RCLike.star_def,
      conj_ofReal] at hpde ⊢
    linear_combination hpde
  have hboch := bochner_core_algebra hf_c3 h℘_c3 (by simpa [℘_c, f_c] using hf_harm.pos hz)
    hfz_c0 hpde_nhds
  have h_eq : (fun w ↦ Real.log (wpHolomorphicDerivSq ℘_c f_c w)) =ᶠ[𝓝 z]
      fun w ↦ Real.log (wpAntiholomorphicDerivSq ℘ f w) := by
    filter_upwards [hf_harm.isOpen.mem_nhds hz] with w hw
    have hfw1 : DifferentiableAt ℝ f w :=
      (hf_harm.contDiffOn.contDiffAt (hf_harm.isOpen.mem_nhds hw)).differentiableAt (by norm_num)
    simp only [wpHolomorphicDerivSq_apply, wpAntiholomorphicDerivSq_apply, ℘_c, f_c, star_star,
      planarWirtingerDeriv_star_comp hfw1, norm_star]
  have hK : conformalGaussCurvature ℘_c (f_c z) = conformalGaussCurvature ℘ (f z) := by
    rw [conformalGaussCurvature_eq_laplacian, conformalGaussCurvature_eq_laplacian,
      show ℘_c (f_c z) = ℘ (f z) by simp [℘_c, f_c]]
    congr 2
    rw [laplacian_eq_iteratedFDeriv_complexPlane, laplacian_eq_iteratedFDeriv_complexPlane]
    dsimp only
    have hid (w : ℂ) :
        iteratedFDeriv ℝ 2 ((fun y ↦ Real.log (℘ y)) ∘ conjCLE.toContinuousLinearEquiv) w =
          (iteratedFDeriv ℝ 2 (fun y ↦ Real.log (℘ y))
            (conjCLE.toContinuousLinearEquiv w)).compContinuousLinearMap
            fun _ ↦ (conjCLE.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) := by
      have h := conjCLE.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right
        (fun y ↦ Real.log (℘ y)) uniqueDiffOn_univ (x := w) (mem_univ _) 2
      simpa only [preimage_univ, iteratedFDerivWithin_univ] using h
    have hfun : (fun w ↦ Real.log (℘_c w)) =
        (fun y ↦ Real.log (℘ y)) ∘ conjCLE.toContinuousLinearEquiv := rfl
    rw [hfun, hid]
    change (iteratedFDeriv ℝ 2 (fun y ↦ Real.log (℘ y)) (star (star (f z))))
          (fun i ↦ (starRingEnd ℂ) ((![1, 1] : Fin 2 → ℂ) i)) +
        (iteratedFDeriv ℝ 2 (fun y ↦ Real.log (℘ y)) (star (star (f z))))
          (fun i ↦ (starRingEnd ℂ) ((![Complex.I, Complex.I] : Fin 2 → ℂ) i)) =
      (iteratedFDeriv ℝ 2 (fun y ↦ Real.log (℘ y)) (f z)) ![1, 1] +
        (iteratedFDeriv ℝ 2 (fun y ↦ Real.log (℘ y)) (f z)) ![Complex.I, Complex.I]
    rw [star_star (f z)]
    have hI2 : (iteratedFDeriv ℝ 2 (fun y ↦ Real.log (℘ y)) (f z))
        (fun i : Fin 2 ↦ (starRingEnd ℂ) ((![Complex.I, Complex.I] : Fin 2 → ℂ) i)) =
        (iteratedFDeriv ℝ 2 (fun y ↦ Real.log (℘ y)) (f z)) ![Complex.I, Complex.I] := by
      have hvec : (fun i : Fin 2 ↦ (starRingEnd ℂ) ((![Complex.I, Complex.I] : Fin 2 → ℂ) i)) =
          fun i ↦ (-1 : ℝ) • (![Complex.I, Complex.I] : Fin 2 → ℂ) i := by
        ext i; fin_cases i <;> simp
      rw [hvec, ContinuousMultilinearMap.map_smul_univ]
      simp
    have h1_vec : (fun i : Fin 2 ↦ (starRingEnd ℂ) ((![1, 1] : Fin 2 → ℂ) i)) = ![1, 1] := by
      ext i; fin_cases i <;> simp
    rw [h1_vec, hI2]
  have hJ : wpJacobian ℘_c f_c z = -wpJacobian ℘ f z := by
    have hf1 : DifferentiableAt ℝ f z :=
      (hf_harm.contDiffOn.contDiffAt (hf_harm.isOpen.mem_nhds hz)).differentiableAt (by norm_num)
    rw [wpJacobian_apply, wpJacobian_apply, complexJacobian_apply, complexJacobian_apply,
      planarWirtingerDeriv_star_comp hf1, planarWirtingerDerivBar_star_comp hf1,
      norm_star, norm_star, show ℘_c (f_c z) = ℘ (f z) by simp [℘_c, f_c]]
    ring
  rw [← (InnerProductSpace.laplacian_congr_nhds h_eq).eq_of_nhds, hboch, hK, hJ]
  ring

/-- Beltrami modulus `m(z) = ‖∂_{\bar z} f(z) / ∂_z f(z)‖` of a planar mapping `f`. -/
noncomputable def wpBeltramiModulus (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖beltramiCoeff f z‖

theorem wpBeltramiModulus_def (f : ℂ → ℂ) (z : ℂ) :
    wpBeltramiModulus f z = ‖beltramiCoeff f z‖ := rfl

@[simp, grind =]
theorem wpBeltramiModulus_apply (f : ℂ → ℂ) (z : ℂ) :
    wpBeltramiModulus f z = ‖planarWirtingerDerivBar f z / planarWirtingerDeriv f z‖ := rfl

theorem wpBeltramiModulus_nonneg (f : ℂ → ℂ) (z : ℂ) : 0 ≤ wpBeltramiModulus f z :=
  norm_nonneg _

/-- Square-root Beltrami modulus `μ(z) = √(m(z))` of a planar mapping `f`, so `μ(z)^2 = m(z)`. -/
noncomputable def wpBeltramiSqrtModulus (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  √(wpBeltramiModulus f z)

theorem wpBeltramiSqrtModulus_def (f : ℂ → ℂ) (z : ℂ) :
    wpBeltramiSqrtModulus f z = √(wpBeltramiModulus f z) := rfl

@[simp, grind =]
theorem wpBeltramiSqrtModulus_sq (f : ℂ → ℂ) (z : ℂ) :
    wpBeltramiSqrtModulus f z ^ 2 = wpBeltramiModulus f z :=
  Real.sq_sqrt (wpBeltramiModulus_nonneg f z)

theorem wpBeltramiSqrtModulus_nonneg (f : ℂ → ℂ) (z : ℂ) :
    0 ≤ wpBeltramiSqrtModulus f z :=
  Real.sqrt_nonneg _

theorem contDiffAt_wpBeltramiModulus {f : ℂ → ℂ} {z : ℂ} (hf3 : ContDiffAt ℝ 3 f z)
    (hfz : planarWirtingerDeriv f z ≠ 0) (hfzb : planarWirtingerDerivBar f z ≠ 0) :
    ContDiffAt ℝ 2 (wpBeltramiModulus f) z ∧ 0 < wpBeltramiModulus f z := by
  have hcd_fz : ContDiffAt ℝ 2 (planarWirtingerDeriv f) z :=
    (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 2) hf3).1
  have hcd_fzb : ContDiffAt ℝ 2 (planarWirtingerDerivBar f) z :=
    (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 2) hf3).2
  have hm_pos : 0 < wpBeltramiModulus f z := by
    rw [wpBeltramiModulus_apply, norm_div]
    exact div_pos (norm_pos_iff.mpr hfzb) (norm_pos_iff.mpr hfz)
  have hdiv : ContDiffAt ℝ 2 (fun w ↦ planarWirtingerDerivBar f w / planarWirtingerDeriv f w) z :=
    contDiffAt_real_div_complex hcd_fzb hcd_fz hfz
  have hsq : ContDiffAt ℝ 2 (fun w ↦ ‖beltramiCoeff f w‖ ^ 2) z :=
    (contDiff_norm_sq ℝ).contDiffAt.comp z hdiv
  have hev : wpBeltramiModulus f =ᶠ[𝓝 z] fun w ↦ √(‖beltramiCoeff f w‖ ^ 2) := by
    filter_upwards with w
    rw [wpBeltramiModulus_def, Real.sqrt_sq (norm_nonneg _)]
  exact ⟨(ContDiffAt.sqrt hsq (sq_pos_of_pos hm_pos).ne').congr_of_eventuallyEq hev, hm_pos⟩

/-- **Bochner formula for `log m`**: where `∂_z f(z) ≠ 0` and `∂_{\bar z} f(z) ≠ 0`,
`Δ (fun w ↦ Real.log (wpBeltramiModulus f w)) z = 2 * K_℘(f z) * J_℘(f)(z)`. -/
theorem laplacian_log_wpBeltramiModulus {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D : Set ℂ}
    (hf_harm : IsWpHarmonicOn ℘ f D) (hf3 : ContDiffOn ℝ 3 f D)
    {z : ℂ} (hz : z ∈ D) (h℘3 : ContDiffAt ℝ 3 ℘ (f z))
    (hfz : planarWirtingerDeriv f z ≠ 0) (hfzb : planarWirtingerDerivBar f z ≠ 0) :
    Δ (fun w ↦ Real.log (wpBeltramiModulus f w)) z =
      2 * conformalGaussCurvature ℘ (f z) * wpJacobian ℘ f z := by
  have hf3z : ContDiffAt ℝ 3 f z := hf3.contDiffAt (hf_harm.isOpen.mem_nhds hz)
  have hcd_fz : ContDiffAt ℝ 2 (planarWirtingerDeriv f) z :=
    (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 2) hf3z).1
  have hcd_fzb : ContDiffAt ℝ 2 (planarWirtingerDerivBar f) z :=
    (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 2) hf3z).2
  have hev_fz : ∀ᶠ w in 𝓝 z, planarWirtingerDeriv f w ≠ 0 :=
    hcd_fz.continuousAt.eventually_ne hfz
  have hev_fzb : ∀ᶠ w in 𝓝 z, planarWirtingerDerivBar f w ≠ 0 :=
    hcd_fzb.continuousAt.eventually_ne hfzb
  have hev_℘ : ∀ᶠ w in 𝓝 z, 0 < ℘ (f w) :=
    hf3z.continuousAt.eventually (h℘3.continuousAt.eventually_const_lt (hf_harm.pos hz))
  have hev_eq : (fun w ↦ (2 : ℝ) * Real.log (wpBeltramiModulus f w)) =ᶠ[𝓝 z]
      (fun w ↦ Real.log (wpAntiholomorphicDerivSq ℘ f w) -
        Real.log (wpHolomorphicDerivSq ℘ f w)) := by
    filter_upwards [hev_fz, hev_fzb, hev_℘] with w hfw hfbw h℘w
    have hnum_pos : 0 < wpAntiholomorphicDerivSq ℘ f w :=
      mul_pos (sq_pos_of_pos h℘w) (sq_pos_of_pos (norm_pos_iff.mpr hfbw))
    have hden_pos : 0 < wpHolomorphicDerivSq ℘ f w :=
      mul_pos (sq_pos_of_pos h℘w) (sq_pos_of_pos (norm_pos_iff.mpr hfw))
    have hsq_m : wpBeltramiModulus f w ^ 2 =
        wpAntiholomorphicDerivSq ℘ f w / wpHolomorphicDerivSq ℘ f w := by
      rw [wpBeltramiModulus_apply, norm_div, div_pow, wpAntiholomorphicDerivSq_apply,
        wpHolomorphicDerivSq_apply]
      field_simp [h℘w.ne']
    rw [show (2 : ℝ) * Real.log (wpBeltramiModulus f w) =
        Real.log (wpBeltramiModulus f w ^ 2) by rw [Real.log_pow]; norm_num,
      hsq_m, Real.log_div hnum_pos.ne' hden_pos.ne']
  have hcd_num : ContDiffAt ℝ 2 (fun w ↦ Real.log (wpAntiholomorphicDerivSq ℘ f w)) z := by
    have hp2 : ContDiffAt ℝ 2 (fun w ↦ ℘ (f w) ^ 2) z :=
      ((h℘3.of_le (by norm_num)).comp z (hf3z.of_le (by norm_num))).pow 2
    have hns : ContDiffAt ℝ 2 (fun w ↦ ‖planarWirtingerDerivBar f w‖ ^ 2) z :=
      (contDiff_norm_sq ℝ).contDiffAt.comp z hcd_fzb
    exact ContDiffAt.log (hp2.mul hns)
      (mul_pos (sq_pos_of_pos (hf_harm.pos hz)) (sq_pos_of_pos (norm_pos_iff.mpr hfzb))).ne'
  have hcd_den : ContDiffAt ℝ 2 (fun w ↦ Real.log (wpHolomorphicDerivSq ℘ f w)) z := by
    have hp2 : ContDiffAt ℝ 2 (fun w ↦ ℘ (f w) ^ 2) z :=
      ((h℘3.of_le (by norm_num)).comp z (hf3z.of_le (by norm_num))).pow 2
    have hns : ContDiffAt ℝ 2 (fun w ↦ ‖planarWirtingerDeriv f w‖ ^ 2) z :=
      (contDiff_norm_sq ℝ).contDiffAt.comp z hcd_fz
    exact ContDiffAt.log (hp2.mul hns)
      (mul_pos (sq_pos_of_pos (hf_harm.pos hz)) (sq_pos_of_pos (norm_pos_iff.mpr hfz))).ne'
  obtain ⟨hcd_norm, hm_pos⟩ := contDiffAt_wpBeltramiModulus hf3z hfz hfzb
  have hcd_m : ContDiffAt ℝ 2 (fun w ↦ Real.log (wpBeltramiModulus f w)) z :=
    ContDiffAt.log hcd_norm hm_pos.ne'
  have hlap := (InnerProductSpace.laplacian_congr_nhds hev_eq).eq_of_nhds
  rw [show (fun w ↦ (2 : ℝ) * Real.log (wpBeltramiModulus f w)) =
      (2 : ℝ) • fun w ↦ Real.log (wpBeltramiModulus f w) from rfl,
    InnerProductSpace.laplacian_smul 2 hcd_m, smul_eq_mul,
    show (fun w ↦ Real.log (wpAntiholomorphicDerivSq ℘ f w) -
      Real.log (wpHolomorphicDerivSq ℘ f w)) =
      (fun w ↦ Real.log (wpAntiholomorphicDerivSq ℘ f w)) -
        (fun w ↦ Real.log (wpHolomorphicDerivSq ℘ f w)) from rfl,
    hcd_num.laplacian_sub hcd_den,
    laplacian_log_wpAntiholomorphicDerivSq hf_harm hf3 hz h℘3 hfzb,
    laplacian_log_wpHolomorphicDerivSq hf_harm hf3 hz h℘3 hfz] at hlap
  linarith

/-- **Bochner formula for `log μ`** (`μ = √m`): where `∂_z f(z) ≠ 0` and `∂_{\bar z} f(z) ≠ 0`,
`Δ (fun w ↦ Real.log (wpBeltramiSqrtModulus f w)) z = K_℘(f z) * J_℘(f)(z)`. -/
theorem laplacian_log_wpBeltramiSqrtModulus {℘ : ℂ → ℝ} {f : ℂ → ℂ} {D : Set ℂ}
    (hf_harm : IsWpHarmonicOn ℘ f D) (hf3 : ContDiffOn ℝ 3 f D)
    {z : ℂ} (hz : z ∈ D) (h℘3 : ContDiffAt ℝ 3 ℘ (f z))
    (hfz : planarWirtingerDeriv f z ≠ 0) (hfzb : planarWirtingerDerivBar f z ≠ 0) :
    Δ (fun w ↦ Real.log (wpBeltramiSqrtModulus f w)) z =
      conformalGaussCurvature ℘ (f z) * wpJacobian ℘ f z := by
  have hf3z : ContDiffAt ℝ 3 f z := hf3.contDiffAt (hf_harm.isOpen.mem_nhds hz)
  have hcd_fz : ContDiffAt ℝ 2 (planarWirtingerDeriv f) z :=
    (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 2) hf3z).1
  have hcd_fzb : ContDiffAt ℝ 2 (planarWirtingerDerivBar f) z :=
    (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 2) hf3z).2
  have hev_fz : ∀ᶠ w in 𝓝 z, planarWirtingerDeriv f w ≠ 0 :=
    hcd_fz.continuousAt.eventually_ne hfz
  have hev_fzb : ∀ᶠ w in 𝓝 z, planarWirtingerDerivBar f w ≠ 0 :=
    hcd_fzb.continuousAt.eventually_ne hfzb
  have hev_eq : (fun w ↦ (2 : ℝ) * Real.log (wpBeltramiSqrtModulus f w)) =ᶠ[𝓝 z]
      fun w ↦ Real.log (wpBeltramiModulus f w) := by
    filter_upwards [hev_fz, hev_fzb] with w hfw hfbw
    rw [show (2 : ℝ) * Real.log (wpBeltramiSqrtModulus f w) =
        Real.log (wpBeltramiSqrtModulus f w ^ 2) by rw [Real.log_pow]; norm_num,
      wpBeltramiSqrtModulus_sq]
  obtain ⟨hcd_norm, hm_pos⟩ := contDiffAt_wpBeltramiModulus hf3z hfz hfzb
  have hμ_pos : 0 < wpBeltramiSqrtModulus f z := Real.sqrt_pos.mpr hm_pos
  have hcd_μ : ContDiffAt ℝ 2 (fun w ↦ Real.log (wpBeltramiSqrtModulus f w)) z :=
    ContDiffAt.log (ContDiffAt.sqrt hcd_norm hm_pos.ne') hμ_pos.ne'
  have hlap := (InnerProductSpace.laplacian_congr_nhds hev_eq).eq_of_nhds
  rw [show (fun w ↦ (2 : ℝ) * Real.log (wpBeltramiSqrtModulus f w)) =
      (2 : ℝ) • fun w ↦ Real.log (wpBeltramiSqrtModulus f w) from rfl,
    InnerProductSpace.laplacian_smul 2 hcd_μ, smul_eq_mul,
    laplacian_log_wpBeltramiModulus hf_harm hf3 hz h℘3 hfz hfzb] at hlap
  linarith

end WpHarmonicBochner

/-! ### Part 4: Schoen–Yau (1997) zero-order factorization (`Proposition \ref{prop2}`) -/

section SchoenYauFactorization

/-- **Local similarity factorization for `C¹` solutions of `∂_{\bar z} u = a u`** with
continuous coefficient `a` on an open set `D`. Uses the Cauchy transform `TauCeti.cauchyTransform`,
`W^{1,4}_loc` Morrey embedding (`TauCeti.MemWkpLoc.continuousOn_preciseRepresentative`), weak
Leibniz rule (`TauCeti.HasWeakFDerivOn.bilin_of_memLpLoc`), and Weyl's lemma
(`TauCeti.HasWeakConjWirtingerDerivOn.differentiableOn`). -/
theorem hasSimilarityFactorizationAt_of_planarWirtingerDerivBar_eq_mul
    {D : Set ℂ} (hD : IsOpen D) {u a : ℂ → ℂ} (hu : ContDiffOn ℝ 1 u D)
    (ha : ContinuousOn a D) (heq : ∀ w ∈ D, planarWirtingerDerivBar u w = a w * u w)
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) :
    TauCeti.HasSimilarityFactorizationAt u z₀ := by
  obtain ⟨r, hr, hrD⟩ := nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hz₀)
  let B : Opens ℂ := ⟨ball z₀ r, isOpen_ball⟩
  have hBD : (B : Set ℂ) ⊆ D := ball_subset_closedBall.trans hrD
  let f : ℂ → ℂ := (ball z₀ r).indicator a
  have hf_supp : Function.support f ⊆ closedBall z₀ r := fun w hw ↦ by
    by_contra hnc
    exact hw (indicator_of_notMem (fun hwb ↦ hnc (ball_subset_closedBall hwb)) a)
  have ha_cont : ContinuousOn a (closedBall z₀ r) := ha.mono hrD
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn ha_cont
  have hf_ae : AEStronglyMeasurable f (volume.restrict (closedBall z₀ r)) :=
    (ha_cont.aestronglyMeasurable measurableSet_closedBall).indicator measurableSet_ball
  have hf_memLp : MemLp f 4 (volume.restrict (closedBall z₀ r)) := by
    have : IsFiniteMeasure (volume.restrict (closedBall z₀ r)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    refine MemLp.of_bound hf_ae (max M 0) (ae_restrict_of_forall_mem measurableSet_closedBall
      fun w hw ↦ ?_)
    by_cases hwb : w ∈ ball z₀ r
    · simp only [f, indicator_of_mem hwb]
      exact (hM w hw).trans (le_max_left _ _)
    · simp [f, hwb]
  let r₀ : ℝ≥0 := ⟨r, hr.le⟩
  let T : ℂ → ℂ := TauCeti.cauchyTransform f
  have hT_weak0 : TauCeti.HasWeakConjWirtingerDerivOn volume B T f :=
    TauCeti.hasWeakConjWirtingerDerivOn_cauchyTransform_of_memLp (c := z₀) (r := r₀) (p := 4)
      (by norm_num) hf_memLp hf_supp B
  have hfa : f =ᵐ[volume.restrict B] a :=
    ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ by simp [f, hw]
  have hT_weak : TauCeti.HasWeakConjWirtingerDerivOn volume B T a :=
    hT_weak0.congr_ae_deriv hfa
  have hT_loc : TauCeti.MemLpLoc 4 B T := by
    rw [TauCeti.memLpLoc_iff]
    intro K hKB hKc
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall z₀
    have hR0 : 0 ≤ max R 0 := le_max_right _ _
    exact (TauCeti.memLp_cauchyTransform (c := z₀) (r := r₀) (R := ⟨max R 0, hR0⟩) (by norm_num)
      hf_memLp hf_supp).mono_measure
      (Measure.restrict_mono (hR.trans (closedBall_subset_closedBall (le_max_left R 0))) le_rfl)
  have ha_loc : TauCeti.MemLpLoc 4 B a := (ha.mono hBD).memLpLoc
  have hT_w14 : TauCeti.MemWkpLoc 4 B 1 T :=
    hT_weak.memWkpLoc_one (by norm_num) (by norm_num) hT_loc ha_loc
  let g : ℂ → ℂ := TauCeti.MeasureTheory.preciseRepresentative volume T
  have hg_cont : ContinuousOn g B :=
    hT_w14.continuousOn_preciseRepresentative (by norm_num)
  have hTg : T =ᵐ[volume.restrict B] g :=
    hT_loc.ae_eq_preciseRepresentative (by norm_num)
  have hg_w14 : TauCeti.MemWkpLoc 4 B 1 g := hT_w14.congr_ae hTg
  have hg_weak : TauCeti.HasWeakConjWirtingerDerivOn volume B g a := hT_weak.congr_ae hTg
  obtain ⟨Dg, hDg, hDg_w⟩ := hg_w14.exists_weakFDeriv_of_isOpen
  have hDg_loc : TauCeti.MemLpLoc 4 B Dg := TauCeti.memWkpLoc_zero_iff.mp hDg_w
  have hDg_ae : (fun z ↦ (2 : ℂ)⁻¹ • (Dg z 1 + Complex.I • Dg z Complex.I)) =ᵐ[volume.restrict B]
      a := (hDg.hasWeakConjWirtingerDerivOn).ae_eq hg_weak
  let E_fun : ℂ → ℂ := fun w ↦ Complex.exp (-w)
  have hE_cd : ContDiff ℝ 1 E_fun :=
    (Complex.contDiff_exp.comp (contDiff_neg : ContDiff ℂ 1 _)).restrict_scalars ℝ
  have hE_fd (w v : ℂ) : fderiv ℝ E_fun w v = -Complex.exp (-w) * v := by
    have hd : HasDerivAt E_fun (-Complex.exp (-w)) w := by
      simpa only [Function.comp_def, E_fun, mul_neg, mul_one] using
        (Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)
    rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [smul_eq_mul, mul_comm]
  let E : ℂ → ℂ := fun z ↦ Complex.exp (-g z)
  let DE : ℂ → ℂ →L[ℝ] ℂ := fun z ↦ (fderiv ℝ E_fun (g z)).comp (Dg z)
  have hExp_weak : TauCeti.HasWeakFDerivOn volume B E DE := hDg.contDiff_comp hg_cont hE_cd
  have hExp_cont : ContinuousOn E B :=
    (Complex.continuous_exp.comp continuous_neg).comp_continuousOn hg_cont
  have hExp_loc : TauCeti.MemLpLoc ((4 : ℝ≥0) : ℝ≥0∞).conjExponent B E :=
    hExp_cont.memLpLoc
  have hDExp_loc : TauCeti.MemLpLoc 4 B DE := by
    rw [TauCeti.memLpLoc_iff]
    intro K hKB hKc
    have hDf_cont : ContinuousOn (fun z ↦ fderiv ℝ E_fun (g z)) K :=
      ((hE_cd.continuous_fderiv one_ne_zero).comp_continuousOn hg_cont).mono hKB
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hDf_cont
    have hDgK : MemLp Dg 4 (volume.restrict K) := TauCeti.memLpLoc_iff.mp hDg_loc K hKB hKc
    have hDE_ae : AEStronglyMeasurable DE (volume.restrict K) := by
      have h1 : AEStronglyMeasurable (fun z ↦ fderiv ℝ E_fun (g z)) (volume.restrict K) :=
        hDf_cont.aestronglyMeasurable hKc.measurableSet
      exact (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).continuous₂.comp_aestronglyMeasurable₂
        h1 hDgK.aestronglyMeasurable
    refine ((hDgK.const_smul (max C 0)).mono hDE_ae ?_)
    filter_upwards [ae_restrict_mem hKc.measurableSet] with w hw
    calc ‖DE w‖ ≤ ‖fderiv ℝ E_fun (g w)‖ * ‖Dg w‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (max C 0) * ‖Dg w‖ := mul_le_mul_of_nonneg_right ((hC w hw).trans (le_max_left _ _))
          (norm_nonneg _)
      _ = ‖(max C 0 : ℝ) • Dg w‖ := by
          rw [norm_smul, Real.norm_of_nonneg (le_max_right _ _)]
  have huB : ContDiffOn ℝ 1 u B := hu.mono hBD
  have hu_loc : TauCeti.MemLpLoc 4 B u := huB.continuousOn.memLpLoc
  have hDu_cont : ContinuousOn (fderiv ℝ u) B :=
    (huB.continuousOn_fderivWithin B.isOpen.uniqueDiffOn le_rfl).congr fun w hw ↦
      (fderivWithin_of_isOpen B.isOpen hw).symm
  have hDu_loc : TauCeti.MemLpLoc 4 B (fderiv ℝ u) := hDu_cont.memLpLoc
  have hu_weak : TauCeti.HasWeakFDerivOn volume B u (fderiv ℝ u) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      (hDu_loc.locallyIntegrableOn (by norm_num) B.isOpen.isLocallyClosed) fun w hw ↦
      (huB.differentiableOn one_ne_zero w hw).differentiableAt (B.isOpen.mem_nhds hw)
  let σ : ℂ → ℂ := fun z ↦ E z * u z
  let mulB : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
  have hσ_weakF := TauCeti.HasWeakFDerivOn.bilin_of_memLpLoc mulB (p := (4 : ℝ≥0)) (q := (4 : ℝ≥0))
    (by norm_num) (by norm_num) le_rfl hExp_weak hExp_loc hDExp_loc hu_weak hu_loc hDu_loc
  have hσ_weakBar := hσ_weakF.hasWeakConjWirtingerDerivOn
  have hσ_zero :
      (fun z ↦ (2 : ℂ)⁻¹ •
          ((mulB.precompL ℂ (DE z) (u z) + mulB.precompR ℂ (E z) (fderiv ℝ u z)) 1 +
            Complex.I •
              (mulB.precompL ℂ (DE z) (u z) + mulB.precompR ℂ (E z) (fderiv ℝ u z)) Complex.I)) =ᵐ[
          volume.restrict B] 0 := by
    have hB_ae : ∀ᵐ z ∂(volume.restrict B), z ∈ (B : Set ℂ) :=
      ae_restrict_mem B.isOpen.measurableSet
    filter_upwards [hDg_ae, hB_ae] with z hz_dg hzB
    simp only [Pi.zero_apply, add_apply, ContinuousLinearMap.precompL_apply,
      ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply, mulB,
      ContinuousLinearMap.mul_apply', smul_eq_mul, DE, ContinuousLinearMap.comp_apply, hE_fd]
    have h1 : (2 : ℂ)⁻¹ * (-Complex.exp (-g z) * Dg z 1 * u z + E z * fderiv ℝ u z 1 +
        Complex.I * (-Complex.exp (-g z) * Dg z Complex.I * u z + E z * fderiv ℝ u z Complex.I)) =
        E z * (-((2 : ℂ)⁻¹ * (Dg z 1 + Complex.I * Dg z Complex.I)) * u z +
          planarWirtingerDerivBar u z) := by
      rw [planarWirtingerDerivBar_eq_fderiv]
      dsimp only [E]
      ring
    rw [h1, show (2 : ℂ)⁻¹ * (Dg z 1 + Complex.I * Dg z Complex.I) =
      (2 : ℂ)⁻¹ • (Dg z 1 + Complex.I • Dg z Complex.I) by simp [smul_eq_mul], hz_dg,
      heq z (hBD hzB)]
    ring
  have hσ_hol : DifferentiableOn ℂ σ B :=
    (hσ_weakBar.congr_ae_deriv hσ_zero).differentiableOn (hExp_cont.mul huB.continuousOn)
  let Φ : ℂ → ℂ →L[ℝ] ℂ := fun z ↦ Complex.exp (g z) • ContinuousLinearMap.id ℝ ℂ
  have hΦ_cont : ContinuousOn Φ B :=
    (Complex.continuous_exp.comp_continuousOn hg_cont).smul continuousOn_const
  have hΦ_unit : IsUnit (Φ z₀) := by
    refine ⟨⟨Φ z₀, Complex.exp (-g z₀) • ContinuousLinearMap.id ℝ ℂ, ?_, ?_⟩, rfl⟩
    · ext v
      simp [Φ, ← mul_assoc, ← Complex.exp_add]
    · ext v
      simp [Φ, ← mul_assoc, ← Complex.exp_add]
  refine TauCeti.HasSimilarityFactorizationAt.of_eqOn_ball hr hΦ_cont hΦ_unit hσ_hol fun z _ ↦ ?_
  simp [Φ, σ, E, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]

/-- Conformal-weighted holomorphic section `℘(h z) * ∂_z h(z)` of a planar mapping `h`. -/
noncomputable def wpHolomorphicSection (℘ : ℂ → ℝ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  (℘ (h z) : ℂ) * planarWirtingerDeriv h z

/-- Conformal-weighted antiholomorphic section `℘(h z) * star (∂_{\bar z} h(z))` of `h`. -/
noncomputable def wpAntiholomorphicSection (℘ : ℂ → ℝ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  (℘ (h z) : ℂ) * star (planarWirtingerDerivBar h z)

private lemma continuousAt_planarWirtingerDeriv_ofReal_wp {℘ : ℂ → ℝ} {h : ℂ → ℂ} {D : Set ℂ}
    (hh : IsWpHarmonicOn ℘ h D) {w : ℂ} (hw : w ∈ D) :
    ContinuousAt (fun y ↦ planarWirtingerDeriv (fun z ↦ (℘ z : ℂ)) (h y)) w ∧
      ContinuousAt (fun y ↦ (℘ (h y) : ℂ)) w := by
  have hw_cd := hh.contDiffOn.contDiffAt (hh.isOpen.mem_nhds hw)
  have h℘1 := hh.contDiffAt_weight hw
  have h℘c : ContDiffAt ℝ 1 (fun y ↦ (℘ y : ℂ)) (h w) :=
    ofRealCLM.contDiff.contDiffAt.comp (h w) h℘1
  have h℘_fd : ContinuousAt (fderiv ℝ (fun y ↦ (℘ y : ℂ))) (h w) :=
    h℘c.continuousAt_fderiv one_ne_zero
  have h℘_dz : ContinuousAt (planarWirtingerDeriv (fun y ↦ (℘ y : ℂ))) (h w) := by
    have heq : planarWirtingerDeriv (fun y ↦ (℘ y : ℂ)) =
        fun y ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (fun y ↦ (℘ y : ℂ)) y 1 -
          Complex.I * fderiv ℝ (fun y ↦ (℘ y : ℂ)) y Complex.I) :=
      funext (planarWirtingerDeriv_eq_fderiv _)
    rw [heq]
    exact continuousAt_const.mul
      (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.continuousAt.comp h℘_fd).sub
        (continuousAt_const.mul
          ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.continuousAt.comp h℘_fd)))
  have h℘_cont : ContinuousAt (fun y : ℂ ↦ (℘ y : ℂ)) (h w) :=
    ofRealCLM.continuous.continuousAt.comp h℘1.continuousAt
  exact ⟨h℘_dz.comp hw_cd.continuousAt, h℘_cont.comp hw_cd.continuousAt⟩

/-- **Schoen–Yau (1997) `Proposition \ref{prop2}` (holomorphic derivative factorization)**:
for any `C²` `wp`-harmonic map `h` on an open set `D`, `∂_z h` admits a local similarity
factorization at every point `z₀ ∈ D`. -/
theorem hasSimilarityFactorizationAt_planarWirtingerDeriv_of_isWpHarmonicOn
    {℘ : ℂ → ℝ} {h : ℂ → ℂ} {D : Set ℂ} (hh : IsWpHarmonicOn ℘ h D) {z₀ : ℂ} (hz₀ : z₀ ∈ D) :
    TauCeti.HasSimilarityFactorizationAt (planarWirtingerDeriv h) z₀ := by
  let a : ℂ → ℂ := fun w ↦
    -(2 * planarWirtingerDeriv (fun y ↦ (℘ y : ℂ)) (h w) / (℘ (h w) : ℂ)) *
      planarWirtingerDerivBar h w
  have hu_cd : ContDiffOn ℝ 1 (planarWirtingerDeriv h) D := fun w hw ↦
    (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 1)
      (hh.contDiffOn.contDiffAt (hh.isOpen.mem_nhds hw))).1.contDiffWithinAt
  have ha_cont : ContinuousOn a D := fun w hw ↦ by
    obtain ⟨h℘_dz, h℘_c⟩ := continuousAt_planarWirtingerDeriv_ofReal_wp hh hw
    have hfzb_cont : ContinuousAt (planarWirtingerDerivBar h) w :=
      (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 1)
        (hh.contDiffOn.contDiffAt (hh.isOpen.mem_nhds hw))).2.continuousAt
    exact (((continuousAt_const.mul h℘_dz).div h℘_c
      (ofReal_ne_zero.mpr (hh.pos hw).ne')).neg.mul hfzb_cont).continuousWithinAt
  refine hasSimilarityFactorizationAt_of_planarWirtingerDerivBar_eq_mul hh.isOpen hu_cd ha_cont
    (fun w hw ↦ ?_) hz₀
  have hw2 := hh.contDiffOn.contDiffAt (hh.isOpen.mem_nhds hw)
  rw [← planarWirtingerDeriv_planarWirtingerDerivBar_commAt hw2]
  linear_combination hh.2.2.2 w hw

/-- **Schoen–Yau (1997) `Proposition \ref{prop2}` (antiholomorphic derivative factorization)**:
for any `C²` `wp`-harmonic map `h` on an open set `D`, `star ∘ ∂_{\bar z} h` admits a local
similarity factorization at every point `z₀ ∈ D`. -/
theorem hasSimilarityFactorizationAt_star_planarWirtingerDerivBar_of_isWpHarmonicOn
    {℘ : ℂ → ℝ} {h : ℂ → ℂ} {D : Set ℂ} (hh : IsWpHarmonicOn ℘ h D) {z₀ : ℂ} (hz₀ : z₀ ∈ D) :
    TauCeti.HasSimilarityFactorizationAt (fun w ↦ star (planarWirtingerDerivBar h w)) z₀ := by
  let v : ℂ → ℂ := fun w ↦ star (planarWirtingerDerivBar h w)
  let b : ℂ → ℂ := fun w ↦
    -(2 * star (planarWirtingerDeriv (fun y ↦ (℘ y : ℂ)) (h w)) / (℘ (h w) : ℂ)) *
      star (planarWirtingerDeriv h w)
  have hv_cd : ContDiffOn ℝ 1 v D := fun w hw ↦
    (conjCLE.contDiff.contDiffAt.comp w (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 1)
      (hh.contDiffOn.contDiffAt (hh.isOpen.mem_nhds hw))).2).contDiffWithinAt
  have hb_cont : ContinuousOn b D := fun w hw ↦ by
    obtain ⟨h℘_dz, h℘_c⟩ := continuousAt_planarWirtingerDeriv_ofReal_wp hh hw
    have hfz_cont : ContinuousAt (planarWirtingerDeriv h) w :=
      (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 1)
        (hh.contDiffOn.contDiffAt (hh.isOpen.mem_nhds hw))).1.continuousAt
    exact (((continuousAt_const.mul (conjCLE.continuousAt.comp h℘_dz)).div h℘_c
      (ofReal_ne_zero.mpr (hh.pos hw).ne')).neg.mul
      (conjCLE.continuousAt.comp hfz_cont)).continuousWithinAt
  refine hasSimilarityFactorizationAt_of_planarWirtingerDerivBar_eq_mul hh.isOpen hv_cd hb_cont
    (fun w hw ↦ ?_) hz₀
  have hw2 := hh.contDiffOn.contDiffAt (hh.isOpen.mem_nhds hw)
  have hfzb_diff : DifferentiableAt ℝ (planarWirtingerDerivBar h) w :=
    (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 1) hw2).2.differentiableAt one_ne_zero
  rw [show planarWirtingerDerivBar v w = star (planarWirtingerDeriv (planarWirtingerDerivBar h) w)
      from planarWirtingerDerivBar_star_comp hfzb_diff]
  have hstar := congrArg star (hh.2.2.2 w hw)
  simp only [map_zero, map_add, map_mul, map_div₀, map_ofNat, RCLike.star_def, conj_ofReal]
    at hstar
  simp only [RCLike.star_def, v, b]
  linear_combination hstar

private lemma exists_analyticOrderAt_of_wpSection {℘ : ℂ → ℝ} {h ξ : ℂ → ℂ} {D : Set ℂ}
    (hconn : IsPreconnected D) (hh : IsWpHarmonicOn ℘ h D) (hcont : ContinuousOn ξ D)
    (hfac : ∀ w ∈ D, ξ w = 0 → TauCeti.HasSimilarityFactorizationAt ξ w) :
    EqOn ξ 0 D ∨
      ({z | ξ z ≠ 0} ∈ codiscreteWithin D ∧
        ∀ z₀ ∈ D, ξ z₀ = 0 →
          ∃ n : ℕ, 0 < n ∧
            (ξ =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ n) ∧
            ((fun z ↦ (℘ (h z) : ℂ) * ξ z) =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ n)) := by
  by_cases hne : ∃ w ∈ D, ξ w ≠ 0
  · refine Or.inr ⟨TauCeti.setOf_ne_zero_mem_codiscreteWithin_of_hasSimilarityFactorizationAt
      hh.isOpen hconn hcont hfac hne, fun z₀ hz₀ h0 ↦ ?_⟩
    obtain ⟨n, hn_pos, hθ, _⟩ :=
      TauCeti.exists_analyticOrderAt_eq_of_hasSimilarityFactorizationAt hh.isOpen hconn hcont
        hfac hne hz₀ h0
    refine ⟨n, hn_pos, hθ, ?_⟩
    have h℘_cont : ContinuousAt (fun w ↦ ℘ (h w)) z₀ :=
      (hh.contDiffAt_weight hz₀).continuousAt.comp
        (hh.contDiffOn.contDiffAt (hh.isOpen.mem_nhds hz₀)).continuousAt
    have hp0 : 0 < ℘ (h z₀) := hh.pos hz₀
    have h_up : ∀ᶠ w in 𝓝 z₀, ‖(℘ (h w) : ℂ)‖ ≤ (℘ (h z₀) + 1) * ‖(1 : ℂ)‖ := by
      filter_upwards [h℘_cont.eventually_lt_const (by linarith : ℘ (h z₀) < ℘ (h z₀) + 1),
        h℘_cont.eventually_const_lt hp0] with w hw1 hw2
      simp [Real.norm_of_nonneg hw2.le, hw1.le]
    have h_dn : ∀ᶠ w in 𝓝 z₀, ‖(1 : ℂ)‖ ≤ (2 / ℘ (h z₀)) * ‖(℘ (h w) : ℂ)‖ := by
      filter_upwards [h℘_cont.eventually_const_lt (half_lt_self hp0)] with w hw
      have hpos : 0 < ℘ (h w) := (half_pos hp0).trans hw
      simp only [norm_one, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      have hle : ℘ (h z₀) / 2 ≤ ℘ (h w) := hw.le
      calc 1 = (2 / ℘ (h z₀)) * (℘ (h z₀) / 2) := by field_simp [hp0.ne']
        _ ≤ (2 / ℘ (h z₀)) * ℘ (h w) := by gcongr
    have hθ_wp : (fun w ↦ (℘ (h w) : ℂ)) =Θ[𝓝 z₀] fun _ ↦ (1 : ℂ) :=
      ⟨IsBigO.of_bound (℘ (h z₀) + 1) h_up, IsBigO.of_bound (2 / ℘ (h z₀)) h_dn⟩
    simpa only [one_mul] using hθ_wp.mul hθ
  · push Not at hne
    exact Or.inl hne

/-- **Schoen–Yau `Proposition \ref{prop2}` (dichotomy and positive order for `℘(h) ∂_z h`)**:
on an open connected (or preconnected) domain `D`, for a `C²` `wp`-harmonic map `h`, either
`∂_z h` vanishes identically on `D`, or the zeros of `∂_z h` are isolated in `D` and at every zero
`z₀ ∈ D` there exists `n ≥ 1` such that `wpHolomorphicSection ℘ h z =Θ[𝓝 z₀] (z - z₀)^n`. -/
theorem exists_analyticOrderAt_wpHolomorphicSection_of_isWpHarmonicOn
    {℘ : ℂ → ℝ} {h : ℂ → ℂ} {D : Set ℂ} (hconn : IsPreconnected D)
    (hh : IsWpHarmonicOn ℘ h D) :
    EqOn (planarWirtingerDeriv h) 0 D ∨
      ({z | planarWirtingerDeriv h z ≠ 0} ∈ codiscreteWithin D ∧
        ∀ z₀ ∈ D, planarWirtingerDeriv h z₀ = 0 →
          ∃ n : ℕ, 0 < n ∧
            (planarWirtingerDeriv h =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ n) ∧
            (wpHolomorphicSection ℘ h =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ n)) :=
  exists_analyticOrderAt_of_wpSection hconn hh
    (fun _ hw ↦ (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 1)
      (hh.contDiffOn.contDiffAt (hh.isOpen.mem_nhds hw))).1.continuousAt.continuousWithinAt)
    (fun _ hw _ ↦ hasSimilarityFactorizationAt_planarWirtingerDeriv_of_isWpHarmonicOn hh hw)

/-- **Schoen–Yau `Proposition \ref{prop2}` (dichotomy and positive order for
`℘(h) star (∂_{\bar z} h)`)**:
on an open connected (or preconnected) domain `D`, for a `C²` `wp`-harmonic map `h`, either
`∂_{\bar z} h` vanishes identically on `D`, or its zeros are isolated in `D` and at every zero
`z₀ ∈ D` there exists `n ≥ 1` such that `wpAntiholomorphicSection ℘ h z =Θ[𝓝 z₀] (z - z₀)^n`. -/
theorem exists_analyticOrderAt_wpAntiholomorphicSection_of_isWpHarmonicOn
    {℘ : ℂ → ℝ} {h : ℂ → ℂ} {D : Set ℂ} (hconn : IsPreconnected D)
    (hh : IsWpHarmonicOn ℘ h D) :
    EqOn (planarWirtingerDerivBar h) 0 D ∨
      ({z | planarWirtingerDerivBar h z ≠ 0} ∈ codiscreteWithin D ∧
        ∀ z₀ ∈ D, planarWirtingerDerivBar h z₀ = 0 →
          ∃ n : ℕ, 0 < n ∧
            (planarWirtingerDerivBar h =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ n) ∧
            (wpAntiholomorphicSection ℘ h =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ n)) := by
  have hres := exists_analyticOrderAt_of_wpSection hconn hh
    (ξ := fun w ↦ star (planarWirtingerDerivBar h w))
    (fun _ hw ↦ (conjCLE.continuousAt.comp (contDiffAt_planarWirtingerDeriv_of_contDiffAt (m := 1)
      (hh.contDiffOn.contDiffAt (hh.isOpen.mem_nhds hw))).2.continuousAt).continuousWithinAt)
    (fun _ hw _ ↦ hasSimilarityFactorizationAt_star_planarWirtingerDerivBar_of_isWpHarmonicOn hh hw)
  rcases hres with hzero | ⟨hiso, hord⟩
  · exact Or.inl fun w hw ↦ star_eq_zero.mp (hzero hw)
  · refine Or.inr ⟨?_, fun z₀ hz₀ h0 ↦ ?_⟩
    · simpa only [ne_eq, star_eq_zero] using hiso
    · obtain ⟨n, hn, hθ, hsec⟩ := hord z₀ hz₀ (by simp [h0])
      refine ⟨n, hn, ?_, hsec⟩
      rw [← isTheta_norm_left] at hθ ⊢
      simpa only [norm_star] using hθ

end SchoenYauFactorization

end Complex

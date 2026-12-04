/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import PaperLib.Probability.Diffusion.Generator

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Foster–Lyapunov Invariant Probability Measures on Locally Compact Spaces

This module establishes Krylov–Bogoliubov / geometric Hahn–Banach existence and stationary moment
bounds for infinitesimally invariant Borel probability measures on locally compact $\sigma$-compact
Hausdorff spaces under a Foster–Lyapunov drift condition and a positive maximum principle, together
with one-dimensional diffusion specializations and separating witnesses. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General Foster–Lyapunov invariant measure existence**
   (`ProbabilityTheory.exists_invariant_probMeasure_of_fosterLyapunov`): Hahn–Banach separation on
   $C(\mathrm{OnePoint}\,E, \mathbb{R})$, Riesz–Markov–Kakutani representation on
   $C_c(E, \mathbb{R})$, and Urysohn compact-exhaustion cutoffs yield a Borel probability measure
   $\mu$ annihilating $L(\mathcal{D})$ with $L_V \in L^1(\mu)$ and
   $\int_E (D_0 - L_V)\,\mathrm{d}\mu \le D_0$.
2. **Foster–Lyapunov stationary moment corollary**
   (`ProbabilityTheory.integrable_and_integral_le_of_fosterLyapunov`): any non-negative
   $\mu$-almost everywhere strongly measurable observable $f$ satisfying $L_V \le -f + D_0$ belongs
   to $L^1(\mu)$ with $\int_E f\,\mathrm{d}\mu \le D_0$.
3. **One-dimensional diffusion specialization and witnesses**
   (`ProbabilityTheory.exists_invariant_probMeasure_diffusionGenerator`,
   `ProbabilityTheory.exists_invariant_probMeasure_cubic_confining`,
   `ProbabilityTheory.not_exists_invariant_probMeasure_const_drift`): specialization to
   `ProbabilityTheory.diffusionGenerator` on $C_c^2(\mathbb{R})$, cubic confining witness
   ($b(x) = -x^3$, $a(x) = 1$, $\int_{\mathbb{R}} x^4\,\mathrm{d}\mu \le \frac{1}{2}$), and
   constant-drift sharpness witness ($b(x) = 1$, $a(x) = 1$).

## Main results

* `ProbabilityTheory.exists_invariant_probMeasure_of_fosterLyapunov`: invariant probability measure
  existence and Lyapunov drift bound on locally compact $\sigma$-compact Hausdorff spaces.
* `ProbabilityTheory.integrable_and_integral_le_of_fosterLyapunov`: stationary $L^1$ moment bound
  for dominated non-negative observables.
* `ProbabilityTheory.exists_invariant_probMeasure_diffusionGenerator`: one-dimensional
  variance-form diffusion specialization on $C_c^2(\mathbb{R})$.
* `ProbabilityTheory.exists_invariant_probMeasure_cubic_confining`: positive confining witness with
  $b(x) = -x^3$, $a(x) = 1$, and $\int_{\mathbb{R}} x^4\,\mathrm{d}\mu \le \frac{1}{2}$.
* `ProbabilityTheory.not_exists_invariant_probMeasure_const_drift`: negative sharpness obstruction
  for constant drift $b(x) = 1$, $a(x) = 1$.

## References

* S. P. Meyn and R. L. Tweedie, *Stability of Markovian processes III: Foster–Lyapunov criteria for
  continuous-time processes*, Adv. in Appl. Probab. (1993), `doi:10.1017/s0001867800025532`.
* G. O. Roberts and R. L. Tweedie, *Exponential Convergence of Langevin Distributions and Their
  Discrete Approximations*, Bernoulli (1996), `doi:10.2307/3318418`.
* S. Meyn, R. L. Tweedie, and P. W. Glynn, *Markov Chains and Stochastic Stability*, Cambridge
  University Press, 2009, `doi:10.1017/cbo9780511626630`.
* V. Bogachev, N. Krylov, M. Röckner, and S. Shaposhnikov, *Fokker–Planck–Kolmogorov Equations*,
  American Mathematical Society, 2015, `doi:10.1090/surv/207`.

## Tags

Foster–Lyapunov criterion, invariant probability measure, diffusion generator,
positive maximum principle, Riesz–Markov–Kakutani
-/

public section

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal CompactlySupported

namespace ProbabilityTheory

section GeneralFosterLyapunov

private noncomputable def extendZeroOnePoint {E : Type*} [TopologicalSpace E] (f : C_c(E, ℝ)) :
    C(OnePoint E, ℝ) :=
  OnePoint.continuousMapMk f.toContinuousMap 0 <| by
    have hmem : (tsupport (f : E → ℝ))ᶜ ∈ coclosedCompact E :=
      f.hasCompactSupport.compl_mem_coclosedCompact_of_isClosed (isClosed_tsupport _)
    have hev : (fun x ↦ f x) =ᶠ[coclosedCompact E] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset hmem fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx
    exact tendsto_const_nhds.congr' hev.symm

private lemma extendZeroOnePoint_some {E : Type*} [TopologicalSpace E] (f : C_c(E, ℝ)) (x : E) :
    extendZeroOnePoint f (OnePoint.some x) = f x := rfl

private lemma extendZeroOnePoint_infty {E : Type*} [TopologicalSpace E] (f : C_c(E, ℝ)) :
    extendZeroOnePoint f OnePoint.infty = 0 := rfl

private lemma extendZeroOnePoint_add {E : Type*} [TopologicalSpace E] (f g : C_c(E, ℝ)) :
    extendZeroOnePoint (f + g) = extendZeroOnePoint f + extendZeroOnePoint g := by
  ext z; induction z using OnePoint.rec <;> simp [extendZeroOnePoint_infty, extendZeroOnePoint_some]

private lemma extendZeroOnePoint_smul {E : Type*} [TopologicalSpace E] (c : ℝ) (f : C_c(E, ℝ)) :
    extendZeroOnePoint (c • f) = c • extendZeroOnePoint f := by
  ext z; induction z using OnePoint.rec <;> simp [extendZeroOnePoint_infty, extendZeroOnePoint_some]

private lemma extendZeroOnePoint_nonneg {E : Type*} [TopologicalSpace E] {f : C_c(E, ℝ)}
    (hf : ∀ x, 0 ≤ f x) : ∀ z, 0 ≤ extendZeroOnePoint f z := fun z ↦ by
  induction z using OnePoint.rec with
  | infty => simp [extendZeroOnePoint_infty]
  | coe x => exact hf x

private lemma hasCompactSupport_div_of_hasCompactSupport {E : Type*} [TopologicalSpace E]
    {f g : E → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (fun x ↦ f x / g x) :=
  (show (fun x ↦ f x / g x) = fun x ↦ f x * (g x)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _) ▸
    hf.mul_right

private lemma exists_positiveLinear_compact_annihilating {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] {M : Set C(K, ℝ)} (hM_zero : (0 : C(K, ℝ)) ∈ M)
    (hM_add : ∀ {f₁ f₂}, f₁ ∈ M → f₂ ∈ M → f₁ + f₂ ∈ M)
    (hM_smul : ∀ (a : ℝ) {f}, f ∈ M → a • f ∈ M)
    (hdisj : Disjoint {f : C(K, ℝ) | ∀ z : K, 0 < f z} M) :
    ∃ L_sep : C(K, ℝ) →ₗ[ℝ] ℝ, L_sep 1 = 1 ∧ (∀ f ∈ M, L_sep f = 0) ∧
      (∀ f : C(K, ℝ), (∀ z, 0 ≤ f z) → 0 ≤ L_sep f) ∧ (∀ f : C(K, ℝ), |L_sep f| ≤ ‖f‖) := by
  let s : Set C(K, ℝ) := {f : C(K, ℝ) | ∀ z : K, 0 < f z}
  have hM_conv : Convex ℝ M := fun _ hf₁ _ hf₂ a b _ _ _ ↦ hM_add (hM_smul a hf₁) (hM_smul b hf₂)
  have hs_conv : Convex ℝ s := fun f₁ hf₁ f₂ hf₂ a b ha hb hab z ↦ by
    change 0 < a * f₁ z + b * f₂ z
    rcases eq_or_lt_of_le ha with rfl | hap
    · rw [zero_add] at hab; rw [zero_mul, zero_add]; nlinarith [hf₂ z]
    · nlinarith [hf₁ z, hf₂ z]
  have hs_open : IsOpen s := Metric.isOpen_iff.mpr fun f hf ↦ by
    obtain ⟨z₁⟩ := ‹Nonempty K›
    obtain ⟨z₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨z₁, Set.mem_univ _⟩
      f.continuous.continuousOn
    refine ⟨f z₀, hf z₀, fun g hg z ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hg
    have hle : |g z - f z| ≤ ‖g - f‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (g - f) z
    have hfz : f z₀ ≤ f z := hmin (Set.mem_univ z)
    linarith [abs_sub_le_iff.mp hle]
  obtain ⟨Λ, u_sep, hΛs, hΛM⟩ := geometric_hahn_banach_open hs_conv hs_open hM_conv hdisj
  have hΛM_zero : ∀ f ∈ M, Λ f = 0 := fun f hf ↦ by
    by_contra hne
    have hneg := hΛM (((u_sep - 1) / Λ f) • f) (hM_smul _ hf)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hneg; linarith
  have hu_nonpos : u_sep ≤ 0 := by have := hΛM 0 hM_zero; rwa [map_zero] at this
  have hL_pos_strict : ∀ f ∈ s, 0 < -Λ f := fun f hf ↦ by linarith [hΛs f hf, hu_nonpos]
  have hL1_pos : 0 < -Λ 1 := hL_pos_strict 1 fun _ ↦ zero_lt_one
  let L_sep : C(K, ℝ) →ₗ[ℝ] ℝ := (-Λ 1)⁻¹ • (-Λ.toLinearMap)
  have hL1 : L_sep 1 = 1 := by
    simp only [L_sep, LinearMap.smul_apply, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
      smul_eq_mul]
    exact inv_mul_cancel₀ hL1_pos.ne'
  have hLM : ∀ f ∈ M, L_sep f = 0 := fun f hf ↦ by simp [L_sep, hΛM_zero f hf]
  have hL_nonneg : ∀ f : C(K, ℝ), (∀ z, 0 ≤ f z) → 0 ≤ L_sep f := fun f hf ↦ by
    by_contra hlt; push Not at hlt
    let δ : ℝ := -(L_sep f) / 2
    have hmem : f + δ • (1 : C(K, ℝ)) ∈ s := fun z ↦ by
      change 0 < f z + δ * 1; dsimp only [δ]; linarith [hf z]
    have hpos : 0 < L_sep (f + δ • (1 : C(K, ℝ))) := by
      simp only [L_sep, LinearMap.smul_apply, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
        smul_eq_mul]
      exact mul_pos (inv_pos.mpr hL1_pos) (hL_pos_strict _ hmem)
    rw [map_add, map_smul, smul_eq_mul, hL1, mul_one] at hpos; dsimp only [δ] at hpos; linarith
  have hL_norm : ∀ f : C(K, ℝ), |L_sep f| ≤ ‖f‖ := fun f ↦ by
    have hbd : ∀ z, -‖f‖ ≤ f z ∧ f z ≤ ‖f‖ := fun z ↦
      abs_le.mp (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f z)
    have h1 : 0 ≤ L_sep (‖f‖ • (1 : C(K, ℝ)) - f) := hL_nonneg _ fun z ↦ by
      change 0 ≤ ‖f‖ * 1 - f z; linarith [(hbd z).2]
    have h2 : 0 ≤ L_sep (‖f‖ • (1 : C(K, ℝ)) + f) := hL_nonneg _ fun z ↦ by
      change 0 ≤ ‖f‖ * 1 + f z; linarith [(hbd z).1]
    rw [map_sub, map_smul, smul_eq_mul, hL1, mul_one] at h1
    rw [map_add, map_smul, smul_eq_mul, hL1, mul_one] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨L_sep, hL1, hLM, hL_nonneg, hL_norm⟩

private lemma rieszMeasure_univ_le_and_lintegral_eq_one {E : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [SigmaCompactSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E]
    {L_sep : C(OnePoint E, ℝ) →ₗ[ℝ] ℝ} (hL1 : L_sep 1 = 1)
    (hL_nonneg : ∀ f : C(OnePoint E, ℝ), (∀ z, 0 ≤ f z) → 0 ≤ L_sep f)
    (hL_norm : ∀ f : C(OnePoint E, ℝ), |L_sep f| ≤ ‖f‖)
    {w : E → ℝ} {C_w : ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (hw_bdd : ∀ x, w x ≤ C_w) (hw_cocompact : Tendsto w (cocompact E) (𝓝 0))
    {wTilde : C(OnePoint E, ℝ)} (hwTilde_infty : wTilde OnePoint.infty = 0)
    (hwTilde_coe : ∀ x : E, wTilde x = w x) (hLw : L_sep wTilde = 1)
    (Λcc : C_c(E, ℝ) →ₚ[ℝ] ℝ)
    (hΛcc : ∀ f : C_c(E, ℝ), Λcc f = L_sep (extendZeroOnePoint f)) :
    RealRMK.rieszMeasure Λcc Set.univ ≤ 1 ∧
      ∫⁻ x, ENNReal.ofReal (w x) ∂(RealRMK.rieszMeasure Λcc) = 1 := by
  let ν₀ : Measure E := RealRMK.rieszMeasure Λcc
  have hν₀_int : ∀ f : C_c(E, ℝ), ∫ x, f x ∂ν₀ = L_sep (extendZeroOnePoint f) :=
    fun f ↦ (RealRMK.integral_rieszMeasure Λcc f).trans (hΛcc f)
  let exh : CompactExhaustion E := CompactExhaustion.choice E
  have hχ_ex : ∀ n : ℕ, ∃ f : C(E, ℝ), (∀ x ∈ exh n, f x = 1) ∧ HasCompactSupport f ∧
      ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    obtain ⟨f, hf1, hfc, _, hfIcc⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (exh.isCompact n) isOpen_univ (subset_univ _)
    exact ⟨f, fun x hx ↦ hf1 hx, hfc, hfIcc⟩
  choose χ₀ hχ_one hχ_supp hχ_bd using hχ_ex
  let χ : ℕ → C_c(E, ℝ) := fun n ↦ ⟨χ₀ n, hχ_supp n⟩
  have hν₀_univ_le : ν₀ Set.univ ≤ 1 := by
    have hexh_le : ∀ n : ℕ, ν₀ (exh n) ≤ 1 := fun n ↦ by
      have hrmk := RealRMK.rieszMeasure_le_of_eq_one Λcc (f := χ n) (fun x ↦ (hχ_bd n x).1)
        (exh.isCompact n) (fun x hx ↦ hχ_one n x hx)
      have hΛ_le : Λcc (χ n) ≤ 1 := by
        have hdiff : 0 ≤ L_sep (1 - extendZeroOnePoint (χ n)) := hL_nonneg _ fun z ↦ by
          induction z using OnePoint.rec with
          | infty => simp [extendZeroOnePoint_infty]
          | coe x => change 0 ≤ 1 - χ₀ n x; linarith [(hχ_bd n x).2]
        rw [map_sub, hL1, ← hΛcc (χ n)] at hdiff; linarith
      exact hrmk.trans ((ENNReal.ofReal_le_ofReal hΛ_le).trans_eq ENNReal.ofReal_one)
    rw [← exh.iUnion_eq, (Monotone.directed_le fun _ _ h ↦ exh.subset h).measure_iUnion]
    exact iSup_le hexh_le
  have hν₀_fin : IsFiniteMeasure ν₀ := ⟨lt_of_le_of_lt hν₀_univ_le ENNReal.one_lt_top⟩
  refine ⟨hν₀_univ_le, ?_⟩
  let w_cut : ℕ → C_c(E, ℝ) := fun n ↦
    ⟨⟨fun x ↦ χ₀ n x * w x, (χ₀ n).continuous.mul hw_cont⟩, (hχ_supp n).mul_right⟩
  have hw_cut_tend : Tendsto (fun n : ℕ ↦ L_sep (extendZeroOnePoint (w_cut n))) atTop (𝓝 1) := by
    rw [← hLw, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨K_c, hKc_comp, hKc_sub⟩ := mem_cocompact.mp
      (hw_cocompact.eventually (Iio_mem_nhds hε))
    have hKε_comp : IsCompact {x : E | ε ≤ w x} :=
      hKc_comp.of_isClosed_subset (isClosed_le continuous_const hw_cont) fun x hx ↦ by
        by_contra hxK; exact (hKc_sub hxK).not_ge hx
    obtain ⟨N, hN⟩ := exh.exists_superset_of_isCompact hKε_comp
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.dist_eq, ← map_sub]
    refine (hL_norm _).trans_lt ((ContinuousMap.norm_lt_iff _ hε).mpr fun z ↦ ?_)
    induction z using OnePoint.rec with
    | infty =>
      rw [ContinuousMap.sub_apply, extendZeroOnePoint_infty, hwTilde_infty, sub_self, norm_zero]
      exact hε
    | coe x =>
      rw [ContinuousMap.sub_apply, hwTilde_coe x]; change |χ₀ n x * w x - w x| < ε
      by_cases hx : x ∈ exh n
      · rw [hχ_one n x hx, one_mul, sub_self, abs_zero]; exact hε
      · have hx_lt : w x < ε := lt_of_not_ge fun hge ↦ hx (exh.subset hn (hN hge))
        have hle_w : |χ₀ n x * w x - w x| ≤ w x := by
          rw [abs_le]; constructor <;> nlinarith [(hχ_bd n x).1, (hχ_bd n x).2, hw_pos x]
        exact hle_w.trans_lt hx_lt
  have hw_dct : Tendsto (fun n : ℕ ↦ ∫ x, w_cut n x ∂ν₀) atTop (𝓝 (∫ x, w x ∂ν₀)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_w)
      (fun n ↦ (w_cut n).continuous.aestronglyMeasurable) (integrable_const C_w)
      (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · change |χ₀ n x * w x| ≤ C_w
      rw [abs_of_nonneg (mul_nonneg (hχ_bd n x).1 (hw_pos x).le)]
      exact (mul_le_of_le_one_left (hw_pos x).le (hχ_bd n x).2).trans (hw_bdd x)
    · obtain ⟨N, hN⟩ := exh.exists_mem x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      change w x = χ₀ n x * w x; rw [hχ_one n x (exh.subset hn hN), one_mul]
  have hw_int_ν₀ : Integrable w ν₀ :=
    (integrable_const C_w).mono' hw_cont.aestronglyMeasurable <| ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hw_pos x)]; exact hw_bdd x
  have hw_int_eq : ∫ x, w x ∂ν₀ = 1 :=
    tendsto_nhds_unique hw_dct (by simpa [hν₀_int] using hw_cut_tend)
  rw [← ofReal_integral_eq_lintegral_ofReal hw_int_ν₀ (ae_of_all _ fun x ↦ (hw_pos x).le),
    hw_int_eq, ENNReal.ofReal_one]

/-- General Foster–Lyapunov invariant probability measure existence on locally compact
$\sigma$-compact Hausdorff Borel spaces: given a linear subspace
$\mathcal{D} \subseteq (E \to \mathbb{R})$ of compactly supported continuous test functions, a
linear operator $L$ mapping $\mathcal{D}$ into compactly supported continuous functions, a
continuous coercive Lyapunov function $V$ ($V \to +\infty$ along $\mathrm{cocompact}\,E$), and a
continuous drift proxy $L_V \le D_0$ ($D_0 \ge 0$) with $-L_V \to +\infty$ along
$\mathrm{cocompact}\,E$ satisfying the positive maximum principle
$c L_V(x_0) + (L\varphi)(x_0) \le 0$ whenever $c < 0$, $\varphi \in \mathcal{D}$, and
$c V + \varphi$ attains a global maximum at $x_0$, there exists a Borel probability measure $\mu$
on $E$ such that $L\varphi \in L^1(\mu)$ and $\int_E L\varphi\,\mathrm{d}\mu = 0$ for all
$\varphi \in \mathcal{D}$, $L_V \in L^1(\mu)$, and
$\int_E (D_0 - L_V(x))\,\mathrm{d}\mu(x) \le D_0$. -/
theorem exists_invariant_probMeasure_of_fosterLyapunov {E : Type*}
    [TopologicalSpace E] [LocallyCompactSpace E] [SigmaCompactSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    {𝒟 : Set (E → ℝ)} {L : (E → ℝ) → E → ℝ} {V LV : E → ℝ} {D₀ : ℝ}
    (h𝒟_zero : (0 : E → ℝ) ∈ 𝒟) (h𝒟_add : ∀ {φ₁ φ₂}, φ₁ ∈ 𝒟 → φ₂ ∈ 𝒟 → φ₁ + φ₂ ∈ 𝒟)
    (h𝒟_smul : ∀ (a : ℝ) {φ}, φ ∈ 𝒟 → a • φ ∈ 𝒟)
    (h𝒟_cont : ∀ {φ}, φ ∈ 𝒟 → Continuous φ) (h𝒟_supp : ∀ {φ}, φ ∈ 𝒟 → HasCompactSupport φ)
    (hL_zero : L 0 = 0) (hL_add : ∀ {φ₁ φ₂}, φ₁ ∈ 𝒟 → φ₂ ∈ 𝒟 → L (φ₁ + φ₂) = L φ₁ + L φ₂)
    (hL_smul : ∀ (a : ℝ) {φ}, φ ∈ 𝒟 → L (a • φ) = a • L φ)
    (hL_cont : ∀ {φ}, φ ∈ 𝒟 → Continuous (L φ))
    (hL_supp : ∀ {φ}, φ ∈ 𝒟 → HasCompactSupport (L φ))
    (hV_cont : Continuous V) (hV_cocompact : Tendsto V (cocompact E) atTop)
    (hLV_cont : Continuous LV) (hD₀_nn : 0 ≤ D₀) (hLV_le : ∀ x, LV x ≤ D₀)
    (hLV_cocompact : Tendsto (fun x ↦ -LV x) (cocompact E) atTop)
    (hpmp : ∀ {c : ℝ} {φ : E → ℝ} {x₀ : E}, c < 0 → φ ∈ 𝒟 →
      (∀ x, c * V x + φ x ≤ c * V x₀ + φ x₀) → c * LV x₀ + L φ x₀ ≤ 0) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧
      (∀ φ ∈ 𝒟, Integrable (L φ) μ ∧ ∫ x, L φ x ∂μ = 0) ∧
      Integrable LV μ ∧ ∫ x, (D₀ - LV x) ∂μ ≤ D₀ := by
  -- Step 1: Define the shifted Lyapunov weight `W ≥ 1` and normalized density `w`.
  let W : E → ℝ := fun x ↦ 1 + D₀ - LV x
  have hW_ge_one : ∀ x, 1 ≤ W x := fun x ↦ by dsimp only [W]; linarith [hLV_le x]
  have hW_pos : ∀ x, 0 < W x := fun x ↦ lt_of_lt_of_le zero_lt_one (hW_ge_one x)
  have hW_cont : Continuous W := continuous_const.sub hLV_cont
  let w : E → ℝ := fun x ↦ (1 + D₀) / W x
  have hw_cont : Continuous w := continuous_const.div hW_cont fun x ↦ (hW_pos x).ne'
  have hw_pos : ∀ x, 0 < w x := fun x ↦ div_pos (by linarith) (hW_pos x)
  have hw_bdd : ∀ x, w x ≤ 1 + D₀ := fun x ↦ div_le_self (by linarith) (hW_ge_one x)
  have hw_cocompact : Tendsto w (cocompact E) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [hLV_cocompact.eventually (eventually_gt_atTop ((1 + D₀) / ε))] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_pos (hw_pos x)]
    have hW_gt : (1 + D₀) / ε < W x := by dsimp only [W]; linarith
    exact (div_lt_iff₀ (hW_pos x)).mpr (((div_lt_iff₀ hε).mp hW_gt).trans_eq (mul_comm _ _))
  -- Step 2: Lift `w - 1` and `L φ / W` to the Alexandroff one-point compactification `K`.
  let K := OnePoint E
  let wTilde : C(K, ℝ) := OnePoint.continuousMapMk ⟨w, hw_cont⟩ 0
    (by rwa [coclosedCompact_eq_cocompact])
  let h0Tilde : C(K, ℝ) := wTilde - 1
  have hh0_some : ∀ x : E, h0Tilde (OnePoint.some x) = LV x / W x := fun x ↦ by
    change w x - 1 = LV x / W x; dsimp only [w, W]
    have hne : 1 + D₀ - LV x ≠ 0 := (hW_pos x).ne'; field_simp [hne]; ring
  have hh0_infty : h0Tilde OnePoint.infty = -1 := by change (0 : ℝ) - 1 = -1; ring
  let gMap : ∀ (φ : E → ℝ), φ ∈ 𝒟 → C(K, ℝ) := fun φ hφ ↦
    extendZeroOnePoint ⟨⟨fun x ↦ L φ x / W x,
      (hL_cont hφ).div hW_cont fun x ↦ (hW_pos x).ne'⟩,
      hasCompactSupport_div_of_hasCompactSupport (hL_supp hφ)⟩
  have hgMap_infty : ∀ (φ : E → ℝ) (hφ : φ ∈ 𝒟), gMap φ hφ OnePoint.infty = 0 := fun _ _ ↦ rfl
  have hgMap_coe : ∀ (φ : E → ℝ) (hφ : φ ∈ 𝒟) (x : E),
      gMap φ hφ (x : K) = L φ x / W x := fun _ _ _ ↦ rfl
  let M : Set C(K, ℝ) := {f : C(K, ℝ) | ∃ (c : ℝ) (φ : E → ℝ) (hφ : φ ∈ 𝒟),
    f = c • h0Tilde + gMap φ hφ}
  have hM_zero : (0 : C(K, ℝ)) ∈ M := ⟨0, 0, h𝒟_zero, by
    ext z; induction z using OnePoint.rec <;> simp [hgMap_infty, hgMap_coe, hL_zero]⟩
  have hM_add : ∀ {f₁ f₂}, f₁ ∈ M → f₂ ∈ M → f₁ + f₂ ∈ M := by
    rintro f₁ f₂ ⟨c₁, φ₁, hφ₁, rfl⟩ ⟨c₂, φ₂, hφ₂, rfl⟩
    refine ⟨c₁ + c₂, φ₁ + φ₂, h𝒟_add hφ₁ hφ₂, ?_⟩
    ext z; induction z using OnePoint.rec with
    | infty => simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
        hgMap_infty]; ring
    | coe x => simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
        hgMap_coe, hL_add hφ₁ hφ₂, Pi.add_apply]; ring
  have hM_smul : ∀ (a : ℝ) {f}, f ∈ M → a • f ∈ M := by
    rintro a f ⟨c, φ, hφ, rfl⟩
    refine ⟨a * c, a • φ, h𝒟_smul a hφ, ?_⟩
    ext z; induction z using OnePoint.rec with
    | infty => simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul,
        hgMap_infty]; ring
    | coe x => simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul,
        hgMap_coe, hL_smul a hφ, Pi.smul_apply]; ring
  -- Step 3: Separate the strictly positive cone from `M` via the positive maximum principle.
  have hdisj : Disjoint {f : C(K, ℝ) | ∀ z : K, 0 < f z} M := by
    rw [Set.disjoint_left]; rintro f hf ⟨c, φ, hφ, rfl⟩
    have hfinfty : 0 < (c • h0Tilde + gMap φ hφ) OnePoint.infty := hf OnePoint.infty
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hh0_infty,
      hgMap_infty, add_zero] at hfinfty
    have hc_neg : c < 0 := by linarith
    obtain ⟨Bφ, hBφ⟩ := (h𝒟_supp hφ).exists_bound_of_continuous (h𝒟_cont hφ)
    have hu_bot : Tendsto (fun x ↦ c * V x + φ x) (cocompact E) atBot := by
      rw [Filter.tendsto_atBot]; intro M_lim
      filter_upwards [hV_cocompact.eventually (eventually_ge_atTop ((M_lim - Bφ) / c))] with x hx
      have hcV : c * V x ≤ M_lim - Bφ := by
        have hmul := mul_le_mul_of_nonpos_left hx hc_neg.le
        rwa [mul_div_cancel₀ _ hc_neg.ne] at hmul
      linarith [(le_abs_self (φ x)).trans (by simpa [Real.norm_eq_abs] using hBφ x)]
    obtain ⟨x₀, hmax⟩ := ((continuous_const.mul hV_cont).add (h𝒟_cont hφ)).exists_forall_ge hu_bot
    have hle_pmp : c * LV x₀ + L φ x₀ ≤ 0 := hpmp hc_neg hφ hmax
    have hpos_f : 0 < (c • h0Tilde + gMap φ hφ) (OnePoint.some x₀) := hf (OnePoint.some x₀)
    have hgsome : gMap φ hφ (OnePoint.some x₀) = L φ x₀ / W x₀ := rfl
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hh0_some,
      hgsome] at hpos_f
    have hmul : 0 < W x₀ * (c * (LV x₀ / W x₀) + L φ x₀ / W x₀) := mul_pos (hW_pos x₀) hpos_f
    have heq : W x₀ * (c * (LV x₀ / W x₀) + L φ x₀ / W x₀) = c * LV x₀ + L φ x₀ := by
      have hne := (hW_pos x₀).ne'; field_simp [hne]
    linarith
  obtain ⟨L_sep, hL1, hLM, hL_nonneg, hL_norm⟩ :=
    exists_positiveLinear_compact_annihilating hM_zero hM_add hM_smul hdisj
  -- Step 4: Represent `L_sep` on `C_c(E, ℝ)` via Riesz–Markov–Kakutani and prove `∫ w dν₀ = 1`.
  let Λcc : C_c(E, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := fun f ↦ L_sep (extendZeroOnePoint f)
      map_add' := fun f g ↦ by rw [extendZeroOnePoint_add, map_add]
      map_smul' := fun c f ↦ by rw [extendZeroOnePoint_smul, map_smul, RingHom.id_apply] }
    fun f hf ↦ hL_nonneg _ (extendZeroOnePoint_nonneg hf)
  have hLw : L_sep wTilde = 1 := by
    have hh0_in : h0Tilde ∈ M := ⟨1, 0, h𝒟_zero, by
      ext z; induction z using OnePoint.rec <;> simp [hgMap_infty, hgMap_coe, hL_zero]⟩
    have h0 := hLM h0Tilde hh0_in
    rw [show h0Tilde = wTilde - 1 from rfl, map_sub, hL1] at h0; linarith
  obtain ⟨hν₀_univ_le, hw_lint⟩ := rieszMeasure_univ_le_and_lintegral_eq_one hL1 hL_nonneg hL_norm
    hw_cont hw_pos hw_bdd hw_cocompact rfl (fun _ ↦ rfl) hLw Λcc (fun _ ↦ rfl)
  -- Step 5: Reweight `dμ = w dν₀` to verify invariance, integrability, and the drift bound.
  let ν₀ : Measure E := RealRMK.rieszMeasure Λcc
  have hν₀_fin : IsFiniteMeasure ν₀ := ⟨lt_of_le_of_lt hν₀_univ_le ENNReal.one_lt_top⟩
  let μ : Measure E := ν₀.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hw_lint⟩
  have hmeas_w : Measurable (fun x : E ↦ ENNReal.ofReal (w x)) := hw_cont.measurable.ennreal_ofReal
  have hlt_w : ∀ᵐ x ∂ν₀, ENNReal.ofReal (w x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hμ_inv : ∀ φ ∈ 𝒟, Integrable (L φ) μ ∧ ∫ x, L φ x ∂μ = 0 := fun φ hφ ↦ by
    refine ⟨(hL_cont hφ).integrable_of_hasCompactSupport (hL_supp hφ), ?_⟩
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_w hlt_w]
    let gφ : C_c(E, ℝ) :=
      ⟨⟨fun x ↦ L φ x / W x, (hL_cont hφ).div hW_cont fun x ↦ (hW_pos x).ne'⟩,
        hasCompactSupport_div_of_hasCompactSupport (hL_supp hφ)⟩
    have hfun : (fun x : E ↦ (ENNReal.ofReal (w x)).toReal • L φ x) = fun x ↦ (1 + D₀) * gφ x := by
      ext x; rw [ENNReal.toReal_ofReal (hw_pos x).le, smul_eq_mul]
      dsimp only [w, gφ, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]; ring
    rw [hfun, integral_const_mul, RealRMK.integral_rieszMeasure Λcc gφ]
    have hg_in : extendZeroOnePoint gφ ∈ M := ⟨0, φ, hφ, by ext z; simp [gMap, gφ]⟩
    change (1 + D₀) * L_sep (extendZeroOnePoint gφ) = 0; rw [hLM _ hg_in, mul_zero]
  have hWw_eq : (fun x : E ↦ W x * (ENNReal.ofReal (w x)).toReal) = fun _ ↦ 1 + D₀ := by
    ext x; rw [ENNReal.toReal_ofReal (hw_pos x).le, mul_comm]
    exact div_mul_cancel₀ (1 + D₀) (hW_pos x).ne'
  have hwW_eq : (fun x : E ↦ (ENNReal.ofReal (w x)).toReal • W x) = fun _ ↦ 1 + D₀ := by
    ext x; rw [smul_eq_mul, mul_comm]; exact congrFun hWw_eq x
  have hW_int : Integrable W μ := by
    rw [integrable_withDensity_iff hmeas_w hlt_w, hWw_eq]; exact integrable_const (1 + D₀)
  have hW_int_le : ∫ x, W x ∂μ ≤ 1 + D₀ := by
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_w hlt_w, hwW_eq, integral_const,
      smul_eq_mul]
    have hreal_le : ν₀.real Set.univ ≤ 1 :=
      measureReal_def _ _ ▸ ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hν₀_univ_le)
    nlinarith
  have hLV_int : Integrable LV μ := by
    rw [show LV = fun x ↦ (1 + D₀) - W x by ext x; dsimp only [W]; ring]
    exact (integrable_const (1 + D₀)).sub hW_int
  have hD₀_sub_int : Integrable (fun x ↦ D₀ - LV x) μ := (integrable_const D₀).sub hLV_int
  have hW_split : ∫ x, W x ∂μ = 1 + ∫ x, (D₀ - LV x) ∂μ := by
    have hfun : ∀ x : E, W x = (1 : ℝ) + (D₀ - LV x) := fun x ↦ by dsimp only [W]; ring
    simp_rw [hfun]; rw [integral_add (integrable_const (1 : ℝ)) hD₀_sub_int,
      integral_const, probReal_univ, one_smul]
  exact ⟨μ, hprob, hμ_inv, hLV_int, by linarith⟩

/-- Stationary moment bound from a Foster–Lyapunov drift inequality: if $\mu$ is a probability
measure on a measurable space $E$, $L_V \in L^1(\mu)$ satisfies
$\int_E (D_0 - L_V(x))\,\mathrm{d}\mu(x) \le D_0$, and $f : E \to \mathbb{R}$ is $\mu$-almost
everywhere strongly measurable, non-negative, and satisfies $L_V(x) \le -f(x) + D_0$ for all
$x \in E$, then $f \in L^1(\mu)$ and $\int_E f(x)\,\mathrm{d}\mu(x) \le D_0$. -/
theorem integrable_and_integral_le_of_fosterLyapunov {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {LV f : E → ℝ} {D₀ : ℝ}
    (hLV_int : Integrable LV μ) (hint_le : ∫ x, (D₀ - LV x) ∂μ ≤ D₀)
    (hf_meas : AEStronglyMeasurable f μ) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_bound : ∀ x, LV x ≤ -f x + D₀) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ D₀ := by
  have hsub_int : Integrable (fun x ↦ D₀ - LV x) μ := (integrable_const D₀).sub hLV_int
  have hpt : ∀ x, f x ≤ D₀ - LV x := fun x ↦ by linarith [hf_bound x]
  have hf_int : Integrable f μ := hsub_int.mono' hf_meas <| ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x)]; exact hpt x
  exact ⟨hf_int, (integral_mono hf_int hsub_int hpt).trans hint_le⟩

end GeneralFosterLyapunov

section OneDimensionalDiffusionFosterLyapunov

private lemma continuous_diffusionGenerator_of_contDiff_two {b a f : ℝ → ℝ}
    (hb : Continuous b) (ha : Continuous a) (hf : ContDiff ℝ 2 f) :
    Continuous (diffusionGenerator b a f) := by
  have hd1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  rw [diffusionGenerator_def]
  exact (hb.mul hd1.continuous).add
    ((continuous_const.mul ha).mul (contDiff_one_iff_deriv.mp hd1).2)

private lemma hasCompactSupport_diffusionGenerator {b a f : ℝ → ℝ} (hsupp : HasCompactSupport f) :
    HasCompactSupport (diffusionGenerator b a f) := by
  rw [diffusionGenerator_def]
  exact hsupp.deriv.mul_left.add hsupp.deriv.deriv.mul_left

/-- Foster–Lyapunov invariant probability measure existence for one-dimensional diffusions: if
$b, a : \mathbb{R} \to \mathbb{R}$ are continuous with $a(x) \ge 0$ everywhere, and
$V \in C^2(\mathbb{R})$ satisfies $V(x) \to +\infty$ along $\mathrm{cocompact}\,\mathbb{R}$,
$(\mathcal{L}_{b,a} V)(x) \le D_0$ ($D_0 \ge 0$), and $-(\mathcal{L}_{b,a} V)(x) \to +\infty$ along
$\mathrm{cocompact}\,\mathbb{R}$, then there exists a Borel probability measure $\mu$ on
$\mathbb{R}$ annihilating $\mathcal{L}_{b,a}\varphi$ for all $\varphi \in C_c^2(\mathbb{R})$ with
$\mathcal{L}_{b,a} V \in L^1(\mu)$ and
$\int_{\mathbb{R}} (D_0 - (\mathcal{L}_{b,a} V)(x))\,\mathrm{d}\mu(x) \le D_0$. -/
theorem exists_invariant_probMeasure_diffusionGenerator {b a V : ℝ → ℝ} {D₀ : ℝ}
    (hb_cont : Continuous b) (ha_cont : Continuous a) (ha_nn : ∀ x, 0 ≤ a x)
    (hV_cd : ContDiff ℝ 2 V) (hV_cocompact : Tendsto V (cocompact ℝ) atTop)
    (hD₀_nn : 0 ≤ D₀) (hLV_le : ∀ x, diffusionGenerator b a V x ≤ D₀)
    (hLV_cocompact : Tendsto (fun x ↦ -diffusionGenerator b a V x) (cocompact ℝ) atTop) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        Integrable (diffusionGenerator b a φ) μ ∧ ∫ x, diffusionGenerator b a φ x ∂μ = 0) ∧
      Integrable (diffusionGenerator b a V) μ ∧
      ∫ x, (D₀ - diffusionGenerator b a V x) ∂μ ≤ D₀ := by
  let 𝒟 : Set (ℝ → ℝ) := {φ | ContDiff ℝ 2 φ ∧ HasCompactSupport φ}
  obtain ⟨μ, hprob, hinv, hLV_int, hint_le⟩ :=
    exists_invariant_probMeasure_of_fosterLyapunov (𝒟 := 𝒟)
      (L := diffusionGenerator b a) (V := V) (LV := diffusionGenerator b a V) (D₀ := D₀)
      ⟨contDiff_const, HasCompactSupport.zero⟩
      (fun h₁ h₂ ↦ ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩)
      (fun c {_} h ↦ ⟨contDiff_const.smul h.1, h.2.smul_left⟩)
      (fun h ↦ h.1.continuous) (fun h ↦ h.2) (diffusionGenerator_zero_right b a)
      (fun h₁ h₂ ↦ funext fun x ↦ diffusionGenerator_add b a h₁.1 h₂.1 x)
      (fun c {φ} _ ↦ funext fun x ↦ diffusionGenerator_smul b a c φ x)
      (fun h ↦ continuous_diffusionGenerator_of_contDiff_two hb_cont ha_cont h.1)
      (fun h ↦ hasCompactSupport_diffusionGenerator h.2)
      hV_cd.continuous hV_cocompact
      (continuous_diffusionGenerator_of_contDiff_two hb_cont ha_cont hV_cd)
      hD₀_nn hLV_le hLV_cocompact
      (fun {c φ x₀} _ hφ hmax ↦ by
        have hV' : ContDiff ℝ 2 (c • V) := contDiff_const.smul hV_cd
        have hu_cd : ContDiff ℝ 2 (c • V + φ) := hV'.add hφ.1
        have hloc : IsLocalMax (c • V + φ) x₀ := Eventually.of_forall fun x ↦ hmax x
        have hle := diffusionGenerator_nonpos_of_isLocalMax_of_contDiff b hu_cd hloc (ha_nn x₀)
        rwa [diffusionGenerator_add b a hV' hφ.1 x₀, diffusionGenerator_smul] at hle)
  exact ⟨μ, hprob, fun φ hφ hsupp ↦ hinv φ ⟨hφ, hsupp⟩, hLV_int, hint_le⟩

/-- Positive `[Nontrivial]` witness on $\mathbb{R}$: the non-Gaussian cubic confining diffusion with
drift $b(x) = -x^3$ and unit variance $a(x) = 1$ admits a Borel probability measure $\mu$ on
$\mathbb{R}$ annihilating $\mathcal{L}_{b,a}\varphi$ for all $\varphi \in C_c^2(\mathbb{R})$ and
satisfying $x \mapsto x^4 \in L^1(\mu)$ with
$\int_{\mathbb{R}} x^4\,\mathrm{d}\mu(x) \le \frac{1}{2}$. -/
theorem exists_invariant_probMeasure_cubic_confining :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        Integrable (diffusionGenerator (fun x ↦ -x ^ 3) (fun _ ↦ 1) φ) μ ∧
          ∫ x, diffusionGenerator (fun x ↦ -x ^ 3) (fun _ ↦ 1) φ x ∂μ = 0) ∧
      Integrable (fun x : ℝ ↦ x ^ 4) μ ∧ ∫ x : ℝ, x ^ 4 ∂μ ≤ 1 / 2 := by
  let b : ℝ → ℝ := fun x ↦ -x ^ 3
  let a : ℝ → ℝ := fun _ ↦ 1
  let V : ℝ → ℝ := fun x ↦ x ^ 2
  have hLV_eq : ∀ x : ℝ, diffusionGenerator b a V x = 1 - 2 * x ^ 4 := fun x ↦ by
    dsimp only [b, a, V]; rw [diffusionGenerator_sq]; ring
  have hV_cocompact : Tendsto V (cocompact ℝ) atTop := by
    rw [show V = fun x : ℝ ↦ ‖x‖ ^ 2 from funext fun x ↦ by
      dsimp only [V]; rw [Real.norm_eq_abs, sq_abs]]
    exact (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
  have hLV_cocompact : Tendsto (fun x ↦ -diffusionGenerator b a V x) (cocompact ℝ) atTop := by
    have heq : (fun x ↦ -diffusionGenerator b a V x) = fun x : ℝ ↦ 2 * ‖x‖ ^ 4 + (-1) := by
      ext x; rw [hLV_eq x, Real.norm_eq_abs]
      have h4 : |x| ^ 4 = x ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
      rw [h4]; ring
    rw [heq]
    exact Tendsto.atTop_add
      (Tendsto.const_mul_atTop two_pos
        ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_norm_cocompact_atTop))
      tendsto_const_nhds
  obtain ⟨μ, hprob, hinv, hLV_int, hint_le⟩ :=
    exists_invariant_probMeasure_diffusionGenerator (b := b) (a := a) (V := V) (D₀ := 1)
      (continuous_pow 3).neg continuous_const (fun _ ↦ zero_le_one) (contDiff_id.pow 2)
      hV_cocompact zero_le_one (fun x ↦ by rw [hLV_eq x]; linarith [show 0 ≤ x ^ 4 by positivity])
      hLV_cocompact
  obtain ⟨h2_int, h2_le⟩ :=
    integrable_and_integral_le_of_fosterLyapunov (f := fun x : ℝ ↦ 2 * x ^ 4)
      hLV_int hint_le (continuous_const.mul (continuous_pow 4)).aestronglyMeasurable
      (fun x ↦ by positivity) (fun x ↦ by rw [hLV_eq x]; linarith)
  have hx4_eq : (fun x : ℝ ↦ x ^ 4) = fun x : ℝ ↦ (1 / 2 : ℝ) * (2 * x ^ 4) := by ext x; ring
  exact ⟨μ, hprob, hinv, hx4_eq ▸ h2_int.const_mul (1 / 2),
    by rw [hx4_eq, integral_const_mul]; linarith⟩

private noncomputable def arctanDrift (x : ℝ) : ℝ := (x ^ 2 - x + 1) / (1 + x ^ 2) ^ 2

private lemma arctanDrift_pos (x : ℝ) : 0 < arctanDrift x :=
  div_pos (by nlinarith [sq_nonneg (x - 1 / 2)]) (by positivity)

private lemma arctanDrift_le_two (x : ℝ) : arctanDrift x ≤ 2 :=
  (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg x, sq_nonneg (x + 1 / 2)])

private lemma diffusionGenerator_const_one_arctan (x : ℝ) :
    diffusionGenerator (fun _ ↦ 1) (fun _ ↦ 1) Real.arctan x = arctanDrift x := by
  have hd : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) (-(2 * x) / (1 + x ^ 2) ^ 2) x := by
    convert ((hasDerivAt_pow 2 x).const_add 1).inv (by positivity : 1 + x ^ 2 ≠ 0) using 1; ring
  have hd2 : deriv (deriv Real.arctan) x = -(2 * x) / (1 + x ^ 2) ^ 2 := by
    rw [show deriv Real.arctan = fun y : ℝ ↦ (1 + y ^ 2)⁻¹ from
      funext fun y ↦ (Real.hasDerivAt_arctan' y).deriv, hd.deriv]
  rw [diffusionGenerator_apply, hd2, Real.deriv_arctan, arctanDrift]
  have hne : 1 + x ^ 2 ≠ 0 := by positivity
  field_simp [hne]; ring

private lemma exists_uniform_bound_bump_arctan (b₀ : ContDiffBump (0 : ℝ)) :
    ∃ B : ℝ, ∀ (n : ℕ) (x : ℝ),
      ‖diffusionGenerator (fun _ ↦ 1) (fun _ ↦ 1)
        (fun y ↦ b₀ (y / ((n : ℝ) + 1)) * Real.arctan y) x‖ ≤ B := by
  let L₁ := diffusionGenerator (fun _ ↦ 1) (fun _ ↦ 1)
  have hb₀_cd2 : ContDiff ℝ 2 b₀ := b₀.contDiff
  have hb₀_d1_cd : ContDiff ℝ 1 (deriv b₀) := (contDiff_succ_iff_deriv.mp hb₀_cd2).2.2
  obtain ⟨M₁, hM₁⟩ := b₀.hasCompactSupport.deriv.exists_bound_of_continuous hb₀_d1_cd.continuous
  obtain ⟨M₂, hM₂⟩ := b₀.hasCompactSupport.deriv.deriv.exists_bound_of_continuous
    (contDiff_one_iff_deriv.mp hb₀_d1_cd).2
  let χ : ℕ → ℝ → ℝ := fun n x ↦ b₀ (x / ((n : ℝ) + 1))
  have hχ_cd2 : ∀ n, ContDiff ℝ 2 (χ n) := fun n ↦
    hb₀_cd2.comp (contDiff_id.div_const ((n : ℝ) + 1))
  have h_aff : ∀ (n : ℕ) (x : ℝ),
      HasDerivAt (fun y : ℝ ↦ y / ((n : ℝ) + 1)) (((n : ℝ) + 1)⁻¹) x := fun n x ↦ by
    simpa [one_div] using (hasDerivAt_id x).div_const ((n : ℝ) + 1)
  have hderiv_χ : ∀ n x, deriv (χ n) x = ((n : ℝ) + 1)⁻¹ * deriv b₀ (x / ((n : ℝ) + 1)) :=
    fun n x ↦
      ((hb₀_cd2.differentiable two_ne_zero _).hasDerivAt.comp x (h_aff n x)).deriv.trans (by ring)
  have hderiv2_χ : ∀ n x, deriv (deriv (χ n)) x =
      (((n : ℝ) + 1)⁻¹) ^ 2 * deriv (deriv b₀) (x / ((n : ℝ) + 1)) := fun n x ↦ by
    rw [show deriv (χ n) = fun y ↦ ((n : ℝ) + 1)⁻¹ * deriv b₀ (y / ((n : ℝ) + 1)) from
      funext (hderiv_χ n)]
    exact (((hb₀_d1_cd.differentiable one_ne_zero _).hasDerivAt.comp x (h_aff n x)).const_mul
      (((n : ℝ) + 1)⁻¹)).deriv.trans (by ring)
  refine ⟨2 + Real.pi * (M₁ + (1 / 2 : ℝ) * M₂) + M₁, fun n x ↦ ?_⟩
  have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hinv_nn : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
  have hd1χ_le : |deriv (χ n) x| ≤ M₁ := by
    rw [hderiv_χ n x, abs_mul, abs_of_nonneg hinv_nn]
    nlinarith [show |deriv b₀ (x / ((n : ℝ) + 1))| ≤ M₁ by
      simpa [Real.norm_eq_abs] using hM₁ (x / ((n : ℝ) + 1)), (norm_nonneg _).trans (hM₁ 0)]
  have hd2χ_le : |deriv (deriv (χ n)) x| ≤ M₂ := by
    rw [hderiv2_χ n x, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hsq_le : (((n : ℝ) + 1)⁻¹) ^ 2 ≤ 1 := by nlinarith
    nlinarith [show |deriv (deriv b₀) (x / ((n : ℝ) + 1))| ≤ M₂ by
      simpa [Real.norm_eq_abs] using hM₂ (x / ((n : ℝ) + 1)), (norm_nonneg _).trans (hM₂ 0)]
  have hcarr : bilinearCarreDuChamp L₁ (χ n) Real.arctan x =
      (1 / 2 : ℝ) * 1 * deriv (χ n) x * deriv Real.arctan x :=
    bilinearCarreDuChamp_diffusionGenerator (fun _ ↦ 1) (fun _ ↦ 1)
      (hχ_cd2 n) (Real.contDiff_arctan (n := 2)) x
  rw [bilinearCarreDuChamp_apply] at hcarr
  have hsplit : L₁ (χ n * Real.arctan) x = χ n x * arctanDrift x +
      Real.arctan x * (deriv (χ n) x + (1 / 2 : ℝ) * deriv (deriv (χ n)) x) +
      deriv (χ n) x * deriv Real.arctan x := by
    have hLa : L₁ Real.arctan x = arctanDrift x := diffusionGenerator_const_one_arctan x
    have hLχ : L₁ (χ n) x = deriv (χ n) x + (1 / 2 : ℝ) * deriv (deriv (χ n)) x := by
      dsimp only [L₁]; rw [diffusionGenerator_apply]; ring
    rw [hLa, hLχ] at hcarr; linarith
  have harctan_le : |Real.arctan x| ≤ Real.pi := by
    obtain ⟨hl, hu⟩ := Real.arctan_mem_Ioo x; rw [abs_le]; constructor <;> linarith [Real.pi_pos]
  have hd1a_le : |deriv Real.arctan x| ≤ 1 := by
    rw [Real.deriv_arctan, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg x]) (by positivity)
  have ht1 : |χ n x * arctanDrift x| ≤ 2 := by
    rw [abs_mul, abs_of_nonneg b₀.nonneg, abs_of_pos (arctanDrift_pos x)]
    have hb1 : χ n x ≤ 1 := b₀.le_one
    nlinarith [arctanDrift_le_two x, arctanDrift_pos x]
  have ht2 : |Real.arctan x * (deriv (χ n) x + (1 / 2 : ℝ) * deriv (deriv (χ n)) x)| ≤
      Real.pi * (M₁ + (1 / 2 : ℝ) * M₂) := by
    rw [abs_mul]
    refine mul_le_mul harctan_le ((abs_add_le _ _).trans ?_) (abs_nonneg _) Real.pi_pos.le
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]; linarith [hd1χ_le, hd2χ_le]
  have ht3 : |deriv (χ n) x * deriv Real.arctan x| ≤ M₁ := by
    rw [abs_mul]
    nlinarith [abs_nonneg (deriv (χ n) x), abs_nonneg (deriv Real.arctan x),
      (norm_nonneg _).trans (hM₁ 0)]
  change ‖L₁ (χ n * Real.arctan) x‖ ≤ _
  rw [Real.norm_eq_abs, hsplit]
  exact (abs_add_le _ _).trans
    ((add_le_add_left (abs_add_le _ _) _).trans (by linarith [ht1, ht2, ht3]))

/-- Negative sharpness witness on $\mathbb{R}$: when coercive dissipation fails, the constant-drift
unit-variance diffusion generator $\mathcal{L}_{1, 1} \varphi = \varphi' + \frac{1}{2}\varphi''$
admits **no** Borel probability measure $\mu$ on $\mathbb{R}$ satisfying
$\int_{\mathbb{R}} (\mathcal{L}_{1, 1}\varphi)(x)\,\mathrm{d}\mu(x) = 0$ for all
$\varphi \in C_c^\infty(\mathbb{R})$. -/
theorem not_exists_invariant_probMeasure_const_drift :
    ¬ ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∫ x, diffusionGenerator (fun _ ↦ 1) (fun _ ↦ 1) φ x ∂μ = 0 := by
  rintro ⟨μ, hprob, hμ⟩
  -- Step 1: Construct smooth compactly supported cutoffs `φ n = χ n * arctan`.
  let L₁ := diffusionGenerator (fun _ ↦ 1) (fun _ ↦ 1)
  let b₀ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let χ : ℕ → ℝ → ℝ := fun n x ↦ b₀ (x / ((n : ℝ) + 1))
  let φ : ℕ → ℝ → ℝ := fun n x ↦ χ n x * Real.arctan x
  have hχ_cd : ∀ n, ContDiff ℝ ∞ (χ n) := fun n ↦
    b₀.contDiff.comp (contDiff_id.div_const ((n : ℝ) + 1))
  have hχ_supp : ∀ n, HasCompactSupport (χ n) := fun n ↦ by
    let hhomeo : Homeomorph ℝ ℝ :=
      Homeomorph.mulRight₀ (((n : ℝ) + 1)⁻¹) (inv_ne_zero (by positivity))
    rw [show χ n = b₀ ∘ hhomeo by ext x; simp [χ, hhomeo, div_eq_mul_inv]]
    exact b₀.hasCompactSupport.comp_homeomorph hhomeo
  have hφ_cd : ∀ n, ContDiff ℝ ∞ (φ n) := fun n ↦ (hχ_cd n).mul Real.contDiff_arctan
  have hφ_cd2 : ∀ n, ContDiff ℝ 2 (φ n) := fun n ↦ (hφ_cd n).of_le (by simp)
  have hφ_supp : ∀ n, HasCompactSupport (φ n) := fun n ↦ (hχ_supp n).mul_right
  -- Step 2: Pass to the pointwise limit `arctanDrift` via dominated convergence.
  let f : ℕ → ℝ → ℝ := fun n ↦ L₁ (φ n)
  have hf_meas : ∀ n, AEStronglyMeasurable (f n) μ := fun n ↦
    (continuous_diffusionGenerator_of_contDiff_two continuous_const continuous_const
      (hφ_cd2 n)).aestronglyMeasurable
  obtain ⟨B, hf_bound⟩ := exists_uniform_bound_bump_arctan b₀
  have hf_lim : ∀ x : ℝ, Tendsto (fun n ↦ f n x) atTop (𝓝 (arctanDrift x)) := fun x ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (Nat.floor |x|)] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hx_lt : |x| < (n : ℝ) + 1 :=
      (Nat.lt_floor_add_one |x|).trans_le (by exact_mod_cast Nat.succ_le_succ hn.le)
    have hball : Metric.ball (0 : ℝ) ((n : ℝ) + 1) ∈ 𝓝 x :=
      Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs])
    have hev : φ n =ᶠ[𝓝 x] Real.arctan := by
      filter_upwards [hball] with y hy
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      have hmem : y / ((n : ℝ) + 1) ∈ Metric.closedBall (0 : ℝ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hnpos]
        exact (div_le_one hnpos).mpr hy.le
      dsimp only [φ, χ]; rw [b₀.one_of_mem_closedBall hmem, one_mul]
    symm; dsimp only [f, L₁]
    rw [diffusionGenerator_apply, hev.deriv_eq, hev.deriv.deriv_eq,
      ← diffusionGenerator_apply (fun _ ↦ 1) (fun _ ↦ 1) Real.arctan x]
    exact diffusionGenerator_const_one_arctan x
  have h_tendsto_int : Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, arctanDrift x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ B) hf_meas (integrable_const B)
      (fun n ↦ ae_of_all _ (hf_bound n)) (ae_of_all _ hf_lim)
  rw [show (fun n ↦ ∫ x, f n x ∂μ) = fun _ ↦ 0 from
    funext fun n ↦ hμ (φ n) (hφ_cd n) (hφ_supp n)] at h_tendsto_int
  have hg_int_zero : ∫ x, arctanDrift x ∂μ = 0 :=
    tendsto_nhds_unique h_tendsto_int tendsto_const_nhds
  -- Step 3: Contradict `∫ arctanDrift dμ = 0` with `arctanDrift > 0` everywhere on `(ℝ, μ)`.
  have hg_cont : Continuous arctanDrift :=
    ((continuous_pow 2).sub continuous_id |>.add continuous_const).div
      ((continuous_const.add (continuous_pow 2)).pow 2) fun x ↦ by positivity
  have hg_int : Integrable arctanDrift μ :=
    (integrable_const (2 : ℝ)).mono' hg_cont.aestronglyMeasurable <| ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (arctanDrift_pos x)]; exact arctanDrift_le_two x
  have hsupp_univ : Function.support arctanDrift = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Function.mem_support.mpr (arctanDrift_pos x).ne'
  have hg_int_pos : 0 < ∫ x, arctanDrift x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (arctanDrift_pos x).le) hg_int,
      hsupp_univ, measure_univ]
    exact zero_lt_one
  linarith

end OneDimensionalDiffusionFosterLyapunov

end ProbabilityTheory

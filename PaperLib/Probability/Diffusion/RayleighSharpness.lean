/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import PaperLib.Probability.Distributions.Rayleigh

import PaperLib.Probability.Diffusion.NoncompactAdjoint
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Non-Compact Ornstein–Uhlenbeck Witnesses and the Rayleigh Logarithmic Counterexample

This module establishes non-compact generator-adjoint vanishing for the one-dimensional
Ornstein–Uhlenbeck generator `ProbabilityTheory.ornsteinUhlenbeckGenerator` and proves the
sharpness of finite-energy carré du champ hypotheses via the two-dimensional radial
Ornstein–Uhlenbeck generator and its stationary Rayleigh probability measure, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ornstein–Uhlenbeck polynomial-growth vanishing**: `ornsteinUhlenbeckGenerator γ μ σ f` is
   continuous for $f \in C^2(\mathbb{R})$, satisfies
   $\int_{\mathbb{R}} \mathcal{L}_{\mathrm{OU}}\varphi\,\mathrm{d}\pi_{\gamma,\mu,\sigma} = 0$
   for every $\varphi \in C_c^2(\mathbb{R})$, and extends by carré du champ cutoff commutators to
   all $C^2(\mathbb{R})$ observables whose values and first two derivatives have polynomial growth,
   including $F(x) = x^2$ with quartic Lyapunov domination $V(x) = 1 + (x - \mu)^4$.
2. **Rayleigh logarithmic sharpness counterexample**: for the two-dimensional radial
   Ornstein–Uhlenbeck generator
   `PaperLib.ProbabilityTheory.radialOUGenerator`
   ($(L_{\mathrm{rad}} f)(r) = \bigl(\frac{1}{2 r} - r\bigr) f'(r) + \frac{1}{2} f''(r)$) and its
   stationary Rayleigh probability measure `ProbabilityTheory.rayleighMeasure (1 / √2)`
   ($\mathrm{d}m(r) = 2 r e^{-r^2}\mathbf{1}_{(0, \infty)}(r)\,\mathrm{d}r$),
   $\int L_{\mathrm{rad}}\varphi\,\mathrm{d}m = 0$ for all $\varphi \in C_c^2(\mathbb{R})$ and both
   $\log$ and $L_{\mathrm{rad}}(\log)$ belong to $L^1(m)$, yet
   $\int (L_{\mathrm{rad}} \log)\,\mathrm{d}m = -1 \ne 0$ and
   $\Gamma_{L_{\mathrm{rad}}}(\log, \log) \notin L^1(m)$.

## Main definitions

* `PaperLib.ProbabilityTheory.radialOUGenerator`: two-dimensional radial Ornstein–Uhlenbeck
  differential generator $(L_{\mathrm{rad}} f)(r) = (\frac{1}{2 r} - r) f'(r) + \frac{1}{2} f''(r)$.

## Main results

* `PaperLib.ProbabilityTheory.continuous_ornsteinUhlenbeckGenerator`,
  `PaperLib.ProbabilityTheory.integral_ornsteinUhlenbeckGenerator_eq_zero_of_hasCompactSupport`,
  `PaperLib.ProbabilityTheory.integral_ornsteinUhlenbeckGenerator_eq_zero_of_poly_growth`,
  `PaperLib.ProbabilityTheory.integral_ornsteinUhlenbeckGenerator_sq_eq_zero`,
  `PaperLib.ProbabilityTheory.exists_unbounded_ornsteinUhlenbeck_generator_integral_eq_zero`:
  continuity, compact-support stationarity, polynomial-growth generator-adjoint vanishing, and
  unbounded quadratic Lyapunov realization for `ProbabilityTheory.ornsteinUhlenbeckGenerator`.
* `PaperLib.ProbabilityTheory.radialOUGenerator_def`,
  `PaperLib.ProbabilityTheory.radialOUGenerator_eq_diffusionGenerator`,
  `PaperLib.ProbabilityTheory.radialOUGenerator_apply`,
  `PaperLib.ProbabilityTheory.radialOUGenerator_const`:
  definitional and pointwise API for `PaperLib.ProbabilityTheory.radialOUGenerator`.
* `PaperLib.ProbabilityTheory.integral_radialOUGenerator_eq_zero_of_hasCompactSupport`,
  `PaperLib.ProbabilityTheory.integrable_log_rayleighMeasure`,
  `PaperLib.ProbabilityTheory.radialOUGenerator_log_of_pos`,
  `PaperLib.ProbabilityTheory.ae_radialOUGenerator_log_rayleighMeasure`,
  `PaperLib.ProbabilityTheory.integrable_radialOUGenerator_log_rayleighMeasure`,
  `PaperLib.ProbabilityTheory.integral_radialOUGenerator_log_rayleighMeasure`,
  `PaperLib.ProbabilityTheory.integral_radialOUGenerator_log_rayleighMeasure_ne_zero`,
  `PaperLib.ProbabilityTheory.not_integrable_carreDuChamp_radialOUGenerator_log`:
  compact-support invariance under `rayleighMeasure (1 / √2)` contrasted with logarithmic
  integrability, $\int (L_{\mathrm{rad}} \log)\,\mathrm{d}m = -1 \ne 0$, and non-integrability of
  the carré du champ $\Gamma_{L_{\mathrm{rad}}}(\log, \log)$.

## References

* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin, Vol.
  I, Ch. 2 & Ch. 5, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Probability Theory
  and Stochastic Modelling 99, Ch. 17 & Ch. 19, doi:10.1007/978-3-030-61871-1, ISBN
  978-3-030-61870-4.

## Tags

Ornstein-Uhlenbeck, Rayleigh distribution, radial diffusion, generator adjoint,
carre du champ, sharpness counterexample
-/

public section

open MeasureTheory Filter Set
open _root_.ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section NonCompactUnboundedWitnesses

private lemma integrable_abs_pow_gaussianReal (μ : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k) (gaussianReal μ v) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa only [pow_zero] using integrable_const (1 : ℝ)
  · simpa only [Real.norm_eq_abs, id_eq] using
      (memLp_id_gaussianReal (μ := μ) (v := v) k).integrable_norm_pow hk

-- Non-vacuous unbounded planar Gaussian rotation sanity example for
-- `ProbabilityTheory.integral_eq_zero_of_stopped_supermartingale_lyapunov`.
example :
    ∃ (m : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure m)
      (X : ℝ → (ℝ × ℝ) → ℝ × ℝ) (L : ((ℝ × ℝ) → ℝ) → (ℝ × ℝ) → ℝ) (F V : ℝ × ℝ → ℝ),
      m = (gaussianReal 0 1).prod (gaussianReal 0 1) ∧
      (∀ s, m.map (X s) = m) ∧
      (∀ p s, HasDerivAt (fun u ↦ F (X u p)) (L F (X s p)) s) ∧
      (∀ p s, HasDerivAt (fun u ↦ V (X u p)) (L V (X s p)) s) ∧
      (∀ M : ℝ, ∃ p : ℝ × ℝ, M < |F p|) ∧
      (∀ p, L F p = 4 * p.1 * p.2) ∧ L F (1, 1) ≠ 0 ∧
      (∀ p, 0 < V p) ∧ (∀ p, L V p = 0) ∧
      Tendsto (fun p ↦ |F p| / V p) (Filter.comap (fun p ↦ |F p|) atTop) (𝓝 0) ∧
      Integrable F m ∧ Integrable (L F) m ∧ ∫ p, L F p ∂m = 0 := by
  -- Step 1: Set up the product Gaussian law, rotation flow, generator, observable, and Lyapunov V.
  let γ₁ : Measure ℝ := gaussianReal 0 1
  let m : Measure (ℝ × ℝ) := γ₁.prod γ₁
  let P : Kernel (ℝ × ℝ) (ℝ × ℝ) := Kernel.id
  let X : ℝ → (ℝ × ℝ) → ℝ × ℝ := fun s p ↦ ContinuousLinearMap.rotation s p
  let L : ((ℝ × ℝ) → ℝ) → (ℝ × ℝ) → ℝ := fun f p ↦
    p.2 * deriv (fun u ↦ f (u, p.2)) p.1 - p.1 * deriv (fun v ↦ f (p.1, v)) p.2
  let F : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - p.2 ^ 2
  let V : ℝ × ℝ → ℝ := fun p ↦ 1 + (p.1 ^ 2 + p.2 ^ 2) ^ 2
  let δ : (ℝ × ℝ) → ℕ → (ℝ × ℝ) → ℝ := fun _ n _ ↦ (n : ℝ)
  have hLF_eq : L F = fun p ↦ 4 * p.1 * p.2 := by
    ext ⟨x₁, x₂⟩
    dsimp only [L, F]
    have hd_x₁ : deriv (fun u : ℝ ↦ u ^ 2 - x₂ ^ 2) x₁ = 2 * x₁ :=
      (((hasDerivAt_pow 2 x₁).sub_const (x₂ ^ 2)).deriv).trans (by ring)
    have hd_x₂ : deriv (fun v : ℝ ↦ x₁ ^ 2 - v ^ 2) x₂ = -(2 * x₂) :=
      (((hasDerivAt_const x₂ (x₁ ^ 2)).fun_sub (hasDerivAt_pow 2 x₂)).deriv).trans (by ring)
    rw [hd_x₁, hd_x₂]
    ring
  have hLV_eq : L V = fun _ ↦ 0 := by
    ext ⟨x₁, x₂⟩
    dsimp only [L, V]
    have hd_x₁ : deriv (fun u : ℝ ↦ 1 + (u ^ 2 + x₂ ^ 2) ^ 2) x₁ = 4 * x₁ * (x₁ ^ 2 + x₂ ^ 2) := by
      have hi := (hasDerivAt_pow 2 x₁).add_const (x₂ ^ 2)
      exact (((hasDerivAt_const x₁ (1 : ℝ)).fun_add (hi.fun_pow 2)).deriv).trans (by ring)
    have hd_x₂ : deriv (fun v : ℝ ↦ 1 + (x₁ ^ 2 + v ^ 2) ^ 2) x₂ = 4 * x₂ * (x₁ ^ 2 + x₂ ^ 2) := by
      have hi := (hasDerivAt_const x₂ (x₁ ^ 2)).fun_add (hasDerivAt_pow 2 x₂)
      exact (((hasDerivAt_const x₂ (1 : ℝ)).fun_add (hi.fun_pow 2)).deriv).trans (by ring)
    rw [hd_x₁, hd_x₂]
    ring
  -- Step 2: Verify infinitesimal flow derivatives, Lyapunov invariance, domination, and L¹ bounds.
  have hF_deriv : ∀ p s, HasDerivAt (fun u ↦ F (X u p)) (L F (X s p)) s := fun x s ↦ by
    rw [hLF_eq]
    have hcoord₁ := ((Real.hasDerivAt_cos s).mul_const x.1).fun_add
      ((Real.hasDerivAt_sin s).mul_const x.2)
    have hcoord₂ := ((Real.hasDerivAt_sin s).fun_neg.mul_const x.1).fun_add
      ((Real.hasDerivAt_cos s).mul_const x.2)
    rw [show (fun u ↦ F (X u x)) = fun u ↦ (Real.cos u * x.1 + Real.sin u * x.2) ^ 2 -
      (-Real.sin u * x.1 + Real.cos u * x.2) ^ 2 by
      ext u
      simp only [F, X, ContinuousLinearMap.rotation_apply, smul_eq_mul]]
    convert (hcoord₁.fun_pow 2).fun_sub (hcoord₂.fun_pow 2) using 1
    simp only [X, ContinuousLinearMap.rotation_apply, smul_eq_mul]
    ring
  have hV_inv : ∀ x s, V (X s x) = V x := fun x s ↦ by
    dsimp only [V, X]
    rw [ContinuousLinearMap.rotation_apply]
    simp only [smul_eq_mul]
    rw [show (Real.cos s * x.1 + Real.sin s * x.2) ^ 2 +
      (-Real.sin s * x.1 + Real.cos s * x.2) ^ 2 = x.1 ^ 2 + x.2 ^ 2 by
      linear_combination (x.1 ^ 2 + x.2 ^ 2) * Real.sin_sq_add_cos_sq s]
  have hV_deriv : ∀ p s, HasDerivAt (fun u ↦ V (X u p)) (L V (X s p)) s := fun x s ↦ by
    rw [hLV_eq, show (fun u ↦ V (X u x)) = fun _ ↦ V x from funext (hV_inv x)]
    exact hasDerivAt_const s (V x)
  have hF_unb : ∀ M : ℝ, ∃ p : ℝ × ℝ, M < |F p| := fun M ↦ ⟨(|M| + 1, 0), by
    dsimp only [F]
    rw [zero_pow two_ne_zero, sub_zero, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg M, le_abs_self M]⟩
  have hV_pos : ∀ p, 0 < V p := fun p ↦ by dsimp only [V]; positivity
  have h_ratio : Tendsto (fun p ↦ |F p| / V p) (Filter.comap (fun p ↦ |F p|) atTop) (𝓝 0) := by
    rw [lyapunov_domination_iff_tendsto_div_zero hV_pos]
    intro ε hε
    refine ⟨1 / ε, by positivity, fun p hp ↦ ?_⟩
    have hFle : |F p| ≤ p.1 ^ 2 + p.2 ^ 2 :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)])
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hFle 2
    have hmul : 1 ≤ ε * |F p| := by
      have := mul_le_mul_of_nonneg_left hp hε.le
      rwa [mul_one_div_cancel hε.ne'] at this
    dsimp only [V]
    nlinarith [abs_nonneg (F p)]
  have hsq_γ₁ : Integrable (fun x : ℝ ↦ x ^ 2) γ₁ := by
    simpa only [sq_abs] using integrable_abs_pow_gaussianReal 0 1 2
  have hid_γ₁ : Integrable (fun x : ℝ ↦ x) γ₁ := IsGaussian.integrable_id
  have hF_int : Integrable F m := (hsq_γ₁.comp_fst γ₁).sub (hsq_γ₁.comp_snd γ₁)
  have hLF_int : Integrable (L F) m := by
    rw [hLF_eq]
    simpa only [mul_assoc] using (hid_γ₁.mul_prod hid_γ₁).const_mul 4
  have hX_cont : Continuous (Function.uncurry X) := by
    have heq : Function.uncurry X = fun q : ℝ × (ℝ × ℝ) ↦
        (Real.cos q.1 * q.2.1 + Real.sin q.1 * q.2.2,
         -Real.sin q.1 * q.2.1 + Real.cos q.1 * q.2.2) := by
      ext ⟨s, x₁, x₂⟩ <;> simp [X, ContinuousLinearMap.rotation_apply]
    rw [heq]
    fun_prop
  have hm_inv : ∀ s ∈ Ioc (0 : ℝ) 1, (P ∘ₘ m).map (X s) = m := fun s _ ↦ by
    rw [show P ∘ₘ m = m from Measure.id_comp]
    exact IsGaussian.map_rotation_eq_self (μ := γ₁) integral_id_gaussianReal s
  -- Step 3: Apply the stopped-supermartingale Lyapunov generator-adjoint criterion.
  have h_zero : ∫ p, L F p ∂m = 0 := by
    refine integral_eq_zero_of_stopped_supermartingale_lyapunov (P := P) (δ := δ) (k := 0)
      (t := 1) zero_lt_one hX_cont.measurable hm_inv (by dsimp [F]; fun_prop)
      hF_int hLF_int hV_pos (fun p ↦ by rw [hLV_eq]; simp) h_ratio (ae_of_all _ fun x ↦ ?_)
    rw [show P x = Measure.dirac x from Kernel.id_apply x]
    refine ⟨fun _ ↦ aemeasurable_const, fun n ↦ ?_, fun _ ↦ integrable_dirac (by simp),
      fun _ ↦ integrable_dirac (by simp), fun n ↦ ?_,
      fun n ↦ ae_of_all _ fun _ ↦ Nat.cast_nonneg n, ae_of_all _ fun _ ↦ ?_,
      ae_of_all _ fun _ ↦ ?_⟩
    · rw [integral_dirac, integral_dirac]
      set τ : ℝ := min 1 (n : ℝ)
      have hτ_nn : 0 ≤ τ := le_min zero_le_one (Nat.cast_nonneg n)
      have hcont_LF : Continuous (fun s : ℝ ↦ L F (X s x)) := by
        rw [hLF_eq]
        have hxs := hX_cont.comp (continuous_id.prodMk (continuous_const (y := x)))
        exact (continuous_const.mul hxs.fst).mul hxs.snd
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hF_deriv x s) (hcont_LF.intervalIntegrable 0 τ)
      rw [intervalIntegral.integral_of_le hτ_nn,
        show X 0 x = x by ext <;> simp [X, ContinuousLinearMap.rotation_apply]] at hftc
      exact hftc.symm
    · rw [integral_dirac, integral_dirac]
      simp [hLV_eq, hV_inv]
    · exact tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ hn ↦
        (min_eq_left (Nat.one_le_cast.mpr hn)).symm)
    · exact tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun _ hn ↦ by
        dsimp only [δ]
        rw [min_eq_left (Nat.one_le_cast.mpr hn)])
  refine ⟨m, inferInstance, X, L, F, V, rfl,
    fun s ↦ IsGaussian.map_rotation_eq_self (μ := γ₁) integral_id_gaussianReal s,
    hF_deriv, hV_deriv, hF_unb, fun p ↦ congrFun hLF_eq p, ?_, hV_pos,
    fun p ↦ congrFun hLV_eq p, h_ratio, hF_int, hLF_int, h_zero⟩
  rw [hLF_eq]
  norm_num

private lemma integral_univ_deriv_eq_zero {H : ℝ → ℝ}
    (hH_cd : ContDiff ℝ 1 H) (hH_supp : HasCompactSupport H) :
    ∫ x : ℝ, deriv H x = 0 := by
  have hdH_int : Integrable (deriv H) volume :=
    (hH_cd.continuous_deriv le_rfl).integrable_of_hasCompactSupport hH_supp.deriv
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1 h2
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union hdisj measurableSet_Ioi hdH_int.integrableOn hdH_int.integrableOn,
    HasCompactSupport.integral_Iic_deriv_eq hH_cd hH_supp 0,
    HasCompactSupport.integral_Ioi_deriv_eq hH_cd hH_supp 0, add_neg_cancel]

/-- Continuity of `ProbabilityTheory.ornsteinUhlenbeckGenerator γ μ σ f` whenever
$f \in C^2(\mathbb{R})$. -/
@[fun_prop]
theorem continuous_ornsteinUhlenbeckGenerator (γ μ σ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (ornsteinUhlenbeckGenerator γ μ σ f) := by
  have hd1_cd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have hd2_cont : Continuous (deriv (deriv f)) := (contDiff_one_iff_deriv.mp hd1_cd).2
  rw [ornsteinUhlenbeckGenerator_def, diffusionGenerator_def]
  exact ((continuous_const.mul (continuous_id.sub continuous_const)).mul hd1_cd.continuous).add
    (continuous_const.mul hd2_cont)

/-- Infinitesimal stationarity of `ProbabilityTheory.ornsteinUhlenbeckStationaryMeasure` on
compactly supported $C^2$ observables: for $\gamma > 0$, $\mu \in \mathbb{R}$, $\sigma \ne 0$, and
every $\varphi \in C_c^2(\mathbb{R})$, both $\mathcal{L}_{\mathrm{OU}}\varphi \in L^1(\pi)$ and
$\int_{\mathbb{R}} (\mathcal{L}_{\mathrm{OU}}\varphi)(x)\,\mathrm{d}\pi_{\gamma, \mu, \sigma}(x) =
0$. -/
theorem integral_ornsteinUhlenbeckGenerator_eq_zero_of_hasCompactSupport {γ μ σ : ℝ}
    (hγ : 0 < γ) (hσ : σ ≠ 0) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    Integrable (ornsteinUhlenbeckGenerator γ μ σ φ)
        (ornsteinUhlenbeckStationaryMeasure γ μ σ) ∧
      ∫ x, ornsteinUhlenbeckGenerator γ μ σ φ x
        ∂(ornsteinUhlenbeckStationaryMeasure γ μ σ) = 0 := by
  have hd1_cd : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
  have hsupp_d1 : HasCompactSupport (deriv φ) := hsupp.deriv
  have hsupp_d2 : HasCompactSupport (deriv (deriv φ)) := hsupp_d1.deriv
  have hLφ_supp : HasCompactSupport (ornsteinUhlenbeckGenerator γ μ σ φ) := by
    refine HasCompactSupport.intro (hsupp_d1.isCompact.union hsupp_d2.isCompact) fun x hx ↦ ?_
    rw [mem_union, not_or] at hx
    rw [ornsteinUhlenbeckGenerator_apply, image_eq_zero_of_notMem_tsupport hx.1,
      image_eq_zero_of_notMem_tsupport hx.2]
    ring
  refine ⟨(continuous_ornsteinUhlenbeckGenerator γ μ σ hφ).integrable_of_hasCompactSupport
    hLφ_supp, ?_⟩
  set v : ℝ≥0 := Real.toNNReal (σ ^ 2 / (2 * γ))
  have hv_coe : (v : ℝ) = σ ^ 2 / (2 * γ) :=
    Real.coe_toNNReal _ (div_nonneg (sq_nonneg σ) (by positivity))
  have hv_pos : 0 < (v : ℝ) := by
    rw [hv_coe]
    exact div_pos (sq_pos_of_ne_zero hσ) (by positivity)
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_pos
  rw [ornsteinUhlenbeckStationaryMeasure_def, integral_gaussianReal_eq_integral_smul hv_ne]
  let c₀ : ℝ := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  let ρ : ℝ → ℝ := fun x ↦ c₀ * Real.exp (-(x - μ) ^ 2 / (2 * (v : ℝ)))
  let H : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * σ ^ 2 * ρ x * deriv φ x
  have hρ_cd : ContDiff ℝ 1 ρ := by dsimp only [ρ]; fun_prop
  have hH_cd : ContDiff ℝ 1 H := (contDiff_const.mul hρ_cd).mul hd1_cd
  have hH_supp : HasCompactSupport H := hsupp_d1.mul_left
  have hderiv_H : ∀ x, deriv H x = ρ x * ornsteinUhlenbeckGenerator γ μ σ φ x := fun x ↦ by
    have hq : HasDerivAt (fun y ↦ -(y - μ) ^ 2 / (2 * (v : ℝ))) (-(x - μ) / (v : ℝ)) x := by
      have h1 := (((hasDerivAt_id' x).sub_const μ).fun_pow 2).fun_neg.div_const (2 * (v : ℝ))
      convert h1 using 1
      push_cast
      field_simp [hv_pos.ne']
    have hρ_d : HasDerivAt ρ (ρ x * (-(x - μ) / (v : ℝ))) x := by
      convert hq.exp.const_mul c₀ using 1
      dsimp only [ρ]
      ring
    have hH_d := (hρ_d.const_mul ((1 / 2 : ℝ) * σ ^ 2)).fun_mul
      (hd1_cd.differentiable one_ne_zero x).hasDerivAt
    dsimp only [H]
    rw [hH_d.deriv, ornsteinUhlenbeckGenerator_apply, hv_coe]
    field_simp [hγ.ne', pow_ne_zero 2 hσ]
  rw [show (fun x ↦ gaussianPDFReal μ v x • ornsteinUhlenbeckGenerator γ μ σ φ x) = deriv H by
    ext x
    rw [smul_eq_mul, hderiv_H x]
    rfl]
  exact integral_univ_deriv_eq_zero hH_cd hH_supp

private lemma integrable_ou_poly_growth {γ μ σ C : ℝ} {k : ℕ} {F : ℝ → ℝ}
    (hγ : 0 < γ) (hF_cd : ContDiff ℝ 2 F)
    (hC : ∀ x, |F x| ≤ C * (1 + |x| ^ k) ∧
      |deriv F x| ≤ C * (1 + |x| ^ k) ∧ |deriv (deriv F) x| ≤ C * (1 + |x| ^ k)) :
    Integrable F (ornsteinUhlenbeckStationaryMeasure γ μ σ) ∧
      Integrable (ornsteinUhlenbeckGenerator γ μ σ F)
        (ornsteinUhlenbeckStationaryMeasure γ μ σ) ∧
      Integrable (bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) F F)
        (ornsteinUhlenbeckStationaryMeasure γ μ σ) := by
  let π : Measure ℝ := ornsteinUhlenbeckStationaryMeasure γ μ σ
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2 / (2 * γ))
  have hpoly_int : ∀ m : ℕ, Integrable (fun x : ℝ ↦ |x| ^ m) π :=
    fun m ↦ integrable_abs_pow_gaussianReal μ v m
  have hdom_k : Integrable (fun x : ℝ ↦ C * (1 + |x| ^ k)) π :=
    ((integrable_const 1).add (hpoly_int k)).const_mul C
  have hF_int : Integrable F π := hdom_k.mono' hF_cd.continuous.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (hC x).1)
  have hd1_cd : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp hF_cd).2.2
  have hLF_cont : Continuous (ornsteinUhlenbeckGenerator γ μ σ F) :=
    continuous_ornsteinUhlenbeckGenerator γ μ σ hF_cd
  have hLF_int : Integrable (ornsteinUhlenbeckGenerator γ μ σ F) π := by
    have hterm1 : Integrable (fun x : ℝ ↦
        γ * C * (|x| + |μ| + |x| ^ (k + 1) + |μ| * |x| ^ k)) π :=
      ((((hpoly_int 1).congr (ae_of_all _ fun x ↦ pow_one |x|)).add (integrable_const |μ|)).add
        (hpoly_int (k + 1)) |>.add ((hpoly_int k).const_mul |μ|)).const_mul (γ * C)
    refine (hterm1.add (hdom_k.const_mul ((1 / 2 : ℝ) * σ ^ 2))).mono'
      hLF_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, ornsteinUhlenbeckGenerator_apply]
    have hxμ : |x - μ| ≤ |x| + |μ| := by simpa [sub_eq_add_neg] using abs_add_le x (-μ)
    have hdrift_bd : |-γ * (x - μ) * deriv F x| ≤
        γ * C * (|x| + |μ| + |x| ^ (k + 1) + |μ| * |x| ^ k) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hγ, pow_succ']
      have := mul_le_mul (mul_le_mul_of_nonneg_left hxμ hγ.le) (hC x).2.1
        (abs_nonneg _) (mul_nonneg hγ.le (by positivity))
      linarith
    have hdiff_bd : |(1 / 2 : ℝ) * σ ^ 2 * deriv (deriv F) x| ≤
        (1 / 2 : ℝ) * σ ^ 2 * (C * (1 + |x| ^ k)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hC x).2.2 (by positivity)
    exact (abs_add_le _ _).trans (add_le_add hdrift_bd hdiff_bd)
  have hΓF_int : Integrable (bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) F F) π := by
    rw [show bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) F F =
      fun x ↦ (1 / 2 : ℝ) * σ ^ 2 * (deriv F x) ^ 2 from
      funext fun x ↦ bilinearCarreDuChamp_diffusionGenerator_self _ _ hF_cd x]
    refine ((((integrable_const 1).add (hpoly_int (2 * k))).const_mul (2 * C ^ 2)).const_mul
      ((1 / 2 : ℝ) * σ ^ 2)).mono'
      ((continuous_const.mul (hd1_cd.continuous.pow 2)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsq_deriv : (deriv F x) ^ 2 ≤ (C * (1 + |x| ^ k)) ^ 2 := by
      rw [← sq_abs (deriv F x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC x).2.1 2
    have hpow2k : (|x| ^ k) ^ 2 = |x| ^ (2 * k) := by rw [← pow_mul, mul_comm]
    nlinarith [sq_nonneg (1 - |x| ^ k), sq_nonneg C]
  exact ⟨hF_int, hLF_int, hΓF_int⟩

private lemma scaledBump_derivs (b₀ : ContDiffBump (0 : ℝ)) (μ : ℝ) (n : ℕ) :
    let χ : ℝ → ℝ := fun x ↦ b₀ ((x - μ) / ((n : ℝ) + 1))
    ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      (∀ x, deriv χ x = ((n : ℝ) + 1)⁻¹ * deriv b₀ ((x - μ) / ((n : ℝ) + 1))) ∧
      (∀ x, deriv (deriv χ) x =
        (((n : ℝ) + 1)⁻¹) ^ 2 * deriv (deriv b₀) ((x - μ) / ((n : ℝ) + 1))) := by
  intro χ
  have hb₀_cd : ContDiff ℝ 2 b₀ := b₀.contDiff
  have hb₀_d1_cd : ContDiff ℝ 1 (deriv b₀) := (contDiff_succ_iff_deriv.mp hb₀_cd).2.2
  refine ⟨hb₀_cd.comp ((contDiff_id.sub contDiff_const).div_const ((n : ℝ) + 1)), ?_, ?_, ?_⟩
  · let hhomeo : Homeomorph ℝ ℝ :=
      (Homeomorph.subRight μ).trans (Homeomorph.mulRight₀ (((n : ℝ) + 1)⁻¹)
        (inv_ne_zero (by positivity)))
    rw [show χ = b₀ ∘ hhomeo by ext x; simp [χ, hhomeo, div_eq_mul_inv]]
    exact b₀.hasCompactSupport.comp_homeomorph hhomeo
  · intro x
    have h_aff : HasDerivAt (fun y : ℝ ↦ (y - μ) / ((n : ℝ) + 1)) (((n : ℝ) + 1)⁻¹) x := by
      simpa only [one_div] using ((hasDerivAt_id' x).sub_const μ).div_const ((n : ℝ) + 1)
    have h_hd : HasDerivAt χ (deriv b₀ ((x - μ) / ((n : ℝ) + 1)) * ((n : ℝ) + 1)⁻¹) x :=
      (hb₀_cd.differentiable two_ne_zero _).hasDerivAt.comp x h_aff
    exact h_hd.deriv.trans (by ring)
  · intro x
    have h_aff : HasDerivAt (fun y : ℝ ↦ (y - μ) / ((n : ℝ) + 1)) (((n : ℝ) + 1)⁻¹) x := by
      simpa only [one_div] using ((hasDerivAt_id' x).sub_const μ).div_const ((n : ℝ) + 1)
    have h_d1 : deriv χ = fun y ↦ ((n : ℝ) + 1)⁻¹ * deriv b₀ ((y - μ) / ((n : ℝ) + 1)) := by
      ext y
      have h_aff_y : HasDerivAt (fun z : ℝ ↦ (z - μ) / ((n : ℝ) + 1)) (((n : ℝ) + 1)⁻¹) y := by
        simpa only [one_div] using ((hasDerivAt_id' y).sub_const μ).div_const ((n : ℝ) + 1)
      exact ((hb₀_cd.differentiable two_ne_zero _).hasDerivAt.comp y h_aff_y).deriv.trans (by ring)
    have h_hd : HasDerivAt (fun y ↦ ((n : ℝ) + 1)⁻¹ * deriv b₀ ((y - μ) / ((n : ℝ) + 1)))
        (((n : ℝ) + 1)⁻¹ * (deriv (deriv b₀) ((x - μ) / ((n : ℝ) + 1)) * ((n : ℝ) + 1)⁻¹)) x :=
      ((hb₀_d1_cd.differentiable one_ne_zero _).hasDerivAt.comp x h_aff).const_mul _
    rw [h_d1]
    exact h_hd.deriv.trans (by ring)

private lemma scaledBump_eventually_one (μ : ℝ) (x : ℝ) :
    let b₀ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    ∀ᶠ n : ℕ in atTop, (fun y ↦ b₀ ((y - μ) / ((n : ℝ) + 1))) =ᶠ[𝓝 x] 1 := by
  intro b₀
  filter_upwards [eventually_gt_atTop (Nat.ceil (|x - μ| + 1))] with n hn
  have hlt : |x - μ| + 1 < (n : ℝ) + 1 := by
    linarith [Nat.le_ceil (|x - μ| + 1), (Nat.cast_lt (α := ℝ)).mpr hn]
  refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball x 1, Metric.ball_mem_nhds x
    zero_lt_one, fun y hy ↦ b₀.one_of_mem_closedBall ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, show b₀.rIn = 1 from rfl,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  refine (div_le_one (by positivity)).mpr ?_
  have htri : |y - μ| ≤ |y - x| + |x - μ| := by
    simpa [sub_add_sub_cancel] using abs_add_le (y - x) (x - μ)
  linarith

/-- Non-compact generator-adjoint vanishing for `ProbabilityTheory.ornsteinUhlenbeckGenerator` on
arbitrary $C^2(\mathbb{R})$ observables whose value and first two derivatives have at most
polynomial growth, proved via `ProbabilityTheory.integral_eq_zero_of_carreDuChamp_cutoff` with
smooth radially dilated `ContDiffBump` cutoffs centered at $\mu$. -/
theorem integral_ornsteinUhlenbeckGenerator_eq_zero_of_poly_growth {γ μ σ : ℝ}
    (hγ : 0 < γ) (hσ : σ ≠ 0) {F : ℝ → ℝ} (hF_cd : ContDiff ℝ 2 F)
    (hpoly : ∃ C ≥ 0, ∃ k : ℕ, ∀ x,
      |F x| ≤ C * (1 + |x| ^ k) ∧ |deriv F x| ≤ C * (1 + |x| ^ k) ∧
      |deriv (deriv F) x| ≤ C * (1 + |x| ^ k)) :
    Integrable F (ornsteinUhlenbeckStationaryMeasure γ μ σ) ∧
      Integrable (ornsteinUhlenbeckGenerator γ μ σ F)
        (ornsteinUhlenbeckStationaryMeasure γ μ σ) ∧
      ∫ x, ornsteinUhlenbeckGenerator γ μ σ F x
        ∂(ornsteinUhlenbeckStationaryMeasure γ μ σ) = 0 := by
  -- Step 1: Establish L¹ bounds for `F`, `L F`, and `Γ_L(F, F)` and construct dilated bump cutoffs.
  let π : Measure ℝ := ornsteinUhlenbeckStationaryMeasure γ μ σ
  obtain ⟨C, _, k, hC⟩ := hpoly
  obtain ⟨hF_int, hLF_int, hΓF_int⟩ := integrable_ou_poly_growth hγ hF_cd hC
  let b₀ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb₀_cd : ContDiff ℝ 2 b₀ := b₀.contDiff
  have hb₀_d1_cd : ContDiff ℝ 1 (deriv b₀) := (contDiff_succ_iff_deriv.mp hb₀_cd).2.2
  have hb₀_d2_cont : Continuous (deriv (deriv b₀)) := (contDiff_one_iff_deriv.mp hb₀_d1_cd).2
  obtain ⟨M₁, hM₁⟩ := b₀.hasCompactSupport.deriv.exists_bound_of_continuous hb₀_d1_cd.continuous
  obtain ⟨M_u, hMu⟩ := (b₀.hasCompactSupport.deriv.mul_left :
    HasCompactSupport (fun u : ℝ ↦ u * deriv b₀ u)).exists_bound_of_continuous
      (continuous_id.mul hb₀_d1_cd.continuous)
  obtain ⟨M₂, hM₂⟩ := b₀.hasCompactSupport.deriv.deriv.exists_bound_of_continuous hb₀_d2_cont
  let χ : ℕ → ℝ → ℝ := fun n x ↦ b₀ ((x - μ) / ((n : ℝ) + 1))
  have hχ_cd : ∀ n, ContDiff ℝ 2 (χ n) := fun n ↦ (scaledBump_derivs b₀ μ n).1
  have hχ_supp : ∀ n, HasCompactSupport (χ n) := fun n ↦ (scaledBump_derivs b₀ μ n).2.1
  have hderiv_χ : ∀ n x, deriv (χ n) x =
      ((n : ℝ) + 1)⁻¹ * deriv b₀ ((x - μ) / ((n : ℝ) + 1)) :=
    fun n ↦ (scaledBump_derivs b₀ μ n).2.2.1
  have hderiv2_χ : ∀ n x, deriv (deriv (χ n)) x =
      (((n : ℝ) + 1)⁻¹) ^ 2 * deriv (deriv b₀) ((x - μ) / ((n : ℝ) + 1)) :=
    fun n ↦ (scaledBump_derivs b₀ μ n).2.2.2
  have hχ_ev_one : ∀ x, ∀ᶠ n : ℕ in atTop, χ n =ᶠ[𝓝 x] 1 := scaledBump_eventually_one μ
  -- Step 2: Verify compact-support vanishing on `χ n * F` and carré du champ energy bounds.
  have hcore : ∀ n, Integrable (ornsteinUhlenbeckGenerator γ μ σ (χ n * F)) π ∧
      ∫ x, ornsteinUhlenbeckGenerator γ μ σ (χ n * F) x ∂π = 0 := fun n ↦
    integral_ornsteinUhlenbeckGenerator_eq_zero_of_hasCompactSupport hγ hσ
      ((hχ_cd n).mul hF_cd) (hχ_supp n).mul_right
  have hΓχ_bound : ∀ n x,
      bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) (χ n) (χ n) x ≤
        (1 / 2 : ℝ) * σ ^ 2 * (max M₁ 0) ^ 2 / ((n : ℝ) + 1) ^ 2 := fun n x ↦ by
    rw [ornsteinUhlenbeckGenerator_eq_diffusionGenerator,
      bilinearCarreDuChamp_diffusionGenerator_self _ _ (hχ_cd n) x, hderiv_χ]
    have hbd1 : |deriv b₀ ((x - μ) / ((n : ℝ) + 1))| ≤ max M₁ 0 := by
      have := hM₁ ((x - μ) / ((n : ℝ) + 1))
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    have hsq1 : (deriv b₀ ((x - μ) / ((n : ℝ) + 1))) ^ 2 ≤ (max M₁ 0) ^ 2 := by
      rw [← sq_abs (deriv b₀ _)]
      exact pow_le_pow_left₀ (abs_nonneg _) hbd1 2
    rw [show (1 / 2 : ℝ) * σ ^ 2 * (((n : ℝ) + 1)⁻¹ * deriv b₀ ((x - μ) / ((n : ℝ) + 1))) ^ 2 =
      (1 / 2 : ℝ) * σ ^ 2 * (deriv b₀ ((x - μ) / ((n : ℝ) + 1))) ^ 2 / ((n : ℝ) + 1) ^ 2 by
      rw [mul_pow, inv_pow, div_eq_mul_inv]
      ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq1 (by positivity)) (sq_nonneg _)
  have hΓχ_int : ∀ n,
      Integrable (bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) (χ n) (χ n)) π :=
    fun n ↦ by
      have hd1 : ContDiff ℝ 1 (deriv (χ n)) := (contDiff_succ_iff_deriv.mp (hχ_cd n)).2.2
      have hmeas : AEStronglyMeasurable
          (bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) (χ n) (χ n)) π := by
        rw [show bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) (χ n) (χ n) =
          fun x ↦ (1 / 2 : ℝ) * σ ^ 2 * (deriv (χ n) x) ^ 2 from
          funext fun x ↦ bilinearCarreDuChamp_diffusionGenerator_self _ _ (hχ_cd n) x]
        exact (continuous_const.mul (hd1.continuous.pow 2)).aestronglyMeasurable
      exact (integrable_const _).mono' hmeas (ae_of_all _ fun x ↦ by
        have hnn : 0 ≤ bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) (χ n) (χ n) x :=
          bilinearCarreDuChamp_diffusionGenerator_self_nonneg _ (hχ_cd n) (sq_nonneg σ)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact hΓχ_bound n x)
  -- Step 3: Conclude `∫ L F ∂π = 0` via the finite-energy carré du champ cutoff criterion.
  refine ⟨hF_int, hLF_int, ?_⟩
  refine integral_eq_zero_of_carreDuChamp_cutoff (χ := χ) hF_int hLF_int
    (ae_of_all _ fun x ↦
      bilinearCarreDuChamp_diffusionGenerator_self_nonneg _ hF_cd (sq_nonneg σ))
    hΓF_int (fun n ↦ (hcore n).1) (fun n ↦ (hcore n).2)
    (fun n ↦ (hχ_cd n).continuous.aestronglyMeasurable)
    ⟨1, fun n ↦ ae_of_all _ fun x ↦ by rw [abs_of_nonneg (b₀.nonneg' _)]; exact b₀.le_one⟩
    (ae_of_all _ fun x ↦ tendsto_const_nhds.congr'
      ((hχ_ev_one x).mono fun _ hn ↦ hn.self_of_nhds.symm))
    (fun n ↦ (continuous_ornsteinUhlenbeckGenerator γ μ σ (hχ_cd n)).aestronglyMeasurable)
    ⟨γ * max M_u 0 + (1 / 2 : ℝ) * σ ^ 2 * max M₂ 0, fun n ↦ ae_of_all _ fun x ↦ ?_⟩
    (ae_of_all _ fun x ↦ ?_)
    (fun n ↦ ae_of_all _ fun x ↦
      bilinearCarreDuChamp_diffusionGenerator_self_nonneg _ (hχ_cd n) (sq_nonneg σ))
    hΓχ_int ?_
    (fun n ↦ ae_of_all _ fun x ↦
      abs_bilinearCarreDuChamp_diffusionGenerator_le _ (sq_nonneg σ) (hχ_cd n) hF_cd)
  · rw [ornsteinUhlenbeckGenerator_apply, hderiv_χ, hderiv2_χ]
    set u : ℝ := (x - μ) / ((n : ℝ) + 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hu_eq : (x - μ) * (((n : ℝ) + 1)⁻¹ * deriv b₀ u) = u * deriv b₀ u := by
      dsimp only [u]
      field_simp [hn_pos.ne']
    have hdrift_bd : |-γ * (x - μ) * (((n : ℝ) + 1)⁻¹ * deriv b₀ u)| ≤ γ * max M_u 0 := by
      have hrew : -γ * (x - μ) * (((n : ℝ) + 1)⁻¹ * deriv b₀ u) = -γ * (u * deriv b₀ u) := by
        linear_combination -γ * hu_eq
      rw [hrew, abs_mul, abs_neg, abs_of_pos hγ]
      have hbu : |u * deriv b₀ u| ≤ max M_u 0 := by
        have := hMu u
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left hbu hγ.le
    have hdiff_bd : |(1 / 2 : ℝ) * σ ^ 2 * ((((n : ℝ) + 1)⁻¹) ^ 2 * deriv (deriv b₀) u)| ≤
        (1 / 2 : ℝ) * σ ^ 2 * max M₂ 0 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * σ ^ 2),
        abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
      have hinv_le : (((n : ℝ) + 1)⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr hn_pos.le]
      have hbd2 : |deriv (deriv b₀) u| ≤ max M₂ 0 := by
        have := hM₂ u
        rw [Real.norm_eq_abs] at this
        exact this.trans (le_max_left _ _)
      have hprod := mul_le_mul hinv_le hbd2 (abs_nonneg _) zero_le_one
      rw [one_mul] at hprod
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    exact (abs_add_le _ _).trans (add_le_add hdrift_bd hdiff_bd)
  · refine tendsto_const_nhds.congr' ((hχ_ev_one x).mono fun n hn ↦ ?_)
    have hd1 : deriv (χ n) =ᶠ[𝓝 x] 0 := by
      refine hn.deriv.trans (EventuallyEq.of_eq ?_)
      ext y
      exact deriv_const y (1 : ℝ)
    have hd1x : deriv (χ n) x = 0 := hd1.self_of_nhds
    have hd2 : deriv (deriv (χ n)) x = 0 := by
      simpa only [Pi.zero_apply] using (hd1.deriv_eq).trans (deriv_const x (0 : ℝ))
    dsimp only
    rw [ornsteinUhlenbeckGenerator_apply, hd1x, hd2]
    ring
  · have hdiv : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * σ ^ 2 * (max M₁ 0) ^ 2 / ((n : ℝ) + 1) ^ 2)
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    exact squeeze_zero (fun n ↦ integral_nonneg fun x ↦
      bilinearCarreDuChamp_diffusionGenerator_self_nonneg _ (hχ_cd n) (sq_nonneg σ))
      (fun n ↦ (integral_mono (hΓχ_int n) (integrable_const _) (hΓχ_bound n)).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])) hdiv

private lemma poly_growth_sq : ∃ C ≥ 0, ∃ k : ℕ, ∀ x : ℝ,
    |x ^ 2| ≤ C * (1 + |x| ^ k) ∧ |deriv (fun y : ℝ ↦ y ^ 2) x| ≤ C * (1 + |x| ^ k) ∧
    |deriv (deriv (fun y : ℝ ↦ y ^ 2)) x| ≤ C * (1 + |x| ^ k) := by
  refine ⟨2, zero_le_two, 2, fun x ↦ ?_⟩
  have hd1 : deriv (fun y : ℝ ↦ y ^ 2) = fun y ↦ 2 * y := funext fun y ↦ by simp
  have hd2 : deriv (fun y : ℝ ↦ 2 * y) x = 2 := by
    simpa only [mul_one] using ((hasDerivAt_id' x).const_mul 2).deriv
  rw [hd1, hd2]
  exact ⟨by rw [abs_of_nonneg (sq_nonneg x), ← sq_abs x]; nlinarith [sq_nonneg |x|],
    by dsimp only; rw [abs_mul, abs_of_nonneg zero_le_two]; nlinarith [sq_nonneg (|x| - 1 / 2)],
    by rw [abs_of_nonneg zero_le_two]; nlinarith [sq_nonneg |x|]⟩

/-- Explicit unbounded quadratic specialization of
`PaperLib.ProbabilityTheory.integral_ornsteinUhlenbeckGenerator_eq_zero_of_poly_growth`: for
$\gamma > 0$, $\mu \in \mathbb{R}$, $\sigma \ne 0$, the unbounded observable $y \mapsto y^2$
satisfies
$\int_{\mathbb{R}} (\mathcal{L}_{\mathrm{OU}}(y \mapsto y^2))\,\mathrm{d}\pi_{\gamma, \mu, \sigma} =
0$. -/
theorem integral_ornsteinUhlenbeckGenerator_sq_eq_zero {γ μ σ : ℝ}
    (hγ : 0 < γ) (hσ : σ ≠ 0) :
    ∫ x, ornsteinUhlenbeckGenerator γ μ σ (fun y ↦ y ^ 2) x
      ∂(ornsteinUhlenbeckStationaryMeasure γ μ σ) = 0 :=
  (integral_ornsteinUhlenbeckGenerator_eq_zero_of_poly_growth hγ hσ
    (show ContDiff ℝ 2 (fun y : ℝ ↦ y ^ 2) from contDiff_id.pow 2) poly_growth_sq).2.2

/-- Existence of an unbounded $C^2(\mathbb{R})$ observable $F$ (specifically $F(x) = x^2$)
dominated by the quartic Lyapunov function $V(x) = 1 + (x - \mu)^4$ for
`ProbabilityTheory.ornsteinUhlenbeckGenerator`: for $\gamma > 0$, $\mu \in \mathbb{R}$, and
$\sigma \ne 0$, $(\mathcal{L}_{\mathrm{OU}} F)(\mu) = \sigma^2 \ne 0$,
$\Gamma_{\mathcal{L}_{\mathrm{OU}}}(F, F)(1) = 2\sigma^2 > 0$,
$\mathcal{L}_{\mathrm{OU}} V \le 6\sigma^2 V$, $|F(x)| / V(x) \to 0$ as $|F(x)| \to \infty$, and
$\int_{\mathbb{R}} (\mathcal{L}_{\mathrm{OU}} F)\,\mathrm{d}\pi_{\gamma, \mu, \sigma} = 0$. -/
theorem exists_unbounded_ornsteinUhlenbeck_generator_integral_eq_zero {γ μ σ : ℝ}
    (hγ : 0 < γ) (hσ : σ ≠ 0) :
    ∃ (F V : ℝ → ℝ),
      (∀ M : ℝ, ∃ x : ℝ, M < |F x|) ∧ ornsteinUhlenbeckGenerator γ μ σ F μ ≠ 0 ∧
      0 < bilinearCarreDuChamp (ornsteinUhlenbeckGenerator γ μ σ) F F 1 ∧
      (∀ x, 0 < V x) ∧ (∀ x, ornsteinUhlenbeckGenerator γ μ σ V x ≤ (6 * σ ^ 2) * V x) ∧
      Tendsto (fun x ↦ |F x| / V x) (Filter.comap (fun x ↦ |F x|) atTop) (𝓝 0) ∧
      Integrable F (ornsteinUhlenbeckStationaryMeasure γ μ σ) ∧
      Integrable (ornsteinUhlenbeckGenerator γ μ σ F)
        (ornsteinUhlenbeckStationaryMeasure γ μ σ) ∧
      ∫ x, ornsteinUhlenbeckGenerator γ μ σ F x
        ∂(ornsteinUhlenbeckStationaryMeasure γ μ σ) = 0 := by
  let F : ℝ → ℝ := fun x ↦ x ^ 2
  let V : ℝ → ℝ := fun x ↦ 1 + (x - μ) ^ 4
  have hF_cd : ContDiff ℝ 2 F := contDiff_id.pow 2
  obtain ⟨hF_int, hLF_int, h_zero⟩ :=
    integral_ornsteinUhlenbeckGenerator_eq_zero_of_poly_growth (μ := μ) hγ hσ hF_cd poly_growth_sq
  have hV_pos : ∀ x, 0 < V x := fun x ↦ by dsimp only [V]; positivity
  refine ⟨F, V, ?_, ?_, ?_, hV_pos, ?_, ?_, hF_int, hLF_int, h_zero⟩
  · exact fun M ↦ ⟨|M| + 1, by
      dsimp only [F]
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg M, le_abs_self M]⟩
  · rw [ornsteinUhlenbeckGenerator_eq_diffusionGenerator, diffusionGenerator_sq]
    simp [hσ]
  · rw [ornsteinUhlenbeckGenerator_eq_diffusionGenerator,
      bilinearCarreDuChamp_diffusionGenerator_self _ _ hF_cd 1]
    have hd1 : deriv F 1 = 2 := by simp [F]
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    rw [hd1]
    positivity
  · intro x
    have hdV1 : deriv V = fun y ↦ 4 * (y - μ) ^ 3 := funext fun y ↦ by
      have hderiv := ((hasDerivAt_id' y).sub_const μ).fun_pow 4
      exact (((hasDerivAt_const y (1 : ℝ)).fun_add hderiv).deriv).trans (by ring)
    have hdV2 : deriv (fun y : ℝ ↦ 4 * (y - μ) ^ 3) x = 12 * (x - μ) ^ 2 := by
      have hderiv := (((hasDerivAt_id' x).sub_const μ).fun_pow 3).const_mul 4
      exact hderiv.deriv.trans (by ring)
    rw [ornsteinUhlenbeckGenerator_apply, hdV1, hdV2]
    dsimp only [V]
    set u : ℝ := x - μ
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have hdrift : -γ * u * (4 * u ^ 3) ≤ 0 := by
      rw [show -γ * u * (4 * u ^ 3) = -(4 * γ * u ^ 4) by ring]
      linarith [mul_nonneg (by positivity : 0 ≤ 4 * γ) hu4]
    nlinarith [sq_nonneg (u ^ 2 - 1), sq_nonneg σ]
  · rw [lyapunov_domination_iff_tendsto_div_zero hV_pos]
    intro ε hε
    refine ⟨max (4 * μ ^ 2) (16 / ε), by positivity, fun x hx ↦ ?_⟩
    have hFx_eq : |F x| = x ^ 2 := abs_of_nonneg (sq_nonneg x)
    have hx_mu : 4 * μ ^ 2 ≤ x ^ 2 := hFx_eq ▸ (le_max_left _ _).trans hx
    have hx_eps : 16 / ε ≤ x ^ 2 := hFx_eq ▸ (le_max_right _ _).trans hx
    have h16 : 16 ≤ ε * x ^ 2 := by
      have := mul_le_mul_of_nonneg_left hx_eps hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at this
    have habs_mu : 2 * |μ| ≤ |x| := by
      have hsq : (2 * |μ|) ^ 2 ≤ |x| ^ 2 := by rw [mul_pow, sq_abs, sq_abs]; linarith
      nlinarith [abs_nonneg μ, abs_nonneg x]
    have hsub : |x| / 2 ≤ |x - μ| := by
      have := abs_sub_abs_le_abs_sub x μ
      linarith
    have hpow4 : x ^ 4 / 16 ≤ (x - μ) ^ 4 := by
      have hpow_le : (|x| / 2) ^ 4 ≤ |x - μ| ^ 4 :=
        pow_le_pow_left₀ (by positivity) hsub 4
      have hx4 : |x| ^ 4 = x ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      have hdiff4 : |x - μ| ^ 4 = (x - μ) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [div_pow, hx4, hdiff4] at hpow_le
      norm_num at hpow_le
      exact hpow_le
    dsimp only [V]
    rw [hFx_eq]
    have hVge : x ^ 4 / 16 ≤ 1 + (x - μ) ^ 4 := by linarith
    have hmul : x ^ 2 ≤ ε * (x ^ 4 / 16) := by
      have := mul_le_mul_of_nonneg_right h16 (sq_nonneg x)
      nlinarith
    nlinarith [hε.le, hVge]

end NonCompactUnboundedWitnesses

section RayleighLogSharpnessCounterexample

/-- Two-dimensional radial Ornstein–Uhlenbeck differential generator on $(0, \infty)$:
$(L_{\mathrm{rad}} f)(r) = \bigl(\frac{1}{2 r} - r\bigr) f'(r) + \frac{1}{2} f''(r)$. -/
@[expose]
noncomputable def radialOUGenerator (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  diffusionGenerator (fun y ↦ 1 / (2 * y) - y) (fun _ ↦ 1) f r

/-- Definitional function equality for `PaperLib.ProbabilityTheory.radialOUGenerator`. -/
lemma radialOUGenerator_def (f : ℝ → ℝ) :
    radialOUGenerator f = diffusionGenerator (fun y ↦ 1 / (2 * y) - y) (fun _ ↦ 1) f := rfl

/-- Operator-level identification of `PaperLib.ProbabilityTheory.radialOUGenerator` as a
specialization of `ProbabilityTheory.diffusionGenerator`. -/
lemma radialOUGenerator_eq_diffusionGenerator :
    radialOUGenerator = diffusionGenerator (fun y ↦ 1 / (2 * y) - y) (fun _ ↦ 1) := rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.radialOUGenerator`. -/
@[grind =]
lemma radialOUGenerator_apply (f : ℝ → ℝ) (r : ℝ) :
    radialOUGenerator f r = (1 / (2 * r) - r) * deriv f r + (1 / 2 : ℝ) * deriv (deriv f) r := by
  rw [radialOUGenerator_def, diffusionGenerator_apply, mul_one]

/-- `PaperLib.ProbabilityTheory.radialOUGenerator` annihilates constant observables. -/
@[simp]
lemma radialOUGenerator_const (c : ℝ) : radialOUGenerator (fun _ ↦ c) = 0 := by
  rw [radialOUGenerator_eq_diffusionGenerator, diffusionGenerator_const]

private lemma rayleighPDFReal_one_div_sqrt_two (r : ℝ) :
    rayleighPDFReal (1 / Real.sqrt 2) r = if 0 < r then 2 * r * Real.exp (-(r ^ 2)) else 0 := by
  have hσ : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  by_cases hr : 0 < r
  · rw [rayleighPDFReal_of_pos hσ hr, ite_eq_left_iff.mpr (fun h ↦ absurd hr h), hsq]
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, div_inv_eq_mul,
      show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num, div_one]
    ring
  · rw [rayleighPDFReal_of_nonpos (not_lt.mp hr), ite_eq_right_iff.mpr (fun h ↦ absurd h hr)]

private lemma integrable_rayleighMeasure_one_div_sqrt_two_iff {g : ℝ → ℝ} :
    Integrable g (rayleighMeasure (1 / Real.sqrt 2)) ↔
      IntegrableOn (fun r ↦ 2 * r * Real.exp (-(r ^ 2)) * g r) (Ioi 0) volume := by
  rw [_root_.ProbabilityTheory.integrable_rayleighMeasure_iff (1 / Real.sqrt 2)]
  have hcongr : Integrable (fun r ↦ rayleighPDFReal (1 / Real.sqrt 2) r • g r) volume ↔
      Integrable (fun r ↦ (Ioi (0 : ℝ)).indicator
        (fun x ↦ 2 * x * Real.exp (-(x ^ 2)) * g x) r) volume :=
    integrable_congr (ae_of_all _ fun r ↦ by
      dsimp only
      rw [smul_eq_mul, rayleighPDFReal_one_div_sqrt_two]
      by_cases hr : 0 < r <;> simp [Set.indicator, hr])
  exact hcongr.trans (integrable_indicator_iff measurableSet_Ioi)

private lemma integral_rayleighMeasure_one_div_sqrt_two_eq_setIntegral_Ioi (g : ℝ → ℝ) :
    ∫ r, g r ∂(rayleighMeasure (1 / Real.sqrt 2)) =
      ∫ r in Ioi (0 : ℝ), 2 * r * Real.exp (-(r ^ 2)) * g r := by
  rw [_root_.ProbabilityTheory.integral_rayleighMeasure_eq (1 / Real.sqrt 2) g,
    show (fun r ↦ rayleighPDFReal (1 / Real.sqrt 2) r • g r) =
      (Ioi (0 : ℝ)).indicator (fun r ↦ 2 * r * Real.exp (-(r ^ 2)) * g r) by
      ext r
      rw [smul_eq_mul, rayleighPDFReal_one_div_sqrt_two]
      by_cases hr : 0 < r <;> simp [Set.indicator, hr],
    integral_indicator measurableSet_Ioi]

/-- Infinitesimal invariance of `ProbabilityTheory.rayleighMeasure (1 / √2)` on ALL compactly
supported $C^2(\mathbb{R})$ test functions: for every $\varphi \in C_c^2(\mathbb{R})$,
$L_{\mathrm{rad}}\varphi \in L^1(m)$ and $\int (L_{\mathrm{rad}}\varphi)\,\mathrm{d}m = 0$. -/
theorem integral_radialOUGenerator_eq_zero_of_hasCompactSupport {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hsupp : HasCompactSupport φ) :
    Integrable (radialOUGenerator φ) (rayleighMeasure (1 / Real.sqrt 2)) ∧
      ∫ r, radialOUGenerator φ r ∂(rayleighMeasure (1 / Real.sqrt 2)) = 0 := by
  have hd1_cd : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
  let H : ℝ → ℝ := fun r ↦ r * Real.exp (-(r ^ 2)) * deriv φ r
  have hH_cd : ContDiff ℝ 1 H := (contDiff_id.mul (contDiff_id.pow 2 |>.neg.exp)).mul hd1_cd
  have hH_supp : HasCompactSupport H := hsupp.deriv.mul_left
  have hH_deriv_pos : ∀ r > 0,
      2 * r * Real.exp (-(r ^ 2)) * radialOUGenerator φ r = deriv H r := fun r hr ↦ by
    have hq : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)) (-(2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).fun_neg
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2)))
        (-(2 * r) * Real.exp (-(r ^ 2))) r := by
      convert hq.exp using 1
      ring
    have hw : HasDerivAt (fun y : ℝ ↦ y * Real.exp (-(y ^ 2)))
        ((1 - 2 * r ^ 2) * Real.exp (-(r ^ 2))) r := by
      convert (hasDerivAt_id' r).fun_mul hexp using 1
      ring
    have hHd := hw.fun_mul (hd1_cd.differentiable one_ne_zero r).hasDerivAt
    dsimp only [H]
    rw [hHd.deriv, radialOUGenerator_apply]
    field_simp [hr.ne']
  have hdH_int : Integrable (deriv H) volume :=
    (hH_cd.continuous_deriv le_rfl).integrable_of_hasCompactSupport hH_supp.deriv
  have h_int : Integrable (radialOUGenerator φ) (rayleighMeasure (1 / Real.sqrt 2)) := by
    rw [integrable_rayleighMeasure_one_div_sqrt_two_iff]
    exact hdH_int.integrableOn.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ (hH_deriv_pos r hr).symm)
  refine ⟨h_int, ?_⟩
  rw [integral_rayleighMeasure_one_div_sqrt_two_eq_setIntegral_Ioi,
    setIntegral_congr_fun measurableSet_Ioi hH_deriv_pos,
    HasCompactSupport.integral_Ioi_deriv_eq hH_cd hH_supp 0]
  simp [H]

/-- The unbounded logarithmic observable `Real.log` is integrable under
`ProbabilityTheory.rayleighMeasure (1 / √2)`. -/
theorem integrable_log_rayleighMeasure :
    Integrable Real.log (rayleighMeasure (1 / Real.sqrt 2)) := by
  rw [integrable_rayleighMeasure_one_div_sqrt_two_iff,
    show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    integrableOn_union]
  constructor
  -- Step 1: Bound `2 * r * exp (-r^2) * |log r| ≤ 4` on `(0, 1]`.
  · refine (integrable_const (4 : ℝ)).mono'
      (((Continuous.aestronglyMeasurable (by fun_prop)).mul
        Real.measurable_log.aestronglyMeasurable).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r ⟨hr0, hr1⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * r),
      abs_of_pos (Real.exp_pos _), abs_of_nonpos (Real.log_nonpos hr0.le hr1)]
    have hexp_le : Real.exp (-(r ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    set y : ℝ := Real.sqrt r
    have hy_pos : 0 < y := Real.sqrt_pos.mpr hr0
    have hlog_inv : -Real.log r ≤ 2 * y⁻¹ := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hy_pos)
      have h2 : Real.log (y⁻¹) = -(Real.log r / 2) := by rw [Real.log_inv, Real.log_sqrt hr0.le]
      linarith
    have hry : r * (-Real.log r) ≤ 2 * y :=
      (mul_le_mul_of_nonneg_left hlog_inv hr0.le).trans_eq
        (by rw [show r = y * y from (Real.mul_self_sqrt hr0.le).symm]; field_simp [hy_pos.ne'])
    nlinarith [Real.sqrt_le_one.mpr hr1, Real.exp_pos (-(r ^ 2)), Real.log_nonpos hr0.le hr1]
  -- Step 2: Bound `2 * r * exp (-r^2) * log r ≤ 4 * exp (-r^2 / 2)` on `(1, ∞)`.
  · refine (((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)).const_mul 4).integrableOn
      ).mono' (((Continuous.aestronglyMeasurable (by fun_prop)).mul
        Real.measurable_log.aestronglyMeasurable).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr1 : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * r),
      abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.log_nonneg hr1.le)]
    have hlog_r : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr0).trans (by linarith)
    have hr2_exp : r ^ 2 ≤ 2 * Real.exp ((1 / 2 : ℝ) * r ^ 2) := by
      linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * r ^ 2), Real.exp_pos ((1 / 2 : ℝ) * r ^ 2)]
    have hexp_split : Real.exp ((1 / 2 : ℝ) * r ^ 2) * Real.exp (-(r ^ 2)) =
        Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 2 * r * Real.exp (-(r ^ 2)) * Real.log r
        ≤ 2 * r ^ 2 * Real.exp (-(r ^ 2)) := by
          have := mul_le_mul_of_nonneg_left hlog_r (by positivity : 0 ≤ 2 * r * Real.exp (-(r ^ 2)))
          linarith
      _ ≤ 2 * (2 * Real.exp ((1 / 2 : ℝ) * r ^ 2)) * Real.exp (-(r ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2_exp zero_le_two)
            (Real.exp_nonneg _)
      _ = 4 * Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by linear_combination 4 * hexp_split

/-- Exact pointwise action `(radialOUGenerator Real.log) r = -1` on $(0, \infty)$. -/
theorem radialOUGenerator_log_of_pos {r : ℝ} (hr : 0 < r) :
    radialOUGenerator Real.log r = -1 := by
  have hd2 : deriv (deriv Real.log) r = -(r ^ 2)⁻¹ := by
    rw [Real.deriv_log', (hasDerivAt_inv hr.ne').deriv]
  rw [radialOUGenerator_apply, Real.deriv_log, hd2]
  field_simp [hr.ne']
  ring

/-- Almost-everywhere evaluation `radialOUGenerator Real.log =ᵐ[rayleighMeasure (1 / √2)] -1`. -/
lemma ae_radialOUGenerator_log_rayleighMeasure :
    radialOUGenerator Real.log =ᵐ[rayleighMeasure (1 / Real.sqrt 2)] fun _ ↦ (-1 : ℝ) :=
  (ae_pos_rayleighMeasure (σ := 1 / Real.sqrt 2) (by positivity)).mono
    fun _ hr ↦ radialOUGenerator_log_of_pos hr

/-- `radialOUGenerator Real.log` is integrable under
`ProbabilityTheory.rayleighMeasure (1 / √2)`. -/
theorem integrable_radialOUGenerator_log_rayleighMeasure :
    Integrable (radialOUGenerator Real.log) (rayleighMeasure (1 / Real.sqrt 2)) :=
  (integrable_const (-1 : ℝ)).congr ae_radialOUGenerator_log_rayleighMeasure.symm

/-- **Rayleigh Logarithmic Sharpness Counterexample**:
although `m = rayleighMeasure (1 / √2)` annihilates `radialOUGenerator φ` for all
$\varphi \in C_c^2(\mathbb{R})$ and both `Real.log` and `radialOUGenerator Real.log` belong to
$L^1(m)$, $\int_{\mathbb{R}} (L_{\mathrm{rad}} \log)(r)\,\mathrm{d}m(r) = -1$. -/
theorem integral_radialOUGenerator_log_rayleighMeasure :
    ∫ r, radialOUGenerator Real.log r ∂(rayleighMeasure (1 / Real.sqrt 2)) = -1 := by
  have : IsProbabilityMeasure (rayleighMeasure (1 / Real.sqrt 2)) :=
    isProbabilityMeasure_rayleighMeasure (by positivity)
  rw [integral_congr_ae ae_radialOUGenerator_log_rayleighMeasure,
    integral_const, probReal_univ, one_smul]

/-- Corollary of `PaperLib.ProbabilityTheory.integral_radialOUGenerator_log_rayleighMeasure`:
$\int (L_{\mathrm{rad}} \log)\,\mathrm{d}m \ne 0$. -/
theorem integral_radialOUGenerator_log_rayleighMeasure_ne_zero :
    ∫ r, radialOUGenerator Real.log r ∂(rayleighMeasure (1 / Real.sqrt 2)) ≠ 0 := by
  rw [integral_radialOUGenerator_log_rayleighMeasure]
  norm_num

/-- Mechanism of failure of `ProbabilityTheory.integral_eq_zero_of_carreDuChamp_cutoff` on
`Real.log`: $\Gamma_{L_{\mathrm{rad}}}(\log, \log)(r) = \frac{1}{2 r^2}$ is not integrable under
`ProbabilityTheory.rayleighMeasure (1 / √2)`. -/
theorem not_integrable_carreDuChamp_radialOUGenerator_log :
    ¬ Integrable (bilinearCarreDuChamp radialOUGenerator Real.log Real.log)
      (rayleighMeasure (1 / Real.sqrt 2)) := by
  intro hint
  have hΓ_pos : ∀ r > 0,
      bilinearCarreDuChamp radialOUGenerator Real.log Real.log r = (1 / 2 : ℝ) * (r ^ 2)⁻¹ := by
    intro r hr
    have hlog_nhds : ∀ᶠ y in 𝓝 r, DifferentiableAt ℝ Real.log y := by
      filter_upwards [Ioi_mem_nhds hr] with _ hy
      exact Real.differentiableAt_log hy.ne'
    have hd_log : DifferentiableAt ℝ (deriv Real.log) r := by
      rw [Real.deriv_log']
      exact (hasDerivAt_inv hr.ne').differentiableAt
    rw [radialOUGenerator_eq_diffusionGenerator,
      bilinearCarreDuChamp_diffusionGenerator_of_nhds _ _ hlog_nhds hlog_nhds hd_log hd_log,
      Real.deriv_log]
    field_simp [hr.ne']
  have hint_inv2 : Integrable (fun r ↦ (1 / 2 : ℝ) * (r ^ 2)⁻¹)
      (rayleighMeasure (1 / Real.sqrt 2)) :=
    hint.congr ((ae_pos_rayleighMeasure (σ := 1 / Real.sqrt 2) (by positivity)).mono
      fun r hr ↦ hΓ_pos r hr)
  rw [integrable_rayleighMeasure_one_div_sqrt_two_iff] at hint_inv2
  have hint_rinv : IntegrableOn (fun r : ℝ ↦ Real.exp (-1) * r⁻¹) (Ioc 0 1) volume := by
    refine (hint_inv2.mono_set Ioc_subset_Ioi_self).mono'
      ((measurable_const.mul measurable_inv).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r ⟨hr0, hr1⟩
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < Real.exp (-1) * r⁻¹),
      show 2 * r * Real.exp (-(r ^ 2)) * ((1 / 2 : ℝ) * (r ^ 2)⁻¹) =
        Real.exp (-(r ^ 2)) * r⁻¹ by field_simp [hr0.ne']]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (inv_nonneg.mpr hr0.le)
  have hint_only_inv : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc 0 1) volume :=
    (hint_rinv.const_mul (Real.exp 1)).congr (ae_of_all _ fun r ↦ by
      dsimp only
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul])
  have hint_interval : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint_only_inv
  rcases intervalIntegrable_inv_iff.mp hint_interval with h01 | h0_notMem
  · norm_num at h01
  · exact h0_notMem Set.left_mem_uIcc

end RayleighLogSharpnessCounterexample

end PaperLib.ProbabilityTheory

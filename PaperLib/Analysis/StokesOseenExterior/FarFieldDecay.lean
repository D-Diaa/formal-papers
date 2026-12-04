/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.ResolventSpaces
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import PaperLib.Analysis.StokesOseenExterior.BiotSavartDecay
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Harmonic Liouville Theorems and Far-Field $O(\|x\|^{-1})$ Exterior Stokes Decay

This module establishes a dimension-independent harmonic Liouville theorem under mixed $L^r$ and
far-field decay domination and closes the far-field velocity and pressure decay estimate for
strong homogeneous $\lambda = 0$ exterior rotating Stokes/Oseen solutions $(v, p)$ on connected
$C^{1, 1}$ exterior domains $\Omega \subset \mathbb{R}^3$. All results are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `eq_zero_of_harmonicOnNhd_norm_le_add_of_memLp_of_tendsto_cocompact`:
  on any nontrivial finite-dimensional real inner product space $E$ with additive Haar measure
  $\mu$, every entire Banach-valued harmonic map $h : E \to F$ satisfying $\|h\| \le f + g$
  $\mu$-a.e., where $f \in L^r(\mu)$ ($1 \le r < \infty$) and $g \in L^1_{\mathrm{loc}}(\mu)$
  vanishes along `Filter.cocompact E`, vanishes identically.
* `eq_zero_of_harmonicOnNhd_norm_le_add_of_memLp_of_rpow_decay`:
  power-decay corollary for $|g(z)| \le C \|z\|^{-\alpha}$ ($\alpha > 0$, $\|z\| \ge R$).
* `exterior_stokes_far_field_decay`:
  simultaneous $O(\|x\|^{-1})$ velocity decay and $O(\|x\|^{-2})$ pressure gradient and monopole
  asymptotic decay for strong $\lambda = 0$ exterior rotating Stokes/Oseen solutions on connected
  $C^{1, 1}$ exterior domains $\Omega \subset \mathbb{R}^3$.

## References

* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*, Springer Monographs in
  Mathematics, Springer, London, 2001, `doi:10.1007/978-1-4471-0233-5`.
* R. Finn, *On the exterior stationary problem for the Navier–Stokes equations, and associated
  perturbation problems*, Arch. Rational Mech. Anal. **19** (1965), no. 5, 363–406,
  `doi:10.1007/bf00253485`.
* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  Springer Tracts in Natural Philosophy, Springer, New York, 1994,
  `doi:10.1007/978-1-4612-5364-8`.
* A. Korolev and V. Šverák, *On the large-distance asymptotics of steady state solutions of the
  Navier–Stokes equations in 3D exterior domains*, Ann. Inst. H. Poincaré C Anal. Non Linéaire
  **28** (2011), no. 2, 303–313, `doi:10.1016/j.anihpc.2011.01.003`.
-/

public section

namespace PaperLib.Analysis.StokesOseenExterior

open Filter InnerProductSpace Metric Set TauCeti TauCeti.PDE TopologicalSpace Topology
open MeasureTheory hiding crossVec3C
open scoped ContDiff Distributions ENNReal Laplacian Pointwise

/-! ### Harmonic Liouville Theorems under $L^r$ and Far-Field Decay Domination -/

section HarmonicLiouville

private lemma le_add_rpow_of_one_le {r δ a : ℝ} (hr : 1 ≤ r) (hδ : 0 < δ) (ha : 0 ≤ a) :
    a ≤ δ + δ ^ (1 - r) * a ^ r := by
  by_cases h : a ≤ δ
  · linarith [show 0 ≤ δ ^ (1 - r) * a ^ r by positivity]
  · push Not at h
    have hratio : 1 ≤ a / δ := (one_le_div hδ).2 h.le
    have hpow : 1 ≤ (a / δ) ^ (r - 1) := Real.one_le_rpow hratio (by linarith)
    have hmul : a ≤ a * (a / δ) ^ (r - 1) := by nlinarith
    have heq : a * (a / δ) ^ (r - 1) = δ ^ (1 - r) * a ^ r := by
      rw [Real.div_rpow ha hδ.le, show δ ^ (1 - r) = (δ ^ (r - 1))⁻¹ by
        rw [← Real.rpow_neg hδ.le]; congr 1; ring]
      have har : a * a ^ (r - 1) = a ^ r := by
        conv_lhs => arg 1; rw [← Real.rpow_one a]
        rw [← Real.rpow_add (by linarith : 0 < a)]
        ring_nf
      calc a * (a ^ (r - 1) / δ ^ (r - 1))
          = (a * a ^ (r - 1)) / δ ^ (r - 1) := by ring
        _ = a ^ r / δ ^ (r - 1) := by rw [har]
        _ = (δ ^ (r - 1))⁻¹ * a ^ r := by ring
    linarith

/-- **Harmonic Liouville theorem under $L^r$ plus $o(1)$ domination**: on any nontrivial
finite-dimensional real inner product space $E$ equipped with an additive Haar measure $\mu$,
every entire harmonic map $h : E \to F$ into a real Banach space $F$ satisfying
$\|h(z)\| \le f(z) + g(z)$ for $\mu$-a.e.\ $z \in E$, where $f \in L^r(\mu)$ ($1 \le r < \infty$)
and $g : E \to \mathbb{R}$ is locally integrable with $g(z) \to 0$ along `Filter.cocompact E`,
vanishes identically on $E$. -/
theorem eq_zero_of_harmonicOnNhd_norm_le_add_of_memLp_of_tendsto_cocompact
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {r : ℝ} (hr1 : 1 ≤ r) {f g : E → ℝ} {h : E → F}
    (hf : MemLp f (ENNReal.ofReal r) μ)
    (hg_loc : LocallyIntegrable g μ)
    (hg_lim : Tendsto g (cocompact E) (𝓝 0))
    (hh_harm : HarmonicOnNhd h Set.univ)
    (hh_le : ∀ᵐ z : E ∂μ, ‖h z‖ ≤ f z + g z) (x : E) :
    h x = 0 := by
  have hr0 : 0 < r := by linarith
  have hfr : Integrable (fun z : E ↦ ‖f z‖ ^ r) μ := by
    have h1 := hf.integrable_norm_rpow (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hr0.le] using h1
  let I_f : ℝ := ∫ z : E, ‖f z‖ ^ r ∂μ
  have hIf : 0 ≤ I_f := integral_nonneg fun _ ↦ by positivity
  let V₁ : ℝ := μ.real (ball (0 : E) 1)
  have hV₁ : 0 < V₁ :=
    ENNReal.toReal_pos (measure_ball_pos μ (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  let d : ℕ := Module.finrank ℝ E
  have hd : 1 ≤ d := Nat.succ_le_of_lt Module.finrank_pos
  refine norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  have hg_ev : ∀ᶠ z in cocompact E, |g z| < δ := by
    simpa [Metric.mem_ball, Real.dist_eq] using hg_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) hδ)
  obtain ⟨K, hK_cpt, hK_sub⟩ := Filter.hasBasis_cocompact.mem_iff.1 hg_ev
  obtain ⟨R₀', hR₀'⟩ := hK_cpt.isBounded.subset_ball (0 : E)
  let R₀ : ℝ := max R₀' 1
  have hg_out : ∀ z : E, z ∉ ball (0 : E) R₀ → |g z| ≤ δ := fun z hz ↦
    (hK_sub fun hK ↦ hz (ball_subset_ball (le_max_left _ _) (hR₀' hK))).le
  have hg_R₀ : IntegrableOn (fun z : E ↦ |g z|) (ball (0 : E) R₀) μ := by
    change Integrable (fun z : E ↦ |g z|) (μ.restrict (ball (0 : E) R₀))
    simpa only [Real.norm_eq_abs] using
      ((hg_loc.integrableOn_isCompact (isCompact_closedBall (0 : E) R₀)).mono_set
        ball_subset_closedBall).norm
  let M₀ : ℝ := ∫ z in ball (0 : E) R₀, |g z| ∂μ
  have hM₀ : 0 ≤ M₀ := integral_nonneg fun _ ↦ abs_nonneg _
  let K₀ : ℝ := (δ ^ (1 - r) * I_f + M₀) / V₁
  have hK₀ : 0 ≤ K₀ := by positivity
  let ρ : ℝ := max 1 (3 * K₀ / ε + 1)
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  have hρ_pos : 0 < ρ := by linarith
  have hρK : 3 * K₀ / ε + 1 ≤ ρ := le_max_right _ _
  have hρ_le_pow : ρ ≤ ρ ^ d := le_self_pow₀ hρ1 (by omega)
  have hvol_x : μ.real (ball x ρ) = ρ ^ d * V₁ := by
    rw [Measure.addHaar_real_ball_center μ x ρ, Measure.real_def,
      Measure.addHaar_ball μ (0 : E) hρ_pos.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hvol_pos : 0 < ρ ^ d * V₁ := by positivity
  have hm := (hh_harm.mono (subset_univ (closedBall x ρ))).setIntegral_ball_eq (μ := μ)
  rw [hvol_x] at hm
  have hh_int : IntegrableOn h (ball x ρ) μ :=
    ((hh_harm.continuousOn.mono (subset_univ (closedBall x ρ))).integrableOn_compact
      (isCompact_closedBall x ρ)).mono_set ball_subset_closedBall
  have hf_int_ball : IntegrableOn (fun z : E ↦ ‖f z‖) (ball x ρ) μ := by
    refine ((integrableOn_const (C := δ) (hs := measure_ball_lt_top.ne)).add
      (hfr.integrableOn.const_mul (δ ^ (1 - r)))).mono'
      hf.norm.aestronglyMeasurable.restrict (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact le_add_rpow_of_one_le hr1 hδ (norm_nonneg (f z))
  have hg_int_ball : IntegrableOn (fun z : E ↦ |g z|) (ball x ρ) μ := by
    change Integrable (fun z : E ↦ |g z|) (μ.restrict (ball x ρ))
    simpa only [Real.norm_eq_abs] using
      ((hg_loc.integrableOn_isCompact (isCompact_closedBall x ρ)).mono_set
        ball_subset_closedBall).norm
  have hmean : ‖h x‖ ≤ (ρ ^ d * V₁)⁻¹ * (∫ z in ball x ρ, ‖f z‖ ∂μ) +
      (ρ ^ d * V₁)⁻¹ * (∫ z in ball x ρ, |g z| ∂μ) := by
    calc ‖h x‖ = (ρ ^ d * V₁)⁻¹ * ‖∫ z in ball x ρ, h z ∂μ‖ := by
          rw [hm, norm_smul, Real.norm_of_nonneg hvol_pos.le, ← mul_assoc,
            inv_mul_cancel₀ hvol_pos.ne', one_mul]
      _ ≤ (ρ ^ d * V₁)⁻¹ * ∫ z in ball x ρ, ‖h z‖ ∂μ :=
          mul_le_mul_of_nonneg_left
            (norm_integral_le_integral_norm (μ := μ.restrict (ball x ρ)) h) (by positivity)
      _ ≤ (ρ ^ d * V₁)⁻¹ * ∫ z in ball x ρ, (‖f z‖ + |g z|) ∂μ := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono_ae hh_int.norm (hf_int_ball.add hg_int_ball) ?_) (by positivity)
          filter_upwards [ae_restrict_of_ae hh_le] with z hz
          calc ‖h z‖ ≤ f z + g z := hz
            _ ≤ |f z| + |g z| := add_le_add (le_abs_self _) (le_abs_self _)
            _ = ‖f z‖ + |g z| := by rw [Real.norm_eq_abs]
      _ = (ρ ^ d * V₁)⁻¹ * (∫ z in ball x ρ, ‖f z‖ ∂μ) +
            (ρ ^ d * V₁)⁻¹ * (∫ z in ball x ρ, |g z| ∂μ) := by
          rw [integral_add hf_int_ball hg_int_ball, mul_add]
  have hterm1 : (ρ ^ d * V₁)⁻¹ * (∫ z in ball x ρ, ‖f z‖ ∂μ) ≤
      δ + (δ ^ (1 - r) * I_f / V₁) / ρ := by
    have h1 : ∫ z in ball x ρ, ‖f z‖ ∂μ ≤
        ∫ z in ball x ρ, (δ + δ ^ (1 - r) * ‖f z‖ ^ r) ∂μ :=
      integral_mono hf_int_ball
        ((integrableOn_const (hs := measure_ball_lt_top.ne)).add
          (hfr.integrableOn.const_mul (δ ^ (1 - r))))
        fun z ↦ le_add_rpow_of_one_le hr1 hδ (norm_nonneg (f z))
    have h2 : ∫ z in ball x ρ, (δ + δ ^ (1 - r) * ‖f z‖ ^ r) ∂μ ≤
        ρ ^ d * V₁ * δ + δ ^ (1 - r) * I_f := by
      rw [integral_add (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hfr.integrableOn.const_mul _), setIntegral_const, smul_eq_mul, hvol_x, integral_const_mul]
      gcongr
      exact setIntegral_le_integral hfr (ae_of_all _ fun _ ↦ by positivity)
    calc (ρ ^ d * V₁)⁻¹ * (∫ z in ball x ρ, ‖f z‖ ∂μ)
        ≤ (ρ ^ d * V₁)⁻¹ * (ρ ^ d * V₁ * δ + δ ^ (1 - r) * I_f) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = δ + (δ ^ (1 - r) * I_f / V₁) / ρ ^ d := by field_simp [hρ_pos.ne', hV₁.ne']
      _ ≤ δ + (δ ^ (1 - r) * I_f / V₁) / ρ := by gcongr
  have hterm2 : (ρ ^ d * V₁)⁻¹ * (∫ z in ball x ρ, |g z| ∂μ) ≤ (M₀ / V₁) / ρ + δ := by
    have hsplit : ∫ z in ball x ρ, |g z| ∂μ ≤ M₀ + ρ ^ d * V₁ * δ := by
      have hunion : ball x ρ =
          (ball x ρ ∩ ball (0 : E) R₀) ∪ (ball x ρ \ ball (0 : E) R₀) :=
        (Set.inter_union_sdiff (ball x ρ) (ball (0 : E) R₀)).symm
      have hdisj : Disjoint (ball x ρ ∩ ball (0 : E) R₀) (ball x ρ \ ball (0 : E) R₀) :=
        disjoint_sdiff_self_right.mono_left Set.inter_subset_right
      have hpart1 : ∫ z in ball x ρ ∩ ball (0 : E) R₀, |g z| ∂μ ≤ M₀ :=
        setIntegral_mono_set hg_R₀ (ae_of_all _ fun _ ↦ abs_nonneg _)
          Set.inter_subset_right.eventuallySubset
      have hpart2 : ∫ z in ball x ρ \ ball (0 : E) R₀, |g z| ∂μ ≤ ρ ^ d * V₁ * δ := by
        have hfin : μ (ball x ρ \ ball (0 : E) R₀) ≠ (∞ : ℝ≥0∞) :=
          (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top |>.ne
        calc ∫ z in ball x ρ \ ball (0 : E) R₀, |g z| ∂μ
            ≤ ∫ _ in ball x ρ \ ball (0 : E) R₀, δ ∂μ :=
              setIntegral_mono_on (hg_int_ball.mono_set Set.sdiff_subset)
                (integrableOn_const (hs := hfin))
                (measurableSet_ball.diff measurableSet_ball) fun z hz ↦ hg_out z hz.2
          _ = μ.real (ball x ρ \ ball (0 : E) R₀) * δ := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ μ.real (ball x ρ) * δ :=
              mul_le_mul_of_nonneg_right
                (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.sdiff_subset)) hδ.le
          _ = ρ ^ d * V₁ * δ := by rw [hvol_x]
      calc ∫ z in ball x ρ, |g z| ∂μ
          = (∫ z in ball x ρ ∩ ball (0 : E) R₀, |g z| ∂μ) +
              ∫ z in ball x ρ \ ball (0 : E) R₀, |g z| ∂μ := by
            conv_lhs => rw [hunion]
            exact setIntegral_union hdisj (measurableSet_ball.diff measurableSet_ball)
              (hg_int_ball.mono_set Set.inter_subset_left)
              (hg_int_ball.mono_set Set.sdiff_subset)
        _ ≤ M₀ + ρ ^ d * V₁ * δ := add_le_add hpart1 hpart2
    calc (ρ ^ d * V₁)⁻¹ * (∫ z in ball x ρ, |g z| ∂μ)
        ≤ (ρ ^ d * V₁)⁻¹ * (M₀ + ρ ^ d * V₁ * δ) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = (M₀ / V₁) / ρ ^ d + δ := by field_simp [hρ_pos.ne', hV₁.ne']
      _ ≤ (M₀ / V₁) / ρ + δ := by gcongr
  have hK₀_div : K₀ / ρ ≤ ε / 3 := by
    rw [div_le_iff₀ hρ_pos]
    have h2 : 3 * K₀ / ε ≤ ρ := by linarith
    have h3 : 3 * K₀ ≤ ρ * ε := (div_le_iff₀ hε).1 h2
    linarith
  calc ‖h x‖
      ≤ (ρ ^ d * V₁)⁻¹ * (∫ z in ball x ρ, ‖f z‖ ∂μ) +
          (ρ ^ d * V₁)⁻¹ * (∫ z in ball x ρ, |g z| ∂μ) := hmean
    _ ≤ (δ + (δ ^ (1 - r) * I_f / V₁) / ρ) + ((M₀ / V₁) / ρ + δ) := add_le_add hterm1 hterm2
    _ = 2 * δ + K₀ / ρ := by dsimp only [K₀]; ring
    _ ≤ ε := by dsimp only [δ]; linarith

/-- **Harmonic Liouville theorem under $L^r$ plus $O(\|z\|^{-\alpha})$ domination**: on any
nontrivial finite-dimensional real inner product space $E$ equipped with an additive Haar measure
$\mu$, every entire harmonic map $h : E \to F$ into a real Banach space $F$ satisfying
$\|h(z)\| \le f(z) + g(z)$ for $\mu$-a.e.\ $z \in E$, where $f \in L^r(\mu)$ ($1 \le r < \infty$)
and $g : E \to \mathbb{R}$ is locally integrable with $|g(z)| \le C \|z\|^{-\alpha}$ for
$\|z\| \ge R$ ($\alpha > 0$), vanishes identically on $E$. -/
theorem eq_zero_of_harmonicOnNhd_norm_le_add_of_memLp_of_rpow_decay
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {r α R C : ℝ} (hr1 : 1 ≤ r) (hα : 0 < α) {f g : E → ℝ} {h : E → F}
    (hf : MemLp f (ENNReal.ofReal r) μ)
    (hg_loc : LocallyIntegrable g μ)
    (hg_dec : ∀ z : E, R ≤ ‖z‖ → |g z| ≤ C * ‖z‖ ^ (-α))
    (hh_harm : HarmonicOnNhd h Set.univ)
    (hh_le : ∀ᵐ z : E ∂μ, ‖h z‖ ≤ f z + g z) (x : E) :
    h x = 0 := by
  have hg_lim : Tendsto g (cocompact E) (𝓝 0) := by
    have hpow : Tendsto (fun z : E ↦ max C 0 * ‖z‖ ^ (-α)) (cocompact E) (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        ((tendsto_rpow_neg_atTop hα).comp (tendsto_norm_cocompact_atTop (E := E))).const_mul
          (max C 0)
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [(tendsto_norm_cocompact_atTop (E := E)).eventually
      (eventually_ge_atTop R)] with z hz
    rw [Real.norm_eq_abs]
    exact (hg_dec z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (norm_nonneg z) _))
  exact eq_zero_of_harmonicOnNhd_norm_le_add_of_memLp_of_tendsto_cocompact hr1 hf hg_loc hg_lim
    hh_harm hh_le x

/-- Non-vacuity check on `EuclideanSpace ℝ (Fin n)` ($n \ge 1$) with a nontrivial $O(\|z\|^{-1})$
dominating function. -/
example {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
  eq_zero_of_harmonicOnNhd_norm_le_add_of_memLp_of_rpow_decay
    (μ := volume) (r := 2) (α := 1) (R := 1) (C := 1) (by norm_num) zero_lt_one
    (f := fun _ ↦ (0 : ℝ)) (g := fun z ↦ (1 + ‖z‖)⁻¹)
    (MemLp.zero)
    ((Continuous.inv₀ (continuous_const.add continuous_norm) fun z ↦ by
      change 1 + ‖z‖ ≠ 0; positivity).locallyIntegrable)
    (fun z hz ↦ by
      rw [abs_of_nonneg (by positivity), Real.rpow_neg_one, one_mul]
      exact inv_anti₀ (by linarith) (by linarith))
    (harmonicOnNhd_const 0)
    (ae_of_all _ fun z ↦ by simp only [norm_zero, zero_add]; positivity)
    x

end HarmonicLiouville

/-! ### Weak Harmonicity and Far-Field Decay for Exterior Rotating Stokes Flows -/

section ExteriorStokesFarFieldDecay

private lemma laplacian_eq_sum_partialDerivReal_fd {φ : Euclid3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (x : Euclid3) :
    Δ φ x = ∑ k : Fin 3, partialDerivReal k (partialDerivReal k φ) x := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := (contDiff_succ_iff_fderiv.1 (hφ.of_le (by simp))).2.2
  rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ)
    (h1.differentiable one_ne_zero x)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbk : (EuclideanSpace.basisFun (Fin 3) ℝ) k = EuclideanSpace.single k (1 : ℝ) := by
    simp [EuclideanSpace.basisFun_apply]
  rw [hbk, show partialDerivReal k (partialDerivReal k φ) x =
      fderiv ℝ (partialDerivReal k φ) x (EuclideanSpace.single k (1 : ℝ)) from
    partialDerivReal_apply k _ x]
  rfl

private lemma integral_u_mul_laplacian_eq_biotSavart {r R₂ C_ζ : ℝ}
    (hr1 : 1 ≤ r) (hR₂ : 0 < R₂)
    (hCζ : 0 ≤ C_ζ) {u : Euclid3 → Vec3C} {d : Euclid3 → ℂ} {ζ : Euclid3 → Vec3C}
    (hu : MemLp u (ENNReal.ofReal r) volume)
    (hd : Integrable d volume) (hd_supp : ∀ y : Euclid3, R₂ < ‖y‖ → d y = 0)
    (hζ_loc : ∀ R : ℝ, 0 < R → IntegrableOn ζ (ball (0 : Euclid3) R) volume)
    (hζ_meas : AEStronglyMeasurable ζ volume)
    (hζ_dec : ∀ y : Euclid3, R₂ ≤ ‖y‖ → ‖ζ y‖ ≤ C_ζ * ‖y‖ ^ (-2 : ℤ))
    (hdiv : ∀ ψ : Euclid3 → ℝ, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) ψ →
      ∫ x : Euclid3, ∑ k : Fin 3, u x k * (partialDerivReal k ψ x : ℂ) =
        -∫ x : Euclid3, d x * (ψ x : ℂ))
    (hcurl : ∀ φ : Euclid3 → Fin 3 → ℝ,
      (∀ j : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (fun y ↦ φ y j)) →
      ∫ x : Euclid3, ∑ j : Fin 3, u x j * (curlReal (fun y ↦ WithLp.toLp 2 (φ y)) x j : ℂ) =
        ∫ y : Euclid3, ∑ j : Fin 3, ζ y j * (φ y j : ℂ))
    {ψ : Euclid3 → ℝ} (hψ : IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) ψ)
    (a : Fin 3) :
    ∫ x : Euclid3, (u x a - biotSavartField d ζ x a) *
      ((∑ m : Fin 3, partialDerivReal m (partialDerivReal m ψ) x : ℝ) : ℂ) = 0 := by
  let Lψ : Euclid3 → ℝ := fun x ↦ ∑ m : Fin 3, partialDerivReal m (partialDerivReal m ψ) x
  have hLψ_scs : IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) Lψ := by
    have hm : ∀ m : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3)
        (partialDerivReal m (partialDerivReal m ψ)) :=
      fun m ↦ (hψ.partialDerivReal m).partialDerivReal m
    refine ⟨?_, ContDiff.sum fun m _ ↦ (hm m).2.1, subset_univ _⟩
    have hsum : Lψ = ∑ m : Fin 3, partialDerivReal m (partialDerivReal m ψ) := by
      funext x; simp [Lψ]
    rw [hsum]
    exact HasCompactSupport.finset_sum fun m _ ↦ (hm m).1
  obtain ⟨M, B, hM1, hB0, hLψ_supp, hLψ_bdd⟩ :=
    exists_support_radius_and_bound hLψ_scs.2.1.continuous hLψ_scs.1
  let M₁ : ℝ := M + 1
  have hM₁ : 0 < M₁ := by linarith
  have hLψ_out : ∀ x : Euclid3, M₁ ≤ ‖x‖ → Lψ x = 0 := fun x hx ↦
    hLψ_supp x (by linarith)
  -- Helper: `u x j * (g x : ℂ)` is integrable for any `g ∈ C_c^∞(ℝ³)`.
  have hu_mul_int : ∀ (j : Fin 3) (g : Euclid3 → ℝ),
      IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) g →
      Integrable (fun x : Euclid3 ↦ u x j * (g x : ℂ)) volume := fun j g hg ↦ by
    obtain ⟨_, Mg, _, hMg0, _, hMg⟩ := exists_support_radius_and_bound hg.2.1.continuous hg.1
    have hr0 : 0 < r := by linarith
    have hur : Integrable (fun x : Euclid3 ↦ ‖u x‖ ^ r) volume := by
      have h1 := hu.integrable_norm_rpow (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top
      simpa [ENNReal.toReal_ofReal hr0.le] using h1
    have hg_int : Integrable (fun x : Euclid3 ↦ |g x|) volume :=
      (hg.2.1.continuous.integrable_of_hasCompactSupport hg.1).norm
    have hmeas : AEStronglyMeasurable (fun x : Euclid3 ↦ u x j * (g x : ℂ)) volume :=
      ((EuclideanSpace.proj (𝕜 := ℂ) j : Vec3C →L[ℂ] ℂ).continuous
        |>.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp hg.2.1.continuous).aestronglyMeasurable
    refine (hg_int.add (hur.const_mul (Mg + 1))).mono' hmeas (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := mul_le_split_rpow hr1 zero_lt_one (norm_nonneg (u x)) (abs_nonneg (g x))
      (by have := hMg x; rw [Real.norm_eq_abs] at this; linarith : |g x| ≤ Mg + 1)
    simp only [Real.one_rpow, one_mul] at h1
    have h2 : ‖u x j‖ * |g x| ≤ ‖u x‖ * |g x| :=
      mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (u x) j) (abs_nonneg _)
    linarith [show ‖u x‖ ^ r * (Mg + 1) = (Mg + 1) * ‖u x‖ ^ r by ring]
  -- Step 1: Express `∫ u_a Lψ` in terms of `d` and `ζ`.
  let Φa : Euclid3 → Euclid3 := fun y ↦ WithLp.toLp 2 fun j ↦ if j = a then ψ y else 0
  have hΦa_scs : ∀ j : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3)
      (fun y ↦ Φa y j) := fun j ↦ by
    by_cases hja : j = a
    · simpa [Φa, hja] using hψ
    · simp only [Φa, hja, ↓reduceIte]
      exact ⟨HasCompactSupport.zero, contDiff_const, subset_univ _⟩
  have hΦa_cd : ContDiff ℝ ∞ Φa := (contDiff_piLp 2).2 fun j ↦ (hΦa_scs j).2.1
  have hdivΦa : (fun y ↦ ∑ k : Fin 3, partialDerivReal k (fun z ↦ Φa z k) y) =
      partialDerivReal a ψ := by
    funext y
    rw [Finset.sum_eq_single a]
    · simp [Φa]
    · intro k _ hka
      have hz : (fun z ↦ Φa z k) = fun _ ↦ (0 : ℝ) := by funext z; simp [Φa, hka]
      rw [hz, partialDerivReal_apply, fderiv_const_apply]; simp
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hcurlΦa_scs : ∀ j : Fin 3, IsSmoothCompactSupportedOn (Set.univ : Set Euclid3)
      (fun y ↦ curlReal Φa y j) := isSmoothCompactSupportedOn_curlReal hΦa_scs
  have hu_eq : ∫ x : Euclid3, u x a * (Lψ x : ℂ) =
      (-∫ y : Euclid3, d y * (partialDerivReal a ψ y : ℂ)) -
        ∫ y : Euclid3, ∑ j : Fin 3, ζ y j * (curlReal Φa y j : ℂ) := by
    have hpt_u : ∀ x : Euclid3,
        u x a * (Lψ x : ℂ) =
          (∑ j : Fin 3, u x j * (partialDerivReal j (partialDerivReal a ψ) x : ℂ)) -
            (∑ j : Fin 3, u x j * (curlReal (curlReal Φa) x j : ℂ)) := by
      intro x
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin 3,
          u x j * (partialDerivReal j (partialDerivReal a ψ) x : ℂ) -
            u x j * (curlReal (curlReal Φa) x j : ℂ) =
            u x j * ((∑ m : Fin 3, partialDerivReal m (partialDerivReal m
              (fun y ↦ Φa y j)) x : ℝ) : ℂ) := fun j ↦ by
        rw [laplacian_eq_grad_div_sub_curl_curl hΦa_cd j x, hdivΦa]
        push_cast; ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single a]
      · simp only [Φa, ↓reduceIte, Lψ]
      · intro j _ hja
        have hz : ∀ m : Fin 3,
            partialDerivReal m (partialDerivReal m (fun y ↦ Φa y j)) x = 0 := by
          intro m
          have h0 : (fun y ↦ Φa y j) = fun _ ↦ (0 : ℝ) := by funext y; simp [Φa, hja]
          have h1 : partialDerivReal m (fun _ : Euclid3 ↦ (0 : ℝ)) = fun _ ↦ (0 : ℝ) := by
            funext z; rw [partialDerivReal_apply, fderiv_const_apply]; simp
          rw [h0, h1, h1]
        simp only [hz, Finset.sum_const_zero, Complex.ofReal_zero, mul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hint1 : Integrable (fun x : Euclid3 ↦
        ∑ j : Fin 3, u x j * (partialDerivReal j (partialDerivReal a ψ) x : ℂ)) volume :=
      integrable_finsetSum Finset.univ fun j _ ↦
        hu_mul_int j _ ((hψ.partialDerivReal a).partialDerivReal j)
    have hint2 : Integrable (fun x : Euclid3 ↦
        ∑ j : Fin 3, u x j * (curlReal (curlReal Φa) x j : ℂ)) volume :=
      integrable_finsetSum Finset.univ fun j _ ↦
        hu_mul_int j _ (isSmoothCompactSupportedOn_curlReal hcurlΦa_scs j)
    simp_rw [hpt_u]
    have hcurl_eval : ∫ x : Euclid3, ∑ j : Fin 3, u x j * (curlReal (curlReal Φa) x j : ℂ) =
        ∫ y : Euclid3, ∑ j : Fin 3, ζ y j * (curlReal Φa y j : ℂ) :=
      hcurl (fun y k ↦ curlReal Φa y k) hcurlΦa_scs
    rw [integral_sub hint1 hint2, hdiv _ (hψ.partialDerivReal a), hcurl_eval]
  -- Step 2: Evaluate `∫ biotSavartField d ζ x a * Lψ x` by Fubini + Biot–Savart identity.
  let μx : Measure Euclid3 := volume.restrict (ball (0 : Euclid3) M₁)
  have hdiv_prod := integrable_bsDiv_ball hR₂ hM₁ hd hd_supp
  have hvort_prod := integrable_bsVort_ball hR₂ hCζ hM₁ hζ_loc hζ_meas hζ_dec
  have hbs_int_ball : IntegrableOn (biotSavartField d ζ) (ball (0 : Euclid3) M₁) volume :=
    hdiv_prod.integral_prod_left.sub hvort_prod.integral_prod_left
  have hbs_Lψ_int :
      Integrable (fun x : Euclid3 ↦ biotSavartField d ζ x a * (Lψ x : ℂ)) volume := by
    have hmul_ball :
        IntegrableOn (fun x : Euclid3 ↦ biotSavartField d ζ x a * (Lψ x : ℂ))
          (ball (0 : Euclid3) M₁) volume :=
      (((EuclideanSpace.proj (𝕜 := ℂ) a : Vec3C →L[ℂ] ℂ).integrable_comp
          hbs_int_ball).bdd_mul
        (Complex.continuous_ofReal.comp hLψ_scs.2.1.continuous).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          simp only [Function.comp_apply, Complex.norm_real]; exact hLψ_bdd x)).congr
        (ae_of_all _ fun x ↦ by
          change (Lψ x : ℂ) * biotSavartField d ζ x a = biotSavartField d ζ x a * (Lψ x : ℂ)
          ring)
    have hEq : (ball (0 : Euclid3) M₁).indicator
        (fun x : Euclid3 ↦ biotSavartField d ζ x a * (Lψ x : ℂ)) =
        fun x ↦ biotSavartField d ζ x a * (Lψ x : ℂ) := by
      funext x
      by_cases hx : x ∈ ball (0 : Euclid3) M₁
      · simp [hx]
      · have hge : M₁ ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hx
        simp [hx, hLψ_out x hge]
    rw [← hEq]
    exact IntegrableOn.integrable_indicator hmul_ball measurableSet_ball
  -- Part 2a: Divergence term Fubini.
  have hbs_div_eq : ∫ x : Euclid3,
      ((∫ y : Euclid3, d y • ofRealVec3 (biotSavartKernel (x - y))) a) * (Lψ x : ℂ) =
      -∫ y : Euclid3, d y * (partialDerivReal a ψ y : ℂ) := by
    let Hd : Euclid3 × Euclid3 → ℂ := fun p ↦
      (d p.2 • ofRealVec3 (biotSavartKernel (p.1 - p.2))) a * (Lψ p.1 : ℂ)
    have hHd_int : Integrable Hd (μx.prod volume) := by
      have hproj :=
        (EuclideanSpace.proj (𝕜 := ℂ) a : Vec3C →L[ℂ] ℂ).integrable_comp hdiv_prod
      have hLψ_m : AEStronglyMeasurable (fun p : Euclid3 × Euclid3 ↦ (Lψ p.1 : ℂ))
          (μx.prod volume) :=
        (Complex.continuous_ofReal.comp (hLψ_scs.2.1.continuous.comp continuous_fst))
          |>.aestronglyMeasurable
      exact (hproj.bdd_mul hLψ_m (ae_of_all _ fun p ↦ by
        rw [Complex.norm_real]; exact hLψ_bdd p.1)).congr (ae_of_all _ fun p ↦ by
          change (Lψ p.1 : ℂ) * (d p.2 • ofRealVec3 (biotSavartKernel (p.1 - p.2))) a = Hd p
          dsimp only [Hd]; ring)
    have h1 : ∫ x : Euclid3,
        ((∫ y : Euclid3, d y • ofRealVec3 (biotSavartKernel (x - y))) a) * (Lψ x : ℂ) =
        ∫ x, (∫ y : Euclid3, Hd (x, y)) ∂μx := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : Euclid3) M₁)
        fun x hx ↦ by
          have hge : M₁ ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hx
          simp [hLψ_out x hge]]
      refine integral_congr_ae ?_
      filter_upwards [hdiv_prod.prod_right_ae] with x hx
      have hproj :=
        (EuclideanSpace.proj (𝕜 := ℂ) a : Vec3C →L[ℂ] ℂ).integral_comp_comm hx
      change (EuclideanSpace.proj (𝕜 := ℂ) a)
          (∫ y : Euclid3, d y • ofRealVec3 (biotSavartKernel (x - y))) * (Lψ x : ℂ) = _
      rw [← hproj, ← integral_mul_const]
      rfl
    rw [h1, integral_integral_swap hHd_int, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have h2 : ∫ x, Hd (x, y) ∂μx = ∫ x : Euclid3, Hd (x, y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hge : M₁ ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hx
        simp [Hd, hLψ_out x hge]
    rw [h2]
    have hEq : (fun x : Euclid3 ↦ Hd (x, y)) =
        fun x ↦ d y * ((biotSavartKernel (x - y) a * Lψ x : ℝ) : ℂ) := by
      funext x
      simp only [Hd, PiLp.smul_apply, smul_eq_mul, ofRealVec3_apply, Complex.ofReal_mul]
      ring
    obtain ⟨hi_a, heq_a⟩ := integral_biotSavartKernel_mul_laplacian hψ a y
    have hofR : ∫ x : Euclid3, ((biotSavartKernel (x - y) a * Lψ x : ℝ) : ℂ) =
        ((∫ x : Euclid3, biotSavartKernel (x - y) a * Lψ x : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hi_a
    rw [hEq, integral_const_mul, hofR, heq_a, Complex.ofReal_neg, mul_neg]
  -- Part 2b: Vorticity term Fubini.
  have hbs_vort_eq : ∫ x : Euclid3,
      ((∫ y : Euclid3,
        crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)) a) * (Lψ x : ℂ) =
      ∫ y : Euclid3, ∑ j : Fin 3, ζ y j * (curlReal Φa y j : ℂ) := by
    let Hζ : Euclid3 × Euclid3 → ℂ := fun p ↦
      crossVec3C (ofRealVec3 (biotSavartKernel (p.1 - p.2))) (ζ p.2) a * (Lψ p.1 : ℂ)
    have hHζ_int : Integrable Hζ (μx.prod volume) := by
      have hproj :=
        (EuclideanSpace.proj (𝕜 := ℂ) a : Vec3C →L[ℂ] ℂ).integrable_comp hvort_prod
      have hLψ_m : AEStronglyMeasurable (fun p : Euclid3 × Euclid3 ↦ (Lψ p.1 : ℂ))
          (μx.prod volume) :=
        (Complex.continuous_ofReal.comp (hLψ_scs.2.1.continuous.comp continuous_fst))
          |>.aestronglyMeasurable
      exact (hproj.bdd_mul hLψ_m (ae_of_all _ fun p ↦ by
        rw [Complex.norm_real]; exact hLψ_bdd p.1)).congr (ae_of_all _ fun p ↦ by
          change (Lψ p.1 : ℂ) *
            crossVec3C (ofRealVec3 (biotSavartKernel (p.1 - p.2))) (ζ p.2) a = Hζ p
          dsimp only [Hζ]; ring)
    have h1 : ∫ x : Euclid3,
        ((∫ y : Euclid3, crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)) a) *
          (Lψ x : ℂ) =
        ∫ x, (∫ y : Euclid3, Hζ (x, y)) ∂μx := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : Euclid3) M₁)
        fun x hx ↦ by
          have hge : M₁ ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hx
          simp [hLψ_out x hge]]
      refine integral_congr_ae ?_
      filter_upwards [hvort_prod.prod_right_ae] with x hx
      have hproj :=
        (EuclideanSpace.proj (𝕜 := ℂ) a : Vec3C →L[ℂ] ℂ).integral_comp_comm hx
      change (EuclideanSpace.proj (𝕜 := ℂ) a)
          (∫ y : Euclid3, crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)) *
          (Lψ x : ℂ) =
        _
      rw [← hproj, ← integral_mul_const]
      rfl
    rw [h1, integral_integral_swap hHζ_int]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    have h2 : ∫ x, Hζ (x, y) ∂μx = ∫ x : Euclid3, Hζ (x, y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hge : M₁ ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hx
        simp [Hζ, hLψ_out x hge]
    rw [h2]
    have hpair : ∀ k : Fin 3, Integrable (fun x : Euclid3 ↦
        ((biotSavartKernel (x - y) k * Lψ x : ℝ) : ℂ)) volume ∧
        ∫ x : Euclid3, ((biotSavartKernel (x - y) k * Lψ x : ℝ) : ℂ) =
          -(partialDerivReal k ψ y : ℂ) := fun k ↦ by
      obtain ⟨hi, heq⟩ := integral_biotSavartKernel_mul_laplacian hψ k y
      exact ⟨Complex.ofRealCLM.integrable_comp hi, by
        rw [show (∫ x : Euclid3, ((biotSavartKernel (x - y) k * Lψ x : ℝ) : ℂ)) =
            ((∫ x : Euclid3, biotSavartKernel (x - y) k * Lψ x : ℝ) : ℂ) from
          Complex.ofRealCLM.integral_comp_comm hi, heq, Complex.ofReal_neg]⟩
    have hzero_pd : ∀ k : Fin 3,
        partialDerivReal k (fun _ : Euclid3 ↦ (0 : ℝ)) y = 0 := fun k ↦ by
      rw [partialDerivReal_apply, fderiv_const_apply]; simp
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by fin_cases a <;> simp) with rfl | rfl | rfl
    · have hEq : (fun x : Euclid3 ↦ Hζ (x, y)) = fun x ↦
          ζ y 2 * ((biotSavartKernel (x - y) 1 * Lψ x : ℝ) : ℂ) -
            ζ y 1 * ((biotSavartKernel (x - y) 2 * Lψ x : ℝ) : ℂ) := by
        funext x; simp only [Hζ, crossVec3C_zero, ofRealVec3_apply, Complex.ofReal_mul]; ring
      rw [hEq, integral_sub ((hpair 1).1.const_mul _) ((hpair 2).1.const_mul _),
        integral_const_mul, integral_const_mul, (hpair 1).2, (hpair 2).2, Fin.sum_univ_three]
      simp only [curlReal_zero, curlReal_one, curlReal_two, Φa, Fin.isValue,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      change ζ y 2 * -(partialDerivReal 1 ψ y : ℂ) - ζ y 1 * -(partialDerivReal 2 ψ y : ℂ) =
        ζ y 0 * ((partialDerivReal 1 (fun _ : Euclid3 ↦ (0 : ℝ)) y -
          partialDerivReal 2 (fun _ : Euclid3 ↦ (0 : ℝ)) y : ℝ) : ℂ) +
        ζ y 1 * ((partialDerivReal 2 ψ y -
          partialDerivReal 0 (fun _ : Euclid3 ↦ (0 : ℝ)) y : ℝ) : ℂ) +
        ζ y 2 * ((partialDerivReal 0 (fun _ : Euclid3 ↦ (0 : ℝ)) y -
          partialDerivReal 1 ψ y : ℝ) : ℂ)
      rw [hzero_pd 0, hzero_pd 1, hzero_pd 2]; push_cast; ring
    · have hEq : (fun x : Euclid3 ↦ Hζ (x, y)) = fun x ↦
          ζ y 0 * ((biotSavartKernel (x - y) 2 * Lψ x : ℝ) : ℂ) -
            ζ y 2 * ((biotSavartKernel (x - y) 0 * Lψ x : ℝ) : ℂ) := by
        funext x; simp only [Hζ, crossVec3C_one, ofRealVec3_apply, Complex.ofReal_mul]; ring
      rw [hEq, integral_sub ((hpair 2).1.const_mul _) ((hpair 0).1.const_mul _),
        integral_const_mul, integral_const_mul, (hpair 2).2, (hpair 0).2, Fin.sum_univ_three]
      simp only [curlReal_zero, curlReal_one, curlReal_two, Φa, Fin.isValue,
        show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
      change ζ y 0 * -(partialDerivReal 2 ψ y : ℂ) - ζ y 2 * -(partialDerivReal 0 ψ y : ℂ) =
        ζ y 0 * ((partialDerivReal 1 (fun _ : Euclid3 ↦ (0 : ℝ)) y -
          partialDerivReal 2 ψ y : ℝ) : ℂ) +
        ζ y 1 * ((partialDerivReal 2 (fun _ : Euclid3 ↦ (0 : ℝ)) y -
          partialDerivReal 0 (fun _ : Euclid3 ↦ (0 : ℝ)) y : ℝ) : ℂ) +
        ζ y 2 * ((partialDerivReal 0 ψ y -
          partialDerivReal 1 (fun _ : Euclid3 ↦ (0 : ℝ)) y : ℝ) : ℂ)
      rw [hzero_pd 0, hzero_pd 1, hzero_pd 2]; push_cast; ring
    · have hEq : (fun x : Euclid3 ↦ Hζ (x, y)) = fun x ↦
          ζ y 1 * ((biotSavartKernel (x - y) 0 * Lψ x : ℝ) : ℂ) -
            ζ y 0 * ((biotSavartKernel (x - y) 1 * Lψ x : ℝ) : ℂ) := by
        funext x; simp only [Hζ, crossVec3C_two, ofRealVec3_apply, Complex.ofReal_mul]; ring
      rw [hEq, integral_sub ((hpair 0).1.const_mul _) ((hpair 1).1.const_mul _),
        integral_const_mul, integral_const_mul, (hpair 0).2, (hpair 1).2, Fin.sum_univ_three]
      simp only [curlReal_zero, curlReal_one, curlReal_two, Φa, Fin.isValue,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
      change ζ y 1 * -(partialDerivReal 0 ψ y : ℂ) - ζ y 0 * -(partialDerivReal 1 ψ y : ℂ) =
        ζ y 0 * ((partialDerivReal 1 ψ y -
          partialDerivReal 2 (fun _ : Euclid3 ↦ (0 : ℝ)) y : ℝ) : ℂ) +
        ζ y 1 * ((partialDerivReal 2 (fun _ : Euclid3 ↦ (0 : ℝ)) y -
          partialDerivReal 0 ψ y : ℝ) : ℂ) +
        ζ y 2 * ((partialDerivReal 0 (fun _ : Euclid3 ↦ (0 : ℝ)) y -
          partialDerivReal 1 (fun _ : Euclid3 ↦ (0 : ℝ)) y : ℝ) : ℂ)
      rw [hzero_pd 0, hzero_pd 1, hzero_pd 2]; push_cast; ring
  -- Combine Step 1 and Step 2.
  have hbs_div_int : Integrable (fun x : Euclid3 ↦
      ((∫ y : Euclid3, d y • ofRealVec3 (biotSavartKernel (x - y))) a) *
        (Lψ x : ℂ)) volume := by
    have hmul : IntegrableOn (fun x : Euclid3 ↦
        ((∫ y : Euclid3, d y • ofRealVec3 (biotSavartKernel (x - y))) a) * (Lψ x : ℂ))
        (ball (0 : Euclid3) M₁) volume :=
      (((EuclideanSpace.proj (𝕜 := ℂ) a : Vec3C →L[ℂ] ℂ).integrable_comp
          hdiv_prod.integral_prod_left).bdd_mul
        (Complex.continuous_ofReal.comp hLψ_scs.2.1.continuous).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          simp only [Function.comp_apply, Complex.norm_real]; exact hLψ_bdd x)).congr
        (ae_of_all _ fun x ↦ by
          change (Lψ x : ℂ) *
              ((∫ y : Euclid3, d y • ofRealVec3 (biotSavartKernel (x - y))) a) =
            ((∫ y : Euclid3, d y • ofRealVec3 (biotSavartKernel (x - y))) a) * (Lψ x : ℂ)
          ring)
    have hEq : (ball (0 : Euclid3) M₁).indicator (fun x : Euclid3 ↦
        ((∫ y : Euclid3, d y • ofRealVec3 (biotSavartKernel (x - y))) a) * (Lψ x : ℂ)) =
        fun x ↦ ((∫ y : Euclid3, d y • ofRealVec3 (biotSavartKernel (x - y))) a) *
          (Lψ x : ℂ) := by
      funext x; by_cases hx : x ∈ ball (0 : Euclid3) M₁
      · simp [hx]
      · have hge : M₁ ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hx
        simp [hx, hLψ_out x hge]
    rw [← hEq]; exact IntegrableOn.integrable_indicator hmul measurableSet_ball
  have hbs_vort_int : Integrable (fun x : Euclid3 ↦
      ((∫ y : Euclid3, crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)) a) *
        (Lψ x : ℂ)) volume := by
    have hmul : IntegrableOn (fun x : Euclid3 ↦
        ((∫ y : Euclid3, crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)) a) *
          (Lψ x : ℂ)) (ball (0 : Euclid3) M₁) volume :=
      (((EuclideanSpace.proj (𝕜 := ℂ) a : Vec3C →L[ℂ] ℂ).integrable_comp
          hvort_prod.integral_prod_left).bdd_mul
        (Complex.continuous_ofReal.comp hLψ_scs.2.1.continuous).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          simp only [Function.comp_apply, Complex.norm_real]; exact hLψ_bdd x)).congr
        (ae_of_all _ fun x ↦ by
          change (Lψ x : ℂ) *
              ((∫ y : Euclid3, crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)) a) =
            ((∫ y : Euclid3, crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)) a) *
              (Lψ x : ℂ)
          ring)
    have hEq : (ball (0 : Euclid3) M₁).indicator (fun x : Euclid3 ↦
        ((∫ y : Euclid3, crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)) a) *
          (Lψ x : ℂ)) =
        fun x ↦ ((∫ y : Euclid3, crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)) a) *
          (Lψ x : ℂ) := by
      funext x; by_cases hx : x ∈ ball (0 : Euclid3) M₁
      · simp [hx]
      · have hge : M₁ ≤ ‖x‖ := by simpa [mem_ball_zero_iff] using hx
        simp [hx, hLψ_out x hge]
    rw [← hEq]; exact IntegrableOn.integrable_indicator hmul measurableSet_ball
  have hbs_eq : ∫ x : Euclid3, biotSavartField d ζ x a * (Lψ x : ℂ) =
      (-∫ y : Euclid3, d y * (partialDerivReal a ψ y : ℂ)) -
        ∫ y : Euclid3, ∑ j : Fin 3, ζ y j * (curlReal Φa y j : ℂ) := by
    have hsub_pt : (fun x : Euclid3 ↦ biotSavartField d ζ x a * (Lψ x : ℂ)) = fun x ↦
        ((∫ y : Euclid3, d y • ofRealVec3 (biotSavartKernel (x - y))) a) * (Lψ x : ℂ) -
          ((∫ y : Euclid3, crossVec3C (ofRealVec3 (biotSavartKernel (x - y))) (ζ y)) a) *
            (Lψ x : ℂ) := by
      funext x; rw [biotSavartField_apply]; ring
    rw [hsub_pt, integral_sub hbs_div_int hbs_vort_int, hbs_div_eq, hbs_vort_eq]
  have hsub_eq : (fun x : Euclid3 ↦ (u x a - biotSavartField d ζ x a) * (Lψ x : ℂ)) =
      fun x ↦ u x a * (Lψ x : ℂ) - biotSavartField d ζ x a * (Lψ x : ℂ) := by
    funext x; ring
  rw [hsub_eq, integral_sub (hu_mul_int a Lψ hLψ_scs) hbs_Lψ_int, hu_eq, hbs_eq, sub_self]

/-- **Far-field $O(\|x\|^{-1})$ velocity and $O(\|x\|^{-2})$ pressure/gradient decay** for
strong $\lambda = 0$ exterior rotating Stokes/Oseen solutions on $C^{1, 1}$ exterior domains. -/
theorem exterior_stokes_far_field_decay {Ω : Set Euclid3}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) {q r om s : ℝ}
    (hq1 : 1 < q) (hr1 : 1 ≤ r)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C} {D2v : Euclid3 → Hess3C}
    {p : Euclid3 → ℂ} {Dp : Euclid3 → Vec3C}
    (hsol : IsDistributionalOseenResolventOn Ω 0 om s 0 v p)
    (htrace : HasZeroDirichletTraceOn Ω q v Dv)
    (hhess : HasWeakSpatialHessVec Ω v Dv D2v)
    (hgradp : HasWeakGradScalarOn Ω p Dp)
    (hD2vq : MemLp D2v (ENNReal.ofReal q) (volume.restrict Ω))
    (hDpq : MemLp Dp (ENNReal.ofReal q) (volume.restrict Ω))
    (hvr : MemLp v (ENNReal.ofReal r) (volume.restrict Ω)) :
    ∃ (pH : Euclid3 → ℂ) (DpH : Euclid3 → Vec3C) (c a₀ : ℂ) (R₁ C_v C_p : ℝ),
      0 < R₁ ∧ 0 < C_v ∧ 0 < C_p ∧ (closedBall (0 : Euclid3) R₁)ᶜ ⊆ Ω ∧
      pH =ᵐ[volume.restrict Ω] p ∧ DpH =ᵐ[volume.restrict Ω] Dp ∧
      (∀ x : Euclid3, R₁ ≤ ‖x‖ → ‖DpH x‖ ≤ C_p * ‖x‖ ^ (-2 : ℤ)) ∧
      (∀ x : Euclid3, R₁ ≤ ‖x‖ →
        ‖pH x - c - a₀ * ((‖x‖⁻¹ : ℝ) : ℂ)‖ ≤ C_p * ‖x‖ ^ (-2 : ℤ)) ∧
      (∀ᵐ x ∂(volume.restrict Ω),
        R₁ ≤ ‖x‖ → ‖v x‖ ≤ C_v * ‖x‖⁻¹) := by
  obtain ⟨pH, DpH, c, a₀, R₀, C_p, u, F, π, d, M_π, hR₀, hCp, _, hcompl,
    hpH_ae, hDpH_ae, hDpH_dec, hpH_dec, hu_eq_v, hu_mem, hπ_bdd, hπ_meas,
    hF_int, hF_supp, hd_int, hd_supp, hdiv, hmom⟩ :=
    exists_wholeSpace_cutoff_solution hΩ hq1 hr1 hsol htrace hhess hgradp hD2vq hDpq hvr
  let R_F : ℝ := 4 * R₀
  have hRF : 0 < R_F := by positivity
  obtain ⟨hζ_loc, hζ_meas, ⟨C_ζ, hCζ, hζ_dec⟩, hcurl⟩ :=
    vorticityField_properties_and_curl_identity (om := om) (s := s) hr1 hRF hu_mem hπ_bdd hπ_meas
      hF_int hF_supp hmom
  let ζ : Euclid3 → Vec3C := vorticityField om s F
  let R₂ : ℝ := 2 * R_F
  have hR₂ : 0 < R₂ := by positivity
  have hd_supp2 : ∀ y : Euclid3, R₂ < ‖y‖ → d y = 0 := fun y hy ↦
    hd_supp y (by linarith)
  obtain ⟨C_BS, hCBS, hbs_dec⟩ :=
    biotSavartField_far_decay hR₂ hCζ hd_int hd_supp2 hζ_loc hζ_meas hζ_dec
  have hbs_loc : ∀ M : ℝ, 0 < M →
      IntegrableOn (biotSavartField d ζ) (ball (0 : Euclid3) M) volume := fun M hM ↦
    (integrable_bsDiv_ball hR₂ hM hd_int hd_supp2).integral_prod_left.sub
      (integrable_bsVort_ball hR₂ hCζ hM hζ_loc hζ_meas hζ_dec).integral_prod_left
  have hbs_norm_loc : LocallyIntegrable (fun z : Euclid3 ↦ ‖biotSavartField d ζ z‖) volume := by
    refine locallyIntegrable_iff.2 fun K hK ↦ ?_
    obtain ⟨M, hM⟩ := hK.isBounded.subset_ball (0 : Euclid3)
    let M' : ℝ := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact ((hbs_loc M' hM').mono_set (hM.trans (ball_subset_ball (le_max_left _ _)))).norm
  -- Prove `u =ᵐ[volume] biotSavartField d ζ` via Weyl's lemma + Harmonic Liouville.
  have hu_eq_bs : u =ᵐ[volume] biotSavartField d ζ := by
    have hcomp_zero : ∀ a : Fin 3,
        (fun x : Euclid3 ↦ u x a - biotSavartField d ζ x a) =ᵐ[volume] 0 := fun a ↦ by
      let f : Euclid3 → ℂ := fun x ↦ u x a - biotSavartField d ζ x a
      have hf_loc : LocallyIntegrableOn f (⊤ : Opens Euclid3) volume := by
        rw [Opens.coe_top, locallyIntegrableOn_univ]
        refine locallyIntegrable_iff.2 fun K hK ↦ ?_
        obtain ⟨M, hM⟩ := hK.isBounded.subset_ball (0 : Euclid3)
        let M' : ℝ := max M 1
        have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hK_sub : K ⊆ ball (0 : Euclid3) M' := hM.trans (ball_subset_ball (le_max_left _ _))
        have hu_ball : IntegrableOn u (ball (0 : Euclid3) M') volume := by
          have : IsFiniteMeasure (volume.restrict (ball (0 : Euclid3) M')) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
          exact (hu_mem.mono_measure Measure.restrict_le_self).integrable
            (ENNReal.one_le_ofReal.2 hr1)
        have hdiff_ball : IntegrableOn f (ball (0 : Euclid3) M') volume :=
          ((EuclideanSpace.proj (𝕜 := ℂ) a : Vec3C →L[ℂ] ℂ).integrable_comp
            (hu_ball.sub (hbs_loc M' hM'))).congr (ae_of_all _ fun _ ↦ rfl)
        exact hdiff_ball.mono_set hK_sub
      have hwharm : WeaklyHarmonicOn volume (⊤ : Opens Euclid3) f := by
        rw [weaklyHarmonicOn_iff]
        refine ⟨hf_loc, fun φ ↦ ?_⟩
        have hφ_scs : IsSmoothCompactSupportedOn (Set.univ : Set Euclid3) (φ : Euclid3 → ℝ) :=
          ⟨φ.hasCompactSupport, φ.contDiff, subset_univ _⟩
        have hpair_zero := integral_u_mul_laplacian_eq_biotSavart hr1 hR₂ hCζ hu_mem hd_int
          hd_supp2 hζ_loc hζ_meas hζ_dec hdiv hcurl hφ_scs a
        rw [← hpair_zero]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [f]
        rw [Complex.real_smul, mul_comm, laplacian_eq_sum_partialDerivReal_fd φ.contDiff x]
      obtain ⟨h, hh_harm, hh_ae⟩ := hwharm.exists_harmonicOnNhd_ae_eq
      rw [Opens.coe_top, Measure.restrict_univ] at hh_ae
      rw [Opens.coe_top] at hh_harm
      have hh_le : ∀ᵐ z : Euclid3 ∂volume,
          ‖h z‖ ≤ ‖u z‖ + ‖biotSavartField d ζ z‖ := by
        filter_upwards [hh_ae] with z hz
        rw [← hz]
        calc ‖u z a - biotSavartField d ζ z a‖
            ≤ ‖u z a‖ + ‖biotSavartField d ζ z a‖ := norm_sub_le _ _
          _ ≤ ‖u z‖ + ‖biotSavartField d ζ z‖ :=
              add_le_add (PiLp.norm_apply_le _ a) (PiLp.norm_apply_le _ a)
      have hh_zero : ∀ x : Euclid3, h x = 0 := fun x ↦
        eq_zero_of_harmonicOnNhd_norm_le_add_of_memLp_of_rpow_decay
          (r := r) (α := 1) (R := 2 * R₂) (C := C_BS)
          hr1 zero_lt_one hu_mem.norm hbs_norm_loc
          (fun z hz ↦ by
            rw [abs_of_nonneg (norm_nonneg _), Real.rpow_neg_one]
            exact hbs_dec z hz)
          hh_harm hh_le x
      filter_upwards [hh_ae] with x hx
      change f x = 0
      rw [hx, hh_zero x]
    have hall : ∀ᵐ x : Euclid3 ∂volume, ∀ a : Fin 3,
        u x a - biotSavartField d ζ x a = 0 := by
      rw [ae_all_iff]
      exact hcomp_zero
    filter_upwards [hall] with x hx
    ext a
    exact sub_eq_zero.1 (hx a)
  -- Conclude on `Ω` with `R₁ = 2 * R₂ = 16 * R₀`.
  let R₁ : ℝ := 2 * R₂
  have hR₁ : 0 < R₁ := by positivity
  have hcompl1 : (closedBall (0 : Euclid3) R₁)ᶜ ⊆ Ω :=
    (compl_subset_compl.2 (closedBall_subset_closedBall
      (by dsimp only [R₁, R₂, R_F]; linarith))).trans hcompl
  refine ⟨pH, DpH, c, a₀, R₁, C_BS, C_p, hR₁, hCBS, hCp, hcompl1,
    hpH_ae, hDpH_ae,
    fun x hx ↦ hDpH_dec x (by dsimp only [R₁, R₂, R_F] at hx; linarith),
    fun x hx ↦ hpH_dec x (by dsimp only [R₁, R₂, R_F] at hx; linarith), ?_⟩
  filter_upwards [ae_restrict_of_ae hu_eq_bs] with x hx hR₁x
  have h4 : 4 * R₀ ≤ ‖x‖ := by dsimp only [R₁, R₂, R_F] at hR₁x; linarith
  rw [← hu_eq_v x h4, hx]
  exact hbs_dec x hR₁x

end ExteriorStokesFarFieldDecay

end PaperLib.Analysis.StokesOseenExterior

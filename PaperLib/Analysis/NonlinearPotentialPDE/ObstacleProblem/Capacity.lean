/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.ChoquetCapacity
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Variational
public import PaperLib.Analysis.PDE.EllipticParabolic.ObstacleVariational

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PaperLib.Analysis.NonlinearPotentialPDE.ObstacleProblem.Lattice
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Continuation-Set Weak `p`-Harmonicity and Variational `W^{1,p}_0`-Capacitary Potentials

This module establishes the non-contact Euler–Lagrange equation and continuation-set weak
`p`-harmonicity for homogeneous Stampacchia `p`-obstacle solutions, defines the variational
`W^{1,p}_0`-capacity `sobolevZeroCapacity` (`1 ≤ p < ∞`) via the `W^{1,p}(Ω, m)`-closure
`sobolevZeroCapSet` of test functions `φ ∈ 𝓓(Ω, ℝ)` satisfying `1 ≤ φ` on `K`, proves equality
with `MeasureTheory.relSobolevCapacity`, and constructs the unique capacitary equilibrium
potential (`1 < p < ∞`) together with modular variational-inequality, `[0, 1]`-truncation,
weak `p`-supersolution, off-`K` weak `p`-harmonicity, and energy-identity theorems.

## Main declarations

* `PaperLib.PDE.sobolevZeroCapSet`, `PaperLib.PDE.sobolevZeroCapacity`: variational
  `W^{1,p}_0`-capacity competitor closure and capacity (`1 ≤ p < ∞`).
* `PaperLib.PDE.sobolevZeroCapacity_eq_relSobolevCapacity`,
  `PaperLib.PDE.sobolevZeroCapacity_le_relSobolevCapacity`,
  `PaperLib.PDE.nonempty_sobolevZeroCapSet_of_subset_closedBall`: coincidence with
  `MeasureTheory.relSobolevCapacity` and smooth-bump nonemptiness.
* `PaperLib.PDE.pLaplacePairing_eq_zero_of_isWeakPObstacleSol_zero`,
  `PaperLib.PDE.isWeakPHarmonic_restrictL_of_isWeakPObstacleSol_zero`: non-contact Euler–Lagrange
  equation and continuation-set weak `p`-harmonicity.
* `PaperLib.PDE.existsUnique_capacitaryEquilibriumPotential`,
  `PaperLib.PDE.isMinOn_sobolevZeroCapSet_iff_pLaplacePairing_nonneg`,
  `PaperLib.PDE.isMinOn_sobolevZeroCapSet_iff_lintegral_eq`,
  `PaperLib.PDE.ae_nonneg_and_le_one_of_isMinOn_sobolevZeroCapSet`,
  `PaperLib.PDE.ae_eq_one_on_of_isMinOn_sobolevZeroCapSet`,
  `PaperLib.PDE.isWeakPSupersolution_of_isMinOn_sobolevZeroCapSet`,
  `PaperLib.PDE.isWeakPHarmonic_restrictL_of_isMinOn_sobolevZeroCapSet`,
  `PaperLib.PDE.pLaplacePairing_self_eq_sobolevZeroCapacity_of_isMinOn`:
  existence, uniqueness, and potential-theoretic properties of capacitary equilibrium potentials.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.PDE

/-! ### Continuation-set weak `p`-harmonicity and variational `W^{1,p}_0`-capacitary potentials -/

private lemma lintegral_enorm_gradient_rpow_eq_ofReal_norm_rpow
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (v : W1p m Ω p) :
    ∫⁻ x in Ω, ‖W1p.gradient v x‖ₑ ^ p.toReal ∂m =
      ENNReal.ofReal (‖W1p.gradient v‖ ^ p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hcongr : ∫⁻ x in Ω, ‖W1p.gradient v x‖ₑ ^ p.toReal ∂m =
      ∫⁻ x, ENNReal.ofReal (‖W1p.gradient v x‖ ^ p.toReal) ∂m.restrict Ω :=
    lintegral_congr fun _ ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp (W1p.gradient v)).integrable_norm_rpow hp0 hp_top)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient v)]

private lemma exists_deriv_smoothTransition_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M := by
  have hcd_st : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hcd_st.continuous_deriv (by simp)).continuousOn
  refine ⟨max M₀ 0 + 1, by positivity, fun s ↦ ?_⟩
  rcases lt_or_ge s 0 with hs0 | hs0
  · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ : ℝ ↦ (0 : ℝ) :=
      eventually_of_mem (Iio_mem_nhds hs0) fun _ hy ↦ Real.smoothTransition.zero_of_nonpos hy.le
    rw [hev.deriv_eq, deriv_const, abs_zero]; positivity
  · rcases le_or_gt s 1 with hs1 | hs1
    · exact (Real.norm_eq_abs _ ▸ hM₀ s ⟨hs0, hs1⟩).trans
        ((le_max_left M₀ 0).trans (le_add_of_nonneg_right zero_le_one))
    · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ : ℝ ↦ (1 : ℝ) :=
        eventually_of_mem (Ioi_mem_nhds hs1) fun _ hy ↦
          Real.smoothTransition.one_of_one_le hy.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; positivity

private lemma deriv_smoothTransition_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    deriv Real.smoothTransition s = 0 := by
  have hcd_st : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hd_at := (hcd_st.differentiable (by simp) s).hasDerivAt
  have hzero : HasDerivWithinAt Real.smoothTransition 0 (Iio s) s :=
    (hasDerivWithinAt_const s (Iio s) 0).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun _ hy ↦
        Real.smoothTransition.zero_of_nonpos ((le_of_lt hy).trans hs))
      (Real.smoothTransition.zero_of_nonpos hs)
  rw [← hd_at.deriv, ← (hd_at.hasDerivWithinAt (s := Iio s)).derivWithin (uniqueDiffWithinAt_Iio s),
    hzero.derivWithin (uniqueDiffWithinAt_Iio s)]

private lemma deriv_smoothTransition_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    deriv Real.smoothTransition s = 0 := by
  have hcd_st : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hd_at := (hcd_st.differentiable (by simp) s).hasDerivAt
  have hone : HasDerivWithinAt Real.smoothTransition 0 (Ioi s) s :=
    (hasDerivWithinAt_const s (Ioi s) 1).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun _ hy ↦
        Real.smoothTransition.one_of_one_le (hs.trans (le_of_lt hy)))
      (Real.smoothTransition.one_of_one_le hs)
  rw [← hd_at.deriv, ← (hd_at.hasDerivWithinAt (s := Ioi s)).derivWithin (uniqueDiffWithinAt_Ioi s),
    hone.derivWithin (uniqueDiffWithinAt_Ioi s)]

section ContinuationAndCapacity

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- The Sobolev `W^{1,p}_0` competitor class
`K_K^0(Ω, m) = closure {W1p.ofTestFunctionₗ m Ω p φ | φ ∈ 𝓓(Ω, ℝ), ∀ x ∈ K, 1 ≤ φ x}`
in `W^{1,p}(Ω, m)` for variational `p`-capacity. -/
@[expose] def sobolevZeroCapSet (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (K : Set E) : Set (W1p m Ω p) :=
  closure ((fun φ : 𝓓(Ω, ℝ) ↦ W1p.ofTestFunctionₗ m Ω p φ) ''
    {φ : 𝓓(Ω, ℝ) | ∀ x ∈ K, 1 ≤ φ x})

/-- Definitional unfolding of `sobolevZeroCapSet m Ω p K`. -/
theorem sobolevZeroCapSet_def (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (K : Set E) :
    sobolevZeroCapSet m Ω p K =
      closure ((fun φ : 𝓓(Ω, ℝ) ↦ W1p.ofTestFunctionₗ m Ω p φ) ''
        {φ : 𝓓(Ω, ℝ) | ∀ x ∈ K, 1 ≤ φ x}) := rfl

/-- Variational Sobolev `W^{1,p}_0`-capacity (`1 ≤ p < ∞`)
`cap̃_p^m(K, Ω) = inf {∫⁻ x in Ω, ‖∇v(x)‖ₑ ^ p ∂m | v ∈ K_K^0(Ω, m)}`. -/
@[expose] def sobolevZeroCapacity (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (_hp_top : p ≠ ∞) (K : Set E) : ℝ≥0∞ :=
  sInf ((fun v : W1p m Ω p ↦ ∫⁻ x in Ω, ‖W1p.gradient v x‖ₑ ^ p.toReal ∂m) ''
    sobolevZeroCapSet m Ω p K)

/-- Definitional unfolding of `sobolevZeroCapacity m Ω p hp_top K`. -/
theorem sobolevZeroCapacity_def (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (K : Set E) :
    sobolevZeroCapacity m Ω p hp_top K =
      sInf ((fun v : W1p m Ω p ↦ ∫⁻ x in Ω, ‖W1p.gradient v x‖ₑ ^ p.toReal ∂m) ''
        sobolevZeroCapSet m Ω p K) := rfl

variable {m : Measure E} [m.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Every test function `φ ∈ 𝓓(Ω, ℝ)` with `1 ≤ φ` on `K` belongs to `sobolevZeroCapSet m Ω p K`. -/
theorem ofTestFunctionₗ_mem_sobolevZeroCapSet {K : Set E} {φ : 𝓓(Ω, ℝ)}
    (hφ : ∀ x ∈ K, 1 ≤ φ x) :
    W1p.ofTestFunctionₗ m Ω p φ ∈ sobolevZeroCapSet m Ω p K :=
  subset_closure ⟨φ, hφ, rfl⟩

/-- `sobolevZeroCapSet m Ω p K` is a subset of `w1p0Submodule m Ω p`. -/
theorem sobolevZeroCapSet_subset_w1p0Submodule (K : Set E) :
    sobolevZeroCapSet m Ω p K ⊆ (w1p0Submodule m Ω p : Set (W1p m Ω p)) :=
  closure_minimal
    (by rintro _ ⟨φ, -, rfl⟩; exact W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
    (w1p0Submodule m Ω p).isClosed

/-- Every element of `sobolevZeroCapSet m Ω p K` lies in `W^{1,p}_0(Ω, m)`. -/
theorem mem_w1p0Submodule_of_mem_sobolevZeroCapSet {K : Set E} {v : W1p m Ω p}
    (hv : v ∈ sobolevZeroCapSet m Ω p K) : v ∈ w1p0Submodule m Ω p :=
  sobolevZeroCapSet_subset_w1p0Submodule K hv

/-- `sobolevZeroCapSet m Ω p K` is norm-closed in `W^{1,p}(Ω, m)`. -/
theorem isClosed_sobolevZeroCapSet (K : Set E) : IsClosed (sobolevZeroCapSet m Ω p K) :=
  isClosed_closure

/-- `sobolevZeroCapSet m Ω p K` is convex in `W^{1,p}(Ω, m)`. -/
theorem convex_sobolevZeroCapSet (K : Set E) : Convex ℝ (sobolevZeroCapSet m Ω p K) := by
  refine Convex.closure ?_
  have hconv_test : Convex ℝ {φ : 𝓓(Ω, ℝ) | ∀ x ∈ K, 1 ≤ φ x} := by
    intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab x hx
    change 1 ≤ a * φ₁ x + b * φ₂ x
    nlinarith [hφ₁ x hx, hφ₂ x hx]
  exact hconv_test.linear_image (W1p.ofTestFunctionₗ m Ω p)

/-- `sobolevZeroCapSet m Ω p K` is weakly sequentially closed in `W^{1,p}(Ω, m)`. -/
theorem isWeakSeqClosed_sobolevZeroCapSet (K : Set E) :
    TauCeti.IsWeakSeqClosed (sobolevZeroCapSet m Ω p K) :=
  IsClosed.isWeakSeqClosed_of_convex (isClosed_sobolevZeroCapSet (m := m) (Ω := Ω) (p := p) K)
    (convex_sobolevZeroCapSet K)

/-- Antitonicity of `sobolevZeroCapSet` in `K₁ ⊆ K₂`. -/
theorem sobolevZeroCapSet_anti {K₁ K₂ : Set E} (hK : K₁ ⊆ K₂) :
    sobolevZeroCapSet m Ω p K₂ ⊆ sobolevZeroCapSet m Ω p K₁ :=
  closure_mono <| Set.image_mono fun _ hφ x hx ↦ hφ x (hK hx)

/-- Every `v ∈ sobolevZeroCapSet m Ω p K` satisfies `1 ≤ W1p.value v x` for `m`-a.e. `x ∈ K ∩ Ω`. -/
theorem ae_one_le_of_mem_sobolevZeroCapSet {K : Set E} {v : W1p m Ω p}
    (hv : v ∈ sobolevZeroCapSet m Ω p K) :
    ∀ᵐ x ∂m.restrict Ω, x ∈ K → 1 ≤ W1p.value v x := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  obtain ⟨useq, huseq_mem, huseq_tendsto⟩ := mem_closure_iff_seq_limit.mp hv
  choose φseq hφseq_ge hφseq_eq using huseq_mem
  have hval_tendsto : Tendsto (fun n ↦ W1p.value (useq n)) atTop (𝓝 (W1p.value v)) := by
    simp_rw [← W1p.valueL_apply]
    exact (W1p.valueL (mu := m) (Omega := Ω) (p := p)).continuous.continuousAt.tendsto.comp
      huseq_tendsto
  obtain ⟨sub, -, hsub_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp0
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hval_tendsto)).exists_seq_tendsto_ae
  have hval_ae : ∀ n, ⇑(W1p.value (useq n)) =ᵐ[m.restrict Ω] (φseq n : E → ℝ) := fun n ↦ by
    rw [← hφseq_eq n]
    exact W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) (φseq n)
  filter_upwards [hsub_ae, ae_all_iff.mpr hval_ae] with x hx_lim hx_eq hxK
  have hx_ge : ∀ n, (1 : ℝ) ≤ W1p.value (useq (sub n)) x := fun n ↦ by
    rw [hx_eq (sub n)]; exact hφseq_ge (sub n) x hxK
  exact ge_of_tendsto hx_lim (Eventually.of_forall hx_ge)

private lemma exists_smooth_posPart_test_approx (hp_top : p ≠ ∞) (φ : 𝓓(Ω, ℝ)) :
    ∃ Φ : ℕ → 𝓓(Ω, ℝ),
      (∀ k x, 0 ≤ Φ k x) ∧
      (∀ k x, 1 ≤ φ x → Φ k x = φ x) ∧
      Tendsto (fun k ↦ W1p.ofTestFunctionₗ m Ω p (Φ k)) atTop
        (𝓝 (W1p.posPart hp_top (W1p.ofTestFunctionₗ m Ω p φ))) := by
  let τ : ℕ → ℝ → ℝ := fun k t ↦ t * Real.smoothTransition (((k : ℝ) + 2) * t)
  have hτ_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (τ k) := fun k ↦
    contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  have hτ_zero : ∀ k {t : ℝ}, t ≤ 0 → τ k t = 0 := fun k {t} ht ↦ by
    dsimp only [τ]
    rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht),
      mul_zero]
  have hτ_nonneg : ∀ k t, 0 ≤ τ k t := fun k t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · rw [hτ_zero k ht]
    · exact mul_nonneg ht.le (Real.smoothTransition.nonneg _)
  have hτ_le : ∀ k t, τ k t ≤ max t 0 := fun k t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · rw [hτ_zero k ht, max_eq_right ht]
    · rw [max_eq_left ht.le]
      exact mul_le_of_le_one_right ht.le (Real.smoothTransition.le_one _)
  have hτ_one_le : ∀ k {t : ℝ}, 1 ≤ t → τ k t = t := fun k {t} ht ↦ by
    dsimp only [τ]
    rw [Real.smoothTransition.one_of_one_le (by nlinarith), mul_one]
  have hcd_st : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨M, hM_pos, hM⟩ := exists_deriv_smoothTransition_bound
  have hτ_deriv : ∀ k t,
      HasDerivAt (τ k)
        (Real.smoothTransition (((k : ℝ) + 2) * t) +
          t * ((k : ℝ) + 2) * deriv Real.smoothTransition (((k : ℝ) + 2) * t)) t := by
    intro k t
    have hmul : HasDerivAt (fun s : ℝ ↦ ((k : ℝ) + 2) * s) ((k : ℝ) + 2) t := by
      simpa using (hasDerivAt_id t).const_mul ((k : ℝ) + 2)
    have hst : HasDerivAt (fun s : ℝ ↦ Real.smoothTransition (((k : ℝ) + 2) * s))
        (deriv Real.smoothTransition (((k : ℝ) + 2) * t) * ((k : ℝ) + 2)) t :=
      ((hcd_st.differentiable (by simp) _).hasDerivAt).comp t hmul
    exact ((hasDerivAt_id t).mul hst).congr_deriv (by simp only [id_eq, one_mul]; ring)
  have hτ_deriv_nonpos : ∀ k {t : ℝ}, t ≤ 0 → deriv (τ k) t = 0 := fun k {t} ht ↦ by
    rw [(hτ_deriv k t).deriv,
      Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht),
      deriv_smoothTransition_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht),
      mul_zero, add_zero]
  have hτ_deriv_bdd : ∀ k t, |deriv (τ k) t| ≤ 1 + M := fun k t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · rw [hτ_deriv_nonpos k ht, abs_zero]; positivity
    · have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [(hτ_deriv k t).deriv]
      rcases lt_or_ge (((k : ℝ) + 2) * t) 1 with hlt | hge
      · have hprod_le : |t * ((k : ℝ) + 2)| ≤ 1 := by
          rw [abs_of_pos (mul_pos ht hk_pos)]; linarith
        calc |Real.smoothTransition (((k : ℝ) + 2) * t) +
                t * ((k : ℝ) + 2) * deriv Real.smoothTransition (((k : ℝ) + 2) * t)|
            ≤ |Real.smoothTransition (((k : ℝ) + 2) * t)| +
                |t * ((k : ℝ) + 2)| * |deriv Real.smoothTransition (((k : ℝ) + 2) * t)| := by
              rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ 1 + 1 * M := by
              gcongr
              · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
                exact Real.smoothTransition.le_one _
              · exact hM _
          _ = 1 + M := by ring
      · rw [Real.smoothTransition.one_of_one_le hge,
          deriv_smoothTransition_eq_zero_of_one_le hge, mul_zero, add_zero, abs_one]
        linarith
  have hτ_tendsto : ∀ t, Tendsto (fun k : ℕ ↦ τ k t) atTop (𝓝 (max t 0)) := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · simp only [max_eq_right ht]
      exact tendsto_const_nhds.congr fun k ↦ (hτ_zero k ht).symm
    · rw [max_eq_left ht.le]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      dsimp only [τ]
      have h1le : 1 ≤ ((k : ℝ) + 2) * t := by
        have hlt : 1 / t < (k : ℝ) + 2 :=
          hN.trans_le (by exact_mod_cast (Nat.le_add_right_of_le hk).trans (Nat.le_succ _))
        exact ((div_lt_iff₀ ht).mp hlt).le
      rw [Real.smoothTransition.one_of_one_le h1le, mul_one]
  have hτ_deriv_tendsto : ∀ t,
      Tendsto (fun k : ℕ ↦ deriv (τ k) t) atTop (𝓝 (if 0 < t then (1 : ℝ) else 0)) := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · simp only [not_lt.mpr ht, ↓reduceIte]
      exact tendsto_const_nhds.congr fun k ↦ (hτ_deriv_nonpos k ht).symm
    · simp only [ht, ↓reduceIte]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / t)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have h1le : 1 ≤ ((k : ℝ) + 2) * t := by
        have hlt : 1 / t < (k : ℝ) + 2 :=
          hN.trans_le (by exact_mod_cast (Nat.le_add_right_of_le hk).trans (Nat.le_succ _))
        exact ((div_lt_iff₀ ht).mp hlt).le
      rw [(hτ_deriv k t).deriv, Real.smoothTransition.one_of_one_le h1le,
        deriv_smoothTransition_eq_zero_of_one_le h1le, mul_zero, add_zero]
  let Φ : ℕ → 𝓓(Ω, ℝ) := fun k ↦
    ⟨fun x ↦ τ k (φ x), (hτ_cd k).comp φ.contDiff,
      φ.hasCompactSupport.comp_left (hτ_zero k le_rfl),
      (tsupport_comp_subset (hτ_zero k le_rfl) φ).trans φ.tsupport_subset⟩
  refine ⟨Φ, fun k x ↦ hτ_nonneg k (φ x), fun k x hx ↦ hτ_one_le k hx, ?_⟩
  set u := W1p.ofTestFunctionₗ m Ω p φ
  set u_pos := W1p.posPart hp_top u
  rw [W1p.tendsto_iff_value_gradient, Lp.tendsto_Lp_iff_tendsto_eLpNorm',
    Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine ⟨?_, ?_⟩
  · refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hp_top
      (Eventually.of_forall fun _ ↦ (Lp.memLp _).aestronglyMeasurable) (Lp.memLp (W1p.value u))
      (Eventually.of_forall fun k ↦ ?_) ?_
    · filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) (Φ k),
        W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) φ,
        W1p.value_posPart hp_top u ▸ Lp.coeFn_posPart (W1p.value u)] with x hΦx hφx hupx
      dsimp only [u_pos, Pi.sub_apply]
      rw [hΦx, hupx, hφx, ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm,
        Real.norm_eq_abs, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      change |τ k (φ x) - max (φ x) 0| ≤ |φ x|
      rcases le_or_gt (φ x) 0 with hneg | hpos
      · rw [hτ_zero k hneg, max_eq_right hneg, sub_self, abs_zero]; exact abs_nonneg _
      · have h0 := hτ_nonneg k (φ x)
        have hle : τ k (φ x) ≤ φ x := (hτ_le k (φ x)).trans_eq (max_eq_left hpos.le)
        rw [max_eq_left hpos.le, abs_of_nonpos (by linarith), abs_of_pos hpos]; linarith
    · filter_upwards [ae_all_iff.mpr fun k ↦
          W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) (Φ k),
        W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) φ,
        W1p.value_posPart hp_top u ▸ Lp.coeFn_posPart (W1p.value u)] with x hΦx hφx hupx
      dsimp only [u_pos]; rw [hupx, hφx]
      exact (hτ_tendsto (φ x)).congr fun k ↦ (hΦx k).symm
  · have hgrad_Φ_ae : ∀ k, ⇑(W1p.gradient (W1p.ofTestFunctionₗ m Ω p (Φ k))) =ᵐ[m.restrict Ω]
        fun x ↦ deriv (τ k) (φ x) • ∇ (φ : E → ℝ) x := fun k ↦ by
      have hgΦ : ⇑(W1p.gradient (W1p.ofTestFunctionₗ m Ω p (Φ k))) =ᵐ[m.restrict Ω]
          ∇ ((Φ k : 𝓓(Ω, ℝ)) : E → ℝ) := by
        rw [W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae (mu := m) (Omega := Ω) p (Φ k)
      filter_upwards [hgΦ] with x hx
      rw [hx]
      have hd1 : HasFDerivAt (fun y : E ↦ τ k (φ y))
          (deriv (τ k) (φ x) • fderiv ℝ (φ : E → ℝ) x) x :=
        ((hτ_cd k).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
          ((φ.contDiff.differentiable (by simp)) x).hasFDerivAt
      refine (hasGradientAt_iff_hasFDerivAt.mpr (hd1.congr_fderiv ?_)).gradient
      ext y
      rw [InnerProductSpace.toDual_apply_apply, smul_apply, real_inner_smul_left,
        inner_gradient_left]
      simp
    have hgφ : ⇑(W1p.gradient u) =ᵐ[m.restrict Ω] ∇ (φ : E → ℝ) := by
      dsimp only [u]; rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae (mu := m) (Omega := Ω) p φ
    set C₀ : ℝ≥0 := ⟨2 + M, by positivity⟩
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := C₀) hp_top
      (Eventually.of_forall fun _ ↦ (Lp.memLp _).aestronglyMeasurable)
      (Lp.memLp (W1p.gradient u)) (Eventually.of_forall fun k ↦ ?_) ?_
    · filter_upwards [hgrad_Φ_ae k, W1p.gradient_posPart_ae hp_top u,
        W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) φ, hgφ]
        with x hΦg hupg hφv hφg
      dsimp only [u_pos, Pi.sub_apply]
      rw [hΦg, hupg, ← ofReal_norm, ← ofReal_norm]
      change _ ≤ ((C₀ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ‖W1p.gradient u x‖
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      change ‖deriv (τ k) (φ x) • ∇ (φ : E → ℝ) x -
          {y | 0 < W1p.value u y}.indicator (⇑(W1p.gradient u)) x‖ ≤
        (2 + M) * ‖W1p.gradient u x‖
      by_cases hx : 0 < W1p.value u x
      · rw [indicator_of_mem hx, hφg,
          show deriv (τ k) (φ x) • ∇ (φ : E → ℝ) x - ∇ (φ : E → ℝ) x =
            (deriv (τ k) (φ x) - 1) • ∇ (φ : E → ℝ) x by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hsub : |deriv (τ k) (φ x) - 1| ≤ |deriv (τ k) (φ x)| + |1| := abs_sub _ _
        rw [abs_one] at hsub
        linarith [hτ_deriv_bdd k (φ x)]
      · rw [indicator_of_notMem hx, sub_zero, norm_smul, Real.norm_eq_abs, hφg]
        exact mul_le_mul_of_nonneg_right ((hτ_deriv_bdd k (φ x)).trans (by linarith))
          (norm_nonneg _)
    · filter_upwards [ae_all_iff.mpr hgrad_Φ_ae, W1p.gradient_posPart_ae hp_top u,
        W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) φ, hgφ]
        with x hΦg hupg hφv hφg
      refine (Tendsto.congr (fun k ↦ (hΦg k).symm)) ?_
      dsimp only [u_pos]; rw [hupg]
      by_cases hx : 0 < W1p.value u x
      · rw [indicator_of_mem hx, hφg, ← one_smul ℝ (∇ (φ : E → ℝ) x)]
        have hx' : 0 < φ x := hφv ▸ hx
        simpa only [hx', ↓reduceIte, one_smul] using
          (hτ_deriv_tendsto (φ x)).smul_const (∇ (φ : E → ℝ) x)
      · rw [indicator_of_notMem hx, ← zero_smul ℝ (∇ (φ : E → ℝ) x)]
        have hx' : ¬ 0 < φ x := hφv ▸ hx
        simpa only [hx', ↓reduceIte, zero_smul] using
          (hτ_deriv_tendsto (φ x)).smul_const (∇ (φ : E → ℝ) x)

/-- Positive truncation preserves `sobolevZeroCapSet m Ω p K` for `1 ≤ p < ∞`. -/
theorem posPart_mem_sobolevZeroCapSet (hp_top : p ≠ ∞) {K : Set E} {v : W1p m Ω p}
    (hv : v ∈ sobolevZeroCapSet m Ω p K) :
    W1p.posPart hp_top v ∈ sobolevZeroCapSet m Ω p K := by
  have hgen : ((fun φ : 𝓓(Ω, ℝ) ↦ W1p.ofTestFunctionₗ m Ω p φ) ''
      {φ : 𝓓(Ω, ℝ) | ∀ x ∈ K, 1 ≤ φ x}) ⊆
      (W1p.posPart (mu := m) (Omega := Ω) hp_top) ⁻¹' sobolevZeroCapSet m Ω p K := by
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨Φ, -, hΦ_ge, hΦ_lim⟩ := exists_smooth_posPart_test_approx (m := m) hp_top φ
    exact (isClosed_sobolevZeroCapSet K).mem_of_tendsto hΦ_lim
      (Eventually.of_forall fun k ↦ ofTestFunctionₗ_mem_sobolevZeroCapSet fun x hx ↦ by
        rw [hΦ_ge k x (hφ x hx)]; exact hφ x hx)
  have hpre : IsClosed ((W1p.posPart (mu := m) (Omega := Ω) hp_top) ⁻¹'
      sobolevZeroCapSet m Ω p K) :=
    (isClosed_sobolevZeroCapSet K).preimage (W1p.continuous_posPart (mu := m) (Omega := Ω) hp_top)
  exact closure_minimal hgen hpre hv

/-- Positive truncation maps `sobolevZeroCapSet m Ω p K` into
`obstacleAdmissibleSet m Ω p (K.indicator 1) 0` for `1 ≤ p < ∞`. -/
theorem posPart_mem_obstacleAdmissibleSet_of_mem_sobolevZeroCapSet (hp_top : p ≠ ∞)
    {K : Set E} {v : W1p m Ω p} (hv : v ∈ sobolevZeroCapSet m Ω p K) :
    W1p.posPart hp_top v ∈ obstacleAdmissibleSet m Ω p (K.indicator 1) 0 := by
  have hv_pos : W1p.posPart hp_top v ∈ sobolevZeroCapSet m Ω p K :=
    posPart_mem_sobolevZeroCapSet hp_top hv
  rw [mem_obstacleAdmissibleSet_iff]
  refine ⟨by simpa using mem_w1p0Submodule_of_mem_sobolevZeroCapSet hv_pos, ?_⟩
  filter_upwards [W1p.value_posPart hp_top v ▸ Lp.coeFn_posPart (W1p.value v),
    ae_one_le_of_mem_sobolevZeroCapSet hv_pos] with x hpos hvx
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK, Pi.one_apply]; exact hvx hxK
  · rw [indicator_of_notMem hxK, hpos]; exact le_max_right _ _

private lemma exists_smooth_minOne_test_approx (hp_top : p ≠ ∞) (φ : 𝓓(Ω, ℝ)) :
    ∃ Ψ : ℕ → 𝓓(Ω, ℝ),
      (∀ k x, 1 ≤ φ x → 1 ≤ Ψ k x) ∧
      Tendsto (fun k ↦ W1p.ofTestFunctionₗ m Ω p (Ψ k)) atTop
        (𝓝 (W1p.ofTestFunctionₗ m Ω p φ -
          W1p.posPartAbove hp_top zero_le_one (W1p.ofTestFunctionₗ m Ω p φ))) := by
  let g : ℕ → ℝ → ℝ := fun k s ↦ Real.smoothTransition (((k : ℝ) + 2) * (s - 1))
  let η : ℕ → ℝ → ℝ := fun k t ↦ ∫ s in (0 : ℝ)..t, (1 - g k s)
  have hg_cont : ∀ k, Continuous (g k) := fun k ↦
    Real.smoothTransition.continuous.comp
      (continuous_const.mul (continuous_id.sub continuous_const))
  have hg_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (g k) := fun k ↦
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hg_zero : ∀ k {s : ℝ}, s ≤ 1 → g k s = 0 := fun k {s} hs ↦
    Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  have hg_bounds : ∀ k s, 0 ≤ 1 - g k s ∧ 1 - g k s ≤ 1 := fun k s ↦
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hη_deriv : ∀ k t, HasDerivAt (η k) (1 - g k t) t := fun k t ↦
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_const.sub (hg_cont k)).intervalIntegrable 0 t)
      ((continuous_const.sub (hg_cont k)).stronglyMeasurableAtFilter _ _)
      (continuous_const.sub (hg_cont k)).continuousAt
  have hη_cd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (η k) := fun k ↦ by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t ↦ (hη_deriv k t).differentiableAt, ?_⟩
    rw [show deriv (η k) = fun t ↦ 1 - g k t from funext fun t ↦ (hη_deriv k t).deriv]
    exact contDiff_const.sub (hg_cd k)
  have hη_le_one : ∀ k {t : ℝ}, t ≤ 1 → η k t = t := fun k {t} ht ↦ by
    have heq : EqOn (fun s ↦ 1 - g k s) 1 (uIcc 0 t) := fun s hs ↦ by
      have hs_le : s ≤ 1 := by
        rcases le_total 0 t with h0t | ht0
        · rw [uIcc_of_le h0t] at hs; exact hs.2.trans ht
        · rw [uIcc_of_ge ht0] at hs; exact hs.2.trans zero_le_one
      simp [hg_zero k hs_le]
    dsimp only [η]
    rw [intervalIntegral.integral_congr heq]; simp
  have hη_one : ∀ k, η k 1 = 1 := fun k ↦ hη_le_one k le_rfl
  have hη_ge_one : ∀ k {t : ℝ}, 1 ≤ t → 1 ≤ η k t := fun k {t} ht ↦ by
    have hsplit : η k t = η k 1 + ∫ s in (1 : ℝ)..t, (1 - g k s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_const.sub (hg_cont k)).intervalIntegrable 0 1)
        ((continuous_const.sub (hg_cont k)).intervalIntegrable 1 t)).symm
    have hnn : 0 ≤ ∫ s in (1 : ℝ)..t, (1 - g k s) :=
      intervalIntegral.integral_nonneg ht fun s _ ↦ (hg_bounds k s).1
    linarith [hη_one k]
  have hη_le_min : ∀ k t, η k t ≤ t := fun k t ↦ by
    rcases le_or_gt t 1 with ht | ht
    · rw [hη_le_one k ht]
    · have hmono : η k t ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by positivity)
          ((continuous_const.sub (hg_cont k)).intervalIntegrable 0 t) intervalIntegrable_const
          fun s _ ↦ (hg_bounds k s).2
      simpa using hmono
  have hη_tendsto : ∀ t, Tendsto (fun k : ℕ ↦ η k t) atTop (𝓝 (min t 1)) := fun t ↦ by
    rcases le_or_gt t 1 with ht | ht
    · rw [min_eq_left ht]
      exact tendsto_const_nhds.congr fun k ↦ (hη_le_one k ht).symm
    · rw [min_eq_right ht.le]
      have hsplit (k : ℕ) : η k t = 1 + ∫ s in (1 : ℝ)..t, (1 - g k s) := by
        have hsp : ∫ s in (0 : ℝ)..t, (1 - g k s) =
            (∫ s in (0 : ℝ)..1, (1 - g k s)) + ∫ s in (1 : ℝ)..t, (1 - g k s) :=
          (intervalIntegral.integral_add_adjacent_intervals
            ((continuous_const.sub (hg_cont k)).intervalIntegrable 0 1)
            ((continuous_const.sub (hg_cont k)).intervalIntegrable 1 t)).symm
        dsimp only [η] at hsp ⊢; rw [hsp]; linarith [hη_one k]
      have htail_le (k : ℕ) : 0 ≤ η k t - 1 ∧ η k t - 1 ≤ 1 / ((k : ℝ) + 2) := by
        have h1 := hη_ge_one k ht.le
        refine ⟨sub_nonneg.mpr h1, ?_⟩
        rw [hsplit k, add_sub_cancel_left]
        set a : ℝ := 1 + 1 / ((k : ℝ) + 2)
        rcases le_or_gt t a with hta | hta
        · calc ∫ s in (1 : ℝ)..t, (1 - g k s)
              ≤ ∫ _ in (1 : ℝ)..t, (1 : ℝ) :=
                intervalIntegral.integral_mono_on ht.le
                  ((continuous_const.sub (hg_cont k)).intervalIntegrable 1 t)
                  intervalIntegrable_const fun s _ ↦ (hg_bounds k s).2
            _ = t - 1 := by simp
            _ ≤ 1 / ((k : ℝ) + 2) := by dsimp [a] at hta; linarith
        · have hsp2 : ∫ s in (1 : ℝ)..t, (1 - g k s) =
              (∫ s in (1 : ℝ)..a, (1 - g k s)) + ∫ s in a..t, (1 - g k s) :=
            (intervalIntegral.integral_add_adjacent_intervals
              ((continuous_const.sub (hg_cont k)).intervalIntegrable 1 a)
              ((continuous_const.sub (hg_cont k)).intervalIntegrable a t)).symm
          have htail0 : ∫ s in a..t, (1 - g k s) = 0 := by
            rw [← intervalIntegral.integral_zero (a := a) (b := t)]
            refine intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [uIcc_of_le hta.le] at hs
            have hge1 : 1 ≤ ((k : ℝ) + 2) * (s - 1) := by
              have hsa : 1 / ((k : ℝ) + 2) ≤ s - 1 := by dsimp [a] at hs; linarith [hs.1]
              exact (div_le_iff₀' (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mp hsa
            simp [g, Real.smoothTransition.one_of_one_le hge1]
          have hhead : ∫ s in (1 : ℝ)..a, (1 - g k s) ≤ a - 1 := by
            calc ∫ s in (1 : ℝ)..a, (1 - g k s)
                ≤ ∫ _ in (1 : ℝ)..a, (1 : ℝ) :=
                  intervalIntegral.integral_mono_on
                    (by dsimp [a]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity])
                    ((continuous_const.sub (hg_cont k)).intervalIntegrable 1 a)
                    intervalIntegrable_const fun s _ ↦ (hg_bounds k s).2
              _ = a - 1 := by simp
          rw [hsp2, htail0, add_zero]; dsimp [a] at hhead; linarith
      have hupper : Tendsto (fun k : ℕ ↦ 1 + 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
          have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          refine (h.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun k ↦ hη_ge_one k ht.le) fun k ↦ by linarith [(htail_le k).2]
  have hg_tendsto : ∀ t, Tendsto (fun k : ℕ ↦ 1 - g k t) atTop
      (𝓝 (if t ≤ 1 then (1 : ℝ) else 0)) := fun t ↦ by
    rcases le_or_gt t 1 with ht | ht
    · simp only [ht, ↓reduceIte]
      exact tendsto_const_nhds.congr fun k ↦ by simp [hg_zero k ht]
    · simp only [not_le.mpr ht, ↓reduceIte]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t - 1))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have h1le : 1 ≤ ((k : ℝ) + 2) * (t - 1) := by
        have hlt : 1 / (t - 1) < (k : ℝ) + 2 :=
          hN.trans_le (by exact_mod_cast (Nat.le_add_right_of_le hk).trans (Nat.le_succ _))
        exact ((div_lt_iff₀ (sub_pos.mpr ht)).mp hlt).le
      simp [g, Real.smoothTransition.one_of_one_le h1le]
  let Ψ : ℕ → 𝓓(Ω, ℝ) := fun k ↦
    ⟨fun x ↦ η k (φ x), (hη_cd k).comp φ.contDiff,
      φ.hasCompactSupport.comp_left (hη_le_one k zero_le_one),
      (tsupport_comp_subset (hη_le_one k zero_le_one) φ).trans φ.tsupport_subset⟩
  refine ⟨Ψ, fun k x hx ↦ hη_ge_one k hx, ?_⟩
  set u := W1p.ofTestFunctionₗ m Ω p φ
  set u_min := u - W1p.posPartAbove hp_top zero_le_one u
  rw [W1p.tendsto_iff_value_gradient, Lp.tendsto_Lp_iff_tendsto_eLpNorm',
    Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hu_min_val : W1p.value u_min =ᵐ[m.restrict Ω] fun x ↦ min (W1p.value u x) 1 := by
    filter_upwards [W1p.value_sub_ae u (W1p.posPartAbove hp_top zero_le_one u),
      W1p.value_posPartAbove_ae hp_top zero_le_one u] with x hsub hpa
    rw [hsub, Pi.sub_apply, hpa]
    rcases le_total (W1p.value u x) 1 with hle | hge
    · rw [max_eq_right (sub_nonpos.mpr hle), sub_zero, min_eq_left hle]
    · rw [max_eq_left (sub_nonneg.mpr hge), sub_sub_cancel, min_eq_right hge]
  refine ⟨?_, ?_⟩
  · refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hp_top
      (Eventually.of_forall fun _ ↦ (Lp.memLp _).aestronglyMeasurable) (Lp.memLp (W1p.value u))
      (Eventually.of_forall fun k ↦ ?_) ?_
    · filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) (Ψ k),
        W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) φ,
        hu_min_val] with x hΨx hφx hminx
      rw [hΨx, hminx, hφx, ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm,
        Real.norm_eq_abs, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      change |η k (φ x) - min (φ x) 1| ≤ |φ x|
      rcases le_or_gt (φ x) 1 with hle | hgt
      · rw [hη_le_one k hle, min_eq_left hle, sub_self, abs_zero]; exact abs_nonneg _
      · have h1 := hη_ge_one k hgt.le
        have hle' := hη_le_min k (φ x)
        rw [min_eq_right hgt.le, abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
        linarith
    · filter_upwards [ae_all_iff.mpr fun k ↦
          W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) (Ψ k),
        W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) φ,
        hu_min_val] with x hΨx hφx hminx
      rw [hminx, hφx]
      exact (hη_tendsto (φ x)).congr fun k ↦ (hΨx k).symm
  · have hgrad_Ψ_ae : ∀ k, ⇑(W1p.gradient (W1p.ofTestFunctionₗ m Ω p (Ψ k))) =ᵐ[m.restrict Ω]
        fun x ↦ (1 - g k (φ x)) • ∇ (φ : E → ℝ) x := fun k ↦ by
      have hgΨ : ⇑(W1p.gradient (W1p.ofTestFunctionₗ m Ω p (Ψ k))) =ᵐ[m.restrict Ω]
          ∇ ((Ψ k : 𝓓(Ω, ℝ)) : E → ℝ) := by
        rw [W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae (mu := m) (Omega := Ω) p (Ψ k)
      filter_upwards [hgΨ] with x hx
      rw [hx]
      have hd1 : HasFDerivAt (fun y : E ↦ η k (φ y))
          ((1 - g k (φ x)) • fderiv ℝ (φ : E → ℝ) x) x :=
        (hη_deriv k (φ x)).comp_hasFDerivAt x
          ((φ.contDiff.differentiable (by simp)) x).hasFDerivAt
      refine (hasGradientAt_iff_hasFDerivAt.mpr (hd1.congr_fderiv ?_)).gradient
      ext y
      rw [InnerProductSpace.toDual_apply_apply, smul_apply, real_inner_smul_left,
        inner_gradient_left]
      simp
    have hu_min_grad : ⇑(W1p.gradient u_min) =ᵐ[m.restrict Ω]
        fun x ↦ if W1p.value u x ≤ 1 then W1p.gradient u x else 0 := by
      filter_upwards [W1p.gradient_sub u (W1p.posPartAbove hp_top zero_le_one u) ▸
          Lp.coeFn_sub (W1p.gradient u) (W1p.gradient (W1p.posPartAbove hp_top zero_le_one u)),
        W1p.gradient_posPartAbove_ae hp_top zero_le_one u] with x hsub hpa
      dsimp only [u_min] at hsub ⊢
      rw [hsub, Pi.sub_apply, hpa]
      by_cases hx1 : 1 < W1p.value u x
      · rw [indicator_of_mem hx1, sub_self]; simp only [not_le.mpr hx1, ↓reduceIte]
      · rw [indicator_of_notMem hx1, sub_zero]; simp only [not_lt.mp hx1, ↓reduceIte]
    have hgφ : ⇑(W1p.gradient u) =ᵐ[m.restrict Ω] ∇ (φ : E → ℝ) := by
      dsimp only [u]; rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae (mu := m) (Omega := Ω) p φ
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) hp_top
      (Eventually.of_forall fun _ ↦ (Lp.memLp _).aestronglyMeasurable)
      (Lp.memLp (W1p.gradient u)) (Eventually.of_forall fun k ↦ ?_) ?_
    · filter_upwards [hgrad_Ψ_ae k, hu_min_grad,
        W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) φ, hgφ]
        with x hΨg hming hφv hφg
      rw [hΨg, hming, ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have h0 : 0 ≤ 1 - g k (φ x) := (hg_bounds k (φ x)).1
      have h1 : 1 - g k (φ x) ≤ 1 := (hg_bounds k (φ x)).2
      by_cases hx : W1p.value u x ≤ 1
      · rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hx).elim, hφg,
          show (1 - g k (φ x)) • ∇ (φ : E → ℝ) x - ∇ (φ : E → ℝ) x =
            (-g k (φ x)) • ∇ (φ : E → ℝ) x by rw [sub_smul, one_smul, neg_smul]; abel,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
      · rw [ite_eq_right_iff.mpr fun hle ↦ (hx hle).elim, sub_zero, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg h0, hφg]
        exact mul_le_of_le_one_left (norm_nonneg _) h1
    · filter_upwards [ae_all_iff.mpr hgrad_Ψ_ae, hu_min_grad,
        W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) φ, hgφ]
        with x hΨg hming hφv hφg
      refine (Tendsto.congr (fun k ↦ (hΨg k).symm)) ?_
      rw [hming]
      by_cases hx : W1p.value u x ≤ 1
      · have hx' : φ x ≤ 1 := hφv ▸ hx
        simp only [hx, ↓reduceIte, hφg]
        simpa only [hx', ↓reduceIte, one_smul] using
          (hg_tendsto (φ x)).smul_const (∇ (φ : E → ℝ) x)
      · have hx' : ¬ φ x ≤ 1 := hφv ▸ hx
        simp only [hx, ↓reduceIte]
        simpa only [hx', ↓reduceIte, zero_smul] using
          (hg_tendsto (φ x)).smul_const (∇ (φ : E → ℝ) x)

/-- Truncation from above at level `1` (`v ↦ v - (v - 1)⁺`) preserves
`sobolevZeroCapSet m Ω p K` for `1 ≤ p < ∞`. -/
theorem sub_posPartAbove_one_mem_sobolevZeroCapSet (hp_top : p ≠ ∞) {K : Set E} {v : W1p m Ω p}
    (hv : v ∈ sobolevZeroCapSet m Ω p K) :
    v - W1p.posPartAbove hp_top zero_le_one v ∈ sobolevZeroCapSet m Ω p K := by
  have hgen : ((fun φ : 𝓓(Ω, ℝ) ↦ W1p.ofTestFunctionₗ m Ω p φ) ''
      {φ : 𝓓(Ω, ℝ) | ∀ x ∈ K, 1 ≤ φ x}) ⊆
      (fun w : W1p m Ω p ↦ w - W1p.posPartAbove (mu := m) (Omega := Ω) hp_top zero_le_one w) ⁻¹'
        sobolevZeroCapSet m Ω p K := by
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨Ψ, hΨ_ge, hΨ_lim⟩ := exists_smooth_minOne_test_approx (m := m) hp_top φ
    exact (isClosed_sobolevZeroCapSet K).mem_of_tendsto hΨ_lim
      (Eventually.of_forall fun k ↦
        ofTestFunctionₗ_mem_sobolevZeroCapSet fun x hx ↦ hΨ_ge k x (hφ x hx))
  have hcont : Continuous fun w : W1p m Ω p ↦
      w - W1p.posPartAbove (mu := m) (Omega := Ω) hp_top zero_le_one w :=
    continuous_id.sub (W1p.continuous_posPartAbove (mu := m) (Omega := Ω) hp_top zero_le_one)
  have hpre : IsClosed ((fun w : W1p m Ω p ↦
      w - W1p.posPartAbove (mu := m) (Omega := Ω) hp_top zero_le_one w) ⁻¹'
      sobolevZeroCapSet m Ω p K) :=
    (isClosed_sobolevZeroCapSet K).preimage hcont
  exact closure_minimal hgen hpre hv

/-- Adding a nonnegative scalar multiple of a nonnegative `η ∈ W^{1,p}_0(Ω, m)` preserves
`sobolevZeroCapSet m Ω p K` (`1 ≤ p < ∞`). -/
theorem add_smul_mem_sobolevZeroCapSet (hp_top : p ≠ ∞) {K : Set E} {u : W1p m Ω p}
    (hu : u ∈ sobolevZeroCapSet m Ω p K) {η : W1p0 m Ω p}
    (hη : ∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value (η : W1p m Ω p) x) {t : ℝ} (ht : 0 ≤ t) :
    u + t • (η : W1p m Ω p) ∈ sobolevZeroCapSet m Ω p K := by
  have hη_pos : W1p.posPart hp_top (η : W1p m Ω p) = (η : W1p m Ω p) :=
    W1p.ext_value <| Lp.ext <| by
      filter_upwards [W1p.value_posPart hp_top (η : W1p m Ω p) ▸
          Lp.coeFn_posPart (W1p.value (η : W1p m Ω p)), hη] with x hpos hx
      rw [hpos, max_eq_left hx]
  have hfix_test : ∀ ψ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ ψ x) →
      u + t • W1p.ofTestFunctionₗ m Ω p ψ ∈ sobolevZeroCapSet m Ω p K := fun ψ hψ ↦ by
    obtain ⟨useq, huseq_mem, huseq_lim⟩ := mem_closure_iff_seq_limit.mp hu
    choose φseq hφseq_ge hφseq_eq using huseq_mem
    have hlim : Tendsto (fun n ↦ useq n + t • W1p.ofTestFunctionₗ m Ω p ψ) atTop
        (𝓝 (u + t • W1p.ofTestFunctionₗ m Ω p ψ)) :=
      huseq_lim.add tendsto_const_nhds
    refine (isClosed_sobolevZeroCapSet K).mem_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    rw [← hφseq_eq n, ← map_smul, ← map_add]
    exact ofTestFunctionₗ_mem_sobolevZeroCapSet fun x hx ↦ by
      change 1 ≤ φseq n x + t * ψ x
      nlinarith [hφseq_ge n x hx, hψ x]
  have hfix_pos : ∀ ψ : 𝓓(Ω, ℝ),
      u + t • W1p.posPart hp_top (W1p.ofTestFunctionₗ m Ω p ψ) ∈
        sobolevZeroCapSet m Ω p K := fun ψ ↦ by
    obtain ⟨Φ, hΦ_nn, -, hΦ_lim⟩ := exists_smooth_posPart_test_approx (m := m) hp_top ψ
    have hlim : Tendsto (fun k ↦ u + t • W1p.ofTestFunctionₗ m Ω p (Φ k)) atTop
        (𝓝 (u + t • W1p.posPart hp_top (W1p.ofTestFunctionₗ m Ω p ψ))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.smul hΦ_lim)
    exact (isClosed_sobolevZeroCapSet K).mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ hfix_test (Φ k) (hΦ_nn k))
  have hη_mem : (η : W1p m Ω p) ∈
      closure (Set.range (W1p.ofTestFunctionₗ m Ω p : 𝓓(Ω, ℝ) → W1p m Ω p)) := by
    rw [← TauCeti.coe_w1p0Submodule, SetLike.mem_coe]
    exact η.2
  obtain ⟨wseq, hwseq_mem, hwseq_lim⟩ := mem_closure_iff_seq_limit.mp hη_mem
  choose ψseq hψseq_eq using hwseq_mem
  have hwpos_lim : Tendsto (fun n ↦ W1p.posPart hp_top (wseq n)) atTop
      (𝓝 (W1p.posPart hp_top (η : W1p m Ω p))) :=
    ((W1p.continuous_posPart (mu := m) (Omega := Ω) hp_top).continuousAt.tendsto).comp hwseq_lim
  have hlim : Tendsto (fun n ↦ u + t • W1p.posPart hp_top (wseq n)) atTop
      (𝓝 (u + t • (η : W1p m Ω p))) := by
    rw [← hη_pos]
    exact tendsto_const_nhds.add (tendsto_const_nhds.smul hwpos_lim)
  exact (isClosed_sobolevZeroCapSet K).mem_of_tendsto hlim
    (Eventually.of_forall fun n ↦ (hψseq_eq n) ▸ hfix_pos (ψseq n))

/-- Upper bound on `sobolevZeroCapacity` from any competitor `v ∈ sobolevZeroCapSet m Ω p K`. -/
theorem sobolevZeroCapacity_le_lintegral (hp_top : p ≠ ∞) {K : Set E} {v : W1p m Ω p}
    (hv : v ∈ sobolevZeroCapSet m Ω p K) :
    sobolevZeroCapacity m Ω p hp_top K ≤ ∫⁻ x in Ω, ‖W1p.gradient v x‖ₑ ^ p.toReal ∂m :=
  sInf_le ⟨v, hv, rfl⟩

/-- Lower-bound characterization for `sobolevZeroCapacity m Ω p hp_top K`: `c` lies below
`sobolevZeroCapacity m Ω p hp_top K` iff `c` bounds the `L^p` gradient lintegral of every competitor
`v ∈ sobolevZeroCapSet m Ω p K`. -/
theorem le_sobolevZeroCapacity_iff (hp_top : p ≠ ∞) {K : Set E} {c : ℝ≥0∞} :
    c ≤ sobolevZeroCapacity m Ω p hp_top K ↔
      ∀ v ∈ sobolevZeroCapSet m Ω p K, c ≤ ∫⁻ x in Ω, ‖W1p.gradient v x‖ₑ ^ p.toReal ∂m := by
  rw [sobolevZeroCapacity_def, sInf_image, le_iInf_iff]; simp

/-- For `p ≠ ∞`, `sobolevZeroCapacity m Ω p hp_top ∅ = 0`. -/
@[simp] theorem sobolevZeroCapacity_empty (hp_top : p ≠ ∞) :
    sobolevZeroCapacity m Ω p hp_top (∅ : Set E) = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have h0_mem : (0 : W1p m Ω p) ∈ sobolevZeroCapSet m Ω p (∅ : Set E) := by
    rw [show (0 : W1p m Ω p) = W1p.ofTestFunctionₗ m Ω p 0 from (map_zero _).symm]
    exact ofTestFunctionₗ_mem_sobolevZeroCapSet fun _ hx ↦ False.elim hx
  refine nonpos_iff_eq_zero.mp ((sobolevZeroCapacity_le_lintegral hp_top h0_mem).trans ?_)
  rw [show W1p.gradient (0 : W1p m Ω p) = 0 by rw [← W1p.gradientL_apply, map_zero]]
  have hae : (fun x ↦ ‖(0 : Lp E p (m.restrict Ω)) x‖ₑ ^ p.toReal) =ᵐ[m.restrict Ω]
      fun _ ↦ (0 : ℝ≥0∞) :=
    (Lp.coeFn_zero E p (m.restrict Ω)).mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx ⊢; rw [hx, eNorm_zero, ENNReal.zero_rpow_of_pos hp_pos]
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- Monotonicity of `sobolevZeroCapacity` in `K₁ ⊆ K₂`. -/
@[gcongr] theorem sobolevZeroCapacity_mono (hp_top : p ≠ ∞) {K₁ K₂ : Set E} (hK : K₁ ⊆ K₂) :
    sobolevZeroCapacity m Ω p hp_top K₁ ≤ sobolevZeroCapacity m Ω p hp_top K₂ :=
  (le_sobolevZeroCapacity_iff hp_top).mpr fun _ hv ↦
    sobolevZeroCapacity_le_lintegral hp_top (sobolevZeroCapSet_anti hK hv)

private lemma pLaplacePairing_restrictL_ofTestFunctionₗ {U : Opens E} (hU : U ≤ Ω)
    (u : W1p m Ω p) (χ : 𝓓(U, ℝ)) :
    pLaplacePairing (W1p.restrictL hU u) (W1p.ofTestFunctionₗ m U p χ) =
      pLaplacePairing u (W1p.ofTestFunctionₗ m Ω p (χ.extendDomain hU)) := by
  rw [pLaplacePairing_def, pLaplacePairing_def]
  set f : E → ℝ := fun x ↦ ⟪pLaplaceVec p.toReal (W1p.gradient u x), ∇ (χ : E → ℝ) x⟫_ℝ
  have hgχU : ⇑(W1p.gradient (W1p.ofTestFunctionₗ m U p χ)) =ᵐ[m.restrict U] ∇ (χ : E → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae (mu := m) (Omega := U) p χ
  have hgχΩ : ⇑(W1p.gradient (W1p.ofTestFunctionₗ m Ω p (χ.extendDomain hU))) =ᵐ[m.restrict Ω]
      ∇ ((χ.extendDomain hU : 𝓓(Ω, ℝ)) : E → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae (mu := m) (Omega := Ω) p (χ.extendDomain hU)
  have h1 : ∫ x, ⟪pLaplaceVec p.toReal (W1p.gradient (W1p.restrictL hU u) x),
      W1p.gradient (W1p.ofTestFunctionₗ m U p χ) x⟫_ℝ ∂m.restrict U = ∫ x in U, f x ∂m :=
    integral_congr_ae ((W1p.gradient_restrictL_ae hU u).and hgχU |>.mono fun _ ⟨hgu, hgχ⟩ ↦ by
      dsimp only [f]; rw [hgu, hgχ])
  have h2 : ∫ x, ⟪pLaplaceVec p.toReal (W1p.gradient u x),
      W1p.gradient (W1p.ofTestFunctionₗ m Ω p (χ.extendDomain hU)) x⟫_ℝ ∂m.restrict Ω =
      ∫ x in Ω, f x ∂m :=
    integral_congr_ae (hgχΩ.mono fun _ hgχ ↦ by
      dsimp only [f]; rw [hgχ, TestFunction.coe_extendDomain])
  rw [h1, h2]
  have hsupp : Function.support f ⊆ U := fun x hx ↦ by
    rw [Function.mem_support] at hx
    refine by_contra fun hxU ↦ hx ?_
    have hg0 : ∇ (χ : E → ℝ) x = 0 := by
      rw [_root_.gradient, fderiv_of_notMem_tsupport ℝ fun h ↦ hxU (χ.tsupport_subset h), map_zero]
    dsimp only [f]; rw [hg0, inner_zero_right]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hxU ↦ Function.notMem_support.mp
      fun hs ↦ hxU (hsupp hs),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hxΩ ↦ Function.notMem_support.mp
      fun hs ↦ hxΩ (hU (hsupp hs))]

/-- **Non-contact Euler–Lagrange equation (`A_p(u, φ) = 0`)** for a homogeneous `p`-obstacle
solution `u` (`1 < p < ∞`) whenever `u ± δ φ ≥ ψ` `m`-almost everywhere on `Ω` for some `δ > 0`. -/
theorem pLaplacePairing_eq_zero_of_isWeakPObstacleSol_zero (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {ψ : E → ℝ} {g u : W1p m Ω p} (hu : IsWeakPObstacleSol ψ g 0 u)
    (φ : W1p0 m Ω p) {δ : ℝ} (hδ : 0 < δ)
    (hplus : ∀ᵐ x ∂m.restrict Ω, ψ x ≤ W1p.value u x + δ * W1p.value (φ : W1p m Ω p) x)
    (hminus : ∀ᵐ x ∂m.restrict Ω, ψ x ≤ W1p.value u x - δ * W1p.value (φ : W1p m Ω p) x) :
    pLaplacePairing u (φ : W1p m Ω p) = 0 := by
  let v_plus := u + δ • (φ : W1p m Ω p)
  let v_minus := u - δ • (φ : W1p m Ω p)
  have hv_plus : v_plus ∈ obstacleAdmissibleSet m Ω p ψ g :=
    mem_obstacleAdmissibleSet_iff.mpr
      ⟨(show v_plus - g = (u - g) + δ • (φ : W1p m Ω p) by dsimp [v_plus]; abel) ▸
        Submodule.add_mem _ hu.sub_mem (Submodule.smul_mem _ δ φ.2), by
        filter_upwards [W1p.value_add_ae u (δ • (φ : W1p m Ω p)),
          W1p.value_smul_ae δ (φ : W1p m Ω p), hplus] with x hadd hsmul hle
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]; exact hle⟩
  have hv_minus : v_minus ∈ obstacleAdmissibleSet m Ω p ψ g :=
    mem_obstacleAdmissibleSet_iff.mpr
      ⟨(show v_minus - g = (u - g) - δ • (φ : W1p m Ω p) by dsimp [v_minus]; abel) ▸
        Submodule.sub_mem _ hu.sub_mem (Submodule.smul_mem _ δ φ.2), by
        filter_upwards [W1p.value_sub_ae u (δ • (φ : W1p m Ω p)),
          W1p.value_smul_ae δ (φ : W1p m Ω p), hminus] with x hsub hsmul hle
        rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]; exact hle⟩
  have h1 := (isWeakPObstacleSol_zero_iff.mp hu).2 v_plus hv_plus
  have h2 := (isWeakPObstacleSol_zero_iff.mp hu).2 v_minus hv_minus
  rw [show v_plus - u = δ • (φ : W1p m Ω p) by dsimp [v_plus]; abel,
    pLaplacePairing_smul_right hp1 hp_top] at h1
  rw [show v_minus - u = -(δ • (φ : W1p m Ω p)) by dsimp [v_minus]; abel,
    pLaplacePairing_neg_right, pLaplacePairing_smul_right hp1 hp_top] at h2
  nlinarith

/-- **Continuation-set weak `p`-harmonicity.** If `u` solves the homogeneous `p`-obstacle problem
on `Ω` (`1 < p < ∞`), `u_rep` and `ψ` are continuous on an open subset `U ≤ Ω` with
`W1p.value u = u_rep` `m`-a.e. on `U` and `ψ(x) < u_rep(x)` on `U`, then `W1p.restrictL hU u`
is weakly `p`-harmonic on `U`. -/
theorem isWeakPHarmonic_restrictL_of_isWeakPObstacleSol_zero (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {ψ : E → ℝ} {g u : W1p m Ω p} (hu : IsWeakPObstacleSol ψ g 0 u)
    {U : Opens E} (hU : U ≤ Ω) {u_rep : E → ℝ}
    (hu_cont : ContinuousOn u_rep U) (hψ_cont : ContinuousOn ψ U)
    (hu_rep : ∀ᵐ x ∂m.restrict U, W1p.value u x = u_rep x)
    (hstrict : ∀ x ∈ U, ψ x < u_rep x) :
    TauCeti.PDE.IsWeakPHarmonic (W1p.restrictL hU u) := by
  rw [TauCeti.PDE.isWeakPHarmonic_iff]
  let L := pLaplacePairingL hp1 hp_top (W1p.restrictL hU u)
  have hclosed : IsClosed {w : W1p m U p | L w = 0} := isClosed_singleton.preimage L.continuous
  have htest : ∀ χ : 𝓓(U, ℝ), W1p.ofTestFunctionₗ m U p χ ∈ {w : W1p m U p | L w = 0} := fun χ ↦ by
    rw [mem_ofPred_eq]
    change pLaplacePairingL hp1 hp_top (W1p.restrictL hU u) (W1p.ofTestFunctionₗ m U p χ) = 0
    rw [pLaplacePairingL_apply, pLaplacePairing_restrictL_ofTestFunctionₗ hU u χ]
    set S := tsupport (χ : E → ℝ)
    rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
    · have hχ0 : W1p.ofTestFunctionₗ m Ω p (χ.extendDomain hU) = 0 := W1p.ext_value <| Lp.ext <| by
        have hv0 : W1p.value (0 : W1p m Ω p) = 0 := by rw [← W1p.valueL_apply, map_zero]
        rw [hv0]
        filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p)
            (χ.extendDomain hU), Lp.coeFn_zero ℝ p (m.restrict Ω)] with x h1 h2
        rw [h1, h2, Pi.zero_apply, TestFunction.extendDomain_apply]
        exact image_eq_zero_of_notMem_tsupport (by simp [S, hS_empty])
      rw [hχ0, pLaplacePairing_zero_right]
    · obtain ⟨x₀, hx₀S, hx₀_min⟩ := χ.hasCompactSupport.exists_isMinOn hS_ne
        ((hu_cont.sub hψ_cont).mono χ.tsupport_subset)
      set m₀ := u_rep x₀ - ψ x₀
      have hm₀_pos : 0 < m₀ := sub_pos.mpr (hstrict x₀ (χ.tsupport_subset hx₀S))
      obtain ⟨M, hχ_bdd⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.continuous
      set M₁ := max M 1
      have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      set δ := m₀ / M₁
      have hδ_pos : 0 < δ := div_pos hm₀_pos hM₁_pos
      let φ : W1p0 m Ω p := ⟨W1p.ofTestFunctionₗ m Ω p (χ.extendDomain hU),
        W1p.ofTestFunctionₗ_mem_w1p0Submodule (χ.extendDomain hU)⟩
      have hu_rep_Ω : ∀ᵐ x ∂m.restrict Ω, x ∈ (U : Set E) → W1p.value u x = u_rep x :=
        ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).mp hu_rep)
      have hdom : ∀ᵐ x ∂m.restrict Ω,
          ψ x ≤ W1p.value u x - δ * |W1p.value (φ : W1p m Ω p) x| := by
        filter_upwards [hu.obstacle_le_ae, hu_rep_Ω,
          W1p.value_ofTestFunctionₗ_ae (mu := m) (Omega := Ω) (p := p) (χ.extendDomain hU)]
          with x hψu hx_rep hφx
        change ψ x ≤ W1p.value u x - δ * |W1p.value (W1p.ofTestFunctionₗ m Ω p
          (χ.extendDomain hU)) x|
        rw [hφx, TestFunction.extendDomain_apply]
        by_cases hxS : x ∈ S
        · have hgap : m₀ ≤ u_rep x - ψ x := isMinOn_iff.mp hx₀_min x hxS
          have hχ_le : |χ x| ≤ M₁ := (Real.norm_eq_abs (χ x) ▸ hχ_bdd x).trans (le_max_left M 1)
          have hδχ : δ * |χ x| ≤ m₀ := by
            dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ hM₁_pos]
            exact mul_le_mul_of_nonneg_left hχ_le hm₀_pos.le
          rw [hx_rep (χ.tsupport_subset hxS)]; linarith
        · rw [image_eq_zero_of_notMem_tsupport hxS, abs_zero, mul_zero, sub_zero]; exact hψu
      exact pLaplacePairing_eq_zero_of_isWeakPObstacleSol_zero hp1 hp_top hu φ hδ_pos
        (hdom.mono fun x hx ↦ by
          linarith [mul_le_mul_of_nonneg_left (neg_abs_le (W1p.value (φ : W1p m Ω p) x)) hδ_pos.le])
        (hdom.mono fun x hx ↦ by
          linarith [mul_le_mul_of_nonneg_left (le_abs_self (W1p.value (φ : W1p m Ω p) x))
            hδ_pos.le])
  intro φ
  have hmem := w1p0Submodule_subset_of_isClosed hclosed htest φ.2
  rw [mem_ofPred_eq, show L (φ : W1p m U p) = pLaplacePairing (W1p.restrictL hU u) (φ : W1p m U p)
    from pLaplacePairingL_apply hp1 hp_top _ _] at hmem
  exact hmem

/-- **Coincidence of `sobolevZeroCapacity` and `MeasureTheory.relSobolevCapacity`** for
`1 ≤ p < ∞` on every set `K : Set E`. -/
theorem sobolevZeroCapacity_eq_relSobolevCapacity (hp_top : p ≠ ∞) (K : Set E) :
    sobolevZeroCapacity m Ω p hp_top K = MeasureTheory.relSobolevCapacity m p.toReal K Ω := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  refine le_antisymm ?_ ?_
  · rw [MeasureTheory.le_relSobolevCapacity_iff]
    intro φ hφ
    set u := W1p.ofTestFunctionₗ m Ω p φ
    have hu_mem : u ∈ sobolevZeroCapSet m Ω p K := ofTestFunctionₗ_mem_sobolevZeroCapSet hφ
    have hgφ : ⇑(W1p.gradient u) =ᵐ[m.restrict Ω] ∇ (φ : E → ℝ) := by
      dsimp only [u]; rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae (mu := m) (Omega := Ω) p φ
    exact (sobolevZeroCapacity_le_lintegral hp_top hu_mem).trans_eq <|
      lintegral_congr_ae (hgφ.mono fun _ hx ↦ by dsimp only; rw [hx])
  · rw [le_sobolevZeroCapacity_iff]
    intro v hv
    rw [lintegral_enorm_gradient_rpow_eq_ofReal_norm_rpow hp_top v]
    let F : W1p m Ω p → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (‖W1p.gradientL w‖ ^ p.toReal)
    have hF_cont : Continuous F :=
      ENNReal.continuous_ofReal.comp
        (((continuous_norm.comp W1p.gradientL.continuous).rpow_const
          (fun _ ↦ Or.inr hp_pos.le)))
    have hclosed : IsClosed
        {w : W1p m Ω p | MeasureTheory.relSobolevCapacity m p.toReal K Ω ≤ F w} :=
      isClosed_Ici.preimage hF_cont
    have hgen : ((fun φ : 𝓓(Ω, ℝ) ↦ W1p.ofTestFunctionₗ m Ω p φ) ''
        {φ : 𝓓(Ω, ℝ) | ∀ x ∈ K, 1 ≤ φ x}) ⊆
        {w : W1p m Ω p | MeasureTheory.relSobolevCapacity m p.toReal K Ω ≤ F w} := by
      rintro _ ⟨φ, hφ, rfl⟩
      rw [mem_ofPred_eq]
      change MeasureTheory.relSobolevCapacity m p.toReal K Ω ≤
        ENNReal.ofReal (‖W1p.gradientL (W1p.ofTestFunctionₗ m Ω p φ)‖ ^ p.toReal)
      rw [W1p.gradientL_apply,
        ← lintegral_enorm_gradient_rpow_eq_ofReal_norm_rpow hp_top (W1p.ofTestFunctionₗ m Ω p φ)]
      have hgφ : ⇑(W1p.gradient (W1p.ofTestFunctionₗ m Ω p φ)) =ᵐ[m.restrict Ω] ∇ (φ : E → ℝ) := by
        rw [W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae (mu := m) (Omega := Ω) p φ
      have hlin : ∫⁻ x in Ω, ‖W1p.gradient (W1p.ofTestFunctionₗ m Ω p φ) x‖ₑ ^ p.toReal ∂m =
          ∫⁻ x in Ω, ‖∇ (φ : E → ℝ) x‖ₑ ^ p.toReal ∂m :=
        lintegral_congr_ae (hgφ.mono fun _ hx ↦ congrArg (fun v ↦ ‖v‖ₑ ^ p.toReal) hx)
      rw [hlin]
      exact MeasureTheory.relSobolevCapacity_le_lintegral m p.toReal hφ
    simpa only [mem_ofPred_eq, F, W1p.gradientL_apply] using closure_minimal hgen hclosed hv

/-- **Upper comparison between `sobolevZeroCapacity` and `MeasureTheory.relSobolevCapacity`**
for `1 ≤ p < ∞`. -/
theorem sobolevZeroCapacity_le_relSobolevCapacity (hp_top : p ≠ ∞) (K : Set E) :
    sobolevZeroCapacity m Ω p hp_top K ≤ MeasureTheory.relSobolevCapacity m p.toReal K Ω :=
  (sobolevZeroCapacity_eq_relSobolevCapacity hp_top K).le

/-- Smooth-bump nonemptiness of `sobolevZeroCapSet` whenever `K ⊆ closedBall c r` and
`closedBall c R ⊆ Ω` (`0 < r < R`). -/
theorem nonempty_sobolevZeroCapSet_of_subset_closedBall {K : Set E} {c : E} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hK : K ⊆ closedBall c r) (hball : closedBall c R ⊆ Ω) :
    (sobolevZeroCapSet m Ω p K).Nonempty := by
  let χ : ContDiffBump c := ⟨r, R, hr, hrR⟩
  let φ : 𝓓(Ω, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_eq ▸ hball⟩
  exact ⟨W1p.ofTestFunctionₗ m Ω p φ,
    ofTestFunctionₗ_mem_sobolevZeroCapSet fun _ hxK ↦ (χ.one_of_mem_closedBall (hK hxK)).ge⟩

private lemma norm_gradient_sub_posPart_rpow_add (hp_top : p ≠ ∞) (w : W1p m Ω p) :
    ‖W1p.gradient (w - W1p.posPart hp_top w)‖ ^ p.toReal +
      ‖W1p.gradient (W1p.posPart hp_top w)‖ ^ p.toReal =
      ‖W1p.gradient w‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  set w_pos := W1p.posPart hp_top w
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient (w - w_pos)),
    ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient w_pos),
    ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient w),
    ← integral_add ((Lp.memLp (W1p.gradient (w - w_pos))).integrable_norm_rpow hp0 hp_top)
      ((Lp.memLp (W1p.gradient w_pos)).integrable_norm_rpow hp0 hp_top)]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_sub w w_pos ▸ Lp.coeFn_sub (W1p.gradient w) (W1p.gradient w_pos),
    W1p.gradient_posPart_ae hp_top w] with x hsub hpos
  dsimp only [Pi.add_apply, w_pos] at hsub ⊢
  rw [hsub, Pi.sub_apply, hpos]
  by_cases hx : 0 < W1p.value w x
  · rw [indicator_of_mem hx, sub_self, norm_zero, Real.zero_rpow hp_pos.ne', zero_add]
  · rw [indicator_of_notMem hx, sub_zero, norm_zero, Real.zero_rpow hp_pos.ne', add_zero]

private lemma norm_gradient_sub_minOne_rpow_add (hp_top : p ≠ ∞) (w : W1p m Ω p) :
    ‖W1p.gradient (W1p.posPartAbove hp_top zero_le_one w)‖ ^ p.toReal +
      ‖W1p.gradient (w - W1p.posPartAbove hp_top zero_le_one w)‖ ^ p.toReal =
      ‖W1p.gradient w‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  set w_above := W1p.posPartAbove hp_top zero_le_one w
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient w_above),
    ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient (w - w_above)),
    ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient w),
    ← integral_add ((Lp.memLp (W1p.gradient w_above)).integrable_norm_rpow hp0 hp_top)
      ((Lp.memLp (W1p.gradient (w - w_above))).integrable_norm_rpow hp0 hp_top)]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_sub w w_above ▸ Lp.coeFn_sub (W1p.gradient w) (W1p.gradient w_above),
    W1p.gradient_posPartAbove_ae hp_top zero_le_one w] with x hsub hpa
  dsimp only [Pi.add_apply, w_above] at hsub ⊢
  rw [hsub, Pi.sub_apply, hpa]
  by_cases hx : 1 < W1p.value w x
  · rw [indicator_of_mem hx, sub_self, norm_zero, Real.zero_rpow hp_pos.ne', add_zero]
  · rw [indicator_of_notMem hx, sub_zero, norm_zero, Real.zero_rpow hp_pos.ne', zero_add]

/-- **Variational inequality equivalence** for minimizers on `sobolevZeroCapSet m Ω p K`
(`1 < p < ∞`). -/
theorem isMinOn_sobolevZeroCapSet_iff_pLaplacePairing_nonneg (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {K : Set E} {u : W1p m Ω p} :
    (u ∈ sobolevZeroCapSet m Ω p K ∧
      IsMinOn (fun v : W1p m Ω p ↦ ‖W1p.gradient v‖ ^ p.toReal) (sobolevZeroCapSet m Ω p K) u) ↔
    (u ∈ sobolevZeroCapSet m Ω p K ∧
      ∀ v ∈ sobolevZeroCapSet m Ω p K, 0 ≤ pLaplacePairing u (v - u)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  refine ⟨fun ⟨hu_mem, hu_min⟩ ↦ ⟨hu_mem, fun v hv ↦ ?_⟩,
    fun ⟨hu_mem, hu_vi⟩ ↦ ⟨hu_mem, isMinOn_iff.mpr fun v hv ↦ ?_⟩⟩
  · let h : ℝ → ℝ := fun t ↦ pDirichletEnergy (u + t • (v - u))
    have hd : HasDerivAt h (pLaplacePairing u (v - u)) 0 :=
      hasDerivAt_pDirichletEnergy_line hp1 hp_top u (v - u)
    have hmin_t : ∀ t ∈ Icc (0 : ℝ) 1, h 0 ≤ h t := fun t ht ↦ by
      have hconv_mem : u + t • (v - u) ∈ sobolevZeroCapSet m Ω p K := by
        have heq : u + t • (v - u) = (1 - t) • u + t • v := by
          rw [smul_sub, sub_smul, one_smul]; abel
        rw [heq]
        exact (convex_sobolevZeroCapSet K) hu_mem hv (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hle := isMinOn_iff.mp hu_min _ hconv_mem
      dsimp only [h]
      simpa only [zero_smul, add_zero, pDirichletEnergy_def] using
        div_le_div_of_nonneg_right hle hp_pos.le
    have hslope_nonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (t - 0)⁻¹ • (h t - h 0) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      simp only [sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hmin_t t ⟨ht.1.le, ht.2.le⟩))
    exact ge_of_tendsto hd.tendsto_slope_zero_right
      (by simpa [slope_def_module] using hslope_nonneg)
  · have hsub := pDirichletEnergy_add_pLaplacePairing_sub_le hp1 hp_top u v
    have hle : pDirichletEnergy u ≤ pDirichletEnergy v := by linarith [hu_vi v hv]
    simpa only [pDirichletEnergy_def, div_le_div_iff_of_pos_right hp_pos] using hle

/-- **Existence and uniqueness of the capacitary equilibrium potential** on `sobolevZeroCapSet`
under `SupportsPPoincare` (`1 < p < ∞`) whenever `sobolevZeroCapSet m Ω p K` is nonempty. -/
theorem existsUnique_capacitaryEquilibriumPotential (hp1 : 1 < p) (hp_top : p ≠ ∞) {C_P : ℝ}
    (hP : SupportsPPoincare m Ω p C_P) {K : Set E}
    (hK_ne : (sobolevZeroCapSet m Ω p K).Nonempty) :
    ∃! u_K : W1p m Ω p,
      u_K ∈ sobolevZeroCapSet m Ω p K ∧
      IsMinOn (fun v : W1p m Ω p ↦ ‖W1p.gradient v‖ ^ p.toReal)
        (sobolevZeroCapSet m Ω p K) u_K := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let S := sobolevZeroCapSet m Ω p K
  have hS_closed : IsClosed S := isClosed_sobolevZeroCapSet K
  have hS_conv : Convex ℝ S := convex_sobolevZeroCapSet K
  have hS_weak : TauCeti.IsWeakSeqClosed S := isWeakSeqClosed_sobolevZeroCapSet K
  have hS_sub : S ⊆ {v : W1p m Ω p | v - 0 ∈ w1p0Submodule m Ω p} := fun v hv ↦ by
    simpa only [mem_ofPred_eq, sub_zero] using mem_w1p0Submodule_of_mem_sobolevZeroCapSet hv
  have hJ_weak : TauCeti.IsWeakSeqLowerSemicontinuousOn
      (fun v : W1p m Ω p ↦ (pDirichletAction 0 0 v : EReal)) S :=
    (convexOn_pDirichletAction hp_top 0 0 hS_conv hS_sub).isWeakSeqLowerSemicontinuousOn_coe
      hS_closed (continuousOn_pDirichletAction hp_top 0 0 hS_sub).lowerSemicontinuousOn
  have hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p m Ω p)) := by
    have : UniformConvexSpace (Sobolev1JetLp m Ω p) :=
      MeasureTheory.Lp.uniformConvexSpace hp1 hp_top
    have : UniformConvexSpace (W1p m Ω p) := Submodule.uniformConvexSpace _
    exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
      (𝕜 := ℝ) (E := W1p m Ω p)
  obtain ⟨u_K, hu_mem, hmin_ereal, -⟩ :=
    TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn (E := W1p m Ω p)
      hsurj hK_ne hS_weak hJ_weak
      (Or.inr (isNormCoerciveOn_pDirichletAction_of_subset_affine hp1 hp_top hP 0 0 hS_sub))
  have hu_min : IsMinOn (fun v : W1p m Ω p ↦ ‖W1p.gradient v‖ ^ p.toReal) S u_K :=
    isMinOn_iff.mpr fun v hv ↦ by
      have hact := EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hmin_ereal v hv)
      rw [pDirichletAction_of_mem (hS_sub hu_mem), pDirichletAction_of_mem (hS_sub hv),
        zero_apply, zero_apply, sub_zero, sub_zero, pDirichletEnergy_def, pDirichletEnergy_def,
        div_le_div_iff_of_pos_right hp_pos] at hact
      exact hact
  refine ⟨u_K, ⟨hu_mem, hu_min⟩, fun w ⟨hw_mem, hw_min⟩ ↦ ?_⟩
  have hu_vi := ((isMinOn_sobolevZeroCapSet_iff_pLaplacePairing_nonneg hp1 hp_top).mp
    ⟨hu_mem, hu_min⟩).2 w hw_mem
  have hw_vi := ((isMinOn_sobolevZeroCapSet_iff_pLaplacePairing_nonneg hp1 hp_top).mp
    ⟨hw_mem, hw_min⟩).2 u_K hu_mem
  rw [show u_K - w = -(w - u_K) by abel, pLaplacePairing_neg_right] at hw_vi
  have hmono : pLaplacePairing w (w - u_K) - pLaplacePairing u_K (w - u_K) = 0 :=
    le_antisymm (by linarith) (pLaplacePairing_sub_nonneg hp1 hp_top w u_K)
  have hgrad_eq : W1p.gradient w = W1p.gradient u_K :=
    (pLaplacePairing_sub_eq_zero_iff hp1 hp_top).mp hmono
  have hgrad_sub : W1p.gradient (w - u_K) = 0 := by
    rw [W1p.gradient_sub, hgrad_eq, sub_self]
  have hmem0 : w - u_K ∈ w1p0Submodule m Ω p :=
    Submodule.sub_mem _ (mem_w1p0Submodule_of_mem_sobolevZeroCapSet hw_mem)
      (mem_w1p0Submodule_of_mem_sobolevZeroCapSet hu_mem)
  exact sub_eq_zero.mp (hP.eq_zero_of_gradient_eq_zero hmem0 hgrad_sub)

/-- Equivalence between minimizing `v ↦ ‖W1p.gradient v‖ ^ p.toReal` over
`sobolevZeroCapSet m Ω p K` and attaining `sobolevZeroCapacity m Ω p hp_top K`. -/
theorem isMinOn_sobolevZeroCapSet_iff_lintegral_eq (hp_top : p ≠ ∞) {K : Set E}
    {u : W1p m Ω p} (hu : u ∈ sobolevZeroCapSet m Ω p K) :
    IsMinOn (fun v : W1p m Ω p ↦ ‖W1p.gradient v‖ ^ p.toReal) (sobolevZeroCapSet m Ω p K) u ↔
      (∫⁻ x in Ω, ‖W1p.gradient u x‖ₑ ^ p.toReal ∂m) = sobolevZeroCapacity m Ω p hp_top K := by
  refine ⟨fun hmin ↦ le_antisymm ?_ (sobolevZeroCapacity_le_lintegral hp_top hu),
    fun hlint ↦ isMinOn_iff.mpr fun v hv ↦ ?_⟩
  · rw [lintegral_enorm_gradient_rpow_eq_ofReal_norm_rpow hp_top u, le_sobolevZeroCapacity_iff]
    intro v hv
    rw [lintegral_enorm_gradient_rpow_eq_ofReal_norm_rpow hp_top v]
    exact ENNReal.ofReal_le_ofReal (isMinOn_iff.mp hmin v hv)
  · refine (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (norm_nonneg _) _)).mp ?_
    rw [← lintegral_enorm_gradient_rpow_eq_ofReal_norm_rpow hp_top u, hlint,
      ← lintegral_enorm_gradient_rpow_eq_ofReal_norm_rpow hp_top v]
    exact sobolevZeroCapacity_le_lintegral hp_top hv

/-- **Energy identities** for any minimizer `u_K ∈ sobolevZeroCapSet m Ω p K` (`1 < p < ∞`):
`ENNReal.ofReal (pLaplacePairing u_K u_K) = sobolevZeroCapacity m Ω p hp_top K` and
`ENNReal.ofReal (∫ x, ‖∇ u_K x‖^p dm) = sobolevZeroCapacity m Ω p hp_top K`. -/
theorem pLaplacePairing_self_eq_sobolevZeroCapacity_of_isMinOn (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {K : Set E} {u_K : W1p m Ω p} (hu_mem : u_K ∈ sobolevZeroCapSet m Ω p K)
    (hu_min : IsMinOn (fun v : W1p m Ω p ↦ ‖W1p.gradient v‖ ^ p.toReal)
      (sobolevZeroCapSet m Ω p K) u_K) :
    ENNReal.ofReal (pLaplacePairing u_K u_K) = sobolevZeroCapacity m Ω p hp_top K ∧
    ENNReal.ofReal (∫ x, ‖W1p.gradient u_K x‖ ^ p.toReal ∂m.restrict Ω) =
      sobolevZeroCapacity m Ω p hp_top K := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hlint := (isMinOn_sobolevZeroCapSet_iff_lintegral_eq hp_top hu_mem).mp hu_min
  rw [lintegral_enorm_gradient_rpow_eq_ofReal_norm_rpow hp_top u_K] at hlint
  refine ⟨?_, ?_⟩
  · rw [pLaplacePairing_self hp1 hp_top, hlint]
  · rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (W1p.gradient u_K), hlint]

/-- **`[0, 1]`-truncation bounds** for any minimizer `u_K ∈ sobolevZeroCapSet m Ω p K` under
`SupportsPPoincare` (`1 ≤ p < ∞`): `0 ≤ u_K ≤ 1` `m`-almost everywhere on `Ω`. -/
theorem ae_nonneg_and_le_one_of_isMinOn_sobolevZeroCapSet (hp_top : p ≠ ∞)
    {C_P : ℝ} (hP : SupportsPPoincare m Ω p C_P) {K : Set E} {u_K : W1p m Ω p}
    (hu_mem : u_K ∈ sobolevZeroCapSet m Ω p K)
    (hu_min : IsMinOn (fun v : W1p m Ω p ↦ ‖W1p.gradient v‖ ^ p.toReal)
      (sobolevZeroCapSet m Ω p K) u_K) :
    ∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value u_K x ∧ W1p.value u_K x ≤ 1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  set u_pos := W1p.posPart hp_top u_K
  have hpos_mem : u_pos ∈ sobolevZeroCapSet m Ω p K :=
    posPart_mem_sobolevZeroCapSet hp_top hu_mem
  have hle_pos : ‖W1p.gradient u_K‖ ^ p.toReal ≤ ‖W1p.gradient u_pos‖ ^ p.toReal :=
    isMinOn_iff.mp hu_min u_pos hpos_mem
  have hsub0 : ‖W1p.gradient (u_K - u_pos)‖ ^ p.toReal = 0 := by
    have hnn : 0 ≤ ‖W1p.gradient (u_K - u_pos)‖ ^ p.toReal :=
      Real.rpow_nonneg (norm_nonneg _) _
    linarith [norm_gradient_sub_posPart_rpow_add hp_top u_K]
  have hg0 : W1p.gradient (u_K - u_pos) = 0 :=
    norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne').mp hsub0)
  have hmem0 : u_K - u_pos ∈ w1p0Submodule m Ω p :=
    Submodule.sub_mem _ (mem_w1p0Submodule_of_mem_sobolevZeroCapSet hu_mem)
      (mem_w1p0Submodule_of_mem_sobolevZeroCapSet hpos_mem)
  have hu_eq_pos : u_K = u_pos := sub_eq_zero.mp (hP.eq_zero_of_gradient_eq_zero hmem0 hg0)
  have hu_nonneg : ∀ᵐ x ∂m.restrict Ω, 0 ≤ W1p.value u_K x := by
    rw [hu_eq_pos]
    exact value_posPart_nonneg_ae hp_top u_K
  set u_above := W1p.posPartAbove hp_top zero_le_one u_K
  set v₁ := u_K - u_above
  have hv₁_mem : v₁ ∈ sobolevZeroCapSet m Ω p K :=
    sub_posPartAbove_one_mem_sobolevZeroCapSet hp_top hu_mem
  have hle_v₁ : ‖W1p.gradient u_K‖ ^ p.toReal ≤ ‖W1p.gradient v₁‖ ^ p.toReal :=
    isMinOn_iff.mp hu_min v₁ hv₁_mem
  have habove0 : ‖W1p.gradient u_above‖ ^ p.toReal = 0 := by
    have hnn : 0 ≤ ‖W1p.gradient u_above‖ ^ p.toReal := Real.rpow_nonneg (norm_nonneg _) _
    linarith [norm_gradient_sub_minOne_rpow_add hp_top u_K]
  have hga0 : W1p.gradient u_above = 0 :=
    norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne').mp habove0)
  have hmema : u_above ∈ w1p0Submodule m Ω p :=
    W1p.posPartAbove_mem_w1p0Submodule hp_top zero_le_one
      (mem_w1p0Submodule_of_mem_sobolevZeroCapSet hu_mem)
  have hu_above_zero : u_above = 0 := hP.eq_zero_of_gradient_eq_zero hmema hga0
  have hu_le_one : ∀ᵐ x ∂m.restrict Ω, W1p.value u_K x ≤ 1 := by
    have hval_zero : W1p.value u_above = 0 := by rw [hu_above_zero, ← W1p.valueL_apply, map_zero]
    filter_upwards [W1p.value_posPartAbove_ae hp_top zero_le_one u_K,
      hval_zero ▸ Lp.coeFn_zero ℝ p (m.restrict Ω)] with x hpa h0
    have hmax : max (W1p.value u_K x - 1) 0 = 0 := hpa.symm.trans h0
    linarith [le_max_left (W1p.value u_K x - 1) 0]
  filter_upwards [hu_nonneg, hu_le_one] with x h0 h1
  exact ⟨h0, h1⟩

/-- Any minimizer `u_K ∈ sobolevZeroCapSet m Ω p K` under `SupportsPPoincare` (`1 ≤ p < ∞`)
satisfies `W1p.value u_K x = 1` for `m`-almost every `x ∈ K ∩ Ω`. -/
theorem ae_eq_one_on_of_isMinOn_sobolevZeroCapSet (hp_top : p ≠ ∞)
    {C_P : ℝ} (hP : SupportsPPoincare m Ω p C_P) {K : Set E} {u_K : W1p m Ω p}
    (hu_mem : u_K ∈ sobolevZeroCapSet m Ω p K)
    (hu_min : IsMinOn (fun v : W1p m Ω p ↦ ‖W1p.gradient v‖ ^ p.toReal)
      (sobolevZeroCapSet m Ω p K) u_K) :
    ∀ᵐ x ∂m.restrict Ω, x ∈ K → W1p.value u_K x = 1 := by
  filter_upwards [ae_one_le_of_mem_sobolevZeroCapSet hu_mem,
    ae_nonneg_and_le_one_of_isMinOn_sobolevZeroCapSet hp_top hP hu_mem hu_min]
    with x hge ⟨_, hle⟩ hxK
  exact le_antisymm hle (hge hxK)

/-- **Weak `p`-supersolution property** for any minimizer `u_K ∈ sobolevZeroCapSet m Ω p K`
(`1 < p < ∞`). -/
theorem isWeakPSupersolution_of_isMinOn_sobolevZeroCapSet (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {K : Set E} {u_K : W1p m Ω p} (hu_mem : u_K ∈ sobolevZeroCapSet m Ω p K)
    (hu_min : IsMinOn (fun v : W1p m Ω p ↦ ‖W1p.gradient v‖ ^ p.toReal)
      (sobolevZeroCapSet m Ω p K) u_K) :
    TauCeti.PDE.IsWeakPSupersolution u_K := by
  rw [TauCeti.PDE.isWeakPSupersolution_iff]
  intro φ hφ
  have hv_mem : u_K + (φ : W1p m Ω p) ∈ sobolevZeroCapSet m Ω p K := by
    simpa only [one_smul] using add_smul_mem_sobolevZeroCapSet hp_top hu_mem hφ zero_le_one
  have hvi := ((isMinOn_sobolevZeroCapSet_iff_pLaplacePairing_nonneg hp1 hp_top).mp
    ⟨hu_mem, hu_min⟩).2 (u_K + (φ : W1p m Ω p)) hv_mem
  simpa only [add_sub_cancel_left] using hvi

/-- **Off-`K` weak `p`-harmonicity**: if `u_K ∈ sobolevZeroCapSet m Ω p K` minimizes the
`L^p`-gradient energy (`1 < p < ∞`), then on every open subset `U ≤ Ω` disjoint from `K`,
`W1p.restrictL hU u_K` is weakly `p`-harmonic on `U`. -/
theorem isWeakPHarmonic_restrictL_of_isMinOn_sobolevZeroCapSet (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {K : Set E} {u_K : W1p m Ω p} (hu_mem : u_K ∈ sobolevZeroCapSet m Ω p K)
    (hu_min : IsMinOn (fun v : W1p m Ω p ↦ ‖W1p.gradient v‖ ^ p.toReal)
      (sobolevZeroCapSet m Ω p K) u_K)
    {U : Opens E} (hU : U ≤ Ω) (hdisj : Disjoint (U : Set E) K) :
    TauCeti.PDE.IsWeakPHarmonic (W1p.restrictL hU u_K) := by
  rw [TauCeti.PDE.isWeakPHarmonic_iff]
  let L := pLaplacePairingL hp1 hp_top (W1p.restrictL hU u_K)
  have hclosed : IsClosed {w : W1p m U p | L w = 0} := isClosed_singleton.preimage L.continuous
  have htest : ∀ χ : 𝓓(U, ℝ), W1p.ofTestFunctionₗ m U p χ ∈ {w : W1p m U p | L w = 0} := fun χ ↦ by
    rw [mem_ofPred_eq]
    change pLaplacePairingL hp1 hp_top (W1p.restrictL hU u_K) (W1p.ofTestFunctionₗ m U p χ) = 0
    rw [pLaplacePairingL_apply, pLaplacePairing_restrictL_ofTestFunctionₗ hU u_K χ]
    set ψ := W1p.ofTestFunctionₗ m Ω p (χ.extendDomain hU)
    have hshift : ∀ t : ℝ, u_K + t • ψ ∈ sobolevZeroCapSet m Ω p K := fun t ↦ by
      have hgen : ((fun φ : 𝓓(Ω, ℝ) ↦ W1p.ofTestFunctionₗ m Ω p φ) ''
          {φ : 𝓓(Ω, ℝ) | ∀ x ∈ K, 1 ≤ φ x}) ⊆
          (fun w : W1p m Ω p ↦ w + t • ψ) ⁻¹' sobolevZeroCapSet m Ω p K := by
        rintro _ ⟨φ, hφ, rfl⟩
        change W1p.ofTestFunctionₗ m Ω p φ + t • ψ ∈ sobolevZeroCapSet m Ω p K
        dsimp only [ψ]
        rw [← map_smul, ← map_add]
        refine ofTestFunctionₗ_mem_sobolevZeroCapSet fun x hxK ↦ ?_
        have hxU : x ∉ (U : Set E) := hdisj.notMem_of_mem_right hxK
        have hχ0 : (χ.extendDomain hU : 𝓓(Ω, ℝ)) x = 0 := by
          rw [TestFunction.extendDomain_apply]
          exact image_eq_zero_of_notMem_tsupport fun hts ↦ hxU (χ.tsupport_subset hts)
        change 1 ≤ φ x + t * (χ.extendDomain hU : 𝓓(Ω, ℝ)) x
        rw [hχ0, mul_zero, add_zero]; exact hφ x hxK
      have hpre : IsClosed ((fun w : W1p m Ω p ↦ w + t • ψ) ⁻¹' sobolevZeroCapSet m Ω p K) :=
        (isClosed_sobolevZeroCapSet K).preimage (continuous_id.add continuous_const)
      exact closure_minimal hgen hpre hu_mem
    have hvi1 := ((isMinOn_sobolevZeroCapSet_iff_pLaplacePairing_nonneg hp1 hp_top).mp
      ⟨hu_mem, hu_min⟩).2 (u_K + ψ) (by simpa using hshift 1)
    have hvi2 := ((isMinOn_sobolevZeroCapSet_iff_pLaplacePairing_nonneg hp1 hp_top).mp
      ⟨hu_mem, hu_min⟩).2 (u_K + (-1 : ℝ) • ψ) (hshift (-1))
    rw [add_sub_cancel_left] at hvi1
    rw [add_sub_cancel_left, show (-1 : ℝ) • ψ = -ψ by rw [neg_one_smul],
      pLaplacePairing_neg_right] at hvi2
    linarith
  intro φ
  have hmem := w1p0Submodule_subset_of_isClosed hclosed htest φ.2
  rw [mem_ofPred_eq, show L (φ : W1p m U p) = pLaplacePairing (W1p.restrictL hU u_K) (φ : W1p m U p)
    from pLaplacePairingL_apply hp1 hp_top _ _] at hmem
  exact hmem

end ContinuationAndCapacity

section Witnesses

/- Domain-authentic positive and negative witnesses on `TauCeti.PDE.unitBallR2`
(`Metric.ball 0 1 ⊆ ℝ²`) at `p = 2` for `sobolevZeroCapacity`, `IsWeakPSupersolution`,
off-`K` `IsWeakPHarmonic`, and non-`IsWeakPHarmonic`, together with an `m`-null compact
singleton `{0} ⊂ ball 0 1 ⊆ ℝ¹` at `p = 2` having strictly positive finite `sobolevZeroCapacity`
and nontrivial equilibrium potential. -/
private example :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 (1 / 2)
    let hp_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    (0 < sobolevZeroCapacity volume TauCeti.PDE.unitBallR2 2 hp_top K ∧
      sobolevZeroCapacity volume TauCeti.PDE.unitBallR2 2 hp_top K < ⊤) ∧
    (∃ u_K : W1p volume TauCeti.PDE.unitBallR2 2,
      u_K ∈ sobolevZeroCapSet volume TauCeti.PDE.unitBallR2 2 K ∧
      TauCeti.PDE.IsWeakPSupersolution u_K ∧
      ¬ TauCeti.PDE.IsWeakPHarmonic u_K ∧
      TauCeti.PDE.IsWeakPHarmonic
        (W1p.restrictL (Omega := TauCeti.PDE.unitBallR2)
          (U := ⟨ball 0 1 \ closedBall 0 (1 / 2), isOpen_ball.sdiff isClosed_closedBall⟩)
          (fun _ hx ↦ by
            change _ ∈ (TauCeti.PDE.unitBallR2 : Set (EuclideanSpace ℝ (Fin 2)))
            rw [TauCeti.PDE.coe_unitBallR2]; exact hx.1) u_K)) := by
  intro K hp_top
  have hP : SupportsPPoincare volume TauCeti.PDE.unitBallR2 2 2 := by
    simpa using supportsPPoincare_of_subset_ball (Ω := TauCeti.PDE.unitBallR2) (p := 2)
      (c := (0 : EuclideanSpace ℝ (Fin 2))) (R := 1) zero_le_one
      (by rw [TauCeti.PDE.coe_unitBallR2])
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hball_sub : closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4) ⊆
      TauCeti.PDE.unitBallR2 := by
    rw [TauCeti.PDE.coe_unitBallR2]; exact closedBall_subset_ball (by norm_num)
  have hK_ne : (sobolevZeroCapSet volume TauCeti.PDE.unitBallR2 2 K).Nonempty :=
    nonempty_sobolevZeroCapSet_of_subset_closedBall (r := 1 / 2) (R := 3 / 4)
      (by norm_num) (by norm_num) subset_rfl hball_sub
  obtain ⟨u_K, ⟨hu_mem, hu_min⟩, -⟩ :=
    existsUnique_capacitaryEquilibriumPotential hp1 hp_top hP hK_ne
  have hu_on_K := ae_eq_one_on_of_isMinOn_sobolevZeroCapSet hp_top hP hu_mem hu_min
  have hu_super := isWeakPSupersolution_of_isMinOn_sobolevZeroCapSet hp1 hp_top hu_mem hu_min
  have hpair_cap := (pLaplacePairing_self_eq_sobolevZeroCapacity_of_isMinOn hp1 hp_top
    hu_mem hu_min).1
  have hu_ne_zero : u_K ≠ 0 := fun h0 ↦ by
    have hval0 : W1p.value u_K = 0 := by rw [h0, ← W1p.valueL_apply, map_zero]
    have hsub_Ω : ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆ TauCeti.PDE.unitBallR2 := by
      rw [TauCeti.PDE.coe_unitBallR2]; exact ball_subset_ball (by norm_num)
    have h10_ae : ∀ᵐ _x ∂volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)),
        (1 : ℝ) = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ω hu_on_K,
        ae_restrict_of_ae_restrict_of_subset hsub_Ω (hval0 ▸ Lp.coeFn_zero ℝ 2 _),
        ae_restrict_mem measurableSet_ball] with x hx1 hx0 hxb
      exact (hx1 (ball_subset_closedBall hxb)).symm.trans hx0
    have : (ae (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)))).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp (measure_ball_pos volume 0 (by norm_num)).ne')
    obtain ⟨_, h10⟩ := h10_ae.exists; norm_num at h10
  have hgrad_ne_zero : W1p.gradient u_K ≠ 0 :=
    fun hg0 ↦ hu_ne_zero (hP.eq_zero_of_gradient_eq_zero
      (mem_w1p0Submodule_of_mem_sobolevZeroCapSet hu_mem) hg0)
  have hpair_pos : 0 < pLaplacePairing u_K u_K := by
    rw [pLaplacePairing_self hp1 hp_top]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hgrad_ne_zero) _
  have hcap_pos : 0 < sobolevZeroCapacity volume TauCeti.PDE.unitBallR2 2 hp_top K := by
    rw [← hpair_cap]; exact ENNReal.ofReal_pos.mpr hpair_pos
  have hcap_lt_top : sobolevZeroCapacity volume TauCeti.PDE.unitBallR2 2 hp_top K < ⊤ :=
    (sobolevZeroCapacity_le_relSobolevCapacity hp_top K).trans_lt <| by
      have hto2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      rw [hto2]
      exact MeasureTheory.relSobolevCapacity_closedBall_lt_top volume
        (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 3 / 4) hball_sub
  have hnot_harm : ¬ TauCeti.PDE.IsWeakPHarmonic u_K := fun hharm ↦
    hpair_pos.ne' <| TauCeti.PDE.isWeakPHarmonic_iff.mp hharm
      ⟨u_K, mem_w1p0Submodule_of_mem_sobolevZeroCapSet hu_mem⟩
  let U : Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨ball 0 1 \ closedBall 0 (1 / 2), isOpen_ball.sdiff isClosed_closedBall⟩
  have hU_sub : U ≤ TauCeti.PDE.unitBallR2 := fun _ hx ↦ by
    change _ ∈ (TauCeti.PDE.unitBallR2 : Set (EuclideanSpace ℝ (Fin 2)))
    rw [TauCeti.PDE.coe_unitBallR2]; exact hx.1
  have hU_disj : Disjoint (U : Set (EuclideanSpace ℝ (Fin 2))) K :=
    Set.disjoint_left.mpr fun _ hxU ↦ hxU.2
  have hU_harm := isWeakPHarmonic_restrictL_of_isMinOn_sobolevZeroCapSet hp1 hp_top
    hu_mem hu_min hU_sub hU_disj
  exact ⟨⟨hcap_pos, hcap_lt_top⟩, ⟨u_K, hu_mem, hu_super, hnot_harm, hU_harm⟩⟩

private example :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball 0 1, isOpen_ball⟩
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let hp_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    0 < sobolevZeroCapacity volume Ω 2 hp_top K ∧
      sobolevZeroCapacity volume Ω 2 hp_top K < ⊤ := by
  intro Ω K hp_top
  have hball_sub : closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ⊆ Ω :=
    closedBall_subset_ball (by norm_num)
  have hcap_lt_top : sobolevZeroCapacity volume Ω 2 hp_top K < ⊤ :=
    (sobolevZeroCapacity_mono hp_top (K₁ := K) (K₂ := closedBall 0 (1 / 4))
      fun x hx ↦ by rw [hx]; exact mem_closedBall_self (by norm_num)).trans_lt <|
      (sobolevZeroCapacity_le_relSobolevCapacity hp_top _).trans_lt <| by
        have hto2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
        rw [hto2]
        exact MeasureTheory.relSobolevCapacity_closedBall_lt_top volume
          (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1 / 2) hball_sub
  have hcap_pos : 1 ≤ sobolevZeroCapacity volume Ω 2 hp_top K := by
    rw [sobolevZeroCapacity_eq_relSobolevCapacity hp_top K,
      show (2 : ℝ≥0∞).toReal = 2 by norm_num, MeasureTheory.le_relSobolevCapacity_iff]
    intro φ hφ
    have hφ0 : 1 ≤ φ 0 := hφ 0 rfl
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by
      simp [e, PiLp.norm_single]
    have he_notMem : e ∉ (Ω : Set (EuclideanSpace ℝ (Fin 1))) := by
      simp [Ω, he_norm]
    have hφe : φ e = 0 := φ.zero_on_compl he_notMem
    let g : ℝ → ℝ := fun t ↦ φ (t • e)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (t • e), e⟫_ℝ) t :=
      fun t ↦ by
        have hline : HasDerivAt (fun s : ℝ ↦ s • e) e t := by
          simpa using (hasDerivAt_id t).smul_const e
        have hcd : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (t • e) :=
          φ.contDiff.differentiable (by simp) _
        have hcomp := hcd.hasFDerivAt.comp_hasDerivAt t hline
        refine hcomp.congr_deriv ?_
        rw [← _root_.inner_gradient_left]
    have hg_cont : Continuous fun t : ℝ ↦ ⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (t • e), e⟫_ℝ :=
      ((φ.contDiff.continuous_gradient (by simp)).comp
        (continuous_id.smul continuous_const)).inner continuous_const
    have hftc : ∫ t in (0 : ℝ)..1, ⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (t • e), e⟫_ℝ =
        g 1 - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
        (hg_cont.intervalIntegrable 0 1)
    have hint1 : 1 ≤ ∫ t in (0 : ℝ)..1, ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (t • e)‖ := by
      have hsub : 1 ≤ |∫ t in (0 : ℝ)..1, ⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (t • e), e⟫_ℝ| := by
        rw [hftc]; dsimp only [g]; rw [one_smul, zero_smul, hφe, zero_sub, abs_neg,
          abs_of_nonneg (by linarith)]
        exact hφ0
      refine hsub.trans ?_
      have hnorm : |∫ t in (0 : ℝ)..1, ⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (t • e), e⟫_ℝ| ≤
          ∫ t in (0 : ℝ)..1, |⟪∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (t • e), e⟫_ℝ| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
      refine hnorm.trans (intervalIntegral.integral_mono_on zero_le_one
        (hg_cont.abs.intervalIntegrable 0 1) ?_ fun t _ ↦ ?_)
      · exact ((φ.contDiff.continuous_gradient (by simp)).comp
          (continuous_id.smul continuous_const)).norm.intervalIntegrable 0 1
      · exact (abs_real_inner_le_norm _ _).trans_eq (by rw [he_norm, mul_one])
    have hint2 : 1 ≤ ∫ t in (0 : ℝ)..1, ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (t • e)‖ ^ 2 := by
      let a : ℝ → ℝ := fun t ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (t • e)‖
      have ha_cont : Continuous a :=
        ((φ.contDiff.continuous_gradient (by simp)).comp
          (continuous_id.smul continuous_const)).norm
      have hsq_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (a t - 1) ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
      have hadd := intervalIntegral.integral_add (μ := volume)
        (f := fun t ↦ a t ^ 2 - 2 * a t) (g := fun _ ↦ (1 : ℝ))
        ((ha_cont.pow 2).intervalIntegrable 0 1 |>.sub
          ((continuous_const.mul ha_cont).intervalIntegrable 0 1))
        intervalIntegrable_const
      have hsub := intervalIntegral.integral_sub (μ := volume)
        (f := fun t ↦ a t ^ 2) (g := fun t ↦ 2 * a t)
        ((ha_cont.pow 2).intervalIntegrable 0 1)
        ((continuous_const.mul ha_cont).intervalIntegrable 0 1)
      have hcmul :=
        intervalIntegral.integral_const_mul (μ := volume) (2 : ℝ) a (a := 0) (b := 1)
      have hexp : ∫ t in (0 : ℝ)..1, (a t - 1) ^ 2 =
          (∫ t in (0 : ℝ)..1, a t ^ 2) - 2 * (∫ t in (0 : ℝ)..1, a t) + 1 := by
        have h1 : (fun t ↦ (a t - 1) ^ 2) = fun t ↦ (a t ^ 2 - 2 * a t) + 1 := by
          ext t; ring
        rw [h1, hadd, hsub, hcmul]
        simp
      linarith
    let ψ : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
    have hmp : MeasurePreserving ψ volume volume :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
        (PiLp.volume_preserving_ofLp (Fin 1))
    have hψ_symm : ∀ t : ℝ, ψ.symm t = t • e := fun t ↦ by
      ext i
      rw [Fin.eq_zero i]
      simp [ψ, e]
    have hsub_Ω : ψ.symm '' Ioo (0 : ℝ) 1 ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 1))) := by
      rintro _ ⟨t, ht, rfl⟩
      change ψ.symm t ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) 1
      rw [hψ_symm, mem_ball_zero_iff, norm_smul, he_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2
    have hgrad_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ ^ 2) volume :=
      ((continuous_pow 2).comp
        ((φ.contDiff.continuous_gradient (by simp)).norm)).integrable_of_hasCompactSupport
        ((φ.hasCompactSupport.gradient).norm.comp_left (g := fun x : ℝ ↦ x ^ 2) (by norm_num))
    have himg := hmp.symm.setIntegral_preimage_emb ψ.symm.measurableEmbedding
      (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ ^ 2) (ψ.symm '' Ioo (0 : ℝ) 1)
    rw [ψ.symm.injective.preimage_image] at himg
    have hIoo_eq : ∫ t in (0 : ℝ)..1, ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (t • e)‖ ^ 2 =
        ∫ x in ψ.symm '' Ioo (0 : ℝ) 1, ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ ^ 2 ∂volume := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← himg]
      exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by simp [hψ_symm]
    have hset_le : ∫ t in (0 : ℝ)..1, ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (t • e)‖ ^ 2 ≤
        ∫ x in Ω, ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ ^ 2 ∂volume := by
      rw [hIoo_eq]
      exact setIntegral_mono_set hgrad_int.integrableOn
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hsub_Ω)
    have hle_lint :
        ENNReal.ofReal (∫ x in Ω, ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ ^ 2 ∂volume) ≤
        ∫⁻ x in Ω, ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume := by
      have hcongr : ∫⁻ x in Ω, ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume =
          ∫⁻ x in Ω, ENNReal.ofReal (‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ ^ 2) ∂volume :=
        lintegral_congr fun x ↦ by
          rw [← Real.rpow_two,
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ofReal_norm]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hgrad_int.integrableOn
        (Eventually.of_forall fun _ ↦ by positivity)]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (∫ x in Ω, ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ ^ 2 ∂volume) :=
          ENNReal.ofReal_le_ofReal (hint2.trans hset_le)
      _ ≤ ∫⁻ x in Ω, ‖∇ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume := hle_lint
  exact ⟨lt_of_lt_of_le zero_lt_one hcap_pos, hcap_lt_top⟩

end Witnesses

end PaperLib.PDE

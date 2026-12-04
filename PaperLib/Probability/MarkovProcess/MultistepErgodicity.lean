module

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Kernel.Composition.Power

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Moments.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Multi-Step Foster–Lyapunov Ergodicity, Chernoff Tails, and Exponential Jump Minorization

This module develops discrete-time Hairer–Mattingly geometric ergodicity for multi-step minorized
Markov kernels, pairs exponential Foster–Lyapunov drift with Chernoff tail bounds, and establishes
Lebesgue lower bounds for affine pushforwards of compound Poisson and exponential jump laws:

1. **Multi-step drift and geometric ergodicity**: iterating `∫ V ∂(κ x) ≤ γ * V x + K` over `m`
   steps (`ProbabilityTheory.integrable_pow_and_drift_of_step_drift`) combined with `m`-step
   small-set Doeblin minorization (`1 ≤ m`) on `{x | V x ≤ R}` (`R > 2 * K / (1 - γ)`) yields
   existence, uniqueness, invariant moment bound, and geometric convergence in `tvDist` and against
   `(1 + V)`-bounded observables
   (`ProbabilityTheory.existsUnique_invariant_geometric_ergodic_of_pow_drift_minorization`).
2. **Chernoff exponential and subgaussian tails**: exponential moment bounds yield exponential
   and subgaussian tail bounds (`ProbabilityTheory.chernoff_exp_tail_of_integrable_exp`,
   `ProbabilityTheory.chernoff_subgaussian_tail_of_integrable_exp_sq`), and exponential
   Foster–Lyapunov drift yields stationary exponential tail decay
   (`ProbabilityTheory.integrable_exp_and_tail_of_exp_drift`).
3. **Compound Poisson and affine exponential minorization**: isolating the single-jump term
   minorizes `compoundPoissonMeasure r μ` by `r * exp (-r) • μ`
   (`ProbabilityTheory.compoundPoissonMeasure_ge_smul`,
   `ProbabilityTheory.compoundPoissonMeasure_ge_smul_expMeasure`), and affine images of
   `expMeasure γ` uniformly minorize Lebesgue measure on subintervals
   (`ProbabilityTheory.expMeasure_affine_minorizes_volume_Icc`).
4. **Non-degenerate witnesses**: positive and negative witnesses on `ℝ` and `Bool` for `2`-step vs
   `1`-step minorization, non-convergence without minorization, and compound Poisson Lebesgue
   minorization.

All results are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.integrable_pow_and_drift_of_step_drift`
* `ProbabilityTheory.existsUnique_invariant_geometric_ergodic_of_pow_drift_minorization`
* `ProbabilityTheory.chernoff_exp_tail_of_integrable_exp`,
  `ProbabilityTheory.integrable_exp_and_tail_of_exp_drift`,
  `ProbabilityTheory.chernoff_subgaussian_tail_of_integrable_exp_sq`
* `ProbabilityTheory.compoundPoissonMeasure_ge_smul`,
  `ProbabilityTheory.compoundPoissonMeasure_ge_smul_expMeasure`,
  `ProbabilityTheory.expMeasure_affine_minorizes_volume_Icc`
* `ProbabilityTheory.exists_isSmallSetDoeblinMinorized_sq_not_one_step_real`,
  `ProbabilityTheory.exists_flip_kernel_drift_not_geometric_ergodic_bool`,
  `ProbabilityTheory.exists_compoundPoisson_expMeasure_affine_minorization_real`
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Multi-Step Foster–Lyapunov Drift and Geometric Ergodicity -/

section MultistepErgodicity

variable {S : Type*} [MeasurableSpace S]

private lemma integrable_comp_of_drift {κ : Kernel S S}
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {γ K : ℝ}
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    {μ : Measure S} [IsFiniteMeasure μ] (hVμ : Integrable V μ) :
    Integrable V (κ ∘ₘ μ) := by
  refine (Measure.integrable_comp_iff hV.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun x ↦ (hdrift x).1, ?_⟩
  have hsm : AEStronglyMeasurable (fun x ↦ ∫ y, ‖V y‖ ∂κ x) μ :=
    hV.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable
  have hdom : Integrable (fun x ↦ γ * V x + K) μ := (hVμ.const_mul γ).add (integrable_const K)
  refine hdom.mono' hsm (ae_of_all _ fun x ↦ ?_)
  have hnorm_eq : (∫ y, ‖V y‖ ∂κ x) = ∫ y, V y ∂κ x :=
    integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hV0 y)])
  rw [Real.norm_eq_abs, hnorm_eq, abs_of_nonneg (integral_nonneg hV0)]
  exact (hdrift x).2

private lemma integral_comp_measure {κ : Kernel S S}
    {μ : Measure S} {f : S → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ z, f z ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  have hcomp : κ ∘ₘ μ = (κ ∘ₖ Kernel.const Unit μ) () := Measure.comp_eq_comp_const_apply
  rw [hcomp] at hf ⊢
  simpa only [Kernel.const_apply] using Kernel.integral_comp hf

private lemma integrable_integral_of_integrable_comp {κ : Kernel S S}
    {μ : Measure S} {f : S → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    Integrable (fun x ↦ ∫ y, f y ∂κ x) μ := by
  have hcomp : Integrable f ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply]
  simpa only [Kernel.const_apply] using hcomp.integral_comp

/-- **Multi-step Foster–Lyapunov geometric drift**: iterating a one-step drift inequality
`∫ V ∂(κ x) ≤ γ * V x + K` (`0 ≤ γ < 1`, `0 ≤ K`) for `m` steps preserves `V`-integrability and
yields the exact geometric-sum drift bound `γ ^ m * V x + K * (1 - γ ^ m) / (1 - γ)`. -/
theorem integrable_pow_and_drift_of_step_drift {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (_hK0 : 0 ≤ K)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (m : ℕ) (x : S) :
    Integrable V ((κ ^ m) x) ∧
      ∫ y, V y ∂((κ ^ m) x) ≤ γ ^ m * V x + K * (1 - γ ^ m) / (1 - γ) := by
  induction m with
  | zero =>
    have h0 : (κ ^ 0 : Kernel S S) x = Measure.dirac x := by simp [Kernel.one_def, Kernel.id_apply]
    rw [h0, pow_zero, one_mul, sub_self, mul_zero, zero_div, add_zero]
    exact ⟨integrable_dirac' hV.stronglyMeasurable (by simp),
      (integral_dirac' V x hV.stronglyMeasurable).le⟩
  | succ m ih =>
    have hstep : (κ ^ (m + 1) : Kernel S S) x = κ ∘ₘ ((κ ^ m) x) := by
      rw [pow_succ']; exact Kernel.comp_apply κ (κ ^ m) x
    rw [hstep]
    have hint : Integrable V (κ ∘ₘ ((κ ^ m) x)) := integrable_comp_of_drift hV hV0 hdrift ih.1
    refine ⟨hint, ?_⟩
    rw [integral_comp_measure hint]
    have hdom : Integrable (fun y ↦ γ * V y + K) ((κ ^ m) x) :=
      (ih.1.const_mul γ).add (integrable_const K)
    have h1 : ∫ y, ∫ z, V z ∂κ y ∂((κ ^ m) x) ≤ ∫ y, (γ * V y + K) ∂((κ ^ m) x) :=
      integral_mono (integrable_integral_of_integrable_comp hint) hdom fun y ↦ (hdrift y).2
    rw [integral_add (ih.1.const_mul γ) (integrable_const K), integral_const_mul,
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at h1
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    have h2 : γ * (γ ^ m * V x + K * (1 - γ ^ m) / (1 - γ)) + K =
        γ ^ (m + 1) * V x + K * (1 - γ ^ (m + 1)) / (1 - γ) := by
      rw [pow_succ']; field_simp [h1γ.ne']; ring
    linarith [mul_le_mul_of_nonneg_left ih.2 hγ0]

private lemma integrable_comp_pow_and_drift {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {γ K : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (x₀ : S) (n : ℕ) :
    Integrable V ((κ ^ n) x₀) ∧ ∫ y, V y ∂((κ ^ n) x₀) ≤ γ ^ n * V x₀ + K / (1 - γ) := by
  obtain ⟨hint, hle⟩ := integrable_pow_and_drift_of_step_drift hV hV0 hγ0 hγ1 hK0 hdrift n x₀
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hpow : K * (1 - γ ^ n) / (1 - γ) ≤ K / (1 - γ) :=
    div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hγ0 n]) h1γ.le
  exact ⟨hint, hle.trans (by linarith)⟩

private lemma integrable_and_integral_le_of_drift_invariant_aux
    {κ : Kernel S S} [IsMarkovKernel κ]
    {W : S → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    {γ K : ℝ} (hγ1 : γ < 1) (hK0 : 0 ≤ K)
    (hdrift : ∀ x, Integrable W (κ x) ∧ ∫ y, W y ∂(κ x) ≤ γ * W x + K)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    Integrable W π ∧ ∫ x, W x ∂π ≤ K / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let Wn : ℕ → S → ℝ := fun n x ↦ min (W x) (n : ℝ)
  let gn : ℕ → S → ℝ := fun n ↦ {x | W x ≤ (n : ℝ)}.indicator W
  have hbdd_int : ∀ (f : S → ℝ) (n : ℕ) (μ : Measure S) [IsFiniteMeasure μ],
      Measurable f → (∀ x, 0 ≤ f x ∧ f x ≤ n) → Integrable f μ := fun f n μ _ hm hb ↦
    (integrable_const (n : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2)
  have hWn_int : ∀ (n : ℕ) (μ : Measure S) [IsFiniteMeasure μ], Integrable (Wn n) μ :=
    fun n μ _ ↦ hbdd_int (Wn n) n μ (hW.min measurable_const) fun x ↦
      ⟨le_min (hW0 x) (Nat.cast_nonneg n), min_le_right _ _⟩
  have hgn_int : ∀ n : ℕ, Integrable (gn n) π := fun n ↦
    hbdd_int (gn n) n π (hW.indicator (measurableSet_Iic.preimage hW)) fun x ↦
      ⟨Set.indicator_nonneg (fun _ _ ↦ hW0 _) x,
        Set.indicator_apply_le' (fun hx ↦ hx) (fun _ ↦ Nat.cast_nonneg n)⟩
  have hstep : ∀ n x, (1 - γ) * gn n x + ∫ y, Wn n y ∂(κ x) ≤ Wn n x + K := fun n x ↦ by
    by_cases hx : W x ≤ (n : ℝ)
    · have hid : (1 - γ) * W x + γ * W x = W x := by ring
      have hint_le := integral_mono (hWn_int n (κ x)) (hdrift x).1 fun _ ↦ min_le_left _ _
      rw [show gn n x = W x from Set.indicator_of_mem (show x ∈ {y | W y ≤ (n : ℝ)} from hx) W,
        show Wn n x = W x from min_eq_left hx]
      linarith [hint_le, (hdrift x).2, hid]
    · have hint_le : ∫ y, Wn n y ∂(κ x) ≤ (n : ℝ) :=
        (integral_mono (hWn_int n (κ x))
          (integrable_const (n : ℝ)) fun _ ↦ min_le_right _ _).trans_eq
          (by rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
            one_mul])
      rw [show gn n x = 0 from Set.indicator_of_notMem (show x ∉ {y | W y ≤ (n : ℝ)} from hx) W,
        show Wn n x = (n : ℝ) from min_eq_right (le_of_not_ge hx), mul_zero, zero_add]
      linarith
  have hgn_int_le : ∀ n : ℕ, ∫ x, gn n x ∂π ≤ K / (1 - γ) := fun n ↦ by
    have hcomp_int : Integrable (Wn n) (κ ∘ₘ π) := by rw [hπ.def]; exact hWn_int n π
    have hinner_int := integrable_integral_of_integrable_comp hcomp_int
    have hLHS : Integrable (fun x ↦ (1 - γ) * gn n x + ∫ y, Wn n y ∂(κ x)) π :=
      ((hgn_int n).const_mul (1 - γ)).add hinner_int
    have hRHS : Integrable (fun x ↦ Wn n x + K) π := (hWn_int n π).add (integrable_const K)
    have hmono := integral_mono hLHS hRHS (hstep n)
    rw [integral_add ((hgn_int n).const_mul (1 - γ)) hinner_int, integral_const_mul,
      ← integral_comp_measure hcomp_int, hπ.def, integral_add (hWn_int n π) (integrable_const K),
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one,
      one_mul] at hmono
    exact (le_div_iff₀' h1γ).mpr (by linarith)
  have hV_lint : ∫⁻ x, ENNReal.ofReal (W x) ∂π ≤ ENNReal.ofReal (K / (1 - γ)) := by
    have hsup : ∀ x, (⨆ n : ℕ, ENNReal.ofReal (gn n x)) = ENNReal.ofReal (W x) := fun x ↦ by
      refine le_antisymm (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal
        (Set.indicator_le_self' (fun _ _ ↦ hW0 _) x)) ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (W x)
      exact le_iSup_of_le n <| le_of_eq <| congrArg ENNReal.ofReal
        (Set.indicator_of_mem (show x ∈ {y | W y ≤ (n : ℝ)} from hn) W).symm
    calc ∫⁻ x, ENNReal.ofReal (W x) ∂π
        = ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (gn n x) ∂π := lintegral_congr fun x ↦ (hsup x).symm
      _ = ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (gn n x) ∂π := lintegral_iSup
          (fun _ ↦ ENNReal.measurable_ofReal.comp (hW.indicator (measurableSet_Iic.preimage hW)))
          (fun i j hij x ↦ ENNReal.ofReal_le_ofReal <| Set.indicator_le_indicator_of_subset
            (s := {y | W y ≤ (i : ℝ)}) (t := {y | W y ≤ (j : ℝ)})
            (fun _ hy ↦ show W _ ≤ (j : ℝ) from le_trans hy (Nat.cast_le.mpr hij))
            (fun _ ↦ hW0 _) x)
      _ ≤ ENNReal.ofReal (K / (1 - γ)) := iSup_le fun n ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hgn_int n)
            (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ hW0 _) x)]
          exact ENNReal.ofReal_le_ofReal (hgn_int_le n)
  have hV_lt_top : ∫⁻ x, ‖W x‖ₑ ∂π < ∞ := by
    have heq : (fun x ↦ ‖W x‖ₑ) = fun x ↦ ENNReal.ofReal (W x) :=
      funext fun x ↦ Real.eNorm_eq_ofReal (hW0 x)
    rw [heq]; exact lt_of_le_of_lt hV_lint ENNReal.ofReal_lt_top
  have hWπ : Integrable W π := ⟨hW.aestronglyMeasurable, hV_lt_top⟩
  refine ⟨hWπ, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hWπ (ae_of_all _ hW0)] at hV_lint
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg hK0 h1γ.le)).mp hV_lint

private noncomputable def wTV (W : S → ℝ) (μ ν : Measure S) : ℝ :=
  sSup {r : ℝ | ∃ h : S → ℝ, Measurable h ∧ (∀ x, |h x| ≤ W x) ∧
    r = |∫ x, h x ∂μ - ∫ x, h x ∂ν|}

private lemma wTV_nonneg (W : S → ℝ) (μ ν : Measure S) : 0 ≤ wTV W μ ν :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

private lemma abs_sub_integral_le_of_le_weight {W : S → ℝ} {μ ν : Measure S}
    (hWμ : Integrable W μ) (hWν : Integrable W ν) {h : S → ℝ} (hm : Measurable h)
    (hle : ∀ x, |h x| ≤ W x) :
    |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ ∫ x, W x ∂μ + ∫ x, W x ∂ν :=
  (abs_sub _ _).trans <| add_le_add
    (abs_integral_le_integral_abs.trans <|
      integral_mono (hWμ.mono' hm.aestronglyMeasurable (ae_of_all _ hle)).norm hWμ hle)
    (abs_integral_le_integral_abs.trans <|
      integral_mono (hWν.mono' hm.aestronglyMeasurable (ae_of_all _ hle)).norm hWν hle)

private lemma abs_integral_sub_le_wTV {W : S → ℝ} {μ ν : Measure S}
    (hWμ : Integrable W μ) (hWν : Integrable W ν) {h : S → ℝ} (hm : Measurable h)
    (hle : ∀ x, |h x| ≤ W x) : |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ wTV W μ ν :=
  le_csSup ⟨∫ x, W x ∂μ + ∫ x, W x ∂ν, fun _ ⟨_, hm', hle', hr⟩ ↦
    hr ▸ abs_sub_integral_le_of_le_weight hWμ hWν hm' hle'⟩ ⟨h, hm, hle, rfl⟩

private lemma wTV_le_add_integral {W : S → ℝ} {μ ν : Measure S}
    (hW0 : ∀ x, 0 ≤ W x) (hWμ : Integrable W μ) (hWν : Integrable W ν) :
    wTV W μ ν ≤ ∫ x, W x ∂μ + ∫ x, W x ∂ν :=
  Real.sSup_le (fun _ ⟨_, hm, hle, hr⟩ ↦ hr ▸ abs_sub_integral_le_of_le_weight hWμ hWν hm hle)
    (add_nonneg (integral_nonneg hW0) (integral_nonneg hW0))

private lemma wTV_le_iff {W : S → ℝ} {μ ν : Measure S}
    (hWμ : Integrable W μ) (hWν : Integrable W ν) {b : ℝ} (hb : 0 ≤ b) :
    wTV W μ ν ≤ b ↔
      ∀ h : S → ℝ, Measurable h → (∀ x, |h x| ≤ W x) → |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ b :=
  ⟨fun hle _ hm hW ↦ (abs_integral_sub_le_wTV hWμ hWν hm hW).trans hle,
    fun hall ↦ Real.sSup_le (fun _ ⟨h, hm, hW, hr⟩ ↦ hr ▸ hall h hm hW) hb⟩

private lemma wTV_le_inv_mul_of_mul_le {W₁ W₂ : S → ℝ} {μ ν : Measure S} {c : ℝ} (hc : 0 < c)
    (hW₁ : Integrable W₁ μ) (hW₁' : Integrable W₁ ν)
    (hW₂ : Integrable W₂ μ) (hW₂' : Integrable W₂ ν) (hle : ∀ x, c * W₁ x ≤ W₂ x) :
    wTV W₁ μ ν ≤ c⁻¹ * wTV W₂ μ ν := by
  refine (wTV_le_iff hW₁ hW₁' (mul_nonneg (inv_nonneg.mpr hc.le) (wTV_nonneg W₂ μ ν))).mpr
    fun h hm hbound ↦ ?_
  have hb := abs_integral_sub_le_wTV hW₂ hW₂' (hm.const_mul c) fun x ↦ by
    rw [abs_mul, abs_of_pos hc]; exact (mul_le_mul_of_nonneg_left (hbound x) hc.le).trans (hle x)
  rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos hc] at hb
  exact (le_inv_mul_iff₀ hc).mpr (by linarith)

private lemma wTV_eq_integral_sub_inf {W : S → ℝ} {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (hWμ : Integrable W μ) (hWν : Integrable W ν) :
    wTV W μ ν = ∫ x, W x ∂(μ - μ ⊓ ν) + ∫ x, W x ∂(ν - μ ⊓ ν) := by
  set σ : Measure S := μ ⊓ ν; set P : Measure S := μ - σ; set N : Measure S := ν - σ
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le μ inf_le_left
  have hμ_eq : σ + P = μ := add_comm σ P ▸ Measure.sub_add_cancel_of_le inf_le_left
  have hν_eq : σ + N = ν := add_comm σ N ▸ Measure.sub_add_cancel_of_le inf_le_right
  have hWσ : Integrable W σ := hWμ.mono_measure inf_le_left
  have hWP : Integrable W P := hWμ.mono_measure Measure.sub_le
  have hWN : Integrable W N := hWν.mono_measure Measure.sub_le
  refine le_antisymm ?_ ?_
  · refine (wTV_le_iff hWμ hWν
      (add_nonneg (integral_nonneg hW0) (integral_nonneg hW0))).mpr fun h hm hle ↦ ?_
    have hhσ := hWσ.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    have hhP := hWP.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    have hhN := hWN.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    rw [show ∫ x, h x ∂μ - ∫ x, h x ∂ν = ∫ x, h x ∂P - ∫ x, h x ∂N by
      rw [← hμ_eq, ← hν_eq, integral_add_measure hhσ hhP, integral_add_measure hhσ hhN]; ring]
    exact abs_sub_integral_le_of_le_weight hWP hWN hm hle
  · classical
    obtain ⟨E, hE, hPE, hNEc⟩ := mutuallySingular_sub_inf (μ := μ) (ν := ν)
    let h : S → ℝ := fun x ↦ if x ∈ E then -W x else W x
    have hm : Measurable h := Measurable.ite hE hW.neg hW
    have hle : ∀ x, |h x| ≤ W x := fun x ↦ by
      dsimp only [h]; split_ifs <;> simp [abs_of_nonneg (hW0 x)]
    have hhσ := hWσ.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    have hhP := hWP.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    have hhN := hWN.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
    have hP_eq : ∫ x, h x ∂P = ∫ x, W x ∂P := integral_congr_ae <| by
      filter_upwards [show ∀ᵐ x ∂P, x ∉ E by rw [ae_iff]; simpa using hPE] with x hx
      simp [h, hx]
    have hN_eq : ∫ x, h x ∂N = -∫ x, W x ∂N := by
      rw [← integral_neg]; refine integral_congr_ae ?_
      filter_upwards [show ∀ᵐ x ∂N, x ∈ E by rw [ae_iff]; simpa [N, Set.compl_def] using hNEc]
        with x hx
      simp [h, hx]
    have hdiff : ∫ x, h x ∂μ - ∫ x, h x ∂ν = ∫ x, W x ∂P + ∫ x, W x ∂N := by
      rw [← hμ_eq, ← hν_eq, integral_add_measure hhσ hhP, integral_add_measure hhσ hhN,
        hP_eq, hN_eq]; ring
    calc ∫ x, W x ∂P + ∫ x, W x ∂N
        = |∫ x, h x ∂μ - ∫ x, h x ∂ν| := by
          rw [hdiff, abs_of_nonneg (add_nonneg (integral_nonneg hW0) (integral_nonneg hW0))]
      _ ≤ wTV W μ ν := abs_integral_sub_le_wTV hWμ hWν hm hle

private lemma tvDist_le_wTV {W : S → ℝ} {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hW : Measurable W) (hW1 : ∀ x, 1 ≤ W x)
    (hWμ : Integrable W μ) (hWν : Integrable W ν) : tvDist μ ν ≤ wTV W μ ν := by
  have : IsFiniteMeasure (μ - μ ⊓ ν) := isFiniteMeasure_of_le μ Measure.sub_le
  have : IsFiniteMeasure (ν - μ ⊓ ν) := isFiniteMeasure_of_le ν Measure.sub_le
  have h1P : (μ - μ ⊓ ν).real univ = ∫ _, (1 : ℝ) ∂(μ - μ ⊓ ν) := by
    rw [integral_const, smul_eq_mul, mul_one]
  have h1N : (ν - μ ⊓ ν).real univ = ∫ _, (1 : ℝ) ∂(ν - μ ⊓ ν) := by
    rw [integral_const, smul_eq_mul, mul_one]
  rw [tvDist_eq_sub_inf_real_univ_add,
    wTV_eq_integral_sub_inf hW (fun x ↦ zero_le_one.trans (hW1 x)) hWμ hWν, h1P, h1N]
  exact add_le_add (integral_mono (integrable_const 1) (hWμ.mono_measure Measure.sub_le) hW1)
    (integral_mono (integrable_const 1) (hWν.mono_measure Measure.sub_le) hW1)

private lemma wTV_one_add_mul {V : S → ℝ} {μ ν : Measure S} {β : ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    (hβ : 0 ≤ β) (hVμ : Integrable V μ) (hVν : Integrable V ν) :
    wTV (fun x ↦ 1 + β * V x) μ ν = tvDist μ ν + β * wTV V μ ν := by
  have : IsFiniteMeasure (μ - μ ⊓ ν) := isFiniteMeasure_of_le μ Measure.sub_le
  have : IsFiniteMeasure (ν - μ ⊓ ν) := isFiniteMeasure_of_le ν Measure.sub_le
  rw [wTV_eq_integral_sub_inf (W := fun x ↦ 1 + β * V x)
      (measurable_const.add (hV.const_mul β)) (fun x ↦ by linarith [mul_nonneg hβ (hV0 x)])
      ((integrable_const 1).add (hVμ.const_mul β)) ((integrable_const 1).add (hVν.const_mul β)),
    wTV_eq_integral_sub_inf hV hV0 hVμ hVν, tvDist_eq_sub_inf_real_univ_add,
    integral_add (integrable_const 1) ((hVμ.mono_measure Measure.sub_le).const_mul β),
    integral_add (integrable_const 1) ((hVν.mono_measure Measure.sub_le).const_mul β),
    integral_const, integral_const, integral_const_mul, integral_const_mul,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  ring

private lemma pointwise_hairer_mattingly_contraction {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure S}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R) (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hmin : IsSmallSetDoeblinMinorized κ {x | V x ≤ R} α ν) :
    ∃ β₀ > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1,
      ∀ x y : S, wTV (fun z ↦ 1 + β₀ * V z) (κ x) (κ y) ≤
        ρ * ((1 + β₀ * V x) + (1 + β₀ * V y)) := by
  let β₀ : ℝ := α / (2 * (K + 1))
  let γbar : ℝ := γ + 2 * K / R
  let ρ : ℝ := max ((2 + β₀ * γbar * R) / (2 + β₀ * R)) (max (1 - α / 2) γ)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hRpos : 0 < R := lt_of_le_of_lt (div_nonneg (by linarith) h1γ.le) hR
  have hβpos : 0 < β₀ := div_pos hα0 (by linarith)
  have hβK : β₀ * K ≤ α / 2 := by
    have hK1 : 0 < K + 1 := by linarith
    have heq : β₀ * K = (α / 2) * (K / (K + 1)) := by dsimp [β₀]; field_simp [hK1.ne']
    rw [heq]
    have hfrac : K / (K + 1) ≤ 1 := (div_le_one hK1).mpr (by linarith)
    nlinarith
  have hγbar0 : 0 ≤ γbar := add_nonneg hγ0 (div_nonneg (by linarith) hRpos.le)
  have hγbar1 : γbar < 1 := by
    have h2K : 2 * K < R * (1 - γ) := (div_lt_iff₀ h1γ).mp hR
    have hdiv : 2 * K / R < 1 - γ := (div_lt_iff₀ hRpos).mpr (by linarith)
    linarith
  have hβR_pos : 0 < β₀ * R := mul_pos hβpos hRpos
  have hρ1_pos : 0 < (2 + β₀ * γbar * R) / (2 + β₀ * R) :=
    div_pos (by nlinarith [mul_nonneg hβR_pos.le hγbar0]) (by linarith)
  have hρ1_lt1 : (2 + β₀ * γbar * R) / (2 + β₀ * R) < 1 :=
    (div_lt_one (by linarith)).mpr (by nlinarith)
  have hρ2_lt1 : max (1 - α / 2) γ < 1 := max_lt (by linarith) hγ1
  have hρ_mem : ρ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hρ1_pos (le_max_left _ _), max_lt hρ1_lt1 hρ2_lt1⟩
  refine ⟨β₀, hβpos, ρ, hρ_mem, fun x y ↦ ?_⟩
  have hVx := (hdrift x).1
  have hVy := (hdrift y).1
  have hW_eq := wTV_one_add_mul (μ := κ x) (ν := κ y) hV hV0 hβpos.le hVx hVy
  have hV_le : wTV V (κ x) (κ y) ≤ γ * (V x + V y) + 2 * K := by
    rw [wTV_eq_integral_sub_inf hV hV0 hVx hVy]
    have h1 : ∫ z, V z ∂(κ x - κ x ⊓ κ y) ≤ ∫ z, V z ∂(κ x) :=
      integral_mono_measure Measure.sub_le (ae_of_all _ hV0) hVx
    have h2 : ∫ z, V z ∂(κ y - κ x ⊓ κ y) ≤ ∫ z, V z ∂(κ y) :=
      integral_mono_measure Measure.sub_le (ae_of_all _ hV0) hVy
    linarith [(hdrift x).2, (hdrift y).2]
  by_cases hC : V x ≤ R ∧ V y ≤ R
  · have htv : tvDist (κ x) (κ y) ≤ 2 * (1 - α) := hmin.tvDist_le hC.1 hC.2
    have hρ2_le : max (1 - α / 2) γ ≤ ρ := le_max_right _ _
    have h1a : 1 - α / 2 ≤ ρ := (le_max_left _ _).trans hρ2_le
    have hγρ : γ ≤ ρ := (le_max_right _ _).trans hρ2_le
    have hβS : 0 ≤ β₀ * (V x + V y) := mul_nonneg hβpos.le (add_nonneg (hV0 x) (hV0 y))
    rw [hW_eq]
    nlinarith
  · have hSge : R ≤ V x + V y := by
      rcases not_and_or.mp hC with hx | hy <;> linarith [hV0 x, hV0 y]
    have htv2 : tvDist (κ x) (κ y) ≤ 2 :=
      tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
    have hγS : γ * (V x + V y) + 2 * K ≤ γbar * (V x + V y) := by
      have h2K_le : 2 * K ≤ (2 * K / R) * (V x + V y) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hRpos]; nlinarith
      dsimp only [γbar]; nlinarith
    have hρ1_le : (2 + β₀ * γbar * R) / (2 + β₀ * R) ≤ ρ := le_max_left _ _
    have hden : 0 < 2 + β₀ * R := by linarith
    have hmain : 2 + β₀ * γbar * (V x + V y) ≤
        ((2 + β₀ * γbar * R) / (2 + β₀ * R)) * (2 + β₀ * (V x + V y)) := by
      have hdiff_ge : 0 ≤ 2 * β₀ * (1 - γbar) * (V x + V y - R) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hβpos.le) (by linarith)) (by linarith)
      have hprod : (2 + β₀ * γbar * (V x + V y)) * (2 + β₀ * R) ≤
          (2 + β₀ * γbar * R) * (2 + β₀ * (V x + V y)) := by nlinarith
      exact (le_div_iff₀ hden).mpr (by linarith) |>.trans_eq (div_mul_eq_mul_div _ _ _).symm
    have hW_pos : 0 ≤ (1 + β₀ * V x) + (1 + β₀ * V y) := by
      have := hV0 x; have := hV0 y; nlinarith
    rw [hW_eq]
    have hstep1 : tvDist (κ x) (κ y) + β₀ * wTV V (κ x) (κ y) ≤
        2 + β₀ * γbar * (V x + V y) := by nlinarith
    have hstep2 : ((2 + β₀ * γbar * R) / (2 + β₀ * R)) * (2 + β₀ * (V x + V y)) ≤
        ρ * ((1 + β₀ * V x) + (1 + β₀ * V y)) := by
      rw [show 2 + β₀ * (V x + V y) = (1 + β₀ * V x) + (1 + β₀ * V y) by ring]
      exact mul_le_mul_of_nonneg_right hρ1_le hW_pos
    exact hstep1.trans (hmain.trans hstep2)

private lemma wTV_comp_le_of_pointwise {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K β₀ ρ : ℝ} (hβ0 : 0 ≤ β₀) (hρ0 : 0 ≤ ρ)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hpt : ∀ x y : S, wTV (fun z ↦ 1 + β₀ * V z) (κ x) (κ y) ≤
      ρ * ((1 + β₀ * V x) + (1 + β₀ * V y)))
    {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hV1 : Integrable V μ₁) (hV2 : Integrable V μ₂) :
    wTV (fun z ↦ 1 + β₀ * V z) (μ₁.bind κ) (μ₂.bind κ) ≤
      ρ * wTV (fun z ↦ 1 + β₀ * V z) μ₁ μ₂ := by
  set W : S → ℝ := fun z ↦ 1 + β₀ * V z
  have hWm : Measurable W := measurable_const.add (hV.const_mul β₀)
  have hW0 : ∀ z, 0 ≤ W z := fun z ↦ by linarith [mul_nonneg hβ0 (hV0 z)]
  have hW1 : Integrable W μ₁ := (integrable_const 1).add (hV1.const_mul β₀)
  have hW2 : Integrable W μ₂ := (integrable_const 1).add (hV2.const_mul β₀)
  have hW1k : Integrable W (κ ∘ₘ μ₁) :=
    (integrable_const 1).add ((integrable_comp_of_drift hV hV0 hdrift hV1).const_mul β₀)
  have hW2k : Integrable W (κ ∘ₘ μ₂) :=
    (integrable_const 1).add ((integrable_comp_of_drift hV hV0 hdrift hV2).const_mul β₀)
  set σ : Measure S := μ₁ ⊓ μ₂; set P : Measure S := μ₁ - σ; set N : Measure S := μ₂ - σ
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le μ₁ inf_le_left
  have : IsFiniteMeasure P := isFiniteMeasure_of_le μ₁ Measure.sub_le
  have : IsFiniteMeasure N := isFiniteMeasure_of_le μ₂ Measure.sub_le
  have hμ₁_eq : σ + P = μ₁ := add_comm σ P ▸ Measure.sub_add_cancel_of_le inf_le_left
  have hμ₂_eq : σ + N = μ₂ := add_comm σ N ▸ Measure.sub_add_cancel_of_le inf_le_right
  have hπ : TauCeti.IsCoupling ((P univ)⁻¹ • P.prod N) P N :=
    TauCeti.isCoupling_inv_smul_prod (sub_inf_univ_eq (by simp))
  set π : Measure (S × S) := (P univ)⁻¹ • P.prod N
  have hWσk : Integrable W (κ ∘ₘ σ) := (integrable_const 1).add
    ((integrable_comp_of_drift hV hV0 hdrift (hV1.mono_measure inf_le_left)).const_mul β₀)
  have hWPk : Integrable W (κ ∘ₘ P) := (integrable_const 1).add
    ((integrable_comp_of_drift hV hV0 hdrift (hV1.mono_measure Measure.sub_le)).const_mul β₀)
  have hWNk : Integrable W (κ ∘ₘ N) := (integrable_const 1).add
    ((integrable_comp_of_drift hV hV0 hdrift (hV2.mono_measure Measure.sub_le)).const_mul β₀)
  have hWP : Integrable W P := hW1.mono_measure Measure.sub_le
  have hWN : Integrable W N := hW2.mono_measure Measure.sub_le
  refine (wTV_le_iff hW1k hW2k (mul_nonneg hρ0 (wTV_nonneg W μ₁ μ₂))).mpr fun h hm hle ↦ ?_
  have hhσk : Integrable h (κ ∘ₘ σ) := hWσk.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  have hhPk : Integrable h (κ ∘ₘ P) := hWPk.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  have hhNk : Integrable h (κ ∘ₘ N) := hWNk.mono' hm.aestronglyMeasurable (ae_of_all _ hle)
  have hdiff : ∫ z, h z ∂(κ ∘ₘ μ₁) - ∫ z, h z ∂(κ ∘ₘ μ₂) =
      (∫ x, ∫ z, h z ∂κ x ∂P) - ∫ y, ∫ z, h z ∂κ y ∂N := by
    rw [← hμ₁_eq, ← hμ₂_eq, Measure.comp_add, Measure.comp_add,
      integral_add_measure hhσk hhPk, integral_add_measure hhσk hhNk,
      integral_comp_measure hhPk, integral_comp_measure hhNk]; ring
  let g : S → ℝ := fun x ↦ ∫ z, h z ∂κ x
  have hgm : StronglyMeasurable g := hm.stronglyMeasurable.integral_kernel
  have hg1π := hπ.integrable_comp_fst (integrable_integral_of_integrable_comp hhPk)
  have hg2π := hπ.integrable_comp_snd (integrable_integral_of_integrable_comp hhNk)
  have hW1π := hπ.integrable_comp_fst hWP
  have hW2π := hπ.integrable_comp_snd hWN
  have hpt_g : ∀ p : S × S, |g p.1 - g p.2| ≤ ρ * (W p.1 + W p.2) := fun p ↦
    (abs_integral_sub_le_wTV ((integrable_const 1).add ((hdrift p.1).1.const_mul β₀))
      ((integrable_const 1).add ((hdrift p.2).1.const_mul β₀)) hm hle).trans (hpt p.1 p.2)
  rw [hdiff, ← hπ.integral_comp_fst hgm.aestronglyMeasurable,
    ← hπ.integral_comp_snd hgm.aestronglyMeasurable, ← integral_sub hg1π hg2π]
  calc |∫ p, (g p.1 - g p.2) ∂π|
      ≤ ∫ p, |g p.1 - g p.2| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ p, ρ * (W p.1 + W p.2) ∂π :=
      integral_mono (hg1π.sub hg2π).norm ((hW1π.add hW2π).const_mul ρ) hpt_g
    _ = ρ * (∫ x, W x ∂P + ∫ y, W y ∂N) := by
      rw [integral_const_mul, integral_add hW1π hW2π,
        hπ.integral_comp_fst hWm.aestronglyMeasurable,
        hπ.integral_comp_snd hWm.aestronglyMeasurable]
    _ = ρ * wTV W μ₁ μ₂ := by rw [wTV_eq_integral_sub_inf hWm hW0 hW1 hW2]

private lemma integrable_comp_pow_measure {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {γ K : ℝ}
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    {μ : Measure S} [IsFiniteMeasure μ] (hVμ : Integrable V μ) (n : ℕ) :
    Integrable V ((κ ^ n : Kernel S S) ∘ₘ μ) := by
  induction n with
  | zero => rw [pow_zero, Kernel.one_def, Measure.id_comp]; exact hVμ
  | succ k ihk =>
    rw [pow_succ']
    change Integrable V ((κ ∘ₖ (κ ^ k : Kernel S S)) ∘ₘ μ)
    rw [← Measure.comp_assoc]; exact integrable_comp_of_drift hV hV0 hdrift ihk

private lemma wTV_pow_contraction {κ : Kernel S S} [IsMarkovKernel κ]
    {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {γ K β₀ ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hstep : ∀ (μ₁ μ₂ : Measure S) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      Integrable V μ₁ → Integrable V μ₂ →
      wTV (fun x ↦ 1 + β₀ * V x) (μ₁.bind κ) (μ₂.bind κ) ≤
        ρ * wTV (fun x ↦ 1 + β₀ * V x) μ₁ μ₂)
    {μ₁ μ₂ : Measure S} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hV1 : Integrable V μ₁) (hV2 : Integrable V μ₂) (n : ℕ) :
    wTV (fun x ↦ 1 + β₀ * V x) ((κ ^ n : Kernel S S) ∘ₘ μ₁) ((κ ^ n : Kernel S S) ∘ₘ μ₂) ≤
      ρ ^ n * wTV (fun x ↦ 1 + β₀ * V x) μ₁ μ₂ := by
  induction n with
  | zero => rw [pow_zero, Kernel.one_def, Measure.id_comp, Measure.id_comp, pow_zero, one_mul]
  | succ n ih =>
    have hV1n := integrable_comp_pow_measure hV hV0 hdrift hV1 n
    have hV2n := integrable_comp_pow_measure hV hV0 hdrift hV2 n
    rw [pow_succ']
    change wTV _ ((κ ∘ₖ (κ ^ n : Kernel S S)) ∘ₘ μ₁) ((κ ∘ₖ (κ ^ n : Kernel S S)) ∘ₘ μ₂) ≤ _
    rw [← Measure.comp_assoc, ← Measure.comp_assoc, pow_succ']
    calc wTV _ (κ ∘ₘ ((κ ^ n : Kernel S S) ∘ₘ μ₁)) (κ ∘ₘ ((κ ^ n : Kernel S S) ∘ₘ μ₂))
        ≤ ρ * wTV _ ((κ ^ n : Kernel S S) ∘ₘ μ₁) ((κ ^ n : Kernel S S) ∘ₘ μ₂) :=
          hstep _ _ hV1n hV2n
      _ ≤ ρ * (ρ ^ n * wTV _ μ₁ μ₂) := mul_le_mul_of_nonneg_left ih hρ0
      _ = ρ * ρ ^ n * wTV _ μ₁ μ₂ := (mul_assoc _ _ _).symm

private lemma ofReal_lim_iUnion_of_unif {μ : ℕ → Measure S} [∀ n, IsProbabilityMeasure (μ n)]
    {L : Set S → ℝ} {C₀ ρ : ℝ} (hC0 : 0 ≤ C₀) (hρ0 : 0 ≤ ρ)
    (htend_bound : Tendsto (fun n : ℕ ↦ C₀ * ρ ^ n) atTop (𝓝 0))
    (hL_tendsto : ∀ {A : Set S}, MeasurableSet A → Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 (L A)))
    (hL_nonneg : ∀ {A : Set S}, MeasurableSet A → 0 ≤ L A)
    (hL_unif : ∀ {A : Set S}, MeasurableSet A → ∀ n : ℕ, |(μ n).real A - L A| ≤ C₀ * ρ ^ n)
    {f : ℕ → Set S} (hf : ∀ i, MeasurableSet (f i)) (hdisj : Pairwise (Disjoint on f)) :
    ENNReal.ofReal (L (⋃ i, f i)) = ∑' i, ENNReal.ofReal (L (f i)) := by
  have hfin_sum : ∀ N : ℕ, L (⋃ i ∈ Finset.range N, f i) = ∑ i ∈ Finset.range N, L (f i) := by
    intro N
    have hmeasN : MeasurableSet (⋃ i ∈ Finset.range N, f i) :=
      Finset.measurableSet_biUnion _ fun i _ ↦ hf i
    have hterm : ∀ n, (μ n).real (⋃ i ∈ Finset.range N, f i) =
        ∑ i ∈ Finset.range N, (μ n).real (f i) := fun n ↦
      measureReal_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hf i)
        (fun b _ ↦ measure_ne_top _ _)
    have hsum_t : ∀ k : ℕ, Tendsto (fun n ↦ ∑ i ∈ Finset.range k, (μ n).real (f i)) atTop
        (𝓝 (∑ i ∈ Finset.range k, L (f i))) := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ihm => simp_rw [Finset.sum_range_succ]; exact ihm.add (hL_tendsto (hf m))
    exact tendsto_nhds_unique (hL_tendsto hmeasN) (by simpa only [← hterm] using hsum_t N)
  let T : ℕ → Set S := fun N ↦ ⋃ i ≥ N, f i
  have hTm : ∀ N, MeasurableSet (T N) := fun N ↦
    MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ hf i
  have hsplit : ∀ N : ℕ, L (⋃ i, f i) = (∑ i ∈ Finset.range N, L (f i)) + L (T N) := fun N ↦ by
    have hmeasN : MeasurableSet (⋃ i ∈ Finset.range N, f i) :=
      Finset.measurableSet_biUnion _ fun i _ ↦ hf i
    have hunion_eq : (⋃ i, f i) = (⋃ i ∈ Finset.range N, f i) ∪ T N := by
      ext x; simp only [mem_iUnion, mem_union, Finset.mem_range, T]
      exact ⟨fun ⟨i, hi⟩ ↦ if h : i < N then Or.inl ⟨i, h, hi⟩
        else Or.inr ⟨i, le_of_not_gt h, hi⟩, fun h ↦ h.elim (fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩)
          fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
    have hdisjN : Disjoint (⋃ i ∈ Finset.range N, f i) (T N) := by
      rw [Set.disjoint_left]; rintro x hx1 hx2
      simp only [mem_iUnion, Finset.mem_range, T] at hx1 hx2
      obtain ⟨i, _, hxi⟩ := hx1; obtain ⟨j, _, hxj⟩ := hx2
      exact Set.disjoint_left.mp (hdisj (by omega)) hxi hxj
    have hterm : ∀ n, (μ n).real (⋃ i, f i) =
        (μ n).real (⋃ i ∈ Finset.range N, f i) + (μ n).real (T N) := fun n ↦ by
      rw [hunion_eq, measureReal_union hdisjN (hTm N) (measure_ne_top _ _) (measure_ne_top _ _)]
    rw [← hfin_sum N]
    exact tendsto_nhds_unique (hL_tendsto (MeasurableSet.iUnion hf))
      (by simpa only [← hterm] using (hL_tendsto hmeasN).add (hL_tendsto (hTm N)))
  have hT_zero : Tendsto (fun N ↦ L (T N)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp htend_bound) (ε / 2) (half_pos hε)
    have hCbound : C₀ * ρ ^ n₀ < ε / 2 := by
      have := hn₀ n₀ le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC0 (pow_nonneg hρ0 n₀))] at this
    have hT_anti : Antitone T := fun a b hab ↦
      iUnion₂_mono' fun i hi ↦ ⟨i, le_trans hab hi, subset_rfl⟩
    have hT_inter : (⋂ N, T N) = ∅ := by
      ext x; simp only [mem_iInter, mem_iUnion, mem_empty_iff_false, iff_false, not_forall, T]
      by_contra hall; push Not at hall
      obtain ⟨i, -, hxi⟩ := hall 0; obtain ⟨j, hj, hxj⟩ := hall (i + 1)
      exact Set.disjoint_left.mp (hdisj (by omega)) hxi hxj
    have hμT : Tendsto (fun N ↦ (μ n₀).real (T N)) atTop (𝓝 0) := by
      have h1 := tendsto_measure_iInter_atTop (fun N ↦ (hTm N).nullMeasurableSet) hT_anti
        ⟨0, measure_ne_top (μ n₀) _⟩
      rw [hT_inter, measure_empty] at h1
      simpa only [Function.comp_def, Measure.real, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hμT) (ε / 2) (half_pos hε)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hL_nonneg (hTm N))]
    have hμN : (μ n₀).real (T N) < ε / 2 := by
      have := hN₀ N hN; rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this
    have hsub : L (T N) - (μ n₀).real (T N) ≤ C₀ * ρ ^ n₀ :=
      (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hL_unif (hTm N) n₀))
    linarith
  have hhasSum : HasSum (fun i ↦ L (f i)) (L (⋃ i, f i)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ hL_nonneg (hf i)),
      show (fun N ↦ ∑ i ∈ Finset.range N, L (f i)) = fun N ↦ L (⋃ i, f i) - L (T N) from
        funext fun N ↦ by linarith [hsplit N]]
    simpa only [sub_zero] using tendsto_const_nhds.sub hT_zero
  rw [← hhasSum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hL_nonneg (hf i)) hhasSum.summable]

private lemma exists_tvDist_limit_measure {μ : ℕ → Measure S} [∀ n, IsProbabilityMeasure (μ n)]
    {C₀ ρ : ℝ} (hC0 : 0 ≤ C₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcauchy : ∀ n m : ℕ, tvDist (μ n) (μ (n + m)) ≤ C₀ * ρ ^ n) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ Tendsto (fun n ↦ tvDist (μ n) π) atTop (𝓝 0) := by
  have hevent : ∀ {A : Set S}, MeasurableSet A → ∀ n m : ℕ,
      |(μ n).real A - (μ (n + m)).real A| ≤ C₀ * ρ ^ n := fun hA n m ↦
    (abs_measureReal_sub_le_tvDist hA).trans (hcauchy n m)
  have htend_bound : Tendsto (fun n : ℕ ↦ C₀ * ρ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C₀
  have hlim : ∀ {A : Set S}, MeasurableSet A →
      ∃ L : ℝ, Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 L) := fun hA ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_bound) ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hbound := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC0 (pow_nonneg hρ0 m))] at hbound
    rw [Real.dist_eq]; exact (hevent hA m k).trans_lt hbound
  let L : Set S → ℝ := fun A ↦ limUnder atTop (fun n ↦ (μ n).real A)
  have hL_tendsto : ∀ {A : Set S}, MeasurableSet A →
      Tendsto (fun n ↦ (μ n).real A) atTop (𝓝 (L A)) := fun hA ↦ by
    obtain ⟨l, hl⟩ := hlim hA; rwa [show L _ = l from hl.limUnder_eq]
  have hL_nonneg : ∀ {A : Set S}, MeasurableSet A → 0 ≤ L A := fun hA ↦
    ge_of_tendsto (hL_tendsto hA) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
  have hL_unif : ∀ {A : Set S}, MeasurableSet A → ∀ n : ℕ,
      |(μ n).real A - L A| ≤ C₀ * ρ ^ n := fun {A} hA n ↦ by
    have ht0 : Tendsto (fun m ↦ (μ (n + m)).real A) atTop (𝓝 (L A)) := by
      simpa only [Function.comp_def, add_comm] using (hL_tendsto hA).comp (tendsto_add_atTop_nat n)
    exact le_of_tendsto (tendsto_const_nhds.sub ht0).abs
      (Eventually.of_forall fun m ↦ hevent hA n m)
  have hL_empty : L ∅ = 0 := tendsto_nhds_unique (hL_tendsto .empty)
    (by simp only [measureReal_empty]; exact tendsto_const_nhds)
  have hL_univ : L univ = 1 := tendsto_nhds_unique (hL_tendsto .univ)
    (by simp only [Measure.real, measure_univ, ENNReal.toReal_one]; exact tendsto_const_nhds)
  let π : Measure S := Measure.ofMeasurable (fun A _ ↦ ENNReal.ofReal (L A)) (by simp [hL_empty])
    fun f hf hdisj ↦ ofReal_lim_iUnion_of_unif hC0 hρ0 htend_bound hL_tendsto hL_nonneg hL_unif
      hf hdisj
  have hπ_prob : IsProbabilityMeasure π :=
    ⟨by rw [Measure.ofMeasurable_apply univ .univ, hL_univ, ENNReal.ofReal_one]⟩
  have hπ_real : ∀ {A : Set S}, MeasurableSet A → π.real A = L A := fun {A} hA ↦ by
    rw [Measure.real, Measure.ofMeasurable_apply A hA, ENNReal.toReal_ofReal (hL_nonneg hA)]
  have htv_le : ∀ n : ℕ, tvDist (μ n) π ≤ 2 * (C₀ * ρ ^ n) := fun n ↦ by
    have hetv : etvDist (μ n) π ≤ 2 * ENNReal.ofReal (C₀ * ρ ^ n) := by
      refine (etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_
      have hsub : (μ n).real A ≤ π.real A + C₀ * ρ ^ n := by
        rw [hπ_real hA]; linarith [(le_abs_self _).trans (hL_unif hA n)]
      have h1 := ENNReal.ofReal_le_ofReal hsub
      rwa [ENNReal.ofReal_add measureReal_nonneg (mul_nonneg hC0 (pow_nonneg hρ0 n)),
        ofReal_measureReal, ofReal_measureReal] at h1
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (mul_nonneg hC0 (pow_nonneg hρ0 n)), ← tvDist] at htr
  refine ⟨π, hπ_prob, squeeze_zero (fun _ ↦ tvDist_nonneg) htv_le ?_⟩
  simpa only [mul_zero] using htend_bound.const_mul 2

private lemma existsUnique_invariant_geometric_ergodic_of_drift_minorization_aux [Nonempty S]
    {κ : Kernel S S} [IsMarkovKernel κ] {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure S}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R) (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    (hmin : IsSmallSetDoeblinMinorized κ {x | V x ≤ R} α ν) :
    ∃ π : Measure S,
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      Integrable V π ∧ ∫ x, V x ∂π ≤ K / (1 - γ) ∧
      ∃ M > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ (x : S) (n : ℕ),
        wTV (fun y ↦ 1 + V y) ((κ ^ n) x) π ≤ M * (1 + V x) * r ^ n := by
  obtain ⟨β₀, hβ0, ρ, ⟨hρ0, hρ1⟩, hpt⟩ :=
    pointwise_hairer_mattingly_contraction hV hV0 hγ0 hγ1 hK0 hR hα0 hdrift hmin
  have hcontr : ∀ (μ₁ μ₂ : Measure S) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂],
      Integrable V μ₁ → Integrable V μ₂ →
      wTV (fun x ↦ 1 + β₀ * V x) (μ₁.bind κ) (μ₂.bind κ) ≤
        ρ * wTV (fun x ↦ 1 + β₀ * V x) μ₁ μ₂ := fun μ₁ μ₂ _ _ hV1 hV2 ↦
    wTV_comp_le_of_pointwise hV hV0 hβ0.le hρ0.le hdrift hpt hV1 hV2
  obtain ⟨x₀⟩ := ‹Nonempty S›
  let μ : ℕ → Measure S := fun n ↦ (κ ^ n) x₀
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set C₀ : ℝ := (1 + β₀ * V x₀) + (1 + β₀ * (V x₀ + K / (1 - γ)))
  have hC0 : 0 ≤ C₀ := by have := hV0 x₀; have := div_nonneg hK0 h1γ.le; nlinarith
  have hcauchy : ∀ n m : ℕ, tvDist (μ n) (μ (n + m)) ≤ C₀ * ρ ^ n := fun n m ↦ by
    have hV0' : Integrable V (Measure.dirac x₀) :=
      integrable_dirac' hV.stronglyMeasurable (by simp)
    have hVm := (integrable_comp_pow_and_drift hV hV0 hγ0 hγ1 hK0 hdrift x₀ m).1
    have hVn := (integrable_comp_pow_and_drift hV hV0 hγ0 hγ1 hK0 hdrift x₀ n).1
    have hVnm := (integrable_comp_pow_and_drift hV hV0 hγ0 hγ1 hK0 hdrift x₀ (n + m)).1
    have hW1 : ∀ x, 1 ≤ 1 + β₀ * V x := fun x ↦ by linarith [mul_nonneg hβ0.le (hV0 x)]
    have hbind_n : (Measure.dirac x₀).bind (κ ^ n) = μ n := Measure.dirac_bind (κ ^ n).measurable x₀
    have hbind_nm : (μ m).bind (κ ^ n) = μ (n + m) := by
      change ((κ ^ n : Kernel S S) * (κ ^ m)) x₀ = (κ ^ (n + m)) x₀; rw [← pow_add]
    have htv_le := tvDist_le_wTV
      (show Measurable (fun x ↦ 1 + β₀ * V x) from measurable_const.add (hV.const_mul β₀)) hW1
      (show Integrable (fun x ↦ 1 + β₀ * V x) ((κ ^ n) x₀) from
        (integrable_const 1).add (hVn.const_mul β₀))
      (show Integrable (fun x ↦ 1 + β₀ * V x) ((κ ^ (n + m)) x₀) from
        (integrable_const 1).add (hVnm.const_mul β₀))
    have hpow := wTV_pow_contraction hV hV0 hρ0.le hdrift hcontr hV0' hVm n
    rw [hbind_n, hbind_nm] at hpow
    have hinit : wTV (fun x ↦ 1 + β₀ * V x) (Measure.dirac x₀) (μ m) ≤ C₀ := by
      refine (wTV_le_add_integral (fun x ↦ zero_le_one.trans (hW1 x))
        (show Integrable (fun x ↦ 1 + β₀ * V x) (Measure.dirac x₀) from
          (integrable_const 1).add (hV0'.const_mul β₀))
        (show Integrable (fun x ↦ 1 + β₀ * V x) (μ m) from
          (integrable_const 1).add (hVm.const_mul β₀))).trans ?_
      rw [integral_dirac' (fun x ↦ 1 + β₀ * V x) x₀
        (measurable_const.add (hV.const_mul β₀)).stronglyMeasurable]
      have hint_m : ∫ x, (1 + β₀ * V x) ∂(μ m) = 1 + β₀ * ∫ x, V x ∂(μ m) := by
        simpa only [integral_const, integral_const_mul, smul_eq_mul, Measure.real, measure_univ,
          ENNReal.toReal_one, one_mul] using
          integral_add (integrable_const (1 : ℝ)) (hVm.const_mul β₀)
      rw [hint_m]
      have hm_le := (integrable_comp_pow_and_drift hV hV0 hγ0 hγ1 hK0 hdrift x₀ m).2
      have hγpow : γ ^ m ≤ 1 := pow_le_one₀ hγ0 hγ1.le
      have hγV : γ ^ m * V x₀ ≤ V x₀ := by nlinarith [hV0 x₀]
      nlinarith
    exact htv_le.trans (hpow.trans (by nlinarith [pow_nonneg hρ0.le n]))
  obtain ⟨π, hπ_prob, hπ_tend⟩ := exists_tvDist_limit_measure hC0 hρ0.le hρ1 hcauchy
  have hπ_inv : κ.Invariant π := by
    have htv0 : tvDist (κ ∘ₘ π) π = 0 := by
      have ht : Tendsto (fun n ↦ tvDist (κ ∘ₘ π) (μ (n + 1)) + tvDist (μ (n + 1)) π) atTop
          (𝓝 (0 + 0)) := by
        refine Tendsto.add ?_ (hπ_tend.comp (tendsto_add_atTop_nat 1))
        refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) hπ_tend
        have hsucc : μ (n + 1) = κ ∘ₘ μ n := by
          change (κ ^ (n + 1)) x₀ = κ ∘ₘ (κ ^ n) x₀
          rw [pow_succ']; exact Kernel.comp_apply κ (κ ^ n) x₀
        rw [hsucc, tvDist_comm (κ ∘ₘ π)]
        exact tvDist_comp_le κ (by rw [measure_univ, measure_univ])
      rw [add_zero] at ht
      exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun n ↦ tvDist_triangle _ _ _))
        tvDist_nonneg
    exact tvDist_eq_zero_iff.mp htv0
  obtain ⟨hVπ, hVπ_le⟩ :=
    integrable_and_integral_le_of_drift_invariant_aux hV hV0 hγ1 hK0 hdrift hπ_inv
  have hπ_uniq : ∀ π' : Measure S, IsProbabilityMeasure π' → κ.Invariant π' → π' = π := by
    intro π' hπ'_prob hπ'_inv
    have : IsProbabilityMeasure π' := hπ'_prob
    have hVπ' :=
      (integrable_and_integral_le_of_drift_invariant_aux hV hV0 hγ1 hK0 hdrift hπ'_inv).1
    have hstep := hcontr π' π hVπ' hVπ
    change wTV _ (κ ∘ₘ π') (κ ∘ₘ π) ≤ _ at hstep
    rw [hπ'_inv.def, hπ_inv.def] at hstep
    have h0 : wTV (fun x ↦ 1 + β₀ * V x) π' π = 0 :=
      le_antisymm (by nlinarith [wTV_nonneg (fun x ↦ 1 + β₀ * V x) π' π]) (wTV_nonneg _ π' π)
    have htv0 : tvDist π' π ≤ 0 := h0 ▸ tvDist_le_wTV
      (show Measurable (fun x ↦ 1 + β₀ * V x) from measurable_const.add (hV.const_mul β₀))
      (fun x ↦ by linarith [mul_nonneg hβ0.le (hV0 x)])
      (show Integrable (fun x ↦ 1 + β₀ * V x) π' from
        (integrable_const 1).add (hVπ'.const_mul β₀))
      (show Integrable (fun x ↦ 1 + β₀ * V x) π from
        (integrable_const 1).add (hVπ.const_mul β₀))
    exact tvDist_eq_zero_iff.mp (le_antisymm htv0 tvDist_nonneg)
  set cβ : ℝ := min 1 β₀; set Cβ : ℝ := max 1 β₀
  have hcβ : 0 < cβ := lt_min zero_lt_one hβ0
  have hCβ : 0 < Cβ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set M : ℝ := cβ⁻¹ * (Cβ + (1 + β₀ * (K / (1 - γ))))
  have hM : 0 < M :=
    mul_pos (inv_pos.mpr hcβ) (by linarith [hCβ, mul_nonneg hβ0.le (div_nonneg hK0 h1γ.le)])
  refine ⟨π, hπ_prob, hπ_inv, hπ_uniq, hVπ, hVπ_le, M, hM, ρ, ⟨hρ0, hρ1⟩, fun x n ↦ ?_⟩
  have hVdir : Integrable V (Measure.dirac x) := integrable_dirac' hV.stronglyMeasurable (by simp)
  have hVn := (integrable_comp_pow_and_drift hV hV0 hγ0 hγ1 hK0 hdrift x n).1
  have hW_cmp := wTV_le_inv_mul_of_mul_le hcβ
    (show Integrable (fun y ↦ 1 + V y) ((κ ^ n) x) from (integrable_const 1).add hVn)
    (show Integrable (fun y ↦ 1 + V y) π from (integrable_const 1).add hVπ)
    (show Integrable (fun y ↦ 1 + β₀ * V y) ((κ ^ n) x) from
      (integrable_const 1).add (hVn.const_mul β₀))
    (show Integrable (fun y ↦ 1 + β₀ * V y) π from
      (integrable_const 1).add (hVπ.const_mul β₀)) fun y ↦ by
      have := min_le_left (1 : ℝ) β₀; have := min_le_right (1 : ℝ) β₀; nlinarith [hV0 y]
  have hpow := wTV_pow_contraction hV hV0 hρ0.le hdrift hcontr hVdir hVπ n
  rw [Measure.dirac_bind (κ ^ n).measurable x, hπ_inv.pow_comp n] at hpow
  have hinit : wTV (fun y ↦ 1 + β₀ * V y) (Measure.dirac x) π ≤
      (Cβ + (1 + β₀ * (K / (1 - γ)))) * (1 + V x) := by
    refine (wTV_le_add_integral (fun y ↦ by linarith [mul_nonneg hβ0.le (hV0 y)])
      (show Integrable (fun y ↦ 1 + β₀ * V y) (Measure.dirac x) from
        (integrable_const 1).add (hVdir.const_mul β₀))
      (show Integrable (fun y ↦ 1 + β₀ * V y) π from
        (integrable_const 1).add (hVπ.const_mul β₀))).trans ?_
    rw [integral_dirac' (fun y ↦ 1 + β₀ * V y) x
      (measurable_const.add (hV.const_mul β₀)).stronglyMeasurable]
    have hint_π : ∫ y, (1 + β₀ * V y) ∂π = 1 + β₀ * ∫ y, V y ∂π := by
      simpa only [integral_const, integral_const_mul, smul_eq_mul, Measure.real, measure_univ,
        ENNReal.toReal_one, one_mul] using
        integral_add (integrable_const (1 : ℝ)) (hVπ.const_mul β₀)
    rw [hint_π]
    have hcomp_ge : 1 + β₀ * V x ≤ Cβ * (1 + V x) := by
      have := le_max_left (1 : ℝ) β₀; have := le_max_right (1 : ℝ) β₀; nlinarith [hV0 x]
    have h1Vx : 1 ≤ 1 + V x := by linarith [hV0 x]
    have hconst_nn : 0 ≤ 1 + β₀ * (K / (1 - γ)) := by
      linarith [mul_nonneg hβ0.le (div_nonneg hK0 h1γ.le)]
    nlinarith
  have hrn : 0 ≤ ρ ^ n := pow_nonneg hρ0.le n
  have hstep1 : cβ⁻¹ * wTV (fun y ↦ 1 + β₀ * V y) ((κ ^ n) x) π ≤
      cβ⁻¹ * (ρ ^ n * ((Cβ + (1 + β₀ * (K / (1 - γ)))) * (1 + V x))) :=
    mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_left hinit hrn))
      (inv_nonneg.mpr hcβ.le)
  exact hW_cmp.trans (hstep1.trans_eq (by dsimp only [M]; ring))

private lemma wTV_pow_step_le
    {κ : Kernel S S} [IsMarkovKernel κ] {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K M₀ r₀ r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K)
    (hM₀ : 0 < M₀) (hr₀0 : 0 < r₀) (hr_pos : 0 < r) (hr_lt1 : r < 1)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    {π : Measure S} [IsProbabilityMeasure π] (hVπ : Integrable V π)
    {m : ℕ} (hm : 1 ≤ m) (hrm : r ^ m = r₀)
    (hgeom_m : ∀ (y : S) (k : ℕ),
      wTV (fun z ↦ 1 + V z) (((κ ^ m : Kernel S S) ^ k) y) π ≤ M₀ * (1 + V y) * r₀ ^ k)
    (x : S) (n : ℕ) :
    wTV (fun y ↦ 1 + V y) ((κ ^ n) x) π ≤
      (M₀ * r₀⁻¹ * (1 + K / (1 - γ))) * (1 + V x) * r ^ n := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set M : ℝ := M₀ * r₀⁻¹ * (1 + K / (1 - γ))
  have hM : 0 < M :=
    mul_pos (mul_pos hM₀ (inv_pos.mpr hr₀0)) (by linarith [div_nonneg hK0 h1γ.le])
  set k : ℕ := n / m; set j : ℕ := n % m
  let κm : Kernel S S := κ ^ m; let κmk : Kernel S S := κm ^ k
  have hn_eq : m * k + j = n := Nat.div_add_mod n m
  have hκmk_eq : κmk = κ ^ (m * k) := by dsimp only [κmk, κm]; rw [← pow_mul]
  have hkn_eq : (κ ^ n) x = κmk ∘ₘ ((κ ^ j) x) := by
    have hpow : (κ ^ n : Kernel S S) = κmk ∘ₖ (κ ^ j) := by rw [hκmk_eq, ← hn_eq, Kernel.pow_add]
    rw [hpow, Kernel.comp_apply]
  have hVn := (integrable_pow_and_drift_of_step_drift hV hV0 hγ0 hγ1 hK0 hdrift n x).1
  have hVj := (integrable_pow_and_drift_of_step_drift hV hV0 hγ0 hγ1 hK0 hdrift j x).1
  have hVj_le : ∫ y, V y ∂((κ ^ j) x) ≤ V x + K / (1 - γ) := by
    have h1 := (integrable_pow_and_drift_of_step_drift hV hV0 hγ0 hγ1 hK0 hdrift j x).2
    have hγj_le : γ ^ j ≤ 1 := pow_le_one₀ hγ0 hγ1.le
    have hγj_nn : 0 ≤ γ ^ j := pow_nonneg hγ0 j
    have hγjV : γ ^ j * V x ≤ V x := by nlinarith [hV0 x]
    have hdiv_le : K * (1 - γ ^ j) / (1 - γ) ≤ K / (1 - γ) :=
      div_le_div_of_nonneg_right (by nlinarith) h1γ.le
    linarith
  have hW1n : Integrable (fun y ↦ 1 + V y) ((κ ^ n) x) := (integrable_const 1).add hVn
  have hW1π : Integrable (fun y ↦ 1 + V y) π := (integrable_const 1).add hVπ
  have hbound_nn : 0 ≤ M * (1 + V x) * r ^ n :=
    mul_nonneg (mul_nonneg hM.le (by linarith [hV0 x])) (pow_nonneg hr_pos.le n)
  refine (wTV_le_iff hW1n hW1π hbound_nn).mpr fun h hm_h hle_h ↦ ?_
  have hh_comp : Integrable h (κmk ∘ₘ ((κ ^ j) x)) :=
    hkn_eq ▸ hW1n.mono' hm_h.aestronglyMeasurable (ae_of_all _ hle_h)
  have hint_inner := integrable_integral_of_integrable_comp hh_comp
  have hdiff : ∫ z, h z ∂((κ ^ n) x) - ∫ z, h z ∂π =
      ∫ y, (∫ z, h z ∂(κmk y) - ∫ z, h z ∂π) ∂((κ ^ j) x) := by
    rw [hkn_eq, integral_comp_measure hh_comp, integral_sub hint_inner (integrable_const _),
      integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  have hpt : ∀ y : S, |∫ z, h z ∂(κmk y) - ∫ z, h z ∂π| ≤ M₀ * r₀ ^ k * (1 + V y) := fun y ↦ by
    have hVmk : Integrable V (κmk y) := by
      have h' := (integrable_pow_and_drift_of_step_drift hV hV0 hγ0 hγ1 hK0 hdrift (m * k) y).1
      rwa [hκmk_eq]
    have h1 := abs_integral_sub_le_wTV ((integrable_const 1).add hVmk) hW1π hm_h hle_h
    exact h1.trans ((hgeom_m y k).trans_eq (by ring))
  have hr0k_le : r₀ ^ k ≤ r₀⁻¹ * r ^ n := by
    have hj_lt : j < m := Nat.mod_lt n hm
    have hn_le : n ≤ m * (k + 1) := by
      rw [← hn_eq, mul_add, mul_one]; exact Nat.add_le_add_left hj_lt.le _
    have hpow_le : r ^ (m * (k + 1)) ≤ r ^ n := pow_le_pow_of_le_one hr_pos.le hr_lt1.le hn_le
    have hpow_eq : r ^ (m * (k + 1)) = r₀ * r₀ ^ k := by rw [pow_mul, hrm, pow_succ']
    have h1 : r₀ * r₀ ^ k ≤ r ^ n := hpow_eq ▸ hpow_le
    calc r₀ ^ k = r₀⁻¹ * (r₀ * r₀ ^ k) := by field_simp [hr₀0.ne']
      _ ≤ r₀⁻¹ * r ^ n := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hr₀0.le)
  have hW1j : Integrable (fun y ↦ 1 + V y) ((κ ^ j) x) := (integrable_const 1).add hVj
  have hW1j_int : ∫ y, (1 + V y) ∂((κ ^ j) x) ≤ (1 + K / (1 - γ)) * (1 + V x) := by
    rw [integral_add (integrable_const 1) hVj, integral_const, smul_eq_mul, Measure.real,
      measure_univ, ENNReal.toReal_one, one_mul]
    have hVx0 : 0 ≤ V x := hV0 x
    have hKdiv0 : 0 ≤ K / (1 - γ) := div_nonneg hK0 h1γ.le
    nlinarith
  have hM0r0 : 0 ≤ M₀ * r₀ ^ k := mul_nonneg hM₀.le (pow_nonneg hr₀0.le k)
  calc |∫ z, h z ∂((κ ^ n) x) - ∫ z, h z ∂π|
      = |∫ y, (∫ z, h z ∂(κmk y) - ∫ z, h z ∂π) ∂((κ ^ j) x)| := by rw [hdiff]
    _ ≤ ∫ y, |∫ z, h z ∂(κmk y) - ∫ z, h z ∂π| ∂((κ ^ j) x) := abs_integral_le_integral_abs
    _ ≤ ∫ y, (M₀ * r₀ ^ k * (1 + V y)) ∂((κ ^ j) x) :=
      integral_mono (hint_inner.sub (integrable_const _)).norm (hW1j.const_mul _) hpt
    _ = M₀ * r₀ ^ k * ∫ y, (1 + V y) ∂((κ ^ j) x) := integral_const_mul _ _
    _ ≤ M₀ * r₀ ^ k * ((1 + K / (1 - γ)) * (1 + V x)) := mul_le_mul_of_nonneg_left hW1j_int hM0r0
    _ = (M₀ * (1 + K / (1 - γ)) * (1 + V x)) * r₀ ^ k := by ring
    _ ≤ (M₀ * (1 + K / (1 - γ)) * (1 + V x)) * (r₀⁻¹ * r ^ n) := mul_le_mul_of_nonneg_left hr0k_le
        (mul_nonneg (mul_nonneg hM₀.le (by linarith [div_nonneg hK0 h1γ.le])) (by linarith [hV0 x]))
    _ = M * (1 + V x) * r ^ n := by dsimp only [M]; ring

/-- **Multi-step Harris geometric ergodicity**: if a Markov kernel `κ` on a nonempty measurable
space satisfies one-step Foster–Lyapunov drift `∫ V ∂(κ x) ≤ γ * V x + K` (`0 ≤ γ < 1`, `0 ≤ K`)
and its `m`-th iterate `κ ^ m` (`1 ≤ m`) satisfies small-set Doeblin minorization on
`{x | V x ≤ R}` with `R > 2 * K / (1 - γ)` and `α > 0`, then `κ` admits a unique invariant
probability measure `π`, with `Integrable V π`, `∫ V ∂π ≤ K / (1 - γ)`, and geometric convergence
both in total variation distance `tvDist` and against every measurable observable `f` satisfying
`|f| ≤ 1 + V`. -/
theorem existsUnique_invariant_geometric_ergodic_of_pow_drift_minorization [Nonempty S]
    {κ : Kernel S S} [IsMarkovKernel κ] {V : S → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure S}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R)
    (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K)
    {m : ℕ} (hm : 1 ≤ m)
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) {x | V x ≤ R} α ν) :
    ∃ π : Measure S,
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure S, IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      Integrable V π ∧ ∫ x, V x ∂π ≤ K / (1 - γ) ∧
      ∃ M > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ (x : S) (n : ℕ),
        tvDist ((κ ^ n) x) π ≤ M * (1 + V x) * r ^ n ∧
          ∀ (f : S → ℝ), Measurable f → (∀ y, |f y| ≤ 1 + V y) →
            |∫ y, f y ∂((κ ^ n) x) - ∫ y, f y ∂π| ≤ M * (1 + V x) * r ^ n := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm
  set γm : ℝ := γ ^ m; set Km : ℝ := K * (1 - γ ^ m) / (1 - γ)
  have hγm0 : 0 ≤ γm := pow_nonneg hγ0 m
  have hγm1 : γm < 1 := pow_lt_one₀ hγ0 hγ1 hm_ne
  have h1γm : 0 < 1 - γm := sub_pos.mpr hγm1
  have hKm0 : 0 ≤ Km := div_nonneg (mul_nonneg hK0 h1γm.le) h1γ.le
  have hKm_div : Km / (1 - γm) = K / (1 - γ) := by
    dsimp only [Km, γm]; rw [div_right_comm, mul_div_cancel_right₀ _ h1γm.ne']
  have hRm : 2 * Km / (1 - γm) < R := by rwa [mul_div_assoc, hKm_div, ← mul_div_assoc]
  have hdrift_m : ∀ x, Integrable V ((κ ^ m) x) ∧ ∫ y, V y ∂((κ ^ m) x) ≤ γm * V x + Km :=
    fun x ↦ integrable_pow_and_drift_of_step_drift hV hV0 hγ0 hγ1 hK0 hdrift m x
  obtain ⟨π, hπ_prob, hπ_m, hπ_uniq_m, hVπ, hVπ_le_m, M₀, hM₀, r₀, ⟨hr₀0, hr₀1⟩, hgeom_m⟩ :=
    existsUnique_invariant_geometric_ergodic_of_drift_minorization_aux hV hV0 hγm0 hγm1 hKm0 hRm hα0
      hdrift_m hmin
  have hVπ_le : ∫ x, V x ∂π ≤ K / (1 - γ) := hKm_div ▸ hVπ_le_m
  have hπ_inv : κ.Invariant π := by
    have hprob' : IsProbabilityMeasure (κ ∘ₘ π) := inferInstance
    have hcomm : (κ ^ m : Kernel S S) ∘ₖ κ = κ ∘ₖ (κ ^ m) := by
      change (κ ^ m : Kernel S S) * κ = κ * (κ ^ m); rw [← pow_succ, pow_succ']
    have hinv' : (κ ^ m).Invariant (κ ∘ₘ π) := by
      rw [Kernel.Invariant, Measure.comp_assoc, hcomm, ← Measure.comp_assoc, hπ_m.def]
    exact hπ_uniq_m (κ ∘ₘ π) hprob' hinv'
  have hπ_uniq : ∀ π' : Measure S, IsProbabilityMeasure π' → κ.Invariant π' → π' = π :=
    fun π' h1 h2 ↦ hπ_uniq_m π' h1 (h2.pow m)
  set r : ℝ := r₀ ^ (1 / (m : ℝ))
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hr₀0 _
  have hr_lt1 : r < 1 := Real.rpow_lt_one hr₀0.le hr₀1 (one_div_pos.mpr hm_pos_r)
  have hrm : r ^ m = r₀ := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀0.le]; simp [hm_pos_r.ne']
  set M : ℝ := M₀ * r₀⁻¹ * (1 + K / (1 - γ))
  have hM : 0 < M :=
    mul_pos (mul_pos hM₀ (inv_pos.mpr hr₀0)) (by linarith [div_nonneg hK0 h1γ.le])
  refine ⟨π, hπ_prob, hπ_inv, hπ_uniq, hVπ, hVπ_le, M, hM, r, ⟨hr_pos, hr_lt1⟩, fun x n ↦ ?_⟩
  have hbound : wTV (fun y ↦ 1 + V y) ((κ ^ n) x) π ≤ M * (1 + V x) * r ^ n :=
    wTV_pow_step_le hV hV0 hγ0 hγ1 hK0 hM₀ hr₀0 hr_pos hr_lt1 hdrift hVπ hm hrm hgeom_m x n
  have hVn := (integrable_pow_and_drift_of_step_drift hV hV0 hγ0 hγ1 hK0 hdrift n x).1
  have hW1n : Integrable (fun y ↦ 1 + V y) ((κ ^ n) x) := (integrable_const 1).add hVn
  have hW1π : Integrable (fun y ↦ 1 + V y) π := (integrable_const 1).add hVπ
  refine ⟨?_, fun f hf hle ↦ (abs_integral_sub_le_wTV hW1n hW1π hf hle).trans hbound⟩
  exact (tvDist_le_wTV (show Measurable (fun y ↦ 1 + V y) from measurable_const.add hV)
    (fun y ↦ by linarith [hV0 y]) hW1n hW1π).trans hbound

end MultistepErgodicity

/-! ### 2. Chernoff Exponential and Subgaussian Tail Bounds -/

section ChernoffTails

variable {S : Type*} [MeasurableSpace S]

/-- **Chernoff exponential tail bound**: if `exp (θ * f)` is `π`-integrable with `θ > 0` for a
probability measure `π`, then `π.real {x | r ≤ f x} ≤ (∫ x, Real.exp (θ * f x) ∂π) * exp (-θ * r)`
for every `r : ℝ`. -/
theorem chernoff_exp_tail_of_integrable_exp {π : Measure S} [IsProbabilityMeasure π]
    {θ : ℝ} (hθ : 0 < θ) {f : S → ℝ} (_hf_meas : Measurable f)
    (hf : Integrable (fun x ↦ Real.exp (θ * f x)) π) (r : ℝ) :
    π.real {x | r ≤ f x} ≤ (∫ x, Real.exp (θ * f x) ∂π) * Real.exp (-θ * r) := by
  have h := measure_ge_le_exp_mul_mgf (μ := π) (X := f) (t := θ) r hθ.le hf
  simpa only [mgf, mul_comm] using h

/-- **Stationary exponential tail decay from exponential Foster–Lyapunov drift**: if `π` is
invariant for a Markov kernel `κ` satisfying `∫ exp (θ * f y) ∂(κ x) ≤ γ * exp (θ * f x) + K`
(`θ > 0`, `γ < 1`, `0 ≤ K`), then `exp (θ * f)` is `π`-integrable and
`π.real {x | r ≤ f x} ≤ (K / (1 - γ)) * exp (-θ * r)` for all `r : ℝ`. -/
theorem integrable_exp_and_tail_of_exp_drift {κ : Kernel S S} [IsMarkovKernel κ]
    {f : S → ℝ} (hf : Measurable f) {θ γ K : ℝ} (hθ : 0 < θ) (hγ1 : γ < 1) (hK0 : 0 ≤ K)
    (hdrift : ∀ x, Integrable (fun y ↦ Real.exp (θ * f y)) (κ x) ∧
      ∫ y, Real.exp (θ * f y) ∂(κ x) ≤ γ * Real.exp (θ * f x) + K)
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    Integrable (fun x ↦ Real.exp (θ * f x)) π ∧
      ∀ r : ℝ, π.real {x | r ≤ f x} ≤ (K / (1 - γ)) * Real.exp (-θ * r) := by
  have hW : Measurable (fun x ↦ Real.exp (θ * f x)) := (hf.const_mul θ).exp
  have hW0 : ∀ x, 0 ≤ Real.exp (θ * f x) := fun x ↦ (Real.exp_pos _).le
  obtain ⟨hWπ, hW_le⟩ :=
    integrable_and_integral_le_of_drift_invariant_aux hW hW0 hγ1 hK0 hdrift hπ
  refine ⟨hWπ, fun r ↦ ?_⟩
  have htail := chernoff_exp_tail_of_integrable_exp hθ hf hWπ r
  exact htail.trans (mul_le_mul_of_nonneg_right hW_le (Real.exp_pos _).le)

/-- **Chernoff subgaussian tail bound**: if `exp (θ * (f x) ^ 2)` is `π`-integrable with `θ > 0`
for a probability measure `π`, then for every `r ≥ 0`,
`π.real {x | r ≤ f x} ≤ (∫ x, Real.exp (θ * (f x) ^ 2) ∂π) * exp (-θ * r ^ 2)`. -/
theorem chernoff_subgaussian_tail_of_integrable_exp_sq {π : Measure S} [IsProbabilityMeasure π]
    {θ : ℝ} (hθ : 0 < θ) {f : S → ℝ} (hf_meas : Measurable f)
    (hf : Integrable (fun x ↦ Real.exp (θ * (f x) ^ 2)) π) {r : ℝ} (hr : 0 ≤ r) :
    π.real {x | r ≤ f x} ≤ (∫ x, Real.exp (θ * (f x) ^ 2) ∂π) * Real.exp (-θ * r ^ 2) := by
  have hsub : {x | r ≤ f x} ⊆ {x | r ^ 2 ≤ (f x) ^ 2} := fun x (hx : r ≤ f x) ↦
    sq_le_sq' (by linarith) hx
  have hmono : π.real {x | r ≤ f x} ≤ π.real {x | r ^ 2 ≤ (f x) ^ 2} :=
    measureReal_mono hsub
  exact hmono.trans (chernoff_exp_tail_of_integrable_exp hθ (hf_meas.pow_const 2) hf (r ^ 2))

end ChernoffTails

/-! ### 3. Compound Poisson Single-Jump and Affine Exponential Minorization -/

section JumpMinorization

/-- **Compound Poisson single-jump minorization**: isolating the `n = 1` jump count yields
`ENNReal.ofReal (r * exp (-r)) • μ ≤ compoundPoissonMeasure r μ` for any `SFinite` jump law `μ`
on a measurable additive monoid. -/
theorem compoundPoissonMeasure_ge_smul {α : Type*} [MeasurableSpace α] [AddMonoid α]
    [MeasurableAdd₂ α] (r : ℝ≥0) (μ : Measure α) [SFinite μ] :
    ENNReal.ofReal ((r : ℝ) * Real.exp (-(r : ℝ))) • μ ≤
      TauCeti.Probability.compoundPoissonMeasure r μ := by
  refine Measure.le_iff'.2 fun s ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul, TauCeti.Probability.compoundPoissonMeasure_apply_eq_tsum]
  refine le_trans ?_ (le_tsum _ 1)
  rw [Measure.convolutionPower_one μ]
  simp [mul_comm]

/-- **Compound Poisson exponential-jump minorization**: for `r : ℝ≥0` and `γ : ℝ`,
`ENNReal.ofReal (r * exp (-r)) • expMeasure γ ≤ compoundPoissonMeasure r (expMeasure γ)`. -/
theorem compoundPoissonMeasure_ge_smul_expMeasure (r : ℝ≥0) (γ : ℝ) :
    ENNReal.ofReal ((r : ℝ) * Real.exp (-(r : ℝ))) • expMeasure γ ≤
      TauCeti.Probability.compoundPoissonMeasure r (expMeasure γ) := by
  have : SFinite (expMeasure γ) := by
    by_cases hγ : 0 < γ
    · have : IsProbabilityMeasure (expMeasure γ) := isProbabilityMeasure_expMeasure hγ
      infer_instance
    · rw [expMeasure_of_nonpos (not_lt.mp hγ)]
      infer_instance
  exact compoundPoissonMeasure_ge_smul r (expMeasure γ)

/-- **Uniform affine exponential Lebesgue minorization**: for `γ > 0`, `s > 0`, `δ > 0`, and
`0 ≤ A - B`, `A + δ ≤ -B + s * Y_max`, every affine image `(expMeasure γ).map (fun y ↦ b + s * y)`
with `b ∈ [-B, B]` minorizes `ENNReal.ofReal (γ * exp (-γ * Y_max) / s) * volume (E ∩ [A, A + δ])`
on every measurable set `E : Set ℝ`. -/
theorem expMeasure_affine_minorizes_volume_Icc {γ s B Y_max A δ b : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hAB : 0 ≤ A - B) (hAY : A + δ ≤ -B + s * Y_max)
    (_hδ : 0 < δ) (hb : b ∈ Icc (-B) B) {E : Set ℝ} (hE : MeasurableSet E) :
    ENNReal.ofReal (γ * Real.exp (-γ * Y_max) / s) * volume (E ∩ Icc A (A + δ)) ≤
      ((expMeasure γ).map (fun y ↦ b + s * y)) E := by
  set F : Set ℝ := E ∩ Icc A (A + δ)
  have hF : MeasurableSet F := hE.inter measurableSet_Icc
  set T : ℝ → ℝ := fun y ↦ b + s * y
  have hT : Measurable T := measurable_const.add (measurable_id.const_mul s)
  have hmono : ((expMeasure γ).map T) F ≤ ((expMeasure γ).map T) E :=
    measure_mono Set.inter_subset_left
  rw [Measure.map_apply hT hF, TauCeti.Probability.expMeasure_eq_withDensity γ,
    withDensity_apply _ (hT hF)] at hmono
  have hpt : ∀ y ∈ T ⁻¹' F,
      ENNReal.ofReal (γ * Real.exp (-γ * Y_max)) ≤ exponentialPDF γ y := by
    intro y hy
    have hmem : b + s * y ∈ Icc A (A + δ) := hy.2
    have hy0 : 0 ≤ y := by
      have : 0 ≤ s * y := by linarith [hmem.1, hb.2]
      exact nonneg_of_mul_nonneg_right this hs
    have hy_max : y ≤ Y_max := by
      have : s * y ≤ s * Y_max := by linarith [hmem.2, hb.1]
      exact (mul_le_mul_iff_right₀ hs).mp this
    rw [exponentialPDF_of_nonneg hy0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp (-γ * Y_max) ≤ Real.exp (-(γ * y)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    nlinarith
  have hlint : ENNReal.ofReal (γ * Real.exp (-γ * Y_max)) * volume (T ⁻¹' F) ≤
      ∫⁻ y in T ⁻¹' F, exponentialPDF γ y ∂volume := by
    have hc : ∫⁻ _ in T ⁻¹' F, ENNReal.ofReal (γ * Real.exp (-γ * Y_max)) ∂volume =
        ENNReal.ofReal (γ * Real.exp (-γ * Y_max)) * volume (T ⁻¹' F) := by
      rw [setLIntegral_const]
    rw [← hc]
    exact setLIntegral_mono_ae' (hT hF) (ae_of_all _ hpt)
  have hvol : volume (T ⁻¹' F) = ENNReal.ofReal s⁻¹ * volume F := by
    have hpre : T ⁻¹' F = (fun y : ℝ ↦ s * y) ⁻¹' ((fun z : ℝ ↦ b + z) ⁻¹' F) := rfl
    rw [hpre, Real.volume_preimage_mul_left hs.ne', abs_of_pos (inv_pos.mpr hs),
      measure_preimage_add]
  have hconst : ENNReal.ofReal (γ * Real.exp (-γ * Y_max) / s) =
      ENNReal.ofReal (γ * Real.exp (-γ * Y_max)) * ENNReal.ofReal s⁻¹ := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (mul_nonneg hγ.le (Real.exp_pos _).le)]
  calc ENNReal.ofReal (γ * Real.exp (-γ * Y_max) / s) * volume F
      = ENNReal.ofReal (γ * Real.exp (-γ * Y_max)) * (ENNReal.ofReal s⁻¹ * volume F) := by
        rw [hconst, mul_assoc]
    _ = ENNReal.ofReal (γ * Real.exp (-γ * Y_max)) * volume (T ⁻¹' F) := by rw [← hvol]
    _ ≤ ∫⁻ y in T ⁻¹' F, exponentialPDF γ y ∂volume := hlint
    _ ≤ ((expMeasure γ).map T) E := hmono

end JumpMinorization

/-! ### 4. Non-Degenerate Positive and Negative Witnesses -/

section Witnesses

private def threeRegionKernel : Kernel ℝ ℝ where
  toFun x :=
    if 9 < |x| then Measure.dirac (x / 2)
    else if x ≤ 0 then Measure.dirac 1
    else if x ≤ 1 then Measure.dirac 2
    else ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 2
  measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦ by
    have hs1 : MeasurableSet {x : ℝ | 9 < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hs2 : MeasurableSet {x : ℝ | x ≤ (0 : ℝ)} := measurableSet_Iic
    have hs3 : MeasurableSet {x : ℝ | x ≤ (1 : ℝ)} := measurableSet_Iic
    have hdir : Measurable fun x : ℝ ↦ Measure.dirac (x / 2) B := by
      simp only [Measure.dirac_apply' _ hB]
      exact (measurable_one.indicator hB).comp (measurable_id.div_const 2)
    have heq : (fun x : ℝ ↦ (if 9 < |x| then Measure.dirac (x / 2)
        else if x ≤ 0 then Measure.dirac 1
        else if x ≤ 1 then Measure.dirac 2
        else ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ) +
          ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ)) B) =
        fun x : ℝ ↦ if 9 < |x| then Measure.dirac (x / 2) B
          else if x ≤ 0 then Measure.dirac 1 B
          else if x ≤ 1 then Measure.dirac 2 B
          else (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ) +
            ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ)) B := by
      ext x; split_ifs <;> rfl
    change Measurable fun x : ℝ ↦ (if 9 < |x| then Measure.dirac (x / 2)
      else if x ≤ 0 then Measure.dirac 1
      else if x ≤ 1 then Measure.dirac 2
      else ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ)) B
    rw [heq]
    exact Measurable.ite hs1 hdir (Measurable.ite hs2 measurable_const
      (Measurable.ite hs3 measurable_const measurable_const))

private lemma isMarkovKernel_threeRegionKernel : IsMarkovKernel threeRegionKernel := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  change (if 9 < |x| then Measure.dirac (x / 2)
    else if x ≤ 0 then Measure.dirac 1
    else if x ≤ 1 then Measure.dirac 2
    else ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
      ENNReal.ofReal (1 / 2) • Measure.dirac 2) univ = 1
  split_ifs <;> simp [ENNReal.inv_two_add_inv_two]

private lemma threeRegionKernel_of_gt {x : ℝ} (hx : 9 < |x|) :
    threeRegionKernel x = Measure.dirac (x / 2) := by
  change (if 9 < |x| then _ else _) = _
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma threeRegionKernel_of_le_zero {x : ℝ} (h9 : |x| ≤ 9) (hx0 : x ≤ 0) :
    threeRegionKernel x = Measure.dirac 1 := by
  change (if 9 < |x| then _ else if x ≤ 0 then _ else _) = _
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h9)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hx0 h)]

private lemma threeRegionKernel_of_Ioc_one {x : ℝ} (h9 : |x| ≤ 9) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    threeRegionKernel x = Measure.dirac 2 := by
  change (if 9 < |x| then _ else if x ≤ 0 then _ else if x ≤ 1 then _ else _) = _
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h9)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx0)),
    ite_eq_left_iff.mpr (fun h ↦ absurd hx1 h)]

private lemma threeRegionKernel_of_gt_one {x : ℝ} (h9 : |x| ≤ 9) (hx1 : 1 < x) :
    threeRegionKernel x =
      ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 2 := by
  have hx0 : ¬ x ≤ 0 := by linarith
  change (if 9 < |x| then _ else if x ≤ 0 then _ else if x ≤ 1 then _ else _) = _
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h9)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hx0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx1))]

private lemma threeRegionKernel_sq_apply_mem {x : ℝ} (hx : |x| ≤ 9) :
    ENNReal.ofReal (1 / 4) • Measure.dirac (2 : ℝ) ≤ (threeRegionKernel ^ 2) x := by
  have : IsMarkovKernel threeRegionKernel := isMarkovKernel_threeRegionKernel
  have hsq : (threeRegionKernel ^ 2) x = (threeRegionKernel x).bind threeRegionKernel := by
    rw [pow_two]; exact Kernel.comp_apply _ _ x
  have h0_eq := threeRegionKernel_of_le_zero (by norm_num : |(0 : ℝ)| ≤ 9) le_rfl
  have h1_eq := threeRegionKernel_of_Ioc_one (by norm_num : |(1 : ℝ)| ≤ 9) zero_lt_one le_rfl
  have h2_eq := threeRegionKernel_of_gt_one (by norm_num : |(2 : ℝ)| ≤ 9) (by norm_num)
  refine Measure.le_iff.2 fun B hB ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul, hsq,
    Measure.bind_apply hB threeRegionKernel.measurable.aemeasurable]
  by_cases hx0 : x ≤ 0
  · rw [threeRegionKernel_of_le_zero hx hx0, lintegral_dirac, h1_eq]
    calc ENNReal.ofReal (1 / 4) * Measure.dirac 2 B
        ≤ 1 * Measure.dirac 2 B := by gcongr; exact ENNReal.ofReal_le_one.mpr (by norm_num)
      _ = Measure.dirac 2 B := one_mul _
  · by_cases hx1 : x ≤ 1
    · rw [threeRegionKernel_of_Ioc_one hx (lt_of_not_ge hx0) hx1, lintegral_dirac, h2_eq,
        _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
      calc ENNReal.ofReal (1 / 4) * Measure.dirac 2 B
          ≤ ENNReal.ofReal (1 / 2) * Measure.dirac 2 B := by gcongr; norm_num
        _ ≤ ENNReal.ofReal (1 / 2) * Measure.dirac 0 B +
              ENNReal.ofReal (1 / 2) * Measure.dirac 2 B := le_add_self
    · rw [threeRegionKernel_of_gt_one hx (lt_of_not_ge hx1), lintegral_add_measure,
        lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
        h0_eq, h2_eq, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_add]
      have h14 : ENNReal.ofReal (1 / 4) * Measure.dirac 2 B =
          ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (1 / 2) * Measure.dirac 2 B) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      rw [h14]
      exact le_add_self.trans le_add_self

/-- **Positive multi-step witness on `ℝ`**: there exist a Markov kernel `κ : Kernel ℝ ℝ` and an
unbounded nonnegative Lyapunov function `V` (`V x = |x|`) satisfying one-step Foster–Lyapunov
drift with `γ = 1/2`, `K = 2`, `R = 9 > 2 * K / (1 - γ)` such that `κ` itself fails small-set
Doeblin minorization on `{x | V x ≤ R}` for every `(α', ν')` with `α' > 0`, whereas `κ ^ 2` is
Doeblin minorized on `{x | V x ≤ R}` with `α = 1/4`, yielding a unique invariant probability measure
and geometric ergodicity in `tvDist` and against `(1 + V)`-bounded observables. -/
theorem exists_isSmallSetDoeblinMinorized_sq_not_one_step_real :
    ∃ (κ : Kernel ℝ ℝ) (_ : IsMarkovKernel κ) (V : ℝ → ℝ) (ν π : Measure ℝ) (γ K R α : ℝ),
      Measurable V ∧ (∀ x, 0 ≤ V x) ∧ (¬ ∃ C : ℝ, ∀ x, V x ≤ C) ∧
      0 ≤ γ ∧ γ < 1 ∧ 0 ≤ K ∧ 2 * K / (1 - γ) < R ∧ 0 < α ∧
      (∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K) ∧
      (¬ ∃ α' > 0, ∃ ν' : Measure ℝ, IsSmallSetDoeblinMinorized κ {x | V x ≤ R} α' ν') ∧
      IsSmallSetDoeblinMinorized (κ ^ 2) {x | V x ≤ R} α ν ∧
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure ℝ, IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      Integrable V π ∧ ∫ x, V x ∂π ≤ K / (1 - γ) ∧
      ∃ M > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ (x : ℝ) (n : ℕ),
        tvDist ((κ ^ n) x) π ≤ M * (1 + V x) * r ^ n ∧
          ∀ (f : ℝ → ℝ), Measurable f → (∀ y, |f y| ≤ 1 + V y) →
            |∫ y, f y ∂((κ ^ n) x) - ∫ y, f y ∂π| ≤ M * (1 + V x) * r ^ n := by
  have : IsMarkovKernel threeRegionKernel := isMarkovKernel_threeRegionKernel
  let V : ℝ → ℝ := fun x ↦ |x|
  have hV : Measurable V := continuous_abs.measurable
  have hV0 : ∀ x, 0 ≤ V x := fun x ↦ abs_nonneg x
  have hV_unbdd : ¬ ∃ C : ℝ, ∀ x, V x ≤ C := fun ⟨C, hC⟩ ↦ by
    have := hC (|C| + 1); dsimp only [V] at this
    linarith [le_abs_self C, le_abs_self (|C| + 1)]
  have hdrift : ∀ x, Integrable V (threeRegionKernel x) ∧
      ∫ y, V y ∂(threeRegionKernel x) ≤ (1 / 2 : ℝ) * V x + 2 := fun x ↦ by
    have hsm : StronglyMeasurable V := hV.stronglyMeasurable
    by_cases h9 : 9 < |x|
    · rw [threeRegionKernel_of_gt h9]
      refine ⟨integrable_dirac' hsm (by simp), ?_⟩
      rw [integral_dirac' V _ hsm]; dsimp only [V]
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
    · by_cases hx0 : x ≤ 0
      · rw [threeRegionKernel_of_le_zero (not_lt.mp h9) hx0]
        refine ⟨integrable_dirac' hsm (by simp), ?_⟩
        rw [integral_dirac' V _ hsm]; dsimp only [V]; norm_num; linarith [abs_nonneg x]
      · by_cases hx1 : x ≤ 1
        · rw [threeRegionKernel_of_Ioc_one (not_lt.mp h9) (lt_of_not_ge hx0) hx1]
          refine ⟨integrable_dirac' hsm (by simp), ?_⟩
          rw [integral_dirac' V _ hsm]; dsimp only [V]; norm_num
        · rw [threeRegionKernel_of_gt_one (not_lt.mp h9) (lt_of_not_ge hx1)]
          have : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ)) := ⟨by simp⟩
          have : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ)) := ⟨by simp⟩
          have hint0 : Integrable V (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ)) :=
            (integrable_dirac' hsm (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
          have hint2 : Integrable V (ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ)) :=
            (integrable_dirac' hsm (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
          refine ⟨hint0.add_measure hint2, ?_⟩
          rw [integral_add_measure hint0 hint2, integral_smul_measure, integral_smul_measure,
            ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, integral_dirac' V _ hsm,
            integral_dirac' V _ hsm]
          dsimp only [V]; norm_num; linarith [abs_nonneg x]
  have hnot1 : ¬ ∃ α' > 0, ∃ ν' : Measure ℝ,
      IsSmallSetDoeblinMinorized threeRegionKernel {x | V x ≤ 9} α' ν' := by
    rintro ⟨α', hα', ν', hmin'⟩
    have : IsProbabilityMeasure ν' := hmin'.isProbabilityMeasure
    have h0_mem : (0 : ℝ) ∈ {x | V x ≤ 9} := by norm_num [V]
    have h1_mem : (1 : ℝ) ∈ {x | V x ≤ 9} := by norm_num [V]
    have hle1 := hmin'.le_apply h1_mem (MeasurableSet.singleton 1)
    rw [threeRegionKernel_of_Ioc_one (by norm_num) zero_lt_one le_rfl,
      Measure.dirac_apply' _ (MeasurableSet.singleton 1)] at hle1
    have hzero1 : ν' {1} = 0 := by simpa [(ENNReal.ofReal_pos.mpr hα').ne'] using hle1
    have hlec := hmin'.le_apply h0_mem (MeasurableSet.singleton 1).compl
    rw [threeRegionKernel_of_le_zero (by norm_num) le_rfl,
      Measure.dirac_apply' _ (MeasurableSet.singleton 1).compl] at hlec
    have hzeroc : ν' ({1} : Set ℝ)ᶜ = 0 := by simpa [(ENNReal.ofReal_pos.mpr hα').ne'] using hlec
    have huniv : ν' univ = 0 := by
      rw [← union_compl_self ({1} : Set ℝ),
        measure_union disjoint_compl_right (MeasurableSet.singleton 1).compl, hzero1, hzeroc,
        add_zero]
    rw [measure_univ] at huniv
    exact one_ne_zero huniv
  have hmin2 : IsSmallSetDoeblinMinorized (threeRegionKernel ^ 2) {x | V x ≤ 9} (1 / 4)
      (Measure.dirac 2) :=
    isSmallSetDoeblinMinorized_iff.mpr ⟨by norm_num, inferInstance, fun x hx B _hB ↦ by
      simpa only [_root_.smul_apply, smul_eq_mul] using
        Measure.measure_mono_left (threeRegionKernel_sq_apply_mem hx) B⟩
  have hR : 2 * (2 : ℝ) / (1 - (1 / 2 : ℝ)) < 9 := by norm_num
  obtain ⟨π, hπ_prob, hπ_inv, hπ_uniq, hVπ, hVπ_le, M, hM, r, hr, hgeom⟩ :=
    existsUnique_invariant_geometric_ergodic_of_pow_drift_minorization hV hV0
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) ≤ 2) hR (by norm_num : (0 : ℝ) < 1 / 4) hdrift
      (by norm_num : 1 ≤ 2) hmin2
  exact ⟨threeRegionKernel, ‹_›, V, Measure.dirac 2, π, 1 / 2, 2, 9, 1 / 4, hV, hV0, hV_unbdd,
    by norm_num, by norm_num, by norm_num, hR, by norm_num, hdrift, hnot1, hmin2, hπ_prob, hπ_inv,
    hπ_uniq, hVπ, hVπ_le, M, hM, r, hr, hgeom⟩

/-- **Negative sharpness witness on `Bool`**: the periodic flip kernel `κ b = Measure.dirac (!b)`
is a Markov kernel satisfying one-step drift with `V ≡ 0`, `γ = 0`, `K = 0`, and admitting a
unique invariant probability measure `π = (1/2) δ_false + (1/2) δ_true`, yet it fails Doeblin
minorization at every power `m : ℕ` and fails total-variation convergence along even steps. -/
theorem exists_flip_kernel_drift_not_geometric_ergodic_bool :
    ∃ (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ) (π : Measure Bool),
      (∀ x : Bool, Integrable (fun _ : Bool ↦ (0 : ℝ)) (κ x) ∧
        ∫ _y, (0 : ℝ) ∂(κ x) ≤ 0 * (0 : ℝ) + 0) ∧
      IsProbabilityMeasure π ∧ κ.Invariant π ∧
      (∀ π' : Measure Bool, IsProbabilityMeasure π' → κ.Invariant π' → π' = π) ∧
      (∀ (m : ℕ) (α : ℝ) (ν : Measure Bool), 0 < α →
        ¬ IsSmallSetDoeblinMinorized (κ ^ m) Set.univ α ν) ∧
      (∀ n : ℕ, tvDist ((κ ^ (2 * n)) false) π = 1) := by
  let κ : Kernel Bool Bool := Kernel.deterministic Bool.not Measurable.of_discrete
  have : IsMarkovKernel κ := inferInstance
  let π : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac false + ENNReal.ofReal (1 / 2) • Measure.dirac true
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    simp only [π, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    norm_num [← ENNReal.ofReal_add]⟩
  have hκ_apply : ∀ b : Bool, κ b = Measure.dirac (!b) := fun b ↦
    Kernel.deterministic_apply Measurable.of_discrete b
  have hπ_inv : κ.Invariant π := by
    rw [Kernel.Invariant]
    ext B hB
    rw [Measure.bind_apply hB κ.aemeasurable]
    simp only [π, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, hκ_apply,
      Bool.not_false, Bool.not_true, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [add_comm]
  have hπ_uniq : ∀ π' : Measure Bool, IsProbabilityMeasure π' → κ.Invariant π' → π' = π := by
    intro π' hπ'_prob hπ'_inv
    have hbind_true : π' {true} = π' {false} := by
      have h1 := congrArg (fun m : Measure Bool ↦ m {true}) hπ'_inv.def
      rw [Measure.bind_apply (MeasurableSet.singleton true) κ.aemeasurable] at h1
      have hlint : ∫⁻ b, κ b {true} ∂π' = π' {false} := by
        have hind : (fun b : Bool ↦ κ b {true}) = ({false} : Set Bool).indicator 1 := by
          ext b; cases b <;> simp [hκ_apply]
        rw [hind, lintegral_indicator (MeasurableSet.singleton false)]; simp
      exact h1.symm.trans hlint
    have hsum : π' {false} + π' {true} = 1 := by
      have huniv : ({false} : Set Bool) ∪ {true} = Set.univ := by ext b; cases b <;> simp
      rw [← measure_univ (μ := π'), ← huniv, measure_union (by simp) (MeasurableSet.singleton true)]
    have hhalf : π' {false} = ENNReal.ofReal (1 / 2) := by
      have h2 : (2 : ℝ≥0∞) * π' {false} = 1 := by
        rw [two_mul]; nth_rw 2 [← hbind_true]; exact hsum
      have hne_top : π' {false} ≠ ∞ := measure_ne_top π' {false}
      have hreal : 2 * (π' {false}).toReal = 1 := by
        have := congrArg ENNReal.toReal h2; simpa [ENNReal.toReal_mul] using this
      rw [← ENNReal.ofReal_toReal hne_top, show (π' {false}).toReal = 1 / 2 by linarith]
    have hhalf_t : π' {true} = ENNReal.ofReal (1 / 2) := hbind_true.trans hhalf
    have hπf : π {false} = ENNReal.ofReal (1 / 2) := by simp [π]
    have hπt : π {true} = ENNReal.ofReal (1 / 2) := by simp [π]
    ext B _hB
    by_cases hbf : false ∈ B <;> by_cases hbt : true ∈ B
    · have hB_eq : B = univ := by ext b; cases b <;> simp [hbf, hbt]
      rw [hB_eq, measure_univ, measure_univ]
    · have hB_eq : B = {false} := by ext b; cases b <;> simp [hbf, hbt]
      rw [hB_eq, hhalf, hπf]
    · have hB_eq : B = {true} := by ext b; cases b <;> simp [hbf, hbt]
      rw [hB_eq, hhalf_t, hπt]
    · have hB_eq : B = ∅ := by ext b; cases b <;> simp [hbf, hbt]
      rw [hB_eq, measure_empty, measure_empty]
  have hpow_even : ∀ n : ℕ, κ ^ (2 * n) = Kernel.id := fun n ↦ by
    have h2 : κ ^ 2 = Kernel.id := by
      rw [pow_two]; ext x B _hB; change (κ ∘ₖ κ) x B = Kernel.id x B
      rw [Kernel.comp_apply, hκ_apply, Measure.dirac_bind κ.measurable, hκ_apply, Bool.not_not,
        Kernel.id_apply]
    rw [pow_mul, h2, ← Kernel.one_def, one_pow, Kernel.one_def]
  have hpow_odd : ∀ n : ℕ, κ ^ (2 * n + 1) = κ := fun n ↦ by
    rw [pow_succ, hpow_even, ← Kernel.one_def, one_mul]
  have hnot_min : ∀ (m : ℕ) (α : ℝ) (ν : Measure Bool), 0 < α →
      ¬ IsSmallSetDoeblinMinorized (κ ^ m) Set.univ α ν := by
    intro m α ν hα hmin
    have : IsProbabilityMeasure ν := hmin.isProbabilityMeasure
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have h0 := hmin.le_apply (mem_univ false) (MeasurableSet.singleton true)
      have h1 := hmin.le_apply (mem_univ true) (MeasurableSet.singleton true).compl
      rw [hpow_even, Kernel.id_apply] at h0 h1
      have ht : ν {true} = 0 := by simpa [(ENNReal.ofReal_pos.mpr hα).ne'] using h0
      have hc : ν ({true} : Set Bool)ᶜ = 0 := by simpa [(ENNReal.ofReal_pos.mpr hα).ne'] using h1
      have huniv : ν univ = 0 := by
        rw [← union_compl_self ({true} : Set Bool),
          measure_union disjoint_compl_right (MeasurableSet.singleton true).compl, ht, hc, add_zero]
      rw [measure_univ] at huniv; exact one_ne_zero huniv
    · have h0 := hmin.le_apply (mem_univ false) (MeasurableSet.singleton false)
      have h1 := hmin.le_apply (mem_univ true) (MeasurableSet.singleton false).compl
      rw [hpow_odd, hκ_apply] at h0 h1
      have hf : ν {false} = 0 := by simpa [(ENNReal.ofReal_pos.mpr hα).ne'] using h0
      have hc : ν ({false} : Set Bool)ᶜ = 0 := by simpa [(ENNReal.ofReal_pos.mpr hα).ne'] using h1
      have huniv : ν univ = 0 := by
        rw [← union_compl_self ({false} : Set Bool),
          measure_union disjoint_compl_right (MeasurableSet.singleton false).compl, hf, hc,
          add_zero]
      rw [measure_univ] at huniv; exact one_ne_zero huniv
  have hno_conv : ∀ n : ℕ, tvDist ((κ ^ (2 * n)) false) π = 1 := fun n ↦ by
    rw [hpow_even n, Kernel.id_apply, tvDist_dirac_left]
    have hπf : π.real {false} = 1 / 2 := by simp [Measure.real, π]
    rw [hπf]; norm_num
  exact ⟨κ, inferInstance, π, fun _ ↦ ⟨integrable_zero _ _ _, by simp⟩, hπ_prob, hπ_inv,
    hπ_uniq, hnot_min, hno_conv⟩

/-- **Positive compound Poisson exponential Lebesgue minorization witness on `ℝ`**: for any shift
`b ∈ [-1, 1]` and measurable set `E : Set ℝ`, pushing forward
`compoundPoissonMeasure 1 (expMeasure 1)` by `y ↦ b + y` minorizes
`ENNReal.ofReal (Real.exp (-4)) * volume (E ∩ [1, 2])`, with `volume [1, 2] = 1 > 0`. -/
theorem exists_compoundPoisson_expMeasure_affine_minorization_real :
    (0 : ℝ≥0∞) < volume (Icc (1 : ℝ) 2) ∧
      ∀ {b : ℝ}, b ∈ Icc (-1 : ℝ) 1 → ∀ {E : Set ℝ}, MeasurableSet E →
        ENNReal.ofReal (Real.exp (-4)) * volume (E ∩ Icc 1 2) ≤
          ((TauCeti.Probability.compoundPoissonMeasure 1 (expMeasure 1)).map (fun y ↦ b + y))
            E := by
  refine ⟨?_, fun {b} hb {E} hE ↦ ?_⟩
  · rw [Real.volume_Icc]; norm_num
  · set T : ℝ → ℝ := fun y ↦ b + 1 * y
    have hT : Measurable T := measurable_const.add (measurable_id.const_mul 1)
    have hT_eq : (fun y : ℝ ↦ b + y) = T := funext fun y ↦ by simp [T]
    have h1 : ENNReal.ofReal (1 * Real.exp (-1 * 3) / 1) * volume (E ∩ Icc 1 (1 + 1)) ≤
        ((expMeasure 1).map T) E :=
      expMeasure_affine_minorizes_volume_Icc (γ := 1) (s := 1) (B := 1) (Y_max := 3) (A := 1)
        (δ := 1) zero_lt_one zero_lt_one (by norm_num) (by norm_num) zero_lt_one hb hE
    have h2 : ENNReal.ofReal ((1 : ℝ) * Real.exp (-1)) * ((expMeasure 1).map T) E ≤
        ((TauCeti.Probability.compoundPoissonMeasure 1 (expMeasure 1)).map T) E := by
      rw [Measure.map_apply hT hE, Measure.map_apply hT hE]
      have hcp := compoundPoissonMeasure_ge_smul_expMeasure (1 : ℝ≥0) 1
      simpa only [_root_.smul_apply, smul_eq_mul, NNReal.coe_one] using
        Measure.measure_mono_left hcp (T ⁻¹' E)
    have hmul : ENNReal.ofReal (Real.exp (-4)) =
        ENNReal.ofReal ((1 : ℝ) * Real.exp (-1)) * ENNReal.ofReal (1 * Real.exp (-1 * 3) / 1) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; norm_num; rw [← Real.exp_add]; ring_nf
    rw [hT_eq]
    calc ENNReal.ofReal (Real.exp (-4)) * volume (E ∩ Icc 1 2)
        = ENNReal.ofReal ((1 : ℝ) * Real.exp (-1)) *
            (ENNReal.ofReal (1 * Real.exp (-1 * 3) / 1) * volume (E ∩ Icc 1 (1 + 1))) := by
          rw [hmul, mul_assoc, show (1 + 1 : ℝ) = 2 by norm_num]
      _ ≤ ENNReal.ofReal ((1 : ℝ) * Real.exp (-1)) * ((expMeasure 1).map T) E := by gcongr
      _ ≤ ((TauCeti.Probability.compoundPoissonMeasure 1 (expMeasure 1)).map T) E := h2

end Witnesses

end ProbabilityTheory

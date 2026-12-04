module

public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import PaperLib.Probability.StochasticProcess.Modification
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Finance.SimpleStrategy.Refinement

/-!
# Two-Sided Brownian Motion, Natural Increment Filtration, and Two-Sided Wiener Integral

This module develops two-sided real Brownian motion `IsTwoSidedBrownianReal W P` indexed by `ℝ`,
its canonical increment filtration `twoSidedFiltration W hW`, and the two-sided Paley–Wiener–Zygmund
real linear isometry `IsTwoSidedBrownianReal.wienerIntegralReal : Lp ℝ 2 volume →ₗᵢ[ℝ] Lp ℝ 2 P`
mapping each half-open interval indicator `1_{(a, b]}` (`a ≤ b` in `ℝ`) to the increment
`W b - W a`. We establish its centered Gaussian law, joint Gaussianity of arbitrary families of
Wiener integrals, the orthogonality–independence equivalence, compatibility with finite-horizon
one-sided Wiener integrals (`IsPreBrownianReal.wienerIntegralL2`), filtration adaptedness for
integrands supported on `(-∞, t]`, independence from the past σ-algebra `ℱ_v` for families of
integrands supported on `(v, ∞)`, and concrete existence of a two-sided Brownian motion on a
`[Nontrivial]` probability space.

## Main declarations

* `ProbabilityTheory.exists_measurable_continuous_modification`: upgrades any a.s. continuous,
  coordinatewise a.e. measurable real process on a separable first-countable index space to an
  everywhere continuous, strictly measurable modification preserving any a.s. path predicate held
  by the zero path.
* `ProbabilityTheory.IsTwoSidedBrownianReal`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.isProbabilityMeasure`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.aemeasurable`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.eval_zero_ae_eq_zero`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.integrable_eval`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.memLp_two`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.integral_eval`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.covariance_eval`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.isGaussianProcess`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.hasLaw_sub`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.toL2`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.coeFn_toL2`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.toL2_zero`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.inner_toL2`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.norm_toL2_sub_sq`: two-sided real Brownian motion
  predicate, Gaussian structure, covariance kernel, and `L²(P)` evaluation API.
* `ProbabilityTheory.twoSidedFiltration`,
  `ProbabilityTheory.twoSidedFiltration_def`,
  `ProbabilityTheory.twoSidedFiltration_apply`,
  `ProbabilityTheory.measurable_sub_twoSidedFiltration`,
  `ProbabilityTheory.stronglyMeasurable_sub_twoSidedFiltration`,
  `ProbabilityTheory.measurable_eval_twoSidedFiltration_of_zero`,
  `ProbabilityTheory.twoSidedFiltration_eq_iSup_comap_of_nonneg`: two-sided increment filtration
  on `ℝ` and its identification with `σ(W_s : s ≤ t)` on `[0, ∞)` when `W 0 = 0`.
* `ProbabilityTheory.IsTwoSidedBrownianReal.wienerIntegralReal`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.wienerIntegralReal_indicatorConstLp_Ioc`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.wienerIntegralReal_indicatorConstLp_Ioc_of_le`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.coeFn_wienerIntegralReal_indicatorConstLp_Ioc_of_le`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.eq_wienerIntegralReal_of_indicatorConstLp_Ioc`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.norm_wienerIntegralReal`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.inner_wienerIntegralReal`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.integral_wienerIntegralReal_eq_zero`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.covariance_wienerIntegralReal`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.variance_wienerIntegralReal`: two-sided Wiener
  isometry, interval-indicator characterization, uniqueness, and moment identities.
* `ProbabilityTheory.IsTwoSidedBrownianReal.hasLaw_wienerIntegralReal`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.hasGaussianLaw_wienerIntegralReal`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.hasGaussianLaw_prod_wienerIntegralReal`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.hasGaussianLaw_pi_wienerIntegralReal`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.isGaussianProcess_wienerIntegralReal`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.indepFun_wienerIntegralReal_iff`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.iIndepFun_wienerIntegralReal_of_inner_eq_zero`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.aestronglyMeasurable_wienerIntegralReal_of_zero_Ioi`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.indep_family_wienerIntegralReal_of_zero_Iic`,
  `ProbabilityTheory.IsTwoSidedBrownianReal.indep_wienerIntegralReal_of_zero_Iic`:
  Gaussian laws, orthogonality–independence equivalence, adaptedness, and past-independence.
* `ProbabilityTheory.exists_isTwoSidedBrownianReal`: concrete existence of a two-sided Brownian
  motion on a `[Nontrivial]` probability space.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open TauCeti.Probability TauCeti.Finance
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### Measurable upgrade of continuous modifications on separable index spaces -/

section MeasurableUpgrade

variable {T Ω : Type*} [TopologicalSpace T] [SeparableSpace T] [FirstCountableTopology T]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Any process `X : T → Ω → ℝ` on a separable first-countable index space whose sample paths are
`P`-almost surely continuous, satisfy a path property `Good` (also satisfied by the zero path)
`P`-almost surely, and are coordinatewise `P`-a.e. measurable admits an everywhere continuous,
strictly coordinatewise measurable `P`-modification `Y` whose paths everywhere satisfy `Good`. -/
theorem exists_measurable_continuous_modification {X : T → Ω → ℝ}
    {Good : (T → ℝ) → Prop} (hGood0 : Good (fun _ ↦ 0))
    (hX_good : ∀ᵐ ω ∂P, Good (X · ω))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hX_meas : ∀ t : T, AEMeasurable (X t) P) :
    ∃ Y : T → Ω → ℝ, IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ t, Measurable (Y t)) ∧ (∀ ω, Good (Y · ω)) := by
  classical
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense T
  let g : D → Ω → ℝ := fun q ↦ (hX_meas q.1).mk (X q.1)
  have hg_meas (q : D) : Measurable (g q) := (hX_meas q.1).measurable_mk
  have hg_ae (q : D) : X q.1 =ᵐ[P] g q := (hX_meas q.1).ae_eq_mk
  have : Countable D := hD_count.to_subtype
  have hgood_ae : ∀ᵐ ω ∂P, Continuous (X · ω) ∧ Good (X · ω) ∧ ∀ q : D, X q.1 ω = g q ω := by
    filter_upwards [hX_cont, hX_good, ae_all_iff.mpr hg_ae] with ω hωc hωp hωg
    exact ⟨hωc, hωp, hωg⟩
  have hnull : P {ω | Continuous (X · ω) ∧ Good (X · ω) ∧ ∀ q : D, X q.1 ω = g q ω}ᶜ = 0 :=
    ae_iff.mp hgood_ae
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  let A : Set Ω := Nᶜ
  have hA_meas : MeasurableSet A := hN_meas.compl
  have hA_ae : ∀ᵐ ω ∂P, ω ∈ A := by
    rw [ae_iff]
    simpa [A] using hN_zero
  have hA_good : ∀ ω ∈ A, Continuous (X · ω) ∧ Good (X · ω) ∧ ∀ q : D, X q.1 ω = g q ω := by
    intro ω hω
    by_contra hnot
    exact hω (hN_sub hnot)
  let Y : T → Ω → ℝ := fun t ω ↦ if ω ∈ A then X t ω else 0
  refine ⟨Y, isModification_iff.mpr fun t ↦ ?_, fun ω ↦ ?_, fun t ↦ ?_, fun ω ↦ ?_⟩
  · filter_upwards [hA_ae] with ω hω
    simp [Y, hω]
  · by_cases hω : ω ∈ A
    · simpa [Y, hω] using (hA_good ω hω).1
    · simpa [Y, hω] using (continuous_const : Continuous fun _ : T ↦ (0 : ℝ))
  · obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hD_dense t)
    let fseq : ℕ → Ω → ℝ := fun n ω ↦ if ω ∈ A then g ⟨u n, hu_mem n⟩ ω else 0
    have hfseq_meas (n : ℕ) : Measurable (fseq n) :=
      Measurable.ite hA_meas (hg_meas ⟨u n, hu_mem n⟩) measurable_const
    refine measurable_of_tendsto_metrizable hfseq_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hω : ω ∈ A
    · have hEq : ∀ n, fseq n ω = X (u n) ω := fun n ↦ by
        simp only [fseq, hω, ↓reduceIte]
        exact ((hA_good ω hω).2.2 ⟨u n, hu_mem n⟩).symm
      have htend : Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (X t ω)) :=
        ((hA_good ω hω).1.tendsto t).comp hu_tend
      simpa only [Y, hω, ↓reduceIte, hEq] using htend
    · simp [fseq, Y, hω]
  · by_cases hω : ω ∈ A
    · simpa [Y, hω] using (hA_good ω hω).2.1
    · simpa [Y, hω] using hGood0

end MeasurableUpgrade

/-! ### Two-sided Brownian motion and natural increment filtration -/

section TwoSidedBrownianDef

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A real-valued stochastic process `W : ℝ → Ω → ℝ` on `(Ω, P)` is a **two-sided real Brownian
motion** if each coordinate `W t` is measurable, its sample paths are `P`-almost surely continuous
on `ℝ`, and its positive-time branch `W₊(t) = W(t)` and negative-time branch `W₋(t) = W(-t)`
(`t : ℝ≥0`) are independent standard Brownian motions (`IsBrownianReal`). -/
structure IsTwoSidedBrownianReal (W : ℝ → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop where
  /-- Each coordinate `W t` is measurable. -/
  measurable_eval : ∀ t : ℝ, Measurable (W t)
  /-- Sample paths `t ↦ W t ω` are `P`-almost surely continuous on `ℝ`. -/
  ae_continuous : ∀ᵐ ω ∂P, Continuous (W · ω)
  /-- The nonnegative-time branch `t ↦ W (t : ℝ)` is a standard Brownian motion. -/
  isBrownianReal_pos : IsBrownianReal (fun (t : ℝ≥0) ω ↦ W (t : ℝ) ω) P
  /-- The nonpositive-time branch `t ↦ W (-(t : ℝ))` is a standard Brownian motion. -/
  isBrownianReal_neg : IsBrownianReal (fun (t : ℝ≥0) ω ↦ W (-(t : ℝ)) ω) P
  /-- The positive-time and negative-time branches are stochastically independent. -/
  indepFun_pos_neg :
    IndepFun (fun ω (t : ℝ≥0) ↦ W (t : ℝ) ω) (fun ω (t : ℝ≥0) ↦ W (-(t : ℝ)) ω) P

namespace IsTwoSidedBrownianReal

variable {W : ℝ → Ω → ℝ} {P : Measure Ω}

/-- The underlying measure `P` of a two-sided Brownian motion is a probability measure. -/
theorem isProbabilityMeasure (hW : IsTwoSidedBrownianReal W P) : IsProbabilityMeasure P :=
  hW.isBrownianReal_pos.isGaussianProcess.isProbabilityMeasure

/-- Each coordinate `W t` of a two-sided Brownian motion is `P`-a.e. measurable. -/
theorem aemeasurable (hW : IsTwoSidedBrownianReal W P) (t : ℝ) : AEMeasurable (W t) P :=
  (hW.measurable_eval t).aemeasurable

/-- A two-sided Brownian motion vanishes at time `0` `P`-almost surely. -/
theorem eval_zero_ae_eq_zero (hW : IsTwoSidedBrownianReal W P) : ∀ᵐ ω ∂P, W 0 ω = 0 := by
  simpa using hW.isBrownianReal_pos.eval_zero_ae_eq_zero

/-- Each coordinate `W t` is integrable under `P`. -/
theorem integrable_eval (hW : IsTwoSidedBrownianReal W P) (t : ℝ) : Integrable (W t) P := by
  rcases le_or_gt 0 t with ht | ht
  · have hEq : (fun ω ↦ W (t.toNNReal : ℝ) ω) = W t := funext fun ω ↦ by
      rw [Real.coe_toNNReal t ht]
    exact hEq ▸ hW.isBrownianReal_pos.integrable_eval t.toNNReal
  · have hEq : (fun ω ↦ W (-((-t).toNNReal : ℝ)) ω) = W t := funext fun ω ↦ by
      rw [Real.coe_toNNReal (-t) (by linarith), neg_neg]
    exact hEq ▸ hW.isBrownianReal_neg.integrable_eval (-t).toNNReal

/-- Each coordinate `W t` belongs to `L²(P)`. -/
theorem memLp_two (hW : IsTwoSidedBrownianReal W P) (t : ℝ) : MemLp (W t) 2 P := by
  rcases le_or_gt 0 t with ht | ht
  · have hEq : (fun ω ↦ W (t.toNNReal : ℝ) ω) = W t := funext fun ω ↦ by
      rw [Real.coe_toNNReal t ht]
    exact hEq ▸ (hW.isBrownianReal_pos.isGaussianProcess.hasGaussianLaw_eval t.toNNReal).memLp_two
  · have hEq : (fun ω ↦ W (-((-t).toNNReal : ℝ)) ω) = W t := funext fun ω ↦ by
      rw [Real.coe_toNNReal (-t) (by linarith), neg_neg]
    exact hEq ▸
      (hW.isBrownianReal_neg.isGaussianProcess.hasGaussianLaw_eval (-t).toNNReal).memLp_two

/-- Each coordinate `W t` has zero expectation under `P`. -/
@[simp]
theorem integral_eval (hW : IsTwoSidedBrownianReal W P) (t : ℝ) : ∫ ω, W t ω ∂P = 0 := by
  rcases le_or_gt 0 t with ht | ht
  · have hEq : (fun ω ↦ W (t.toNNReal : ℝ) ω) = W t := funext fun ω ↦ by
      rw [Real.coe_toNNReal t ht]
    simpa only [← hEq] using hW.isBrownianReal_pos.integral_eval t.toNNReal
  · have hEq : (fun ω ↦ W (-((-t).toNNReal : ℝ)) ω) = W t := funext fun ω ↦ by
      rw [Real.coe_toNNReal (-t) (by linarith), neg_neg]
    simpa only [← hEq] using hW.isBrownianReal_neg.integral_eval (-t).toNNReal

/-- Covariance of a two-sided Brownian motion: `cov[W s, W t; P] = (|s| + |t| - |t - s|) / 2`. -/
theorem covariance_eval (hW : IsTwoSidedBrownianReal W P) (s t : ℝ) :
    cov[W s, W t; P] = (|s| + |t| - |t - s|) / 2 := by
  have := hW.isProbabilityMeasure
  rcases le_or_gt 0 s with hs | hs <;> rcases le_or_gt 0 t with ht | ht
  · have h := hW.isBrownianReal_pos.covariance_eval s.toNNReal t.toNNReal
    rw [Real.coe_toNNReal s hs, Real.coe_toNNReal t ht, NNReal.coe_min,
      Real.coe_toNNReal s hs, Real.coe_toNNReal t ht] at h
    rw [h, abs_of_nonneg hs, abs_of_nonneg ht]
    rcases le_total s t with hst | hts
    · rw [min_eq_left hst, abs_of_nonneg (sub_nonneg.mpr hst)]; ring
    · rw [min_eq_right hts, abs_of_nonpos (sub_nonpos.mpr hts)]; ring
  · have hind : IndepFun (W s) (W t) P := by
      have h1 := hW.indepFun_pos_neg.comp (measurable_pi_apply s.toNNReal)
        (measurable_pi_apply (-t).toNNReal)
      have hfs : ((fun f : ℝ≥0 → ℝ ↦ f s.toNNReal) ∘ fun ω (r : ℝ≥0) ↦ W (r : ℝ) ω) = W s :=
        funext fun ω ↦ by simp [Real.coe_toNNReal s hs]
      have hft : ((fun f : ℝ≥0 → ℝ ↦ f (-t).toNNReal) ∘ fun ω (r : ℝ≥0) ↦ W (-(r : ℝ)) ω) =
          W t := funext fun ω ↦ by
        simp [Function.comp_apply, Real.coe_toNNReal (-t) (by linarith)]
      rwa [hfs, hft] at h1
    rw [hind.covariance_eq_zero (hW.memLp_two s) (hW.memLp_two t),
      abs_of_nonneg hs, abs_of_neg ht, abs_of_neg (by linarith)]; ring
  · have hind : IndepFun (W t) (W s) P := by
      have h1 := hW.indepFun_pos_neg.comp (measurable_pi_apply t.toNNReal)
        (measurable_pi_apply (-s).toNNReal)
      have hft : ((fun f : ℝ≥0 → ℝ ↦ f t.toNNReal) ∘ fun ω (r : ℝ≥0) ↦ W (r : ℝ) ω) = W t :=
        funext fun ω ↦ by simp [Real.coe_toNNReal t ht]
      have hfs : ((fun f : ℝ≥0 → ℝ ↦ f (-s).toNNReal) ∘ fun ω (r : ℝ≥0) ↦ W (-(r : ℝ)) ω) =
          W s := funext fun ω ↦ by
        simp [Function.comp_apply, Real.coe_toNNReal (-s) (by linarith)]
      rwa [hft, hfs] at h1
    rw [covariance_comm, hind.covariance_eq_zero (hW.memLp_two t) (hW.memLp_two s),
      abs_of_neg hs, abs_of_nonneg ht, abs_of_pos (by linarith)]; ring
  · have hs' : -(((-s).toNNReal : ℝ≥0) : ℝ) = s := by
      rw [Real.coe_toNNReal (-s) (by linarith)]; ring
    have ht' : -(((-t).toNNReal : ℝ≥0) : ℝ) = t := by
      rw [Real.coe_toNNReal (-t) (by linarith)]; ring
    have h := hW.isBrownianReal_neg.covariance_eval (-s).toNNReal (-t).toNNReal
    rw [hs', ht', NNReal.coe_min, Real.coe_toNNReal (-s) (by linarith),
      Real.coe_toNNReal (-t) (by linarith)] at h
    rw [h, abs_of_neg hs, abs_of_neg ht]
    rcases le_total s t with hst | hts
    · rw [min_eq_right (by linarith), abs_of_nonneg (sub_nonneg.mpr hst)]; ring
    · rw [min_eq_left (by linarith), abs_of_nonpos (sub_nonpos.mpr hts)]; ring

/-- A two-sided Brownian motion is a Gaussian process on `ℝ`. -/
theorem isGaussianProcess (hW : IsTwoSidedBrownianReal W P) : IsGaussianProcess W P where
  hasGaussianLaw I := by
    classical
    have := hW.isProbabilityMeasure
    let Ipos : Finset ℝ≥0 := I.image fun t ↦ t.toNNReal
    let Ineg : Finset ℝ≥0 := I.image fun t ↦ (-t).toNNReal
    have hGpos : HasGaussianLaw (fun ω ↦ Ipos.restrict (fun t : ℝ≥0 ↦ W (t : ℝ) ω)) P :=
      hW.isBrownianReal_pos.isGaussianProcess.hasGaussianLaw Ipos
    have hGneg : HasGaussianLaw (fun ω ↦ Ineg.restrict (fun t : ℝ≥0 ↦ W (-(t : ℝ)) ω)) P :=
      hW.isBrownianReal_neg.isGaussianProcess.hasGaussianLaw Ineg
    have hind : IndepFun (fun ω ↦ Ipos.restrict (fun t : ℝ≥0 ↦ W (t : ℝ) ω))
        (fun ω ↦ Ineg.restrict (fun t : ℝ≥0 ↦ W (-(t : ℝ)) ω)) P :=
      hW.indepFun_pos_neg.comp (Finset.measurable_restrict Ipos) (Finset.measurable_restrict Ineg)
    have hGpair := hind.hasGaussianLaw hGpos hGneg
    let L : (Ipos → ℝ) × (Ineg → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun := fun p t ↦
          if 0 ≤ t.1 then p.1 ⟨t.1.toNNReal, Finset.mem_image_of_mem _ t.2⟩
          else p.2 ⟨(-t.1).toNNReal, Finset.mem_image_of_mem _ t.2⟩
        map_add' := fun x y ↦ by
          ext t; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl
        map_smul' := fun c x ↦ by
          ext t; simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
          split_ifs <;> rfl
        cont := continuous_pi fun t ↦ by split_ifs <;> fun_prop }
    have hEq : (fun ω ↦ I.restrict (W · ω)) =
        L ∘ (fun ω ↦ (Ipos.restrict (fun t : ℝ≥0 ↦ W (t : ℝ) ω),
          Ineg.restrict (fun t : ℝ≥0 ↦ W (-(t : ℝ)) ω))) := by
      ext ω t
      simp only [Function.comp_apply, Finset.restrict_def, L, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with ht
      · rw [Real.coe_toNNReal t.1 ht]
      · push Not at ht
        rw [Real.coe_toNNReal (-t.1) (by linarith), neg_neg]
    rw [hEq]
    exact hGpair.map L

/-- Increment law of a two-sided Brownian motion: `W t - W s ∼ N(0, |t - s|)`. -/
theorem hasLaw_sub (hW : IsTwoSidedBrownianReal W P) (s t : ℝ) :
    HasLaw (W t - W s) (gaussianReal 0 |t - s|.toNNReal) P := by
  have := hW.isProbabilityMeasure
  have hG : HasGaussianLaw (W t - W s) P := hW.isGaussianProcess.hasGaussianLaw_sub
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal]
  have hmean : ∫ ω, (W t - W s) ω ∂P = 0 := by
    change ∫ ω, (W t ω - W s ω) ∂P = 0
    rw [integral_sub (hW.integrable_eval t) (hW.integrable_eval s),
      hW.integral_eval t, hW.integral_eval s, sub_self]
  have hvar : Var[W t - W s; P] = |t - s| := by
    rw [variance_sub (hW.memLp_two t) (hW.memLp_two s),
      ← covariance_self (hW.aemeasurable t), ← covariance_self (hW.aemeasurable s),
      hW.covariance_eval t t, hW.covariance_eval s s, hW.covariance_eval t s]
    simp only [sub_self, abs_zero, abs_sub_comm s t]
    ring
  rw [hmean, hvar]

/-- Native `L²(P)` evaluation class of a two-sided Brownian motion at real time `t : ℝ`. -/
def toL2 (hW : IsTwoSidedBrownianReal W P) (t : ℝ) : Lp ℝ 2 P :=
  (hW.memLp_two t).toLp (W t)

/-- `hW.toL2 t` represents `W t` `P`-almost everywhere. -/
theorem coeFn_toL2 (hW : IsTwoSidedBrownianReal W P) (t : ℝ) : ⇑(hW.toL2 t) =ᵐ[P] W t :=
  MemLp.coeFn_toLp _

/-- Inner product of two-sided Brownian `L²(P)` evaluation classes. -/
@[simp, grind =]
theorem inner_toL2 (hW : IsTwoSidedBrownianReal W P) (s t : ℝ) :
    ⟪hW.toL2 s, hW.toL2 t⟫_ℝ = (|s| + |t| - |t - s|) / 2 := by
  have := hW.isProbabilityMeasure
  rw [L2.inner_def]
  simp only [RCLike.inner_apply, conj_trivial]
  have h1 : (∫ ω, hW.toL2 t ω * hW.toL2 s ω ∂P) = ∫ ω, W t ω * W s ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hW.coeFn_toL2 t, hW.coeFn_toL2 s] with ω ht hs
    rw [ht, hs]
  rw [h1]
  have hcov := covariance_eq_sub (hW.memLp_two t) (hW.memLp_two s)
  rw [hW.integral_eval t, hW.integral_eval s, mul_zero, sub_zero, covariance_comm,
    hW.covariance_eval s t] at hcov
  exact hcov.symm

/-- At time `0`, `hW.toL2 0 = 0` in `Lp ℝ 2 P`. -/
@[simp, grind =]
theorem toL2_zero (hW : IsTwoSidedBrownianReal W P) : hW.toL2 0 = 0 := by
  apply norm_eq_zero.mp
  have h := hW.inner_toL2 0 0
  rw [real_inner_self_eq_norm_sq, abs_zero, sub_self, abs_zero] at h
  nlinarith

/-- Squared `L²(P)` distance between two-sided Brownian evaluations equals `|t - s|`. -/
theorem norm_toL2_sub_sq (hW : IsTwoSidedBrownianReal W P) (s t : ℝ) :
    ‖hW.toL2 t - hW.toL2 s‖ ^ 2 = |t - s| := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, hW.inner_toL2, sub_self, abs_zero, abs_sub_comm s t]
  ring

private lemma inner_toL2_sub_eq_zero (hW : IsTwoSidedBrownianReal W P)
    {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ⟪hW.toL2 b - hW.toL2 a, hW.toL2 d - hW.toL2 c⟫_ℝ = 0 := by
  simp only [inner_sub_left, inner_sub_right, hW.inner_toL2]
  have h1 : |d - b| = d - b := abs_of_nonneg (by linarith)
  have h2 : |c - b| = c - b := abs_of_nonneg (by linarith)
  have h3 : |d - a| = d - a := abs_of_nonneg (by linarith)
  have h4 : |c - a| = c - a := abs_of_nonneg (by linarith)
  rw [h1, h2, h3, h4]
  ring

end IsTwoSidedBrownianReal

/-- The **canonical two-sided increment filtration** of a real-valued measurable process
`W : ℝ → Ω → ℝ`: at time `t : ℝ`, `twoSidedFiltration W hW t` is the σ-algebra generated by all
increments `W b - W a` with `a ≤ b ≤ t`. For `t ≥ 0` and `W 0 = 0`, this coincides with
`σ(W_s : s ≤ t)`, while for all `t ∈ ℝ` (positive or negative) future increments remain independent
of the past filtration. -/
@[expose] def twoSidedFiltration (W : ℝ → Ω → ℝ) (hW : ∀ t : ℝ, Measurable (W t)) :
    Filtration ℝ mΩ where
  seq t := ⨆ (a : ℝ) (b : ℝ) (_ : a ≤ b) (_ : b ≤ t),
    MeasurableSpace.comap (fun ω ↦ W b ω - W a ω) inferInstance
  mono' _ _ hst :=
    iSup₂_le fun a b ↦ iSup₂_le fun hab hbs ↦
      le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le (hbs.trans hst) le_rfl)))
  le' _ := iSup₂_le fun a b ↦ iSup₂_le fun _ _ ↦ ((hW b).sub (hW a)).comap_le

/-- Definitional formula for `twoSidedFiltration`. -/
theorem twoSidedFiltration_def (W : ℝ → Ω → ℝ) (hW : ∀ t : ℝ, Measurable (W t)) (t : ℝ) :
    twoSidedFiltration W hW t =
      ⨆ (a : ℝ) (b : ℝ) (_ : a ≤ b) (_ : b ≤ t),
        MeasurableSpace.comap (fun ω ↦ W b ω - W a ω) inferInstance := rfl

/-- Evaluation formula for `twoSidedFiltration` at time `t : ℝ`. -/
@[grind =]
theorem twoSidedFiltration_apply (W : ℝ → Ω → ℝ) (hW : ∀ t : ℝ, Measurable (W t)) (t : ℝ) :
    twoSidedFiltration W hW t =
      ⨆ (a : ℝ) (b : ℝ) (_ : a ≤ b) (_ : b ≤ t),
        MeasurableSpace.comap (fun ω ↦ W b ω - W a ω) inferInstance := rfl

/-- Every increment `W b - W a` with `a ≤ b ≤ t` is measurable with respect to
`twoSidedFiltration W hW t`. -/
theorem measurable_sub_twoSidedFiltration (W : ℝ → Ω → ℝ) (hW : ∀ t : ℝ, Measurable (W t))
    {a b t : ℝ} (hab : a ≤ b) (hbt : b ≤ t) :
    Measurable[twoSidedFiltration W hW t] (fun ω ↦ W b ω - W a ω) := by
  rw [measurable_iff_comap_le, twoSidedFiltration_apply]
  exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab (le_iSup_of_le hbt le_rfl)))

/-- Every increment `W b - W a` with `a ≤ b ≤ t` is strongly measurable with respect to
`twoSidedFiltration W hW t`. -/
theorem stronglyMeasurable_sub_twoSidedFiltration (W : ℝ → Ω → ℝ) (hW : ∀ t : ℝ, Measurable (W t))
    {a b t : ℝ} (hab : a ≤ b) (hbt : b ≤ t) :
    StronglyMeasurable[twoSidedFiltration W hW t] (fun ω ↦ W b ω - W a ω) :=
  (measurable_sub_twoSidedFiltration W hW hab hbt).stronglyMeasurable

/-- When `W 0 = 0` everywhere and `0 ≤ t`, every evaluation `W s` (`s ≤ t`) is measurable with
respect to `twoSidedFiltration W hW t`. -/
theorem measurable_eval_twoSidedFiltration_of_zero (W : ℝ → Ω → ℝ)
    (hW : ∀ t : ℝ, Measurable (W t)) (h0 : ∀ ω, W 0 ω = 0) {s t : ℝ} (ht : 0 ≤ t) (hst : s ≤ t) :
    Measurable[twoSidedFiltration W hW t] (W s) := by
  rcases le_or_gt 0 s with hs | hs
  · have hEq : W s = fun ω ↦ W s ω - W 0 ω := funext fun ω ↦ by simp [h0 ω]
    rw [hEq]
    exact measurable_sub_twoSidedFiltration W hW hs hst
  · have hEq : W s = fun ω ↦ -(W 0 ω - W s ω) := funext fun ω ↦ by simp [h0 ω]
    rw [hEq]
    exact (measurable_sub_twoSidedFiltration W hW hs.le ht).neg

/-- For `t ≥ 0` and `W 0 = 0` everywhere, `twoSidedFiltration W hW t` coincides with the standard
coordinate past σ-algebra `⨆ (s ≤ t), comap (W s)`. -/
theorem twoSidedFiltration_eq_iSup_comap_of_nonneg (W : ℝ → Ω → ℝ)
    (hW : ∀ t : ℝ, Measurable (W t)) (h0 : ∀ ω, W 0 ω = 0) {t : ℝ} (ht : 0 ≤ t) :
    twoSidedFiltration W hW t =
      ⨆ (s : ℝ) (_ : s ≤ t), MeasurableSpace.comap (W s) inferInstance := by
  apply le_antisymm
  · rw [twoSidedFiltration_apply]
    refine iSup₂_le fun a b ↦ iSup₂_le fun hab hbt ↦ ?_
    rw [← measurable_iff_comap_le]
    have hm_b : Measurable[⨆ (s : ℝ) (_ : s ≤ t), MeasurableSpace.comap (W s) inferInstance]
        (W b) := by
      rw [measurable_iff_comap_le]
      exact le_iSup_of_le b (le_iSup_of_le hbt le_rfl)
    have hm_a : Measurable[⨆ (s : ℝ) (_ : s ≤ t), MeasurableSpace.comap (W s) inferInstance]
        (W a) := by
      rw [measurable_iff_comap_le]
      exact le_iSup_of_le a (le_iSup_of_le (hab.trans hbt) le_rfl)
    exact hm_b.sub hm_a
  · refine iSup₂_le fun s hst ↦ ?_
    rw [← measurable_iff_comap_le]
    exact measurable_eval_twoSidedFiltration_of_zero W hW h0 ht hst

end TwoSidedBrownianDef

/-! ### Two-sided Paley–Wiener–Zygmund linear isometry -/

namespace IsTwoSidedBrownianReal

section WienerConstruction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ → Ω → ℝ}

private lemma volume_Ioc_ne_top (a b : ℝ) : (volume : Measure ℝ) (Ioc a b) ≠ ∞ := by
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

private lemma smul_indicatorConstLp_one_real {s : Set ℝ} (hs : MeasurableSet s)
    (hμs : (volume : Measure ℝ) s ≠ ∞) (c : ℝ) :
    c • indicatorConstLp (μ := (volume : Measure ℝ)) 2 hs hμs (1 : ℝ) =
      indicatorConstLp (μ := (volume : Measure ℝ)) 2 hs hμs c := by
  apply Lp.ext
  filter_upwards [
    Lp.coeFn_smul c (indicatorConstLp (μ := (volume : Measure ℝ)) 2 hs hμs (1 : ℝ)),
    indicatorConstLp_coeFn (μ := (volume : Measure ℝ)) (p := 2) (hs := hs) (hμs := hμs)
      (c := (1 : ℝ)),
    indicatorConstLp_coeFn (μ := (volume : Measure ℝ)) (p := 2) (hs := hs) (hμs := hμs) (c := c)]
    with x hx1 hx2 hx3
  rw [hx1, hx3]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hx2]
  by_cases hxs : x ∈ s <;> simp [hxs]

private lemma dense_span_indicatorConstLp_Ioc_real :
    (Submodule.span ℝ {g : Lp ℝ 2 (volume : Measure ℝ) | ∃ a b : ℝ,
      g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc
        (volume_Ioc_ne_top a b) 1}).topologicalClosure = ⊤ := by
  let S : Set (Set ℝ) := {s | ∃ a b : ℝ, s = Ioc a b}
  have hgen : Real.measurableSpace = MeasurableSpace.generateFrom S := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ioc ℝ]
      apply MeasurableSpace.generateFrom_le
      rintro s ⟨a, b, _, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨a, b, rfl⟩
    · apply MeasurableSpace.generateFrom_le
      rintro s ⟨a, b, rfl⟩
      exact measurableSet_Ioc
  have hpi : IsPiSystem S := by
    rintro u ⟨a, b, rfl⟩ v ⟨c, d, rfl⟩ _
    exact ⟨max a c, min b d, Ioc_inter_Ioc⟩
  have hcover : IsCountablySpanning S := by
    refine ⟨fun n : ℕ ↦ Ioc (-(n : ℝ)) (n : ℝ), fun n ↦ ⟨-(n : ℝ), (n : ℝ), rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    refine ⟨n, ?_, ?_⟩
    · linarith [neg_abs_le x]
    · exact (le_abs_self x).trans hn.le
  have hfin : ∀ s ∈ S, (volume : Measure ℝ) s ≠ ∞ := by
    rintro s ⟨a, b, rfl⟩
    exact volume_Ioc_ne_top a b
  have hd := TauCeti.topologicalClosure_span_indicatorConstLp_eq_top_of_isPiSystem
    hgen hpi hcover hfin
  apply top_unique
  rw [← hd]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro g ⟨s, ⟨a, b, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨a, b, rfl⟩

private lemma norm_sum_smul_toL2_sub_sq_real (hW : IsTwoSidedBrownianReal W P)
    {τ : ℕ → ℝ} {n : ℕ} (hτ : MonotoneOn τ (Iic n)) (c : ℕ → ℝ) :
    ‖∑ j ∈ Finset.range n, c j • (hW.toL2 (τ (j + 1)) - hW.toL2 (τ j))‖ ^ 2 =
      ∑ j ∈ Finset.range n, c j ^ 2 * (τ (j + 1) - τ j) := by
  have hstep (j : ℕ) (hj : j < n) : τ j ≤ τ (j + 1) :=
    hτ hj.le (Nat.succ_le_of_lt hj) (Nat.le_succ j)
  let v : ℕ → Lp ℝ 2 P := fun j ↦
    if j < n then c j • (hW.toL2 (τ (j + 1)) - hW.toL2 (τ j)) else 0
  have hsum : (∑ j ∈ Finset.range n, c j • (hW.toL2 (τ (j + 1)) - hW.toL2 (τ j))) =
      ∑ j ∈ Finset.range n, v j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [v, Finset.mem_range.mp hj]
  have horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0 := by
    intro i j hij
    by_cases hi : i < n
    · by_cases hj : j < n
      · simp only [v, hi, hj, ↓reduceIte, inner_smul_left, inner_smul_right, starRingEnd_apply,
          star_trivial]
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · have hmid : τ (i + 1) ≤ τ j :=
            hτ (Nat.succ_le_of_lt hi) hj.le (Nat.succ_le_of_lt hlt)
          rw [hW.inner_toL2_sub_eq_zero (hstep i hi) hmid (hstep j hj), mul_zero, mul_zero]
        · have hmid : τ (j + 1) ≤ τ i :=
            hτ (Nat.succ_le_of_lt hj) hi.le (Nat.succ_le_of_lt hlt)
          rw [real_inner_comm, hW.inner_toL2_sub_eq_zero (hstep j hj) hmid (hstep i hi),
            mul_zero, mul_zero]
      · simp [v, hj]
    · simp [v, hi]
  rw [hsum, TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (horth.set_pairwise _)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  simp only [v, hjn, ↓reduceIte, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    hW.norm_toL2_sub_sq]
  rw [abs_of_nonneg (sub_nonneg.mpr (hstep j hjn))]

private lemma norm_sum_indicatorConstLp_sq_real {τ : ℕ → ℝ} {n : ℕ}
    (hτ : MonotoneOn τ (Iic n)) (c : ℕ → ℝ) :
    ‖∑ j ∈ Finset.range n, indicatorConstLp (μ := (volume : Measure ℝ)) 2
      (s := Ioc (τ j) (τ (j + 1))) measurableSet_Ioc (volume_Ioc_ne_top _ _) (c j)‖ ^ 2 =
      ∑ j ∈ Finset.range n, c j ^ 2 * (τ (j + 1) - τ j) := by
  let w : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun j ↦
    if j < n then indicatorConstLp 2 (s := Ioc (τ j) (τ (j + 1)))
      measurableSet_Ioc (volume_Ioc_ne_top _ _) (c j) else 0
  have hw_sum : (∑ j ∈ Finset.range n, indicatorConstLp (μ := (volume : Measure ℝ)) 2
      (s := Ioc (τ j) (τ (j + 1))) measurableSet_Ioc (volume_Ioc_ne_top _ _) (c j)) =
      ∑ j ∈ Finset.range n, w j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [w, Finset.mem_range.mp hj]
  have horth : Pairwise fun i j ↦ ⟪w i, w j⟫_ℝ = 0 := by
    intro i j hij
    by_cases hi : i < n
    · by_cases hj : j < n
      · simp only [w, hi, hj, ↓reduceIte]
        have hdisj : Disjoint (Ioc (τ i) (τ (i + 1))) (Ioc (τ j) (τ (j + 1))) := by
          rcases lt_or_gt_of_ne hij with hlt | hlt
          · exact Set.disjoint_left.mpr fun s hsi hsj ↦
              hsj.1.not_ge (hsi.2.trans (hτ (Nat.succ_le_of_lt hi) hj.le (Nat.succ_le_of_lt hlt)))
          · exact Set.disjoint_left.mpr fun s hsi hsj ↦
              hsi.1.not_ge (hsj.2.trans (hτ (Nat.succ_le_of_lt hj) hi.le (Nat.succ_le_of_lt hlt)))
        rw [L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioc measurableSet_Ioc
            (hμs := volume_Ioc_ne_top _ _) (hμt := volume_Ioc_ne_top _ _),
          hdisj.inter_eq, measureReal_empty, zero_smul]
      · simp [w, hj]
    · simp [w, hi]
  rw [hw_sum, TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (horth.set_pairwise _)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hstep : τ j ≤ τ (j + 1) := hτ hjn.le (Nat.succ_le_of_lt hjn) (Nat.le_succ j)
  simp only [w, hjn, ↓reduceIte]
  rw [← real_inner_self_eq_norm_sq,
    L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioc measurableSet_Ioc
      (hμs := volume_Ioc_ne_top _ _) (hμt := volume_Ioc_ne_top _ _),
    inter_self, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, smul_eq_mul, mul_comm,
    measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hstep)]

private lemma finsupp_sum_eq_common_grid_real (hW : IsTwoSidedBrownianReal W P)
    (v : (ℝ × ℝ) →₀ ℝ) :
    ∃ (n : ℕ) (τ : ℕ → ℝ) (b : ℕ → ℝ),
      StrictMonoOn τ (Iic n) ∧
      v.sum (fun p c ↦ if p.1 ≤ p.2 then c • (hW.toL2 p.2 - hW.toL2 p.1) else 0) =
        ∑ j ∈ Finset.range n, b j • (hW.toL2 (τ (j + 1)) - hW.toL2 (τ j)) ∧
      v.sum (fun p c ↦ indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc (volume_Ioc_ne_top _ _) c) =
        ∑ j ∈ Finset.range n, indicatorConstLp (μ := (volume : Measure ℝ)) 2
          (s := Ioc (τ j) (τ (j + 1))) measurableSet_Ioc (volume_Ioc_ne_top _ _) (b j) := by
  classical
  let d : Finset ℝ := insert 0 (v.support.image Prod.fst ∪ v.support.image Prod.snd)
  obtain ⟨τ, -, hτ, -, himage, -⟩ := d.exists_strictMonoOn_Iic_surj ⟨0, Finset.mem_insert_self _ _⟩
  let n := d.card - 1
  have hsurj (x : ℝ) (hx : x ∈ d) : ∃ j ≤ n, τ j = x := by
    have hximg : x ∈ τ '' Iic n := himage ▸ hx
    exact hximg
  have hleft (p : ℝ × ℝ) : ∃ j ≤ n, p ∈ v.support → τ j = p.1 := by
    by_cases hp : p ∈ v.support
    · obtain ⟨j, hj, heq⟩ := hsurj p.1
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
      exact ⟨j, hj, fun _ ↦ heq⟩
    · exact ⟨0, Nat.zero_le n, fun h ↦ absurd h hp⟩
  have hright (p : ℝ × ℝ) : ∃ j ≤ n, p ∈ v.support → τ j = p.2 := by
    by_cases hp : p ∈ v.support
    · obtain ⟨j, hj, heq⟩ := hsurj p.2
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
      exact ⟨j, hj, fun _ ↦ heq⟩
    · exact ⟨0, Nat.zero_le n, fun h ↦ absurd h hp⟩
  let L (p : ℝ × ℝ) : ℕ := (hleft p).choose
  let U (p : ℝ × ℝ) : ℕ := (hright p).choose
  have hL (p : ℝ × ℝ) (hp : p ∈ v.support) : L p ≤ n ∧ τ (L p) = p.1 :=
    ⟨(hleft p).choose_spec.1, (hleft p).choose_spec.2 hp⟩
  have hU (p : ℝ × ℝ) (hp : p ∈ v.support) : U p ≤ n ∧ τ (U p) = p.2 :=
    ⟨(hright p).choose_spec.1, (hright p).choose_spec.2 hp⟩
  let b (j : ℕ) : ℝ := ∑ p ∈ v.support, if L p ≤ j ∧ j < U p then v p else 0
  have htel (p : ℝ × ℝ) (hp : p ∈ v.support) :
      (if p.1 ≤ p.2 then v p • (hW.toL2 p.2 - hW.toL2 p.1) else 0) =
        ∑ j ∈ Finset.range n,
          (if L p ≤ j ∧ j < U p then v p else 0) • (hW.toL2 (τ (j + 1)) - hW.toL2 (τ j)) := by
    rcases le_or_gt p.1 p.2 with hp12 | hp12
    · have hLU : L p ≤ U p := by
        by_contra hgt
        have hlt : U p < L p := Nat.lt_of_not_ge hgt
        have hτlt : τ (U p) < τ (L p) := hτ (hU p hp).1 (hL p hp).1 hlt
        rw [(hU p hp).2, (hL p hp).2] at hτlt
        exact hτlt.not_ge hp12
      simp only [hp12, ↓reduceIte]
      have hsub : Finset.Ico (L p) (U p) ⊆ Finset.range n := fun j hj ↦
        Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le (hU p hp).1)
      have hsum_ico : (∑ j ∈ Finset.range n,
          (if L p ≤ j ∧ j < U p then v p else 0) • (hW.toL2 (τ (j + 1)) - hW.toL2 (τ j))) =
          ∑ j ∈ Finset.Ico (L p) (U p), v p • (hW.toL2 (τ (j + 1)) - hW.toL2 (τ j)) := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp [Finset.mem_Ico.mp hj]
        · intro j _ hj
          rw [Finset.mem_Ico] at hj
          simp [hj]
      rw [hsum_ico, ← Finset.smul_sum, Finset.sum_Ico_sub (fun j ↦ hW.toL2 (τ j)) hLU,
        (hU p hp).2, (hL p hp).2]
    · have hUL : U p < L p := by
        by_contra hge
        have hτle : τ (L p) ≤ τ (U p) :=
          hτ.monotoneOn (hL p hp).1 (hU p hp).1 (Nat.le_of_not_lt hge)
        rw [(hL p hp).2, (hU p hp).2] at hτle
        exact hp12.not_ge hτle
      simp only [hp12.not_ge, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬(L p ≤ j ∧ j < U p) := fun h ↦ (h.1.trans_lt h.2).not_gt hUL
      simp [hnot]
  refine ⟨n, τ, b, hτ, ?_, ?_⟩
  · rw [Finsupp.sum, Finset.sum_congr rfl htel, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [b, Finset.sum_smul]
  · apply Lp.ext
    have hcoe1 := Lp.coeFn_finsetSum (s := v.support) (fun p ↦
      indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc (volume_Ioc_ne_top _ _) (v p))
    have hcoe2 := Lp.coeFn_finsetSum (s := Finset.range n) (fun j ↦
      indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc (τ j) (τ (j + 1)))
        measurableSet_Ioc (volume_Ioc_ne_top _ _) (b j))
    have ht1 : (∀ᶠ s in ae (volume : Measure ℝ), ∀ p ∈ v.support,
        indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc p.1 p.2)
          measurableSet_Ioc (volume_Ioc_ne_top _ _) (v p) s =
          (Ioc p.1 p.2).indicator (fun _ ↦ v p) s) :=
      eventually_all_finset v.support |>.mpr fun p _ ↦ indicatorConstLp_coeFn
    have ht2 : (∀ᶠ s in ae (volume : Measure ℝ), ∀ j ∈ Finset.range n,
        indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc (τ j) (τ (j + 1)))
          measurableSet_Ioc (volume_Ioc_ne_top _ _) (b j) s =
          (Ioc (τ j) (τ (j + 1))).indicator (fun _ ↦ b j) s) :=
      eventually_all_finset (Finset.range n) |>.mpr fun j _ ↦ indicatorConstLp_coeFn
    filter_upwards [hcoe1, hcoe2, ht1, ht2] with s hs1 hs2 h1 h2
    rw [Finsupp.sum, hs1, hs2]
    simp only [Finset.sum_apply]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    have hsh := simpleHolding_eq_sum_indicator_Ioc (Ω := Unit) v.support hτ.monotoneOn L U
      (fun p hp ↦ (hL p hp).1) (fun p hp ↦ (hU p hp).1) (fun p _ ↦ v p) s ()
    rw [simpleHolding_def] at hsh
    refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans hsh.symm
    rw [(hL p hp).2, (hU p hp).2]

private def stepToLpReal : ((ℝ × ℝ) →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  Finsupp.linearCombination ℝ fun p : ℝ × ℝ ↦
    indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc p.1 p.2)
      measurableSet_Ioc (volume_Ioc_ne_top _ _) 1

private def stepWienerReal (hW : IsTwoSidedBrownianReal W P) :
    ((ℝ × ℝ) →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 P :=
  Finsupp.linearCombination ℝ fun p : ℝ × ℝ ↦
    if p.1 ≤ p.2 then hW.toL2 p.2 - hW.toL2 p.1 else 0

private lemma denseRange_stepToLpReal : DenseRange stepToLpReal := by
  change Dense (Set.range stepToLpReal)
  have hset : Set.range (fun p : ℝ × ℝ ↦
      indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc (volume_Ioc_ne_top _ _) (1 : ℝ)) =
      {g : Lp ℝ 2 (volume : Measure ℝ) | ∃ a b : ℝ,
        g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (volume_Ioc_ne_top a b) 1} := by
    ext g
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨a, b, rfl⟩
    · rintro ⟨a, b, rfl⟩; exact ⟨(a, b), rfl⟩
  have hrange : Set.range stepToLpReal =
      (Submodule.span ℝ {g : Lp ℝ 2 (volume : Measure ℝ) | ∃ a b : ℝ,
        g = indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (volume_Ioc_ne_top a b) 1} :
        Set (Lp ℝ 2 (volume : Measure ℝ))) := by
    rw [← LinearMap.coe_range, stepToLpReal, Finsupp.range_linearCombination, hset]
  rw [hrange, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    dense_span_indicatorConstLp_Ioc_real, Submodule.top_coe]

private lemma stepWienerReal_eq_sum (hW : IsTwoSidedBrownianReal W P) (v : (ℝ × ℝ) →₀ ℝ) :
    stepWienerReal hW v =
      v.sum fun p c ↦ if p.1 ≤ p.2 then c • (hW.toL2 p.2 - hW.toL2 p.1) else 0 := by
  rw [stepWienerReal, Finsupp.linearCombination_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only
  split_ifs <;> simp

private lemma stepToLpReal_eq_sum (v : (ℝ × ℝ) →₀ ℝ) :
    stepToLpReal v =
      v.sum fun p c ↦ indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc p.1 p.2)
        measurableSet_Ioc (volume_Ioc_ne_top _ _) c := by
  rw [stepToLpReal, Finsupp.linearCombination_apply]
  exact Finset.sum_congr rfl fun p _ ↦
    smul_indicatorConstLp_one_real measurableSet_Ioc (volume_Ioc_ne_top _ _) (v p)

private lemma norm_stepWienerReal_eq (hW : IsTwoSidedBrownianReal W P) (v : (ℝ × ℝ) →₀ ℝ) :
    ‖stepWienerReal hW v‖ = ‖stepToLpReal v‖ := by
  obtain ⟨n, τ, b, hτ, hlhs, hrhs⟩ := hW.finsupp_sum_eq_common_grid_real v
  have hsq : ‖stepWienerReal hW v‖ ^ 2 = ‖stepToLpReal v‖ ^ 2 := by
    rw [hW.stepWienerReal_eq_sum, stepToLpReal_eq_sum, hlhs, hrhs,
      hW.norm_sum_smul_toL2_sub_sq_real hτ.monotoneOn b,
      norm_sum_indicatorConstLp_sq_real hτ.monotoneOn b]
  nlinarith [norm_nonneg (stepWienerReal hW v), norm_nonneg (stepToLpReal v)]

/-- **Two-sided Paley–Wiener–Zygmund real linear isometry**: the unique real linear isometry
`Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P` sending each half-open interval indicator
`c · 1_{(a, b]}` (`a ≤ b` in `ℝ`) to `c • (hW.toL2 b - hW.toL2 a)`. -/
def wienerIntegralReal (hW : IsTwoSidedBrownianReal W P) :
    Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (stepWienerReal hW).extendOfIsometry denseRange_stepToLpReal hW.norm_stepWienerReal_eq

private lemma wienerIntegralReal_stepToLpReal (hW : IsTwoSidedBrownianReal W P)
    (v : (ℝ × ℝ) →₀ ℝ) :
    hW.wienerIntegralReal (stepToLpReal v) = stepWienerReal hW v :=
  LinearMap.extendOfIsometry_eq _ denseRange_stepToLpReal hW.norm_stepWienerReal_eq v

/-- Evaluation of `wienerIntegralReal` on any half-open interval indicator `c · 1_{(a, b]}` in `ℝ`
(vanishing when `b < a`). -/
@[simp, grind =]
theorem wienerIntegralReal_indicatorConstLp_Ioc (hW : IsTwoSidedBrownianReal W P)
    (a b c : ℝ) (hμ : (volume : Measure ℝ) (Ioc a b) ≠ ∞ := measure_Ioc_lt_top.ne) :
    hW.wienerIntegralReal (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc hμ c) =
      if a ≤ b then c • (hW.toL2 b - hW.toL2 a) else 0 := by
  have heq : indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc a b)
      measurableSet_Ioc hμ c = stepToLpReal (Finsupp.single (a, b) c) := by
    rw [stepToLpReal, Finsupp.linearCombination_single, smul_indicatorConstLp_one_real]
  rw [heq, hW.wienerIntegralReal_stepToLpReal, stepWienerReal, Finsupp.linearCombination_single]
  dsimp only
  split_ifs <;> simp

/-- For `a ≤ b` in `ℝ`, `wienerIntegralReal` sends `c · 1_{(a, b]}` to
`c • (hW.toL2 b - hW.toL2 a)`. -/
theorem wienerIntegralReal_indicatorConstLp_Ioc_of_le (hW : IsTwoSidedBrownianReal W P)
    {a b : ℝ} (hab : a ≤ b) (c : ℝ)
    (hμ : (volume : Measure ℝ) (Ioc a b) ≠ ∞ := measure_Ioc_lt_top.ne) :
    hW.wienerIntegralReal (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc hμ c) =
      c • (hW.toL2 b - hW.toL2 a) := by
  rw [hW.wienerIntegralReal_indicatorConstLp_Ioc, ite_eq_left_iff.mpr fun h ↦ absurd hab h]

/-- Pointwise `P`-a.e. evaluation of `wienerIntegralReal` on `1_{(a, b]}` (`a ≤ b`):
`I(1_{(a, b]}) =ᵐ[P] W b - W a`. -/
theorem coeFn_wienerIntegralReal_indicatorConstLp_Ioc_of_le (hW : IsTwoSidedBrownianReal W P)
    {a b : ℝ} (hab : a ≤ b)
    (hμ : (volume : Measure ℝ) (Ioc a b) ≠ ∞ := measure_Ioc_lt_top.ne) :
    ⇑(hW.wienerIntegralReal (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc hμ 1)) =ᵐ[P]
      fun ω ↦ W b ω - W a ω := by
  rw [hW.wienerIntegralReal_indicatorConstLp_Ioc_of_le hab 1, one_smul]
  filter_upwards [Lp.coeFn_sub (hW.toL2 b) (hW.toL2 a), hW.coeFn_toL2 b, hW.coeFn_toL2 a]
    with ω hsub hb ha
  rw [hsub, Pi.sub_apply, hb, ha]

/-- **Uniqueness of the two-sided Wiener continuous linear operator**: any continuous linear map
`L : Lp ℝ 2 volume →L[ℝ] Lp ℝ 2 P` matching `hW.toL2 b - hW.toL2 a` on every ordered interval
indicator `1_{(a, b]}` (`a ≤ b`) coincides with `hW.wienerIntegralReal.toContinuousLinearMap`. -/
theorem eq_wienerIntegralReal_of_indicatorConstLp_Ioc (hW : IsTwoSidedBrownianReal W P)
    (L : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 P)
    (hL : ∀ ⦃a b : ℝ⦄, a ≤ b →
      L (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc measure_Ioc_lt_top.ne 1) =
        hW.toL2 b - hW.toL2 a) :
    L = hW.wienerIntegralReal.toContinuousLinearMap := by
  symm
  change (stepWienerReal hW).extendOfNorm stepToLpReal = L
  refine LinearMap.extendOfNorm_unique denseRange_stepToLpReal 1
    (fun v ↦ by simp [hW.norm_stepWienerReal_eq v]) L ?_
  apply Finsupp.lhom_ext'
  intro ⟨a, b⟩
  apply LinearMap.ext_ring
  change L (stepToLpReal (Finsupp.single (a, b) 1)) = stepWienerReal hW (Finsupp.single (a, b) 1)
  rw [stepToLpReal, stepWienerReal, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, one_smul]
  dsimp only
  rcases le_or_gt a b with hab | hab
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h, hL hab]
  · have hemp : Ioc a b = ∅ := Set.Ioc_eq_empty hab.not_gt
    have hz : indicatorConstLp (μ := (volume : Measure ℝ)) 2 (s := Ioc a b)
        measurableSet_Ioc (volume_Ioc_ne_top a b) (1 : ℝ) = 0 := by
      apply norm_eq_zero.mp
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), hemp, measureReal_empty]
      norm_num
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab.not_ge, hz, map_zero]

/-- Norm preservation (`L²` Wiener isometry) for two-sided deterministic integrands. -/
@[grind =]
theorem norm_wienerIntegralReal (hW : IsTwoSidedBrownianReal W P)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖hW.wienerIntegralReal f‖ = ‖f‖ :=
  hW.wienerIntegralReal.norm_map f

/-- Inner product preservation for two-sided deterministic Wiener integrals. -/
@[grind =]
theorem inner_wienerIntegralReal (hW : IsTwoSidedBrownianReal W P)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪hW.wienerIntegralReal f, hW.wienerIntegralReal g⟫_ℝ = ⟪f, g⟫_ℝ :=
  hW.wienerIntegralReal.inner_map_map f g

/-- Every two-sided deterministic Wiener integral has expectation zero under `P`. -/
@[simp, grind =]
theorem integral_wienerIntegralReal_eq_zero (hW : IsTwoSidedBrownianReal W P)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∫ ω, hW.wienerIntegralReal f ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  let oneP : Lp ℝ 2 P := Lp.const 2 P (1 : ℝ)
  have hint_eq (Y : Lp ℝ 2 P) : ∫ ω, Y ω ∂P = ⟪oneP, Y⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h1
    rw [h1]
    simp [RCLike.inner_apply]
  let Φ : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ oneP).comp hW.wienerIntegralReal.toContinuousLinearMap
  have hΦ_eq (g : Lp ℝ 2 (volume : Measure ℝ)) : Φ g = ∫ ω, hW.wienerIntegralReal g ω ∂P := by
    simpa [Φ, innerSL_apply_apply] using (hint_eq (hW.wienerIntegralReal g)).symm
  rw [← hΦ_eq f]
  refine denseRange_stepToLpReal.induction ?_ (isClosed_eq Φ.continuous continuous_const) f
  rintro _ ⟨v, rfl⟩
  rw [stepToLpReal_eq_sum, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [hΦ_eq, hW.wienerIntegralReal_indicatorConstLp_Ioc]
  rcases le_or_gt p.1 p.2 with hp | hp
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
    have hsub : ∫ ω, (v p • (hW.toL2 p.2 - hW.toL2 p.1) : Lp ℝ 2 P) ω ∂P =
        ∫ ω, v p * (W p.2 ω - W p.1 ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul (v p) (hW.toL2 p.2 - hW.toL2 p.1),
        Lp.coeFn_sub (hW.toL2 p.2) (hW.toL2 p.1),
        hW.coeFn_toL2 p.2, hW.coeFn_toL2 p.1] with ω h0 h1 h2 h3
      rw [h0]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h1, Pi.sub_apply, h2, h3]
    rw [hsub, integral_const_mul, integral_sub (hW.integrable_eval _) (hW.integrable_eval _),
      hW.integral_eval, hW.integral_eval, sub_self, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp.not_ge]
    refine (integral_congr_ae (Lp.coeFn_zero ℝ 2 P)).trans ?_
    simp

/-- Covariance of two two-sided Wiener integrals equals their `L²(ℝ)` inner product. -/
@[simp, grind =]
theorem covariance_wienerIntegralReal (hW : IsTwoSidedBrownianReal W P)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    cov[hW.wienerIntegralReal f, hW.wienerIntegralReal g; P] = ⟪f, g⟫_ℝ := by
  have := hW.isProbabilityMeasure
  rw [covariance_eq_sub (Lp.memLp (hW.wienerIntegralReal f)) (Lp.memLp (hW.wienerIntegralReal g)),
    hW.integral_wienerIntegralReal_eq_zero, hW.integral_wienerIntegralReal_eq_zero, mul_zero,
    sub_zero, ← hW.inner_wienerIntegralReal f g, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- Variance of a two-sided Wiener integral equals its squared `L²(ℝ)` norm. -/
@[simp, grind =]
theorem variance_wienerIntegralReal (hW : IsTwoSidedBrownianReal W P)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    Var[hW.wienerIntegralReal f; P] = ‖f‖ ^ 2 := by
  have := hW.isProbabilityMeasure
  rw [← covariance_self (Lp.stronglyMeasurable _).aemeasurable,
    hW.covariance_wienerIntegralReal, real_inner_self_eq_norm_sq]

end WienerConstruction

/-! ### Gaussian laws, orthogonality–independence, adaptedness, and past-independence -/

section WienerGaussianAndFiltration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ → Ω → ℝ}

private lemma hasGaussianLaw_stepWienerReal (hW : IsTwoSidedBrownianReal W P)
    (v : (ℝ × ℝ) →₀ ℝ) :
    HasGaussianLaw (stepWienerReal hW v) P := by
  classical
  obtain ⟨n, τ, b, -, hlhs, -⟩ := hW.finsupp_sum_eq_common_grid_real v
  rw [hW.stepWienerReal_eq_sum, hlhs]
  let J : Finset ℝ := (Finset.range (n + 1)).image τ
  have hmem_succ (j : ℕ) (hj : j ∈ Finset.range n) : τ (j + 1) ∈ J :=
    Finset.mem_image.mpr
      ⟨j + 1, Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hj)), rfl⟩
  have hmem_curr (j : ℕ) (hj : j ∈ Finset.range n) : τ j ∈ J :=
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), rfl⟩
  let termCLM (j : {k // k ∈ Finset.range n}) : (J → ℝ) →L[ℝ] ℝ :=
    b j.1 •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) ⟨τ (j.1 + 1), hmem_succ j.1 j.2⟩ -
       ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) ⟨τ j.1, hmem_curr j.1 j.2⟩)
  let L : (J → ℝ) →L[ℝ] ℝ := ∑ j ∈ (Finset.range n).attach, termCLM j
  have hG : HasGaussianLaw (fun ω ↦ L (J.restrict (W · ω))) P :=
    (hW.isGaussianProcess.hasGaussianLaw J).map_fun L
  refine hG.congr ?_
  have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.range n)
    (fun j ↦ b j • (hW.toL2 (τ (j + 1)) - hW.toL2 (τ j)))
  have hcoe_terms : ∀ᶠ ω in ae P, ∀ j ∈ Finset.range n,
      (b j • (hW.toL2 (τ (j + 1)) - hW.toL2 (τ j)) : Lp ℝ 2 P) ω =
        b j * (W (τ (j + 1)) ω - W (τ j) ω) := by
    refine eventually_all_finset (Finset.range n) |>.mpr fun j _ ↦ ?_
    filter_upwards [Lp.coeFn_smul (b j) (hW.toL2 (τ (j + 1)) - hW.toL2 (τ j)),
      Lp.coeFn_sub (hW.toL2 (τ (j + 1))) (hW.toL2 (τ j)),
      hW.coeFn_toL2 (τ (j + 1)), hW.coeFn_toL2 (τ j)] with ω h1 h2 h3 h4
    rw [h1]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h2, Pi.sub_apply, h3, h4]
  filter_upwards [hcoe_sum, hcoe_terms] with ω hsum hterms
  rw [hsum, Finset.sum_apply, Finset.sum_congr rfl hterms]
  simp only [L, termCLM, sum_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
    Finset.restrict_def, smul_eq_mul]
  exact Finset.sum_attach (Finset.range n) fun j ↦ b j * (W (τ (j + 1)) ω - W (τ j) ω)

private lemma hasLaw_stepWienerReal (hW : IsTwoSidedBrownianReal W P) (v : (ℝ × ℝ) →₀ ℝ) :
    HasLaw (hW.wienerIntegralReal (stepToLpReal v))
      (gaussianReal 0 (‖hW.wienerIntegralReal (stepToLpReal v)‖₊ ^ 2)) P := by
  have := hW.isProbabilityMeasure
  have hG : HasGaussianLaw (hW.wienerIntegralReal (stepToLpReal v)) P := by
    rw [hW.wienerIntegralReal_stepToLpReal]
    exact hW.hasGaussianLaw_stepWienerReal v
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hW.integral_wienerIntegralReal_eq_zero,
    hW.variance_wienerIntegralReal]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_pow, coe_nnNorm, hW.norm_wienerIntegralReal]

/-- **Centered Gaussian law of the two-sided Wiener integral**: for every
`f : Lp ℝ 2 (volume : Measure ℝ)`, `hW.wienerIntegralReal f` has distribution
`gaussianReal 0 (‖f‖ ^ 2).toNNReal` under `P`. -/
theorem hasLaw_wienerIntegralReal (hW : IsTwoSidedBrownianReal W P)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    HasLaw (hW.wienerIntegralReal f) (gaussianReal 0 (‖f‖ ^ 2).toNNReal) P := by
  have := hW.isProbabilityMeasure
  have hmem : f ∈ closure (Set.range stepToLpReal) := denseRange_stepToLpReal f
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hmem
  choose v hv using hu_mem
  let g : ℕ → Lp ℝ 2 P := fun n ↦ hW.wienerIntegralReal (stepToLpReal (v n))
  let target : Lp ℝ 2 P := hW.wienerIntegralReal f
  have hg_tend : Tendsto g atTop (𝓝 target) := by
    have hu' : Tendsto (fun n ↦ stepToLpReal (v n)) atTop (𝓝 f) := by
      simpa only [hv] using hu_tend
    exact hW.wienerIntegralReal.continuous.tendsto f |>.comp hu'
  have heLp : Tendsto (fun n ↦ eLpNorm (⇑(g n) - ⇑target) 2 P) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n ↦ ‖g n - target‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hg_tend
    have hcoe : (fun n ↦ ENNReal.ofReal ‖g n - target‖) =
        fun n ↦ eLpNorm (⇑(g n) - ⇑target) 2 P := by
      ext n
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae (Lp.coeFn_sub (g n) target)]
    rw [← hcoe, ← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hnorm
  have hprob : TendstoInMeasure P (fun n ↦ ⇑(g n)) atTop (⇑target) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp
  have hdist : TendstoInDistribution (fun n ↦ ⇑(g n)) atTop (⇑target) (fun _ ↦ P) P :=
    hprob.tendstoInDistribution fun n ↦ (Lp.stronglyMeasurable (g n)).aemeasurable
  refine ⟨(Lp.stronglyMeasurable target).aemeasurable, ?_⟩
  have hvar_eq : (‖f‖ ^ 2).toNNReal = ‖target‖₊ ^ 2 := by
    ext
    rw [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_pow, coe_nnNorm, hW.norm_wienerIntegralReal]
  rw [hvar_eq]
  apply Measure.ext_of_charFun
  ext t
  have hcf := hdist.tendsto_charFun t
  have hcf_n : (fun n ↦ charFun (P.map (⇑(g n))) t) =
      fun n ↦ Complex.exp (Complex.ofReal (-(‖g n‖ ^ 2 * t ^ 2 / 2))) := by
    ext n
    rw [(hW.hasLaw_stepWienerReal (v n)).map_eq, charFun_gaussianReal]
    dsimp only [g]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_pow, coe_nnNorm,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, zero_sub]
  rw [hcf_n] at hcf
  have hcf_lim : Tendsto (fun n ↦ Complex.exp (Complex.ofReal (-(‖g n‖ ^ 2 * t ^ 2 / 2)))) atTop
      (𝓝 (Complex.exp (Complex.ofReal (-(‖target‖ ^ 2 * t ^ 2 / 2))))) := by
    have hnorm_t : Tendsto (fun n ↦ ‖g n‖) atTop (𝓝 ‖target‖) :=
      (continuous_norm.tendsto target).comp hg_tend
    have hr : Tendsto (fun n ↦ -(‖g n‖ ^ 2 * t ^ 2 / 2)) atTop
        (𝓝 (-(‖target‖ ^ 2 * t ^ 2 / 2))) :=
      (((hnorm_t.pow 2).mul_const (t ^ 2)).div_const 2).neg
    have hc : Tendsto (fun n ↦ Complex.ofReal (-(‖g n‖ ^ 2 * t ^ 2 / 2))) atTop
        (𝓝 (Complex.ofReal (-(‖target‖ ^ 2 * t ^ 2 / 2)))) :=
      (Complex.continuous_ofReal.tendsto _).comp hr
    exact (Complex.continuous_exp.tendsto _).comp hc
  have heq : charFun (P.map (⇑target)) t =
      Complex.exp (Complex.ofReal (-(‖target‖ ^ 2 * t ^ 2 / 2))) :=
    tendsto_nhds_unique hcf hcf_lim
  change charFun (P.map (⇑target)) t = charFun (gaussianReal 0 (‖target‖₊ ^ 2)) t
  rw [heq, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_pow, coe_nnNorm,
    Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, zero_sub]

/-- Every two-sided Wiener integral `hW.wienerIntegralReal f` has a Gaussian law under `P`. -/
theorem hasGaussianLaw_wienerIntegralReal (hW : IsTwoSidedBrownianReal W P)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    HasGaussianLaw (hW.wienerIntegralReal f) P :=
  (hW.hasLaw_wienerIntegralReal f).hasGaussianLaw

/-- Any finite family `(hW.wienerIntegralReal (k i))_{i : ι}` is jointly Gaussian on `ι → ℝ`. -/
theorem hasGaussianLaw_pi_wienerIntegralReal (hW : IsTwoSidedBrownianReal W P)
    {ι : Type*} [Finite ι] (k : ι → Lp ℝ 2 (volume : Measure ℝ)) :
    HasGaussianLaw (fun ω (i : ι) ↦ hW.wienerIntegralReal (k i) ω) P := by
  classical
  let := Fintype.ofFinite ι
  have := hW.isProbabilityMeasure
  have haemeas : AEMeasurable (fun ω (i : ι) ↦ hW.wienerIntegralReal (k i) ω) P :=
    AEMeasurable.of_eval fun i ↦ (Lp.stronglyMeasurable (hW.wienerIntegralReal (k i))).aemeasurable
  refine ⟨haemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let c : ι → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_eval (x : ι → ℝ) : L x = ∑ i : ι, c i * x i := by
    have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let h : Lp ℝ 2 (volume : Measure ℝ) := ∑ i : ι, c i • k i
  refine ⟨0, (‖h‖ ^ 2).toNNReal, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable haemeas]
  have hae : L ∘ (fun ω (i : ι) ↦ hW.wienerIntegralReal (k i) ω) =ᵐ[P] hW.wienerIntegralReal h := by
    have hlin : hW.wienerIntegralReal h = ∑ i : ι, c i • hW.wienerIntegralReal (k i) := by
      simp [h, map_sum, map_smul]
    rw [hlin]
    have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.univ)
      (fun i : ι ↦ c i • hW.wienerIntegralReal (k i))
    have hcoe_smul : ∀ᶠ ω in ae P, ∀ i ∈ (Finset.univ : Finset ι),
        (c i • hW.wienerIntegralReal (k i) : Lp ℝ 2 P) ω =
          c i * hW.wienerIntegralReal (k i) ω :=
      eventually_all_finset Finset.univ |>.mpr fun i _ ↦ by
        filter_upwards [Lp.coeFn_smul (c i) (hW.wienerIntegralReal (k i))] with ω hω
        simpa [Pi.smul_apply, smul_eq_mul] using hω
    filter_upwards [hcoe_sum, hcoe_smul] with ω hsum hsmul
    simp only [Function.comp_apply, hL_eval]
    rw [hsum, Finset.sum_apply]
    exact (Finset.sum_congr rfl fun i hi ↦ (hsmul i hi).symm)
  rw [Measure.map_congr hae, (hW.hasLaw_wienerIntegralReal h).map_eq]

/-- Any pair of two-sided Wiener integrals is jointly Gaussian on `ℝ × ℝ`. -/
theorem hasGaussianLaw_prod_wienerIntegralReal (hW : IsTwoSidedBrownianReal W P)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    HasGaussianLaw (fun ω ↦ (hW.wienerIntegralReal f ω, hW.wienerIntegralReal g ω)) P := by
  let k : Fin 2 → Lp ℝ 2 (volume : Measure ℝ) := ![f, g]
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
    { toFun := fun x ↦ (x 0, x 1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  simpa [L, k, Function.comp_def] using (hW.hasGaussianLaw_pi_wienerIntegralReal k).map L

/-- Any family of two-sided Wiener integrals indexed by an arbitrary type `ι` forms a Gaussian
stochastic process under `P`. -/
theorem isGaussianProcess_wienerIntegralReal (hW : IsTwoSidedBrownianReal W P)
    {ι : Type*} (k : ι → Lp ℝ 2 (volume : Measure ℝ)) :
    IsGaussianProcess (fun (i : ι) ω ↦ hW.wienerIntegralReal (k i) ω) P where
  hasGaussianLaw I := hW.hasGaussianLaw_pi_wienerIntegralReal (fun i : I ↦ k i.1)

/-- **Orthogonality–independence equivalence for two-sided Wiener integrals**:
`hW.wienerIntegralReal f` and `hW.wienerIntegralReal g` are independent under `P` if and only if
`⟪f, g⟫_ℝ = 0` in `Lp ℝ 2 volume`. -/
theorem indepFun_wienerIntegralReal_iff (hW : IsTwoSidedBrownianReal W P)
    (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    IndepFun (hW.wienerIntegralReal f) (hW.wienerIntegralReal g) P ↔ ⟪f, g⟫_ℝ = 0 := by
  have := hW.isProbabilityMeasure
  constructor
  · intro hind
    rw [← hW.covariance_wienerIntegralReal f g]
    exact hind.covariance_eq_zero (Lp.memLp _) (Lp.memLp _)
  · intro horth
    refine (hW.hasGaussianLaw_prod_wienerIntegralReal f g).indepFun_of_covariance_eq_zero ?_
    rw [hW.covariance_wienerIntegralReal f g, horth]

/-- Pairwise `L²(ℝ)`-orthogonal finite families of two-sided Wiener integrals are mutually
independent under `P`. -/
theorem iIndepFun_wienerIntegralReal_of_inner_eq_zero (hW : IsTwoSidedBrownianReal W P)
    {ι : Type*} [Finite ι] {k : ι → Lp ℝ 2 (volume : Measure ℝ)}
    (horth : Pairwise fun i j ↦ ⟪k i, k j⟫_ℝ = 0) :
    iIndepFun (fun i ↦ (hW.wienerIntegralReal (k i) : Ω → ℝ)) P := by
  refine (hW.hasGaussianLaw_pi_wienerIntegralReal k).iIndepFun_of_covariance_eq_zero
    fun i j hij ↦ ?_
  rw [hW.covariance_wienerIntegralReal, horth hij]

/-- **Filtration adaptedness of two-sided Wiener integrals**: if `f ∈ L²(ℝ)` vanishes `volume`-a.e.
on `(t, ∞)`, then `hW.wienerIntegralReal f` is `AEStronglyMeasurable[twoSidedFiltration W _ t]`
under `P`. -/
theorem aestronglyMeasurable_wienerIntegralReal_of_zero_Ioi (hW : IsTwoSidedBrownianReal W P)
    {t : ℝ} {f : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : f =ᵐ[volume.restrict (Ioi t)] 0) :
    AEStronglyMeasurable[twoSidedFiltration W hW.measurable_eval t]
      (hW.wienerIntegralReal f) P := by
  classical
  let ℱ := twoSidedFiltration W hW.measurable_eval
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (denseRange_stepToLpReal f)
  choose v hv using hu_mem
  let clip : ((ℝ × ℝ) →₀ ℝ) → (ℝ × ℝ) →₀ ℝ := fun w ↦
    w.mapDomain fun p ↦ (min p.1 t, min p.2 t)
  have hclip_eq (w : (ℝ × ℝ) →₀ ℝ) :
      ⇑(stepToLpReal (clip w)) =ᵐ[volume] (Iic t).indicator (⇑(stepToLpReal w)) := by
    have h1 : stepToLpReal (clip w) =
        w.sum fun p c ↦ indicatorConstLp (μ := (volume : Measure ℝ)) 2
          (s := Ioc (min p.1 t) (min p.2 t)) measurableSet_Ioc (volume_Ioc_ne_top _ _) c := by
      dsimp only [clip]
      rw [stepToLpReal, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
      exact Finset.sum_congr rfl fun p _ ↦
        smul_indicatorConstLp_one_real measurableSet_Ioc (volume_Ioc_ne_top _ _) (w p)
    rw [h1, stepToLpReal_eq_sum, Finsupp.sum, Finsupp.sum]
    have hcoe1 := Lp.coeFn_finsetSum (s := w.support) (fun p ↦
      indicatorConstLp (μ := (volume : Measure ℝ)) 2
        (s := Ioc (min p.1 t) (min p.2 t)) measurableSet_Ioc (volume_Ioc_ne_top _ _) (w p))
    have hcoe2 := Lp.coeFn_finsetSum (s := w.support) (fun p ↦
      indicatorConstLp (μ := (volume : Measure ℝ)) 2
        (s := Ioc p.1 p.2) measurableSet_Ioc (volume_Ioc_ne_top _ _) (w p))
    have ht1 : ∀ᶠ x in ae (volume : Measure ℝ), ∀ p ∈ w.support,
        indicatorConstLp (μ := (volume : Measure ℝ)) 2
          (s := Ioc (min p.1 t) (min p.2 t)) measurableSet_Ioc (volume_Ioc_ne_top _ _) (w p) x =
          (Ioc (min p.1 t) (min p.2 t)).indicator (fun _ ↦ w p) x :=
      eventually_all_finset w.support |>.mpr fun p _ ↦ indicatorConstLp_coeFn
    have ht2 : ∀ᶠ x in ae (volume : Measure ℝ), ∀ p ∈ w.support,
        indicatorConstLp (μ := (volume : Measure ℝ)) 2
          (s := Ioc p.1 p.2) measurableSet_Ioc (volume_Ioc_ne_top _ _) (w p) x =
          (Ioc p.1 p.2).indicator (fun _ ↦ w p) x :=
      eventually_all_finset w.support |>.mpr fun p _ ↦ indicatorConstLp_coeFn
    filter_upwards [hcoe1, hcoe2, ht1, ht2] with x hx1 hx2 h1' h2'
    rw [hx1, Finset.sum_apply, Finset.sum_congr rfl h1']
    by_cases hxt : x ≤ t
    · rw [Set.indicator_of_mem hxt, hx2, Finset.sum_apply, Finset.sum_congr rfl h2']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hiff : x ∈ Ioc (min p.1 t) (min p.2 t) ↔ x ∈ Ioc p.1 p.2 := by
        simp only [mem_Ioc, min_lt_iff, le_min_iff]
        exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨hlo.resolve_right (not_lt.mpr hxt), hhi.1⟩,
          fun ⟨hlo, hhi⟩ ↦ ⟨Or.inl hlo, hhi, hxt⟩⟩
      by_cases hmem : x ∈ Ioc p.1 p.2
      · rw [Set.indicator_of_mem (hiff.mpr hmem), Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem (mt hiff.mp hmem), Set.indicator_of_notMem hmem]
    · rw [Set.indicator_of_notMem hxt]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hnot : x ∉ Ioc (min p.1 t) (min p.2 t) := fun hx ↦ hxt (hx.2.trans (min_le_right _ _))
      rw [Set.indicator_of_notMem hnot]
  have hf_ind : ⇑f =ᵐ[volume] (Iic t).indicator ⇑f := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hf] with x hx
    by_cases hxt : x ≤ t
    · rw [Set.indicator_of_mem hxt]
    · rw [Set.indicator_of_notMem hxt]; exact hx (lt_of_not_ge hxt)
  have hnorm_le (w : (ℝ × ℝ) →₀ ℝ) : ‖stepToLpReal (clip w) - f‖ ≤ ‖stepToLpReal w - f‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
    rw [eLpNorm_congr_ae (Lp.coeFn_sub (stepToLpReal (clip w)) f),
      eLpNorm_congr_ae (Lp.coeFn_sub (stepToLpReal w) f)]
    change eLpNorm (fun x ↦ stepToLpReal (clip w) x - f x) 2 volume ≤
      eLpNorm (fun x ↦ stepToLpReal w x - f x) 2 volume
    refine eLpNorm_mono_ae ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable f)) ?_
    filter_upwards [hclip_eq w, hf_ind] with x hx1 hx2
    rw [hx1]
    by_cases hxt : x ≤ t
    · rw [Set.indicator_of_mem hxt]
    · rw [Set.indicator_of_notMem hxt, hx2, Set.indicator_of_notMem hxt, sub_self, norm_zero]
      exact norm_nonneg _
  have hclip_tend : Tendsto (fun n ↦ stepToLpReal (clip (v n))) atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hnorm_le (v n))
      (tendsto_iff_norm_sub_tendsto_zero.mp (by simpa only [hv] using hu_tend))
  have himg_tend : Tendsto (fun n ↦ hW.wienerIntegralReal (stepToLpReal (clip (v n)))) atTop
      (𝓝 (hW.wienerIntegralReal f)) :=
    (hW.wienerIntegralReal.continuous.tendsto f).comp hclip_tend
  refine (isClosed_aestronglyMeasurable (ℱ.le t)).mem_of_tendsto himg_tend
    (Eventually.of_forall fun n ↦ ?_)
  change AEStronglyMeasurable[ℱ t] (⇑(hW.wienerIntegralReal (stepToLpReal (clip (v n))))) P
  rw [hW.wienerIntegralReal_stepToLpReal]
  dsimp only [clip]
  rw [stepWienerReal, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    Finsupp.sum]
  dsimp only [Function.comp_apply]
  let g_n : Ω → ℝ := fun ω ↦ ∑ p ∈ (v n).support,
    if min p.1 t ≤ min p.2 t then v n p * (W (min p.2 t) ω - W (min p.1 t) ω) else 0
  have hg_meas : StronglyMeasurable[ℱ t] g_n := by
    refine Finset.stronglyMeasurable_fun_sum (v n).support fun p _ ↦ ?_
    split_ifs with hle
    · exact (stronglyMeasurable_sub_twoSidedFiltration W hW.measurable_eval hle
        (min_le_right p.2 t)).const_mul (v n p)
    · exact stronglyMeasurable_const
  refine hg_meas.aestronglyMeasurable.congr ?_
  have hcoe_sum := Lp.coeFn_finsetSum (s := (v n).support) (fun p ↦
    v n p • if min p.1 t ≤ min p.2 t then hW.toL2 (min p.2 t) - hW.toL2 (min p.1 t) else 0)
  have hcoe_terms : ∀ᶠ ω in ae P, ∀ p ∈ (v n).support,
      (v n p • if min p.1 t ≤ min p.2 t then hW.toL2 (min p.2 t) - hW.toL2 (min p.1 t) else 0 :
        Lp ℝ 2 P) ω =
      if min p.1 t ≤ min p.2 t then v n p * (W (min p.2 t) ω - W (min p.1 t) ω) else 0 := by
    refine eventually_all_finset (v n).support |>.mpr fun p _ ↦ ?_
    split_ifs with hle
    · filter_upwards [Lp.coeFn_smul (v n p) (hW.toL2 (min p.2 t) - hW.toL2 (min p.1 t)),
        Lp.coeFn_sub (hW.toL2 (min p.2 t)) (hW.toL2 (min p.1 t)),
        hW.coeFn_toL2 (min p.2 t), hW.coeFn_toL2 (min p.1 t)] with ω h0 h1 h2 h3
      rw [h0]; simp only [Pi.smul_apply, smul_eq_mul]; rw [h1, Pi.sub_apply, h2, h3]
    · rw [smul_zero]; exact Lp.coeFn_zero ℝ 2 P
  filter_upwards [hcoe_sum, hcoe_terms] with ω hsum hterms
  rw [hsum, Finset.sum_apply]
  exact (Finset.sum_congr rfl hterms).symm

/-- **Past-independence for families of two-sided Wiener integrals**: if every `k i ∈ L²(ℝ)`
vanishes `volume`-a.e. on `(-∞, v]`, then the process `(hW.wienerIntegralReal (k i))_{i : ι}` is
stochastically independent of `twoSidedFiltration W hW.measurable_eval v`. -/
theorem indep_family_wienerIntegralReal_of_zero_Iic (hW : IsTwoSidedBrownianReal W P)
    {ι : Type*} {v : ℝ} {k : ι → Lp ℝ 2 (volume : Measure ℝ)}
    (hk : ∀ i : ι, k i =ᵐ[volume.restrict (Iic v)] 0) :
    Indep (MeasurableSpace.comap (fun ω (i : ι) ↦ hW.wienerIntegralReal (k i) ω) inferInstance)
      (twoSidedFiltration W hW.measurable_eval v) P := by
  let S := {p : ℝ × ℝ // p.1 ≤ p.2 ∧ p.2 ≤ v}
  let X : ι → Ω → ℝ := fun i ω ↦ hW.wienerIntegralReal (k i) ω
  let Y : S → Ω → ℝ := fun p ω ↦ W p.1.2 ω - W p.1.1 ω
  let K : ι ⊕ S → Lp ℝ 2 (volume : Measure ℝ) :=
    Sum.elim k fun p ↦ indicatorConstLp 2 (s := Ioc p.1.1 p.1.2) measurableSet_Ioc
      (volume_Ioc_ne_top _ _) 1
  have hXY_gp : IsGaussianProcess (Sum.elim X Y) P := by
    refine (hW.isGaussianProcess_wienerIntegralReal K).congr ?_
    rintro (i | p)
    · exact EventuallyEq.rfl
    · exact hW.coeFn_wienerIntegralReal_indicatorConstLp_Ioc_of_le p.2.1
  have hcov_zero (i : ι) (p : S) : cov[X i, Y p; P] = 0 := by
    have hY_ae : Y p =ᵐ[P] hW.wienerIntegralReal (K (Sum.inr p)) :=
      (hW.coeFn_wienerIntegralReal_indicatorConstLp_Ioc_of_le p.2.1).symm
    have hcov_eq : cov[X i, Y p; P] =
        cov[hW.wienerIntegralReal (k i), hW.wienerIntegralReal (K (Sum.inr p)); P] := by
      simp only [covariance, integral_congr_ae hY_ae]
      refine integral_congr_ae ?_
      filter_upwards [hY_ae] with ω hω
      rw [hω]
    rw [hcov_eq, hW.covariance_wienerIntegralReal, L2.inner_def]
    have hk_zero : ∀ᵐ x ∂volume, x ∈ Iic v → k i x = 0 :=
      (ae_restrict_iff' measurableSet_Iic).mp (hk i)
    have hind_ae := indicatorConstLp_coeFn (μ := (volume : Measure ℝ)) (p := 2)
      (hs := measurableSet_Ioc) (hμs := volume_Ioc_ne_top p.1.1 p.1.2) (c := (1 : ℝ))
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hk_zero, hind_ae] with x hkx hxind
    simp only [K, Sum.elim_inr, RCLike.inner_apply, conj_trivial]
    rw [hxind]
    by_cases hmem : x ∈ Ioc p.1.1 p.1.2
    · rw [hkx (hmem.2.trans p.2.2), mul_zero]; rfl
    · rw [Set.indicator_of_notMem hmem, zero_mul]; rfl
  have hindFun : IndepFun (fun ω (i : ι) ↦ X i ω) (fun ω (p : S) ↦ Y p ω) P :=
    hXY_gp.indepFun_of_covariance_eq_zero
      (fun i ↦ (Lp.stronglyMeasurable (hW.wienerIntegralReal (k i))).aemeasurable)
      (fun p ↦ ((hW.measurable_eval p.1.2).sub (hW.measurable_eval p.1.1)).aemeasurable)
      hcov_zero
  have hcomap_Y : MeasurableSpace.comap (fun ω (p : S) ↦ Y p ω) inferInstance =
      twoSidedFiltration W hW.measurable_eval v := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    apply le_antisymm
    · refine iSup_le fun p ↦ ?_
      rw [← measurable_iff_comap_le]
      exact measurable_sub_twoSidedFiltration W hW.measurable_eval p.2.1 p.2.2
    · rw [twoSidedFiltration_apply]
      refine iSup₂_le fun a b ↦ iSup₂_le fun hab hbv ↦ ?_
      exact le_iSup_of_le (⟨(a, b), hab, hbv⟩ : S) le_rfl
  rw [← hcomap_Y]
  exact hindFun

/-- **Past-independence for a single two-sided Wiener integral**: if `f ∈ L²(ℝ)` vanishes
`volume`-a.e. on `(-∞, v]`, then `hW.wienerIntegralReal f` is independent of
`twoSidedFiltration W hW.measurable_eval v`. -/
theorem indep_wienerIntegralReal_of_zero_Iic (hW : IsTwoSidedBrownianReal W P)
    {v : ℝ} {f : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : f =ᵐ[volume.restrict (Iic v)] 0) :
    Indep (MeasurableSpace.comap (hW.wienerIntegralReal f) inferInstance)
      (twoSidedFiltration W hW.measurable_eval v) P := by
  have hind := hW.indep_family_wienerIntegralReal_of_zero_Iic (ι := Unit) (k := fun _ ↦ f)
    (fun _ ↦ hf)
  have hle : MeasurableSpace.comap (hW.wienerIntegralReal f) inferInstance ≤
      MeasurableSpace.comap (fun ω (_ : Unit) ↦ hW.wienerIntegralReal f ω) inferInstance := by
    rw [← measurable_iff_comap_le]
    have hm : Measurable (fun g : Unit → ℝ ↦ g ()) := measurable_pi_apply ()
    exact hm.comp (comap_measurable _)
  exact indep_of_indep_of_le_left hind hle

end WienerGaussianAndFiltration

end IsTwoSidedBrownianReal

/-! ### Concrete existence of a two-sided Brownian motion -/

section Existence

/-- **Existence of a two-sided Brownian motion on a `[Nontrivial]` probability space**: there exist
a nontrivial measurable probability space `(Ω, P)` and a two-sided real Brownian motion
`W : ℝ → Ω → ℝ` whose sample paths are everywhere continuous on `ℝ` and satisfy `W 0 ω = 0` for
every `ω : Ω`. -/
theorem exists_isTwoSidedBrownianReal :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (W : ℝ → Ω → ℝ),
      IsTwoSidedBrownianReal W P ∧ (∀ ω, Continuous (W · ω)) ∧ (∀ ω, W 0 ω = 0) := by
  let Ω₀ := ℝ≥0 → ℝ
  let P₀ : Measure Ω₀ := BrownianReal.canonicalLaw
  have hpre : IsPreBrownianReal (fun t (ω : Ω₀) ↦ ω t) P₀ := BrownianReal.isPreBrownianReal_eval
  obtain ⟨B₀, hB₀_mod, hB₀_bm, hB₀_cont, -, -⟩ := hpre.exists_isBrownianReal_modification
  obtain ⟨B, hB_mod, hB_cont, hB_meas, hB_zero⟩ :=
    exists_measurable_continuous_modification (P := P₀) (X := B₀)
      (Good := fun w : ℝ≥0 → ℝ ↦ w 0 = 0) rfl hB₀_bm.eval_zero_ae_eq_zero
      (.of_forall hB₀_cont) (fun t ↦ hB₀_bm.aemeasurable t)
  have hB_bm : IsBrownianReal B P₀ :=
    { toIsPreBrownianReal := hB₀_bm.toIsPreBrownianReal.congr hB_mod
      cont := .of_forall hB_cont }
  let Ω := Ω₀ × Ω₀
  let P : Measure Ω := P₀.prod P₀
  let W : ℝ → Ω → ℝ := fun t ω ↦
    if 0 ≤ t then B t.toNNReal ω.1 else B (-t).toNNReal ω.2
  have hW_meas (t : ℝ) : Measurable (W t) := by
    dsimp only [W]
    split_ifs
    · exact (hB_meas t.toNNReal).comp measurable_fst
    · exact (hB_meas (-t).toNNReal).comp measurable_snd
  have hW_zero (ω : Ω) : W 0 ω = 0 := by
    simp [W, hB_zero ω.1]
  have hW_cont (ω : Ω) : Continuous (W · ω) := by
    have h1 : Continuous fun t : ℝ ↦ B t.toNNReal ω.1 :=
      (hB_cont ω.1).comp continuous_real_toNNReal
    have h2 : Continuous fun t : ℝ ↦ B (-t).toNNReal ω.2 :=
      (hB_cont ω.2).comp (continuous_real_toNNReal.comp continuous_neg)
    have hEq : (W · ω) =
        fun t : ℝ ↦ if (0 : ℝ) ≤ t then B t.toNNReal ω.1 else B (-t).toNNReal ω.2 := rfl
    rw [hEq]
    refine Continuous.if_le h1 h2 continuous_const continuous_id fun t ht ↦ ?_
    have ht0 : t = 0 := ht.symm
    subst ht0
    simp [hB_zero ω.1, hB_zero ω.2]
  have hW_pos_eq : (fun (t : ℝ≥0) (ω : Ω) ↦ W (t : ℝ) ω) = fun t ω ↦ B t ω.1 := by
    ext t ω
    simp [W, t.coe_nonneg]
  have hW_neg_eq : (fun (t : ℝ≥0) (ω : Ω) ↦ W (-(t : ℝ)) ω) = fun t ω ↦ B t ω.2 := by
    ext t ω
    by_cases ht : t = 0
    · subst ht; simp [W, hB_zero ω.1, hB_zero ω.2]
    · have hlt : -(t : ℝ) < 0 := neg_lt_zero.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))
      simp [W, not_le.mpr hlt]
  have hmp_fst : MeasurePreserving (Prod.fst : Ω → Ω₀) P P₀ := MeasureTheory.measurePreserving_fst
  have hmp_snd : MeasurePreserving (Prod.snd : Ω → Ω₀) P P₀ := MeasureTheory.measurePreserving_snd
  have hW_pos : IsBrownianReal (fun (t : ℝ≥0) (ω : Ω) ↦ W (t : ℝ) ω) P := by
    rw [hW_pos_eq]
    refine ⟨⟨fun I ↦ ?_⟩, .of_forall fun ω ↦ hB_cont ω.1⟩
    exact (hB_bm.hasLaw I).comp hmp_fst.hasLaw
  have hW_neg : IsBrownianReal (fun (t : ℝ≥0) (ω : Ω) ↦ W (-(t : ℝ)) ω) P := by
    rw [hW_neg_eq]
    refine ⟨⟨fun I ↦ ?_⟩, .of_forall fun ω ↦ hB_cont ω.2⟩
    exact (hB_bm.hasLaw I).comp hmp_snd.hasLaw
  have hind : IndepFun (fun (ω : Ω) (t : ℝ≥0) ↦ W (t : ℝ) ω)
      (fun (ω : Ω) (t : ℝ≥0) ↦ W (-(t : ℝ)) ω) P := by
    have h1 : (fun (ω : Ω) (t : ℝ≥0) ↦ W (t : ℝ) ω) = fun ω ↦ (fun t ↦ B t ω.1) := by
      ext ω t; exact congrFun (congrFun hW_pos_eq t) ω
    have h2 : (fun (ω : Ω) (t : ℝ≥0) ↦ W (-(t : ℝ)) ω) = fun ω ↦ (fun t ↦ B t ω.2) := by
      ext ω t; exact congrFun (congrFun hW_neg_eq t) ω
    rw [h1, h2]
    exact indepFun_prod (measurable_pi_iff.mpr hB_meas) (measurable_pi_iff.mpr hB_meas)
  refine ⟨Ω, inferInstance, inferInstance, P, inferInstance, W,
    ⟨hW_meas, .of_forall hW_cont, hW_pos, hW_neg, hind⟩, hW_cont, hW_zero⟩

end Existence

end ProbabilityTheory

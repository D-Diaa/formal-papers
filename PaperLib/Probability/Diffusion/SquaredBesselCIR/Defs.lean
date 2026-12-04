module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.Probability.StochasticCalculus.LevyCharacterization.Basic
import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Squared Bessel and Cox–Ingersoll–Ross Diffusions: Definitions, Space-Time Itô Calculus, and Clock

This module defines $\delta$-dimensional squared Bessel ($\mathrm{BESQ}^\delta$) and
Cox–Ingersoll–Ross ($\mathrm{CIR}$) diffusions on arbitrary raw filtrations under standard Lean
axioms, proves algebraic closure rules and the space-time exponential-affine Itô formula for
one-dimensional continuous Brownian Itô processes, and constructs the exponential time-change
clock, transition scale factor, time-changed filtration, and Lévy-verified time-changed Brownian
motion.

## Main declarations

* `ProbabilityTheory.IsSquaredBesselProcess`, `ProbabilityTheory.isSquaredBesselProcess_def`,
  `ProbabilityTheory.isSquaredBesselProcess_iff`,
  `ProbabilityTheory.IsSquaredBesselProcess.isItoProcess`,
  `ProbabilityTheory.IsSquaredBesselProcess.ae_nonneg`: squared Bessel SDE predicate and API.
* `ProbabilityTheory.IsCIRProcess`, `ProbabilityTheory.isCIRProcess_def`,
  `ProbabilityTheory.isCIRProcess_iff`, `ProbabilityTheory.IsCIRProcess.isItoProcess`,
  `ProbabilityTheory.IsCIRProcess.ae_nonneg`,
  `ProbabilityTheory.isSquaredBesselProcess_iff_isCIRProcess`: Cox–Ingersoll–Ross SDE predicate
  and specialization at `(δ, 0, 2)`.
* `ProbabilityTheory.IsItoProcess.smul`, `ProbabilityTheory.IsItoProcess.sub`,
  `ProbabilityTheory.IsItoProcess.mul`, `ProbabilityTheory.IsItoProcess.of_contDiff_time`,
  `ProbabilityTheory.IsItoProcess.exp_affine_spaceTime`: algebraic closure and space-time
  exponential-affine Itô calculus.
* `ProbabilityTheory.cirTimeChange`, `ProbabilityTheory.cirInvClock`,
  `ProbabilityTheory.cirEta`, `ProbabilityTheory.cirClock`,
  `ProbabilityTheory.cirTimeChangedFiltration`, `ProbabilityTheory.cirScaleIntegrand`,
  `ProbabilityTheory.integral_Ioc_cirClock`, `ProbabilityTheory.integrableOn_Ioc_cirClock`:
  exponential time-change clock, inverse clock, transition scale factor, and Lebesgue
  change-of-variables formulas.
* `ProbabilityTheory.cirTimeChangedBrownian`,
  `ProbabilityTheory.brownianIntegrable_cirScaleIntegrand`,
  `ProbabilityTheory.cirTimeChangedBrownian_ae_eq_of_le`,
  `ProbabilityTheory.ae_continuous_cirTimeChangedBrownian`,
  `ProbabilityTheory.isFilteredPreBrownianReal_cirTimeChangedBrownian`: construction, sample-path
  continuity, and Paul Lévy verification of the time-changed Brownian motion.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Squared Bessel and Cox–Ingersoll–Ross SDE predicates -/

section SDEPredicates
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A nonnegative continuous Itô process $Y$ driven by $(\mathcal{F}, B, P)$ is a
$\delta$-dimensional **squared Bessel process** ($\mathrm{BESQ}^\delta$) if
$\mathrm{d}Y_t = \delta\,\mathrm{d}t + 2\sqrt{Y_t}\,\mathrm{d}B_t$. -/
@[expose]
def IsSquaredBesselProcess (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (δ : ℝ)
    (Y : ℝ≥0 → Ω → ℝ) : Prop :=
  IsItoProcess ℱ B P Y (fun _ _ ↦ δ) (fun t ω ↦ 2 * Real.sqrt (Y t ω)) ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ Y t ω

/-- Unfolding characterization of `IsSquaredBesselProcess`. -/
theorem isSquaredBesselProcess_def (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (δ : ℝ) (Y : ℝ≥0 → Ω → ℝ) : IsSquaredBesselProcess ℱ B P δ Y ↔
      IsItoProcess ℱ B P Y (fun _ _ ↦ δ) (fun t ω ↦ 2 * Real.sqrt (Y t ω)) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ Y t ω := Iff.rfl

/-- Logical characterization of `IsSquaredBesselProcess`. -/
@[simp, grind =]
theorem isSquaredBesselProcess_iff {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {δ : ℝ} {Y : ℝ≥0 → Ω → ℝ} : IsSquaredBesselProcess ℱ B P δ Y ↔
      IsItoProcess ℱ B P Y (fun _ _ ↦ δ) (fun t ω ↦ 2 * Real.sqrt (Y t ω)) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ Y t ω := Iff.rfl

/-- Extract the underlying `IsItoProcess` witness from `IsSquaredBesselProcess`. -/
theorem IsSquaredBesselProcess.isItoProcess {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {δ : ℝ} {Y : ℝ≥0 → Ω → ℝ} (hY : IsSquaredBesselProcess ℱ B P δ Y) :
    IsItoProcess ℱ B P Y (fun _ _ ↦ δ) (fun t ω ↦ 2 * Real.sqrt (Y t ω)) := hY.1

/-- Extract almost-sure pathwise nonnegativity from `IsSquaredBesselProcess`. -/
theorem IsSquaredBesselProcess.ae_nonneg {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {δ : ℝ} {Y : ℝ≥0 → Ω → ℝ} (hY : IsSquaredBesselProcess ℱ B P δ Y) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ Y t ω := hY.2

/-- A nonnegative continuous Itô process $X$ driven by $(\mathcal{F}, W, P)$ is a
**Cox–Ingersoll–Ross (CIR) process** with parameters $(a, b, c)$ if
$\mathrm{d}X_t = (a + b X_t)\,\mathrm{d}t + c\sqrt{X_t}\,\mathrm{d}W_t$. -/
@[expose]
def IsCIRProcess (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (a b c : ℝ)
    (X : ℝ≥0 → Ω → ℝ) : Prop :=
  IsItoProcess ℱ W P X (fun t ω ↦ a + b * X t ω) (fun t ω ↦ c * Real.sqrt (X t ω)) ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω

/-- Unfolding characterization of `IsCIRProcess`. -/
theorem isCIRProcess_def (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (a b c : ℝ) (X : ℝ≥0 → Ω → ℝ) : IsCIRProcess ℱ W P a b c X ↔
      IsItoProcess ℱ W P X (fun t ω ↦ a + b * X t ω) (fun t ω ↦ c * Real.sqrt (X t ω)) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω := Iff.rfl

/-- Logical characterization of `IsCIRProcess`. -/
@[simp, grind =]
theorem isCIRProcess_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {a b c : ℝ} {X : ℝ≥0 → Ω → ℝ} : IsCIRProcess ℱ W P a b c X ↔
      IsItoProcess ℱ W P X (fun t ω ↦ a + b * X t ω) (fun t ω ↦ c * Real.sqrt (X t ω)) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω := Iff.rfl

/-- Extract the underlying `IsItoProcess` witness from `IsCIRProcess`. -/
theorem IsCIRProcess.isItoProcess {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {a b c : ℝ} {X : ℝ≥0 → Ω → ℝ} (hX : IsCIRProcess ℱ W P a b c X) :
    IsItoProcess ℱ W P X (fun t ω ↦ a + b * X t ω) (fun t ω ↦ c * Real.sqrt (X t ω)) := hX.1

/-- Extract almost-sure pathwise nonnegativity from `IsCIRProcess`. -/
theorem IsCIRProcess.ae_nonneg {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {a b c : ℝ} {X : ℝ≥0 → Ω → ℝ} (hX : IsCIRProcess ℱ W P a b c X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω := hX.2

/-- A $\delta$-dimensional squared Bessel process is a CIR process with parameters
$(\delta, 0, 2)$. -/
theorem isSquaredBesselProcess_iff_isCIRProcess {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {δ : ℝ} {Y : ℝ≥0 → Ω → ℝ} :
    IsSquaredBesselProcess ℱ B P δ Y ↔ IsCIRProcess ℱ B P δ 0 2 Y := by
  simp

end SDEPredicates

/-! ### 2. Itô process algebraic rules and space-time exponential-affine Itô lemma -/

section SpaceTimeIto
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ U μU σU V μV σV : ℝ≥0 → Ω → ℝ}

/-- Scaling a continuous Itô process by a real constant scales its drift and diffusion. -/
theorem IsItoProcess.smul (hX : IsItoProcess ℱ W P X μ σ) (c : ℝ) :
    IsItoProcess ℱ W P (fun t ω ↦ c * X t ω) (fun t ω ↦ c * μ t ω)
      (fun t ω ↦ c * σ t ω) := by
  have hW := hX.isFilteredPreBrownian
  refine ⟨hW, hX.ae_continuous_W, hX.isStronglyPredictable_X.const_mul c,
    hX.ae_continuous_X.mono fun _ hc ↦ continuous_const.mul hc,
    hX.stronglyPredictable_drift.const_mul c,
    hX.ae_integrableOn_drift.mono fun _ hi T ↦ (hi T).const_mul c,
    hX.locallyBrownianIntegrable_diff.const_mul c, ?_⟩
  filter_upwards [hX.eq_indist,
    hW.localItoIntegral_const_mul_indist hX.ae_continuous_W c
      hX.locallyBrownianIntegrable_diff] with ω h1 h2 t
  rw [h1 t, h2 t, integral_const_mul]
  ring

/-- Difference of two continuous Itô processes driven by $(\mathcal{F}, W, P)$. -/
theorem IsItoProcess.sub (h₁ : IsItoProcess ℱ W P U μU σU)
    (h₂ : IsItoProcess ℱ W P V μV σV) :
    IsItoProcess ℱ W P (U - V) (μU - μV) (σU - σV) := by
  convert h₁.add (h₂.smul (-1)) using 1 <;> ext t ω <;> simp [sub_eq_add_neg]

private lemma deriv_sq_formulas :
    deriv (fun x : ℝ ↦ x ^ 2) = (fun x : ℝ ↦ 2 * x) ∧
      deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
  have h1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x
    simp [pow_one, mul_comm]
  exact ⟨h1, by rw [h1]; ext x; simp⟩

/-- **Itô product rule** for two continuous Brownian Itô processes via polarization. -/
theorem IsItoProcess.mul (hU : IsItoProcess ℱ W P U μU σU)
    (hV : IsItoProcess ℱ W P V μV σV) :
    IsItoProcess ℱ W P (fun t ω ↦ U t ω * V t ω)
      (fun t ω ↦ U t ω * μV t ω + V t ω * μU t ω + σU t ω * σV t ω)
      (fun t ω ↦ U t ω * σV t ω + V t ω * σU t ω) := by
  have hsq : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2
  have hpol :=
    (((hU.add hV).comp_contDiff hsq).sub ((hU.sub hV).comp_contDiff hsq)).smul (1 / 4)
  obtain ⟨hd1, hd2⟩ := deriv_sq_formulas
  convert hpol using 1
  · ext t ω
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  · ext t ω
    rw [hd2, hd1]
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  · ext t ω
    rw [hd1]
    simp only [Pi.sub_apply, Pi.add_apply]
    ring

private lemma map_coe_nnvolume_Ioc (u v : ℝ≥0) :
    (nnvolume.restrict (Set.Ioc u v)).map (fun s : ℝ≥0 ↦ (s : ℝ)) =
      volume.restrict (Set.Ioc (u : ℝ) v) := by
  have hpre : ((fun s : ℝ≥0 ↦ (s : ℝ)) ⁻¹' Set.Ioc (u : ℝ) v) = Set.Ioc u v := by
    ext s
    simp
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    map_coe_nnvolume,
    Measure.restrict_restrict_of_subset
      fun x (hx : x ∈ Set.Ioc (u : ℝ) v) ↦ u.coe_nonneg.trans hx.1.le]

private lemma integrableOn_Ioc_nnvolume_iff {g : ℝ → ℝ} {T : ℝ≥0} :
    IntegrableOn (fun s : ℝ≥0 ↦ g (s : ℝ)) (Set.Ioc 0 T) nnvolume ↔
      IntegrableOn g (Set.Ioc (0 : ℝ) T) volume := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have h1 : (fun s : ℝ≥0 ↦ g (s : ℝ)) = g ∘ ((↑) : ℝ≥0 → ℝ) := rfl
  rw [IntegrableOn, h1, ← hemb.integrable_map_iff, map_coe_nnvolume_Ioc 0 T, NNReal.coe_zero]
  rfl

private lemma integral_Ioc_nnvolume_eq_intervalIntegral (g : ℝ → ℝ) (t : ℝ≥0) :
    (∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume) = ∫ x in (0 : ℝ)..(t : ℝ), g x := by
  have hmap := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := nnvolume.restrict (Set.Ioc 0 t)) (g := fun x : ℝ ↦ g (x.toNNReal : ℝ))
  rw [map_coe_nnvolume_Ioc 0 t] at hmap
  calc (∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume)
      = ∫ s in Set.Ioc 0 t, g (((s : ℝ).toNNReal : ℝ)) ∂nnvolume :=
        integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by simp)
    _ = ∫ x in Set.Ioc ((0 : ℝ≥0) : ℝ) t, g (x.toNNReal : ℝ) := hmap.symm
    _ = ∫ x in Set.Ioc (0 : ℝ) t, g x := by
        rw [NNReal.coe_zero]
        exact setIntegral_congr_fun measurableSet_Ioc fun x (hx : x ∈ Set.Ioc (0 : ℝ) t) ↦ by
          rw [Real.coe_toNNReal _ hx.1.le]
    _ = ∫ x in (0 : ℝ)..(t : ℝ), g x := (intervalIntegral.integral_of_le t.coe_nonneg).symm

/-- Any $C^1$ deterministic function $f : \mathbb{R} \to \mathbb{R}$ defines a continuous Itô
process $t \mapsto f(t)$ with drift $f'(t)$ and zero diffusion. -/
theorem IsItoProcess.of_contDiff_time (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    IsItoProcess ℱ W P (fun t _ ↦ f (t : ℝ)) (fun t _ ↦ deriv f (t : ℝ)) 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hf_cont : Continuous f := hf.continuous
  have hf'_cont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  refine ⟨hW, hc,
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hf_cont.comp NNReal.continuous_coe),
    Filter.Eventually.of_forall fun _ ↦ hf_cont.comp NNReal.continuous_coe,
    StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ hf'_cont.comp NNReal.continuous_coe),
    Filter.Eventually.of_forall fun _ T ↦ ?_,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  · rw [integrableOn_Ioc_nnvolume_iff]
    exact hf'_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · filter_upwards [hW.localItoIntegral_zero_indist hc] with ω h0 t
    have hftc : (∫ s in Set.Ioc 0 t, deriv f (s : ℝ) ∂nnvolume) = f (t : ℝ) - f 0 := by
      rw [integral_Ioc_nnvolume_eq_intervalIntegral]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt)
        (hf'_cont.intervalIntegrable 0 (t : ℝ))
    simp only [NNReal.coe_zero, h0 t, Pi.zero_apply, add_zero, hftc]
    ring

private lemma deriv_exp_neg_formulas :
    deriv (fun z : ℝ ↦ Real.exp (-z)) = (fun z : ℝ ↦ -Real.exp (-z)) ∧
      deriv (deriv (fun z : ℝ ↦ Real.exp (-z))) = fun z : ℝ ↦ Real.exp (-z) := by
  have h1 : deriv (fun z : ℝ ↦ Real.exp (-z)) = fun z : ℝ ↦ -Real.exp (-z) := by
    ext z
    simpa using (hasDerivAt_id z).neg.exp.deriv
  exact ⟨h1, by rw [h1]; ext z; simpa using (hasDerivAt_id z).neg.exp.neg.deriv⟩

/-- **Space-time exponential-affine Itô formula**: for any continuous Itô process $X$ and any
$C^1$ functions $\alpha, \beta : \mathbb{R} \to \mathbb{R}$, the process
$M_t = \alpha(t) \exp(-\beta(t) X_t)$ is a continuous Itô process with explicit drift and
diffusion. -/
theorem IsItoProcess.exp_affine_spaceTime (hX : IsItoProcess ℱ W P X μ σ)
    {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β) :
    IsItoProcess ℱ W P (fun t ω ↦ α (t : ℝ) * Real.exp (-β (t : ℝ) * X t ω))
      (fun t ω ↦ Real.exp (-β (t : ℝ) * X t ω) *
        (deriv α (t : ℝ) - α (t : ℝ) * deriv β (t : ℝ) * X t ω -
          α (t : ℝ) * β (t : ℝ) * μ t ω +
          (1 / 2) * α (t : ℝ) * (β (t : ℝ)) ^ 2 * (σ t ω) ^ 2))
      (fun t ω ↦ -α (t : ℝ) * β (t : ℝ) * Real.exp (-β (t : ℝ) * X t ω) * σ t ω) := by
  have hW := hX.isFilteredPreBrownian
  have hcW := hX.ae_continuous_W
  have hexp_cd : ContDiff ℝ 2 (fun z : ℝ ↦ Real.exp (-z)) :=
    Real.contDiff_exp.comp contDiff_neg
  have hM := (IsItoProcess.of_contDiff_time hW hcW hα).mul
    (((IsItoProcess.of_contDiff_time hW hcW hβ).mul hX).comp_contDiff hexp_cd)
  obtain ⟨hd1, hd2⟩ := deriv_exp_neg_formulas
  convert hM using 1
  · ext t ω
    simp only [neg_mul]
  · ext t ω
    rw [hd2, hd1]
    simp only [Pi.zero_apply, neg_mul]
    ring
  · ext t ω
    rw [hd1]
    simp only [Pi.zero_apply, neg_mul]
    ring

end SpaceTimeIto

/-! ### 3. CIR time-change clock, scale factor, and time-changed Brownian motion -/

section TimeChangeClock

/-- Exponential time-change clock $C_{b,c}(t) = \frac{c^2}{4b}(1 - e^{-bt})$
($b \neq 0, c > 0$). -/
def cirTimeChange (b c t : ℝ) : ℝ := c ^ 2 / (4 * b) * (1 - Real.exp (-b * t))

/-- Function-level unfolding lemma for `cirTimeChange`. -/
theorem cirTimeChange_def (b c : ℝ) :
    cirTimeChange b c = fun t ↦ c ^ 2 / (4 * b) * (1 - Real.exp (-b * t)) := by rfl

/-- Pointwise evaluation formula for `cirTimeChange`. -/
@[grind =]
theorem cirTimeChange_apply (b c t : ℝ) :
    cirTimeChange b c t = c ^ 2 / (4 * b) * (1 - Real.exp (-b * t)) := by rfl

/-- At $t = 0$, `cirTimeChange` vanishes. -/
@[simp]
theorem cirTimeChange_zero (b c : ℝ) : cirTimeChange b c 0 = 0 := by
  simp [cirTimeChange_apply]

/-- Derivative $C'_{b,c}(t) = \frac{c^2}{4} e^{-bt}$ for $b \neq 0$. -/
theorem hasDerivAt_cirTimeChange {b c : ℝ} (hb : b ≠ 0) (t : ℝ) :
    HasDerivAt (cirTimeChange b c) (c ^ 2 / 4 * Real.exp (-b * t)) t := by
  rw [cirTimeChange_def]
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-b * u)) (Real.exp (-b * t) * (-b)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-b)).exp
  refine (((hasDerivAt_const t 1).sub hexp).const_mul (c ^ 2 / (4 * b))).congr_deriv ?_
  field_simp
  ring

/-- Strict monotonicity of `cirTimeChange b c` on $\mathbb{R}$ for $b \neq 0, c > 0$. -/
theorem strictMono_cirTimeChange {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) :
    StrictMono (cirTimeChange b c) :=
  strictMono_of_deriv_pos fun t ↦ by
    rw [(hasDerivAt_cirTimeChange hb t).deriv]
    positivity

/-- Nonnegativity of `cirTimeChange b c t` for $t \ge 0$, $b \neq 0$, $c > 0$. -/
theorem cirTimeChange_nonneg {b c t : ℝ} (hb : b ≠ 0) (hc : 0 < c) (ht : 0 ≤ t) :
    0 ≤ cirTimeChange b c t := by
  rw [← cirTimeChange_zero b c]
  exact (strictMono_cirTimeChange hb hc).monotone ht

/-- Continuity of `cirTimeChange b c` on $\mathbb{R}$. -/
theorem continuous_cirTimeChange (b c : ℝ) : Continuous (cirTimeChange b c) := by
  rw [cirTimeChange_def]
  fun_prop

/-- Transition scale factor $\eta_{b,c}(h) = \frac{4}{c^2 h}$ if $b = 0$ and
$\frac{-4 b e^{bh}}{c^2 (1 - e^{bh})}$ if $b \neq 0$. -/
def cirEta (b c h : ℝ) : ℝ :=
  if b = 0 then 4 / (c ^ 2 * h) else -4 * b * Real.exp (b * h) / (c ^ 2 * (1 - Real.exp (b * h)))

/-- Unfolding formula for `cirEta`. -/
theorem cirEta_def (b c h : ℝ) :
    cirEta b c h = if b = 0 then 4 / (c ^ 2 * h)
      else -4 * b * Real.exp (b * h) / (c ^ 2 * (1 - Real.exp (b * h))) := by
  unfold cirEta
  split_ifs <;> rfl

/-- Pointwise evaluation formula for `cirEta`. -/
@[simp, grind =]
theorem cirEta_apply (b c h : ℝ) :
    cirEta b c h = if b = 0 then 4 / (c ^ 2 * h)
      else -4 * b * Real.exp (b * h) / (c ^ 2 * (1 - Real.exp (b * h))) :=
  cirEta_def b c h

/-- Positivity of $\eta_{b,c}(h)$ for all $b \in \mathbb{R}$, $c > 0$, $h > 0$. -/
theorem cirEta_pos (b : ℝ) {c h : ℝ} (hc : 0 < c) (hh : 0 < h) : 0 < cirEta b c h := by
  rw [cirEta_apply]
  split_ifs with hb0
  · positivity
  · rcases lt_or_gt_of_ne hb0 with hb | hb
    · have hexp : Real.exp (b * h) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hb hh)
      exact div_pos (by nlinarith [Real.exp_pos (b * h)]) (by nlinarith [sq_pos_of_pos hc])
    · have hexp : 1 < Real.exp (b * h) := Real.one_lt_exp_iff.mpr (mul_pos hb hh)
      exact div_pos_of_neg_of_neg
        (by nlinarith [Real.exp_pos (b * h)]) (by nlinarith [sq_pos_of_pos hc])

/-- Nonnegative-real CIR time-change clock
$C_{b,c} : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$. -/
@[expose]
def cirClock (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) (t : ℝ≥0) : ℝ≥0 :=
  ⟨cirTimeChange b c t, cirTimeChange_nonneg hb hc t.coe_nonneg⟩

/-- Function-level unfolding lemma for `cirClock`. -/
theorem cirClock_def (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) :
    cirClock b c hb hc = fun t ↦ ⟨cirTimeChange b c t, cirTimeChange_nonneg hb hc t.coe_nonneg⟩ :=
  rfl

/-- Coercion of `cirClock` to $\mathbb{R}$. -/
@[simp]
theorem coe_cirClock (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) (t : ℝ≥0) :
    (cirClock b c hb hc t : ℝ) = cirTimeChange b c t := rfl

/-- At $t = 0$, `cirClock` vanishes. -/
@[simp]
theorem cirClock_zero (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) : cirClock b c hb hc 0 = 0 := by
  ext
  simp

/-- Strict monotonicity of `cirClock`. -/
theorem strictMono_cirClock {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) :
    StrictMono (cirClock b c hb hc) := fun _ _ hst ↦ strictMono_cirTimeChange hb hc hst

/-- Monotonicity of `cirClock`. -/
theorem monotone_cirClock {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) :
    Monotone (cirClock b c hb hc) := (strictMono_cirClock hb hc).monotone

/-- Continuity of `cirClock`. -/
theorem continuous_cirClock {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) :
    Continuous (cirClock b c hb hc) :=
  continuous_induced_rng.mpr ((continuous_cirTimeChange b c).comp NNReal.continuous_coe)

/-- Time-changed filtration $\mathcal{F}_t = \mathcal{G}_{C_{b,c}(t)}$. -/
@[expose]
def cirTimeChangedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℝ≥0 mΩ) (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) : Filtration ℝ≥0 mΩ where
  seq t := 𝒢 (cirClock b c hb hc t)
  mono' _ _ hst := 𝒢.mono (monotone_cirClock hb hc hst)
  le' t := 𝒢.le (cirClock b c hb hc t)

/-- Evaluation of `cirTimeChangedFiltration` at time $t$. -/
@[simp, grind =]
theorem cirTimeChangedFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℝ≥0 mΩ) (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) (t : ℝ≥0) :
    cirTimeChangedFiltration 𝒢 b c hb hc t = 𝒢 (cirClock b c hb hc t) := rfl

/-- Inverse exponential clock $C_{b,c}^{-1}(u) = -\frac{1}{b}\ln(1 - \frac{4b}{c^2}u)$. -/
def cirInvClock (b c u : ℝ) : ℝ := -(1 / b) * Real.log (1 - 4 * b / c ^ 2 * u)

/-- Function-level unfolding lemma for `cirInvClock`. -/
theorem cirInvClock_def (b c : ℝ) :
    cirInvClock b c = fun u ↦ -(1 / b) * Real.log (1 - 4 * b / c ^ 2 * u) := by rfl

/-- Pointwise evaluation formula for `cirInvClock`. -/
@[grind =]
theorem cirInvClock_apply (b c u : ℝ) :
    cirInvClock b c u = -(1 / b) * Real.log (1 - 4 * b / c ^ 2 * u) := by rfl

/-- Left-inverse identity $C_{b,c}^{-1}(C_{b,c}(t)) = t$ for $b \neq 0$ and $c \neq 0$. -/
theorem cirInvClock_cirTimeChange {b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0) (t : ℝ) :
    cirInvClock b c (cirTimeChange b c t) = t := by
  have h1 : 1 - 4 * b / c ^ 2 * cirTimeChange b c t = Real.exp (-b * t) := by
    rw [cirTimeChange_apply]
    field_simp
    ring
  rw [cirInvClock_apply, h1, Real.log_exp]
  field_simp

private lemma one_sub_mul_cirClock_ge {b c : ℝ} (hb : b ≠ 0) {hc : 0 < c} {u t : ℝ≥0}
    (hut : u ≤ cirClock b c hb hc t) :
    min 1 (Real.exp (-b * (t : ℝ))) ≤ 1 - 4 * b / c ^ 2 * (u : ℝ) := by
  have hu_le : (u : ℝ) ≤ cirTimeChange b c t := NNReal.coe_le_coe.mpr hut
  rcases le_total 0 (4 * b / c ^ 2) with hbc | hbc
  · have h1 : 1 - 4 * b / c ^ 2 * cirTimeChange b c t = Real.exp (-b * (t : ℝ)) := by
      have hc0 : c ≠ 0 := hc.ne'
      rw [cirTimeChange_apply]
      field_simp
      ring
    exact (min_le_right _ _).trans (h1 ▸ by nlinarith)
  · exact (min_le_left _ _).trans (by nlinarith [u.coe_nonneg])

/-- Truncated deterministic integrand
$\Phi_{b,c}^{(n)}(u, \omega) = \mathbf{1}_{\{u \le C_{b,c}(n)\}}
\frac{2\sqrt{\exp(b\,C_{b,c}^{-1}(u))}}{c}$ generating the time-changed Brownian motion on
$[0, n]$. -/
def cirScaleIntegrand {Ω : Type*} (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c)
    (n : ℕ) (u : ℝ≥0) (_ : Ω) : ℝ :=
  if u ≤ cirClock b c hb hc n then 2 * Real.sqrt (Real.exp (b * cirInvClock b c u)) / c else 0

/-- Function-level unfolding lemma for `cirScaleIntegrand`. -/
theorem cirScaleIntegrand_def {Ω : Type*} (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) (n : ℕ) :
    cirScaleIntegrand (Ω := Ω) b c hb hc n = fun u _ ↦
      if u ≤ cirClock b c hb hc n then
        2 * Real.sqrt (Real.exp (b * cirInvClock b c u)) / c
      else 0 := by
  unfold cirScaleIntegrand
  ext u _
  split_ifs <;> rfl

/-- Pointwise evaluation formula for `cirScaleIntegrand`. -/
@[simp, grind =]
theorem cirScaleIntegrand_apply {Ω : Type*} (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c)
    (n : ℕ) (u : ℝ≥0) (ω : Ω) :
    cirScaleIntegrand b c hb hc n u ω =
      if u ≤ cirClock b c hb hc n then
        2 * Real.sqrt (Real.exp (b * cirInvClock b c u)) / c
      else 0 := by
  unfold cirScaleIntegrand
  split_ifs <;> rfl

/-- For every horizon $n \in \mathbb{N}$ and finite measure $P$, `cirScaleIntegrand` is
$(\mathcal{G}, P)$-Brownian integrable. -/
theorem brownianIntegrable_cirScaleIntegrand {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) (n : ℕ) :
    BrownianIntegrable 𝒢 P (cirScaleIntegrand b c hb hc n) := by
  classical
  let g : ℝ≥0 → ℝ := fun u ↦
    if u ≤ cirClock b c hb hc n then
      2 * Real.sqrt (Real.exp (b * cirInvClock b c u)) / c
    else 0
  have hmeas : Measurable g := by
    refine Measurable.ite measurableSet_Iic ?_ measurable_const
    simp_rw [cirInvClock_apply]
    fun_prop
  have hpred : IsStronglyPredictable 𝒢 (cirScaleIntegrand b c hb hc n) := by
    have heq : cirScaleIntegrand (Ω := Ω) b c hb hc n = fun u _ ↦ g u := by
      ext u _
      rw [cirScaleIntegrand_apply]
    rw [heq]
    exact (hmeas.comp 𝒢.measurable_fst_predictable).stronglyMeasurable
  let M : ℝ := 2 * Real.sqrt ((min 1 (Real.exp (-b * (n : ℝ))))⁻¹) / c
  refine ⟨hpred, fun _ ↦ MemLp.of_bound (hpred.mono 𝒢.predictable_le_prod).aestronglyMeasurable
    M (Filter.Eventually.of_forall fun ⟨u, ω⟩ ↦ ?_)⟩
  change |cirScaleIntegrand b c hb hc n u ω| ≤ M
  rw [cirScaleIntegrand_apply]
  split_ifs with hun
  · have hm : 0 < min 1 (Real.exp (-b * (n : ℝ))) := lt_min zero_lt_one (Real.exp_pos _)
    have hge := one_sub_mul_cirClock_ge hb hun
    have hexp : Real.exp (b * cirInvClock b c u) ≤ (min 1 (Real.exp (-b * (n : ℝ))))⁻¹ := by
      rw [show b * cirInvClock b c u = -Real.log (1 - 4 * b / c ^ 2 * u) by
        rw [cirInvClock_apply]; field_simp, Real.exp_neg, Real.exp_log (hm.trans_le hge)]
      exact inv_anti₀ hm hge
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hexp) (by positivity)) hc.le
  · rw [abs_zero]
    positivity

private lemma coe_cirTimeChange_toNNReal {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) {x : ℝ}
    (hx : 0 ≤ x) :
    (cirTimeChange b c x).toNNReal = cirClock b c hb hc x.toNNReal := by
  ext
  rw [Real.coe_toNNReal _ (cirTimeChange_nonneg hb hc hx), coe_cirClock, Real.coe_toNNReal _ hx]

/-- Lebesgue change-of-variables identity along `cirClock` on $(0, t]$. -/
theorem integral_Ioc_cirClock {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) (H : ℝ≥0 → ℝ) (t : ℝ≥0) :
    (∫ s in Set.Ioc 0 t,
        (c ^ 2 / 4 * Real.exp (-b * (s : ℝ))) * H (cirClock b c hb hc s) ∂nnvolume) =
      ∫ u in Set.Ioc 0 (cirClock b c hb hc t), H u ∂nnvolume := by
  have hLHS : (∫ s in Set.Ioc 0 t,
      (c ^ 2 / 4 * Real.exp (-b * (s : ℝ))) * H (cirClock b c hb hc s) ∂nnvolume) =
      ∫ s in Set.Ioc 0 t,
        (c ^ 2 / 4 * Real.exp (-b * (s : ℝ))) *
          H (cirClock b c hb hc (s : ℝ).toNNReal) ∂nnvolume := by
    simp only [Real.toNNReal_coe]
  have hRHS : (∫ u in Set.Ioc 0 (cirClock b c hb hc t), H u ∂nnvolume) =
      ∫ u in Set.Ioc 0 (cirClock b c hb hc t), H (u : ℝ).toNNReal ∂nnvolume := by
    simp only [Real.toNNReal_coe]
  rw [hLHS, hRHS, integral_Ioc_nnvolume_eq_intervalIntegral
      (fun x ↦ (c ^ 2 / 4 * Real.exp (-b * x)) * H (cirClock b c hb hc x.toNNReal)) t,
    integral_Ioc_nnvolume_eq_intervalIntegral (fun u ↦ H u.toNNReal) (cirClock b c hb hc t),
    intervalIntegral.integral_of_le t.coe_nonneg,
    intervalIntegral.integral_of_le (cirClock b c hb hc t).coe_nonneg,
    setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hcov := integral_Icc_deriv_smul_of_deriv_nonneg (f := cirTimeChange b c)
    (f' := fun x ↦ c ^ 2 / 4 * Real.exp (-b * x)) (g := fun u : ℝ ↦ H u.toNNReal)
    (continuous_cirTimeChange b c).continuousOn (fun x _ ↦ hasDerivAt_cirTimeChange hb x)
    (fun x _ ↦ by positivity) t.coe_nonneg
  simp only [cirTimeChange_zero] at hcov
  exact (setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
    rw [coe_cirTimeChange_toNNReal hb hc hx.1, smul_eq_mul]).trans hcov

/-- Lebesgue integrability equivalence along `cirClock` on $(0, t]$. -/
theorem integrableOn_Ioc_cirClock {b c : ℝ} (hb : b ≠ 0) (hc : 0 < c) (H : ℝ≥0 → ℝ) (t : ℝ≥0) :
    IntegrableOn
      (fun s : ℝ≥0 ↦ (c ^ 2 / 4 * Real.exp (-b * (s : ℝ))) * H (cirClock b c hb hc s))
      (Set.Ioc 0 t) nnvolume ↔ IntegrableOn H (Set.Ioc 0 (cirClock b c hb hc t)) nnvolume := by
  have hL : IntegrableOn
      (fun s : ℝ≥0 ↦ (c ^ 2 / 4 * Real.exp (-b * (s : ℝ))) * H (cirClock b c hb hc s))
      (Set.Ioc 0 t) nnvolume ↔
      IntegrableOn (fun x : ℝ ↦ (c ^ 2 / 4 * Real.exp (-b * x)) •
        H (cirTimeChange b c x).toNNReal) (Set.Icc 0 (t : ℝ)) volume := by
    have h1 : (fun s : ℝ≥0 ↦ (c ^ 2 / 4 * Real.exp (-b * (s : ℝ))) *
        H (cirClock b c hb hc s)) =
        fun s : ℝ≥0 ↦ (c ^ 2 / 4 * Real.exp (-b * (s : ℝ))) *
          H (cirClock b c hb hc (s : ℝ).toNNReal) := by
      ext s
      simp only [Real.toNNReal_coe]
    rw [h1, integrableOn_Ioc_nnvolume_iff (g := fun x : ℝ ↦
      (c ^ 2 / 4 * Real.exp (-b * x)) * H (cirClock b c hb hc x.toNNReal)),
      integrableOn_congr_set_ae Ioc_ae_eq_Icc]
    refine integrableOn_congr_fun (fun x (hx : x ∈ Set.Icc 0 (t : ℝ)) ↦ ?_) measurableSet_Icc
    rw [coe_cirTimeChange_toNNReal hb hc hx.1, smul_eq_mul]
  have hR : IntegrableOn H (Set.Ioc 0 (cirClock b c hb hc t)) nnvolume ↔
      IntegrableOn (fun u : ℝ ↦ H u.toNNReal)
        (Set.Icc (cirTimeChange b c 0) (cirTimeChange b c t)) volume := by
    have h1 : H = fun u : ℝ≥0 ↦ H (u : ℝ).toNNReal := by
      ext u
      simp only [Real.toNNReal_coe]
    conv_lhs => rw [h1]
    rw [integrableOn_Ioc_nnvolume_iff (g := fun u : ℝ ↦ H u.toNNReal),
      integrableOn_congr_set_ae Ioc_ae_eq_Icc, cirTimeChange_zero, coe_cirClock]
  rw [hL, hR]
  exact integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg (f := cirTimeChange b c)
    (f' := fun x ↦ c ^ 2 / 4 * Real.exp (-b * x)) (g := fun u : ℝ ↦ H u.toNNReal)
    (continuous_cirTimeChange b c).continuousOn
    (fun x _ ↦ hasDerivAt_cirTimeChange hb x) (fun x _ ↦ by positivity) t.coe_nonneg

private lemma itoQuadVar_cirScaleIntegrand_cirClock {Ω : Type*} (b c : ℝ) (hb : b ≠ 0)
    (hc : 0 < c) {t : ℝ≥0} {n : ℕ} (htn : t ≤ n) (ω : Ω) :
    itoQuadVar (cirScaleIntegrand b c hb hc n) (cirClock b c hb hc t) ω = (t : ℝ) := by
  rw [itoQuadVar_apply]
  have hsub : Set.Ioc 0 (cirClock b c hb hc t) ⊆ Set.Ioc 0 (cirClock b c hb hc n) :=
    Set.Ioc_subset_Ioc_right (monotone_cirClock hb hc htn)
  have hcongr : Set.EqOn (fun u ↦ (cirScaleIntegrand b c hb hc n u ω) ^ 2)
      (fun u ↦ 4 / c ^ 2 * Real.exp (b * cirInvClock b c u))
      (Set.Ioc 0 (cirClock b c hb hc t)) := fun u hu ↦ by
    have hun : u ≤ cirClock b c hb hc n := (hsub hu).2
    simp only [cirScaleIntegrand_apply, hun, ↓reduceIte]
    rw [div_pow, mul_pow, Real.sq_sqrt (Real.exp_pos _).le]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
    ← integral_Ioc_cirClock hb hc (fun u ↦ 4 / c ^ 2 * Real.exp (b * cirInvClock b c u)) t]
  have h1 : Set.EqOn (fun s : ℝ≥0 ↦ (c ^ 2 / 4 * Real.exp (-b * (s : ℝ))) *
      (4 / c ^ 2 * Real.exp (b * cirInvClock b c (cirClock b c hb hc s))))
      (fun _ ↦ (1 : ℝ)) (Set.Ioc 0 t) := fun s _ ↦ by
    have hc0 : c ≠ 0 := hc.ne'
    dsimp only
    rw [coe_cirClock, cirInvClock_cirTimeChange hb hc0 s, neg_mul, Real.exp_neg]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioc h1, setIntegral_const, smul_eq_mul,
    Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, mul_one]

/-- Time-changed Brownian motion
$W_t = 2 \int_0^t \frac{\sqrt{e^{bs}}}{c}\,\mathrm{d}B_{C_{b,c}(s)}$. -/
def cirTimeChangedBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) :
    ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ hB.itoIntegral (cirScaleIntegrand b c hb hc (Nat.floor t + 1))
    (cirClock b c hb hc t) ω

/-- Function-level unfolding lemma for `cirTimeChangedBrownian`. -/
theorem cirTimeChangedBrownian_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) :
    cirTimeChangedBrownian hB b c hb hc = fun t ω ↦
      hB.itoIntegral (cirScaleIntegrand b c hb hc (Nat.floor t + 1))
        (cirClock b c hb hc t) ω := by rfl

/-- Pointwise evaluation formula for `cirTimeChangedBrownian`. -/
@[simp, grind =]
theorem cirTimeChangedBrownian_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c)
    (t : ℝ≥0) (ω : Ω) :
    cirTimeChangedBrownian hB b c hb hc t ω =
      hB.itoIntegral (cirScaleIntegrand b c hb hc (Nat.floor t + 1))
        (cirClock b c hb hc t) ω := by rfl

/-- Consistency of `cirTimeChangedBrownian` across truncation horizons $N \ge t$. -/
theorem cirTimeChangedBrownian_ae_eq_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun u ↦ B u ω))
    (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) {t : ℝ≥0} {N : ℕ} (htN : t ≤ N) :
    cirTimeChangedBrownian hB b c hb hc t =ᵐ[P]
      hB.itoIntegral (cirScaleIntegrand b c hb hc N) (cirClock b c hb hc t) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have ht_fl : t ≤ ((Nat.floor t + 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast (Nat.lt_floor_add_one t).le
  filter_upwards [(hB.itoIntegral_indicator_Iic_indist hcB
      (brownianIntegrable_cirScaleIntegrand (P := P) b c hb hc (Nat.floor t + 1))
      (cirClock b c hb hc t)).ae_eq_eval (cirClock b c hb hc t),
    (hB.itoIntegral_indicator_Iic_indist hcB
      (brownianIntegrable_cirScaleIntegrand (P := P) b c hb hc N)
      (cirClock b c hb hc t)).ae_eq_eval (cirClock b c hb hc t)] with ω e2 e3
  rw [cirTimeChangedBrownian_apply]
  simp only [min_self] at e2 e3
  change hB.itoIntegral _ _ ω =
    hB.itoIntegral (cirScaleIntegrand b c hb hc (Nat.floor t + 1)) _ ω at e2
  change hB.itoIntegral _ _ ω = hB.itoIntegral (cirScaleIntegrand b c hb hc N) _ ω at e3
  have h_eq : hB.itoIntegral
      (fun u ω' ↦ if u ≤ cirClock b c hb hc t then
        cirScaleIntegrand b c hb hc (Nat.floor t + 1) u ω' else 0)
      (cirClock b c hb hc t) ω =
      hB.itoIntegral
      (fun u ω' ↦ if u ≤ cirClock b c hb hc t then
        cirScaleIntegrand b c hb hc N u ω' else 0)
      (cirClock b c hb hc t) ω := by
    congr 2
    ext u ω'
    by_cases hut : u ≤ cirClock b c hb hc t
    · have hu1 : u ≤ cirClock b c hb hc ((Nat.floor t : ℝ≥0) + 1) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hut.trans (monotone_cirClock hb hc ht_fl)
      have huN : u ≤ cirClock b c hb hc N := hut.trans (monotone_cirClock hb hc htN)
      simp [hut, hu1, huN]
    · simp [hut]
  exact e2.symm.trans (h_eq.trans e3)

/-- Sample paths of `cirTimeChangedBrownian` are $P$-almost surely continuous on
$\mathbb{R}_{\ge 0}$. -/
theorem ae_continuous_cirTimeChangedBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun u ↦ B u ω))
    (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ cirTimeChangedBrownian hB b c hb hc t ω) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let I : ℕ → ℝ≥0 → Ω → ℝ := fun n ↦ hB.itoIntegral (cirScaleIntegrand b c hb hc n)
  have hcont : ∀ n, ∀ᵐ ω ∂P, Continuous (fun u ↦ I n u ω) :=
    fun n ↦ hB.ae_continuous_itoIntegral hcB (brownianIntegrable_cirScaleIntegrand b c hb hc n)
  have hglue : ∀ k : ℕ,
      (fun ω ↦ I (k + 1) (cirClock b c hb hc ((k + 1 : ℕ) : ℝ≥0)) ω) =ᵐ[P]
        fun ω ↦ I (k + 2) (cirClock b c hb hc ((k + 1 : ℕ) : ℝ≥0)) ω := fun k ↦ by
    have hfl : Nat.floor ((k + 1 : ℕ) : ℝ≥0) + 1 = k + 2 := by
      rw [Nat.floor_natCast]
    refine (cirTimeChangedBrownian_ae_eq_of_le hB hcB b c hb hc
      (t := ((k + 1 : ℕ) : ℝ≥0)) (N := k + 1) le_rfl).symm.mono fun ω hω ↦ ?_
    simpa only [cirTimeChangedBrownian_apply, hfl, I] using hω
  filter_upwards [ae_all_iff.mpr hcont, ae_all_iff.mpr hglue] with ω hωc hωg
  have hIic : ∀ N : ℕ,
      ContinuousOn (fun t ↦ cirTimeChangedBrownian hB b c hb hc t ω) (Set.Iic (N : ℝ≥0)) := by
    intro N
    induction N with
    | zero =>
      have h0 : Set.Iic ((0 : ℕ) : ℝ≥0) = {0} := by
        ext t
        simp
      rw [h0]
      exact continuousOn_singleton _ _
    | succ N ih =>
      have hunion : Set.Iic ((N + 1 : ℕ) : ℝ≥0) =
          Set.Iic (N : ℝ≥0) ∪ Set.Icc (N : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0) := by
        ext t
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
        exact ⟨fun ht ↦ (le_total t (N : ℝ≥0)).imp_right fun hNt ↦ ⟨hNt, ht⟩,
          fun h ↦ h.elim (fun ht ↦ ht.trans (Nat.cast_le.mpr (Nat.le_succ N))) fun ht ↦ ht.2⟩
      have hseg : ContinuousOn (fun t ↦ cirTimeChangedBrownian hB b c hb hc t ω)
          (Set.Icc (N : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0)) := by
        refine ((hωc (N + 1)).comp (continuous_cirClock hb hc)).continuousOn.congr fun t ht ↦ ?_
        rcases eq_or_lt_of_le ht.2 with rfl | htlt
        · have hfl : Nat.floor ((N + 1 : ℕ) : ℝ≥0) + 1 = N + 2 := by
            rw [Nat.floor_natCast]
          simp only [Function.comp_apply, cirTimeChangedBrownian_apply, hfl, I]
          exact (hωg N).symm
        · have ht0 : (0 : ℝ≥0) ≤ t := zero_le
          have htlt' : t < (N : ℝ≥0) + 1 := by
            simpa only [Nat.cast_add, Nat.cast_one] using htlt
          have hfl : Nat.floor t = N := (Nat.floor_eq_iff ht0).mpr ⟨ht.1, htlt'⟩
          simp [I, hfl]
      rw [hunion]
      exact ih.union_of_isClosed hseg isClosed_Iic isClosed_Icc
  rw [continuous_iff_continuousAt]
  intro t₀
  let N : ℕ := Nat.floor t₀ + 1
  have htlt : t₀ < (N : ℝ≥0) := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t₀
  exact (hIic N).continuousAt
    (mem_nhds_iff.mpr ⟨Set.Iio (N : ℝ≥0), Set.Iio_subset_Iic_self, isOpen_Iio, htlt⟩)

/-- **Paul Lévy verification for the time-changed Brownian motion**: `cirTimeChangedBrownian` is
a filtered pre-Brownian motion with respect to `cirTimeChangedFiltration`. -/
theorem isFilteredPreBrownianReal_cirTimeChangedBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun u ↦ B u ω))
    (b c : ℝ) (hb : b ≠ 0) (hc : 0 < c) :
    IsFilteredPreBrownianReal (cirTimeChangedFiltration 𝒢 b c hb hc)
      (cirTimeChangedBrownian hB b c hb hc) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let ℱ := cirTimeChangedFiltration 𝒢 b c hb hc
  let W := cirTimeChangedBrownian hB b c hb hc
  have hadp : Adapted ℱ W := fun t ↦
    (((hB.isStronglyPredictable_itoIntegral hcB
      (brownianIntegrable_cirScaleIntegrand b c hb hc (Nat.floor t + 1))).stronglyAdapted
      (cirClock b c hb hc t)).measurable)
  have hcont := ae_continuous_cirTimeChangedBrownian hB hcB b c hb hc
  have h0 : W 0 =ᵐ[P] 0 := by
    have hfl : Nat.floor (0 : ℝ≥0) + 1 = 1 := by simp
    filter_upwards [hB.itoIntegral_zero_ae_eq hcB
      (brownianIntegrable_cirScaleIntegrand (P := P) b c hb hc 1)] with ω hω
    simpa [W, hfl] using hω
  have hW_memLp : ∀ t : ℝ≥0, MemLp (W t) 2 P := fun t ↦
    hB.memLp_itoIntegral hcB
      (brownianIntegrable_cirScaleIntegrand b c hb hc (Nat.floor t + 1))
      (cirClock b c hb hc t)
  have hM : Martingale W ℱ P := by
    refine ⟨fun t ↦ (hadp t).stronglyMeasurable, fun s t hst ↦ ?_⟩
    let N : ℕ := Nat.floor t + 1
    have htN : t ≤ (N : ℝ≥0) := by
      simpa only [N, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one t).le
    have hIN := hB.martingale_itoIntegral hcB
      (brownianIntegrable_cirScaleIntegrand (P := P) b c hb hc N)
    exact (condExp_congr_ae (cirTimeChangedBrownian_ae_eq_of_le hB hcB b c hb hc htN)).trans
      ((hIN.condExp_ae_eq (monotone_cirClock hb hc hst)).trans
        (cirTimeChangedBrownian_ae_eq_of_le hB hcB b c hb hc (hst.trans htN)).symm)
  have hMsq : Martingale (fun t ω ↦ W t ω ^ 2 - (t : ℝ)) ℱ P := by
    refine ⟨fun t ↦ ((hadp t).pow_const 2 |>.sub measurable_const).stronglyMeasurable,
      fun s t hst ↦ ?_⟩
    let N : ℕ := Nat.floor t + 1
    have htN : t ≤ (N : ℝ≥0) := by
      simpa only [N, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one t).le
    have hsN : s ≤ (N : ℝ≥0) := hst.trans htN
    have hqvm := hB.martingale_sq_itoIntegral_sub_itoQuadVar hcB
      (brownianIntegrable_cirScaleIntegrand (P := P) b c hb hc N)
    have hs_ae : (fun ω ↦ W s ω ^ 2 - (s : ℝ)) =ᵐ[P]
        fun ω ↦ hB.itoIntegral (cirScaleIntegrand b c hb hc N) (cirClock b c hb hc s) ω ^ 2 -
          itoQuadVar (cirScaleIntegrand b c hb hc N) (cirClock b c hb hc s) ω :=
      (cirTimeChangedBrownian_ae_eq_of_le hB hcB b c hb hc hsN).mono fun ω hω ↦ by
        dsimp only [W]
        rw [hω, itoQuadVar_cirScaleIntegrand_cirClock b c hb hc hsN ω]
    have ht_ae : (fun ω ↦ W t ω ^ 2 - (t : ℝ)) =ᵐ[P]
        fun ω ↦ hB.itoIntegral (cirScaleIntegrand b c hb hc N) (cirClock b c hb hc t) ω ^ 2 -
          itoQuadVar (cirScaleIntegrand b c hb hc N) (cirClock b c hb hc t) ω :=
      (cirTimeChangedBrownian_ae_eq_of_le hB hcB b c hb hc htN).mono fun ω hω ↦ by
        dsimp only [W]
        rw [hω, itoQuadVar_cirScaleIntegrand_cirClock b c hb hc htN ω]
    exact (condExp_congr_ae ht_ae).trans
      ((hqvm.condExp_ae_eq (monotone_cirClock hb hc hst)).trans hs_ae.symm)
  exact (isFilteredPreBrownianReal_iff_martingale_and_sq_sub hadp hcont h0).mpr
    ⟨hM, hW_memLp, hMsq⟩

end TimeChangeClock

end ProbabilityTheory

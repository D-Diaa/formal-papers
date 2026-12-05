module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Laminar Shear Profiles, Hölder Vorticity, and Conjugate Flow-Force Ordering

This module develops one-dimensional strip-coordinate laminar shear theory for steady
two-dimensional rotational gravity water waves on $[0, 1]$: Hölder vorticity classes and primitives,
admissible laminar speeds, vertical shear profiles $H_p(p; s)$, $H(p; s)$, $d(s)$, the dispersion
integral $I(s)$, the Bernoulli head $R(s)$, the auxiliary flow-force $\sigma(s; r)$, strict
flow-force ordering across conjugate laminar triples $(s_-, s_c, s_+)$ with the closed-form
irrotational conjugate speed, and the Dubreil–Jacotin hodograph flow-force and flux functionals.

## Main declarations

- `WaterWave.vorticityPrimitive`, `WaterWave.IsStripHolderVorticity`: strip vorticity primitive
  and $C^{0,\gamma}([0, 1])$ Hölder vorticity class with algebra closure and `HolderOnWith` bridge.
- `WaterWave.laminarRadicand`, `WaterWave.IsAdmissibleLaminarSpeed`,
  `WaterWave.not_isAdmissibleLaminarSpeed_zero`, `WaterWave.laminarDerivProfile`,
  `WaterWave.laminarHeightProfile`, `WaterWave.laminarDepth`: admissible laminar speeds and
  vertical profiles $H_p$, $H$, $d$.
- `WaterWave.laminarDispersionIntegral`, `WaterWave.laminarBernoulli`,
  `WaterWave.laminarAuxSigmaIntegrand`, `WaterWave.laminarAuxSigma`: dispersion integral $I(s)$,
  Bernoulli head $R(s)$, auxiliary flow-force $\sigma(s; r)$, and exact $s$-derivatives.
- `WaterWave.IsConjugateLaminarTriple`, `WaterWave.irrotationalConjugateSpeed`: conjugate laminar
  triples with critical minimization of $R$, strict gap $\sigma(s_+; r) < \sigma(s_-; r)$, and the
  explicit irrotational conjugate speed witness.
- `WaterWave.hodographFlowForceIntegrand`, `WaterWave.hodographFlowForce`,
  `WaterWave.flowForceFluxIntegrand`, `WaterWave.flowForceFlux`: hodograph flow-force functionals.
-/

@[expose] public section
noncomputable section

namespace WaterWave

open MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal Interval

/-! ### Private analytic helpers -/

private lemma abs_sub_le_rpow_of_mem_Icc {γ p₁ p₂ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Icc (0 : ℝ) 1) : |p₁ - p₂| ≤ |p₁ - p₂| ^ γ := by
  have hd : |p₁ - p₂| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hp₁.2, hp₂.1], by linarith [hp₂.2, hp₁.1]⟩
  by_cases h0 : p₁ - p₂ = 0
  · simp [h0, hγ₀.ne']
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr h0) hd hγ₁.le

private lemma hasDerivAt_intervalIntegral_zero_one_of_continuousOn
    {F F' : ℝ → ℝ → ℝ} {s s₁ s₂ : ℝ} (hs₁ : s₁ < s) (hs₂ : s < s₂)
    (hF : ContinuousOn (Function.uncurry F) (Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1))
    (hF' : ContinuousOn (Function.uncurry F') (Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1))
    (hd : ∀ s' ∈ Icc s₁ s₂, ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x ↦ F x p) (F' s' p) s') :
    HasDerivAt (fun x ↦ ∫ p in (0 : ℝ)..1, F x p) (∫ p in (0 : ℝ)..1, F' s p) s := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'
  have hslice : ∀ {G : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry G) (Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1) →
      ∀ {x : ℝ}, x ∈ Icc s₁ s₂ → ContinuousOn (G x) (Icc (0 : ℝ) 1) := by
    intro G hG x hx; exact hG.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hx, hp⟩
  have hsub : Ι (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (bound := fun _ ↦ C) (Icc_mem_nhds hs₁ hs₂) ?_
    ((hslice hF ⟨hs₁.le, hs₂.le⟩).intervalIntegrable_of_Icc zero_le_one)
    (((hslice hF' ⟨hs₁.le, hs₂.le⟩).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun p hp x hx ↦ hC (x, p) ⟨hx, hsub hp⟩) intervalIntegrable_const
    (Eventually.of_forall fun p hp x hx ↦ hd x hx p (hsub hp))).2
  filter_upwards [Icc_mem_nhds hs₁ hs₂] with x hx
  exact ((hslice hF hx).mono hsub).aestronglyMeasurable measurableSet_uIoc

/-! ### Hölder vorticity and vorticity primitive on `[0, 1]` -/

/-- Vorticity primitive $\Omega(p) = \int_0^p \omega(\tau)\,d\tau$ anchored at $p = 0$. -/
def vorticityPrimitive (ω : ℝ → ℝ) (p : ℝ) : ℝ := ∫ τ in (0 : ℝ)..p, ω τ

/-- Definitional function formula for `vorticityPrimitive`. -/
lemma vorticityPrimitive_def (ω : ℝ → ℝ) :
    vorticityPrimitive ω = fun p ↦ ∫ τ in (0 : ℝ)..p, ω τ := rfl

/-- Pointwise evaluation of `vorticityPrimitive`. -/
@[simp, grind =] lemma vorticityPrimitive_apply (ω : ℝ → ℝ) (p : ℝ) :
    vorticityPrimitive ω p = ∫ τ in (0 : ℝ)..p, ω τ := rfl

/-- Normalization $\Omega(0) = 0$ of `vorticityPrimitive`. -/
@[grind =] lemma vorticityPrimitive_zero (ω : ℝ → ℝ) : vorticityPrimitive ω 0 = 0 := by
  simp only [vorticityPrimitive_apply, intervalIntegral.integral_same]

/-- The vorticity primitive of the zero vorticity vanishes identically. -/
theorem vorticityPrimitive_const_zero (p : ℝ) : vorticityPrimitive (fun _ ↦ 0) p = 0 := by
  simp only [vorticityPrimitive_apply, intervalIntegral.integral_zero]

/-- Within-$[0, 1]$ derivative of `vorticityPrimitive` for continuous $\omega$ on $[0, 1]$. -/
theorem hasDerivWithinAt_vorticityPrimitive_Icc {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (vorticityPrimitive ω) (ω p) (Icc (0 : ℝ) 1) p := by
  have : Fact (p ∈ Icc (0 : ℝ) 1) := ⟨hp⟩
  exact integral_hasDerivWithinAt_right
    ((hω.mono (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc hp.1)
    (hω.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc p) (hω p hp)

/-- Continuity of `vorticityPrimitive` on $[0, 1]$ for continuous $\omega$ on $[0, 1]$. -/
theorem continuousOn_vorticityPrimitive_Icc {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) :
    ContinuousOn (vorticityPrimitive ω) (Icc (0 : ℝ) 1) :=
  fun _ hp ↦ (hasDerivWithinAt_vorticityPrimitive_Icc hω hp).continuousWithinAt

/-- Strip Hölder vorticity class $C^{0,\gamma}([0, 1])$: $0 < \gamma < 1$ and $\omega$ satisfies
a uniform $\gamma$-Hölder estimate on $[0, 1]$. -/
def IsStripHolderVorticity (γ : ℝ) (ω : ℝ → ℝ) : Prop :=
  0 < γ ∧ γ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ p₁ ∈ Icc (0 : ℝ) 1, ∀ p₂ ∈ Icc (0 : ℝ) 1, |ω p₁ - ω p₂| ≤ C * |p₁ - p₂| ^ γ

/-- Definitional unfolding of `IsStripHolderVorticity`. -/
@[simp, grind =] lemma isStripHolderVorticity_iff (γ : ℝ) (ω : ℝ → ℝ) :
    IsStripHolderVorticity γ ω ↔
      0 < γ ∧ γ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ p₁ ∈ Icc (0 : ℝ) 1, ∀ p₂ ∈ Icc (0 : ℝ) 1, |ω p₁ - ω p₂| ≤ C * |p₁ - p₂| ^ γ := Iff.rfl

section HolderProperties
variable {γ : ℝ}

/-- Positivity $0 < \gamma$ extracted from `IsStripHolderVorticity`. -/
lemma IsStripHolderVorticity.gamma_pos {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω) :
    0 < γ := hω.1

/-- Upper bound $\gamma < 1$ extracted from `IsStripHolderVorticity`. -/
lemma IsStripHolderVorticity.gamma_lt_one {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω) :
    γ < 1 := hω.2.1

/-- No function satisfies `IsStripHolderVorticity` when $\gamma \le 0$. -/
theorem not_isStripHolderVorticity_of_le_zero (hγ : γ ≤ 0) (ω : ℝ → ℝ) :
    ¬ IsStripHolderVorticity γ ω := fun hω ↦ not_lt_of_ge hγ hω.gamma_pos

/-- No function satisfies `IsStripHolderVorticity` when $1 \le \gamma$. -/
theorem not_isStripHolderVorticity_of_one_le (hγ : 1 ≤ γ) (ω : ℝ → ℝ) :
    ¬ IsStripHolderVorticity γ ω := fun hω ↦ not_lt_of_ge hγ hω.gamma_lt_one

/-- Every $\gamma$-Hölder vorticity on $[0, 1]$ is continuous on $[0, 1]$. -/
theorem IsStripHolderVorticity.continuousOn {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω) :
    ContinuousOn ω (Icc (0 : ℝ) 1) := by
  rcases hω with ⟨hγ₀, _, C, hC, hhold⟩
  rw [Metric.continuousOn_iff]; intro p₁ hp₁ ε hε
  refine ⟨(ε / (C + 1)) ^ (1 / γ), by positivity, fun p₂ hp₂ hp_dist ↦ ?_⟩
  rw [Real.dist_eq] at hp_dist ⊢
  have hδ : |p₂ - p₁| ^ γ ≤ ε / (C + 1) := by
    calc |p₂ - p₁| ^ γ ≤ ((ε / (C + 1)) ^ (1 / γ)) ^ γ :=
          Real.rpow_le_rpow (abs_nonneg _) hp_dist.le hγ₀.le
      _ = ε / (C + 1) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ₀.ne', Real.rpow_one]
  have hlt : C * (ε / (C + 1)) < ε := by
    have h1 := mul_lt_mul_of_pos_right (show C < C + 1 by linarith)
      (by positivity : 0 < ε / (C + 1))
    rwa [mul_div_cancel₀ _ (by positivity)] at h1
  exact ((hhold p₂ hp₂ p₁ hp₁).trans (mul_le_mul_of_nonneg_left hδ hC)).trans_lt hlt

/-- Every $\gamma$-Hölder vorticity on $[0, 1]$ is uniformly bounded on $[0, 1]$. -/
theorem IsStripHolderVorticity.exists_abs_le {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Icc (0 : ℝ) 1, |ω p| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hω.continuousOn
  exact ⟨max M 0, le_max_right M 0, fun p hp ↦ (hM p hp).trans (le_max_left M 0)⟩

/-- Bridge from `IsStripHolderVorticity` to Mathlib's `HolderOnWith` on $[0, 1]$. -/
theorem IsStripHolderVorticity.exists_holderOnWith {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω) :
    ∃ C : ℝ≥0, HolderOnWith C ⟨γ, hω.gamma_pos.le⟩ ω (Icc (0 : ℝ) 1) := by
  rcases hω with ⟨hγ₀, _, C, hC, hhold⟩
  let Cnn : ℝ≥0 := ⟨C, hC⟩; let γnn : ℝ≥0 := ⟨γ, hγ₀.le⟩
  refine ⟨Cnn, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  calc ENNReal.ofReal |ω p₁ - ω p₂|
      ≤ ENNReal.ofReal (C * |p₁ - p₂| ^ γ) := ENNReal.ofReal_le_ofReal (hhold p₁ hp₁ p₂ hp₂)
    _ = ↑Cnn * ENNReal.ofReal |p₁ - p₂| ^ (γnn : ℝ) := by
        rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_eq_coe_nnreal hC,
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hγ₀.le]; rfl

/-- Every affine vorticity $\omega(p) = a p + b$ lies in `IsStripHolderVorticity` for
$\gamma \in (0, 1)$. -/
theorem isStripHolderVorticity_affine (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (a b : ℝ) :
    IsStripHolderVorticity γ (fun p ↦ a * p + b) := by
  refine ⟨hγ₀, hγ₁, |a|, abs_nonneg a, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  rw [show a * p₁ + b - (a * p₂ + b) = a * (p₁ - p₂) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sub_le_rpow_of_mem_Icc hγ₀ hγ₁ hp₁ hp₂) (abs_nonneg a)

/-- Constant vorticity $\omega(p) = c$ lies in `IsStripHolderVorticity` for $\gamma \in (0, 1)$. -/
theorem isStripHolderVorticity_const (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (c : ℝ) :
    IsStripHolderVorticity γ (fun _ ↦ c) := by
  simpa using isStripHolderVorticity_affine hγ₀ hγ₁ 0 c

/-- Existential non-vacuity witness for `IsStripHolderVorticity`. -/
theorem exists_isStripHolderVorticity (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ ω : ℝ → ℝ, IsStripHolderVorticity γ ω :=
  ⟨fun p ↦ p, by simpa using isStripHolderVorticity_affine hγ₀ hγ₁ 1 0⟩

/-- A discontinuous step function on $[0, 1]$ fails `IsStripHolderVorticity`. -/
theorem not_isStripHolderVorticity_step (γ : ℝ) :
    ¬ IsStripHolderVorticity γ (fun p : ℝ ↦ if p ≤ 1 / 2 then (0 : ℝ) else 1) := by
  rintro ⟨hγ₀, _, C, hC, hhold⟩
  let δ : ℝ := min (1 / 2) ((1 / (2 * (C + 1))) ^ (1 / γ))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hle := hhold (1 / 2 + δ) ⟨by linarith, by linarith⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  have h1 : ¬ (1 / 2 + δ ≤ (1 / 2 : ℝ)) := by linarith
  simp only [h1, le_rfl, ↓reduceIte, sub_zero, abs_one, add_sub_cancel_left,
    abs_of_pos hδ_pos] at hle
  have hrpow : δ ^ γ ≤ 1 / (2 * (C + 1)) := by
    calc δ ^ γ ≤ ((1 / (2 * (C + 1))) ^ (1 / γ)) ^ γ :=
          Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hγ₀.le
      _ = 1 / (2 * (C + 1)) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ₀.ne', Real.rpow_one]
  have hlt : C * (1 / (2 * (C + 1))) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]; linarith
  linarith [mul_le_mul_of_nonneg_left hrpow hC]

/-- Existential negative witness for `IsStripHolderVorticity`. -/
theorem exists_not_isStripHolderVorticity (γ : ℝ) : ∃ ω : ℝ → ℝ, ¬ IsStripHolderVorticity γ ω :=
  ⟨fun p ↦ if p ≤ 1 / 2 then 0 else 1, not_isStripHolderVorticity_step γ⟩

/-- Addition closure of `IsStripHolderVorticity` on $[0, 1]$. -/
theorem IsStripHolderVorticity.add {f g : ℝ → ℝ}
    (hf : IsStripHolderVorticity γ f) (hg : IsStripHolderVorticity γ g) :
    IsStripHolderVorticity γ (fun p ↦ f p + g p) := by
  rcases hf with ⟨hγ₀, hγ₁, Cf, hCf, hff⟩; rcases hg with ⟨_, _, Cg, hCg, hgg⟩
  refine ⟨hγ₀, hγ₁, Cf + Cg, add_nonneg hCf hCg, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  rw [show f p₁ + g p₁ - (f p₂ + g p₂) = (f p₁ - f p₂) + (g p₁ - g p₂) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hff p₁ hp₁ p₂ hp₂) (hgg p₁ hp₁ p₂ hp₂))

/-- Scalar multiplication closure of `IsStripHolderVorticity` on $[0, 1]$. -/
theorem IsStripHolderVorticity.const_mul {f : ℝ → ℝ} (hf : IsStripHolderVorticity γ f) (c : ℝ) :
    IsStripHolderVorticity γ (fun p ↦ c * f p) := by
  rcases hf with ⟨hγ₀, hγ₁, C, hC, hff⟩
  refine ⟨hγ₀, hγ₁, |c| * C, mul_nonneg (abs_nonneg c) hC, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  rw [show c * f p₁ - c * f p₂ = c * (f p₁ - f p₂) by ring, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hff p₁ hp₁ p₂ hp₂) (abs_nonneg c)

/-- Negation closure of `IsStripHolderVorticity` on $[0, 1]$. -/
theorem IsStripHolderVorticity.neg {f : ℝ → ℝ} (hf : IsStripHolderVorticity γ f) :
    IsStripHolderVorticity γ (fun p ↦ -f p) := by simpa using hf.const_mul (-1)

/-- Subtraction closure of `IsStripHolderVorticity` on $[0, 1]$. -/
theorem IsStripHolderVorticity.sub {f g : ℝ → ℝ}
    (hf : IsStripHolderVorticity γ f) (hg : IsStripHolderVorticity γ g) :
    IsStripHolderVorticity γ (fun p ↦ f p - g p) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Multiplication closure of `IsStripHolderVorticity` on $[0, 1]$. -/
theorem IsStripHolderVorticity.mul {f g : ℝ → ℝ}
    (hf : IsStripHolderVorticity γ f) (hg : IsStripHolderVorticity γ g) :
    IsStripHolderVorticity γ (fun p ↦ f p * g p) := by
  obtain ⟨Mf, hMf, hbf⟩ := hf.exists_abs_le; obtain ⟨Mg, hMg, hbg⟩ := hg.exists_abs_le
  rcases hf with ⟨hγ₀, hγ₁, Cf, hCf, hff⟩; rcases hg with ⟨_, _, Cg, hCg, hgg⟩
  refine ⟨hγ₀, hγ₁, Mf * Cg + Mg * Cf, by positivity, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  rw [show f p₁ * g p₁ - f p₂ * g p₂ = f p₁ * (g p₁ - g p₂) + g p₂ * (f p₁ - f p₂) by ring]
  calc |f p₁ * (g p₁ - g p₂) + g p₂ * (f p₁ - f p₂)|
      ≤ |f p₁| * |g p₁ - g p₂| + |g p₂| * |f p₁ - f p₂| := by
        simpa only [abs_mul] using abs_add_le (f p₁ * (g p₁ - g p₂)) (g p₂ * (f p₁ - f p₂))
    _ ≤ Mf * (Cg * |p₁ - p₂| ^ γ) + Mg * (Cf * |p₁ - p₂| ^ γ) := add_le_add
        (mul_le_mul (hbf p₁ hp₁) (hgg p₁ hp₁ p₂ hp₂) (abs_nonneg _) hMf)
        (mul_le_mul (hbg p₂ hp₂) (hff p₁ hp₁ p₂ hp₂) (abs_nonneg _) hMg)
    _ = (Mf * Cg + Mg * Cf) * |p₁ - p₂| ^ γ := by ring

/-- Reciprocal closure of `IsStripHolderVorticity` on $[0, 1]$ uniformly away from zero. -/
theorem IsStripHolderVorticity.inv_of_ge_pos {δ : ℝ} {f : ℝ → ℝ}
    (hf : IsStripHolderVorticity γ f) (hδ : 0 < δ) (hle : ∀ p ∈ Icc (0 : ℝ) 1, δ ≤ |f p|) :
    IsStripHolderVorticity γ (fun p ↦ (f p)⁻¹) := by
  rcases hf with ⟨hγ₀, hγ₁, C, hC, hff⟩
  refine ⟨hγ₀, hγ₁, C / δ ^ 2, by positivity, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  have hf₁ : f p₁ ≠ 0 := abs_pos.mp (hδ.trans_le (hle p₁ hp₁))
  have hf₂ : f p₂ ≠ 0 := abs_pos.mp (hδ.trans_le (hle p₂ hp₂))
  rw [show (f p₁)⁻¹ - (f p₂)⁻¹ = -(f p₁ - f p₂) / (f p₁ * f p₂) by field_simp [hf₁, hf₂]; ring,
    abs_div, abs_neg, abs_mul]
  have hprod : δ ^ 2 ≤ |f p₁| * |f p₂| := by
    rw [sq]; exact mul_le_mul (hle p₁ hp₁) (hle p₂ hp₂) hδ.le (hδ.trans_le (hle p₁ hp₁)).le
  calc |f p₁ - f p₂| / (|f p₁| * |f p₂|)
      ≤ |f p₁ - f p₂| / δ ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hδ 2) hprod
    _ ≤ (C * |p₁ - p₂| ^ γ) / δ ^ 2 := div_le_div_of_nonneg_right (hff p₁ hp₁ p₂ hp₂) (sq_nonneg δ)
    _ = (C / δ ^ 2) * |p₁ - p₂| ^ γ := by ring

/-- Every $C^1([0, 1])$ function satisfies `IsStripHolderVorticity` for $\gamma \in (0, 1)$. -/
theorem isStripHolderVorticity_of_hasDerivWithinAt (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {f f' : ℝ → ℝ}
    (hf : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' p) (Icc (0 : ℝ) 1) p)
    (hf' : ContinuousOn f' (Icc (0 : ℝ) 1)) : IsStripHolderVorticity γ f := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'
  refine ⟨hγ₀, hγ₁, max M 0, le_max_right M 0, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun p hp ↦ (hM p hp).trans (le_max_left M 0)) (convex_Icc 0 1) hp₂ hp₁
  simp only [Real.norm_eq_abs] at hlip
  exact hlip.trans
    (mul_le_mul_of_nonneg_left (abs_sub_le_rpow_of_mem_Icc hγ₀ hγ₁ hp₁ hp₂) (le_max_right M 0))

end HolderProperties

/-! ### Laminar shear profiles, dispersion integral, Bernoulli constant, and auxiliary flow-force -/

/-- Radicand $s^2 - 2\Omega(p)$ entering the laminar vertical shear profile on $[0, 1]$. -/
def laminarRadicand (Ω : ℝ → ℝ) (s p : ℝ) : ℝ := s ^ 2 - 2 * Ω p

/-- Definitional function formula for `laminarRadicand`. -/
lemma laminarRadicand_def (Ω : ℝ → ℝ) (s : ℝ) :
    laminarRadicand Ω s = fun p ↦ s ^ 2 - 2 * Ω p := rfl

/-- Pointwise evaluation of `laminarRadicand`. -/
@[simp, grind =] lemma laminarRadicand_apply (Ω : ℝ → ℝ) (s p : ℝ) :
    laminarRadicand Ω s p = s ^ 2 - 2 * Ω p := rfl

/-- Admissibility of a laminar bed speed $s > 0$: $s^2 - 2\Omega(p) > 0$ on $[0, 1]$. -/
def IsAdmissibleLaminarSpeed (Ω : ℝ → ℝ) (s : ℝ) : Prop :=
  0 < s ∧ ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarRadicand Ω s p

/-- Definitional unfolding of `IsAdmissibleLaminarSpeed`. -/
@[simp, grind =] lemma isAdmissibleLaminarSpeed_iff (Ω : ℝ → ℝ) (s : ℝ) :
    IsAdmissibleLaminarSpeed Ω s ↔ 0 < s ∧ ∀ p ∈ Icc (0 : ℝ) 1, 0 < laminarRadicand Ω s p := Iff.rfl

/-- Laminar vertical derivative profile $H_p(p; s) = (s^2 - 2\Omega(p))^{-1/2}$. -/
def laminarDerivProfile (Ω : ℝ → ℝ) (s p : ℝ) : ℝ := (Real.sqrt (laminarRadicand Ω s p))⁻¹

/-- Definitional function formula for `laminarDerivProfile`. -/
lemma laminarDerivProfile_def (Ω : ℝ → ℝ) (s : ℝ) :
    laminarDerivProfile Ω s = fun p ↦ (Real.sqrt (laminarRadicand Ω s p))⁻¹ := rfl

/-- Pointwise evaluation of `laminarDerivProfile`. -/
@[simp, grind =] lemma laminarDerivProfile_apply (Ω : ℝ → ℝ) (s p : ℝ) :
    laminarDerivProfile Ω s p = (Real.sqrt (laminarRadicand Ω s p))⁻¹ := rfl

/-- Laminar vertical height profile $H(p; s) = \int_0^p H_p(\tau; s)\,d\tau$. -/
def laminarHeightProfile (Ω : ℝ → ℝ) (s p : ℝ) : ℝ := ∫ τ in (0 : ℝ)..p, laminarDerivProfile Ω s τ

/-- Definitional function formula for `laminarHeightProfile`. -/
lemma laminarHeightProfile_def (Ω : ℝ → ℝ) (s : ℝ) :
    laminarHeightProfile Ω s = fun p ↦ ∫ τ in (0 : ℝ)..p, laminarDerivProfile Ω s τ := rfl

/-- Pointwise evaluation of `laminarHeightProfile`. -/
@[simp, grind =] lemma laminarHeightProfile_apply (Ω : ℝ → ℝ) (s p : ℝ) :
    laminarHeightProfile Ω s p = ∫ τ in (0 : ℝ)..p, laminarDerivProfile Ω s τ := rfl

/-- Bed normalization $H(0; s) = 0$ of `laminarHeightProfile`. -/
@[grind =] lemma laminarHeightProfile_zero (Ω : ℝ → ℝ) (s : ℝ) :
    laminarHeightProfile Ω s 0 = 0 := by
  simp only [laminarHeightProfile_apply, intervalIntegral.integral_same]

/-- Total laminar depth $d(s) = H(1; s) = \int_0^1 H_p(\tau; s)\,d\tau$. -/
def laminarDepth (Ω : ℝ → ℝ) (s : ℝ) : ℝ := laminarHeightProfile Ω s 1

/-- Definitional function formula for `laminarDepth`. -/
lemma laminarDepth_def (Ω : ℝ → ℝ) : laminarDepth Ω = fun s ↦ laminarHeightProfile Ω s 1 := rfl

/-- Pointwise evaluation of `laminarDepth`. -/
@[simp, grind =] lemma laminarDepth_apply (Ω : ℝ → ℝ) (s : ℝ) :
    laminarDepth Ω s = laminarHeightProfile Ω s 1 := rfl

/-- Surface evaluation $H(1; s) = d(s)$ of `laminarHeightProfile`. -/
lemma laminarHeightProfile_one (Ω : ℝ → ℝ) (s : ℝ) :
    laminarHeightProfile Ω s 1 = laminarDepth Ω s := rfl

/-- Laminar dispersion integral $I(s) = \int_0^1 H_p(p; s)^3\,dp$. -/
def laminarDispersionIntegral (Ω : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 3

/-- Definitional function formula for `laminarDispersionIntegral`. -/
lemma laminarDispersionIntegral_def (Ω : ℝ → ℝ) :
    laminarDispersionIntegral Ω = fun s ↦ ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 3 := rfl

/-- Pointwise evaluation of `laminarDispersionIntegral`. -/
@[simp, grind =] lemma laminarDispersionIntegral_apply (Ω : ℝ → ℝ) (s : ℝ) :
    laminarDispersionIntegral Ω s = ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 3 := rfl

/-- Dimensionless laminar Bernoulli constant $R(s) = \frac{s^2}{2} - \Omega(1) + d(s)$. -/
def laminarBernoulli (Ω : ℝ → ℝ) (s : ℝ) : ℝ := s ^ 2 / 2 - Ω 1 + laminarDepth Ω s

/-- Definitional function formula for `laminarBernoulli`. -/
lemma laminarBernoulli_def (Ω : ℝ → ℝ) :
    laminarBernoulli Ω = fun s ↦ s ^ 2 / 2 - Ω 1 + laminarDepth Ω s := rfl

/-- Pointwise evaluation of `laminarBernoulli`. -/
@[simp, grind =] lemma laminarBernoulli_apply (Ω : ℝ → ℝ) (s : ℝ) :
    laminarBernoulli Ω s = s ^ 2 / 2 - Ω 1 + laminarDepth Ω s := rfl

/-- Integrand of the auxiliary laminar flow-force functional at parameter $(r, s, p)$. -/
def laminarAuxSigmaIntegrand (Ω : ℝ → ℝ) (r s p : ℝ) : ℝ :=
  (1 / (2 * (laminarDerivProfile Ω s p) ^ 2) - laminarHeightProfile Ω s p - Ω p + Ω 1 + r) *
    laminarDerivProfile Ω s p

/-- Definitional function formula for `laminarAuxSigmaIntegrand`. -/
lemma laminarAuxSigmaIntegrand_def (Ω : ℝ → ℝ) (r s : ℝ) :
    laminarAuxSigmaIntegrand Ω r s = fun p ↦
      (1 / (2 * (laminarDerivProfile Ω s p) ^ 2) - laminarHeightProfile Ω s p - Ω p + Ω 1 + r) *
        laminarDerivProfile Ω s p := rfl

/-- Pointwise evaluation of `laminarAuxSigmaIntegrand`. -/
@[simp, grind =] lemma laminarAuxSigmaIntegrand_apply (Ω : ℝ → ℝ) (r s p : ℝ) :
    laminarAuxSigmaIntegrand Ω r s p =
      (1 / (2 * (laminarDerivProfile Ω s p) ^ 2) - laminarHeightProfile Ω s p - Ω p + Ω 1 + r) *
        laminarDerivProfile Ω s p := rfl

/-- Auxiliary laminar flow-force functional $\sigma(s; r)$ at fixed Bernoulli constant $r$. -/
def laminarAuxSigma (Ω : ℝ → ℝ) (r s : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..1, laminarAuxSigmaIntegrand Ω r s p

/-- Definitional function formula for `laminarAuxSigma`. -/
lemma laminarAuxSigma_def (Ω : ℝ → ℝ) (r : ℝ) :
    laminarAuxSigma Ω r = fun s ↦ ∫ p in (0 : ℝ)..1, laminarAuxSigmaIntegrand Ω r s p := rfl

/-- Pointwise evaluation of `laminarAuxSigma`. -/
@[simp, grind =] lemma laminarAuxSigma_apply (Ω : ℝ → ℝ) (r s : ℝ) :
    laminarAuxSigma Ω r s = ∫ p in (0 : ℝ)..1, laminarAuxSigmaIntegrand Ω r s p := rfl

section ProfileProperties
variable {Ω : ℝ → ℝ}

/-- Strict positivity $0 < s$ extracted from `IsAdmissibleLaminarSpeed`. -/
lemma IsAdmissibleLaminarSpeed.pos {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) : 0 < s := hs.1

/-- Strict positivity of `laminarRadicand Ω s p` on $[0, 1]$ extracted from
`IsAdmissibleLaminarSpeed`. -/
lemma IsAdmissibleLaminarSpeed.radicand_pos {s p : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s)
    (hp : p ∈ Icc (0 : ℝ) 1) : 0 < laminarRadicand Ω s p := hs.2 p hp

/-- Zero bed speed $s = 0$ is never admissible for any vorticity primitive $\Omega$. -/
theorem not_isAdmissibleLaminarSpeed_zero (Ω : ℝ → ℝ) : ¬ IsAdmissibleLaminarSpeed Ω 0 :=
  fun h ↦ lt_irrefl (0 : ℝ) h.pos

/-- Monotonicity of `IsAdmissibleLaminarSpeed`: any $s_2 \ge s_1$ above admissible $s_1$ is
admissible. -/
theorem IsAdmissibleLaminarSpeed.of_le {s₁ s₂ : ℝ} (hs₁ : IsAdmissibleLaminarSpeed Ω s₁)
    (hle : s₁ ≤ s₂) : IsAdmissibleLaminarSpeed Ω s₂ :=
  ⟨hs₁.pos.trans_le hle, fun _ hp ↦ by
    have hrad := hs₁.radicand_pos hp; rw [laminarRadicand_apply] at hrad ⊢; nlinarith [hs₁.pos]⟩

/-- Characterization of admissible laminar speeds for $\Omega = 0$. -/
theorem isAdmissibleLaminarSpeed_zero_iff (s : ℝ) :
    IsAdmissibleLaminarSpeed (fun _ ↦ 0) s ↔ 0 < s :=
  ⟨fun hs ↦ hs.pos, fun hs ↦
    ⟨hs, fun _ _ ↦ by simp only [laminarRadicand_apply, mul_zero, sub_zero]; positivity⟩⟩

/-- Open-neighborhood stability of `IsAdmissibleLaminarSpeed` for continuous $\Omega$. -/
theorem exists_Icc_isAdmissibleLaminarSpeed (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) :
    ∃ s₁ s₂ : ℝ, s₁ < s ∧ s < s₂ ∧ ∀ s' ∈ Icc s₁ s₂, IsAdmissibleLaminarSpeed Ω s' := by
  obtain ⟨p₀, hp₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (continuousOn_const.sub (continuousOn_const.mul hΩ) :
      ContinuousOn (laminarRadicand Ω s) (Icc (0 : ℝ) 1))
  set m : ℝ := laminarRadicand Ω s p₀; have hm : 0 < m := hs.radicand_pos hp₀
  have hs_pos : 0 < s := hs.pos; set δ : ℝ := min (s / 2) (m / (4 * s))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ₁ : δ ≤ s / 2 := min_le_left _ _
  have hdiff : s ^ 2 - (s - δ) ^ 2 < m := by
    have hmul := mul_le_mul_of_nonneg_right (min_le_right (s / 2) (m / (4 * s)))
      (by positivity : (0 : ℝ) ≤ 2 * s)
    have hsimp : m / (4 * s) * (2 * s) = m / 2 := by field_simp [hs_pos.ne']; ring
    nlinarith
  have hs₁_adm : IsAdmissibleLaminarSpeed Ω (s - δ) := ⟨by linarith, fun p hp ↦ by
    have hmp : m ≤ laminarRadicand Ω s p := hmin hp
    rw [laminarRadicand_apply] at hmp ⊢; linarith⟩
  refine ⟨s - δ, s + 1, by linarith, by linarith, fun _ hs' ↦ hs₁_adm.of_le hs'.1⟩

/-- Strict positivity of `laminarDerivProfile` wherever `laminarRadicand` is positive. -/
theorem laminarDerivProfile_pos {s p : ℝ} (h : 0 < laminarRadicand Ω s p) :
    0 < laminarDerivProfile Ω s p := inv_pos.mpr (Real.sqrt_pos.mpr h)

/-- Explicit irrotational formula $H_p(p; s) = s^{-1}$ for $\Omega = 0$ and $s > 0$. -/
theorem laminarDerivProfile_zero_vorticity {s : ℝ} (hs : 0 < s) (p : ℝ) :
    laminarDerivProfile (fun _ ↦ 0) s p = s⁻¹ := by
  simp [laminarDerivProfile_apply, laminarRadicand_apply, Real.sqrt_sq hs.le]

/-- Strict anti-monotonicity of $s \mapsto H_p(p; s)$ in the speed parameter $s$. -/
theorem laminarDerivProfile_strictAnti {s₁ s₂ p : ℝ} (hs₁ : 0 < s₁) (hs : s₁ < s₂)
    (h : 0 < laminarRadicand Ω s₁ p) : laminarDerivProfile Ω s₂ p < laminarDerivProfile Ω s₁ p := by
  have hlt : laminarRadicand Ω s₁ p < laminarRadicand Ω s₂ p := by
    rw [laminarRadicand_apply, laminarRadicand_apply]; nlinarith
  rw [laminarDerivProfile_apply, laminarDerivProfile_apply]
  exact inv_strictAnti₀ (Real.sqrt_pos.mpr h) (Real.sqrt_lt_sqrt h.le hlt)

/-- Continuity of $p \mapsto H_p(p; s)$ on $[0, 1]$ for continuous $\Omega$ and admissible $s$. -/
theorem continuousOn_laminarDerivProfile (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) : ContinuousOn (laminarDerivProfile Ω s) (Icc (0 : ℝ) 1) :=
  (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (continuousOn_const.mul hΩ))).inv₀
    fun _ hp ↦ (Real.sqrt_pos.mpr (hs.radicand_pos hp)).ne'

/-- Joint continuity of $(s, p) \mapsto H_p(p; s)$ on $[s_1, s_2] \times [0, 1]$. -/
theorem continuousOn_uncurry_laminarDerivProfile (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s₁ s₂ : ℝ} (hadm : ∀ s' ∈ Icc s₁ s₂, IsAdmissibleLaminarSpeed Ω s') :
    ContinuousOn (Function.uncurry (laminarDerivProfile Ω)) (Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1) := by
  have hrad : ContinuousOn (fun z : ℝ × ℝ ↦ laminarRadicand Ω z.1 z.2)
      (Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1) := (continuousOn_fst.pow 2).sub
    (continuousOn_const.mul (hΩ.comp continuousOn_snd fun _ hz ↦ hz.2))
  exact (Real.continuous_sqrt.comp_continuousOn hrad).inv₀ fun z hz ↦
    (Real.sqrt_pos.mpr ((hadm z.1 hz.1).radicand_pos hz.2)).ne'

/-- Speed derivative $\partial_s H_p(p; s) = -s H_p(p; s)^3$ wherever the radicand is positive. -/
theorem hasDerivAt_laminarDerivProfile_s {s p : ℝ} (h : 0 < laminarRadicand Ω s p) :
    HasDerivAt (fun s' ↦ laminarDerivProfile Ω s' p) (-s * (laminarDerivProfile Ω s p) ^ 3) s := by
  have hd_rad : HasDerivAt (fun s' ↦ laminarRadicand Ω s' p) (2 * s) s := by
    simpa [laminarRadicand_apply] using ((hasDerivAt_id s).pow 2).sub_const (2 * Ω p)
  have hne : Real.sqrt (laminarRadicand Ω s p) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  refine ((hd_rad.sqrt h.ne').inv hne).congr_deriv ?_; rw [laminarDerivProfile_apply]; field_simp

/-- Vertical within-$[0, 1]$ derivative $(H_p)'(p; s) = \omega(p) H_p(p; s)^3$ for continuous
$\omega$ on $[0, 1]$. -/
theorem hasDerivWithinAt_laminarDerivProfile_Icc {ω : ℝ → ℝ}
    (hω : ContinuousOn ω (Icc (0 : ℝ) 1)) {s p : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (laminarDerivProfile (vorticityPrimitive ω) s)
      (ω p * (laminarDerivProfile (vorticityPrimitive ω) s p) ^ 3) (Icc (0 : ℝ) 1) p := by
  set Ω := vorticityPrimitive ω; have hrad := hs.radicand_pos hp
  have hd_rad : HasDerivWithinAt (laminarRadicand Ω s) (-2 * ω p) (Icc (0 : ℝ) 1) p := by
    rw [laminarRadicand_def]
    exact (((hasDerivWithinAt_vorticityPrimitive_Icc hω hp).const_mul 2).const_sub
      (s ^ 2)).congr_deriv (by ring)
  have hne : Real.sqrt (laminarRadicand Ω s p) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  refine ((hd_rad.sqrt hrad.ne').inv hne).congr_deriv ?_; rw [laminarDerivProfile_apply]; field_simp

/-- Interior Bernoulli identity $\frac{1}{2 H_p(p; s)^2} = \frac{s^2}{2} - \Omega(p)$. -/
theorem interior_bernoulli_laminarDerivProfile {s p : ℝ} (h : 0 < laminarRadicand Ω s p) :
    1 / (2 * (laminarDerivProfile Ω s p) ^ 2) = s ^ 2 / 2 - Ω p := by
  rw [laminarDerivProfile_apply, inv_pow, Real.sq_sqrt h.le, laminarRadicand_apply]
  have hne : s ^ 2 - 2 * Ω p ≠ 0 := h.ne'; field_simp [hne]

/-- Explicit irrotational height profile $H(p; s) = p / s$ for $\Omega = 0$ and $s > 0$. -/
theorem laminarHeightProfile_zero_vorticity {s : ℝ} (hs : 0 < s) (p : ℝ) :
    laminarHeightProfile (fun _ ↦ 0) s p = p / s := by
  have heq : laminarDerivProfile (fun _ ↦ 0) s = fun _ ↦ s⁻¹ :=
    funext (laminarDerivProfile_zero_vorticity hs)
  rw [laminarHeightProfile_apply, heq, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    div_eq_mul_inv]

/-- Within-$[0, 1]$ derivative $H'(p; s) = H_p(p; s)$ for continuous $\Omega$ and admissible $s$. -/
theorem hasDerivWithinAt_laminarHeightProfile (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s p : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (laminarHeightProfile Ω s) (laminarDerivProfile Ω s p) (Icc (0 : ℝ) 1) p := by
  have hcont := continuousOn_laminarDerivProfile hΩ hs; have : Fact (p ∈ Icc (0 : ℝ) 1) := ⟨hp⟩
  exact integral_hasDerivWithinAt_right
    ((hcont.mono (Icc_subset_Icc_right hp.2)).intervalIntegrable_of_Icc hp.1)
    (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc p) (hcont p hp)

/-- Continuity of $p \mapsto H(p; s)$ on $[0, 1]$ for continuous $\Omega$ and admissible $s$. -/
theorem continuousOn_laminarHeightProfile (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) : ContinuousOn (laminarHeightProfile Ω s) (Icc (0 : ℝ) 1) :=
  fun _ hp ↦ (hasDerivWithinAt_laminarHeightProfile hΩ hs hp).continuousWithinAt

/-- $C^2([0, 1])$ regularity of `laminarHeightProfile` for continuous $\omega$ and admissible
$s$. -/
theorem contDiffOn_two_laminarHeightProfile {ω : ℝ → ℝ} (hω : ContinuousOn ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) :
    ContDiffOn ℝ 2 (laminarHeightProfile (vorticityPrimitive ω) s) (Icc (0 : ℝ) 1) := by
  set Ω := vorticityPrimitive ω; have hΩ := continuousOn_vorticityPrimitive_Icc hω
  have huniq := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hHp_c1 : ContDiffOn ℝ 1 (laminarDerivProfile Ω s) (Icc (0 : ℝ) 1) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_derivWithin huniq]
    refine ⟨fun p hp ↦ (hasDerivWithinAt_laminarDerivProfile_Icc hω hs hp).differentiableWithinAt,
      by simp, contDiffOn_zero.mpr <|
        (hω.mul ((continuousOn_laminarDerivProfile hΩ hs).pow 3)).congr fun p hp ↦
          (hasDerivWithinAt_laminarDerivProfile_Icc hω hs hp).derivWithin (huniq p hp)⟩
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin huniq]
  refine ⟨fun p hp ↦ (hasDerivWithinAt_laminarHeightProfile hΩ hs hp).differentiableWithinAt,
    by simp, hHp_c1.congr fun p hp ↦
      (hasDerivWithinAt_laminarHeightProfile hΩ hs hp).derivWithin (huniq p hp)⟩

/-- Explicit irrotational depth $d(s) = s^{-1}$ for $\Omega = 0$ and $s > 0$. -/
theorem laminarDepth_zero_vorticity {s : ℝ} (hs : 0 < s) : laminarDepth (fun _ ↦ 0) s = s⁻¹ := by
  rw [laminarDepth_apply, laminarHeightProfile_zero_vorticity hs, one_div]

private lemma hasDerivAt_integral_laminarDerivProfile_pow (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (k : ℕ) (hk : 1 ≤ k) :
    HasDerivAt (fun s' ↦ ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s' p) ^ k)
      (-(k : ℝ) * s * ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ (k + 2)) s := by
  obtain ⟨s₁, s₂, hs₁, hs₂, hadm⟩ := exists_Icc_isAdmissibleLaminarSpeed hΩ hs
  have hcontHp := continuousOn_uncurry_laminarDerivProfile hΩ hadm
  have hcontF : ContinuousOn (Function.uncurry fun s' p ↦ (laminarDerivProfile Ω s' p) ^ k)
      (Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1) := hcontHp.pow k
  have hcontF' : ContinuousOn
      (Function.uncurry fun s' p ↦ -(k : ℝ) * s' * (laminarDerivProfile Ω s' p) ^ (k + 2))
      (Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1) :=
    (continuousOn_const.mul continuousOn_fst).mul (hcontHp.pow (k + 2))
  have hd := hasDerivAt_intervalIntegral_zero_one_of_continuousOn hs₁ hs₂ hcontF hcontF'
    fun s' hs' p hp ↦ by
      refine ((hasDerivAt_laminarDerivProfile_s ((hadm s' hs').radicand_pos hp)).pow k).congr_deriv
        ?_
      have hpow : (laminarDerivProfile Ω s' p) ^ (k - 1) * (laminarDerivProfile Ω s' p) ^ 3 =
          (laminarDerivProfile Ω s' p) ^ (k + 2) := by rw [← pow_add]; congr 1; omega
      linear_combination -(k : ℝ) * s' * hpow
  rw [← intervalIntegral.integral_const_mul]; exact hd

/-- Speed derivative $d'(s) = -s I(s)$ of `laminarDepth` at any admissible speed $s$. -/
theorem hasDerivAt_laminarDepth (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) :
    HasDerivAt (laminarDepth Ω) (-s * laminarDispersionIntegral Ω s) s := by
  simpa [laminarDepth_def, laminarHeightProfile_apply, laminarDispersionIntegral_apply] using
    hasDerivAt_integral_laminarDerivProfile_pow hΩ hs 1 le_rfl

/-- Strict positivity $I(s) > 0$ of the laminar dispersion integral at any admissible speed $s$. -/
theorem laminarDispersionIntegral_pos (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) : 0 < laminarDispersionIntegral Ω s := by
  rw [laminarDispersionIntegral_apply]
  exact integral_pos zero_lt_one ((continuousOn_laminarDerivProfile hΩ hs).pow 3)
    (fun p hp ↦ (pow_pos (laminarDerivProfile_pos (hs.radicand_pos (Ioc_subset_Icc_self hp))) 3).le)
    ⟨0, left_mem_Icc.mpr zero_le_one,
      pow_pos (laminarDerivProfile_pos (hs.radicand_pos (left_mem_Icc.mpr zero_le_one))) 3⟩

/-- Explicit irrotational dispersion integral $I(s) = (s^3)^{-1}$ for $\Omega = 0$ and $s > 0$. -/
theorem laminarDispersionIntegral_zero_vorticity {s : ℝ} (hs : 0 < s) :
    laminarDispersionIntegral (fun _ ↦ 0) s = (s ^ 3)⁻¹ := by
  have heq : (fun p ↦ (laminarDerivProfile (fun _ ↦ 0) s p) ^ 3) = fun _ ↦ (s ^ 3)⁻¹ := by
    funext p; rw [laminarDerivProfile_zero_vorticity hs, inv_pow]
  rw [laminarDispersionIntegral_apply, heq, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    one_mul]

/-- Parametric $s$-derivative $I'(s) = -3 s \int_0^1 H_p(p; s)^5\,dp$ of the dispersion integral. -/
theorem hasDerivAt_laminarDispersionIntegral (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) :
    HasDerivAt (laminarDispersionIntegral Ω)
      (-3 * s * ∫ p in (0 : ℝ)..1, (laminarDerivProfile Ω s p) ^ 5) s := by
  simpa [laminarDispersionIntegral_def] using
    hasDerivAt_integral_laminarDerivProfile_pow hΩ hs 3 (by norm_num)

/-- Continuity of `laminarDispersionIntegral` at every admissible speed $s$. -/
theorem continuousAt_laminarDispersionIntegral (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) : ContinuousAt (laminarDispersionIntegral Ω) s :=
  (hasDerivAt_laminarDispersionIntegral hΩ hs).continuousAt

/-- Continuity of `laminarDispersionIntegral` on the set of admissible laminar speeds. -/
theorem continuousOn_laminarDispersionIntegral (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) :
    ContinuousOn (laminarDispersionIntegral Ω) {s : ℝ | IsAdmissibleLaminarSpeed Ω s} :=
  fun _ hs ↦ (continuousAt_laminarDispersionIntegral hΩ hs).continuousWithinAt

/-- Strict anti-monotonicity of the laminar dispersion integral $s \mapsto I(s)$. -/
theorem laminarDispersionIntegral_strictAnti (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s₁ s₂ : ℝ}
    (hs₁ : IsAdmissibleLaminarSpeed Ω s₁) (hs : s₁ < s₂) :
    laminarDispersionIntegral Ω s₂ < laminarDispersionIntegral Ω s₁ := by
  have hs₂ : IsAdmissibleLaminarSpeed Ω s₂ := hs₁.of_le hs.le
  rw [laminarDispersionIntegral_apply, laminarDispersionIntegral_apply]
  have hpow_lt : ∀ p ∈ Icc (0 : ℝ) 1,
      (laminarDerivProfile Ω s₂ p) ^ 3 < (laminarDerivProfile Ω s₁ p) ^ 3 := fun p hp ↦
    pow_lt_pow_left₀ (laminarDerivProfile_strictAnti hs₁.pos hs (hs₁.radicand_pos hp))
      (laminarDerivProfile_pos (hs₂.radicand_pos hp)).le (by norm_num)
  exact integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    ((continuousOn_laminarDerivProfile hΩ hs₂).pow 3)
    ((continuousOn_laminarDerivProfile hΩ hs₁).pow 3)
    (fun p hp ↦ (hpow_lt p (Ioc_subset_Icc_self hp)).le)
    ⟨0, left_mem_Icc.mpr zero_le_one, hpow_lt 0 (left_mem_Icc.mpr zero_le_one)⟩

/-- Explicit irrotational Bernoulli constant $R(s) = s^2 / 2 + s^{-1}$ for $\Omega = 0$, $s > 0$. -/
theorem laminarBernoulli_zero {s : ℝ} (hs : 0 < s) :
    laminarBernoulli (fun _ ↦ 0) s = s ^ 2 / 2 + s⁻¹ := by
  rw [laminarBernoulli_apply, sub_zero, laminarDepth_zero_vorticity hs]

/-- Exact derivative $R'(s) = s (1 - I(s))$ of the laminar Bernoulli constant. -/
theorem hasDerivAt_laminarBernoulli (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) :
    HasDerivAt (laminarBernoulli Ω) (s * (1 - laminarDispersionIntegral Ω s)) s := by
  have hd₁ : HasDerivAt (fun s' ↦ s' ^ 2 / 2 - Ω 1) s s :=
    ((((hasDerivAt_id s).pow 2).div_const 2).sub_const (Ω 1)).congr_deriv (by simp)
  rw [laminarBernoulli_def]; exact (hd₁.add (hasDerivAt_laminarDepth hΩ hs)).congr_deriv (by ring)

/-- Strict anti-monotonicity of $R(s)$ on any convex admissible set with $I(s) > 1$ inside. -/
theorem laminarBernoulli_strictAntiOn_of_one_lt_dispersion (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {D : Set ℝ} (hD : Convex ℝ D) (hadm : ∀ s ∈ D, IsAdmissibleLaminarSpeed Ω s)
    (hdisp : ∀ s ∈ interior D, 1 < laminarDispersionIntegral Ω s) :
    StrictAntiOn (laminarBernoulli Ω) D := by
  refine strictAntiOn_of_deriv_neg hD
    (fun s hs ↦ (hasDerivAt_laminarBernoulli hΩ (hadm s hs)).continuousAt.continuousWithinAt) ?_
  intro s hs; have hadm_s := hadm s (interior_subset hs)
  rw [(hasDerivAt_laminarBernoulli hΩ hadm_s).deriv]; nlinarith [hadm_s.pos, hdisp s hs]

/-- Strict monotonicity of $R(s)$ on any convex admissible set with $I(s) < 1$ inside. -/
theorem laminarBernoulli_strictMonoOn_of_dispersion_lt_one (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {D : Set ℝ} (hD : Convex ℝ D) (hadm : ∀ s ∈ D, IsAdmissibleLaminarSpeed Ω s)
    (hdisp : ∀ s ∈ interior D, laminarDispersionIntegral Ω s < 1) :
    StrictMonoOn (laminarBernoulli Ω) D := by
  refine strictMonoOn_of_deriv_pos hD
    (fun s hs ↦ (hasDerivAt_laminarBernoulli hΩ (hadm s hs)).continuousAt.continuousWithinAt) ?_
  intro s hs; have hadm_s := hadm s (interior_subset hs)
  rw [(hasDerivAt_laminarBernoulli hΩ hadm_s).deriv]; nlinarith [hadm_s.pos, hdisp s hs]

/-- Exact speed derivative $\sigma'(s; r) = -s (r - R(s)) I(s)$ of the auxiliary laminar
flow-force functional. -/
theorem hasDerivAt_laminarAuxSigma (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) (r : ℝ) {s : ℝ}
    (hs : IsAdmissibleLaminarSpeed Ω s) :
    HasDerivAt (laminarAuxSigma Ω r)
      (-s * (r - laminarBernoulli Ω s) * laminarDispersionIntegral Ω s) s := by
  obtain ⟨s₁, s₂, hs₁, hs₂, hadm⟩ := exists_Icc_isAdmissibleLaminarSpeed hΩ hs
  have hcontSqrt : ContinuousOn (Function.uncurry fun s' p ↦ Real.sqrt (laminarRadicand Ω s' p))
      (Icc s₁ s₂ ×ˢ Icc (0 : ℝ) 1) :=
    Real.continuous_sqrt.comp_continuousOn <| (continuousOn_fst.pow 2).sub
      (continuousOn_const.mul (hΩ.comp continuousOn_snd fun _ hz ↦ hz.2))
  have hd_sqrt : HasDerivAt (fun s' ↦ ∫ p in (0 : ℝ)..1, Real.sqrt (laminarRadicand Ω s' p))
      (s * laminarDepth Ω s) s := by
    have hd := hasDerivAt_intervalIntegral_zero_one_of_continuousOn
      (F := fun s' p ↦ Real.sqrt (laminarRadicand Ω s' p))
      (F' := fun s' p ↦ s' * laminarDerivProfile Ω s' p) hs₁ hs₂ hcontSqrt
      (continuousOn_fst.mul (continuousOn_uncurry_laminarDerivProfile hΩ hadm))
      fun s' hs' p hp ↦ by
        have hrad := (hadm s' hs').radicand_pos hp
        have hd_rad : HasDerivAt (fun x ↦ laminarRadicand Ω x p) (2 * s') s' := by
          simpa [laminarRadicand_apply] using ((hasDerivAt_id s').pow 2).sub_const (2 * Ω p)
        refine (hd_rad.sqrt hrad.ne').congr_deriv ?_
        rw [laminarDerivProfile_apply]
        have hne : Real.sqrt (laminarRadicand Ω s' p) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
        field_simp [hne]
    rwa [intervalIntegral.integral_const_mul] at hd
  have hd_depth := hasDerivAt_laminarDepth hΩ hs
  have hd_tot : HasDerivAt
      (fun s' ↦ (∫ p in (0 : ℝ)..1, Real.sqrt (laminarRadicand Ω s' p)) -
        (laminarDepth Ω s') ^ 2 / 2 + (Ω 1 + r - s' ^ 2 / 2) * laminarDepth Ω s')
      (-s * (r - laminarBernoulli Ω s) * laminarDispersionIntegral Ω s) s := by
    have hd_c : HasDerivAt (fun s' ↦ Ω 1 + r - s' ^ 2 / 2) (-s) s :=
      ((((hasDerivAt_id s).pow 2).div_const 2).const_sub (Ω 1 + r)).congr_deriv (by simp)
    refine ((hd_sqrt.sub ((hd_depth.pow 2).div_const 2)).add (hd_c.mul hd_depth)).congr_deriv ?_
    rw [laminarBernoulli_apply]; ring
  refine hd_tot.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hs₁ hs₂] with s' hs'
  have hs'_adm := hadm s' hs'
  have hcontHp' := continuousOn_laminarDerivProfile hΩ hs'_adm
  have hcontH' := continuousOn_laminarHeightProfile hΩ hs'_adm
  have hint_s : IntervalIntegrable (fun p ↦ Real.sqrt (laminarRadicand Ω s' p)) volume 0 1 :=
    (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (continuousOn_const.mul hΩ))).intervalIntegrable_of_Icc zero_le_one
  have hint_hh : IntervalIntegrable
      (fun p ↦ laminarHeightProfile Ω s' p * laminarDerivProfile Ω s' p) volume 0 1 :=
    (hcontH'.mul hcontHp').intervalIntegrable_of_Icc zero_le_one
  have hint_c : IntervalIntegrable
      (fun p ↦ (Ω 1 + r - s' ^ 2 / 2) * laminarDerivProfile Ω s' p) volume 0 1 :=
    (continuousOn_const.mul hcontHp').intervalIntegrable_of_Icc zero_le_one
  have hint_HHp : ∫ p in (0 : ℝ)..1, laminarHeightProfile Ω s' p * laminarDerivProfile Ω s' p =
      (laminarDepth Ω s') ^ 2 / 2 := by
    have hftc := integral_eq_sub_of_hasDerivAt_of_le (a := (0 : ℝ)) (b := 1) zero_le_one
      (f := fun p ↦ (laminarHeightProfile Ω s' p) ^ 2 / 2)
      (f' := fun p ↦ laminarHeightProfile Ω s' p * laminarDerivProfile Ω s' p)
      ((hcontH'.pow 2).div_const 2)
      (fun p hp ↦ (((hasDerivWithinAt_laminarHeightProfile hΩ hs'_adm
        ⟨hp.1.le, hp.2.le⟩).hasDerivAt (Icc_mem_nhds hp.1 hp.2)).pow 2 |>.div_const 2).congr_deriv
        (by ring)) hint_hh
    rw [hftc, laminarHeightProfile_one, laminarHeightProfile_zero]; ring
  have hcongr : ∀ p ∈ uIcc (0 : ℝ) 1, laminarAuxSigmaIntegrand Ω r s' p =
      Real.sqrt (laminarRadicand Ω s' p) -
        laminarHeightProfile Ω s' p * laminarDerivProfile Ω s' p +
        (Ω 1 + r - s' ^ 2 / 2) * laminarDerivProfile Ω s' p := by
    intro p hp; have hrad := hs'_adm.radicand_pos (by rwa [uIcc_of_le zero_le_one] at hp)
    have hsq : Real.sqrt (laminarRadicand Ω s' p) =
        laminarRadicand Ω s' p * laminarDerivProfile Ω s' p := by
      rw [laminarDerivProfile_apply]
      have hne : Real.sqrt (laminarRadicand Ω s' p) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
      field_simp [hne]; exact Real.sq_sqrt hrad.le
    rw [laminarAuxSigmaIntegrand_apply, interior_bernoulli_laminarDerivProfile hrad, hsq,
      laminarRadicand_apply]; ring
  rw [laminarAuxSigma_apply, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add (hint_s.sub hint_hh) hint_c,
    intervalIntegral.integral_sub hint_s hint_hh, hint_HHp, intervalIntegral.integral_const_mul]
  rfl

/-- Strict anti-monotonicity of $\sigma(\cdot; r)$ on any convex admissible set with $R(s) < r$
inside. -/
theorem laminarAuxSigma_strictAntiOn_of_bernoulli_lt (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) {r : ℝ}
    {D : Set ℝ} (hD : Convex ℝ D) (hadm : ∀ s ∈ D, IsAdmissibleLaminarSpeed Ω s)
    (hbern : ∀ s ∈ interior D, laminarBernoulli Ω s < r) :
    StrictAntiOn (laminarAuxSigma Ω r) D := by
  refine strictAntiOn_of_deriv_neg hD
    (fun s hs ↦ (hasDerivAt_laminarAuxSigma hΩ r (hadm s hs)).continuousAt.continuousWithinAt) ?_
  intro s hs; have hadm_s := hadm s (interior_subset hs)
  rw [(hasDerivAt_laminarAuxSigma hΩ r hadm_s).deriv]
  linarith [mul_pos (mul_pos hadm_s.pos (sub_pos.mpr (hbern s hs)))
    (laminarDispersionIntegral_pos hΩ hadm_s)]

end ProfileProperties

/-! ### Conjugate laminar triples and explicit irrotational conjugate speed -/

/-- A triple $(s_-, s_c, s_+)$ is a conjugate laminar triple at Bernoulli constant $r$ for $\Omega$
if $s_- < s_c < s_+$, $s_-$ is admissible, $I(s_c) = 1$, and $R(s_-) = R(s_+) = r$. -/
def IsConjugateLaminarTriple (Ω : ℝ → ℝ) (r sMinus sCrit sPlus : ℝ) : Prop :=
  sMinus < sCrit ∧ sCrit < sPlus ∧ IsAdmissibleLaminarSpeed Ω sMinus ∧
    laminarDispersionIntegral Ω sCrit = 1 ∧
    laminarBernoulli Ω sMinus = r ∧ laminarBernoulli Ω sPlus = r

/-- Definitional unfolding of `IsConjugateLaminarTriple`. -/
@[simp, grind =] lemma isConjugateLaminarTriple_iff (Ω : ℝ → ℝ) (r sMinus sCrit sPlus : ℝ) :
    IsConjugateLaminarTriple Ω r sMinus sCrit sPlus ↔
      sMinus < sCrit ∧ sCrit < sPlus ∧ IsAdmissibleLaminarSpeed Ω sMinus ∧
        laminarDispersionIntegral Ω sCrit = 1 ∧
        laminarBernoulli Ω sMinus = r ∧ laminarBernoulli Ω sPlus = r := Iff.rfl

section TripleProperties
variable {Ω : ℝ → ℝ} {r sMinus sCrit sPlus s : ℝ}

/-- Every speed $s \ge s_-$ in a conjugate laminar triple is admissible. -/
theorem IsConjugateLaminarTriple.admissible_of_ge
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) (hs : sMinus ≤ s) :
    IsAdmissibleLaminarSpeed Ω s := hc.2.2.1.of_le hs

/-- Admissibility of the critical speed $s_c$ in a conjugate laminar triple. -/
lemma IsConjugateLaminarTriple.admissible_sCrit
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) :
    IsAdmissibleLaminarSpeed Ω sCrit := hc.admissible_of_ge hc.1.le

/-- Admissibility of the supercritical speed $s_+$ in a conjugate laminar triple. -/
lemma IsConjugateLaminarTriple.admissible_sPlus
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) :
    IsAdmissibleLaminarSpeed Ω sPlus := hc.admissible_of_ge (hc.1.trans hc.2.1).le

/-- Subcriticality $I(s) > 1$ for every admissible speed $s < s_c$. -/
theorem IsConjugateLaminarTriple.one_lt_dispersion_of_lt_sCrit
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus)
    (hs_adm : IsAdmissibleLaminarSpeed Ω s) (hs : s < sCrit) :
    1 < laminarDispersionIntegral Ω s :=
  hc.2.2.2.1 ▸ laminarDispersionIntegral_strictAnti hΩ hs_adm hs

/-- Supercriticality $I(s) < 1$ for every speed $s > s_c$. -/
theorem IsConjugateLaminarTriple.dispersion_lt_one_of_sCrit_lt
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus)
    (hs : sCrit < s) : laminarDispersionIntegral Ω s < 1 :=
  hc.2.2.2.1 ▸ laminarDispersionIntegral_strictAnti hΩ hc.admissible_sCrit hs

/-- Supercritical dispersion inequality $I(s_+) < 1$. -/
theorem IsConjugateLaminarTriple.dispersion_sPlus_lt_one (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) :
    laminarDispersionIntegral Ω sPlus < 1 := hc.dispersion_lt_one_of_sCrit_lt hΩ hc.2.1

/-- Subcritical dispersion inequality $1 < I(s_-)$. -/
theorem IsConjugateLaminarTriple.one_lt_dispersion_sMinus (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) :
    1 < laminarDispersionIntegral Ω sMinus := hc.one_lt_dispersion_of_lt_sCrit hΩ hc.2.2.1 hc.1

private lemma IsConjugateLaminarTriple.strictAntiOn_bernoulli_Icc
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus)
    {a b : ℝ} (ha : IsAdmissibleLaminarSpeed Ω a) (hb : b ≤ sCrit) :
    StrictAntiOn (laminarBernoulli Ω) (Icc a b) :=
  laminarBernoulli_strictAntiOn_of_one_lt_dispersion hΩ (convex_Icc a b)
    (fun _ hτ ↦ ha.of_le hτ.1) fun _ hτ ↦ by
      rw [interior_Icc] at hτ
      exact hc.one_lt_dispersion_of_lt_sCrit hΩ (ha.of_le hτ.1.le) (hτ.2.trans_le hb)

private lemma IsConjugateLaminarTriple.strictMonoOn_bernoulli_Icc
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus)
    {a b : ℝ} (ha : sCrit ≤ a) : StrictMonoOn (laminarBernoulli Ω) (Icc a b) :=
  laminarBernoulli_strictMonoOn_of_dispersion_lt_one hΩ (convex_Icc a b)
    (fun _ hτ ↦ hc.admissible_sCrit.of_le (ha.trans hτ.1)) fun _ hτ ↦ by
      rw [interior_Icc] at hτ; exact hc.dispersion_lt_one_of_sCrit_lt hΩ (ha.trans_lt hτ.1)

/-- Unique global minimization of $R(s)$ at $s_c$ among all admissible speeds. -/
theorem IsConjugateLaminarTriple.bernoulli_sCrit_lt_of_ne (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus)
    (hs_adm : IsAdmissibleLaminarSpeed Ω s) (hne : s ≠ sCrit) :
    laminarBernoulli Ω sCrit < laminarBernoulli Ω s := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hc.strictAntiOn_bernoulli_Icc hΩ hs_adm le_rfl ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  · exact hc.strictMonoOn_bernoulli_Icc hΩ le_rfl ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

/-- Strict minimization of $R(s)$ at $s_c$ across $[s_-, s_+]$. -/
theorem IsConjugateLaminarTriple.bernoulli_sCrit_lt_of_mem_Icc_of_ne
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus)
    (hs : s ∈ Icc sMinus sPlus) (hne : s ≠ sCrit) :
    laminarBernoulli Ω sCrit < laminarBernoulli Ω s :=
  hc.bernoulli_sCrit_lt_of_ne hΩ (hc.admissible_of_ge hs.1) hne

/-- The critical speed $s_c$ minimizes `laminarBernoulli` across $[s_-, s_+]$. -/
theorem IsConjugateLaminarTriple.isMinOn_bernoulli_sCrit (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) :
    IsMinOn (laminarBernoulli Ω) (Icc sMinus sPlus) sCrit := fun x hx ↦ by
  by_cases hne : x = sCrit
  · subst hne; exact le_rfl
  · exact (hc.bernoulli_sCrit_lt_of_mem_Icc_of_ne hΩ hx hne).le

/-- Strict inequality $R(s) < r$ across the open conjugate interval $(s_-, s_+)$. -/
theorem IsConjugateLaminarTriple.bernoulli_lt_of_mem_Ioo (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) (hs : s ∈ Ioo sMinus sPlus) :
    laminarBernoulli Ω s < r := by
  rcases lt_or_ge s sCrit with hlt | hge
  · exact hc.2.2.2.2.1 ▸ hc.strictAntiOn_bernoulli_Icc hΩ hc.2.2.1 le_rfl
      ⟨le_rfl, hc.1.le⟩ ⟨hs.1.le, hlt.le⟩ hs.1
  · exact hc.2.2.2.2.2 ▸ hc.strictMonoOn_bernoulli_Icc hΩ le_rfl
      ⟨hge, hs.2.le⟩ ⟨hc.2.1.le, le_rfl⟩ hs.2

/-- Strict critical Bernoulli deficit $R(s_c) < r$. -/
theorem IsConjugateLaminarTriple.bernoulli_sCrit_lt (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) :
    laminarBernoulli Ω sCrit < r := hc.bernoulli_lt_of_mem_Ioo hΩ ⟨hc.1, hc.2.1⟩

/-- Strict inequality $r < R(s)$ for every admissible subcritical speed $s < s_-$. -/
theorem IsConjugateLaminarTriple.bernoulli_gt_of_lt_sMinus (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus)
    (hs_adm : IsAdmissibleLaminarSpeed Ω s) (hs : s < sMinus) : r < laminarBernoulli Ω s :=
  hc.2.2.2.2.1 ▸ hc.strictAntiOn_bernoulli_Icc hΩ hs_adm hc.1.le ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩ hs

/-- Strict inequality $r < R(s)$ for every supercritical speed $s > s_+$. -/
theorem IsConjugateLaminarTriple.bernoulli_gt_of_sPlus_lt (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) (hs : sPlus < s) :
    r < laminarBernoulli Ω s :=
  hc.2.2.2.2.2 ▸ hc.strictMonoOn_bernoulli_Icc hΩ hc.2.1.le ⟨le_rfl, hs.le⟩ ⟨hs.le, le_rfl⟩ hs

/-- Strict conjugate flow-force gap $\sigma(s_+; r) < \sigma(s_-; r)$ for any conjugate laminar
triple on a continuous vorticity primitive $\Omega$. -/
theorem IsConjugateLaminarTriple.laminarAuxSigma_sPlus_lt_sMinus
    (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1)) (hc : IsConjugateLaminarTriple Ω r sMinus sCrit sPlus) :
    laminarAuxSigma Ω r sPlus < laminarAuxSigma Ω r sMinus := by
  have hlt : sMinus < sPlus := hc.1.trans hc.2.1
  have hanti := laminarAuxSigma_strictAntiOn_of_bernoulli_lt hΩ (convex_Icc sMinus sPlus)
    (fun _ hτ ↦ hc.admissible_of_ge hτ.1)
    (fun _ hτ ↦ by rw [interior_Icc] at hτ; exact hc.bernoulli_lt_of_mem_Ioo hΩ hτ)
  exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt

end TripleProperties

/-- Explicit subcritical conjugate speed $s_-(s) = \frac{-s^2 + \sqrt{s^4 + 8 s}}{2 s}$ paired
with any supercritical irrotational speed $s > 1$. -/
def irrotationalConjugateSpeed (s : ℝ) : ℝ := (-s ^ 2 + Real.sqrt (s ^ 4 + 8 * s)) / (2 * s)

/-- Definitional function formula for `irrotationalConjugateSpeed`. -/
lemma irrotationalConjugateSpeed_def :
    irrotationalConjugateSpeed = fun s ↦ (-s ^ 2 + Real.sqrt (s ^ 4 + 8 * s)) / (2 * s) := rfl

/-- Pointwise evaluation of `irrotationalConjugateSpeed`. -/
@[simp, grind =] lemma irrotationalConjugateSpeed_apply (s : ℝ) :
    irrotationalConjugateSpeed s = (-s ^ 2 + Real.sqrt (s ^ 4 + 8 * s)) / (2 * s) := rfl

/-- Positivity of `irrotationalConjugateSpeed s` for $s > 1$. -/
theorem irrotationalConjugateSpeed_pos {s : ℝ} (hs : 1 < s) : 0 < irrotationalConjugateSpeed s := by
  rw [irrotationalConjugateSpeed_apply]; have hs0 : 0 < s := zero_lt_one.trans hs
  have hsqrt : s ^ 2 < Real.sqrt (s ^ 4 + 8 * s) := by
    rw [← Real.sqrt_sq (sq_nonneg s)]; exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  exact div_pos (by linarith) (by positivity)

/-- Subcriticality `irrotationalConjugateSpeed s < 1` for $s > 1$. -/
theorem irrotationalConjugateSpeed_lt_one {s : ℝ} (hs : 1 < s) :
    irrotationalConjugateSpeed s < 1 := by
  rw [irrotationalConjugateSpeed_apply]; have hs0 : 0 < s := zero_lt_one.trans hs
  rw [div_lt_one (by positivity)]
  have hsqrt : Real.sqrt (s ^ 4 + 8 * s) < s ^ 2 + 2 * s := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ s ^ 2 + 2 * s)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  linarith

/-- Equal irrotational Bernoulli head at `irrotationalConjugateSpeed s` and $s > 1$. -/
theorem laminarBernoulli_irrotationalConjugateSpeed {s : ℝ} (hs : 1 < s) :
    laminarBernoulli (fun _ ↦ 0) (irrotationalConjugateSpeed s) =
      laminarBernoulli (fun _ ↦ 0) s := by
  set t := irrotationalConjugateSpeed s; have hs0 : 0 < s := zero_lt_one.trans hs
  have ht0 : 0 < t := irrotationalConjugateSpeed_pos hs
  rw [laminarBernoulli_zero ht0, laminarBernoulli_zero hs0]
  have h2st : 2 * s * t + s ^ 2 = Real.sqrt (s ^ 4 + 8 * s) := by
    change 2 * s * ((-s ^ 2 + Real.sqrt (s ^ 4 + 8 * s)) / (2 * s)) + s ^ 2 = _; field_simp; ring
  have hquad : s * t ^ 2 + s ^ 2 * t = 2 := by
    have hsq := congrArg (fun x ↦ x ^ 2) h2st; rw [Real.sq_sqrt (by positivity)] at hsq; nlinarith
  field_simp [hs0.ne', ht0.ne']; nlinarith

/-- Explicit irrotational conjugate laminar triple witness for every $s > 1$. -/
theorem isConjugateLaminarTriple_irrotational {s : ℝ} (hs : 1 < s) :
    IsConjugateLaminarTriple (fun _ ↦ 0) (laminarBernoulli (fun _ ↦ 0) s)
      (irrotationalConjugateSpeed s) 1 s :=
  ⟨irrotationalConjugateSpeed_lt_one hs, hs,
    (isAdmissibleLaminarSpeed_zero_iff _).mpr (irrotationalConjugateSpeed_pos hs),
    by rw [laminarDispersionIntegral_zero_vorticity zero_lt_one]; norm_num,
    laminarBernoulli_irrotationalConjugateSpeed hs, rfl⟩

/-- Right-hand limit $\lim_{s \to 1^+} s_-(s) = 1$ of `irrotationalConjugateSpeed`. -/
theorem tendsto_irrotationalConjugateSpeed_one :
    Tendsto irrotationalConjugateSpeed (nhdsWithin 1 (Ioi 1)) (nhds 1) := by
  have hcont : ContinuousAt irrotationalConjugateSpeed 1 := by
    rw [irrotationalConjugateSpeed_def]
    refine ((continuousAt_id.pow 2).neg.add (Real.continuous_sqrt.continuousAt.comp
      ((continuousAt_id.pow 4).add (continuousAt_const.mul continuousAt_id)))).div
      (continuousAt_const.mul continuousAt_id) (by norm_num)
  have hval : irrotationalConjugateSpeed 1 = 1 := by
    have h9 : Real.sqrt ((1 : ℝ) ^ 4 + 8 * 1) = 3 := by
      rw [show (1 : ℝ) ^ 4 + 8 * 1 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [irrotationalConjugateSpeed_apply, h9]; norm_num
  exact (show Tendsto irrotationalConjugateSpeed (nhds 1) (nhds 1) by
    simpa only [hval] using hcont.tendsto).mono_left nhdsWithin_le_nhds

/-- Negative witness for `IsConjugateLaminarTriple` when $s_c \le s_-$. -/
theorem not_isConjugateLaminarTriple_of_sCrit_le_sMinus {Ω : ℝ → ℝ}
    {r sMinus sCrit sPlus : ℝ} (h : sCrit ≤ sMinus) :
    ¬ IsConjugateLaminarTriple Ω r sMinus sCrit sPlus := fun hc ↦ not_lt_of_ge h hc.1

/-! ### Hodograph flow-force and flow-force flux functionals -/

/-- Pointwise integrand of the Dubreil–Jacotin hodograph flow-force functional. -/
def hodographFlowForceIntegrand (Ω : ℝ → ℝ) (r hVal hqVal hpVal p : ℝ) : ℝ :=
  ((1 - hqVal ^ 2) / (2 * hpVal ^ 2) - hVal - Ω p + Ω 1 + r) * hpVal

/-- Definitional function formula for `hodographFlowForceIntegrand`. -/
lemma hodographFlowForceIntegrand_def (Ω : ℝ → ℝ) (r : ℝ) :
    hodographFlowForceIntegrand Ω r = fun hVal hqVal hpVal p ↦
      ((1 - hqVal ^ 2) / (2 * hpVal ^ 2) - hVal - Ω p + Ω 1 + r) * hpVal := rfl

/-- Pointwise evaluation of `hodographFlowForceIntegrand`. -/
@[simp, grind =] lemma hodographFlowForceIntegrand_apply (Ω : ℝ → ℝ) (r hVal hqVal hpVal p : ℝ) :
    hodographFlowForceIntegrand Ω r hVal hqVal hpVal p =
      ((1 - hqVal ^ 2) / (2 * hpVal ^ 2) - hVal - Ω p + Ω 1 + r) * hpVal := rfl

/-- Cross-sectional Dubreil–Jacotin hodograph flow-force functional at horizontal coordinate $q$,
integrated over $p \in [0, 1]$. -/
def hodographFlowForce (Ω : ℝ → ℝ) (r : ℝ) (h hq hp : ℝ → ℝ → ℝ) (q : ℝ) : ℝ :=
  ∫ p in (0 : ℝ)..1, hodographFlowForceIntegrand Ω r (h q p) (hq q p) (hp q p) p

/-- Definitional function formula for `hodographFlowForce`. -/
lemma hodographFlowForce_def (Ω : ℝ → ℝ) (r : ℝ) (h hq hp : ℝ → ℝ → ℝ) :
    hodographFlowForce Ω r h hq hp = fun q ↦
      ∫ p in (0 : ℝ)..1, hodographFlowForceIntegrand Ω r (h q p) (hq q p) (hp q p) p := rfl

/-- Pointwise evaluation of `hodographFlowForce`. -/
@[simp, grind =] lemma hodographFlowForce_apply (Ω : ℝ → ℝ) (r : ℝ)
    (h hq hp : ℝ → ℝ → ℝ) (q : ℝ) :
    hodographFlowForce Ω r h hq hp q =
      ∫ p in (0 : ℝ)..1, hodographFlowForceIntegrand Ω r (h q p) (hq q p) (hp q p) p := rfl

/-- Pointwise integrand of the relative flow-force flux functional comparing $(h_q, w_p, h_p)$
against $H_p(\tau; s)$. -/
def flowForceFluxIntegrand (Ω : ℝ → ℝ) (hq wp hp : ℝ → ℝ → ℝ) (s q τ : ℝ) : ℝ :=
  (wp q τ) ^ 2 / (hp q τ * (laminarDerivProfile Ω s τ) ^ 2) - (hq q τ) ^ 2 / hp q τ

/-- Definitional function formula for `flowForceFluxIntegrand`. -/
lemma flowForceFluxIntegrand_def (Ω : ℝ → ℝ) (hq wp hp : ℝ → ℝ → ℝ) (s q : ℝ) :
    flowForceFluxIntegrand Ω hq wp hp s q = fun τ ↦
      (wp q τ) ^ 2 / (hp q τ * (laminarDerivProfile Ω s τ) ^ 2) - (hq q τ) ^ 2 / hp q τ := rfl

/-- Pointwise evaluation of `flowForceFluxIntegrand`. -/
@[simp, grind =] lemma flowForceFluxIntegrand_apply (Ω : ℝ → ℝ)
    (hq wp hp : ℝ → ℝ → ℝ) (s q τ : ℝ) :
    flowForceFluxIntegrand Ω hq wp hp s q τ =
      (wp q τ) ^ 2 / (hp q τ * (laminarDerivProfile Ω s τ) ^ 2) - (hq q τ) ^ 2 / hp q τ := rfl

/-- Relative flow-force flux functional $\Phi^{(s)}(q, p) = \int_0^p \bigl(
\frac{w_p(q, \tau)^2}{h_p(q, \tau) H_p(\tau; s)^2} - \frac{h_q(q, \tau)^2}{h_p(q, \tau)}
\bigr)\,d\tau$. -/
def flowForceFlux (Ω : ℝ → ℝ) (hq wp hp : ℝ → ℝ → ℝ) (s q p : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..p, flowForceFluxIntegrand Ω hq wp hp s q τ

/-- Definitional function formula for `flowForceFlux`. -/
lemma flowForceFlux_def (Ω : ℝ → ℝ) (hq wp hp : ℝ → ℝ → ℝ) (s q : ℝ) :
    flowForceFlux Ω hq wp hp s q = fun p ↦
      ∫ τ in (0 : ℝ)..p, flowForceFluxIntegrand Ω hq wp hp s q τ := rfl

/-- Pointwise evaluation of `flowForceFlux`. -/
@[simp, grind =] lemma flowForceFlux_apply (Ω : ℝ → ℝ) (hq wp hp : ℝ → ℝ → ℝ) (s q p : ℝ) :
    flowForceFlux Ω hq wp hp s q p =
      ∫ τ in (0 : ℝ)..p, flowForceFluxIntegrand Ω hq wp hp s q τ := rfl

end WaterWave

end
end

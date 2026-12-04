/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1_2.ModulatedGroup
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.WeightL2Isometry

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Weighted Sobolev and Hardy–Sobolev Spaces on Modulated LCA Groups

This module constructs the weighted $L^2$ Sobolev spaces $W^{s,2}(G)$ and the symmetric
Hardy–Sobolev spaces $W_{[-\alpha, \alpha]}^{s,2}(G)$ on an $\mathbb{R}_{>0}$-modulated locally
compact abelian group `G`, together with the physical-side logarithmic-moment seminorms for
even integer orders $s = 2N$.

For a modulated group `M : ModulatedGroup G` with modulus `|·|_G` and Sobolev weight
`w(g) = |log |g|_G|`, the Sobolev weight density of order $s \in \mathbb{R}$ is
$$
  \rho_s(g) = (1 + w(g)^2)^{s/2} = (1 + (\log |g|_G)^2)^{s/2},
$$
and the Sobolev space `M.SobolevSpace μ s` is defined as `Lp ℂ 2 (M.sobolevMeasure μ s)` where
`M.sobolevMeasure μ s = μ.withDensity (ENNReal.ofReal ∘ ρ_s)`. Multiplication by $\sqrt{\rho_s}$
gives an isometric isomorphism `M.sobolevToL2Isometry μ s : M.SobolevSpace μ s ≃ₗᵢ[ℂ] Lp ℂ 2 μ`.

For any $s > 1$ and Haar measure `μ` on a second-countable modulated group admitting a continuous
section `τ`, the reciprocal density $\rho_s^{-1}$ is `μ`-integrable, yielding the $L^1$-embedding
`M.integrable_of_sobolevSpace` as well as logarithmic-moment $L^1$-integrability
`M.integrable_log_pow_mul_of_sobolevSpace` for $k < N$ when $s = 2N$.

For $\alpha \in \mathbb{R}$, the Hardy–Sobolev spaces `M.HardySobolevSpace μ α s` and
`M.HardySobolevSmoothSpace μ α s` use the weights
$\max(|g|_G^{-2\alpha}, |g|_G^{2\alpha}) (1 + (\log |g|_G)^2)^{s/2}$ and
$(|g|_G^{-2\alpha} + |g|_G^{2\alpha}) (1 + (\log |g|_G)^2)^{s/2}$; the identity on representatives
induces a continuous linear equivalence `M.hardySobolevEquivSmooth μ α s` with distortion at most
$\sqrt{2}$, and at $\alpha = 0$ the space reduces isometrically to `M.SobolevSpace μ s`.

Finally, for $s = 2N$ ($N \in \mathbb{N}$), binomial expansion of $(1 + w(g)^2)^N$ yields the
continuous logarithmic-moment operators `M.logMomentCLM μ N k` ($0 \le k \le N$) and the
seminorm family `M.logMomentSeminorm μ N`, which satisfies the exact identity
$\|f\|_{W^{2N,2}}^2 = \sum_{k=0}^N \binom{N}{k} \|(\log |\cdot|_G)^k f\|_{L^2}^2$ and generates
the norm topology on `M.SobolevSpace μ (2 * N)` (`withSeminorms_logMomentSeminorm`).

## Main declarations

* `MeasureTheory.ModulatedGroup.sobolevDensity`, `MeasureTheory.ModulatedGroup.sobolevMeasure`,
  `MeasureTheory.ModulatedGroup.SobolevSpace`: the Sobolev weight density, weighted measure, and
  Hilbert space $W^{s,2}(G)$.
* `MeasureTheory.ModulatedGroup.sobolevToL2Isometry`: isometric identification
  `M.SobolevSpace μ s ≃ₗᵢ[ℂ] Lp ℂ 2 μ` via multiplication by $\sqrt{\rho_s}$.
* `MeasureTheory.ModulatedGroup.sobolevSpace_norm_sq_eq`,
  `MeasureTheory.ModulatedGroup.sobolevSpace_norm_eq`: weighted integral norm formulas.
* `MeasureTheory.ModulatedGroup.sobolevInclusionCLM`,
  `MeasureTheory.ModulatedGroup.sobolevToL2CLM`: contractive continuous inclusions for $s_1 \le s_2$
  and $s \ge 0$.
* `MeasureTheory.ModulatedGroup.integrable_inv_sobolevDensity`,
  `MeasureTheory.ModulatedGroup.integrable_of_sobolevSpace`,
  `MeasureTheory.ModulatedGroup.integrable_log_pow_mul_of_sobolevSpace`: $L^1$-embedding for
  $s > 1$ and logarithmic-moment integrability for $k < N$.
* `MeasureTheory.ModulatedGroup.hardySobolevDensity`,
  `MeasureTheory.ModulatedGroup.hardySobolevSmoothDensity`,
  `MeasureTheory.ModulatedGroup.hardySobolevMeasure`,
  `MeasureTheory.ModulatedGroup.hardySobolevSmoothMeasure`,
  `MeasureTheory.ModulatedGroup.HardySobolevSpace`,
  `MeasureTheory.ModulatedGroup.HardySobolevSmoothSpace`,
  `MeasureTheory.ModulatedGroup.hardySobolevEquivSmooth`,
  `MeasureTheory.ModulatedGroup.hardySobolevZeroEquivSobolev`: Hardy–Sobolev spaces for symmetric
  intervals $[-\alpha, \alpha]$ and equivalence with the smooth weight.
* `MeasureTheory.ModulatedGroup.logMomentCLM`,
  `MeasureTheory.ModulatedGroup.logMomentSeminorm`,
  `MeasureTheory.ModulatedGroup.norm_sq_eq_sum_choose_mul_logMomentSeminorm_sq`,
  `MeasureTheory.ModulatedGroup.withSeminorms_logMomentSeminorm`: physical-side logarithmic-moment
  operators, exact binomial norm identity, and seminorm topology equivalence.

## Source correspondence

* Weighted Sobolev spaces $W^{s,2}(G)$, symmetric Hardy–Sobolev spaces
  $W_{[-\alpha,\alpha]}^{s,2}(G)$, $L^1$-embeddings, and logarithmic-moment seminorms on modulated
  locally compact abelian groups.
-/

public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace MeasureTheory.ModulatedGroup

/-! ### Private auxiliary helpers -/

private lemma eq_rpow_one_div_two_of_sq_eq {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 = y) :
    x = y ^ ((1 : ℝ) / 2) := by
  rw [← h, ← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  norm_num

section MeasureHelpers

variable {α : Type*} [MeasurableSpace α]

/-- The `ℂ`-linear continuous map `Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₁` induced by a measure domination
`ν₁ ≤ c • ν₂` with finite constant `c`. -/
private noncomputable def lpOfMeasureLeSMul {ν₁ ν₂ : Measure α} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (h : ν₁ ≤ c • ν₂) : Lp ℂ 2 ν₂ →L[ℂ] Lp ℂ 2 ν₁ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).of_measure_le_smul hc h).toLp f
      map_add' := fun f₁ f₂ ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _
          ((Measure.absolutelyContinuous_of_le_smul h).ae_eq (Lp.coeFn_add f₁ f₂))
      map_smul' := fun a f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _
          ((Measure.absolutelyContinuous_of_le_smul h).ae_eq (Lp.coeFn_smul a f)) }
    (Real.sqrt c.toReal) fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      have h12 : (1 / (2 : ℝ≥0∞)).toReal = (1 : ℝ) / 2 := by
        rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
      have hmul : (c ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm (f : α → ℂ) 2 ν₂).toReal =
          Real.sqrt c.toReal * (eLpNorm (f : α → ℂ) 2 ν₂).toReal := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, h12, Real.sqrt_eq_rpow]
      rw [← hmul]
      refine ENNReal.toReal_mono ?_ (eLpNorm_le_of_measure_le_smul h)
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hc)
        (Lp.eLpNorm_ne_top f)

private theorem coeFn_lpOfMeasureLeSMul {ν₁ ν₂ : Measure α} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (h : ν₁ ≤ c • ν₂) (f : Lp ℂ 2 ν₂) :
    lpOfMeasureLeSMul hc h f =ᵐ[ν₁] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).of_measure_le_smul hc h)

private theorem norm_lpOfMeasureLeSMul_le {ν₁ ν₂ : Measure α} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (h : ν₁ ≤ c • ν₂) :
    ‖lpOfMeasureLeSMul hc h‖ ≤ Real.sqrt c.toReal :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

private theorem norm_lpOfMeasureLeSMul_apply_le {ν₁ ν₂ : Measure α} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (h : ν₁ ≤ c • ν₂) (f : Lp ℂ 2 ν₂) :
    ‖lpOfMeasureLeSMul hc h f‖ ≤ Real.sqrt c.toReal * ‖f‖ :=
  (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right (norm_lpOfMeasureLeSMul_le hc h) (norm_nonneg f))

end MeasureHelpers

/-! ### Sobolev weight density -/

section SobolevDensity

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

/-- The Sobolev weight density `(1 + w(g)^2)^(s / 2)` of order `s ∈ ℝ` on a modulated group. -/
noncomputable def sobolevDensity (M : ModulatedGroup G) (s : ℝ) (g : G) : ℝ :=
  (1 + M.sobolevWeight g ^ 2) ^ (s / 2)

/-- Unfolding lemma for `ModulatedGroup.sobolevDensity`. -/
theorem sobolevDensity_def (M : ModulatedGroup G) (s : ℝ) (g : G) :
    M.sobolevDensity s g = (1 + M.sobolevWeight g ^ 2) ^ (s / 2) :=
  (rfl)

/-- Expression of the Sobolev weight density in terms of `Real.log (M.normReal g)`. -/
theorem sobolevDensity_eq_log (M : ModulatedGroup G) (s : ℝ) (g : G) :
    M.sobolevDensity s g = (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2) := by
  rw [sobolevDensity_def, M.sobolevWeight_def, sq_abs]

/-- The Sobolev weight density is strictly positive everywhere. -/
theorem sobolevDensity_pos (M : ModulatedGroup G) (s : ℝ) (g : G) :
    0 < M.sobolevDensity s g := by
  rw [sobolevDensity_def]
  positivity

/-- The Sobolev weight density is nonnegative everywhere. -/
theorem sobolevDensity_nonneg (M : ModulatedGroup G) (s : ℝ) (g : G) :
    0 ≤ M.sobolevDensity s g :=
  (M.sobolevDensity_pos s g).le

@[simp]
theorem sobolevDensity_zero (M : ModulatedGroup G) (g : G) :
    M.sobolevDensity 0 g = 1 := by
  simp [sobolevDensity_def]

@[simp]
theorem sobolevDensity_one (M : ModulatedGroup G) (s : ℝ) :
    M.sobolevDensity s 1 = 1 := by
  simp [sobolevDensity_def]

@[simp]
theorem sobolevDensity_inv (M : ModulatedGroup G) (s : ℝ) (g : G) :
    M.sobolevDensity s g⁻¹ = M.sobolevDensity s g := by
  simp [sobolevDensity_def]

/-- For nonnegative order `s ≥ 0`, the Sobolev weight density is at least `1`. -/
theorem one_le_sobolevDensity (M : ModulatedGroup G) {s : ℝ} (hs : 0 ≤ s) (g : G) :
    1 ≤ M.sobolevDensity s g := by
  rw [sobolevDensity_def]
  exact Real.one_le_rpow (by nlinarith [sq_nonneg (M.sobolevWeight g)]) (by positivity)

/-- The Sobolev weight density is monotone increasing in the order `s`. -/
theorem sobolevDensity_mono (M : ModulatedGroup G) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (g : G) :
    M.sobolevDensity s₁ g ≤ M.sobolevDensity s₂ g := by
  rw [sobolevDensity_def, sobolevDensity_def]
  exact Real.rpow_le_rpow_of_exponent_le
    (by nlinarith [sq_nonneg (M.sobolevWeight g)]) (by linarith)

/-- The Sobolev weight density is multiplicative in the order `s`. -/
theorem sobolevDensity_add (M : ModulatedGroup G) (s₁ s₂ : ℝ) (g : G) :
    M.sobolevDensity (s₁ + s₂) g = M.sobolevDensity s₁ g * M.sobolevDensity s₂ g := by
  rw [sobolevDensity_def, sobolevDensity_def, sobolevDensity_def, add_div,
    Real.rpow_add (by positivity)]

/-- The Sobolev weight density is continuous on `G`. -/
theorem continuous_sobolevDensity (M : ModulatedGroup G) (s : ℝ) :
    Continuous (M.sobolevDensity s) := by
  have heq : M.sobolevDensity s = fun g ↦ (1 + M.sobolevWeight g ^ 2) ^ (s / 2) :=
    funext (M.sobolevDensity_def s)
  rw [heq]
  exact (continuous_const.add (M.continuous_sobolevWeight.pow 2)).rpow_const fun g ↦
    Or.inl (by
      have hpos : (0 : ℝ) < 1 + M.sobolevWeight g ^ 2 := by positivity
      exact hpos.ne')

/-- The Sobolev weight density is Borel measurable on `G`. -/
theorem measurable_sobolevDensity [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedGroup G) (s : ℝ) :
    Measurable (M.sobolevDensity s) :=
  (M.continuous_sobolevDensity s).measurable

/-- Under the inverse of `realSplit`, the Sobolev weight density at `(x, k)` is
`(1 + x^2)^(s / 2)`. -/
theorem sobolevDensity_realSplit_symm (M : ModulatedGroup G) (τ : M.Section) (s : ℝ)
    (p : ℝ × M.kernel) :
    M.sobolevDensity s ((M.realSplit τ).symm p) = (1 + p.1 ^ 2) ^ (s / 2) := by
  rw [sobolevDensity_def, M.sobolevWeight_realSplit_symm τ p, sq_abs]

end SobolevDensity

/-! ### Weighted Sobolev measure, Hilbert space, and continuous inclusions -/

section SobolevMeasure

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]

/-- The Sobolev weighted measure `(1 + w(g)^2)^(s / 2) dμ(g)` on a modulated group. -/
noncomputable def sobolevMeasure (M : ModulatedGroup G) (μ : Measure G) (s : ℝ) : Measure G :=
  μ.withDensity (fun g ↦ ENNReal.ofReal (M.sobolevDensity s g))

/-- Unfolding lemma for `ModulatedGroup.sobolevMeasure`. -/
theorem sobolevMeasure_def (M : ModulatedGroup G) (μ : Measure G) (s : ℝ) :
    M.sobolevMeasure μ s = μ.withDensity (fun g ↦ ENNReal.ofReal (M.sobolevDensity s g)) :=
  (rfl)

@[simp]
theorem sobolevMeasure_zero (M : ModulatedGroup G) (μ : Measure G) :
    M.sobolevMeasure μ 0 = μ := by
  rw [sobolevMeasure_def]
  have h1 : (fun g ↦ ENNReal.ofReal (M.sobolevDensity 0 g)) = (1 : G → ℝ≥0∞) := by
    ext g
    simp
  rw [h1, withDensity_one]

/-- The Sobolev weighted measure is monotone in the order `s`. -/
theorem sobolevMeasure_mono (M : ModulatedGroup G) (μ : Measure G) {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    M.sobolevMeasure μ s₁ ≤ M.sobolevMeasure μ s₂ := by
  rw [sobolevMeasure_def, sobolevMeasure_def]
  exact withDensity_mono (Filter.Eventually.of_forall fun g ↦
    ENNReal.ofReal_le_ofReal (M.sobolevDensity_mono h g))

/-- The Sobolev weighted measure is absolutely continuous with respect to `μ`. -/
theorem sobolevMeasure_absolutelyContinuous (M : ModulatedGroup G) (μ : Measure G) (s : ℝ) :
    M.sobolevMeasure μ s ≪ μ := by
  rw [sobolevMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- The base measure `μ` is absolutely continuous with respect to the Sobolev weighted measure. -/
theorem absolutelyContinuous_sobolevMeasure [BorelSpace G]
    (M : ModulatedGroup G) (μ : Measure G) (s : ℝ) :
    μ ≪ M.sobolevMeasure μ s := by
  rw [sobolevMeasure_def]
  exact absolutelyContinuous_withDensity_ofReal (M.measurable_sobolevDensity s).aemeasurable
    (Filter.Eventually.of_forall (M.sobolevDensity_pos s))

/-- The Sobolev weighted measure is `σ`-finite whenever `μ` is `σ`-finite. -/
instance sigmaFinite_sobolevMeasure (M : ModulatedGroup G) (μ : Measure G) [SigmaFinite μ]
    (s : ℝ) : SigmaFinite (M.sobolevMeasure μ s) := by
  rw [sobolevMeasure_def]
  exact SigmaFinite.withDensity_ofReal (μ := μ) (M.sobolevDensity s)

/-- The weighted $L^2$ Sobolev space $W^{s,2}(G) = L^2(G, \rho_s \, d\mu)$ on a modulated group. -/
abbrev SobolevSpace (M : ModulatedGroup G) (μ : Measure G) (s : ℝ) : Type _ :=
  Lp ℂ 2 (M.sobolevMeasure μ s)

private theorem sobolevMeasure_le_one_smul (M : ModulatedGroup G) (μ : Measure G) {s₁ s₂ : ℝ}
    (h : s₁ ≤ s₂) : M.sobolevMeasure μ s₁ ≤ (1 : ℝ≥0∞) • M.sobolevMeasure μ s₂ := by
  rw [one_smul]
  exact M.sobolevMeasure_mono μ h

private theorem measure_le_one_smul_sobolevMeasure (M : ModulatedGroup G) (μ : Measure G)
    {s : ℝ} (hs : 0 ≤ s) : μ ≤ (1 : ℝ≥0∞) • M.sobolevMeasure μ s := by
  rw [one_smul]
  calc
    μ = M.sobolevMeasure μ 0 := (M.sobolevMeasure_zero μ).symm
    _ ≤ M.sobolevMeasure μ s := M.sobolevMeasure_mono μ hs

/-- The contractive continuous linear inclusion $W^{s_2, 2}(G) \hookrightarrow W^{s_1, 2}(G)$ for
`s₁ ≤ s₂`, acting as the identity on representatives. -/
noncomputable def sobolevInclusionCLM (M : ModulatedGroup G) (μ : Measure G) {s₁ s₂ : ℝ}
    (h : s₁ ≤ s₂) : M.SobolevSpace μ s₂ →L[ℂ] M.SobolevSpace μ s₁ :=
  lpOfMeasureLeSMul ENNReal.one_ne_top (M.sobolevMeasure_le_one_smul μ h)

/-- `sobolevInclusionCLM` acts as the identity on representatives almost everywhere with respect
to the target Sobolev measure. -/
theorem coeFn_sobolevInclusionCLM (M : ModulatedGroup G) (μ : Measure G) {s₁ s₂ : ℝ}
    (h : s₁ ≤ s₂) (f : M.SobolevSpace μ s₂) :
    M.sobolevInclusionCLM μ h f =ᵐ[M.sobolevMeasure μ s₁] f :=
  coeFn_lpOfMeasureLeSMul ENNReal.one_ne_top (M.sobolevMeasure_le_one_smul μ h) f

/-- `sobolevInclusionCLM` acts as the identity on representatives `μ`-almost everywhere. -/
theorem coeFn_sobolevInclusionCLM_ae [BorelSpace G] (M : ModulatedGroup G) (μ : Measure G)
    {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (f : M.SobolevSpace μ s₂) :
    M.sobolevInclusionCLM μ h f =ᵐ[μ] f :=
  (M.absolutelyContinuous_sobolevMeasure μ s₁).ae_eq (M.coeFn_sobolevInclusionCLM μ h f)

/-- The operator norm of `sobolevInclusionCLM` is at most `1`. -/
theorem norm_sobolevInclusionCLM_le (M : ModulatedGroup G) (μ : Measure G) {s₁ s₂ : ℝ}
    (h : s₁ ≤ s₂) : ‖M.sobolevInclusionCLM μ h‖ ≤ 1 := by
  have hle := norm_lpOfMeasureLeSMul_le ENNReal.one_ne_top (M.sobolevMeasure_le_one_smul μ h)
  rw [sobolevInclusionCLM]
  simpa only [ENNReal.toReal_one, Real.sqrt_one] using hle

/-- `sobolevInclusionCLM` is norm-nonincreasing. -/
theorem norm_sobolevInclusionCLM_apply_le (M : ModulatedGroup G) (μ : Measure G) {s₁ s₂ : ℝ}
    (h : s₁ ≤ s₂) (f : M.SobolevSpace μ s₂) :
    ‖M.sobolevInclusionCLM μ h f‖ ≤ ‖f‖ := by
  have hle := norm_lpOfMeasureLeSMul_apply_le ENNReal.one_ne_top
    (M.sobolevMeasure_le_one_smul μ h) f
  rw [sobolevInclusionCLM]
  simpa only [ENNReal.toReal_one, Real.sqrt_one, one_mul] using hle

/-- The contractive continuous linear inclusion $W^{s, 2}(G) \hookrightarrow L^2(G, \mu)$ for
`0 ≤ s`, acting as the identity on representatives. -/
noncomputable def sobolevToL2CLM (M : ModulatedGroup G) (μ : Measure G) {s : ℝ} (hs : 0 ≤ s) :
    M.SobolevSpace μ s →L[ℂ] Lp ℂ 2 μ :=
  lpOfMeasureLeSMul ENNReal.one_ne_top (M.measure_le_one_smul_sobolevMeasure μ hs)

/-- `sobolevToL2CLM` acts as the identity on representatives `μ`-almost everywhere. -/
theorem coeFn_sobolevToL2CLM (M : ModulatedGroup G) (μ : Measure G) {s : ℝ} (hs : 0 ≤ s)
    (f : M.SobolevSpace μ s) :
    M.sobolevToL2CLM μ hs f =ᵐ[μ] f :=
  coeFn_lpOfMeasureLeSMul ENNReal.one_ne_top (M.measure_le_one_smul_sobolevMeasure μ hs) f

/-- The operator norm of `sobolevToL2CLM` is at most `1`. -/
theorem norm_sobolevToL2CLM_le (M : ModulatedGroup G) (μ : Measure G) {s : ℝ} (hs : 0 ≤ s) :
    ‖M.sobolevToL2CLM μ hs‖ ≤ 1 := by
  have hle := norm_lpOfMeasureLeSMul_le ENNReal.one_ne_top
    (M.measure_le_one_smul_sobolevMeasure μ hs)
  rw [sobolevToL2CLM]
  simpa only [ENNReal.toReal_one, Real.sqrt_one] using hle

/-- `sobolevToL2CLM` is norm-nonincreasing. -/
theorem norm_sobolevToL2CLM_apply_le (M : ModulatedGroup G) (μ : Measure G) {s : ℝ} (hs : 0 ≤ s)
    (f : M.SobolevSpace μ s) :
    ‖M.sobolevToL2CLM μ hs f‖ ≤ ‖f‖ := by
  have hle := norm_lpOfMeasureLeSMul_apply_le ENNReal.one_ne_top
    (M.measure_le_one_smul_sobolevMeasure μ hs) f
  rw [sobolevToL2CLM]
  simpa only [ENNReal.toReal_one, Real.sqrt_one, one_mul] using hle

end SobolevMeasure

/-! ### Isometric identification with `L²(μ)` and weighted norm formulas -/

section SobolevIsometry

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-- The linear isometric equivalence `M.SobolevSpace μ s ≃ₗᵢ[ℂ] Lp ℂ 2 μ` given by multiplication
by `√(M.sobolevDensity s)`. -/
noncomputable def sobolevToL2Isometry (M : ModulatedGroup G) (μ : Measure G) (s : ℝ) :
    M.SobolevSpace μ s ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  (TauCeti.castLpₗᵢ (M.sobolevMeasure_def μ s)).trans
    (TauCeti.weightL2Isometry ℂ μ (M.sobolevDensity s)
      (Filter.Eventually.of_forall (M.sobolevDensity_pos s))
      (M.measurable_sobolevDensity s).aemeasurable)

/-- Unfolding lemma for `ModulatedGroup.sobolevToL2Isometry`. -/
theorem sobolevToL2Isometry_def (M : ModulatedGroup G) (μ : Measure G) (s : ℝ) :
    M.sobolevToL2Isometry μ s =
      (TauCeti.castLpₗᵢ (M.sobolevMeasure_def μ s)).trans
        (TauCeti.weightL2Isometry ℂ μ (M.sobolevDensity s)
          (Filter.Eventually.of_forall (M.sobolevDensity_pos s))
          (M.measurable_sobolevDensity s).aemeasurable) :=
  (rfl)

/-- Forward action of `sobolevToL2Isometry`: multiplication by `√(M.sobolevDensity s)`. -/
theorem coeFn_sobolevToL2Isometry (M : ModulatedGroup G) (μ : Measure G) (s : ℝ)
    (f : M.SobolevSpace μ s) :
    M.sobolevToL2Isometry μ s f =ᵐ[μ]
      fun g ↦ Real.sqrt (M.sobolevDensity s g) • (f : G → ℂ) g := by
  rw [sobolevToL2Isometry_def, LinearIsometryEquiv.trans_apply]
  filter_upwards [TauCeti.coeFn_weightL2Isometry (𝕜 := ℂ) μ (M.sobolevDensity s)
    (Filter.Eventually.of_forall (M.sobolevDensity_pos s))
    (M.measurable_sobolevDensity s).aemeasurable
    (TauCeti.castLpₗᵢ (𝕜 := ℂ) (M.sobolevMeasure_def μ s) f)] with g hg
  rw [hg, TauCeti.coeFn_castLpₗᵢ]

/-- Inverse action of `sobolevToL2Isometry`: multiplication by `(√(M.sobolevDensity s))⁻¹`. -/
theorem coeFn_sobolevToL2Isometry_symm (M : ModulatedGroup G) (μ : Measure G) (s : ℝ)
    (h : Lp ℂ 2 μ) :
    (M.sobolevToL2Isometry μ s).symm h =ᵐ[μ]
      fun g ↦ (Real.sqrt (M.sobolevDensity s g))⁻¹ • (h : G → ℂ) g := by
  rw [sobolevToL2Isometry_def, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    TauCeti.castLpₗᵢ_symm]
  filter_upwards [TauCeti.coeFn_weightL2Isometry_symm (𝕜 := ℂ) μ (M.sobolevDensity s)
    (Filter.Eventually.of_forall (M.sobolevDensity_pos s))
    (M.measurable_sobolevDensity s).aemeasurable h] with g hg
  rw [TauCeti.coeFn_castLpₗᵢ, hg]

private theorem norm_sq_sobolevToL2Isometry_ae (M : ModulatedGroup G) (μ : Measure G) (s : ℝ)
    (f : M.SobolevSpace μ s) :
    (fun g ↦ ‖(M.sobolevToL2Isometry μ s f : G → ℂ) g‖ ^ 2) =ᵐ[μ]
      fun g ↦ ‖(f : G → ℂ) g‖ ^ 2 * M.sobolevDensity s g := by
  filter_upwards [M.coeFn_sobolevToL2Isometry μ s f] with g hg
  rw [hg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (M.sobolevDensity_nonneg s g), mul_comm]

/-- For every `f ∈ M.SobolevSpace μ s`, the weighted integrand `‖f(g)‖^2 * ρ_s(g)` is
`μ`-integrable. -/
theorem integrable_norm_sq_mul_sobolevDensity (M : ModulatedGroup G) (μ : Measure G) (s : ℝ)
    (f : M.SobolevSpace μ s) :
    Integrable (fun g ↦ ‖(f : G → ℂ) g‖ ^ 2 * M.sobolevDensity s g) μ :=
  (Lp.memLp (M.sobolevToL2Isometry μ s f)).norm.integrable_sq.congr
    (M.norm_sq_sobolevToL2Isometry_ae μ s f)

/-- Squared-norm integral formula on `M.SobolevSpace μ s`. -/
theorem sobolevSpace_norm_sq_eq (M : ModulatedGroup G) (μ : Measure G) (s : ℝ)
    (f : M.SobolevSpace μ s) :
    ‖f‖ ^ 2 = ∫ g, ‖(f : G → ℂ) g‖ ^ 2 * M.sobolevDensity s g ∂μ := by
  rw [← (M.sobolevToL2Isometry μ s).norm_map f, ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (M.norm_sq_sobolevToL2Isometry_ae μ s f)

/-- Norm integral formula on `M.SobolevSpace μ s`. -/
theorem sobolevSpace_norm_eq (M : ModulatedGroup G) (μ : Measure G) (s : ℝ)
    (f : M.SobolevSpace μ s) :
    ‖f‖ = (∫ g, ‖(f : G → ℂ) g‖ ^ 2 * M.sobolevDensity s g ∂μ) ^ ((1 : ℝ) / 2) :=
  eq_rpow_one_div_two_of_sq_eq (norm_nonneg f) (M.sobolevSpace_norm_sq_eq μ s f)

private theorem memLp_two_sqrt_mul_sobolevSpace (M : ModulatedGroup G) (μ : Measure G) (s : ℝ)
    (f : M.SobolevSpace μ s) :
    MemLp (fun g ↦ (Real.sqrt (M.sobolevDensity s g) : ℂ) * (f : G → ℂ) g) 2 μ := by
  refine (Lp.memLp (M.sobolevToL2Isometry μ s f)).ae_eq ?_
  filter_upwards [M.coeFn_sobolevToL2Isometry μ s f] with g hg
  rw [hg, Complex.real_smul]

end SobolevIsometry

/-! ### `L¹`-embedding and logarithmic-moment integrability -/

section L1Embedding

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- For `s > 1`, the reciprocal Sobolev density `(M.sobolevDensity s g)⁻¹` is integrable with
respect to any Haar measure `μ` on a second-countable modulated group with a section `τ`. -/
theorem integrable_inv_sobolevDensity (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {s : ℝ} (hs : 1 < s) (τ : M.Section) :
    Integrable (fun g ↦ (M.sobolevDensity s g)⁻¹) μ := by
  rw [← (M.measurePreserving_realSplit_symm μ τ).integrable_comp_emb
    (M.realSplit τ).symm.measurableEmbedding]
  have hreal : Integrable (fun x : ℝ ↦ ((1 : ℝ) + ‖x‖ ^ 2) ^ (-s / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by simpa [Module.finrank_self] using hs)
  have hprod : Integrable
      (fun p : ℝ × M.kernel ↦ ((1 : ℝ) + ‖p.1‖ ^ 2) ^ (-s / 2) * (1 : ℝ))
      (volume.prod (M.fiberHaarMeasure μ)) :=
    hreal.mul_prod (integrable_const (1 : ℝ))
  refine hprod.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [mul_one, M.sobolevDensity_realSplit_symm τ s p, Real.norm_eq_abs, sq_abs, neg_div,
    Real.rpow_neg (by positivity)]

/-- For `s > 1`, every element of `M.SobolevSpace μ s` is `μ`-integrable. -/
theorem integrable_of_sobolevSpace (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    {s : ℝ} (hs : 1 < s) (τ : M.Section) (f : M.SobolevSpace μ s) :
    Integrable (f : G → ℂ) μ := by
  let u : G → ℂ := fun g ↦ ((Real.sqrt (M.sobolevDensity s g))⁻¹ : ℝ)
  have hu_cont : Continuous u :=
    Complex.continuous_ofReal.comp
      (((M.continuous_sobolevDensity s).sqrt).inv₀ fun g ↦
        (Real.sqrt_pos.mpr (M.sobolevDensity_pos s g)).ne')
  have hu_sq : Integrable (fun g ↦ ‖u g‖ ^ 2) μ := by
    refine (M.integrable_inv_sobolevDensity μ hs τ).congr (Filter.Eventually.of_forall fun g ↦ ?_)
    dsimp only [u]
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (M.sobolevDensity_nonneg s g)]
  have hu_mem : MemLp u 2 μ :=
    (memLp_two_iff_integrable_sq_norm hu_cont.aestronglyMeasurable).mpr hu_sq
  have hmul : Integrable
      (fun g ↦ u g * ((Real.sqrt (M.sobolevDensity s g) : ℂ) * (f : G → ℂ) g)) μ :=
    hu_mem.integrable_mul (M.memLp_two_sqrt_mul_sobolevSpace μ s f)
  refine hmul.congr (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only [u]
  rw [← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (M.sobolevDensity_pos s g)).ne',
    Complex.ofReal_one, one_mul]

/-- For `k < N`, multiplying `f ∈ M.SobolevSpace μ (2 * N)` by `(log |g|_G)^k` yields a
`μ`-integrable function. -/
theorem integrable_log_pow_mul_of_sobolevSpace (M : ModulatedGroup G) (μ : Measure G)
    [μ.IsHaarMeasure] {N k : ℕ} (hk : k < N) (τ : M.Section)
    (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    Integrable (fun g ↦ ((Real.log (M.normReal g) : ℂ) ^ k) * (f : G → ℂ) g) μ := by
  let v : G → ℂ := fun g ↦
    ((Real.log (M.normReal g) : ℂ) ^ k) *
      ((Real.sqrt (M.sobolevDensity (2 * (N : ℝ)) g))⁻¹ : ℝ)
  have hv_cont : Continuous v := by
    refine ((Complex.continuous_ofReal.comp
      (M.continuous_normReal.log fun g ↦ (M.normReal_pos g).ne')).pow k).mul ?_
    exact Complex.continuous_ofReal.comp
      (((M.continuous_sobolevDensity (2 * (N : ℝ))).sqrt).inv₀ fun g ↦
        (Real.sqrt_pos.mpr (M.sobolevDensity_pos (2 * (N : ℝ)) g)).ne')
  have hv_sq : Integrable (fun g ↦ ‖v g‖ ^ 2) μ := by
    have hinv2 : Integrable (fun g ↦ (M.sobolevDensity 2 g)⁻¹) μ :=
      M.integrable_inv_sobolevDensity μ (by norm_num) τ
    refine hinv2.mono' (hv_cont.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnorm : ‖v g‖ ^ 2 =
        M.sobolevWeight g ^ (2 * k) * (M.sobolevDensity (2 * (N : ℝ)) g)⁻¹ := by
      dsimp only [v]
      rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, ← pow_mul,
        inv_pow, Real.sq_sqrt (M.sobolevDensity_nonneg _ g), M.sobolevWeight_def, mul_comm k 2]
    rw [hnorm]
    have hpow_le : M.sobolevWeight g ^ (2 * k) ≤ M.sobolevDensity (2 * (k : ℝ)) g := by
      rw [sobolevDensity_def]
      have hdiv : (2 * (k : ℝ)) / 2 = (k : ℝ) := by ring
      rw [hdiv, Real.rpow_natCast, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) k
    have hkN : 2 * (k : ℝ) + 2 ≤ 2 * (N : ℝ) := by
      have hnat : k + 1 ≤ N := hk
      have hreal : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hnat
      linarith
    have hdens_le : M.sobolevDensity (2 * (k : ℝ)) g * M.sobolevDensity 2 g ≤
        M.sobolevDensity (2 * (N : ℝ)) g := by
      rw [← M.sobolevDensity_add]
      exact M.sobolevDensity_mono hkN g
    have hposN : 0 < M.sobolevDensity (2 * (N : ℝ)) g := M.sobolevDensity_pos _ g
    have hpos2 : 0 < M.sobolevDensity 2 g := M.sobolevDensity_pos _ g
    calc
      M.sobolevWeight g ^ (2 * k) * (M.sobolevDensity (2 * (N : ℝ)) g)⁻¹
          ≤ M.sobolevDensity (2 * (k : ℝ)) g * (M.sobolevDensity (2 * (N : ℝ)) g)⁻¹ := by
            gcongr
      _ ≤ (M.sobolevDensity 2 g)⁻¹ := by
            rw [← div_eq_mul_inv, div_le_iff₀ hposN, inv_mul_eq_div, le_div_iff₀ hpos2]
            exact hdens_le
  have hv_mem : MemLp v 2 μ :=
    (memLp_two_iff_integrable_sq_norm hv_cont.aestronglyMeasurable).mpr hv_sq
  have hmul : Integrable
      (fun g ↦ v g * ((Real.sqrt (M.sobolevDensity (2 * (N : ℝ)) g) : ℂ) * (f : G → ℂ) g)) μ :=
    hv_mem.integrable_mul (M.memLp_two_sqrt_mul_sobolevSpace μ (2 * (N : ℝ)) f)
  refine hmul.congr (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only [v]
  have hcancel : (((Real.sqrt (M.sobolevDensity (2 * (N : ℝ)) g))⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (M.sobolevDensity (2 * (N : ℝ)) g) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (M.sobolevDensity_pos (2 * (N : ℝ)) g)).ne',
      Complex.ofReal_one]
  calc
    (Real.log (M.normReal g) : ℂ) ^ k *
        (((Real.sqrt (M.sobolevDensity (2 * (N : ℝ)) g))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (M.sobolevDensity (2 * (N : ℝ)) g) : ℝ) : ℂ) * (f : G → ℂ) g)
        = (Real.log (M.normReal g) : ℂ) ^ k *
            ((((Real.sqrt (M.sobolevDensity (2 * (N : ℝ)) g))⁻¹ : ℝ) : ℂ) *
              ((Real.sqrt (M.sobolevDensity (2 * (N : ℝ)) g) : ℝ) : ℂ)) * (f : G → ℂ) g := by
            ring
    _ = ((Real.log (M.normReal g) : ℂ) ^ k) * (f : G → ℂ) g := by
            rw [hcancel, mul_one]

end L1Embedding

/-! ### Hardy–Sobolev spaces for symmetric intervals `[-α, α]` -/

section HardySobolevDensity

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

/-- The Hardy–Sobolev weight density
`max (|g|_G ^ (-2α)) (|g|_G ^ (2α)) * (1 + (log |g|_G)^2)^(s / 2)` for the interval `[-α, α]`. -/
noncomputable def hardySobolevDensity (M : ModulatedGroup G) (α s : ℝ) (g : G) : ℝ :=
  max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) *
    (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2)

/-- The smooth Hardy–Sobolev weight density
`(|g|_G ^ (-2α) + |g|_G ^ (2α)) * (1 + (log |g|_G)^2)^(s / 2)` for the interval `[-α, α]`. -/
noncomputable def hardySobolevSmoothDensity (M : ModulatedGroup G) (α s : ℝ) (g : G) : ℝ :=
  (M.normReal g ^ (-2 * α) + M.normReal g ^ (2 * α)) *
    (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2)

/-- Unfolding lemma for `ModulatedGroup.hardySobolevDensity`. -/
theorem hardySobolevDensity_def (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    M.hardySobolevDensity α s g =
      max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) *
        (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2) :=
  (rfl)

/-- Unfolding lemma for `ModulatedGroup.hardySobolevSmoothDensity`. -/
theorem hardySobolevSmoothDensity_def (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    M.hardySobolevSmoothDensity α s g =
      (M.normReal g ^ (-2 * α) + M.normReal g ^ (2 * α)) *
        (1 + (Real.log (M.normReal g)) ^ 2) ^ (s / 2) :=
  (rfl)

/-- The Hardy–Sobolev weight density is strictly positive everywhere. -/
theorem hardySobolevDensity_pos (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    0 < M.hardySobolevDensity α s g := by
  rw [hardySobolevDensity_def, ← M.sobolevDensity_eq_log]
  exact mul_pos
    (lt_max_of_lt_left (Real.rpow_pos_of_pos (M.normReal_pos g) _))
    (M.sobolevDensity_pos s g)

/-- The smooth Hardy–Sobolev weight density is strictly positive everywhere. -/
theorem hardySobolevSmoothDensity_pos (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    0 < M.hardySobolevSmoothDensity α s g := by
  rw [hardySobolevSmoothDensity_def, ← M.sobolevDensity_eq_log]
  exact mul_pos
    (add_pos (Real.rpow_pos_of_pos (M.normReal_pos g) _)
      (Real.rpow_pos_of_pos (M.normReal_pos g) _))
    (M.sobolevDensity_pos s g)

/-- The Hardy–Sobolev weight density is continuous on `G`. -/
theorem continuous_hardySobolevDensity (M : ModulatedGroup G) (α s : ℝ) :
    Continuous (M.hardySobolevDensity α s) := by
  have heq : M.hardySobolevDensity α s =
      fun g ↦ max (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)) * M.sobolevDensity s g := by
    ext g
    rw [hardySobolevDensity_def, M.sobolevDensity_eq_log]
  rw [heq]
  exact ((M.continuous_normReal.rpow_const fun g ↦ Or.inl (M.normReal_pos g).ne').max
    (M.continuous_normReal.rpow_const fun g ↦ Or.inl (M.normReal_pos g).ne')).mul
    (M.continuous_sobolevDensity s)

/-- The smooth Hardy–Sobolev weight density is continuous on `G`. -/
theorem continuous_hardySobolevSmoothDensity (M : ModulatedGroup G) (α s : ℝ) :
    Continuous (M.hardySobolevSmoothDensity α s) := by
  have heq : M.hardySobolevSmoothDensity α s =
      fun g ↦ (M.normReal g ^ (-2 * α) + M.normReal g ^ (2 * α)) * M.sobolevDensity s g := by
    ext g
    rw [hardySobolevSmoothDensity_def, M.sobolevDensity_eq_log]
  rw [heq]
  exact ((M.continuous_normReal.rpow_const fun g ↦ Or.inl (M.normReal_pos g).ne').add
    (M.continuous_normReal.rpow_const fun g ↦ Or.inl (M.normReal_pos g).ne')).mul
    (M.continuous_sobolevDensity s)

/-- The Hardy–Sobolev weight density is Borel measurable on `G`. -/
theorem measurable_hardySobolevDensity [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedGroup G) (α s : ℝ) :
    Measurable (M.hardySobolevDensity α s) :=
  (M.continuous_hardySobolevDensity α s).measurable

/-- The smooth Hardy–Sobolev weight density is Borel measurable on `G`. -/
theorem measurable_hardySobolevSmoothDensity [MeasurableSpace G] [BorelSpace G]
    (M : ModulatedGroup G) (α s : ℝ) :
    Measurable (M.hardySobolevSmoothDensity α s) :=
  (M.continuous_hardySobolevSmoothDensity α s).measurable

@[simp]
theorem hardySobolevDensity_zero (M : ModulatedGroup G) (s : ℝ) (g : G) :
    M.hardySobolevDensity 0 s g = M.sobolevDensity s g := by
  rw [hardySobolevDensity_def, M.sobolevDensity_eq_log]
  simp

/-- The Hardy–Sobolev weight density is bounded above by the smooth Hardy–Sobolev density. -/
theorem hardySobolevDensity_le_smooth (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    M.hardySobolevDensity α s g ≤ M.hardySobolevSmoothDensity α s g := by
  rw [hardySobolevDensity_def, hardySobolevSmoothDensity_def, ← M.sobolevDensity_eq_log]
  refine mul_le_mul_of_nonneg_right ?_ (M.sobolevDensity_nonneg s g)
  have h1 : 0 ≤ M.normReal g ^ (-2 * α) := (Real.rpow_pos_of_pos (M.normReal_pos g) _).le
  have h2 : 0 ≤ M.normReal g ^ (2 * α) := (Real.rpow_pos_of_pos (M.normReal_pos g) _).le
  exact max_le (le_add_of_nonneg_right h2) (le_add_of_nonneg_left h1)

/-- The smooth Hardy–Sobolev weight density is bounded above by twice the Hardy–Sobolev density. -/
theorem hardySobolevSmoothDensity_le_two_mul (M : ModulatedGroup G) (α s : ℝ) (g : G) :
    M.hardySobolevSmoothDensity α s g ≤ 2 * M.hardySobolevDensity α s g := by
  rw [hardySobolevSmoothDensity_def, hardySobolevDensity_def, ← M.sobolevDensity_eq_log,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (M.sobolevDensity_nonneg s g)
  linarith [le_max_left (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α)),
    le_max_right (M.normReal g ^ (-2 * α)) (M.normReal g ^ (2 * α))]

end HardySobolevDensity

section HardySobolevMeasure

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]

/-- The Hardy–Sobolev weighted measure on `G` for the symmetric interval `[-α, α]` and order `s`. -/
noncomputable def hardySobolevMeasure (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) :
    Measure G :=
  μ.withDensity (fun g ↦ ENNReal.ofReal (M.hardySobolevDensity α s g))

/-- The smooth Hardy–Sobolev weighted measure on `G` for `[-α, α]` and order `s`. -/
noncomputable def hardySobolevSmoothMeasure (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) :
    Measure G :=
  μ.withDensity (fun g ↦ ENNReal.ofReal (M.hardySobolevSmoothDensity α s g))

/-- Unfolding lemma for `ModulatedGroup.hardySobolevMeasure`. -/
theorem hardySobolevMeasure_def (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) :
    M.hardySobolevMeasure μ α s =
      μ.withDensity (fun g ↦ ENNReal.ofReal (M.hardySobolevDensity α s g)) :=
  (rfl)

/-- Unfolding lemma for `ModulatedGroup.hardySobolevSmoothMeasure`. -/
theorem hardySobolevSmoothMeasure_def (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) :
    M.hardySobolevSmoothMeasure μ α s =
      μ.withDensity (fun g ↦ ENNReal.ofReal (M.hardySobolevSmoothDensity α s g)) :=
  (rfl)

@[simp]
theorem hardySobolevMeasure_zero (M : ModulatedGroup G) (μ : Measure G) (s : ℝ) :
    M.hardySobolevMeasure μ 0 s = M.sobolevMeasure μ s := by
  simp [hardySobolevMeasure_def, sobolevMeasure_def]

/-- The Hardy–Sobolev measure is bounded above by the smooth Hardy–Sobolev measure. -/
theorem hardySobolevMeasure_le_smooth (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) :
    M.hardySobolevMeasure μ α s ≤ M.hardySobolevSmoothMeasure μ α s := by
  rw [hardySobolevMeasure_def, hardySobolevSmoothMeasure_def]
  exact withDensity_mono (Filter.Eventually.of_forall fun g ↦
    ENNReal.ofReal_le_ofReal (M.hardySobolevDensity_le_smooth α s g))

/-- The smooth Hardy–Sobolev measure is bounded above by `2` times the Hardy–Sobolev measure. -/
theorem hardySobolevSmoothMeasure_le_two_smul (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) :
    M.hardySobolevSmoothMeasure μ α s ≤ (2 : ℝ≥0∞) • M.hardySobolevMeasure μ α s := by
  rw [hardySobolevSmoothMeasure_def, hardySobolevMeasure_def,
    ← withDensity_smul' 2 _ ENNReal.ofNat_ne_top]
  refine withDensity_mono (Filter.Eventually.of_forall fun g ↦ ?_)
  calc
    ENNReal.ofReal (M.hardySobolevSmoothDensity α s g)
        ≤ ENNReal.ofReal (2 * M.hardySobolevDensity α s g) :=
          ENNReal.ofReal_le_ofReal (M.hardySobolevSmoothDensity_le_two_mul α s g)
    _ = (2 : ℝ≥0∞) * ENNReal.ofReal (M.hardySobolevDensity α s g) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-- The Hardy–Sobolev measure is absolutely continuous with respect to `μ`. -/
theorem hardySobolevMeasure_absolutelyContinuous (M : ModulatedGroup G) (μ : Measure G)
    (α s : ℝ) : M.hardySobolevMeasure μ α s ≪ μ := by
  rw [hardySobolevMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- The base measure `μ` is absolutely continuous with respect to the Hardy–Sobolev measure. -/
theorem absolutelyContinuous_hardySobolevMeasure [BorelSpace G]
    (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) :
    μ ≪ M.hardySobolevMeasure μ α s := by
  rw [hardySobolevMeasure_def]
  exact absolutelyContinuous_withDensity_ofReal (M.measurable_hardySobolevDensity α s).aemeasurable
    (Filter.Eventually.of_forall (M.hardySobolevDensity_pos α s))

/-- The smooth Hardy–Sobolev measure is absolutely continuous with respect to `μ`. -/
theorem hardySobolevSmoothMeasure_absolutelyContinuous (M : ModulatedGroup G) (μ : Measure G)
    (α s : ℝ) : M.hardySobolevSmoothMeasure μ α s ≪ μ := by
  rw [hardySobolevSmoothMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- The base measure `μ` is absolutely continuous with respect to the smooth Hardy–Sobolev
measure. -/
theorem absolutelyContinuous_hardySobolevSmoothMeasure [BorelSpace G]
    (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) :
    μ ≪ M.hardySobolevSmoothMeasure μ α s := by
  rw [hardySobolevSmoothMeasure_def]
  exact absolutelyContinuous_withDensity_ofReal
    (M.measurable_hardySobolevSmoothDensity α s).aemeasurable
    (Filter.Eventually.of_forall (M.hardySobolevSmoothDensity_pos α s))

/-- The Hardy–Sobolev measure is `σ`-finite whenever `μ` is `σ`-finite. -/
instance sigmaFinite_hardySobolevMeasure (M : ModulatedGroup G) (μ : Measure G) [SigmaFinite μ]
    (α s : ℝ) : SigmaFinite (M.hardySobolevMeasure μ α s) := by
  rw [hardySobolevMeasure_def]
  exact SigmaFinite.withDensity_ofReal (μ := μ) (M.hardySobolevDensity α s)

/-- The smooth Hardy–Sobolev measure is `σ`-finite whenever `μ` is `σ`-finite. -/
instance sigmaFinite_hardySobolevSmoothMeasure (M : ModulatedGroup G) (μ : Measure G)
    [SigmaFinite μ] (α s : ℝ) : SigmaFinite (M.hardySobolevSmoothMeasure μ α s) := by
  rw [hardySobolevSmoothMeasure_def]
  exact SigmaFinite.withDensity_ofReal (μ := μ) (M.hardySobolevSmoothDensity α s)

/-- The Hardy–Sobolev Hilbert space $W_{[-\alpha, \alpha]}^{s,2}(G)$. -/
abbrev HardySobolevSpace (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) : Type _ :=
  Lp ℂ 2 (M.hardySobolevMeasure μ α s)

/-- The smooth-weight Hardy–Sobolev Hilbert space for $[-\alpha, \alpha]$ and order `s`. -/
abbrev HardySobolevSmoothSpace (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) : Type _ :=
  Lp ℂ 2 (M.hardySobolevSmoothMeasure μ α s)

private theorem hardySobolevMeasure_le_one_smul_smooth (M : ModulatedGroup G) (μ : Measure G)
    (α s : ℝ) :
    M.hardySobolevMeasure μ α s ≤ (1 : ℝ≥0∞) • M.hardySobolevSmoothMeasure μ α s := by
  rw [one_smul]
  exact M.hardySobolevMeasure_le_smooth μ α s

/-- The canonical continuous linear equivalence `M.HardySobolevSpace μ α s ≃L[ℂ]
M.HardySobolevSmoothSpace μ α s`, acting as the identity on representatives. -/
noncomputable def hardySobolevEquivSmooth (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ) :
    M.HardySobolevSpace μ α s ≃L[ℂ] M.HardySobolevSmoothSpace μ α s :=
  let fwd : M.HardySobolevSpace μ α s →L[ℂ] M.HardySobolevSmoothSpace μ α s :=
    lpOfMeasureLeSMul ENNReal.ofNat_ne_top (M.hardySobolevSmoothMeasure_le_two_smul μ α s)
  let inv : M.HardySobolevSmoothSpace μ α s →L[ℂ] M.HardySobolevSpace μ α s :=
    lpOfMeasureLeSMul ENNReal.one_ne_top (M.hardySobolevMeasure_le_one_smul_smooth μ α s)
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun f ↦ Lp.ext <| (coeFn_lpOfMeasureLeSMul ENNReal.one_ne_top
      (M.hardySobolevMeasure_le_one_smul_smooth μ α s) _).trans <|
      (Measure.absolutelyContinuous_of_le (M.hardySobolevMeasure_le_smooth μ α s)).ae_eq
        (coeFn_lpOfMeasureLeSMul ENNReal.ofNat_ne_top
          (M.hardySobolevSmoothMeasure_le_two_smul μ α s) f))
    (fun g ↦ Lp.ext <| (coeFn_lpOfMeasureLeSMul ENNReal.ofNat_ne_top
      (M.hardySobolevSmoothMeasure_le_two_smul μ α s) _).trans <|
      (Measure.absolutelyContinuous_of_le_smul
        (M.hardySobolevSmoothMeasure_le_two_smul μ α s)).ae_eq
        (coeFn_lpOfMeasureLeSMul ENNReal.one_ne_top
          (M.hardySobolevMeasure_le_one_smul_smooth μ α s) g))

/-- Forward action of `hardySobolevEquivSmooth`: identity on representatives almost everywhere
with respect to the smooth Hardy–Sobolev measure. -/
theorem coeFn_hardySobolevEquivSmooth (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ)
    (f : M.HardySobolevSpace μ α s) :
    M.hardySobolevEquivSmooth μ α s f =ᵐ[M.hardySobolevSmoothMeasure μ α s] f :=
  coeFn_lpOfMeasureLeSMul ENNReal.ofNat_ne_top (M.hardySobolevSmoothMeasure_le_two_smul μ α s) f

/-- Forward action of `hardySobolevEquivSmooth` `μ`-almost everywhere. -/
theorem coeFn_hardySobolevEquivSmooth_ae [BorelSpace G] (M : ModulatedGroup G) (μ : Measure G)
    (α s : ℝ) (f : M.HardySobolevSpace μ α s) :
    M.hardySobolevEquivSmooth μ α s f =ᵐ[μ] f :=
  (M.absolutelyContinuous_hardySobolevSmoothMeasure μ α s).ae_eq
    (M.coeFn_hardySobolevEquivSmooth μ α s f)

/-- Inverse action of `hardySobolevEquivSmooth`: identity on representatives almost everywhere
with respect to the Hardy–Sobolev measure. -/
theorem coeFn_hardySobolevEquivSmooth_symm (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ)
    (f : M.HardySobolevSmoothSpace μ α s) :
    (M.hardySobolevEquivSmooth μ α s).symm f =ᵐ[M.hardySobolevMeasure μ α s] f :=
  coeFn_lpOfMeasureLeSMul ENNReal.one_ne_top (M.hardySobolevMeasure_le_one_smul_smooth μ α s) f

/-- Inverse action of `hardySobolevEquivSmooth` `μ`-almost everywhere. -/
theorem coeFn_hardySobolevEquivSmooth_symm_ae [BorelSpace G] (M : ModulatedGroup G)
    (μ : Measure G) (α s : ℝ) (f : M.HardySobolevSmoothSpace μ α s) :
    (M.hardySobolevEquivSmooth μ α s).symm f =ᵐ[μ] f :=
  (M.absolutelyContinuous_hardySobolevMeasure μ α s).ae_eq
    (M.coeFn_hardySobolevEquivSmooth_symm μ α s f)

/-- Lower norm comparison for `hardySobolevEquivSmooth`: `‖f‖ ≤ ‖hardySobolevEquivSmooth f‖`. -/
theorem norm_le_norm_hardySobolevEquivSmooth (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ)
    (f : M.HardySobolevSpace μ α s) :
    ‖f‖ ≤ ‖M.hardySobolevEquivSmooth μ α s f‖ := by
  have h := norm_lpOfMeasureLeSMul_apply_le ENNReal.one_ne_top
    (M.hardySobolevMeasure_le_one_smul_smooth μ α s) (M.hardySobolevEquivSmooth μ α s f)
  have hsymm : lpOfMeasureLeSMul ENNReal.one_ne_top
      (M.hardySobolevMeasure_le_one_smul_smooth μ α s)
      (M.hardySobolevEquivSmooth μ α s f) = f :=
    (M.hardySobolevEquivSmooth μ α s).symm_apply_apply f
  rw [hsymm] at h
  simpa only [ENNReal.toReal_one, Real.sqrt_one, one_mul] using h

/-- Upper norm comparison for `hardySobolevEquivSmooth`:
`‖hardySobolevEquivSmooth f‖ ≤ √2 * ‖f‖`. -/
theorem norm_hardySobolevEquivSmooth_le (M : ModulatedGroup G) (μ : Measure G) (α s : ℝ)
    (f : M.HardySobolevSpace μ α s) :
    ‖M.hardySobolevEquivSmooth μ α s f‖ ≤ Real.sqrt 2 * ‖f‖ := by
  have h := norm_lpOfMeasureLeSMul_apply_le ENNReal.ofNat_ne_top
    (M.hardySobolevSmoothMeasure_le_two_smul μ α s) f
  change ‖lpOfMeasureLeSMul ENNReal.ofNat_ne_top
    (M.hardySobolevSmoothMeasure_le_two_smul μ α s) f‖ ≤ Real.sqrt 2 * ‖f‖
  simpa only [ENNReal.toReal_ofNat] using h

/-- Isometric identification of `M.HardySobolevSpace μ 0 s` with `M.SobolevSpace μ s`. -/
noncomputable def hardySobolevZeroEquivSobolev (M : ModulatedGroup G) (μ : Measure G) (s : ℝ) :
    M.HardySobolevSpace μ 0 s ≃ₗᵢ[ℂ] M.SobolevSpace μ s :=
  TauCeti.castLpₗᵢ (M.hardySobolevMeasure_zero μ s)

/-- Unfolding lemma for `ModulatedGroup.hardySobolevZeroEquivSobolev`. -/
theorem hardySobolevZeroEquivSobolev_def (M : ModulatedGroup G) (μ : Measure G) (s : ℝ) :
    M.hardySobolevZeroEquivSobolev μ s = TauCeti.castLpₗᵢ (M.hardySobolevMeasure_zero μ s) :=
  (rfl)

/-- `hardySobolevZeroEquivSobolev` preserves representatives pointwise. -/
theorem coeFn_hardySobolevZeroEquivSobolev (M : ModulatedGroup G) (μ : Measure G) (s : ℝ)
    (f : M.HardySobolevSpace μ 0 s) (g : G) :
    (M.hardySobolevZeroEquivSobolev μ s f : G → ℂ) g = (f : G → ℂ) g :=
  TauCeti.coeFn_castLpₗᵢ (M.hardySobolevMeasure_zero μ s) f g

/-- The inverse of `hardySobolevZeroEquivSobolev` preserves representatives pointwise. -/
theorem coeFn_hardySobolevZeroEquivSobolev_symm (M : ModulatedGroup G) (μ : Measure G) (s : ℝ)
    (f : M.SobolevSpace μ s) (g : G) :
    ((M.hardySobolevZeroEquivSobolev μ s).symm f : G → ℂ) g = (f : G → ℂ) g := by
  rw [hardySobolevZeroEquivSobolev_def, TauCeti.castLpₗᵢ_symm]
  exact TauCeti.coeFn_castLpₗᵢ (M.hardySobolevMeasure_zero μ s).symm f g

end HardySobolevMeasure

/-! ### Physical-side logarithmic-moment operators and seminorms -/

section BinomialExpansion

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

/-- Binomial expansion of the even-order Sobolev weight density `(1 + w(g)^2)^N`. -/
theorem sobolevDensity_two_mul_eq_sum (M : ModulatedGroup G) (N : ℕ) (g : G) :
    M.sobolevDensity (2 * (N : ℝ)) g =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * M.sobolevWeight g ^ (2 * k) := by
  rw [sobolevDensity_def]
  have hdiv : (2 * (N : ℝ)) / 2 = (N : ℝ) := by ring
  rw [hdiv, Real.rpow_natCast, add_comm, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, ← pow_mul, mul_comm]

/-- Binomial expansion of `(1 + (log |g|_G)^2)^N` in even powers of `log |g|_G`. -/
theorem sobolevDensity_two_mul_eq_sum_log (M : ModulatedGroup G) (N : ℕ) (g : G) :
    M.sobolevDensity (2 * (N : ℝ)) g =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (Real.log (M.normReal g)) ^ (2 * k) := by
  rw [M.sobolevDensity_two_mul_eq_sum N g]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_mul, M.sobolevWeight_def, sq_abs, ← pow_mul]

/-- Each even logarithmic power `(log |g|_G)^(2k)` for `k ≤ N` is bounded by the Sobolev weight
density of order `2N`. -/
theorem log_pow_two_mul_le_sobolevDensity (M : ModulatedGroup G) {N k : ℕ} (hk : k ≤ N) (g : G) :
    (Real.log (M.normReal g)) ^ (2 * k) ≤ M.sobolevDensity (2 * (N : ℝ)) g := by
  rw [M.sobolevDensity_two_mul_eq_sum_log N g]
  have hterm_nonneg : ∀ j ∈ Finset.range (N + 1),
      0 ≤ (N.choose j : ℝ) * (Real.log (M.normReal g)) ^ (2 * j) := fun j _ ↦ by
    rw [pow_mul]
    positivity
  have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hchoose : (1 : ℝ) ≤ (N.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hpow_nonneg : 0 ≤ (Real.log (M.normReal g)) ^ (2 * k) := by
    rw [pow_mul]
    positivity
  calc
    (Real.log (M.normReal g)) ^ (2 * k)
        ≤ (N.choose k : ℝ) * (Real.log (M.normReal g)) ^ (2 * k) :=
          le_mul_of_one_le_left hpow_nonneg hchoose
    _ ≤ ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (Real.log (M.normReal g)) ^ (2 * j) :=
          Finset.single_le_sum hterm_nonneg hmem

end BinomialExpansion

section LogMomentSeminorms

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

private theorem logMoment_aestronglyMeasurable (M : ModulatedGroup G) (μ : Measure G) (N : ℕ)
    (k : Fin (N + 1)) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    AEStronglyMeasurable
      (fun g ↦ ((Real.log (M.normReal g) : ℂ) ^ (k : ℕ)) * (f : G → ℂ) g) μ := by
  have hcont : Continuous fun g : G ↦ (Real.log (M.normReal g) : ℂ) ^ (k : ℕ) :=
    (Complex.continuous_ofReal.comp
      (M.continuous_normReal.log fun g ↦ (M.normReal_pos g).ne')).pow (k : ℕ)
  exact hcont.aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable f).mono_ac (M.absolutelyContinuous_sobolevMeasure μ (2 * (N : ℝ))))

private theorem logMoment_ae_norm_le (M : ModulatedGroup G) (μ : Measure G) (N : ℕ)
    (k : Fin (N + 1)) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    ∀ᵐ g ∂μ, ‖((Real.log (M.normReal g) : ℂ) ^ (k : ℕ)) * (f : G → ℂ) g‖ ≤
      ‖(M.sobolevToL2Isometry μ (2 * (N : ℝ)) f : G → ℂ) g‖ := by
  filter_upwards [M.coeFn_sobolevToL2Isometry μ (2 * (N : ℝ)) f] with g hg
  rw [hg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hsq : (|Real.log (M.normReal g)| ^ (k : ℕ)) ^ 2 ≤
      (Real.sqrt (M.sobolevDensity (2 * (N : ℝ)) g)) ^ 2 := by
    rw [← pow_mul, mul_comm (k : ℕ) 2, pow_mul, sq_abs, ← pow_mul,
      Real.sq_sqrt (M.sobolevDensity_nonneg _ g)]
    exact M.log_pow_two_mul_le_sobolevDensity (Nat.lt_succ_iff.mp k.isLt) g
  exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq

private theorem logMoment_memLp (M : ModulatedGroup G) (μ : Measure G) (N : ℕ)
    (k : Fin (N + 1)) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    MemLp (fun g ↦ ((Real.log (M.normReal g) : ℂ) ^ (k : ℕ)) * (f : G → ℂ) g) 2 μ :=
  (Lp.memLp (M.sobolevToL2Isometry μ (2 * (N : ℝ)) f)).mono
    (M.logMoment_aestronglyMeasurable μ N k f) (M.logMoment_ae_norm_le μ N k f)

/-- The continuous logarithmic-moment multiplication operator
`f ↦ (log |·|_G)^k · f` from `M.SobolevSpace μ (2 * N)` into `Lp ℂ 2 μ` for `k ≤ N`. -/
noncomputable def logMomentCLM (M : ModulatedGroup G) (μ : Measure G) (N : ℕ) (k : Fin (N + 1)) :
    M.SobolevSpace μ (2 * (N : ℝ)) →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (M.logMoment_memLp μ N k f).toLp _
      map_add' := fun f₁ f₂ ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [(M.absolutelyContinuous_sobolevMeasure μ (2 * (N : ℝ))).ae_eq
          (Lp.coeFn_add f₁ f₂)] with g hg
        simp only [Pi.add_apply, hg, mul_add]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [(M.absolutelyContinuous_sobolevMeasure μ (2 * (N : ℝ))).ae_eq
          (Lp.coeFn_smul c f)] with g hg
        simp only [Pi.smul_apply, hg, smul_eq_mul, mul_left_comm] }
    1 fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Lp.norm_toLp,
        ← (M.sobolevToL2Isometry μ (2 * (N : ℝ))).norm_map f, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_ae (M.logMoment_aestronglyMeasurable μ N k f)
          (M.logMoment_ae_norm_le μ N k f))

/-- `logMomentCLM` acts `μ`-almost everywhere as multiplication by `(log |g|_G)^k`. -/
theorem coeFn_logMomentCLM (M : ModulatedGroup G) (μ : Measure G) (N : ℕ)
    (k : Fin (N + 1)) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    M.logMomentCLM μ N k f =ᵐ[μ]
      fun g ↦ ((Real.log (M.normReal g) : ℂ) ^ (k : ℕ)) * (f : G → ℂ) g :=
  MemLp.coeFn_toLp (M.logMoment_memLp μ N k f)

/-- The operator norm of `logMomentCLM` is at most `1`. -/
theorem norm_logMomentCLM_le (M : ModulatedGroup G) (μ : Measure G) (N : ℕ) (k : Fin (N + 1)) :
    ‖M.logMomentCLM μ N k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `logMomentCLM` is norm-nonincreasing. -/
theorem norm_logMomentCLM_apply_le (M : ModulatedGroup G) (μ : Measure G) (N : ℕ)
    (k : Fin (N + 1)) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    ‖M.logMomentCLM μ N k f‖ ≤ ‖f‖ := by
  simpa using (ContinuousLinearMap.le_opNorm (M.logMomentCLM μ N k) f).trans
    (mul_le_mul_of_nonneg_right (M.norm_logMomentCLM_le μ N k) (norm_nonneg f))

private theorem norm_sq_logMomentCLM_ae (M : ModulatedGroup G) (μ : Measure G) (N : ℕ)
    (k : Fin (N + 1)) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    (fun g ↦ ‖(M.logMomentCLM μ N k f : G → ℂ) g‖ ^ 2) =ᵐ[μ]
      fun g ↦ ‖(f : G → ℂ) g‖ ^ 2 * M.sobolevWeight g ^ (2 * (k : ℕ)) := by
  filter_upwards [M.coeFn_logMomentCLM μ N k f] with g hg
  rw [hg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← pow_mul,
    mul_comm (k : ℕ) 2, M.sobolevWeight_def, mul_comm]

/-- For every `f ∈ M.SobolevSpace μ (2 * N)` and `k ≤ N`, `‖f(g)‖^2 * w(g)^(2k)` is
`μ`-integrable. -/
theorem integrable_norm_sq_mul_sobolevWeight_pow (M : ModulatedGroup G) (μ : Measure G) (N : ℕ)
    (k : Fin (N + 1)) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    Integrable (fun g ↦ ‖(f : G → ℂ) g‖ ^ 2 * M.sobolevWeight g ^ (2 * (k : ℕ))) μ :=
  (Lp.memLp (M.logMomentCLM μ N k f)).norm.integrable_sq.congr (M.norm_sq_logMomentCLM_ae μ N k f)

/-- Squared-norm integral formula for the logarithmic-moment operator `logMomentCLM`. -/
theorem norm_logMomentCLM_sq_eq (M : ModulatedGroup G) (μ : Measure G) (N : ℕ)
    (k : Fin (N + 1)) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    ‖M.logMomentCLM μ N k f‖ ^ 2 =
      ∫ g, ‖(f : G → ℂ) g‖ ^ 2 * M.sobolevWeight g ^ (2 * (k : ℕ)) ∂μ := by
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (M.norm_sq_logMomentCLM_ae μ N k f)

/-- The zeroth logarithmic-moment operator coincides with the canonical inclusion into `L²(μ)`. -/
theorem logMomentCLM_zero_eq_sobolevToL2CLM (M : ModulatedGroup G) (μ : Measure G) (N : ℕ) :
    M.logMomentCLM μ N ⟨0, Nat.zero_lt_succ N⟩ = M.sobolevToL2CLM μ (by positivity) := by
  ext1 f
  refine Lp.ext ?_
  filter_upwards [M.coeFn_logMomentCLM μ N ⟨0, Nat.zero_lt_succ N⟩ f,
    M.coeFn_sobolevToL2CLM μ (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)) f] with g h1 h2
  rw [h1, h2, pow_zero, one_mul]

/-- The physical-side logarithmic-moment seminorm family on `M.SobolevSpace μ (2 * N)`. -/
noncomputable def logMomentSeminorm (M : ModulatedGroup G) (μ : Measure G) (N : ℕ) :
    SeminormFamily ℂ (M.SobolevSpace μ (2 * (N : ℝ))) (Fin (N + 1)) :=
  fun k ↦ (normSeminorm ℂ (Lp ℂ 2 μ)).comp (M.logMomentCLM μ N k).toLinearMap

/-- Unfolding lemma for `ModulatedGroup.logMomentSeminorm`. -/
theorem logMomentSeminorm_def (M : ModulatedGroup G) (μ : Measure G) (N : ℕ) (k : Fin (N + 1)) :
    M.logMomentSeminorm μ N k =
      (normSeminorm ℂ (Lp ℂ 2 μ)).comp (M.logMomentCLM μ N k).toLinearMap :=
  (rfl)

@[simp]
theorem logMomentSeminorm_apply (M : ModulatedGroup G) (μ : Measure G) (N : ℕ)
    (k : Fin (N + 1)) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    M.logMomentSeminorm μ N k f = ‖M.logMomentCLM μ N k f‖ :=
  (rfl)

/-- Integral representation of the logarithmic-moment seminorm of order `k`. -/
theorem logMomentSeminorm_eq_rpow_integral (M : ModulatedGroup G) (μ : Measure G) (N : ℕ)
    (k : Fin (N + 1)) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    M.logMomentSeminorm μ N k f =
      (∫ g, ‖(f : G → ℂ) g‖ ^ 2 * M.sobolevWeight g ^ (2 * (k : ℕ)) ∂μ) ^ ((1 : ℝ) / 2) := by
  rw [logMomentSeminorm_apply]
  exact eq_rpow_one_div_two_of_sq_eq (norm_nonneg _) (M.norm_logMomentCLM_sq_eq μ N k f)

/-- Exact binomial norm-square identity expressing `‖f‖^2` on `M.SobolevSpace μ (2 * N)` as a
weighted sum of squared logarithmic-moment seminorms. -/
theorem norm_sq_eq_sum_choose_mul_logMomentSeminorm_sq (M : ModulatedGroup G) (μ : Measure G)
    (N : ℕ) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    ‖f‖ ^ 2 = ∑ k : Fin (N + 1), (N.choose (k : ℕ) : ℝ) * (M.logMomentSeminorm μ N k f) ^ 2 := by
  rw [M.sobolevSpace_norm_sq_eq μ (2 * (N : ℝ)) f]
  simp_rw [logMomentSeminorm_apply, M.norm_logMomentCLM_sq_eq μ N, ← integral_const_mul]
  rw [← integral_finsetSum Finset.univ fun k _ ↦
    (M.integrable_norm_sq_mul_sobolevWeight_pow μ N k f).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [M.sobolevDensity_two_mul_eq_sum N g, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact binomial norm identity on `M.SobolevSpace μ (2 * N)`. -/
theorem norm_eq_sqrt_sum_choose_mul_logMomentSeminorm_sq (M : ModulatedGroup G) (μ : Measure G)
    (N : ℕ) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    ‖f‖ = (∑ k : Fin (N + 1), (N.choose (k : ℕ) : ℝ) * (M.logMomentSeminorm μ N k f) ^ 2) ^
      ((1 : ℝ) / 2) :=
  eq_rpow_one_div_two_of_sq_eq (norm_nonneg f)
    (M.norm_sq_eq_sum_choose_mul_logMomentSeminorm_sq μ N f)

private theorem norm_le_sqrt_two_pow_mul_of_forall_le (M : ModulatedGroup G) (μ : Measure G)
    (N : ℕ) (f : M.SobolevSpace μ (2 * (N : ℝ))) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k : Fin (N + 1), M.logMomentSeminorm μ N k f ≤ C) :
    ‖f‖ ≤ Real.sqrt (2 ^ N) * C := by
  have hsum_choose : (∑ k : Fin (N + 1), (N.choose (k : ℕ) : ℝ)) = (2 : ℝ) ^ N := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (N.choose k : ℝ))]
    exact_mod_cast Nat.sum_range_choose N
  have hsq : ‖f‖ ^ 2 ≤ (Real.sqrt (2 ^ N) * C) ^ 2 := by
    rw [M.norm_sq_eq_sum_choose_mul_logMomentSeminorm_sq μ N f, mul_pow,
      Real.sq_sqrt (by positivity), ← hsum_choose, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (apply_nonneg _ f) (h k) 2) (Nat.cast_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg f) (mul_nonneg (Real.sqrt_nonneg _) hC)).mp hsq

/-- The Sobolev norm on `M.SobolevSpace μ (2 * N)` is dominated by `√(2^N)` times the sum of
the logarithmic-moment seminorms. -/
theorem norm_le_sqrt_two_pow_mul_sum_logMomentSeminorm (M : ModulatedGroup G) (μ : Measure G)
    (N : ℕ) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    ‖f‖ ≤ Real.sqrt (2 ^ N) * ∑ k : Fin (N + 1), M.logMomentSeminorm μ N k f :=
  M.norm_le_sqrt_two_pow_mul_of_forall_le μ N f
    (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ f)
    (fun k ↦ Finset.single_le_sum (fun _ _ ↦ apply_nonneg _ f) (Finset.mem_univ k))

/-- The Sobolev norm on `M.SobolevSpace μ (2 * N)` is dominated by `√(2^N)` times the supremum
of the logarithmic-moment seminorms. -/
theorem norm_le_sqrt_two_pow_mul_sup_logMomentSeminorm (M : ModulatedGroup G) (μ : Measure G)
    (N : ℕ) (f : M.SobolevSpace μ (2 * (N : ℝ))) :
    ‖f‖ ≤ Real.sqrt (2 ^ N) * (Finset.univ.sup (M.logMomentSeminorm μ N)) f :=
  M.norm_le_sqrt_two_pow_mul_of_forall_le μ N f
    (apply_nonneg _ f)
    (fun k ↦ Finset.le_sup (f := M.logMomentSeminorm μ N) (Finset.mem_univ k) f)

/-- The finite family of physical-side logarithmic-moment seminorms `M.logMomentSeminorm μ N`
generates the Hilbert-space topology on `M.SobolevSpace μ (2 * N)`. -/
theorem withSeminorms_logMomentSeminorm (M : ModulatedGroup G) (μ : Measure G) (N : ℕ) :
    WithSeminorms (M.logMomentSeminorm μ N) := by
  let p := M.logMomentSeminorm μ N
  refine p.withSeminorms_of_nhds (le_antisymm ?_ ?_)
  · rw [p.filter_eq_iInf]
    refine le_iInf fun k ↦ tendsto_iff_comap.mp ?_
    have hcont : Continuous (p k) := continuous_norm.comp (M.logMomentCLM μ N k).continuous
    exact hcont.tendsto' 0 0 (map_zero _)
  · rw [p.moduleFilterBasis.toFilterBasis.hasBasis.le_basis_iff Metric.nhds_basis_ball]
    intro ε hε
    have hsqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ N) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨(Finset.univ.sup p).ball 0 (ε / Real.sqrt (2 ^ N)),
      p.basisSets_mem Finset.univ (div_pos hε hsqrt_pos), ?_⟩
    intro f hf
    rw [Metric.mem_ball, dist_zero_right]
    have hsup : (Finset.univ.sup p) f < ε / Real.sqrt (2 ^ N) :=
      (Seminorm.mem_ball_zero (Finset.univ.sup p)).mp hf
    calc
      ‖f‖ ≤ Real.sqrt (2 ^ N) * (Finset.univ.sup p) f :=
        M.norm_le_sqrt_two_pow_mul_sup_logMomentSeminorm μ N f
      _ < Real.sqrt (2 ^ N) * (ε / Real.sqrt (2 ^ N)) :=
        mul_lt_mul_of_pos_left hsup hsqrt_pos
      _ = ε := mul_div_cancel₀ ε hsqrt_pos.ne'

end LogMomentSeminorms

end MeasureTheory.ModulatedGroup

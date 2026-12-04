/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.Weights
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Function.WeightL2Isometry

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Sobolev Spaces $W^{s,2}(G)$ and Hardy–Sobolev Spaces $W_I^{s,2}(G)$

This module defines the Sobolev spaces $W^{s,2}(G)$ and symmetric-strip Hardy–Sobolev spaces
$W_I^{s,2}(G)$ ($I = [-\alpha, \alpha]$, $\alpha \ge 0$, $s \in \mathbb{R}$) on an
$\mathbb{R}_{>0}$-modulated locally compact abelian group $G$ directly as canonical weighted
complex $L^2$ Hilbert spaces `MeasureTheory.Lp ℂ 2 (M.canonicalHaar.withDensity ...)`.

## Main declarations

* `HarmonicAnalysis.ModulatedGroup.sobolevMeasure`,
  `HarmonicAnalysis.ModulatedGroup.hardySobolevMeasure`,
  `HarmonicAnalysis.ModulatedGroup.hardySobolevSmoothMeasure`: weighted Haar measures on $G$.
* `HarmonicAnalysis.ModulatedGroup.SobolevSpace`,
  `HarmonicAnalysis.ModulatedGroup.HardySobolevSpace`,
  `HarmonicAnalysis.ModulatedGroup.HardySobolevSmoothSpace`: canonical `MeasureTheory.Lp ℂ 2`
  carriers inheriting `InnerProductSpace ℂ` and `CompleteSpace`.
* `HarmonicAnalysis.ModulatedGroup.sobolevL2Equiv`,
  `HarmonicAnalysis.ModulatedGroup.hardySobolevL2Equiv`: unitary equivalences with $L^2(G, \mu_G)$
  via `TauCeti.weightL2Isometry`.
* `HarmonicAnalysis.ModulatedGroup.hardySobolevSmoothEquiv`: continuous linear equivalence between
  the $\max$-weighted and smooth-weighted Hardy–Sobolev spaces with explicit norm constants $1$
  and $\sqrt{2}$.
* `HarmonicAnalysis.ModulatedGroup.sobolevInclusion`,
  `HarmonicAnalysis.ModulatedGroup.hardySobolevInclusion`: contractive continuous inclusions under
  $s_1 \le s_2$ and $0 \le \alpha_1 \le \alpha_2$.
* `HarmonicAnalysis.ModulatedGroup.sobolevToL1`,
  `HarmonicAnalysis.ModulatedGroup.integrable_modVal_rpow_smul_of_hardySobolev`: continuous
  embeddings into $L^1(G, \mu_G)$ for $s > 1$ (using Lemma 9.1.2.4) and for $\alpha > 0$.
* `HarmonicAnalysis.ModulatedGroup.sobolevLogSeminorm`,
  `HarmonicAnalysis.ModulatedGroup.norm_sq_eq_sum_choose_sobolevLogSeminorm_sq`,
  `HarmonicAnalysis.ModulatedGroup.norm_le_sobolevConst_mul_sum_sobolevLogSeminorm`,
  `HarmonicAnalysis.ModulatedGroup.withSeminorms_sobolevLogSeminorm`: physical-side part of
  Lemma 9.1.2.2 — exact binomial Pythagorean identity, explicit norm equivalence constants, and
  locally convex topology equivalence `WithSeminorms` for even nonnegative $s = 2m$.
* `HarmonicAnalysis.ModulatedGroup.gaussianWitness`: explicit nonzero Gaussian-in-$\log$ element
  belonging to every $W_{[-\alpha, \alpha]}^{s,2}(G)$ and $W^{s,2}(G)$.

## Source correspondence

Corresponds to the definition of $W^{s,2}(G)$, $W_I^{s,2}(G)$, the physical-side seminorm
equivalence in Lemma 9.1.2.2, and the $L^1$-embedding consequences of Lemma 9.1.2.4 in
Chapter 9 (Section 9.1).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace HarmonicAnalysis

namespace ModulatedGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

section Definitions

variable (M : ModulatedGroup G)

/-- The weighted Haar measure $w_s(g)\,d\mu_G(g)$ defining $W^{s,2}(G)$. -/
def sobolevMeasure (s : ℝ) : Measure G :=
  M.canonicalHaar.withDensity fun g ↦ ENNReal.ofReal (M.sobolevWeight s g)

/-- Definitional unfolding of `sobolevMeasure`. -/
theorem sobolevMeasure_def (s : ℝ) :
    M.sobolevMeasure s =
      M.canonicalHaar.withDensity fun g ↦ ENNReal.ofReal (M.sobolevWeight s g) := rfl

/-- The weighted Haar measure $w_{I,s}(g)\,d\mu_G(g)$ defining $W_{[-\alpha, \alpha]}^{s,2}(G)$. -/
def hardySobolevMeasure (α s : ℝ) : Measure G :=
  M.canonicalHaar.withDensity fun g ↦ ENNReal.ofReal (M.hardySobolevWeight α s g)

/-- Definitional unfolding of `hardySobolevMeasure`. -/
theorem hardySobolevMeasure_def (α s : ℝ) :
    M.hardySobolevMeasure α s =
      M.canonicalHaar.withDensity fun g ↦ ENNReal.ofReal (M.hardySobolevWeight α s g) := rfl

/-- The smooth-weighted Haar measure $w_{I,s}^{\mathrm{sm}}(g)\,d\mu_G(g)$ on $G$. -/
def hardySobolevSmoothMeasure (α s : ℝ) : Measure G :=
  M.canonicalHaar.withDensity fun g ↦ ENNReal.ofReal (M.hardySobolevSmoothWeight α s g)

/-- Definitional unfolding of `hardySobolevSmoothMeasure`. -/
theorem hardySobolevSmoothMeasure_def (α s : ℝ) :
    M.hardySobolevSmoothMeasure α s =
      M.canonicalHaar.withDensity fun g ↦ ENNReal.ofReal (M.hardySobolevSmoothWeight α s g) := rfl

@[simp, grind =]
theorem sobolevMeasure_zero : M.sobolevMeasure 0 = M.canonicalHaar := by
  simp [sobolevMeasure_def]

@[simp, grind =]
theorem hardySobolevMeasure_zero_left (s : ℝ) :
    M.hardySobolevMeasure 0 s = M.sobolevMeasure s := by
  simp [hardySobolevMeasure_def, sobolevMeasure_def]

/-- The Sobolev Hilbert space $W^{s,2}(G) = L^2(G, (1 + (\log |g|_G)^2)^{s/2}\,d\mu_G)$. -/
abbrev SobolevSpace (s : ℝ) : Type _ :=
  Lp ℂ 2 (M.sobolevMeasure s)

/-- The symmetric-strip Hardy–Sobolev Hilbert space
$W_{[-\alpha,\alpha]}^{s,2}(G) = L^2(G, w_{I,s}\,d\mu_G)$. -/
abbrev HardySobolevSpace (α s : ℝ) : Type _ :=
  Lp ℂ 2 (M.hardySobolevMeasure α s)

/-- The smooth-weighted Hardy–Sobolev Hilbert space $L^2(G, w_{I,s}^{\mathrm{sm}}\,d\mu_G)$. -/
abbrev HardySobolevSmoothSpace (α s : ℝ) : Type _ :=
  Lp ℂ 2 (M.hardySobolevSmoothMeasure α s)

/-- The canonical Haar measure is absolutely continuous with respect to `sobolevMeasure`. -/
theorem canonicalHaar_ac_sobolevMeasure (s : ℝ) :
    M.canonicalHaar ≪ M.sobolevMeasure s :=
  absolutelyContinuous_withDensity_ofReal (M.continuous_sobolevWeight s).aemeasurable
    (Eventually.of_forall (M.sobolevWeight_pos s))

/-- `sobolevMeasure` is absolutely continuous with respect to `canonicalHaar`. -/
theorem sobolevMeasure_ac_canonicalHaar (s : ℝ) :
    M.sobolevMeasure s ≪ M.canonicalHaar :=
  withDensity_absolutelyContinuous _ _

/-- The canonical Haar measure is absolutely continuous with respect to `hardySobolevMeasure`. -/
theorem canonicalHaar_ac_hardySobolevMeasure (α s : ℝ) :
    M.canonicalHaar ≪ M.hardySobolevMeasure α s :=
  absolutelyContinuous_withDensity_ofReal (M.continuous_hardySobolevWeight α s).aemeasurable
    (Eventually.of_forall (M.hardySobolevWeight_pos α s))

/-- `hardySobolevMeasure` is absolutely continuous with respect to `canonicalHaar`. -/
theorem hardySobolevMeasure_ac_canonicalHaar (α s : ℝ) :
    M.hardySobolevMeasure α s ≪ M.canonicalHaar :=
  withDensity_absolutelyContinuous _ _

/-- The canonical Haar measure is absolutely continuous with respect to
`hardySobolevSmoothMeasure`. -/
theorem canonicalHaar_ac_hardySobolevSmoothMeasure (α s : ℝ) :
    M.canonicalHaar ≪ M.hardySobolevSmoothMeasure α s :=
  absolutelyContinuous_withDensity_ofReal (M.continuous_hardySobolevSmoothWeight α s).aemeasurable
    (Eventually.of_forall (M.hardySobolevSmoothWeight_pos α s))

/-- `hardySobolevSmoothMeasure` is absolutely continuous with respect to `canonicalHaar`. -/
theorem hardySobolevSmoothMeasure_ac_canonicalHaar (α s : ℝ) :
    M.hardySobolevSmoothMeasure α s ≪ M.canonicalHaar :=
  withDensity_absolutelyContinuous _ _

end Definitions

/-! ### Unitary equivalences with `L²(G, μ_G)` and norm-square formulas -/

section UnitaryEquivalences

variable (M : ModulatedGroup G)

/-- Canonical unitary equivalence $W^{s,2}(G) \simeqₗᵢ[\mathbb{C}] L^2(G, \mu_G)$ given by
multiplication by $\sqrt{w_s(g)} = (1 + (\log |g|_G)^2)^{s/4}$. -/
def sobolevL2Equiv (s : ℝ) :
    M.SobolevSpace s ≃ₗᵢ[ℂ] Lp ℂ 2 M.canonicalHaar :=
  TauCeti.weightL2Isometry ℂ M.canonicalHaar (M.sobolevWeight s)
    (Eventually.of_forall (M.sobolevWeight_pos s))
    (M.continuous_sobolevWeight s).aemeasurable

/-- Forward action of `sobolevL2Equiv` almost everywhere. -/
theorem coeFn_sobolevL2Equiv (s : ℝ) (f : M.SobolevSpace s) :
    (M.sobolevL2Equiv s f : G → ℂ) =ᵐ[M.canonicalHaar]
      fun g ↦ √(M.sobolevWeight s g) • (f : G → ℂ) g :=
  TauCeti.coeFn_weightL2Isometry ℂ M.canonicalHaar (M.sobolevWeight s)
    (Eventually.of_forall (M.sobolevWeight_pos s))
    (M.continuous_sobolevWeight s).aemeasurable f

/-- Inverse action of `sobolevL2Equiv` almost everywhere. -/
theorem coeFn_sobolevL2Equiv_symm (s : ℝ) (h : Lp ℂ 2 M.canonicalHaar) :
    ((M.sobolevL2Equiv s).symm h : G → ℂ) =ᵐ[M.canonicalHaar]
      fun g ↦ (√(M.sobolevWeight s g))⁻¹ • (h : G → ℂ) g :=
  TauCeti.coeFn_weightL2Isometry_symm ℂ M.canonicalHaar (M.sobolevWeight s)
    (Eventually.of_forall (M.sobolevWeight_pos s))
    (M.continuous_sobolevWeight s).aemeasurable h

/-- Canonical unitary equivalence $W_{[-\alpha,\alpha]}^{s,2}(G) \simeqₗᵢ[\mathbb{C}] L^2(G, \mu_G)$
given by multiplication by $\sqrt{w_{I,s}(g)}$. -/
def hardySobolevL2Equiv (α s : ℝ) :
    M.HardySobolevSpace α s ≃ₗᵢ[ℂ] Lp ℂ 2 M.canonicalHaar :=
  TauCeti.weightL2Isometry ℂ M.canonicalHaar (M.hardySobolevWeight α s)
    (Eventually.of_forall (M.hardySobolevWeight_pos α s))
    (M.continuous_hardySobolevWeight α s).aemeasurable

/-- Forward action of `hardySobolevL2Equiv` almost everywhere. -/
theorem coeFn_hardySobolevL2Equiv (α s : ℝ) (f : M.HardySobolevSpace α s) :
    (M.hardySobolevL2Equiv α s f : G → ℂ) =ᵐ[M.canonicalHaar]
      fun g ↦ √(M.hardySobolevWeight α s g) • (f : G → ℂ) g :=
  TauCeti.coeFn_weightL2Isometry ℂ M.canonicalHaar (M.hardySobolevWeight α s)
    (Eventually.of_forall (M.hardySobolevWeight_pos α s))
    (M.continuous_hardySobolevWeight α s).aemeasurable f

/-- Inverse action of `hardySobolevL2Equiv` almost everywhere. -/
theorem coeFn_hardySobolevL2Equiv_symm (α s : ℝ) (h : Lp ℂ 2 M.canonicalHaar) :
    ((M.hardySobolevL2Equiv α s).symm h : G → ℂ) =ᵐ[M.canonicalHaar]
      fun g ↦ (√(M.hardySobolevWeight α s g))⁻¹ • (h : G → ℂ) g :=
  TauCeti.coeFn_weightL2Isometry_symm ℂ M.canonicalHaar (M.hardySobolevWeight α s)
    (Eventually.of_forall (M.hardySobolevWeight_pos α s))
    (M.continuous_hardySobolevWeight α s).aemeasurable h

/-- Canonical unitary equivalence for the smooth Hardy–Sobolev space with `L²(G, μ_G)`. -/
def hardySobolevSmoothL2Equiv (α s : ℝ) :
    M.HardySobolevSmoothSpace α s ≃ₗᵢ[ℂ] Lp ℂ 2 M.canonicalHaar :=
  TauCeti.weightL2Isometry ℂ M.canonicalHaar (M.hardySobolevSmoothWeight α s)
    (Eventually.of_forall (M.hardySobolevSmoothWeight_pos α s))
    (M.continuous_hardySobolevSmoothWeight α s).aemeasurable

/-- Forward action of `hardySobolevSmoothL2Equiv` almost everywhere. -/
theorem coeFn_hardySobolevSmoothL2Equiv (α s : ℝ) (f : M.HardySobolevSmoothSpace α s) :
    (M.hardySobolevSmoothL2Equiv α s f : G → ℂ) =ᵐ[M.canonicalHaar]
      fun g ↦ √(M.hardySobolevSmoothWeight α s g) • (f : G → ℂ) g :=
  TauCeti.coeFn_weightL2Isometry ℂ M.canonicalHaar (M.hardySobolevSmoothWeight α s)
    (Eventually.of_forall (M.hardySobolevSmoothWeight_pos α s))
    (M.continuous_hardySobolevSmoothWeight α s).aemeasurable f

/-- Inverse action of `hardySobolevSmoothL2Equiv` almost everywhere. -/
theorem coeFn_hardySobolevSmoothL2Equiv_symm (α s : ℝ) (h : Lp ℂ 2 M.canonicalHaar) :
    ((M.hardySobolevSmoothL2Equiv α s).symm h : G → ℂ) =ᵐ[M.canonicalHaar]
      fun g ↦ (√(M.hardySobolevSmoothWeight α s g))⁻¹ • (h : G → ℂ) g :=
  TauCeti.coeFn_weightL2Isometry_symm ℂ M.canonicalHaar (M.hardySobolevSmoothWeight α s)
    (Eventually.of_forall (M.hardySobolevSmoothWeight_pos α s))
    (M.continuous_hardySobolevSmoothWeight α s).aemeasurable h

/-- Exact integral formula for the squared Sobolev norm:
`‖f‖² = ∫ g, ‖f g‖² * w_s(g) ∂μ_G`. -/
theorem norm_sq_sobolev (s : ℝ) (f : M.SobolevSpace s) :
    ‖f‖ ^ 2 = ∫ g : G, ‖(f : G → ℂ) g‖ ^ 2 * M.sobolevWeight s g ∂M.canonicalHaar := by
  have h1 : ‖f‖ ^ 2 = ‖M.sobolevL2Equiv s f‖ ^ 2 := by rw [(M.sobolevL2Equiv s).norm_map]
  rw [h1, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [M.coeFn_sobolevL2Equiv s f] with g hg
  rw [hg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (M.sobolevWeight_nonneg s g), mul_comm]

/-- Exact integral formula for the squared Hardy–Sobolev norm:
`‖f‖² = ∫ g, ‖f g‖² * w_{I,s}(g) ∂μ_G`. -/
theorem norm_sq_hardySobolev (α s : ℝ) (f : M.HardySobolevSpace α s) :
    ‖f‖ ^ 2 = ∫ g : G, ‖(f : G → ℂ) g‖ ^ 2 * M.hardySobolevWeight α s g ∂M.canonicalHaar := by
  have h1 : ‖f‖ ^ 2 = ‖M.hardySobolevL2Equiv α s f‖ ^ 2 := by
    rw [(M.hardySobolevL2Equiv α s).norm_map]
  rw [h1, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [M.coeFn_hardySobolevL2Equiv α s f] with g hg
  rw [hg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (M.hardySobolevWeight_pos α s g).le, mul_comm]

/-- For `f ∈ W^{s,2}(G)`, the weighted squared norm `g ↦ ‖f g‖² * w_s(g)` is integrable on
`(G, canonicalHaar)`. -/
theorem integrable_norm_sq_mul_sobolevWeight (s : ℝ) (f : M.SobolevSpace s) :
    Integrable (fun g : G ↦ ‖(f : G → ℂ) g‖ ^ 2 * M.sobolevWeight s g) M.canonicalHaar := by
  have h := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (M.sobolevL2Equiv s f))).mp (Lp.memLp (M.sobolevL2Equiv s f))
  refine h.congr ?_
  filter_upwards [M.coeFn_sobolevL2Equiv s f] with g hg
  rw [hg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (M.sobolevWeight_nonneg s g), mul_comm]

/-- For `f ∈ W_I^{s,2}(G)`, the weighted squared norm `g ↦ ‖f g‖² * w_{I,s}(g)` is integrable on
`(G, canonicalHaar)`. -/
theorem integrable_norm_sq_mul_hardySobolevWeight (α s : ℝ) (f : M.HardySobolevSpace α s) :
    Integrable (fun g : G ↦ ‖(f : G → ℂ) g‖ ^ 2 * M.hardySobolevWeight α s g) M.canonicalHaar := by
  have h := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (M.hardySobolevL2Equiv α s f))).mp
    (Lp.memLp (M.hardySobolevL2Equiv α s f))
  refine h.congr ?_
  filter_upwards [M.coeFn_hardySobolevL2Equiv α s f] with g hg
  rw [hg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (M.hardySobolevWeight_pos α s g).le, mul_comm]

end UnitaryEquivalences

/-! ### Bounded multiplication operators and canonical inclusions -/

section Inclusions

variable (M : ModulatedGroup G)

/-- A bounded continuous real-valued multiplier `m : G → ℝ` with `∀ g, |m g| ≤ C` induces a
continuous linear multiplication operator on `L²(G, canonicalHaar)` of operator norm `≤ C`. -/
def mulRealCLM {m : G → ℝ} (hm : Continuous m) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ g : G, |m g| ≤ C) :
    Lp ℂ 2 M.canonicalHaar →L[ℂ] Lp ℂ 2 M.canonicalHaar := by
  have hmem : ∀ f : Lp ℂ 2 M.canonicalHaar, MemLp (fun g : G ↦ (m g) • (f : G → ℂ) g) 2
      M.canonicalHaar := fun f ↦
    ((Lp.memLp f).const_smul C).mono (hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun g ↦ by
        rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (hbdd g) (norm_nonneg _))
  refine LinearMap.mkContinuous
    { toFun f := (hmem f).toLp _
      map_add' f₁ f₂ := by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add f₁ f₂] with g hg
        rw [hg, Pi.add_apply, Pi.add_apply, smul_add]
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul c f] with g hg
        simp only [Pi.smul_apply, hg]
        rw [smul_comm] }
    C fun f ↦ ?_
  have hnorm : ‖(hmem f).toLp (fun g : G ↦ (m g) • (f : G → ℂ) g)‖ ≤ C * ‖f‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    have hle : eLpNorm (fun g : G ↦ (m g) • (f : G → ℂ) g) 2 M.canonicalHaar ≤
        ENNReal.ofReal C * eLpNorm (f : G → ℂ) 2 M.canonicalHaar := by
      have h1 : eLpNorm (fun g : G ↦ (m g) • (f : G → ℂ) g) 2 M.canonicalHaar ≤
          eLpNorm (C • (f : G → ℂ)) 2 M.canonicalHaar :=
        eLpNorm_mono_ae (hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
          (Eventually.of_forall fun g ↦ by
            rw [Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hC]
            exact mul_le_mul_of_nonneg_right (hbdd g) (norm_nonneg _))
      refine h1.trans ?_
      rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hC]
    calc (eLpNorm (fun g : G ↦ (m g) • (f : G → ℂ) g) 2 M.canonicalHaar).toReal
        ≤ (ENNReal.ofReal C * eLpNorm (f : G → ℂ) 2 M.canonicalHaar).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hle
      _ = C * (eLpNorm (f : G → ℂ) 2 M.canonicalHaar).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
  exact hnorm

/-- Pointwise a.e. action of `mulRealCLM`. -/
theorem coeFn_mulRealCLM {m : G → ℝ} (hm : Continuous m) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ g : G, |m g| ≤ C) (f : Lp ℂ 2 M.canonicalHaar) :
    (M.mulRealCLM hm hC hbdd f : G → ℂ) =ᵐ[M.canonicalHaar]
      fun g ↦ (m g) • (f : G → ℂ) g := by
  dsimp only [mulRealCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- Continuous linear equivalence between the canonical `max`-weighted Hardy–Sobolev space
`W_{[-α,α]}^{s,2}(G)` and the smooth-weighted space `L²(G, w_{I,s}^{sm} dμ_G)`, with identity
action on representatives and sharp norm bounds `‖f‖ ≤ ‖e f‖ ≤ √2 * ‖f‖`. -/
def hardySobolevSmoothEquiv (α s : ℝ) :
    M.HardySobolevSpace α s ≃L[ℂ] M.HardySobolevSmoothSpace α s := by
  let r : G → ℝ := fun g ↦ √(M.hardySobolevSmoothWeight α s g / M.hardySobolevWeight α s g)
  let rInv : G → ℝ := fun g ↦ √(M.hardySobolevWeight α s g / M.hardySobolevSmoothWeight α s g)
  have hr_cont : Continuous r :=
    ((M.continuous_hardySobolevSmoothWeight α s).div (M.continuous_hardySobolevWeight α s)
      fun g ↦ (M.hardySobolevWeight_pos α s g).ne').sqrt
  have hrInv_cont : Continuous rInv :=
    ((M.continuous_hardySobolevWeight α s).div (M.continuous_hardySobolevSmoothWeight α s)
      fun g ↦ (M.hardySobolevSmoothWeight_pos α s g).ne').sqrt
  have hr_bdd : ∀ g : G, |r g| ≤ √2 := fun g ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ (M.hardySobolevWeight_pos α s g)]
    exact M.hardySobolevSmoothWeight_le_two_mul α s g
  have hrInv_bdd : ∀ g : G, |rInv g| ≤ 1 := fun g ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_one (M.hardySobolevSmoothWeight_pos α s g)]
    exact M.hardySobolevWeight_le_smooth α s g
  let T : Lp ℂ 2 M.canonicalHaar →L[ℂ] Lp ℂ 2 M.canonicalHaar :=
    M.mulRealCLM hr_cont (Real.sqrt_nonneg 2) hr_bdd
  let S : Lp ℂ 2 M.canonicalHaar →L[ℂ] Lp ℂ 2 M.canonicalHaar :=
    M.mulRealCLM hrInv_cont zero_le_one hrInv_bdd
  let fwd : M.HardySobolevSpace α s →L[ℂ] M.HardySobolevSmoothSpace α s :=
    ((M.hardySobolevSmoothL2Equiv α s).symm.toContinuousLinearEquiv :
      Lp ℂ 2 M.canonicalHaar →L[ℂ] M.HardySobolevSmoothSpace α s).comp
      (T.comp ((M.hardySobolevL2Equiv α s).toContinuousLinearEquiv :
        M.HardySobolevSpace α s →L[ℂ] Lp ℂ 2 M.canonicalHaar))
  let bwd : M.HardySobolevSmoothSpace α s →L[ℂ] M.HardySobolevSpace α s :=
    ((M.hardySobolevL2Equiv α s).symm.toContinuousLinearEquiv :
      Lp ℂ 2 M.canonicalHaar →L[ℂ] M.HardySobolevSpace α s).comp
      (S.comp ((M.hardySobolevSmoothL2Equiv α s).toContinuousLinearEquiv :
        M.HardySobolevSmoothSpace α s →L[ℂ] Lp ℂ 2 M.canonicalHaar))
  have hmul_cancel : ∀ g : G, rInv g * r g = 1 := fun g ↦ by
    dsimp only [r, rInv]
    rw [← Real.sqrt_mul (div_nonneg (M.hardySobolevWeight_pos α s g).le
      (M.hardySobolevSmoothWeight_pos α s g).le)]
    have h1 : (M.hardySobolevWeight α s g / M.hardySobolevSmoothWeight α s g) *
        (M.hardySobolevSmoothWeight α s g / M.hardySobolevWeight α s g) = 1 := by
      have hp1 := (M.hardySobolevWeight_pos α s g).ne'
      have hp2 := (M.hardySobolevSmoothWeight_pos α s g).ne'
      field_simp [hp1, hp2]
    rw [h1, Real.sqrt_one]
  refine ContinuousLinearEquiv.equivOfInverse fwd bwd (fun f ↦ ?_) (fun f ↦ ?_)
  · apply (M.hardySobolevL2Equiv α s).injective
    dsimp only [fwd, bwd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [(M.hardySobolevL2Equiv α s).apply_symm_apply,
      (M.hardySobolevSmoothL2Equiv α s).apply_symm_apply]
    apply Lp.ext
    filter_upwards [M.coeFn_mulRealCLM hrInv_cont zero_le_one hrInv_bdd
        (T (M.hardySobolevL2Equiv α s f)),
      M.coeFn_mulRealCLM hr_cont (Real.sqrt_nonneg 2) hr_bdd
        (M.hardySobolevL2Equiv α s f)] with g h1 h2
    rw [h1, h2, smul_smul, hmul_cancel g, one_smul]
  · apply (M.hardySobolevSmoothL2Equiv α s).injective
    dsimp only [fwd, bwd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [(M.hardySobolevSmoothL2Equiv α s).apply_symm_apply,
      (M.hardySobolevL2Equiv α s).apply_symm_apply]
    apply Lp.ext
    filter_upwards [M.coeFn_mulRealCLM hr_cont (Real.sqrt_nonneg 2) hr_bdd
        (S (M.hardySobolevSmoothL2Equiv α s f)),
      M.coeFn_mulRealCLM hrInv_cont zero_le_one hrInv_bdd
        (M.hardySobolevSmoothL2Equiv α s f)] with g h1 h2
    rw [h1, h2, smul_smul, mul_comm, hmul_cancel g, one_smul]

/-- Pointwise a.e. identity action of `hardySobolevSmoothEquiv`. -/
theorem coeFn_hardySobolevSmoothEquiv (α s : ℝ) (f : M.HardySobolevSpace α s) :
    (M.hardySobolevSmoothEquiv α s f : G → ℂ) =ᵐ[M.canonicalHaar] (f : G → ℂ) := by
  let r : G → ℝ := fun g ↦ √(M.hardySobolevSmoothWeight α s g / M.hardySobolevWeight α s g)
  have hr_cont : Continuous r :=
    ((M.continuous_hardySobolevSmoothWeight α s).div (M.continuous_hardySobolevWeight α s)
      fun g ↦ (M.hardySobolevWeight_pos α s g).ne').sqrt
  have hr_bdd : ∀ g : G, |r g| ≤ √2 := fun g ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ (M.hardySobolevWeight_pos α s g)]
    exact M.hardySobolevSmoothWeight_le_two_mul α s g
  have h1 := M.coeFn_hardySobolevSmoothL2Equiv_symm α s
    (M.mulRealCLM hr_cont (Real.sqrt_nonneg 2) hr_bdd (M.hardySobolevL2Equiv α s f))
  have h2 := M.coeFn_mulRealCLM hr_cont (Real.sqrt_nonneg 2) hr_bdd
    (M.hardySobolevL2Equiv α s f)
  filter_upwards [h1, h2, M.coeFn_hardySobolevL2Equiv α s f] with g hg1 hg2 hg3
  change ((M.hardySobolevSmoothL2Equiv α s).symm
    (M.mulRealCLM hr_cont (Real.sqrt_nonneg 2) hr_bdd (M.hardySobolevL2Equiv α s f)) : G → ℂ) g =
    (f : G → ℂ) g
  rw [hg1, hg2, hg3, smul_smul, smul_smul]
  have hp1 : 0 < M.hardySobolevWeight α s g := M.hardySobolevWeight_pos α s g
  have hp2 : 0 < M.hardySobolevSmoothWeight α s g := M.hardySobolevSmoothWeight_pos α s g
  have hcancel : (√(M.hardySobolevSmoothWeight α s g))⁻¹ *
      (r g * √(M.hardySobolevWeight α s g)) = 1 := by
    dsimp only [r]
    rw [Real.sqrt_div hp2.le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp1).ne',
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hp2).ne']
  rw [mul_assoc, hcancel, one_smul]

/-- Exact integral formula for the squared smooth Hardy–Sobolev norm on the image of
`hardySobolevSmoothEquiv`. -/
private theorem norm_sq_hardySobolevSmoothEquiv (α s : ℝ) (f : M.HardySobolevSpace α s) :
    ‖M.hardySobolevSmoothEquiv α s f‖ ^ 2 =
      ∫ g : G, ‖(f : G → ℂ) g‖ ^ 2 * M.hardySobolevSmoothWeight α s g ∂M.canonicalHaar := by
  have h0 : ‖M.hardySobolevSmoothEquiv α s f‖ ^ 2 =
      ‖M.hardySobolevSmoothL2Equiv α s (M.hardySobolevSmoothEquiv α s f)‖ ^ 2 := by
    rw [(M.hardySobolevSmoothL2Equiv α s).norm_map]
  rw [h0, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [M.coeFn_hardySobolevSmoothL2Equiv α s (M.hardySobolevSmoothEquiv α s f),
    M.coeFn_hardySobolevSmoothEquiv α s f] with g hg1 hg2
  rw [hg1, hg2, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (M.hardySobolevSmoothWeight_pos α s g).le, mul_comm]

private theorem integrable_norm_sq_mul_hardySobolevSmoothWeight (α s : ℝ)
    (f : M.HardySobolevSpace α s) :
    Integrable (fun g : G ↦ ‖(f : G → ℂ) g‖ ^ 2 * M.hardySobolevSmoothWeight α s g)
      M.canonicalHaar := by
  have h := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable
      (M.hardySobolevSmoothL2Equiv α s (M.hardySobolevSmoothEquiv α s f)))).mp
    (Lp.memLp (M.hardySobolevSmoothL2Equiv α s (M.hardySobolevSmoothEquiv α s f)))
  refine h.congr ?_
  filter_upwards [M.coeFn_hardySobolevSmoothL2Equiv α s (M.hardySobolevSmoothEquiv α s f),
    M.coeFn_hardySobolevSmoothEquiv α s f] with g hg1 hg2
  rw [hg1, hg2, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (M.hardySobolevSmoothWeight_pos α s g).le, mul_comm]

/-- Lower norm comparison `‖f‖ ≤ ‖hardySobolevSmoothEquiv α s f‖`. -/
theorem norm_le_hardySobolevSmoothEquiv (α s : ℝ) (f : M.HardySobolevSpace α s) :
    ‖f‖ ≤ ‖M.hardySobolevSmoothEquiv α s f‖ := by
  have hsq : ‖f‖ ^ 2 ≤ ‖M.hardySobolevSmoothEquiv α s f‖ ^ 2 := by
    rw [M.norm_sq_hardySobolev, M.norm_sq_hardySobolevSmoothEquiv]
    exact integral_mono (M.integrable_norm_sq_mul_hardySobolevWeight α s f)
      (M.integrable_norm_sq_mul_hardySobolevSmoothWeight α s f) fun g ↦
        mul_le_mul_of_nonneg_left (M.hardySobolevWeight_le_smooth α s g) (sq_nonneg _)
  nlinarith [norm_nonneg f, norm_nonneg (M.hardySobolevSmoothEquiv α s f)]

/-- Upper norm comparison `‖hardySobolevSmoothEquiv α s f‖ ≤ √2 * ‖f‖`. -/
theorem norm_hardySobolevSmoothEquiv_le (α s : ℝ) (f : M.HardySobolevSpace α s) :
    ‖M.hardySobolevSmoothEquiv α s f‖ ≤ √2 * ‖f‖ := by
  have hsq : ‖M.hardySobolevSmoothEquiv α s f‖ ^ 2 ≤ (√2 * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, M.norm_sq_hardySobolev, ← integral_const_mul,
      M.norm_sq_hardySobolevSmoothEquiv]
    refine integral_mono (M.integrable_norm_sq_mul_hardySobolevSmoothWeight α s f)
      ((M.integrable_norm_sq_mul_hardySobolevWeight α s f).const_mul 2) fun g ↦ ?_
    calc ‖(f : G → ℂ) g‖ ^ 2 * M.hardySobolevSmoothWeight α s g
        ≤ ‖(f : G → ℂ) g‖ ^ 2 * (2 * M.hardySobolevWeight α s g) :=
          mul_le_mul_of_nonneg_left (M.hardySobolevSmoothWeight_le_two_mul α s g) (sq_nonneg _)
      _ = 2 * (‖(f : G → ℂ) g‖ ^ 2 * M.hardySobolevWeight α s g) := by ring
  have hprod : 0 ≤ √2 * ‖f‖ := mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg f)
  nlinarith [norm_nonneg (M.hardySobolevSmoothEquiv α s f)]

/-- Contractive continuous inclusion $W^{s_2, 2}(G) \hookrightarrow W^{s_1, 2}(G)$ for
$s_1 \le s_2$. -/
def sobolevInclusion {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    M.SobolevSpace s₂ →L[ℂ] M.SobolevSpace s₁ :=
  let r : G → ℝ := fun g ↦ √(M.sobolevWeight s₁ g / M.sobolevWeight s₂ g)
  have hr_cont : Continuous r :=
    ((M.continuous_sobolevWeight s₁).div (M.continuous_sobolevWeight s₂)
      fun g ↦ (M.sobolevWeight_pos s₂ g).ne').sqrt
  have hr_bdd : ∀ g : G, |r g| ≤ 1 := fun g ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt
      ((div_le_one (M.sobolevWeight_pos s₂ g)).mpr (M.sobolevWeight_mono hs g))
  ((M.sobolevL2Equiv s₁).symm.toContinuousLinearEquiv :
    Lp ℂ 2 M.canonicalHaar →L[ℂ] M.SobolevSpace s₁).comp
    ((M.mulRealCLM hr_cont zero_le_one hr_bdd).comp
      ((M.sobolevL2Equiv s₂).toContinuousLinearEquiv :
        M.SobolevSpace s₂ →L[ℂ] Lp ℂ 2 M.canonicalHaar))

/-- `sobolevInclusion` acts as the identity on representatives almost everywhere. -/
theorem coeFn_sobolevInclusion {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (f : M.SobolevSpace s₂) :
    (M.sobolevInclusion hs f : G → ℂ) =ᵐ[M.canonicalHaar] (f : G → ℂ) := by
  unfold sobolevInclusion
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  filter_upwards [M.coeFn_sobolevL2Equiv_symm s₁ _,
    M.coeFn_mulRealCLM _ zero_le_one _ (M.sobolevL2Equiv s₂ f),
    M.coeFn_sobolevL2Equiv s₂ f] with g h1 h2 h3
  rw [h1, h2, h3, smul_smul, smul_smul]
  have hp1 : 0 < M.sobolevWeight s₁ g := M.sobolevWeight_pos s₁ g
  have hp2 : 0 < M.sobolevWeight s₂ g := M.sobolevWeight_pos s₂ g
  have hcancel : (√(M.sobolevWeight s₁ g))⁻¹ *
      (√(M.sobolevWeight s₁ g / M.sobolevWeight s₂ g) * √(M.sobolevWeight s₂ g)) = 1 := by
    rw [Real.sqrt_div hp1.le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp2).ne',
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hp1).ne']
  rw [mul_assoc, hcancel, one_smul]

/-- `sobolevInclusion` is contractive: `‖sobolevInclusion hs f‖ ≤ ‖f‖`. -/
theorem norm_sobolevInclusion_le {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (f : M.SobolevSpace s₂) :
    ‖M.sobolevInclusion hs f‖ ≤ ‖f‖ := by
  have hsq : ‖M.sobolevInclusion hs f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [M.norm_sq_sobolev s₁, M.norm_sq_sobolev s₂]
    have hcongr : ∫ g : G, ‖(M.sobolevInclusion hs f : G → ℂ) g‖ ^ 2 * M.sobolevWeight s₁ g
          ∂M.canonicalHaar =
        ∫ g : G, ‖(f : G → ℂ) g‖ ^ 2 * M.sobolevWeight s₁ g ∂M.canonicalHaar := by
      refine integral_congr_ae ?_
      filter_upwards [M.coeFn_sobolevInclusion hs f] with g hg
      rw [hg]
    rw [hcongr]
    have hint1 : Integrable (fun g : G ↦ ‖(f : G → ℂ) g‖ ^ 2 * M.sobolevWeight s₁ g)
        M.canonicalHaar := by
      refine (M.integrable_norm_sq_mul_sobolevWeight s₁ (M.sobolevInclusion hs f)).congr ?_
      filter_upwards [M.coeFn_sobolevInclusion hs f] with g hg
      rw [hg]
    exact integral_mono hint1 (M.integrable_norm_sq_mul_sobolevWeight s₂ f) fun g ↦
      mul_le_mul_of_nonneg_left (M.sobolevWeight_mono hs g) (sq_nonneg _)
  nlinarith [norm_nonneg f, norm_nonneg (M.sobolevInclusion hs f)]

/-- Contractive continuous inclusion
$W_{[-\alpha_2,\alpha_2]}^{s_2, 2}(G) \hookrightarrow W_{[-\alpha_1,\alpha_1]}^{s_1, 2}(G)$ for
$0 \le \alpha_1 \le \alpha_2$ and $s_1 \le s_2$. -/
def hardySobolevInclusion {α₁ α₂ s₁ s₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (hs : s₁ ≤ s₂) :
    M.HardySobolevSpace α₂ s₂ →L[ℂ] M.HardySobolevSpace α₁ s₁ :=
  let r : G → ℝ := fun g ↦ √(M.hardySobolevWeight α₁ s₁ g / M.hardySobolevWeight α₂ s₂ g)
  have hr_cont : Continuous r :=
    ((M.continuous_hardySobolevWeight α₁ s₁).div (M.continuous_hardySobolevWeight α₂ s₂)
      fun g ↦ (M.hardySobolevWeight_pos α₂ s₂ g).ne').sqrt
  have hr_bdd : ∀ g : G, |r g| ≤ 1 := fun g ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one (M.hardySobolevWeight_pos α₂ s₂ g)).mpr
      (M.hardySobolevWeight_mono hα₁ hα hs g))
  ((M.hardySobolevL2Equiv α₁ s₁).symm.toContinuousLinearEquiv :
    Lp ℂ 2 M.canonicalHaar →L[ℂ] M.HardySobolevSpace α₁ s₁).comp
    ((M.mulRealCLM hr_cont zero_le_one hr_bdd).comp
      ((M.hardySobolevL2Equiv α₂ s₂).toContinuousLinearEquiv :
        M.HardySobolevSpace α₂ s₂ →L[ℂ] Lp ℂ 2 M.canonicalHaar))

/-- `hardySobolevInclusion` acts as the identity on representatives almost everywhere. -/
theorem coeFn_hardySobolevInclusion {α₁ α₂ s₁ s₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂)
    (hs : s₁ ≤ s₂) (f : M.HardySobolevSpace α₂ s₂) :
    (M.hardySobolevInclusion hα₁ hα hs f : G → ℂ) =ᵐ[M.canonicalHaar] (f : G → ℂ) := by
  unfold hardySobolevInclusion
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  filter_upwards [M.coeFn_hardySobolevL2Equiv_symm α₁ s₁ _,
    M.coeFn_mulRealCLM _ zero_le_one _ (M.hardySobolevL2Equiv α₂ s₂ f),
    M.coeFn_hardySobolevL2Equiv α₂ s₂ f] with g h1 h2 h3
  rw [h1, h2, h3, smul_smul, smul_smul]
  have hp1 : 0 < M.hardySobolevWeight α₁ s₁ g := M.hardySobolevWeight_pos α₁ s₁ g
  have hp2 : 0 < M.hardySobolevWeight α₂ s₂ g := M.hardySobolevWeight_pos α₂ s₂ g
  have hcancel : (√(M.hardySobolevWeight α₁ s₁ g))⁻¹ *
      (√(M.hardySobolevWeight α₁ s₁ g / M.hardySobolevWeight α₂ s₂ g) *
        √(M.hardySobolevWeight α₂ s₂ g)) = 1 := by
    rw [Real.sqrt_div hp1.le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp2).ne',
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hp1).ne']
  rw [mul_assoc, hcancel, one_smul]

end Inclusions

/-! ### Continuous embeddings into `L¹(G, μ_G)` (consequences of Lemma 9.1.2.4) -/

section L1Embedding

variable (M : ModulatedGroup G)

/-- Auxiliary product integrability from two `L²` functions (Cauchy–Schwarz / AM-GM):
if `a : G → ℝ` is in `L²` and `h : G → ℂ` is in `L²`, then `g ↦ a g • h g` is integrable. -/
private theorem integrable_smul_of_memLp_two {a : G → ℝ} {h : G → ℂ}
    (ha : MemLp a 2 M.canonicalHaar) (hh : MemLp h 2 M.canonicalHaar) :
    Integrable (fun g : G ↦ a g • h g) M.canonicalHaar := by
  have ha2 : Integrable (fun g : G ↦ ‖a g‖ ^ 2) M.canonicalHaar :=
    (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have hh2 : Integrable (fun g : G ↦ ‖h g‖ ^ 2) M.canonicalHaar :=
    (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  refine (ha2.add hh2).mono' (ha.aestronglyMeasurable.smul hh.aestronglyMeasurable)
    (Eventually.of_forall fun g ↦ ?_)
  change ‖a g • h g‖ ≤ ‖a g‖ ^ 2 + ‖h g‖ ^ 2
  rw [norm_smul]
  nlinarith [sq_nonneg (‖a g‖ - ‖h g‖)]

/-- For `s > 1`, every element of `W^{s,2}(G)` is integrable with respect to `canonicalHaar`. -/
theorem integrable_of_sobolev {s : ℝ} (hs : 1 < s) (f : M.SobolevSpace s) :
    Integrable (f : G → ℂ) M.canonicalHaar := by
  have hinv_int : Integrable (M.sobolevWeight (-s)) M.canonicalHaar :=
    M.integrable_sobolevWeight_neg_iff.mpr hs
  have hinv_mem : MemLp (fun g : G ↦ √(M.sobolevWeight (-s) g)) 2 M.canonicalHaar := by
    rw [memLp_two_iff_integrable_sq (M.continuous_sobolevWeight (-s)).sqrt.aestronglyMeasurable]
    refine hinv_int.congr (Eventually.of_forall fun g ↦ ?_)
    exact (Real.sq_sqrt (M.sobolevWeight_nonneg (-s) g)).symm
  have hprod := M.integrable_smul_of_memLp_two hinv_mem (Lp.memLp (M.sobolevL2Equiv s f))
  refine hprod.congr ?_
  filter_upwards [M.coeFn_sobolevL2Equiv s f] with g hg
  rw [hg, smul_smul, M.sobolevWeight_neg, Real.sqrt_inv,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (M.sobolevWeight_pos s g)).ne', one_smul]

/-- Cauchy–Schwarz `L¹` norm bound on `W^{s,2}(G)` for `s > 1`. -/
theorem integral_norm_le_sobolev {s : ℝ} (hs : 1 < s) (f : M.SobolevSpace s) :
    ∫ g : G, ‖(f : G → ℂ) g‖ ∂M.canonicalHaar ≤
      √(∫ x : ℝ, (1 + x ^ 2) ^ (-s / 2)) * ‖f‖ := by
  have hinv_int : Integrable (M.sobolevWeight (-s)) M.canonicalHaar :=
    M.integrable_sobolevWeight_neg_iff.mpr hs
  have hinv_mem : MemLp (fun g : G ↦ √(M.sobolevWeight (-s) g)) 2 M.canonicalHaar := by
    rw [memLp_two_iff_integrable_sq (M.continuous_sobolevWeight (-s)).sqrt.aestronglyMeasurable]
    refine hinv_int.congr (Eventually.of_forall fun g ↦ ?_)
    exact (Real.sq_sqrt (M.sobolevWeight_nonneg (-s) g)).symm
  let u : Lp ℝ 2 M.canonicalHaar := hinv_mem.toLp _
  let v : Lp ℝ 2 M.canonicalHaar := (Lp.memLp (M.sobolevL2Equiv s f)).norm.toLp _
  have huv_eq : ∫ g : G, ‖(f : G → ℂ) g‖ ∂M.canonicalHaar = inner ℝ u v := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hinv_mem.coeFn_toLp, (Lp.memLp (M.sobolevL2Equiv s f)).norm.coeFn_toLp,
      M.coeFn_sobolevL2Equiv s f] with g h1 h2 h3
    rw [h1, h2, h3, RCLike.inner_apply, conj_trivial, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), M.sobolevWeight_neg, Real.sqrt_inv]
    rw [mul_comm (√(M.sobolevWeight s g)), mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (M.sobolevWeight_pos s g)).ne', mul_one]
  have hu_norm : ‖u‖ = √(∫ x : ℝ, (1 + x ^ 2) ^ (-s / 2)) := by
    have hsq : ‖u‖ ^ 2 = ∫ x : ℝ, (1 + x ^ 2) ^ (-s / 2) := by
      rw [MemLp.norm_toLp_sq]
      have h1 : ∫ g : G, ‖√(M.sobolevWeight (-s) g)‖ ^ 2 ∂M.canonicalHaar =
          ∫ g : G, M.sobolevWeight (-s) g ∂M.canonicalHaar := by
        refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
        dsimp only
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (M.sobolevWeight_nonneg (-s) g)]
      rw [h1]
      have hc : Continuous (fun x : ℝ ↦ (1 + x ^ 2) ^ (-s / 2)) :=
        (continuous_const.add (continuous_id.pow 2)).rpow_const fun x ↦
          Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x)))
      exact M.integral_comp_logMod hc.aestronglyMeasurable
    rw [← hsq, Real.sqrt_sq (norm_nonneg u)]
  have hv_norm : ‖v‖ = ‖f‖ := by
    have hsq : ‖v‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [MemLp.norm_toLp_sq, ← (M.sobolevL2Equiv s).norm_map, ← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
      simp
    nlinarith [norm_nonneg v, norm_nonneg f]
  rw [huv_eq, ← hu_norm, ← hv_norm]
  exact real_inner_le_norm u v

/-- Continuous linear embedding $W^{s,2}(G) \hookrightarrow L^1(G, \mu_G)$ for $s > 1$. -/
def sobolevToL1 {s : ℝ} (hs : 1 < s) :
    M.SobolevSpace s →L[ℂ] Lp ℂ 1 M.canonicalHaar :=
  LinearMap.mkContinuous
    { toFun f := (memLp_one_iff_integrable.mpr (M.integrable_of_sobolev hs f)).toLp (f : G → ℂ)
      map_add' f₁ f₂ := by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        exact (Lp.coeFn_add f₁ f₂).filter_mono (M.canonicalHaar_ac_sobolevMeasure s).ae_le
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact (Lp.coeFn_smul c f).filter_mono (M.canonicalHaar_ac_sobolevMeasure s).ae_le }
    (√(∫ x : ℝ, (1 + x ^ 2) ^ (-s / 2))) fun f ↦ by
      change ‖(memLp_one_iff_integrable.mpr (M.integrable_of_sobolev hs f)).toLp (f : G → ℂ)‖ ≤ _
      have h1 : ‖(memLp_one_iff_integrable.mpr (M.integrable_of_sobolev hs f)).toLp (f : G → ℂ)‖ =
          ∫ g : G, ‖(f : G → ℂ) g‖ ∂M.canonicalHaar := by
        rw [L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_one_iff_integrable.mpr (M.integrable_of_sobolev hs f)).coeFn_toLp]
          with g hg
        rw [hg]
      rw [h1]
      exact M.integral_norm_le_sobolev hs f

/-- For `|σ| < α` and any `s : ℝ`, every `f ∈ W_{[-α,α]}^{s,2}(G)` has `g ↦ |g|_G^σ • f g`
integrable on `(G, canonicalHaar)`. -/
theorem integrable_modVal_rpow_smul_of_hardySobolev {σ α s : ℝ} (hσ : |σ| < α)
    (f : M.HardySobolevSpace α s) :
    Integrable (fun g : G ↦ (M.modVal g ^ σ) • (f : G → ℂ) g) M.canonicalHaar := by
  have hrat : Integrable (fun g : G ↦ M.modVal g ^ (2 * σ) / M.hardySobolevWeight α s g)
      M.canonicalHaar := M.integrable_modVal_rpow_div_hardySobolevWeight hσ
  have hcont_rat : Continuous (fun g : G ↦ M.modVal g ^ (2 * σ) / M.hardySobolevWeight α s g) :=
    (M.continuous_modVal.rpow_const fun g ↦ Or.inl (M.modVal_ne_zero g)).div
      (M.continuous_hardySobolevWeight α s) fun g ↦ (M.hardySobolevWeight_pos α s g).ne'
  have hsqrt_mem : MemLp (fun g : G ↦ √(M.modVal g ^ (2 * σ) / M.hardySobolevWeight α s g)) 2
      M.canonicalHaar := by
    rw [memLp_two_iff_integrable_sq hcont_rat.sqrt.aestronglyMeasurable]
    refine hrat.congr (Eventually.of_forall fun g ↦ ?_)
    exact (Real.sq_sqrt (div_nonneg (Real.rpow_nonneg (M.modVal_nonneg g) _)
      (M.hardySobolevWeight_pos α s g).le)).symm
  have hprod := M.integrable_smul_of_memLp_two hsqrt_mem (Lp.memLp (M.hardySobolevL2Equiv α s f))
  refine hprod.congr ?_
  filter_upwards [M.coeFn_hardySobolevL2Equiv α s f] with g hg
  rw [hg, smul_smul]
  have hp1 : 0 < M.hardySobolevWeight α s g := M.hardySobolevWeight_pos α s g
  have hsq : √(M.modVal g ^ (2 * σ)) = M.modVal g ^ σ := by
    have hpow : M.modVal g ^ (2 * σ) = (M.modVal g ^ σ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (M.modVal_nonneg g), mul_comm]
      norm_cast
    rw [hpow, Real.sqrt_sq (Real.rpow_nonneg (M.modVal_nonneg g) _)]
  rw [Real.sqrt_div (Real.rpow_nonneg (M.modVal_nonneg g) _), hsq,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp1).ne']

/-- For `α > 0` and any `s : ℝ`, every `f ∈ W_{[-α,α]}^{s,2}(G)` is integrable on
`(G, canonicalHaar)`. -/
theorem integrable_of_hardySobolev_of_pos {α s : ℝ} (hα : 0 < α)
    (f : M.HardySobolevSpace α s) :
    Integrable (f : G → ℂ) M.canonicalHaar := by
  have h := M.integrable_modVal_rpow_smul_of_hardySobolev (σ := 0) (by simpa using hα) f
  simpa using h

end L1Embedding

/-! ### Lemma 9.1.2.2 (physical side): logarithmic seminorms and topology equivalence -/

section SeminormEquivalence

variable (M : ModulatedGroup G)

/-- For `m : ℕ` (`s = 2m`) and `k : Fin (m + 1)`, the bounded linear operator
`W^{2m, 2}(G) →L[ℂ] L²(G, μ_G)` sending `f ↦ (log |g|_G)^k * f(g)`. -/
def logPowCLM (m : ℕ) (k : Fin (m + 1)) :
    M.SobolevSpace (2 * (m : ℝ)) →L[ℂ] Lp ℂ 2 M.canonicalHaar :=
  let r : G → ℝ := fun g ↦ (M.logMod g) ^ (k : ℕ) / √(M.sobolevWeight (2 * (m : ℝ)) g)
  have hr_cont : Continuous r :=
    (M.continuous_logMod.pow (k : ℕ)).div (M.continuous_sobolevWeight _).sqrt
      fun g ↦ (Real.sqrt_pos.mpr (M.sobolevWeight_pos _ g)).ne'
  have hr_bdd : ∀ g : G, |r g| ≤ 1 := fun g ↦ by
    dsimp only [r]
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (M.sobolevWeight_pos _ g)),
      div_le_one (Real.sqrt_pos.mpr (M.sobolevWeight_pos _ g))]
    have hsq : |M.logMod g ^ (k : ℕ)| ^ 2 ≤ M.sobolevWeight (2 * (m : ℝ)) g := by
      rw [sq_abs, ← pow_mul, mul_comm]
      exact M.logMod_pow_two_mul_le_sobolevWeight m (Nat.le_of_lt_succ k.2) g
    exact Real.le_sqrt_of_sq_le hsq
  (M.mulRealCLM hr_cont zero_le_one hr_bdd).comp
    ((M.sobolevL2Equiv (2 * (m : ℝ))).toContinuousLinearEquiv :
      M.SobolevSpace (2 * (m : ℝ)) →L[ℂ] Lp ℂ 2 M.canonicalHaar)

/-- Pointwise a.e. action of `logPowCLM`: `(logPowCLM m k f) g = (log |g|_G)^k • f g`. -/
theorem coeFn_logPowCLM (m : ℕ) (k : Fin (m + 1)) (f : M.SobolevSpace (2 * (m : ℝ))) :
    (M.logPowCLM m k f : G → ℂ) =ᵐ[M.canonicalHaar]
      fun g ↦ ((M.logMod g) ^ (k : ℕ)) • (f : G → ℂ) g := by
  unfold logPowCLM
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  filter_upwards [M.coeFn_mulRealCLM _ zero_le_one _ (M.sobolevL2Equiv (2 * (m : ℝ)) f),
    M.coeFn_sobolevL2Equiv (2 * (m : ℝ)) f] with g h1 h2
  rw [h1, h2, smul_smul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (M.sobolevWeight_pos _ g)).ne']

/-- The physical-side seminorm `‖f‖'_{2m, k, 2} = ‖g ↦ (log |g|_G)^k f(g)‖_{L²(G, μ_G)}` on
`W^{2m, 2}(G)` for `0 ≤ k ≤ m`. -/
def sobolevLogSeminorm (m : ℕ) (k : Fin (m + 1)) :
    Seminorm ℂ (M.SobolevSpace (2 * (m : ℝ))) :=
  (normSeminorm ℂ (Lp ℂ 2 M.canonicalHaar)).comp (M.logPowCLM m k).toLinearMap

/-- Evaluation formula for `sobolevLogSeminorm`. -/
@[simp, grind =]
theorem sobolevLogSeminorm_apply (m : ℕ) (k : Fin (m + 1)) (f : M.SobolevSpace (2 * (m : ℝ))) :
    M.sobolevLogSeminorm m k f = ‖M.logPowCLM m k f‖ := rfl

/-- Squared physical-side seminorm as an explicit Haar integral:
`(‖f‖'_{2m, k, 2})² = ∫ g, ‖f g‖² * (log |g|_G)^(2k) ∂μ_G`. -/
theorem sobolevLogSeminorm_sq_eq_integral (m : ℕ) (k : Fin (m + 1))
    (f : M.SobolevSpace (2 * (m : ℝ))) :
    (M.sobolevLogSeminorm m k f) ^ 2 =
      ∫ g : G, ‖(f : G → ℂ) g‖ ^ 2 * (M.logMod g) ^ (2 * (k : ℕ)) ∂M.canonicalHaar := by
  rw [sobolevLogSeminorm_apply, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [M.coeFn_logPowCLM m k f] with g hg
  rw [hg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul, mul_comm (k : ℕ) 2, mul_comm]

/-- Each physical-side seminorm is bounded above by the Sobolev norm:
`‖f‖'_{2m, k, 2} ≤ ‖f‖_{2m, 2}`. -/
theorem sobolevLogSeminorm_le_norm (m : ℕ) (k : Fin (m + 1))
    (f : M.SobolevSpace (2 * (m : ℝ))) :
    M.sobolevLogSeminorm m k f ≤ ‖f‖ := by
  have hsq : (M.sobolevLogSeminorm m k f) ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [M.sobolevLogSeminorm_sq_eq_integral, M.norm_sq_sobolev]
    have hint_k : Integrable (fun g : G ↦ ‖(f : G → ℂ) g‖ ^ 2 * (M.logMod g) ^ (2 * (k : ℕ)))
        M.canonicalHaar := by
      have h := (memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable (M.logPowCLM m k f))).mp (Lp.memLp (M.logPowCLM m k f))
      refine h.congr ?_
      filter_upwards [M.coeFn_logPowCLM m k f] with g hg
      rw [hg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul, mul_comm (k : ℕ) 2, mul_comm]
    exact integral_mono hint_k (M.integrable_norm_sq_mul_sobolevWeight _ f) fun g ↦
      mul_le_mul_of_nonneg_left
        (M.logMod_pow_two_mul_le_sobolevWeight m (Nat.le_of_lt_succ k.2) g) (sq_nonneg _)
  nlinarith [apply_nonneg (M.sobolevLogSeminorm m k) f, norm_nonneg f]

/-- **Exact binomial Pythagorean identity** for even-order Sobolev spaces $W^{2m, 2}(G)$:
$$\|f\|_{2m, 2}^2 = \sum_{k=0}^{m} \binom{m}{k} \bigl(\|f\|'_{2m, k, 2}\bigr)^2.$$ -/
theorem norm_sq_eq_sum_choose_sobolevLogSeminorm_sq (m : ℕ)
    (f : M.SobolevSpace (2 * (m : ℝ))) :
    ‖f‖ ^ 2 = ∑ k : Fin (m + 1), (Nat.choose m k : ℝ) * (M.sobolevLogSeminorm m k f) ^ 2 := by
  rw [M.norm_sq_sobolev]
  have hterm : ∀ k : Fin (m + 1),
      Integrable (fun g : G ↦
        (Nat.choose m k : ℝ) * (‖(f : G → ℂ) g‖ ^ 2 * (M.logMod g) ^ (2 * (k : ℕ))))
        M.canonicalHaar := fun k ↦ by
    have hk : Integrable (fun g : G ↦ ‖(f : G → ℂ) g‖ ^ 2 * (M.logMod g) ^ (2 * (k : ℕ)))
        M.canonicalHaar := by
      have h := (memLp_two_iff_integrable_sq_norm
        (Lp.aestronglyMeasurable (M.logPowCLM m k f))).mp (Lp.memLp (M.logPowCLM m k f))
      refine h.congr ?_
      filter_upwards [M.coeFn_logPowCLM m k f] with g hg
      rw [hg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← pow_mul, mul_comm (k : ℕ) 2, mul_comm]
    exact hk.const_mul _
  have hpw : ∀ g : G,
      ‖(f : G → ℂ) g‖ ^ 2 * M.sobolevWeight (2 * (m : ℝ)) g =
        ∑ k : Fin (m + 1),
          (Nat.choose m k : ℝ) * (‖(f : G → ℂ) g‖ ^ 2 * (M.logMod g) ^ (2 * (k : ℕ))) := fun g ↦ by
    rw [M.sobolevWeight_two_mul_nat, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hpw]
  rw [integral_finsetSum _ fun k _ ↦ hterm k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, M.sobolevLogSeminorm_sq_eq_integral]

/-- The explicit equivalence constant $A_0(m) = \max_{0 \le k \le m} \sqrt{\binom{m}{k}}$ for
Lemma 9.1.2.2. -/
def sobolevEquivConst (m : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin (m + 1) ↦ √(Nat.choose m k : ℝ)

/-- `sobolevEquivConst m` is at least `1` (hence strictly positive). -/
theorem one_le_sobolevEquivConst (m : ℕ) : (1 : ℝ) ≤ sobolevEquivConst m := by
  have h0 : √(Nat.choose m (0 : Fin (m + 1)) : ℝ) ≤ sobolevEquivConst m :=
    Finset.le_sup' (f := fun k : Fin (m + 1) ↦ √(Nat.choose m k : ℝ)) (Finset.mem_univ 0)
  simpa using h0

/-- `sobolevEquivConst m` is strictly positive. -/
theorem sobolevEquivConst_pos (m : ℕ) : 0 < sobolevEquivConst m :=
  lt_of_lt_of_le zero_lt_one (one_le_sobolevEquivConst m)

/-- **Upper norm bound of Lemma 9.1.2.2 (physical side):**
$$\|f\|_{2m, 2} \le A_0(m) \sum_{k=0}^{m} \|f\|'_{2m, k, 2}$$
where $A_0(m) = \max_{0 \le k \le m} \sqrt{\binom{m}{k}} \ge 1$. -/
theorem norm_le_sobolevConst_mul_sum_sobolevLogSeminorm (m : ℕ)
    (f : M.SobolevSpace (2 * (m : ℝ))) :
    ‖f‖ ≤ sobolevEquivConst m * ∑ k : Fin (m + 1), M.sobolevLogSeminorm m k f := by
  have hsq : ‖f‖ ^ 2 ≤
      (sobolevEquivConst m * ∑ k : Fin (m + 1), M.sobolevLogSeminorm m k f) ^ 2 := by
    rw [M.norm_sq_eq_sum_choose_sobolevLogSeminorm_sq, mul_pow]
    have h1 : ∑ k : Fin (m + 1), (Nat.choose m k : ℝ) * (M.sobolevLogSeminorm m k f) ^ 2 ≤
        ∑ k : Fin (m + 1), (sobolevEquivConst m * M.sobolevLogSeminorm m k f) ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hle : √(Nat.choose m k : ℝ) ≤ sobolevEquivConst m :=
        Finset.le_sup' (f := fun j : Fin (m + 1) ↦ √(Nat.choose m j : ℝ)) (Finset.mem_univ k)
      calc (Nat.choose m k : ℝ)
          = (√(Nat.choose m k : ℝ)) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
        _ ≤ (sobolevEquivConst m) ^ 2 := by nlinarith [Real.sqrt_nonneg (Nat.choose m k : ℝ)]
    have h2 : ∑ k : Fin (m + 1), (sobolevEquivConst m * M.sobolevLogSeminorm m k f) ^ 2 ≤
        (∑ k : Fin (m + 1), sobolevEquivConst m * M.sobolevLogSeminorm m k f) ^ 2 := by
      have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))),
          0 ≤ sobolevEquivConst m * M.sobolevLogSeminorm m k f := fun k _ ↦
        mul_nonneg (sobolevEquivConst_pos m).le (apply_nonneg _ _)
      exact Finset.sum_sq_le_sq_sum_of_nonneg hnonneg
    rw [← Finset.mul_sum, mul_pow] at h2
    exact h1.trans h2
  have hrhs : 0 ≤ sobolevEquivConst m * ∑ k : Fin (m + 1), M.sobolevLogSeminorm m k f :=
    mul_nonneg (sobolevEquivConst_pos m).le
      (Finset.sum_nonneg fun k _ ↦ apply_nonneg _ _)
  nlinarith [norm_nonneg f]

/-- Supremum form of the upper bound:
`‖f‖ ≤ ((m + 1) * sobolevEquivConst m) * (Finset.univ.sup (M.sobolevLogSeminorm m)) f`. -/
theorem norm_le_sup_sobolevLogSeminorm (m : ℕ) (f : M.SobolevSpace (2 * (m : ℝ))) :
    ‖f‖ ≤ ((m + 1 : ℝ) * sobolevEquivConst m) *
      (Finset.univ.sup (M.sobolevLogSeminorm m)) f := by
  calc ‖f‖
      ≤ sobolevEquivConst m * ∑ k : Fin (m + 1), M.sobolevLogSeminorm m k f :=
        M.norm_le_sobolevConst_mul_sum_sobolevLogSeminorm m f
    _ ≤ sobolevEquivConst m *
          ∑ _k : Fin (m + 1), (Finset.univ.sup (M.sobolevLogSeminorm m)) f := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
          (sobolevEquivConst_pos m).le
        exact Seminorm.le_def.mp (Finset.le_sup (f := M.sobolevLogSeminorm m) (Finset.mem_univ k)) f
    _ = ((m + 1 : ℝ) * sobolevEquivConst m) *
          (Finset.univ.sup (M.sobolevLogSeminorm m)) f := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Lemma 9.1.2.2 (physical-side topology equivalence):** For every $m \in \mathbb{N}$
($s = 2m$), the finite family of logarithmic seminorms $\{\|\cdot\|'_{2m, k, 2}\}_{0 \le k \le m}$
generates the exact same locally convex topology on $W^{2m, 2}(G)$ as the intrinsic Hilbert norm
$\|\cdot\|_{2m, 2}$. -/
theorem withSeminorms_sobolevLogSeminorm (m : ℕ) :
    WithSeminorms (M.sobolevLogSeminorm m) := by
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  have hnorm : 𝓝 (0 : M.SobolevSpace (2 * (m : ℝ))) =
      (𝓝 (0 : ℝ)).comap (norm : M.SobolevSpace (2 * (m : ℝ)) → ℝ) :=
    comap_norm_nhds_zero.symm
  refine le_antisymm ?_ ?_
  · rw [le_iInf_iff]
    intro k
    have hcont : Continuous (M.sobolevLogSeminorm m k) :=
      continuous_norm.comp (M.logPowCLM m k).continuous
    exact (hcont.tendsto' 0 0 (map_zero _)).le_comap
  · rw [hnorm]
    have hCpos : 0 < (m + 1 : ℝ) * sobolevEquivConst m := by
      have : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      exact mul_pos this (sobolevEquivConst_pos m)
    rw [Metric.nhds_basis_ball.comap _ |>.ge_iff]
    intro ε hε
    let δ : ℝ := ε / ((m + 1 : ℝ) * sobolevEquivConst m)
    have hδ : 0 < δ := div_pos hε hCpos
    have hmem : ∀ k : Fin (m + 1),
        (M.sobolevLogSeminorm m k) ⁻¹' Metric.ball 0 δ ∈
          ⨅ j : Fin (m + 1), (𝓝 (0 : ℝ)).comap (M.sobolevLogSeminorm m j) := fun k ↦
      Filter.mem_iInf_of_mem k ⟨Metric.ball 0 δ, Metric.ball_mem_nhds 0 hδ, Subset.rfl⟩
    have hinter : (⋂ k : Fin (m + 1), (M.sobolevLogSeminorm m k) ⁻¹' Metric.ball 0 δ) ∈
        ⨅ j : Fin (m + 1), (𝓝 (0 : ℝ)).comap (M.sobolevLogSeminorm m j) :=
      Filter.iInter_mem.mpr hmem
    refine Filter.mem_of_superset hinter fun f hf ↦ ?_
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right,
      Real.norm_of_nonneg (norm_nonneg f)]
    have hsup_lt : (Finset.univ.sup (M.sobolevLogSeminorm m)) f < δ := by
      refine Seminorm.finset_sup_apply_lt hδ fun k _ ↦ ?_
      have hk := Set.mem_iInter.mp hf k
      simpa [Metric.mem_ball, dist_zero_right,
        Real.norm_of_nonneg (apply_nonneg (M.sobolevLogSeminorm m k) f)] using hk
    calc ‖f‖
        ≤ ((m + 1 : ℝ) * sobolevEquivConst m) * (Finset.univ.sup (M.sobolevLogSeminorm m)) f :=
          M.norm_le_sup_sobolevLogSeminorm m f
      _ < ((m + 1 : ℝ) * sobolevEquivConst m) * δ :=
          mul_lt_mul_of_pos_left hsup_lt hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'

end SeminormEquivalence

/-! ### Density of `C_c(G, ℂ)` and non-vacuity Gaussian witnesses -/

section DensityAndWitnesses

variable (M : ModulatedGroup G)

/-- Compactly supported continuous functions belong to every Hardy–Sobolev space
`W_{[-α,α]}^{s,2}(G)` (and in particular `W^{s,2}(G)`). -/
theorem memLp_hardySobolev_of_continuous_hasCompactSupport (α s : ℝ) {f : G → ℂ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    MemLp f 2 (M.hardySobolevMeasure α s) := by
  have hcont_prod : Continuous (fun g : G ↦ √(M.hardySobolevWeight α s g) • f g) :=
    (M.continuous_hardySobolevWeight α s).sqrt.smul hf_cont
  have hsupp_prod : HasCompactSupport (fun g : G ↦ √(M.hardySobolevWeight α s g) • f g) :=
    hf_supp.smul_left (f := fun g : G ↦ √(M.hardySobolevWeight α s g))
  have hL2 : MemLp (fun g : G ↦ √(M.hardySobolevWeight α s g) • f g) 2 M.canonicalHaar :=
    hcont_prod.memLp_of_hasCompactSupport hsupp_prod
  rw [memLp_iff, hardySobolevMeasure_def,
    ← TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity M.canonicalHaar
      (M.hardySobolevWeight α s) (M.continuous_hardySobolevWeight α s).aemeasurable
      hf_cont.aestronglyMeasurable]
  exact hL2.eLpNorm_lt_top

/-- Compactly supported continuous functions belong to every Sobolev space `W^{s,2}(G)`. -/
theorem memLp_sobolev_of_continuous_hasCompactSupport (s : ℝ) {f : G → ℂ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    MemLp f 2 (M.sobolevMeasure s) := by
  simpa only [M.hardySobolevMeasure_zero_left] using
    M.memLp_hardySobolev_of_continuous_hasCompactSupport 0 s hf_cont hf_supp

/-- Density of compactly supported continuous functions in `W_{[-α,α]}^{s,2}(G)` (when
`M.canonicalHaar` is regular, e.g. under `SecondCountableTopology G`). -/
theorem exists_continuous_hasCompactSupport_norm_sub_le [M.canonicalHaar.Regular]
    (α s : ℝ) (f : M.HardySobolevSpace α s) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : G → ℂ, Continuous φ ∧ HasCompactSupport φ ∧
      ∃ hφ : MemLp φ 2 (M.hardySobolevMeasure α s), ‖f - hφ.toLp φ‖ ≤ ε := by
  let h : Lp ℂ 2 M.canonicalHaar := M.hardySobolevL2Equiv α s f
  obtain ⟨ψ, hψ_supp, hψ_dist, hψ_cont, _⟩ :=
    (Lp.memLp h).exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace
      (by norm_num) (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε).ne'
  let φ : G → ℂ := fun g ↦ (√(M.hardySobolevWeight α s g))⁻¹ • ψ g
  have hφ_cont : Continuous φ :=
    ((M.continuous_hardySobolevWeight α s).sqrt.inv₀
      fun g ↦ (Real.sqrt_pos.mpr (M.hardySobolevWeight_pos α s g)).ne').smul hψ_cont
  have hφ_supp : HasCompactSupport φ :=
    hψ_supp.smul_left (f := fun g : G ↦ (√(M.hardySobolevWeight α s g))⁻¹)
  have hφ_mem : MemLp φ 2 (M.hardySobolevMeasure α s) :=
    M.memLp_hardySobolev_of_continuous_hasCompactSupport α s hφ_cont hφ_supp
  refine ⟨φ, hφ_cont, hφ_supp, hφ_mem, ?_⟩
  have hdist : ‖f - hφ_mem.toLp φ‖ = (eLpNorm ((h : G → ℂ) - ψ) 2 M.canonicalHaar).toReal := by
    rw [← (M.hardySobolevL2Equiv α s).norm_map, map_sub, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (M.hardySobolevL2Equiv α s f)
        (M.hardySobolevL2Equiv α s (hφ_mem.toLp φ)),
      M.coeFn_hardySobolevL2Equiv α s (hφ_mem.toLp φ),
      hφ_mem.coeFn_toLp.filter_mono (M.canonicalHaar_ac_hardySobolevMeasure α s).ae_le]
      with g hg1 hg2 hg3
    change (M.hardySobolevL2Equiv α s f - M.hardySobolevL2Equiv α s (hφ_mem.toLp φ)) g =
      ((h : G → ℂ) - ψ) g
    rw [hg1, Pi.sub_apply, Pi.sub_apply, hg2, hg3]
    dsimp only [h, φ]
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (M.hardySobolevWeight_pos α s g)).ne',
      one_smul]
  rw [hdist]
  calc (eLpNorm ((h : G → ℂ) - ψ) 2 M.canonicalHaar).toReal
      ≤ (ENNReal.ofReal ε).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hψ_dist
    _ = ε := ENNReal.toReal_ofReal hε.le

/-- The Gaussian-in-`log` function `g ↦ exp (-(log |g|_G)^2)` (complex-valued). -/
def gaussianFn (g : G) : ℂ :=
  ((Real.exp (-(M.logMod g) ^ 2) : ℝ) : ℂ)

omit [MeasurableSpace G] [BorelSpace G] in
/-- `gaussianFn` is continuous on `G`. -/
@[fun_prop]
theorem continuous_gaussianFn : Continuous M.gaussianFn :=
  Complex.continuous_ofReal.comp (Real.continuous_exp.comp (M.continuous_logMod.pow 2).neg)

/-- `gaussianFn` lies in `W_{[-α,α]}^{s,2}(G)` for every `α ≥ 0` and every `s : ℝ`. -/
theorem memLp_gaussianFn {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    MemLp M.gaussianFn 2 (M.hardySobolevMeasure α s) := by
  have hint : Integrable (fun g : G ↦ ‖√(M.hardySobolevWeight α s g) • M.gaussianFn g‖ ^ 2)
      M.canonicalHaar := by
    have h0 := M.integrable_exp_neg_sq_mul_hardySobolevWeight (c := 2) two_pos hα s
    refine h0.congr (Eventually.of_forall fun g ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (M.hardySobolevWeight_pos α s g).le]
    dsimp only [gaussianFn]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    ring_nf
  have hmeas : AEStronglyMeasurable (fun g : G ↦ √(M.hardySobolevWeight α s g) • M.gaussianFn g)
      M.canonicalHaar :=
    ((M.continuous_hardySobolevWeight α s).sqrt.smul M.continuous_gaussianFn).aestronglyMeasurable
  have hL2 : MemLp (fun g : G ↦ √(M.hardySobolevWeight α s g) • M.gaussianFn g) 2
      M.canonicalHaar :=
    (memLp_two_iff_integrable_sq_norm hmeas).mpr hint
  rw [memLp_iff, hardySobolevMeasure_def,
    ← TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity M.canonicalHaar
      (M.hardySobolevWeight α s) (M.continuous_hardySobolevWeight α s).aemeasurable
      M.continuous_gaussianFn.aestronglyMeasurable]
  exact hL2.eLpNorm_lt_top

/-- Explicit Gaussian-in-`log` witness in `W_{[-α,α]}^{s,2}(G)` for all `α ≥ 0`, `s : ℝ`. -/
def gaussianWitness {α : ℝ} (hα : 0 ≤ α) (s : ℝ) : M.HardySobolevSpace α s :=
  (M.memLp_gaussianFn hα s).toLp M.gaussianFn

/-- The Gaussian witness has strictly positive norm in every `W_{[-α,α]}^{s,2}(G)`
(establishing nontriviality of every Hardy–Sobolev and Sobolev space). -/
theorem gaussianWitness_ne_zero {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    M.gaussianWitness hα s ≠ 0 := by
  intro hzero
  have hsq : ‖M.gaussianWitness hα s‖ ^ 2 = 0 := by rw [hzero, norm_zero, zero_pow two_ne_zero]
  rw [M.norm_sq_hardySobolev] at hsq
  have hcongr : ∫ g : G, ‖(M.gaussianWitness hα s : G → ℂ) g‖ ^ 2 * M.hardySobolevWeight α s g
        ∂M.canonicalHaar =
      ∫ g : G, Real.exp (-2 * (M.logMod g) ^ 2) * M.hardySobolevWeight α s g ∂M.canonicalHaar := by
    refine integral_congr_ae ?_
    filter_upwards [(M.memLp_gaussianFn hα s).coeFn_toLp.filter_mono
      (M.canonicalHaar_ac_hardySobolevMeasure α s).ae_le] with g hg
    change ‖((M.memLp_gaussianFn hα s).toLp M.gaussianFn : G → ℂ) g‖ ^ 2 *
        M.hardySobolevWeight α s g = _
    rw [hg]
    dsimp only [gaussianFn]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    ring_nf
  rw [hcongr] at hsq
  have hpos_int : 0 < ∫ g : G, Real.exp (-2 * (M.logMod g) ^ 2) * M.hardySobolevWeight α s g
      ∂M.canonicalHaar := by
    have heq : (fun g : G ↦ Real.exp (-2 * (M.logMod g) ^ 2) * M.hardySobolevWeight α s g) =
        fun g : G ↦
          (fun x : ℝ ↦ Real.exp (-2 * x ^ 2) * Real.exp (2 * α * |x|) * (1 + x ^ 2) ^ (s / 2))
            (M.logMod g) := by
      funext g
      rw [hardySobolevWeight_def, M.max_modVal_rpow_eq_exp_abs hα]
      ring
    rw [heq]
    have hφ :=
      integrable_exp_neg_sq_mul_exp_abs_mul_one_add_sq_rpow (a := 2) two_pos (2 * α) (s / 2)
    rw [M.integral_comp_logMod hφ.aestronglyMeasurable]
    have hcont : Continuous (fun x : ℝ ↦
        Real.exp (-2 * x ^ 2) * Real.exp (2 * α * |x|) * (1 + x ^ 2) ^ (s / 2)) :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).mul
        ((continuous_const.add (continuous_id.pow 2)).rpow_const fun x ↦
          Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x))))
    have hne0 : (fun x : ℝ ↦ Real.exp (-2 * x ^ 2) * Real.exp (2 * α * |x|) *
        (1 + x ^ 2) ^ (s / 2)) 0 ≠ 0 := by
      norm_num
    exact integral_pos_of_integrable_nonneg_ne_zero hcont hφ
      (fun x ↦ by positivity) hne0
  linarith

/-- Every Hardy–Sobolev space `W_{[-α,α]}^{s,2}(G)` (`α ≥ 0`, `s : ℝ`) is nontrivial. -/
instance nontrivial_hardySobolevSpace {α : ℝ} [Fact (0 ≤ α)] (s : ℝ) :
    Nontrivial (M.HardySobolevSpace α s) :=
  ⟨⟨M.gaussianWitness Fact.out s, 0, M.gaussianWitness_ne_zero Fact.out s⟩⟩

/-- Every Sobolev space `W^{s,2}(G)` (`s : ℝ`) is nontrivial. -/
instance nontrivial_sobolevSpace (s : ℝ) : Nontrivial (M.SobolevSpace s) := by
  have hmem : MemLp M.gaussianFn 2 (M.sobolevMeasure s) := by
    rw [← M.hardySobolevMeasure_zero_left]
    exact M.memLp_gaussianFn le_rfl s
  refine ⟨⟨hmem.toLp M.gaussianFn, 0, ?_⟩⟩
  intro hzero
  have h1 : (M.sobolevL2Equiv s) (hmem.toLp M.gaussianFn) = 0 := by rw [hzero, map_zero]
  have h2 : (M.hardySobolevL2Equiv 0 s) (M.gaussianWitness le_rfl s) =
      (M.sobolevL2Equiv s) (hmem.toLp M.gaussianFn) := by
    apply Lp.ext
    filter_upwards [M.coeFn_hardySobolevL2Equiv 0 s (M.gaussianWitness le_rfl s),
      M.coeFn_sobolevL2Equiv s (hmem.toLp M.gaussianFn),
      (M.memLp_gaussianFn le_rfl s).coeFn_toLp.filter_mono
        (M.canonicalHaar_ac_hardySobolevMeasure 0 s).ae_le,
      hmem.coeFn_toLp.filter_mono (M.canonicalHaar_ac_sobolevMeasure s).ae_le]
        with g hg1 hg2 hg3 hg4
    rw [hg1, hg2, M.hardySobolevWeight_zero_left, hg4]
    exact congrArg (√(M.sobolevWeight s g) • ·) hg3
  rw [h1] at h2
  exact M.gaussianWitness_ne_zero le_rfl s
    ((M.hardySobolevL2Equiv 0 s).injective (h2.trans (map_zero _).symm))

end DensityAndWitnesses

end ModulatedGroup

end HarmonicAnalysis

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.ModulatedGroup
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.Weights
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.SobolevSpace
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.DualGroup
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.FourierPlancherel
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.MellinTransform

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Sobolev and Hardy–Sobolev Spaces $W^{s,2}(G)$ and $W_I^{s,2}(G)$ on Modulated LCA Groups

This umbrella module re-exports the complete foundation for $\mathbb{R}_{>0}$-modulated locally
compact abelian groups, Sobolev and symmetric-strip Hardy–Sobolev Hilbert spaces $W^{s,2}(G)$ and
$W_I^{s,2}(G)$, Pontryagin dual splittings, unitary Plancherel theory, spectral differential
seminorm equivalence, the sharp reciprocal-weight integrability threshold, and the strip-analytic
Fourier–Mellin transform $M_I$.

It also proves the direct Fourier–Mellin boundary bridge identifying $M_I(f)(-2\pi i x, \omega)$
with the Pontryagin Fourier integral $\widehat{f}(\chi)$ along $\mathrm{Re}\,z = 0$, and verifies
joint non-vacuity of the main theorems on the canonical non-degenerate modulated groups
$\mathbb{R}_{>0}$, $K \times \mathbb{R}_{>0}$, and the idele class group $C_K$ of any number
field $K$.

## Submodules

* `PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.ModulatedGroup`:
  `HarmonicAnalysis.ModulatedGroup`, the topological group splittings $G \simeq G^1 \times
  \mathbb{R}_{>0} \simeq G^1 \times \mathrm{Multiplicative}\,\mathbb{R}$, the canonical Haar
  measure $\mu_G = \mu_1 \otimes \mathrm{d}t/t$, disintegration, and concrete instances on
  $\mathbb{R}_{>0}$, $K \times \mathbb{R}_{>0}$, and the idele class group $C_K$.
* `PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.Weights`:
  Sobolev weight $w_s(g) = (1 + (\log |g|_G)^2)^{s/2}$, equivalent Hardy–Sobolev weights $w_{I,s}$
  and $w_{I,s}^{\mathrm{sm}}$, binomial expansion for even $s = 2m$, and the sharp integrability
  criterion $(1 + |\log |g|_G|^2)^{-s/2} \in L^1(G, \mu) \iff s > 1$.
* `PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.SobolevSpace`:
  weighted $L^2$ Hilbert spaces `SobolevSpace` ($W^{s,2}(G)$) and `HardySobolevSpace`
  ($W_{[-\alpha,\alpha]}^{s,2}(G)$), unitary equivalences with $L^2(G, \mu_G)$, smooth-weight
  equivalence with constants $1$ and $\sqrt{2}$, contractive inclusions, $L^1$ embeddings,
  physical-side seminorm equivalence (`withSeminorms_sobolevLogSeminorm`), density of $C_c(G)$,
  and Gaussian-in-$\log$ witnesses.
* `PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.DualGroup`:
  Pontryagin dual classification $\widehat{\mathbb{R}_{>0}} \simeq \mathbb{R}$, dual splitting
  $\widehat{G} \simeq \widehat{G^1} \times \mathbb{R}$, character factorization
  $\chi(\tau(t) g_0) = t^{-2\pi i x}\omega(g_0)$, countability of $\widehat{G^1}$ for
  second-countable $G$, and canonical dual Haar measure $\mu_{\widehat{G}} = \mathrm{count}
  \otimes \mathrm{d}x$.
* `PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.FourierPlancherel`:
  $L^1$ Fourier integral, fiber disintegration, unitary Plancherel equivalence
  $L^2(G, \mu_G) \simeqₗᵢ[\mathbb{C}] L^2(\widehat{G}, \mu_{\widehat{G}})$ agreeing with the
  Fourier integral on $L^1 \cap L^2$, normalized dual differential operator
  $D = -(2\pi i)^{-1}\partial_x \otimes 1$ satisfying
  $D^k \widehat{f} = \widehat{(\log |\cdot|_G)^k f}$, and full spectral seminorm equivalence
  (`withSeminorms_sobolevDualSeminorm`).
* `PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1.MellinTransform`:
  Fourier–Mellin transform $M_I(f)(z, \omega)$, Fubini disintegration into Mathlib's `mellin`,
  elementary-tensor factorization $\mathcal{F}_{G^1} \otimes M_I^{\mathbb{R}_{>0}}$, strip
  holomorphy and iterated logarithmic derivatives on $C_I = \{|\mathrm{Re}\,z| < \alpha\}$,
  Haar-normalization scaling, and explicit Gaussian evaluation.

## Main declarations

* `HarmonicAnalysis.ModulatedGroup.mellinTransform_imagAxis_eq_fourierIntegral`:
  boundary identification $M_I(f)(-2\pi i x, \omega) = \widehat{f}(\chi)$ for
  $\chi \leftrightarrow (\omega, x)$.
* `HarmonicAnalysis.ModulatedGroup.mellinTransform_imagAxis_of_hardySobolev`:
  specialization to Hardy–Sobolev functions $f \in W_{[-\alpha, \alpha]}^{s,2}(G)$ ($\alpha > 0$).
* `HarmonicAnalysis.ModulatedGroup.ideleClassGroup_sobolev_nonvacuous`:
  joint non-vacuity check on the idele class group $C_K$ of any number field $K$.

## Source correspondence

Corresponds to Chapter 9, Section 9.1 (Sobolev spaces $W^{s,2}(G)$, Hardy–Sobolev spaces
$W_I^{s,2}(G)$, physical and spectral seminorm equivalence, sharp reciprocal-weight integrability,
and the Fourier–Mellin transform $M_I$ with Haar normalization scaling).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace HarmonicAnalysis.ModulatedGroup

section FourierMellinBridge

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (M : ModulatedGroup G)

omit [MeasurableSpace G] [BorelSpace G] in
/-- Along the imaginary axis $z = -2\pi i x$, the Fourier–Mellin integrand coincides pointwise
with the Pontryagin Fourier integrand at $\chi = \mathrm{dualSplitHomeo}^{-1}(\omega, x)$. -/
theorem modVal_cpow_neg_two_pi_I_mul_eq_dualSplitHomeo (ω : PontryaginDual M.kerOne) (x : ℝ)
    (g : G) :
    ((M.modVal g : ℂ) ^ (-(2 * Real.pi * Complex.I * (x : ℂ)))) *
        (ω (M.splitRealHomeo g).1 : ℂ) =
      (M.dualSplitHomeo.symm (ω, x) g : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (M.modVal_ne_zero g)),
    ← Complex.ofReal_log (M.modVal_pos g).le, ← M.logMod_def,
    M.dualSplitHomeo_symm_apply_apply, Circle.coe_mul, Circle.coe_exp, mul_comm]
  congr 2
  push_cast
  ring

/-- **Fourier–Mellin boundary bridge**: along the imaginary axis $z = -2\pi i x$, the
Fourier–Mellin transform $M_I(f)(-2\pi i x, \omega)$ coincides identically with the Pontryagin
Fourier integral $\widehat{f}(\chi)$ at $\chi = \mathrm{dualSplitHomeo}^{-1}(\omega, x)$. -/
theorem mellinTransform_imagAxis_eq_fourierIntegral (f : G → ℂ)
    (ω : PontryaginDual M.kerOne) (x : ℝ) :
    M.mellinTransform f (-(2 * Real.pi * Complex.I * (x : ℂ))) ω =
      M.fourierIntegral f (M.dualSplitHomeo.symm (ω, x)) := by
  rw [M.mellinTransform_def, M.fourierIntegral_def]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  exact congrArg (· * f g) (M.modVal_cpow_neg_two_pi_I_mul_eq_dualSplitHomeo ω x g)

/-- Character-indexed form of the Fourier–Mellin boundary bridge: for any $\chi \in \widehat{G}$
with coordinates $(\omega, x) = \mathrm{dualSplitHomeo}(\chi)$,
$\widehat{f}(\chi) = M_I(f)(-2\pi i x, \omega)$. -/
theorem fourierIntegral_eq_mellinTransform_dualSplitHomeo (f : G → ℂ) (χ : PontryaginDual G) :
    M.fourierIntegral f χ =
      M.mellinTransform f (-(2 * Real.pi * Complex.I * ((M.dualSplitHomeo χ).2 : ℂ)))
        (M.dualSplitHomeo χ).1 := by
  have h := M.mellinTransform_imagAxis_eq_fourierIntegral f
    (M.dualSplitHomeo χ).1 (M.dualSplitHomeo χ).2
  rw [Prod.mk.eta, M.dualSplitHomeo.symm_apply_apply] at h
  exact h.symm

/-- On any Hardy–Sobolev space $W_{[-\alpha, \alpha]}^{s,2}(G)$ with $\alpha > 0$, the boundary
values of the holomorphic Fourier–Mellin transform along $\mathrm{Re}\,z = 0$ match the
Pontryagin Fourier integral everywhere on $\widehat{G}$, and the integrand is integrable. -/
theorem mellinTransform_imagAxis_of_hardySobolev
    {α : ℝ} (hα : 0 < α) (s : ℝ) (f : M.HardySobolevSpace α s) (χ : PontryaginDual G) :
    Integrable (fun g : G ↦ (χ g : ℂ) * (f : G → ℂ) g) M.canonicalHaar ∧
      M.mellinTransform (f : G → ℂ)
          (-(2 * Real.pi * Complex.I * ((M.dualSplitHomeo χ).2 : ℂ)))
          (M.dualSplitHomeo χ).1 =
        M.fourierIntegral (f : G → ℂ) χ := by
  have hf1 : Integrable (f : G → ℂ) M.canonicalHaar :=
    M.integrable_of_hardySobolev_of_pos hα f
  refine ⟨?_, (M.fourierIntegral_eq_mellinTransform_dualSplitHomeo (f : G → ℂ) χ).symm⟩
  refine hf1.norm.mono' ?_ (Eventually.of_forall fun g ↦ ?_)
  · exact (continuous_subtype_val.comp χ.continuous).aestronglyMeasurable.mul
      hf1.aestronglyMeasurable
  · rw [norm_mul, Circle.norm_coe, one_mul]

end FourierMellinBridge

section NumberFieldWitness

/-- **Intended-domain joint non-vacuity on global idele class groups**: for any number field $K$,
infinite place $w$, strip half-width $\alpha > 0$, even Sobolev order $2m$, and real parameter $s$,
the canonical modulated group $C_K = \mathbb{I}_K / K^\times$ admits a nonzero Hardy–Sobolev
element $f \in W_{[-\alpha,\alpha]}^{s,2}(C_K)$ with nonvanishing strip-analytic Fourier–Mellin
transform, and its even-order Sobolev space $W^{2m,2}(C_K)$ is simultaneously nontrivial and
topologized by its finite family of logarithmic seminorms. -/
theorem ideleClassGroup_sobolev_nonvacuous (K : Type*) [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) {α : ℝ} (hα : 0 < α) (s : ℝ) (m : ℕ)
    [MeasurableSpace (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    [BorelSpace (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)] :
    let M := ModulatedGroup.ofIdeleClassGroup K w
    (∃ f : M.HardySobolevSpace α s, f ≠ 0 ∧
        AnalyticOnNhd ℂ (fun z ↦ M.mellinTransform (f : _ → ℂ) z 1) {z : ℂ | |z.re| < α} ∧
        M.mellinTransform (f : _ → ℂ) 0 1 ≠ 0) ∧
      Nontrivial (M.SobolevSpace (2 * (m : ℝ))) ∧
      WithSeminorms (M.sobolevLogSeminorm m) := by
  intro M
  refine ⟨⟨M.gaussianWitness hα.le s, M.gaussianWitness_ne_zero hα.le s,
      M.analyticOnNhd_mellinTransform_of_hardySobolev α s 1 (M.gaussianWitness hα.le s),
      M.mellinTransform_gaussianWitness_zero_one_ne_zero hα.le s⟩,
    M.nontrivial_sobolevSpace (2 * (m : ℝ)),
    M.withSeminorms_sobolevLogSeminorm m⟩

end NumberFieldWitness

end HarmonicAnalysis.ModulatedGroup

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.RearrangementInterop.LorentzRearrangementBridge
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement
public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.BoundedVariation.Space
public import PaperLib.MeasureTheory.Function.OrliczBanach
public import PaperLib.Analysis.OrliczSobolev.BanachSpace

import TauCeti.Analysis.BoundedVariation.SchwarzRearrangement
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Schwarz Symmetrization, Lorentz–Orlicz Norm Isometries, `L^p` Contraction, and BV Pólya–Szegő

This module builds the cross-stack interoperability bridge connecting
`TauCeti.MeasureTheory.Function.SchwarzRearrangement`,
`TauCeti.Analysis.BoundedVariation.SchwarzRearrangement`,
`PaperLib`'s Lorentz spaces (`eLorentzNorm`, `eMaximalLorentzNorm`, `Lorentz`), and
`PaperLib`'s Orlicz–Luxemburg spaces (`orliczModular`, `eLuxemburgNorm`, `luxemburgNorm`,
`OrliczLp`, `OrliczSpace`). All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.RearrangementInterop.enormSchwarzRearrangement`,
  `PaperLib.MeasureTheory.RearrangementInterop.realSchwarzRearrangement`,
  `PaperLib.MeasureTheory.RearrangementInterop.posRealSchwarzRearrangement`: extended-norm,
  real-norm, and signed positive-part Schwarz symmetrizations on normed spaces.
* `PaperLib.MeasureTheory.RearrangementInterop.lorentzSchwarzSymmetrize`,
  `PaperLib.MeasureTheory.RearrangementInterop.orliczSpaceSchwarzSymmetrize`,
  `PaperLib.MeasureTheory.RearrangementInterop.lpSchwarzSymmetrize`: Banach-space Schwarz
  symmetrization operators on `Lorentz`, `OrliczSpace`, and `Lp`.

## Main results

1. **Equimeasurability and 1D Decreasing Rearrangement**:
  - `PaperLib.MeasureTheory.RearrangementInterop.decreasingRearrangement_schwarzRearrangement_eq`
    and
  `PaperLib.MeasureTheory.RearrangementInterop.schwarzRearrangement_eq_decreasingRearrangement_ball`
    identify the 1D decreasing rearrangement of `TauCeti.schwarzRearrangement` identically with
    that of `f` and establish the ball-volume radial reparametrization.
  - `PaperLib.MeasureTheory.RearrangementInterop.equimeasurableENorm_realSchwarzRearrangement`
    proves almost-everywhere finiteness and norm-equimeasurability of `realSchwarzRearrangement`
    under a single finite-measure superlevel hypothesis satisfied across `L^p`, `L^{p,q}`, and
    `L^Φ`.
2. **Isometric Preservation of `L^p`, Lorentz `L^{p,q}`, and Modular / Luxemburg Orlicz Norms**:
  - `PaperLib.MeasureTheory.RearrangementInterop.equimeasurableENorm_orliczModular_eq` and
    `PaperLib.MeasureTheory.RearrangementInterop.equimeasurableENorm_eLuxemburgNorm_eq` prove on
    arbitrary (not necessarily finite or `σ`-finite) measure spaces that norm-equimeasurable
    mappings share identical Orlicz modulars and Luxemburg seminorms via the `youngInv` Galois
    connection.
  - `PaperLib.MeasureTheory.RearrangementInterop.schwarzRearrangement_preserves_lp`,
    `PaperLib.MeasureTheory.RearrangementInterop.schwarzRearrangement_preserves_lorentz`, and
    `PaperLib.MeasureTheory.RearrangementInterop.schwarzRearrangement_preserves_orlicz` establish
    exact isometric invariance across `L^p`, Lorentz `L^{p,q}` (including Banach `Lorentz`
    Calderón norms via `lorentzSchwarzSymmetrize`), and Orlicz spaces (`OrliczLp` and
    `OrliczSpace`), along with `coeFn_lorentzSchwarzSymmetrize` and
    `coeFn_orliczSpaceSchwarzSymmetrize`.
3. **Crowe–Zweibel–Rosenbloom `L^p` Contraction (`1 ≤ p ≤ ∞`)**:
  - `PaperLib.MeasureTheory.RearrangementInterop.schwarzRearrangement_nonexpansive_lp`,
    `PaperLib.MeasureTheory.RearrangementInterop.posRealSchwarzRearrangement_nonexpansive_lp`,
    and `PaperLib.MeasureTheory.RearrangementInterop.lipschitzWith_one_lpSchwarzSymmetrize`
    establish `1`-Lipschitz nonexpansiveness of Schwarz symmetrization in `L^p` (`1 ≤ p ≤ ∞`) for
    vector-valued norms, signed real positive parts, and Banach `Lp F p μ` equivalence classes
    (verified non-vacuous by an explicit strict `L²` contraction `example` on disjoint intervals).
4. **BV Coarea Perimeter and Total Variation Reduction Bridge**:
  - `PaperLib.MeasureTheory.RearrangementInterop.schwarzRearrangement_perimeter_and_measure_bridge`,
    `PaperLib.MeasureTheory.RearrangementInterop.schwarzRearrangement_bv_lorentz_orlicz_bridge`,
    and `PaperLib.MeasureTheory.RearrangementInterop.symmetrizedBall_isoperimetric_bridge` combine
    `TauCeti`'s BV Pólya–Szegő perimeter/variation reduction with simultaneous isometric
    preservation of `L¹`, Lorentz `L^{p,q}`, and Orlicz `L^Φ` norms.

## References

* J. A. Crowe, J. A. Zweibel, and P. C. Rosenbloom, *Rearrangements of functions* (1986), Journal of
  Functional Analysis 66, 432--438.
* E. H. Lieb and M. Loss, *Analysis* (2001), American Mathematical Society, Providence, RI, Sections
  3.3--3.5.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems* (2012), Cambridge
  University Press, Cambridge, Chapter 14.
* L. Grafakos, *Classical Fourier Analysis* (2014), Springer, New York, Section 1.4.

## Tags

schwarz symmetrization, decreasing rearrangement, lorentz space, orlicz space, polya-szego
-/

public noncomputable section

open Filter Function Metric Module Set Topology
open scoped ENNReal NNReal
open _root_.MeasureTheory _root_.MeasureTheory.RearrangementInterop

namespace PaperLib.MeasureTheory.RearrangementInterop

/-! ### Section 1: Norm-Schwarz Symmetrization, Equimeasurability, and 1D Rearrangement -/

section SchwarzCarriers

variable {E F F₁ F₂ : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Extended-norm **Schwarz symmetrization** `x ↦ (‖f ·‖ₑ)^♯(x)` of a mapping `f : E → F` with
respect to a measure `μ` on `E`. -/
def enormSchwarzRearrangement [ENorm F] (μ : Measure E) (f : E → F) (x : E) : ℝ≥0∞ :=
  TauCeti.schwarzRearrangement μ (‖f ·‖ₑ) x

/-- Definitional unfolding of
`PaperLib.MeasureTheory.RearrangementInterop.enormSchwarzRearrangement`. -/
theorem enormSchwarzRearrangement_def [ENorm F] (μ : Measure E) (f : E → F) :
    enormSchwarzRearrangement μ f = TauCeti.schwarzRearrangement μ (‖f ·‖ₑ) :=
  (rfl)

/-- Pointwise evaluation of
`PaperLib.MeasureTheory.RearrangementInterop.enormSchwarzRearrangement`. -/
@[grind =]
theorem enormSchwarzRearrangement_apply [ENorm F] (μ : Measure E) (f : E → F) (x : E) :
    enormSchwarzRearrangement μ f x = TauCeti.schwarzRearrangement μ (‖f ·‖ₑ) x :=
  (rfl)

/-- Radial symmetry of `enormSchwarzRearrangement`. -/
theorem enormSchwarzRearrangement_eq_of_norm_eq [ENorm F] (μ : Measure E) (f : E → F)
    {x y : E} (h : ‖x‖ = ‖y‖) :
    enormSchwarzRearrangement μ f x = enormSchwarzRearrangement μ f y :=
  TauCeti.schwarzRearrangement_eq_of_norm_eq μ (‖f ·‖ₑ) h

/-- Radial antitonicity of `enormSchwarzRearrangement`. -/
theorem enormSchwarzRearrangement_le_of_norm_le [ENorm F] (μ : Measure E) (f : E → F)
    {x y : E} (h : ‖x‖ ≤ ‖y‖) :
    enormSchwarzRearrangement μ f y ≤ enormSchwarzRearrangement μ f x :=
  TauCeti.schwarzRearrangement_le_of_norm_le μ (‖f ·‖ₑ) h

/-- Borel measurability of `enormSchwarzRearrangement` when open sets are measurable. -/
@[fun_prop]
theorem measurable_enormSchwarzRearrangement [OpensMeasurableSpace E] [ENorm F]
    (μ : Measure E) (f : E → F) :
    Measurable (enormSchwarzRearrangement μ f) :=
  TauCeti.measurable_schwarzRearrangement μ (‖f ·‖ₑ)

/-- Almost-everywhere congruence invariance of `enormSchwarzRearrangement`. -/
theorem enormSchwarzRearrangement_congr_ae [ENorm F] {μ : Measure E} {f g : E → F}
    (h : f =ᵐ[μ] g) :
    enormSchwarzRearrangement μ f = enormSchwarzRearrangement μ g :=
  TauCeti.schwarzRearrangement_congr_ae μ (h.mono fun _ hx ↦ congrArg (‖·‖ₑ) hx)

/-- Almost-everywhere extended-norm monotonicity of `enormSchwarzRearrangement`. -/
theorem enormSchwarzRearrangement_mono_ae [ENorm F₁] [ENorm F₂] {μ : Measure E}
    {f : E → F₁} {g : E → F₂} (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    enormSchwarzRearrangement μ f ≤ enormSchwarzRearrangement μ g :=
  TauCeti.schwarzRearrangement_mono_ae μ h

/-- `enormSchwarzRearrangement` of the zero mapping vanishes identically. -/
@[simp, grind =]
theorem enormSchwarzRearrangement_zero [TopologicalSpace F] [ESeminormedAddMonoid F]
    (μ : Measure E) (x : E) :
    enormSchwarzRearrangement μ (0 : E → F) x = 0 := by
  have h0 : (‖(0 : E → F) ·‖ₑ) = (∅ : Set E).indicator fun _ ↦ 1 := by
    ext y; simp
  rw [enormSchwarzRearrangement_apply, h0, TauCeti.schwarzRearrangement_indicator]
  simp

/-- Real-valued **norm-Schwarz symmetrization** `x ↦ ((‖f ·‖ₑ)^♯(x)).toReal` of `f : E → F`. -/
def realSchwarzRearrangement [ENorm F] (μ : Measure E) (f : E → F) (x : E) : ℝ :=
  (TauCeti.schwarzRearrangement μ (‖f ·‖ₑ) x).toReal

/-- Definitional unfolding of
`PaperLib.MeasureTheory.RearrangementInterop.realSchwarzRearrangement`. -/
theorem realSchwarzRearrangement_def [ENorm F] (μ : Measure E) (f : E → F) :
    realSchwarzRearrangement μ f = fun x ↦ (TauCeti.schwarzRearrangement μ (‖f ·‖ₑ) x).toReal :=
  (rfl)

/-- Pointwise evaluation of
`PaperLib.MeasureTheory.RearrangementInterop.realSchwarzRearrangement`. -/
@[grind =]
theorem realSchwarzRearrangement_apply [ENorm F] (μ : Measure E) (f : E → F) (x : E) :
    realSchwarzRearrangement μ f x = (TauCeti.schwarzRearrangement μ (‖f ·‖ₑ) x).toReal :=
  (rfl)

/-- Nonnegativity of `realSchwarzRearrangement`. -/
theorem realSchwarzRearrangement_nonneg [ENorm F] (μ : Measure E) (f : E → F) (x : E) :
    0 ≤ realSchwarzRearrangement μ f x := by
  rw [realSchwarzRearrangement_apply]
  exact ENNReal.toReal_nonneg

/-- Radial symmetry of `realSchwarzRearrangement`. -/
theorem realSchwarzRearrangement_eq_of_norm_eq [ENorm F] (μ : Measure E) (f : E → F)
    {x y : E} (h : ‖x‖ = ‖y‖) :
    realSchwarzRearrangement μ f x = realSchwarzRearrangement μ f y :=
  congrArg ENNReal.toReal (TauCeti.schwarzRearrangement_eq_of_norm_eq μ (‖f ·‖ₑ) h)

/-- Borel measurability of `realSchwarzRearrangement`. -/
@[fun_prop]
theorem measurable_realSchwarzRearrangement [OpensMeasurableSpace E] [ENorm F]
    (μ : Measure E) (f : E → F) :
    Measurable (realSchwarzRearrangement μ f) :=
  (TauCeti.measurable_schwarzRearrangement μ (‖f ·‖ₑ)).ennreal_toReal

/-- Almost-everywhere congruence invariance of `realSchwarzRearrangement`. -/
theorem realSchwarzRearrangement_congr_ae [ENorm F] {μ : Measure E} {f g : E → F}
    (h : f =ᵐ[μ] g) :
    realSchwarzRearrangement μ f = realSchwarzRearrangement μ g := by
  ext x
  rw [realSchwarzRearrangement_apply, realSchwarzRearrangement_apply,
    ← enormSchwarzRearrangement_apply, ← enormSchwarzRearrangement_apply]
  exact congrArg ENNReal.toReal (congr_fun (enormSchwarzRearrangement_congr_ae h) x)

/-- `realSchwarzRearrangement` of the zero mapping vanishes identically. -/
@[simp, grind =]
theorem realSchwarzRearrangement_zero [TopologicalSpace F] [ESeminormedAddMonoid F]
    (μ : Measure E) (x : E) :
    realSchwarzRearrangement μ (0 : E → F) x = 0 := by
  rw [realSchwarzRearrangement_apply, ← enormSchwarzRearrangement_apply,
    enormSchwarzRearrangement_zero, ENNReal.toReal_zero]

/-- Real-valued **positive-part Schwarz symmetrization**
`x ↦ (TauCeti.schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (u y)) x).toReal` of a scalar
function `u : E → ℝ`, matching the BV coarea carrier in
`TauCeti.Analysis.BoundedVariation.SchwarzRearrangement`. -/
def posRealSchwarzRearrangement (μ : Measure E) (u : E → ℝ) (x : E) : ℝ :=
  (TauCeti.schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (u y)) x).toReal

/-- Definitional unfolding of
`PaperLib.MeasureTheory.RearrangementInterop.posRealSchwarzRearrangement`. -/
theorem posRealSchwarzRearrangement_def (μ : Measure E) (u : E → ℝ) :
    posRealSchwarzRearrangement μ u =
      fun x ↦ (TauCeti.schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (u y)) x).toReal :=
  (rfl)

/-- Pointwise evaluation of
`PaperLib.MeasureTheory.RearrangementInterop.posRealSchwarzRearrangement`. -/
@[grind =]
theorem posRealSchwarzRearrangement_apply (μ : Measure E) (u : E → ℝ) (x : E) :
    posRealSchwarzRearrangement μ u x =
      (TauCeti.schwarzRearrangement μ (fun y ↦ ENNReal.ofReal (u y)) x).toReal :=
  (rfl)

/-- Nonnegativity of `posRealSchwarzRearrangement`. -/
theorem posRealSchwarzRearrangement_nonneg (μ : Measure E) (u : E → ℝ) (x : E) :
    0 ≤ posRealSchwarzRearrangement μ u x := by
  rw [posRealSchwarzRearrangement_apply]
  exact ENNReal.toReal_nonneg

/-- Borel measurability of `posRealSchwarzRearrangement`. -/
@[fun_prop]
theorem measurable_posRealSchwarzRearrangement [OpensMeasurableSpace E]
    (μ : Measure E) (u : E → ℝ) :
    Measurable (posRealSchwarzRearrangement μ u) :=
  (TauCeti.measurable_schwarzRearrangement μ _).ennreal_toReal

/-- `realSchwarzRearrangement μ f` coincides identically with `posRealSchwarzRearrangement`
applied to the pointwise norm `y ↦ ‖f y‖`. -/
theorem realSchwarzRearrangement_eq_posReal_norm [SeminormedAddCommGroup F]
    (μ : Measure E) (f : E → F) :
    realSchwarzRearrangement μ f = posRealSchwarzRearrangement μ (fun y ↦ ‖f y‖) := by
  ext x
  rw [realSchwarzRearrangement_apply, posRealSchwarzRearrangement_apply]
  congr 2
  ext y
  rw [eNorm_eq_nnNorm, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

end SchwarzCarriers

section SchwarzEquimeasurability

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Equimeasurability of `TauCeti.schwarzRearrangement`** with respect to an additive Haar
measure `μ` on any finite-dimensional real normed space `E` (requiring no measurability or
finiteness hypothesis on `g`). -/
theorem equimeasurable_schwarzRearrangement (g : E → ℝ≥0∞) :
    Equimeasurable (TauCeti.schwarzRearrangement μ g) μ g μ :=
  equimeasurable_iff.2 (TauCeti.addHaar_setOf_lt_schwarzRearrangement μ g)

/-- **Norm-equimeasurability of `enormSchwarzRearrangement`** with respect to `μ`. -/
theorem equimeasurableENorm_enormSchwarzRearrangement [ENorm F] (f : E → F) :
    EquimeasurableENorm (enormSchwarzRearrangement μ f) μ f μ :=
  equimeasurableENorm_iff.2 fun c ↦ by
    simp [enormSchwarzRearrangement, TauCeti.addHaar_setOf_lt_schwarzRearrangement]

/-- Exact preservation of `enormDistribution` under `enormSchwarzRearrangement`. -/
@[simp]
theorem enormDistribution_enormSchwarzRearrangement_eq [ENorm F] (f : E → F) :
    enormDistribution (enormSchwarzRearrangement μ f) μ = enormDistribution f μ :=
  equimeasurableENorm_iff_enormDistribution_eq.1
    (equimeasurableENorm_enormSchwarzRearrangement μ f)

/-- **1D decreasing rearrangement invariance under Schwarz symmetrization.** On any
finite-dimensional real normed space with additive Haar measure `μ`, `TauCeti.schwarzRearrangement`
shares the exact 1D decreasing rearrangement with `g`. -/
@[scoped simp]
theorem decreasingRearrangement_schwarzRearrangement_eq (g : E → ℝ≥0∞) :
    μ.decreasingRearrangement (TauCeti.schwarzRearrangement μ g) = μ.decreasingRearrangement g :=
  (EquimeasurableENorm.decreasingRearrangement_enorm_eq
    (equimeasurableENorm_ennreal_iff.2 (equimeasurable_schwarzRearrangement μ g)))

/-- `enormSchwarzRearrangement μ f` shares the exact 1D decreasing rearrangement with `‖f ·‖ₑ`. -/
theorem decreasingRearrangement_enormSchwarzRearrangement_eq [ENorm F] (f : E → F) :
    μ.decreasingRearrangement (‖enormSchwarzRearrangement μ f ·‖ₑ) =
      μ.decreasingRearrangement (‖f ·‖ₑ) :=
  (equimeasurableENorm_enormSchwarzRearrangement μ f).decreasingRearrangement_enorm_eq

/-- **Ball-volume radial reparametrization of `TauCeti.schwarzRearrangement`.** When `E` is
nontrivial of dimension `d = finrank ℝ E ≥ 1`, `g^♯(x) = g*(μ(B(0, 1)) ‖x‖^d)` everywhere on `E`. -/
theorem schwarzRearrangement_eq_decreasingRearrangement_ball [Nontrivial E]
    (g : E → ℝ≥0∞) (x : E) :
    TauCeti.schwarzRearrangement μ g x =
      μ.decreasingRearrangement g (μ.real (ball (0 : E) 1) * ‖x‖ ^ finrank ℝ E) := by
  refine eq_of_forall_lt_iff fun t ↦ ?_
  rw [TauCeti.lt_schwarzRearrangement_iff, μ.lt_decreasingRearrangement_iff]
  have hball : μ (ball (0 : E) ‖x‖) =
      ENNReal.ofReal (μ.real (ball (0 : E) 1) * ‖x‖ ^ finrank ℝ E) := by
    rw [μ.addHaar_ball 0 (norm_nonneg x),
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : E)) (r := 1)).ne,
      ← measureReal_def, ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg x) _), mul_comm]
  rw [hball]

/-- **Almost-everywhere finiteness of `enormSchwarzRearrangement`.** If `f : E → F` into a
seminormed group is `μ`-a.e. strongly measurable and at least one superlevel set
`{y | c₀ < ‖f y‖ₑ}` has finite Haar measure, then `enormSchwarzRearrangement μ f x < ∞` holds
for `μ`-almost every `x ∈ E`. -/
theorem ae_enormSchwarzRearrangement_lt_top [SeminormedAddCommGroup F]
    {f : E → F} (hf : AEStronglyMeasurable f μ)
    (hfin : ∃ c₀ : ℝ≥0, μ {y | (c₀ : ℝ≥0∞) < ‖f y‖ₑ} < ∞) :
    ∀ᵐ x ∂μ, enormSchwarzRearrangement μ f x < ∞ := by
  obtain ⟨c₀, hc₀⟩ := hfin
  have hof : (‖f ·‖ₑ) = fun y ↦ ENNReal.ofReal ‖f y‖ := by
    ext y
    rw [eNorm_eq_nnNorm, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  have hset : {x | (c₀ : ℝ) < ‖f x‖} = {y | (c₀ : ℝ≥0∞) < ‖f y‖ₑ} := by
    ext y
    rw [mem_ofPred_eq, mem_ofPred_eq, eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      coe_nnNorm]
  have hae := TauCeti.ae_schwarzRearrangement_ofReal_ne_top hf.norm.aemeasurable (t := (c₀ : ℝ))
    (hset ▸ hc₀.ne)
  filter_upwards [hae] with x hx
  rw [enormSchwarzRearrangement_apply, hof]
  exact lt_top_iff_ne_top.2 hx

/-- **Norm-equimeasurability of real-valued `realSchwarzRearrangement`.** Under the single
finite-measure superlevel condition `∃ c₀, μ {c₀ < ‖f ·‖ₑ} < ∞`, `realSchwarzRearrangement μ f`
agrees in extended norm `μ`-almost everywhere with `enormSchwarzRearrangement μ f` and is
norm-equimeasurable with `f`. -/
theorem equimeasurableENorm_realSchwarzRearrangement [SeminormedAddCommGroup F]
    {f : E → F} (hf : AEStronglyMeasurable f μ)
    (hfin : ∃ c₀ : ℝ≥0, μ {y | (c₀ : ℝ≥0∞) < ‖f y‖ₑ} < ∞) :
    ((‖realSchwarzRearrangement μ f ·‖ₑ) =ᵐ[μ] enormSchwarzRearrangement μ f) ∧
      EquimeasurableENorm (realSchwarzRearrangement μ f) μ f μ := by
  have hae : (‖realSchwarzRearrangement μ f ·‖ₑ) =ᵐ[μ] enormSchwarzRearrangement μ f := by
    filter_upwards [ae_enormSchwarzRearrangement_lt_top μ hf hfin] with x hx
    rw [enormSchwarzRearrangement_apply] at hx
    rw [Real.eNorm_of_nonneg (realSchwarzRearrangement_nonneg μ f x),
      realSchwarzRearrangement_apply, ENNReal.ofReal_toReal hx.ne, enormSchwarzRearrangement_apply]
  have heq_self :
      EquimeasurableENorm (realSchwarzRearrangement μ f) μ (enormSchwarzRearrangement μ f) μ :=
    EquimeasurableENorm.of_ae_eq_enorm (hae.trans (Eventually.of_forall fun _ ↦ by simp))
  exact ⟨hae, heq_self.trans (equimeasurableENorm_enormSchwarzRearrangement μ f)⟩

end SchwarzEquimeasurability

section SuperlevelFiniteness

variable {E F : Type*} [MeasurableSpace E] (μ : Measure E) [SeminormedAddCommGroup F]

private lemma exists_meas_lt_top_of_memLp
    {f : E → F} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hf : MemLp f p μ) :
    ∃ c₀ : ℝ≥0, μ {y | (c₀ : ℝ≥0∞) < ‖f y‖ₑ} < ∞ := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · lift eLpNorm f ∞ μ to ℝ≥0 using hf.eLpNorm_lt_top.ne with M hM
    refine ⟨M, ?_⟩
    have hae := ae_le_eLpNormEssSup (f := f) (μ := μ)
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable, ← hM] at hae
    have h0 : μ {y | (M : ℝ≥0∞) < ‖f y‖ₑ} = 0 :=
      measure_mono_null (fun _ hy ↦ not_le_of_gt hy) (ae_iff.1 hae)
    rw [h0]; exact ENNReal.zero_lt_top
  · have hsub : {y | ((1 : ℝ≥0) : ℝ≥0∞) < ‖f y‖ₑ} ⊆ {y | ((1 : ℝ≥0) : ℝ≥0∞) ≤ ‖f y‖ₑ} := by
      intro y hy
      simp only [mem_ofPred_eq] at hy ⊢
      exact hy.le
    exact ⟨1, (measure_mono hsub).trans_lt (hf.meas_ge_lt_top_eNorm hp0 hptop one_ne_zero)⟩

private lemma exists_meas_lt_top_of_memLorentz
    {f : E → F} {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hpq : p = ∞ → q = ∞)
    (hf : MemLorentz f p q μ) :
    ∃ c₀ : ℝ≥0, μ {y | (c₀ : ℝ≥0∞) < ‖f y‖ₑ} < ∞ := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · obtain rfl := hpq rfl
    exact exists_meas_lt_top_of_memLp μ ENNReal.top_ne_zero
      ((memLorentz_same_iff_memLp f ∞ μ).1 hf)
  · obtain ⟨_, hf_lt⟩ := memLorentz_iff.1 hf
    have htop_lt : eLorentzNorm f p ∞ μ < ∞ :=
      (eLorentzNorm_le_of_exponent_le f hp0 hptop hq0 le_top μ).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_lt)
    refine ⟨1, ?_⟩
    have hle := (eLorentzNorm_top_le_iff_enormDistribution_le f hp0 hptop μ
      (eLorentzNorm f p ∞ μ)).1 le_rfl 1 one_pos
    simp only [ENNReal.ofReal_one, div_one, enormDistribution_apply] at hle
    exact hle.trans_lt (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg htop_lt.ne)

private lemma exists_meas_lt_top_of_memOrlicz
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {f : E → F} (hf : MemOrlicz Φ f μ) :
    ∃ c₀ : ℝ≥0, μ {y | (c₀ : ℝ≥0∞) < ‖f y‖ₑ} < ∞ := by
  obtain ⟨hf_meas, hf_lt⟩ := memOrlicz_iff.1 hf
  obtain ⟨x₂, hx₂⟩ := hΦ.exists_pos
  lift eLuxemburgNorm Φ f μ to ℝ≥0 using hf_lt.ne with r hr
  let c : ℝ≥0 := max 1 r
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left 1 r)
  have hint : ∫⁻ y, Φ (‖f y‖₊ / c) ∂μ ≤ 1 :=
    (eLuxemburgNorm_le_coe_iff hΦ hf_meas hc).1
      (hr.symm.le.trans (ENNReal.coe_le_coe.2 (le_max_right 1 r)))
  refine ⟨c * x₂, ?_⟩
  have hsub : {y | ((c * x₂ : ℝ≥0) : ℝ≥0∞) < ‖f y‖ₑ} ⊆ {y | Φ x₂ ≤ Φ (‖f y‖₊ / c)} := by
    intro y hy
    simp only [mem_ofPred_eq, eNorm_eq_nnNorm, ENNReal.coe_lt_coe] at hy
    exact hΦ.monotone ((le_div_iff₀ hc).2 (mul_comm c x₂ ▸ hy.le))
  have hmeas_fn : AEMeasurable (fun y ↦ Φ (‖f y‖₊ / c)) μ :=
    hΦ.measurable.comp_aemeasurable (hf_meas.nnNorm.aemeasurable.div_const c)
  have hmarkov : Φ x₂ * μ {y | ((c * x₂ : ℝ≥0) : ℝ≥0∞) < ‖f y‖ₑ} ≤ 1 :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      ((mul_meas_ge_le_lintegral₀ hmeas_fn (Φ x₂)).trans hint)
  by_contra h_inf
  rw [not_lt_top_iff] at h_inf
  rw [h_inf, ENNReal.mul_top hx₂.ne'] at hmarkov
  exact ENNReal.one_ne_top (top_unique hmarkov)

end SuperlevelFiniteness

/-! ### Section 2: Equimeasurable Orlicz Invariance and Schwarz Norm Preservation -/

section EquimeasurableOrlicz

variable {α β E₁ E₂ : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]

private lemma isYoungFunction_comp_div {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {c : ℝ≥0} (hc : 0 < c) :
    IsYoungFunction (fun u ↦ Φ (u / c)) := by
  rw [isYoungFunction_iff]
  obtain ⟨x₁, hx₁0, hx₁⟩ := hΦ.exists_lt_top
  obtain ⟨x₂, hx₂⟩ := hΦ.exists_pos
  refine ⟨by simp [hΦ.map_zero], fun a b t₁ t₂ ht ↦ ?_, fun x ↦ ?_,
    ⟨⟨c * x₁, mul_pos hc hx₁0, by rwa [mul_div_cancel_left₀ _ hc.ne']⟩,
      ⟨c * x₂, by rwa [mul_div_cancel_left₀ _ hc.ne']⟩⟩⟩
  · have hlin : (t₁ * a + t₂ * b) / c = t₁ * (a / c) + t₂ * (b / c) := by
      rw [add_div, mul_div_assoc, mul_div_assoc]
    rw [hlin]
    exact hΦ.convex_le ht
  · have hdiv : ContinuousWithinAt (fun u : ℝ≥0 ↦ u / c) (Iic x) x := by
      simpa only [div_eq_mul_inv, id_eq] using (continuous_id.mul_const c⁻¹).continuousWithinAt
    have hmaps : MapsTo (fun u : ℝ≥0 ↦ u / c) (Iic x) (Iic (x / c)) :=
      fun _ hu ↦ div_le_div_of_nonneg_right hu (zero_le : (0 : ℝ≥0) ≤ c)
    exact ContinuousWithinAt.comp (hΦ.continuousWithinAt_Iic (x / c)) hdiv hmaps

/-- **Galois connection between `Φ` and `youngInv Φ`.** For any Young function `Φ : ℝ≥0 → ℝ≥0∞`
and `y, u : ℝ≥0`, `(y : ℝ≥0∞) < Φ u ↔ youngInv Φ y < u`. -/
theorem lt_youngFunction_iff_youngInv_lt {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (y u : ℝ≥0) :
    (y : ℝ≥0∞) < Φ u ↔ youngInv Φ y < u := by
  constructor
  · intro hy
    by_contra hle
    push Not at hle
    exact hy.not_ge ((hΦ.monotone hle).trans (hΦ.apply_youngInv_le y))
  · intro hlt
    have hne : {x : ℝ≥0 | (y : ℝ≥0∞) < Φ x}.Nonempty := by
      obtain ⟨x, hx⟩ := (ENNReal.tendsto_nhds_top_iff_nnreal.1 hΦ.tendsto_atTop (y + 1)).exists
      exact ⟨x, (ENNReal.coe_lt_coe.2 (lt_add_one y)).trans hx⟩
    rw [youngInv_apply] at hlt
    obtain ⟨x, hxΦ, hxu⟩ := (csInf_lt_iff (OrderBot.bddBelow _) hne).1 hlt
    exact hxΦ.trans_le (hΦ.monotone hxu.le)

/-- **Layer-cake representation of the Orlicz modular via `youngInv` and `enormDistribution`**
on an arbitrary measure space `(α, μ)` (without finiteness or `σ`-finiteness assumptions). -/
theorem orliczModular_eq_lintegral_enormDistribution {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E₁} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    orliczModular Φ f μ =
      ∫⁻ t in Ioi (0 : ℝ), enormDistribution f μ (youngInv Φ t.toNNReal) := by
  have hlc := TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ
    (hΦ.measurable.comp_aemeasurable hf.nnNorm.aemeasurable) one_pos
  simp only [ENNReal.rpow_one, ENNReal.ofReal_one, one_mul, mul_one, sub_self, Real.rpow_zero,
    Function.comp_apply] at hlc
  rw [orliczModular_def, hlc]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hof : ENNReal.ofReal t = ((t.toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
  simp only [enormDistribution_apply, hof]
  congr 1; ext x
  simp only [mem_ofPred_eq, lt_youngFunction_iff_youngInv_lt hΦ, eNorm_eq_nnNorm,
    ENNReal.coe_lt_coe]

/-- **Equimeasurable invariance of Orlicz modulars across arbitrary measure spaces.** -/
theorem equimeasurableENorm_orliczModular_eq {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E₁} {μ : Measure α} {g : β → E₂} {ν : Measure β}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν)
    (heq : EquimeasurableENorm f μ g ν) :
    orliczModular Φ f μ = orliczModular Φ g ν := by
  rw [orliczModular_eq_lintegral_enormDistribution hΦ hf,
    orliczModular_eq_lintegral_enormDistribution hΦ hg,
    equimeasurableENorm_iff_enormDistribution_eq.1 heq]

/-- **Equimeasurable invariance of Luxemburg seminorms and `MemOrlicz` across arbitrary measure
spaces.** -/
theorem equimeasurableENorm_eLuxemburgNorm_eq {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E₁} {μ : Measure α} {g : β → E₂} {ν : Measure β}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν)
    (heq : EquimeasurableENorm f μ g ν) :
    eLuxemburgNorm Φ f μ = eLuxemburgNorm Φ g ν ∧
      (MemOrlicz Φ f μ ↔ MemOrlicz Φ g ν) := by
  have hnorm : eLuxemburgNorm Φ f μ = eLuxemburgNorm Φ g ν := by
    have hscale : ∀ c : ℝ≥0, 0 < c →
        (∫⁻ x, Φ (‖f x‖₊ / c) ∂μ) = ∫⁻ y, Φ (‖g y‖₊ / c) ∂ν := fun c hc ↦ by
      simpa only [orliczModular_def] using
        equimeasurableENorm_orliczModular_eq (isYoungFunction_comp_div hΦ hc) hf hg heq
    rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
    exact iInf_congr fun c ↦ iInf_congr fun hc ↦ by rw [hscale c hc]
  exact ⟨hnorm, by rw [memOrlicz_iff, memOrlicz_iff, hnorm, and_iff_right hf, and_iff_right hg]⟩

/-- **Equimeasurable invariance of real-valued $N$-function Luxemburg norms.** -/
theorem equimeasurableENorm_luxemburgNorm_eq {Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ)
    {f : α → E₁} {μ : Measure α} {g : β → E₂} {ν : Measure β}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν)
    (heq : EquimeasurableENorm f μ g ν) :
    luxemburgNorm Ψ f μ = luxemburgNorm Ψ g ν := by
  rw [luxemburgNorm_def, luxemburgNorm_def,
    (equimeasurableENorm_eLuxemburgNorm_eq hΨ.isYoungFunction hf hg heq).1]

end EquimeasurableOrlicz

section SchwarzNormIsometries

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Isometric preservation of `L^p` norms under Schwarz symmetrization.** -/
theorem schwarzRearrangement_preserves_lp [NormedAddCommGroup F]
    {f : E → F} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hf : MemLp f p μ) :
    MemLp (realSchwarzRearrangement μ f) p μ ∧
      eLpNorm (realSchwarzRearrangement μ f) p μ = eLpNorm f p μ ∧
      lpNorm (realSchwarzRearrangement μ f) p μ = lpNorm f p μ := by
  have heq := (equimeasurableENorm_realSchwarzRearrangement μ hf.aestronglyMeasurable
    (exists_meas_lt_top_of_memLp μ hp0 hf)).2
  have hm : AEStronglyMeasurable (realSchwarzRearrangement μ f) μ :=
    (measurable_realSchwarzRearrangement μ f).aestronglyMeasurable
  have he : eLpNorm (realSchwarzRearrangement μ f) p μ = eLpNorm f p μ :=
    heq.eLpNorm_eq hm hf.aestronglyMeasurable p
  exact ⟨(heq.memLp_iff hm hf.aestronglyMeasurable).2 hf, he,
    by rw [← toReal_eLpNorm, ← toReal_eLpNorm, he]⟩

/-- **Isometric preservation of extended-norm Lorentz functionals under Schwarz symmetrization**
for all `p, q : ℝ≥0∞` (with no measurability or finiteness hypotheses). -/
theorem schwarzRearrangement_preserves_lorentz [ENorm F] (f : E → F) (p q : ℝ≥0∞) :
    eLorentzNorm (enormSchwarzRearrangement μ f) p q μ = eLorentzNorm f p q μ ∧
      eMaximalLorentzNorm (enormSchwarzRearrangement μ f) p q μ =
        eMaximalLorentzNorm f p q μ :=
  let heq := equimeasurableENorm_enormSchwarzRearrangement μ f
  ⟨heq.eLorentzNorm_eq p q, heq.eMaximalLorentzNorm_eq p q⟩

/-- **Isometric preservation of real-valued Lorentz functionals and `MemLorentz`** under
`realSchwarzRearrangement` (`p ≠ 0`, `q ≠ 0`, `p = ∞ → q = ∞`). -/
theorem realSchwarzRearrangement_preserves_lorentz [SeminormedAddCommGroup F]
    {f : E → F} {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hpq : p = ∞ → q = ∞)
    (hf : MemLorentz f p q μ) :
    MemLorentz (realSchwarzRearrangement μ f) p q μ ∧
      eLorentzNorm (realSchwarzRearrangement μ f) p q μ = eLorentzNorm f p q μ ∧
      eMaximalLorentzNorm (realSchwarzRearrangement μ f) p q μ =
        eMaximalLorentzNorm f p q μ := by
  obtain ⟨hf_meas, _⟩ := memLorentz_iff.1 hf
  have heq := (equimeasurableENorm_realSchwarzRearrangement μ hf_meas
    (exists_meas_lt_top_of_memLorentz μ hp0 hq0 hpq hf)).2
  have hm : AEStronglyMeasurable (realSchwarzRearrangement μ f) μ :=
    (measurable_realSchwarzRearrangement μ f).aestronglyMeasurable
  exact ⟨(heq.memLorentz_iff hm hf_meas).2 hf, heq.eLorentzNorm_eq p q,
    heq.eMaximalLorentzNorm_eq p q⟩

/-- Banach-space **Schwarz symmetrization map** `Lorentz F p q μ → Lorentz ℝ p q μ`
(`1 < p ≤ ∞`, `1 ≤ q ≤ ∞`, `p = ∞ → q = ∞`). -/
def lorentzSchwarzSymmetrize [NormedAddCommGroup F]
    {p q : ℝ≥0∞} [Fact (1 < p)] [Fact (1 ≤ q)] (hpq : p = ∞ → q = ∞)
    (u : Lorentz F p q μ) : Lorentz ℝ p q μ :=
  have hp0 : p ≠ 0 := (zero_lt_one.trans (Fact.out : 1 < p)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  (realSchwarzRearrangement_preserves_lorentz μ hp0 hq0 hpq (Lorentz.memLorentz u)).1.toLorentz
    (realSchwarzRearrangement μ (u : E → F))

/-- Almost-everywhere representative of `lorentzSchwarzSymmetrize`. -/
theorem coeFn_lorentzSchwarzSymmetrize [NormedAddCommGroup F]
    {p q : ℝ≥0∞} [Fact (1 < p)] [Fact (1 ≤ q)] (hpq : p = ∞ → q = ∞)
    (u : Lorentz F p q μ) :
    ⇑(lorentzSchwarzSymmetrize μ hpq u) =ᵐ[μ] realSchwarzRearrangement μ (u : E → F) := by
  unfold lorentzSchwarzSymmetrize
  exact MemLorentz.coeFn_toLorentz _

/-- **Exact Calderón Banach-norm isometry of `lorentzSchwarzSymmetrize`.** -/
@[simp]
theorem norm_lorentzSchwarzSymmetrize [NormedAddCommGroup F]
    {p q : ℝ≥0∞} [Fact (1 < p)] [Fact (1 ≤ q)] (hpq : p = ∞ → q = ∞)
    (u : Lorentz F p q μ) :
    ‖lorentzSchwarzSymmetrize μ hpq u‖ = ‖u‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans (Fact.out : 1 < p)).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  rw [lorentzSchwarzSymmetrize, Lorentz.norm_toLorentz, Lorentz.norm_def,
    (realSchwarzRearrangement_preserves_lorentz μ hp0 hq0 hpq (Lorentz.memLorentz u)).2.2]

/-- **Isometric preservation of Orlicz modulars, Luxemburg norms, and `MemOrlicz`** under
`realSchwarzRearrangement` on `(E, μ)`. -/
theorem schwarzRearrangement_preserves_orlicz [SeminormedAddCommGroup F]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {f : E → F} (hf : MemOrlicz Φ f μ) :
    MemOrlicz Φ (realSchwarzRearrangement μ f) μ ∧
      orliczModular Φ (realSchwarzRearrangement μ f) μ = orliczModular Φ f μ ∧
      eLuxemburgNorm Φ (realSchwarzRearrangement μ f) μ = eLuxemburgNorm Φ f μ := by
  obtain ⟨hf_meas, _⟩ := memOrlicz_iff.1 hf
  have heq := (equimeasurableENorm_realSchwarzRearrangement μ hf_meas
    (exists_meas_lt_top_of_memOrlicz μ hΦ hf)).2
  have hm : AEStronglyMeasurable (realSchwarzRearrangement μ f) μ :=
    (measurable_realSchwarzRearrangement μ f).aestronglyMeasurable
  have horl := equimeasurableENorm_eLuxemburgNorm_eq hΦ hm hf_meas heq
  exact ⟨horl.2.2 hf, equimeasurableENorm_orliczModular_eq hΦ hm hf_meas heq, horl.1⟩

/-- Banach-space **Schwarz symmetrization map** `OrliczSpace F Ψ μ → OrliczSpace ℝ Ψ μ` for any
$N$-function `Ψ : ℝ → ℝ`. -/
def orliczSpaceSchwarzSymmetrize [NormedAddCommGroup F]
    (Ψ : ℝ → ℝ) [hΨ : Fact (IsNFunction Ψ)]
    (u : OrliczSpace F Ψ μ) : OrliczSpace ℝ Ψ μ :=
  (schwarzRearrangement_preserves_orlicz μ hΨ.out.isYoungFunction
    (OrliczSpace.memOrlicz u)).1.toOrliczSpace (realSchwarzRearrangement μ (u : E → F))

/-- Almost-everywhere representative of `orliczSpaceSchwarzSymmetrize`. -/
theorem coeFn_orliczSpaceSchwarzSymmetrize [NormedAddCommGroup F]
    (Ψ : ℝ → ℝ) [hΨ : Fact (IsNFunction Ψ)]
    (u : OrliczSpace F Ψ μ) :
    ⇑(orliczSpaceSchwarzSymmetrize μ Ψ u) =ᵐ[μ] realSchwarzRearrangement μ (u : E → F) := by
  unfold orliczSpaceSchwarzSymmetrize
  exact OrliczSpace.coeFn_toOrliczSpace _

/-- **Exact Luxemburg Banach-norm isometry of `orliczSpaceSchwarzSymmetrize`.** -/
@[simp]
theorem norm_orliczSpaceSchwarzSymmetrize [NormedAddCommGroup F]
    (Ψ : ℝ → ℝ) [hΨ : Fact (IsNFunction Ψ)]
    (u : OrliczSpace F Ψ μ) :
    ‖orliczSpaceSchwarzSymmetrize μ Ψ u‖ = ‖u‖ := by
  rw [orliczSpaceSchwarzSymmetrize, OrliczSpace.norm_toOrliczSpace, OrliczSpace.norm_def,
    luxemburgNorm_def, luxemburgNorm_def,
    (schwarzRearrangement_preserves_orlicz μ hΨ.out.isYoungFunction
      (OrliczSpace.memOrlicz u)).2.2]

end SchwarzNormIsometries

/-! ### Section 3: Crowe–Zweibel–Rosenbloom `L^p` Contraction (`1 ≤ p ≤ ∞`) -/

section LpContraction

private lemma enorm_toReal_sub_eq_edist {a b : ℝ≥0∞} (ha : a < ∞) (hb : b < ∞) :
    ‖a.toReal - b.toReal‖ₑ = edist a b := by
  lift a to ℝ≥0 using ha.ne
  lift b to ℝ≥0 using hb.ne
  rw [ENNReal.coe_toReal, ENNReal.coe_toReal, Real.eNorm_eq_ofReal_abs, ← NNReal.dist_eq,
    ← edist_dist, ENNReal.edist_coe]

private lemma aestronglyMeasurable_edist_enorm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {u v : α → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    AEStronglyMeasurable (fun x ↦ edist (u x) (v x)) μ := by
  simp_rw [ENNReal.edist_eq_max]
  exact ((hu.sub hv).max (hv.sub hu)).aestronglyMeasurable

private lemma memLp_posPart {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} {p : ℝ≥0∞} (hu : MemLp u p μ) :
    MemLp (fun y ↦ max (u y) 0) p μ :=
  hu.of_le (hu.aestronglyMeasurable.sup aestronglyMeasurable_const)
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Crowe–Zweibel–Rosenbloom `L^p` contraction for vector-valued norm-Schwarz symmetrization**
(`1 ≤ p ≤ ∞`). For any `f, g : E → F` in `MemLp · p μ`,
`‖realSchwarzRearrangement μ f - realSchwarzRearrangement μ g‖_{L^p(μ)} ≤ ‖f - g‖_{L^p(μ)}`. -/
theorem schwarzRearrangement_nonexpansive_lp [NormedAddCommGroup F]
    {f g : E → F} {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p μ) (hg : MemLp g p μ) :
    eLpNorm (realSchwarzRearrangement μ f - realSchwarzRearrangement μ g) p μ ≤
        eLpNorm (f - g) p μ ∧
      lpNorm (realSchwarzRearrangement μ f - realSchwarzRearrangement μ g) p μ ≤
        lpNorm (f - g) p μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  -- Step 1: Identify `‖f^♯_ℝ - g^♯_ℝ‖ₑ` a.e. with `edist ((‖f ·‖ₑ)^♯) ((‖g ·‖ₑ)^♯)`.
  have hae_f := ae_enormSchwarzRearrangement_lt_top μ hf.aestronglyMeasurable
    (exists_meas_lt_top_of_memLp μ hp0 hf)
  have hae_g := ae_enormSchwarzRearrangement_lt_top μ hg.aestronglyMeasurable
    (exists_meas_lt_top_of_memLp μ hp0 hg)
  have hae_edist :
      (fun x ↦ ‖(realSchwarzRearrangement μ f - realSchwarzRearrangement μ g) x‖ₑ) =ᵐ[μ]
        fun x ↦ edist (TauCeti.schwarzRearrangement μ (‖f ·‖ₑ) x)
          (TauCeti.schwarzRearrangement μ (‖g ·‖ₑ) x) := by
    filter_upwards [hae_f, hae_g] with x hfx hgx
    rw [enormSchwarzRearrangement_apply] at hfx hgx
    simp only [Pi.sub_apply, realSchwarzRearrangement_apply]
    exact enorm_toReal_sub_eq_edist hfx hgx
  have hm_diff :
      AEStronglyMeasurable (realSchwarzRearrangement μ f - realSchwarzRearrangement μ g) μ :=
    ((measurable_realSchwarzRearrangement μ f).sub
      (measurable_realSchwarzRearrangement μ g)).aestronglyMeasurable
  have hm_edist := aestronglyMeasurable_edist_enorm μ
    (TauCeti.measurable_schwarzRearrangement μ (‖f ·‖ₑ)).aemeasurable
    (TauCeti.measurable_schwarzRearrangement μ (‖g ·‖ₑ)).aemeasurable
  have h1 : eLpNorm (realSchwarzRearrangement μ f - realSchwarzRearrangement μ g) p μ =
      eLpNorm (fun x ↦ edist (TauCeti.schwarzRearrangement μ (‖f ·‖ₑ) x)
        (TauCeti.schwarzRearrangement μ (‖g ·‖ₑ) x)) p μ :=
    (EquimeasurableENorm.of_ae_eq_enorm
      (hae_edist.trans (Eventually.of_forall fun _ ↦ by simp))).eLpNorm_eq
      hm_diff hm_edist p
  -- Step 2: Apply extended-real `L^p` edist contraction of `TauCeti.schwarzRearrangement`.
  have h2 := TauCeti.eLpNorm_edist_schwarzRearrangement_le μ
    hf.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm hp
  -- Step 3: Bound `edist ‖f‖ₑ ‖g‖ₑ` pointwise by `‖f - g‖ₑ` via the reverse triangle inequality.
  have hm_src_edist := aestronglyMeasurable_edist_enorm μ
    hf.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm
  have h3 : eLpNorm (fun x ↦ edist (‖f x‖ₑ) (‖g x‖ₑ)) p μ ≤ eLpNorm (f - g) p μ := by
    refine eLpNorm_mono_eNorm hm_src_edist fun x ↦ ?_
    rw [← enorm_toReal_sub_eq_edist eNorm_lt_top eNorm_lt_top,
      toReal_eNorm, toReal_eNorm, Real.eNorm_eq_ofReal_abs, Pi.sub_apply, ← ofReal_norm]
    simpa using ENNReal.ofReal_le_ofReal (abs_norm_sub_norm_le (f x) (g x))
  have hle := (h1.trans_le h2).trans h3
  refine ⟨hle, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono (hf.sub hg).eLpNorm_ne_top hle

/-- **Crowe–Zweibel–Rosenbloom `L^p` contraction for signed real positive-part Schwarz
symmetrization** (`1 ≤ p ≤ ∞`). -/
theorem posRealSchwarzRearrangement_nonexpansive_lp
    {u v : E → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hu : MemLp u p μ) (hv : MemLp v p μ) :
    eLpNorm (posRealSchwarzRearrangement μ u - posRealSchwarzRearrangement μ v) p μ ≤
        eLpNorm (u - v) p μ ∧
      lpNorm (posRealSchwarzRearrangement μ u - posRealSchwarzRearrangement μ v) p μ ≤
        lpNorm (u - v) p μ := by
  let uPos : E → ℝ := fun y ↦ max (u y) 0
  let vPos : E → ℝ := fun y ↦ max (v y) 0
  have huPos : MemLp uPos p μ := memLp_posPart hu
  have hvPos : MemLp vPos p μ := memLp_posPart hv
  have hpos_eq : ∀ w : E → ℝ,
      posRealSchwarzRearrangement μ w = realSchwarzRearrangement μ (fun y ↦ max (w y) 0) := by
    intro w; ext x
    simp only [posRealSchwarzRearrangement_apply, realSchwarzRearrangement_apply]
    congr 2; ext y
    rw [Real.eNorm_of_nonneg (le_max_right _ _), ENNReal.ofReal_max, ENNReal.ofReal_zero,
      max_eq_left zero_le]
  rw [hpos_eq u, hpos_eq v]
  have hbase := schwarzRearrangement_nonexpansive_lp μ hp huPos hvPos
  have hlip : eLpNorm (uPos - vPos) p μ ≤ eLpNorm (u - v) p μ := by
    refine eLpNorm_mono_eNorm (huPos.aestronglyMeasurable.sub hvPos.aestronglyMeasurable)
      fun x ↦ ?_
    simp only [Pi.sub_apply, uPos, vPos, Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_le]
    rcases abs_cases (u x - v x) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]; constructor <;> simp only [max_def] <;> split_ifs <;> linarith
    · rw [heq]; constructor <;> simp only [max_def] <;> split_ifs <;> linarith
  have hle := hbase.1.trans hlip
  refine ⟨hle, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono (hu.sub hv).eLpNorm_ne_top hle

/-- Banach-space **Schwarz symmetrization operator** `Lp F p μ → Lp ℝ p μ` (`1 ≤ p ≤ ∞`). -/
def lpSchwarzSymmetrize [NormedAddCommGroup F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Lp F p μ) : Lp ℝ p μ :=
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  (schwarzRearrangement_preserves_lp μ hp0 (Lp.memLp u)).1.toLp
    (realSchwarzRearrangement μ (u : E → F))

/-- Almost-everywhere representative of `lpSchwarzSymmetrize`. -/
theorem coeFn_lpSchwarzSymmetrize [NormedAddCommGroup F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Lp F p μ) :
    ⇑(lpSchwarzSymmetrize μ p u) =ᵐ[μ] realSchwarzRearrangement μ (u : E → F) := by
  unfold lpSchwarzSymmetrize
  exact MemLp.coeFn_toLp _

/-- **Isometric norm preservation of `lpSchwarzSymmetrize`.** -/
@[simp]
theorem norm_lpSchwarzSymmetrize [NormedAddCommGroup F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Lp F p μ) :
    ‖lpSchwarzSymmetrize μ p u‖ = ‖u‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rw [lpSchwarzSymmetrize, Lp.norm_toLp, Lp.norm_def, toReal_eLpNorm, toReal_eLpNorm,
    (schwarzRearrangement_preserves_lp μ hp0 (Lp.memLp u)).2.2]

/-- **Metric distance nonexpansiveness of `lpSchwarzSymmetrize` on `Lp F p μ`.** -/
theorem dist_lpSchwarzSymmetrize_le [NormedAddCommGroup F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u v : Lp F p μ) :
    dist (lpSchwarzSymmetrize μ p u) (lpSchwarzSymmetrize μ p v) ≤ dist u v := by
  rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
  have hcoe_sub :
      ⇑(lpSchwarzSymmetrize μ p u - lpSchwarzSymmetrize μ p v) =ᵐ[μ]
        realSchwarzRearrangement μ (u : E → F) - realSchwarzRearrangement μ (v : E → F) :=
    (Lp.coeFn_sub _ _).trans
      ((coeFn_lpSchwarzSymmetrize μ p u).sub (coeFn_lpSchwarzSymmetrize μ p v))
  rw [eLpNorm_congr_ae hcoe_sub, eLpNorm_congr_ae (Lp.coeFn_sub u v),
    toReal_eLpNorm, toReal_eLpNorm]
  exact (schwarzRearrangement_nonexpansive_lp μ (Fact.out : 1 ≤ p)
    (Lp.memLp u) (Lp.memLp v)).2

/-- `lpSchwarzSymmetrize μ p` is `1`-Lipschitz (`LipschitzWith 1`) on `Lp F p μ`. -/
theorem lipschitzWith_one_lpSchwarzSymmetrize [NormedAddCommGroup F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LipschitzWith 1 (lpSchwarzSymmetrize (μ := μ) (F := F) p) :=
  LipschitzWith.mk_one (dist_lpSchwarzSymmetrize_le μ p)

end LpContraction

/-! ### Section 4: BV Perimeter & Coarea Total Variation Reduction Bridge -/

section BVPolyaSzegoBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- **Joint superlevel perimeter reduction and exact superlevel volume preservation** for
`TauCeti.schwarzRearrangement` on Euclidean/inner-product space `E`. -/
theorem schwarzRearrangement_perimeter_and_measure_bridge
    {f : E → ℝ≥0∞} {t : ℝ≥0∞} (hs : NullMeasurableSet {x | t < f x} volume) :
    TauCeti.perimeter volume ⊤ {x | t < TauCeti.schwarzRearrangement volume f x} ≤
        TauCeti.perimeter volume ⊤ {x | t < f x} ∧
      volume {x | t < TauCeti.schwarzRearrangement volume f x} = volume {x | t < f x} :=
  ⟨hs.perimeter_setOf_lt_schwarzRearrangement_le,
    TauCeti.addHaar_setOf_lt_schwarzRearrangement volume f t⟩

/-- **Unified BV Pólya–Szegő, `L¹`, Lorentz `L^{p,q}`, and Orlicz `L^Φ` bridge.** For any
whole-space BV function `u : E → ℝ` (`TauCeti.MemBV volume ⊤ u`), its norm-Schwarz symmetrization
`realSchwarzRearrangement volume u` remains in `TauCeti.MemBV volume ⊤`, has no greater total
variation `TauCeti.totalVariationOn volume ⊤`, and simultaneously preserves `L¹`, Lorentz
`L^{p,q}`, and Orlicz `L^Φ` seminorms isometrically. -/
theorem schwarzRearrangement_bv_lorentz_orlicz_bridge
    {u : E → ℝ} (hu : TauCeti.MemBV volume ⊤ u) :
    TauCeti.MemBV volume ⊤ (realSchwarzRearrangement volume u) ∧
      TauCeti.totalVariationOn volume ⊤ (realSchwarzRearrangement volume u) ≤
        TauCeti.totalVariationOn volume ⊤ u ∧
      eLpNorm (realSchwarzRearrangement volume u) 1 volume = eLpNorm u 1 volume ∧
      (∀ p q : ℝ≥0∞,
        eLorentzNorm (realSchwarzRearrangement volume u) p q volume =
          eLorentzNorm u p q volume) ∧
      (∀ Φ : ℝ≥0 → ℝ≥0∞, IsYoungFunction Φ →
        eLuxemburgNorm Φ (realSchwarzRearrangement volume u) volume =
          eLuxemburgNorm Φ u volume) := by
  have hint : Integrable u volume := by simpa using hu.integrableOn
  have hmemLp1 : MemLp u 1 volume := memLp_one_iff_integrable.2 hint
  have hfun_eq : realSchwarzRearrangement volume u =
      fun x ↦ (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal ‖u y‖) x).toReal := by
    ext x
    rw [realSchwarzRearrangement_apply]
    congr 2
    ext y
    rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
  have heq : EquimeasurableENorm (realSchwarzRearrangement volume u) volume u volume :=
    (equimeasurableENorm_realSchwarzRearrangement volume hint.aestronglyMeasurable
      (exists_meas_lt_top_of_memLp volume one_ne_zero hmemLp1)).2
  have hm : AEStronglyMeasurable (realSchwarzRearrangement volume u) volume :=
    (measurable_realSchwarzRearrangement volume u).aestronglyMeasurable
  refine ⟨hfun_eq ▸ hu.toReal_schwarzRearrangement_norm,
    hfun_eq ▸ TauCeti.totalVariationOn_toReal_schwarzRearrangement_norm_le hint,
    (schwarzRearrangement_preserves_lp volume one_ne_zero hmemLp1).2.1,
    fun p q ↦ heq.eLorentzNorm_eq p q,
    fun Φ hΦ ↦ (equimeasurableENorm_eLuxemburgNorm_eq hΦ hm hint.aestronglyMeasurable heq).1⟩

/-- **Isoperimetric symmetrized-ball bridge.** For any Lebesgue-measurable subset `Ω : Set E`, its
centered symmetrized ball `symmetrizedBall volume Ω` has equal volume and perimeter at most that
of `Ω`. -/
theorem symmetrizedBall_isoperimetric_bridge
    {Ω : Set E} (hΩ : NullMeasurableSet Ω volume) :
    volume (symmetrizedBall volume Ω) = volume Ω ∧
      TauCeti.perimeter volume ⊤ (symmetrizedBall volume Ω) ≤ TauCeti.perimeter volume ⊤ Ω := by
  refine ⟨measure_symmetrizedBall volume Ω, ?_⟩
  let f : E → ℝ≥0∞ := Ω.indicator fun _ ↦ 1
  have hset_src : {x : E | (0 : ℝ≥0∞) < f x} = Ω := by
    ext x; by_cases hx : x ∈ Ω <;> simp [f, hx]
  have hset_dst : {x : E | (0 : ℝ≥0∞) < TauCeti.schwarzRearrangement volume f x} =
      symmetrizedBall volume Ω := by
    ext x
    rw [mem_ofPred_eq, TauCeti.lt_schwarzRearrangement_iff, hset_src, mem_symmetrizedBall_iff]
  have hs_meas : NullMeasurableSet {x : E | (0 : ℝ≥0∞) < f x} volume := hset_src ▸ hΩ
  simpa only [hset_src, hset_dst] using hs_meas.perimeter_setOf_lt_schwarzRearrangement_le

end BVPolyaSzegoBridge

/-! ### Section 5: Non-Vacuity and Strict Contraction Witness -/

section Witnesses

-- Strict `L²` contraction witness on `(ℝ, volume)`: the disjoint unit-interval indicators
-- `1_{(0, 1)}` and `1_{(2, 3)}` on `ℝ` have identical Schwarz symmetrizations and positive `L²`
-- norm `1`, so `lpNorm (f* - g*) 2 volume = 0 < √2 = lpNorm (f - g) 2 volume`.
example :
    ∃ f g : ℝ → ℝ,
      MemLp f 2 volume ∧ MemLp g 2 volume ∧
        lpNorm (realSchwarzRearrangement volume f) 2 volume = 1 ∧
        lpNorm (realSchwarzRearrangement volume f -
          realSchwarzRearrangement volume g) 2 volume = 0 ∧
        0 < lpNorm (f - g) 2 volume ∧
        lpNorm (realSchwarzRearrangement volume f - realSchwarzRearrangement volume g) 2 volume <
          lpNorm (f - g) 2 volume := by
  let A : Set ℝ := Ioo (0 : ℝ) 1
  let B : Set ℝ := Ioo (2 : ℝ) 3
  have hAm : NullMeasurableSet A volume := measurableSet_Ioo.nullMeasurableSet
  have hBm : NullMeasurableSet B volume := measurableSet_Ioo.nullMeasurableSet
  let f : ℝ → ℝ := A.indicator fun _ ↦ 1
  let g : ℝ → ℝ := B.indicator fun _ ↦ 1
  have hμA : volume A = 1 := by simp [A, Real.volume_Ioo]
  have hμB : volume B = 1 := by
    rw [Real.volume_Ioo]
    norm_num
  have hf_lp : MemLp f 2 volume :=
    memLp_indicator_const 2 hAm (1 : ℝ) (Or.inr (hμA ▸ ENNReal.one_ne_top))
  have hg_lp : MemLp g 2 volume :=
    memLp_indicator_const 2 hBm (1 : ℝ) (Or.inr (hμB ▸ ENNReal.one_ne_top))
  have hfe : (‖f ·‖ₑ) = A.indicator fun _ ↦ 1 := by
    ext x; by_cases hx : x ∈ A <;> simp [f, hx]
  have hge : (‖g ·‖ₑ) = B.indicator fun _ ↦ 1 := by
    ext x; by_cases hx : x ∈ B <;> simp [g, hx]
  have hrearr_eq : realSchwarzRearrangement volume f = realSchwarzRearrangement volume g := by
    ext x
    simp only [realSchwarzRearrangement_apply, hfe, hge, TauCeti.schwarzRearrangement_indicator,
      hμA, hμB]
  have hf_norm : lpNorm f 2 volume = 1 := by
    rw [← toReal_eLpNorm,
      eLpNorm_indicator_const hAm (c := (1 : ℝ)) two_ne_zero ENNReal.ofNat_ne_top, hμA]
    simp
  have hf_symm_norm : lpNorm (realSchwarzRearrangement volume f) 2 volume = 1 :=
    (schwarzRearrangement_preserves_lp volume two_ne_zero hf_lp).2.2.trans hf_norm
  have hdiff_symm :
      lpNorm (realSchwarzRearrangement volume f -
        realSchwarzRearrangement volume g) 2 volume = 0 := by
    rw [hrearr_eq, sub_self, lpNorm_zero]
  have hle_diff : eLpNorm f 2 volume ≤ eLpNorm (f - g) 2 volume :=
    eLpNorm_mono_eNorm hf_lp.aestronglyMeasurable fun x ↦ by
      by_cases hx : x ∈ A
      · have hxB : x ∉ B := fun hxB ↦ by linarith [hx.2, hxB.1]
        simp [f, g, hx, hxB]
      · simp [f, hx]
  have hdiff_pos : 0 < lpNorm (f - g) 2 volume := by
    have hle_real : lpNorm f 2 volume ≤ lpNorm (f - g) 2 volume := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono (hf_lp.sub hg_lp).eLpNorm_ne_top hle_diff
    linarith [hf_norm]
  exact ⟨f, g, hf_lp, hg_lp, hf_symm_norm, hdiff_symm, hdiff_pos, hdiff_symm ▸ hdiff_pos⟩

end Witnesses

end PaperLib.MeasureTheory.RearrangementInterop

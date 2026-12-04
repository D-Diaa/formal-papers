/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoWsp

/-!
# Screened and Homogeneous Fractional Sobolev Spaces

This module defines local `L^p` spaces `Sobolev.MemLpLoc`, homogeneous fractional Sobolev spaces
`Sobolev.MemHomWsp`, close-screened fractional Sobolev energies, seminorms, and spaces
(`Sobolev.closeScreenedEnergy`, `Sobolev.closeScreenedSeminorm`, `Sobolev.MemCloseScreenedWsp`),
and far-screened fractional Sobolev energies, seminorms, and spaces (`Sobolev.farScreenedEnergy`,
`Sobolev.farScreenedSeminorm`, `Sobolev.MemFarScreenedWsp`) on finite-dimensional real inner
product spaces `E`, together with their `ContinuousOn`/`LocallyIntegrableOn` bridges,
vector-space closure, Minkowski triangle inequalities, and comparisons with
`TauCeti.gagliardoEnergy`.

## Main declarations

* `Sobolev.MemLpLoc`, `Sobolev.MemHomWsp`: local `L^p` membership and homogeneous fractional
  Sobolev space `\dot{W}^{s,p}(\Omega)` with `ContinuousOn`, `LocallyIntegrableOn`, and
  vector-space APIs.
* `Sobolev.closeScreenedEnergy`, `Sobolev.closeScreenedSeminorm`, `Sobolev.MemCloseScreenedWsp`:
  close-screened (`B(x, \eta(x))`) fractional Sobolev energy, seminorm, algebraic closure,
  Minkowski triangle inequality, and `gagliardoEnergy` comparison.
* `Sobolev.farScreenedEnergy`, `Sobolev.farScreenedSeminorm`, `Sobolev.MemFarScreenedWsp`:
  far-screened (`U \setminus B(x, \eta(x))`) fractional Sobolev energy, seminorm, algebraic
  closure, Minkowski triangle inequality, and `gagliardoEnergy` comparison.
-/

public section

noncomputable section

namespace Sobolev

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Local `L^p` and homogeneous fractional Sobolev spaces -/

section LocalAndHomogeneous

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Local `L^p` membership on `Ω`: `u` is `volume.restrict Ω`-a.e. strongly measurable and lies in
`L^p` on every compact subset `K ⊆ Ω`. -/
def MemLpLoc (p : ℝ≥0∞) (Ω : Set E) (u : E → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict Ω) ∧
    ∀ K ⊆ Ω, IsCompact K → MemLp u p (volume.restrict K)

/-- Unfolding lemma for `Sobolev.MemLpLoc`. -/
theorem memLpLoc_def (p : ℝ≥0∞) (Ω : Set E) (u : E → ℝ) :
    MemLpLoc p Ω u ↔
      AEStronglyMeasurable u (volume.restrict Ω) ∧
        ∀ K ⊆ Ω, IsCompact K → MemLp u p (volume.restrict K) :=
  Iff.rfl

/-- Characterization of `Sobolev.MemLpLoc`. -/
@[simp, grind =]
theorem memLpLoc_iff (p : ℝ≥0∞) (Ω : Set E) (u : E → ℝ) :
    MemLpLoc p Ω u ↔
      AEStronglyMeasurable u (volume.restrict Ω) ∧
        ∀ K ⊆ Ω, IsCompact K → MemLp u p (volume.restrict K) :=
  Iff.rfl

/-- Extracting `AEStronglyMeasurable` on `Ω` from `Sobolev.MemLpLoc`. -/
theorem MemLpLoc.aestronglyMeasurable {p : ℝ≥0∞} {Ω : Set E} {u : E → ℝ}
    (hu : MemLpLoc p Ω u) : AEStronglyMeasurable u (volume.restrict Ω) := hu.1

/-- Extracting `AEMeasurable` on `Ω` from `Sobolev.MemLpLoc`. -/
theorem MemLpLoc.aemeasurable {p : ℝ≥0∞} {Ω : Set E} {u : E → ℝ}
    (hu : MemLpLoc p Ω u) : AEMeasurable u (volume.restrict Ω) := hu.1.aemeasurable

/-- Extracting `L^p` membership on a compact subset `K ⊆ Ω` from `Sobolev.MemLpLoc`. -/
theorem MemLpLoc.memLp_of_isCompact {p : ℝ≥0∞} {Ω K : Set E} {u : E → ℝ}
    (hu : MemLpLoc p Ω u) (hK : K ⊆ Ω) (hKc : IsCompact K) :
    MemLp u p (volume.restrict K) := hu.2 K hK hKc

/-- Every `L^p(Ω)` function belongs to `Sobolev.MemLpLoc p Ω`. -/
theorem memLpLoc_of_memLp {p : ℝ≥0∞} {Ω : Set E} {u : E → ℝ}
    (hu : MemLp u p (volume.restrict Ω)) : MemLpLoc p Ω u :=
  ⟨hu.aestronglyMeasurable, fun _ hK _ ↦ hu.mono_measure (Measure.restrict_mono hK le_rfl)⟩

/-- A globally continuous function belongs to `Sobolev.MemLpLoc p Ω` for every `p` and `Ω`. -/
theorem memLpLoc_of_continuous {p : ℝ≥0∞} {Ω : Set E} {u : E → ℝ} (hu : Continuous u) :
    MemLpLoc p Ω u := by
  refine ⟨hu.aestronglyMeasurable, fun K _ hKc ↦ ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hu.continuousOn
  exact MemLp.of_bound (hu.continuousOn.aestronglyMeasurable_of_isCompact hKc hKc.measurableSet) C
    ((ae_restrict_iff' hKc.measurableSet).2 (ae_of_all _ fun x hx ↦ hC x hx))

/-- A function continuous on a null-measurable set `Ω` belongs to `Sobolev.MemLpLoc p Ω` for all
exponents `p : ℝ≥0∞`. -/
theorem memLpLoc_of_continuousOn {p : ℝ≥0∞} {Ω : Set E} (hΩ : NullMeasurableSet Ω volume)
    {u : E → ℝ} (hu : ContinuousOn u Ω) : MemLpLoc p Ω u := by
  refine ⟨?_, fun K hK hKc ↦ ?_⟩
  · rcases hΩ.exists_measurable_subset_ae_eq with ⟨T, hTΩ, hTm, hTae⟩
    rw [← Measure.restrict_congr_set hTae]
    exact (hu.mono hTΩ).aestronglyMeasurable hTm
  · have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hu.mono hK)
    exact MemLp.of_bound
      ((hu.mono hK).aestronglyMeasurable_of_isCompact hKc hKc.measurableSet) C
      ((ae_restrict_iff' hKc.measurableSet).2 (ae_of_all _ fun x hx ↦ hC x hx))

end LocalAndHomogeneous

section LocalAndHomogeneous

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Decreasing the exponent preserves `Sobolev.MemLpLoc`, since compact sets have finite measure. -/
theorem MemLpLoc.mono_exponent {p q : ℝ≥0∞} (hqp : q ≤ p) {Ω : Set E} {u : E → ℝ}
    (hu : MemLpLoc p Ω u) : MemLpLoc q Ω u := by
  refine ⟨hu.1, fun K hK hKc ↦ ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
  exact (hu.2 K hK hKc).mono_exponent hqp

/-- A locally `L^p` function on a locally closed set `Ω` (in particular, any open set) with
`1 ≤ p` is locally integrable on `Ω`. -/
theorem MemLpLoc.locallyIntegrableOn {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E}
    (hΩ : IsLocallyClosed Ω) {u : E → ℝ} (hu : MemLpLoc p Ω u) :
    LocallyIntegrableOn u Ω volume :=
  (locallyIntegrableOn_iff hΩ).2 fun K hK hKc ↦
    memLp_one_iff_integrable.1 ((hu.mono_exponent hp).2 K hK hKc)

/-- On a locally closed set `Ω`, `Sobolev.MemLpLoc 1 Ω` coincides with `LocallyIntegrableOn`. -/
theorem memLpLoc_one_iff_locallyIntegrableOn {Ω : Set E} (hΩ : IsLocallyClosed Ω) (u : E → ℝ) :
    MemLpLoc 1 Ω u ↔ LocallyIntegrableOn u Ω volume :=
  ⟨fun hu ↦ hu.locallyIntegrableOn le_rfl hΩ, fun hu ↦
    ⟨hu.aestronglyMeasurable, fun _ hK hKc ↦
      memLp_one_iff_integrable.2 (hu.integrableOn_compact_subset hK hKc)⟩⟩

/-- The zero function belongs to `Sobolev.MemLpLoc p Ω`. -/
theorem memLpLoc_zero (p : ℝ≥0∞) (Ω : Set E) : MemLpLoc p Ω (0 : E → ℝ) :=
  ⟨aestronglyMeasurable_zero, fun _ _ _ ↦ MemLp.zero⟩

/-- Every constant function belongs to `Sobolev.MemLpLoc p Ω`. -/
theorem memLpLoc_const (p : ℝ≥0∞) (Ω : Set E) (c : ℝ) : MemLpLoc p Ω (fun _ ↦ c) :=
  memLpLoc_of_continuous continuous_const

/-- `Sobolev.MemLpLoc` is closed under negation. -/
theorem MemLpLoc.neg {p : ℝ≥0∞} {Ω : Set E} {u : E → ℝ} (hu : MemLpLoc p Ω u) :
    MemLpLoc p Ω (-u) :=
  ⟨hu.1.neg, fun K hK hKc ↦ (hu.2 K hK hKc).neg⟩

/-- `Sobolev.MemLpLoc` is closed under real scalar multiplication. -/
theorem MemLpLoc.smul {p : ℝ≥0∞} {Ω : Set E} (c : ℝ) {u : E → ℝ} (hu : MemLpLoc p Ω u) :
    MemLpLoc p Ω (c • u) :=
  ⟨hu.1.const_smul c, fun K hK hKc ↦ (hu.2 K hK hKc).const_smul c⟩

/-- `Sobolev.MemLpLoc` is closed under addition. -/
theorem MemLpLoc.add {p : ℝ≥0∞} {Ω : Set E} {u v : E → ℝ}
    (hu : MemLpLoc p Ω u) (hv : MemLpLoc p Ω v) : MemLpLoc p Ω (u + v) :=
  ⟨hu.1.add hv.1, fun K hK hKc ↦ (hu.2 K hK hKc).add (hv.2 K hK hKc)⟩

/-- `Sobolev.MemLpLoc` is closed under subtraction. -/
theorem MemLpLoc.sub {p : ℝ≥0∞} {Ω : Set E} {u v : E → ℝ}
    (hu : MemLpLoc p Ω u) (hv : MemLpLoc p Ω v) : MemLpLoc p Ω (u - v) :=
  ⟨hu.1.sub hv.1, fun K hK hKc ↦ (hu.2 K hK hKc).sub (hv.2 K hK hKc)⟩

/-- `Sobolev.MemLpLoc` is antitone in the domain `Ω`. -/
theorem MemLpLoc.mono {p : ℝ≥0∞} {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂) {u : E → ℝ}
    (hu : MemLpLoc p Ω₂ u) : MemLpLoc p Ω₁ u :=
  ⟨hu.1.mono_measure (Measure.restrict_mono hΩ le_rfl),
    fun K hK hKc ↦ hu.2 K (hK.trans hΩ) hKc⟩

/-- `Sobolev.MemLpLoc` is invariant under `volume.restrict Ω`-a.e. equality. -/
theorem MemLpLoc.congr_ae {p : ℝ≥0∞} {Ω : Set E} {u v : E → ℝ}
    (hu : MemLpLoc p Ω u) (h : u =ᵐ[volume.restrict Ω] v) : MemLpLoc p Ω v :=
  ⟨hu.1.congr h, fun K hK hKc ↦
    (hu.2 K hK hKc).ae_eq (ae_mono (Measure.restrict_mono hK le_rfl) h)⟩

/-- Membership in the homogeneous fractional Sobolev space `\dot{W}^{s,p}(Ω)`:
`u ∈ L^p_{\mathrm{loc}}(Ω)` and `gagliardoEnergy p s Ω u < ∞`. -/
def MemHomWsp (p s : ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  MemLpLoc (ENNReal.ofReal p) Ω u ∧ gagliardoEnergy p s Ω u ≠ ⊤

/-- Unfolding lemma for `Sobolev.MemHomWsp`. -/
theorem memHomWsp_def (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    MemHomWsp p s Ω u ↔ MemLpLoc (ENNReal.ofReal p) Ω u ∧ gagliardoEnergy p s Ω u ≠ ⊤ := Iff.rfl

/-- Characterization of `Sobolev.MemHomWsp`. -/
@[simp, grind =]
theorem memHomWsp_iff (p s : ℝ) (Ω : Set E) (u : E → ℝ) :
    MemHomWsp p s Ω u ↔ MemLpLoc (ENNReal.ofReal p) Ω u ∧ gagliardoEnergy p s Ω u ≠ ⊤ := Iff.rfl

/-- Every function in `W^{s,p}(Ω)` belongs to `\dot{W}^{s,p}(Ω)`. -/
theorem MemWsp.memHomWsp {p s : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemWsp p s Ω u) :
    MemHomWsp p s Ω u := ⟨memLpLoc_of_memLp hu.memLp, hu.gagliardoEnergy_ne_top⟩

/-- Extracting `Sobolev.MemLpLoc` from `Sobolev.MemHomWsp`. -/
theorem MemHomWsp.memLpLoc {p s : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemHomWsp p s Ω u) :
    MemLpLoc (ENNReal.ofReal p) Ω u := hu.1

/-- Extracting finiteness of the Gagliardo energy from `Sobolev.MemHomWsp`. -/
theorem MemHomWsp.gagliardoEnergy_ne_top {p s : ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : MemHomWsp p s Ω u) : gagliardoEnergy p s Ω u ≠ ⊤ := hu.2

/-- Extracting `AEMeasurable` on `Ω` from `Sobolev.MemHomWsp`. -/
theorem MemHomWsp.aemeasurable {p s : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemHomWsp p s Ω u) :
    AEMeasurable u (volume.restrict Ω) := hu.1.aemeasurable

/-- The zero function belongs to `\dot{W}^{s,p}(Ω)` when `0 < p`. -/
theorem memHomWsp_zero {p : ℝ} (hp : 0 < p) (s : ℝ) (Ω : Set E) : MemHomWsp p s Ω 0 :=
  ⟨memLpLoc_zero _ _, by rw [gagliardoEnergy_zero hp]; exact ENNReal.zero_ne_top⟩

/-- Every constant function belongs to `\dot{W}^{s,p}(Ω)` when `0 < p`, even on unbounded
domains. -/
theorem memHomWsp_const {p : ℝ} (hp : 0 < p) (s : ℝ) (Ω : Set E) (c : ℝ) :
    MemHomWsp p s Ω (fun _ ↦ c) :=
  ⟨memLpLoc_const _ _ _, by rw [gagliardoEnergy_const hp]; exact ENNReal.zero_ne_top⟩

/-- `\dot{W}^{s,p}(Ω)` is closed under negation. -/
theorem MemHomWsp.neg {p s : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemHomWsp p s Ω u) :
    MemHomWsp p s Ω (-u) := ⟨hu.1.neg, by rw [gagliardoEnergy_neg]; exact hu.2⟩

/-- `\dot{W}^{s,p}(Ω)` is closed under real scalar multiplication when `0 ≤ p`. -/
theorem MemHomWsp.smul {p : ℝ} (hp : 0 ≤ p) {s : ℝ} {Ω : Set E} (c : ℝ) {u : E → ℝ}
    (hu : MemHomWsp p s Ω u) : MemHomWsp p s Ω (c • u) :=
  ⟨hu.1.smul c, by
    rw [gagliardoEnergy_smul hp]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp eNorm_lt_top.ne) hu.2⟩

/-- `\dot{W}^{s,p}(Ω)` is closed under addition when `1 ≤ p`. -/
theorem MemHomWsp.add {p : ℝ} (hp : 1 ≤ p) {s : ℝ} {Ω : Set E} {u v : E → ℝ}
    (hu : MemHomWsp p s Ω u) (hv : MemHomWsp p s Ω v) : MemHomWsp p s Ω (u + v) :=
  ⟨hu.1.add hv.1, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp) (by norm_num))
      (ENNReal.add_ne_top.mpr ⟨hu.2, hv.2⟩))
    (gagliardoEnergy_add_le hp s Ω hu.1.aemeasurable)⟩

/-- `\dot{W}^{s,p}(Ω)` is closed under subtraction when `1 ≤ p`. -/
theorem MemHomWsp.sub {p : ℝ} (hp : 1 ≤ p) {s : ℝ} {Ω : Set E} {u v : E → ℝ}
    (hu : MemHomWsp p s Ω u) (hv : MemHomWsp p s Ω v) : MemHomWsp p s Ω (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hp hv.neg

/-- `\dot{W}^{s,p}` membership is antitone in the domain `Ω`. -/
theorem MemHomWsp.mono {p s : ℝ} {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂) {u : E → ℝ}
    (hu : MemHomWsp p s Ω₂ u) : MemHomWsp p s Ω₁ u :=
  ⟨hu.1.mono hΩ, ne_top_of_le_ne_top hu.2 (gagliardoEnergy_mono hΩ u)⟩

/-- `\dot{W}^{s,p}(Ω)` membership is invariant under `volume.restrict Ω`-a.e. equality. -/
theorem MemHomWsp.congr_ae {p s : ℝ} {Ω : Set E} {u v : E → ℝ}
    (hu : MemHomWsp p s Ω u) (h : u =ᵐ[volume.restrict Ω] v) : MemHomWsp p s Ω v :=
  ⟨hu.1.congr_ae h, by rw [← gagliardoEnergy_congr_ae h]; exact hu.2⟩

end LocalAndHomogeneous

/-! ### Shared weighted-kernel helpers for screened spaces -/

section ScreenedHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def kernelEnergy (p α : ℝ) (W : E → E → ℝ≥0∞) (U : Set E) (g : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in U, ∫⁻ y in U, W x y * (‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ α) ∂volume ∂volume

private theorem enorm_add_rpow_le {p : ℝ} (hp : 0 ≤ p) (a b : ℝ) :
    ‖a + b‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
  have htri : ‖a + b‖ₑ ≤ 2 * max ‖a‖ₑ ‖b‖ₑ :=
    (eNorm_add_le a b).trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq
      (two_mul _).symm)
  calc ‖a + b‖ₑ ^ p
      ≤ (2 * max ‖a‖ₑ ‖b‖ₑ) ^ p := ENNReal.rpow_le_rpow htri hp
    _ = (2 : ℝ≥0∞) ^ p * (max ‖a‖ₑ ‖b‖ₑ) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ (2 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
        refine mul_le_mul_right ?_ _
        rcases le_total ‖a‖ₑ ‖b‖ₑ with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

private theorem kernelEnergy_congr_ae {p α : ℝ} {W : E → E → ℝ≥0∞} {U : Set E} {g₁ g₂ : E → ℝ}
    (h : g₁ =ᵐ[volume.restrict U] g₂) :
    kernelEnergy p α W U g₁ = kernelEnergy p α W U g₂ := by
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hx, hy]

private theorem kernelEnergy_smul {p : ℝ} (hp : 0 ≤ p) (α : ℝ) (W : E → E → ℝ≥0∞) (U : Set E)
    (c : ℝ) (g : E → ℝ) :
    kernelEnergy p α W U (c • g) = ‖c‖ₑ ^ p * kernelEnergy p α W U g := by
  have hc : ‖c‖ₑ ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp eNorm_lt_top.ne
  rw [kernelEnergy, kernelEnergy, ← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun x ↦ ?_
  rw [← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun y ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, eNorm_mul,
    ENNReal.mul_rpow_of_nonneg _ _ hp, mul_div_assoc, mul_left_comm]

private theorem kernelEnergy_add_le {p : ℝ} (hp : 1 ≤ p) (α : ℝ) {W : E → E → ℝ≥0∞}
    (hW : Measurable (Function.uncurry W)) (U : Set E) {g₁ g₂ : E → ℝ}
    (hg₁ : AEMeasurable g₁ (volume.restrict U)) :
    kernelEnergy p α W U (g₁ + g₂) ≤
      (2 : ℝ≥0∞) ^ p * (kernelEnergy p α W U g₁ + kernelEnergy p α W U g₂) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hc : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0 (by norm_num)
  have hg₁_eq : g₁ =ᵐ[volume.restrict U] hg₁.mk g₁ := hg₁.ae_eq_mk
  rw [kernelEnergy_congr_ae (hg₁_eq.add EventuallyEq.rfl), kernelEnergy_congr_ae hg₁_eq]
  generalize hg₁' : hg₁.mk g₁ = g₁'
  have hg₁'_m : Measurable g₁' := hg₁' ▸ hg₁.measurable_mk
  have hF_m : Measurable (fun z : E × E ↦
      W z.1 z.2 * (‖g₁' z.1 - g₁' z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ α)) :=
    hW.mul (((((hg₁'_m.comp measurable_fst).sub (hg₁'_m.comp measurable_snd)).eNorm).pow_const
      p).div (((measurable_fst.sub measurable_snd).eNorm).pow_const α))
  have hF_x : ∀ x : E, Measurable (fun y : E ↦
      W x y * (‖g₁' x - g₁' y‖ₑ ^ p / ‖x - y‖ₑ ^ α)) := fun x ↦ hF_m.comp measurable_prodMk_left
  have hF_int : Measurable (fun x : E ↦ ∫⁻ y in U,
      W x y * (‖g₁' x - g₁' y‖ₑ ^ p / ‖x - y‖ₑ ^ α) ∂volume) :=
    hF_m.lintegral_prod_right' (ν := volume.restrict U)
  have hpt : ∀ x y : E,
      W x y * (‖(g₁' + g₂) x - (g₁' + g₂) y‖ₑ ^ p / ‖x - y‖ₑ ^ α) ≤
        (2 : ℝ≥0∞) ^ p * (W x y * (‖g₁' x - g₁' y‖ₑ ^ p / ‖x - y‖ₑ ^ α) +
          W x y * (‖g₂ x - g₂ y‖ₑ ^ p / ‖x - y‖ₑ ^ α)) := fun x y ↦ by
    have hpow : ‖(g₁' + g₂) x - (g₁' + g₂) y‖ₑ ^ p ≤
        (2 : ℝ≥0∞) ^ p * (‖g₁' x - g₁' y‖ₑ ^ p + ‖g₂ x - g₂ y‖ₑ ^ p) := by
      have hsub : (g₁' + g₂) x - (g₁' + g₂) y = (g₁' x - g₁' y) + (g₂ x - g₂ y) := by
        simp only [Pi.add_apply]; ring
      rw [hsub]; exact enorm_add_rpow_le hp0 _ _
    calc W x y * (‖(g₁' + g₂) x - (g₁' + g₂) y‖ₑ ^ p / ‖x - y‖ₑ ^ α)
        ≤ W x y * (((2 : ℝ≥0∞) ^ p * (‖g₁' x - g₁' y‖ₑ ^ p + ‖g₂ x - g₂ y‖ₑ ^ p)) /
            ‖x - y‖ₑ ^ α) := mul_le_mul_right (ENNReal.div_le_div_right hpow _) _
      _ = (2 : ℝ≥0∞) ^ p * (W x y * (‖g₁' x - g₁' y‖ₑ ^ p / ‖x - y‖ₑ ^ α) +
            W x y * (‖g₂ x - g₂ y‖ₑ ^ p / ‖x - y‖ₑ ^ α)) := by
          rw [mul_div_assoc, ENNReal.add_div, mul_add, mul_add, mul_left_comm (W x y),
            mul_left_comm (W x y), ← mul_add]
  rw [kernelEnergy, kernelEnergy, kernelEnergy]
  calc ∫⁻ x in U, ∫⁻ y in U, W x y *
          (‖(g₁' + g₂) x - (g₁' + g₂) y‖ₑ ^ p / ‖x - y‖ₑ ^ α) ∂volume ∂volume
      ≤ ∫⁻ x in U, ∫⁻ y in U, (2 : ℝ≥0∞) ^ p *
          (W x y * (‖g₁' x - g₁' y‖ₑ ^ p / ‖x - y‖ₑ ^ α) +
            W x y * (‖g₂ x - g₂ y‖ₑ ^ p / ‖x - y‖ₑ ^ α)) ∂volume ∂volume :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ hpt x y
    _ = ∫⁻ x in U, (2 : ℝ≥0∞) ^ p *
          ((∫⁻ y in U, W x y * (‖g₁' x - g₁' y‖ₑ ^ p / ‖x - y‖ₑ ^ α) ∂volume) +
           ∫⁻ y in U, W x y * (‖g₂ x - g₂ y‖ₑ ^ p / ‖x - y‖ₑ ^ α) ∂volume) ∂volume := by
        refine lintegral_congr fun x ↦ ?_
        rw [lintegral_const_mul' _ _ hc, lintegral_add_left (hF_x x)]
    _ = (2 : ℝ≥0∞) ^ p *
          ((∫⁻ x in U, ∫⁻ y in U, W x y * (‖g₁' x - g₁' y‖ₑ ^ p / ‖x - y‖ₑ ^ α) ∂volume ∂volume) +
           ∫⁻ x in U, ∫⁻ y in U, W x y * (‖g₂ x - g₂ y‖ₑ ^ p / ‖x - y‖ₑ ^ α) ∂volume ∂volume) := by
        rw [lintegral_const_mul' _ _ hc, lintegral_add_left hF_int]

private theorem kernelSeminorm_smul {p : ℝ} (hp : 0 < p) {E_val : ℝ≥0∞} {c : ℝ}
    (f : ℝ → ℝ≥0∞) (hsmul : f c = ‖c‖ₑ ^ p * E_val) (hzero : f 0 = 0) :
    (f c).toReal ^ (1 / p) = |c| * E_val.toReal ^ (1 / p) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [hzero, ENNReal.toReal_zero, Real.zero_rpow (one_div_pos.mpr hp).ne', abs_zero, zero_mul]
  rw [hsmul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eNorm, Real.norm_eq_abs,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) ENNReal.toReal_nonneg,
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

private theorem lintegral_prod_withDensity_sub_eq {p : ℝ} (hp0 : 0 < p) {U : Set E}
    {w : E × E → ℝ≥0∞} (hw : Measurable w) {g : E → ℝ} (hg : AEMeasurable g (volume.restrict U)) :
    eLpNorm (fun z : E × E ↦ g z.1 - g z.2) (ENNReal.ofReal p)
        (((volume.restrict U).prod (volume.restrict U)).withDensity w) ^ p =
      ∫⁻ x in U, ∫⁻ y in U, w (x, y) * ‖g x - g y‖ₑ ^ p ∂volume ∂volume := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  set μ₀ : Measure (E × E) := (volume.restrict U).prod (volume.restrict U)
  have hg1 : AEStronglyMeasurable (fun z : E × E ↦ g z.1) μ₀ :=
    hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hg2 : AEStronglyMeasurable (fun z : E × E ↦ g z.2) μ₀ :=
    hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hsub_m : AEStronglyMeasurable (fun z : E × E ↦ g z.1 - g z.2) (μ₀.withDensity w) :=
    (hg1.sub hg2).mono_ac (withDensity_absolutelyContinuous μ₀ w)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hsub_m,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hprod_m : AEMeasurable (fun z : E × E ↦ ‖g z.1 - g z.2‖ₑ ^ p) μ₀ :=
    (hg1.sub hg2).eNorm.pow_const p
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable hprod_m]
  exact lintegral_prod _ (hw.aemeasurable.mul hprod_m)

private theorem kernelSeminorm_add_le {p : ℝ} (hp : 1 ≤ p) (α : ℝ) {W : E → E → ℝ≥0∞}
    (hW : Measurable (Function.uncurry W)) (U : Set E) {g₁ g₂ : E → ℝ}
    (hg₁ : AEMeasurable g₁ (volume.restrict U)) (hg₂ : AEMeasurable g₂ (volume.restrict U))
    (h₁ : kernelEnergy p α W U g₁ ≠ ⊤) (h₂ : kernelEnergy p α W U g₂ ≠ ⊤) :
    (kernelEnergy p α W U (g₁ + g₂)).toReal ^ (1 / p) ≤
      (kernelEnergy p α W U g₁).toReal ^ (1 / p) + (kernelEnergy p α W U g₂).toReal ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  let w : E × E → ℝ≥0∞ := fun z ↦ W z.1 z.2 * (‖z.1 - z.2‖ₑ ^ α)⁻¹
  have hw : Measurable w := hW.mul (((measurable_fst.sub measurable_snd).eNorm).pow_const α).inv
  have hrew : ∀ g : E → ℝ, kernelEnergy p α W U g =
      ∫⁻ x in U, ∫⁻ y in U, w (x, y) * ‖g x - g y‖ₑ ^ p ∂volume ∂volume := fun g ↦ by
    refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    simp only [w, div_eq_mul_inv]; ring
  set μ₀ : Measure (E × E) := (volume.restrict U).prod (volume.restrict U)
  set μ : Measure (E × E) := μ₀.withDensity w
  have hm_fn : ∀ {h : E → ℝ}, AEMeasurable h (volume.restrict U) →
      AEStronglyMeasurable (fun z : E × E ↦ h z.1 - h z.2) μ := fun hh ↦
    ((hh.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hh.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).mono_ac (withDensity_absolutelyContinuous μ₀ w)
  have hadd_eq : (fun z : E × E ↦ (g₁ + g₂) z.1 - (g₁ + g₂) z.2) =
      (fun z : E × E ↦ g₁ z.1 - g₁ z.2) + (fun z : E × E ↦ g₂ z.1 - g₂ z.2) := by
    ext z; simp only [Pi.add_apply]; ring
  have hle : eLpNorm ((fun z : E × E ↦ g₁ z.1 - g₁ z.2) + fun z : E × E ↦ g₂ z.1 - g₂ z.2)
      (ENNReal.ofReal p) μ ≤
      eLpNorm (fun z : E × E ↦ g₁ z.1 - g₁ z.2) (ENNReal.ofReal p) μ +
        eLpNorm (fun z : E × E ↦ g₂ z.1 - g₂ z.2) (ENNReal.ofReal p) μ :=
    eLpNorm_add_le hp_one
  rw [← hadd_eq] at hle
  have hpow : ∀ {h : E → ℝ}, AEMeasurable h (volume.restrict U) →
      (eLpNorm (fun z : E × E ↦ h z.1 - h z.2) (ENNReal.ofReal p) μ).toReal =
        (kernelEnergy p α W U h).toReal ^ (1 / p) := fun {h} hh ↦ by
    rw [hrew h, ← lintegral_prod_withDensity_sub_eq hp0 hw hh, ← ENNReal.toReal_rpow,
      ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hne_top : ∀ {h : E → ℝ}, AEMeasurable h (volume.restrict U) →
      kernelEnergy p α W U h ≠ ⊤ →
      eLpNorm (fun z : E × E ↦ h z.1 - h z.2) (ENNReal.ofReal p) μ ≠ ⊤ := fun {h} hh hfin htop ↦ by
    have heq := lintegral_prod_withDensity_sub_eq hp0 hw hh
    rw [htop, ENNReal.top_rpow_of_pos hp0, ← hrew h] at heq
    exact hfin heq.symm
  have hn₁ := hne_top hg₁ h₁
  have hn₂ := hne_top hg₂ h₂
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hn₁, hn₂⟩) hle
  rwa [ENNReal.toReal_add hn₁ hn₂, hpow (hg₁.add hg₂), hpow hg₁, hpow hg₂] at hreal

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem enorm_sq_mul_div_add_two_div {p σ : ℝ} (hp : 0 < p) (d : ℕ) {x y : E}
    (hxy : x ≠ y) (a : ℝ≥0∞) :
    ‖x - y‖ₑ ^ (2 : ℝ) * (a / ‖x - y‖ₑ ^ ((d : ℝ) + p * (σ + 2 / p))) =
      a / ‖x - y‖ₑ ^ ((d : ℝ) + p * σ) := by
  have hexp : (d : ℝ) + p * (σ + 2 / p) = ((d : ℝ) + p * σ) + 2 := by
    field_simp [hp.ne']; ring
  have hden : ‖x - y‖ₑ ^ ((d : ℝ) + p * (σ + 2 / p)) =
      ‖x - y‖ₑ ^ ((d : ℝ) + p * σ) * ‖x - y‖ₑ ^ (2 : ℝ) := by
    rw [hexp, ENNReal.rpow_add _ _ (eNorm_ne_zero.mpr (sub_ne_zero.mpr hxy)) eNorm_lt_top.ne]
  have hc0 : ‖x - y‖ₑ ^ (2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (eNorm_pos.mpr (sub_ne_zero.mpr hxy)) eNorm_lt_top.ne).ne'
  have hc_top : ‖x - y‖ₑ ^ (2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg zero_le_two eNorm_lt_top.ne
  rw [hden, div_eq_mul_inv, ENNReal.mul_inv (Or.inr hc_top) (Or.inr hc0),
    ← mul_assoc, mul_comm (‖x - y‖ₑ ^ (2 : ℝ)) a, mul_assoc a,
    mul_left_comm (‖x - y‖ₑ ^ (2 : ℝ)), ENNReal.mul_inv_cancel hc0 hc_top, mul_one,
    div_eq_mul_inv]

end ScreenedHelpers

/-! ### Close-screened fractional Sobolev spaces -/

section CloseScreenedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `p`-th power of the close-screened fractional Sobolev seminorm on `U` with screening
radius `η`: `∫_U ∫_{U ∩ B(x, η x)} |g x - g y|^p / ‖x - y‖^{dim E + p * σ} dy dx`. -/
def closeScreenedEnergy (p σ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in U, ∫⁻ y in U ∩ Metric.ball x (η x),
    ‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * σ) ∂volume ∂volume

/-- Unfolding lemma for `Sobolev.closeScreenedEnergy`. -/
theorem closeScreenedEnergy_def (p σ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    closeScreenedEnergy p σ η U g =
      ∫⁻ x in U, ∫⁻ y in U ∩ Metric.ball x (η x),
        ‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * σ) ∂volume ∂volume := by
  rfl

private def closeWeight (η : E → ℝ) (x y : E) : ℝ≥0∞ :=
  if dist y x < η x then 1 else 0

private theorem measurable_closeWeight {η : E → ℝ} (hη : Measurable η) :
    Measurable (Function.uncurry (closeWeight η)) :=
  Measurable.ite
    (measurableSet_lt (continuous_dist.measurable.comp measurable_swap) (hη.comp measurable_fst))
    measurable_const measurable_const

private theorem closeScreenedEnergy_eq_kernelEnergy (p σ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    closeScreenedEnergy p σ η U g =
      kernelEnergy p ((Module.finrank ℝ E : ℝ) + p * σ) (closeWeight η) U g := by
  rw [closeScreenedEnergy_def, kernelEnergy]
  refine lintegral_congr fun x ↦ ?_
  rw [Set.inter_comm, ← Measure.restrict_restrict isOpen_ball.measurableSet,
    ← lintegral_indicator isOpen_ball.measurableSet]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ Metric.ball x (η x)
  · simp [closeWeight, Metric.mem_ball.mp hy]
  · simp [closeWeight, by simpa [Metric.mem_ball] using hy]

/-- Almost-everywhere equal functions on `U` have equal close-screened energy. -/
theorem closeScreenedEnergy_congr_ae {p σ : ℝ} {η : E → ℝ} {U : Set E} {g₁ g₂ : E → ℝ}
    (h : g₁ =ᵐ[volume.restrict U] g₂) :
    closeScreenedEnergy p σ η U g₁ = closeScreenedEnergy p σ η U g₂ := by
  simp_rw [closeScreenedEnergy_eq_kernelEnergy]; exact kernelEnergy_congr_ae h

/-- Constant functions have zero close-screened energy when `0 < p`. -/
@[simp]
theorem closeScreenedEnergy_const {p : ℝ} (hp : 0 < p) (σ : ℝ) (η : E → ℝ) (U : Set E)
    (c : ℝ) : closeScreenedEnergy p σ η U (fun _ ↦ c) = 0 := by
  simp [closeScreenedEnergy_def, ENNReal.zero_rpow_of_pos hp]

/-- The zero function has zero close-screened energy when `0 < p`. -/
@[simp]
theorem closeScreenedEnergy_zero {p : ℝ} (hp : 0 < p) (σ : ℝ) (η : E → ℝ) (U : Set E) :
    closeScreenedEnergy p σ η U 0 = 0 := closeScreenedEnergy_const hp σ η U 0

/-- Negating a function preserves `Sobolev.closeScreenedEnergy`. -/
@[simp]
theorem closeScreenedEnergy_neg (p σ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    closeScreenedEnergy p σ η U (-g) = closeScreenedEnergy p σ η U g := by
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  simp only [Pi.neg_apply, neg_sub_neg, eNorm_sub_rev]

/-- Scalar multiplication scales `Sobolev.closeScreenedEnergy` by `‖c‖ₑ ^ p` when `0 ≤ p`. -/
theorem closeScreenedEnergy_smul {p : ℝ} (hp : 0 ≤ p) (σ : ℝ) (η : E → ℝ) (U : Set E) (c : ℝ)
    (g : E → ℝ) :
    closeScreenedEnergy p σ η U (c • g) = ‖c‖ₑ ^ p * closeScreenedEnergy p σ η U g := by
  simp_rw [closeScreenedEnergy_eq_kernelEnergy]; exact kernelEnergy_smul hp _ _ U c g

/-- Monotonicity of `Sobolev.closeScreenedEnergy` with respect to the domain `U`. -/
theorem closeScreenedEnergy_mono_domain {p σ : ℝ} {η : E → ℝ} {U₁ U₂ : Set E} (hU : U₁ ⊆ U₂)
    (g : E → ℝ) : closeScreenedEnergy p σ η U₁ g ≤ closeScreenedEnergy p σ η U₂ g :=
  (lintegral_mono_set hU).trans
    (lintegral_mono fun x ↦
      lintegral_mono_set (Set.inter_subset_inter_left (Metric.ball x (η x)) hU))

/-- Triangle-type close-screened energy bound for sums when `1 ≤ p`, `η` is measurable, and `g₁`
is `volume.restrict U`-a.e. measurable. -/
theorem closeScreenedEnergy_add_le {p : ℝ} (hp : 1 ≤ p) (σ : ℝ) {η : E → ℝ} (U : Set E)
    (hη : Measurable η) {g₁ g₂ : E → ℝ} (hg₁ : AEMeasurable g₁ (volume.restrict U)) :
    closeScreenedEnergy p σ η U (g₁ + g₂) ≤
      (2 : ℝ≥0∞) ^ p * (closeScreenedEnergy p σ η U g₁ + closeScreenedEnergy p σ η U g₂) := by
  simp_rw [closeScreenedEnergy_eq_kernelEnergy]
  exact kernelEnergy_add_le hp _ (measurable_closeWeight hη) U hg₁

/-- Close-screened energy is bounded above by the unscreened Gagliardo energy. -/
theorem closeScreenedEnergy_le_gagliardoEnergy (p σ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    closeScreenedEnergy p σ η U g ≤ gagliardoEnergy p σ U g := by
  rw [closeScreenedEnergy_def, gagliardoEnergy_def]
  exact lintegral_mono fun _ ↦ lintegral_mono_set Set.inter_subset_left

/-- The real-valued close-screened fractional Sobolev seminorm
`|g|_{\tilde{W}^{\sigma,p}_{\le \eta}(U)} = (closeScreenedEnergy p \sigma \eta U g)^{1/p}`. -/
def closeScreenedSeminorm (p σ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) : ℝ :=
  (closeScreenedEnergy p σ η U g).toReal ^ (1 / p)

/-- Unfolding lemma for `Sobolev.closeScreenedSeminorm`. -/
theorem closeScreenedSeminorm_def (p σ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    closeScreenedSeminorm p σ η U g = (closeScreenedEnergy p σ η U g).toReal ^ (1 / p) := by rfl

/-- Nonnegativity of `Sobolev.closeScreenedSeminorm`. -/
theorem closeScreenedSeminorm_nonneg (p σ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    0 ≤ closeScreenedSeminorm p σ η U g := Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- Almost-everywhere equal functions on `U` have equal close-screened seminorm. -/
theorem closeScreenedSeminorm_congr_ae {p σ : ℝ} {η : E → ℝ} {U : Set E} {g₁ g₂ : E → ℝ}
    (h : g₁ =ᵐ[volume.restrict U] g₂) :
    closeScreenedSeminorm p σ η U g₁ = closeScreenedSeminorm p σ η U g₂ := by
  simp only [closeScreenedSeminorm_def, closeScreenedEnergy_congr_ae h]

/-- Constant functions have zero close-screened seminorm when `0 < p`. -/
@[simp]
theorem closeScreenedSeminorm_const {p : ℝ} (hp : 0 < p) (σ : ℝ) (η : E → ℝ) (U : Set E)
    (c : ℝ) : closeScreenedSeminorm p σ η U (fun _ ↦ c) = 0 := by
  rw [closeScreenedSeminorm_def, closeScreenedEnergy_const hp, ENNReal.toReal_zero,
    Real.zero_rpow (one_div_pos.mpr hp).ne']

/-- The zero function has zero close-screened seminorm when `0 < p`. -/
@[simp]
theorem closeScreenedSeminorm_zero {p : ℝ} (hp : 0 < p) (σ : ℝ) (η : E → ℝ) (U : Set E) :
    closeScreenedSeminorm p σ η U 0 = 0 := closeScreenedSeminorm_const hp σ η U 0

/-- Negating a function preserves `Sobolev.closeScreenedSeminorm`. -/
@[simp]
theorem closeScreenedSeminorm_neg (p σ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    closeScreenedSeminorm p σ η U (-g) = closeScreenedSeminorm p σ η U g := by
  simp only [closeScreenedSeminorm_def, closeScreenedEnergy_neg]

/-- Positive homogeneity of `Sobolev.closeScreenedSeminorm` under scalar multiplication when
`0 < p`. -/
theorem closeScreenedSeminorm_smul {p : ℝ} (hp : 0 < p) (σ : ℝ) (η : E → ℝ) (U : Set E) (c : ℝ)
    (g : E → ℝ) : closeScreenedSeminorm p σ η U (c • g) = |c| * closeScreenedSeminorm p σ η U g :=
  kernelSeminorm_smul hp (fun t ↦ closeScreenedEnergy p σ η U (t • g))
    (closeScreenedEnergy_smul hp.le σ η U c g)
    (by simp only [zero_smul, closeScreenedEnergy_zero hp])

/-- Minkowski triangle inequality for `Sobolev.closeScreenedSeminorm` when `1 ≤ p`, `η` is
measurable, and both functions are a.e. measurable on `U` with finite close-screened energy. -/
theorem closeScreenedSeminorm_add_le {p : ℝ} (hp : 1 ≤ p) (σ : ℝ) {η : E → ℝ} (U : Set E)
    (hη : Measurable η) {g₁ g₂ : E → ℝ} (hg₁ : AEMeasurable g₁ (volume.restrict U))
    (hg₂ : AEMeasurable g₂ (volume.restrict U))
    (h₁ : closeScreenedEnergy p σ η U g₁ ≠ ⊤) (h₂ : closeScreenedEnergy p σ η U g₂ ≠ ⊤) :
    closeScreenedSeminorm p σ η U (g₁ + g₂) ≤
      closeScreenedSeminorm p σ η U g₁ + closeScreenedSeminorm p σ η U g₂ := by
  simp only [closeScreenedSeminorm_def, closeScreenedEnergy_eq_kernelEnergy] at h₁ h₂ ⊢
  exact kernelSeminorm_add_le hp _ (measurable_closeWeight hη) U hg₁ hg₂ h₁ h₂

/-- Membership in the close-screened fractional Sobolev space `\tilde{W}^{\sigma,p}_{\le \eta}(U)`:
`g ∈ L^p_{\mathrm{loc}}(U)` and `closeScreenedEnergy p σ η U g < ∞`. -/
def MemCloseScreenedWsp (p σ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) : Prop :=
  MemLpLoc (ENNReal.ofReal p) U g ∧ closeScreenedEnergy p σ η U g ≠ ⊤

/-- Unfolding lemma for `Sobolev.MemCloseScreenedWsp`. -/
theorem memCloseScreenedWsp_def (p σ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    MemCloseScreenedWsp p σ η U g ↔
      MemLpLoc (ENNReal.ofReal p) U g ∧ closeScreenedEnergy p σ η U g ≠ ⊤ := Iff.rfl

/-- Characterization of `Sobolev.MemCloseScreenedWsp`. -/
@[simp, grind =]
theorem memCloseScreenedWsp_iff (p σ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    MemCloseScreenedWsp p σ η U g ↔
      MemLpLoc (ENNReal.ofReal p) U g ∧ closeScreenedEnergy p σ η U g ≠ ⊤ := Iff.rfl

/-- Extracting `Sobolev.MemLpLoc` from `Sobolev.MemCloseScreenedWsp`. -/
theorem MemCloseScreenedWsp.memLpLoc {p σ : ℝ} {η : E → ℝ} {U : Set E} {g : E → ℝ}
    (hg : MemCloseScreenedWsp p σ η U g) : MemLpLoc (ENNReal.ofReal p) U g := hg.1

/-- Extracting finiteness of the close-screened energy from `Sobolev.MemCloseScreenedWsp`. -/
theorem MemCloseScreenedWsp.closeScreenedEnergy_ne_top {p σ : ℝ} {η : E → ℝ} {U : Set E}
    {g : E → ℝ} (hg : MemCloseScreenedWsp p σ η U g) : closeScreenedEnergy p σ η U g ≠ ⊤ := hg.2

/-- Every function in `\dot{W}^{\sigma,p}(U)` belongs to `\tilde{W}^{\sigma,p}_{\le \eta}(U)`. -/
theorem MemHomWsp.memCloseScreenedWsp {p σ : ℝ} {η : E → ℝ} {U : Set E} {g : E → ℝ}
    (hg : MemHomWsp p σ U g) : MemCloseScreenedWsp p σ η U g :=
  ⟨hg.1, ne_top_of_le_ne_top hg.2 (closeScreenedEnergy_le_gagliardoEnergy p σ η U g)⟩

/-- The zero function belongs to `\tilde{W}^{\sigma,p}_{\le \eta}(U)` when `0 < p`. -/
theorem memCloseScreenedWsp_zero {p : ℝ} (hp : 0 < p) (σ : ℝ) (η : E → ℝ) (U : Set E) :
    MemCloseScreenedWsp p σ η U 0 :=
  ⟨memLpLoc_zero _ _, by rw [closeScreenedEnergy_zero hp]; exact ENNReal.zero_ne_top⟩

/-- Every constant function belongs to `\tilde{W}^{\sigma,p}_{\le \eta}(U)` when `0 < p`. -/
theorem memCloseScreenedWsp_const {p : ℝ} (hp : 0 < p) (σ : ℝ) (η : E → ℝ) (U : Set E) (c : ℝ) :
    MemCloseScreenedWsp p σ η U (fun _ ↦ c) :=
  ⟨memLpLoc_const _ _ _, by rw [closeScreenedEnergy_const hp]; exact ENNReal.zero_ne_top⟩

/-- `\tilde{W}^{\sigma,p}_{\le \eta}(U)` is closed under negation. -/
theorem MemCloseScreenedWsp.neg {p σ : ℝ} {η : E → ℝ} {U : Set E} {g : E → ℝ}
    (hg : MemCloseScreenedWsp p σ η U g) : MemCloseScreenedWsp p σ η U (-g) :=
  ⟨hg.1.neg, by rw [closeScreenedEnergy_neg]; exact hg.2⟩

/-- `\tilde{W}^{\sigma,p}_{\le \eta}(U)` is closed under scalar multiplication when `0 ≤ p`. -/
theorem MemCloseScreenedWsp.smul {p : ℝ} (hp : 0 ≤ p) {σ : ℝ} {η : E → ℝ} {U : Set E} (c : ℝ)
    {g : E → ℝ} (hg : MemCloseScreenedWsp p σ η U g) : MemCloseScreenedWsp p σ η U (c • g) :=
  ⟨hg.1.smul c, by
    rw [closeScreenedEnergy_smul hp]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp eNorm_lt_top.ne) hg.2⟩

/-- `\tilde{W}^{\sigma,p}_{\le \eta}(U)` is closed under addition when `1 ≤ p` and `η` is
measurable. -/
theorem MemCloseScreenedWsp.add {p : ℝ} (hp : 1 ≤ p) {σ : ℝ} {η : E → ℝ} (hη : Measurable η)
    {U : Set E} {g₁ g₂ : E → ℝ} (hg₁ : MemCloseScreenedWsp p σ η U g₁)
    (hg₂ : MemCloseScreenedWsp p σ η U g₂) : MemCloseScreenedWsp p σ η U (g₁ + g₂) :=
  ⟨hg₁.1.add hg₂.1, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp) (by norm_num))
      (ENNReal.add_ne_top.mpr ⟨hg₁.2, hg₂.2⟩))
    (closeScreenedEnergy_add_le hp σ U hη hg₁.1.aemeasurable)⟩

/-- `\tilde{W}^{\sigma,p}_{\le \eta}(U)` is closed under subtraction when `1 ≤ p` and `η` is
measurable. -/
theorem MemCloseScreenedWsp.sub {p : ℝ} (hp : 1 ≤ p) {σ : ℝ} {η : E → ℝ} (hη : Measurable η)
    {U : Set E} {g₁ g₂ : E → ℝ} (hg₁ : MemCloseScreenedWsp p σ η U g₁)
    (hg₂ : MemCloseScreenedWsp p σ η U g₂) : MemCloseScreenedWsp p σ η U (g₁ - g₂) := by
  simpa only [sub_eq_add_neg] using hg₁.add hp hη hg₂.neg

/-- `\tilde{W}^{\sigma,p}_{\le \eta}` membership is antitone in the domain `U`. -/
theorem MemCloseScreenedWsp.mono_domain {p σ : ℝ} {η : E → ℝ} {U₁ U₂ : Set E} (hU : U₁ ⊆ U₂)
    {g : E → ℝ} (hg : MemCloseScreenedWsp p σ η U₂ g) : MemCloseScreenedWsp p σ η U₁ g :=
  ⟨hg.1.mono hU, ne_top_of_le_ne_top hg.2 (closeScreenedEnergy_mono_domain hU g)⟩

/-- `\tilde{W}^{\sigma,p}_{\le \eta}(U)` membership is invariant under `volume.restrict U`-a.e.
equality. -/
theorem MemCloseScreenedWsp.congr_ae {p σ : ℝ} {η : E → ℝ} {U : Set E} {g₁ g₂ : E → ℝ}
    (hg : MemCloseScreenedWsp p σ η U g₁) (h : g₁ =ᵐ[volume.restrict U] g₂) :
    MemCloseScreenedWsp p σ η U g₂ :=
  ⟨hg.1.congr_ae h, by rw [← closeScreenedEnergy_congr_ae h]; exact hg.2⟩

end CloseScreenedSpace

/-! ### Far-screened fractional Sobolev spaces -/

section FarScreenedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `p`-th power of the far-screened fractional Sobolev seminorm on `U` with screening radius
`η`: `∫_U ∫_{U \ B(x, η x)} (η x * η y)_+ * |g x - g y|^p / ‖x - y‖^{dim E + p * τ} dy dx`. -/
def farScreenedEnergy (p τ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in U, ∫⁻ y in U \ Metric.ball x (η x),
    ENNReal.ofReal (η x * η y) *
      (‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * τ)) ∂volume ∂volume

/-- Unfolding lemma for `Sobolev.farScreenedEnergy`. -/
theorem farScreenedEnergy_def (p τ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    farScreenedEnergy p τ η U g =
      ∫⁻ x in U, ∫⁻ y in U \ Metric.ball x (η x),
        ENNReal.ofReal (η x * η y) *
          (‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * τ)) ∂volume ∂volume := by
  rfl

private def farWeight (η : E → ℝ) (x y : E) : ℝ≥0∞ :=
  if η x ≤ dist y x then ENNReal.ofReal (η x * η y) else 0

private theorem measurable_farWeight {η : E → ℝ} (hη : Measurable η) :
    Measurable (Function.uncurry (farWeight η)) :=
  Measurable.ite
    (measurableSet_le (hη.comp measurable_fst) (continuous_dist.measurable.comp measurable_swap))
    ((hη.comp measurable_fst).mul (hη.comp measurable_snd)).ennreal_ofReal measurable_const

private theorem farScreenedEnergy_eq_kernelEnergy (p τ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    farScreenedEnergy p τ η U g =
      kernelEnergy p ((Module.finrank ℝ E : ℝ) + p * τ) (farWeight η) U g := by
  rw [farScreenedEnergy_def, kernelEnergy]
  refine lintegral_congr fun x ↦ ?_
  rw [Set.sdiff_eq_compl_inter, ← Measure.restrict_restrict isOpen_ball.measurableSet.compl,
    ← lintegral_indicator isOpen_ball.measurableSet.compl]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ (Metric.ball x (η x))ᶜ
  · simp [farWeight, by simpa [Metric.mem_ball] using hy]
  · simp [farWeight, by simpa [Metric.mem_ball] using hy]

/-- Almost-everywhere equal functions on `U` have equal far-screened energy. -/
theorem farScreenedEnergy_congr_ae {p τ : ℝ} {η : E → ℝ} {U : Set E} {g₁ g₂ : E → ℝ}
    (h : g₁ =ᵐ[volume.restrict U] g₂) :
    farScreenedEnergy p τ η U g₁ = farScreenedEnergy p τ η U g₂ := by
  simp_rw [farScreenedEnergy_eq_kernelEnergy]; exact kernelEnergy_congr_ae h

/-- Constant functions have zero far-screened energy when `0 < p`. -/
@[simp]
theorem farScreenedEnergy_const {p : ℝ} (hp : 0 < p) (τ : ℝ) (η : E → ℝ) (U : Set E)
    (c : ℝ) : farScreenedEnergy p τ η U (fun _ ↦ c) = 0 := by
  simp [farScreenedEnergy_def, ENNReal.zero_rpow_of_pos hp]

/-- The zero function has zero far-screened energy when `0 < p`. -/
@[simp]
theorem farScreenedEnergy_zero {p : ℝ} (hp : 0 < p) (τ : ℝ) (η : E → ℝ) (U : Set E) :
    farScreenedEnergy p τ η U 0 = 0 := farScreenedEnergy_const hp τ η U 0

/-- Negating a function preserves `Sobolev.farScreenedEnergy`. -/
@[simp]
theorem farScreenedEnergy_neg (p τ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    farScreenedEnergy p τ η U (-g) = farScreenedEnergy p τ η U g := by
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  simp only [Pi.neg_apply, neg_sub_neg, eNorm_sub_rev]

/-- Scalar multiplication scales `Sobolev.farScreenedEnergy` by `‖c‖ₑ ^ p` when `0 ≤ p`. -/
theorem farScreenedEnergy_smul {p : ℝ} (hp : 0 ≤ p) (τ : ℝ) (η : E → ℝ) (U : Set E) (c : ℝ)
    (g : E → ℝ) :
    farScreenedEnergy p τ η U (c • g) = ‖c‖ₑ ^ p * farScreenedEnergy p τ η U g := by
  simp_rw [farScreenedEnergy_eq_kernelEnergy]; exact kernelEnergy_smul hp _ _ U c g

/-- Triangle-type far-screened energy bound for sums when `1 ≤ p`, `η` is measurable, and `g₁`
is `volume.restrict U`-a.e. measurable. -/
theorem farScreenedEnergy_add_le {p : ℝ} (hp : 1 ≤ p) (τ : ℝ) {η : E → ℝ} (U : Set E)
    (hη : Measurable η) {g₁ g₂ : E → ℝ} (hg₁ : AEMeasurable g₁ (volume.restrict U)) :
    farScreenedEnergy p τ η U (g₁ + g₂) ≤
      (2 : ℝ≥0∞) ^ p * (farScreenedEnergy p τ η U g₁ + farScreenedEnergy p τ η U g₂) := by
  simp_rw [farScreenedEnergy_eq_kernelEnergy]
  exact kernelEnergy_add_le hp _ (measurable_farWeight hη) U hg₁

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem farScreened_kernel_pointwise_le {p σ L : ℝ} (hp : 0 < p) (hL : 0 ≤ L) (d : ℕ)
    {η : E → ℝ} {x y : E} (hy_nn : 0 ≤ η y) (hxy_ball : y ∉ Metric.ball x (η x))
    (hlip : |η x - η y| ≤ L * ‖x - y‖) (g : E → ℝ) :
    ENNReal.ofReal (η x * η y) *
        (‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((d : ℝ) + p * (σ + 2 / p))) ≤
      ENNReal.ofReal (1 + L) * (‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((d : ℝ) + p * σ)) := by
  by_cases hxy : x = y
  · subst hxy; simp [ENNReal.zero_rpow_of_pos hp]
  have hηx_le : η x ≤ ‖x - y‖ := by
    have hnot : ¬ dist y x < η x := by simpa [Metric.mem_ball] using hxy_ball
    simpa [dist_eq_norm, norm_sub_rev] using not_lt.mp hnot
  have hηy_le : η y ≤ (1 + L) * ‖x - y‖ := by
    have h1 : η y - η x ≤ L * ‖x - y‖ := (le_abs_self _).trans (by simpa [abs_sub_comm] using hlip)
    linarith
  have hprod : η x * η y ≤ (1 + L) * ‖x - y‖ ^ 2 := by
    calc η x * η y ≤ ‖x - y‖ * ((1 + L) * ‖x - y‖) :=
          mul_le_mul hηx_le hηy_le hy_nn (norm_nonneg _)
      _ = (1 + L) * ‖x - y‖ ^ 2 := by ring
  have hofReal : ENNReal.ofReal (η x * η y) ≤ ENNReal.ofReal (1 + L) * ‖x - y‖ₑ ^ (2 : ℝ) := by
    calc ENNReal.ofReal (η x * η y) ≤ ENNReal.ofReal ((1 + L) * ‖x - y‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal hprod
      _ = ENNReal.ofReal (1 + L) * ‖x - y‖ₑ ^ (2 : ℝ) := by
          rw [ENNReal.ofReal_mul (by linarith), ← Real.rpow_two, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
  calc ENNReal.ofReal (η x * η y) *
        (‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((d : ℝ) + p * (σ + 2 / p)))
      ≤ (ENNReal.ofReal (1 + L) * ‖x - y‖ₑ ^ (2 : ℝ)) *
          (‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((d : ℝ) + p * (σ + 2 / p))) := by gcongr
    _ = ENNReal.ofReal (1 + L) * (‖g x - g y‖ₑ ^ p / ‖x - y‖ₑ ^ ((d : ℝ) + p * σ)) := by
        rw [mul_assoc, enorm_sq_mul_div_add_two_div hp d hxy]

/-- If `η` is nonnegative and `L`-Lipschitz on a null-measurable set `U`, then the far-screened
energy of order `σ + 2 / p` is bounded by `1 + L` times the unscreened Gagliardo energy of order
`σ` (`0 < p`). -/
theorem farScreenedEnergy_add_two_div_le_gagliardoEnergy {p : ℝ} (hp : 0 < p) (σ : ℝ) {L : ℝ}
    (hL : 0 ≤ L) {η : E → ℝ} {U : Set E} (hU : NullMeasurableSet U volume)
    (hη_nn : ∀ x ∈ U, 0 ≤ η x) (hη_lip : ∀ x ∈ U, ∀ y ∈ U, |η x - η y| ≤ L * ‖x - y‖)
    (g : E → ℝ) :
    farScreenedEnergy p (σ + 2 / p) η U g ≤ ENNReal.ofReal (1 + L) * gagliardoEnergy p σ U g := by
  rw [farScreenedEnergy_def, gagliardoEnergy_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem₀ hU] with x hx
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono_ae ?_).trans (lintegral_mono_set Set.sdiff_subset)
  filter_upwards [ae_restrict_mem₀ (hU.diff isOpen_ball.measurableSet.nullMeasurableSet)]
    with y hy
  exact farScreened_kernel_pointwise_le hp hL (Module.finrank ℝ E) (hη_nn y hy.1)
    hy.2 (hη_lip x hx y hy.1) g

/-- Specialization of `Sobolev.farScreenedEnergy_add_two_div_le_gagliardoEnergy` to
`\sigma = s - 1/p` and `\tau = s + 1/p`. -/
theorem farScreenedEnergy_add_inv_le_gagliardoEnergy_sub_inv {p : ℝ} (hp : 0 < p) (s : ℝ)
    {L : ℝ} (hL : 0 ≤ L) {η : E → ℝ} {U : Set E} (hU : NullMeasurableSet U volume)
    (hη_nn : ∀ x ∈ U, 0 ≤ η x) (hη_lip : ∀ x ∈ U, ∀ y ∈ U, |η x - η y| ≤ L * ‖x - y‖)
    (g : E → ℝ) :
    farScreenedEnergy p (s + 1 / p) η U g ≤
      ENNReal.ofReal (1 + L) * gagliardoEnergy p (s - 1 / p) U g := by
  have heq : s - 1 / p + 2 / p = s + 1 / p := by ring
  rw [← heq]
  exact farScreenedEnergy_add_two_div_le_gagliardoEnergy hp (s - 1 / p) hL hU hη_nn hη_lip g

/-- The real-valued far-screened fractional Sobolev seminorm
`|g|_{\tilde{W}^{\tau,p}_{\ge \eta}(U)} = (farScreenedEnergy p \tau \eta U g)^{1/p}`. -/
def farScreenedSeminorm (p τ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) : ℝ :=
  (farScreenedEnergy p τ η U g).toReal ^ (1 / p)

/-- Unfolding lemma for `Sobolev.farScreenedSeminorm`. -/
theorem farScreenedSeminorm_def (p τ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    farScreenedSeminorm p τ η U g = (farScreenedEnergy p τ η U g).toReal ^ (1 / p) := by rfl

/-- Nonnegativity of `Sobolev.farScreenedSeminorm`. -/
theorem farScreenedSeminorm_nonneg (p τ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    0 ≤ farScreenedSeminorm p τ η U g := Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- Almost-everywhere equal functions on `U` have equal far-screened seminorm. -/
theorem farScreenedSeminorm_congr_ae {p τ : ℝ} {η : E → ℝ} {U : Set E} {g₁ g₂ : E → ℝ}
    (h : g₁ =ᵐ[volume.restrict U] g₂) :
    farScreenedSeminorm p τ η U g₁ = farScreenedSeminorm p τ η U g₂ := by
  simp only [farScreenedSeminorm_def, farScreenedEnergy_congr_ae h]

/-- Constant functions have zero far-screened seminorm when `0 < p`. -/
@[simp]
theorem farScreenedSeminorm_const {p : ℝ} (hp : 0 < p) (τ : ℝ) (η : E → ℝ) (U : Set E)
    (c : ℝ) : farScreenedSeminorm p τ η U (fun _ ↦ c) = 0 := by
  rw [farScreenedSeminorm_def, farScreenedEnergy_const hp, ENNReal.toReal_zero,
    Real.zero_rpow (one_div_pos.mpr hp).ne']

/-- The zero function has zero far-screened seminorm when `0 < p`. -/
@[simp]
theorem farScreenedSeminorm_zero {p : ℝ} (hp : 0 < p) (τ : ℝ) (η : E → ℝ) (U : Set E) :
    farScreenedSeminorm p τ η U 0 = 0 := farScreenedSeminorm_const hp τ η U 0

/-- Negating a function preserves `Sobolev.farScreenedSeminorm`. -/
@[simp]
theorem farScreenedSeminorm_neg (p τ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    farScreenedSeminorm p τ η U (-g) = farScreenedSeminorm p τ η U g := by
  simp only [farScreenedSeminorm_def, farScreenedEnergy_neg]

/-- Positive homogeneity of `Sobolev.farScreenedSeminorm` under scalar multiplication when
`0 < p`. -/
theorem farScreenedSeminorm_smul {p : ℝ} (hp : 0 < p) (τ : ℝ) (η : E → ℝ) (U : Set E) (c : ℝ)
    (g : E → ℝ) : farScreenedSeminorm p τ η U (c • g) = |c| * farScreenedSeminorm p τ η U g :=
  kernelSeminorm_smul hp (fun t ↦ farScreenedEnergy p τ η U (t • g))
    (farScreenedEnergy_smul hp.le τ η U c g)
    (by simp only [zero_smul, farScreenedEnergy_zero hp])

/-- Minkowski triangle inequality for `Sobolev.farScreenedSeminorm` when `1 ≤ p`, `η` is
measurable, and both functions are a.e. measurable on `U` with finite far-screened energy. -/
theorem farScreenedSeminorm_add_le {p : ℝ} (hp : 1 ≤ p) (τ : ℝ) {η : E → ℝ} (U : Set E)
    (hη : Measurable η) {g₁ g₂ : E → ℝ} (hg₁ : AEMeasurable g₁ (volume.restrict U))
    (hg₂ : AEMeasurable g₂ (volume.restrict U))
    (h₁ : farScreenedEnergy p τ η U g₁ ≠ ⊤) (h₂ : farScreenedEnergy p τ η U g₂ ≠ ⊤) :
    farScreenedSeminorm p τ η U (g₁ + g₂) ≤
      farScreenedSeminorm p τ η U g₁ + farScreenedSeminorm p τ η U g₂ := by
  simp only [farScreenedSeminorm_def, farScreenedEnergy_eq_kernelEnergy] at h₁ h₂ ⊢
  exact kernelSeminorm_add_le hp _ (measurable_farWeight hη) U hg₁ hg₂ h₁ h₂

/-- Membership in the far-screened fractional Sobolev space `\tilde{W}^{\tau,p}_{\ge \eta}(U)`:
`g ∈ L^p_{\mathrm{loc}}(U)` and `farScreenedEnergy p τ η U g < ∞`. -/
def MemFarScreenedWsp (p τ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) : Prop :=
  MemLpLoc (ENNReal.ofReal p) U g ∧ farScreenedEnergy p τ η U g ≠ ⊤

/-- Unfolding lemma for `Sobolev.MemFarScreenedWsp`. -/
theorem memFarScreenedWsp_def (p τ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    MemFarScreenedWsp p τ η U g ↔
      MemLpLoc (ENNReal.ofReal p) U g ∧ farScreenedEnergy p τ η U g ≠ ⊤ := Iff.rfl

/-- Characterization of `Sobolev.MemFarScreenedWsp`. -/
@[simp, grind =]
theorem memFarScreenedWsp_iff (p τ : ℝ) (η : E → ℝ) (U : Set E) (g : E → ℝ) :
    MemFarScreenedWsp p τ η U g ↔
      MemLpLoc (ENNReal.ofReal p) U g ∧ farScreenedEnergy p τ η U g ≠ ⊤ := Iff.rfl

/-- Extracting `Sobolev.MemLpLoc` from `Sobolev.MemFarScreenedWsp`. -/
theorem MemFarScreenedWsp.memLpLoc {p τ : ℝ} {η : E → ℝ} {U : Set E} {g : E → ℝ}
    (hg : MemFarScreenedWsp p τ η U g) : MemLpLoc (ENNReal.ofReal p) U g := hg.1

/-- Extracting finiteness of the far-screened energy from `Sobolev.MemFarScreenedWsp`. -/
theorem MemFarScreenedWsp.farScreenedEnergy_ne_top {p τ : ℝ} {η : E → ℝ} {U : Set E} {g : E → ℝ}
    (hg : MemFarScreenedWsp p τ η U g) : farScreenedEnergy p τ η U g ≠ ⊤ := hg.2

/-- Every function in `\dot{W}^{\sigma,p}(U)` belongs to
`\tilde{W}^{\sigma+2/p,p}_{\ge \eta}(U)` when `0 < p` and `η` is nonnegative and Lipschitz on
the null-measurable set `U`. -/
theorem MemHomWsp.memFarScreenedWsp_add_two_div {p : ℝ} (hp : 0 < p) {σ L : ℝ} (hL : 0 ≤ L)
    {η : E → ℝ} {U : Set E} (hU : NullMeasurableSet U volume) (hη_nn : ∀ x ∈ U, 0 ≤ η x)
    (hη_lip : ∀ x ∈ U, ∀ y ∈ U, |η x - η y| ≤ L * ‖x - y‖) {g : E → ℝ}
    (hg : MemHomWsp p σ U g) : MemFarScreenedWsp p (σ + 2 / p) η U g :=
  ⟨hg.1, ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.2)
    (farScreenedEnergy_add_two_div_le_gagliardoEnergy hp σ hL hU hη_nn hη_lip g)⟩

/-- The zero function belongs to `\tilde{W}^{\tau,p}_{\ge \eta}(U)` when `0 < p`. -/
theorem memFarScreenedWsp_zero {p : ℝ} (hp : 0 < p) (τ : ℝ) (η : E → ℝ) (U : Set E) :
    MemFarScreenedWsp p τ η U 0 :=
  ⟨memLpLoc_zero _ _, by rw [farScreenedEnergy_zero hp]; exact ENNReal.zero_ne_top⟩

/-- Every constant function belongs to `\tilde{W}^{\tau,p}_{\ge \eta}(U)` when `0 < p`. -/
theorem memFarScreenedWsp_const {p : ℝ} (hp : 0 < p) (τ : ℝ) (η : E → ℝ) (U : Set E) (c : ℝ) :
    MemFarScreenedWsp p τ η U (fun _ ↦ c) :=
  ⟨memLpLoc_const _ _ _, by rw [farScreenedEnergy_const hp]; exact ENNReal.zero_ne_top⟩

/-- `\tilde{W}^{\tau,p}_{\ge \eta}(U)` is closed under negation. -/
theorem MemFarScreenedWsp.neg {p τ : ℝ} {η : E → ℝ} {U : Set E} {g : E → ℝ}
    (hg : MemFarScreenedWsp p τ η U g) : MemFarScreenedWsp p τ η U (-g) :=
  ⟨hg.1.neg, by rw [farScreenedEnergy_neg]; exact hg.2⟩

/-- `\tilde{W}^{\tau,p}_{\ge \eta}(U)` is closed under scalar multiplication when `0 ≤ p`. -/
theorem MemFarScreenedWsp.smul {p : ℝ} (hp : 0 ≤ p) {τ : ℝ} {η : E → ℝ} {U : Set E} (c : ℝ)
    {g : E → ℝ} (hg : MemFarScreenedWsp p τ η U g) : MemFarScreenedWsp p τ η U (c • g) :=
  ⟨hg.1.smul c, by
    rw [farScreenedEnergy_smul hp]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp eNorm_lt_top.ne) hg.2⟩

/-- `\tilde{W}^{\tau,p}_{\ge \eta}(U)` is closed under addition when `1 ≤ p` and `η` is
measurable. -/
theorem MemFarScreenedWsp.add {p : ℝ} (hp : 1 ≤ p) {τ : ℝ} {η : E → ℝ} (hη : Measurable η)
    {U : Set E} {g₁ g₂ : E → ℝ} (hg₁ : MemFarScreenedWsp p τ η U g₁)
    (hg₂ : MemFarScreenedWsp p τ η U g₂) : MemFarScreenedWsp p τ η U (g₁ + g₂) :=
  ⟨hg₁.1.add hg₂.1, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hp) (by norm_num))
      (ENNReal.add_ne_top.mpr ⟨hg₁.2, hg₂.2⟩))
    (farScreenedEnergy_add_le hp τ U hη hg₁.1.aemeasurable)⟩

/-- `\tilde{W}^{\tau,p}_{\ge \eta}(U)` is closed under subtraction when `1 ≤ p` and `η` is
measurable. -/
theorem MemFarScreenedWsp.sub {p : ℝ} (hp : 1 ≤ p) {τ : ℝ} {η : E → ℝ} (hη : Measurable η)
    {U : Set E} {g₁ g₂ : E → ℝ} (hg₁ : MemFarScreenedWsp p τ η U g₁)
    (hg₂ : MemFarScreenedWsp p τ η U g₂) : MemFarScreenedWsp p τ η U (g₁ - g₂) := by
  simpa only [sub_eq_add_neg] using hg₁.add hp hη hg₂.neg

/-- `\tilde{W}^{\tau,p}_{\ge \eta}(U)` membership is invariant under `volume.restrict U`-a.e.
equality. -/
theorem MemFarScreenedWsp.congr_ae {p τ : ℝ} {η : E → ℝ} {U : Set E} {g₁ g₂ : E → ℝ}
    (hg : MemFarScreenedWsp p τ η U g₁) (h : g₁ =ᵐ[volume.restrict U] g₂) :
    MemFarScreenedWsp p τ η U g₂ :=
  ⟨hg.1.congr_ae h, by rw [← farScreenedEnergy_congr_ae h]; exact hg.2⟩

end FarScreenedSpace

end Sobolev

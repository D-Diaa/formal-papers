/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoHilbert.Basic
public import PaperLib.Analysis.Sobolev.GagliardoWsp
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import PaperLib.Analysis.Sobolev.FractionalDirichlet
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Fractional Gagliardo--Slobodeckij Seminorms, `W^{s,p}(Ω)` Banach Spaces, and Fractional Poincaré

This module develops the extended and real-valued fractional Gagliardo--Slobodeckij seminorms
`eGagliardoSeminorm`, `gagliardoSeminorm`, the membership predicate `MemWsp`, the weighted product
measure `gagliardoMeasure`, the general Banach space carrier `WspSpace s p Ω`, order nesting
`W^{s₂,p}(Ω) ↪ W^{s₁,p}(Ω)`, fractional Poincaré inequalities on bounded sets, balls, and cubes,
and non-vacuity/sharpness witnesses on finite-dimensional real inner product spaces `E`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace FractionalSobolev

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

/-! ### Section 1: Extended & Real Gagliardo--Slobodeckij Seminorms and `MemWsp` -/

section Weight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Diagonal-finite Gagliardo interaction weight on `E × E` of order `s` and exponent `p`. -/
def gagliardoWeight (s p : ℝ) (z : E × E) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) + s * p)))

theorem gagliardoWeight_def (s p : ℝ) (z : E × E) :
    gagliardoWeight s p z =
      ENNReal.ofReal (‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) + s * p))) := by rfl

theorem gagliardoWeight_lt_top (s p : ℝ) (z : E × E) : gagliardoWeight s p z < ⊤ :=
  ENNReal.ofReal_lt_top

theorem gagliardoWeight_two_eq (s : ℝ) (z : E × E) :
    gagliardoWeight s 2 z = MeasureTheory.gagliardoWeight s z := by
  rw [gagliardoWeight_def, MeasureTheory.gagliardoWeight_def, mul_comm s 2]

private theorem enorm_sub_rpow_div_eq_mul_gagliardoWeight (s : ℝ) {p : ℝ} (hp : 0 < p)
    (u : E → ℝ) (x y : E) :
    ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + s * p) =
      gagliardoWeight s p (x, y) * ‖u x - u y‖ₑ ^ p := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [ENNReal.zero_rpow_of_pos hp]
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [div_eq_mul_inv, mul_comm, gagliardoWeight_def, Real.rpow_neg hpos.le,
      ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hpos _), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_pos hpos]

end Weight

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Extended `ℝ≥0∞`-valued Gagliardo--Slobodeckij seminorm of order `s` and exponent `p` on `Ω`. -/
def eGagliardoSeminorm (s p : ℝ) (Ω : Set E) (u : E → ℝ) : ℝ≥0∞ :=
  (∫⁻ x in Ω, ∫⁻ y in Ω,
    ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + s * p) ∂volume ∂volume) ^ (1 / p)

theorem eGagliardoSeminorm_def (s p : ℝ) (Ω : Set E) (u : E → ℝ) :
    eGagliardoSeminorm s p Ω u = (∫⁻ x in Ω, ∫⁻ y in Ω,
      ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + s * p)
        ∂volume ∂volume) ^ (1 / p) := by rfl

/-- Bridge expressing `eGagliardoSeminorm s p Ω u` as `TauCeti.gagliardoEnergy p s Ω u ^ (1/p)`. -/
theorem eGagliardoSeminorm_eq_gagliardoEnergy_rpow (s p : ℝ) (Ω : Set E) (u : E → ℝ) :
    eGagliardoSeminorm s p Ω u = TauCeti.gagliardoEnergy p s Ω u ^ (1 / p) := by
  rw [eGagliardoSeminorm_def, TauCeti.gagliardoEnergy_def, mul_comm s p]

theorem eGagliardoSeminorm_rpow_eq_gagliardoEnergy (s : ℝ) {p : ℝ} (hp : p ≠ 0) (Ω : Set E)
    (u : E → ℝ) : eGagliardoSeminorm s p Ω u ^ p = TauCeti.gagliardoEnergy p s Ω u := by
  rw [eGagliardoSeminorm_eq_gagliardoEnergy_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hp,
    ENNReal.rpow_one]

theorem eGagliardoSeminorm_ne_top_iff_gagliardoEnergy_ne_top (s : ℝ) {p : ℝ} (hp : 0 < p)
    (Ω : Set E) (u : E → ℝ) :
    eGagliardoSeminorm s p Ω u ≠ ⊤ ↔ TauCeti.gagliardoEnergy p s Ω u ≠ ⊤ := by
  rw [eGagliardoSeminorm_eq_gagliardoEnergy_rpow]
  have hinv : 0 < 1 / p := one_div_pos.mpr hp
  exact ⟨fun h htop ↦ h (by rw [htop, ENNReal.top_rpow_of_pos hinv]),
    fun h ↦ ENNReal.rpow_ne_top_of_nonneg hinv.le h⟩

/-- Real-valued Gagliardo--Slobodeckij seminorm `[u]_{W^{s,p}(Ω)}`. -/
def gagliardoSeminorm (s p : ℝ) (Ω : Set E) (u : E → ℝ) : ℝ := (eGagliardoSeminorm s p Ω u).toReal

theorem gagliardoSeminorm_def (s p : ℝ) (Ω : Set E) (u : E → ℝ) :
    gagliardoSeminorm s p Ω u = (eGagliardoSeminorm s p Ω u).toReal := by rfl

/-- Bridge identifying `FractionalSobolev.gagliardoSeminorm` with `TauCeti.gagliardoSeminorm`. -/
theorem gagliardoSeminorm_eq_tauCeti (s p : ℝ) (Ω : Set E) (u : E → ℝ) :
    gagliardoSeminorm s p Ω u = TauCeti.gagliardoSeminorm p s Ω u := by
  rw [gagliardoSeminorm_def, eGagliardoSeminorm_eq_gagliardoEnergy_rpow, ← ENNReal.toReal_rpow,
    TauCeti.gagliardoSeminorm_def]

/-- Membership predicate for `W^{s,p}(Ω)`: `u ∈ L^p(Ω)` and `eGagliardoSeminorm s p Ω u ≠ ⊤`. -/
def MemWsp (s p : ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ eGagliardoSeminorm s p Ω u ≠ ⊤

theorem memWsp_def (s p : ℝ) (Ω : Set E) (u : E → ℝ) :
    MemWsp s p Ω u =
      (MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ eGagliardoSeminorm s p Ω u ≠ ⊤) := by rfl

@[simp, grind =] theorem memWsp_iff (s p : ℝ) (Ω : Set E) (u : E → ℝ) :
    MemWsp s p Ω u ↔
      MemLp u (ENNReal.ofReal p) (volume.restrict Ω) ∧ eGagliardoSeminorm s p Ω u ≠ ⊤ := Iff.rfl

/-- Bridge identifying `FractionalSobolev.MemWsp s p Ω u` with `TauCeti.MemWsp p s Ω u`. -/
theorem memWsp_iff_tauCeti (s : ℝ) {p : ℝ} (hp : 0 < p) (Ω : Set E) (u : E → ℝ) :
    MemWsp s p Ω u ↔ TauCeti.MemWsp p s Ω u := by
  rw [memWsp_iff, TauCeti.memWsp_iff, eGagliardoSeminorm_ne_top_iff_gagliardoEnergy_ne_top s hp]

theorem eGagliardoSeminorm_congr_ae {s p : ℝ} {Ω : Set E} {u v : E → ℝ}
    (h : u =ᵐ[volume.restrict Ω] v) : eGagliardoSeminorm s p Ω u = eGagliardoSeminorm s p Ω v := by
  simp only [eGagliardoSeminorm_eq_gagliardoEnergy_rpow, TauCeti.gagliardoEnergy_congr_ae h]

@[simp] theorem eGagliardoSeminorm_const (s : ℝ) {p : ℝ} (hp : 0 < p) (Ω : Set E) (c : ℝ) :
    eGagliardoSeminorm s p Ω (fun _ ↦ c) = 0 := by
  rw [eGagliardoSeminorm_eq_gagliardoEnergy_rpow, TauCeti.gagliardoEnergy_const hp,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]

@[simp] theorem eGagliardoSeminorm_zero (s : ℝ) {p : ℝ} (hp : 0 < p) (Ω : Set E) :
    eGagliardoSeminorm s p Ω 0 = 0 := eGagliardoSeminorm_const s hp Ω 0

@[simp] theorem eGagliardoSeminorm_neg (s p : ℝ) (Ω : Set E) (u : E → ℝ) :
    eGagliardoSeminorm s p Ω (-u) = eGagliardoSeminorm s p Ω u := by
  simp only [eGagliardoSeminorm_eq_gagliardoEnergy_rpow, TauCeti.gagliardoEnergy_neg]

theorem eGagliardoSeminorm_smul (s : ℝ) {p : ℝ} (hp : 0 < p) (Ω : Set E) (c : ℝ) (u : E → ℝ) :
    eGagliardoSeminorm s p Ω (c • u) = ‖c‖ₑ * eGagliardoSeminorm s p Ω u := by
  rw [eGagliardoSeminorm_eq_gagliardoEnergy_rpow, TauCeti.gagliardoEnergy_smul hp.le,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one, eGagliardoSeminorm_eq_gagliardoEnergy_rpow]

theorem eGagliardoSeminorm_mono (s : ℝ) {p : ℝ} (hp : 0 < p) {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂)
    (u : E → ℝ) : eGagliardoSeminorm s p Ω₁ u ≤ eGagliardoSeminorm s p Ω₂ u := by
  rw [eGagliardoSeminorm_eq_gagliardoEnergy_rpow, eGagliardoSeminorm_eq_gagliardoEnergy_rpow]
  exact ENNReal.rpow_le_rpow (TauCeti.gagliardoEnergy_mono hΩ u) (one_div_pos.mpr hp).le

theorem gagliardoSeminorm_nonneg (s p : ℝ) (Ω : Set E) (u : E → ℝ) :
    0 ≤ gagliardoSeminorm s p Ω u := ENNReal.toReal_nonneg

theorem gagliardoSeminorm_congr_ae {s p : ℝ} {Ω : Set E} {u v : E → ℝ}
    (h : u =ᵐ[volume.restrict Ω] v) : gagliardoSeminorm s p Ω u = gagliardoSeminorm s p Ω v := by
  simp only [gagliardoSeminorm_def, eGagliardoSeminorm_congr_ae h]

@[simp] theorem gagliardoSeminorm_const (s : ℝ) {p : ℝ} (hp : 0 < p) (Ω : Set E) (c : ℝ) :
    gagliardoSeminorm s p Ω (fun _ ↦ c) = 0 := by simp [gagliardoSeminorm_def, hp]

@[simp] theorem gagliardoSeminorm_zero (s : ℝ) {p : ℝ} (hp : 0 < p) (Ω : Set E) :
    gagliardoSeminorm s p Ω 0 = 0 := gagliardoSeminorm_const s hp Ω 0

@[simp] theorem gagliardoSeminorm_neg (s p : ℝ) (Ω : Set E) (u : E → ℝ) :
    gagliardoSeminorm s p Ω (-u) = gagliardoSeminorm s p Ω u := by simp [gagliardoSeminorm_def]

theorem gagliardoSeminorm_smul (s : ℝ) {p : ℝ} (hp : 0 < p) (Ω : Set E) (c : ℝ) (u : E → ℝ) :
    gagliardoSeminorm s p Ω (c • u) = |c| * gagliardoSeminorm s p Ω u := by
  rw [gagliardoSeminorm_eq_tauCeti, gagliardoSeminorm_eq_tauCeti]
  exact TauCeti.gagliardoSeminorm_smul hp s Ω c u

theorem gagliardoSeminorm_mono (s : ℝ) {p : ℝ} (hp : 0 < p) {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂)
    {u : E → ℝ} (hu : eGagliardoSeminorm s p Ω₂ u ≠ ⊤) :
    gagliardoSeminorm s p Ω₁ u ≤ gagliardoSeminorm s p Ω₂ u :=
  ENNReal.toReal_mono hu (eGagliardoSeminorm_mono s hp hΩ u)

theorem MemWsp.memLp {s p : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemWsp s p Ω u) :
    MemLp u (ENNReal.ofReal p) (volume.restrict Ω) := hu.1

theorem MemWsp.eGagliardoSeminorm_ne_top {s p : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemWsp s p Ω u) :
    eGagliardoSeminorm s p Ω u ≠ ⊤ := hu.2

theorem memWsp_zero (s : ℝ) {p : ℝ} (hp : 0 < p) (Ω : Set E) : MemWsp s p Ω 0 :=
  (memWsp_iff_tauCeti s hp Ω 0).mpr (TauCeti.memWsp_zero hp s Ω)

theorem memWsp_const_of_measure_lt_top (s : ℝ) {p : ℝ} (hp : 0 < p) {Ω : Set E}
    (hΩ : (volume : Measure E) Ω < ⊤) (c : ℝ) : MemWsp s p Ω (fun _ ↦ c) :=
  (memWsp_iff_tauCeti s hp Ω _).mpr (TauCeti.memWsp_const_of_measure_lt_top hp s hΩ c)

theorem MemWsp.neg {s p : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemWsp s p Ω u) :
    MemWsp s p Ω (-u) := ⟨hu.1.neg, by simpa using hu.2⟩

theorem MemWsp.smul {s p : ℝ} (hp : 0 < p) {Ω : Set E} (c : ℝ) {u : E → ℝ}
    (hu : MemWsp s p Ω u) : MemWsp s p Ω (c • u) :=
  (memWsp_iff_tauCeti s hp Ω _).mpr (((memWsp_iff_tauCeti s hp Ω _).mp hu).smul hp.le c)

theorem MemWsp.mono {s p : ℝ} (hp : 0 < p) {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂) {u : E → ℝ}
    (hu : MemWsp s p Ω₂ u) : MemWsp s p Ω₁ u :=
  (memWsp_iff_tauCeti s hp Ω₁ _).mpr (((memWsp_iff_tauCeti s hp Ω₂ _).mp hu).mono hΩ)

theorem MemWsp.congr_ae {s p : ℝ} {Ω : Set E} {u v : E → ℝ} (hu : MemWsp s p Ω u)
    (h : u =ᵐ[volume.restrict Ω] v) : MemWsp s p Ω v :=
  ⟨hu.1.ae_eq h, by rw [← eGagliardoSeminorm_congr_ae h]; exact hu.2⟩

/-! ### Section 2: Weighted Product Measure & Sharp Minkowski Triangle Inequality -/

theorem measurable_gagliardoWeight (s p : ℝ) :
    Measurable (gagliardoWeight s p : E × E → ℝ≥0∞) := by
  rw [show (gagliardoWeight s p : E × E → ℝ≥0∞) =
    fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ (-((Module.finrank ℝ E : ℝ) + s * p))) from
    funext (gagliardoWeight_def s p)]
  fun_prop

/-- Symmetric Gagliardo weighted product measure on `E × E`. -/
def gagliardoMeasure (s p : ℝ) (Ω : Set E) : Measure (E × E) :=
  ((volume.restrict Ω).prod (volume.restrict Ω)).withDensity (gagliardoWeight s p)

theorem gagliardoMeasure_def (s p : ℝ) (Ω : Set E) :
    gagliardoMeasure s p Ω =
      ((volume.restrict Ω).prod (volume.restrict Ω)).withDensity (gagliardoWeight s p) := by rfl

theorem gagliardoMeasure_absolutelyContinuous (s p : ℝ) (Ω : Set E) :
    gagliardoMeasure s p Ω ≪ (volume.restrict Ω).prod (volume.restrict Ω) :=
  withDensity_absolutelyContinuous _ _

theorem ae_gagliardoMeasure_of_ae_restrict {s p : ℝ} {Ω : Set E} {P : E → Prop}
    (hP : ∀ᵐ x ∂volume.restrict Ω, P x) : ∀ᵐ z ∂gagliardoMeasure s p Ω, P z.1 ∧ P z.2 :=
  gagliardoMeasure_absolutelyContinuous s p Ω
    ((Measure.quasiMeasurePreserving_fst.ae hP).and (Measure.quasiMeasurePreserving_snd.ae hP))

theorem gagliardoMeasure_two_eq (s : ℝ) (Ω : Set E) :
    gagliardoMeasure s 2 Ω = MeasureTheory.gagliardoProdMeasure s Ω := by
  rw [gagliardoMeasure_def, MeasureTheory.gagliardoProdMeasure_def]
  congr 1; exact funext (gagliardoWeight_two_eq s)

/-- The `p`-th power difference integral against `gagliardoMeasure` equals `gagliardoEnergy`. -/
theorem lintegral_enorm_sub_rpow_gagliardoMeasure {s p : ℝ} (hp : 0 < p) {Ω : Set E} {u : E → ℝ}
    (hu : AEMeasurable u (volume.restrict Ω)) :
    ∫⁻ z : E × E, ‖u z.1 - u z.2‖ₑ ^ p ∂gagliardoMeasure s p Ω =
      TauCeti.gagliardoEnergy p s Ω u := by
  have hu_eq : u =ᵐ[volume.restrict Ω] hu.mk u := hu.ae_eq_mk
  rw [show (∫⁻ z : E × E, ‖u z.1 - u z.2‖ₑ ^ p ∂gagliardoMeasure s p Ω) =
      ∫⁻ z : E × E, ‖hu.mk u z.1 - hu.mk u z.2‖ₑ ^ p ∂gagliardoMeasure s p Ω from
        lintegral_congr_ae ((ae_gagliardoMeasure_of_ae_restrict hu_eq).mono fun z h ↦ by
          dsimp only; rw [h.1, h.2]), TauCeti.gagliardoEnergy_congr_ae hu_eq]
  generalize hu' : hu.mk u = u'
  have hu'_m : Measurable u' := hu' ▸ hu.measurable_mk
  have hg_m : Measurable (fun z : E × E ↦ ‖u' z.1 - u' z.2‖ₑ ^ p) :=
    (((hu'_m.comp measurable_fst).sub (hu'_m.comp measurable_snd)).eNorm).pow_const p
  rw [gagliardoMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_gagliardoWeight s p).aemeasurable
      hg_m.aemeasurable,
    lintegral_prod _ ((measurable_gagliardoWeight s p).mul hg_m).aemeasurable,
    TauCeti.gagliardoEnergy_def]
  exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by
    rw [Pi.mul_apply, mul_comm p s, enorm_sub_rpow_div_eq_mul_gagliardoWeight s hp u' x y]

private theorem aestronglyMeasurable_diff_gagliardoMeasure {s p : ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : AEMeasurable u (volume.restrict Ω)) :
    AEStronglyMeasurable (fun z : E × E ↦ u z.1 - u z.2) (gagliardoMeasure s p Ω) :=
  (((hu.measurable_mk.comp measurable_fst).sub
    (hu.measurable_mk.comp measurable_snd)).aestronglyMeasurable).congr
    ((ae_gagliardoMeasure_of_ae_restrict hu.ae_eq_mk).mono fun z h ↦ by
      dsimp only [Function.comp_apply, Pi.sub_apply]; rw [h.1, h.2])

/-- Identification of `eGagliardoSeminorm s p Ω u` with the `L^p` seminorm against
`gagliardoMeasure s p Ω` for `0 < p` and `AEMeasurable u`. -/
theorem eGagliardoSeminorm_eq_eLpNorm {s p : ℝ} (hp : 0 < p) {Ω : Set E} {u : E → ℝ}
    (hu : AEMeasurable u (volume.restrict Ω)) :
    eGagliardoSeminorm s p Ω u =
      eLpNorm (fun z : E × E ↦ u z.1 - u z.2) (ENNReal.ofReal p) (gagliardoMeasure s p Ω) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      (aestronglyMeasurable_diff_gagliardoMeasure hu),
    ENNReal.toReal_ofReal hp.le, lintegral_enorm_sub_rpow_gagliardoMeasure hp hu,
    eGagliardoSeminorm_eq_gagliardoEnergy_rpow]

/-- Sharp Minkowski triangle inequality for `eGagliardoSeminorm` (`1 ≤ p`). -/
theorem eGagliardoSeminorm_add_le {s p : ℝ} (hp : 1 ≤ p) {Ω : Set E} {u v : E → ℝ}
    (hu : AEMeasurable u (volume.restrict Ω)) (hv : AEMeasurable v (volume.restrict Ω)) :
    eGagliardoSeminorm s p Ω (u + v) ≤
      eGagliardoSeminorm s p Ω u + eGagliardoSeminorm s p Ω v := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [eGagliardoSeminorm_eq_eLpNorm hp0 (hu.add hv),
    eGagliardoSeminorm_eq_eLpNorm hp0 hu, eGagliardoSeminorm_eq_eLpNorm hp0 hv,
    show (fun z : E × E ↦ (u + v) z.1 - (u + v) z.2) =
      (fun z : E × E ↦ u z.1 - u z.2) + (fun z : E × E ↦ v z.1 - v z.2) from
      funext fun z ↦ by simp only [Pi.add_apply]; ring]
  exact eLpNorm_add_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp)

/-- Sharp Minkowski triangle inequality for `gagliardoSeminorm` when both seminorms are finite. -/
theorem gagliardoSeminorm_add_le {s p : ℝ} (hp : 1 ≤ p) {Ω : Set E} {u v : E → ℝ}
    (hu : AEMeasurable u (volume.restrict Ω)) (hv : AEMeasurable v (volume.restrict Ω))
    (hu_fin : eGagliardoSeminorm s p Ω u ≠ ⊤) (hv_fin : eGagliardoSeminorm s p Ω v ≠ ⊤) :
    gagliardoSeminorm s p Ω (u + v) ≤ gagliardoSeminorm s p Ω u + gagliardoSeminorm s p Ω v := by
  rw [gagliardoSeminorm_def, gagliardoSeminorm_def, gagliardoSeminorm_def,
    ← ENNReal.toReal_add hu_fin hv_fin]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu_fin, hv_fin⟩)
    (eGagliardoSeminorm_add_le hp hu hv)

theorem MemWsp.add {s p : ℝ} (hp : 1 ≤ p) {Ω : Set E} {u v : E → ℝ}
    (hu : MemWsp s p Ω u) (hv : MemWsp s p Ω v) : MemWsp s p Ω (u + v) :=
  ⟨hu.1.add hv.1, ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hu.2, hv.2⟩)
    (eGagliardoSeminorm_add_le hp hu.1.aestronglyMeasurable.aemeasurable
      hv.1.aestronglyMeasurable.aemeasurable)⟩

theorem MemWsp.sub {s p : ℝ} (hp : 1 ≤ p) {Ω : Set E} {u v : E → ℝ}
    (hu : MemWsp s p Ω u) (hv : MemWsp s p Ω v) : MemWsp s p Ω (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hp hv.neg

/-! ### Section 3: Translation, Isometry Invariance & Exact Dilation Scaling -/

private theorem measurePreserving_restrict_preimage {e : E ≃ᵐ E}
    (hmp : MeasurePreserving e (volume : Measure E) volume) (Ω : Set E) :
    MeasurePreserving e (volume.restrict (e ⁻¹' Ω)) (volume.restrict Ω) :=
  ⟨e.measurable, Measure.ext fun s hs ↦ by
    rw [Measure.map_apply e.measurable hs, Measure.restrict_apply (e.measurable hs),
      Measure.restrict_apply hs, ← Set.preimage_inter,
      hmp.measure_preimage_emb e.measurableEmbedding]⟩

private theorem eGagliardoSeminorm_comp_measurePreserving_isometry {e : E ≃ᵐ E}
    (hmp : MeasurePreserving e (volume : Measure E) volume)
    (hdist : ∀ x y : E, ‖e x - e y‖ₑ = ‖x - y‖ₑ) (s p : ℝ) (Ω : Set E) (u : E → ℝ) :
    eGagliardoSeminorm s p (e ⁻¹' Ω) (fun x ↦ u (e x)) = eGagliardoSeminorm s p Ω u := by
  have hmpΩ := measurePreserving_restrict_preimage hmp Ω
  rw [eGagliardoSeminorm_def, eGagliardoSeminorm_def]
  congr 1
  calc ∫⁻ x in e ⁻¹' Ω, ∫⁻ y in e ⁻¹' Ω,
        ‖u (e x) - u (e y)‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + s * p) ∂volume ∂volume
      = ∫⁻ x in e ⁻¹' Ω, ∫⁻ y in Ω,
          ‖u (e x) - u y‖ₑ ^ p / ‖e x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + s * p)
            ∂volume ∂volume :=
        lintegral_congr fun x ↦ (lintegral_congr fun y ↦ by rw [hdist x y]).trans
          (hmpΩ.lintegral_comp_emb e.measurableEmbedding
            (fun y ↦ ‖u (e x) - u y‖ₑ ^ p / ‖e x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + s * p)))
    _ = ∫⁻ x in Ω, ∫⁻ y in Ω,
          ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + s * p) ∂volume ∂volume :=
        hmpΩ.lintegral_comp_emb e.measurableEmbedding
          (fun x ↦ ∫⁻ y in Ω,
            ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + s * p) ∂volume)

/-- Translation invariance of `eGagliardoSeminorm`. -/
theorem eGagliardoSeminorm_comp_add_right (s p : ℝ) (Ω : Set E) (u : E → ℝ) (a : E) :
    eGagliardoSeminorm s p ((· + a) ⁻¹' Ω) (fun x ↦ u (x + a)) = eGagliardoSeminorm s p Ω u :=
  eGagliardoSeminorm_comp_measurePreserving_isometry (e := MeasurableEquiv.addRight a)
    (measurePreserving_add_right volume a) (fun x y ↦ by simp [MeasurableEquiv.addRight]) s p Ω u

theorem eGagliardoSeminorm_univ_comp_add_right (s p : ℝ) (u : E → ℝ) (a : E) :
    eGagliardoSeminorm s p Set.univ (fun x ↦ u (x + a)) = eGagliardoSeminorm s p Set.univ u := by
  simpa using eGagliardoSeminorm_comp_add_right s p Set.univ u a

theorem gagliardoSeminorm_comp_add_right (s p : ℝ) (Ω : Set E) (u : E → ℝ) (a : E) :
    gagliardoSeminorm s p ((· + a) ⁻¹' Ω) (fun x ↦ u (x + a)) = gagliardoSeminorm s p Ω u := by
  simp only [gagliardoSeminorm_def, eGagliardoSeminorm_comp_add_right]

theorem gagliardoSeminorm_univ_comp_add_right (s p : ℝ) (u : E → ℝ) (a : E) :
    gagliardoSeminorm s p Set.univ (fun x ↦ u (x + a)) = gagliardoSeminorm s p Set.univ u := by
  simpa using gagliardoSeminorm_comp_add_right s p Set.univ u a

/-- Orthogonal / linear isometry invariance of `eGagliardoSeminorm`. -/
theorem eGagliardoSeminorm_comp_linearIsometryEquiv (s p : ℝ) (Ω : Set E) (u : E → ℝ)
    (e : E ≃ₗᵢ[ℝ] E) : eGagliardoSeminorm s p (e ⁻¹' Ω) (fun x ↦ u (e x)) =
      eGagliardoSeminorm s p Ω u :=
  eGagliardoSeminorm_comp_measurePreserving_isometry (e := e.toHomeomorph.toMeasurableEquiv)
    e.measurePreserving
    (fun x y ↦ by change ‖e x - e y‖ₑ = ‖x - y‖ₑ; rw [← map_sub, e.eNorm_map]) s p Ω u

theorem eGagliardoSeminorm_univ_comp_linearIsometryEquiv (s p : ℝ) (u : E → ℝ) (e : E ≃ₗᵢ[ℝ] E) :
    eGagliardoSeminorm s p Set.univ (fun x ↦ u (e x)) = eGagliardoSeminorm s p Set.univ u := by
  simpa using eGagliardoSeminorm_comp_linearIsometryEquiv s p Set.univ u e

theorem gagliardoSeminorm_comp_linearIsometryEquiv (s p : ℝ) (Ω : Set E) (u : E → ℝ)
    (e : E ≃ₗᵢ[ℝ] E) : gagliardoSeminorm s p (e ⁻¹' Ω) (fun x ↦ u (e x)) =
      gagliardoSeminorm s p Ω u := by
  simp only [gagliardoSeminorm_def, eGagliardoSeminorm_comp_linearIsometryEquiv]

theorem gagliardoSeminorm_univ_comp_linearIsometryEquiv (s p : ℝ) (u : E → ℝ) (e : E ≃ₗᵢ[ℝ] E) :
    gagliardoSeminorm s p Set.univ (fun x ↦ u (e x)) = gagliardoSeminorm s p Set.univ u := by
  simpa using gagliardoSeminorm_comp_linearIsometryEquiv s p Set.univ u e

/-- General affine isometry invariance of `eGagliardoSeminorm` for any `e : E ≃ᵢ E`. -/
theorem eGagliardoSeminorm_comp_isometryEquiv (s p : ℝ) (Ω : Set E) (u : E → ℝ) (e : E ≃ᵢ E) :
    eGagliardoSeminorm s p (e ⁻¹' Ω) (fun x ↦ u (e x)) = eGagliardoSeminorm s p Ω u := by
  let L : E ≃ₗᵢ[ℝ] E := e.toRealLinearIsometryEquiv
  have he : ∀ x : E, e x = L x + e 0 := fun x ↦ by
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply]; abel
  rw [show e ⁻¹' Ω = L ⁻¹' ((· + e 0) ⁻¹' Ω) from Set.ext fun x ↦ by simp [he x],
    show (fun x ↦ u (e x)) = fun x ↦ (fun y ↦ u (y + e 0)) (L x) from funext fun x ↦ by rw [he x]]
  exact (eGagliardoSeminorm_comp_linearIsometryEquiv s p ((· + e 0) ⁻¹' Ω)
      (fun y ↦ u (y + e 0)) L).trans (eGagliardoSeminorm_comp_add_right s p Ω u (e 0))

theorem eGagliardoSeminorm_univ_comp_isometryEquiv (s p : ℝ) (u : E → ℝ) (e : E ≃ᵢ E) :
    eGagliardoSeminorm s p Set.univ (fun x ↦ u (e x)) = eGagliardoSeminorm s p Set.univ u := by
  simpa using eGagliardoSeminorm_comp_isometryEquiv s p Set.univ u e

theorem gagliardoSeminorm_comp_isometryEquiv (s p : ℝ) (Ω : Set E) (u : E → ℝ) (e : E ≃ᵢ E) :
    gagliardoSeminorm s p (e ⁻¹' Ω) (fun x ↦ u (e x)) = gagliardoSeminorm s p Ω u := by
  simp only [gagliardoSeminorm_def, eGagliardoSeminorm_comp_isometryEquiv]

theorem gagliardoSeminorm_univ_comp_isometryEquiv (s p : ℝ) (u : E → ℝ) (e : E ≃ᵢ E) :
    gagliardoSeminorm s p Set.univ (fun x ↦ u (e x)) = gagliardoSeminorm s p Set.univ u := by
  simpa using gagliardoSeminorm_comp_isometryEquiv s p Set.univ u e

private theorem lintegral_restrict_preimage_smul {r : ℝ} (hr : 0 < r) (Ω : Set E)
    (f : E → ℝ≥0∞) :
    ∫⁻ x in (r • ·) ⁻¹' Ω, f (r • x) ∂volume =
      ENNReal.ofReal (r ^ (-(Module.finrank ℝ E : ℝ))) * ∫⁻ x in Ω, f x ∂volume := by
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero r hr.ne').toMeasurableEquiv
  have hmp : MeasurePreserving e (volume.restrict (e ⁻¹' Ω))
      (ENNReal.ofReal (r ^ (-(Module.finrank ℝ E : ℝ))) • volume.restrict Ω) :=
    ⟨e.measurable, Measure.ext fun t ht ↦ by
      rw [Measure.map_apply e.measurable ht, Measure.restrict_apply (e.measurable ht),
        smul_apply, smul_eq_mul, Measure.restrict_apply ht, ← Set.preimage_inter,
        show e ⁻¹' (t ∩ Ω) = r⁻¹ • (t ∩ Ω) by
          ext x; simp only [Set.mem_preimage, Set.mem_smul_set, e, Homeomorph.toMeasurableEquiv_coe,
            Homeomorph.smulOfNeZero_apply]
          exact ⟨fun hx ↦ ⟨r • x, hx, inv_smul_smul₀ hr.ne' x⟩,
            fun ⟨y, hy, h⟩ ↦ h ▸ by simpa [smul_inv_smul₀ hr.ne'] using hy⟩,
        Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hr.le),
        inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hr.le]⟩
  simpa [e, lintegral_smul_measure] using hmp.lintegral_comp_emb e.measurableEmbedding f

/-- Exact dilation scaling law for `eGagliardoSeminorm` under `x ↦ r • x` (`0 < r`, `0 < p`). -/
theorem eGagliardoSeminorm_comp_smul (s : ℝ) {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (Ω : Set E)
    (u : E → ℝ) :
    eGagliardoSeminorm s p ((r • ·) ⁻¹' Ω) (fun x ↦ u (r • x)) =
      ENNReal.ofReal (r ^ (s - (Module.finrank ℝ E : ℝ) / p)) * eGagliardoSeminorm s p Ω u := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hscale_dist : ∀ x y : E,
      ‖u (r • x) - u (r • y)‖ₑ ^ p / ‖x - y‖ₑ ^ (n + s * p) =
        ENNReal.ofReal (r ^ (n + s * p)) *
          (‖u (r • x) - u (r • y)‖ₑ ^ p / ‖r • x - r • y‖ₑ ^ (n + s * p)) := fun x y ↦ by
    rcases eq_or_ne x y with rfl | hxy
    · simp [ENNReal.zero_rpow_of_pos hp]
    · have hne0 : ENNReal.ofReal (r ^ (n + s * p)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
      rw [show ‖r • x - r • y‖ₑ = ENNReal.ofReal r * ‖x - y‖ₑ by
          rw [← smul_sub, eNorm_smul, Real.eNorm_eq_ofReal hr.le],
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top eNorm_lt_top.ne,
        ENNReal.ofReal_rpow_of_pos hr, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc,
        mul_mul_mul_comm, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
  have hfactor : ENNReal.ofReal (r ^ (-n)) * (ENNReal.ofReal (r ^ (-n)) *
      ENNReal.ofReal (r ^ (n + s * p))) = ENNReal.ofReal (r ^ (s * p - n)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 2; ring
  have hdouble :
      (∫⁻ x in (r • ·) ⁻¹' Ω, ∫⁻ y in (r • ·) ⁻¹' Ω,
        ‖u (r • x) - u (r • y)‖ₑ ^ p / ‖x - y‖ₑ ^ (n + s * p) ∂volume ∂volume) =
      ENNReal.ofReal (r ^ (s * p - n)) *
        (∫⁻ x in Ω, ∫⁻ y in Ω, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + s * p) ∂volume ∂volume) := by
    calc _ = ∫⁻ x in (r • ·) ⁻¹' Ω, ENNReal.ofReal (r ^ (-n)) *
            (ENNReal.ofReal (r ^ (n + s * p)) *
              ∫⁻ y in Ω, ‖u (r • x) - u y‖ₑ ^ p / ‖r • x - y‖ₑ ^ (n + s * p) ∂volume) ∂volume :=
          lintegral_congr fun x ↦ (lintegral_congr fun y ↦ hscale_dist x y).trans <| by
            rw [lintegral_restrict_preimage_smul hr Ω
              (fun y ↦ ENNReal.ofReal (r ^ (n + s * p)) *
                (‖u (r • x) - u y‖ₑ ^ p / ‖r • x - y‖ₑ ^ (n + s * p))),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (r ^ (s * p - n)) * ∫⁻ x in Ω, ∫⁻ y in Ω,
            ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + s * p) ∂volume ∂volume := by
          rw [lintegral_restrict_preimage_smul hr Ω
            (fun x ↦ ENNReal.ofReal (r ^ (-n)) * (ENNReal.ofReal (r ^ (n + s * p)) *
              ∫⁻ y in Ω, ‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + s * p) ∂volume)),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc,
            mul_assoc (ENNReal.ofReal (r ^ (-n))), hfactor]
  rw [eGagliardoSeminorm_def, eGagliardoSeminorm_def, hdouble,
    ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _), ← Real.rpow_mul hr.le]
  congr 3; field_simp [hp.ne']

theorem eGagliardoSeminorm_comp_inv_smul (s : ℝ) {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (Ω : Set E)
    (u : E → ℝ) :
    eGagliardoSeminorm s p ((r⁻¹ • ·) ⁻¹' Ω) (fun x ↦ u (r⁻¹ • x)) =
      ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) / p - s)) * eGagliardoSeminorm s p Ω u := by
  rw [eGagliardoSeminorm_comp_smul s hp (inv_pos.mpr hr) Ω u, Real.inv_rpow hr.le,
    ← Real.rpow_neg hr.le]; congr 3; ring

theorem eGagliardoSeminorm_univ_comp_smul (s : ℝ) {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (u : E → ℝ) :
    eGagliardoSeminorm s p Set.univ (fun x ↦ u (r • x)) =
      ENNReal.ofReal (r ^ (s - (Module.finrank ℝ E : ℝ) / p)) *
        eGagliardoSeminorm s p Set.univ u := by
  simpa using eGagliardoSeminorm_comp_smul s hp hr Set.univ u

theorem eGagliardoSeminorm_univ_comp_inv_smul (s : ℝ) {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (u : E → ℝ) :
    eGagliardoSeminorm s p Set.univ (fun x ↦ u (r⁻¹ • x)) =
      ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) / p - s)) *
        eGagliardoSeminorm s p Set.univ u := by
  simpa using eGagliardoSeminorm_comp_inv_smul s hp hr Set.univ u

theorem gagliardoSeminorm_comp_smul (s : ℝ) {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (Ω : Set E)
    (u : E → ℝ) :
    gagliardoSeminorm s p ((r • ·) ⁻¹' Ω) (fun x ↦ u (r • x)) =
      r ^ (s - (Module.finrank ℝ E : ℝ) / p) * gagliardoSeminorm s p Ω u := by
  rw [gagliardoSeminorm_def, gagliardoSeminorm_def, eGagliardoSeminorm_comp_smul s hp hr Ω u,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]

theorem gagliardoSeminorm_comp_inv_smul (s : ℝ) {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (Ω : Set E)
    (u : E → ℝ) :
    gagliardoSeminorm s p ((r⁻¹ • ·) ⁻¹' Ω) (fun x ↦ u (r⁻¹ • x)) =
      r ^ ((Module.finrank ℝ E : ℝ) / p - s) * gagliardoSeminorm s p Ω u := by
  rw [gagliardoSeminorm_def, gagliardoSeminorm_def, eGagliardoSeminorm_comp_inv_smul s hp hr Ω u,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]

theorem gagliardoSeminorm_univ_comp_smul (s : ℝ) {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (u : E → ℝ) :
    gagliardoSeminorm s p Set.univ (fun x ↦ u (r • x)) =
      r ^ (s - (Module.finrank ℝ E : ℝ) / p) * gagliardoSeminorm s p Set.univ u := by
  simpa using gagliardoSeminorm_comp_smul s hp hr Set.univ u

theorem gagliardoSeminorm_univ_comp_inv_smul (s : ℝ) {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    (u : E → ℝ) :
    gagliardoSeminorm s p Set.univ (fun x ↦ u (r⁻¹ • x)) =
      r ^ ((Module.finrank ℝ E : ℝ) / p - s) * gagliardoSeminorm s p Set.univ u := by
  simpa using gagliardoSeminorm_comp_inv_smul s hp hr Set.univ u

/-! ### Section 4: Lipschitz & Truncation Contraction -/

/-- Pointwise `1`-Lipschitz contraction of the positive-part function `t ↦ max t 0`. -/
theorem abs_posPart_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
    exact le_trans (by linarith) (neg_le_abs _)
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
    exact le_trans (by linarith) (le_abs_self _)
  · rw [max_eq_left ha, max_eq_left hb]

/-- Postcomposition by an `L`-Lipschitz map scales `eGagliardoSeminorm` by at most `L`. -/
theorem eGagliardoSeminorm_comp_le_of_lipschitz (s : ℝ) {p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L)
    (Ω : Set E) {f : ℝ → ℝ} (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) (u : E → ℝ) :
    eGagliardoSeminorm s p Ω (f ∘ u) ≤ ENNReal.ofReal L * eGagliardoSeminorm s p Ω u := by
  rw [eGagliardoSeminorm_eq_gagliardoEnergy_rpow, eGagliardoSeminorm_eq_gagliardoEnergy_rpow]
  calc TauCeti.gagliardoEnergy p s Ω (f ∘ u) ^ (1 / p)
      ≤ (ENNReal.ofReal L ^ p * TauCeti.gagliardoEnergy p s Ω u) ^ (1 / p) :=
        ENNReal.rpow_le_rpow
          (TauCeti.gagliardoEnergy_comp_le_of_lipschitz hp.le s Ω hL hf u) (one_div_pos.mpr hp).le
    _ = ENNReal.ofReal L * TauCeti.gagliardoEnergy p s Ω u ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one]

theorem gagliardoSeminorm_comp_le_of_lipschitz (s : ℝ) {p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L)
    (Ω : Set E) {f : ℝ → ℝ} (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) {u : E → ℝ}
    (hu : eGagliardoSeminorm s p Ω u ≠ ⊤) :
    gagliardoSeminorm s p Ω (f ∘ u) ≤ L * gagliardoSeminorm s p Ω u := by
  rw [gagliardoSeminorm_def, gagliardoSeminorm_def, ← ENNReal.toReal_ofReal hL,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu)
    (eGagliardoSeminorm_comp_le_of_lipschitz s hp hL Ω hf u)

theorem eGagliardoSeminorm_posPart_le (s : ℝ) {p : ℝ} (hp : 0 < p) (Ω : Set E) (u : E → ℝ) :
    eGagliardoSeminorm s p Ω (fun x ↦ max (u x) 0) ≤ eGagliardoSeminorm s p Ω u := by
  simpa [Function.comp_def] using eGagliardoSeminorm_comp_le_of_lipschitz s hp zero_le_one Ω
    (f := fun t : ℝ ↦ max t 0) (fun a b ↦ by simpa using abs_posPart_sub_le a b) u

theorem gagliardoSeminorm_posPart_le (s : ℝ) {p : ℝ} (hp : 0 < p) (Ω : Set E) {u : E → ℝ}
    (hu : eGagliardoSeminorm s p Ω u ≠ ⊤) :
    gagliardoSeminorm s p Ω (fun x ↦ max (u x) 0) ≤ gagliardoSeminorm s p Ω u :=
  ENNReal.toReal_mono hu (eGagliardoSeminorm_posPart_le s hp Ω u)

theorem eGagliardoSeminorm_negPart_le (s : ℝ) {p : ℝ} (hp : 0 < p) (Ω : Set E) (u : E → ℝ) :
    eGagliardoSeminorm s p Ω (fun x ↦ max (-u x) 0) ≤ eGagliardoSeminorm s p Ω u := by
  simpa [Pi.neg_apply, eGagliardoSeminorm_neg] using eGagliardoSeminorm_posPart_le s hp Ω (-u)

theorem eGagliardoSeminorm_abs_le (s : ℝ) {p : ℝ} (hp : 0 < p) (Ω : Set E) (u : E → ℝ) :
    eGagliardoSeminorm s p Ω (fun x ↦ |u x|) ≤ eGagliardoSeminorm s p Ω u := by
  simpa [Function.comp_def] using eGagliardoSeminorm_comp_le_of_lipschitz s hp zero_le_one Ω
    (f := abs) (fun a b ↦ by simpa using abs_abs_sub_abs_le a b) u

theorem eGagliardoSeminorm_posPartSub_le (s : ℝ) {p : ℝ} (hp : 0 < p) (Ω : Set E) (k : ℝ)
    (u : E → ℝ) :
    eGagliardoSeminorm s p Ω (fun x ↦ max (u x - k) 0) ≤ eGagliardoSeminorm s p Ω u := by
  simpa [Function.comp_def] using eGagliardoSeminorm_comp_le_of_lipschitz s hp zero_le_one Ω
    (f := fun t : ℝ ↦ max (t - k) 0)
    (fun a b ↦ by simpa [sub_sub_sub_cancel_right] using abs_posPart_sub_le (a - k) (b - k)) u

/-- `MemWsp` is preserved under postcomposition by an `L`-Lipschitz map fixing `0`. -/
theorem MemWsp.comp_lipschitz {s p L : ℝ} (hp : 0 < p) (hL : 0 ≤ L) {Ω : Set E}
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) {u : E → ℝ}
    (hu : MemWsp s p Ω u) : MemWsp s p Ω (f ∘ u) := by
  have hf_lip : LipschitzWith (Real.toNNReal L) f :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hf a b
  exact ⟨(hu.1.const_mul L).mono
      (hf_lip.continuous.comp_aestronglyMeasurable hu.1.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        have hbx : |f (u x)| ≤ L * |u x| := by simpa [hf0] using hf (u x) 0
        simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hL] using hbx),
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.2)
      (eGagliardoSeminorm_comp_le_of_lipschitz s hp hL Ω hf u)⟩

theorem MemWsp.posPart {s p : ℝ} (hp : 0 < p) {Ω : Set E} {u : E → ℝ} (hu : MemWsp s p Ω u) :
    MemWsp s p Ω (fun x ↦ max (u x) 0) :=
  hu.comp_lipschitz hp zero_le_one (f := fun t : ℝ ↦ max t 0) (by simp)
    (fun a b ↦ by simpa using abs_posPart_sub_le a b)

theorem MemWsp.negPart {s p : ℝ} (hp : 0 < p) {Ω : Set E} {u : E → ℝ} (hu : MemWsp s p Ω u) :
    MemWsp s p Ω (fun x ↦ max (-u x) 0) := by simpa [Pi.neg_apply] using hu.neg.posPart hp

theorem MemWsp.abs {s p : ℝ} (hp : 0 < p) {Ω : Set E} {u : E → ℝ} (hu : MemWsp s p Ω u) :
    MemWsp s p Ω (fun x ↦ |u x|) :=
  hu.comp_lipschitz hp zero_le_one (f := _root_.abs) (by simp)
    (fun a b ↦ by simpa using abs_abs_sub_abs_le a b)

/-! ### Section 5: Banach Space `WspSpace s p Ω` & Hilbert Structure on `H^s(Ω)` -/

/-- Fractional Gagliardo--Slobodeckij Sobolev space `W^{s,p}(Ω)` as `L^p(Ω)` classes whose
pairwise difference belongs to `L^p(gagliardoMeasure s p.toReal Ω)`. -/
@[ext]
structure WspSpace (s : ℝ) (p : ℝ≥0∞) (Ω : Set E) where
  /-- Underlying `L^p(Ω)` equivalence class. -/
  toLp : Lp ℝ p (volume.restrict Ω)
  /-- Membership of the pairwise difference in `L^p(gagliardoMeasure s p.toReal Ω)`. -/
  memLp_diff : MemLp (fun z : E × E ↦ toLp z.1 - toLp z.2) p (gagliardoMeasure s p.toReal Ω)

namespace WspSpace

theorem toLp_injective {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} :
    Function.Injective (toLp : WspSpace s p Ω → Lp ℝ p (volume.restrict Ω)) :=
  fun _ _ h ↦ WspSpace.ext h

@[simp, grind =] theorem toLp_inj {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} {u v : WspSpace s p Ω} :
    u.toLp = v.toLp ↔ u = v := toLp_injective.eq_iff

/-- Constructor for `WspSpace s p Ω` from an `L^p(Ω)` class with finite `eGagliardoSeminorm`. -/
def mkOfFinite {s : ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {Ω : Set E}
    (v : Lp ℝ p (volume.restrict Ω)) (hv : eGagliardoSeminorm s p.toReal Ω v ≠ ⊤) :
    WspSpace s p Ω where
  toLp := v
  memLp_diff := by
    have heq := eGagliardoSeminorm_eq_eLpNorm (s := s) (ENNReal.toReal_pos hp0 hp_top)
      (Lp.aestronglyMeasurable v).aemeasurable
    rw [ENNReal.ofReal_toReal hp_top] at heq
    rw [memLp_iff, ← heq]; exact lt_top_iff_ne_top.mpr hv

@[simp, grind =] theorem toLp_mkOfFinite {s : ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {Ω : Set E} (v : Lp ℝ p (volume.restrict Ω)) (hv : eGagliardoSeminorm s p.toReal Ω v ≠ ⊤) :
    (mkOfFinite hp0 hp_top v hv).toLp = v := by rfl

theorem eGagliardoSeminorm_ne_top {s : ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {Ω : Set E}
    (u : WspSpace s p Ω) : eGagliardoSeminorm s p.toReal Ω u.toLp ≠ ⊤ := by
  have heq := eGagliardoSeminorm_eq_eLpNorm (s := s) (ENNReal.toReal_pos hp0 hp_top)
    (Lp.aestronglyMeasurable u.toLp).aemeasurable
  rw [ENNReal.ofReal_toReal hp_top] at heq; rw [heq]; exact u.memLp_diff.eLpNorm_lt_top.ne

theorem memWsp {s : ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {Ω : Set E}
    (u : WspSpace s p Ω) : MemWsp s p.toReal Ω u.toLp := by
  rw [memWsp_iff, ENNReal.ofReal_toReal hp_top]
  exact ⟨Lp.memLp u.toLp, u.eGagliardoSeminorm_ne_top hp0 hp_top⟩

instance instZero {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} : Zero (WspSpace s p Ω) :=
  ⟨⟨0, (MemLp.zero (p := p) (μ := gagliardoMeasure s p.toReal Ω)).ae_eq
    ((ae_gagliardoMeasure_of_ae_restrict (Lp.coeFn_zero ℝ p (volume.restrict Ω))).mono
      fun _ ⟨h1, h2⟩ ↦ by simp only [Pi.zero_apply, h1, h2, sub_self])⟩⟩

instance instInhabited {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} : Inhabited (WspSpace s p Ω) := ⟨0⟩

instance instAdd {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} : Add (WspSpace s p Ω) :=
  ⟨fun u v ↦ ⟨u.toLp + v.toLp, (u.memLp_diff.add v.memLp_diff).ae_eq
    ((ae_gagliardoMeasure_of_ae_restrict (Lp.coeFn_add u.toLp v.toLp)).mono
      fun _ ⟨h1, h2⟩ ↦ by simp only [Pi.add_apply, h1, h2]; ring)⟩⟩

instance instNeg {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} : Neg (WspSpace s p Ω) :=
  ⟨fun u ↦ ⟨-u.toLp, u.memLp_diff.neg.ae_eq
    ((ae_gagliardoMeasure_of_ae_restrict (Lp.coeFn_neg u.toLp)).mono
      fun _ ⟨h1, h2⟩ ↦ by simp only [Pi.neg_apply, h1, h2]; ring)⟩⟩

instance instSub {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} : Sub (WspSpace s p Ω) :=
  ⟨fun u v ↦ ⟨u.toLp - v.toLp, (u.memLp_diff.sub v.memLp_diff).ae_eq
    ((ae_gagliardoMeasure_of_ae_restrict (Lp.coeFn_sub u.toLp v.toLp)).mono
      fun _ ⟨h1, h2⟩ ↦ by simp only [Pi.sub_apply, h1, h2]; ring)⟩⟩

instance instSMulReal {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} : SMul ℝ (WspSpace s p Ω) :=
  ⟨fun c u ↦ ⟨c • u.toLp, (u.memLp_diff.const_smul c).ae_eq
    ((ae_gagliardoMeasure_of_ae_restrict (Lp.coeFn_smul c u.toLp)).mono
      fun _ ⟨h1, h2⟩ ↦ by simp only [Pi.smul_apply, smul_eq_mul, h1, h2]; ring)⟩⟩

instance instSMulNat {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} : SMul ℕ (WspSpace s p Ω) :=
  ⟨fun n u ↦ ⟨n • u.toLp, by
    rw [← Nat.cast_smul_eq_nsmul ℝ n u.toLp]; exact ((n : ℝ) • u).memLp_diff⟩⟩

instance instSMulInt {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} : SMul ℤ (WspSpace s p Ω) :=
  ⟨fun z u ↦ ⟨z • u.toLp, by
    rw [← Int.cast_smul_eq_zsmul ℝ z u.toLp]; exact ((z : ℝ) • u).memLp_diff⟩⟩

@[simp, grind =] theorem toLp_zero {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} : (0 : WspSpace s p Ω).toLp = 0 :=
  by rfl

@[simp, grind =] theorem toLp_add {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} (u v : WspSpace s p Ω) :
    (u + v).toLp = u.toLp + v.toLp := by rfl

@[simp, grind =] theorem toLp_neg {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} (u : WspSpace s p Ω) :
    (-u).toLp = -u.toLp := by rfl

@[simp, grind =] theorem toLp_sub {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} (u v : WspSpace s p Ω) :
    (u - v).toLp = u.toLp - v.toLp := by rfl

@[simp, grind =] theorem toLp_nsmul {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} (n : ℕ) (u : WspSpace s p Ω) :
    (n • u).toLp = n • u.toLp := by rfl

@[simp, grind =] theorem toLp_zsmul {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} (z : ℤ) (u : WspSpace s p Ω) :
    (z • u).toLp = z • u.toLp := by rfl

@[simp, grind =] theorem toLp_smul {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} (c : ℝ) (u : WspSpace s p Ω) :
    (c • u).toLp = c • u.toLp := by rfl

instance instAddCommGroup {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} : AddCommGroup (WspSpace s p Ω) :=
  toLp_injective.addCommGroup toLp rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} : Module ℝ (WspSpace s p Ω) :=
  Function.Injective.module ℝ ⟨⟨toLp, rfl⟩, fun _ _ ↦ rfl⟩ toLp_injective (fun _ _ ↦ rfl)

/-- The `ℝ`-linear pairwise difference operator into `Lp ℝ p (gagliardoMeasure s p.toReal Ω)`. -/
def diffLp {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} :
    WspSpace s p Ω →ₗ[ℝ] Lp ℝ p (gagliardoMeasure s p.toReal Ω) where
  toFun u := u.memLp_diff.toLp (fun z ↦ u.toLp z.1 - u.toLp z.2)
  map_add' u v := Lp.ext <| by
    filter_upwards [(u + v).memLp_diff.coeFn_toLp,
      Lp.coeFn_add (u.memLp_diff.toLp _) (v.memLp_diff.toLp _), u.memLp_diff.coeFn_toLp,
      v.memLp_diff.coeFn_toLp, ae_gagliardoMeasure_of_ae_restrict (Lp.coeFn_add u.toLp v.toLp)]
      with z hzuv hadd hzu hzv ⟨hx, hy⟩
    rw [hzuv, hadd, Pi.add_apply, hzu, hzv, toLp_add, hx, hy]; simp only [Pi.add_apply]; ring
  map_smul' c u := Lp.ext <| by
    filter_upwards [(c • u).memLp_diff.coeFn_toLp, Lp.coeFn_smul c (u.memLp_diff.toLp _),
      u.memLp_diff.coeFn_toLp, ae_gagliardoMeasure_of_ae_restrict (Lp.coeFn_smul c u.toLp)]
      with z hzcu hsmul hzu ⟨hx, hy⟩
    rw [hzcu, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hzu, toLp_smul, hx, hy]
    simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem coeFn_diffLp {s : ℝ} {p : ℝ≥0∞} {Ω : Set E} (u : WspSpace s p Ω) :
    (diffLp u : E × E → ℝ) =ᵐ[gagliardoMeasure s p.toReal Ω] fun z ↦ u.toLp z.1 - u.toLp z.2 :=
  u.memLp_diff.coeFn_toLp

theorem norm_diffLp {s : ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) {Ω : Set E}
    (u : WspSpace s p Ω) : ‖diffLp u‖ = gagliardoSeminorm s p.toReal Ω u.toLp := by
  rw [Lp.norm_def, eLpNorm_congr_ae u.coeFn_diffLp, gagliardoSeminorm_def]
  have heq := eGagliardoSeminorm_eq_eLpNorm (s := s) (ENNReal.toReal_pos hp0 hp_top)
    (Lp.aestronglyMeasurable u.toLp).aemeasurable
  rw [ENNReal.ofReal_toReal hp_top] at heq; rw [heq]

/-- Injective `ℝ`-linear difference-graph embedding into the `WithLp p`-product of `L^p` spaces. -/
def jetₗ (s : ℝ) (p : ℝ≥0∞) (Ω : Set E) : WspSpace s p Ω →ₗ[ℝ]
    WithLp p (Lp ℝ p (volume.restrict Ω) × Lp ℝ p (gagliardoMeasure s p.toReal Ω)) where
  toFun u := WithLp.toLp p (u.toLp, diffLp u)
  map_add' _ _ := WithLp.ofLp_injective p (by simp [map_add])
  map_smul' _ _ := WithLp.ofLp_injective p (by simp [map_smul])

@[simp, grind =] theorem fst_jetₗ (s : ℝ) (p : ℝ≥0∞) (Ω : Set E) (u : WspSpace s p Ω) :
    (jetₗ s p Ω u).fst = u.toLp := by rfl

@[simp, grind =] theorem snd_jetₗ (s : ℝ) (p : ℝ≥0∞) (Ω : Set E) (u : WspSpace s p Ω) :
    (jetₗ s p Ω u).snd = diffLp u := by rfl

theorem jetₗ_injective (s : ℝ) (p : ℝ≥0∞) (Ω : Set E) : Function.Injective (jetₗ s p Ω) :=
  fun _ _ h ↦ toLp_injective (congrArg (fun q ↦ (WithLp.ofLp q).1) h)

instance instNormedAddCommGroup {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set E} :
    NormedAddCommGroup (WspSpace s p Ω) :=
  NormedAddCommGroup.induced (WspSpace s p Ω)
    (WithLp p (Lp ℝ p (volume.restrict Ω) × Lp ℝ p (gagliardoMeasure s p.toReal Ω)))
    (jetₗ s p Ω) (jetₗ_injective s p Ω)

instance instNormedSpace {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set E} :
    NormedSpace ℝ (WspSpace s p Ω) :=
  NormedSpace.induced ℝ (WspSpace s p Ω)
    (WithLp p (Lp ℝ p (volume.restrict Ω) × Lp ℝ p (gagliardoMeasure s p.toReal Ω)))
    (jetₗ s p Ω)

theorem norm_eq_jetₗ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set E) (u : WspSpace s p Ω) :
    ‖u‖ = ‖jetₗ s p Ω u‖ := rfl

/-- Bundled linear isometric difference-graph embedding of `WspSpace s p Ω`. -/
def jetₗᵢ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set E) :
    WspSpace s p Ω →ₗᵢ[ℝ]
      WithLp p (Lp ℝ p (volume.restrict Ω) × Lp ℝ p (gagliardoMeasure s p.toReal Ω)) where
  toLinearMap := jetₗ s p Ω
  norm_map' _ := rfl

@[simp, grind =] theorem coe_jetₗᵢ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (Ω : Set E)
    (u : WspSpace s p Ω) : jetₗᵢ s p Ω u = WithLp.toLp p (u.toLp, diffLp u) := by rfl

/-- Exact `p`-th power norm identity for `WspSpace s p Ω` (`1 ≤ p < ∞`). -/
theorem norm_rpow_eq_add {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {Ω : Set E}
    (u : WspSpace s p Ω) :
    ‖u‖ ^ p.toReal =
      ‖u.toLp‖ ^ p.toReal + gagliardoSeminorm s p.toReal Ω u.toLp ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [norm_eq_jetₗ, WithLp.prod_norm_eq_add hpr, fst_jetₗ, snd_jetₗ, norm_diffLp hp0 hp_top,
    ← Real.rpow_mul (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (gagliardoSeminorm_nonneg _ _ _ _) _)),
    one_div_mul_cancel hpr.ne', Real.rpow_one]

/-- `WspSpace s p Ω` is a complete real Banach space for all `1 ≤ p ≤ ∞`. -/
instance instCompleteSpace {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set E} :
    CompleteSpace (WspSpace s p Ω) := by
  rw [completeSpace_iff_isComplete_range (jetₗᵢ s p Ω).isometry.isUniformInducing]
  refine IsClosed.isComplete (isSeqClosed_iff_isClosed.mp fun x w hx hw ↦ ?_)
  choose u hu using hx
  have hconv : Tendsto (fun n ↦ jetₗᵢ s p Ω (u n)) atTop (𝓝 w) := by simpa only [hu] using hw
  have h1 : Tendsto (fun n ↦ (u n).toLp) atTop (𝓝 (WithLp.ofLp w).1) :=
    (WithLp.continuous_fst p _ _).continuousAt.tendsto.comp hconv
  have h2 : Tendsto (fun n ↦ diffLp (u n)) atTop (𝓝 (WithLp.ofLp w).2) :=
    (WithLp.continuous_snd p _ _).continuousAt.tendsto.comp hconv
  obtain ⟨φ₁, hφ₁_mono, hφ₁_ae⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂_mono, hφ₂_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h2.comp hφ₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hw_ae : ((WithLp.ofLp w).2 : E × E → ℝ) =ᵐ[gagliardoMeasure s p.toReal Ω]
      fun z ↦ (WithLp.ofLp w).1 z.1 - (WithLp.ofLp w).1 z.2 := by
    filter_upwards [hφ₂_ae, ae_all_iff.mpr fun m ↦ coeFn_diffLp (u (φ₁ (φ₂ m))),
      ae_gagliardoMeasure_of_ae_restrict
        (hφ₁_ae.mono fun y hy ↦ hy.comp hφ₂_mono.tendsto_atTop)] with z hz_w2 hz_eq ⟨hz1, hz2⟩
    exact tendsto_nhds_unique hz_w2 (by simpa only [Function.comp_apply, hz_eq] using hz1.sub hz2)
  have hw1_memLp : MemLp (fun z : E × E ↦ (WithLp.ofLp w).1 z.1 - (WithLp.ofLp w).1 z.2)
      p (gagliardoMeasure s p.toReal Ω) := (Lp.memLp (WithLp.ofLp w).2).ae_eq hw_ae
  exact ⟨⟨(WithLp.ofLp w).1, hw1_memLp⟩, WithLp.ofLp_injective p (Prod.ext rfl
    (Lp.ext ((coeFn_diffLp ⟨(WithLp.ofLp w).1, hw1_memLp⟩).trans hw_ae.symm)))⟩

instance instInner {s : ℝ} {Ω : Set E} : Inner ℝ (WspSpace s 2 Ω) :=
  ⟨fun u v ↦ ⟪jetₗ s 2 Ω u, jetₗ s 2 Ω v⟫_ℝ⟩

theorem inner_eq_jetₗ (s : ℝ) (Ω : Set E) (u v : WspSpace s 2 Ω) :
    ⟪u, v⟫_ℝ = ⟪jetₗ s 2 Ω u, jetₗ s 2 Ω v⟫_ℝ := rfl

instance instInnerProductSpace {s : ℝ} {Ω : Set E} : InnerProductSpace ℝ (WspSpace s 2 Ω) where
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (jetₗ s 2 Ω u)
  conj_inner_symm u v := inner_conj_symm (jetₗ s 2 Ω u) (jetₗ s 2 Ω v)
  add_left u v w := by simp only [inner_eq_jetₗ, map_add, inner_add_left]
  smul_left u v r := by simp only [inner_eq_jetₗ, map_smul, inner_smul_left]

/-- Canonical linear isometric equivalence `WspSpace s 2 Ω ≃ₗᵢ[ℝ] MeasureTheory.GagliardoH s Ω`. -/
def equivGagliardoH (s : ℝ) (Ω : Set E) :
    WspSpace s 2 Ω ≃ₗᵢ[ℝ] MeasureTheory.GagliardoH s Ω where
  toFun u := ⟨u.toLp, (eGagliardoSeminorm_ne_top_iff_gagliardoEnergy_ne_top s two_pos Ω _).mp
    (by simpa using u.eGagliardoSeminorm_ne_top two_ne_zero ENNReal.ofNat_ne_top)⟩
  invFun v := mkOfFinite two_ne_zero ENNReal.ofNat_ne_top v.toLp <| by
    rw [ENNReal.toReal_ofNat]
    exact (eGagliardoSeminorm_ne_top_iff_gagliardoEnergy_ne_top s two_pos Ω _).mpr
      v.gagliardoEnergy_ne_top'
  left_inv _ := WspSpace.ext (by simp)
  right_inv _ := MeasureTheory.GagliardoH.ext rfl
  map_add' _ _ := MeasureTheory.GagliardoH.ext (by simp)
  map_smul' _ _ := MeasureTheory.GagliardoH.ext (by simp)
  norm_map' u := by
    set v : MeasureTheory.GagliardoH s Ω :=
      ⟨u.toLp, (eGagliardoSeminorm_ne_top_iff_gagliardoEnergy_ne_top s two_pos Ω _).mp
        (by simpa using u.eGagliardoSeminorm_ne_top two_ne_zero ENNReal.ofNat_ne_top)⟩
    change ‖v‖ = ‖u‖
    have hdiff : ‖MeasureTheory.GagliardoH.diffLp v‖ = ‖diffLp u‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae v.coeFn_diffLp,
        eLpNorm_congr_ae u.coeFn_diffLp, ← gagliardoMeasure_two_eq s Ω, ENNReal.toReal_ofNat]
    rw [MeasureTheory.GagliardoH.norm_eq_jetₗ, norm_eq_jetₗ,
      WithLp.prod_norm_eq_add (by norm_num), WithLp.prod_norm_eq_add (by norm_num),
      MeasureTheory.GagliardoH.fst_jetₗ, MeasureTheory.GagliardoH.snd_jetₗ,
      fst_jetₗ, snd_jetₗ, hdiff]

@[simp, grind =] theorem equivGagliardoH_toLp (s : ℝ) (Ω : Set E) (u : WspSpace s 2 Ω) :
    (equivGagliardoH s Ω u).toLp = u.toLp := by rfl

@[simp, grind =] theorem equivGagliardoH_symm_toLp (s : ℝ) (Ω : Set E)
    (v : MeasureTheory.GagliardoH s Ω) : ((equivGagliardoH s Ω).symm v).toLp = v.toLp := by rfl

end WspSpace

/-! ### Section 6: Order Nesting `W^{s₂,p}(Ω) ↪ W^{s₁,p}(Ω)` for `0 < s₁ ≤ s₂` -/

private theorem tail_lintegral_norm_rpow_lt_top [Nontrivial E] {α : ℝ} (hα : 0 < α) :
    ∫⁻ h in (closedBall (0 : E) 1)ᶜ,
      ENNReal.ofReal (‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + α))) ∂volume < ⊤ :=
  lt_of_le_of_lt (lintegral_mono fun h ↦ by
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg h) _)])
    ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := (volume : Measure E))
      one_pos).mpr (by linarith)).hasFiniteIntegral

private theorem lintegral_compl_closedBall_sub_le (α : ℝ) (x : E) (Ω : Set E) :
    ∫⁻ y in Ω ∩ (closedBall x 1)ᶜ,
      ENNReal.ofReal (‖x - y‖ ^ (-((Module.finrank ℝ E : ℝ) + α))) ∂volume ≤
      ∫⁻ h in (closedBall (0 : E) 1)ᶜ,
        ENNReal.ofReal (‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + α))) ∂volume := by
  refine (lintegral_mono_set Set.inter_subset_right).trans ?_
  let e : E ≃ᵐ E := (MeasurableEquiv.neg E).trans (MeasurableEquiv.addLeft x)
  have hmp : MeasurePreserving e volume volume :=
    (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  have hmp' := measurePreserving_restrict_preimage hmp (closedBall x 1)ᶜ
  rw [show e ⁻¹' (closedBall x 1)ᶜ = (closedBall (0 : E) 1)ᶜ by
    ext h; simp [e, mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_comm]] at hmp'
  rw [← hmp'.lintegral_comp_emb e.measurableEmbedding
    (fun y ↦ ENNReal.ofReal (‖x - y‖ ^ (-((Module.finrank ℝ E : ℝ) + α))))]
  exact le_of_eq (lintegral_congr fun h ↦ by simp [e])

private theorem enorm_sub_rpow_le_two_rpow {p : ℝ} (hp : 0 ≤ p) (a b : ℝ) :
    ‖a - b‖ₑ ^ p ≤ (2 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
  have htri : ‖a - b‖ₑ ≤ 2 * max ‖a‖ₑ ‖b‖ₑ :=
    eNorm_sub_le.trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm)
  calc ‖a - b‖ₑ ^ p ≤ (2 * max ‖a‖ₑ ‖b‖ₑ) ^ p := ENNReal.rpow_le_rpow htri hp
    _ = (2 : ℝ≥0∞) ^ p * (max ‖a‖ₑ ‖b‖ₑ) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp
    _ ≤ (2 : ℝ≥0∞) ^ p * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := mul_le_mul_right (by
        rcases le_total ‖a‖ₑ ‖b‖ₑ with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add) _

/-- Order nesting inequality on seminorms: for `0 < s₁ ≤ s₂` and `1 ≤ p`, there is a universal
constant `C > 0` (independent of `Ω` and `u`) such that
`eGagliardoSeminorm s₁ p Ω u ≤ eGagliardoSeminorm s₂ p Ω u + C * ‖u‖_{L^p(Ω)}`. -/
theorem exists_eGagliardoSeminorm_le_of_le [Nontrivial E] {s₁ s₂ p : ℝ} (hs₁ : 0 < s₁)
    (hs : s₁ ≤ s₂) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set E) (u : E → ℝ), AEMeasurable u (volume.restrict Ω) →
      eGagliardoSeminorm s₁ p Ω u ≤
        eGagliardoSeminorm s₂ p Ω u +
          ENNReal.ofReal C * eLpNorm u (ENNReal.ofReal p) (volume.restrict Ω) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set I : ℝ≥0∞ := ∫⁻ h in (closedBall (0 : E) 1)ᶜ, ENNReal.ofReal (‖h‖ ^ (-(n + s₁ * p))) ∂volume
  have hI_lt : I < ⊤ := tail_lintegral_norm_rpow_lt_top (mul_pos hs₁ hp0)
  set K : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (p + 1) * I
  have hK_lt : K < ⊤ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by norm_num)) hI_lt
  set C : ℝ := K.toReal ^ (1 / p) + 1
  refine ⟨C, by positivity, fun Ω u hu ↦ ?_⟩
  have hC_ge : K ^ (1 / p) ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hK_lt.ne,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (one_div_pos.mpr hp0).le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hu_eq : u =ᵐ[volume.restrict Ω] hu.mk u := hu.ae_eq_mk
  rw [eGagliardoSeminorm_congr_ae hu_eq, eGagliardoSeminorm_congr_ae hu_eq, eLpNorm_congr_ae hu_eq]
  generalize hu' : hu.mk u = u'
  have hu'_m : Measurable u' := hu' ▸ hu.measurable_mk
  set k : E → E → ℝ≥0∞ := fun x y ↦
    {z : E × E | 1 < ‖z.1 - z.2‖}.indicator
      (fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ (-(n + s₁ * p)))) (x, y)
  have hk_symm : ∀ x y : E, k x y = k y x := fun x y ↦ by
    simp only [k]; by_cases h : 1 < ‖x - y‖
    · simp [h, norm_sub_rev]
    · simp [h, show ¬ 1 < ‖y - x‖ by rwa [norm_sub_rev]]
  have hk_m : Measurable (fun z : E × E ↦ k z.1 z.2) :=
    (Measurable.ennreal_ofReal
      (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _)).indicator
      (isOpen_lt continuous_const (continuous_fst.sub continuous_snd).norm).measurableSet
  have hpt : ∀ x y : E, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + s₁ * p) ≤
      ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + s₂ * p) +
        ((2 : ℝ≥0∞) ^ p * (‖u' x‖ₑ ^ p * k x y) + (2 : ℝ≥0∞) ^ p * (‖u' y‖ₑ ^ p * k x y)) := by
    intro x y; rcases le_or_gt ‖x - y‖ 1 with hxy | hxy
    · refine le_trans ?_ le_self_add
      rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
      · obtain rfl : x = y := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
        simp [ENNReal.zero_rpow_of_pos hp0]
      · rw [enorm_sub_rpow_div_eq_mul_gagliardoWeight s₁ hp0,
          enorm_sub_rpow_div_eq_mul_gagliardoWeight s₂ hp0]
        exact mul_le_mul_left (by
          rw [gagliardoWeight_def, gagliardoWeight_def]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hpos hxy (by nlinarith)))
          _
    · refine le_trans ?_ le_add_self
      rw [enorm_sub_rpow_div_eq_mul_gagliardoWeight s₁ hp0, gagliardoWeight_def, mul_comm,
        show ENNReal.ofReal (‖x - y‖ ^ (-(n + s₁ * p))) = k x y by simp [k, hxy]]
      exact (mul_le_mul_left (enorm_sub_rpow_le_two_rpow hp0.le _ _) _).trans_eq (by ring)
  have h2p_ne : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)
  have hF_m : Measurable (fun z : E × E ↦ ‖u' z.1 - u' z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ (n + s₂ * p)) :=
    ((((hu'_m.comp measurable_fst).sub (hu'_m.comp measurable_snd)).eNorm).pow_const p).div
      (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
  have hG1_m : Measurable (fun z : E × E ↦ (2 : ℝ≥0∞) ^ p * (‖u' z.1‖ₑ ^ p * k z.1 z.2)) :=
    measurable_const.mul ((((hu'_m.comp measurable_fst).eNorm).pow_const p).mul hk_m)
  have hG2_m : Measurable (fun z : E × E ↦ (2 : ℝ≥0∞) ^ p * (‖u' z.2‖ₑ ^ p * k z.1 z.2)) :=
    measurable_const.mul ((((hu'_m.comp measurable_snd).eNorm).pow_const p).mul hk_m)
  have hk_int : ∀ x : E, ∫⁻ y in Ω, k x y ∂volume ≤ I := fun x ↦ by
    rw [show (fun y ↦ k x y) = (closedBall x 1)ᶜ.indicator
        (fun y ↦ ENNReal.ofReal (‖x - y‖ ^ (-(n + s₁ * p)))) from funext fun y ↦ by
          by_cases h : 1 < ‖x - y‖ <;> simp [k, h, mem_closedBall, dist_eq_norm, norm_sub_rev],
      lintegral_indicator isClosed_closedBall.measurableSet.compl,
      Measure.restrict_restrict isClosed_closedBall.measurableSet.compl, Set.inter_comm]
    exact lintegral_compl_closedBall_sub_le (s₁ * p) x Ω
  have hterm1 : ∫⁻ x in Ω, ∫⁻ y in Ω, (2 : ℝ≥0∞) ^ p * (‖u' x‖ₑ ^ p * k x y) ∂volume ∂volume ≤
      (2 : ℝ≥0∞) ^ p * I * ∫⁻ x in Ω, ‖u' x‖ₑ ^ p ∂volume := by
    rw [mul_assoc, ← lintegral_const_mul' _ _ hI_lt.ne, ← lintegral_const_mul' _ _ h2p_ne]
    refine lintegral_mono fun x ↦ ?_
    rw [lintegral_const_mul' _ _ h2p_ne,
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le eNorm_lt_top.ne), mul_comm I]
    exact mul_le_mul_right (mul_le_mul_right (hk_int x) _) _
  have hterm2 : ∫⁻ x in Ω, ∫⁻ y in Ω, (2 : ℝ≥0∞) ^ p * (‖u' y‖ₑ ^ p * k x y) ∂volume ∂volume ≤
      (2 : ℝ≥0∞) ^ p * I * ∫⁻ x in Ω, ‖u' x‖ₑ ^ p ∂volume := by
    rw [lintegral_lintegral_swap hG2_m.aemeasurable]
    exact (le_of_eq (lintegral_congr fun y ↦ lintegral_congr fun x ↦ by rw [hk_symm x y])).trans
      hterm1
  have henergy : TauCeti.gagliardoEnergy p s₁ Ω u' ≤
      TauCeti.gagliardoEnergy p s₂ Ω u' + K * ∫⁻ x in Ω, ‖u' x‖ₑ ^ p ∂volume := by
    rw [TauCeti.gagliardoEnergy_def, TauCeti.gagliardoEnergy_def, mul_comm p s₁, mul_comm p s₂]
    have hinner : ∀ x : E, ∫⁻ y in Ω, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + s₁ * p) ∂volume ≤
        (∫⁻ y in Ω, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + s₂ * p) ∂volume) +
        ((∫⁻ y in Ω, (2 : ℝ≥0∞) ^ p * (‖u' x‖ₑ ^ p * k x y) ∂volume) +
          ∫⁻ y in Ω, (2 : ℝ≥0∞) ^ p * (‖u' y‖ₑ ^ p * k x y) ∂volume) := fun x ↦ by
      have hFx : Measurable (fun y ↦ ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + s₂ * p)) :=
        hF_m.comp measurable_prodMk_left
      have hGx : Measurable (fun y ↦ (2 : ℝ≥0∞) ^ p * (‖u' x‖ₑ ^ p * k x y)) :=
        hG1_m.comp measurable_prodMk_left
      exact (lintegral_mono fun y ↦ hpt x y).trans_eq (by rw [lintegral_add_left hFx,
        lintegral_add_left hGx])
    refine (lintegral_mono hinner).trans ?_
    rw [lintegral_add_left (hF_m.lintegral_prod_right' (ν := volume.restrict Ω)),
      lintegral_add_left (hG1_m.lintegral_prod_right' (ν := volume.restrict Ω))]
    refine add_le_add_right ((add_le_add hterm1 hterm2).trans_eq ?_) _
    rw [← two_mul, ← mul_assoc, ← mul_assoc, mul_comm (2 : ℝ≥0∞),
      show (2 : ℝ≥0∞) ^ p * 2 = (2 : ℝ≥0∞) ^ (p + 1) from by
        rw [ENNReal.rpow_add _ _ two_ne_zero (by norm_num), ENNReal.rpow_one]]
  rw [eGagliardoSeminorm_eq_gagliardoEnergy_rpow, eGagliardoSeminorm_eq_gagliardoEnergy_rpow,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      hu'_m.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  calc TauCeti.gagliardoEnergy p s₁ Ω u' ^ (1 / p)
      ≤ (TauCeti.gagliardoEnergy p s₂ Ω u' + K * ∫⁻ x in Ω, ‖u' x‖ₑ ^ p ∂volume) ^ (1 / p) :=
        ENNReal.rpow_le_rpow henergy (one_div_pos.mpr hp0).le
    _ ≤ TauCeti.gagliardoEnergy p s₂ Ω u' ^ (1 / p) +
          K ^ (1 / p) * (∫⁻ x in Ω, ‖u' x‖ₑ ^ p ∂volume) ^ (1 / p) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le]
        exact ENNReal.rpow_add_le_add_rpow _ _
          (one_div_pos.mpr hp0).le (div_le_one_of_le₀ hp hp0.le)
    _ ≤ _ := add_le_add_right (mul_le_mul_left hC_ge _) _

/-- Order nesting for `MemWsp`: `W^{s₂,p}(Ω) ⊆ W^{s₁,p}(Ω)` for `0 < s₁ ≤ s₂` and `1 ≤ p`. -/
theorem MemWsp.of_le [Nontrivial E] {s₁ s₂ p : ℝ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) (hp : 1 ≤ p)
    {Ω : Set E} {u : E → ℝ} (hu : MemWsp s₂ p Ω u) : MemWsp s₁ p Ω u := by
  obtain ⟨C, _, hC⟩ := exists_eGagliardoSeminorm_le_of_le (E := E) hs₁ hs hp
  exact ⟨hu.1, ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
    ⟨hu.2, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.1.eLpNorm_lt_top.ne⟩)
    (hC Ω u hu.1.aestronglyMeasurable.aemeasurable)⟩

/-- Continuous linear embedding `W^{s₂,p}(Ω) →L[ℝ] W^{s₁,p}(Ω)` for `0 < s₁ ≤ s₂` and `1 ≤ p < ∞`,
preserving the underlying `L^p(Ω)` class. -/
def WspSpace.embedOfLe [Nontrivial E] {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (Ω : Set E) :
    WspSpace s₂ p Ω →L[ℝ] WspSpace s₁ p Ω :=
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp_top hp1
  let hEx := exists_eGagliardoSeminorm_le_of_le (E := E) hs₁ hs hpr1
  let f : WspSpace s₂ p Ω →ₗ[ℝ] WspSpace s₁ p Ω :=
    { toFun := fun u ↦ WspSpace.mkOfFinite hp0 hp_top u.toLp
        (((u.memWsp hp0 hp_top).of_le hs₁ hs hpr1).eGagliardoSeminorm_ne_top)
      map_add' := fun _ _ ↦ WspSpace.ext (by simp)
      map_smul' := fun _ _ ↦ WspSpace.ext (by simp) }
  f.mkContinuous (2 + hEx.choose) fun u ↦ by
    have hC := hEx.choose_spec
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have h1 : ‖u.toLp‖ ≤ ‖u‖ :=
      (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hpr).mp <| by
        rw [WspSpace.norm_rpow_eq_add hp_top u]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (gagliardoSeminorm_nonneg _ _ _ _) _)
    have h2 : gagliardoSeminorm s₂ p.toReal Ω u.toLp ≤ ‖u‖ :=
      (Real.rpow_le_rpow_iff (gagliardoSeminorm_nonneg _ _ _ _) (norm_nonneg _) hpr).mp <| by
        rw [WspSpace.norm_rpow_eq_add hp_top u]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    have hsem : gagliardoSeminorm s₁ p.toReal Ω u.toLp ≤
        gagliardoSeminorm s₂ p.toReal Ω u.toLp + hEx.choose * ‖u.toLp‖ := by
      have hbound := (hC.2 Ω u.toLp (Lp.aestronglyMeasurable u.toLp).aemeasurable).trans_eq
        (congrArg (fun q ↦ eGagliardoSeminorm s₂ p.toReal Ω u.toLp +
          ENNReal.ofReal hEx.choose * eLpNorm (u.toLp : E → ℝ) q (volume.restrict Ω))
          (ENNReal.ofReal_toReal hp_top))
      have hmul_fin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := hEx.choose))
        (Lp.memLp u.toLp).eLpNorm_lt_top.ne
      have hreal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨u.eGagliardoSeminorm_ne_top hp0 hp_top, hmul_fin⟩) hbound
      rwa [ENNReal.toReal_add (u.eGagliardoSeminorm_ne_top hp0 hp_top) hmul_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.1.le, ← Lp.norm_def] at hreal
    have hfu_le : ‖f u‖ ≤ ‖u.toLp‖ + gagliardoSeminorm s₁ p.toReal Ω u.toLp := by
      rw [WspSpace.norm_eq_jetₗ, WithLp.prod_norm_eq_add hpr, WspSpace.fst_jetₗ,
        WspSpace.snd_jetₗ, WspSpace.norm_diffLp hp0 hp_top]
      have hsub := Real.rpow_add_le_add_rpow
        (Real.rpow_nonneg (norm_nonneg (f u).toLp) p.toReal)
        (Real.rpow_nonneg (gagliardoSeminorm_nonneg s₁ p.toReal Ω (f u).toLp) p.toReal)
        (one_div_pos.mpr hpr).le (div_le_one_of_le₀ hpr1 hpr.le)
      rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (gagliardoSeminorm_nonneg _ _ _ _),
        mul_one_div_cancel hpr.ne', Real.rpow_one, Real.rpow_one] at hsub
      simpa [f] using hsub
    calc ‖f u‖ ≤ ‖u.toLp‖ + (gagliardoSeminorm s₂ p.toReal Ω u.toLp + hEx.choose * ‖u.toLp‖) :=
          hfu_le.trans (add_le_add_right hsem _)
      _ ≤ ‖u‖ + (‖u‖ + hEx.choose * ‖u‖) :=
          add_le_add h1 (add_le_add h2 (mul_le_mul_of_nonneg_left h1 hC.1.le))
      _ = (2 + hEx.choose) * ‖u‖ := by ring

@[simp, grind =] theorem WspSpace.toLp_embedOfLe [Nontrivial E] {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (hs : s₁ ≤ s₂) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (Ω : Set E) (u : WspSpace s₂ p Ω) :
    (WspSpace.embedOfLe hs₁ hs hp_top Ω u).toLp = u.toLp := by simp [WspSpace.embedOfLe]

/-! ### Section 7: Fractional Poincaré Inequality on Bounded Sets, Balls & Cubes -/

private theorem ae_mem_closure_restrict (Ω : Set E) : ∀ᵐ x ∂volume.restrict Ω, x ∈ closure Ω := by
  rw [ae_iff]; change (volume.restrict Ω) (closure Ω)ᶜ = 0
  rw [Measure.restrict_apply isClosed_closure.measurableSet.compl,
    show (closure Ω)ᶜ ∩ Ω = ∅ from
      Set.eq_empty_of_forall_notMem fun _ ⟨h, hx⟩ ↦ h (subset_closure hx), measure_empty]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem diam_closure_le {Ω : Set E} {D : ℝ} (hdiam : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D) :
    ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D := by
  have h1 : ∀ x ∈ Ω, closure Ω ⊆ closedBall x D := fun x hx ↦
    closure_minimal (fun y hy ↦ by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hdiam x hx y hy) isClosed_closedBall
  intro x hx y hy
  simpa [mem_closedBall, dist_eq_norm] using closure_minimal (fun z hz ↦ by
    have hz' : y ∈ closedBall z D := h1 z hz hy; rwa [mem_closedBall, dist_comm] at hz')
    isClosed_closedBall hx

/-- Fractional Poincaré inequality on an arbitrary bounded set `Ω` with `0 < volume Ω < ⊤` and
diameter bound `D` (`1 ≤ p`, `0 < s`). -/
theorem eLpNorm_sub_setAverage_le {s p D : ℝ} (hs : 0 < s) (hp : 1 ≤ p)
    {Ω : Set E} (hΩ_pos : 0 < (volume : Measure E) Ω) (hΩ_top : (volume : Measure E) Ω < ⊤)
    (hdiam : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D) {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) (volume.restrict Ω)) :
    eLpNorm (fun x ↦ u x - ⨍ y in Ω, u y ∂volume) (ENNReal.ofReal p) (volume.restrict Ω) ≤
      (ENNReal.ofReal D ^ ((Module.finrank ℝ E : ℝ) + s * p) / volume Ω) ^ (1 / p) *
        eGagliardoSeminorm s p Ω u := by
  set μ : Measure E := volume.restrict Ω
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩ_top⟩
  have : NeZero μ := ⟨fun h ↦ hΩ_pos.ne' (by
    simpa [μ] using congrArg (fun m : Measure E ↦ m Set.univ) h)⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hu_int : Integrable u μ :=
    hu.integrable (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp)
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos hΩ_pos.ne' hΩ_top.ne
  have hpoint : ∀ x : E, ‖u x - ⨍ y in Ω, u y ∂volume‖ₑ ^ p ≤
      (volume Ω)⁻¹ * ∫⁻ y in Ω, ‖u x - u y‖ₑ ^ p ∂volume := fun x ↦ by
    have hdiff_int : Integrable (fun y ↦ u x - u y) μ := (integrable_const (u x)).sub hu_int
    have hnorm_pow_int : Integrable (fun y ↦ ‖u x - u y‖ ^ p) μ := by
      have h := ((memLp_const (u x)).sub hu).integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hp0.le] at h
    have hsub_avg : u x - ⨍ y in Ω, u y ∂volume = ⨍ y in Ω, (u x - u y) ∂volume := by
      rw [average_eq, average_eq, integral_sub (integrable_const (u x)) hu_int, integral_const]
      simp only [μ, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
      rw [mul_sub, inv_mul_cancel_left₀ (show (volume Ω).toReal ≠ 0 from hvol_pos.ne')]
    have hnorm_avg : ‖u x - ⨍ y in Ω, u y ∂volume‖ ≤ ⨍ y in Ω, ‖u x - u y‖ ∂volume := by
      rw [hsub_avg, average_eq, average_eq]
      simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, norm_mul,
        Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
        (inv_nonneg.mpr ENNReal.toReal_nonneg)
    have hreal : ‖u x - ⨍ y in Ω, u y ∂volume‖ ^ p ≤
        (volume.real Ω)⁻¹ * ∫ y in Ω, ‖u x - u y‖ ^ p ∂volume :=
      (Real.rpow_le_rpow (norm_nonneg _) hnorm_avg hp0.le).trans
        (((convexOn_rpow hp).map_average_le (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le)
          isClosed_Ici (ae_of_all _ fun _ ↦ norm_nonneg _) hdiff_int.norm hnorm_pow_int).trans_eq
          (by simp [μ, average_eq, Measure.real]))
    have hofReal := ENNReal.ofReal_le_ofReal hreal
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm,
      ENNReal.ofReal_mul (inv_nonneg.mpr hvol_pos.le), ENNReal.ofReal_inv_of_pos hvol_pos,
      Measure.real, ENNReal.ofReal_toReal hΩ_top.ne,
      ofReal_integral_eq_lintegral_ofReal hnorm_pow_int
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at hofReal
    exact hofReal.trans_eq (congrArg _ (lintegral_congr fun y ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]))
  set α : ℝ := (Module.finrank ℝ E : ℝ) + s * p
  have hα_nonneg : 0 ≤ α := by positivity
  have hdiam_cl := diam_closure_le hdiam
  have hker : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖u x - u y‖ₑ ^ p ≤
      ENNReal.ofReal D ^ α * (‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ α) := fun x hx y hy ↦ by
    rcases eq_or_ne x y with rfl | hxy
    · simp [ENNReal.zero_rpow_of_pos hp0]
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hden_ne0 : ‖x - y‖ₑ ^ α ≠ 0 := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos]
        exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpos α)).ne'
      calc ‖u x - u y‖ₑ ^ p = ‖x - y‖ₑ ^ α * (‖u x - u y‖ₑ ^ p / ‖x - y‖ₑ ^ α) := by
            rw [mul_comm, ENNReal.div_mul_cancel hden_ne0
              (ENNReal.rpow_ne_top_of_nonneg hα_nonneg eNorm_lt_top.ne)]
        _ ≤ _ := mul_le_mul_left (ENNReal.rpow_le_rpow
            (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hdiam_cl x hx y hy))
            hα_nonneg) _
  have hmeas_sub : AEStronglyMeasurable (fun x ↦ u x - ⨍ y in Ω, u y ∂volume) μ :=
    hu.aestronglyMeasurable.sub aestronglyMeasurable_const
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hmeas_sub,
    ENNReal.toReal_ofReal hp0.le, eGagliardoSeminorm_eq_gagliardoEnergy_rpow,
    ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le]
  refine ENNReal.rpow_le_rpow ?_ (one_div_pos.mpr hp0).le
  rw [TauCeti.gagliardoEnergy_def, mul_comm p s, div_eq_mul_inv, mul_comm _ (volume Ω)⁻¹, mul_assoc,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hα_nonneg ENNReal.ofReal_ne_top),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hΩ_pos.ne')]
  refine lintegral_mono_ae ((ae_mem_closure_restrict Ω).mono fun x hx ↦
    (hpoint x).trans (mul_le_mul_right ?_ _))
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hα_nonneg ENNReal.ofReal_ne_top)]
  exact lintegral_mono_ae ((ae_mem_closure_restrict Ω).mono fun y hy ↦ hker x hx y hy)

/-- Real-valued fractional Poincaré inequality on a bounded set `Ω` with diameter bound `D > 0`. -/
theorem toReal_eLpNorm_sub_setAverage_le {s p D : ℝ} (hs : 0 < s) (hp : 1 ≤ p) (hD : 0 < D)
    {Ω : Set E} (hΩ_pos : 0 < (volume : Measure E) Ω) (hΩ_top : (volume : Measure E) Ω < ⊤)
    (hdiam : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖x - y‖ ≤ D) {u : E → ℝ} (hu : MemWsp s p Ω u) :
    (eLpNorm (fun x ↦ u x - ⨍ y in Ω, u y ∂volume) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
      (D ^ ((Module.finrank ℝ E : ℝ) + s * p) / volume.real Ω) ^ (1 / p) *
        gagliardoSeminorm s p Ω u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hp0).le
      (ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
        hΩ_pos.ne')) hu.2) (eLpNorm_sub_setAverage_le hs hp hΩ_pos hΩ_top hdiam hu.1)
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_div, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hD.le, ← gagliardoSeminorm_def] at hreal

/-- Fractional Poincaré inequality on a Euclidean ball `Metric.ball x₀ R` (`0 < R`) with sharp
`R ^ s` scaling and explicit center- and radius-independent constant. -/
theorem toReal_eLpNorm_sub_setAverage_ball_le {s p R : ℝ} (hs : 0 < s) (hp : 1 ≤ p) (hR : 0 < R)
    (x₀ : E) {u : E → ℝ} (hu : MemWsp s p (ball x₀ R) u) :
    (eLpNorm (fun x ↦ u x - ⨍ y in ball x₀ R, u y ∂volume)
        (ENNReal.ofReal p) (volume.restrict (ball x₀ R))).toReal ≤
      (2 ^ ((Module.finrank ℝ E : ℝ) + s * p) / volume.real (ball (0 : E) 1)) ^ (1 / p) *
        R ^ s * gagliardoSeminorm s p (ball x₀ R) u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hv1_pos : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩).ne'
      measure_ball_lt_top.ne
  have hdiam : ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ‖x - y‖ ≤ 2 * R := fun x hx y hy ↦ by
    have h := dist_triangle x x₀ y
    rw [dist_eq_norm] at h; rw [mem_ball] at hx hy; linarith [dist_comm x₀ y]
  have hbase := toReal_eLpNorm_sub_setAverage_le hs hp (by positivity : 0 < 2 * R)
    (isOpen_ball.measure_pos volume ⟨x₀, mem_ball_self hR⟩) measure_ball_lt_top hdiam hu
  have hvol :
      volume.real (ball x₀ R) = R ^ (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) := by
    rw [Measure.real, Measure.real, Measure.addHaar_ball_of_pos volume x₀ hR,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Real.rpow_natCast]
  rwa [show ((2 * R) ^ ((Module.finrank ℝ E : ℝ) + s * p) / volume.real (ball x₀ R)) ^ (1 / p) =
      (2 ^ ((Module.finrank ℝ E : ℝ) + s * p) / volume.real (ball (0 : E) 1)) ^ (1 / p) * R ^ s by
    rw [hvol, Real.mul_rpow zero_le_two hR.le, Real.rpow_add hR,
      show 2 ^ ((Module.finrank ℝ E : ℝ) + s * p) * (R ^ (Module.finrank ℝ E : ℝ) * R ^ (s * p)) /
        (R ^ (Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1)) =
        (2 ^ ((Module.finrank ℝ E : ℝ) + s * p) / volume.real (ball (0 : E) 1)) * R ^ (s * p) by
          field_simp [(Real.rpow_pos_of_pos hR _).ne', hv1_pos.ne'],
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le,
      show s * p * (1 / p) = s by field_simp [hp0.ne']]] at hbase

/-- Open `ℓ^∞`-cube of center `x₀` and half-side-length `r` in `EuclideanSpace ℝ (Fin d)`. -/
def openCube {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, |x i - x₀ i| < r}

theorem openCube_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    openCube x₀ r = {x | ∀ i, |x i - x₀ i| < r} := by rfl

@[simp, grind =] theorem mem_openCube_iff {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : x ∈ openCube x₀ r ↔ ∀ i, |x i - x₀ i| < r := Iff.rfl

/-- Exact Lebesgue volume of `openCube x₀ r` (`0 ≤ r`): `(2 * r) ^ d`. -/
theorem volume_openCube {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (openCube x₀ r) =
      ENNReal.ofReal ((2 * r) ^ d) := by
  have hpre : (WithLp.toLp 2) ⁻¹' openCube x₀ r =
      Set.univ.pi fun i ↦ Set.Ioo (x₀ i - r) (x₀ i + r) := by
    ext v; simp only [Set.mem_preimage, mem_openCube_iff, Set.mem_univ_pi, Set.mem_Ioo,
      abs_sub_lt_iff]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmeas_cube : MeasurableSet (openCube x₀ r) := by
    rw [openCube_def, show {x : EuclideanSpace ℝ (Fin d) | ∀ i, |x i - x₀ i| < r} =
      ⋂ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x i - x₀ i| < r} by ext; simp]
    exact MeasurableSet.iInter fun i ↦
      (isOpen_lt (((PiLp.continuous_apply 2 _ i).sub continuous_const).abs)
        continuous_const).measurableSet
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hmeas_cube.nullMeasurableSet, hpre,
    volume_pi, Measure.pi_pi]
  simp only [Real.volume_Ioo, show ∀ i : Fin d, x₀ i + r - (x₀ i - r) = 2 * r from fun _ ↦ by ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- Fractional Poincaré inequality on an open cube `openCube x₀ r` (`1 ≤ d`, `0 < r`) with sharp
`r ^ s` scaling and explicit center- and radius-independent constant. -/
theorem toReal_eLpNorm_sub_setAverage_openCube_le {d : ℕ} (hd : 1 ≤ d) {s p r : ℝ} (hs : 0 < s)
    (hp : 1 ≤ p) (hr : 0 < r) (x₀ : EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemWsp s p (openCube x₀ r) u) :
    (eLpNorm (fun x ↦ u x - ⨍ y in openCube x₀ r, u y ∂volume)
        (ENNReal.ofReal p) (volume.restrict (openCube x₀ r))).toReal ≤
      (2 ^ s * Real.sqrt d ^ ((d : ℝ) / p + s)) * r ^ s *
        gagliardoSeminorm s p (openCube x₀ r) u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  have hvol_eq := volume_openCube x₀ hr.le
  have hdiam : ∀ x ∈ openCube x₀ r, ∀ y ∈ openCube x₀ r, ‖x - y‖ ≤ 2 * Real.sqrt d * r := by
    intro x hx y hy; rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
    calc ∑ i : Fin d, ‖(x - y) i‖ ^ 2
        ≤ ∑ _i : Fin d, (2 * r) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hab : |x i - y i| ≤ 2 * r := by
            have := abs_add_le (x i - x₀ i) (x₀ i - y i)
            rw [show (x i - x₀ i) + (x₀ i - y i) = x i - y i by ring,
              abs_sub_comm (x₀ i) (y i)] at this; linarith [hx i, hy i]
          simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg (x i - y i)]) hab
      _ = (2 * Real.sqrt d * r) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]; ring
  have hbase := toReal_eLpNorm_sub_setAverage_le hs hp (by positivity : 0 < 2 * Real.sqrt d * r)
    (by rw [hvol_eq]; exact ENNReal.ofReal_pos.mpr (by positivity))
    (by rw [hvol_eq]; exact ENNReal.ofReal_lt_top) hdiam hu
  rw [finrank_euclideanSpace_fin, Measure.real, hvol_eq,
    ENNReal.toReal_ofReal (by positivity)] at hbase
  rwa [show ((2 * Real.sqrt d * r) ^ ((d : ℝ) + s * p) / (2 * r) ^ d) ^ (1 / p) =
      (2 ^ s * Real.sqrt d ^ ((d : ℝ) / p + s)) * r ^ s by
    have hnum : (2 * Real.sqrt d * r) ^ ((d : ℝ) + s * p) =
        ((2 * r) ^ d) * (2 ^ (s * p) * Real.sqrt d ^ ((d : ℝ) + s * p) * r ^ (s * p)) := by
      rw [mul_right_comm, Real.mul_rpow (by positivity) hsq_pos.le, Real.rpow_add (by positivity),
        Real.rpow_natCast, Real.mul_rpow zero_le_two hr.le]; ring
    rw [hnum, mul_div_cancel_left₀ _ (by positivity),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hsq_pos.le _),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hsq_pos.le, ← Real.rpow_mul hr.le,
      show s * p * (1 / p) = s by field_simp [hp0.ne'],
      show ((d : ℝ) + s * p) * (1 / p) = (d : ℝ) / p + s by field_simp [hp0.ne']]] at hbase

/-! ### Section 8: Non-Vacuity & Sharpness Witnesses -/

private theorem radialCutoff_slice_le {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp : 1 ≤ p) (x : E) :
    ∫⁻ y, ‖MeasureTheory.radialCutoff (E := E) 1 x - MeasureTheory.radialCutoff 1 y‖ₑ ^ p /
        ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume ≤
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) *
        ((1 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + ((1 - s) * p - (Module.finrank ℝ E : ℝ))) /
          ((Module.finrank ℝ E : ℝ) + ((1 - s) * p - (Module.finrank ℝ E : ℝ))))) +
      ∫⁻ h in (closedBall (0 : E) 1)ᶜ,
        ENNReal.ofReal (‖h‖ ^ (-((Module.finrank ℝ E : ℝ) + s * p))) ∂volume := by
  set f : E → ℝ := MeasureTheory.radialCutoff (E := E) 1
  set n : ℝ := (Module.finrank ℝ E : ℝ); have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [← lintegral_add_compl _ (isClosed_closedBall (x := x) (ε := 1)).measurableSet]
  refine add_le_add ?_ ?_
  · calc ∫⁻ y in closedBall x 1, ‖f x - f y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + p * s) ∂volume
        ≤ ∫⁻ y in closedBall x 1, ‖x - y‖ₑ ^ ((1 - s) * p - n) ∂volume :=
          lintegral_mono fun y ↦ by
            rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | hpos
            · obtain rfl : x = y := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
              simp [ENNReal.zero_rpow_of_pos hp0]
            · have hlip : ‖f x - f y‖ₑ ≤ ‖x - y‖ₑ := by
                rw [Real.eNorm_eq_ofReal_abs, ← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (by
                  simpa using MeasureTheory.abs_radialCutoff_sub_le one_pos x y)
              refine (ENNReal.div_le_div_right (ENNReal.rpow_le_rpow hlip hp0.le) _).trans_eq ?_
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_rpow_of_pos hpos,
                ENNReal.ofReal_rpow_of_pos hpos,
                ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hpos _), ← Real.rpow_sub hpos]
              congr 2; ring
      _ = _ := TauCeti.setLIntegral_closedBall_enorm_sub_rpow (mu := volume)
            (by nlinarith : -n < (1 - s) * p - n) zero_le_one x
  · calc ∫⁻ y in (closedBall x 1)ᶜ, ‖f x - f y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + p * s) ∂volume
        ≤ ∫⁻ y in (closedBall x 1)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-(n + s * p))) ∂volume :=
          lintegral_mono fun y ↦ by
            rw [mul_comm p s, enorm_sub_rpow_div_eq_mul_gagliardoWeight s hp0, gagliardoWeight_def]
            have hdiff_le : ‖f x - f y‖ₑ ≤ 1 := by
              rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (abs_le.mpr
                ⟨by linarith [MeasureTheory.radialCutoff_nonneg (E := E) 1 x,
                      MeasureTheory.radialCutoff_le_one (E := E) 1 y],
                 by linarith [MeasureTheory.radialCutoff_le_one (E := E) 1 x,
                      MeasureTheory.radialCutoff_nonneg (E := E) 1 y]⟩)
            exact (mul_le_mul_right ((ENNReal.rpow_le_rpow hdiff_le hp0.le).trans_eq
              (ENNReal.one_rpow p)) _).trans_eq (mul_one _)
      _ ≤ _ := by simpa only [Set.univ_inter] using lintegral_compl_closedBall_sub_le (s * p) x univ

private theorem memWsp_radialCutoff_one [Nontrivial E] {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hp : 1 ≤ p) : MemWsp s p Set.univ (MeasureTheory.radialCutoff (E := E) 1) := by
  set f : E → ℝ := MeasureTheory.radialCutoff (E := E) 1
  set n : ℝ := (Module.finrank ℝ E : ℝ); have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨by rw [Measure.restrict_univ]
             exact (MeasureTheory.continuous_radialCutoff 1).memLp_of_hasCompactSupport
               (MeasureTheory.hasCompactSupport_radialCutoff one_pos),
    (eGagliardoSeminorm_ne_top_iff_gagliardoEnergy_ne_top s hp0 Set.univ f).mpr ?_⟩
  set M : ℝ≥0∞ := ENNReal.ofReal (n * volume.real (ball (0 : E) 1) *
      ((1 : ℝ) ^ (n + ((1 - s) * p - n)) / (n + ((1 - s) * p - n)))) +
    ∫⁻ h in (closedBall (0 : E) 1)ᶜ, ENNReal.ofReal (‖h‖ ^ (-(n + s * p))) ∂volume
  have hM_lt : M < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, tail_lintegral_norm_rpow_lt_top (mul_pos hs0 hp0)⟩
  set B : Set E := ball (0 : E) 2; have hB : MeasurableSet B := isOpen_ball.measurableSet
  have hG_m : Measurable (fun z : E × E ↦ ‖f z.1 - f z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ (n + p * s)) :=
    ((((MeasureTheory.continuous_radialCutoff 1).measurable.comp measurable_fst).sub
      ((MeasureTheory.continuous_radialCutoff 1).measurable.comp measurable_snd)).eNorm.pow_const
      p).div (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
  have hpart : ∫⁻ x in B, ∫⁻ y, ‖f x - f y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + p * s) ∂volume ∂volume ≤
      volume B * M := (lintegral_mono fun x ↦ radialCutoff_slice_le hs0 hs1 hp x).trans
    (by rw [lintegral_const, Measure.restrict_apply_univ, mul_comm])
  have hcomp : ∫⁻ x in Bᶜ, ∫⁻ y, ‖f x - f y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + p * s) ∂volume ∂volume ≤
      volume B * M := by
    have hinner : ∀ x ∈ Bᶜ, ∫⁻ y, ‖f x - f y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + p * s) ∂volume =
        ∫⁻ y in B, ‖f x - f y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + p * s) ∂volume := fun x hx ↦ by
      have hfx : f x = 0 :=
        MeasureTheory.radialCutoff_eq_zero_of_notMem_ball one_pos (by simpa [B] using hx)
      rw [← lintegral_add_compl _ hB, (setLIntegral_congr_fun hB.compl fun y hy ↦ by
        have hfy : f y = 0 :=
          MeasureTheory.radialCutoff_eq_zero_of_notMem_ball one_pos (by simpa [B] using hy)
        simp [hfx, hfy, ENNReal.zero_rpow_of_pos hp0]).trans lintegral_zero, add_zero]
    calc ∫⁻ x in Bᶜ, ∫⁻ y, ‖f x - f y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + p * s) ∂volume ∂volume
        = ∫⁻ x in Bᶜ, ∫⁻ y in B, ‖f x - f y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + p * s) ∂volume ∂volume :=
          setLIntegral_congr_fun hB.compl hinner
      _ ≤ ∫⁻ x, ∫⁻ y in B, ‖f x - f y‖ₑ ^ p / ‖x - y‖ₑ ^ (n + p * s) ∂volume ∂volume :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ y in B, ∫⁻ x, ‖f y - f x‖ₑ ^ p / ‖y - x‖ₑ ^ (n + p * s) ∂volume ∂volume := by
          rw [lintegral_lintegral_swap hG_m.aemeasurable]
          exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ by simp only [eNorm_sub_rev]
      _ ≤ volume B * M := hpart
  have htot : TauCeti.gagliardoEnergy p s Set.univ f ≤ volume B * M + volume B * M := by
    rw [TauCeti.gagliardoEnergy_def, Measure.restrict_univ, ← lintegral_add_compl _ hB]
    exact add_le_add hpart hcomp
  exact (lt_of_le_of_lt htot (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top measure_ball_lt_top hM_lt,
     ENNReal.mul_lt_top measure_ball_lt_top hM_lt⟩)).ne

/-- Non-vacuity witness: for every `0 < s < 1` and `1 ≤ p < ∞`, there exists a non-constant
element of `WspSpace s p Set.univ` with strictly positive extended and real Gagliardo seminorms. -/
theorem exists_wspSpace_univ_seminorm_pos [Nontrivial E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    ∃ u : WspSpace s p (Set.univ : Set E),
      0 < eGagliardoSeminorm s p.toReal (Set.univ : Set E) u.toLp ∧
      0 < gagliardoSeminorm s p.toReal (Set.univ : Set E) u.toLp := by
  have hp1 : 1 ≤ p := Fact.out; have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hpr1 : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp_top hp1
  set f : E → ℝ := MeasureTheory.radialCutoff (E := E) 1
  have hmem : MemWsp s p.toReal Set.univ f := memWsp_radialCutoff_one hs0 hs1 hpr1
  have hlp : MemLp f p (volume.restrict Set.univ) := by
    simpa [ENNReal.ofReal_toReal hp_top] using hmem.1
  let v : Lp ℝ p (volume.restrict Set.univ) := hlp.toLp f
  have hveq : (v : E → ℝ) =ᵐ[volume.restrict Set.univ] f := hlp.coeFn_toLp
  have hfin : eGagliardoSeminorm s p.toReal Set.univ v ≠ ⊤ := by
    rw [eGagliardoSeminorm_congr_ae hveq]; exact hmem.2
  refine ⟨WspSpace.mkOfFinite hp0 hp_top v hfin, ?_⟩
  have hpos_e : 0 < eGagliardoSeminorm s p.toReal Set.univ v := by
    rw [eGagliardoSeminorm_congr_ae hveq, eGagliardoSeminorm_def]
    refine ENNReal.rpow_pos ?_ (by rw [mul_comm s p.toReal, ← TauCeti.gagliardoEnergy_def]; exact
      (eGagliardoSeminorm_ne_top_iff_gagliardoEnergy_ne_top s hpr Set.univ f).mp hmem.2)
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); set e : E := ‖v₀‖⁻¹ • v₀
    have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
    set B₁ : Set E := ball (0 : E) 1; set B₂ : Set E := ball ((3 : ℝ) • e) (1 / 2)
    set c₀ : ℝ≥0∞ := 1 / ENNReal.ofReal ((9 / 2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + s * p.toReal))
    have hB₁ : 0 < volume B₁ := isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩
    have hB₂ : 0 < volume B₂ :=
      isOpen_ball.measure_pos volume ⟨(3 : ℝ) • e, mem_ball_self (by norm_num)⟩
    have hc₀ : 0 < c₀ := ENNReal.div_pos one_ne_zero ENNReal.ofReal_ne_top
    refine lt_of_lt_of_le (ENNReal.mul_pos hB₁.ne' (ENNReal.mul_pos hB₂.ne' hc₀.ne').ne') ?_
    calc volume B₁ * (volume B₂ * c₀) = ∫⁻ _x in B₁, ∫⁻ _y in B₂, c₀ ∂volume ∂volume := by
            simp only [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ ≤ ∫⁻ x in B₁, ∫⁻ y in B₂,
            ‖f x - f y‖ₑ ^ p.toReal / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + s * p.toReal)
              ∂volume ∂volume :=
            setLIntegral_mono' isOpen_ball.measurableSet fun x hx ↦
              setLIntegral_mono' isOpen_ball.measurableSet fun y hy ↦ by
                have h3e : ‖(3 : ℝ) • e‖ = 3 := by
                  rw [norm_smul, Real.norm_of_nonneg (by norm_num), he, mul_one]
                have hfx : f x = 1 := MeasureTheory.radialCutoff_eq_one_of_mem_ball one_pos hx
                have hfy : f y = 0 := MeasureTheory.radialCutoff_eq_zero_of_le_norm one_pos <| by
                  have htri := norm_sub_norm_le ((3 : ℝ) • e) y
                  rw [norm_sub_rev] at htri; rw [mem_ball, dist_eq_norm] at hy; linarith
                have hdist : ‖x - y‖ ≤ 9 / 2 := by
                  rw [mem_ball, dist_zero_right] at hx; rw [mem_ball, dist_eq_norm] at hy
                  have hy_le := norm_add_le (y - (3 : ℝ) • e) ((3 : ℝ) • e)
                  rw [sub_add_cancel] at hy_le; linarith [norm_sub_le x y]
                rw [hfx, hfy, sub_zero, eNorm_one, ENNReal.one_rpow]
                refine ENNReal.div_le_div_left ?_ 1
                rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 9 / 2)]
                exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdist) (by positivity)
      _ ≤ _ := (lintegral_mono_set (subset_univ B₁)).trans
            (lintegral_mono fun _ ↦ lintegral_mono_set (subset_univ B₂))
  exact ⟨hpos_e, by rw [gagliardoSeminorm_def]; exact ENNReal.toReal_pos hpos_e.ne' hfin⟩

/-- Non-membership of any nonzero constant function in `W^{s,p}(E)` (`0 < p`). -/
theorem not_memWsp_const_univ [Nontrivial E] {s p c : ℝ} (hp : 0 < p) (hc : c ≠ 0) :
    ¬ MemWsp s p (Set.univ : Set E) (fun _ ↦ c) := by
  rw [memWsp_iff_tauCeti s hp]; exact TauCeti.not_memWsp_const_univ hp hc

/-- Constant functions on bounded subsets yield `WspSpace` elements with zero seminorm. -/
theorem exists_wspSpace_const_of_isBounded {s : ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    {Ω : Set E} (hb : Bornology.IsBounded Ω) (c : ℝ) :
    ∃ u : WspSpace s p Ω, (u.toLp : E → ℝ) =ᵐ[volume.restrict Ω] (fun _ ↦ c) ∧
      eGagliardoSeminorm s p.toReal Ω u.toLp = 0 := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hlp : MemLp (fun _ : E ↦ c) p (volume.restrict Ω) := by
    simpa [ENNReal.ofReal_toReal hp_top] using
      (memWsp_const_of_measure_lt_top s hpr hb.measure_lt_top c).1
  let v : Lp ℝ p (volume.restrict Ω) := hlp.toLp (fun _ ↦ c)
  have hveq : (v : E → ℝ) =ᵐ[volume.restrict Ω] fun _ ↦ c := hlp.coeFn_toLp
  have hsem0 : eGagliardoSeminorm s p.toReal Ω v = 0 := by
    rw [eGagliardoSeminorm_congr_ae hveq, eGagliardoSeminorm_const s hpr]
  exact ⟨WspSpace.mkOfFinite hp0 hp_top v (by rw [hsem0]; exact ENNReal.zero_ne_top), hveq, hsem0⟩
end Main
end FractionalSobolev

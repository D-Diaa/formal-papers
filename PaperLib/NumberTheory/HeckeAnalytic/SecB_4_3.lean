/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_3.ArchimedeanComplex
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_3.ArchimedeanReal
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_3.NonArchimedean
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_3.RealPrincipalValue
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic

import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_3.PadicWitness

/-!
# Local Fourier Transform of `log |·|_v` for a Number Field (Section B.4.3)

Unified public interface for Section B.4.3 (*Fourier transform of `log |·|_v`*) across every place
`v : TauCeti.GlobalNumberFields.Place F` of a number field `F`:

* Non-Archimedean places (`Sum.inl v`): Proposition B.4.3.1 (`localLogNormQuot`,
  `localMulAction`, `localLogFourierPairing_adicCompletion_localMulAction`,
  `localLogFourierPairing_adicCompletion_of_mem_puncturedLocalSchwartz_haar`,
  `eq_localLogNormQuot_of_pairing_eq`, and concrete `ℚ_[p]`/`ℚ_[2]` witnesses).
* Real Archimedean places (`Sum.inr v` with `v.IsReal`): Proposition B.4.3.2 (1)
  (`realPrincipalValue`, `realLogFourierPairing`, `realLogFourierPairing_eq_principalValue`,
  `tendsto_neg_half_realPrincipalValue_sub_eq_realLogFourierPairing`,
  `realPlaceLogFourierPairing_eq_principalValue`, `tendsto_realPlaceLogFourierPairing`, and
  concrete self-dual Gaussian witness on `ℝ`).
* Complex Archimedean places (`Sum.inr v` with `v.IsComplex`): Proposition B.4.3.2 (2)
  (`complexPrincipalValue`, `complexLogFourierPairing`,
  `complexLogFourierPairing_eq_principalValue`, `tendsto_complexLogFourierPairing`,
  `complexPlace_logFourierPairing_eq_principalValue`, `tendsto_complexPlace_logFourierPairing`, and
  concrete self-dual Gaussian witness on `ℂ`).

## Main declarations

* `HeckeAnalytic.infinitePlaceLogNorm`,
  `HeckeAnalytic.infinitePlaceLogNorm_def`,
  `HeckeAnalytic.infinitePlaceLogNorm_of_isReal`,
  `HeckeAnalytic.infinitePlaceLogNorm_of_isComplex`:
  unified normalized logarithmic absolute value `log |x|_v` on `v.Completion`.
* `HeckeAnalytic.infinitePlaceWeilCutoffConstant`,
  `HeckeAnalytic.infinitePlaceWeilCutoffConstant_def`,
  `HeckeAnalytic.infinitePlaceWeilCutoffConstant_of_isReal`,
  `HeckeAnalytic.infinitePlaceWeilCutoffConstant_of_isComplex`:
  unified Weil distribution constant `[F_v : ℝ] * (log (2π) + γ)`.
* `HeckeAnalytic.archimedeanPlace_logFourierPairing_eq_principalValue`:
  Proposition B.4.3.2 unified across real and complex infinite places of `F`.
* `HeckeAnalytic.place_nonarchimedean_logFourierPairing`:
  Proposition B.4.3.1 for a finite place `v` of `F`.
* `HeckeAnalytic.exists_prop_B_4_3_2_complex_witness`,
  `HeckeAnalytic.exists_prop_B_4_3_rat_witnesses`:
  joint non-vacuity and exact constant/sign witnesses across `ℚ_[2]`, `ℝ`, and `ℂ`.

## Source correspondence

* Proposition B.4.3.1 (Section B.4.3): `place_nonarchimedean_logFourierPairing` and the
  `NonArchimedean` / `PadicWitness` modules.
* Proposition B.4.3.2 (1) (Section B.4.3): `realLogFourierPairing_eq_principalValue`,
  `tendsto_neg_half_realPrincipalValue_sub_eq_realLogFourierPairing`,
  `realPlaceLogFourierPairing_eq_principalValue`, `tendsto_realPlaceLogFourierPairing`, and
  `archimedeanPlace_logFourierPairing_eq_principalValue`.
* Proposition B.4.3.2 (2) (Section B.4.3): `complexLogFourierPairing_eq_principalValue`,
  `tendsto_complexLogFourierPairing`, `complexPlace_logFourierPairing_eq_principalValue`,
  `tendsto_complexPlace_logFourierPairing`, and
  `archimedeanPlace_logFourierPairing_eq_principalValue`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped FourierTransform NumberField SchwartzMap

namespace HeckeAnalytic

open TauCeti TauCeti.HeckeAnalytic

section InfinitePlaceBridge

variable {F : Type*} [Field F]

/-- The normalized logarithmic absolute value `log |x|_v` on the completion `v.Completion` at an
infinite place `v` of `F`, where `|x|_v = ‖x‖` if `v` is real and `|x|_v = ‖x‖ ^ 2` if `v` is
complex. -/
def infinitePlaceLogNorm (v : NumberField.InfinitePlace F) (x : v.Completion) : ℝ :=
  Real.log (NumberField.InfinitePlace.completionNormalizedAbsValue v x)

/-- Definitional formula for `infinitePlaceLogNorm`. -/
@[simp]
theorem infinitePlaceLogNorm_def (v : NumberField.InfinitePlace F) (x : v.Completion) :
    infinitePlaceLogNorm v x =
      Real.log (NumberField.InfinitePlace.completionNormalizedAbsValue v x) := by
  rfl

/-- At a real infinite place `v`, `infinitePlaceLogNorm v x = log ‖x‖`. -/
theorem infinitePlaceLogNorm_of_isReal {v : NumberField.InfinitePlace F} (hv : v.IsReal)
    (x : v.Completion) : infinitePlaceLogNorm v x = Real.log ‖x‖ := by
  rw [infinitePlaceLogNorm_def,
    NumberField.InfinitePlace.completionNormalizedAbsValue_of_isReal v hv]

/-- At a complex infinite place `v`, `infinitePlaceLogNorm v x = log (‖x‖ ^ 2)`. -/
theorem infinitePlaceLogNorm_of_isComplex {v : NumberField.InfinitePlace F} (hv : v.IsComplex)
    (x : v.Completion) : infinitePlaceLogNorm v x = Real.log (‖x‖ ^ 2) := by
  rw [infinitePlaceLogNorm_def,
    NumberField.InfinitePlace.completionNormalizedAbsValue_of_isComplex v hv]

/-- The universal Archimedean Weil constant `[F_v : ℝ] * (log (2π) + γ)` appearing as the
coefficient of `f 0` in Proposition B.4.3.2 (`log (2π) + γ` when `v` is real and
`2 * (log (2π) + γ)` when `v` is complex). -/
def infinitePlaceWeilCutoffConstant (v : NumberField.InfinitePlace F) : ℂ :=
  ((v.mult : ℝ) : ℂ) * ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ)

/-- Definitional formula for `infinitePlaceWeilCutoffConstant`. -/
@[simp]
theorem infinitePlaceWeilCutoffConstant_def (v : NumberField.InfinitePlace F) :
    infinitePlaceWeilCutoffConstant v =
      ((v.mult : ℝ) : ℂ) * ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
  rfl

/-- At a real infinite place, `infinitePlaceWeilCutoffConstant v = log (2π) + γ`. -/
theorem infinitePlaceWeilCutoffConstant_of_isReal {v : NumberField.InfinitePlace F}
    (hv : v.IsReal) :
    infinitePlaceWeilCutoffConstant v =
      ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
  simp [hv.mult_eq_one]

/-- At a complex infinite place, `infinitePlaceWeilCutoffConstant v = 2 * (log (2π) + γ)`. -/
theorem infinitePlaceWeilCutoffConstant_of_isComplex {v : NumberField.InfinitePlace F}
    (hv : v.IsComplex) :
    infinitePlaceWeilCutoffConstant v =
      2 * ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
  simp [hv.mult_eq_two]

/-- **Proposition B.4.3.2** unified across real and complex infinite places `v` of `F`:
every infinite place is either real (with normalized factor `-1/2` and constant
`log (2π) + γ`) or complex (with normalized factor `-1/(2π)` and constant `2 (log (2π) + γ)`). -/
theorem archimedeanPlace_logFourierPairing_eq_principalValue
    (v : NumberField.InfinitePlace F)
    [MeasurableSpace v.Completion] [BorelSpace v.Completion] :
    (∃ hv : v.IsReal,
      let _ : NormedSpace ℝ v.Completion := realPlaceNormedSpace hv
      ∀ f : 𝓢(v.Completion, ℂ),
        realPlaceLogFourierPairing hv f =
          -(1 / 2 : ℂ) * realPlacePrincipalValue hv f -
            infinitePlaceWeilCutoffConstant v * f 0) ∨
    (∃ hv : v.IsComplex,
      ∀ f : 𝓢(ℂ, ℂ),
        ∫ x : v.Completion, (complexPlaceLogNorm x : ℂ) *
            complexLocalFourier f (complexPlaceEquiv hv x) ∂complexPlaceAddMeasure hv =
          -(1 / (2 * Real.pi : ℂ)) * complexPrincipalValue f -
            infinitePlaceWeilCutoffConstant v * f 0) := by
  rcases v.isReal_or_isComplex with hv | hv
  · refine Or.inl ⟨hv, fun f ↦ ?_⟩
    rw [infinitePlaceWeilCutoffConstant_of_isReal hv]
    exact realPlaceLogFourierPairing_eq_principalValue hv f
  · refine Or.inr ⟨hv, fun f ↦ ?_⟩
    rw [infinitePlaceWeilCutoffConstant_of_isComplex hv]
    exact complexPlace_logFourierPairing_eq_principalValue hv f

end InfinitePlaceBridge

section FinitePlaceBridge

variable {F : Type*} [Field F] [NumberField F]

/-- **Proposition B.4.3.1** at a finite place `v` of a number field `F`: for any smooth unitary
nontrivial additive character `ψ` with self-dual Haar measure `ν` on `F_v` and any multiplicative
Haar measure `μ` on `F_vˣ`, the logarithmic Fourier pairing satisfies both the `F_vˣ`-equivariance
law on `localSchwartz F_v` and the punctured Haar integral formula on
`puncturedLocalSchwartz F_v`. -/
theorem place_nonarchimedean_logFourierPairing
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    [MeasurableSpace (v.adicCompletion F)ˣ] [BorelSpace (v.adicCompletion F)ˣ]
    {ψ : AddChar (v.adicCompletion F) ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    {ν : Measure (v.adicCompletion F)} (hν : IsSelfDualAddHaar ψ ν)
    (μ : Measure (v.adicCompletion F)ˣ) [μ.IsHaarMeasure] :
    (∀ {f : v.adicCompletion F → ℂ}, f ∈ localSchwartz (v.adicCompletion F) →
      ∀ g : (v.adicCompletion F)ˣ,
        localLogFourierPairing ψ ν (localMulAction g f) = localLogFourierPairing ψ ν f -
          ((Real.log ‖(g : v.adicCompletion F)‖ /
            Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) * f 0) ∧
    (∀ {f : v.adicCompletion F → ℂ}, f ∈ puncturedLocalSchwartz (v.adicCompletion F) →
      localLogFourierPairing ψ ν f =
        -((μ.real (unitFiltration (v.adicCompletion F) 0 : Set (v.adicCompletion F)ˣ) : ℂ)⁻¹) *
          ∫ g : (v.adicCompletion F)ˣ, f g ∂μ) :=
  ⟨fun hf g ↦ localLogFourierPairing_adicCompletion_localMulAction v hν hf g,
   fun hf ↦ localLogFourierPairing_adicCompletion_of_mem_puncturedLocalSchwartz_haar
     v hψ hν μ hf⟩

end FinitePlaceBridge

section Witnesses

/-- **Concrete joint non-vacuity witness on `ℂ`:** on the self-dual Gaussian
`g(z) = exp(-2π ‖z‖²)`, `g 0 = 1`, `complexLocalFourier g = g`, and both
`complexLogFourierPairing g` and `complexPrincipalValue g` verify the exact constant and sign of
`complexLogFourierPairing_eq_principalValue`. -/
theorem exists_prop_B_4_3_2_complex_witness :
    ∃ g : 𝓢(ℂ, ℂ),
      g 0 = 1 ∧ complexLocalFourier g = g ∧
      complexLogFourierPairing g =
        -((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) ∧
      complexPrincipalValue g =
        -(2 * Real.pi : ℂ) *
          ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) ∧
      complexLogFourierPairing g =
        -(1 / (2 * Real.pi : ℂ)) * complexPrincipalValue g -
          2 * ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * g 0 := by
  have hb : 0 < ((2 * Real.pi : ℝ) : ℂ).re := by simpa using Real.two_pi_pos
  let g : 𝓢(ℂ, ℂ) := SchwartzMap.gaussian (V := ℂ) hb
  have hg0 : g 0 = 1 := by simp [g, SchwartzMap.gaussian_apply]
  have hFg : complexLocalFourier g = g := complexLocalFourier_gaussian_one hb
  have hPV : complexPrincipalValue g =
      -(2 * Real.pi : ℂ) * ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    simpa [g, Complex.ofReal_mul] using complexPrincipalValue_gaussian_two_pi hb
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hLg : complexLogFourierPairing g =
      -((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    rw [complexLogFourierPairing_eq_principalValue g, hPV, hg0]
    field_simp [h2pi]; ring
  exact ⟨g, hg0, hFg, hLg, hPV, complexLogFourierPairing_eq_principalValue g⟩

/-- **Combined Section B.4.3 non-vacuity witnesses** across the local fields `ℚ_[2]`, `ℝ`, and
`ℂ`, instantiating Proposition B.4.3.1 (punctured and equivariance evaluations on `ℚ_[2]`) and
Proposition B.4.3.2 (exact self-dual Gaussian evaluations on `ℝ` and `ℂ`). -/
theorem exists_prop_B_4_3_rat_witnesses :
    (let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
     let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]; have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
     let _ : MeasurableSpace ℚ_[2]ˣ := borel ℚ_[2]ˣ; have _ : BorelSpace ℚ_[2]ˣ := ⟨rfl⟩
     ∃ (ψ : AddChar ℚ_[2] ℂ) (ν : Measure ℚ_[2]) (f : ℚ_[2] → ℂ),
       IsSmoothUnitaryAddChar ψ ∧ IsSelfDualAddHaar ψ ν ∧ f ∈ puncturedLocalSchwartz ℚ_[2] ∧
       localLogNormQuot ℚ_[2] (2 : ℚ_[2]) = -1 ∧ localLogFourierPairing ψ ν f = -1 ∧
       localLogFourierPairing ψ ν f = - ∫ g : ℚ_[2]ˣ, f g ∂(localMulHaar ℚ_[2])) ∧
    (∃ g : 𝓢(ℝ, ℂ),
       g 0 = 1 ∧ 𝓕 g = g ∧
       realLogFourierPairing g =
         -(((Real.eulerMascheroniConstant + Real.log (4 * Real.pi)) / 2 : ℝ) : ℂ) ∧
       realPrincipalValue g =
         -((Real.log Real.pi + Real.eulerMascheroniConstant : ℝ) : ℂ) ∧
       realLogFourierPairing g =
         -(1 / 2 : ℂ) * realPrincipalValue g -
           ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * g 0) ∧
    (∃ g : 𝓢(ℂ, ℂ),
       g 0 = 1 ∧ complexLocalFourier g = g ∧
       complexLogFourierPairing g =
         -((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) ∧
       complexPrincipalValue g =
         -(2 * Real.pi : ℂ) *
           ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) ∧
       complexLogFourierPairing g =
         -(1 / (2 * Real.pi : ℂ)) * complexPrincipalValue g -
           2 * ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * g 0) :=
  ⟨exists_prop_B_4_3_1_witness_padic_two, exists_prop_B_4_3_2_real_witness,
    exists_prop_B_4_3_2_complex_witness⟩

end Witnesses

end HeckeAnalytic

module

public import PaperLib.Analysis.HarmonicAnalysis.BilinearHilbertCarleson.ExpandedTriTile
public import PaperLib.Analysis.HarmonicAnalysis.BilinearHilbertCarleson.Operator
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Unitary $2\pi$-Fourier Transform, Gabor Wave Packets, Stationary-Phase Symbols, and Tail Weights

This module develops harmonic-analytic building blocks for time-frequency decompositions on
$\mathbb{R}$: the unitary $2\pi$-normalized Fourier transform and its inverse, adapted
$L^2$-normalized Gabor frame atoms in frequency and time, stationary-phase multiplier symbols
and time-frequency correlation weights, and polynomial tail weights for intervals and expanded
tri-tiles.

## Main declarations

* **Unitary $2\pi$-Fourier transform**: `MeasureTheory.fourier2Pi`,
  `MeasureTheory.invFourier2Pi`, linearity, exact translation/modulation/dilation intertwinings,
  and $L^1 \to L^\infty$ bounds.
* **Adapted $L^2$-normalized Gabor atoms**: `MeasureTheory.gaborAtomFreq`,
  `MeasureTheory.gaborAtomTime`, exact pointwise modulus, $L^2$ norm preservation
  `MeasureTheory.eLpNorm_gaborAtomFreq_two`, frequency-support localization, exact time-domain
  wave-packet representation `MeasureTheory.gaborAtomTime_eq`, and non-vacuity.
* **Stationary-phase symbols and correlation weights**: `MeasureTheory.conjExponent`,
  `MeasureTheory.stationaryPhaseConst`, `MeasureTheory.bhcMultiplierFull`,
  `MeasureTheory.bhcMultiplierMain`, `MeasureTheory.phaseDecayWeight`, algebraic identities,
  non-vanishing of the stationary-phase constant, exact modulus, and measurability.
* **Interval and tri-tile polynomial tail weights**: `MeasureTheory.intervalTailWeight`,
  `MeasureTheory.ExpandedTriTile.tailWeight`, positivity, upper and lower interval bounds,
  order anti-monotonicity, continuity, and measurability.

## Axioms

All results in this module are proved using only standard Lean axioms.
-/

public section

namespace MeasureTheory

open Filter Set
open scoped Topology ENNReal NNReal

/-! ### Unitary $2\pi$-Fourier Transform -/

section Fourier2Pi

/-- The unitary $2\pi$-normalized Fourier transform
$\widehat{f}(\xi) := \int_{\mathbb{R}} f(x) e(-\xi x)\,dx$. -/
noncomputable def fourier2Pi (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, f x * ePhase (-(ξ * x))

/-- The inverse unitary $2\pi$-normalized Fourier transform
$\check{m}(x) := \int_{\mathbb{R}} m(\xi) e(\xi x)\,d\xi$. -/
noncomputable def invFourier2Pi (m : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ ξ : ℝ, m ξ * ePhase (ξ * x)

/-- Unfolding identity for `fourier2Pi`. -/
theorem fourier2Pi_def (f : ℝ → ℂ) (ξ : ℝ) :
    fourier2Pi f ξ = ∫ x : ℝ, f x * ePhase (-(ξ * x)) := by rfl

/-- Unfolding identity for `invFourier2Pi`. -/
theorem invFourier2Pi_def (m : ℝ → ℂ) (x : ℝ) :
    invFourier2Pi m x = ∫ ξ : ℝ, m ξ * ePhase (ξ * x) := by rfl

/-- The Fourier transform of the zero function vanishes. -/
@[simp] theorem fourier2Pi_zero (ξ : ℝ) : fourier2Pi 0 ξ = 0 := by
  simp [fourier2Pi_def]

/-- The inverse Fourier transform of the zero function vanishes. -/
@[simp] theorem invFourier2Pi_zero (x : ℝ) : invFourier2Pi 0 x = 0 := by
  simp [invFourier2Pi_def]

/-- Scalar homogeneity of `fourier2Pi`. -/
theorem fourier2Pi_smul (c : ℂ) (f : ℝ → ℂ) (ξ : ℝ) :
    fourier2Pi (c • f) ξ = c * fourier2Pi f ξ := by
  rw [fourier2Pi_def, fourier2Pi_def, ← integral_const_mul]
  congr 1 with x
  simp [mul_assoc]

/-- Scalar homogeneity of `invFourier2Pi`. -/
theorem invFourier2Pi_smul (c : ℂ) (m : ℝ → ℂ) (x : ℝ) :
    invFourier2Pi (c • m) x = c * invFourier2Pi m x := by
  rw [invFourier2Pi_def, invFourier2Pi_def, ← integral_const_mul]
  congr 1 with ξ
  simp [mul_assoc]

private lemma integrable_mul_ePhase_linear {f : ℝ → ℂ} (hf : Integrable f volume) (c : ℝ) :
    Integrable (fun x : ℝ ↦ f x * ePhase (c * x)) volume := by
  have hcont : Continuous (fun x : ℝ ↦ ePhase (c * x)) :=
    continuous_ePhase.comp (continuous_const.mul continuous_id)
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
  filter_upwards with x
  simp

/-- Additivity of `fourier2Pi` on integrable functions. -/
theorem fourier2Pi_add {f g : ℝ → ℂ} (hf : Integrable f volume) (hg : Integrable g volume)
    (ξ : ℝ) : fourier2Pi (f + g) ξ = fourier2Pi f ξ + fourier2Pi g ξ := by
  rw [fourier2Pi_def, fourier2Pi_def, fourier2Pi_def]
  have hf' : Integrable (fun x : ℝ ↦ f x * ePhase (-(ξ * x))) volume := by
    simpa [neg_mul] using integrable_mul_ePhase_linear hf (-ξ)
  have hg' : Integrable (fun x : ℝ ↦ g x * ePhase (-(ξ * x))) volume := by
    simpa [neg_mul] using integrable_mul_ePhase_linear hg (-ξ)
  rw [← integral_add hf' hg']
  congr 1 with x
  simp [add_mul]

/-- Additivity of `invFourier2Pi` on integrable functions. -/
theorem invFourier2Pi_add {m₁ m₂ : ℝ → ℂ} (hm₁ : Integrable m₁ volume) (hm₂ : Integrable m₂ volume)
    (x : ℝ) : invFourier2Pi (m₁ + m₂) x = invFourier2Pi m₁ x + invFourier2Pi m₂ x := by
  rw [invFourier2Pi_def, invFourier2Pi_def, invFourier2Pi_def]
  have hm₁' : Integrable (fun ξ : ℝ ↦ m₁ ξ * ePhase (ξ * x)) volume := by
    simpa [mul_comm] using integrable_mul_ePhase_linear hm₁ x
  have hm₂' : Integrable (fun ξ : ℝ ↦ m₂ ξ * ePhase (ξ * x)) volume := by
    simpa [mul_comm] using integrable_mul_ePhase_linear hm₂ x
  rw [← integral_add hm₁' hm₂']
  congr 1 with ξ
  simp [add_mul]

/-- Translation intertwining for `fourier2Pi`:
$\widehat{T_b f}(\xi) = e(-\xi b)\,\widehat{f}(\xi)$. -/
theorem fourier2Pi_translateOp (b : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    fourier2Pi (translateOp b f) ξ = ePhase (-(ξ * b)) * fourier2Pi f ξ := by
  rw [fourier2Pi_def, fourier2Pi_def, ← integral_const_mul]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun y : ℝ ↦ ePhase (-(ξ * b)) * (f y * ePhase (-(ξ * y)))) b
  rw [← hshift]
  congr 1 with x
  simp only [translateOp_apply]
  have hphase : ePhase (-(ξ * x)) = ePhase (-(ξ * b)) * ePhase (-(ξ * (x - b))) := by
    rw [← ePhase_add]; congr 1; ring
  rw [hphase]; ring

/-- Modulation intertwining for `fourier2Pi`:
$\widehat{M_c f}(\xi) = \widehat{f}(\xi - c)$. -/
theorem fourier2Pi_modulateOp (c : ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    fourier2Pi (modulateOp c f) ξ = fourier2Pi f (ξ - c) := by
  rw [fourier2Pi_def, fourier2Pi_def]
  congr 1 with x
  simp only [modulateOp_apply]
  have hphase : ePhase (c * x) * ePhase (-(ξ * x)) = ePhase (-((ξ - c) * x)) := by
    rw [← ePhase_add]; congr 1; ring
  calc ePhase (c * x) * f x * ePhase (-(ξ * x))
      = f x * (ePhase (c * x) * ePhase (-(ξ * x))) := by ring
    _ = f x * ePhase (-((ξ - c) * x)) := by rw [hphase]

/-- Dilation intertwining for `fourier2Pi`: for $\alpha \neq 0$,
$\widehat{D_\alpha f}(\xi) = |\alpha|^{-1}\,\widehat{f}(\xi / \alpha)$. -/
theorem fourier2Pi_dilateOp {α : ℝ} (hα : α ≠ 0) (f : ℝ → ℂ) (ξ : ℝ) :
    fourier2Pi (dilateOp α f) ξ = ((|α|⁻¹ : ℝ) : ℂ) * fourier2Pi f (ξ / α) := by
  rw [fourier2Pi_def, fourier2Pi_def]
  have hcomp := Measure.integral_comp_mul_left (fun y : ℝ ↦ f y * ePhase (-((ξ / α) * y))) α
  rw [abs_inv, Complex.real_smul] at hcomp
  rw [← hcomp]
  congr 1 with x
  simp only [dilateOp_apply]
  have hexp : -((ξ / α) * (α * x)) = -(ξ * x) := by field_simp [hα]
  rw [hexp]

/-- Translation intertwining for `invFourier2Pi`:
$(T_b m)^{\vee}(x) = e(b x)\,\check{m}(x)$. -/
theorem invFourier2Pi_translateOp (b : ℝ) (m : ℝ → ℂ) (x : ℝ) :
    invFourier2Pi (translateOp b m) x = ePhase (b * x) * invFourier2Pi m x := by
  rw [invFourier2Pi_def, invFourier2Pi_def, ← integral_const_mul]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun η : ℝ ↦ ePhase (b * x) * (m η * ePhase (η * x))) b
  rw [← hshift]
  congr 1 with ξ
  simp only [translateOp_apply]
  have hphase : ePhase (ξ * x) = ePhase (b * x) * ePhase ((ξ - b) * x) := by
    rw [← ePhase_add]; congr 1; ring
  rw [hphase]; ring

/-- Modulation intertwining for `invFourier2Pi`:
$(M_c m)^{\vee}(x) = \check{m}(x + c)$. -/
theorem invFourier2Pi_modulateOp (c : ℝ) (m : ℝ → ℂ) (x : ℝ) :
    invFourier2Pi (modulateOp c m) x = invFourier2Pi m (x + c) := by
  rw [invFourier2Pi_def, invFourier2Pi_def]
  congr 1 with ξ
  simp only [modulateOp_apply]
  have hphase : ePhase (c * ξ) * ePhase (ξ * x) = ePhase (ξ * (x + c)) := by
    rw [← ePhase_add]; congr 1; ring
  calc ePhase (c * ξ) * m ξ * ePhase (ξ * x)
      = m ξ * (ePhase (c * ξ) * ePhase (ξ * x)) := by ring
    _ = m ξ * ePhase (ξ * (x + c)) := by rw [hphase]

/-- $L^1 \to L^\infty$ bound for `fourier2Pi`. -/
theorem norm_fourier2Pi_le (f : ℝ → ℂ) (ξ : ℝ) :
    ‖fourier2Pi f ξ‖ ≤ ∫ x : ℝ, ‖f x‖ := by
  rw [fourier2Pi_def]
  calc ‖∫ x : ℝ, f x * ePhase (-(ξ * x))‖
      ≤ ∫ x : ℝ, ‖f x * ePhase (-(ξ * x))‖ := norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, ‖f x‖ := by
        congr 1 with x; simp

/-- $L^1 \to L^\infty$ bound for `invFourier2Pi`. -/
theorem norm_invFourier2Pi_le (m : ℝ → ℂ) (x : ℝ) :
    ‖invFourier2Pi m x‖ ≤ ∫ ξ : ℝ, ‖m ξ‖ := by
  rw [invFourier2Pi_def]
  calc ‖∫ ξ : ℝ, m ξ * ePhase (ξ * x)‖
      ≤ ∫ ξ : ℝ, ‖m ξ * ePhase (ξ * x)‖ := norm_integral_le_integral_norm _
    _ = ∫ ξ : ℝ, ‖m ξ‖ := by
        congr 1 with ξ; simp

end Fourier2Pi

/-! ### Adapted $L^2$-Normalized Gabor Frame Atoms -/

section GaborAtoms

/-- Frequency-side $L^2$-normalized Gabor frame atom at scale parameter `scale`, frequency offset
`shift`, frequency lattice index `u`, and spatial lattice index `n`:
$\widehat{\phi}_{u, n}(\xi) := 2^{-\mathrm{scale}/2}\,
  \varphi(2^{-\mathrm{scale}}\xi - u - \mathrm{shift})\,e(-n\,2^{-\mathrm{scale}}\xi)$. -/
noncomputable def gaborAtomFreq (φ : ℝ → ℂ) (scale shift : ℝ) (u n : ℤ) (ξ : ℝ) : ℂ :=
  (((2 : ℝ) ^ (-(scale / 2)) : ℝ) : ℂ) *
    φ ((2 : ℝ) ^ (-scale) * ξ - (u : ℝ) - shift) *
    ePhase (-((n : ℝ) * (2 : ℝ) ^ (-scale) * ξ))

/-- Time-side $L^2$-normalized Gabor frame atom obtained as the inverse Fourier transform of
`gaborAtomFreq`. -/
noncomputable def gaborAtomTime (φ : ℝ → ℂ) (scale shift : ℝ) (u n : ℤ) (x : ℝ) : ℂ :=
  invFourier2Pi (gaborAtomFreq φ scale shift u n) x

/-- Unfolding identity for `gaborAtomFreq`. -/
theorem gaborAtomFreq_def (φ : ℝ → ℂ) (scale shift : ℝ) (u n : ℤ) (ξ : ℝ) :
    gaborAtomFreq φ scale shift u n ξ =
      (((2 : ℝ) ^ (-(scale / 2)) : ℝ) : ℂ) *
        φ ((2 : ℝ) ^ (-scale) * ξ - (u : ℝ) - shift) *
        ePhase (-((n : ℝ) * (2 : ℝ) ^ (-scale) * ξ)) := by rfl

/-- Unfolding identity for `gaborAtomTime`. -/
theorem gaborAtomTime_def (φ : ℝ → ℂ) (scale shift : ℝ) (u n : ℤ) (x : ℝ) :
    gaborAtomTime φ scale shift u n x = invFourier2Pi (gaborAtomFreq φ scale shift u n) x := by
  rfl

/-- The frequency-side Gabor atom of the zero window vanishes. -/
@[simp] theorem gaborAtomFreq_zero (scale shift : ℝ) (u n : ℤ) (ξ : ℝ) :
    gaborAtomFreq 0 scale shift u n ξ = 0 := by
  simp [gaborAtomFreq_def]

/-- The time-side Gabor atom of the zero window vanishes. -/
@[simp] theorem gaborAtomTime_zero (scale shift : ℝ) (u n : ℤ) (x : ℝ) :
    gaborAtomTime 0 scale shift u n x = 0 := by
  rw [gaborAtomTime_def]
  have h0 : gaborAtomFreq 0 scale shift u n = 0 := by ext ξ; simp
  rw [h0, invFourier2Pi_zero]

/-- Exact pointwise modulus of a frequency-side Gabor atom. -/
theorem norm_gaborAtomFreq (φ : ℝ → ℂ) (scale shift : ℝ) (u n : ℤ) (ξ : ℝ) :
    ‖gaborAtomFreq φ scale shift u n ξ‖ =
      (2 : ℝ) ^ (-(scale / 2)) * ‖φ ((2 : ℝ) ^ (-scale) * ξ - (u : ℝ) - shift)‖ := by
  rw [gaborAtomFreq_def, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le,
    norm_ePhase, mul_one]

private lemma aestronglyMeasurable_comp_mul_left_iff {α : ℝ} (hα : α ≠ 0) (f : ℝ → ℂ) :
    AEStronglyMeasurable (fun x : ℝ ↦ f (α * x)) volume ↔ AEStronglyMeasurable f volume := by
  have hqmp : ∀ {β : ℝ}, β ≠ 0 → QuasiMeasurePreserving (fun x : ℝ ↦ β * x) volume volume :=
    fun {β} hβ ↦ by
      refine ⟨(continuous_const.mul continuous_id).aemeasurable, ?_⟩
      rw [Real.map_volume_mul_left hβ]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  constructor
  · intro hf
    have hcomp := hf.comp_quasiMeasurePreserving (hqmp (inv_ne_zero hα))
    simpa [Function.comp_def, mul_inv_cancel_left₀ hα] using hcomp
  · intro hf
    exact hf.comp_quasiMeasurePreserving (hqmp hα)

private lemma aestronglyMeasurable_gaborAtomFreq_iff (φ : ℝ → ℂ) (scale shift : ℝ) (u n : ℤ) :
    AEStronglyMeasurable (gaborAtomFreq φ scale shift u n) volume ↔
      AEStronglyMeasurable φ volume := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-scale) := Real.rpow_pos_of_pos (by norm_num) _
  have hc_ne : (((2 : ℝ) ^ (-(scale / 2)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
  have hph1 : Continuous (fun ξ : ℝ ↦ ePhase (-((n : ℝ) * (2 : ℝ) ^ (-scale) * ξ))) :=
    continuous_ePhase.comp ((continuous_const.mul continuous_id).neg)
  have hph2 : Continuous (fun ξ : ℝ ↦ ePhase ((n : ℝ) * (2 : ℝ) ^ (-scale) * ξ)) :=
    continuous_ePhase.comp (continuous_const.mul continuous_id)
  have hshift_iff :
      AEStronglyMeasurable (fun ξ : ℝ ↦ φ ((2 : ℝ) ^ (-scale) * ξ - (u : ℝ) - shift)) volume ↔
        AEStronglyMeasurable φ volume := by
    have h1 : (fun ξ : ℝ ↦ φ ((2 : ℝ) ^ (-scale) * ξ - (u : ℝ) - shift)) =
        (fun ξ : ℝ ↦ translateOp ((u : ℝ) + shift) φ ((2 : ℝ) ^ (-scale) * ξ)) := by
      ext ξ; simp [translateOp_apply, sub_sub]
    rw [h1, aestronglyMeasurable_comp_mul_left_iff h2pos.ne']
    constructor
    · intro h
      have h' := h.comp_measurePreserving (measurePreserving_add_right volume ((u : ℝ) + shift))
      simpa [translateOp_def, Function.comp_def] using h'
    · intro h
      rw [translateOp_def]
      exact h.comp_measurePreserving (measurePreserving_sub_right volume ((u : ℝ) + shift))
  rw [← hshift_iff]
  constructor
  · intro h
    have hmul : AEStronglyMeasurable
        (fun ξ : ℝ ↦ (((2 : ℝ) ^ (-(scale / 2)) : ℝ) : ℂ)⁻¹ *
          (gaborAtomFreq φ scale shift u n ξ *
            ePhase ((n : ℝ) * (2 : ℝ) ^ (-scale) * ξ))) volume :=
      (h.mul hph2.aestronglyMeasurable).const_mul _
    refine hmul.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [gaborAtomFreq_def]
    have hunit : ePhase (-((n : ℝ) * (2 : ℝ) ^ (-scale) * ξ)) *
        ePhase ((n : ℝ) * (2 : ℝ) ^ (-scale) * ξ) = 1 := by
      rw [← ePhase_add, neg_add_cancel, ePhase_zero]
    calc (((2 : ℝ) ^ (-(scale / 2)) : ℝ) : ℂ)⁻¹ *
          ((((2 : ℝ) ^ (-(scale / 2)) : ℝ) : ℂ) *
            φ ((2 : ℝ) ^ (-scale) * ξ - (u : ℝ) - shift) *
            ePhase (-((n : ℝ) * (2 : ℝ) ^ (-scale) * ξ)) *
            ePhase ((n : ℝ) * (2 : ℝ) ^ (-scale) * ξ))
        = ((((2 : ℝ) ^ (-(scale / 2)) : ℝ) : ℂ)⁻¹ *
            (((2 : ℝ) ^ (-(scale / 2)) : ℝ) : ℂ)) *
            φ ((2 : ℝ) ^ (-scale) * ξ - (u : ℝ) - shift) *
            (ePhase (-((n : ℝ) * (2 : ℝ) ^ (-scale) * ξ)) *
              ePhase ((n : ℝ) * (2 : ℝ) ^ (-scale) * ξ)) := by ring
      _ = φ ((2 : ℝ) ^ (-scale) * ξ - (u : ℝ) - shift) := by
          rw [inv_mul_cancel₀ hc_ne, hunit, one_mul, mul_one]
  · intro h
    have hEq : gaborAtomFreq φ scale shift u n =
        fun ξ : ℝ ↦ ((((2 : ℝ) ^ (-(scale / 2)) : ℝ) : ℂ) *
          φ ((2 : ℝ) ^ (-scale) * ξ - (u : ℝ) - shift)) *
          ePhase (-((n : ℝ) * (2 : ℝ) ^ (-scale) * ξ)) := by
      ext ξ; rw [gaborAtomFreq_def]
    rw [hEq]
    exact (h.const_mul _).mul hph1.aestronglyMeasurable

/-- Exact $L^2(\mathbb{R})$ norm preservation of the frequency-side Gabor frame atoms. -/
theorem eLpNorm_gaborAtomFreq_two (φ : ℝ → ℂ) (scale shift : ℝ) (u n : ℤ) :
    eLpNorm (gaborAtomFreq φ scale shift u n) 2 volume = eLpNorm φ 2 volume := by
  by_cases hφ : AEStronglyMeasurable φ volume
  · have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-scale) := Real.rpow_pos_of_pos (by norm_num) _
    have h2half : (0 : ℝ) < (2 : ℝ) ^ (-(scale / 2)) := Real.rpow_pos_of_pos (by norm_num) _
    have hg : AEStronglyMeasurable (gaborAtomFreq φ scale shift u n) volume :=
      (aestronglyMeasurable_gaborAtomFreq_iff φ scale shift u n).mpr hφ
    let ψ : ℝ → ℂ := translateOp ((u : ℝ) + shift) φ
    have hψ : AEStronglyMeasurable ψ volume := by
      change AEStronglyMeasurable (translateOp ((u : ℝ) + shift) φ) volume
      rw [translateOp_def]
      exact hφ.comp_measurePreserving (measurePreserving_sub_right volume ((u : ℝ) + shift))
    have hψ_dil : AEStronglyMeasurable (fun ξ : ℝ ↦ ψ ((2 : ℝ) ^ (-scale) * ξ)) volume :=
      (aestronglyMeasurable_comp_mul_left_iff h2pos.ne' ψ).mpr hψ
    have hnorm_eq :
        eLpNorm (gaborAtomFreq φ scale shift u n) 2 volume =
          eLpNorm (((2 : ℝ) ^ (-(scale / 2)) : ℝ) •
            fun ξ : ℝ ↦ ψ ((2 : ℝ) ^ (-scale) * ξ)) 2 volume := by
      refine eLpNorm_congr_norm_ae hg (hψ_dil.const_smul _)
        (Filter.Eventually.of_forall fun ξ ↦ ?_)
      rw [norm_gaborAtomFreq, Pi.smul_apply, norm_smul, Real.norm_of_nonneg h2half.le]
      simp [ψ, translateOp_apply, sub_sub]
    rw [hnorm_eq, eLpNorm_const_smul]
    have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2netop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    rw [eLpNorm_eq_eLpNorm' h2ne0 h2netop hψ_dil, eLpNorm'_eq_lintegral_eNorm,
      ← eLpNorm_translateOp ((u : ℝ) + shift) φ 2,
      eLpNorm_eq_eLpNorm' h2ne0 h2netop hψ, eLpNorm'_eq_lintegral_eNorm]
    have hlint :
        ∫⁻ ξ : ℝ, ‖ψ ((2 : ℝ) ^ (-scale) * ξ)‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume =
          ENNReal.ofReal ((2 : ℝ) ^ scale) *
            ∫⁻ y : ℝ, ‖ψ y‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume := by
      have hmap : Measure.map (fun ξ : ℝ ↦ (2 : ℝ) ^ (-scale) * ξ) volume =
          ENNReal.ofReal ((2 : ℝ) ^ scale) • (volume : Measure ℝ) := by
        ext s hs
        rw [Measure.map_apply (measurable_const_mul _) hs]
        have hha := Measure.addHaar_preimage_smul (volume : Measure ℝ) h2pos.ne' s
        have hinv : |((2 : ℝ) ^ (-scale))⁻¹| = (2 : ℝ) ^ scale := by
          rw [abs_inv, abs_of_pos h2pos, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
        simpa [smul_eq_mul, hinv] using hha
      have hmeas : AEMeasurable (fun y : ℝ ↦ ‖ψ y‖ₑ ^ (2 : ℝ≥0∞).toReal)
          (Measure.map (fun ξ : ℝ ↦ (2 : ℝ) ^ (-scale) * ξ) volume) := by
        rw [hmap]
        exact (hψ.eNorm.pow_const _).smul_measure _
      rw [← lintegral_map' hmeas (measurable_const_mul _).aemeasurable, hmap,
        lintegral_smul_measure, smul_eq_mul]
    rw [hlint, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc]
    have hcancel :
        ‖(2 : ℝ) ^ (-(scale / 2))‖ₑ *
          ENNReal.ofReal ((2 : ℝ) ^ scale) ^ (1 / (2 : ℝ≥0∞).toReal) = 1 := by
      rw [Real.eNorm_eq_ofReal h2half.le, ENNReal.ofReal_rpow_of_pos
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) scale),
        ← ENNReal.ofReal_mul h2half.le]
      have hval :
          (2 : ℝ) ^ (-(scale / 2)) * ((2 : ℝ) ^ scale) ^ (1 / (2 : ℝ≥0∞).toReal) = 1 := by
        rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have hexp : -(scale / 2) + scale * (1 / 2) = 0 := by ring
        rw [hexp, Real.rpow_zero]
      rw [hval, ENNReal.ofReal_one]
    rw [hcancel, one_mul]
  · have hg : ¬ AEStronglyMeasurable (gaborAtomFreq φ scale shift u n) volume := by
      rwa [aestronglyMeasurable_gaborAtomFreq_iff]
    rw [eLpNorm_of_not_aestronglyMeasurable hg, eLpNorm_of_not_aestronglyMeasurable hφ]

/-- Exact frequency-support localization of `gaborAtomFreq`: if
$\mathrm{supp}(\varphi) \subseteq [c, d]$, then $\mathrm{supp}(\widehat{\phi}_{u, n})
\subseteq [(u + \mathrm{shift} + c)2^{\mathrm{scale}},
(u + \mathrm{shift} + d)2^{\mathrm{scale}}]$. -/
theorem support_gaborAtomFreq_subset {φ : ℝ → ℂ} {c d : ℝ}
    (hsupp : Function.support φ ⊆ Set.Icc c d) (scale shift : ℝ) (u n : ℤ) :
    Function.support (gaborAtomFreq φ scale shift u n) ⊆
      Set.Icc (((u : ℝ) + shift + c) * (2 : ℝ) ^ scale)
        (((u : ℝ) + shift + d) * (2 : ℝ) ^ scale) := by
  intro ξ hξ
  rw [Function.mem_support, gaborAtomFreq_def] at hξ
  have hφ_ne : φ ((2 : ℝ) ^ (-scale) * ξ - (u : ℝ) - shift) ≠ 0 := by
    intro h0
    apply hξ
    simp [h0]
  have hmem : (2 : ℝ) ^ (-scale) * ξ - (u : ℝ) - shift ∈ Set.Icc c d := hsupp hφ_ne
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ scale := Real.rpow_pos_of_pos (by norm_num) _
  have hmul : (2 : ℝ) ^ (-scale) * ξ * (2 : ℝ) ^ scale = ξ := by
    rw [mul_right_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
      Real.rpow_zero, one_mul]
  rw [Set.mem_Icc] at hmem ⊢
  constructor
  · have h1 : (u : ℝ) + shift + c ≤ (2 : ℝ) ^ (-scale) * ξ := by linarith [hmem.1]
    have h2 := mul_le_mul_of_nonneg_right h1 h2pos.le
    rwa [hmul] at h2
  · have h1 : (2 : ℝ) ^ (-scale) * ξ ≤ (u : ℝ) + shift + d := by linarith [hmem.2]
    have h2 := mul_le_mul_of_nonneg_right h1 h2pos.le
    rwa [hmul] at h2

/-- Exact time-domain wave-packet formula for `gaborAtomTime`:
$$\phi_{u, n}(x) = 2^{\mathrm{scale}/2}\,
  e\bigl((u + \mathrm{shift})(2^{\mathrm{scale}} x - n)\bigr)\,
  \check{\varphi}(2^{\mathrm{scale}} x - n).$$ -/
theorem gaborAtomTime_eq (φ : ℝ → ℂ) (scale shift : ℝ) (u n : ℤ) (x : ℝ) :
    gaborAtomTime φ scale shift u n x =
      (((2 : ℝ) ^ (scale / 2) : ℝ) : ℂ) *
        ePhase (((u : ℝ) + shift) * ((2 : ℝ) ^ scale * x - (n : ℝ))) *
        invFourier2Pi φ ((2 : ℝ) ^ scale * x - (n : ℝ)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ scale := Real.rpow_pos_of_pos (by norm_num) _
  have h2ne : (((2 : ℝ) ^ scale : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pos.ne'
  rw [gaborAtomTime_def, invFourier2Pi_def, invFourier2Pi_def]
  let G : ℝ → ℂ := fun ξ ↦ gaborAtomFreq φ scale shift u n ξ * ePhase (ξ * x)
  have hcomp : ∫ y : ℝ, G ((2 : ℝ) ^ scale * y) =
      (((2 : ℝ) ^ scale : ℝ) : ℂ)⁻¹ * ∫ ξ : ℝ, G ξ := by
    rw [Measure.integral_comp_mul_left G ((2 : ℝ) ^ scale), abs_inv, abs_of_pos h2pos,
      Complex.real_smul, Complex.ofReal_inv]
  have hinv_int :
      ∫ ξ : ℝ, G ξ = (((2 : ℝ) ^ scale : ℝ) : ℂ) * ∫ y : ℝ, G ((2 : ℝ) ^ scale * y) := by
    rw [hcomp, mul_inv_cancel_left₀ h2ne]
  change ∫ ξ : ℝ, G ξ = _
  rw [hinv_int, ← integral_const_mul, ← integral_const_mul]
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun y : ℝ ↦ (((2 : ℝ) ^ scale : ℝ) : ℂ) * G ((2 : ℝ) ^ scale * y)) ((u : ℝ) + shift)
  rw [← hshift]
  congr 1 with η
  simp only [G, gaborAtomFreq_def]
  have hpow1 : (2 : ℝ) ^ (-scale) * ((2 : ℝ) ^ scale * (η + ((u : ℝ) + shift))) =
      η + ((u : ℝ) + shift) := by
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
      Real.rpow_zero, one_mul]
  have harg : (2 : ℝ) ^ (-scale) * ((2 : ℝ) ^ scale * (η + ((u : ℝ) + shift))) -
      (u : ℝ) - shift = η := by
    rw [hpow1]; ring
  have hpow2 : (((2 : ℝ) ^ scale : ℝ) : ℂ) * (((2 : ℝ) ^ (-(scale / 2)) : ℝ) : ℂ) =
      (((2 : ℝ) ^ (scale / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 2; ring
  have hphase :
      ePhase (-((n : ℝ) * (2 : ℝ) ^ (-scale) * ((2 : ℝ) ^ scale * (η + ((u : ℝ) + shift))))) *
        ePhase ((2 : ℝ) ^ scale * (η + ((u : ℝ) + shift)) * x) =
      ePhase (((u : ℝ) + shift) * ((2 : ℝ) ^ scale * x - (n : ℝ))) *
        ePhase (η * ((2 : ℝ) ^ scale * x - (n : ℝ))) := by
    rw [← ePhase_add, ← ePhase_add]
    congr 1
    have hmul' : (n : ℝ) * (2 : ℝ) ^ (-scale) * ((2 : ℝ) ^ scale * (η + ((u : ℝ) + shift))) =
        (n : ℝ) * (η + ((u : ℝ) + shift)) := by
      rw [mul_assoc, hpow1]
    rw [hmul']; ring
  rw [harg]
  calc (((2 : ℝ) ^ scale : ℝ) : ℂ) *
        ((((2 : ℝ) ^ (-(scale / 2)) : ℝ) : ℂ) * φ η *
          ePhase (-((n : ℝ) * (2 : ℝ) ^ (-scale) * ((2 : ℝ) ^ scale * (η + ((u : ℝ) + shift))))) *
          ePhase ((2 : ℝ) ^ scale * (η + ((u : ℝ) + shift)) * x))
      = ((((2 : ℝ) ^ scale : ℝ) : ℂ) * (((2 : ℝ) ^ (-(scale / 2)) : ℝ) : ℂ)) * φ η *
          (ePhase (-((n : ℝ) * (2 : ℝ) ^ (-scale) *
            ((2 : ℝ) ^ scale * (η + ((u : ℝ) + shift))))) *
            ePhase ((2 : ℝ) ^ scale * (η + ((u : ℝ) + shift)) * x)) := by ring
    _ = (((2 : ℝ) ^ (scale / 2) : ℝ) : ℂ) *
          ePhase (((u : ℝ) + shift) * ((2 : ℝ) ^ scale * x - (n : ℝ))) *
          (φ η * ePhase (η * ((2 : ℝ) ^ scale * x - (n : ℝ)))) := by
        rw [hpow2, hphase]; ring

/-- Non-vacuity of `gaborAtomFreq`: if $\varphi(0) \neq 0$, then the Gabor atom is non-vanishing
at its center frequency $(u + \mathrm{shift}) 2^{\mathrm{scale}}$. -/
theorem gaborAtomFreq_ne_zero_of_ne_zero {φ : ℝ → ℂ} (hφ : φ 0 ≠ 0)
    (scale shift : ℝ) (u n : ℤ) :
    gaborAtomFreq φ scale shift u n (((u : ℝ) + shift) * (2 : ℝ) ^ scale) ≠ 0 := by
  rw [gaborAtomFreq_def]
  have harg :
      (2 : ℝ) ^ (-scale) * (((u : ℝ) + shift) * (2 : ℝ) ^ scale) - (u : ℝ) - shift = 0 := by
    have h1 : (2 : ℝ) ^ (-scale) * (((u : ℝ) + shift) * (2 : ℝ) ^ scale) = (u : ℝ) + shift := by
      rw [mul_left_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
        Real.rpow_zero, mul_one]
    rw [h1]; ring
  rw [harg]
  have h2ne : (((2 : ℝ) ^ (-(scale / 2)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
  have hene : ePhase (-((n : ℝ) * (2 : ℝ) ^ (-scale) *
      (((u : ℝ) + shift) * (2 : ℝ) ^ scale))) ≠ 0 := by
    intro h0
    have h1 := norm_ePhase (-((n : ℝ) * (2 : ℝ) ^ (-scale) *
      (((u : ℝ) + shift) * (2 : ℝ) ^ scale)))
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  exact mul_ne_zero (mul_ne_zero h2ne hφ) hene

end GaborAtoms

/-! ### Stationary-Phase Multiplier Symbols and Time-Frequency Correlation Weights -/

section StationaryPhaseSymbols

/-- The conjugate exponent $a' := \frac{a}{a - 1}$ associated with a real exponent $a$. -/
noncomputable def conjExponent (a : ℝ) : ℝ := a / (a - 1)

/-- Unfolding identity for `conjExponent`. -/
theorem conjExponent_def (a : ℝ) : conjExponent a = a / (a - 1) := by rfl

/-- For $a > 1$, the conjugate exponent $a / (a - 1)$ is strictly positive. -/
theorem conjExponent_pos_of_one_lt {a : ℝ} (ha : 1 < a) : 0 < conjExponent a := by
  rw [conjExponent_def]
  exact div_pos (by linarith) (sub_pos.mpr ha)

/-- For $0 < a < 1$, the conjugate exponent $a / (a - 1)$ is strictly negative. -/
theorem conjExponent_neg_of_pos_lt_one {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    conjExponent a < 0 := by
  rw [conjExponent_def]
  exact div_neg_of_pos_of_neg h0 (sub_neg.mpr h1)

/-- Reciprocal conjugate identity: for $a \neq 0$ and $a \neq 1$,
$a^{-1} + (a')^{-1} = 1$. -/
theorem inv_add_inv_conjExponent {a : ℝ} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    a⁻¹ + (conjExponent a)⁻¹ = 1 := by
  rw [conjExponent_def]
  have hsub : a - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp [h0, hsub]
  ring

/-- Involution property of `conjExponent`: for $a \neq 1$, $(a')' = a$. -/
theorem conjExponent_conjExponent {a : ℝ} (h1 : a ≠ 1) :
    conjExponent (conjExponent a) = a := by
  rw [conjExponent_def, conjExponent_def]
  have hsub : a - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp [hsub]
  ring

/-- Self-duality at $a = 2$: $2' = 2$. -/
@[simp] theorem conjExponent_two : conjExponent 2 = 2 := by
  rw [conjExponent_def]; norm_num

/-- The stationary-phase constant $c_a := a^{-a / (a - 1)} - a^{-1 / (a - 1)}$ arising from the
critical-point phase of $\lambda |t|^a - \zeta t$. -/
noncomputable def stationaryPhaseConst (a : ℝ) : ℝ :=
  a ^ (-(a / (a - 1))) - a ^ (-(1 / (a - 1)))

/-- Unfolding identity for `stationaryPhaseConst`. -/
theorem stationaryPhaseConst_def (a : ℝ) :
    stationaryPhaseConst a = a ^ (-(a / (a - 1))) - a ^ (-(1 / (a - 1))) := by rfl

/-- Factored form of the stationary-phase constant for $a > 0$, $a \neq 1$:
$c_a = (a^{-1} - 1)\,a^{-1 / (a - 1)}$. -/
theorem stationaryPhaseConst_eq_factor {a : ℝ} (h0 : 0 < a) (h1 : a ≠ 1) :
    stationaryPhaseConst a = (a⁻¹ - 1) * a ^ (-(1 / (a - 1))) := by
  rw [stationaryPhaseConst_def]
  have hsub : a - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hexp : -(a / (a - 1)) = (-1 : ℝ) + -(1 / (a - 1)) := by
    field_simp [hsub]; ring
  rw [hexp, Real.rpow_add h0, Real.rpow_neg_one]
  ring

/-- Non-vanishing of the stationary-phase constant for every $a > 0$ with $a \neq 1$. -/
theorem stationaryPhaseConst_ne_zero {a : ℝ} (h0 : 0 < a) (h1 : a ≠ 1) :
    stationaryPhaseConst a ≠ 0 := by
  rw [stationaryPhaseConst_eq_factor h0 h1]
  have hinv_ne : a⁻¹ - 1 ≠ 0 := by
    intro h
    have hinv : a⁻¹ = 1 := sub_eq_zero.mp h
    have ha : a = 1 := by simpa using congrArg Inv.inv hinv
    exact h1 ha
  exact mul_ne_zero hinv_ne (Real.rpow_pos_of_pos h0 _).ne'

/-- Full scale-$k$ oscillatory multiplier symbol:
$$m_k(\zeta, \lambda) := \int_{\mathbb{R}}
  e\bigl(\lambda\,\psi_{\sigma, a}(t) - \zeta t\bigr)\,
  \rho(2^{-k} t)\,\frac{dt}{t}.$$ -/
noncomputable def bhcMultiplierFull (sgn : Bool) (a : ℝ) (ρ : ℝ → ℝ) (k : ℤ) (ζ lam : ℝ) : ℂ :=
  ∫ t : ℝ, ePhase (lam * signedPow sgn a t - ζ * t) * (ρ ((2 : ℝ) ^ (-k) * t) : ℂ) / (t : ℂ)

/-- Unfolding identity for `bhcMultiplierFull`. -/
theorem bhcMultiplierFull_def (sgn : Bool) (a : ℝ) (ρ : ℝ → ℝ) (k : ℤ) (ζ lam : ℝ) :
    bhcMultiplierFull sgn a ρ k ζ lam =
      ∫ t : ℝ, ePhase (lam * signedPow sgn a t - ζ * t) *
        (ρ ((2 : ℝ) ^ (-k) * t) : ℂ) / (t : ℂ) := by rfl

/-- The full oscillatory multiplier vanishes for the zero bump function. -/
@[simp] theorem bhcMultiplierFull_zero_bump (sgn : Bool) (a : ℝ) (k : ℤ) (ζ lam : ℝ) :
    bhcMultiplierFull sgn a 0 k ζ lam = 0 := by
  simp [bhcMultiplierFull_def]

/-- Leading stationary-phase main term of the oscillatory multiplier at resolution $(m, k)$:
$$m_{m, k}^{\mathrm{main}}(\zeta, \lambda) :=
  2^{-am/2}\,e\bigl(c_a |\zeta|^{a'} |\lambda|^{-1/(a - 1)}\bigr)\,
  \rho\bigl(2^{-a(m - k)} \lambda\bigr)\,\psi\bigl(2^{-(am - k)} \zeta\bigr).$$ -/
noncomputable def bhcMultiplierMain (a : ℝ) (ρ ψ : ℝ → ℝ) (m : ℕ) (k : ℤ) (ζ lam : ℝ) : ℂ :=
  (((2 : ℝ) ^ (-(a * (m : ℝ) / 2)) : ℝ) : ℂ) *
    ePhase (stationaryPhaseConst a * |ζ| ^ conjExponent a * |lam| ^ (-(1 / (a - 1)))) *
    (ρ ((2 : ℝ) ^ (-(a * ((m : ℝ) - (k : ℝ)))) * lam) : ℂ) *
    (ψ ((2 : ℝ) ^ (-(a * (m : ℝ) - (k : ℝ))) * ζ) : ℂ)

/-- Unfolding identity for `bhcMultiplierMain`. -/
theorem bhcMultiplierMain_def (a : ℝ) (ρ ψ : ℝ → ℝ) (m : ℕ) (k : ℤ) (ζ lam : ℝ) :
    bhcMultiplierMain a ρ ψ m k ζ lam =
      (((2 : ℝ) ^ (-(a * (m : ℝ) / 2)) : ℝ) : ℂ) *
        ePhase (stationaryPhaseConst a * |ζ| ^ conjExponent a * |lam| ^ (-(1 / (a - 1)))) *
        (ρ ((2 : ℝ) ^ (-(a * ((m : ℝ) - (k : ℝ)))) * lam) : ℂ) *
        (ψ ((2 : ℝ) ^ (-(a * (m : ℝ) - (k : ℝ))) * ζ) : ℂ) := by rfl

/-- Exact modulus of the stationary-phase main multiplier symbol. -/
theorem norm_bhcMultiplierMain (a : ℝ) (ρ ψ : ℝ → ℝ) (m : ℕ) (k : ℤ) (ζ lam : ℝ) :
    ‖bhcMultiplierMain a ρ ψ m k ζ lam‖ =
      (2 : ℝ) ^ (-(a * (m : ℝ) / 2)) *
        |ρ ((2 : ℝ) ^ (-(a * ((m : ℝ) - (k : ℝ)))) * lam)| *
        |ψ ((2 : ℝ) ^ (-(a * (m : ℝ) - (k : ℝ))) * ζ)| := by
  rw [bhcMultiplierMain_def, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le,
    norm_ePhase, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Time-frequency phase-correlation decay weight measuring non-stationary mismatch between
fine spatial index $n$, frequency index $v$, and modulation parameter $\lambda$. -/
noncomputable def phaseDecayWeight (a cBar : ℝ) (ρ : ℝ → ℝ) (m : ℕ) (k n v : ℤ) (lam : ℝ) : ℝ :=
  ρ ((2 : ℝ) ^ (-(a * ((m : ℝ) - (k : ℝ)))) * lam) /
    (1 + (cBar * |(n : ℝ)| ^ (a - 1) * lam /
      (2 : ℝ) ^ (a * (a * (m : ℝ) / 2 - (k : ℝ))) + 2 * (v : ℝ)) ^ 2)

/-- Unfolding identity for `phaseDecayWeight`. -/
theorem phaseDecayWeight_def (a cBar : ℝ) (ρ : ℝ → ℝ) (m : ℕ) (k n v : ℤ) (lam : ℝ) :
    phaseDecayWeight a cBar ρ m k n v lam =
      ρ ((2 : ℝ) ^ (-(a * ((m : ℝ) - (k : ℝ)))) * lam) /
        (1 + (cBar * |(n : ℝ)| ^ (a - 1) * lam /
          (2 : ℝ) ^ (a * (a * (m : ℝ) / 2 - (k : ℝ))) + 2 * (v : ℝ)) ^ 2) := by rfl

/-- Nonnegativity of `phaseDecayWeight` when the bump function `ρ` is nonnegative. -/
theorem phaseDecayWeight_nonneg {a cBar : ℝ} {ρ : ℝ → ℝ} (hρ : ∀ u, 0 ≤ ρ u)
    (m : ℕ) (k n v : ℤ) (lam : ℝ) :
    0 ≤ phaseDecayWeight a cBar ρ m k n v lam := by
  rw [phaseDecayWeight_def]
  exact div_nonneg (hρ _) (by positivity)

/-- Pointwise domination of `phaseDecayWeight` by the localized bump function `ρ`. -/
theorem phaseDecayWeight_le_bump {a cBar : ℝ} {ρ : ℝ → ℝ} (hρ : ∀ u, 0 ≤ ρ u)
    (m : ℕ) (k n v : ℤ) (lam : ℝ) :
    phaseDecayWeight a cBar ρ m k n v lam ≤ ρ ((2 : ℝ) ^ (-(a * ((m : ℝ) - (k : ℝ)))) * lam) := by
  rw [phaseDecayWeight_def]
  exact div_le_self (hρ _) (by linarith [sq_nonneg (cBar * |(n : ℝ)| ^ (a - 1) * lam /
    (2 : ℝ) ^ (a * (a * (m : ℝ) / 2 - (k : ℝ))) + 2 * (v : ℝ))])

/-- Borel measurability of `phaseDecayWeight` in `lam` whenever `ρ` is Borel measurable. -/
theorem measurable_phaseDecayWeight {a cBar : ℝ} {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (m : ℕ) (k n v : ℤ) :
    Measurable (phaseDecayWeight a cBar ρ m k n v) := by
  have hnum : Measurable (fun lam : ℝ ↦ ρ ((2 : ℝ) ^ (-(a * ((m : ℝ) - (k : ℝ)))) * lam)) :=
    hρ.comp (measurable_const.mul measurable_id)
  have hden : Measurable (fun lam : ℝ ↦
      1 + (cBar * |(n : ℝ)| ^ (a - 1) * lam /
        (2 : ℝ) ^ (a * (a * (m : ℝ) / 2 - (k : ℝ))) + 2 * (v : ℝ)) ^ 2) := by
    have hcont : Continuous (fun lam : ℝ ↦
        1 + (cBar * |(n : ℝ)| ^ (a - 1) * lam /
          (2 : ℝ) ^ (a * (a * (m : ℝ) / 2 - (k : ℝ))) + 2 * (v : ℝ)) ^ 2) := by
      fun_prop
    exact hcont.measurable
  exact hnum.div hden

end StationaryPhaseSymbols

/-! ### Polynomial Tail Weight for Intervals and Expanded Tri-Tiles -/

section IntervalTailWeight

/-- Polynomial tail weight of decay order $M$ adapted to an interval with endpoints $a, b$:
$$\chi_{a, b}^M(x) := \left(1 + \frac{|x - (a + b)/2|}{b - a}\right)^{-M}.$$ -/
noncomputable def intervalTailWeight (M a b x : ℝ) : ℝ :=
  (1 + |x - (a + b) / 2| / (b - a)) ^ (-M)

/-- Unfolding identity for `intervalTailWeight`. -/
theorem intervalTailWeight_def (M a b x : ℝ) :
    intervalTailWeight M a b x = (1 + |x - (a + b) / 2| / (b - a)) ^ (-M) := by rfl

private lemma one_le_tailBase {a b : ℝ} (hab : a < b) (x : ℝ) :
    1 ≤ 1 + |x - (a + b) / 2| / (b - a) := by
  have hnonneg : 0 ≤ |x - (a + b) / 2| / (b - a) :=
    div_nonneg (abs_nonneg _) (sub_pos.mpr hab).le
  linarith

/-- Strict positivity of `intervalTailWeight` on any non-degenerate interval $a < b$. -/
theorem intervalTailWeight_pos (M : ℝ) {a b : ℝ} (hab : a < b) (x : ℝ) :
    0 < intervalTailWeight M a b x := by
  rw [intervalTailWeight_def]
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_tailBase hab x)) (-M)

/-- Upper bound `intervalTailWeight M a b x ≤ 1` for $M \ge 0$ and $a < b$. -/
theorem intervalTailWeight_le_one {M a b : ℝ} (hM : 0 ≤ M) (hab : a < b) (x : ℝ) :
    intervalTailWeight M a b x ≤ 1 := by
  rw [intervalTailWeight_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_tailBase hab x) (neg_nonpos.mpr hM)

/-- Uniform lower bound on the interval $[a, b]$: for $M \ge 0$, $a < b$, and $x \in [a, b]$,
$(3/2)^{-M} \le \chi_{a, b}^M(x)$. -/
theorem intervalTailWeight_ge_on_Icc {M a b x : ℝ} (hM : 0 ≤ M) (hab : a < b)
    (hx : x ∈ Set.Icc a b) :
    (3 / 2 : ℝ) ^ (-M) ≤ intervalTailWeight M a b x := by
  rw [intervalTailWeight_def]
  have hba : 0 < b - a := sub_pos.mpr hab
  have habs : |x - (a + b) / 2| ≤ (b - a) / 2 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hdiv : |x - (a + b) / 2| / (b - a) ≤ 1 / 2 := by
    rw [div_le_iff₀ hba]
    linarith
  have hbase_le : 1 + |x - (a + b) / 2| / (b - a) ≤ 3 / 2 := by linarith
  have hbase_pos : 0 < 1 + |x - (a + b) / 2| / (b - a) :=
    lt_of_lt_of_le zero_lt_one (one_le_tailBase hab x)
  exact Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le (neg_nonpos.mpr hM)

/-- Anti-monotonicity of `intervalTailWeight` in the decay order $M$ when $a < b$. -/
theorem intervalTailWeight_anti_order {M₁ M₂ a b : ℝ} (hM : M₁ ≤ M₂) (hab : a < b) (x : ℝ) :
    intervalTailWeight M₂ a b x ≤ intervalTailWeight M₁ a b x := by
  rw [intervalTailWeight_def, intervalTailWeight_def]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_tailBase hab x) (neg_le_neg hM)

/-- Continuity of `intervalTailWeight M a b` whenever $a < b$. -/
theorem continuous_intervalTailWeight (M : ℝ) {a b : ℝ} (hab : a < b) :
    Continuous (intervalTailWeight M a b) := by
  have hbase : Continuous (fun x : ℝ ↦ 1 + |x - (a + b) / 2| / (b - a)) := by
    fun_prop
  have hne : ∀ x : ℝ, 1 + |x - (a + b) / 2| / (b - a) ≠ 0 := fun x ↦
    (lt_of_lt_of_le zero_lt_one (one_le_tailBase hab x)).ne'
  change Continuous (fun x : ℝ ↦ (1 + |x - (a + b) / 2| / (b - a)) ^ (-M))
  exact hbase.rpow_const fun x ↦ Or.inl (hne x)

/-- Borel measurability of `intervalTailWeight M a b` whenever $a < b$. -/
theorem measurable_intervalTailWeight (M : ℝ) {a b : ℝ} (hab : a < b) :
    Measurable (intervalTailWeight M a b) :=
  (continuous_intervalTailWeight M hab).measurable

namespace ExpandedTriTile

variable {a : ℝ} {m : ℕ}

/-- Polynomial tail weight of decay order $M$ adapted to the spatial interval $I_P$ of an
expanded tri-tile $P$. -/
noncomputable def tailWeight (M : ℝ) (P : ExpandedTriTile a m) (x : ℝ) : ℝ :=
  intervalTailWeight M P.spatialLeft P.spatialRight x

/-- Unfolding identity for `ExpandedTriTile.tailWeight`. -/
theorem tailWeight_def (M : ℝ) (P : ExpandedTriTile a m) (x : ℝ) :
    P.tailWeight M x = intervalTailWeight M P.spatialLeft P.spatialRight x := by rfl

/-- Strict positivity of `ExpandedTriTile.tailWeight`. -/
theorem tailWeight_pos (M : ℝ) (P : ExpandedTriTile a m) (x : ℝ) :
    0 < P.tailWeight M x :=
  intervalTailWeight_pos M P.spatialLeft_lt_spatialRight x

/-- Upper bound `P.tailWeight M x ≤ 1` for $M \ge 0$. -/
theorem tailWeight_le_one {M : ℝ} (hM : 0 ≤ M) (P : ExpandedTriTile a m) (x : ℝ) :
    P.tailWeight M x ≤ 1 :=
  intervalTailWeight_le_one hM P.spatialLeft_lt_spatialRight x

/-- Uniform lower bound $(3/2)^{-M} \le P.\mathrm{tailWeight}\,M\,x$ on the spatial interval
$I_P$ for $M \ge 0$. -/
theorem tailWeight_ge_on_spatialInt {M : ℝ} (hM : 0 ≤ M) (P : ExpandedTriTile a m) {x : ℝ}
    (hx : x ∈ P.spatialInt) :
    (3 / 2 : ℝ) ^ (-M) ≤ P.tailWeight M x := by
  rw [ExpandedTriTile.spatialInt_def] at hx
  exact intervalTailWeight_ge_on_Icc hM P.spatialLeft_lt_spatialRight (Set.Ico_subset_Icc_self hx)

/-- Continuity of `ExpandedTriTile.tailWeight`. -/
theorem continuous_tailWeight (M : ℝ) (P : ExpandedTriTile a m) :
    Continuous (P.tailWeight M) :=
  continuous_intervalTailWeight M P.spatialLeft_lt_spatialRight

/-- Borel measurability of `ExpandedTriTile.tailWeight`. -/
theorem measurable_tailWeight (M : ℝ) (P : ExpandedTriTile a m) :
    Measurable (P.tailWeight M) :=
  measurable_intervalTailWeight M P.spatialLeft_lt_spatialRight

end ExpandedTriTile

end IntervalTailWeight

end MeasureTheory

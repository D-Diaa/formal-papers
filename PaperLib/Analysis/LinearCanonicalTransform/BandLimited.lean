/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.BandLimited
public import PaperLib.Analysis.Fourier.PaleyWienerSampling
public import PaperLib.Analysis.LinearCanonicalTransform.OneDim

/-!
# Band-Limited Spaces and Fourier Equivalences for the 1D LCT

This module develops the band-limited function spaces associated with the one-dimensional linear
canonical transform `lct1DLIE A` for canonical matrices `A : SL(2, ℝ)`:

1. **Chirp modulation**: quadratic phase factors `lctChirp A t = exp(i A₀₀ t² / (2 A₀₁))` and
   unitary operators `upChirp A` and `downChirp A` on `ℝ → ℂ`, bridged to `chirpMulLIE`.
2. **LCT band-limited spaces**: the `L²` predicate `Lp.IsLCTBandLimited A Ω`, the complex submodule
   `Lp.lctBandLimitedSubspace A Ω`, the function-level predicate `IsLCTBandLimited A Ω`, continuous
   representative extraction `IsLCTBandLimited.exists_continuous_ae_eq`, and exact equivalences with
   `IsBandLimited` and `IsPaleyWiener` via chirp demodulation when `A 0 1 ≠ 0` (and directly at
   the Fourier quarter-turn).

## Main declarations

* `MeasureTheory.lctChirp`, `MeasureTheory.upChirp`, `MeasureTheory.downChirp`,
  `MeasureTheory.toLp_upChirp_eq_chirpMulLIE`
* `MeasureTheory.Lp.IsLCTBandLimited`, `MeasureTheory.Lp.lctBandLimitedSubspace`,
  `MeasureTheory.IsLCTBandLimited`,
  `MeasureTheory.Lp.isLCTBandLimited_iff_isBandLimited_chirpMulLIE`,
  `MeasureTheory.isLCTBandLimited_iff_isBandLimited_upChirp`,
  `MeasureTheory.isLCTBandLimited_iff_isPaleyWiener_upChirp`,
  `MeasureTheory.IsLCTBandLimited.exists_continuous_ae_eq`,
  `MeasureTheory.isLCTBandLimited_fourier_iff`
-/

@[expose] public section

noncomputable section

open Filter Matrix Real Set
open scoped ENNReal FourierTransform MatrixGroups Topology

namespace MeasureTheory

/-! ### Private Helpers -/

section PrivateHelpers

private lemma star_cexp_real_mul_I (r : ℝ) :
    star (Complex.exp ((r : ℂ) * Complex.I)) = Complex.exp ((-r : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; simp

private lemma memLp_two_mul_unit_continuous {c : ℝ → ℂ} (hc : Continuous c)
    (hnorm : ∀ t : ℝ, ‖c t‖ = 1) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    MemLp (fun t : ℝ ↦ c t * g t) 2 volume :=
  hg.mono (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (.of_forall fun t ↦ by rw [norm_mul, hnorm t, one_mul])

end PrivateHelpers

/-! ### 1. Chirp Modulation on `ℝ → ℂ` -/

section ChirpModulation

/-- Quadratic chirp factor `t ↦ exp(i A₀₀ t² / (2 A₀₁))` associated with `A : SL(2, ℝ)`. -/
def lctChirp (A : SL(2, ℝ)) (t : ℝ) : ℂ :=
  Complex.exp (((A 0 0 * t ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)

theorem lctChirp_def (A : SL(2, ℝ)) (t : ℝ) :
    lctChirp A t = Complex.exp (((A 0 0 * t ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) := rfl

@[grind =]
theorem lctChirp_apply (A : SL(2, ℝ)) (t : ℝ) :
    lctChirp A t = Complex.exp (((A 0 0 * t ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) := rfl

@[simp]
theorem norm_lctChirp (A : SL(2, ℝ)) (t : ℝ) : ‖lctChirp A t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem lctChirp_ne_zero (A : SL(2, ℝ)) (t : ℝ) : lctChirp A t ≠ 0 := Complex.exp_ne_zero _

theorem star_lctChirp (A : SL(2, ℝ)) (t : ℝ) : star (lctChirp A t) =
    Complex.exp (-(((A 0 0 * t ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)) := by
  rw [lctChirp_apply, star_cexp_real_mul_I, neg_mul]

theorem lctChirp_mul_star (A : SL(2, ℝ)) (t : ℝ) : lctChirp A t * star (lctChirp A t) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_lctChirp, one_pow,
    Complex.ofReal_one]

theorem star_lctChirp_mul (A : SL(2, ℝ)) (t : ℝ) : star (lctChirp A t) * lctChirp A t = 1 := by
  rw [mul_comm, lctChirp_mul_star]

@[fun_prop]
theorem continuous_lctChirp (A : SL(2, ℝ)) : Continuous (lctChirp A) := by
  change Continuous fun t : ℝ ↦ Complex.exp (((A 0 0 * t ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I)
  fun_prop

/-- Chirp modulation `upChirp A g t = lctChirp A t * g t`. -/
def upChirp (A : SL(2, ℝ)) (g : ℝ → ℂ) (t : ℝ) : ℂ := lctChirp A t * g t

theorem upChirp_def (A : SL(2, ℝ)) (g : ℝ → ℂ) : upChirp A g = fun t ↦ lctChirp A t * g t := rfl

@[simp, grind =]
theorem upChirp_apply (A : SL(2, ℝ)) (g : ℝ → ℂ) (t : ℝ) :
    upChirp A g t = lctChirp A t * g t := rfl

/-- Chirp demodulation `downChirp A g t = star (lctChirp A t) * g t`. -/
def downChirp (A : SL(2, ℝ)) (g : ℝ → ℂ) (t : ℝ) : ℂ := star (lctChirp A t) * g t

theorem downChirp_def (A : SL(2, ℝ)) (g : ℝ → ℂ) :
    downChirp A g = fun t ↦ star (lctChirp A t) * g t := rfl

@[simp, grind =]
theorem downChirp_apply (A : SL(2, ℝ)) (g : ℝ → ℂ) (t : ℝ) :
    downChirp A g t = star (lctChirp A t) * g t := rfl

@[simp]
theorem downChirp_upChirp (A : SL(2, ℝ)) (g : ℝ → ℂ) : downChirp A (upChirp A g) = g := by
  ext t; rw [downChirp_apply, upChirp_apply, ← mul_assoc, star_lctChirp_mul, one_mul]

@[simp]
theorem upChirp_downChirp (A : SL(2, ℝ)) (g : ℝ → ℂ) : upChirp A (downChirp A g) = g := by
  ext t; rw [upChirp_apply, downChirp_apply, ← mul_assoc, lctChirp_mul_star, one_mul]

theorem memLp_two_upChirp_iff (A : SL(2, ℝ)) {g : ℝ → ℂ} :
    MemLp (upChirp A g) 2 volume ↔ MemLp g 2 volume := by
  refine ⟨fun h ↦ ?_, fun h ↦ memLp_two_mul_unit_continuous (continuous_lctChirp A)
    (norm_lctChirp A) h⟩
  rw [show g = fun t ↦ star (lctChirp A t) * upChirp A g t from (downChirp_upChirp A g).symm]
  exact memLp_two_mul_unit_continuous (continuous_star.comp (continuous_lctChirp A))
    (fun t ↦ by simp only [Function.comp_apply, norm_star, norm_lctChirp]) h

theorem memLp_two_downChirp_iff (A : SL(2, ℝ)) {g : ℝ → ℂ} :
    MemLp (downChirp A g) 2 volume ↔ MemLp g 2 volume := by
  refine ⟨fun h ↦ ?_, fun h ↦ memLp_two_mul_unit_continuous
    (continuous_star.comp (continuous_lctChirp A))
    (fun t ↦ by simp only [Function.comp_apply, norm_star, norm_lctChirp]) h⟩
  rw [show g = upChirp A (downChirp A g) from (upChirp_downChirp A g).symm]
  exact memLp_two_mul_unit_continuous (continuous_lctChirp A) (norm_lctChirp A) h

/-- Identification of `(upChirp A g)` in `L²(ℝ)` with `chirpMulLIE (A 0 0 / A 0 1) (hg.toLp g)`. -/
theorem toLp_upChirp_eq_chirpMulLIE (A : SL(2, ℝ)) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    ((memLp_two_upChirp_iff A).mpr hg).toLp (upChirp A g) =
      chirpMulLIE (A 0 0 / A 0 1) (hg.toLp g) := by
  apply Lp.ext
  filter_upwards [((memLp_two_upChirp_iff A).mpr hg).coeFn_toLp,
    coeFn_chirpMulLIE (A 0 0 / A 0 1) (hg.toLp g), hg.coeFn_toLp] with t h1 h2 h3
  rw [h1, h2, h3, upChirp_apply, lctChirp_apply]; congr 2; push_cast; ring

end ChirpModulation

/-! ### 2. LCT Band-Limited Spaces and Fourier Equivalences -/

section LCTBandLimited

namespace Lp

/-- An `L²` function `g : Lp ℂ 2 volume` is `(A, Ω)`-LCT-band-limited if `(lct1DLIE A g) ω = 0`
for almost every `ω` with `Ω < |ω|`. -/
def IsLCTBandLimited (A : SL(2, ℝ)) (Ω : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  ∀ᵐ ω ∂volume, Ω < |ω| → (lct1DLIE A g) ω = 0

theorem isLCTBandLimited_def (A : SL(2, ℝ)) (Ω : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    IsLCTBandLimited A Ω g = (∀ᵐ ω ∂volume, Ω < |ω| → (lct1DLIE A g) ω = 0) := rfl

@[grind =]
theorem isLCTBandLimited_iff (A : SL(2, ℝ)) (Ω : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    IsLCTBandLimited A Ω g ↔ ∀ᵐ ω ∂volume, Ω < |ω| → (lct1DLIE A g) ω = 0 := Iff.rfl

theorem IsLCTBandLimited.mono {A : SL(2, ℝ)} {Ω₁ Ω₂ : ℝ} (hΩ : Ω₁ ≤ Ω₂)
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : IsLCTBandLimited A Ω₁ g) :
    IsLCTBandLimited A Ω₂ g := by
  rw [isLCTBandLimited_iff] at hg ⊢; exact hg.mono fun _ hω hlt ↦ hω (lt_of_le_of_lt hΩ hlt)

@[simp]
theorem isLCTBandLimited_zero (A : SL(2, ℝ)) (Ω : ℝ) :
    IsLCTBandLimited A Ω (0 : Lp ℂ 2 (volume : Measure ℝ)) := by
  rw [isLCTBandLimited_iff, map_zero]
  exact (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).mono fun _ hω _ ↦ hω

theorem IsLCTBandLimited.add {A : SL(2, ℝ)} {Ω : ℝ} {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsLCTBandLimited A Ω f) (hg : IsLCTBandLimited A Ω g) :
    IsLCTBandLimited A Ω (f + g) := by
  rw [isLCTBandLimited_iff, map_add]
  filter_upwards [hf, hg, Lp.coeFn_add (lct1DLIE A f) (lct1DLIE A g)] with ω h1 h2 hadd hlt
  rw [hadd, Pi.add_apply, h1 hlt, h2 hlt, add_zero]

theorem IsLCTBandLimited.neg {A : SL(2, ℝ)} {Ω : ℝ} {g : Lp ℂ 2 (volume : Measure ℝ)}
    (hg : IsLCTBandLimited A Ω g) : IsLCTBandLimited A Ω (-g) := by
  rw [isLCTBandLimited_iff, map_neg]
  filter_upwards [hg, Lp.coeFn_neg (lct1DLIE A g)] with ω h1 hneg hlt
  rw [hneg, Pi.neg_apply, h1 hlt, neg_zero]

theorem IsLCTBandLimited.sub {A : SL(2, ℝ)} {Ω : ℝ} {f g : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : IsLCTBandLimited A Ω f) (hg : IsLCTBandLimited A Ω g) :
    IsLCTBandLimited A Ω (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem IsLCTBandLimited.smul {A : SL(2, ℝ)} {Ω : ℝ} (c : ℂ) {g : Lp ℂ 2 (volume : Measure ℝ)}
    (hg : IsLCTBandLimited A Ω g) : IsLCTBandLimited A Ω (c • g) := by
  rw [isLCTBandLimited_iff, map_smul]
  filter_upwards [hg, Lp.coeFn_smul c (lct1DLIE A g)] with ω h1 hsmul hlt
  rw [hsmul, Pi.smul_apply, h1 hlt, smul_zero]

theorem IsLCTBandLimited.eq_zero_of_lt_zero {A : SL(2, ℝ)} {Ω : ℝ} (hΩ : Ω < 0)
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : IsLCTBandLimited A Ω g) : g = 0 := by
  apply (lct1DLIE A).injective; rw [map_zero]; refine Lp.ext ?_
  filter_upwards [hg, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ω hω h0
  rw [h0]; exact hω (lt_of_lt_of_le hΩ (abs_nonneg ω))

/-- The `ℂ`-linear subspace of `(A, Ω)`-LCT-band-limited functions in `L²(ℝ, ℂ)`. -/
def lctBandLimitedSubspace (A : SL(2, ℝ)) (Ω : ℝ) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) where
  carrier := {g | IsLCTBandLimited A Ω g}
  add_mem' := by exact IsLCTBandLimited.add
  zero_mem' := by exact isLCTBandLimited_zero A Ω
  smul_mem' := by intro c _ h; exact h.smul c

@[simp, grind =]
theorem mem_lctBandLimitedSubspace (A : SL(2, ℝ)) (Ω : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    g ∈ lctBandLimitedSubspace A Ω ↔ IsLCTBandLimited A Ω g := Iff.rfl

theorem lctBandLimitedSubspace_mono (A : SL(2, ℝ)) {Ω₁ Ω₂ : ℝ} (hΩ : Ω₁ ≤ Ω₂) :
    lctBandLimitedSubspace A Ω₁ ≤ lctBandLimitedSubspace A Ω₂ := fun _ hg ↦ hg.mono hΩ

/-- In the nondegenerate regime `A 0 1 ≠ 0`, `Lp.IsLCTBandLimited A Ω g` is equivalent to
`Lp.IsBandLimited (Ω / |A 0 1|) (chirpMulLIE (A 0 0 / A 0 1) g)`. -/
theorem isLCTBandLimited_iff_isBandLimited_chirpMulLIE {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (Ω : ℝ)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    IsLCTBandLimited A Ω g ↔ Lp.IsBandLimited (Ω / |A 0 1|) (chirpMulLIE (A 0 0 / A 0 1) g) := by
  set h : Lp ℂ 2 (volume : Measure ℝ) :=
    bochnerPlancherelEquiv ℝ ℂ (chirpMulLIE (A 0 0 / A 0 1) g)
  have hcomp : lct1DLIE A g = lctPhaseFactor (A 0 1) • chirpMulLIE (A 1 1 / A 0 1)
      (dilateLinearIsometryEquiv ℝ ℂ (A 0 1)⁻¹ (inv_ne_zero hb) h) := by
    rw [lct1DLIE_eq_comp_of_ne_zero hb, scaleLIE_eq_dilateLinearIsometryEquiv,
      angularFourierLIE_eq_bochnerPlancherelEquiv]
  have hae : (⇑(lct1DLIE A g) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ lctPhaseFactor (A 0 1) *
        Complex.exp (((A 1 1 / A 0 1 * ω ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
        ((|(A 0 1)⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * h ((A 0 1)⁻¹ * ω) := by
    let u := dilateLinearIsometryEquiv ℝ ℂ (A 0 1)⁻¹ (inv_ne_zero hb) h
    let v := chirpMulLIE (A 1 1 / A 0 1) u
    have h1 : (⇑(lct1DLIE A g) : ℝ → ℂ) =ᵐ[volume] fun ω ↦ lctPhaseFactor (A 0 1) * v ω := by
      rw [hcomp]; filter_upwards [Lp.coeFn_smul (lctPhaseFactor (A 0 1)) v] with ω hω
      simpa [smul_eq_mul] using hω
    have h3 : (⇑u : ℝ → ℂ) =ᵐ[volume]
        fun ω ↦ ((|(A 0 1)⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * h ((A 0 1)⁻¹ * ω) := by
      filter_upwards [coeFn_dilateLinearIsometryEquiv (A 0 1)⁻¹ (inv_ne_zero hb) h] with ω hω
      simpa [u, Module.finrank_self, Complex.real_smul, smul_eq_mul] using hω
    filter_upwards [h1, coeFn_chirpMulLIE (A 1 1 / A 0 1) u, h3] with ω hw1 hw2 hw3
    rw [hw1, hw2, hw3]; ring
  have hpref_ne : ∀ ω : ℝ, lctPhaseFactor (A 0 1) *
      Complex.exp (((A 1 1 / A 0 1 * ω ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
      ((|(A 0 1)⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := fun _ ↦
    mul_ne_zero (mul_ne_zero (lctPhaseFactor_ne_zero hb) (Complex.exp_ne_zero _))
      (by exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr (inv_ne_zero hb)) _).ne')
  rw [isLCTBandLimited_iff, Lp.isBandLimited_iff]
  change (∀ᵐ ω ∂volume, Ω < |ω| → (lct1DLIE A g) ω = 0) ↔
    (∀ᵐ ξ ∂volume, Ω / |A 0 1| < |ξ| → h ξ = 0)
  have hb_pos : 0 < |A 0 1| := abs_pos.mpr hb
  constructor
  · intro hlct; have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hb
    filter_upwards [hqmp.ae hlct, hqmp.ae hae] with ξ hξ1 hξ2 hlt
    simp only [smul_eq_mul] at hξ1 hξ2
    have hzero := hξ1 (by rw [abs_mul]; exact (div_lt_iff₀' hb_pos).mp hlt)
    rw [hξ2, ← mul_assoc, inv_mul_cancel₀ hb, one_mul, mul_eq_zero] at hzero
    exact hzero.resolve_left (hpref_ne (A 0 1 * ξ))
  · intro hbl
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hb)
    filter_upwards [hqmp.ae hbl, hae] with ω hω1 hω2 hlt
    simp only [smul_eq_mul] at hω1
    have hlt' : Ω / |A 0 1| < |(A 0 1)⁻¹ * ω| := by
      rw [abs_mul, abs_inv, inv_mul_eq_div]; exact div_lt_div_of_pos_right hlt hb_pos
    rw [hω2, hω1 hlt', mul_zero]

end Lp

/-- A function `g : ℝ → ℂ` is `(A, Ω)`-LCT-band-limited if `g ∈ L²(ℝ, ℂ)` and its `L²` class
satisfies `Lp.IsLCTBandLimited A Ω`. -/
def IsLCTBandLimited (A : SL(2, ℝ)) (Ω : ℝ) (g : ℝ → ℂ) : Prop :=
  ∃ hg : MemLp g 2 volume, Lp.IsLCTBandLimited A Ω (hg.toLp g)

theorem isLCTBandLimited_def (A : SL(2, ℝ)) (Ω : ℝ) (g : ℝ → ℂ) :
    IsLCTBandLimited A Ω g = (∃ hg : MemLp g 2 volume, Lp.IsLCTBandLimited A Ω (hg.toLp g)) := rfl

@[grind =]
theorem isLCTBandLimited_iff (A : SL(2, ℝ)) (Ω : ℝ) (g : ℝ → ℂ) :
    IsLCTBandLimited A Ω g ↔ ∃ hg : MemLp g 2 volume, Lp.IsLCTBandLimited A Ω (hg.toLp g) :=
  Iff.rfl

theorem IsLCTBandLimited.memLp_two {A : SL(2, ℝ)} {Ω : ℝ} {g : ℝ → ℂ}
    (hg : IsLCTBandLimited A Ω g) : MemLp g 2 volume := hg.1

theorem isLCTBandLimited_iff_lp {A : SL(2, ℝ)} {Ω : ℝ} {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    IsLCTBandLimited A Ω g ↔ Lp.IsLCTBandLimited A Ω (hg.toLp g) :=
  ⟨fun ⟨hg', h'⟩ ↦ by
    rwa [show hg.toLp g = hg'.toLp g from Lp.ext (hg.coeFn_toLp.trans hg'.coeFn_toLp.symm)],
    fun h ↦ ⟨hg, h⟩⟩

theorem IsLCTBandLimited.lp_isLCTBandLimited {A : SL(2, ℝ)} {Ω : ℝ} {g : ℝ → ℂ}
    (hg : IsLCTBandLimited A Ω g) : Lp.IsLCTBandLimited A Ω (hg.memLp_two.toLp g) :=
  (isLCTBandLimited_iff_lp hg.memLp_two).mp hg

theorem Lp.IsLCTBandLimited.isLCTBandLimited_coeFn {A : SL(2, ℝ)} {Ω : ℝ}
    {g : Lp ℂ 2 (volume : Measure ℝ)} (hg : Lp.IsLCTBandLimited A Ω g) :
    MeasureTheory.IsLCTBandLimited A Ω (g : ℝ → ℂ) :=
  (isLCTBandLimited_iff_lp (Lp.memLp g)).mpr (by rwa [Lp.toLp_coeFn g (Lp.memLp g)])

theorem IsLCTBandLimited.mono {A : SL(2, ℝ)} {Ω₁ Ω₂ : ℝ} (hΩ : Ω₁ ≤ Ω₂) {g : ℝ → ℂ}
    (hg : IsLCTBandLimited A Ω₁ g) : IsLCTBandLimited A Ω₂ g :=
  ⟨hg.memLp_two, hg.lp_isLCTBandLimited.mono hΩ⟩

@[simp]
theorem isLCTBandLimited_zero (A : SL(2, ℝ)) (Ω : ℝ) : IsLCTBandLimited A Ω (0 : ℝ → ℂ) := by
  rw [isLCTBandLimited_iff_lp (MemLp.zero (p := 2) (μ := volume)), MemLp.toLp_zero]
  exact Lp.isLCTBandLimited_zero A Ω

theorem IsLCTBandLimited.add {A : SL(2, ℝ)} {Ω : ℝ} {f g : ℝ → ℂ}
    (hf : IsLCTBandLimited A Ω f) (hg : IsLCTBandLimited A Ω g) :
    IsLCTBandLimited A Ω (f + g) := by
  refine (isLCTBandLimited_iff_lp (hf.memLp_two.add hg.memLp_two)).mpr ?_
  rw [MemLp.toLp_add hf.memLp_two hg.memLp_two]
  exact hf.lp_isLCTBandLimited.add hg.lp_isLCTBandLimited

theorem IsLCTBandLimited.neg {A : SL(2, ℝ)} {Ω : ℝ} {g : ℝ → ℂ}
    (hg : IsLCTBandLimited A Ω g) : IsLCTBandLimited A Ω (-g) := by
  refine (isLCTBandLimited_iff_lp hg.memLp_two.neg).mpr ?_
  rw [MemLp.toLp_neg]; exact hg.lp_isLCTBandLimited.neg

theorem IsLCTBandLimited.sub {A : SL(2, ℝ)} {Ω : ℝ} {f g : ℝ → ℂ}
    (hf : IsLCTBandLimited A Ω f) (hg : IsLCTBandLimited A Ω g) :
    IsLCTBandLimited A Ω (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem IsLCTBandLimited.smul {A : SL(2, ℝ)} {Ω : ℝ} (c : ℂ) {g : ℝ → ℂ}
    (hg : IsLCTBandLimited A Ω g) : IsLCTBandLimited A Ω (c • g) := by
  refine (isLCTBandLimited_iff_lp (hg.memLp_two.const_smul c)).mpr ?_
  rw [MemLp.toLp_const_smul]; exact hg.lp_isLCTBandLimited.smul c

theorem IsLCTBandLimited.of_ae_eq {A : SL(2, ℝ)} {Ω : ℝ} {f g : ℝ → ℂ}
    (hf : IsLCTBandLimited A Ω f) (hfg : f =ᵐ[volume] g) : IsLCTBandLimited A Ω g := by
  have hg : MemLp g 2 volume := hf.memLp_two.ae_eq hfg; refine ⟨hg, ?_⟩
  rw [show hg.toLp g = hf.memLp_two.toLp f from
    Lp.ext (hg.coeFn_toLp.trans (hfg.symm.trans hf.memLp_two.coeFn_toLp.symm))]
  exact hf.lp_isLCTBandLimited

theorem isLCTBandLimited_congr_ae {A : SL(2, ℝ)} {Ω : ℝ} {f g : ℝ → ℂ} (hfg : f =ᵐ[volume] g) :
    IsLCTBandLimited A Ω f ↔ IsLCTBandLimited A Ω g :=
  ⟨fun h ↦ h.of_ae_eq hfg, fun h ↦ h.of_ae_eq hfg.symm⟩

theorem IsLCTBandLimited.ae_eq_zero_of_lt_zero {A : SL(2, ℝ)} {Ω : ℝ} (hΩ : Ω < 0)
    {g : ℝ → ℂ} (hg : IsLCTBandLimited A Ω g) : g =ᵐ[volume] 0 := by
  have hlp : hg.memLp_two.toLp g = 0 := hg.lp_isLCTBandLimited.eq_zero_of_lt_zero hΩ
  exact hg.memLp_two.coeFn_toLp.symm.trans (hlp ▸ Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))

private lemma lp_isBandLimited_iff_isPaleyWiener (σ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.IsBandLimited σ f ↔ Lp.IsPaleyWiener (σ / (2 * Real.pi)) f := by
  have hc_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hc_ne : (2 * Real.pi : ℝ) ≠ 0 := hc_pos.ne'
  have hinv_ne : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero hc_ne
  have hcoe : (⇑(Lp.bochnerPlancherelEquiv ℝ ℂ f) : ℝ → ℂ) =ᵐ[volume]
      fun ω : ℝ ↦ ((|(2 * Real.pi)⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        (Lp.fourierTransformₗᵢ ℝ ℂ f) ((2 * Real.pi)⁻¹ * ω) := by
    rw [Lp.bochnerPlancherelEquiv_def, LinearIsometryEquiv.trans_apply]
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (2 * Real.pi)⁻¹ hinv_ne
      (Lp.fourierTransformₗᵢ ℝ ℂ f)] with ω hω
    simpa [Module.finrank_self, Complex.real_smul, smul_eq_mul] using hω
  have hpref_ne : ((|(2 * Real.pi)⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (abs_pos.mpr hinv_ne) _).ne'
  rw [Lp.isBandLimited_iff, Lp.isPaleyWiener_iff]
  constructor
  · intro hbl; have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc_ne
    filter_upwards [hqmp.ae hbl, hqmp.ae hcoe] with ξ h1 h2 hlt
    simp only [smul_eq_mul] at h1 h2
    have hzero := h1 (by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hc_pos]; exact (div_lt_iff₀' hc_pos).mp hlt)
    rw [h2, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul, mul_eq_zero] at hzero
    exact hzero.resolve_left hpref_ne
  · intro hpw; have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hinv_ne
    filter_upwards [hqmp.ae hpw, hcoe] with ω h1 h2 hlt
    simp only [smul_eq_mul] at h1
    have hlt' : σ / (2 * Real.pi) < |(2 * Real.pi)⁻¹ * ω| := by
      rw [abs_mul, abs_inv, abs_of_pos hc_pos, inv_mul_eq_div]
      exact div_lt_div_of_pos_right hlt hc_pos
    rw [h2, h1 hlt', mul_zero]

/-- Equivalence between angular-frequency bandlimitedness `IsBandLimited σ f` and
ordinary-frequency Paley–Wiener membership `IsPaleyWiener (σ / (2 * π)) f`. -/
theorem isBandLimited_iff_isPaleyWiener (σ : ℝ) (f : ℝ → ℂ) :
    IsBandLimited σ f ↔ IsPaleyWiener (σ / (2 * Real.pi)) f := by
  rw [isBandLimited_iff_memLp_and_ae, isPaleyWiener_def]
  exact exists_congr fun hf ↦ lp_isBandLimited_iff_isPaleyWiener σ (hf.toLp f)

/-- In the nondegenerate regime `A 0 1 ≠ 0`, `IsLCTBandLimited A Ω g` is equivalent to
`IsBandLimited (Ω / |A 0 1|) (upChirp A g)`. -/
theorem isLCTBandLimited_iff_isBandLimited_upChirp {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (Ω : ℝ)
    (g : ℝ → ℂ) : IsLCTBandLimited A Ω g ↔ IsBandLimited (Ω / |A 0 1|) (upChirp A g) := by
  rw [isLCTBandLimited_iff, isBandLimited_iff_memLp_and_ae]
  constructor
  · rintro ⟨hg, hlct⟩; refine ⟨(memLp_two_upChirp_iff A).mpr hg, ?_⟩
    rw [toLp_upChirp_eq_chirpMulLIE]
    exact (Lp.isLCTBandLimited_iff_isBandLimited_chirpMulLIE hb Ω (hg.toLp g)).mp hlct
  · rintro ⟨hup, hbl⟩; have hg : MemLp g 2 volume := (memLp_two_upChirp_iff A).mp hup
    refine ⟨hg, (Lp.isLCTBandLimited_iff_isBandLimited_chirpMulLIE hb Ω (hg.toLp g)).mpr ?_⟩
    have hto : chirpMulLIE (A 0 0 / A 0 1) (hg.toLp g) = hup.toLp (upChirp A g) :=
      (toLp_upChirp_eq_chirpMulLIE A hg).symm
    rwa [hto]

/-- In the nondegenerate regime `A 0 1 ≠ 0`, `IsLCTBandLimited A Ω g` is equivalent to
`IsPaleyWiener (Ω / (2 * π * |A 0 1|)) (upChirp A g)`. -/
theorem isLCTBandLimited_iff_isPaleyWiener_upChirp {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (Ω : ℝ)
    (g : ℝ → ℂ) :
    IsLCTBandLimited A Ω g ↔ IsPaleyWiener (Ω / (2 * Real.pi * |A 0 1|)) (upChirp A g) := by
  rw [isLCTBandLimited_iff_isBandLimited_upChirp hb Ω g, isBandLimited_iff_isPaleyWiener,
    div_div, mul_comm |A 0 1| (2 * Real.pi)]

/-- Every `(A, Ω)`-LCT-band-limited function with `A 0 1 ≠ 0` agrees almost everywhere with a
continuous `(A, Ω)`-LCT-band-limited function. -/
theorem IsLCTBandLimited.exists_continuous_ae_eq {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {Ω : ℝ}
    {g : ℝ → ℂ} (hg : IsLCTBandLimited A Ω g) :
    ∃ g₀ : ℝ → ℂ, Continuous g₀ ∧ IsLCTBandLimited A Ω g₀ ∧ g =ᵐ[volume] g₀ := by
  obtain ⟨f₀, hf₀_cont, hf₀_ae⟩ :=
    ((isLCTBandLimited_iff_isBandLimited_upChirp hb Ω g).mp hg).exists_continuous_ae_eq
  have hae : g =ᵐ[volume] downChirp A f₀ := by
    filter_upwards [hf₀_ae] with t ht
    rw [← downChirp_upChirp A g, downChirp_apply, downChirp_apply, ht]
  exact ⟨downChirp A f₀, (continuous_star.comp (continuous_lctChirp A)).mul hf₀_cont,
    hg.of_ae_eq hae, hae⟩

/-- Whenever `A 0 0 = 0` and `A 0 1 = 1` (in particular at the Fourier quarter-turn),
`IsLCTBandLimited A Ω g` coincides with Fourier bandlimitedness `IsBandLimited Ω g`. -/
theorem isLCTBandLimited_fourier_iff {A : SL(2, ℝ)} (h00 : A 0 0 = 0) (h01 : A 0 1 = 1)
    (Ω : ℝ) (g : ℝ → ℂ) :
    IsLCTBandLimited A Ω g ↔ IsBandLimited Ω g := by
  have hb : A 0 1 ≠ 0 := by rw [h01]; exact one_ne_zero
  rw [isLCTBandLimited_iff_isBandLimited_upChirp hb Ω g, h01, abs_one, div_one]
  have hup : upChirp A g = g := by ext t; simp [upChirp_apply, lctChirp_apply, h00]
  rw [hup]

end LCTBandLimited

end MeasureTheory

end

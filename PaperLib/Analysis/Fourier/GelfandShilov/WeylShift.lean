module

public import PaperLib.Analysis.Gabor.Basic

import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Symmetric Heisenberg–Weyl Shifts and Metaplectic Symmetries on $L^2(\mathbb{R})$

This module develops the phase-space symplectic form on $\mathbb{R} \times \mathbb{R}$, the
symmetric Heisenberg–Weyl time-frequency shift operators
$$(\rho(x, \omega) f)(t) = e^{2\pi i \omega (t - x / 2)} f(t - x)$$
acting pointwise on $\mathbb{R} \to \mathbb{C}$ and unitarily on $L^2(\mathbb{R}, \mathbb{C})$,
their projective group law and commutator determined by the standard symplectic form, phase-free
metaplectic intertwining under Fourier transform, dilation, quadratic time chirp, and frequency
shear chirp, normal-form reductions for collinear rays and noncollinear pairs, and equivalence of
finite linear independence across representations together with unconditional 1-point and 2-point
linear independence for arbitrary nonzero $L^2(\mathbb{R})$ windows.

## Main declarations

- Symplectic form (`PaperLib.Gabor`): `symplecticForm`, `symplecticForm_self`,
  `symplecticForm_swap`, `symplecticForm_zero_left`, `symplecticForm_zero_right`,
  `symplecticForm_add_left`, `symplecticForm_add_right`, `symplecticForm_smul_left`,
  `symplecticForm_smul_right`, `symplecticForm_neg_left`, `symplecticForm_neg_right`,
  `symplecticForm_sub_left`, `symplecticForm_sub_right`, `symplecticForm_eq_zero_iff`.
- Symmetric Heisenberg–Weyl shifts (`PaperLib.Gabor`): `weylShiftFun`, `weylShiftFun_const_mul`,
  `weylShiftFun_add`, `weylShiftFun_smul`, `weylShiftFun_eq_phase_mul_timeFreqShiftFun`,
  `weylShiftLp`, `weylShiftLp_eq_phase_smul_timeFreqShiftLp`, `coeFn_weylShiftLp`,
  `coeFn_weylShiftLp_toLp`, `weylShiftLp_symm`, `MemWienerShiftSpace.weylShiftFun`.
- Projective Weyl composition laws (`PaperLib.Gabor`): `weylShiftFun_weylShiftFun`,
  `weylShiftLp_weylShiftLp`, `weylShiftFun_comm`, `weylShiftLp_comm`.
- Metaplectic symmetries & normal forms (`PaperLib.Gabor`): `fourierTransform_weylShiftLp`,
  `fourierTransform_symm_weylShiftLp`, `dilateLinearIsometryEquiv_weylShiftLp`, `chirpFun`,
  `chirpLp`, `coeFn_chirpLp`, `coeFn_chirpLp_toLp`, `chirpLp_add`, `chirpLp_weylShiftLp`,
  `freqChirpLp`, `freqChirpLp_add`, `freqChirpLp_weylShiftLp`,
  `exists_unitary_weylShiftLp_collinear`, `exists_unitary_weylShiftLp_linear_pair`,
  `exists_unitary_weylShiftLp_pair`.
- Linear independence bridges & witnesses (`PaperLib.Gabor`):
  `linearIndependent_weylShiftLp_iff_timeFreqShiftLp`,
  `linearIndependent_weylShiftFun_iff_timeFreqShiftFun`,
  `linearIndependent_weylShiftLp_add_const_iff`,
  `linearIndependent_weylShiftLp_fourierTransform_iff`, `toLp_ne_zero_iff_ne_zero`,
  `linearIndependent_weylShiftLp_toLp_iff`, `linearIndependent_weylShiftLp_of_subsingleton`,
  `linearIndependent_weylShiftLp_of_card_le_two`, `linearIndependent_weylShiftFun_of_card_le_two`,
  `linearIndependent_weylShiftFun_inv_one_add_sq_pair`,
  `not_linearIndependent_weylShiftLp_zero`, `not_linearIndependent_weylShiftLp_of_not_injective`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology Gabor
open scoped ENNReal FourierTransform

namespace PaperLib.Gabor

/-! ### Standard symplectic form on `ℝ × ℝ` -/

/-- The standard symplectic form `[z₁, z₂] = x₁ ω₂ - ω₁ x₂` on the time-frequency plane
`ℝ × ℝ`. -/
def symplecticForm (z₁ z₂ : ℝ × ℝ) : ℝ := z₁.1 * z₂.2 - z₁.2 * z₂.1

theorem symplecticForm_def (z₁ z₂ : ℝ × ℝ) :
    symplecticForm z₁ z₂ = z₁.1 * z₂.2 - z₁.2 * z₂.1 := by rfl

@[simp, grind =] theorem symplecticForm_apply (z₁ z₂ : ℝ × ℝ) :
    symplecticForm z₁ z₂ = z₁.1 * z₂.2 - z₁.2 * z₂.1 := by rfl

/-- Alternation of the standard symplectic form: `[z, z] = 0`. -/
theorem symplecticForm_self (z : ℝ × ℝ) : symplecticForm z z = 0 := by
  simp only [symplecticForm_apply]; ring

/-- Skew-symmetry of the standard symplectic form: `[z₂, z₁] = -[z₁, z₂]`. -/
theorem symplecticForm_swap (z₁ z₂ : ℝ × ℝ) :
    symplecticForm z₂ z₁ = -symplecticForm z₁ z₂ := by
  simp only [symplecticForm_apply]; ring

/-- Evaluating `symplecticForm` at `0` on the left yields `0`. -/
theorem symplecticForm_zero_left (z : ℝ × ℝ) : symplecticForm 0 z = 0 := by
  simp [symplecticForm_apply]

/-- Evaluating `symplecticForm` at `0` on the right yields `0`. -/
theorem symplecticForm_zero_right (z : ℝ × ℝ) : symplecticForm z 0 = 0 := by
  simp [symplecticForm_apply]

/-- Left additivity of `symplecticForm`. -/
theorem symplecticForm_add_left (z₁ z₂ z₃ : ℝ × ℝ) :
    symplecticForm (z₁ + z₂) z₃ = symplecticForm z₁ z₃ + symplecticForm z₂ z₃ := by
  simp only [symplecticForm_apply, Prod.fst_add, Prod.snd_add]; ring

/-- Right additivity of `symplecticForm`. -/
theorem symplecticForm_add_right (z₁ z₂ z₃ : ℝ × ℝ) :
    symplecticForm z₁ (z₂ + z₃) = symplecticForm z₁ z₂ + symplecticForm z₁ z₃ := by
  simp only [symplecticForm_apply, Prod.fst_add, Prod.snd_add]; ring

/-- Left `ℝ`-homogeneity of `symplecticForm`. -/
theorem symplecticForm_smul_left (c : ℝ) (z₁ z₂ : ℝ × ℝ) :
    symplecticForm (c • z₁) z₂ = c * symplecticForm z₁ z₂ := by
  simp only [symplecticForm_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Right `ℝ`-homogeneity of `symplecticForm`. -/
theorem symplecticForm_smul_right (c : ℝ) (z₁ z₂ : ℝ × ℝ) :
    symplecticForm z₁ (c • z₂) = c * symplecticForm z₁ z₂ := by
  simp only [symplecticForm_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Left negation law for `symplecticForm`. -/
theorem symplecticForm_neg_left (z₁ z₂ : ℝ × ℝ) :
    symplecticForm (-z₁) z₂ = -symplecticForm z₁ z₂ := by
  simp only [symplecticForm_apply, Prod.fst_neg, Prod.snd_neg]; ring

/-- Right negation law for `symplecticForm`. -/
theorem symplecticForm_neg_right (z₁ z₂ : ℝ × ℝ) :
    symplecticForm z₁ (-z₂) = -symplecticForm z₁ z₂ := by
  simp only [symplecticForm_apply, Prod.fst_neg, Prod.snd_neg]; ring

/-- Left subtraction law for `symplecticForm`. -/
theorem symplecticForm_sub_left (z₁ z₂ z₃ : ℝ × ℝ) :
    symplecticForm (z₁ - z₂) z₃ = symplecticForm z₁ z₃ - symplecticForm z₂ z₃ := by
  simp only [symplecticForm_apply, Prod.fst_sub, Prod.snd_sub]; ring

/-- Right subtraction law for `symplecticForm`. -/
theorem symplecticForm_sub_right (z₁ z₂ z₃ : ℝ × ℝ) :
    symplecticForm z₁ (z₂ - z₃) = symplecticForm z₁ z₂ - symplecticForm z₁ z₃ := by
  simp only [symplecticForm_apply, Prod.fst_sub, Prod.snd_sub]; ring

/-- For nonzero `z₁ ∈ ℝ × ℝ`, the symplectic form `[z₁, z₂]` vanishes if and only if `z₂` is a
real scalar multiple of `z₁`. -/
theorem symplecticForm_eq_zero_iff {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ≠ 0) :
    symplecticForm z₁ z₂ = 0 ↔ ∃ t : ℝ, z₂ = t • z₁ := by
  constructor
  · intro h
    rw [symplecticForm_apply, sub_eq_zero] at h
    by_cases h1 : z₁.1 ≠ 0
    · refine ⟨z₂.1 / z₁.1, Prod.ext (by simp [smul_eq_mul, div_mul_cancel₀ _ h1]) ?_⟩
      simp only [Prod.smul_snd, smul_eq_mul]
      calc z₂.2 = (z₁.1 * z₂.2) / z₁.1 := (mul_div_cancel_left₀ z₂.2 h1).symm
        _ = (z₁.2 * z₂.1) / z₁.1 := by rw [h]
        _ = z₂.1 / z₁.1 * z₁.2 := by ring
    · push Not at h1
      have h2 : z₁.2 ≠ 0 := fun h2 ↦ hz₁ (Prod.ext h1 h2)
      have hz21 : z₂.1 = 0 := by
        rw [h1, zero_mul] at h
        exact (mul_eq_zero.mp h.symm).resolve_left h2
      exact ⟨z₂.2 / z₁.2, Prod.ext (by simp [hz21, h1])
        (by simp [smul_eq_mul, div_mul_cancel₀ _ h2])⟩
  · rintro ⟨t, rfl⟩
    rw [symplecticForm_smul_right, symplecticForm_self, mul_zero]

/-! ### Pointwise and unitary `L²(ℝ)` symmetric Heisenberg–Weyl shifts -/

private lemma norm_exp_weyl_phase (z : ℝ × ℝ) (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z.2 * (t - z.1 / 2))‖ = 1 := by
  rw [show (2 * Real.pi * Complex.I * z.2 * (t - z.1 / 2) : ℂ) =
    ((2 * Real.pi * z.2 * (t - z.1 / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_exp_half_prod (a b : ℝ) :
    ‖Complex.exp (-(Real.pi * Complex.I * a * b))‖ = 1 := by
  rw [show (-(Real.pi * Complex.I * a * b) : ℂ) =
    ((-(Real.pi * a * b) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Pointwise symmetric Heisenberg–Weyl shift
`(ρ(x, ω) f)(t) = exp (2π i ω (t - x / 2)) * f (t - x)` for `z = (x, ω) ∈ ℝ × ℝ`. -/
def weylShiftFun (z : ℝ × ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * z.2 * (t - z.1 / 2)) * f (t - z.1)

theorem weylShiftFun_def (z : ℝ × ℝ) (f : ℝ → ℂ) :
    weylShiftFun z f =
      fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * z.2 * (t - z.1 / 2)) * f (t - z.1) := by
  rfl

@[simp, grind =] theorem weylShiftFun_apply (z : ℝ × ℝ) (f : ℝ → ℂ) (t : ℝ) :
    weylShiftFun z f t =
      Complex.exp (2 * Real.pi * Complex.I * z.2 * (t - z.1 / 2)) * f (t - z.1) := by rfl

@[simp, grind =] theorem weylShiftFun_zero (f : ℝ → ℂ) : weylShiftFun 0 f = f := by
  funext t; simp [weylShiftFun_apply]

@[simp, grind =] theorem weylShiftFun_mk_zero_zero (f : ℝ → ℂ) : weylShiftFun (0, 0) f = f :=
  weylShiftFun_zero f

/-- Pointwise Weyl shifts commute with scalar multiplication `t ↦ c * f t`. -/
theorem weylShiftFun_const_mul (z : ℝ × ℝ) (c : ℂ) (f : ℝ → ℂ) :
    weylShiftFun z (fun t ↦ c * f t) = fun t ↦ c * weylShiftFun z f t := by
  funext t; simp only [weylShiftFun_apply]; ring

/-- Pointwise Weyl shifts distribute over function addition. -/
theorem weylShiftFun_add (z : ℝ × ℝ) (f₁ f₂ : ℝ → ℂ) :
    weylShiftFun z (f₁ + f₂) = weylShiftFun z f₁ + weylShiftFun z f₂ := by
  funext t; simp only [Pi.add_apply, weylShiftFun_apply]; ring

/-- Pointwise Weyl shifts commute with `ℂ`-scalar multiplication. -/
theorem weylShiftFun_smul (z : ℝ × ℝ) (c : ℂ) (f : ℝ → ℂ) :
    weylShiftFun z (c • f) = c • weylShiftFun z f := by
  funext t; simp only [Pi.smul_apply, smul_eq_mul, weylShiftFun_apply]; ring

/-- Exact phase bridge between the symmetric Weyl shift `weylShiftFun z` and the asymmetric
time-frequency shift `timeFreqShiftFun z.1 z.2`:
`ρ(x, ω) f (t) = exp (-π i x ω) * (M_ω T_x f)(t)`. -/
theorem weylShiftFun_eq_phase_mul_timeFreqShiftFun (z : ℝ × ℝ) (f : ℝ → ℂ) (t : ℝ) :
    weylShiftFun z f t =
      Complex.exp (-(Real.pi * Complex.I * z.1 * z.2)) * timeFreqShiftFun z.1 z.2 f t := by
  rw [weylShiftFun_apply, timeFreqShiftFun_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

private def unitScalarEquiv (u : ℂ) (hu : ‖u‖ = 1) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := u • LinearMap.id
      norm_map' := fun f ↦ by simp [norm_smul, hu] }
    (u⁻¹ • LinearMap.id)
    (LinearMap.ext fun f ↦ by simp [smul_smul, mul_inv_cancel₀ hu0])
    (LinearMap.ext fun f ↦ by simp [smul_smul, inv_mul_cancel₀ hu0])

/-- Unitary symmetric Heisenberg–Weyl shift operator
`ρ(z) : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²(ℝ, ℂ)` acting almost everywhere by `weylShiftFun z`. -/
def weylShiftLp (z : ℝ × ℝ) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (timeFreqShiftLp z.1 z.2).trans
    (unitScalarEquiv (Complex.exp (-(Real.pi * Complex.I * z.1 * z.2)))
      (norm_exp_half_prod z.1 z.2))

/-- Exact phase relation between `weylShiftLp` and `timeFreqShiftLp` on `L²(ℝ, ℂ)`:
`ρ(x, ω) f = exp (-π i x ω) • M_ω T_x f`. -/
theorem weylShiftLp_eq_phase_smul_timeFreqShiftLp (z : ℝ × ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    weylShiftLp z f =
      Complex.exp (-(Real.pi * Complex.I * z.1 * z.2)) • timeFreqShiftLp z.1 z.2 f := by rfl

theorem weylShiftLp_def (z : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    weylShiftLp z f =
      Complex.exp (-(Real.pi * Complex.I * z.1 * z.2)) • timeFreqShiftLp z.1 z.2 f := by rfl

/-- Almost-everywhere evaluation formula for `PaperLib.Gabor.weylShiftLp`. -/
theorem coeFn_weylShiftLp (z : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(weylShiftLp z f) : ℝ → ℂ) =ᵐ[volume] weylShiftFun z f := by
  filter_upwards [Lp.coeFn_smul (Complex.exp (-(Real.pi * Complex.I * z.1 * z.2)))
      (timeFreqShiftLp z.1 z.2 f), coeFn_timeFreqShiftLp z.1 z.2 f] with t hsmul htfs
  rw [weylShiftLp_eq_phase_smul_timeFreqShiftLp, hsmul, Pi.smul_apply, smul_eq_mul, htfs,
    ← weylShiftFun_eq_phase_mul_timeFreqShiftFun]

/-- Almost-everywhere evaluation of `weylShiftLp z` on `hg.toLp g`. -/
theorem coeFn_weylShiftLp_toLp (z : ℝ × ℝ) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    (⇑(weylShiftLp z (hg.toLp g)) : ℝ → ℂ) =ᵐ[volume] weylShiftFun z g := by
  filter_upwards [Lp.coeFn_smul (Complex.exp (-(Real.pi * Complex.I * z.1 * z.2)))
      (timeFreqShiftLp z.1 z.2 (hg.toLp g)),
    coeFn_timeFreqShiftLp_toLp z.1 z.2 hg] with t hsmul htfs
  rw [weylShiftLp_eq_phase_smul_timeFreqShiftLp, hsmul, Pi.smul_apply, smul_eq_mul, htfs,
    ← weylShiftFun_eq_phase_mul_timeFreqShiftFun]

@[simp, grind =] theorem weylShiftLp_zero (f : Lp ℂ 2 (volume : Measure ℝ)) :
    weylShiftLp 0 f = f := by simp [weylShiftLp_eq_phase_smul_timeFreqShiftLp]

@[simp, grind =] theorem weylShiftLp_mk_zero_zero (f : Lp ℂ 2 (volume : Measure ℝ)) :
    weylShiftLp (0, 0) f = f := weylShiftLp_zero f

/-- Membership in the Wiener shift space `W(L∞, ℓ¹)` is preserved under symmetric Weyl shifts. -/
theorem MemWienerShiftSpace.weylShiftFun {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    (z : ℝ × ℝ) : MemWienerShiftSpace (Gabor.weylShiftFun z g) := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  let k₀ : ℤ := ⌊z.1⌋
  let frac : ℝ := z.1 - (k₀ : ℝ)
  have hfrac0 : 0 ≤ frac := sub_nonneg.mpr (Int.floor_le z.1)
  have hfrac1 : frac < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one z.1)
  have hmeas_shift : AEStronglyMeasurable (Gabor.weylShiftFun z g) volume :=
    (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * z.2 * (t - z.1 / 2))).aestronglyMeasurable.mul
      (hmeas.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume z.1).quasiMeasurePreserving)
  refine memWienerShiftSpace_iff.mpr
    ⟨hmeas_shift, fun k ↦ w (k - k₀) + w (k - k₀ - 1), fun _ ↦ add_nonneg (hw0 _) (hw0 _),
      ((Equiv.subRight k₀).summable_iff.mpr hwsum).add
        (((Equiv.subRight (k₀ + 1)).summable_iff.mpr hwsum).congr fun _ ↦ by simp [sub_sub]),
      fun k x hx ↦ ?_⟩
  rw [weylShiftFun_apply, norm_mul, norm_exp_weyl_phase, one_mul]
  by_cases hle : frac ≤ x
  · rw [show x + (k : ℝ) - z.1 = (x - frac) + ((k - k₀ : ℤ) : ℝ) by dsimp [frac]; push_cast; ring]
    exact (hbound (k - k₀) (x - frac) ⟨sub_nonneg.mpr hle, by linarith [hx.2]⟩).trans
      (le_add_of_nonneg_right (hw0 _))
  · rw [show x + (k : ℝ) - z.1 = (x - frac + 1) + ((k - k₀ - 1 : ℤ) : ℝ) by
      dsimp [frac]; push_cast; ring]
    exact (hbound (k - k₀ - 1) (x - frac + 1) ⟨by linarith [hx.1], by linarith⟩).trans
      (le_add_of_nonneg_left (hw0 _))

/-! ### Exact projective Weyl group composition laws -/

/-- Projective group composition law for pointwise symmetric Heisenberg–Weyl shifts:
`ρ(z₁)(ρ(z₂) f)(t) = exp (-π i [z₁, z₂]) * ρ(z₁ + z₂) f (t)`. -/
theorem weylShiftFun_weylShiftFun (z₁ z₂ : ℝ × ℝ) (f : ℝ → ℂ) :
    weylShiftFun z₁ (weylShiftFun z₂ f) =
      fun t ↦ Complex.exp (-(Real.pi * Complex.I * symplecticForm z₁ z₂)) *
        weylShiftFun (z₁ + z₂) f t := by
  funext t
  simp only [weylShiftFun_apply, symplecticForm_apply, Prod.fst_add, Prod.snd_add, sub_sub]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Commutator law for pointwise symmetric Heisenberg–Weyl shifts:
`ρ(z₁)(ρ(z₂) f)(t) = exp (-2π i [z₁, z₂]) * ρ(z₂)(ρ(z₁) f)(t)`. -/
theorem weylShiftFun_comm (z₁ z₂ : ℝ × ℝ) (f : ℝ → ℂ) :
    weylShiftFun z₁ (weylShiftFun z₂ f) =
      fun t ↦ Complex.exp (-2 * Real.pi * Complex.I * symplecticForm z₁ z₂) *
        weylShiftFun z₂ (weylShiftFun z₁ f) t := by
  funext t
  rw [congrFun (weylShiftFun_weylShiftFun z₁ z₂ f) t,
    congrFun (weylShiftFun_weylShiftFun z₂ z₁ f) t, add_comm z₂ z₁, symplecticForm_swap z₁ z₂,
    ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Projective group composition law for unitary `L²(ℝ)` Weyl shifts:
`ρ(z₁)(ρ(z₂) f) = exp (-π i [z₁, z₂]) • ρ(z₁ + z₂) f`. -/
theorem weylShiftLp_weylShiftLp (z₁ z₂ : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    weylShiftLp z₁ (weylShiftLp z₂ f) =
      Complex.exp (-(Real.pi * Complex.I * symplecticForm z₁ z₂)) • weylShiftLp (z₁ + z₂) f := by
  rw [weylShiftLp_eq_phase_smul_timeFreqShiftLp z₂ f, map_smul,
    weylShiftLp_eq_phase_smul_timeFreqShiftLp z₁, timeFreqShiftLp_apply, timeFreqShiftLp_apply,
    translateLp_modulateLp_comm, map_smul, timeFreqShiftLp_apply, ← translateLp_add,
    ← modulateLp_add, ← timeFreqShiftLp_apply, weylShiftLp_eq_phase_smul_timeFreqShiftLp,
    smul_smul, smul_smul, smul_smul]
  congr 1; simp only [symplecticForm_apply, Prod.fst_add, Prod.snd_add]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

@[simp, grind =] theorem weylShiftLp_symm (z : ℝ × ℝ) : (weylShiftLp z).symm = weylShiftLp (-z) :=
  LinearIsometryEquiv.ext fun f ↦ (weylShiftLp z).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, weylShiftLp_weylShiftLp, symplecticForm_neg_right,
      symplecticForm_self, neg_zero, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
      one_smul, add_neg_cancel, weylShiftLp_zero])

/-- Projective commutator identity for unitary `L²(ℝ)` Weyl shifts:
`ρ(z₁)(ρ(z₂) f) = exp (-2π i [z₁, z₂]) • ρ(z₂)(ρ(z₁) f)`. -/
theorem weylShiftLp_comm (z₁ z₂ : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    weylShiftLp z₁ (weylShiftLp z₂ f) =
      Complex.exp (-2 * Real.pi * Complex.I * symplecticForm z₁ z₂) •
        weylShiftLp z₂ (weylShiftLp z₁ f) := by
  rw [weylShiftLp_weylShiftLp z₁ z₂ f, weylShiftLp_weylShiftLp z₂ z₁ f, add_comm z₂ z₁,
    symplecticForm_swap z₁ z₂, smul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

/-! ### Phase-free metaplectic symmetries on `L²(ℝ)` -/

/-- Phase-free Fourier intertwining for symmetric Weyl shifts on `L²(ℝ, ℂ)`:
`𝓕 (ρ(x, ω) f) = ρ(ω, -x) (𝓕 f)`. -/
theorem fourierTransform_weylShiftLp (z : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierTransformₗᵢ ℝ ℂ (weylShiftLp z f) =
      weylShiftLp (z.2, -z.1) (Lp.fourierTransformₗᵢ ℝ ℂ f) := by
  rw [weylShiftLp_eq_phase_smul_timeFreqShiftLp, map_smul, fourierTransform_timeFreqShiftLp,
    weylShiftLp_eq_phase_smul_timeFreqShiftLp, smul_smul]
  congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Phase-free inverse Fourier intertwining for symmetric Weyl shifts on `L²(ℝ, ℂ)`:
`𝓕⁻¹ (ρ(x, ω) f) = ρ(-ω, x) (𝓕⁻¹ f)`. -/
theorem fourierTransform_symm_weylShiftLp (z : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm (weylShiftLp z f) =
      weylShiftLp (-z.2, z.1) ((Lp.fourierTransformₗᵢ ℝ ℂ).symm f) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, fourierTransform_weylShiftLp,
      LinearIsometryEquiv.apply_symm_apply, neg_neg])

/-- Phase-free unitary dilation intertwining for symmetric Weyl shifts on `L²(ℝ, ℂ)`:
`D_c (ρ(x, ω) f) = ρ(x / c, c * ω) (D_c f)` for any `c ≠ 0`. -/
theorem dilateLinearIsometryEquiv_weylShiftLp {c : ℝ} (hc : c ≠ 0) (z : ℝ × ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (weylShiftLp z f) =
      weylShiftLp (z.1 / c, c * z.2) (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc f) := by
  rw [weylShiftLp_eq_phase_smul_timeFreqShiftLp, map_smul,
    dilateLinearIsometryEquiv_timeFreqShiftLp hc, weylShiftLp_eq_phase_smul_timeFreqShiftLp]
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  congr 2; push_cast; field_simp [hcC]

/-- Pointwise quadratic time-chirp multiplier `(chirpFun r f)(t) = exp (π i r t²) * f t`. -/
def chirpFun (r : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun t : ℝ ↦ Complex.exp (Real.pi * Complex.I * r * (t : ℂ) ^ 2) * f t

theorem chirpFun_def (r : ℝ) (f : ℝ → ℂ) :
    chirpFun r f = fun t : ℝ ↦ Complex.exp (Real.pi * Complex.I * r * (t : ℂ) ^ 2) * f t := by rfl

@[simp, grind =] theorem chirpFun_apply (r : ℝ) (f : ℝ → ℂ) (t : ℝ) :
    chirpFun r f t = Complex.exp (Real.pi * Complex.I * r * (t : ℂ) ^ 2) * f t := by rfl

@[simp, grind =] theorem chirpFun_zero (f : ℝ → ℂ) : chirpFun 0 f = f := by
  funext t; simp [chirpFun_apply]

/-- Composition law for pointwise quadratic time chirps. -/
theorem chirpFun_add (r₁ r₂ : ℝ) (f : ℝ → ℂ) :
    chirpFun (r₁ + r₂) f = chirpFun r₁ (chirpFun r₂ f) := by
  funext t; simp only [chirpFun_apply, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma norm_exp_chirp (r x : ℝ) :
    ‖Complex.exp (Real.pi * Complex.I * r * (x : ℂ) ^ 2)‖ = 1 := by
  rw [show (Real.pi * Complex.I * r * (x : ℂ) ^ 2 : ℂ) =
    ((Real.pi * r * x ^ 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma memLp_top_exp_chirp (r : ℝ) :
    MemLp (fun x : ℝ ↦ Complex.exp (Real.pi * Complex.I * r * (x : ℂ) ^ 2)) ⊤
      (volume : Measure ℝ) :=
  memLp_top_of_bound (by fun_prop : Continuous fun x : ℝ ↦
    Complex.exp (Real.pi * Complex.I * r * (x : ℂ) ^ 2)).aestronglyMeasurable
    1 (.of_forall fun x ↦ (norm_exp_chirp r x).le)

private def chirpSymbol (r : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_top_exp_chirp r).toLp
    (fun x : ℝ ↦ Complex.exp (Real.pi * Complex.I * r * (x : ℂ) ^ 2))

private lemma coeFn_chirpSymbol (r : ℝ) :
    (⇑(chirpSymbol r) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ Complex.exp (Real.pi * Complex.I * r * (x : ℂ) ^ 2) :=
  (memLp_top_exp_chirp r).coeFn_toLp

private lemma chirpSymbol_comp_cancel (r₁ r₂ : ℝ) (h : r₁ + r₂ = 0) :
    Lp.multiplicationOperator (E := ℂ) (chirpSymbol r₁) ∘L
      Lp.multiplicationOperator (E := ℂ) (chirpSymbol r₂) = ContinuousLinearMap.id ℂ _ := by
  rw [Lp.multiplicationOperator_comp_multiplicationOperator]
  have hm : (⇑(chirpSymbol r₁ * chirpSymbol r₂) : ℝ → ℂ) =ᵐ[volume] fun _ : ℝ ↦ (1 : ℂ) := by
    filter_upwards [Lp.coeFn_mul (chirpSymbol r₁) (chirpSymbol r₂), coeFn_chirpSymbol r₁,
      coeFn_chirpSymbol r₂] with x hmul h1 h2
    rw [hmul, Pi.mul_apply, h1, h2, ← Complex.exp_add,
      show (Real.pi : ℂ) * Complex.I * (r₁ : ℂ) * (x : ℂ) ^ 2 +
        (Real.pi : ℂ) * Complex.I * (r₂ : ℂ) * (x : ℂ) ^ 2 = 0 by
          have hC : (r₁ : ℂ) + (r₂ : ℂ) = 0 := by exact_mod_cast h
          linear_combination (Real.pi : ℂ) * Complex.I * (x : ℂ) ^ 2 * hC,
      Complex.exp_zero]
  rw [Lp.multiplicationOperator_of_ae_eq_const hm, one_smul]

/-- Unitary quadratic time-chirp operator `chirpLp r : L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²(ℝ, ℂ)` acting
almost everywhere by `f ↦ fun t ↦ exp (π i r t²) * f t`. -/
def chirpLp (r : ℝ) : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := (Lp.multiplicationOperator (E := ℂ) (chirpSymbol r)).toLinearMap
      norm_map' := Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
        ((coeFn_chirpSymbol r).mono fun x hx ↦ by rw [hx, norm_exp_chirp]) }
    (Lp.multiplicationOperator (E := ℂ) (chirpSymbol (-r))).toLinearMap
    (LinearMap.ext fun f ↦ by simpa using congrFun (congrArg DFunLike.coe
      (chirpSymbol_comp_cancel r (-r) (add_neg_cancel r))) f)
    (LinearMap.ext fun f ↦ by simpa using congrFun (congrArg DFunLike.coe
      (chirpSymbol_comp_cancel (-r) r (neg_add_cancel r))) f)

/-- Almost-everywhere evaluation formula for `PaperLib.Gabor.chirpLp`. -/
theorem coeFn_chirpLp (r : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(chirpLp r f) : ℝ → ℂ) =ᵐ[volume] chirpFun r f := by
  filter_upwards [Lp.multiplicationOperator_ae (chirpSymbol r) f, coeFn_chirpSymbol r] with x hx hu
  simpa only [chirpLp, LinearIsometryEquiv.coe_ofLinearIsometry, LinearIsometry.coe_mk,
    LinearMap.coe_mk, ContinuousLinearMap.coe_coe, chirpFun_apply, smul_eq_mul, hu] using hx

/-- Almost-everywhere evaluation of `chirpLp r` on `hg.toLp g`. -/
theorem coeFn_chirpLp_toLp (r : ℝ) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    (⇑(chirpLp r (hg.toLp g)) : ℝ → ℂ) =ᵐ[volume] chirpFun r g := by
  filter_upwards [coeFn_chirpLp r (hg.toLp g), hg.coeFn_toLp] with x hx hg'
  simp only [chirpFun_apply] at hx ⊢; rw [hx, hg']

@[simp, grind =] theorem chirpLp_zero (f : Lp ℂ 2 (volume : Measure ℝ)) : chirpLp 0 f = f :=
  Lp.ext ((coeFn_chirpLp 0 f).mono fun _ hx ↦ by
    simpa only [chirpFun_apply, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      one_mul] using hx)

/-- One-parameter unitary group law for `chirpLp`. -/
theorem chirpLp_add (r₁ r₂ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    chirpLp (r₁ + r₂) f = chirpLp r₁ (chirpLp r₂ f) :=
  Lp.ext (by
    filter_upwards [coeFn_chirpLp (r₁ + r₂) f, coeFn_chirpLp r₁ (chirpLp r₂ f),
      coeFn_chirpLp r₂ f] with x h12 h1 h2
    simp only [chirpFun_apply] at h12 h1 h2
    rw [h12, h1, h2, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)

@[simp, grind =] theorem chirpLp_symm (r : ℝ) : (chirpLp r).symm = chirpLp (-r) :=
  LinearIsometryEquiv.ext fun f ↦ (chirpLp r).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, ← chirpLp_add, add_neg_cancel, chirpLp_zero])

/-- Phase-free vertical shear intertwining of `chirpLp` with `weylShiftLp` on `L²(ℝ, ℂ)`:
`chirpLp r (ρ(x, ω) f) = ρ(x, ω + r x) (chirpLp r f)`. -/
theorem chirpLp_weylShiftLp (r : ℝ) (z : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    chirpLp r (weylShiftLp z f) = weylShiftLp (z.1, z.2 + r * z.1) (chirpLp r f) :=
  Lp.ext (by
    filter_upwards [coeFn_chirpLp r (weylShiftLp z f), coeFn_weylShiftLp z f,
      coeFn_weylShiftLp (z.1, z.2 + r * z.1) (chirpLp r f),
      (measurePreserving_sub_right volume z.1).quasiMeasurePreserving.ae_eq_comp
        (coeFn_chirpLp r f)] with t h1 h2 h3 h4
    simp only [Function.comp_apply, chirpFun_apply, weylShiftFun_apply] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; push_cast; ring)

/-- Unitary frequency-shear chirp operator on `L²(ℝ, ℂ)` obtained by conjugating `chirpLp r`
by the unitary `L²` Fourier transform. -/
def freqChirpLp (r : ℝ) : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).symm.trans ((chirpLp r).trans (Lp.fourierTransformₗᵢ ℝ ℂ))

theorem freqChirpLp_def (r : ℝ) :
    freqChirpLp r =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm.trans ((chirpLp r).trans (Lp.fourierTransformₗᵢ ℝ ℂ)) := by
  rfl

/-- Evaluation of `freqChirpLp r` in terms of `chirpLp r` and `Lp.fourierTransformₗᵢ`. -/
@[grind =] theorem freqChirpLp_apply (r : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    freqChirpLp r f =
      Lp.fourierTransformₗᵢ ℝ ℂ (chirpLp r ((Lp.fourierTransformₗᵢ ℝ ℂ).symm f)) := by rfl

@[simp, grind =] theorem freqChirpLp_zero (f : Lp ℂ 2 (volume : Measure ℝ)) :
    freqChirpLp 0 f = f := by simp [freqChirpLp_apply]

/-- One-parameter unitary group law for `freqChirpLp`. -/
theorem freqChirpLp_add (r₁ r₂ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    freqChirpLp (r₁ + r₂) f = freqChirpLp r₁ (freqChirpLp r₂ f) := by
  simp [freqChirpLp_apply, chirpLp_add]

@[simp, grind =] theorem freqChirpLp_symm (r : ℝ) : (freqChirpLp r).symm = freqChirpLp (-r) :=
  LinearIsometryEquiv.ext fun f ↦ (freqChirpLp r).injective (by
    rw [LinearIsometryEquiv.apply_symm_apply, ← freqChirpLp_add, add_neg_cancel, freqChirpLp_zero])

/-- Phase-free horizontal shear intertwining of `freqChirpLp` with `weylShiftLp` on `L²(ℝ, ℂ)`:
`freqChirpLp r (ρ(x, ω) f) = ρ(x - r ω, ω) (freqChirpLp r f)`. -/
theorem freqChirpLp_weylShiftLp (r : ℝ) (z : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    freqChirpLp r (weylShiftLp z f) = weylShiftLp (z.1 - r * z.2, z.2) (freqChirpLp r f) := by
  rw [freqChirpLp_apply, fourierTransform_symm_weylShiftLp, chirpLp_weylShiftLp,
    fourierTransform_weylShiftLp, freqChirpLp_apply]
  congr 2
  exact Prod.ext (by simp [sub_eq_add_neg, mul_neg]) (neg_neg z.2)

/-! ### Metaplectic normal-form reductions -/

private def IsMetaplecticLinearAction (T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) : Prop :=
  (∀ z₁ z₂ : ℝ × ℝ, symplecticForm (T z₁) (T z₂) = symplecticForm z₁ z₂) ∧
    ∃ U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ (z : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)),
        U (weylShiftLp z f) = weylShiftLp (T z) (U f)

private lemma IsMetaplecticLinearAction.comp {T₁ T₂ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ}
    (h₁ : IsMetaplecticLinearAction T₁) (h₂ : IsMetaplecticLinearAction T₂) :
    IsMetaplecticLinearAction (T₂.comp T₁) := by
  obtain ⟨hs₁, U₁, hU₁⟩ := h₁; obtain ⟨hs₂, U₂, hU₂⟩ := h₂
  exact ⟨fun z₁ z₂ ↦ (hs₂ (T₁ z₁) (T₁ z₂)).trans (hs₁ z₁ z₂), U₁.trans U₂, fun z f ↦ by
    simp [LinearIsometryEquiv.trans_apply, hU₁, hU₂]⟩

private def fourierPhaseMap : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun z := (z.2, -z.1)
  map_add' z₁ z₂ := Prod.ext rfl (neg_add z₁.1 z₂.1)
  map_smul' _ _ := Prod.ext rfl (by simp [smul_eq_mul])

private lemma isMetaplecticLinearAction_fourierPhaseMap :
    IsMetaplecticLinearAction fourierPhaseMap :=
  ⟨fun z₁ z₂ ↦ by simp only [fourierPhaseMap, LinearMap.coe_mk, AddHom.coe_mk,
      symplecticForm_apply]; ring,
    Lp.fourierTransformₗᵢ ℝ ℂ, fourierTransform_weylShiftLp⟩

private def invFourierPhaseMap : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun z := (-z.2, z.1)
  map_add' z₁ z₂ := Prod.ext (neg_add z₁.2 z₂.2) rfl
  map_smul' _ _ := Prod.ext (by simp [smul_eq_mul]) rfl

private lemma isMetaplecticLinearAction_invFourierPhaseMap :
    IsMetaplecticLinearAction invFourierPhaseMap :=
  ⟨fun z₁ z₂ ↦ by simp only [invFourierPhaseMap, LinearMap.coe_mk, AddHom.coe_mk,
      symplecticForm_apply]; ring,
    (Lp.fourierTransformₗᵢ ℝ ℂ).symm, fourierTransform_symm_weylShiftLp⟩

private def dilatePhaseMap (c : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun z := (z.1 / c, c * z.2)
  map_add' z₁ z₂ := Prod.ext (add_div z₁.1 z₂.1 c) (mul_add c z₁.2 z₂.2)
  map_smul' _ _ := Prod.ext (by simp [smul_eq_mul, mul_div_assoc]) (by simp [smul_eq_mul]; ring)

private lemma isMetaplecticLinearAction_dilatePhaseMap {c : ℝ} (hc : c ≠ 0) :
    IsMetaplecticLinearAction (dilatePhaseMap c) :=
  ⟨fun z₁ z₂ ↦ by
      simp only [dilatePhaseMap, LinearMap.coe_mk, AddHom.coe_mk, symplecticForm_apply]
      field_simp [hc],
    Lp.dilateLinearIsometryEquiv ℝ ℂ c hc, dilateLinearIsometryEquiv_weylShiftLp hc⟩

private def chirpPhaseMap (r : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun z := (z.1, z.2 + r * z.1)
  map_add' _ _ := Prod.ext rfl (by simp; ring)
  map_smul' _ _ := Prod.ext rfl (by simp [smul_eq_mul]; ring)

private lemma isMetaplecticLinearAction_chirpPhaseMap (r : ℝ) :
    IsMetaplecticLinearAction (chirpPhaseMap r) :=
  ⟨fun z₁ z₂ ↦ by simp only [chirpPhaseMap, LinearMap.coe_mk, AddHom.coe_mk,
      symplecticForm_apply]; ring,
    chirpLp r, chirpLp_weylShiftLp r⟩

private def freqChirpPhaseMap (r : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun z := (z.1 - r * z.2, z.2)
  map_add' _ _ := Prod.ext (by simp; ring) rfl
  map_smul' _ _ := Prod.ext (by simp [smul_eq_mul]; ring) rfl

private lemma isMetaplecticLinearAction_freqChirpPhaseMap (r : ℝ) :
    IsMetaplecticLinearAction (freqChirpPhaseMap r) :=
  ⟨fun z₁ z₂ ↦ by simp only [freqChirpPhaseMap, LinearMap.coe_mk, AddHom.coe_mk,
      symplecticForm_apply]; ring,
    freqChirpLp r, freqChirpLp_weylShiftLp r⟩

private lemma exists_metaplecticLinearAction_map_eq_one_zero {u : ℝ × ℝ} (hu : u ≠ 0) :
    ∃ T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ, IsMetaplecticLinearAction T ∧ T u = (1, 0) := by
  by_cases hu1 : u.1 ≠ 0
  · refine ⟨(dilatePhaseMap u.1).comp (chirpPhaseMap (-u.2 / u.1)),
      (isMetaplecticLinearAction_chirpPhaseMap (-u.2 / u.1)).comp
        (isMetaplecticLinearAction_dilatePhaseMap hu1),
      Prod.ext (by simp [dilatePhaseMap, chirpPhaseMap, div_self hu1]) ?_⟩
    simp only [LinearMap.comp_apply, dilatePhaseMap, chirpPhaseMap, LinearMap.coe_mk, AddHom.coe_mk]
    field_simp [hu1]; ring
  · push Not at hu1
    have hu2 : u.2 ≠ 0 := fun hu2 ↦ hu (Prod.ext hu1 hu2)
    exact ⟨(dilatePhaseMap u.2).comp fourierPhaseMap,
      isMetaplecticLinearAction_fourierPhaseMap.comp
        (isMetaplecticLinearAction_dilatePhaseMap hu2),
      Prod.ext (by simp [dilatePhaseMap, fourierPhaseMap, div_self hu2])
        (by simp [dilatePhaseMap, fourierPhaseMap, hu1])⟩

/-- Metaplectic normal-form reduction for a nonzero collinear ray: for every `u ∈ ℝ × ℝ` with
`u ≠ 0`, there exists a unitary operator `U` on `L²(ℝ, ℂ)` intertwining `ρ(t • u)` with pure
modulation `ρ(0, t)` simultaneously for all `t ∈ ℝ`. -/
theorem exists_unitary_weylShiftLp_collinear {u : ℝ × ℝ} (hu : u ≠ 0) :
    ∃ U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ (t : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)),
        U (weylShiftLp (t • u) f) = weylShiftLp (0, t) (U f) := by
  obtain ⟨T₁, hT₁, hT₁u⟩ := exists_metaplecticLinearAction_map_eq_one_zero hu
  obtain ⟨_, U, hU⟩ := hT₁.comp isMetaplecticLinearAction_invFourierPhaseMap
  refine ⟨U, fun t f ↦ ?_⟩
  rw [hU (t • u) f]; congr 2
  rw [LinearMap.comp_apply, map_smul, hT₁u]
  exact Prod.ext (by simp [invFourierPhaseMap]) (by simp [invFourierPhaseMap])

/-- Metaplectic normal-form reduction on the full plane spanned by a symplectically noncollinear
pair: if `[u, v] ≠ 0`, there exists a unitary operator `U` on `L²(ℝ, ℂ)` intertwining
`ρ(a • u + b • v)` with `ρ(a, b * [u, v])` simultaneously for all `a, b ∈ ℝ`. -/
theorem exists_unitary_weylShiftLp_linear_pair {u v : ℝ × ℝ} (huv : symplecticForm u v ≠ 0) :
    ∃ U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ (a b : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)),
        U (weylShiftLp (a • u + b • v) f) =
          weylShiftLp (a, b * symplecticForm u v) (U f) := by
  have hu : u ≠ 0 := fun h ↦ huv (by rw [h, symplecticForm_zero_left])
  obtain ⟨T₁, hT₁, hT₁u⟩ := exists_metaplecticLinearAction_map_eq_one_zero hu
  have hT₁v_snd : (T₁ v).2 = symplecticForm u v := by
    have hsymp := hT₁.1 u v; rw [hT₁u, symplecticForm_apply] at hsymp; linarith
  let T : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (freqChirpPhaseMap ((T₁ v).1 / symplecticForm u v)).comp T₁
  obtain ⟨_, U, hU⟩ :=
    hT₁.comp (isMetaplecticLinearAction_freqChirpPhaseMap ((T₁ v).1 / symplecticForm u v))
  have hTu : T u = (1, 0) := by simp [T, hT₁u, freqChirpPhaseMap]
  have hTv : T v = (0, symplecticForm u v) := Prod.ext
    (by simp only [T, LinearMap.comp_apply, freqChirpPhaseMap, LinearMap.coe_mk, AddHom.coe_mk,
        hT₁v_snd, div_mul_cancel₀ _ huv, sub_self])
    (by simp [T, freqChirpPhaseMap, hT₁v_snd])
  refine ⟨U, fun a b f ↦ ?_⟩
  rw [hU (a • u + b • v) f]; congr 2
  rw [map_add, map_smul, map_smul, hTu, hTv]
  exact Prod.ext (by simp [smul_eq_mul]) (by simp [smul_eq_mul])

/-- Metaplectic normal-form reduction for a noncollinear pair `u, v ∈ ℝ × ℝ` with `[u, v] ≠ 0`:
there exists a unitary operator `U` on `L²(ℝ, ℂ)` simultaneously conjugating `ρ(u)` to `ρ(1, 0)`
and `ρ(v)` to `ρ(0, [u, v])`. -/
theorem exists_unitary_weylShiftLp_pair {u v : ℝ × ℝ} (huv : symplecticForm u v ≠ 0) :
    ∃ U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ),
      ∀ f : Lp ℂ 2 (volume : Measure ℝ),
        U (weylShiftLp u f) = weylShiftLp (1, 0) (U f) ∧
          U (weylShiftLp v f) = weylShiftLp (0, symplecticForm u v) (U f) := by
  obtain ⟨U, hU⟩ := exists_unitary_weylShiftLp_linear_pair huv
  exact ⟨U, fun f ↦ ⟨by simpa using hU 1 0 f, by simpa using hU 0 1 f⟩⟩

/-! ### Equivalence of finite linear independence across representations and witnesses -/

private lemma linearIndependent_nonzero_smul_iff {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    {c : ι → ℂ} (hc : ∀ i, c i ≠ 0) (v : ι → M) :
    LinearIndependent ℂ (fun i ↦ c i • v i) ↔ LinearIndependent ℂ v := by
  rw [linearIndependent_iff', linearIndependent_iff']
  constructor
  · intro h s g hsum i hi
    have hsum' : ∑ j ∈ s, (g j / c j) • (c j • v j) = 0 := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, div_mul_cancel₀ _ (hc j)]
    exact (div_eq_zero_iff.mp (h s (fun j ↦ g j / c j) hsum' i hi)).resolve_right (hc i)
  · intro h s g hsum i hi
    have hsum' : ∑ j ∈ s, (g j * c j) • v j = 0 := by simpa only [mul_smul] using hsum
    exact (mul_eq_zero.mp (h s (fun j ↦ g j * c j) hsum' i hi)).resolve_right (hc i)

private lemma linearIndependent_linearIsometryEquiv_iff {ι M N : Type*}
    [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedAddCommGroup N] [NormedSpace ℂ N]
    (U : M ≃ₗᵢ[ℂ] N) (v : ι → M) :
    LinearIndependent ℂ (fun i ↦ U (v i)) ↔ LinearIndependent ℂ v := by
  rw [linearIndependent_iff', linearIndependent_iff']
  refine ⟨fun h s g hsum i hi ↦ h s g ?_ i hi, fun h s g hsum i hi ↦ h s g ?_ i hi⟩
  · rw [← map_zero U, ← hsum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (map_smul U (g j) (v j)).symm
  · apply U.injective
    rw [map_zero, ← hsum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul U (g j) (v j)

/-- Linear independence of symmetric Weyl shifts `ρ(z_i) f` in `L²(ℝ, ℂ)` is equivalent to linear
independence of the corresponding asymmetric time-frequency shifts `M_{(z_i).2} T_{(z_i).1} f`. -/
theorem linearIndependent_weylShiftLp_iff_timeFreqShiftLp {ι : Type*} (z : ι → ℝ × ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    LinearIndependent ℂ (fun i ↦ weylShiftLp (z i) f) ↔
      LinearIndependent ℂ (fun i ↦ timeFreqShiftLp (z i).1 (z i).2 f) := by
  simp only [weylShiftLp_eq_phase_smul_timeFreqShiftLp]
  exact linearIndependent_nonzero_smul_iff (fun i ↦ Complex.exp_ne_zero _) _

/-- Pointwise linear independence of symmetric Weyl shifts `weylShiftFun (z_i) g` is equivalent to
pointwise linear independence of `timeFreqShiftFun (z_i).1 (z_i).2 g`. -/
theorem linearIndependent_weylShiftFun_iff_timeFreqShiftFun {ι : Type*} (z : ι → ℝ × ℝ)
    (g : ℝ → ℂ) :
    LinearIndependent ℂ (fun i ↦ weylShiftFun (z i) g) ↔
      LinearIndependent ℂ (fun i ↦ timeFreqShiftFun (z i).1 (z i).2 g) := by
  have heq : (fun i ↦ weylShiftFun (z i) g) =
      fun i ↦ Complex.exp (-(Real.pi * Complex.I * (z i).1 * (z i).2)) •
        timeFreqShiftFun (z i).1 (z i).2 g :=
    funext fun i ↦ funext fun t ↦ weylShiftFun_eq_phase_mul_timeFreqShiftFun (z i) g t
  rw [heq]; exact linearIndependent_nonzero_smul_iff (fun i ↦ Complex.exp_ne_zero _) _

/-- Base-point phase-space translation invariance of linear independence of Weyl shifts on
`L²(ℝ, ℂ)`. -/
theorem linearIndependent_weylShiftLp_add_const_iff {ι : Type*} (z₀ : ℝ × ℝ) (z : ι → ℝ × ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    LinearIndependent ℂ (fun i ↦ weylShiftLp (z₀ + z i) f) ↔
      LinearIndependent ℂ (fun i ↦ weylShiftLp (z i) f) := by
  have h1 := linearIndependent_linearIsometryEquiv_iff (weylShiftLp z₀)
    (fun i ↦ weylShiftLp (z i) f)
  have heq : (fun i ↦ weylShiftLp z₀ (weylShiftLp (z i) f)) =
      fun i ↦ Complex.exp (-(Real.pi * Complex.I * symplecticForm z₀ (z i))) •
        weylShiftLp (z₀ + z i) f := funext fun i ↦ weylShiftLp_weylShiftLp z₀ (z i) f
  rw [heq] at h1
  exact (linearIndependent_nonzero_smul_iff (fun i ↦ Complex.exp_ne_zero _) _).symm.trans h1

/-- Fourier duality invariance of linear independence of Weyl shifts on `L²(ℝ, ℂ)`. -/
theorem linearIndependent_weylShiftLp_fourierTransform_iff {ι : Type*} (z : ι → ℝ × ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    LinearIndependent ℂ (fun i ↦ weylShiftLp ((z i).2, -(z i).1) (Lp.fourierTransformₗᵢ ℝ ℂ f)) ↔
      LinearIndependent ℂ (fun i ↦ weylShiftLp (z i) f) := by
  have h1 := linearIndependent_linearIsometryEquiv_iff (Lp.fourierTransformₗᵢ ℝ ℂ)
    (fun i ↦ weylShiftLp (z i) f)
  have heq : (fun i ↦ Lp.fourierTransformₗᵢ ℝ ℂ (weylShiftLp (z i) f)) =
      fun i ↦ weylShiftLp ((z i).2, -(z i).1) (Lp.fourierTransformₗᵢ ℝ ℂ f) :=
    funext fun i ↦ fourierTransform_weylShiftLp (z i) f
  rwa [heq] at h1

/-- A continuous square-integrable function `g : ℝ → ℂ` defines a nonzero class in `L²(ℝ, ℂ)` if
and only if `g` is not identically zero. -/
theorem toLp_ne_zero_iff_ne_zero {g : ℝ → ℂ} (hcont : Continuous g) (hg : MemLp g 2 volume) :
    hg.toLp g ≠ 0 ↔ g ≠ 0 := by
  refine not_iff_not.mpr ?_
  rw [Lp.ext_iff, ← hcont.ae_eq_iff_eq volume continuous_zero]
  exact ⟨fun h ↦ hg.coeFn_toLp.symm.trans (h.trans (Lp.coeFn_zero ℂ 2 volume)),
    fun h ↦ hg.coeFn_toLp.trans (h.trans (Lp.coeFn_zero ℂ 2 volume).symm)⟩

private lemma coeFn_sum_smul_weylShiftLp_toLp {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (z : ι → ℝ × ℝ) {g : ℝ → ℂ} (hg : MemLp g 2 volume) :
    (⇑(∑ i ∈ s, c i • weylShiftLp (z i) (hg.toLp g)) : ℝ → ℂ) =ᵐ[volume]
      ∑ i ∈ s, c i • weylShiftFun (z i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 volume
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • weylShiftLp (z a) (hg.toLp g))
          (∑ i ∈ s, c i • weylShiftLp (z i) (hg.toLp g)),
        Lp.coeFn_smul (c a) (weylShiftLp (z a) (hg.toLp g)),
        coeFn_weylShiftLp_toLp (z a) hg, ih] with t hadd hsmul hw hs
      simp only [Pi.add_apply, Pi.smul_apply] at hadd hsmul ⊢; rw [hadd, hsmul, hw, hs]

/-- For a continuous square-integrable window `g : ℝ → ℂ`, linear independence of the `L²(ℝ)` Weyl
shifts `weylShiftLp (z i) (hg.toLp g)` is equivalent to pointwise linear independence of
`weylShiftFun (z i) g` in `ℝ → ℂ`. -/
theorem linearIndependent_weylShiftLp_toLp_iff {ι : Type*} (z : ι → ℝ × ℝ) {g : ℝ → ℂ}
    (hcont : Continuous g) (hg : MemLp g 2 volume) :
    LinearIndependent ℂ (fun i ↦ weylShiftLp (z i) (hg.toLp g)) ↔
      LinearIndependent ℂ (fun i ↦ weylShiftFun (z i) g) := by
  rw [linearIndependent_iff', linearIndependent_iff']
  have hcont_shift : ∀ i, Continuous (weylShiftFun (z i) g) := fun i ↦ by
    rw [weylShiftFun_def]; fun_prop
  have hsum_zero_iff : ∀ (s : Finset ι) (c : ι → ℂ),
      ∑ i ∈ s, c i • weylShiftLp (z i) (hg.toLp g) = 0 ↔
        ∑ i ∈ s, c i • weylShiftFun (z i) g = 0 := by
    intro s c
    have hcont_sum : Continuous (∑ i ∈ s, c i • weylShiftFun (z i) g) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_zero
      | insert a s ha ih =>
          rw [Finset.sum_insert ha]; exact (continuous_const.smul (hcont_shift a)).add ih
    rw [Lp.ext_iff, ← hcont_sum.ae_eq_iff_eq volume continuous_zero]
    exact ⟨fun h ↦ (coeFn_sum_smul_weylShiftLp_toLp s c z hg).symm.trans
        (h.trans (Lp.coeFn_zero ℂ 2 volume)),
      fun h ↦ (coeFn_sum_smul_weylShiftLp_toLp s c z hg).trans
        (h.trans (Lp.coeFn_zero ℂ 2 volume).symm)⟩
  exact ⟨fun h s c hsum ↦ h s c ((hsum_zero_iff s c).mpr hsum),
    fun h s c hsum ↦ h s c ((hsum_zero_iff s c).mp hsum)⟩

/-! ### Unconditional 1-point and 2-point linear independence and sharpness witnesses -/

/-- Any subsingleton family of Weyl shifts of a nonzero `f ∈ L²(ℝ, ℂ)` is linearly independent. -/
theorem linearIndependent_weylShiftLp_of_subsingleton {ι : Type*} [Subsingleton ι]
    (z : ι → ℝ × ℝ) {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ≠ 0) :
    LinearIndependent ℂ (fun i ↦ weylShiftLp (z i) f) :=
  (linearIndependent_subsingleton_index_iff _).mpr fun i h0 ↦
    hf ((weylShiftLp (z i)).injective (h0.trans (map_zero _).symm))

private lemma smul_weylShiftLp_zero_one_ne_self {h : Lp ℂ 2 (volume : Measure ℝ)} (hh : h ≠ 0)
    (a : ℂ) : a • weylShiftLp (0, 1) h ≠ h := by
  intro heq
  have ha : a ≠ 0 := by rintro rfl; rw [zero_smul] at heq; exact hh heq.symm
  let S : Set ℝ := {t : ℝ | a * Complex.exp (2 * Real.pi * Complex.I * t) = 1}
  have hS_count : S.Countable := by
    rcases S.eq_empty_or_nonempty with hS | ⟨t₀, ht₀⟩
    · rw [hS]; exact countable_empty
    · refine Countable.mono (s₂ := Set.range fun m : ℤ ↦ t₀ + (m : ℝ)) (fun t ht ↦ ?_)
        (countable_range _)
      have hexp : Complex.exp (2 * Real.pi * Complex.I * ((t - t₀ : ℝ) : ℂ)) = 1 := by
        have h2 : Complex.exp (2 * Real.pi * Complex.I * t) =
            Complex.exp (2 * Real.pi * Complex.I * t₀) :=
          mul_left_cancel₀ ha (ht.trans ht₀.symm)
        rw [show (2 * Real.pi * Complex.I * ((t - t₀ : ℝ) : ℂ) : ℂ) =
            2 * Real.pi * Complex.I * t - 2 * Real.pi * Complex.I * t₀ by push_cast; ring,
          Complex.exp_sub, h2, div_self (Complex.exp_ne_zero _)]
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hsubC : ((t - t₀ : ℝ) : ℂ) = (m : ℂ) :=
        mul_left_cancel₀ h2pi (by linear_combination hm)
      have hsub : t - t₀ = (m : ℝ) := Complex.ofReal_injective (by simpa using hsubC)
      exact ⟨m, by linarith⟩
  have hnotS : ∀ᵐ t ∂volume, t ∉ S := by simpa [ae_iff] using hS_count.measure_zero volume
  have hae : (⇑h : ℝ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [Lp.coeFn_smul a (weylShiftLp (0, 1) h), coeFn_weylShiftLp (0, 1) h,
      hnotS] with t hsmul hw htS
    have ht_eq : a * (Complex.exp (2 * Real.pi * Complex.I * t) * h t) = h t := by
      have hpt : (a • weylShiftLp (0, 1) h : Lp ℂ 2 (volume : Measure ℝ)) t = h t := by rw [heq]
      have hlhs : (a • weylShiftLp (0, 1) h : Lp ℂ 2 (volume : Measure ℝ)) t =
          a * (Complex.exp (2 * Real.pi * Complex.I * t) * h t) := by
        rw [hsmul, Pi.smul_apply, smul_eq_mul, hw, weylShiftFun_apply]
        simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_div, sub_zero, mul_one]
      exact hlhs.symm.trans hpt
    rcases mul_eq_zero.mp (show (a * Complex.exp (2 * Real.pi * Complex.I * t) - 1) * h t = 0 by
        linear_combination ht_eq) with hfac | ht0
    · exact False.elim (htS (sub_eq_zero.mp hfac))
    · exact ht0
  exact hh (Lp.ext (hae.trans (Lp.coeFn_zero ℂ 2 volume).symm))

/-- Unconditional 1-point and 2-point HRT theorem on `L²(ℝ, ℂ)`: for every nonzero window
`f ∈ L²(ℝ, ℂ)` and any injective family `z : ι → ℝ × ℝ` indexed by a finite type of cardinality at
most `2`, the Weyl shifts `weylShiftLp (z i) f` are linearly independent over `ℂ`. -/
theorem linearIndependent_weylShiftLp_of_card_le_two {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ 2) {z : ι → ℝ × ℝ} (hz : Function.Injective z)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : f ≠ 0) :
    LinearIndependent ℂ (fun i ↦ weylShiftLp (z i) f) := by
  rcases le_or_gt (Fintype.card ι) 1 with hle1 | hgt1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hle1
    exact linearIndependent_weylShiftLp_of_subsingleton z hf
  · have hcard2 : Fintype.card ι = 2 := by omega
    let e : Fin 2 ≃ ι := (Fintype.equivOfCardEq (by simp [hcard2])).symm
    rw [← linearIndependent_equiv e]
    let z₀ : ℝ × ℝ := z (e 0); let u : ℝ × ℝ := z (e 1) - z₀
    have hu : u ≠ 0 := sub_ne_zero.mpr fun h ↦
      (show (1 : Fin 2) ≠ 0 by decide) (e.injective (hz h))
    let t : Fin 2 → ℝ := fun k ↦ if k = 0 then 0 else 1
    have hz_eq : ∀ k : Fin 2, z (e k) = z₀ + t k • u := fun k ↦ by fin_cases k <;> simp [z₀, u, t]
    change LinearIndependent ℂ (fun k : Fin 2 ↦ weylShiftLp (z (e k)) f)
    simp_rw [hz_eq]; rw [linearIndependent_weylShiftLp_add_const_iff]
    obtain ⟨U, hU⟩ := exists_unitary_weylShiftLp_collinear hu
    rw [← linearIndependent_linearIsometryEquiv_iff U]; simp only [hU]
    have hUf : U f ≠ 0 := fun h0 ↦ hf (U.injective (h0.trans (map_zero U).symm))
    rw [linearIndependent_fin2]
    refine ⟨?_, fun a ↦ ?_⟩
    · dsimp only [t]; rw [ite_eq_right one_ne_zero]
      exact fun h0 ↦ hUf ((weylShiftLp (0, 1)).injective (h0.trans (map_zero _).symm))
    · simpa [t] using smul_weylShiftLp_zero_one_ne_self hUf a

/-- Pointwise 1-point and 2-point HRT theorem for any nonzero continuous square-integrable window
`g : ℝ → ℂ`. -/
theorem linearIndependent_weylShiftFun_of_card_le_two {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι ≤ 2) {z : ι → ℝ × ℝ} (hz : Function.Injective z) {g : ℝ → ℂ}
    (hcont : Continuous g) (hg : MemLp g 2 volume) (hg0 : g ≠ 0) :
    LinearIndependent ℂ (fun i ↦ weylShiftFun (z i) g) :=
  (linearIndependent_weylShiftLp_toLp_iff z hcont hg).mp
    (linearIndependent_weylShiftLp_of_card_le_two hcard hz
      ((toLp_ne_zero_iff_ne_zero hcont hg).mpr hg0))

/-- Concrete intended-domain witness: for any two distinct points `z₁ ≠ z₂` in `ℝ × ℝ`, the
symmetric Weyl shifts of the smooth Cauchy window `x ↦ ((1 + x²)⁻¹ : ℂ)` in `W(L∞, ℓ¹) ⊆ L²(ℝ)`
are linearly independent over `ℂ`. -/
theorem linearIndependent_weylShiftFun_inv_one_add_sq_pair {z₁ z₂ : ℝ × ℝ} (hne : z₁ ≠ z₂) :
    LinearIndependent ℂ
      (fun k : Fin 2 ↦ weylShiftFun (if k = 0 then z₁ else z₂)
        (fun x : ℝ ↦ (((1 + x ^ 2)⁻¹ : ℝ) : ℂ))) := by
  let g : ℝ → ℂ := fun x ↦ (((1 + x ^ 2)⁻¹ : ℝ) : ℂ)
  have hcont : Continuous g :=
    Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun x ↦ by positivity)
  have hgW : MemWienerShiftSpace g :=
    memWienerShiftSpace_of_inv_one_add_sq hcont.aestronglyMeasurable zero_le_one fun x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)), one_div]
  have hg0 : g ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [g] at h0
  have hinj : Function.Injective (fun k : Fin 2 ↦ if k = 0 then z₁ else z₂) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  exact linearIndependent_weylShiftFun_of_card_le_two (by simp) hinj hcont hgW.memLp_two hg0

/-- Sharpness witness (`f = 0`): for any nonempty index type `ι`, the Weyl shifts of the zero
vector in `L²(ℝ, ℂ)` fail to be linearly independent. -/
theorem not_linearIndependent_weylShiftLp_zero {ι : Type*} [Nonempty ι] (z : ι → ℝ × ℝ) :
    ¬ LinearIndependent ℂ (fun i ↦ weylShiftLp (z i) 0) := by
  simp only [map_zero]; change ¬ LinearIndependent ℂ (0 : ι → Lp ℂ 2 (volume : Measure ℝ))
  rw [linearIndependent_zero_iff]; exact not_isEmpty_of_nonempty ι

/-- Sharpness witness (non-injective shifts): if `z : ι → ℝ × ℝ` is not injective, then
`fun i ↦ weylShiftLp (z i) f` is linearly dependent for every `f ∈ L²(ℝ, ℂ)`. -/
theorem not_linearIndependent_weylShiftLp_of_not_injective {ι : Type*} {z : ι → ℝ × ℝ}
    (hz : ¬ Function.Injective z) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ¬ LinearIndependent ℂ (fun i ↦ weylShiftLp (z i) f) :=
  fun hlin ↦ hz fun _ _ hij ↦ hlin.injective (congrArg (fun p ↦ weylShiftLp p f) hij)

end PaperLib.Gabor

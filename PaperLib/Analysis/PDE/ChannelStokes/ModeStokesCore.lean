module

public import PaperLib.Analysis.PDE.ChannelStokes.ModeStokes

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Structure and Helmholtz/ODE Machinery for 1D Mode Channel Stokes

This module defines the 1D Fourier-mode channel Stokes solution predicate `IsModeStokesSol` on
`(-1, 1)` and provides reusable Sobolev integration-by-parts, orthogonality, second-order ODE
uniqueness, Helmholtz particular-pressure decomposition, and hyperbolic remainder representation
lemmas used to prove the uniform-in-frequency a priori estimate and solvability theorems.

## Main declarations

* System predicate: `IsModeStokesSol`, `isModeStokesSol_def`, `isModeStokesSol_iff`.
* Sobolev calculus & orthogonality: `isInH1Interval_integral_left`, `isInH1Interval_mul_contDiff`,
  `exists_h1Zero_of_integral_eq_zero`, `exists_h2Zero_of_orth_affine`,
  `ae_eq_const_of_orthogonal_h1Zero`, `ae_eq_affine_of_orthogonal_h2Zero`, `deriv_add_ae_on_Ioo`,
  `deriv_sub_ae_on_Ioo`, `deriv_smul_ae_on_Ioo`, `integral_deriv_mul_of_h1Zero`,
  `integral_deriv2_mul_of_h1Zero`, `integral_deriv3_mul_of_h1Zero`.
* ODE & pressure decomposition: `ode_zero_of_deriv2_eq_sq_mul`,
  `exists_helmholtz_particular_pressure`, `mode_remainder_representation`.
-/

@[expose] public section

namespace TauCeti.PDE.ChannelStokes

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Interval Topology InnerProductSpace

/-! ### Private analytic and `L²` helpers on `(-1, 1)` -/

private abbrev I1 : Set ℝ := Set.Icc (-1 : ℝ) 1

private abbrev O1 : Set ℝ := Set.Ioo (-1 : ℝ) 1

private abbrev L2O1 : Type := MeasureTheory.Lp ℂ 2 (volume.restrict O1)

private lemma neg_one_lt_one : (-1 : ℝ) < 1 := by norm_num

private lemma neg_one_le_one : (-1 : ℝ) ≤ 1 := by norm_num

private lemma uniqueDiffOn_I1 : UniqueDiffOn ℝ I1 := uniqueDiffOn_Icc neg_one_lt_one

private lemma derivWithin_I1_eq_deriv_of_mem {u : ℝ → ℂ} {y : ℝ} (hy : y ∈ O1) :
    derivWithin u I1 y = deriv u y :=
  derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) Ioo_subset_Icc_self)

private lemma deriv_derivWithin_I1_eq_deriv2_of_mem {u : ℝ → ℂ} {y : ℝ} (hy : y ∈ O1) :
    deriv (derivWithin u I1) y = deriv (deriv u) y :=
  Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun _ ht ↦ derivWithin_I1_eq_deriv_of_mem ht

private lemma deriv2Within_I1_eq_deriv2_of_mem {u : ℝ → ℂ} {y : ℝ} (hy : y ∈ O1) :
    derivWithin (derivWithin u I1) I1 y = deriv (deriv u) y := by
  rw [derivWithin_I1_eq_deriv_of_mem hy, deriv_derivWithin_I1_eq_deriv2_of_mem hy]

private lemma deriv3Within_I1_eq_deriv3_of_mem {u : ℝ → ℂ} {y : ℝ} (hy : y ∈ O1) :
    deriv (derivWithin (derivWithin u I1) I1) y = deriv (deriv (deriv u)) y :=
  Filter.EventuallyEq.deriv_eq <|
    Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun _ ht ↦
      deriv2Within_I1_eq_deriv2_of_mem ht

private lemma intervalIntegral_congr_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : ∀ y ∈ O1, f y = g y) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegral_congr_ae_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : f =ᵐ[volume.restrict O1] g) :
    ∫ y in (-1 : ℝ)..1, f y = ∫ y in (-1 : ℝ)..1, g y := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma integrable_norm_sq_of_isInL2 {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    IntervalIntegrable (fun y ↦ ‖f y‖ ^ 2) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one).2
    (TauCeti.isInL2Interval_iff_integrableOn_norm_sq.1 hf).2

private lemma intervalIntegrable_mul_of_isInL2 {f g : ℝ → ℂ}
    (hf : TauCeti.IsInL2Interval (-1) 1 f) (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    IntervalIntegrable (fun y ↦ f y * g y) volume (-1) 1 := by
  simpa only [star_star] using
    TauCeti.intervalIntegrable_mul_star_of_isInL2Interval neg_one_le_one hf hg.star

private lemma intervalIntegral_star_eq (f : ℝ → ℂ) :
    ∫ y in (-1 : ℝ)..1, star (f y) = star (∫ y in (-1 : ℝ)..1, f y) := by
  rw [intervalIntegral.integral_of_le neg_one_le_one,
    intervalIntegral.integral_of_le neg_one_le_one, Complex.star_def, integral_conj]

private noncomputable def toL2O1 {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) : L2O1 :=
  (TauCeti.isInL2Interval_iff.1 hf).toLp f

private lemma toL2O1_coeFn {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    (toL2O1 hf : ℝ → ℂ) =ᵐ[volume.restrict O1] f :=
  (TauCeti.isInL2Interval_iff.1 hf).coeFn_toLp

private lemma toL2O1_inner {f g : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f)
    (hg : TauCeti.IsInL2Interval (-1) 1 g) :
    ⟪toL2O1 hf, toL2O1 hg⟫_ℂ = ∫ y in (-1 : ℝ)..1, star (f y) * g y := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le neg_one_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [toL2O1_coeFn hf, toL2O1_coeFn hg] with y hfy hgy
  rw [hfy, hgy, RCLike.inner_apply', Complex.star_def]

private lemma toL2O1_norm_sq {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    ‖toL2O1 hf‖ ^ 2 = ∫ y in (-1 : ℝ)..1, ‖f y‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) (toL2O1 hf), toL2O1_inner]
  have heq : (fun y ↦ star (f y) * f y) = fun y ↦ ((‖f y‖ ^ 2 : ℝ) : ℂ) := funext fun y ↦ by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [heq, intervalIntegral.integral_ofReal, RCLike.re_to_complex, Complex.ofReal_re]

private lemma deriv_star_ae_of_isInH1 {u : ℝ → ℂ} (hu : TauCeti.IsInH1Interval (-1) 1 u) :
    deriv (fun y ↦ star (u y)) =ᵐ[volume.restrict O1] fun y ↦ star (deriv u y) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt neg_one_le_one] with y hu' hy
  have hI : y ∈ uIoc (-1 : ℝ) 1 := by rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hy
  exact (by simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Complex.star_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt y (hu' hI) :
    HasDerivAt (fun t ↦ star (u t)) (star (deriv u y)) y).deriv

private lemma isInH1Interval_congr_on_I1 {u v : ℝ → ℂ} (huv : EqOn u v I1)
    (hu : TauCeti.IsInH1Interval (-1) 1 u) : TauCeti.IsInH1Interval (-1) 1 v := by
  obtain ⟨hcu, u', hwd, hlp⟩ := TauCeti.isInH1Interval_iff.1 hu
  refine TauCeti.isInH1Interval_iff.2 ⟨hcu.congr huv.symm, u', hwd.congr_ae ?_, hlp⟩
  change u =ᵐ[volume.restrict O1] v
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun _ hy ↦ huv (Ioo_subset_Icc_self hy)

/-! ### Sobolev primitives, orthogonality, and derivative rules on `(-1, 1)` -/

section SobolevPrimitives

/-- The primitive `y ↦ ∫ s in (-1 : ℝ)..y, f s` of `f ∈ L²(-1, 1; ℂ)` belongs to `H¹(-1, 1; ℂ)`
and has derivative `f` almost everywhere on `(-1, 1)`. -/
theorem isInH1Interval_integral_left {f : ℝ → ℂ} (hf : TauCeti.IsInL2Interval (-1) 1 f) :
    TauCeti.IsInH1Interval (-1) 1 (fun y ↦ ∫ s in (-1 : ℝ)..y, f s) ∧
      deriv (fun y ↦ ∫ s in (-1 : ℝ)..y, f s) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] f := by
  have hmem := TauCeti.isInL2Interval_iff.1 hf
  have hL1 : IntegrableOn f O1 volume := hmem.integrable one_le_two
  have hint1 : IntegrableOn f (uIcc (-1 : ℝ) 1) volume := by
    rwa [uIcc_of_le neg_one_le_one, integrableOn_Icc_iff_integrableOn_Ioo]
  have hcont : ContinuousOn (fun y ↦ ∫ s in (-1 : ℝ)..y, f s) I1 := by
    have hsub := intervalIntegral.continuousOn_primitive_interval (a := -1) (b := 1) hint1
    rwa [uIcc_of_le neg_one_le_one] at hsub
  have h1 : TauCeti.IsInH1Interval (-1) 1 (fun y ↦ ∫ s in (-1 : ℝ)..y, f s) :=
    TauCeti.isInH1Interval_of_integral_eq_sub hcont hmem fun t _ ↦ by
      simp only [intervalIntegral.integral_same, sub_zero]
  exact ⟨h1, (h1.ae_eq_deriv (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hL1)).symm⟩

/-- Every mean-zero function `g ∈ L²(-1, 1; ℂ)` is the derivative a.e. of an element of
`H1ZeroComplex`. -/
theorem exists_h1Zero_of_integral_eq_zero {g : ℝ → ℂ}
    (hg : TauCeti.IsInL2Interval (-1) 1 g) (hint : ∫ y in (-1 : ℝ)..1, g y = 0) :
    ∃ u : H1ZeroComplex, deriv u.1 =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] g := by
  classical
  obtain ⟨hp_h1, hp_deriv⟩ := isInH1Interval_integral_left hg
  let u : ℝ → ℂ := fun y ↦ if y ∈ I1 then ∫ s in (-1 : ℝ)..y, g s else 0
  have heq : EqOn (fun y ↦ ∫ s in (-1 : ℝ)..y, g s) u I1 := fun y hy ↦ by
    simp only [u, hy, ↓reduceIte]
  refine ⟨⟨u, TauCeti.isInH1ZeroInterval_iff.2 ⟨isInH1Interval_congr_on_I1 heq hp_h1,
    by simp only [u, show (-1 : ℝ) ∈ I1 from ⟨le_rfl, neg_one_le_one⟩, ↓reduceIte,
      intervalIntegral.integral_same],
    by simp only [u, show (1 : ℝ) ∈ I1 from ⟨neg_one_le_one, le_rfl⟩, ↓reduceIte, hint]⟩,
    fun y hy ↦ by simp only [u, hy, ↓reduceIte]⟩, ?_⟩
  have hloc : deriv u =ᵐ[volume.restrict O1] deriv (fun y ↦ ∫ s in (-1 : ℝ)..y, g s) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
      Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
        (heq (Ioo_subset_Icc_self ht)).symm
  exact hloc.trans hp_deriv

/-- Any `W ∈ L²(-1, 1; ℂ)` orthogonal to all derivatives of `H1ZeroComplex` functions is constant
almost everywhere on `(-1, 1)`. -/
theorem ae_eq_const_of_orthogonal_h1Zero {W : ℝ → ℂ} (hW : TauCeti.IsInL2Interval (-1) 1 W)
    (horth : ∀ v : H1ZeroComplex, ∫ y in (-1 : ℝ)..1, W y * deriv v.1 y = 0) :
    ∃ c : ℂ, W =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fun _ ↦ c := by
  let c : ℂ := (1 / 2 : ℂ) * ∫ y in (-1 : ℝ)..1, W y
  let g : ℝ → ℂ := fun y ↦ W y - c
  have hg_l2 : TauCeti.IsInL2Interval (-1) 1 g :=
    hW.sub (TauCeti.isInL2Interval_of_continuousOn continuousOn_const)
  have hg_int : ∫ y in (-1 : ℝ)..1, g y = 0 := by
    rw [intervalIntegral.integral_sub (hW.intervalIntegrable neg_one_le_one)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_eq_zero,
      show (1 - (-1 : ℝ)) • c = (2 : ℂ) * c from by rw [Complex.real_smul]; norm_num]
    simp only [c]; ring
  have hg_star_int : ∫ y in (-1 : ℝ)..1, star (g y) = 0 := by
    rw [intervalIntegral_star_eq, hg_int, star_zero]
  obtain ⟨v, hv⟩ := exists_h1Zero_of_integral_eq_zero hg_l2.star hg_star_int
  have hnorm_zero : ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2 = 0 := by
    have hae : (fun y ↦ ((‖g y‖ ^ 2 : ℝ) : ℂ)) =ᵐ[volume.restrict O1]
        fun y ↦ W y * deriv v.1 y - c * star (g y) := by
      filter_upwards [hv] with y hy
      rw [hy, show W y = g y + c from by simp only [g]; ring, Complex.ofReal_pow,
        ← Complex.mul_conj', ← Complex.star_def]; ring
    have h0 : ∫ y in (-1 : ℝ)..1, ((‖g y‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_sub
        (intervalIntegrable_mul_of_isInL2 hW
          (TauCeti.isInL2Interval_iff.2 v.2.isInH1Interval.memLp_deriv))
        ((hg_l2.star.intervalIntegrable neg_one_le_one).const_mul c),
        horth v, intervalIntegral.integral_const_mul, hg_star_int, mul_zero, sub_zero]
    rw [intervalIntegral.integral_ofReal] at h0
    exact Complex.ofReal_eq_zero.1 h0
  refine ⟨c, ?_⟩
  have hzero_l2 : toL2O1 hg_l2 = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, toL2O1_norm_sq, hnorm_zero]
  filter_upwards [toL2O1_coeFn hg_l2, MeasureTheory.Lp.coeFn_zero ℂ 2 (volume.restrict O1)]
    with y h1 h2
  have hgy : g y = 0 := by rw [← h1, hzero_l2, h2]; rfl
  exact sub_eq_zero.1 hgy

/-- Every `g ∈ L²(-1, 1; ℂ)` orthogonal to `1` and `y` is the second derivative a.e. of an
element of `H2ZeroComplex`. -/
theorem exists_h2Zero_of_orth_affine {g : ℝ → ℂ} (hg : TauCeti.IsInL2Interval (-1) 1 g)
    (h0 : ∫ y in (-1 : ℝ)..1, g y = 0) (h1 : ∫ y in (-1 : ℝ)..1, (y : ℂ) * g y = 0) :
    ∃ u : H2ZeroComplex, deriv (deriv u.1) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] g := by
  obtain ⟨w, hw⟩ := exists_h1Zero_of_integral_eq_zero hg h0
  have hw_int : ∫ y in (-1 : ℝ)..1, w.1 y = 0 := by
    have hcoord : TauCeti.IsInH1Interval (-1) 1 (fun y : ℝ ↦ (y : ℂ)) :=
      TauCeti.isInH1Interval_of_contDiff Complex.ofRealCLM.contDiff
    have hibp := TauCeti.integral_deriv_mul_star_of_h1Zero neg_one_le_one hcoord w.2
    have hd1 : ∀ y, deriv (fun t : ℝ ↦ (t : ℂ)) y = 1 := fun y ↦ by
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, id_eq, Complex.ofReal_one] using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).deriv
    simp only [hd1, one_mul] at hibp
    have hae : (fun y : ℝ ↦ (y : ℂ) * star (deriv w.1 y)) =ᵐ[volume.restrict O1]
        fun y : ℝ ↦ star ((y : ℂ) * g y) := by
      filter_upwards [hw] with y hy
      rw [hy, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [intervalIntegral_congr_ae_Ioo hae,
      intervalIntegral_star_eq (fun y : ℝ ↦ (y : ℂ) * g y), h1, star_zero, neg_zero] at hibp
    rw [← star_eq_zero, ← intervalIntegral_star_eq w.1]; exact hibp
  obtain ⟨u, hu⟩ := exists_h1Zero_of_integral_eq_zero w.2.isInH1Interval.isInL2Interval hw_int
  have ⟨hu2, heq⟩ := isInH2Interval_of_deriv_ae_eq u.2.isInH1Interval w.2.isInH1Interval hu.symm
  refine ⟨⟨u.1, ⟨hu2, u.2.left_eq_zero, u.2.right_eq_zero,
    (heq ⟨le_rfl, neg_one_le_one⟩).trans w.2.left_eq_zero,
    (heq ⟨neg_one_le_one, le_rfl⟩).trans w.2.right_eq_zero⟩, u.3⟩, ?_⟩
  refine (by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun y hy ↦ by
      rw [← deriv_derivWithin_I1_eq_deriv2_of_mem hy]
      exact Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ heq (Ioo_subset_Icc_self ht)
    : deriv (deriv u.1) =ᵐ[volume.restrict O1] deriv w.1).trans hw

/-- Any `W ∈ L²(-1, 1; ℂ)` orthogonal to all second derivatives of `H2ZeroComplex` functions is
affine almost everywhere on `(-1, 1)`. -/
theorem ae_eq_affine_of_orthogonal_h2Zero {W : ℝ → ℂ} (hW : TauCeti.IsInL2Interval (-1) 1 W)
    (horth : ∀ v : H2ZeroComplex, ∫ y in (-1 : ℝ)..1, W y * deriv (deriv v.1) y = 0) :
    ∃ c₀ c₁ : ℂ, W =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fun y ↦ c₀ + c₁ * (y : ℂ) := by
  let c₀ : ℂ := (1 / 2 : ℂ) * ∫ y in (-1 : ℝ)..1, W y
  let c₁ : ℂ := (3 / 2 : ℂ) * ∫ y in (-1 : ℝ)..1, (y : ℂ) * W y
  let g : ℝ → ℂ := fun y ↦ W y - (c₀ + c₁ * (y : ℂ))
  have hl2_1 : TauCeti.IsInL2Interval (-1) 1 (fun _ : ℝ ↦ (1 : ℂ)) :=
    TauCeti.isInL2Interval_of_continuousOn continuousOn_const
  have hl2_y : TauCeti.IsInL2Interval (-1) 1 (fun y : ℝ ↦ (y : ℂ)) :=
    TauCeti.isInL2Interval_of_continuousOn Complex.continuous_ofReal.continuousOn
  have hg_l2 : TauCeti.IsInL2Interval (-1) 1 g := by
    have ha : (fun y : ℝ ↦ c₀ + c₁ * (y : ℂ)) =
        (c₀ • fun _ : ℝ ↦ (1 : ℂ)) + c₁ • fun y : ℝ ↦ (y : ℂ) := funext fun _ ↦ by simp
    rw [show g = W - (fun y : ℝ ↦ c₀ + c₁ * (y : ℂ)) from rfl, ha]
    exact hW.sub ((hl2_1.const_smul c₀).add (hl2_y.const_smul c₁))
  have hint_y : ∫ y in (-1 : ℝ)..1, (y : ℂ) = 0 := by
    rw [intervalIntegral.integral_ofReal, integral_id]; norm_num
  have hint_y2 : ∫ y in (-1 : ℝ)..1, ((y : ℂ) * (y : ℂ)) = (2 / 3 : ℂ) := by
    simp only [← sq, ← Complex.ofReal_pow, intervalIntegral.integral_ofReal]
    rw [integral_pow]; norm_num
  have hg0 : ∫ y in (-1 : ℝ)..1, g y = 0 := by
    rw [intervalIntegral.integral_sub (hW.intervalIntegrable neg_one_le_one)
      (intervalIntegrable_const.add ((hl2_y.intervalIntegrable neg_one_le_one).const_mul c₁)),
      intervalIntegral.integral_add intervalIntegrable_const
        ((hl2_y.intervalIntegrable neg_one_le_one).const_mul c₁),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_y,
      mul_zero, add_zero, show (1 - (-1 : ℝ)) • c₀ = (2 : ℂ) * c₀ from by
        rw [Complex.real_smul]; norm_num]
    simp only [c₀]; ring
  have hg1 : ∫ y in (-1 : ℝ)..1, (y : ℂ) * g y = 0 := by
    have hmul : (fun y : ℝ ↦ (y : ℂ) * g y) =
        fun y : ℝ ↦ (y : ℂ) * W y - (c₀ * (y : ℂ) + c₁ * ((y : ℂ) * (y : ℂ))) :=
      funext fun _ ↦ by simp only [g]; ring
    rw [hmul, intervalIntegral.integral_sub (intervalIntegrable_mul_of_isInL2 hl2_y hW)
      (((hl2_y.intervalIntegrable neg_one_le_one).const_mul c₀).add
        ((intervalIntegrable_mul_of_isInL2 hl2_y hl2_y).const_mul c₁)),
      intervalIntegral.integral_add ((hl2_y.intervalIntegrable neg_one_le_one).const_mul c₀)
        ((intervalIntegrable_mul_of_isInL2 hl2_y hl2_y).const_mul c₁),
      intervalIntegral.integral_const_mul, hint_y, mul_zero, zero_add,
      intervalIntegral.integral_const_mul, hint_y2]
    simp only [c₁]; ring
  have hg0s : ∫ y in (-1 : ℝ)..1, star (g y) = 0 := by
    rw [intervalIntegral_star_eq, hg0, star_zero]
  have hg1s : ∫ y in (-1 : ℝ)..1, (y : ℂ) * star (g y) = 0 := by
    have heq : (fun y : ℝ ↦ (y : ℂ) * star (g y)) = fun y : ℝ ↦ star ((y : ℂ) * g y) :=
      funext fun y ↦ by rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [heq, intervalIntegral_star_eq, hg1, star_zero]
  obtain ⟨v, hv⟩ := exists_h2Zero_of_orth_affine hg_l2.star hg0s hg1s
  have hnorm_zero : ∫ y in (-1 : ℝ)..1, ‖g y‖ ^ 2 = 0 := by
    have hae : (fun y ↦ ((‖g y‖ ^ 2 : ℝ) : ℂ)) =ᵐ[volume.restrict O1]
        fun y ↦ W y * deriv (deriv v.1) y - c₀ * star (g y) - c₁ * ((y : ℂ) * star (g y)) := by
      filter_upwards [hv] with y hy
      rw [hy, show W y = g y + (c₀ + c₁ * (y : ℂ)) from by simp only [g]; ring,
        Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def]; ring
    have h0 : ∫ y in (-1 : ℝ)..1, ((‖g y‖ ^ 2 : ℝ) : ℂ) = 0 := by
      have hi1 := intervalIntegrable_mul_of_isInL2 hW v.2.isInH2Interval.isInL2Interval_deriv2
      have hi2 := (hg_l2.star.intervalIntegrable neg_one_le_one).const_mul c₀
      have hi3 := (intervalIntegrable_mul_of_isInL2 hl2_y hg_l2.star).const_mul c₁
      rw [intervalIntegral_congr_ae_Ioo hae, intervalIntegral.integral_sub (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2, horth v, intervalIntegral.integral_const_mul, hg0s,
        intervalIntegral.integral_const_mul, hg1s]; ring
    rw [intervalIntegral.integral_ofReal] at h0
    exact Complex.ofReal_eq_zero.1 h0
  refine ⟨c₀, c₁, ?_⟩
  have hzero_l2 : toL2O1 hg_l2 = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, toL2O1_norm_sq, hnorm_zero]
  filter_upwards [toL2O1_coeFn hg_l2, MeasureTheory.Lp.coeFn_zero ℂ 2 (volume.restrict O1)]
    with y h1 h2
  have hgy : g y = 0 := by rw [← h1, hzero_l2, h2]; rfl
  exact sub_eq_zero.1 hgy

/-- Additivity of classical derivatives a.e. on `(-1, 1)` for `H¹` functions. -/
theorem deriv_add_ae_on_Ioo {u v : ℝ → ℂ} (hu : TauCeti.IsInH1Interval (-1) 1 u)
    (hv : TauCeti.IsInH1Interval (-1) 1 v) :
    deriv (u + v) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] deriv u + deriv v := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt neg_one_le_one, hv.ae_hasDerivAt neg_one_le_one]
    with y hu' hv' hy
  have hI : y ∈ uIoc (-1 : ℝ) 1 := by rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hy
  exact ((hu' hI).add (hv' hI)).deriv

/-- Subtraction of classical derivatives a.e. on `(-1, 1)` for `H¹` functions. -/
theorem deriv_sub_ae_on_Ioo {u v : ℝ → ℂ} (hu : TauCeti.IsInH1Interval (-1) 1 u)
    (hv : TauCeti.IsInH1Interval (-1) 1 v) :
    deriv (u - v) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] deriv u - deriv v := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt neg_one_le_one, hv.ae_hasDerivAt neg_one_le_one]
    with y hu' hv' hy
  have hI : y ∈ uIoc (-1 : ℝ) 1 := by rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hy
  exact ((hu' hI).sub (hv' hI)).deriv

/-- Scalar homogeneity of classical derivatives a.e. on `(-1, 1)` for `H¹` functions. -/
theorem deriv_smul_ae_on_Ioo (c : ℂ) {u : ℝ → ℂ} (hu : TauCeti.IsInH1Interval (-1) 1 u) :
    deriv (c • u) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] c • deriv u := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hu.ae_hasDerivAt neg_one_le_one] with y hu' hy
  have hI : y ∈ uIoc (-1 : ℝ) 1 := by rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self hy
  exact ((hu' hI).const_smul c).deriv

/-- First-order integration by parts without conjugation for `u ∈ H¹` and `v ∈ H₀¹`. -/
theorem integral_deriv_mul_of_h1Zero {u : ℝ → ℂ} (hu : TauCeti.IsInH1Interval (-1) 1 u)
    {v : ℝ → ℂ} (hv : TauCeti.IsInH1ZeroInterval (-1) 1 v) :
    ∫ y in (-1 : ℝ)..1, deriv u y * v y = -∫ y in (-1 : ℝ)..1, u y * deriv v y := by
  have hibp := TauCeti.integral_deriv_mul_star_of_h1Zero neg_one_le_one hu hv.star
  have hL : ∫ y in (-1 : ℝ)..1, deriv u y * star (star (v y)) =
      ∫ y in (-1 : ℝ)..1, deriv u y * v y := by simp only [star_star]
  have hR : ∫ y in (-1 : ℝ)..1, u y * star (deriv (fun t ↦ star (v t)) y) =
      ∫ y in (-1 : ℝ)..1, u y * deriv v y := by
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [deriv_star_ae_of_isInH1 hv.isInH1Interval] with y hy
    rw [hy, star_star]
  rw [← hL, hibp, hR]

/-- Second-order integration by parts without conjugation for `u ∈ H²` and `v ∈ H₀¹`. -/
theorem integral_deriv2_mul_of_h1Zero {u : ℝ → ℂ} (hu : IsInH2Interval u)
    {v : ℝ → ℂ} (hv : TauCeti.IsInH1ZeroInterval (-1) 1 v) :
    ∫ y in (-1 : ℝ)..1, deriv (deriv u) y * v y =
      -∫ y in (-1 : ℝ)..1, deriv u y * deriv v y := by
  have hibp := integral_deriv2_mul_star_of_h1Zero hu hv.star
  have hL : ∫ y in (-1 : ℝ)..1, deriv (deriv u) y * star (star (v y)) =
      ∫ y in (-1 : ℝ)..1, deriv (deriv u) y * v y := by simp only [star_star]
  have hR : ∫ y in (-1 : ℝ)..1, deriv u y * star (deriv (fun t ↦ star (v t)) y) =
      ∫ y in (-1 : ℝ)..1, deriv u y * deriv v y := by
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [deriv_star_ae_of_isInH1 hv.isInH1Interval] with y hy
    rw [hy, star_star]
  rw [← hL, hibp, hR]

/-- Third-order integration by parts without conjugation for `u ∈ H³` and `v ∈ H₀¹`. -/
theorem integral_deriv3_mul_of_h1Zero {u : ℝ → ℂ} (hu : IsInH3Interval u)
    {v : ℝ → ℂ} (hv : TauCeti.IsInH1ZeroInterval (-1) 1 v) :
    ∫ y in (-1 : ℝ)..1, deriv (deriv (deriv u)) y * v y =
      -∫ y in (-1 : ℝ)..1, deriv (deriv u) y * deriv v y := by
  have hibp := integral_deriv3_mul_star_of_h1Zero hu hv.star
  have hL : ∫ y in (-1 : ℝ)..1, deriv (deriv (deriv u)) y * star (star (v y)) =
      ∫ y in (-1 : ℝ)..1, deriv (deriv (deriv u)) y * v y := by simp only [star_star]
  have hR : ∫ y in (-1 : ℝ)..1, deriv (deriv u) y * star (deriv (fun t ↦ star (v t)) y) =
      ∫ y in (-1 : ℝ)..1, deriv (deriv u) y * deriv v y := by
    refine intervalIntegral_congr_ae_Ioo ?_
    filter_upwards [deriv_star_ae_of_isInH1 hv.isInH1Interval] with y hy
    rw [hy, star_star]
  rw [← hL, hibp, hR]

/-- Product of `u ∈ H¹(-1, 1; ℂ)` with a globally `C¹` function belongs to `H¹(-1, 1; ℂ)`. -/
theorem isInH1Interval_mul_contDiff {u φ : ℝ → ℂ} (hu : TauCeti.IsInH1Interval (-1) 1 u)
    (hφ : ContDiff ℝ 1 φ) : TauCeti.IsInH1Interval (-1) 1 (fun y ↦ u y * φ y) := by
  have hφ_h1 := TauCeti.isInH1Interval_of_contDiff (a := -1) (b := 1) hφ
  obtain ⟨hcu, _, _, _⟩ := TauCeti.isInH1Interval_iff.1 hu
  obtain ⟨hcφ, _, _, _⟩ := TauCeti.isInH1Interval_iff.1 hφ_h1
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hcu
  obtain ⟨N, hN⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc hcφ
  have hlpu' : MemLp (deriv u) 2 (volume.restrict O1) := hu.memLp_deriv
  have hlpφ' : MemLp (deriv φ) 2 (volume.restrict O1) := hφ_h1.memLp_deriv
  have hprod_l2 : MemLp (fun y ↦ deriv u y * φ y + u y * deriv φ y) 2 (volume.restrict O1) := by
    have h1 : MemLp (fun y ↦ deriv u y * φ y) 2 (volume.restrict O1) := by
      refine MemLp.of_le_mul (c := N) hlpu' ?_ ?_
      · exact hlpu'.aestronglyMeasurable.mul
          ((hcφ.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self)
      · change ∀ᵐ y ∂(volume.restrict O1), ‖deriv u y * φ y‖ ≤ N * ‖deriv u y‖
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun y hy ↦ by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hN y (Ioo_subset_Icc_self hy)) (norm_nonneg (deriv u y))
    have h2 : MemLp (fun y ↦ u y * deriv φ y) 2 (volume.restrict O1) := by
      refine MemLp.of_le_mul (c := M) hlpφ' ?_ ?_
      · exact ((hcu.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self).mul
          hlpφ'.aestronglyMeasurable
      · change ∀ᵐ y ∂(volume.restrict O1), ‖u y * deriv φ y‖ ≤ M * ‖deriv φ y‖
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun y hy ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hM y (Ioo_subset_Icc_self hy)) (norm_nonneg (deriv φ y))
    exact h1.add h2
  have hcont : ContinuousOn (fun y ↦ u y * φ y) I1 := hcu.mul hcφ
  refine TauCeti.isInH1Interval_of_integral_eq_sub hcont hprod_l2 fun y hy ↦ ?_
  have hy1 : -1 ≤ y := hy.1.le
  have hy2 : y ≤ 1 := hy.2.le
  have hi_l : IntervalIntegrable (fun t ↦ deriv u t * φ t) volume (-1) y := by
    have hl2u : TauCeti.IsInL2Interval (-1) 1 (deriv u) := TauCeti.isInL2Interval_iff.2 hlpu'
    have hl2φ : TauCeti.IsInL2Interval (-1) 1 φ := TauCeti.isInL2Interval_of_continuousOn hcφ
    exact (intervalIntegrable_mul_of_isInL2 hl2u hl2φ).mono_set
      (by rw [uIcc_of_le neg_one_le_one, uIcc_of_le hy1]; exact Icc_subset_Icc le_rfl hy2)
  have hi_r : IntervalIntegrable (fun t ↦ u t * deriv φ t) volume (-1) y := by
    have hl2u : TauCeti.IsInL2Interval (-1) 1 u := hu.isInL2Interval
    have hl2φ : TauCeti.IsInL2Interval (-1) 1 (deriv φ) := TauCeti.isInL2Interval_iff.2 hlpφ'
    exact (intervalIntegrable_mul_of_isInL2 hl2u hl2φ).mono_set
      (by rw [uIcc_of_le neg_one_le_one, uIcc_of_le hy1]; exact Icc_subset_Icc le_rfl hy2)
  rw [intervalIntegral.integral_add hi_l hi_r]
  have hu_sub_h1 : TauCeti.IsInH1Interval (-1) y u :=
    TauCeti.isInH1Interval_of_integral_eq_sub (hcu.mono (Icc_subset_Icc_right hy2))
      (hlpu'.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hy2) le_rfl))
      fun t ht ↦ hu.integral_deriv_eq_sub ⟨le_rfl, neg_one_le_one⟩ ⟨ht.1.le, ht.2.le.trans hy2⟩
  have hφ_sub_h1 : TauCeti.IsInH1Interval (-1) y (fun t ↦ star (φ t)) :=
    (TauCeti.isInH1Interval_of_integral_eq_sub (hcφ.mono (Icc_subset_Icc_right hy2))
      (hlpφ'.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hy2) le_rfl))
      fun t ht ↦ hφ_h1.integral_deriv_eq_sub ⟨le_rfl, neg_one_le_one⟩
        ⟨ht.1.le, ht.2.le.trans hy2⟩).star
  have hibp_y := TauCeti.integral_deriv_mul_star_add_mul_deriv_star hy1 hu_sub_h1 hφ_sub_h1
  have hsub_star : deriv (fun t ↦ star (φ t)) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) y)]
      fun t ↦ star (deriv φ t) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hφ_h1.ae_hasDerivAt neg_one_le_one] with t ht hty
    have htI : t ∈ uIoc (-1 : ℝ) 1 := by
      rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self (Ioo_subset_Ioo_right hy2 hty)
    exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (ht htI)).deriv
  have hL_eq : ∫ t in (-1 : ℝ)..y, deriv u t * φ t =
      ∫ t in (-1 : ℝ)..y, deriv u t * star (star (φ t)) := by simp only [star_star]
  have hR_eq : ∫ t in (-1 : ℝ)..y, u t * deriv φ t =
      ∫ t in (-1 : ℝ)..y, u t * star (deriv (fun r ↦ star (φ r)) t) := by
    rw [intervalIntegral.integral_of_le hy1, intervalIntegral.integral_of_le hy1,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hsub_star] with t ht
    rw [ht, star_star]
  rw [hL_eq, hR_eq, hibp_y]
  simp only [star_star]

end SobolevPrimitives

/-! ### Solution predicate `IsModeStokesSol` -/

section ModeStokesPredicate

/-- Solution predicate for the 1D Fourier-mode channel Stokes system at horizontal frequency
`ξ : ℝ`: `v₁, v₂ ∈ H²(-1, 1; ℂ) ∩ H₀¹(-1, 1; ℂ)`, `q ∈ H¹(-1, 1; ℂ)`, solving
`-v₁'' + ξ² v₁ + i ξ q = F₁`, `-v₂'' + ξ² v₂ + q' = F₂`, and `i ξ v₁ + v₂' = h` a.e. on `(-1, 1)`.
-/
def IsModeStokesSol (ξ : ℝ) (F₁ F₂ h v₁ v₂ q : ℝ → ℂ) : Prop :=
  IsInH2Interval v₁ ∧ v₁ (-1) = 0 ∧ v₁ 1 = 0 ∧
  IsInH2Interval v₂ ∧ v₂ (-1) = 0 ∧ v₂ 1 = 0 ∧
  TauCeti.IsInH1Interval (-1) 1 q ∧
  (∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
    -deriv (deriv v₁) y + (ξ : ℂ) ^ 2 * v₁ y + Complex.I * (ξ : ℂ) * q y = F₁ y) ∧
  (∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
    -deriv (deriv v₂) y + (ξ : ℂ) ^ 2 * v₂ y + deriv q y = F₂ y) ∧
  (∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
    Complex.I * (ξ : ℂ) * v₁ y + deriv v₂ y = h y)

/-- Definition lemma for `IsModeStokesSol`. -/
theorem isModeStokesSol_def (ξ : ℝ) (F₁ F₂ h v₁ v₂ q : ℝ → ℂ) :
    IsModeStokesSol ξ F₁ F₂ h v₁ v₂ q =
      (IsInH2Interval v₁ ∧ v₁ (-1) = 0 ∧ v₁ 1 = 0 ∧
      IsInH2Interval v₂ ∧ v₂ (-1) = 0 ∧ v₂ 1 = 0 ∧
      TauCeti.IsInH1Interval (-1) 1 q ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        -deriv (deriv v₁) y + (ξ : ℂ) ^ 2 * v₁ y + Complex.I * (ξ : ℂ) * q y = F₁ y) ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        -deriv (deriv v₂) y + (ξ : ℂ) ^ 2 * v₂ y + deriv q y = F₂ y) ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        Complex.I * (ξ : ℂ) * v₁ y + deriv v₂ y = h y)) := rfl

/-- Characterization equivalence for `IsModeStokesSol`. -/
@[simp, grind =] theorem isModeStokesSol_iff {ξ : ℝ} {F₁ F₂ h v₁ v₂ q : ℝ → ℂ} :
    IsModeStokesSol ξ F₁ F₂ h v₁ v₂ q ↔
      IsInH2Interval v₁ ∧ v₁ (-1) = 0 ∧ v₁ 1 = 0 ∧
      IsInH2Interval v₂ ∧ v₂ (-1) = 0 ∧ v₂ 1 = 0 ∧
      TauCeti.IsInH1Interval (-1) 1 q ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        -deriv (deriv v₁) y + (ξ : ℂ) ^ 2 * v₁ y + Complex.I * (ξ : ℂ) * q y = F₁ y) ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        -deriv (deriv v₂) y + (ξ : ℂ) ^ 2 * v₂ y + deriv q y = F₂ y) ∧
      (∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        Complex.I * (ξ : ℂ) * v₁ y + deriv v₂ y = h y) := Iff.rfl

end ModeStokesPredicate

/-! ### Second-order ODE uniqueness, particular pressure, and hyperbolic remainder -/

section PressureDecomposition

private noncomputable def coshMode (ξ y : ℝ) : ℂ := ((Real.cosh (ξ * y) : ℝ) : ℂ)

private noncomputable def sinhMode (ξ y : ℝ) : ℂ := ((Real.sinh (ξ * y) : ℝ) : ℂ)

private lemma contDiff_coshMode (ξ : ℝ) : ContDiff ℝ ⊤ (coshMode ξ) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))

private lemma contDiff_sinhMode (ξ : ℝ) : ContDiff ℝ ⊤ (sinhMode ξ) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))

private lemma deriv_coshMode (ξ y : ℝ) :
    deriv (coshMode ξ) y = (ξ : ℂ) * sinhMode ξ y := by
  have hd : HasDerivAt (fun t ↦ Real.cosh (ξ * t)) (Real.sinh (ξ * y) * ξ) y :=
    (Real.hasDerivAt_cosh (ξ * y)).comp y (by simpa using (hasDerivAt_id y).const_mul ξ)
  have hdc : HasDerivAt (coshMode ξ) ((Real.sinh (ξ * y) * ξ : ℝ) : ℂ) y :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd
  simpa only [coshMode, sinhMode, Complex.ofReal_mul, mul_comm] using hdc.deriv

private lemma deriv_sinhMode (ξ y : ℝ) :
    deriv (sinhMode ξ) y = (ξ : ℂ) * coshMode ξ y := by
  have hd : HasDerivAt (fun t ↦ Real.sinh (ξ * t)) (Real.cosh (ξ * y) * ξ) y :=
    (Real.hasDerivAt_sinh (ξ * y)).comp y (by simpa using (hasDerivAt_id y).const_mul ξ)
  have hdc : HasDerivAt (sinhMode ξ) ((Real.cosh (ξ * y) * ξ : ℝ) : ℂ) y :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd
  simpa only [coshMode, sinhMode, Complex.ofReal_mul, mul_comm] using hdc.deriv

/-- Uniqueness for the homogeneous ODE `W'' = ξ² W` in `H²(-1, 1; ℂ)` with zero Cauchy data at
`y = 0` when `ξ ≠ 0`. -/
theorem ode_zero_of_deriv2_eq_sq_mul {W : ℝ → ℂ} {ξ : ℝ} (hξ : ξ ≠ 0)
    (hW : IsInH2Interval W) (hW0 : W 0 = 0) (hW'0 : deriv W 0 = 0)
    (hode : ∀ᵐ y ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)), deriv (deriv W) y = (ξ : ℂ) ^ 2 * W y) :
    EqOn W 0 (Set.Icc (-1 : ℝ) 1) := by
  have h0_mem : (0 : ℝ) ∈ I1 := ⟨by norm_num, by norm_num⟩
  have h0_O : (0 : ℝ) ∈ O1 := ⟨by norm_num, by norm_num⟩
  have hfactor : ∀ μ : ℂ, μ ^ 2 = (ξ : ℂ) ^ 2 →
      ∀ y ∈ I1, derivWithin W I1 y - μ * W y = 0 := by
    intro μ hμ2 y hy
    have hCinf : ContDiff ℝ 1 (fun t : ℝ ↦ Complex.exp (μ * (t : ℂ))) :=
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).of_le le_top
    have hf_h1 : TauCeti.IsInH1Interval (-1) 1
        (fun t ↦ (derivWithin W I1 t - μ * W t) * Complex.exp (μ * (t : ℂ))) :=
      isInH1Interval_mul_contDiff (hW.2.sub (hW.1.const_smul μ)) hCinf
    have hderiv0 : ∀ᵐ t ∂(volume.restrict O1),
        deriv (fun s ↦ (derivWithin W I1 s - μ * W s) * Complex.exp (μ * (s : ℂ))) t = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hW.1.ae_hasDerivAt neg_one_le_one, hW.2.ae_hasDerivAt neg_one_le_one,
        (ae_restrict_iff' measurableSet_Ioo).1 hode] with t ht1 ht2 htode htO
      have htI : t ∈ uIoc (-1 : ℝ) 1 := by
        rw [uIoc_of_le neg_one_le_one]; exact Ioo_subset_Ioc_self htO
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ)))
          (μ * Complex.exp (μ * (t : ℂ))) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ μ * (s : ℂ)) μ t := by
          simpa using
            (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul μ
        have hc : HasDerivAt (fun s : ℝ ↦ Complex.exp (μ * (s : ℂ)))
            (Complex.exp (μ * (t : ℂ)) * μ) t :=
          (Complex.hasDerivAt_exp (μ * (t : ℂ))).comp t hlin
        rwa [mul_comm] at hc
      have hprod : HasDerivAt (fun s ↦ (derivWithin W I1 s - μ * W s) * Complex.exp (μ * (s : ℂ)))
          ((deriv (derivWithin W I1) t - μ * deriv W t) * Complex.exp (μ * (t : ℂ)) +
            (derivWithin W I1 t - μ * W t) * (μ * Complex.exp (μ * (t : ℂ)))) t :=
        ((ht2 htI).sub ((ht1 htI).const_mul μ)).mul hexp
      rw [hprod.deriv, deriv_derivWithin_I1_eq_deriv2_of_mem htO, htode htO,
        ← derivWithin_I1_eq_deriv_of_mem htO, ← hμ2]
      ring
    have hint := hf_h1.integral_deriv_eq_sub h0_mem hy
    have hi0 : ∫ t in (0 : ℝ)..y, deriv (fun s ↦ (derivWithin W I1 s - μ * W s) *
        Complex.exp (μ * (s : ℂ))) t = 0 := by
      rcases le_total 0 y with h0y | hy0
      · rw [intervalIntegral.integral_of_le h0y, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo (by norm_num) hy.2) hderiv0)).trans (MeasureTheory.integral_zero _ _)
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hy0,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        rw [(integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo hy.1 (by norm_num)) hderiv0)).trans (MeasureTheory.integral_zero _ _),
          neg_zero]
    rw [hi0, derivWithin_I1_eq_deriv_of_mem h0_O, hW'0, hW0,
      mul_zero, sub_zero, zero_mul, sub_zero, eq_comm] at hint
    exact (mul_eq_zero.1 hint).resolve_right (Complex.exp_ne_zero _)
  intro y hy
  have hp := hfactor (ξ : ℂ) rfl y hy
  have hm := hfactor (-(ξ : ℂ)) (by ring) y hy
  have h2xi : (2 : ℂ) * (ξ : ℂ) * W y = 0 := by linear_combination hm - hp
  exact (mul_eq_zero.1 h2xi).resolve_left (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 hξ))

private lemma norm_add_sq_le_two (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := norm_add_le a b
  nlinarith [norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]

/-- Existence of a Helmholtz particular pressure `p₁ ∈ H¹(-1, 1; ℂ)` solving the weak pressure
problem with `H¹` bound `∫ (‖p₁'‖² + ξ²‖p₁‖²) ≤ 2 ∫ (‖F₁‖² + ‖F₂‖²)`. -/
theorem exists_helmholtz_particular_pressure {ξ : ℝ} (hξ : ξ ≠ 0) {F₁ F₂ : ℝ → ℂ}
    (hF₁ : TauCeti.IsInL2Interval (-1) 1 F₁) (hF₂ : TauCeti.IsInL2Interval (-1) 1 F₂) :
    ∃ p₁ : ℝ → ℂ, TauCeti.IsInH1Interval (-1) 1 p₁ ∧
      (∀ v : ℝ → ℂ, TauCeti.IsInH1ZeroInterval (-1) 1 v →
        ∫ y in (-1 : ℝ)..1, (deriv p₁ y * deriv v y + (ξ : ℂ) ^ 2 * (p₁ y * v y)) =
          ∫ y in (-1 : ℝ)..1, (F₂ y * deriv v y - Complex.I * (ξ : ℂ) * F₁ y * v y)) ∧
      ∫ y in (-1 : ℝ)..1, (‖deriv p₁ y‖ ^ 2 + ξ ^ 2 * ‖p₁ y‖ ^ 2) ≤
        2 * ∫ y in (-1 : ℝ)..1, (‖F₁ y‖ ^ 2 + ‖F₂ y‖ ^ 2) := by
  have hf1 : TauCeti.IsInL2Interval (-1) 1 (fun y ↦ -Complex.I * (ξ : ℂ) * F₁ y) :=
    hF₁.const_smul (-Complex.I * (ξ : ℂ))
  obtain ⟨u₁, hu₁, _, _, _, hpde₁, hen₁, _⟩ := existsUnique_helmholtz_dirichlet ξ hf1
  obtain ⟨u₂, hu₂, _, _, _, hpde₂, hen₂, _⟩ := existsUnique_helmholtz_dirichlet ξ hF₂
  let p₁ : ℝ → ℂ := u₁ - derivWithin u₂ I1
  have hp₁_h1 : TauCeti.IsInH1Interval (-1) 1 p₁ := hu₁.1.sub hu₂.2
  have hdp₁_ae : deriv p₁ =ᵐ[volume.restrict O1]
      fun y ↦ deriv u₁ y - deriv (deriv u₂) y := by
    filter_upwards [deriv_sub_ae_on_Ioo hu₁.1 hu₂.2,
      (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun y (hy : y ∈ O1) ↦ hy)]
      with y hy1 hyO
    rw [show p₁ = u₁ - derivWithin u₂ I1 from rfl, hy1, Pi.sub_apply,
      deriv_derivWithin_I1_eq_deriv2_of_mem hyO]
  refine ⟨p₁, hp₁_h1, fun v hv ↦ ?_, ?_⟩
  · have hibp₁ := integral_deriv2_mul_of_h1Zero hu₁ hv
    have hibp₂ := integral_deriv_mul_of_h1Zero hu₂.1 hv
    have hae_lhs : (fun y ↦ deriv p₁ y * deriv v y + (ξ : ℂ) ^ 2 * (p₁ y * v y))
        =ᵐ[volume.restrict O1] fun y ↦
          (deriv u₁ y * deriv v y + (ξ : ℂ) ^ 2 * (u₁ y * v y)) +
          ((-deriv (deriv u₂) y + (ξ : ℂ) ^ 2 * u₂ y) * deriv v y -
            (ξ : ℂ) ^ 2 * (u₂ y * deriv v y + deriv u₂ y * v y)) := by
      filter_upwards [hdp₁_ae,
        (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun y (hy : y ∈ O1) ↦ hy)]
        with y hy1 hyO
      change deriv p₁ y * deriv v y + (ξ : ℂ) ^ 2 * ((u₁ y - derivWithin u₂ I1 y) * v y) = _
      rw [hy1, derivWithin_I1_eq_deriv_of_mem hyO]; ring
    have hi_dv : TauCeti.IsInL2Interval (-1) 1 (deriv v) :=
      TauCeti.isInL2Interval_iff.2 hv.isInH1Interval.memLp_deriv
    have hi_v : TauCeti.IsInL2Interval (-1) 1 v := hv.isInH1Interval.isInL2Interval
    have int1 : ∫ y in (-1 : ℝ)..1, (deriv u₁ y * deriv v y + (ξ : ℂ) ^ 2 * (u₁ y * v y)) =
        ∫ y in (-1 : ℝ)..1, (-Complex.I * (ξ : ℂ) * F₁ y) * v y := by
      have hi1a : IntervalIntegrable (fun y ↦ -(deriv (deriv u₁) y * v y)) volume (-1) 1 :=
        (intervalIntegrable_mul_of_isInL2 hu₁.isInL2Interval_deriv2 hi_v).neg
      have hi1b := (intervalIntegrable_mul_of_isInL2 hu₁.1.isInL2Interval hi_v).const_mul
        ((ξ : ℂ) ^ 2)
      rw [intervalIntegral.integral_add
        (intervalIntegrable_mul_of_isInL2 (TauCeti.isInL2Interval_iff.2 hu₁.1.memLp_deriv) hi_dv)
        hi1b,
        ← neg_neg (∫ y in (-1 : ℝ)..1, deriv u₁ y * deriv v y), ← hibp₁,
        ← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hi1a hi1b]
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [hpde₁] with y hy; rw [← hy]; ring
    have int2a : ∫ y in (-1 : ℝ)..1, (-deriv (deriv u₂) y + (ξ : ℂ) ^ 2 * u₂ y) * deriv v y =
        ∫ y in (-1 : ℝ)..1, F₂ y * deriv v y := by
      refine intervalIntegral_congr_ae_Ioo ?_
      filter_upwards [hpde₂] with y hy; rw [hy]
    have int2b : ∫ y in (-1 : ℝ)..1, (ξ : ℂ) ^ 2 * (u₂ y * deriv v y + deriv u₂ y * v y) = 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add
          (intervalIntegrable_mul_of_isInL2 hu₂.1.isInL2Interval hi_dv)
          (intervalIntegrable_mul_of_isInL2 (TauCeti.isInL2Interval_iff.2 hu₂.1.memLp_deriv) hi_v),
        hibp₂, add_neg_cancel, mul_zero]
    have hiA := (intervalIntegrable_mul_of_isInL2
      (TauCeti.isInL2Interval_iff.2 hu₁.1.memLp_deriv) hi_dv).add
      ((intervalIntegrable_mul_of_isInL2 hu₁.1.isInL2Interval hi_v).const_mul ((ξ : ℂ) ^ 2))
    have hiB1 : IntervalIntegrable
        (fun y ↦ (-deriv (deriv u₂) y + (ξ : ℂ) ^ 2 * u₂ y) * deriv v y) volume (-1) 1 :=
      intervalIntegrable_mul_of_isInL2
        (hu₂.isInL2Interval_deriv2.neg.add (hu₂.1.isInL2Interval.const_smul ((ξ : ℂ) ^ 2))) hi_dv
    have hiB2 := ((intervalIntegrable_mul_of_isInL2 hu₂.1.isInL2Interval hi_dv).add
      (intervalIntegrable_mul_of_isInL2
        (TauCeti.isInL2Interval_iff.2 hu₂.1.memLp_deriv) hi_v)).const_mul ((ξ : ℂ) ^ 2)
    rw [intervalIntegral_congr_ae_Ioo hae_lhs, intervalIntegral.integral_add hiA (hiB1.sub hiB2),
      intervalIntegral.integral_sub hiB1 hiB2, int1, int2a, int2b, sub_zero,
      ← intervalIntegral.integral_add (intervalIntegrable_mul_of_isInL2 hf1 hi_v)
        (intervalIntegrable_mul_of_isInL2 hF₂ hi_dv)]
    refine intervalIntegral_congr_Ioo fun y _ ↦ ?_; ring
  · have hu₁_est : ∫ y in (-1 : ℝ)..1, (2 * ξ ^ 2 * ‖deriv u₁ y‖ ^ 2 + ξ ^ 4 * ‖u₁ y‖ ^ 2) ≤
        ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2 := by
      have h1 := integrable_norm_sq_of_isInL2 hu₁.isInL2Interval_deriv2
      have h2 := integrable_norm_sq_of_isInL2 (TauCeti.isInL2Interval_iff.2 hu₁.1.memLp_deriv)
      have h3 := integrable_norm_sq_of_isInL2 hu₁.1.isInL2Interval
      have hnonneg : 0 ≤ ∫ y in (-1 : ℝ)..1, ‖deriv (deriv u₁) y‖ ^ 2 :=
        intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ sq_nonneg _
      have hrhs : ∫ y in (-1 : ℝ)..1, ‖-Complex.I * (ξ : ℂ) * F₁ y‖ ^ 2 =
          ξ ^ 2 * ∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2 := by
        have hpt : (fun y ↦ ‖-Complex.I * (ξ : ℂ) * F₁ y‖ ^ 2) =
            fun y ↦ ξ ^ 2 * ‖F₁ y‖ ^ 2 := funext fun y ↦ by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs, mul_pow, sq_abs]
        rw [hpt, intervalIntegral.integral_const_mul]
      rw [hrhs] at hen₁
      have hsplit : ∫ y in (-1 : ℝ)..1,
          (‖deriv (deriv u₁) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv u₁ y‖ ^ 2 + ξ ^ 4 * ‖u₁ y‖ ^ 2) =
          (∫ y in (-1 : ℝ)..1, ‖deriv (deriv u₁) y‖ ^ 2) +
            ∫ y in (-1 : ℝ)..1, (2 * ξ ^ 2 * ‖deriv u₁ y‖ ^ 2 + ξ ^ 4 * ‖u₁ y‖ ^ 2) := by
        rw [show (fun y ↦ ‖deriv (deriv u₁) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv u₁ y‖ ^ 2 +
            ξ ^ 4 * ‖u₁ y‖ ^ 2) = fun y ↦ ‖deriv (deriv u₁) y‖ ^ 2 +
              (2 * ξ ^ 2 * ‖deriv u₁ y‖ ^ 2 + ξ ^ 4 * ‖u₁ y‖ ^ 2) from funext fun _ ↦ by ring]
        exact intervalIntegral.integral_add h1
          ((h2.const_mul (2 * ξ ^ 2)).add (h3.const_mul (ξ ^ 4)))
      linarith
    have hu₁_div : ∫ y in (-1 : ℝ)..1, (2 * ‖deriv u₁ y‖ ^ 2 + ξ ^ 2 * ‖u₁ y‖ ^ 2) ≤
        ∫ y in (-1 : ℝ)..1, ‖F₁ y‖ ^ 2 := by
      have hξ2 : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
      have hmul : ξ ^ 2 * ∫ y in (-1 : ℝ)..1, (2 * ‖deriv u₁ y‖ ^ 2 + ξ ^ 2 * ‖u₁ y‖ ^ 2) =
          ∫ y in (-1 : ℝ)..1, (2 * ξ ^ 2 * ‖deriv u₁ y‖ ^ 2 + ξ ^ 4 * ‖u₁ y‖ ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral_congr_Ioo fun y _ ↦ by ring
      nlinarith
    have hu₂_est : ∫ y in (-1 : ℝ)..1, (‖deriv (deriv u₂) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv u₂ y‖ ^ 2) ≤
        ∫ y in (-1 : ℝ)..1, ‖F₂ y‖ ^ 2 := by
      have h1 := integrable_norm_sq_of_isInL2 hu₂.isInL2Interval_deriv2
      have h2 := integrable_norm_sq_of_isInL2 (TauCeti.isInL2Interval_iff.2 hu₂.1.memLp_deriv)
      have h3 := integrable_norm_sq_of_isInL2 hu₂.1.isInL2Interval
      have hnonneg : 0 ≤ ∫ y in (-1 : ℝ)..1, ξ ^ 4 * ‖u₂ y‖ ^ 2 :=
        intervalIntegral.integral_nonneg neg_one_le_one fun _ _ ↦ by positivity
      have hsplit := intervalIntegral.integral_add (h1.add (h2.const_mul (2 * ξ ^ 2)))
        (h3.const_mul (ξ ^ 4))
      linarith
    have hpt_le : ∀ᵐ y ∂(volume.restrict O1),
        ‖deriv p₁ y‖ ^ 2 + ξ ^ 2 * ‖p₁ y‖ ^ 2 ≤
          2 * (2 * ‖deriv u₁ y‖ ^ 2 + ξ ^ 2 * ‖u₁ y‖ ^ 2) +
            2 * (‖deriv (deriv u₂) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv u₂ y‖ ^ 2) := by
      filter_upwards [hdp₁_ae,
        (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun y (hy : y ∈ O1) ↦ hy)]
        with y hy1 hyO
      have hp1y : p₁ y = u₁ y + (-deriv u₂ y) := by
        change u₁ y - derivWithin u₂ I1 y = _; rw [derivWithin_I1_eq_deriv_of_mem hyO]; ring
      have hdp1y : deriv p₁ y = deriv u₁ y + (-deriv (deriv u₂) y) := by rw [hy1]; ring
      have hb1 := norm_add_sq_le_two (deriv u₁ y) (-deriv (deriv u₂) y)
      have hb2 := norm_add_sq_le_two (u₁ y) (-deriv u₂ y)
      rw [norm_neg] at hb1 hb2
      rw [hdp1y, hp1y]
      nlinarith [sq_nonneg ξ, sq_nonneg ‖deriv u₁ y‖, sq_nonneg ‖deriv u₂ y‖]
    have hi_lhs :=
      (integrable_norm_sq_of_isInL2 (TauCeti.isInL2Interval_iff.2 hp₁_h1.memLp_deriv)).add
        ((integrable_norm_sq_of_isInL2 hp₁_h1.isInL2Interval).const_mul (ξ ^ 2))
    have hi_rhs1 := ((integrable_norm_sq_of_isInL2
      (TauCeti.isInL2Interval_iff.2 hu₁.1.memLp_deriv)).const_mul 2).add
      ((integrable_norm_sq_of_isInL2 hu₁.1.isInL2Interval).const_mul (ξ ^ 2))
    have hi_rhs2 := (integrable_norm_sq_of_isInL2 hu₂.isInL2Interval_deriv2).add
      ((integrable_norm_sq_of_isInL2
        (TauCeti.isInL2Interval_iff.2 hu₂.1.memLp_deriv)).const_mul (2 * ξ ^ 2))
    have hint_le : ∫ y in (-1 : ℝ)..1, (‖deriv p₁ y‖ ^ 2 + ξ ^ 2 * ‖p₁ y‖ ^ 2) ≤
        ∫ y in (-1 : ℝ)..1, (2 * (2 * ‖deriv u₁ y‖ ^ 2 + ξ ^ 2 * ‖u₁ y‖ ^ 2) +
          2 * (‖deriv (deriv u₂) y‖ ^ 2 + 2 * ξ ^ 2 * ‖deriv u₂ y‖ ^ 2)) := by
      rw [intervalIntegral.integral_of_le neg_one_le_one,
        intervalIntegral.integral_of_le neg_one_le_one,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact integral_mono_ae
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one).1 hi_lhs)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_le_one).1
          ((hi_rhs1.const_mul 2).add (hi_rhs2.const_mul 2))) hpt_le
    rw [intervalIntegral.integral_add (hi_rhs1.const_mul 2) (hi_rhs2.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
    rw [intervalIntegral.integral_add (integrable_norm_sq_of_isInL2 hF₁)
      (integrable_norm_sq_of_isInL2 hF₂)]
    linarith

/-- Hyperbolic mode representation for homogeneous weak solutions of `r'' = ξ² r` in
`H¹(-1, 1; ℂ)` when `ξ ≠ 0`. -/
theorem mode_remainder_representation {ξ : ℝ} (hξ : ξ ≠ 0) {r : ℝ → ℂ}
    (hr : TauCeti.IsInH1Interval (-1) 1 r)
    (horth : ∀ v : ℝ → ℂ, TauCeti.IsInH1ZeroInterval (-1) 1 v →
      ∫ y in (-1 : ℝ)..1, (deriv r y * deriv v y + (ξ : ℂ) ^ 2 * (r y * v y)) = 0) :
    ∃ α β : ℂ, EqOn r (fun y ↦ α * ((Real.cosh (ξ * y) : ℝ) : ℂ) +
        β * ((Real.sinh (ξ * y) : ℝ) : ℂ)) (Set.Icc (-1 : ℝ) 1) ∧
      deriv r =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
        fun y ↦ (ξ : ℂ) * (α * ((Real.sinh (ξ * y) : ℝ) : ℂ) +
          β * ((Real.cosh (ξ * y) : ℝ) : ℂ)) := by
  let g : ℝ → ℂ := fun y ↦ (ξ : ℂ) ^ 2 * r y
  have hg_l2 : TauCeti.IsInL2Interval (-1) 1 g := hr.isInL2Interval.const_smul ((ξ : ℂ) ^ 2)
  let prim_g : ℝ → ℂ := fun y ↦ ∫ s in (-1 : ℝ)..y, g s
  obtain ⟨hpg_h1, hpg_deriv⟩ := isInH1Interval_integral_left hg_l2
  have hW_orth : ∀ v : H1ZeroComplex,
      ∫ y in (-1 : ℝ)..1, (deriv r y - prim_g y) * deriv v.1 y = 0 := fun v ↦ by
    have hibp : ∫ y in (-1 : ℝ)..1, prim_g y * deriv v.1 y = -∫ y in (-1 : ℝ)..1, g y * v.1 y := by
      have h1 := integral_deriv_mul_of_h1Zero hpg_h1 v.2
      have hae : (fun y ↦ deriv prim_g y * v.1 y) =ᵐ[volume.restrict O1] fun y ↦ g y * v.1 y := by
        filter_upwards [hpg_deriv] with y hy; rw [hy]
      rw [intervalIntegral_congr_ae_Ioo hae] at h1
      linear_combination h1
    have hsplit : (fun y ↦ (deriv r y - prim_g y) * deriv v.1 y) =
        fun y ↦ deriv r y * deriv v.1 y - prim_g y * deriv v.1 y := funext fun _ ↦ by ring
    have hi_dv := TauCeti.isInL2Interval_iff.2 v.2.isInH1Interval.memLp_deriv
    rw [hsplit, intervalIntegral.integral_sub
      (intervalIntegrable_mul_of_isInL2 (TauCeti.isInL2Interval_iff.2 hr.memLp_deriv) hi_dv)
      (intervalIntegrable_mul_of_isInL2 hpg_h1.isInL2Interval hi_dv), hibp]
    have hv0 := horth v.1 v.2
    rw [intervalIntegral.integral_add
      (intervalIntegrable_mul_of_isInL2 (TauCeti.isInL2Interval_iff.2 hr.memLp_deriv) hi_dv)
      ((intervalIntegrable_mul_of_isInL2 hr.isInL2Interval
        v.2.isInH1Interval.isInL2Interval).const_mul _)] at hv0
    have hg_eq : ∫ y in (-1 : ℝ)..1, g y * v.1 y =
        ∫ y in (-1 : ℝ)..1, (ξ : ℂ) ^ 2 * (r y * v.1 y) :=
      intervalIntegral_congr_Ioo fun y _ ↦ by simp only [g]; ring
    rw [hg_eq]
    linear_combination hv0
  have hW_l2 : TauCeti.IsInL2Interval (-1) 1 (fun y ↦ deriv r y - prim_g y) :=
    (TauCeti.isInL2Interval_iff.2 hr.memLp_deriv).sub hpg_h1.isInL2Interval
  obtain ⟨c, hc⟩ := ae_eq_const_of_orthogonal_h1Zero hW_l2 hW_orth
  let w : ℝ → ℂ := fun y ↦ prim_g y + c
  have hw_h1 : TauCeti.IsInH1Interval (-1) 1 w := hpg_h1.add (TauCeti.isInH1Interval_const (-1) 1 c)
  have hw_ae : w =ᵐ[volume.restrict O1] deriv r := by
    filter_upwards [hc] with y hy
    change prim_g y + c = deriv r y
    have hy' : deriv r y - prim_g y = c := hy
    linear_combination -hy'
  obtain ⟨hr2, heq_w⟩ := isInH2Interval_of_deriv_ae_eq hr hw_h1 hw_ae
  have hr_ode : ∀ᵐ y ∂(volume.restrict O1), deriv (deriv r) y = (ξ : ℂ) ^ 2 * r y := by
    have hloc : deriv (derivWithin r I1) =ᵐ[volume.restrict O1] deriv w := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun y hy ↦ Filter.EventuallyEq.deriv_eq <|
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ heq_w (Ioo_subset_Icc_self ht)
    have hdw_ae : deriv w =ᵐ[volume.restrict O1] deriv prim_g := by
      filter_upwards [deriv_add_ae_on_Ioo hpg_h1 (TauCeti.isInH1Interval_const (-1) 1 c)]
        with y hy
      rw [show w = prim_g + fun _ ↦ c from rfl, hy, Pi.add_apply, deriv_const, add_zero]
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hloc,
      (ae_restrict_iff' measurableSet_Ioo).1 hdw_ae,
      (ae_restrict_iff' measurableSet_Ioo).1 hpg_deriv] with y hy1 hy2 hy3 hyO
    rw [← deriv_derivWithin_I1_eq_deriv2_of_mem hyO, hy1 hyO, hy2 hyO, hy3 hyO]
  let α : ℂ := r 0
  let β : ℂ := deriv r 0 / (ξ : ℂ)
  let m : ℝ → ℂ := fun y ↦ α * coshMode ξ y + β * sinhMode ξ y
  have hm_cd : ContDiff ℝ 2 m :=
    (((contDiff_coshMode ξ).const_smul α).add ((contDiff_sinhMode ξ).const_smul β)).of_le le_top
  have hm_h2 : IsInH2Interval m := isInH2Interval_of_contDiff hm_cd
  have hξC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hξ
  have hm_d1 : ∀ y : ℝ, deriv m y = (ξ : ℂ) * (α * sinhMode ξ y + β * coshMode ξ y) := fun y ↦ by
    have hd1 : HasDerivAt (fun t ↦ α * coshMode ξ t) (α * ((ξ : ℂ) * sinhMode ξ y)) y := by
      have hc := (contDiff_coshMode ξ).differentiable (by simp) y |>.hasDerivAt
      rw [deriv_coshMode] at hc; exact hc.const_mul α
    have hd2 : HasDerivAt (fun t ↦ β * sinhMode ξ t) (β * ((ξ : ℂ) * coshMode ξ y)) y := by
      have hs := (contDiff_sinhMode ξ).differentiable (by simp) y |>.hasDerivAt
      rw [deriv_sinhMode] at hs; exact hs.const_mul β
    have hsum : HasDerivAt m (α * ((ξ : ℂ) * sinhMode ξ y) + β * ((ξ : ℂ) * coshMode ξ y)) y :=
      hd1.add hd2
    rw [hsum.deriv]; ring
  have hm_d2 : ∀ y : ℝ, deriv (deriv m) y = (ξ : ℂ) ^ 2 * m y := fun y ↦ by
    have hd1 : HasDerivAt (fun t ↦ α * sinhMode ξ t) (α * ((ξ : ℂ) * coshMode ξ y)) y := by
      have hs := (contDiff_sinhMode ξ).differentiable (by simp) y |>.hasDerivAt
      rw [deriv_sinhMode] at hs; exact hs.const_mul α
    have hd2 : HasDerivAt (fun t ↦ β * coshMode ξ t) (β * ((ξ : ℂ) * sinhMode ξ y)) y := by
      have hc := (contDiff_coshMode ξ).differentiable (by simp) y |>.hasDerivAt
      rw [deriv_coshMode] at hc; exact hc.const_mul β
    have hsum : HasDerivAt (fun t ↦ (ξ : ℂ) * (α * sinhMode ξ t + β * coshMode ξ t))
        ((ξ : ℂ) * (α * ((ξ : ℂ) * coshMode ξ y) + β * ((ξ : ℂ) * sinhMode ξ y))) y :=
      (hd1.add hd2).const_mul (ξ : ℂ)
    rw [show deriv m = fun t ↦ (ξ : ℂ) * (α * sinhMode ξ t + β * coshMode ξ t) from funext hm_d1,
      hsum.deriv]
    simp only [m]; ring
  have hW0 : (r - m) 0 = 0 := by
    simp only [Pi.sub_apply, m, coshMode, sinhMode, mul_zero, Real.cosh_zero, Real.sinh_zero,
      Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, add_zero, α, sub_self]
  have h0_O : (0 : ℝ) ∈ O1 := ⟨by norm_num, by norm_num⟩
  have hW'0 : deriv (r - m) 0 = 0 := by
    have hd_r : DifferentiableAt ℝ r 0 :=
      (hr2.hasDerivWithinAt ⟨by norm_num, by norm_num⟩).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds h0_O.1 h0_O.2) Ioo_subset_Icc_self)
        |>.differentiableAt
    have hd_m : DifferentiableAt ℝ m 0 := hm_cd.differentiable (by norm_num) 0
    rw [deriv_sub hd_r hd_m, hm_d1 0]
    simp only [sinhMode, coshMode, mul_zero, Real.sinh_zero, Real.cosh_zero, Complex.ofReal_zero,
      Complex.ofReal_one, mul_zero, mul_one, zero_add, β]
    field_simp [hξC]
    ring
  have hW_ode : ∀ᵐ y ∂(volume.restrict O1),
      deriv (deriv (r - m)) y = (ξ : ℂ) ^ 2 * (r - m) y := by
    have hd2_sub : deriv (deriv (r - m)) =ᵐ[volume.restrict O1]
        deriv (deriv r) - deriv (deriv m) := by
      have h2 := deriv_sub_ae_on_Ioo hr2.2 hm_h2.2
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h2] with y hy hyO
      have heq_sub : derivWithin (r - m) I1 =ᶠ[𝓝 y]
          derivWithin r I1 - derivWithin m I1 := by
        filter_upwards [Ioo_mem_nhds hyO.1 hyO.2] with t ht
        rw [derivWithin_I1_eq_deriv_of_mem ht, Pi.sub_apply,
          derivWithin_I1_eq_deriv_of_mem ht, derivWithin_I1_eq_deriv_of_mem ht]
        have hdr : DifferentiableAt ℝ r t :=
          (hr2.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt
            (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
            |>.differentiableAt
        have hdm : DifferentiableAt ℝ m t := hm_cd.differentiable (by norm_num) t
        exact deriv_sub hdr hdm
      rw [← deriv_derivWithin_I1_eq_deriv2_of_mem hyO, Filter.EventuallyEq.deriv_eq heq_sub,
        hy hyO, Pi.sub_apply, deriv_derivWithin_I1_eq_deriv2_of_mem hyO,
        deriv_derivWithin_I1_eq_deriv2_of_mem hyO, Pi.sub_apply]
    filter_upwards [hd2_sub, hr_ode] with y hy1 hy2
    rw [hy1, Pi.sub_apply, hy2, hm_d2 y, Pi.sub_apply]; ring
  have heq_rm : EqOn (r - m) 0 I1 := ode_zero_of_deriv2_eq_sq_mul hξ (hr2.sub hm_h2) hW0 hW'0 hW_ode
  have heq_r : EqOn r m I1 := fun y hy ↦ sub_eq_zero.1 (heq_rm hy)
  refine ⟨α, β, heq_r, ?_⟩
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun y hy ↦ by
    have hloc : r =ᶠ[𝓝 y] m :=
      Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦ heq_r (Ioo_subset_Icc_self ht)
    rw [Filter.EventuallyEq.deriv_eq hloc, hm_d1 y]; rfl

end PressureDecomposition

end TauCeti.PDE.ChannelStokes

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum

import PaperLib.Analysis.OperatorTheory.SectorResolventCalculus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Solomjak's Sectorial Hyperinvariant Subspace Theorem

This module develops circular sectors and sectorial resolvent growth predicates, proves under
standard Lean axioms the hyperinvariant subspace theorems and resolvent bounds for nilpotent and
finite-dimensional quasinilpotent operators together with Hahn–Banach sharpness obstructions for
scalar operators on arbitrary complex Banach spaces, proves Solomjak's (1983) sectorial
hyperinvariant subspace theorem via sector resolvent calculus, and derives its singleton-spectrum
and power-bounded corollaries.

## Main declarations

* `Complex.openCircularSector`, `Complex.isOpen_openCircularSector`,
  `Complex.mem_openCircularSector_iff_exists_polar`, `Complex.nonempty_openCircularSector`:
  open circular sectors `{z : ℂ | z ≠ 0 ∧ ‖z‖ < R ∧ |(z / ζ₀).arg| < β}` around a direction
  `ζ₀ ∈ ℂ`, with openness, monotonicity, radial scaling, and polar parameterization.
* `ContinuousLinearMap.HasSectorExponentialResolventBound`,
  `ContinuousLinearMap.HasComplementSectorPolynomialResolventBound`:
  sectorial exponential resolvent growth of critical Phragmén–Lindelöf order `π / (2β)` and
  complementary polynomial resolvent growth of degree `N`, with polar and Cartesian
  characterizations and monotonicity lemmas.
* `ContinuousLinearMap.exists_proper_nonzero_closed_hyperinvariant_of_pow_eq_zero`,
  `ContinuousLinearMap.hasComplementSectorPolynomialResolventBound_of_pow_eq_zero`,
  `ContinuousLinearMap.hasSectorExponentialResolventBound_of_pow_eq_zero`,
  `ContinuousLinearMap.solomjak_nilpotent_prod_witness`:
  hyperinvariant subspaces and sectorial/complementary resolvent bounds for nilpotent operators
  under standard Lean axioms, plus a concrete non-vacuity witness on `ℂ × ℂ`.
* `ContinuousLinearMap.pow_finrank_eq_zero_of_spectrum_eq_singleton_zero` and
  (in `ContinuousLinearMap`)
  `exists_proper_nonzero_closed_hyperinvariant_of_finiteDimensional_quasinilpotent`:
  nilpotency (`T ^ finrank ℂ H = 0`) and existence of proper nonzero closed hyperinvariant
  subspaces for nonzero finite-dimensional quasinilpotent operators under standard Lean axioms.
* `ContinuousLinearMap.not_exists_proper_nonzero_hyperinvariant_smul_id`,
  `ContinuousLinearMap.solomjak_bounds_zero_and_not_exists_hyperinvariant`,
  `ContinuousLinearMap.solomjak_bounds_id_and_not_exists_hyperinvariant`:
  Hahn–Banach sharpness theorems under standard Lean axioms on every nontrivial complex Banach space
  certifying that `T ≠ 0` and `T ≠ id` cannot be omitted.
* `ContinuousLinearMap.solomjak_exists_hyperinvariantSubspace`,
  `ContinuousLinearMap.solomjak_exists_invariantSubspace`:
  **Solomjak's Sectorial Hyperinvariant Subspace Theorem** (Solomjak 1983, *J. Operator Theory* 9,
  341–370, Theorem A; Atzmon 1980, *Acta Math.* 144, 27–63 for `β = π`).
* `ContinuousLinearMap.solomjak_exists_hyperinvariantSubspace_of_spectrum_eq_singleton`,
  `ContinuousLinearMap.hasComplementSectorPolynomialResolventBound_sub_id_of_pow_norm_bdd`,
  `ContinuousLinearMap.solomjak_exists_hyperinvariantSubspace_of_pow_norm_bdd`:
  singleton-spectrum shift corollary, quadratic complementary resolvent bound for power-bounded
  operators under standard Lean axioms, and power-bounded hyperinvariant subspace corollary for
  `σ(T) = {1}`.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology

/-! ### 1. Open Circular Sectors Around a Direction -/

namespace Complex

private lemma norm_polar_mul_exp {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖(r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, hζ₀,
    Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]

private lemma arg_polar_div_eq {ζ₀ : ℂ} (hζ₀ : ζ₀ ≠ 0) {r : ℝ} (hr : 0 < r)
    {t : ℝ} (ht : t ∈ Ioc (-Real.pi) Real.pi) :
    (((r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I)) / ζ₀).arg = t := by
  have hdiv : ((r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I)) / ζ₀ =
      (r : ℂ) * (Complex.cos t + Complex.sin t * Complex.I) := by
    rw [← Complex.exp_mul_I, mul_comm ((r : ℂ) * ζ₀), ← mul_assoc, mul_div_cancel_right₀ _ hζ₀,
      mul_comm]
  rw [hdiv]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ht

private lemma abs_arg_polar_div_eq {ζ₀ : ℂ} (hζ₀ : ζ₀ ≠ 0) {r : ℝ} (hr : 0 < r)
    {t : ℝ} (ht : |t| ≤ Real.pi) :
    |(((r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I)) / ζ₀).arg| = |t| := by
  rcases eq_or_lt_of_le (abs_le.mp ht).1 with hneg | hgt
  · subst hneg
    have hdiv : ((r : ℂ) * ζ₀ * Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I)) / ζ₀ =
        (r : ℂ) * (Complex.cos Real.pi + Complex.sin Real.pi * Complex.I) := by
      rw [← Complex.exp_mul_I, mul_comm ((r : ℂ) * ζ₀), ← mul_assoc, mul_div_cancel_right₀ _ hζ₀,
        mul_comm, Complex.exp_mul_I]
      simp [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    rw [hdiv, Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [Real.pi_pos], le_rfl⟩, abs_neg]
  · rw [arg_polar_div_eq hζ₀ hr ⟨hgt, (abs_le.mp ht).2⟩]

/-- The open circular sector `{z : ℂ | z ≠ 0 ∧ ‖z‖ < R ∧ |(z / ζ₀).arg| < β}` of radius `R` and
half-opening angle `β` centered along the direction `ζ₀ ∈ ℂ`. -/
def openCircularSector (ζ₀ : ℂ) (R β : ℝ) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ ‖z‖ < R ∧ |(z / ζ₀).arg| < β}

/-- Definitional unfolding of `Complex.openCircularSector`. -/
lemma openCircularSector_def (ζ₀ : ℂ) (R β : ℝ) :
    openCircularSector ζ₀ R β = {z : ℂ | z ≠ 0 ∧ ‖z‖ < R ∧ |(z / ζ₀).arg| < β} :=
  rfl

/-- Membership criterion for `Complex.openCircularSector`. -/
@[simp, grind =]
lemma mem_openCircularSector_iff {ζ₀ : ℂ} {R β : ℝ} {z : ℂ} :
    z ∈ openCircularSector ζ₀ R β ↔ z ≠ 0 ∧ ‖z‖ < R ∧ |(z / ζ₀).arg| < β :=
  Iff.rfl

lemma zero_notMem_openCircularSector (ζ₀ : ℂ) (R β : ℝ) :
    (0 : ℂ) ∉ openCircularSector ζ₀ R β :=
  fun h ↦ h.1 rfl

lemma openCircularSector_eq_empty_of_radius_nonpos (ζ₀ : ℂ) {R : ℝ} (hR : R ≤ 0) (β : ℝ) :
    openCircularSector ζ₀ R β = ∅ := by
  ext z
  simp only [mem_openCircularSector_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ hzR _
  linarith [norm_nonneg z]

lemma openCircularSector_eq_empty_of_angle_nonpos (ζ₀ : ℂ) (R : ℝ) {β : ℝ} (hβ : β ≤ 0) :
    openCircularSector ζ₀ R β = ∅ := by
  ext z
  simp only [mem_openCircularSector_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ _ hzβ
  linarith [abs_nonneg (z / ζ₀).arg]

lemma openCircularSector_mono_radius {ζ₀ : ℂ} {R₁ R₂ β : ℝ} (hR : R₁ ≤ R₂) :
    openCircularSector ζ₀ R₁ β ⊆ openCircularSector ζ₀ R₂ β :=
  fun _ hz ↦ ⟨hz.1, hz.2.1.trans_le hR, hz.2.2⟩

lemma openCircularSector_mono_angle {ζ₀ : ℂ} {R β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    openCircularSector ζ₀ R β₁ ⊆ openCircularSector ζ₀ R β₂ :=
  fun _ hz ↦ ⟨hz.1, hz.2.1, hz.2.2.trans_le hβ⟩

lemma openCircularSector_mono {ζ₀ : ℂ} {R₁ R₂ β₁ β₂ : ℝ} (hR : R₁ ≤ R₂) (hβ : β₁ ≤ β₂) :
    openCircularSector ζ₀ R₁ β₁ ⊆ openCircularSector ζ₀ R₂ β₂ :=
  (openCircularSector_mono_radius hR).trans (openCircularSector_mono_angle hβ)

/-- Positive real scaling commutes with `Complex.openCircularSector` by scaling the radius. -/
lemma ofReal_mul_mem_openCircularSector_iff {ζ₀ : ℂ} {R β c : ℝ} (hc : 0 < c) {z : ℂ} :
    (c : ℂ) * z ∈ openCircularSector ζ₀ (c * R) β ↔ z ∈ openCircularSector ζ₀ R β := by
  have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have harg : (((c : ℂ) * z) / ζ₀).arg = (z / ζ₀).arg := by
    rw [mul_div_assoc, arg_real_mul _ hc]
  simp only [mem_openCircularSector_iff, mul_ne_zero_iff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hc.le, mul_lt_mul_iff_right₀ hc, harg]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨hc_ne, h.1⟩, h.2⟩⟩

/-- Every open circular sector `Complex.openCircularSector ζ₀ R β` is open in `ℂ`. -/
theorem isOpen_openCircularSector (ζ₀ : ℂ) (R β : ℝ) : IsOpen (openCircularSector ζ₀ R β) := by
  let K : Set ℂ := {z : ℂ | z ≠ 0 ∧ |(z / ζ₀).arg| < β}
  have h_eq : openCircularSector ζ₀ R β = Metric.ball 0 R ∩ K := by
    ext z
    simp [K, Metric.mem_ball, dist_eq_norm, and_left_comm]
  rw [h_eq]
  refine Metric.isOpen_ball.inter ?_
  rcases eq_or_ne ζ₀ 0 with rfl | hζ₀
  · by_cases hβ : 0 < β
    · have hK : K = ({0} : Set ℂ)ᶜ := by ext z; simp [K, hβ]
      rw [hK]; exact isOpen_compl_singleton
    · have hK : K = ∅ := by ext z; simp [K, hβ]
      rw [hK]; exact isOpen_empty
  · by_cases hβ : β ≤ Real.pi
    · have hK : K = (· / ζ₀) ⁻¹' (Complex.slitPlane ∩ (fun w : ℂ ↦ |w.arg|) ⁻¹' Iio β) := by
        ext z
        simp only [K, mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_Iio]
        refine ⟨fun hz ↦ ⟨?_, hz.2⟩, fun hz ↦ ⟨?_, hz.2⟩⟩
        · refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, div_ne_zero hz.1 hζ₀⟩
          exact ((abs_lt.mp hz.2).2.trans_le hβ).ne
        · intro h0
          exact Complex.slitPlane_ne_zero hz.1 (by simp [h0])
      rw [hK]
      exact (Complex.continuousOn_arg.abs.isOpen_inter_preimage Complex.isOpen_slitPlane
        isOpen_Iio).preimage (continuous_id.div_const ζ₀)
    · push Not at hβ
      have hK : K = ({0} : Set ℂ)ᶜ := by
        ext z
        simp only [K, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, and_iff_left_iff_imp]
        intro _
        exact (Complex.abs_arg_le_pi (z / ζ₀)).trans_lt hβ
      rw [hK]
      exact isOpen_compl_singleton

/-- Polar membership in `Complex.openCircularSector`: if `‖ζ₀‖ = 1`, `0 < r < R`, and `|t| < β`,
then `r * ζ₀ * exp (t * I)` belongs to `openCircularSector ζ₀ R β`. -/
lemma mul_exp_mem_openCircularSector {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) {R β r t : ℝ}
    (hr₀ : 0 < r) (hrR : r < R) (ht : |t| < β) :
    (r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I) ∈ openCircularSector ζ₀ R β := by
  have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hnorm := norm_polar_mul_exp hζ₀ hr₀.le t
  have hne : (r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 :=
    norm_ne_zero_iff.mp (hnorm.symm ▸ hr₀.ne')
  refine ⟨hne, hnorm.symm ▸ hrR, ?_⟩
  rcases le_or_gt β Real.pi with hβ | hβ
  · have ht_pi : |t| < Real.pi := ht.trans_le hβ
    rwa [arg_polar_div_eq hζ₀_ne hr₀ ⟨(abs_lt.mp ht_pi).1, (abs_lt.mp ht_pi).2.le⟩]
  · exact (Complex.abs_arg_le_pi _).trans_lt hβ

/-- Polar characterization of `Complex.openCircularSector` when `‖ζ₀‖ = 1`. -/
theorem mem_openCircularSector_iff_exists_polar {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) {R β : ℝ} {z : ℂ} :
    z ∈ openCircularSector ζ₀ R β ↔
      ∃ r ∈ Ioo 0 R, ∃ t ∈ Ioo (-β) β, z = (r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I) := by
  have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  refine ⟨?_, ?_⟩
  · rintro ⟨hz_ne, hz_norm, hz_arg⟩
    refine ⟨‖z‖, ⟨norm_pos_iff.mpr hz_ne, hz_norm⟩, (z / ζ₀).arg, abs_lt.mp hz_arg, ?_⟩
    have hnd : ‖z / ζ₀‖ = ‖z‖ := by rw [norm_div, hζ₀, div_one]
    calc
      z = (z / ζ₀) * ζ₀ := (div_mul_cancel₀ z hζ₀_ne).symm
      _ = ((‖z / ζ₀‖ : ℂ) * Complex.exp (((z / ζ₀).arg : ℂ) * Complex.I)) * ζ₀ := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖z‖ : ℂ) * ζ₀ * Complex.exp (((z / ζ₀).arg : ℂ) * Complex.I) := by rw [hnd]; ring
  · rintro ⟨r, hr, t, ht, rfl⟩
    exact mul_exp_mem_openCircularSector hζ₀ hr.1 hr.2 (abs_lt.mpr ht)

/-- For `‖ζ₀‖ = 1`, `0 < R`, and `0 < β`, `Complex.openCircularSector ζ₀ R β` is nonempty. -/
lemma nonempty_openCircularSector {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) {R β : ℝ}
    (hR : 0 < R) (hβ : 0 < β) :
    (openCircularSector ζ₀ R β).Nonempty := by
  refine ⟨((R / 2 : ℝ) : ℂ) * ζ₀, ?_⟩
  simpa using mul_exp_mem_openCircularSector (t := 0) hζ₀ (half_pos hR) (half_lt_self hR)
    (by simpa using hβ)

end Complex

/-! ### 2. Sectorial Exponential and Complementary Polynomial Resolvent Bounds -/

namespace ContinuousLinearMap

section ResolventBounds

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- An operator `T : H →L[ℂ] H` satisfies the sectorial exponential resolvent bound of critical
Phragmén–Lindelöf order `π / (2β)` with constants `(C₀, c₀)` on `Ω ⊆ ℂ` if every `z ∈ Ω` belongs
to `resolventSet ℂ T` and `‖resolvent T z‖ ≤ C₀ * exp(c₀ / ‖z‖ ^ (π / (2β)))`. -/
def HasSectorExponentialResolventBound (T : H →L[ℂ] H) (Ω : Set ℂ) (β C₀ c₀ : ℝ) : Prop :=
  ∀ z ∈ Ω, z ∈ resolventSet ℂ T ∧
    ‖resolvent T z‖ ≤ C₀ * Real.exp (c₀ / ‖z‖ ^ (Real.pi / (2 * β)))

/-- Definitional unfolding of `ContinuousLinearMap.HasSectorExponentialResolventBound`. -/
lemma hasSectorExponentialResolventBound_def (T : H →L[ℂ] H) (Ω : Set ℂ) (β C₀ c₀ : ℝ) :
    HasSectorExponentialResolventBound T Ω β C₀ c₀ =
      (∀ z ∈ Ω, z ∈ resolventSet ℂ T ∧
        ‖resolvent T z‖ ≤ C₀ * Real.exp (c₀ / ‖z‖ ^ (Real.pi / (2 * β)))) :=
  rfl

/-- Characterization of `ContinuousLinearMap.HasSectorExponentialResolventBound`. -/
@[simp, grind =]
lemma hasSectorExponentialResolventBound_iff {T : H →L[ℂ] H} {Ω : Set ℂ} {β C₀ c₀ : ℝ} :
    HasSectorExponentialResolventBound T Ω β C₀ c₀ ↔
      ∀ z ∈ Ω, z ∈ resolventSet ℂ T ∧
        ‖resolvent T z‖ ≤ C₀ * Real.exp (c₀ / ‖z‖ ^ (Real.pi / (2 * β))) :=
  Iff.rfl

lemma HasSectorExponentialResolventBound.mem_resolventSet {T : H →L[ℂ] H} {Ω : Set ℂ}
    {β C₀ c₀ : ℝ} (h : HasSectorExponentialResolventBound T Ω β C₀ c₀) {z : ℂ} (hz : z ∈ Ω) :
    z ∈ resolventSet ℂ T :=
  (h z hz).1

lemma HasSectorExponentialResolventBound.subset_resolventSet {T : H →L[ℂ] H} {Ω : Set ℂ}
    {β C₀ c₀ : ℝ} (h : HasSectorExponentialResolventBound T Ω β C₀ c₀) :
    Ω ⊆ resolventSet ℂ T :=
  fun _ hz ↦ h.mem_resolventSet hz

lemma HasSectorExponentialResolventBound.norm_resolvent_le {T : H →L[ℂ] H} {Ω : Set ℂ}
    {β C₀ c₀ : ℝ} (h : HasSectorExponentialResolventBound T Ω β C₀ c₀) {z : ℂ} (hz : z ∈ Ω) :
    ‖resolvent T z‖ ≤ C₀ * Real.exp (c₀ / ‖z‖ ^ (Real.pi / (2 * β))) :=
  (h z hz).2

lemma HasSectorExponentialResolventBound.mono_domain {T : H →L[ℂ] H} {Ω₁ Ω₂ : Set ℂ}
    {β C₀ c₀ : ℝ} (h : HasSectorExponentialResolventBound T Ω₂ β C₀ c₀) (hsub : Ω₁ ⊆ Ω₂) :
    HasSectorExponentialResolventBound T Ω₁ β C₀ c₀ :=
  fun z hz ↦ h z (hsub hz)

lemma HasSectorExponentialResolventBound.mono_const {T : H →L[ℂ] H} {Ω : Set ℂ}
    {β C₀ C₁ c₀ c₁ : ℝ} (h : HasSectorExponentialResolventBound T Ω β C₀ c₀)
    (hC₀ : 0 ≤ C₀) (hC : C₀ ≤ C₁) (hc : c₀ ≤ c₁) :
    HasSectorExponentialResolventBound T Ω β C₁ c₁ := fun z hz ↦
  ⟨h.mem_resolventSet hz,
    (h.norm_resolvent_le hz).trans (mul_le_mul hC
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hc (Real.rpow_nonneg (norm_nonneg z) _)))
      (Real.exp_nonneg _) (hC₀.trans hC))⟩

/-- Polar characterization of `HasSectorExponentialResolventBound` on
`Complex.openCircularSector ζ₀ R β₁` when `‖ζ₀‖ = 1`. -/
theorem hasSectorExponentialResolventBound_openCircularSector_iff {T : H →L[ℂ] H} {ζ₀ : ℂ}
    (hζ₀ : ‖ζ₀‖ = 1) {R β₁ β C₀ c₀ : ℝ} :
    HasSectorExponentialResolventBound T (Complex.openCircularSector ζ₀ R β₁) β C₀ c₀ ↔
      ∀ r ∈ Ioo 0 R, ∀ t ∈ Ioo (-β₁) β₁,
        (r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I) ∈ resolventSet ℂ T ∧
        ‖resolvent T ((r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I))‖ ≤
          C₀ * Real.exp (c₀ / r ^ (Real.pi / (2 * β))) := by
  refine ⟨fun h r hr t ht ↦ ?_, fun h z hz ↦ ?_⟩
  · have hb := h _ (Complex.mul_exp_mem_openCircularSector hζ₀ hr.1 hr.2 (abs_lt.mpr ht))
    rwa [Complex.norm_polar_mul_exp hζ₀ hr.1.le t] at hb
  · obtain ⟨r, hr, t, ht, rfl⟩ := (Complex.mem_openCircularSector_iff_exists_polar hζ₀).mp hz
    rw [Complex.norm_polar_mul_exp hζ₀ hr.1.le t]
    exact h r hr t ht

/-- An operator `T : H →L[ℂ] H` satisfies the complementary sector polynomial resolvent bound of
degree `N` with constant `K` outside the sector of radius `R` and half-angle `β` around `ζ₀` if for
all `r ∈ (0, R)` and `β ≤ |t| ≤ π`, the point `r * ζ₀ * exp(t * I)` belongs to `resolventSet ℂ T`
and `‖resolvent T (r * ζ₀ * exp(t * I))‖ ≤ K / r ^ N`. -/
def HasComplementSectorPolynomialResolventBound (T : H →L[ℂ] H) (ζ₀ : ℂ) (R β K : ℝ)
    (N : ℕ) : Prop :=
  ∀ r ∈ Ioo 0 R, ∀ t : ℝ, β ≤ |t| → |t| ≤ Real.pi →
    (r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I) ∈ resolventSet ℂ T ∧
    ‖resolvent T ((r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I))‖ ≤ K / r ^ N

/-- Definitional unfolding of `ContinuousLinearMap.HasComplementSectorPolynomialResolventBound`. -/
lemma hasComplementSectorPolynomialResolventBound_def (T : H →L[ℂ] H) (ζ₀ : ℂ) (R β K : ℝ)
    (N : ℕ) :
    HasComplementSectorPolynomialResolventBound T ζ₀ R β K N =
      (∀ r ∈ Ioo 0 R, ∀ t : ℝ, β ≤ |t| → |t| ≤ Real.pi →
        (r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I) ∈ resolventSet ℂ T ∧
        ‖resolvent T ((r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I))‖ ≤ K / r ^ N) :=
  rfl

/-- Characterization of `ContinuousLinearMap.HasComplementSectorPolynomialResolventBound`. -/
@[simp, grind =]
lemma hasComplementSectorPolynomialResolventBound_iff {T : H →L[ℂ] H} {ζ₀ : ℂ}
    {R β K : ℝ} {N : ℕ} :
    HasComplementSectorPolynomialResolventBound T ζ₀ R β K N ↔
      ∀ r ∈ Ioo 0 R, ∀ t : ℝ, β ≤ |t| → |t| ≤ Real.pi →
        (r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I) ∈ resolventSet ℂ T ∧
        ‖resolvent T ((r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I))‖ ≤ K / r ^ N :=
  Iff.rfl

lemma HasComplementSectorPolynomialResolventBound.mem_resolventSet {T : H →L[ℂ] H} {ζ₀ : ℂ}
    {R β K : ℝ} {N : ℕ} (h : HasComplementSectorPolynomialResolventBound T ζ₀ R β K N)
    {r : ℝ} (hr : r ∈ Ioo 0 R) {t : ℝ} (ht₁ : β ≤ |t|) (ht₂ : |t| ≤ Real.pi) :
    (r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I) ∈ resolventSet ℂ T :=
  (h r hr t ht₁ ht₂).1

lemma HasComplementSectorPolynomialResolventBound.norm_resolvent_le {T : H →L[ℂ] H} {ζ₀ : ℂ}
    {R β K : ℝ} {N : ℕ} (h : HasComplementSectorPolynomialResolventBound T ζ₀ R β K N)
    {r : ℝ} (hr : r ∈ Ioo 0 R) {t : ℝ} (ht₁ : β ≤ |t|) (ht₂ : |t| ≤ Real.pi) :
    ‖resolvent T ((r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I))‖ ≤ K / r ^ N :=
  (h r hr t ht₁ ht₂).2

lemma HasComplementSectorPolynomialResolventBound.mono_radius {T : H →L[ℂ] H} {ζ₀ : ℂ}
    {R₁ R₂ β K : ℝ} {N : ℕ}
    (h : HasComplementSectorPolynomialResolventBound T ζ₀ R₂ β K N) (hR : R₁ ≤ R₂) :
    HasComplementSectorPolynomialResolventBound T ζ₀ R₁ β K N :=
  fun r hr t ht₁ ht₂ ↦ h r ⟨hr.1, hr.2.trans_le hR⟩ t ht₁ ht₂

lemma HasComplementSectorPolynomialResolventBound.mono_const {T : H →L[ℂ] H} {ζ₀ : ℂ}
    {R β K₁ K₂ : ℝ} {N : ℕ}
    (h : HasComplementSectorPolynomialResolventBound T ζ₀ R β K₁ N) (hK : K₁ ≤ K₂) :
    HasComplementSectorPolynomialResolventBound T ζ₀ R β K₂ N :=
  fun _ hr _ ht₁ ht₂ ↦
    ⟨h.mem_resolventSet hr ht₁ ht₂,
      (h.norm_resolvent_le hr ht₁ ht₂).trans
        (div_le_div_of_nonneg_right hK (pow_nonneg hr.1.le N))⟩

/-- Cartesian argument characterization of `HasComplementSectorPolynomialResolventBound` when
`‖ζ₀‖ = 1`. -/
theorem hasComplementSectorPolynomialResolventBound_iff_forall_arg {T : H →L[ℂ] H} {ζ₀ : ℂ}
    (hζ₀ : ‖ζ₀‖ = 1) {R β K : ℝ} {N : ℕ} :
    HasComplementSectorPolynomialResolventBound T ζ₀ R β K N ↔
      ∀ z : ℂ, z ≠ 0 → ‖z‖ < R → β ≤ |(z / ζ₀).arg| →
        z ∈ resolventSet ℂ T ∧ ‖resolvent T z‖ ≤ K / ‖z‖ ^ N := by
  have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  refine ⟨fun h z hz_ne hz_R hz_arg ↦ ?_, fun h r hr t ht₁ ht₂ ↦ ?_⟩
  · have hz_eq : z = (‖z‖ : ℂ) * ζ₀ * Complex.exp (((z / ζ₀).arg : ℂ) * Complex.I) := by
      have hnd : ‖z / ζ₀‖ = ‖z‖ := by rw [norm_div, hζ₀, div_one]
      calc z = (z / ζ₀) * ζ₀ := (div_mul_cancel₀ z hζ₀_ne).symm
        _ = ((‖z / ζ₀‖ : ℂ) * Complex.exp (((z / ζ₀).arg : ℂ) * Complex.I)) * ζ₀ := by
          rw [Complex.norm_mul_exp_arg_mul_I]
        _ = (‖z‖ : ℂ) * ζ₀ * Complex.exp (((z / ζ₀).arg : ℂ) * Complex.I) := by rw [hnd]; ring
    have h_res := h ‖z‖ ⟨norm_pos_iff.mpr hz_ne, hz_R⟩ (z / ζ₀).arg hz_arg
      (Complex.abs_arg_le_pi _)
    refine ⟨hz_eq ▸ h_res.1, ?_⟩
    conv_lhs => rw [hz_eq]
    exact h_res.2
  · let z : ℂ := (r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I)
    have hzn : ‖z‖ = r := Complex.norm_polar_mul_exp hζ₀ hr.1.le t
    have hbound := h z (norm_ne_zero_iff.mp (hzn.symm ▸ hr.1.ne')) (hzn.symm ▸ hr.2)
      ((Complex.abs_arg_polar_div_eq hζ₀_ne hr.1 ht₂).symm ▸ ht₁)
    rwa [hzn] at hbound

end ResolventBounds

/-! ### 3. Nilpotent and Finite-Dimensional Quasinilpotent Cases -/

section NilpotentAndFiniteDimensional

private lemma nontrivial_clm_of_nontrivial {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [Nontrivial H] : Nontrivial (H →L[ℂ] H) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact ⟨⟨0, 1, fun h ↦ hx (by simpa using (DFunLike.congr_fun h x).symm)⟩⟩

private lemma exists_const_div_pow_le_mul_exp_div_rpow (K : ℝ) {R β c₀ : ℝ} (hR : 0 < R)
    (hβ : 0 < β) (hc₀ : 0 < c₀) (m : ℕ) :
    ∃ C₀ > (0 : ℝ), ∀ r ∈ Ioc 0 R,
      K / r ^ m ≤ C₀ * Real.exp (c₀ / r ^ (Real.pi / (2 * β))) := by
  let γ : ℝ := Real.pi / (2 * β)
  have hγ : 0 < γ := div_pos Real.pi_pos (mul_pos zero_lt_two hβ)
  let p : ℕ := Nat.ceil ((m : ℝ) / γ)
  have hm_le : (m : ℝ) ≤ γ * (p : ℝ) := by
    have hp := (div_le_iff₀ hγ).mp (Nat.le_ceil ((m : ℝ) / γ)); linarith
  have hp_pos : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  let B : ℝ := R ^ (γ * (p : ℝ) - (m : ℝ)) * ((p.factorial : ℝ) / c₀ ^ p)
  let C₀ : ℝ := max (max K 0 * B) 1
  refine ⟨C₀, lt_of_lt_of_le zero_lt_one (le_max_right _ 1), fun r hr ↦ ?_⟩
  have hr_gp : 0 < r ^ (γ * (p : ℝ)) := Real.rpow_pos_of_pos hr.1 _
  have hr_m : 0 < r ^ m := pow_pos hr.1 m
  have hexp := Real.pow_div_factorial_le_exp (c₀ / r ^ γ)
    (div_nonneg hc₀.le (Real.rpow_nonneg hr.1.le γ)) p
  have h_inv_gp : 1 / r ^ (γ * (p : ℝ)) ≤
      ((p.factorial : ℝ) / c₀ ^ p) * Real.exp (c₀ / r ^ γ) := by
    have h_rp : (r ^ γ) ^ p = r ^ (γ * (p : ℝ)) := by
      rw [← Real.rpow_natCast (r ^ γ) p, ← Real.rpow_mul hr.1.le]
    rw [div_pow, h_rp, div_div, div_le_iff₀ (mul_pos hr_gp hp_pos)] at hexp
    rw [div_le_iff₀ hr_gp]
    have h1 := (le_div_iff₀ (pow_pos hc₀ p)).mpr (by linarith :
      1 * c₀ ^ p ≤ (p.factorial : ℝ) * Real.exp (c₀ / r ^ γ) * r ^ (γ * (p : ℝ)))
    linarith [show ((p.factorial : ℝ) * Real.exp (c₀ / r ^ γ) * r ^ (γ * (p : ℝ))) / c₀ ^ p =
      ((p.factorial : ℝ) / c₀ ^ p) * Real.exp (c₀ / r ^ γ) * r ^ (γ * (p : ℝ)) by ring]
  have h_r_ratio : 1 * r ^ (γ * (p : ℝ)) ≤ R ^ (γ * (p : ℝ) - (m : ℝ)) * r ^ m := by
    rw [one_mul]
    calc r ^ (γ * (p : ℝ)) = r ^ (γ * (p : ℝ) - (m : ℝ)) * r ^ m := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hr.1]; ring_nf
      _ ≤ R ^ (γ * (p : ℝ) - (m : ℝ)) * r ^ m :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr.1.le hr.2 (sub_nonneg.mpr hm_le)) hr_m.le
  have h_inv_m : 1 / r ^ m ≤ B * Real.exp (c₀ / r ^ γ) := by
    have h_step : 1 / r ^ m ≤ R ^ (γ * (p : ℝ) - (m : ℝ)) * (1 / r ^ (γ * (p : ℝ))) := by
      rw [div_le_iff₀ hr_m]
      have h1 := (le_div_iff₀ hr_gp).mpr h_r_ratio
      linarith [show R ^ (γ * (p : ℝ) - (m : ℝ)) * r ^ m / r ^ (γ * (p : ℝ)) =
        R ^ (γ * (p : ℝ) - (m : ℝ)) * (1 / r ^ (γ * (p : ℝ))) * r ^ m by ring]
    exact h_step.trans ((mul_le_mul_of_nonneg_left h_inv_gp
      (Real.rpow_nonneg hR.le _)).trans_eq (by dsimp [B]; ring))
  calc K / r ^ m ≤ max K 0 * (1 / r ^ m) := by
        rw [← mul_one_div]
        exact mul_le_mul_of_nonneg_right (le_max_left K 0) (one_div_nonneg.mpr hr_m.le)
    _ ≤ (max K 0 * B) * Real.exp (c₀ / r ^ γ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h_inv_m (le_max_right K 0)
    _ ≤ C₀ * Real.exp (c₀ / r ^ γ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ 1) (Real.exp_nonneg _)

/-- Every nonzero nilpotent continuous linear operator `T` on a complex normed space `H` admits a
proper nonzero closed hyperinvariant subspace (`ker T`). -/
theorem exists_proper_nonzero_closed_hyperinvariant_of_pow_eq_zero
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T : H →L[ℂ] H} (hT_ne : T ≠ 0) (hnil : ∃ m : ℕ, T ^ m = 0) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ S : H →L[ℂ] H, Commute S T → M ∈ Module.End.invtSubmodule S.toLinearMap := by
  classical
  let m₀ : ℕ := Nat.find hnil
  have hm₀_eq : T ^ m₀ = 0 := Nat.find_spec hnil
  have hm₀_ge_two : 2 ≤ m₀ := by
    by_contra hlt
    interval_cases m₀
    · rw [pow_zero] at hm₀_eq
      exact hT_ne (by ext x; simpa using DFunLike.congr_fun hm₀_eq (T x))
    · rw [pow_one] at hm₀_eq
      exact hT_ne hm₀_eq
  have hprev_ne : T ^ (m₀ - 1) ≠ 0 := Nat.find_min hnil (by omega)
  have hex : ∃ u : H, (T ^ (m₀ - 1)) u ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hprev_ne (ContinuousLinearMap.ext hall)
  obtain ⟨u, hu⟩ := hex
  have hTu : T ((T ^ (m₀ - 1)) u) = 0 := by
    have hmul : T * T ^ (m₀ - 1) = T ^ m₀ := by
      conv_rhs => rw [show m₀ = (m₀ - 1) + 1 by omega, pow_succ']
    change (T * T ^ (m₀ - 1)) u = 0
    rw [hmul, hm₀_eq]
    rfl
  let M : Submodule ℂ H := LinearMap.ker T.toLinearMap
  have hM_closed : IsClosed (M : Set H) := by
    have heq : (M : Set H) = T ⁻¹' {0} := by ext x; simp [M]
    rw [heq]
    exact isClosed_singleton.preimage T.continuous
  have hM_ne_bot : M ≠ ⊥ := by
    intro hbot
    have hvM : (T ^ (m₀ - 1)) u ∈ M := hTu
    rw [hbot, Submodule.mem_bot] at hvM
    exact hu hvM
  have hM_ne_top : M ≠ ⊤ := by
    intro htop
    apply hT_ne
    ext x
    have hxM : x ∈ M := by simp [htop]
    simpa [M] using hxM
  refine ⟨M, hM_closed, hM_ne_bot, hM_ne_top, fun S hST ↦ ?_⟩
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  intro x hx
  have hTx : T x = 0 := hx
  change T (S x) = 0
  have hTSx : T (S x) = S (T x) := (DFunLike.congr_fun hST.eq x).symm
  rw [hTSx, hTx, map_zero]

private lemma nilpotent_resolvent_mul_left {A : Type*} [Ring A] [Algebra ℂ A]
    {a : A} {n : ℕ} (ha : a ^ n = 0) {z : ℂ} (hz : z ≠ 0) :
    (algebraMap ℂ A z - a) * (∑ k ∈ Finset.range n, (z ^ (k + 1))⁻¹ • a ^ k) = 1 := by
  have htel : ∀ m : ℕ,
      (algebraMap ℂ A z - a) * (∑ k ∈ Finset.range m, (z ^ (k + 1))⁻¹ • a ^ k) =
        1 - (z ^ m)⁻¹ • a ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Algebra.algebraMap_eq_smul_one, sub_mul,
        smul_mul_smul_comm, one_mul, mul_smul_comm, pow_succ', mul_inv,
        ← mul_assoc, mul_inv_cancel₀ hz, one_mul, ← pow_succ', sub_add_sub_cancel]
  rw [htel n, ha, smul_zero, sub_zero]

private lemma nilpotent_resolvent_mul_right {A : Type*} [Ring A] [Algebra ℂ A]
    {a : A} {n : ℕ} (ha : a ^ n = 0) {z : ℂ} (hz : z ≠ 0) :
    (∑ k ∈ Finset.range n, (z ^ (k + 1))⁻¹ • a ^ k) * (algebraMap ℂ A z - a) = 1 := by
  have htel : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, (z ^ (k + 1))⁻¹ • a ^ k) * (algebraMap ℂ A z - a) =
        1 - (z ^ m)⁻¹ • a ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hzz : (z ^ (m + 1))⁻¹ * z = (z ^ m)⁻¹ := by
        rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hz, mul_one]
      rw [Finset.sum_range_succ, add_mul, ih, Algebra.algebraMap_eq_smul_one, mul_sub,
        smul_mul_smul_comm, mul_one, smul_mul_assoc, hzz, ← pow_succ, sub_add_sub_cancel]
  rw [htel n, ha, smul_zero, sub_zero]

private lemma mem_resolventSet_of_pow_eq_zero' {A : Type*} [Ring A] [Algebra ℂ A]
    {a : A} {n : ℕ} (ha : a ^ n = 0) {z : ℂ} (hz : z ≠ 0) :
    z ∈ resolventSet ℂ a :=
  spectrum.mem_resolventSet_iff.mpr
    ⟨⟨algebraMap ℂ A z - a, ∑ k ∈ Finset.range n, (z ^ (k + 1))⁻¹ • a ^ k,
      nilpotent_resolvent_mul_left ha hz, nilpotent_resolvent_mul_right ha hz⟩, rfl⟩

private lemma resolvent_eq_sum_of_pow_eq_zero' {A : Type*} [Ring A] [Algebra ℂ A]
    {a : A} {n : ℕ} (ha : a ^ n = 0) {z : ℂ} (hz : z ≠ 0) :
    resolvent a z = ∑ k ∈ Finset.range n, (z ^ (k + 1))⁻¹ • a ^ k :=
  Ring.inverse_unit ⟨algebraMap ℂ A z - a, ∑ k ∈ Finset.range n, (z ^ (k + 1))⁻¹ • a ^ k,
    nilpotent_resolvent_mul_left ha hz, nilpotent_resolvent_mul_right ha hz⟩

private lemma spectrum_eq_singleton_zero_of_pow_eq_zero' {A : Type*} [Ring A] [Algebra ℂ A]
    [Nontrivial A] {a : A} {n : ℕ} (ha : a ^ n = 0) :
    spectrum ℂ a = {0} := by
  ext z
  rw [mem_singleton_iff]
  constructor
  · intro hz
    by_contra hne
    exact hz (mem_resolventSet_of_pow_eq_zero' ha hne)
  · rintro rfl h0
    obtain ⟨u, hu⟩ := spectrum.mem_resolventSet_iff.mp h0
    simp only [map_zero, zero_sub] at hu
    have hu_pow : ((u ^ n : Aˣ) : A) = 0 := by
      have h1 : (u : A) ^ n = (-a) ^ n := by rw [hu]
      rw [Units.val_pow_eq_pow_val, h1, neg_pow, ha, mul_zero]
    exact one_ne_zero (by
      calc (1 : A) = ((u ^ n : Aˣ) : A) * ((u ^ n)⁻¹ : Aˣ) := (Units.mul_inv _).symm
        _ = 0 := by rw [hu_pow, zero_mul])

private lemma norm_resolvent_le_of_pow_eq_zero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {T : H →L[ℂ] H} {m : ℕ} (hTm : T ^ m = 0)
    {R : ℝ} {z : ℂ} (hz : z ≠ 0) (hzR : ‖z‖ ≤ R) :
    ‖resolvent T z‖ ≤ (1 + ∑ k ∈ Finset.range m, R ^ (m - 1 - k) * ‖T ^ k‖) / ‖z‖ ^ m := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hzm_pos : 0 < ‖z‖ ^ m := pow_pos hz_pos m
  rw [resolvent_eq_sum_of_pow_eq_zero' hTm hz]
  calc
    ‖∑ k ∈ Finset.range m, (z ^ (k + 1))⁻¹ • T ^ k‖
      ≤ ∑ k ∈ Finset.range m, ‖(z ^ (k + 1))⁻¹ • T ^ k‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range m, (‖z‖ ^ (k + 1))⁻¹ * ‖T ^ k‖ :=
      Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, norm_inv, norm_pow]
    _ ≤ ∑ k ∈ Finset.range m, (R ^ (m - 1 - k) / ‖z‖ ^ m) * ‖T ^ k‖ := by
      refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hk_lt : k < m := Finset.mem_range.mp hk
      have hsplit : ‖z‖ ^ m = ‖z‖ ^ (m - 1 - k) * ‖z‖ ^ (k + 1) := by
        rw [← pow_add, show m - 1 - k + (k + 1) = m by omega]
      rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hz_pos (k + 1)) hzm_pos, one_mul, hsplit]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz_pos.le hzR _) (pow_nonneg hz_pos.le _)
    _ = (∑ k ∈ Finset.range m, R ^ (m - 1 - k) * ‖T ^ k‖) / ‖z‖ ^ m := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ (1 + ∑ k ∈ Finset.range m, R ^ (m - 1 - k) * ‖T ^ k‖) / ‖z‖ ^ m :=
      div_le_div_of_nonneg_right (by linarith) hzm_pos.le

/-- Any nilpotent operator `T ^ m = 0` on a complex normed space satisfies the complementary sector
polynomial resolvent bound of degree `m` for every unit direction `ζ₀`, `R > 0`, and `β ∈ ℝ`. -/
theorem hasComplementSectorPolynomialResolventBound_of_pow_eq_zero
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T : H →L[ℂ] H} {m : ℕ} (hTm : T ^ m = 0)
    {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) {R : ℝ} (hR : 0 < R) (β : ℝ) :
    ∃ K > (0 : ℝ), HasComplementSectorPolynomialResolventBound T ζ₀ R β K m := by
  let K : ℝ := 1 + ∑ k ∈ Finset.range m, R ^ (m - 1 - k) * ‖T ^ k‖
  have hK : 0 < K := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range m, R ^ (m - 1 - k) * ‖T ^ k‖ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hR.le _) (norm_nonneg _)
    dsimp [K]; linarith
  refine ⟨K, hK, fun r hr t _ _ ↦ ?_⟩
  have hzn := Complex.norm_polar_mul_exp hζ₀ hr.1.le t
  have hzne : (r : ℂ) * ζ₀ * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 :=
    norm_ne_zero_iff.mp (hzn.symm ▸ hr.1.ne')
  exact ⟨mem_resolventSet_of_pow_eq_zero' hTm hzne,
    (norm_resolvent_le_of_pow_eq_zero hTm hzne (hzn.symm ▸ hr.2.le)).trans_eq (by rw [hzn])⟩

/-- Any nilpotent operator `T ^ m = 0` on a complex normed space satisfies the sectorial
exponential resolvent bound on `Complex.openCircularSector ζ₀ R β` for every `R > 0`, `β > 0`, and
`c₀ > 0`. -/
theorem hasSectorExponentialResolventBound_of_pow_eq_zero
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T : H →L[ℂ] H} {m : ℕ} (hTm : T ^ m = 0)
    (ζ₀ : ℂ) {R β c₀ : ℝ} (hR : 0 < R) (hβ : 0 < β) (hc₀ : 0 < c₀) :
    ∃ C₀ > (0 : ℝ),
      HasSectorExponentialResolventBound T (Complex.openCircularSector ζ₀ R β) β C₀ c₀ := by
  let K : ℝ := 1 + ∑ k ∈ Finset.range m, R ^ (m - 1 - k) * ‖T ^ k‖
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_const_div_pow_le_mul_exp_div_rpow K hR hβ hc₀ m
  refine ⟨C₀, hC₀_pos, fun z hz ↦ ?_⟩
  rw [Complex.mem_openCircularSector_iff] at hz
  exact ⟨mem_resolventSet_of_pow_eq_zero' hTm hz.1,
    (norm_resolvent_le_of_pow_eq_zero hTm hz.1 hz.2.1.le).trans
      (hC₀ ‖z‖ ⟨norm_pos_iff.mpr hz.1, hz.2.1.le⟩)⟩

/-- Concrete witness under standard Lean axioms on `ℂ × ℂ`: the two-dimensional nilpotent shift
`(z₁, z₂) ↦ (z₂, 0)` is nonzero, satisfies `T ^ 2 = 0` and `spectrum ℂ T = {0}`, satisfies both
Solomjak resolvent bounds with `ζ₀ = 1`, `R = 1`, `β = π / 2`, `C₀ = c₀ = K = 2`, and `N = 2`, and
admits a proper nonzero closed hyperinvariant subspace. -/
theorem solomjak_nilpotent_prod_witness :
    ∃ T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ),
      T ≠ 0 ∧ T ^ 2 = 0 ∧ spectrum ℂ T = {0} ∧
      HasSectorExponentialResolventBound T
        (Complex.openCircularSector 1 1 (Real.pi / 2)) (Real.pi / 2) 2 2 ∧
      HasComplementSectorPolynomialResolventBound T 1 1 (Real.pi / 2) 2 2 ∧
      ∃ M : Submodule ℂ (ℂ × ℂ), IsClosed (M : Set (ℂ × ℂ)) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ S : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ), Commute S T →
          M ∈ Module.End.invtSubmodule S.toLinearMap := by
  let T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    simpa [T] using congrArg Prod.fst (DFunLike.congr_fun h0 (0, 1))
  have hT_sq : T ^ 2 = 0 := ContinuousLinearMap.ext fun p ↦ by simp [T, sq]
  have hT_norm : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
    rw [one_mul]
    change max ‖p.2‖ ‖(0 : ℂ)‖ ≤ max ‖p.1‖ ‖p.2‖
    rw [norm_zero, max_eq_left (norm_nonneg p.2)]
    exact le_max_right ‖p.1‖ ‖p.2‖
  have hnt : Nontrivial ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := nontrivial_clm_of_nontrivial
  have hspec : spectrum ℂ T = {0} := spectrum_eq_singleton_zero_of_pow_eq_zero' hT_sq
  have hres_bound : ∀ {z : ℂ}, z ≠ 0 → ‖z‖ ≤ 1 → ‖resolvent T z‖ ≤ 2 / ‖z‖ ^ 2 := by
    intro z hz hz1
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hinv_le : 1 / ‖z‖ ≤ 1 / ‖z‖ ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hz_pos 2) (by nlinarith)
    have hres_eq : resolvent T z =
        z⁻¹ • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) + (z ^ 2)⁻¹ • T := by
      rw [resolvent_eq_sum_of_pow_eq_zero' hT_sq hz, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp [pow_one]
    rw [hres_eq]
    calc
      ‖z⁻¹ • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) + (z ^ 2)⁻¹ • T‖
        ≤ ‖z⁻¹ • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))‖ + ‖(z ^ 2)⁻¹ • T‖ := norm_add_le _ _
      _ = ‖z‖⁻¹ * ‖(1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))‖ + (‖z‖ ^ 2)⁻¹ * ‖T‖ := by
          rw [norm_smul, norm_smul, norm_inv, norm_inv, norm_pow]
      _ ≤ ‖z‖⁻¹ * 1 + (‖z‖ ^ 2)⁻¹ * 1 := by
          gcongr
          exact ContinuousLinearMap.norm_id_le
      _ = 1 / ‖z‖ + 1 / ‖z‖ ^ 2 := by rw [mul_one, mul_one, inv_eq_one_div, inv_eq_one_div]
      _ ≤ 1 / ‖z‖ ^ 2 + 1 / ‖z‖ ^ 2 := by gcongr
      _ = 2 / ‖z‖ ^ 2 := by ring
  have hcomp : HasComplementSectorPolynomialResolventBound T 1 1 (Real.pi / 2) 2 2 := by
    intro r hr t _ _
    have hzn := Complex.norm_polar_mul_exp norm_one hr.1.le t
    have hzne : (r : ℂ) * 1 * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 :=
      norm_ne_zero_iff.mp (hzn.symm ▸ hr.1.ne')
    exact ⟨mem_resolventSet_of_pow_eq_zero' hT_sq hzne,
      (hres_bound hzne (hzn.symm ▸ hr.2.le)).trans_eq (by rw [hzn])⟩
  have hsec : HasSectorExponentialResolventBound T
      (Complex.openCircularSector 1 1 (Real.pi / 2)) (Real.pi / 2) 2 2 := by
    intro z hz
    rw [Complex.mem_openCircularSector_iff] at hz
    refine ⟨mem_resolventSet_of_pow_eq_zero' hT_sq hz.1, ?_⟩
    have hexp_eq : Real.pi / (2 * (Real.pi / 2)) = 1 := by
      rw [mul_div_cancel₀ _ two_ne_zero, div_self Real.pi_ne_zero]
    rw [hexp_eq, Real.rpow_one]
    have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
    have hx : 1 / ‖z‖ ≤ Real.exp (1 / ‖z‖) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (1 / ‖z‖))
    have hsq : (1 / ‖z‖) ^ 2 ≤ Real.exp (2 / ‖z‖) := by
      calc (1 / ‖z‖) ^ 2 = (1 / ‖z‖) * (1 / ‖z‖) := sq _
        _ ≤ Real.exp (1 / ‖z‖) * Real.exp (1 / ‖z‖) :=
            mul_le_mul hx hx (one_div_nonneg.mpr hr_pos.le) (Real.exp_nonneg _)
        _ = Real.exp (2 / ‖z‖) := by rw [← Real.exp_add]; congr 1; ring
    calc ‖resolvent T z‖ ≤ 2 / ‖z‖ ^ 2 := hres_bound hz.1 hz.2.1.le
      _ = 2 * (1 / ‖z‖) ^ 2 := by ring
      _ ≤ 2 * Real.exp (2 / ‖z‖) := mul_le_mul_of_nonneg_left hsq zero_le_two
  exact ⟨T, hT_ne, hT_sq, hspec, hsec, hcomp,
    exists_proper_nonzero_closed_hyperinvariant_of_pow_eq_zero hT_ne ⟨2, hT_sq⟩⟩

private lemma pow_eq_zero_of_forall_hasEigenvalue_eq_zero :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n → ∀ L : Module.End ℂ V,
      (∀ μ : ℂ, L.HasEigenvalue μ → μ = 0) → L ^ n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hdim L heig
    rcases eq_or_ne n 0 with rfl | hn_ne
    · have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      ext x
      exact Subsingleton.elim _ _
    · have hn_pos : 0 < Module.finrank ℂ V := by omega
      have : Nontrivial V := Module.nontrivial_of_finrank_pos hn_pos
      obtain ⟨μ, hμ⟩ := L.exists_eigenvalue
      have hμ0 : μ = 0 := heig μ hμ
      subst hμ0
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      let K : Submodule ℂ V := LinearMap.ker L
      have hvK : v ∈ K := by simpa [K] using hv.apply_eq_smul
      have : Nontrivial K := ⟨⟨⟨v, hvK⟩, 0, fun h ↦ hv.2 (congrArg Subtype.val h)⟩⟩
      have hK_pos : 0 < Module.finrank ℂ K := Module.finrank_pos
      have hquot_add : Module.finrank ℂ (V ⧸ K) + Module.finrank ℂ K = n :=
        (Submodule.finrank_quotient_add_finrank K).trans hdim
      let m : ℕ := Module.finrank ℂ (V ⧸ K)
      have hm_lt : m < n := by omega
      have hLK : K ≤ K.comap L := fun x hx ↦ by
        change L (L x) = 0
        have hx0 : L x = 0 := hx
        rw [hx0, map_zero]
      let Lbar : Module.End ℂ (V ⧸ K) := Submodule.mapQ K K L hLK
      have hLbar_mkQ : ∀ x : V, Lbar (K.mkQ x) = K.mkQ (L x) := fun _ ↦ rfl
      have hLbar_pow : ∀ k : ℕ, ∀ x : V, (Lbar ^ k) (K.mkQ x) = K.mkQ ((L ^ k) x) := by
        intro k
        induction k with
        | zero => intro x; rfl
        | succ k ihk =>
          intro x
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ihk x, hLbar_mkQ]
      have hLbar_eig : ∀ μ : ℂ, Lbar.HasEigenvalue μ → μ = 0 := by
        intro μ hμbar
        by_contra hμ_ne
        obtain ⟨w, hw⟩ := hμbar.exists_hasEigenvector
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective K w
        have hLx_ne : L x ≠ 0 := by
          intro hLx0
          have hx_ker : x ∈ LinearMap.ker K.mkQ := by
            rw [Submodule.ker_mkQ]
            exact hLx0
          exact hw.2 hx_ker
        have hdiff_ker : L x - μ • x ∈ LinearMap.ker K.mkQ := by
          change K.mkQ (L x - μ • x) = 0
          rw [map_sub, map_smul, ← hLbar_mkQ, hw.apply_eq_smul, sub_self]
        have hdiff_mem : L x - μ • x ∈ K := by
          rwa [Submodule.ker_mkQ] at hdiff_ker
        have hLLx : L (L x) = μ • L x := by
          have h0 : L (L x - μ • x) = 0 := hdiff_mem
          rw [map_sub, map_smul] at h0
          exact sub_eq_zero.mp h0
        have heig_μ : L.HasEigenvalue μ :=
          Module.End.hasEigenvalue_of_hasEigenvector
            ⟨(Module.End.mem_eigenspace_iff.mpr hLLx), hLx_ne⟩
        exact hμ_ne (heig μ heig_μ)
      have hLbar_zero : Lbar ^ m = 0 := ih m hm_lt rfl Lbar hLbar_eig
      have hLm1 : L ^ (m + 1) = 0 := by
        ext x
        have hmk0 : (L ^ m) x ∈ LinearMap.ker K.mkQ := by
          change K.mkQ ((L ^ m) x) = 0
          rw [← hLbar_pow m x, hLbar_zero, LinearMap.zero_apply]
        have hmemK : (L ^ m) x ∈ K := by rwa [Submodule.ker_mkQ] at hmk0
        rw [pow_succ', mul_apply_eq_comp, LinearMap.zero_apply]
        exact hmemK
      have hsplit : n = (n - (m + 1)) + (m + 1) := by omega
      rw [hsplit, pow_add, hLm1, mul_zero]

/-- On a finite-dimensional complex normed space `H`, every continuous linear operator `T` with
`spectrum ℂ T = {0}` is nilpotent of index at most `Module.finrank ℂ H`:
`T ^ Module.finrank ℂ H = 0`. -/
theorem pow_finrank_eq_zero_of_spectrum_eq_singleton_zero
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    {T : H →L[ℂ] H} (hT_spec : spectrum ℂ T = {0}) :
    T ^ Module.finrank ℂ H = 0 := by
  let L : Module.End ℂ H := T.toLinearMap
  have heig : ∀ μ : ℂ, L.HasEigenvalue μ → μ = 0 := by
    intro μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hmem : μ ∈ spectrum ℂ T := by
      by_contra hres
      obtain ⟨u, hu⟩ := spectrum.mem_resolventSet_iff.mp (Set.notMem_compl_iff.mp hres)
      have hsub_zero : (algebraMap ℂ (H →L[ℂ] H) μ - T) v = 0 := by
        have hTv : T v = μ • v := hv.apply_eq_smul
        simp [Algebra.algebraMap_eq_smul_one, hTv]
      have hv0 : v = 0 := by
        calc v = ((↑u⁻¹ : H →L[ℂ] H) * (u : H →L[ℂ] H)) v := by simp
          _ = (↑u⁻¹ : H →L[ℂ] H) ((algebraMap ℂ (H →L[ℂ] H) μ - T) v) := by rw [hu]; rfl
          _ = 0 := by rw [hsub_zero, map_zero]
      exact hv.2 hv0
    rwa [hT_spec, mem_singleton_iff] at hmem
  have hlin_zero : L ^ Module.finrank ℂ H = 0 :=
    pow_eq_zero_of_forall_hasEigenvalue_eq_zero (Module.finrank ℂ H) rfl L heig
  have hcoe_pow : ∀ k : ℕ, (T ^ k).toLinearMap = L ^ k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, pow_succ]
      ext x
      exact DFunLike.congr_fun ih (T x)
  ext x
  exact DFunLike.congr_fun ((hcoe_pow _).trans hlin_zero) x

/-- On any finite-dimensional complex normed space `H`, every nonzero continuous linear operator
`T` with `spectrum ℂ T = {0}` admits a proper nonzero closed hyperinvariant subspace. -/
theorem exists_proper_nonzero_closed_hyperinvariant_of_finiteDimensional_quasinilpotent
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    {T : H →L[ℂ] H} (hT_ne : T ≠ 0) (hT_spec : spectrum ℂ T = {0}) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ S : H →L[ℂ] H, Commute S T → M ∈ Module.End.invtSubmodule S.toLinearMap :=
  exists_proper_nonzero_closed_hyperinvariant_of_pow_eq_zero hT_ne
    ⟨Module.finrank ℂ H, pow_finrank_eq_zero_of_spectrum_eq_singleton_zero hT_spec⟩

end NilpotentAndFiniteDimensional

/-! ### 4. Hahn–Banach Sharpness Obstructions for Scalar Operators -/

section HahnBanachSharpness

/-- By Hahn–Banach, no scalar multiple `μ • id` on any complex normed space `H` admits a proper
nonzero hyperinvariant subspace. -/
theorem not_exists_proper_nonzero_hyperinvariant_smul_id
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (μ : ℂ) :
    ¬ ∃ M : Submodule ℂ H, M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ S : H →L[ℂ] H, Commute S (μ • ContinuousLinearMap.id ℂ H) →
        M ∈ Module.End.invtSubmodule S.toLinearMap := by
  rintro ⟨M, hbot, htop, hhyper⟩
  obtain ⟨x, hxM, hx_ne⟩ := M.ne_bot_iff.mp hbot
  obtain ⟨f, -, hfx⟩ := exists_dual_vector ℂ x (norm_ne_zero_iff.mpr hx_ne)
  have hx_norm_ne : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx_ne)
  let g : H →L[ℂ] ℂ := (‖x‖ : ℂ)⁻¹ • f
  have hgx : g x = 1 := by simp [g, hfx, inv_mul_cancel₀ hx_norm_ne]
  apply htop
  rw [Submodule.eq_top_iff']
  intro y
  let S : H →L[ℂ] H := g.smulRight y
  have hcomm : Commute S (μ • ContinuousLinearMap.id ℂ H) := by
    change S * (μ • (1 : H →L[ℂ] H)) = (μ • (1 : H →L[ℂ] H)) * S
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hSM := hhyper S hcomm
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at hSM
  simpa [S, smulRight_apply, hgx] using hSM x hxM

private lemma norm_resolvent_zero_le_inv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {z : ℂ} (hz : z ≠ 0) :
    ‖resolvent (0 : H →L[ℂ] H) z‖ ≤ 1 / ‖z‖ := by
  rw [resolvent_eq_sum_of_pow_eq_zero' (n := 1) (pow_one (0 : H →L[ℂ] H)) hz,
    Finset.sum_range_one, pow_zero, zero_add, pow_one, norm_smul, norm_inv, inv_eq_one_div]
  exact mul_le_of_le_one_right (one_div_nonneg.mpr (norm_nonneg z)) ContinuousLinearMap.norm_id_le

private lemma hasSectorExponentialResolventBound_zero_half_pi
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (ζ₀ : ℂ) :
    HasSectorExponentialResolventBound (0 : H →L[ℂ] H)
      (Complex.openCircularSector ζ₀ 1 (Real.pi / 2)) (Real.pi / 2) 1 1 := by
  intro z hz
  rw [Complex.mem_openCircularSector_iff] at hz
  refine ⟨mem_resolventSet_of_pow_eq_zero' (n := 1) (pow_one _) hz.1, ?_⟩
  have hexp_eq : Real.pi / (2 * (Real.pi / 2)) = 1 := by
    rw [mul_div_cancel₀ _ two_ne_zero, div_self Real.pi_ne_zero]
  rw [hexp_eq, Real.rpow_one, one_mul]
  exact (norm_resolvent_zero_le_inv hz.1).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (1 / ‖z‖)))

/-- **Sharpness of `T ≠ 0` in Solomjak's Theorem**: on every nontrivial complex normed space `H`,
the zero operator `0 : H →L[ℂ] H` satisfies `spectrum ℂ 0 = {0}`, the sectorial exponential
resolvent bound on `Complex.openCircularSector 1 1 (π / 2)` with `C₀ = c₀ = 1`, and the
complementary polynomial resolvent bound with `ζ₀ = 1`, `R = 1`, `β = π / 2`, `K = 1`, and
`N = 1`, yet admits no proper nonzero closed hyperinvariant subspace. -/
theorem solomjak_bounds_zero_and_not_exists_hyperinvariant
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H] :
    spectrum ℂ (0 : H →L[ℂ] H) = {0} ∧
    HasSectorExponentialResolventBound (0 : H →L[ℂ] H)
      (Complex.openCircularSector 1 1 (Real.pi / 2)) (Real.pi / 2) 1 1 ∧
    HasComplementSectorPolynomialResolventBound (0 : H →L[ℂ] H) 1 1 (Real.pi / 2) 1 1 ∧
    ¬ ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ S : H →L[ℂ] H, Commute S (0 : H →L[ℂ] H) → M ∈ Module.End.invtSubmodule S.toLinearMap := by
  have hnt : Nontrivial (H →L[ℂ] H) := nontrivial_clm_of_nontrivial
  refine ⟨spectrum_eq_singleton_zero_of_pow_eq_zero' (n := 1) (pow_one _),
    hasSectorExponentialResolventBound_zero_half_pi 1, ?_, ?_⟩
  · intro r hr t _ _
    have hzn := Complex.norm_polar_mul_exp norm_one hr.1.le t
    have hzne : (r : ℂ) * 1 * Complex.exp ((t : ℂ) * Complex.I) ≠ 0 :=
      norm_ne_zero_iff.mp (hzn.symm ▸ hr.1.ne')
    exact ⟨mem_resolventSet_of_pow_eq_zero' (n := 1) (pow_one _) hzne,
      (norm_resolvent_zero_le_inv hzne).trans_eq (by rw [hzn, pow_one])⟩
  · rintro ⟨M, -, hbot, htop, hhyper⟩
    refine not_exists_proper_nonzero_hyperinvariant_smul_id (H := H) 0 ⟨M, hbot, htop, ?_⟩
    simpa only [zero_smul] using hhyper

end HahnBanachSharpness

/-! ### 5. Solomjak's Sectorial Hyperinvariant Subspace Theorem -/

section SolomjakTheorem

private lemma resolvent_inv_smul_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) {c : ℂ} (hc : c ≠ 0) (w : ℂ) :
    resolvent (c⁻¹ • T) w = c • resolvent T (c * w) := by
  change Ring.inverse (algebraMap ℂ (H →L[ℂ] H) w - c⁻¹ • T) =
    c • Ring.inverse (algebraMap ℂ (H →L[ℂ] H) (c * w) - T)
  have hfac : algebraMap ℂ (H →L[ℂ] H) w - c⁻¹ • T =
      c⁻¹ • (algebraMap ℂ (H →L[ℂ] H) (c * w) - T) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul,
      inv_mul_cancel_left₀ hc]
  rw [hfac]
  by_cases hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) (c * w) - T)
  · obtain ⟨u, hu_eq⟩ := hu
    let v : (H →L[ℂ] H)ˣ :=
      ⟨c⁻¹ • (u : H →L[ℂ] H), c • (↑u⁻¹ : H →L[ℂ] H),
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, Units.mul_inv],
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Units.inv_mul]⟩
    have hv_eq : (v : H →L[ℂ] H) = c⁻¹ • (algebraMap ℂ (H →L[ℂ] H) (c * w) - T) := by
      simp [v, hu_eq]
    rw [← hv_eq, ← hu_eq, Ring.inverse_unit, Ring.inverse_unit]
    rfl
  · have hnu : ¬ IsUnit (c⁻¹ • (algebraMap ℂ (H →L[ℂ] H) (c * w) - T)) := by
      intro ⟨v, hv⟩
      apply hu
      refine ⟨⟨c • (v : H →L[ℂ] H), c⁻¹ • (↑v⁻¹ : H →L[ℂ] H),
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Units.mul_inv],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, Units.inv_mul]⟩, ?_⟩
      change c • (v : H →L[ℂ] H) = algebraMap ℂ (H →L[ℂ] H) (c * w) - T
      rw [hv, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [Ring.inverse_non_unit _ hnu, Ring.inverse_non_unit _ hu, smul_zero]

private lemma mem_resolventSet_inv_smul_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) {c : ℂ} (hc : c ≠ 0) (w : ℂ) :
    w ∈ resolventSet ℂ (c⁻¹ • T) ↔ c * w ∈ resolventSet ℂ T := by
  simp only [spectrum.mem_resolventSet_iff]
  have hfac : algebraMap ℂ (H →L[ℂ] H) w - c⁻¹ • T =
      c⁻¹ • (algebraMap ℂ (H →L[ℂ] H) (c * w) - T) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul,
      inv_mul_cancel_left₀ hc]
  rw [hfac]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨⟨c • (v : H →L[ℂ] H), c⁻¹ • (↑v⁻¹ : H →L[ℂ] H),
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Units.mul_inv],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, Units.inv_mul]⟩, ?_⟩
    change c • (v : H →L[ℂ] H) = algebraMap ℂ (H →L[ℂ] H) (c * w) - T
    rw [hv, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rintro ⟨u, hu⟩
    refine ⟨⟨c⁻¹ • (u : H →L[ℂ] H), c • (↑u⁻¹ : H →L[ℂ] H),
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, Units.mul_inv],
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Units.inv_mul]⟩, ?_⟩
    change c⁻¹ • (u : H →L[ℂ] H) = c⁻¹ • (algebraMap ℂ (H →L[ℂ] H) (c * w) - T)
    rw [hu]

/-- **Solomjak's Sectorial Hyperinvariant Subspace Theorem** (Solomjak 1983, *J. Operator Theory*
**9**, 341–370, Theorem A; Atzmon 1980, *Acta Math.* **144**, 27–63, Theorem 2 for `β = π`): let
`T : H →L[ℂ] H` be a nonzero quasinilpotent (`spectrum ℂ T = {0}`) continuous linear operator on a
nontrivial complex Banach space `H`. If `‖ζ₀‖ = 1`, `0 < R`, `0 < β ≤ π`, `0 < C₀`, `0 < c₀`, and
`0 < K`, and `T` satisfies both the sectorial exponential resolvent bound of critical order
`π / (2β)` on `Complex.openCircularSector ζ₀ R β` and a complementary polynomial resolvent bound of
degree `N`, then `T` admits a proper nonzero closed hyperinvariant subspace. -/
theorem solomjak_exists_hyperinvariantSubspace
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT_ne : T ≠ 0) (hT_spec : spectrum ℂ T = {0})
    {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) {R β C₀ c₀ K : ℝ} {N : ℕ}
    (hR : 0 < R) (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi)
    (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hK : 0 < K)
    (h_sec : HasSectorExponentialResolventBound T (Complex.openCircularSector ζ₀ R β) β C₀ c₀)
    (h_comp : HasComplementSectorPolynomialResolventBound T ζ₀ R β K N) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ S : H →L[ℂ] H, Commute S T → M ∈ Module.End.invtSubmodule S.toLinearMap := by
  let c : ℂ := (R : ℂ) * ζ₀
  have hc_norm : ‖c‖ = R := by
    simp [c, Complex.norm_real, Real.norm_of_nonneg hR.le, hζ₀]
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (hc_norm.symm ▸ hR.ne')
  let T₁ : H →L[ℂ] H := c⁻¹ • T
  have hT₁_ne : T₁ ≠ 0 := by
    intro h0
    apply hT_ne
    calc T = c • (c⁻¹ • T) := by rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
      _ = 0 := by rw [show c⁻¹ • T = 0 from h0, smul_zero]
  have hT₁_spec : spectrum ℂ T₁ = {0} := by
    ext w
    change w ∉ resolventSet ℂ (c⁻¹ • T) ↔ w = 0
    rw [mem_resolventSet_inv_smul_iff T hc_ne w]
    change c * w ∈ spectrum ℂ T ↔ w = 0
    rw [hT_spec, mem_singleton_iff, mul_eq_zero, or_iff_right hc_ne]
  have h_sec_polar := (hasSectorExponentialResolventBound_openCircularSector_iff hζ₀).mp h_sec
  let ρ : ℝ := Real.pi / (2 * β)
  have hRρ_pos : 0 < R ^ ρ := Real.rpow_pos_of_pos hR ρ
  have h_sec₁ : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ θ ∈ Set.Ioo (-β) β,
      ‖resolvent T₁ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
        (R * C₀) * Real.exp ((c₀ / R ^ ρ) / r ^ ρ) := by
    intro r hr θ hθ
    rw [resolvent_inv_smul_eq T hc_ne, norm_smul, hc_norm]
    have hcw : c * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (((R * r : ℝ) : ℂ) * ζ₀ * Complex.exp ((θ : ℂ) * Complex.I)) := by
      dsimp [c]; push_cast; ring
    rw [hcw]
    have hRr : R * r ∈ Set.Ioo 0 R := ⟨mul_pos hR hr.1, mul_lt_of_lt_one_right hR hr.2⟩
    have hb := (h_sec_polar (R * r) hRr θ hθ).2
    have hrpow : (R * r) ^ ρ = R ^ ρ * r ^ ρ := Real.mul_rpow hR.le hr.1.le
    calc R * ‖resolvent T (((R * r : ℝ) : ℂ) * ζ₀ * Complex.exp ((θ : ℂ) * Complex.I))‖
        ≤ R * (C₀ * Real.exp (c₀ / (R * r) ^ ρ)) := mul_le_mul_of_nonneg_left hb hR.le
      _ = (R * C₀) * Real.exp ((c₀ / R ^ ρ) / r ^ ρ) := by
          rw [hrpow, div_div, mul_assoc]
  have h_comp₁ : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ, β ≤ |θ| → |θ| ≤ Real.pi →
      ‖resolvent T₁ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ (R * K / R ^ N) / r ^ N := by
    intro r hr θ hθ₁ hθ₂
    rw [resolvent_inv_smul_eq T hc_ne, norm_smul, hc_norm]
    have hcw : c * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (((R * r : ℝ) : ℂ) * ζ₀ * Complex.exp ((θ : ℂ) * Complex.I)) := by
      dsimp [c]; push_cast; ring
    rw [hcw]
    have hRr : R * r ∈ Set.Ioo 0 R := ⟨mul_pos hR hr.1, mul_lt_of_lt_one_right hR hr.2⟩
    have hb := (h_comp (R * r) hRr θ hθ₁ hθ₂).2
    calc R * ‖resolvent T (((R * r : ℝ) : ℂ) * ζ₀ * Complex.exp ((θ : ℂ) * Complex.I))‖
        ≤ R * (K / (R * r) ^ N) := mul_le_mul_of_nonneg_left hb hR.le
      _ = (R * K / R ^ N) / r ^ N := by rw [mul_pow]; ring
  obtain ⟨M, hclosed, hbot, htop, hhyper⟩ :=
    PaperLib.ContinuousLinearMap.exists_hyperinvariantSubspace_of_unit_sector_resolvent_bounds
      hT₁_ne hT₁_spec hβ_pos hβ_le (mul_pos hR hC₀) (div_pos hc₀ hRρ_pos)
      (div_pos (mul_pos hR hK) (pow_pos hR N)) h_sec₁ h_comp₁
  refine ⟨M, hclosed, hbot, htop, fun S hST ↦ hhyper S ?_⟩
  change S * (c⁻¹ • T) = (c⁻¹ • T) * S
  rw [mul_smul_comm, smul_mul_assoc, hST.eq]

/-- Invariant subspace consequence of `solomjak_exists_hyperinvariantSubspace`. -/
theorem solomjak_exists_invariantSubspace
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT_ne : T ≠ 0) (hT_spec : spectrum ℂ T = {0})
    {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) {R β C₀ c₀ K : ℝ} {N : ℕ}
    (hR : 0 < R) (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi)
    (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hK : 0 < K)
    (h_sec : HasSectorExponentialResolventBound T (Complex.openCircularSector ζ₀ R β) β C₀ c₀)
    (h_comp : HasComplementSectorPolynomialResolventBound T ζ₀ R β K N) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      M ∈ Module.End.invtSubmodule T.toLinearMap := by
  obtain ⟨M, hclosed, hbot, htop, hhyper⟩ :=
    solomjak_exists_hyperinvariantSubspace hT_ne hT_spec hζ₀ hR hβ_pos hβ_le hC₀ hc₀ hK h_sec h_comp
  exact ⟨M, hclosed, hbot, htop, hhyper T (Commute.refl T)⟩

end SolomjakTheorem

/-! ### 6. Scalar Shifts and Power-Bounded Operators with Singleton Spectrum -/

section ShiftsAndPowerBounded

section ScalarShift

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Shifting an operator by `- μ • id` translates the resolvent argument by `+ μ`. -/
lemma resolvent_sub_smul_id_eq (T : H →L[ℂ] H) (μ w : ℂ) :
    resolvent (T - μ • ContinuousLinearMap.id ℂ H) w = resolvent T (w + μ) := by
  change Ring.inverse (algebraMap ℂ (H →L[ℂ] H) w - (T - μ • (1 : H →L[ℂ] H))) =
    Ring.inverse (algebraMap ℂ (H →L[ℂ] H) (w + μ) - T)
  rw [map_add, Algebra.algebraMap_eq_smul_one μ, sub_sub_eq_add_sub]

/-- Shifting an operator by `- μ • id` translates `resolventSet` membership by `+ μ`. -/
lemma mem_resolventSet_sub_smul_id_iff (T : H →L[ℂ] H) (μ w : ℂ) :
    w ∈ resolventSet ℂ (T - μ • ContinuousLinearMap.id ℂ H) ↔ w + μ ∈ resolventSet ℂ T := by
  simp only [spectrum.mem_resolventSet_iff]
  change IsUnit (algebraMap ℂ (H →L[ℂ] H) w - (T - μ • (1 : H →L[ℂ] H))) ↔
    IsUnit (algebraMap ℂ (H →L[ℂ] H) (w + μ) - T)
  rw [map_add, Algebra.algebraMap_eq_smul_one μ, sub_sub_eq_add_sub]

/-- The shifted operator `T - μ • id` has spectrum `{0}` if and only if `T` has spectrum `{μ}`. -/
theorem spectrum_sub_smul_id_eq_singleton_zero_iff (T : H →L[ℂ] H) (μ : ℂ) :
    spectrum ℂ (T - μ • ContinuousLinearMap.id ℂ H) = {0} ↔ spectrum ℂ T = {μ} := by
  have hmem : ∀ w : ℂ, w ∈ spectrum ℂ (T - μ • ContinuousLinearMap.id ℂ H) ↔
      w + μ ∈ spectrum ℂ T := fun w ↦ by
    change w ∉ resolventSet ℂ (T - μ • ContinuousLinearMap.id ℂ H) ↔ w + μ ∉ resolventSet ℂ T
    rw [mem_resolventSet_sub_smul_id_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext z
    have hz : z - μ ∈ spectrum ℂ (T - μ • ContinuousLinearMap.id ℂ H) ↔ z ∈ spectrum ℂ T := by
      simpa using hmem (z - μ)
    rw [← hz, h, mem_singleton_iff, mem_singleton_iff, sub_eq_zero]
  · ext w
    rw [hmem, h, mem_singleton_iff, mem_singleton_iff]
    exact ⟨fun hw ↦ by linear_combination hw, fun hw ↦ by simp [hw]⟩

/-- Commutation with `T - μ • id` is equivalent to commutation with `T`. -/
lemma commute_sub_smul_id_iff (S T : H →L[ℂ] H) (μ : ℂ) :
    Commute S (T - μ • ContinuousLinearMap.id ℂ H) ↔ Commute S T := by
  change S * (T - μ • (1 : H →L[ℂ] H)) = (T - μ • (1 : H →L[ℂ] H)) * S ↔ S * T = T * S
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_left_inj]

end ScalarShift

/-- **Scalar-shifted singleton-spectrum corollary of Solomjak's Theorem**: if `T : H →L[ℂ] H` on a
nontrivial complex Banach space satisfies `T ≠ μ • id` and `spectrum ℂ T = {μ}`, and `T - μ • id`
satisfies Solomjak's sectorial exponential and complementary polynomial resolvent bounds, then `T`
admits a proper nonzero closed hyperinvariant subspace. -/
theorem solomjak_exists_hyperinvariantSubspace_of_spectrum_eq_singleton
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} {μ : ℂ}
    (hT_ne : T ≠ μ • ContinuousLinearMap.id ℂ H)
    (hT_spec : spectrum ℂ T = {μ})
    {ζ₀ : ℂ} (hζ₀ : ‖ζ₀‖ = 1) {R β C₀ c₀ K : ℝ} {N : ℕ}
    (hR : 0 < R) (hβ_pos : 0 < β) (hβ_le : β ≤ Real.pi)
    (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hK : 0 < K)
    (h_sec : HasSectorExponentialResolventBound (T - μ • ContinuousLinearMap.id ℂ H)
      (Complex.openCircularSector ζ₀ R β) β C₀ c₀)
    (h_comp : HasComplementSectorPolynomialResolventBound (T - μ • ContinuousLinearMap.id ℂ H)
      ζ₀ R β K N) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ S : H →L[ℂ] H, Commute S T → M ∈ Module.End.invtSubmodule S.toLinearMap := by
  obtain ⟨M, hclosed, hbot, htop, hhyper⟩ :=
    solomjak_exists_hyperinvariantSubspace (sub_ne_zero.mpr hT_ne)
      ((spectrum_sub_smul_id_eq_singleton_zero_iff T μ).mpr hT_spec)
      hζ₀ hR hβ_pos hβ_le hC₀ hc₀ hK h_sec h_comp
  exact ⟨M, hclosed, hbot, htop, fun S hST ↦ hhyper S ((commute_sub_smul_id_iff S T μ).mpr hST)⟩

section PowerBounded

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

private lemma one_add_norm_sq_le_norm_add_one_sq {w : ℂ} (hw_re : 0 ≤ w.re) :
    1 + ‖w‖ ^ 2 ≤ ‖w + 1‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
  nlinarith

private lemma one_lt_norm_add_one_and_sq_div_three_le {w : ℂ} (hw_re : 0 ≤ w.re) (hw_ne : w ≠ 0)
    (hw_le : ‖w‖ ≤ 1) :
    1 < ‖w + 1‖ ∧ ‖w‖ ^ 2 / 3 ≤ ‖w + 1‖ - 1 := by
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have hsq := one_add_norm_sq_le_norm_add_one_sq hw_re
  have hle_two : ‖w + 1‖ ≤ 2 := (norm_add_le w 1).trans (by rw [norm_one]; linarith)
  have hgt_one : 1 < ‖w + 1‖ := by
    by_contra! hle
    nlinarith [norm_nonneg (w + 1)]
  exact ⟨hgt_one, by nlinarith⟩

/-- Neumann-series resolvent bound for a power-bounded operator on a complex Banach space: if
`∀ n : ℕ, ‖T ^ n‖ ≤ C` and `1 < ‖z‖`, then `z ∈ resolventSet ℂ T` and
`‖resolvent T z‖ ≤ max C 0 / (‖z‖ - 1)`. -/
theorem mem_resolventSet_and_norm_resolvent_le_of_pow_norm_bdd
    {T : H →L[ℂ] H} {C : ℝ} (hC : ∀ n : ℕ, ‖T ^ n‖ ≤ C) {z : ℂ} (hz : 1 < ‖z‖) :
    z ∈ resolventSet ℂ T ∧ ‖resolvent T z‖ ≤ max C 0 / (‖z‖ - 1) := by
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  let C₀ : ℝ := max C 0
  have h_term : ∀ n : ℕ, ‖(z⁻¹ • T) ^ n‖ ≤ C₀ * (‖z‖⁻¹) ^ n := fun n ↦ by
    rw [smul_pow, norm_smul, norm_pow, norm_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left C 0))
      (pow_nonneg (inv_nonneg.mpr hz_pos.le) n)
  have h_geom : HasSum (fun n : ℕ ↦ C₀ * (‖z‖⁻¹) ^ n) (C₀ * (1 - ‖z‖⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one (inv_nonneg.mpr hz_pos.le) (inv_lt_one_of_one_lt₀ hz)).mul_left C₀
  have h_sum_norm : Summable (fun n : ℕ ↦ ‖(z⁻¹ • T) ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_term h_geom.summable
  have h_sum : Summable (fun n : ℕ ↦ (z⁻¹ • T) ^ n) := .of_norm h_sum_norm
  have h_factor : algebraMap ℂ (H →L[ℂ] H) z - T = z • (1 - z⁻¹ • T) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, mul_inv_cancel₀ hz_ne, one_smul]
  let u : (H →L[ℂ] H)ˣ :=
    ⟨algebraMap ℂ (H →L[ℂ] H) z - T, z⁻¹ • ∑' n : ℕ, (z⁻¹ • T) ^ n,
      by rw [h_factor, smul_mul_smul_comm, mul_inv_cancel₀ hz_ne, one_smul]
         exact h_sum.one_sub_mul_tsum_pow,
      by rw [h_factor, smul_mul_smul_comm, inv_mul_cancel₀ hz_ne, one_smul]
         exact h_sum.tsum_pow_mul_one_sub⟩
  refine ⟨spectrum.mem_resolventSet_iff.mpr ⟨u, rfl⟩, ?_⟩
  have hres_eq : resolvent T z = z⁻¹ • ∑' n : ℕ, (z⁻¹ • T) ^ n := Ring.inverse_unit u
  rw [hres_eq, norm_smul, norm_inv]
  calc ‖z‖⁻¹ * ‖∑' n : ℕ, (z⁻¹ • T) ^ n‖
      ≤ ‖z‖⁻¹ * (C₀ * (1 - ‖z‖⁻¹)⁻¹) :=
        mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm h_sum_norm).trans
          (h_geom.tsum_eq ▸ h_sum_norm.tsum_le_tsum h_term h_geom.summable))
          (inv_nonneg.mpr hz_pos.le)
    _ = C₀ / (‖z‖ - 1) := by
        have h_ne : ‖z‖ ≠ 0 := hz_pos.ne'
        have h_sub_ne : ‖z‖ - 1 ≠ 0 := (sub_pos.mpr hz).ne'
        field_simp

/-- Complementary quadratic resolvent bound (`N = 2`) under standard Lean axioms for `T - id`
when `T` is power-bounded (`∃ C, ∀ n, ‖T ^ n‖ ≤ C`), `R ≤ 1`, and `π / 2 ≤ β`. -/
theorem hasComplementSectorPolynomialResolventBound_sub_id_of_pow_norm_bdd
    {T : H →L[ℂ] H} (hT_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ C)
    {R β : ℝ} (hR_le : R ≤ 1) (hβ_ge : Real.pi / 2 ≤ β) :
    ∃ K > (0 : ℝ),
      HasComplementSectorPolynomialResolventBound
        (T - ContinuousLinearMap.id ℂ H) (-1) R β K 2 := by
  obtain ⟨C, hC⟩ := hT_bdd
  let C₁ : ℝ := max C 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨3 * C₁, mul_pos (by norm_num) hC₁_pos, fun r hr t ht₁ ht₂ ↦ ?_⟩
  let w : ℂ := (r : ℂ) * (-1) * Complex.exp ((t : ℂ) * Complex.I)
  have hwn : ‖w‖ = r := Complex.norm_polar_mul_exp (by simp) hr.1.le t
  have hcos : Real.cos t ≤ 0 := by
    rw [← Real.cos_abs]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (hβ_ge.trans ht₁)
      (ht₂.trans (by linarith [Real.pi_pos]))
  have hw_re : 0 ≤ w.re := by
    dsimp [w]
    simp only [mul_neg, mul_one, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul,
      sub_zero, Right.nonneg_neg_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hr.1.le hcos
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (hwn.symm ▸ hr.1.ne')
  have hw_le : ‖w‖ ≤ 1 := hwn ▸ hr.2.le.trans hR_le
  obtain ⟨hgt_one, hquad⟩ := one_lt_norm_add_one_and_sq_div_three_le hw_re hw_ne hw_le
  obtain ⟨hw_res, hw_norm⟩ := mem_resolventSet_and_norm_resolvent_le_of_pow_norm_bdd hC hgt_one
  refine ⟨by simpa only [one_smul] using (mem_resolventSet_sub_smul_id_iff T 1 w).mpr hw_res, ?_⟩
  have hres_shift : resolvent (T - ContinuousLinearMap.id ℂ H) w = resolvent T (w + 1) := by
    simpa only [one_smul] using resolvent_sub_smul_id_eq T 1 w
  have hr_sq_pos : 0 < r ^ 2 / 3 := div_pos (sq_pos_of_pos hr.1) (by norm_num)
  have hmax_le : max C 0 ≤ C₁ := max_le_max_left C zero_le_one
  rw [hres_shift]
  calc ‖resolvent T (w + 1)‖
      ≤ max C 0 / (‖w + 1‖ - 1) := hw_norm
    _ ≤ C₁ / (‖w + 1‖ - 1) :=
        div_le_div_of_nonneg_right hmax_le (sub_pos.mpr hgt_one).le
    _ ≤ C₁ / (r ^ 2 / 3) :=
        div_le_div_of_nonneg_left hC₁_pos.le hr_sq_pos (hwn ▸ hquad)
    _ = 3 * C₁ / r ^ 2 := by ring

end PowerBounded

/-- **Power-bounded `σ(T) = {1}` corollary of Solomjak's Theorem**: let `T : H →L[ℂ] H` be a
power-bounded (`∃ C, ∀ n, ‖T ^ n‖ ≤ C`) continuous linear operator on a nontrivial complex Banach
space `H` with `spectrum ℂ T = {1}` and `T ≠ ContinuousLinearMap.id ℂ H`. If `0 < R ≤ 1`,
`π / 2 ≤ β ≤ π`, `0 < C₀`, `0 < c₀`, and `T - id` satisfies the sectorial exponential resolvent
bound on `Complex.openCircularSector (-1) R β`, then `T` admits a proper nonzero closed
hyperinvariant subspace. -/
theorem solomjak_exists_hyperinvariantSubspace_of_pow_norm_bdd
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖T ^ n‖ ≤ C)
    (hT_spec : spectrum ℂ T = {1})
    (hT_ne : T ≠ ContinuousLinearMap.id ℂ H)
    {R β C₀ c₀ : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ 1)
    (hβ_ge : Real.pi / 2 ≤ β) (hβ_le : β ≤ Real.pi)
    (hC₀ : 0 < C₀) (hc₀ : 0 < c₀)
    (h_sec : HasSectorExponentialResolventBound (T - ContinuousLinearMap.id ℂ H)
      (Complex.openCircularSector (-1) R β) β C₀ c₀) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ S : H →L[ℂ] H, Commute S T → M ∈ Module.End.invtSubmodule S.toLinearMap := by
  obtain ⟨K, hK_pos, h_comp⟩ :=
    hasComplementSectorPolynomialResolventBound_sub_id_of_pow_norm_bdd hT_bdd hR_le hβ_ge
  have hβ_pos : 0 < β := (half_pos Real.pi_pos).trans_le hβ_ge
  exact solomjak_exists_hyperinvariantSubspace_of_spectrum_eq_singleton (μ := 1) (ζ₀ := -1)
    (by simpa only [one_smul] using hT_ne) hT_spec (by rw [norm_neg, norm_one])
    hR_pos hβ_pos hβ_le hC₀ hc₀ hK_pos
    (by simpa only [one_smul] using h_sec) (by simpa only [one_smul] using h_comp)

/-- **Sharpness of `T ≠ id` in `solomjak_exists_hyperinvariantSubspace_of_pow_norm_bdd`**: on every
nontrivial complex normed space `H`, `ContinuousLinearMap.id ℂ H` is power-bounded with
`spectrum ℂ id = {1}` and `id - id = 0` satisfies the sectorial exponential resolvent bound on
`Complex.openCircularSector (-1) 1 (π / 2)`, yet `id` admits no proper nonzero closed
hyperinvariant subspace. -/
theorem solomjak_bounds_id_and_not_exists_hyperinvariant
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H] :
    (∃ C : ℝ, ∀ n : ℕ, ‖(ContinuousLinearMap.id ℂ H) ^ n‖ ≤ C) ∧
    spectrum ℂ (ContinuousLinearMap.id ℂ H) = {1} ∧
    HasSectorExponentialResolventBound (ContinuousLinearMap.id ℂ H - ContinuousLinearMap.id ℂ H)
      (Complex.openCircularSector (-1) 1 (Real.pi / 2)) (Real.pi / 2) 1 1 ∧
    ¬ ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ S : H →L[ℂ] H, Commute S (ContinuousLinearMap.id ℂ H) →
        M ∈ Module.End.invtSubmodule S.toLinearMap := by
  have hnt : Nontrivial (H →L[ℂ] H) := nontrivial_clm_of_nontrivial
  refine ⟨⟨1, fun n ↦ ?_⟩, ?_, ?_, ?_⟩
  · change ‖(1 : H →L[ℂ] H) ^ n‖ ≤ 1
    rw [one_pow]
    exact ContinuousLinearMap.norm_id_le
  · rw [← spectrum_sub_smul_id_eq_singleton_zero_iff (ContinuousLinearMap.id ℂ H) 1,
      one_smul, sub_self]
    exact spectrum_eq_singleton_zero_of_pow_eq_zero' (n := 1) (pow_one _)
  · rw [sub_self]
    exact hasSectorExponentialResolventBound_zero_half_pi (-1)
  · rintro ⟨M, -, hbot, htop, hhyper⟩
    refine not_exists_proper_nonzero_hyperinvariant_smul_id (H := H) 1 ⟨M, hbot, htop, ?_⟩
    simpa only [one_smul] using hhyper

end ShiftsAndPowerBounded

end ContinuousLinearMap

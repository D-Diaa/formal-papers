module

public import PaperLib.Analysis.Spectral.HermiteCalculus.SpectralProjector
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Normed.Algebra.Resolvent
import TauCeti.Analysis.Normed.Operator.FiniteDimensional

/-!
# Riesz–Dunford Functional Calculus and Higham's Interpolation Theorem

This module develops the finite-dimensional complex holomorphic functional calculus via
Riesz–Dunford contour integration and identifies it both globally and locally on cyclic Krylov
subspaces with `PaperLib.Polynomial.hermiteInterpolant`:

1. **Riesz–Dunford functional calculus**: defines `PaperLib.Module.End.rieszDunfordIntegralAt`,
   `PaperLib.Module.End.holoFuncCalc`, and `PaperLib.Module.End.isolatingSpectralRadius`, and
   proves isolating radius independence (`rieszDunfordIntegralAt_eq_of_isolating`,
   `holoFuncCalc_eq_of_isolating`).
2. **Higham's Hermite interpolation theorem and local Krylov calculus**: proves the Taylor
   spectral-projector expansion `holoFuncCalc_eq_sum_iteratedDeriv_spectralProj`, polynomial
   consistency `holoFuncCalc_poly`, global Hermite interpolation
   `holoFuncCalc_eq_aeval_hermiteInterpolant`, the Riesz–Dunford integral formula for
   `PaperLib.Module.End.hermiteSpectralProj`, and the local Krylov theorems
   `holoFuncCalc_restrict_krylovSubmodule_apply` and
   `holoFuncCalc_apply_eq_aeval_hermiteInterpolant_krylov`.

## Main definitions

* `PaperLib.Module.End.rieszDunfordIntegralAt`: single-circle Riesz–Dunford Cauchy integral around
  an eigenvalue.
* `PaperLib.Module.End.holoFuncCalc`: Riesz–Dunford holomorphic functional calculus summed over the
  roots of `minpoly ℂ A`.
* `PaperLib.Module.End.isolatingSpectralRadius`: canonical positive isolating radius inside an open
  neighborhood of the roots of `minpoly ℂ A`.

## Main results

* `PaperLib.Module.End.rieszDunfordIntegralAt_def`,
  `PaperLib.Module.End.rieszDunfordIntegralAt_zero_radius`,
  `PaperLib.Module.End.holoFuncCalc_def`, `PaperLib.Module.End.holoFuncCalc_eq`,
  `PaperLib.Module.End.holoFuncCalc_of_subsingleton`,
  `PaperLib.Module.End.isolatingSpectralRadius_def`,
  `PaperLib.Module.End.isolatingSpectralRadius_pos`,
  `PaperLib.Module.End.exists_isolatingSpectralRadius`,
  `PaperLib.Module.End.closedBall_isolatingSpectralRadius_subset`,
  `PaperLib.Module.End.two_mul_isolatingSpectralRadius_lt`,
  `PaperLib.Module.End.rieszDunfordIntegralAt_eq_of_isolating`,
  `PaperLib.Module.End.holoFuncCalc_eq_of_isolating`: definitions, isolating radius existence, and
  contour-radius independence of the Riesz–Dunford functional calculus.
* `PaperLib.Module.End.rieszDunfordIntegralAt_eq_sum_iteratedDeriv`,
  `PaperLib.Module.End.holoFuncCalc_eq_sum_iteratedDeriv_spectralProj`,
  `PaperLib.Module.End.holoFuncCalc_poly`,
  `PaperLib.Module.End.holoFuncCalc_eq_aeval_hermiteInterpolant`,
  `PaperLib.Module.End.holoFuncCalc_isolatingSpectralRadius_eq_aeval_hermiteInterpolant`,
  `PaperLib.Module.End.hermiteSpectralProj_eq_rieszDunfordIntegralAt`,
  `PaperLib.Module.End.holoFuncCalc_restrict_krylovSubmodule_apply`,
  `PaperLib.Module.End.holoFuncCalc_apply_eq_aeval_hermiteInterpolant_krylov`: Higham's Hermite
  interpolation theorem, spectral projector contour formula, and local Krylov interpolation.

## References

* M. Crouzeix, *Bounds for Analytical Functions of Matrices*, Integral Equations and Operator
  Theory 48(4) (2004), 461–477, DOI 10.1007/s00020-002-1188-6.
* M. Haase, *The Functional Calculus for Sectorial Operators*, Birkhäuser, 2006,
  ISBN 978-3-7643-7697-0, DOI 10.1007/3-7643-7698-8.
* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008,
  ISBN 978-0-89871-646-7, DOI 10.1137/1.9780898717778.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  ISBN 978-0-521-30587-7, DOI 10.1017/cbo9780511840371.
-/

public section

open Complex MeasureTheory Metric Polynomial Set
open PaperLib.Polynomial
open Module (End)
open Module.End
open scoped Nat Real

namespace PaperLib.Module.End

/-! ### Riesz–Dunford functional calculus and radius independence -/

section RieszDunford

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Single-circle Riesz–Dunford integral `(2πi)⁻¹ ∮_{C(μ, r)} f(z) (zI - A)⁻¹ dz` for a linear
endomorphism `A : Module.End ℂ V` on a finite-dimensional complex normed space. -/
noncomputable def rieszDunfordIntegralAt [FiniteDimensional ℂ V] (A : End ℂ V) (f : ℂ → ℂ)
    (μ : ℂ) (r : ℝ) : End ℂ V :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    ∮ z in C(μ, r), f z • _root_.resolvent (LinearMap.toContinuousLinearMap A) z).toLinearMap

/-- Definitional unfolding of `PaperLib.Module.End.rieszDunfordIntegralAt`. -/
theorem rieszDunfordIntegralAt_def [FiniteDimensional ℂ V] (A : End ℂ V) (f : ℂ → ℂ) (μ : ℂ)
    (r : ℝ) :
    rieszDunfordIntegralAt A f μ r =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C(μ, r),
          f z • _root_.resolvent (LinearMap.toContinuousLinearMap A) z).toLinearMap := by
  rw [rieszDunfordIntegralAt]

/-- At radius `0`, `rieszDunfordIntegralAt A f μ 0 = 0`. -/
@[simp, grind =]
theorem rieszDunfordIntegralAt_zero_radius [FiniteDimensional ℂ V] (A : End ℂ V) (f : ℂ → ℂ)
    (μ : ℂ) : rieszDunfordIntegralAt A f μ 0 = 0 := by
  simp [rieszDunfordIntegralAt_def]

/-- **Riesz–Dunford functional calculus** `f(A)` at isolating circle radius `r`: the sum of the
single-circle integrals over all eigenvalues `μ ∈ (minpoly ℂ A).roots.toFinset`. -/
noncomputable def holoFuncCalc [FiniteDimensional ℂ V] (A : End ℂ V) (f : ℂ → ℂ) (r : ℝ) :
    End ℂ V := by
  classical
  exact ∑ μ ∈ (minpoly ℂ A).roots.toFinset, rieszDunfordIntegralAt A f μ r

/-- Definitional unfolding of `PaperLib.Module.End.holoFuncCalc`. -/
theorem holoFuncCalc_def [FiniteDimensional ℂ V] (A : End ℂ V) (f : ℂ → ℂ) (r : ℝ) :
    holoFuncCalc A f r =
      (let dec := Classical.decEq ℂ
      ∑ μ ∈ @Multiset.toFinset ℂ dec (minpoly ℂ A).roots,
        rieszDunfordIntegralAt A f μ r) := by
  rw [holoFuncCalc]

/-- Unfolding of `PaperLib.Module.End.holoFuncCalc` using any `[DecidableEq ℂ]` instance. -/
theorem holoFuncCalc_eq [DecidableEq ℂ] [FiniteDimensional ℂ V] (A : End ℂ V) (f : ℂ → ℂ)
    (r : ℝ) :
    holoFuncCalc A f r =
      ∑ μ ∈ (minpoly ℂ A).roots.toFinset, rieszDunfordIntegralAt A f μ r := by
  have hdec : Classical.decEq ℂ = ‹DecidableEq ℂ› :=
    funext fun a ↦ funext fun b ↦ Subsingleton.elim _ _
  rw [holoFuncCalc_def]
  dsimp only
  rw [hdec]

/-- On a zero-dimensional space (`Subsingleton V`), `holoFuncCalc A f r = 0`. -/
@[simp, grind =]
theorem holoFuncCalc_of_subsingleton [FiniteDimensional ℂ V] [Subsingleton V] (A : End ℂ V)
    (f : ℂ → ℂ) (r : ℝ) : holoFuncCalc A f r = 0 :=
  Subsingleton.elim _ _

/-- Canonical isolating spectral radius for `A` in `U : Set ℂ`, defaulting to `1` when no
isolating radius exists. -/
noncomputable def isolatingSpectralRadius (A : End ℂ V) (U : Set ℂ) : ℝ := by
  classical
  exact if h : ∃ r > 0, (∀ μ, (minpoly ℂ A).IsRoot μ → closedBall μ r ⊆ U) ∧
      (∀ μ ν, (minpoly ℂ A).IsRoot μ → (minpoly ℂ A).IsRoot ν → μ ≠ ν → 2 * r < ‖μ - ν‖) then
    h.choose
  else 1

/-- Definitional unfolding of `PaperLib.Module.End.isolatingSpectralRadius`. -/
theorem isolatingSpectralRadius_def (A : End ℂ V) (U : Set ℂ) :
    isolatingSpectralRadius A U =
      @dite ℝ (∃ r > 0, (∀ μ, (minpoly ℂ A).IsRoot μ → closedBall μ r ⊆ U) ∧
        (∀ μ ν, (minpoly ℂ A).IsRoot μ → (minpoly ℂ A).IsRoot ν → μ ≠ ν → 2 * r < ‖μ - ν‖))
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 1) := by
  rw [isolatingSpectralRadius]

/-- `isolatingSpectralRadius A U` is always strictly positive. -/
theorem isolatingSpectralRadius_pos (A : End ℂ V) (U : Set ℂ) :
    0 < isolatingSpectralRadius A U := by
  classical
  rw [isolatingSpectralRadius_def]
  split_ifs with h
  · exact h.choose_spec.1
  · exact one_pos

variable [FiniteDimensional ℂ V]

private lemma mem_roots_toFinset_iff [DecidableEq ℂ] (A : End ℂ V) (μ : ℂ) :
    μ ∈ (minpoly ℂ A).roots.toFinset ↔ (minpoly ℂ A).IsRoot μ := by
  rw [Multiset.mem_toFinset, mem_roots (minpoly.ne_zero (LinearMap.isIntegral A))]

/-- Existence of a positive isolating spectral radius inside any open neighborhood `U` of the
spectrum of `A`. -/
theorem exists_isolatingSpectralRadius (A : End ℂ V) {U : Set ℂ} (hU : IsOpen U)
    (hspec : ∀ μ, (minpoly ℂ A).IsRoot μ → μ ∈ U) :
    ∃ r > 0, (∀ μ, (minpoly ℂ A).IsRoot μ → closedBall μ r ⊆ U) ∧
      (∀ μ ν, (minpoly ℂ A).IsRoot μ → (minpoly ℂ A).IsRoot ν → μ ≠ ν → 2 * r < ‖μ - ν‖) := by
  classical
  let s := (minpoly ℂ A).roots.toFinset
  have hs_mem : ∀ μ ∈ s, ∃ δ > 0, closedBall μ δ ⊆ U := fun μ hμ ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU μ
      (hspec μ ((mem_roots_toFinset_iff A μ).mp hμ))
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hball⟩
  choose δ hδ_pos hδ_sub using hs_mem
  by_cases hs_ne : s.Nonempty
  · let rU : ℝ := s.inf' hs_ne fun μ ↦ if hμ : μ ∈ s then δ μ hμ else 1
    have hrU_pos : 0 < rU := (Finset.lt_inf'_iff hs_ne).mpr fun μ hμ ↦ by
      simpa only [hμ, ↓reduceDIte] using hδ_pos μ hμ
    have hrU_sub : ∀ μ, (minpoly ℂ A).IsRoot μ → closedBall μ rU ⊆ U := fun μ hμ ↦ by
      have hmem : μ ∈ s := (mem_roots_toFinset_iff A μ).mpr hμ
      have hle : rU ≤ δ μ hmem := by
        simpa only [hmem, ↓reduceDIte] using
          Finset.inf'_le (f := fun ν ↦ if hν : ν ∈ s then δ ν hν else 1) hmem
      exact (closedBall_subset_closedBall hle).trans (hδ_sub μ hmem)
    let p := (s ×ˢ s).filter fun q : ℂ × ℂ ↦ q.1 ≠ q.2
    by_cases hp_ne : p.Nonempty
    · let rS : ℝ := p.inf' hp_ne fun q ↦ ‖q.1 - q.2‖ / 3
      have hrS_pos : 0 < rS := (Finset.lt_inf'_iff hp_ne).mpr fun q hq ↦
        div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hq).2)) (by norm_num)
      refine ⟨min rU rS, lt_min hrU_pos hrS_pos, fun μ hμ ↦ ?_, fun μ ν hμ hν hne ↦ ?_⟩
      · exact (closedBall_subset_closedBall (min_le_left _ _)).trans (hrU_sub μ hμ)
      · have hq : (μ, ν) ∈ p := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(mem_roots_toFinset_iff A μ).mpr hμ,
            (mem_roots_toFinset_iff A ν).mpr hν⟩, hne⟩
        have hle : rS ≤ ‖μ - ν‖ / 3 := Finset.inf'_le (f := fun q : ℂ × ℂ ↦ ‖q.1 - q.2‖ / 3) hq
        linarith [min_le_right rU rS]
    · refine ⟨rU, hrU_pos, hrU_sub, fun μ ν hμ hν hne ↦ ?_⟩
      exfalso
      exact hp_ne ⟨(μ, ν), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(mem_roots_toFinset_iff A μ).mpr hμ,
          (mem_roots_toFinset_iff A ν).mpr hν⟩, hne⟩⟩
  · refine ⟨1, one_pos, fun μ hμ ↦ ?_, fun μ _ hμ _ _ ↦ ?_⟩
    · exact False.elim (hs_ne ⟨μ, (mem_roots_toFinset_iff A μ).mpr hμ⟩)
    · exact False.elim (hs_ne ⟨μ, (mem_roots_toFinset_iff A μ).mpr hμ⟩)

/-- Every closed disk of radius `isolatingSpectralRadius A U` centered at a root of `minpoly ℂ A`
is contained in `U` whenever `U` is an open neighborhood of the roots. -/
theorem closedBall_isolatingSpectralRadius_subset (A : End ℂ V) {U : Set ℂ} (hU : IsOpen U)
    (hspec : ∀ μ, (minpoly ℂ A).IsRoot μ → μ ∈ U) {μ : ℂ} (hμ : (minpoly ℂ A).IsRoot μ) :
    closedBall μ (isolatingSpectralRadius A U) ⊆ U := by
  classical
  have hex := exists_isolatingSpectralRadius A hU hspec
  simp only [isolatingSpectralRadius_def, hex, ↓reduceDIte]
  exact hex.choose_spec.2.1 μ hμ

/-- Closed disks of radius `isolatingSpectralRadius A U` centered at distinct roots of
`minpoly ℂ A` are separated (`2 * r < ‖μ - ν‖`). -/
theorem two_mul_isolatingSpectralRadius_lt (A : End ℂ V) {U : Set ℂ} (hU : IsOpen U)
    (hspec : ∀ μ, (minpoly ℂ A).IsRoot μ → μ ∈ U) {μ ν : ℂ}
    (hμ : (minpoly ℂ A).IsRoot μ) (hν : (minpoly ℂ A).IsRoot ν) (hne : μ ≠ ν) :
    2 * isolatingSpectralRadius A U < ‖μ - ν‖ := by
  classical
  have hex := exists_isolatingSpectralRadius A hU hspec
  simp only [isolatingSpectralRadius_def, hex, ↓reduceDIte]
  exact hex.choose_spec.2.2 μ ν hμ hν hne

private lemma mem_spectrum_toCLM_iff_isRoot_minpoly (A : End ℂ V) (z : ℂ) :
    z ∈ spectrum ℂ (LinearMap.toContinuousLinearMap A) ↔ (minpoly ℂ A).IsRoot z := by
  have heq : spectrum ℂ (LinearMap.toContinuousLinearMap A) = spectrum ℂ A :=
    AlgEquiv.spectrum_eq (_root_.Module.End.toContinuousLinearMap V) A
  rw [heq, ← _root_.Module.End.hasEigenvalue_iff_mem_spectrum,
    _root_.Module.End.hasEigenvalue_iff_isRoot]

private lemma mem_resolventSet_toCLM_iff_not_isRoot (A : End ℂ V) (z : ℂ) :
    z ∈ resolventSet ℂ (LinearMap.toContinuousLinearMap A) ↔ ¬ (minpoly ℂ A).IsRoot z := by
  rw [← mem_spectrum_toCLM_iff_isRoot_minpoly, spectrum.mem_iff, spectrum.mem_resolventSet_iff,
    not_not]

private lemma rieszDunfordIntegralAt_eq_of_le (A : End ℂ V) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {μ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) (hball₂ : closedBall μ r₂ ⊆ U)
    (hiso₂ : ∀ ν, (minpoly ℂ A).IsRoot ν → ν ≠ μ → r₂ < ‖μ - ν‖) :
    rieszDunfordIntegralAt A f μ r₁ = rieszDunfordIntegralAt A f μ r₂ := by
  have := FiniteDimensional.completeSpace ℂ V
  let T := LinearMap.toContinuousLinearMap A
  have hres_ann : ∀ z ∈ closedBall μ r₂ \ ball μ r₁, z ∈ resolventSet ℂ T := fun z hz ↦ by
    rw [mem_resolventSet_toCLM_iff_not_isRoot]
    intro hroot
    by_cases hzμ : z = μ
    · subst hzμ; exact hz.2 (mem_ball_self hr₁)
    · have hlt := hiso₂ z hroot hzμ
      have hle_z : ‖μ - z‖ ≤ r₂ := by
        simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hz.1
      linarith
  have hc : ContinuousOn (fun z ↦ f z • _root_.resolvent T z)
      (closedBall μ r₂ \ ball μ r₁) :=
    (hf.continuousOn.mono (sdiff_subset.trans hball₂)).smul
      ((spectrum.differentiableOn_resolvent T).continuousOn.mono hres_ann)
  have hd : ∀ z ∈ (ball μ r₂ \ closedBall μ r₁) \ (∅ : Set ℂ),
      DifferentiableAt ℂ (fun z ↦ f z • _root_.resolvent T z) z := fun z hz ↦ by
    have hz_ann : z ∈ closedBall μ r₂ \ ball μ r₁ :=
      ⟨ball_subset_closedBall hz.1.1, fun hb ↦ hz.1.2 (ball_subset_closedBall hb)⟩
    exact (hf.differentiableAt (hU.mem_nhds (hball₂ hz_ann.1))).smul
      (spectrum.hasDerivAt_resolvent_const_left (hres_ann z hz_ann)).differentiableAt
  have hint := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hr₁ hle countable_empty hc hd
  rw [rieszDunfordIntegralAt_def, rieszDunfordIntegralAt_def, hint]

/-- **Radius independence of `rieszDunfordIntegralAt`** at a single eigenvalue `μ`: any two
positive radii `r₁, r₂` whose closed disks around `μ` lie in `U` and exclude all other roots of
`minpoly ℂ A` yield the same circle integral. -/
theorem rieszDunfordIntegralAt_eq_of_isolating (A : End ℂ V) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {μ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hball₁ : closedBall μ r₁ ⊆ U)
    (hiso₁ : ∀ ν, (minpoly ℂ A).IsRoot ν → ν ≠ μ → r₁ < ‖μ - ν‖)
    (hr₂ : 0 < r₂) (hball₂ : closedBall μ r₂ ⊆ U)
    (hiso₂ : ∀ ν, (minpoly ℂ A).IsRoot ν → ν ≠ μ → r₂ < ‖μ - ν‖) :
    rieszDunfordIntegralAt A f μ r₁ = rieszDunfordIntegralAt A f μ r₂ := by
  rcases le_total r₁ r₂ with hle | hle
  · exact rieszDunfordIntegralAt_eq_of_le A hU hf hr₁ hle hball₂ hiso₂
  · exact (rieszDunfordIntegralAt_eq_of_le A hU hf hr₂ hle hball₁ hiso₁).symm

/-- **Radius independence of `holoFuncCalc`**: any two positive isolating spectral radii inside
an open set `U` on which `f` is holomorphic yield the same Riesz–Dunford operator. -/
theorem holoFuncCalc_eq_of_isolating (A : End ℂ V) {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hball₁ : ∀ μ, (minpoly ℂ A).IsRoot μ → closedBall μ r₁ ⊆ U)
    (hsep₁ : ∀ μ ν, (minpoly ℂ A).IsRoot μ → (minpoly ℂ A).IsRoot ν → μ ≠ ν → 2 * r₁ < ‖μ - ν‖)
    (hr₂ : 0 < r₂) (hball₂ : ∀ μ, (minpoly ℂ A).IsRoot μ → closedBall μ r₂ ⊆ U)
    (hsep₂ : ∀ μ ν, (minpoly ℂ A).IsRoot μ → (minpoly ℂ A).IsRoot ν → μ ≠ ν → 2 * r₂ < ‖μ - ν‖) :
    holoFuncCalc A f r₁ = holoFuncCalc A f r₂ := by
  classical
  rw [holoFuncCalc_eq, holoFuncCalc_eq]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hμr : (minpoly ℂ A).IsRoot μ := (mem_roots_toFinset_iff A μ).mp hμ
  exact rieszDunfordIntegralAt_eq_of_isolating A hU hf hr₁ (hball₁ μ hμr)
    (fun ν hν hne ↦ by linarith [hsep₁ μ ν hμr hν hne.symm])
    hr₂ (hball₂ μ hμr)
    (fun ν hν hne ↦ by linarith [hsep₂ μ ν hμr hν hne.symm])

/-! ### Higham's Hermite interpolation theorem and local Krylov calculus -/

private lemma resolvent_mul_hermiteSpectralProj_eq (A : End ℂ V) (k z : ℂ)
    (hz : z ∈ resolventSet ℂ (LinearMap.toContinuousLinearMap A)) (hzk : z ≠ k) :
    _root_.resolvent (LinearMap.toContinuousLinearMap A) z *
        LinearMap.toContinuousLinearMap (hermiteSpectralProj A k) =
      ∑ j ∈ Finset.range ((minpoly ℂ A).rootMultiplicity k),
        ((z - k)⁻¹ ^ (j + 1)) •
          LinearMap.toContinuousLinearMap ((A - k • (1 : End ℂ V)) ^ j *
            hermiteSpectralProj A k) := by
  let ψ := _root_.Module.End.toContinuousLinearMap (𝕜 := ℂ) V
  let T := LinearMap.toContinuousLinearMap A
  let E_k := LinearMap.toContinuousLinearMap (hermiteSpectralProj A k)
  let n := (minpoly ℂ A).rootMultiplicity k
  let S : V →L[ℂ] V := ∑ j ∈ Finset.range n, ((z - k)⁻¹ ^ (j + 1)) •
    LinearMap.toContinuousLinearMap ((A - k • (1 : End ℂ V)) ^ j * hermiteSpectralProj A k)
  have hzk_ne : z - k ≠ 0 := sub_ne_zero.mpr hzk
  have hshift : algebraMap ℂ (V →L[ℂ] V) z - T =
      (z - k) • (1 : V →L[ℂ] V) - LinearMap.toContinuousLinearMap (A - k • (1 : End ℂ V)) := by
    ext x
    simp [T, Algebra.algebraMap_eq_smul_one, sub_smul]
  have hterm : ∀ j : ℕ,
      (algebraMap ℂ (V →L[ℂ] V) z - T) *
          (((z - k)⁻¹ ^ (j + 1)) •
            LinearMap.toContinuousLinearMap ((A - k • (1 : End ℂ V)) ^ j *
              hermiteSpectralProj A k)) =
        ((z - k)⁻¹ ^ j) •
            LinearMap.toContinuousLinearMap ((A - k • (1 : End ℂ V)) ^ j *
              hermiteSpectralProj A k) -
          ((z - k)⁻¹ ^ (j + 1)) •
            LinearMap.toContinuousLinearMap ((A - k • (1 : End ℂ V)) ^ (j + 1) *
              hermiteSpectralProj A k) := fun j ↦ by
    rw [hshift, sub_mul, smul_mul_assoc, one_mul, smul_smul, pow_succ', ← mul_assoc,
      mul_inv_cancel₀ hzk_ne, one_mul, mul_smul_comm]
    congr 2
    change ψ (A - k • (1 : End ℂ V)) *
        ψ ((A - k • (1 : End ℂ V)) ^ j * hermiteSpectralProj A k) =
      ψ ((A - k • (1 : End ℂ V)) ^ (j + 1) * hermiteSpectralProj A k)
    rw [← map_mul ψ, ← mul_assoc, ← pow_succ']
  have hsum : (algebraMap ℂ (V →L[ℂ] V) z - T) * S = E_k := by
    dsimp only [S]
    rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_range_sub'
      (fun j ↦ ((z - k)⁻¹ ^ j) •
        LinearMap.toContinuousLinearMap
          ((A - k • (1 : End ℂ V)) ^ j * hermiteSpectralProj A k))
      n]
    have hn0 : LinearMap.toContinuousLinearMap
        ((A - k • (1 : End ℂ V)) ^ n * hermiteSpectralProj A k) = 0 := by
      rw [pow_rootMultiplicity_mul_hermiteSpectralProj, map_zero]
    simp [E_k, hn0]
  have hinv_mul : _root_.resolvent T z * (algebraMap ℂ (V →L[ℂ] V) z - T) = 1 := by
    rw [_root_.resolvent, Ring.inverse_mul_cancel _ (spectrum.mem_resolventSet_iff.mp hz)]
  calc
    _root_.resolvent T z * E_k =
        _root_.resolvent T z * ((algebraMap ℂ (V →L[ℂ] V) z - T) * S) := by
      rw [hsum]
    _ = (_root_.resolvent T z * (algebraMap ℂ (V →L[ℂ] V) z - T)) * S := by rw [mul_assoc]
    _ = S := by rw [hinv_mul, one_mul]

/-- Exact single-circle Riesz–Dunford expansion at center `μ`: when `f` is holomorphic on `U`
containing `closedBall μ r` and `closedBall μ r` excludes all other roots of `minpoly ℂ A`,
`rieszDunfordIntegralAt A f μ r` equals the truncated Taylor series of `f` at `μ` evaluated on
`(A - μ • 1) ^ j * hermiteSpectralProj A μ`. -/
theorem rieszDunfordIntegralAt_eq_sum_iteratedDeriv (A : End ℂ V) {U : Set ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {μ : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : closedBall μ r ⊆ U)
    (hiso : ∀ ν, (minpoly ℂ A).IsRoot ν → ν ≠ μ → r < ‖μ - ν‖) :
    rieszDunfordIntegralAt A f μ r =
      ∑ j ∈ Finset.range ((minpoly ℂ A).rootMultiplicity μ),
        (iteratedDeriv j f μ / (j ! : ℂ)) •
          ((A - μ • (1 : End ℂ V)) ^ j * hermiteSpectralProj A μ) := by
  classical
  have := FiniteDimensional.completeSpace ℂ V
  let T := LinearMap.toContinuousLinearMap A
  let s := (minpoly ℂ A).roots.toFinset
  let n := (minpoly ℂ A).rootMultiplicity
  have hres_sph : ∀ z ∈ sphere μ r, z ∈ resolventSet ℂ T := fun z hz ↦ by
    rw [mem_resolventSet_toCLM_iff_not_isRoot]
    intro hroot
    by_cases hzμ : z = μ
    · subst hzμ; rw [mem_sphere_iff_norm, sub_self, norm_zero] at hz; exact hr.ne' hz.symm
    · have hlt := hiso z hroot hzμ
      have hdist : ‖μ - z‖ = r := by simpa only [mem_sphere, dist_eq_norm, norm_sub_rev] using hz
      linarith
  have h_not_mem_cb : ∀ k ∈ s, k ≠ μ → k ∉ closedBall μ r := fun k hk hne hcb ↦ by
    have hlt := hiso k ((mem_roots_toFinset_iff A k).mp hk) hne
    have hle : ‖μ - k‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using hcb
    linarith
  have h_ne_sph : ∀ k ∈ s, ∀ z ∈ sphere μ r, z ≠ k := by
    rintro k hk z hz rfl
    by_cases hzμ : z = μ
    · subst hzμ; rw [mem_sphere_iff_norm, sub_self, norm_zero] at hz; exact hr.ne' hz.symm
    · exact h_not_mem_cb z hk hzμ (sphere_subset_closedBall hz)
  have hsum_proj : ∑ k ∈ s, LinearMap.toContinuousLinearMap (hermiteSpectralProj A k) = 1 := by
    rw [← map_sum, sum_hermiteSpectralProj,
      ← (_root_.Module.End.toContinuousLinearMap V).map_one]
    rfl
  have h_eqOn : EqOn (fun z ↦ f z • _root_.resolvent T z)
      (fun z ↦ ∑ k ∈ s, ∑ j ∈ Finset.range (n k),
        (f z * (z - k)⁻¹ ^ (j + 1)) •
          LinearMap.toContinuousLinearMap ((A - k • (1 : End ℂ V)) ^ j *
            hermiteSpectralProj A k))
      (sphere μ r) := fun z hz ↦ by
    dsimp only
    rw [← mul_one (_root_.resolvent T z), ← hsum_proj, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [resolvent_mul_hermiteSpectralProj_eq A k z (hres_sph z hz) (h_ne_sph k hk z hz),
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
  have hf_cont : ContinuousOn f (sphere μ r) :=
    hf.continuousOn.mono (sphere_subset_closedBall.trans hball)
  have hint_term : ∀ k ∈ s, ∀ j : ℕ, CircleIntegrable
      (fun z ↦ (f z * (z - k)⁻¹ ^ (j + 1)) •
        LinearMap.toContinuousLinearMap ((A - k • (1 : End ℂ V)) ^ j *
          hermiteSpectralProj A k)) μ r := fun k hk j ↦
    ((hf_cont.mul (((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦
      sub_ne_zero.mpr (h_ne_sph k hk z hz)).pow (j + 1))).smul continuousOn_const).circleIntegrable
      hr.le
  have hint_outer : ∀ k ∈ s, CircleIntegrable
      (fun z ↦ ∑ j ∈ Finset.range (n k), (f z * (z - k)⁻¹ ^ (j + 1)) •
        LinearMap.toContinuousLinearMap ((A - k • (1 : End ℂ V)) ^ j *
          hermiteSpectralProj A k)) μ r := fun k hk ↦
    CircleIntegrable.fun_sum (Finset.range (n k)) fun j _ ↦ hint_term k hk j
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hterm_val : ∀ k ∈ s, ∀ j ∈ Finset.range (n k),
      (∮ z in C(μ, r), (f z * (z - k)⁻¹ ^ (j + 1)) •
        LinearMap.toContinuousLinearMap ((A - k • (1 : End ℂ V)) ^ j *
          hermiteSpectralProj A k)) =
      if k = μ then
        ((2 * (Real.pi : ℂ) * Complex.I / (j ! : ℂ)) * iteratedDeriv j f μ) •
          LinearMap.toContinuousLinearMap ((A - μ • (1 : End ℂ V)) ^ j *
            hermiteSpectralProj A μ)
      else 0 := fun k hk j _ ↦ by
    rw [circleIntegral.integral_smul_const]
    by_cases hkμ : k = μ
    · subst hkμ
      have hcif := (hf.mono hball).circleIntegral_one_div_sub_center_pow_smul hr j
      have hcongr : (∮ z in C(k, r), f z * (z - k)⁻¹ ^ (j + 1)) =
          ∮ z in C(k, r), (1 / (z - k) ^ (j + 1)) • f z :=
        circleIntegral.integral_congr hr.le fun z _ ↦ by
          simp only [one_div, inv_pow, smul_eq_mul, mul_comm]
      rw [hcongr, hcif]
      simp only [↓reduceIte, smul_eq_mul]
    · have hdiff_cb :
          DifferentiableOn ℂ (fun z ↦ f z * (z - k)⁻¹ ^ (j + 1)) (closedBall μ r) :=
        (hf.mono hball).mul (((differentiableOn_id.sub (differentiableOn_const k)).inv
          fun z hz ↦ sub_ne_zero.mpr fun hzk ↦
            h_not_mem_cb k hk hkμ (by simpa [← hzk] using hz)).pow (j + 1))
      have hc_zero :=
        (hdiff_cb.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le
      rw [hc_zero, zero_smul]
      simp only [hkμ, ↓reduceIte]
  apply LinearMap.toContinuousLinearMap.injective
  rw [rieszDunfordIntegralAt_def]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(μ, r), f z • _root_.resolvent T z =
    LinearMap.toContinuousLinearMap
      (∑ j ∈ Finset.range (n μ), (iteratedDeriv j f μ / (j ! : ℂ)) •
        ((A - μ • (1 : End ℂ V)) ^ j * hermiteSpectralProj A μ))
  rw [circleIntegral.integral_congr hr.le h_eqOn, circleIntegral.integral_fun_sum hint_outer]
  have hsum_k : (∑ k ∈ s, ∮ z in C(μ, r), ∑ j ∈ Finset.range (n k),
        (f z * (z - k)⁻¹ ^ (j + 1)) •
          LinearMap.toContinuousLinearMap ((A - k • (1 : End ℂ V)) ^ j *
            hermiteSpectralProj A k)) =
      ∑ k ∈ s, ∑ j ∈ Finset.range (n k),
        if k = μ then
          ((2 * (Real.pi : ℂ) * Complex.I / (j ! : ℂ)) * iteratedDeriv j f μ) •
            LinearMap.toContinuousLinearMap ((A - μ • (1 : End ℂ V)) ^ j *
              hermiteSpectralProj A μ)
        else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [circleIntegral.integral_fun_sum fun j _ ↦ hint_term k hk j]
    exact Finset.sum_congr rfl fun j hj ↦ hterm_val k hk j hj
  rw [hsum_k]
  by_cases hμs : μ ∈ s
  · rw [Finset.sum_eq_single μ]
    · simp only [↓reduceIte, Finset.smul_sum, smul_smul, map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; field_simp [h2pi_ne]
    · intro k _ hkne; simp [hkne]
    · intro habs; exact (habs hμs).elim
  · have hn0 : n μ = 0 := rootMultiplicity_eq_zero ((mem_roots_toFinset_iff A μ).not.mp hμs)
    have hzero_s : (∑ k ∈ s, ∑ j ∈ Finset.range (n k),
        if k = μ then
          ((2 * (Real.pi : ℂ) * Complex.I / (j ! : ℂ)) * iteratedDeriv j f μ) •
            LinearMap.toContinuousLinearMap ((A - μ • (1 : End ℂ V)) ^ j *
              hermiteSpectralProj A μ)
        else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [show k ≠ μ from fun h ↦ hμs (h ▸ hk)]
    rw [hzero_s, smul_zero, hn0, Finset.range_zero, Finset.sum_empty, map_zero]

/-- **Spectral-projector Taylor expansion of the Riesz–Dunford functional calculus**:
$f(A) = \sum_{\mu} \sum_{j=0}^{n_\mu - 1} \frac{f^{(j)}(\mu)}{j!} (A - \mu I)^j E_\mu$. -/
theorem holoFuncCalc_eq_sum_iteratedDeriv_spectralProj [DecidableEq ℂ] (A : End ℂ V) {U : Set ℂ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {r : ℝ} (hr : 0 < r)
    (hball : ∀ μ, (minpoly ℂ A).IsRoot μ → closedBall μ r ⊆ U)
    (hsep : ∀ μ ν, (minpoly ℂ A).IsRoot μ → (minpoly ℂ A).IsRoot ν → μ ≠ ν → 2 * r < ‖μ - ν‖) :
    holoFuncCalc A f r =
      ∑ μ ∈ (minpoly ℂ A).roots.toFinset,
        ∑ j ∈ Finset.range ((minpoly ℂ A).rootMultiplicity μ),
          (iteratedDeriv j f μ / (j ! : ℂ)) •
            ((A - μ • (1 : End ℂ V)) ^ j * hermiteSpectralProj A μ) := by
  rw [holoFuncCalc_eq]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hμr : (minpoly ℂ A).IsRoot μ := (mem_roots_toFinset_iff A μ).mp hμ
  exact rieszDunfordIntegralAt_eq_sum_iteratedDeriv A hf hr (hball μ hμr)
    (fun ν hν hne ↦ by linarith [hsep μ ν hμr hν hne.symm])

private lemma prod_roots_eq_minpoly [DecidableEq ℂ] (A : End ℂ V) :
    ∏ ν ∈ (minpoly ℂ A).roots.toFinset, (X - C ν) ^ (minpoly ℂ A).rootMultiplicity ν =
      minpoly ℂ A := by
  have hm := minpoly.monic (LinearMap.isIntegral A)
  have hs : (minpoly ℂ A).Splits := IsAlgClosed.splits (minpoly ℂ A)
  conv_rhs => rw [hs.eq_prod_roots_of_monic hm]
  rw [Finset.prod_multiset_map_count]
  exact Finset.prod_congr rfl fun ν _ ↦ by rw [count_roots]

private lemma aeval_hermiteInterpolant_eq_sum_spectralProj [DecidableEq ℂ] (A : End ℂ V)
    (d : ℂ → ℕ → ℂ) :
    aeval A (hermiteInterpolant (minpoly ℂ A) d) =
      ∑ μ ∈ (minpoly ℂ A).roots.toFinset,
        ∑ j ∈ Finset.range ((minpoly ℂ A).rootMultiplicity μ),
          (d μ j / (j ! : ℂ)) • ((A - μ • (1 : End ℂ V)) ^ j * hermiteSpectralProj A μ) := by
  let s := (minpoly ℂ A).roots.toFinset
  let n := (minpoly ℂ A).rootMultiplicity
  let T : ℂ → ℂ[X] := fun μ ↦ ∑ j ∈ Finset.range (n μ), C (d μ j / (j ! : ℂ)) * (X - C μ) ^ j
  have h_interp := hermiteInterpolant_prod_eq_sum_lagrangeHermiteFactor s n d
  rw [prod_roots_eq_minpoly A] at h_interp
  rw [h_interp, map_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  let q_μ : ℂ[X] := ∏ ν ∈ s.erase μ, (X - C ν) ^ n ν
  have hdiv := modByMonic_add_div (T μ * lagrangeHermiteFactor s n μ) ((X - C μ) ^ n μ)
  have hrem : (T μ * lagrangeHermiteFactor s n μ %ₘ (X - C μ) ^ n μ) * q_μ =
      T μ * lagrangeHermiteFactor s n μ * q_μ -
        ((T μ * lagrangeHermiteFactor s n μ) /ₘ (X - C μ) ^ n μ) *
          ((X - C μ) ^ n μ * q_μ) := by
    linear_combination q_μ * hdiv
  have hprod : (X - C μ) ^ n μ * q_μ = minpoly ℂ A := by
    rw [← prod_roots_eq_minpoly A]
    exact Finset.mul_prod_erase s (fun ν ↦ (X - C ν) ^ n ν) hμ
  rw [hrem, hprod, map_sub, map_mul, map_mul (aeval A) _ (minpoly ℂ A), minpoly.aeval, mul_zero,
    sub_zero, ← map_mul, mul_assoc (T μ), map_mul]
  have hproj : aeval A (lagrangeHermiteFactor s n μ * q_μ) = hermiteSpectralProj A μ := by
    simp only [hermiteSpectralProj_eq, hμ, ↓reduceIte, s, n, q_μ]
  rw [hproj, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hX : aeval A (X - C μ) = A - μ • (1 : End ℂ V) := by
    simp [Algebra.algebraMap_eq_smul_one]
  simp only [map_mul, aeval_C, map_pow, hX, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]

/-- **Polynomial consistency of the Riesz–Dunford functional calculus**: for every polynomial
`q : ℂ[X]` and any positive isolating radius `r`,
`holoFuncCalc A (fun z ↦ q.eval z) r = Polynomial.aeval A q`. -/
theorem holoFuncCalc_poly (A : End ℂ V) (q : ℂ[X]) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ μ ν, (minpoly ℂ A).IsRoot μ → (minpoly ℂ A).IsRoot ν → μ ≠ ν → 2 * r < ‖μ - ν‖) :
    holoFuncCalc A (fun z ↦ q.eval z) r = aeval A q := by
  classical
  have hdiff : DifferentiableOn ℂ (fun z ↦ q.eval z) Set.univ := by fun_prop
  rw [holoFuncCalc_eq_sum_iteratedDeriv_spectralProj A hdiff hr (fun _ _ ↦ subset_univ _) hsep]
  have heq (μ : ℂ) (j : ℕ) :
      iteratedDeriv j (fun z ↦ q.eval z) μ = (derivative^[j] q).eval μ :=
    congrFun (q.iteratedDeriv j) μ
  simp_rw [heq]
  rw [← aeval_hermiteInterpolant_eq_sum_spectralProj A (fun μ j ↦ (derivative^[j] q).eval μ),
    ← aeval_eq_hermiteInterpolant_of_aeval_eq_zero (minpoly.monic (LinearMap.isIntegral A))
      (IsAlgClosed.splits (minpoly ℂ A)) (minpoly.aeval ℂ A) q]

/-- **Higham's Hermite Interpolation Theorem**: for any function `f` holomorphic on an open
set `U` and any isolating spectral radius `r > 0` with `closedBall μ r ⊆ U`, the Riesz–Dunford
operator `holoFuncCalc A f r` coincides with `Polynomial.aeval A` of the Hermite interpolating
polynomial of `f` modulo `minpoly ℂ A`. -/
theorem holoFuncCalc_eq_aeval_hermiteInterpolant (A : End ℂ V) {U : Set ℂ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {r : ℝ} (hr : 0 < r)
    (hball : ∀ μ, (minpoly ℂ A).IsRoot μ → closedBall μ r ⊆ U)
    (hsep : ∀ μ ν, (minpoly ℂ A).IsRoot μ → (minpoly ℂ A).IsRoot ν → μ ≠ ν → 2 * r < ‖μ - ν‖) :
    holoFuncCalc A f r =
      aeval A (hermiteInterpolant (minpoly ℂ A) (fun μ k ↦ iteratedDeriv k f μ)) := by
  classical
  rw [holoFuncCalc_eq_sum_iteratedDeriv_spectralProj A hf hr hball hsep,
    ← aeval_hermiteInterpolant_eq_sum_spectralProj]

/-- Canonical-radius form of Higham's Hermite interpolation theorem at
`isolatingSpectralRadius A U`. -/
theorem holoFuncCalc_isolatingSpectralRadius_eq_aeval_hermiteInterpolant (A : End ℂ V) {U : Set ℂ}
    (hU : IsOpen U) (hspec : ∀ μ, (minpoly ℂ A).IsRoot μ → μ ∈ U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    holoFuncCalc A f (isolatingSpectralRadius A U) =
      aeval A (hermiteInterpolant (minpoly ℂ A) (fun μ k ↦ iteratedDeriv k f μ)) :=
  holoFuncCalc_eq_aeval_hermiteInterpolant A hf (isolatingSpectralRadius_pos A U)
    (fun _ hμ ↦ closedBall_isolatingSpectralRadius_subset A hU hspec hμ)
    (fun _ _ hμ hν hne ↦ two_mul_isolatingSpectralRadius_lt A hU hspec hμ hν hne)

/-- **Riesz–Dunford integral formula for spectral projectors**: for every `μ : ℂ` and every
positive radius `r` separating `μ` from all other roots of `minpoly ℂ A`,
`hermiteSpectralProj A μ = rieszDunfordIntegralAt A (fun _ ↦ 1) μ r`. -/
theorem hermiteSpectralProj_eq_rieszDunfordIntegralAt (A : End ℂ V) (μ : ℂ) {r : ℝ} (hr : 0 < r)
    (hiso : ∀ ν, (minpoly ℂ A).IsRoot ν → ν ≠ μ → r < ‖μ - ν‖) :
    hermiteSpectralProj A μ = rieszDunfordIntegralAt A (fun _ ↦ 1) μ r := by
  rw [rieszDunfordIntegralAt_eq_sum_iteratedDeriv A (differentiableOn_const 1) hr (subset_univ _)
    hiso]
  by_cases hμ : (minpoly ℂ A).IsRoot μ
  · have hpos : 0 < (minpoly ℂ A).rootMultiplicity μ :=
      (rootMultiplicity_pos (minpoly.ne_zero (LinearMap.isIntegral A))).mpr hμ
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      simp [iteratedDeriv_const, hj0]
    · intro hmem
      exact (hmem (Finset.mem_range.mpr hpos)).elim
  · have hr0 : (minpoly ℂ A).rootMultiplicity μ = 0 := rootMultiplicity_eq_zero hμ
    rw [hermiteSpectralProj_of_not_isRoot hμ, hr0, Finset.range_zero, Finset.sum_empty]

/-- **Local Krylov Hermite interpolation theorem (restricted form)**: if `f` is holomorphic on an
open neighborhood `U_b` of the roots of
`m_b := minpoly ℂ (A.restrict (A.krylovSubmodule_mem_invtSubmodule b))` and `r > 0` isolates the
roots of `m_b` in `U_b`, then evaluating `holoFuncCalc (A|_{K_A(b)}) f r` at `b` equals
`Polynomial.aeval A (hermiteInterpolant m_b (fun μ k ↦ iteratedDeriv k f μ)) b`. -/
theorem holoFuncCalc_restrict_krylovSubmodule_apply (A : End ℂ V) (b : V) {Ub : Set ℂ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ub) {r : ℝ} (hr : 0 < r)
    (hball : ∀ μ,
      (minpoly ℂ (A.restrict (A.krylovSubmodule_mem_invtSubmodule b))).IsRoot μ →
        closedBall μ r ⊆ Ub)
    (hsep : ∀ μ ν,
      (minpoly ℂ (A.restrict (A.krylovSubmodule_mem_invtSubmodule b))).IsRoot μ →
      (minpoly ℂ (A.restrict (A.krylovSubmodule_mem_invtSubmodule b))).IsRoot ν →
      μ ≠ ν → 2 * r < ‖μ - ν‖) :
    ((holoFuncCalc (A.restrict (A.krylovSubmodule_mem_invtSubmodule b)) f r
        ⟨b, A.mem_krylovSubmodule_self b⟩ : A.krylovSubmodule b) : V) =
      aeval A
        (hermiteInterpolant (minpoly ℂ (A.restrict (A.krylovSubmodule_mem_invtSubmodule b)))
          (fun μ k ↦ iteratedDeriv k f μ)) b := by
  let hW := A.krylovSubmodule_mem_invtSubmodule b
  rw [holoFuncCalc_eq_aeval_hermiteInterpolant (A.restrict hW) hf hr hball hsep]
  exact coe_aeval_restrict_apply A hW _ ⟨b, A.mem_krylovSubmodule_self b⟩

/-- **Local Krylov Hermite interpolation theorem (global neighborhood form)**: when `f` is
holomorphic on an open neighborhood `U` of the roots of `minpoly ℂ A` and `r > 0` is an isolating
radius for `minpoly ℂ A` in `U`, `holoFuncCalc A f r b` agrees with the local Krylov Hermite
interpolant evaluated at `b`. -/
theorem holoFuncCalc_apply_eq_aeval_hermiteInterpolant_krylov (A : End ℂ V) (b : V) {U : Set ℂ}
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {r : ℝ} (hr : 0 < r)
    (hball : ∀ μ, (minpoly ℂ A).IsRoot μ → closedBall μ r ⊆ U)
    (hsep : ∀ μ ν, (minpoly ℂ A).IsRoot μ → (minpoly ℂ A).IsRoot ν → μ ≠ ν → 2 * r < ‖μ - ν‖) :
    holoFuncCalc A f r b =
      aeval A
        (hermiteInterpolant (minpoly ℂ (A.restrict (A.krylovSubmodule_mem_invtSubmodule b)))
          (fun μ k ↦ iteratedDeriv k f μ)) b := by
  let A_b : End ℂ (A.krylovSubmodule b) := A.restrict (A.krylovSubmodule_mem_invtSubmodule b)
  let m_b := minpoly ℂ A_b
  let d := fun μ k ↦ iteratedDeriv k f μ
  have hm_b_mon : m_b.Monic := minpoly.monic (LinearMap.isIntegral A_b)
  have hm_b_splits : m_b.Splits := IsAlgClosed.splits m_b
  have hm_b_dvd : m_b ∣ minpoly ℂ A := minpoly_restrict_krylovSubmodule_dvd_minpoly A b
  have hm_A_ne : minpoly ℂ A ≠ 0 := minpoly.ne_zero (LinearMap.isIntegral A)
  have hdvd_diff : m_b ∣ hermiteInterpolant (minpoly ℂ A) d - hermiteInterpolant m_b d := by
    rw [dvd_sub_iff_forall_eval_iterate_derivative_eq hm_b_mon hm_b_splits]
    intro μ j hj
    have hj_A : j < (minpoly ℂ A).rootMultiplicity μ :=
      hj.trans_le (rootMultiplicity_le_rootMultiplicity_of_dvd hm_A_ne hm_b_dvd μ)
    rw [eval_iterate_derivative_hermiteInterpolant (minpoly.monic (LinearMap.isIntegral A)) d hj_A,
      eval_iterate_derivative_hermiteInterpolant hm_b_mon d hj]
  have haev_sub : aeval A (hermiteInterpolant (minpoly ℂ A) d - hermiteInterpolant m_b d) b = 0 :=
    (minpoly_restrict_krylovSubmodule_dvd_iff A b _).mp hdvd_diff
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at haev_sub
  rw [holoFuncCalc_eq_aeval_hermiteInterpolant A hf hr hball hsep]
  exact haev_sub

end RieszDunford

/-! ### Non-diagonalizable 3 × 3 witness -/

section Witness

private def hermiteWitnessMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then 1 else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 2 then 2 else 0

private lemma hermiteWitnessMatrix_def :
    hermiteWitnessMatrix =
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 then 1 else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 2 then 2 else 0 := by
  rw [hermiteWitnessMatrix]

private lemma hermiteWitnessMatrix_apply (i j : Fin 3) :
    hermiteWitnessMatrix i j =
      if i = 0 then 1 else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 2 then 2 else 0 := by
  rw [hermiteWitnessMatrix_def, Matrix.of_apply]

private noncomputable def hermiteWitnessOp : End ℂ (EuclideanSpace ℂ (Fin 3)) :=
  Matrix.toEuclideanLin hermiteWitnessMatrix

private lemma hermiteWitnessOp_def :
    hermiteWitnessOp = Matrix.toEuclideanLin hermiteWitnessMatrix := by
  rw [hermiteWitnessOp]

private def witnessE1Matrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 2 then -1 else if i = 1 ∧ j = 1 then 1 else 0

private def witnessE2Matrix : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 2) then 1 else 0

private lemma hermiteWitnessOp_aeval (p : ℂ[X]) :
    aeval hermiteWitnessOp p = Matrix.toEuclideanLin (aeval hermiteWitnessMatrix p) := by
  have hpow (k : ℕ) : hermiteWitnessOp ^ k = Matrix.toEuclideanLin (hermiteWitnessMatrix ^ k) := by
    induction k with
    | zero =>
      ext x i
      fin_cases i <;> simp
    | succ k ih =>
      rw [pow_succ, ih, hermiteWitnessOp_def, pow_succ, _root_.Module.End.mul_eq_comp,
        ← Matrix.toLpLin_mul_same]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, map_add, hp₁, hp₂]
  | monomial k c =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul,
      map_smul, hpow k]

private lemma minpoly_hermiteWitnessOp :
    minpoly ℂ hermiteWitnessOp = (X - C 1) ^ 2 * (X - C 2) := by
  have hm : ((X - C (1 : ℂ)) ^ 2 * (X - C 2)).Monic :=
    ((monic_X_sub_C (1 : ℂ)).pow 2).mul (monic_X_sub_C 2)
  have haev_mat : aeval hermiteWitnessMatrix ((X - C (1 : ℂ)) ^ 2 * (X - C 2)) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hermiteWitnessMatrix_apply, Algebra.algebraMap_eq_smul_one, Matrix.mul_apply,
        Fin.sum_univ_three, sq]
  have hdvd : minpoly ℂ hermiteWitnessOp ∣ (X - C 1) ^ 2 * (X - C 2) := by
    refine minpoly.dvd ℂ hermiteWitnessOp ?_
    rw [hermiteWitnessOp_aeval, haev_mat, map_zero]
  have h1 : (X - C 1) ∣ minpoly ℂ hermiteWitnessOp := by
    rw [dvd_iff_isRoot, ← _root_.Module.End.hasEigenvalue_iff_isRoot]
    let v₁ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    refine _root_.Module.End.hasEigenvalue_of_hasEigenvector (x := v₁)
      ⟨_root_.Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦ by
        have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x 0) h
        simp [v₁] at h0⟩
    ext i
    fin_cases i <;> simp [v₁, hermiteWitnessOp_def, hermiteWitnessMatrix_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h2 : (X - C 2) ∣ minpoly ℂ hermiteWitnessOp := by
    rw [dvd_iff_isRoot, ← _root_.Module.End.hasEigenvalue_iff_isRoot]
    let v₂ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
    refine _root_.Module.End.hasEigenvalue_of_hasEigenvector (x := v₂)
      ⟨_root_.Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦ by
        have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x 0) h
        simp [v₂] at h0⟩
    ext i
    fin_cases i <;> simp [v₂, hermiteWitnessOp_def, hermiteWitnessMatrix_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hcop : IsCoprime (X - C (1 : ℂ)) (X - C 2) :=
    isCoprime_X_sub_C_of_isUnit_sub (by norm_num)
  have h12 : (X - C 1) * (X - C 2) ∣ minpoly ℂ hermiteWitnessOp := hcop.mul_dvd h1 h2
  have hm_ne : minpoly ℂ hermiteWitnessOp ≠ 0 :=
    minpoly.ne_zero (LinearMap.isIntegral hermiteWitnessOp)
  have hdeg_ge2 : 2 ≤ (minpoly ℂ hermiteWitnessOp).natDegree := by
    have hdeg12 : ((X - C (1 : ℂ)) * (X - C 2)).natDegree = 2 := by
      rw [(monic_X_sub_C (1 : ℂ)).natDegree_mul (monic_X_sub_C 2), natDegree_X_sub_C,
        natDegree_X_sub_C]
    exact hdeg12 ▸ natDegree_le_of_dvd h12 hm_ne
  have hdeg_ne2 : (minpoly ℂ hermiteWitnessOp).natDegree ≠ 2 := by
    intro hdeg2
    have heq2 : minpoly ℂ hermiteWitnessOp = (X - C 1) * (X - C 2) :=
      eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C (1 : ℂ)).mul (monic_X_sub_C 2))
        (minpoly.monic (LinearMap.isIntegral hermiteWitnessOp)) h12
        (by
          rw [hdeg2, (monic_X_sub_C (1 : ℂ)).natDegree_mul (monic_X_sub_C 2), natDegree_X_sub_C,
            natDegree_X_sub_C])
    have h0 : aeval hermiteWitnessOp ((X - C (1 : ℂ)) * (X - C 2)) = 0 := by
      rw [← heq2, minpoly.aeval]
    rw [hermiteWitnessOp_aeval] at h0
    have hmat0 : aeval hermiteWitnessMatrix ((X - C (1 : ℂ)) * (X - C 2)) = 0 :=
      Matrix.toEuclideanLin.injective (h0.trans (map_zero _).symm)
    have h01 := congrFun (congrFun hmat0 0) 1
    simp [hermiteWitnessMatrix_apply, Algebra.algebraMap_eq_smul_one, Matrix.mul_apply,
      Fin.sum_univ_three] at h01
    norm_num at h01
  have hdeg3 : ((X - C (1 : ℂ)) ^ 2 * (X - C 2)).natDegree ≤
      (minpoly ℂ hermiteWitnessOp).natDegree := by
    rw [((monic_X_sub_C (1 : ℂ)).pow 2).natDegree_mul (monic_X_sub_C 2), natDegree_pow,
      natDegree_X_sub_C, natDegree_X_sub_C]
    omega
  exact (eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (LinearMap.isIntegral hermiteWitnessOp)) hm hdvd hdeg3).symm

private lemma isRoot_minpoly_hermiteWitnessOp_iff (μ : ℂ) :
    (minpoly ℂ hermiteWitnessOp).IsRoot μ ↔ μ = 1 ∨ μ = 2 := by
  rw [minpoly_hermiteWitnessOp, IsRoot.def, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  simp [sub_eq_zero]

private lemma rootMultiplicity_minpoly_hermiteWitnessOp_one :
    (minpoly ℂ hermiteWitnessOp).rootMultiplicity 1 = 2 := by
  rw [minpoly_hermiteWitnessOp, mul_comm,
    rootMultiplicity_mul_X_sub_C_pow (monic_X_sub_C (2 : ℂ)).ne_zero,
    rootMultiplicity_eq_zero (by norm_num [IsRoot] : ¬ (X - C (2 : ℂ)).IsRoot 1), zero_add]

private lemma rootMultiplicity_minpoly_hermiteWitnessOp_two :
    (minpoly ℂ hermiteWitnessOp).rootMultiplicity 2 = 1 := by
  rw [minpoly_hermiteWitnessOp, show (X - C (2 : ℂ)) = (X - C 2) ^ 1 by ring,
    rootMultiplicity_mul_X_sub_C_pow ((monic_X_sub_C (1 : ℂ)).pow 2).ne_zero,
    rootMultiplicity_eq_zero (by norm_num [IsRoot] : ¬ ((X - C (1 : ℂ)) ^ 2).IsRoot 2),
    zero_add]

private lemma rootMultiplicity_minpoly_hermiteWitnessOp_cases {μ : ℂ} {j : ℕ}
    (hj : j < (minpoly ℂ hermiteWitnessOp).rootMultiplicity μ) :
    (μ = 1 ∧ (j = 0 ∨ j = 1)) ∨ (μ = 2 ∧ j = 0) := by
  have hm_ne : minpoly ℂ hermiteWitnessOp ≠ 0 :=
    minpoly.ne_zero (LinearMap.isIntegral hermiteWitnessOp)
  have hroot : (minpoly ℂ hermiteWitnessOp).IsRoot μ :=
    (rootMultiplicity_pos hm_ne).mp ((Nat.zero_le j).trans_lt hj)
  rcases (isRoot_minpoly_hermiteWitnessOp_iff μ).mp hroot with rfl | rfl
  · rw [rootMultiplicity_minpoly_hermiteWitnessOp_one] at hj; exact Or.inl ⟨rfl, by omega⟩
  · rw [rootMultiplicity_minpoly_hermiteWitnessOp_two] at hj; exact Or.inr ⟨rfl, by omega⟩

private lemma minpoly_hermiteWitnessOp_degree :
    (minpoly ℂ hermiteWitnessOp).degree = 3 := by
  have hm_ne : minpoly ℂ hermiteWitnessOp ≠ 0 :=
    minpoly.ne_zero (LinearMap.isIntegral hermiteWitnessOp)
  rw [degree_eq_natDegree hm_ne, minpoly_hermiteWitnessOp,
    ((monic_X_sub_C (1 : ℂ)).pow 2).natDegree_mul (monic_X_sub_C 2),
    natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C]
  rfl

private lemma hermiteWitnessOp_hsep {r : ℝ} (hr1 : 2 * r < 1) :
    ∀ μ ν, (minpoly ℂ hermiteWitnessOp).IsRoot μ →
      (minpoly ℂ hermiteWitnessOp).IsRoot ν → μ ≠ ν → 2 * r < ‖μ - ν‖ := by
  intro μ ν hμ hν hne
  rcases (isRoot_minpoly_hermiteWitnessOp_iff μ).mp hμ with rfl | rfl <;>
    rcases (isRoot_minpoly_hermiteWitnessOp_iff ν).mp hν with rfl | rfl
  · exact (hne rfl).elim
  · simpa [show (1 : ℂ) - 2 = -1 by norm_num] using hr1
  · simpa [show (2 : ℂ) - 1 = 1 by norm_num] using hr1
  · exact (hne rfl).elim

private lemma hermiteSpectralProj_hermiteWitnessOp_one :
    hermiteSpectralProj hermiteWitnessOp 1 =
      Matrix.toEuclideanLin (Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 2 then -1 else
          if i = 1 ∧ j = 1 then 1 else 0) ∧
      (hermiteSpectralProj hermiteWitnessOp 1).adjoint ≠
        hermiteSpectralProj hermiteWitnessOp 1 := by
  have h1_root : (minpoly ℂ hermiteWitnessOp).IsRoot 1 :=
    (isRoot_minpoly_hermiteWitnessOp_iff 1).mpr (Or.inl rfl)
  let p₁ : ℂ[X] := -X * (X - C 2)
  have hp₁_deg : p₁.degree < (minpoly ℂ hermiteWitnessOp).degree := by
    rw [minpoly_hermiteWitnessOp_degree]
    have hle : p₁.degree ≤ 2 := by
      rw [show p₁ = -(X * (X - C 2)) by ring, degree_neg]
      exact (degree_mul_le _ _).trans (by simp; norm_num)
    exact hle.trans_lt (by norm_num)
  have hp₁_interp : hermiteInterpolant (minpoly ℂ hermiteWitnessOp)
      (fun ν k ↦ if ν = 1 ∧ k = 0 then 1 else 0) = p₁ := by
    refine (eq_hermiteInterpolant_of_degree_lt
      (minpoly.monic (LinearMap.isIntegral hermiteWitnessOp))
      (IsAlgClosed.splits (minpoly ℂ hermiteWitnessOp)) hp₁_deg fun ν k hk ↦ ?_).symm
    rcases rootMultiplicity_minpoly_hermiteWitnessOp_cases hk with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · simp [p₁]; norm_num
    · simp [p₁, derivative_neg, derivative_mul, derivative_sub]; norm_num
    · simp [p₁]
  have hproj :
      hermiteSpectralProj hermiteWitnessOp 1 = Matrix.toEuclideanLin witnessE1Matrix := by
    rw [hermiteSpectralProj_eq_aeval_hermiteInterpolant hermiteWitnessOp h1_root, hp₁_interp,
      hermiteWitnessOp_aeval]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p₁, witnessE1Matrix, hermiteWitnessMatrix_apply, Algebra.algebraMap_eq_smul_one,
        Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  refine ⟨hproj, ?_⟩
  intro hadj
  rw [hproj, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hadj
  have hmat : Matrix.conjTranspose witnessE1Matrix = witnessE1Matrix :=
    Matrix.toEuclideanLin.injective hadj
  have h02 := congrFun (congrFun hmat 0) 2
  simp [witnessE1Matrix] at h02

private lemma hermiteSpectralProj_hermiteWitnessOp_two :
    hermiteSpectralProj hermiteWitnessOp 2 =
      Matrix.toEuclideanLin (Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 2) then 1 else 0) ∧
      (hermiteSpectralProj hermiteWitnessOp 2).adjoint ≠
        hermiteSpectralProj hermiteWitnessOp 2 := by
  have h2_root : (minpoly ℂ hermiteWitnessOp).IsRoot 2 :=
    (isRoot_minpoly_hermiteWitnessOp_iff 2).mpr (Or.inr rfl)
  let p₂ : ℂ[X] := (X - C 1) ^ 2
  have hp₂_deg : p₂.degree < (minpoly ℂ hermiteWitnessOp).degree := by
    rw [minpoly_hermiteWitnessOp_degree]
    have hle : p₂.degree ≤ 2 := by rw [degree_pow, degree_X_sub_C]; norm_num
    exact hle.trans_lt (by norm_num)
  have hp₂_interp : hermiteInterpolant (minpoly ℂ hermiteWitnessOp)
      (fun ν k ↦ if ν = 2 ∧ k = 0 then 1 else 0) = p₂ := by
    refine (eq_hermiteInterpolant_of_degree_lt
      (minpoly.monic (LinearMap.isIntegral hermiteWitnessOp))
      (IsAlgClosed.splits (minpoly ℂ hermiteWitnessOp)) hp₂_deg fun ν k hk ↦ ?_).symm
    rcases rootMultiplicity_minpoly_hermiteWitnessOp_cases hk with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · simp [p₂]
    · simp [p₂, sq, derivative_mul, derivative_sub]
    · simp [p₂]; norm_num
  have hproj :
      hermiteSpectralProj hermiteWitnessOp 2 = Matrix.toEuclideanLin witnessE2Matrix := by
    rw [hermiteSpectralProj_eq_aeval_hermiteInterpolant hermiteWitnessOp h2_root, hp₂_interp,
      hermiteWitnessOp_aeval]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p₂, witnessE2Matrix, hermiteWitnessMatrix_apply, Matrix.mul_apply,
        Fin.sum_univ_three, sq] <;> norm_num
  refine ⟨hproj, ?_⟩
  intro hadj
  rw [hproj, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint] at hadj
  have hmat : Matrix.conjTranspose witnessE2Matrix = witnessE2Matrix :=
    Matrix.toEuclideanLin.injective hadj
  have h02 := congrFun (congrFun hmat 0) 2
  simp [witnessE2Matrix] at h02

private lemma holoFuncCalc_hermiteWitnessOp_exp {r : ℝ} (hr0 : 0 < r) (hr1 : 2 * r < 1) :
    holoFuncCalc hermiteWitnessOp Complex.exp r =
      Matrix.toEuclideanLin (Matrix.of fun i j : Fin 3 ↦
        if i = 0 ∧ (j = 0 ∨ j = 1) then Complex.exp 1
        else if i = 0 ∧ j = 2 then Complex.exp 2 - Complex.exp 1
        else if i = 1 ∧ j = 1 then Complex.exp 1
        else if i = 2 ∧ j = 2 then Complex.exp 2
        else 0) := by
  rw [holoFuncCalc_eq_aeval_hermiteInterpolant hermiteWitnessOp
    Complex.differentiable_exp.differentiableOn hr0 (fun _ _ ↦ subset_univ _)
    (hermiteWitnessOp_hsep hr1)]
  let q : ℂ[X] := C (Complex.exp 1) * X + C (Complex.exp 2 - 2 * Complex.exp 1) * (X - C 1) ^ 2
  have hq_deg : q.degree < (minpoly ℂ hermiteWitnessOp).degree := by
    rw [minpoly_hermiteWitnessOp_degree]
    have h1 : (C (Complex.exp 1) * X).degree ≤ 1 := (degree_mul_le _ _).trans (by simp)
    have h2 : (C (Complex.exp 2 - 2 * Complex.exp 1) * (X - C 1) ^ 2).degree ≤ 2 := by
      refine (degree_mul_le _ _).trans ?_
      rw [degree_pow, degree_X_sub_C]
      exact (add_le_add degree_C_le le_rfl).trans (by norm_num)
    exact ((degree_add_le _ _).trans (max_le (h1.trans (by norm_num)) h2)).trans_lt
      (by norm_num)
  have hq_interp : hermiteInterpolant (minpoly ℂ hermiteWitnessOp)
      (fun μ k ↦ iteratedDeriv k Complex.exp μ) = q := by
    refine (eq_hermiteInterpolant_of_degree_lt
      (minpoly.monic (LinearMap.isIntegral hermiteWitnessOp))
      (IsAlgClosed.splits (minpoly ℂ hermiteWitnessOp)) hq_deg fun μ k hk ↦ ?_).symm
    have hcexp : iteratedDeriv k Complex.exp μ = Complex.exp μ := by
      simpa using congrFun (iteratedDeriv_cexp_const_mul k (1 : ℂ)) μ
    rw [hcexp]
    rcases rootMultiplicity_minpoly_hermiteWitnessOp_cases hk with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · simp [q]
    · simp [q, derivative_add, derivative_mul, sq, derivative_sub]
    · simp [q]; ring
  rw [hq_interp, hermiteWitnessOp_aeval]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [q, hermiteWitnessMatrix_apply, Algebra.algebraMap_eq_smul_one, Matrix.mul_apply,
      Fin.sum_univ_three, sq] <;> ring

private lemma krylov_holoFuncCalc_hermiteWitnessOp_exp {r : ℝ} (hr0 : 0 < r) (hr1 : 2 * r < 1) :
    let b : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    let hW := hermiteWitnessOp.krylovSubmodule_mem_invtSubmodule b
    let m_b := minpoly ℂ (hermiteWitnessOp.restrict hW)
    m_b = (X - C 1) ^ 2 ∧
      ((holoFuncCalc (hermiteWitnessOp.restrict hW) Complex.exp r
          ⟨b, hermiteWitnessOp.mem_krylovSubmodule_self b⟩ :
          hermiteWitnessOp.krylovSubmodule b) : EuclideanSpace ℂ (Fin 3)) =
        Complex.exp 1 • hermiteWitnessOp b ∧
      holoFuncCalc hermiteWitnessOp Complex.exp r b = Complex.exp 1 • hermiteWitnessOp b ∧
      Complex.exp 1 • hermiteWitnessOp b =
        WithLp.toLp 2 ![2 * Complex.exp 1, Complex.exp 1, 0] := by
  intro b hW m_b
  let A_b : End ℂ (hermiteWitnessOp.krylovSubmodule b) := hermiteWitnessOp.restrict hW
  have hb_step : aeval hermiteWitnessOp (X - C (1 : ℂ)) b = WithLp.toLp 2 ![1, 0, 0] := by
    ext i
    fin_cases i <;>
      simp [b, hermiteWitnessOp_def, hermiteWitnessMatrix_apply, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hb_ne : aeval hermiteWitnessOp (X - C (1 : ℂ)) b ≠ 0 := by
    intro h0
    have h0' := congrArg (fun x : EuclideanSpace ℂ (Fin 3) ↦ x 0) h0
    rw [hb_step] at h0'
    simp at h0'
  have hb_sq : aeval hermiteWitnessOp ((X - C (1 : ℂ)) ^ 2) b = 0 := by
    rw [sq, map_mul, mul_apply_eq_comp, hb_step]
    ext i
    fin_cases i <;>
      simp [hermiteWitnessOp_def, hermiteWitnessMatrix_apply, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hdvd : m_b ∣ (X - C 1) ^ 2 :=
    (minpoly_restrict_krylovSubmodule_dvd_iff hermiteWitnessOp b _).mpr hb_sq
  have hm_b_mon : m_b.Monic := minpoly.monic (LinearMap.isIntegral A_b)
  have hm_b_deg_le : m_b.natDegree ≤ 2 := by
    have hdeg2 : ((X - C (1 : ℂ)) ^ 2).natDegree = 2 := by
      rw [natDegree_pow, natDegree_X_sub_C]
    exact (natDegree_le_of_dvd hdvd ((monic_X_sub_C (1 : ℂ)).pow 2).ne_zero).trans hdeg2.le
  have hnt : Nontrivial (hermiteWitnessOp.krylovSubmodule b) := by
    refine ⟨⟨⟨b, hermiteWitnessOp.mem_krylovSubmodule_self b⟩, 0, fun h ↦ ?_⟩⟩
    have h0 :=
      congrArg (fun x : hermiteWitnessOp.krylovSubmodule b ↦ (x : EuclideanSpace ℂ (Fin 3)) 0) h
    simp [b] at h0
  have hm_b_pos : 0 < m_b.natDegree := LinearMap.natDegree_minpoly_pos A_b
  have hm_b_ne1 : m_b.natDegree ≠ 1 := by
    intro hdeg1
    obtain ⟨μ, hμ⟩ := (IsAlgClosed.splits m_b).exists_eval_eq_zero (by
      rw [degree_eq_natDegree hm_b_mon.ne_zero, hdeg1]; decide)
    have hroot_sq : ((X - C (1 : ℂ)) ^ 2).IsRoot μ :=
      eval_eq_zero_of_dvd_of_eval_eq_zero hdvd hμ
    have hμ1 : μ = 1 := by simpa [IsRoot, sub_eq_zero] using hroot_sq
    subst hμ1
    have hdvd1 : X - C (1 : ℂ) ∣ m_b := dvd_iff_isRoot.mpr hμ
    have hm_eq1 : m_b = X - C 1 :=
      eq_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C 1) hm_b_mon hdvd1
        (by rw [hdeg1, natDegree_X_sub_C])
    have haev1 : aeval hermiteWitnessOp (X - C (1 : ℂ)) b = 0 := by
      rw [← hm_eq1]; exact aeval_minpoly_restrict_krylovSubmodule_apply hermiteWitnessOp b
    exact hb_ne haev1
  have hm_b_eq : m_b = (X - C (1 : ℂ)) ^ 2 :=
    (eq_of_monic_of_dvd_of_natDegree_le hm_b_mon ((monic_X_sub_C (1 : ℂ)).pow 2) hdvd
      (by rw [natDegree_pow, natDegree_X_sub_C]; omega)).symm
  have hm_b_root_iff : ∀ μ : ℂ, m_b.IsRoot μ ↔ μ = 1 := fun μ ↦ by
    rw [hm_b_eq, IsRoot.def, eval_pow, eval_sub, eval_X, eval_C]
    simp [sub_eq_zero]
  have hm_b_r1 : m_b.rootMultiplicity 1 = 2 := by
    rw [hm_b_eq, rootMultiplicity_X_sub_C_pow]
  have hsep_b : ∀ μ ν, m_b.IsRoot μ → m_b.IsRoot ν → μ ≠ ν → 2 * r < ‖μ - ν‖ := by
    intro μ ν hμ hν hne
    rw [hm_b_root_iff] at hμ hν
    exact (hne (hμ.trans hν.symm)).elim
  let q_b : ℂ[X] := C (Complex.exp 1) * X
  have hq_b_deg : q_b.degree < m_b.degree := by
    rw [degree_eq_natDegree hm_b_mon.ne_zero, hm_b_eq, natDegree_pow, natDegree_X_sub_C]
    exact ((degree_mul_le _ _).trans (add_le_add degree_C_le degree_X_le)).trans_lt (by norm_num)
  have hq_b_interp : hermiteInterpolant m_b (fun μ k ↦ iteratedDeriv k Complex.exp μ) = q_b := by
    refine (eq_hermiteInterpolant_of_degree_lt hm_b_mon (IsAlgClosed.splits m_b)
      hq_b_deg fun μ k hk ↦ ?_).symm
    have hroot : m_b.IsRoot μ :=
      (rootMultiplicity_pos hm_b_mon.ne_zero).mp ((Nat.zero_le k).trans_lt hk)
    obtain rfl : μ = 1 := (hm_b_root_iff μ).mp hroot
    rw [hm_b_r1] at hk
    have hcexp : iteratedDeriv k Complex.exp 1 = Complex.exp 1 := by
      simpa using congrFun (iteratedDeriv_cexp_const_mul k (1 : ℂ)) 1
    rw [hcexp]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp [q_b]
    · simp [q_b, derivative_mul]
  have hqb_val : aeval hermiteWitnessOp q_b b = Complex.exp 1 • hermiteWitnessOp b := by
    simp [q_b, Algebra.algebraMap_eq_smul_one]
  have hloc : ((holoFuncCalc (hermiteWitnessOp.restrict hW) Complex.exp r
      ⟨b, hermiteWitnessOp.mem_krylovSubmodule_self b⟩ : hermiteWitnessOp.krylovSubmodule b) :
      EuclideanSpace ℂ (Fin 3)) = Complex.exp 1 • hermiteWitnessOp b := by
    rw [holoFuncCalc_restrict_krylovSubmodule_apply hermiteWitnessOp b
      Complex.differentiable_exp.differentiableOn hr0 (fun _ _ ↦ subset_univ _) hsep_b]
    change aeval hermiteWitnessOp
      (hermiteInterpolant m_b (fun μ k ↦ iteratedDeriv k Complex.exp μ)) b = _
    rw [hq_b_interp, hqb_val]
  have hglob :
      holoFuncCalc hermiteWitnessOp Complex.exp r b = Complex.exp 1 • hermiteWitnessOp b := by
    rw [holoFuncCalc_apply_eq_aeval_hermiteInterpolant_krylov hermiteWitnessOp b
      Complex.differentiable_exp.differentiableOn hr0 (fun _ _ ↦ subset_univ _)
      (hermiteWitnessOp_hsep hr1)]
    change aeval hermiteWitnessOp
      (hermiteInterpolant m_b (fun μ k ↦ iteratedDeriv k Complex.exp μ)) b = _
    rw [hq_b_interp, hqb_val]
  have heval_b : Complex.exp 1 • hermiteWitnessOp b =
      WithLp.toLp 2 ![2 * Complex.exp 1, Complex.exp 1, 0] := by
    ext i
    fin_cases i <;>
      simp [b, hermiteWitnessOp_def, hermiteWitnessMatrix_apply, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  exact ⟨hm_b_eq, hloc, hglob, heval_b⟩

/-- Non-diagonalizable $3 \times 3$ witness on `EuclideanSpace ℂ (Fin 3)` combining
`minpoly_hermiteWitnessOp`, projector algebra (`E₁`, `E₂`), non-self-adjointness, the
Riesz–Dunford matrix exponential, and local Krylov evaluation at `e₀ + e₁`. -/
example :
    minpoly ℂ hermiteWitnessOp = (X - C 1) ^ 2 * (X - C 2) ∧
      hermiteSpectralProj hermiteWitnessOp 1 ^ 2 = hermiteSpectralProj hermiteWitnessOp 1 ∧
      hermiteSpectralProj hermiteWitnessOp 2 ^ 2 = hermiteSpectralProj hermiteWitnessOp 2 ∧
      hermiteSpectralProj hermiteWitnessOp 1 * hermiteSpectralProj hermiteWitnessOp 2 = 0 ∧
      hermiteSpectralProj hermiteWitnessOp 1 + hermiteSpectralProj hermiteWitnessOp 2 = 1 ∧
      (hermiteSpectralProj hermiteWitnessOp 1).adjoint ≠
        hermiteSpectralProj hermiteWitnessOp 1 ∧
      (hermiteSpectralProj hermiteWitnessOp 2).adjoint ≠
        hermiteSpectralProj hermiteWitnessOp 2 ∧
      holoFuncCalc hermiteWitnessOp Complex.exp (1 / 4 : ℝ) =
        Matrix.toEuclideanLin (Matrix.of fun i j : Fin 3 ↦
          if i = 0 ∧ (j = 0 ∨ j = 1) then Complex.exp 1
          else if i = 0 ∧ j = 2 then Complex.exp 2 - Complex.exp 1
          else if i = 1 ∧ j = 1 then Complex.exp 1
          else if i = 2 ∧ j = 2 then Complex.exp 2
          else 0) ∧
      holoFuncCalc hermiteWitnessOp Complex.exp (1 / 4 : ℝ) (WithLp.toLp 2 ![1, 1, 0]) =
        WithLp.toLp 2 ![2 * Complex.exp 1, Complex.exp 1, 0] := by
  have hr0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hr1 : (2 : ℝ) * (1 / 4) < 1 := by norm_num
  have h1 := hermiteSpectralProj_hermiteWitnessOp_one
  have h2 := hermiteSpectralProj_hermiteWitnessOp_two
  have hsum : hermiteSpectralProj hermiteWitnessOp 1 +
      hermiteSpectralProj hermiteWitnessOp 2 = 1 := by
    rw [h1.1, h2.1, ← map_add]
    ext x i
    fin_cases i <;>
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hkry := krylov_holoFuncCalc_hermiteWitnessOp_exp hr0 hr1
  refine ⟨minpoly_hermiteWitnessOp, ?_, ?_,
    hermiteSpectralProj_mul_of_ne hermiteWitnessOp (by norm_num), hsum, h1.2, h2.2,
    holoFuncCalc_hermiteWitnessOp_exp hr0 hr1, hkry.2.2.1.trans hkry.2.2.2⟩
  · rw [sq, hermiteSpectralProj_mul_self]
  · rw [sq, hermiteSpectralProj_mul_self]

end Witness

end PaperLib.Module.End

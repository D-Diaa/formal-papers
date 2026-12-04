/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.HigherOrderMonotone.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Smooth Mollification of Higher-Order Monotone Functions

This module develops smooth compactly supported mollification of higher-order monotone
(`n`-increasing and `n`-decreasing) real-valued functions on intervals and open subsets of `ℝ`:

1. **Unit mollifiers, canonical witness, and rescaled kernels**: smooth nonnegative kernels
   `PaperLib.Function.IsUnitMollifier` supported in `[-1, 1]` with unit integral, global
   derivative bounds, canonical bump witness `PaperLib.Function.stdUnitMollifier`, and
   `PaperLib.Function.rescaledMollifier`.
2. **Inner `ε`-eroded sets and local/cutoff convolutions**: set erosion
   `PaperLib.Function.erodedSet`, interval formulas, compact exhaustion,
   `PaperLib.Function.localMollify`, `PaperLib.Function.cutoffMollify`, and interior agreement on
   `[a₀ + ε, b₀ - ε]`.
3. **Boundary non-integrability witness**: exact divided difference `(-1) ^ n / ∏ i, x i` for
   `t ↦ t⁻¹` (`PaperLib.Lagrange.dividedDiff_inv`) and the continuous `n`-increasing
   non-integrable profile `t ↦ (-1) ^ n * t⁻¹` on `(0, 1)`.
4. **Smoothness and preservation of higher-order monotonicity**: preservation under nonnegative
   translation kernels, global `C^∞` regularity and differentiation under the integral sign for
   `PaperLib.Function.cutoffMollify`, interior `C^∞` regularity for
   `PaperLib.Function.localMollify`, and monotonicity on eroded sets.
5. **Uniform compact approximation and derivative commutation**: uniform convergence on compact
   interior subsets as `ε → 0⁺` and iterated derivative commutation via integration by parts.

## Main definitions

* `PaperLib.Function.IsUnitMollifier`: predicate for `C^∞`, nonnegative, compactly supported
  unit-mass mollifiers in `[-1, 1]`.
* `PaperLib.Function.stdUnitMollifier`: canonical smooth unit mollifier normalized from
  `ContDiffBump`.
* `PaperLib.Function.rescaledMollifier`: scale-`ε` rescaled mollifier `s ↦ ε⁻¹ * η (s / ε)`.
* `PaperLib.Function.erodedSet`: two-point `ε`-eroded set `{t | t - ε ∈ I ∧ t + ε ∈ I}` (equal to
  `{t | [t - ε, t + ε] ⊆ I}` when `I` is order-connected and `0 ≤ ε`).
* `PaperLib.Function.localMollify`: local convolution over `[-ε, ε]`.
* `PaperLib.Function.cutoffMollify`: compact-cutoff convolution over `[a₀, b₀]`.

## Main results

* `PaperLib.Function.stdUnitMollifier_def`, `PaperLib.Function.isUnitMollifier_stdUnitMollifier`:
  definitional unfolding and verification of the canonical unit mollifier.
* `PaperLib.Function.IsUnitMollifier.cutoffMollify_eq_localMollify`: interior agreement of cutoff
  and local mollifications on `[a₀ + ε, b₀ - ε]`.
* `PaperLib.Lagrange.dividedDiff_inv`,
  `PaperLib.Function.isNIncreasingOn_Ioo_neg_one_pow_mul_inv`,
  `PaperLib.Function.not_integrableOn_Ioo_neg_one_pow_mul_inv`,
  `PaperLib.Function.exists_continuousOn_isNIncreasingOn_not_integrableOn_Ioo`:
  boundary non-integrability witness on `(0, 1)`.
* `PaperLib.Function.IsNIncreasingOn.intervalIntegral_mul_sub`,
  `PaperLib.Function.IsUnitMollifier.contDiff_cutoffMollify`,
  `PaperLib.Function.IsUnitMollifier.iteratedDeriv_cutoffMollify`,
  `PaperLib.Function.IsUnitMollifier.isNIncreasingOn_cutoffMollify`,
  `PaperLib.Function.IsUnitMollifier.contDiffOn_interior_localMollify`,
  `PaperLib.Function.IsUnitMollifier.contDiffOn_localMollify`,
  `PaperLib.Function.IsUnitMollifier.isNIncreasingOn_localMollify`:
  smoothness and preservation of higher-order monotonicity.
* `PaperLib.Function.IsUnitMollifier.tendstoUniformlyOn_localMollify`,
  `PaperLib.Function.IsUnitMollifier.tendstoUniformlyOn_cutoffMollify`,
  `PaperLib.Function.IsUnitMollifier.iteratedDeriv_cutoffMollify_eq_cutoffMollify_iteratedDeriv`,
  `PaperLib.Function.IsUnitMollifier.iteratedDeriv_localMollify_eq_localMollify_iteratedDeriv`,
  and the `iteratedDerivWithin` commutation theorem
`PaperLib.Function.IsUnitMollifier.iteratedDeriv_cutoffMollify_eq_cutoffMollify_iteratedDerivWithin`
  for uniform compact approximation and derivative commutation.

## References

* Giovanni Leoni, *A First Course in Sobolev Spaces*, American Mathematical Society, 2017,
  DOI: 10.1090/gsm/181.
* Lawrence C. Evans and Ronald F. Gariepy, *Measure Theory and Fine Properties of Functions,
  Revised Edition*, CRC Press, 2015, DOI: 10.1201/b18333.
* Constantin P. Niculescu and Lars-Erik Persson, *Convex Functions and Their Applications*,
  Springer, Cham, 2018, DOI: 10.1007/978-3-319-78337-6.
* Peter Bullen, *A criterion for n-convexity*, Pacific Journal of Mathematics 36 (1971), 81–98,
  DOI: 10.2140/pjm.1971.36.81.
* Josip E. Pečarić, Frank Proschan, and Yung Liang Tong, *Convex Functions, Partial Orderings,
  and Statistical Applications*, Academic Press, 1992, DOI: 10.1016/s0076-5392(08)x6162-4.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Pointwise Topology

namespace PaperLib.Lagrange

open _root_.Lagrange

/-- For any field `F` and pairwise distinct nonzero nodes `x : Fin (n + 1) → F`, the `(n + 1)`-point
divided difference of `t ↦ t⁻¹` equals `(-1) ^ n / ∏ i, x i`. -/
theorem dividedDiff_inv {F : Type*} [Field F] {n : ℕ} {x : Fin (n + 1) → F}
    (hx : _root_.Function.Injective x) (hx0 : ∀ i, x i ≠ 0) :
    dividedDiff x (fun t ↦ t⁻¹) = (-1 : F) ^ n / ∏ i, x i := by
  induction n with
  | zero => rw [dividedDiff_fin_one, Fin.prod_univ_one, pow_zero, one_div]
  | succ n ih =>
    have hsub : x (Fin.last (n + 1)) - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne Fin.last_pos.ne')
    have hfull_ne : ∏ i : Fin (n + 2), x i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx0 i
    have hrec := sub_mul_dividedDiff_tail_init hx (fun t : F ↦ t⁻¹)
    rw [ih (x := Fin.tail x) (hx.comp (Fin.succ_injective _)) (fun i ↦ hx0 i.succ),
      ih (x := Fin.init x) (hx.comp (Fin.castSucc_injective _)) (fun i ↦ hx0 i.castSucc)] at hrec
    have hmul : (x (Fin.last (n + 1)) - x 0) * dividedDiff x (fun t ↦ t⁻¹) *
        ∏ i : Fin (n + 2), x i = (x (Fin.last (n + 1)) - x 0) * (-1 : F) ^ (n + 1) := by
      rw [hrec, sub_mul]
      have h1 : ((-1 : F) ^ n / ∏ i : Fin (n + 1), Fin.tail x i) * ∏ i : Fin (n + 2), x i =
          (-1 : F) ^ n * x 0 := by
        dsimp [Fin.tail]; rw [Fin.prod_univ_succ x]
        have hne : ∏ i : Fin (n + 1), x i.succ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx0 _
        field_simp [hne]
      have h2 : ((-1 : F) ^ n / ∏ i : Fin (n + 1), Fin.init x i) * ∏ i : Fin (n + 2), x i =
          (-1 : F) ^ n * x (Fin.last (n + 1)) := by
        dsimp [Fin.init]; rw [Fin.prod_univ_castSucc x]
        have hne : ∏ i : Fin (n + 1), x i.castSucc ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hx0 _
        field_simp [hne]
      rw [h1, h2, pow_succ]; ring
    rw [eq_div_iff hfull_ne]; exact mul_left_cancel₀ hsub (by linear_combination hmul)

end PaperLib.Lagrange

namespace PaperLib.Function

section Helpers

private lemma contDiff_top_iteratedDeriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m φ) := by
  induction m with
  | zero => simpa using hφ
  | succ m ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

private lemma iteratedDeriv_eq_zero_of_notMem_tsupport {φ : ℝ → ℝ} (m : ℕ) {s : ℝ}
    (hs : s ∉ tsupport φ) : iteratedDeriv m φ s = 0 := by
  have hzero_on : ∀ x ∈ (tsupport φ)ᶜ, iteratedDeriv m φ x = 0 := by
    induction m with
    | zero => exact fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx
    | succ m ih =>
      intro x hx; rw [iteratedDeriv_succ, (Filter.eventuallyEq_of_mem
        ((isClosed_tsupport φ).isOpen_compl.mem_nhds hx) fun y hy ↦ ih y hy).deriv_eq, deriv_const]
  exact hzero_on s hs

private lemma exists_norm_iteratedDeriv_le_of_hasCompactSupport {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : HasCompactSupport φ) (m : ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, ‖iteratedDeriv m φ s‖ ≤ C := by
  obtain ⟨C, hC⟩ := hsupp.isCompact.exists_bound_of_continuousOn
    (contDiff_top_iteratedDeriv hφ m).continuous.continuousOn
  refine ⟨max C 0, fun s ↦ ?_⟩; by_cases hs : s ∈ tsupport φ
  · exact (hC s hs).trans (le_max_left C 0)
  · simp [iteratedDeriv_eq_zero_of_notMem_tsupport m hs, le_max_right C 0]

private lemma eventuallyEq_iteratedDeriv {f g : ℝ → ℝ} {x : ℝ} (hfg : f =ᶠ[𝓝 x] g) (m : ℕ) :
    iteratedDeriv m f =ᶠ[𝓝 x] iteratedDeriv m g := by
  induction m with
  | zero => simpa using hfg
  | succ m ih => rw [iteratedDeriv_succ, iteratedDeriv_succ]; exact ih.deriv

end Helpers

section UnitMollifier

variable {η : ℝ → ℝ}

/-- A kernel `η : ℝ → ℝ` is a **unit mollifier** if it is smooth (`C^∞`), pointwise nonnegative,
supported inside `[-1, 1]`, and normalized so that `∫ s in (-1)..1, η s = 1`. -/
@[expose] def IsUnitMollifier (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ s, 0 ≤ η s) ∧ _root_.Function.support η ⊆ Set.Icc (-1) 1 ∧
    ∫ s in (-1 : ℝ)..1, η s = 1

/-- Definitional equation for `PaperLib.Function.IsUnitMollifier`. -/
theorem isUnitMollifier_def (η : ℝ → ℝ) :
    IsUnitMollifier η = (ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ s, 0 ≤ η s) ∧
      _root_.Function.support η ⊆ Set.Icc (-1) 1 ∧ ∫ s in (-1 : ℝ)..1, η s = 1) := rfl

/-- Equivalence unfolding `PaperLib.Function.IsUnitMollifier`. -/
theorem isUnitMollifier_iff :
    IsUnitMollifier η ↔ ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ s, 0 ≤ η s) ∧
      _root_.Function.support η ⊆ Set.Icc (-1) 1 ∧ ∫ s in (-1 : ℝ)..1, η s = 1 := Iff.rfl

/-- Smoothness (`C^∞`) of a unit mollifier. -/
theorem IsUnitMollifier.contDiff (hη : IsUnitMollifier η) : ContDiff ℝ (⊤ : ℕ∞) η := hη.1

/-- Continuity of a unit mollifier. -/
theorem IsUnitMollifier.continuous (hη : IsUnitMollifier η) : Continuous η := hη.contDiff.continuous

/-- Pointwise nonnegativity of a unit mollifier. -/
theorem IsUnitMollifier.nonneg (hη : IsUnitMollifier η) (s : ℝ) : 0 ≤ η s := hη.2.1 s

/-- The open support of a unit mollifier is contained in `[-1, 1]`. -/
theorem IsUnitMollifier.support_subset_Icc (hη : IsUnitMollifier η) :
    _root_.Function.support η ⊆ Set.Icc (-1) 1 := hη.2.2.1

/-- Unit interval-integral normalization `∫ s in (-1)..1, η s = 1` of a unit mollifier. -/
theorem IsUnitMollifier.intervalIntegral_eq_one (hη : IsUnitMollifier η) :
    ∫ s in (-1 : ℝ)..1, η s = 1 := hη.2.2.2

/-- A unit mollifier vanishes outside `[-1, 1]`. -/
theorem IsUnitMollifier.eq_zero_of_notMem_Icc (hη : IsUnitMollifier η) {s : ℝ}
    (hs : s ∉ Set.Icc (-1) 1) : η s = 0 := by by_contra hne; exact hs (hη.support_subset_Icc hne)

/-- A unit mollifier vanishes strictly to the left of `-1`. -/
theorem IsUnitMollifier.eq_zero_of_lt_neg_one (hη : IsUnitMollifier η) {s : ℝ} (hs : s < -1) :
    η s = 0 := hη.eq_zero_of_notMem_Icc fun h ↦ hs.not_ge h.1

/-- A unit mollifier vanishes strictly to the right of `1`. -/
theorem IsUnitMollifier.eq_zero_of_one_lt (hη : IsUnitMollifier η) {s : ℝ} (hs : 1 < s) : η s = 0 :=
  hη.eq_zero_of_notMem_Icc fun h ↦ hs.not_ge h.2

/-- Every unit mollifier has compact topological support. -/
theorem IsUnitMollifier.hasCompactSupport (hη : IsUnitMollifier η) : HasCompactSupport η :=
  HasCompactSupport.intro isCompact_Icc fun _ hx ↦ hη.eq_zero_of_notMem_Icc hx

/-- Every unit mollifier is Lebesgue integrable on `ℝ`. -/
theorem IsUnitMollifier.integrable (hη : IsUnitMollifier η) : Integrable η volume :=
  hη.continuous.integrable_of_hasCompactSupport hη.hasCompactSupport

/-- Global unit-mass normalization `∫ s, η s = 1` of a unit mollifier over `ℝ`. -/
theorem IsUnitMollifier.integral_eq_one (hη : IsUnitMollifier η) : ∫ s, η s = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hs ↦ hη.eq_zero_of_notMem_Icc hs,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact hη.intervalIntegral_eq_one

/-- Every iterated derivative of a unit mollifier is globally bounded on `ℝ`. -/
theorem IsUnitMollifier.exists_norm_iteratedDeriv_le (hη : IsUnitMollifier η) (m : ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, ‖iteratedDeriv m η s‖ ≤ C :=
  exists_norm_iteratedDeriv_le_of_hasCompactSupport hη.contDiff hη.hasCompactSupport m

/-- Constructor for `PaperLib.Function.IsUnitMollifier` from support in `(-1, 1)`. -/
theorem IsUnitMollifier.of_support_subset_Ioo (hcd : ContDiff ℝ (⊤ : ℕ∞) η) (hnn : ∀ s, 0 ≤ η s)
    (hsupp : _root_.Function.support η ⊆ Set.Ioo (-1) 1) (hint : ∫ s in (-1 : ℝ)..1, η s = 1) :
    IsUnitMollifier η := ⟨hcd, hnn, hsupp.trans Set.Ioo_subset_Icc_self, hint⟩

/-- Canonical smooth unit mollifier on `ℝ` normalized from `ContDiffBump`. -/
noncomputable def stdUnitMollifier : ℝ → ℝ :=
  (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)).normed volume

/-- Unapplied definitional equation for `PaperLib.Function.stdUnitMollifier`. -/
theorem stdUnitMollifier_def :
    stdUnitMollifier =
      (⟨1 / 2, 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)).normed volume := by
  rfl

/-- The open support of `PaperLib.Function.stdUnitMollifier` is `(-1, 1)`. -/
theorem support_stdUnitMollifier : _root_.Function.support stdUnitMollifier = Set.Ioo (-1) 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  change _root_.Function.support (b.normed volume) = Set.Ioo (-1) 1
  rw [b.support_normed_eq, Real.ball_eq_Ioo]; simp [b]

/-- `PaperLib.Function.stdUnitMollifier` is a smooth unit mollifier. -/
theorem isUnitMollifier_stdUnitMollifier : IsUnitMollifier stdUnitMollifier := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine IsUnitMollifier.of_support_subset_Ioo b.contDiff_normed b.nonneg_normed
    support_stdUnitMollifier.subset ?_
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
      by_contra hne; exact hs (Set.Ioo_subset_Icc_self (support_stdUnitMollifier ▸ hne))]
  exact b.integral_normed

/-- The identically zero function is not a unit mollifier. -/
theorem not_isUnitMollifier_zero : ¬ IsUnitMollifier 0 := by
  intro h; have hint := h.intervalIntegral_eq_one; simp at hint

/-- There exists a smooth unit mollifier on `ℝ`. -/
theorem exists_isUnitMollifier : ∃ η : ℝ → ℝ, IsUnitMollifier η :=
  ⟨stdUnitMollifier, isUnitMollifier_stdUnitMollifier⟩

/-- There exists a function on `ℝ` that is not a unit mollifier. -/
theorem exists_not_isUnitMollifier : ∃ η : ℝ → ℝ, ¬ IsUnitMollifier η :=
  ⟨0, not_isUnitMollifier_zero⟩

/-- The scale-`ε` rescaled mollifier `η_ε(s) = ε⁻¹ * η(s / ε)`. -/
@[expose] noncomputable def rescaledMollifier (η : ℝ → ℝ) (ε : ℝ) (s : ℝ) : ℝ := ε⁻¹ * η (s / ε)

/-- Unapplied definitional equation for `PaperLib.Function.rescaledMollifier`. -/
theorem rescaledMollifier_def (η : ℝ → ℝ) (ε : ℝ) :
    rescaledMollifier η ε = fun s ↦ ε⁻¹ * η (s / ε) := rfl

/-- Pointwise evaluation of `PaperLib.Function.rescaledMollifier`. -/
@[grind =] theorem rescaledMollifier_apply (η : ℝ → ℝ) (ε s : ℝ) :
    rescaledMollifier η ε s = ε⁻¹ * η (s / ε) := rfl

/-- At unit scale `ε = 1`, `PaperLib.Function.rescaledMollifier η 1` equals `η`. -/
@[simp] theorem rescaledMollifier_one (η : ℝ → ℝ) : rescaledMollifier η 1 = η := by
  ext s; simp [rescaledMollifier_apply]

/-- Rescaling preserves `C^∞` smoothness of `η` at every real scale `ε`. -/
theorem contDiff_rescaledMollifier (hη : ContDiff ℝ (⊤ : ℕ∞) η) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (rescaledMollifier η ε) := by
  simp only [rescaledMollifier_def, div_eq_mul_inv]
  exact contDiff_const.mul (hη.comp (contDiff_id.mul contDiff_const))

/-- For a unit mollifier `η`, `rescaledMollifier η ε` is `C^∞` on `ℝ`. -/
theorem IsUnitMollifier.contDiff_rescaledMollifier (hη : IsUnitMollifier η) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (rescaledMollifier η ε) :=
  PaperLib.Function.contDiff_rescaledMollifier hη.contDiff ε

/-- For a unit mollifier `η`, `rescaledMollifier η ε` is continuous on `ℝ`. -/
theorem IsUnitMollifier.continuous_rescaledMollifier (hη : IsUnitMollifier η) (ε : ℝ) :
    Continuous (rescaledMollifier η ε) := (hη.contDiff_rescaledMollifier ε).continuous

/-- For `0 < ε`, `rescaledMollifier η ε` is pointwise nonnegative. -/
theorem IsUnitMollifier.rescaledMollifier_nonneg (hη : IsUnitMollifier η) {ε : ℝ} (hε : 0 < ε)
    (s : ℝ) : 0 ≤ rescaledMollifier η ε s := mul_nonneg (inv_nonneg.mpr hε.le) (hη.nonneg (s / ε))

/-- For `0 < ε`, the open support of `rescaledMollifier η ε` is contained in `[-ε, ε]`. -/
theorem IsUnitMollifier.support_rescaledMollifier_subset_Icc (hη : IsUnitMollifier η) {ε : ℝ}
    (hε : 0 < ε) : _root_.Function.support (rescaledMollifier η ε) ⊆ Set.Icc (-ε) ε := by
  intro s hs
  obtain ⟨hlo, hhi⟩ := hη.support_subset_Icc
    (show s / ε ∈ _root_.Function.support η from fun h0 ↦
      hs (by simp [rescaledMollifier_apply, h0]))
  have hlo' : (-1 : ℝ) * ε ≤ s := (le_div_iff₀ hε).mp hlo
  have hhi' : s ≤ 1 * ε := (div_le_iff₀ hε).mp hhi
  exact ⟨by linarith, by linarith⟩

/-- For `0 < ε`, `rescaledMollifier η ε` vanishes outside `[-ε, ε]`. -/
theorem IsUnitMollifier.rescaledMollifier_eq_zero_of_notMem_Icc (hη : IsUnitMollifier η) {ε : ℝ}
    (hε : 0 < ε) {s : ℝ} (hs : s ∉ Set.Icc (-ε) ε) : rescaledMollifier η ε s = 0 := by
  by_contra hne; exact hs (hη.support_rescaledMollifier_subset_Icc hε hne)

/-- For `0 < ε`, `rescaledMollifier η ε` has compact topological support. -/
theorem IsUnitMollifier.hasCompactSupport_rescaledMollifier (hη : IsUnitMollifier η) {ε : ℝ}
    (hε : 0 < ε) : HasCompactSupport (rescaledMollifier η ε) :=
  HasCompactSupport.intro isCompact_Icc fun _ hs ↦ hη.rescaledMollifier_eq_zero_of_notMem_Icc hε hs

/-- For `0 < ε`, every iterated derivative of `rescaledMollifier η ε` is globally bounded on `ℝ`. -/
theorem IsUnitMollifier.exists_norm_iteratedDeriv_rescaledMollifier_le (hη : IsUnitMollifier η)
    {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, ‖iteratedDeriv m (rescaledMollifier η ε) s‖ ≤ C :=
  exists_norm_iteratedDeriv_le_of_hasCompactSupport (hη.contDiff_rescaledMollifier ε)
    (hη.hasCompactSupport_rescaledMollifier hε) m

/-- For `0 < ε`, `∫ s in (-ε)..ε, rescaledMollifier η ε s = 1`. -/
theorem IsUnitMollifier.intervalIntegral_rescaledMollifier_eq_one (hη : IsUnitMollifier η) {ε : ℝ}
    (hε : 0 < ε) : ∫ s in (-ε)..ε, rescaledMollifier η ε s = 1 := by
  simp only [rescaledMollifier_apply]
  rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.inv_smul_integral_comp_div, neg_div, div_self hε.ne']
  exact hη.intervalIntegral_eq_one

/-- For `0 < ε`, `∫ s, rescaledMollifier η ε s = 1`. -/
theorem IsUnitMollifier.integral_rescaledMollifier_eq_one (hη : IsUnitMollifier η) {ε : ℝ}
    (hε : 0 < ε) : ∫ s, rescaledMollifier η ε s = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hs ↦ hη.rescaledMollifier_eq_zero_of_notMem_Icc hε hs),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -ε ≤ ε)]
  exact hη.intervalIntegral_rescaledMollifier_eq_one hε

end UnitMollifier

section ErodedSetAndOperators

/-- The **two-point `ε`-eroded set** `I_ε = {t ∈ ℝ | t - ε ∈ I ∧ t + ε ∈ I}` of `I : Set ℝ`.
When `I` is order-connected and `0 ≤ ε`, this coincides with the inner `ε`-erosion
`{t ∈ ℝ | Set.Icc (t - ε) (t + ε) ⊆ I}` (see `mem_erodedSet_iff_Icc_subset`). -/
@[expose] def erodedSet (I : Set ℝ) (ε : ℝ) : Set ℝ := {t : ℝ | t - ε ∈ I ∧ t + ε ∈ I}

/-- Definitional equation for `PaperLib.Function.erodedSet`. -/
theorem erodedSet_def (I : Set ℝ) (ε : ℝ) : erodedSet I ε = {t : ℝ | t - ε ∈ I ∧ t + ε ∈ I} := rfl

/-- Membership characterization for `PaperLib.Function.erodedSet`. -/
@[grind =] theorem mem_erodedSet_iff {I : Set ℝ} {ε t : ℝ} :
    t ∈ erodedSet I ε ↔ t - ε ∈ I ∧ t + ε ∈ I := Iff.rfl

/-- Pointwise-translate characterization `erodedSet I ε = (I - {ε}) ∩ (I + {ε})`. -/
theorem erodedSet_eq_sub_inter_add (I : Set ℝ) (ε : ℝ) :
    erodedSet I ε = (I - ({ε} : Set ℝ)) ∩ (I + ({ε} : Set ℝ)) := by
  ext t; simp only [mem_erodedSet_iff, Set.mem_inter_iff, Set.mem_sub, Set.mem_add,
    Set.mem_singleton_iff, exists_eq_left]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨t + ε, h2, by ring⟩, ⟨t - ε, h1, by ring⟩⟩, ?_⟩
  rintro ⟨⟨a, ha, ha_eq⟩, ⟨b, hb, hb_eq⟩⟩
  exact ⟨by convert hb using 1; linarith, by convert ha using 1; linarith⟩

/-- Eroding by `0` leaves any set unchanged. -/
@[simp] theorem erodedSet_zero (I : Set ℝ) : erodedSet I 0 = I := by
  ext t; simp [mem_erodedSet_iff]

/-- Eroding by `-ε` coincides with eroding by `ε`. -/
@[simp] theorem erodedSet_neg (I : Set ℝ) (ε : ℝ) : erodedSet I (-ε) = erodedSet I ε := by
  ext t; simp [mem_erodedSet_iff, sub_neg_eq_add, ← sub_eq_add_neg, and_comm]

/-- Eroding the empty set yields the empty set. -/
@[simp] theorem erodedSet_empty (ε : ℝ) : erodedSet ∅ ε = ∅ := by
  ext t; simp [mem_erodedSet_iff]

/-- Eroding `Set.univ` yields `Set.univ`. -/
@[simp] theorem erodedSet_univ (ε : ℝ) : erodedSet Set.univ ε = Set.univ := by
  ext t; simp [mem_erodedSet_iff]

/-- Monotonicity of `PaperLib.Function.erodedSet` in the set argument. -/
theorem erodedSet_mono {I J : Set ℝ} (hIJ : I ⊆ J) (ε : ℝ) : erodedSet I ε ⊆ erodedSet J ε :=
  fun _ ht ↦ ⟨hIJ ht.1, hIJ ht.2⟩

/-- If `I` is order-connected and `t ∈ erodedSet I ε`, then `[t - ε, t + ε] ⊆ I`. -/
theorem Icc_subset_of_mem_erodedSet {I : Set ℝ} {ε t : ℝ} (hI : OrdConnected I)
    (ht : t ∈ erodedSet I ε) : Set.Icc (t - ε) (t + ε) ⊆ I := hI.out ht.1 ht.2

/-- When `I` is order-connected and `0 ≤ ε`, `t ∈ erodedSet I ε ↔ [t - ε, t + ε] ⊆ I`. -/
theorem mem_erodedSet_iff_Icc_subset {I : Set ℝ} (hI : OrdConnected I) {ε t : ℝ} (hε : 0 ≤ ε) :
    t ∈ erodedSet I ε ↔ Set.Icc (t - ε) (t + ε) ⊆ I :=
  ⟨Icc_subset_of_mem_erodedSet hI, fun h ↦ ⟨h ⟨le_rfl, by linarith⟩, h ⟨by linarith, le_rfl⟩⟩⟩

/-- Antitonicity of `PaperLib.Function.erodedSet I` in `0 ≤ ε₁ ≤ ε₂` when `I` is
order-connected. -/
theorem erodedSet_anti {I : Set ℝ} (hI : OrdConnected I) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hε : ε₁ ≤ ε₂) : erodedSet I ε₂ ⊆ erodedSet I ε₁ := fun _ ht ↦
  (mem_erodedSet_iff_Icc_subset hI hε₁).mpr <|
    (Set.Icc_subset_Icc (by linarith) (by linarith)).trans (Icc_subset_of_mem_erodedSet hI ht)

/-- When `I` is order-connected, `erodedSet I ε ⊆ I`. -/
theorem erodedSet_subset_self {I : Set ℝ} {ε : ℝ} (hI : OrdConnected I) :
    erodedSet I ε ⊆ I := fun _ ht ↦ (le_total 0 ε).elim
  (fun _ ↦ hI.out ht.1 ht.2 ⟨by linarith, by linarith⟩)
  (fun _ ↦ hI.out ht.2 ht.1 ⟨by linarith, by linarith⟩)

/-- Eroding an open set produces an open set. -/
theorem isOpen_erodedSet {I : Set ℝ} (hI : IsOpen I) (ε : ℝ) : IsOpen (erodedSet I ε) :=
  (hI.preimage (continuous_id.sub continuous_const)).inter
    (hI.preimage (continuous_id.add continuous_const))

/-- Eroding an order-connected set preserves order-connectedness. -/
theorem ordConnected_erodedSet {I : Set ℝ} (hI : OrdConnected I) (ε : ℝ) :
    OrdConnected (erodedSet I ε) :=
  ⟨fun _ ha _ hb _ ht ↦ ⟨hI.out ha.1 hb.1 ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    hI.out ha.2 hb.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩⟩

/-- Eroding a convex set in `ℝ` preserves convexity. -/
theorem convex_erodedSet {I : Set ℝ} (hI : Convex ℝ I) (ε : ℝ) : Convex ℝ (erodedSet I ε) :=
  (ordConnected_erodedSet hI.ordConnected ε).convex

/-- For `0 ≤ ε`, `erodedSet (Set.Ioo a b) ε = Set.Ioo (a + ε) (b - ε)`. -/
theorem erodedSet_Ioo (a b : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    erodedSet (Set.Ioo a b) ε = Set.Ioo (a + ε) (b - ε) := by
  ext t; simp only [mem_erodedSet_iff, Set.mem_Ioo]
  exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h4⟩⟩ ↦ ⟨by linarith [h1], by linarith [h4]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith [h1], by linarith [h2]⟩, ⟨by linarith [h1], by linarith [h2]⟩⟩⟩

/-- For `0 ≤ ε`, `erodedSet (Set.Icc a₀ b₀) ε = Set.Icc (a₀ + ε) (b₀ - ε)`. -/
theorem erodedSet_Icc (a₀ b₀ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    erodedSet (Set.Icc a₀ b₀) ε = Set.Icc (a₀ + ε) (b₀ - ε) := by
  ext t; simp only [mem_erodedSet_iff, Set.mem_Icc]
  exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h4⟩⟩ ↦ ⟨by linarith [h1], by linarith [h4]⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith [h1], by linarith [h2]⟩, ⟨by linarith [h1], by linarith [h2]⟩⟩⟩

/-- **Compact exhaustion of `erodedSet`:** for open `I` and compact `K ⊆ I`, `K ⊆ erodedSet I ε`
for all sufficiently small `ε > 0`. -/
theorem exists_subset_erodedSet_of_isCompact {I K : Set ℝ} (hI : IsOpen I) (hK : IsCompact K)
    (hKI : K ⊆ I) : ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, K ⊆ erodedSet I ε := by
  obtain ⟨ε₀, hε₀, hthick⟩ := hK.exists_thickening_subset_open hI hKI
  refine ⟨ε₀, hε₀, fun ε hε t ht ↦ ⟨hthick (mem_thickening_iff.mpr ⟨t, ht, ?_⟩),
    hthick (mem_thickening_iff.mpr ⟨t, ht, ?_⟩)⟩⟩
  · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε.1]; exact hε.2
  · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε.1]; exact hε.2

/-- The **local mollification** `f_ε(t) = ∫ s in (-ε)..ε, rescaledMollifier η ε s * f (t - s)`. -/
@[expose] noncomputable def localMollify (η : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (-ε)..ε, rescaledMollifier η ε s * f (t - s)

/-- Unapplied definitional equation for `PaperLib.Function.localMollify`. -/
theorem localMollify_def (η : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) :
    localMollify η ε f = fun t ↦ ∫ s in (-ε)..ε, rescaledMollifier η ε s * f (t - s) := rfl

/-- Pointwise evaluation of `PaperLib.Function.localMollify`. -/
@[grind =] theorem localMollify_apply (η : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    localMollify η ε f t = ∫ s in (-ε)..ε, rescaledMollifier η ε s * f (t - s) := rfl

/-- Reflection change of variables `u = t - s` on `PaperLib.Function.localMollify`. -/
theorem localMollify_eq_intervalIntegral_sub (η : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    localMollify η ε f t = ∫ u in (t - ε)..(t + ε), f u * rescaledMollifier η ε (t - u) := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun s ↦ rescaledMollifier η ε s * f (t - s)) t (a := t - ε) (b := t + ε)
  rw [show t - (t + ε) = -ε by ring, show t - (t - ε) = ε by ring] at hcomp
  rw [localMollify_apply, ← hcomp]
  exact intervalIntegral.integral_congr fun u _ ↦ by rw [sub_sub_cancel, mul_comm]

/-- Set-integral representation of `localMollify η ε f t` over `Set.Icc (t - ε) (t + ε)`. -/
theorem localMollify_eq_setIntegral_Icc (η : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (f : ℝ → ℝ) (t : ℝ) :
    localMollify η ε f t = ∫ u in Set.Icc (t - ε) (t + ε), f u * rescaledMollifier η ε (t - u) := by
  rw [localMollify_eq_intervalIntegral_sub, intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc]

/-- Local mollification by a unit mollifier fixes constant functions when `0 < ε`. -/
theorem IsUnitMollifier.localMollify_const {η : ℝ → ℝ} (hη : IsUnitMollifier η) {ε : ℝ}
    (hε : 0 < ε) (c t : ℝ) : localMollify η ε (fun _ ↦ c) t = c := by
  rw [localMollify_apply, intervalIntegral.integral_mul_const,
    hη.intervalIntegral_rescaledMollifier_eq_one hε, one_mul]

/-- The **compact-cutoff mollification** over `Set.Icc a₀ b₀`. -/
@[expose] noncomputable def cutoffMollify (η : ℝ → ℝ) (a₀ b₀ ε : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Set.Icc a₀ b₀, f u * rescaledMollifier η ε (t - u)

/-- Unapplied definitional equation for `PaperLib.Function.cutoffMollify`. -/
theorem cutoffMollify_def (η : ℝ → ℝ) (a₀ b₀ ε : ℝ) (f : ℝ → ℝ) :
    cutoffMollify η a₀ b₀ ε f =
      fun t ↦ ∫ u in Set.Icc a₀ b₀, f u * rescaledMollifier η ε (t - u) := rfl

/-- Pointwise evaluation of `PaperLib.Function.cutoffMollify`. -/
@[grind =] theorem cutoffMollify_apply (η : ℝ → ℝ) (a₀ b₀ ε : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    cutoffMollify η a₀ b₀ ε f t = ∫ u in Set.Icc a₀ b₀, f u * rescaledMollifier η ε (t - u) := rfl

/-- When `a₀ ≤ b₀`, `cutoffMollify η a₀ b₀ ε f t` equals the interval integral over `a₀..b₀`. -/
theorem cutoffMollify_eq_intervalIntegral (η : ℝ → ℝ) {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀) (ε : ℝ)
    (f : ℝ → ℝ) (t : ℝ) :
    cutoffMollify η a₀ b₀ ε f t = ∫ u in a₀..b₀, f u * rescaledMollifier η ε (t - u) := by
  rw [cutoffMollify_apply, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

/-- **Interior agreement of cutoff and local mollifications** on `[a₀ + ε, b₀ - ε]`. -/
theorem IsUnitMollifier.cutoffMollify_eq_localMollify {η : ℝ → ℝ} (hη : IsUnitMollifier η)
    {a₀ b₀ ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Set.Icc (a₀ + ε) (b₀ - ε)) (f : ℝ → ℝ) :
    cutoffMollify η a₀ b₀ ε f t = localMollify η ε f t := by
  rw [cutoffMollify_apply, localMollify_eq_setIntegral_Icc η hε.le f t]
  have hzero_sub : ∀ u : ℝ, u ∉ Set.Icc (t - ε) (t + ε) →
      f u * rescaledMollifier η ε (t - u) = 0 := fun u hu ↦ by
    rw [hη.rescaledMollifier_eq_zero_of_notMem_Icc hε
      (fun h ↦ hu ⟨by linarith [h.2], by linarith [h.1]⟩), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc a₀ b₀) (fun u hu ↦
      hzero_sub u fun h ↦ hu ⟨by linarith [ht.1, h.1], by linarith [ht.2, h.2]⟩),
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero_sub]

end ErodedSetAndOperators

section BoundaryWitness

/-- For every `n : ℕ`, the profile `t ↦ (-1) ^ n * t⁻¹` is `n`-increasing on `(0, ∞)`. -/
theorem isNIncreasingOn_Ioi_neg_one_pow_mul_inv (n : ℕ) :
    IsNIncreasingOn n (Set.Ioi 0) (fun t : ℝ ↦ (-1 : ℝ) ^ n * t⁻¹) := by
  intro x hx hxI
  rw [PaperLib.Lagrange.dividedDiff_const_mul,
    PaperLib.Lagrange.dividedDiff_inv hx fun i ↦ (hxI i).ne',
    mul_div_assoc', ← mul_pow, neg_one_mul, neg_neg, one_pow]
  exact div_nonneg zero_le_one (Finset.prod_nonneg fun i _ ↦ (hxI i).le)

/-- For every `n : ℕ`, the profile `t ↦ (-1) ^ n * t⁻¹` is `n`-increasing on `(0, 1)`. -/
theorem isNIncreasingOn_Ioo_neg_one_pow_mul_inv (n : ℕ) :
    IsNIncreasingOn n (Set.Ioo 0 1) (fun t : ℝ ↦ (-1 : ℝ) ^ n * t⁻¹) :=
  (isNIncreasingOn_Ioi_neg_one_pow_mul_inv n).mono Set.Ioo_subset_Ioi_self

/-- For every `n : ℕ`, `t ↦ (-1) ^ n * t⁻¹` is **not** Lebesgue integrable on `(0, 1)`. -/
theorem not_integrableOn_Ioo_neg_one_pow_mul_inv (n : ℕ) :
    ¬ IntegrableOn (fun t : ℝ ↦ (-1 : ℝ) ^ n * t⁻¹) (Set.Ioo (0 : ℝ) 1) volume := by
  intro hint
  have hinv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioo (0 : ℝ) 1) volume :=
    IntegrableOn.congr_fun (hint.const_mul ((-1 : ℝ) ^ n)) (fun t _ ↦ by
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]) measurableSet_Ioo
  rcases intervalIntegrable_inv_iff.mp
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hinv) with h01 | hnotmem
  · norm_num at h01
  · exact hnotmem Set.left_mem_uIcc

/-- Boundary non-integrability witness: for every `n : ℕ`, there exists a function on `(0, 1)` that
is continuous and `n`-increasing on `(0, 1)` yet fails to be Lebesgue integrable on `(0, 1)`. -/
theorem exists_continuousOn_isNIncreasingOn_not_integrableOn_Ioo (n : ℕ) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Ioo 0 1) ∧ IsNIncreasingOn n (Set.Ioo 0 1) f ∧
      ¬ IntegrableOn f (Set.Ioo 0 1) volume :=
  ⟨fun t ↦ (-1 : ℝ) ^ n * t⁻¹, continuousOn_const.mul (continuousOn_inv₀.mono fun _ ht ↦ ht.1.ne'),
    isNIncreasingOn_Ioo_neg_one_pow_mul_inv n, not_integrableOn_Ioo_neg_one_pow_mul_inv n⟩

end BoundaryWitness

section SmoothnessAndMonotonicity

variable {η : ℝ → ℝ}

/-- **Preservation of `IsNIncreasingOn` under nonnegative weighted translation integrals:** if `f`
is `n`-increasing on `S`, `0 ≤ ε`, `K` is nonnegative on `[-ε, ε]`, and for every `t ∈ J` we have
`[t - ε, t + ε] ⊆ S` and `s ↦ K s * f (t - s)` interval-integrable on `(-ε)..ε`, then
`t ↦ ∫ s in (-ε)..ε, K s * f (t - s)` is `n`-increasing on `J`. -/
theorem IsNIncreasingOn.intervalIntegral_mul_sub {n : ℕ} {S J : Set ℝ} {f K : ℝ → ℝ}
    (hf : IsNIncreasingOn n S f) {ε : ℝ} (hε : 0 ≤ ε) (hK : ∀ s ∈ Set.Icc (-ε) ε, 0 ≤ K s)
    (hsub : ∀ t ∈ J, Set.Icc (t - ε) (t + ε) ⊆ S)
    (hint : ∀ t ∈ J, IntervalIntegrable (fun s ↦ K s * f (t - s)) volume (-ε) ε) :
    IsNIncreasingOn n J (fun t ↦ ∫ s in (-ε)..ε, K s * f (t - s)) := by
  intro x hx hxJ; rw [_root_.Lagrange.dividedDiff_apply]
  have hterm : ∀ i : Fin (n + 1),
      (∫ s in (-ε)..ε, K s * f (x i - s)) * (∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) =
        ∫ s in Set.Ioc (-ε) ε, K s * f (x i - s) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹ :=
    fun _ ↦ by rw [intervalIntegral.integral_of_le (by linarith), ← integral_mul_const]
  simp_rw [hterm, ← integral_finsetSum Finset.univ fun i _ ↦
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      (hint (x i) (hxJ i))).mul_const _]
  have hsum_eq : ∀ s : ℝ,
      (∑ i : Fin (n + 1), K s * f (x i - s) * ∏ j ∈ Finset.univ.erase i, (x i - x j)⁻¹) =
        K s * _root_.Lagrange.dividedDiff (fun i ↦ x i - s) f := fun s ↦ by
    rw [← PaperLib.Lagrange.dividedDiff_comp_sub_right s x f,
      _root_.Lagrange.dividedDiff_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hsum_eq]
  refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
  have hsIcc : s ∈ Set.Icc (-ε) ε := ⟨hs.1.le, hs.2⟩
  exact mul_nonneg (hK s hsIcc) (hf _ (sub_left_injective.comp hx) fun i ↦
    hsub (x i) (hxJ i) ⟨by linarith [hsIcc.2], by linarith [hsIcc.1]⟩)

/-- **Preservation of `IsNDecreasingOn` under nonnegative weighted translation integrals.** -/
theorem IsNDecreasingOn.intervalIntegral_mul_sub {n : ℕ} {S J : Set ℝ} {f K : ℝ → ℝ}
    (hf : IsNDecreasingOn n S f) {ε : ℝ} (hε : 0 ≤ ε) (hK : ∀ s ∈ Set.Icc (-ε) ε, 0 ≤ K s)
    (hsub : ∀ t ∈ J, Set.Icc (t - ε) (t + ε) ⊆ S)
    (hint : ∀ t ∈ J, IntervalIntegrable (fun s ↦ K s * f (t - s)) volume (-ε) ε) :
    IsNDecreasingOn n J (fun t ↦ ∫ s in (-ε)..ε, K s * f (t - s)) := by
  have hneg := IsNIncreasingOn.intervalIntegral_mul_sub hf hε hK hsub fun t ht ↦
    (hint t ht).neg.congr fun s _ ↦ by simp [mul_neg]
  rw [isNDecreasingOn_def]
  exact hneg.congr fun _ _ ↦ by simp only [Pi.neg_apply, mul_neg, intervalIntegral.integral_neg]

private lemma hasDerivAt_setIntegral_mul_sub {S : Set ℝ} {f φ : ℝ → ℝ}
    (hf : IntegrableOn f S volume) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hC₀ : ∃ C₀ : ℝ, ∀ s : ℝ, ‖φ s‖ ≤ C₀) (hC₁ : ∃ C₁ : ℝ, ∀ s : ℝ, ‖deriv φ s‖ ≤ C₁) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ u in S, f u * φ (t - u)) (∫ u in S, f u * deriv φ (t₀ - u)) t₀ := by
  obtain ⟨C₀, hC₀⟩ := hC₀; obtain ⟨C₁, hC₁⟩ := hC₁
  let μ : Measure ℝ := volume.restrict S
  have hdφ_cont : Continuous (deriv φ) := by
    rw [← iteratedDeriv_one]; exact (contDiff_top_iteratedDeriv hφ 1).continuous
  have hmeas : ∀ x : ℝ, AEStronglyMeasurable (fun u ↦ f u * φ (x - u)) μ := fun _ ↦
    hf.aestronglyMeasurable.mul
      (hφ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hint₀ : Integrable (fun u ↦ f u * φ (t₀ - u)) μ :=
    (hf.norm.mul_const (max C₀ 0)).mono' (hmeas t₀) (Eventually.of_forall fun u ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hC₀ (t₀ - u)).trans (le_max_left C₀ 0)) (norm_nonneg _))
  have hmeas' : AEStronglyMeasurable (fun u ↦ f u * deriv φ (t₀ - u)) μ :=
    hf.aestronglyMeasurable.mul
      (hdφ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ u ∂μ, ∀ x ∈ (Set.univ : Set ℝ), ‖f u * deriv φ (x - u)‖ ≤ ‖f u‖ * max C₁ 0 :=
    Eventually.of_forall fun u x _ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hC₁ (x - u)).trans (le_max_left C₁ 0)) (norm_nonneg _)
  have hdiff : ∀ᵐ u ∂μ, ∀ x ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun t ↦ f u * φ (t - u)) (f u * deriv φ (x - u)) x :=
    Eventually.of_forall fun u x _ ↦ by
      simpa [mul_one] using (((hφ.differentiable (by simp)) (x - u)).hasDerivAt.comp x
        ((hasDerivAt_id x).sub_const u)).const_mul (f u)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) Filter.univ_mem
    (Eventually.of_forall hmeas) hint₀ hmeas' hbound (hf.norm.mul_const (max C₁ 0)) hdiff).2

private lemma iteratedDeriv_and_diff_setIntegral_mul_sub {S : Set ℝ} {f φ : ℝ → ℝ}
    (hf : IntegrableOn f S volume) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hbdd : ∀ m : ℕ, ∃ C : ℝ, ∀ s : ℝ, ‖iteratedDeriv m φ s‖ ≤ C) (m : ℕ) :
    iteratedDeriv m (fun t ↦ ∫ u in S, f u * φ (t - u)) =
      (fun t ↦ ∫ u in S, f u * iteratedDeriv m φ (t - u)) ∧
      Differentiable ℝ (iteratedDeriv m (fun t ↦ ∫ u in S, f u * φ (t - u))) := by
  induction m with
  | zero =>
    simp only [iteratedDeriv_zero, true_and]
    exact fun t₀ ↦ (hasDerivAt_setIntegral_mul_sub hf hφ (by simpa using hbdd 0)
      (by simpa [iteratedDeriv_one] using hbdd 1) t₀).differentiableAt
  | succ m ih =>
    have hstep : ∀ t₀ : ℝ, HasDerivAt (fun t ↦ ∫ u in S, f u * iteratedDeriv m φ (t - u))
        (∫ u in S, f u * iteratedDeriv (m + 1) φ (t₀ - u)) t₀ := fun t₀ ↦ by
      rw [iteratedDeriv_succ]
      exact hasDerivAt_setIntegral_mul_sub hf (contDiff_top_iteratedDeriv hφ m) (hbdd m)
        (by simpa [← iteratedDeriv_succ] using hbdd (m + 1)) t₀
    have heq : iteratedDeriv (m + 1) (fun t ↦ ∫ u in S, f u * φ (t - u)) =
        fun t ↦ ∫ u in S, f u * iteratedDeriv (m + 1) φ (t - u) := by
      ext t₀; rw [iteratedDeriv_succ, ih.1, (hstep t₀).deriv]
    exact ⟨heq, heq ▸ fun t₀ ↦ (hasDerivAt_setIntegral_mul_sub hf
      (contDiff_top_iteratedDeriv hφ (m + 1)) (hbdd (m + 1))
      (by simpa [← iteratedDeriv_succ] using hbdd (m + 2)) t₀).differentiableAt⟩

/-- **Global `C^∞` smoothness of compact-cutoff mollification:** for `0 < ε` and `f` integrable on
`[a₀, b₀]`, `cutoffMollify η a₀ b₀ ε f` is smooth (`ContDiff ℝ (⊤ : ℕ∞)`) on `ℝ`. -/
theorem IsUnitMollifier.contDiff_cutoffMollify (hη : IsUnitMollifier η) {a₀ b₀ ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc a₀ b₀) volume) :
    ContDiff ℝ (⊤ : ℕ∞) (cutoffMollify η a₀ b₀ ε f) :=
  contDiff_of_differentiable_iteratedDeriv fun m _ ↦
    (iteratedDeriv_and_diff_setIntegral_mul_sub hf (hη.contDiff_rescaledMollifier ε)
      (hη.exists_norm_iteratedDeriv_rescaledMollifier_le hε) m).2

/-- **Differentiation under the integral sign for `cutoffMollify`:** for `0 < ε` and integrable `f`
on `[a₀, b₀]`, `iteratedDeriv m (cutoffMollify η a₀ b₀ ε f)` differentiates `rescaledMollifier`
under the `[a₀, b₀]` integral. -/
theorem IsUnitMollifier.iteratedDeriv_cutoffMollify (hη : IsUnitMollifier η) {a₀ b₀ ε : ℝ}
    (hε : 0 < ε) {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc a₀ b₀) volume) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (cutoffMollify η a₀ b₀ ε f) t =
      ∫ u in Set.Icc a₀ b₀, f u * iteratedDeriv m (rescaledMollifier η ε) (t - u) :=
  congrFun (iteratedDeriv_and_diff_setIntegral_mul_sub hf (hη.contDiff_rescaledMollifier ε)
    (hη.exists_norm_iteratedDeriv_rescaledMollifier_le hε) m).1 t

private lemma intervalIntegrable_rescaledMollifier_mul_sub (hη : IsUnitMollifier η) {ε t : ℝ}
    (hε : 0 < ε) {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc (t - ε) (t + ε)) volume) :
    IntervalIntegrable (fun s ↦ rescaledMollifier η ε s * f (t - s)) volume (-ε) ε := by
  have hf_uIcc : IntegrableOn f (Set.uIcc (t - ε) (t + ε)) volume := by
    rwa [Set.uIcc_of_le (by linarith)]
  have hcomp := hf_uIcc.intervalIntegrable.comp_sub_left t
  rw [show t - (t + ε) = -ε by ring, show t - (t - ε) = ε by ring] at hcomp
  exact hcomp.symm.continuousOn_mul (hη.continuous_rescaledMollifier ε).continuousOn

/-- **Preservation of `IsNIncreasingOn` under compact-cutoff mollification.** -/
theorem IsUnitMollifier.isNIncreasingOn_cutoffMollify (hη : IsUnitMollifier η) {n : ℕ}
    {a₀ b₀ ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc a₀ b₀) volume)
    (hf : IsNIncreasingOn n (Set.Icc a₀ b₀) f) :
    IsNIncreasingOn n (Set.Icc (a₀ + ε) (b₀ - ε)) (cutoffMollify η a₀ b₀ ε f) := by
  have hsub : ∀ t ∈ Set.Icc (a₀ + ε) (b₀ - ε), Set.Icc (t - ε) (t + ε) ⊆ Set.Icc a₀ b₀ :=
    fun _ ht _ hs ↦ ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  exact (hf.intervalIntegral_mul_sub hε.le (fun s _ ↦ hη.rescaledMollifier_nonneg hε s) hsub
    fun t ht ↦ intervalIntegrable_rescaledMollifier_mul_sub hη hε
      (hf_int.mono_set (hsub t ht))).congr fun t ht ↦
        (hη.cutoffMollify_eq_localMollify hε ht f).symm

/-- **Preservation of `IsNDecreasingOn` under compact-cutoff mollification.** -/
theorem IsUnitMollifier.isNDecreasingOn_cutoffMollify (hη : IsUnitMollifier η) {n : ℕ}
    {a₀ b₀ ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc a₀ b₀) volume)
    (hf : IsNDecreasingOn n (Set.Icc a₀ b₀) f) :
    IsNDecreasingOn n (Set.Icc (a₀ + ε) (b₀ - ε)) (cutoffMollify η a₀ b₀ ε f) := by
  rw [isNDecreasingOn_def]
  exact (hη.isNIncreasingOn_cutoffMollify hε hf_int.neg hf).congr fun _ _ ↦ by
    simp only [cutoffMollify_apply, Pi.neg_apply, neg_mul, integral_neg]

private lemma exists_cutoff_window_of_mem_interior_erodedSet (hη : IsUnitMollifier η) {I : Set ℝ}
    (hI : OrdConnected I) {ε t₀ : ℝ} (hε : 0 < ε) (ht₀ : t₀ ∈ interior (erodedSet I ε))
    (f : ℝ → ℝ) : ∃ a₀ b₀ : ℝ, Set.Icc a₀ b₀ ⊆ I ∧ t₀ ∈ Set.Ioo (a₀ + ε) (b₀ - ε) ∧
      localMollify η ε f =ᶠ[𝓝 t₀] cutoffMollify η a₀ b₀ ε f := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior t₀ ht₀
  set δ : ℝ := r / 2 with hδ_def
  have hδ : 0 < δ := half_pos hr
  have hδ_erod : Set.Icc (t₀ - δ) (t₀ + δ) ⊆ erodedSet I ε := fun t ht ↦
    interior_subset <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, hδ_def], by linarith [ht.2, hδ_def]⟩
  refine ⟨t₀ - δ - ε, t₀ + δ + ε,
    hI.out (hδ_erod ⟨by linarith, by linarith⟩).1 (hδ_erod ⟨by linarith, by linarith⟩).2,
    ⟨by linarith, by linarith⟩, ?_⟩
  filter_upwards [Ioo_mem_nhds (by linarith : t₀ - δ < t₀) (by linarith : t₀ < t₀ + δ)] with t ht
  exact (hη.cutoffMollify_eq_localMollify hε ⟨by linarith [ht.1], by linarith [ht.2]⟩ f).symm

/-- **Interior `C^∞` smoothness of local mollification** on `interior (erodedSet I ε)`. -/
theorem IsUnitMollifier.contDiffOn_interior_localMollify (hη : IsUnitMollifier η) {I : Set ℝ}
    (hI : OrdConnected I) {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ} (hf : LocallyIntegrableOn f I volume) :
    ContDiffOn ℝ (⊤ : ℕ∞) (localMollify η ε f) (interior (erodedSet I ε)) := fun t₀ ht₀ ↦ by
  obtain ⟨a₀, b₀, hab_sub, -, hev⟩ := exists_cutoff_window_of_mem_interior_erodedSet hη hI hε ht₀ f
  exact ((hη.contDiff_cutoffMollify hε
    (hf.integrableOn_compact_subset hab_sub isCompact_Icc)).contDiffAt.congr_of_eventuallyEq
      hev).contDiffWithinAt

/-- **`C^∞` smoothness of local mollification** on `erodedSet I ε` for open order-connected `I`. -/
theorem IsUnitMollifier.contDiffOn_localMollify (hη : IsUnitMollifier η) {I : Set ℝ}
    (hI_ord : OrdConnected I) (hI : IsOpen I) {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f I volume) :
    ContDiffOn ℝ (⊤ : ℕ∞) (localMollify η ε f) (erodedSet I ε) := by
  simpa [(isOpen_erodedSet hI ε).interior_eq] using hη.contDiffOn_interior_localMollify hI_ord hε hf

/-- **`C^∞` smoothness of local mollification** for continuous functions on open intervals. -/
theorem IsUnitMollifier.contDiffOn_localMollify_of_continuousOn (hη : IsUnitMollifier η)
    {I : Set ℝ} (hI_ord : OrdConnected I) (hI : IsOpen I) {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f I) : ContDiffOn ℝ (⊤ : ℕ∞) (localMollify η ε f) (erodedSet I ε) :=
  hη.contDiffOn_localMollify hI_ord hI hε (hf.locallyIntegrableOn hI.measurableSet)

/-- **Preservation of `IsNIncreasingOn` under local mollification.** -/
theorem IsUnitMollifier.isNIncreasingOn_localMollify (hη : IsUnitMollifier η) {n : ℕ} {I : Set ℝ}
    (hI : OrdConnected I) {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f I volume) (hf : IsNIncreasingOn n I f) :
    IsNIncreasingOn n (erodedSet I ε) (localMollify η ε f) :=
  hf.intervalIntegral_mul_sub hε.le (fun s _ ↦ hη.rescaledMollifier_nonneg hε s)
    (fun _ ↦ Icc_subset_of_mem_erodedSet hI) fun _ ht ↦
      intervalIntegrable_rescaledMollifier_mul_sub hη hε
        (hf_loc.integrableOn_compact_subset (Icc_subset_of_mem_erodedSet hI ht) isCompact_Icc)

/-- **Preservation of `IsNDecreasingOn` under local mollification.** -/
theorem IsUnitMollifier.isNDecreasingOn_localMollify (hη : IsUnitMollifier η) {n : ℕ} {I : Set ℝ}
    (hI : OrdConnected I) {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf_loc : LocallyIntegrableOn f I volume) (hf : IsNDecreasingOn n I f) :
    IsNDecreasingOn n (erodedSet I ε) (localMollify η ε f) :=
  hf.intervalIntegral_mul_sub hε.le (fun s _ ↦ hη.rescaledMollifier_nonneg hε s)
    (fun _ ↦ Icc_subset_of_mem_erodedSet hI) fun _ ht ↦
      intervalIntegrable_rescaledMollifier_mul_sub hη hε
        (hf_loc.integrableOn_compact_subset (Icc_subset_of_mem_erodedSet hI ht) isCompact_Icc)

/-- Specialization of `IsUnitMollifier.isNIncreasingOn_localMollify` to `ContinuousOn f I`. -/
theorem IsUnitMollifier.isNIncreasingOn_localMollify_of_continuousOn (hη : IsUnitMollifier η)
    {n : ℕ} {I : Set ℝ} (hI : OrdConnected I) {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f I) (hf : IsNIncreasingOn n I f) :
    IsNIncreasingOn n (erodedSet I ε) (localMollify η ε f) :=
  hη.isNIncreasingOn_localMollify hI hε (hf_cont.locallyIntegrableOn hI.measurableSet) hf

/-- Specialization of `IsUnitMollifier.isNDecreasingOn_localMollify` to `ContinuousOn f I`. -/
theorem IsUnitMollifier.isNDecreasingOn_localMollify_of_continuousOn (hη : IsUnitMollifier η)
    {n : ℕ} {I : Set ℝ} (hI : OrdConnected I) {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f I) (hf : IsNDecreasingOn n I f) :
    IsNDecreasingOn n (erodedSet I ε) (localMollify η ε f) :=
  hη.isNDecreasingOn_localMollify hI hε (hf_cont.locallyIntegrableOn hI.measurableSet) hf

end SmoothnessAndMonotonicity

section ConvergenceAndCommutation

variable {η : ℝ → ℝ}

/-- **Uniform convergence of `localMollify` on compact subsets of an open set:** if `I : Set ℝ` is
open, `K ⊆ I` is compact, and `f` is continuous on `I`, then `localMollify η ε f → f` uniformly on
`K` as `ε → 0⁺`. -/
theorem IsUnitMollifier.tendstoUniformlyOn_localMollify (hη : IsUnitMollifier η) {I K : Set ℝ}
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I) {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    TendstoUniformlyOn (fun ε ↦ localMollify η ε f) f (𝓝[>] 0) K := by
  obtain ⟨ε₀, hε₀, hthick⟩ := hK.exists_thickening_subset_open hI hKI
  set r₀ : ℝ := ε₀ / 2 with hr₀_def
  set L : Set ℝ := K + Set.Icc (-r₀) r₀
  have hLI : L ⊆ I := fun _ ⟨x, hxK, y, hy, hxy⟩ ↦ hxy ▸ hthick (mem_thickening_iff.mpr ⟨x, hxK, by
    rw [Real.dist_eq, add_sub_cancel_left, abs_lt]
    exact ⟨by linarith [hy.1, hr₀_def], by linarith [hy.2, hr₀_def]⟩⟩)
  have hKL : K ⊆ L := fun x hx ↦
    ⟨x, hx, 0, ⟨neg_nonpos.mpr (half_pos hε₀).le, (half_pos hε₀).le⟩, add_zero x⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro ρ hρ
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.add isCompact_Icc).uniformContinuousOn_of_continuous (hf.mono hLI)) (ρ / 2) (half_pos hρ)
  filter_upwards [Ioo_mem_nhdsGT (lt_min (half_pos hε₀) hδ)] with ε hε t htK
  have hε_pos : 0 < ε := hε.1
  have hts_mem : ∀ s ∈ Set.Icc (-ε) ε, t - s ∈ L := fun s hs ↦ ⟨t, htK, -s,
    ⟨by linarith [hs.2, hε.2.trans_le (min_le_left _ _)],
     by linarith [hs.1, hε.2.trans_le (min_le_left _ _)]⟩, (sub_eq_add_neg t s).symm⟩
  have hf_sub_cont : ContinuousOn (fun s ↦ f (t - s)) (Set.Icc (-ε) ε) :=
    (hf.mono hLI).comp (continuous_const.sub continuous_id).continuousOn hts_mem
  have hcont_η : ContinuousOn (rescaledMollifier η ε) (Set.Icc (-ε) ε) :=
    (hη.continuous_rescaledMollifier ε).continuousOn
  have hint_diff : IntervalIntegrable (fun s ↦ rescaledMollifier η ε s * (f (t - s) - f t))
      volume (-ε) ε :=
    (hcont_η.mul (hf_sub_cont.sub continuousOn_const)).intervalIntegrable_of_Icc (by linarith)
  have hint_sub : IntervalIntegrable (fun s ↦ rescaledMollifier η ε s * f (t - s))
      volume (-ε) ε := (hcont_η.mul hf_sub_cont).intervalIntegrable_of_Icc (by linarith)
  have hint_const : IntervalIntegrable (fun s ↦ rescaledMollifier η ε s * f t) volume (-ε) ε :=
    ((hη.continuous_rescaledMollifier ε).intervalIntegrable (-ε) ε).mul_const (f t)
  have hdiff_eq : localMollify η ε f t - f t =
      ∫ s in (-ε)..ε, rescaledMollifier η ε s * (f (t - s) - f t) := by
    symm
    rw [show (fun s ↦ rescaledMollifier η ε s * (f (t - s) - f t)) =
      fun s ↦ rescaledMollifier η ε s * f (t - s) - rescaledMollifier η ε s * f t by ext; ring,
      intervalIntegral.integral_sub hint_sub hint_const, intervalIntegral.integral_mul_const,
      hη.intervalIntegral_rescaledMollifier_eq_one hε_pos, one_mul, localMollify_apply]
  rw [dist_comm, dist_eq_norm, hdiff_eq, intervalIntegral.integral_of_le (by linarith)]
  have hnorm_le : ‖∫ s in Set.Ioc (-ε) ε, rescaledMollifier η ε s * (f (t - s) - f t)‖ ≤
      ∫ s in Set.Ioc (-ε) ε, rescaledMollifier η ε s * (ρ / 2) := by
    refine (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        hint_diff).norm) ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
        (((hη.continuous_rescaledMollifier ε).intervalIntegrable (-ε) ε).mul_const (ρ / 2)))
        measurableSet_Ioc fun s hs ↦ ?_)
    have hsIcc : s ∈ Set.Icc (-ε) ε := ⟨hs.1.le, hs.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη.rescaledMollifier_nonneg hε_pos s)]
    refine mul_le_mul_of_nonneg_left ?_ (hη.rescaledMollifier_nonneg hε_pos s)
    exact (Real.dist_eq (f (t - s)) (f t) ▸ hδ_uc (t - s) (hts_mem s hsIcc) t (hKL htK) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_lt]
      exact ⟨by linarith [hsIcc.1, hε.2.trans_le (min_le_right _ _)],
        by linarith [hsIcc.2, hε.2.trans_le (min_le_right _ _)]⟩)).le
  have hrhs : ∫ s in Set.Ioc (-ε) ε, rescaledMollifier η ε s * (ρ / 2) = ρ / 2 := by
    rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_mul_const,
      hη.intervalIntegral_rescaledMollifier_eq_one hε_pos, one_mul]
  exact (hnorm_le.trans_eq hrhs).trans_lt (half_lt_self hρ)

/-- Specialization of `IsUnitMollifier.tendstoUniformlyOn_localMollify` to compact intervals
`[x, y]` inside an open order-connected set `I` when `x, y ∈ I`. -/
theorem IsUnitMollifier.tendstoUniformlyOn_localMollify_Icc (hη : IsUnitMollifier η) {I : Set ℝ}
    (hI_ord : OrdConnected I) (hI : IsOpen I) {f : ℝ → ℝ} (hf : ContinuousOn f I) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) :
    TendstoUniformlyOn (fun ε ↦ localMollify η ε f) f (𝓝[>] 0) (Set.Icc x y) :=
  hη.tendstoUniformlyOn_localMollify hI isCompact_Icc (hI_ord.out hx hy) hf

/-- **Uniform convergence of `cutoffMollify` on interior compact subintervals `[c, d] ⊆ (a₀, b₀)`.**
-/
theorem IsUnitMollifier.tendstoUniformlyOn_cutoffMollify (hη : IsUnitMollifier η)
    {a₀ b₀ c d : ℝ} (hcd : Set.Icc c d ⊆ Set.Ioo a₀ b₀) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a₀ b₀)) :
    TendstoUniformlyOn (fun ε ↦ cutoffMollify η a₀ b₀ ε f) f (𝓝[>] 0) (Set.Icc c d) := by
  rcases lt_or_ge d c with hdc | hle
  · rw [Set.Icc_eq_empty_of_lt hdc]; exact tendstoUniformlyOn_empty
  · refine (hη.tendstoUniformlyOn_localMollify isOpen_Ioo isCompact_Icc hcd
      (hf.mono Set.Ioo_subset_Icc_self)).congr ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.mpr (hcd ⟨le_rfl, hle⟩).1)
      (sub_pos.mpr (hcd ⟨hle, le_rfl⟩).2))] with ε hε t ht
    have hε_lo : ε < c - a₀ := hε.2.trans_le (min_le_left _ _)
    have hε_hi : ε < b₀ - d := hε.2.trans_le (min_le_right _ _)
    exact (hη.cutoffMollify_eq_localMollify hε.1 ⟨by linarith [ht.1], by linarith [ht.2]⟩ f).symm

private lemma deriv_cutoffMollify_eq_cutoffMollify_derivWithin (hη : IsUnitMollifier η)
    {a₀ b₀ ε t : ℝ} (hε : 0 < ε) {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Set.Icc a₀ b₀))
    (ht : t ∈ Set.Ioo (a₀ + ε) (b₀ - ε)) :
    deriv (cutoffMollify η a₀ b₀ ε g) t =
      cutoffMollify η a₀ b₀ ε (derivWithin g (Set.Icc a₀ b₀)) t := by
  have hab : a₀ < b₀ := by linarith [ht.1, ht.2]
  have hd_cut := hη.iteratedDeriv_cutoffMollify hε hg.continuousOn.integrableOn_Icc 1 t
  simp only [iteratedDeriv_one] at hd_cut
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le] at hd_cut; rw [hd_cut]
  set v : ℝ → ℝ := fun u ↦ -rescaledMollifier η ε (t - u)
  set v' : ℝ → ℝ := fun u ↦ deriv (rescaledMollifier η ε) (t - u)
  have hg_deriv : ∀ u ∈ Set.uIcc a₀ b₀,
      HasDerivWithinAt g (derivWithin g (Set.Icc a₀ b₀) u) (Set.uIcc a₀ b₀) u := by
    rw [Set.uIcc_of_le hab.le]
    exact fun u hu ↦ (hg.differentiableOn one_ne_zero u hu).hasDerivWithinAt
  have hv_deriv : ∀ u ∈ Set.uIcc a₀ b₀, HasDerivWithinAt v (v' u) (Set.uIcc a₀ b₀) u := fun u _ ↦ by
    have hd_sub : HasDerivAt (fun s : ℝ ↦ t - s) (0 - 1) u :=
      HasDerivAt.sub (hasDerivAt_const u t) (hasDerivAt_id u)
    have hd_φ : HasDerivAt (rescaledMollifier η ε) (deriv (rescaledMollifier η ε) (t - u))
        (t - u) := (((hη.contDiff_rescaledMollifier ε).differentiable (by simp)) (t - u)).hasDerivAt
    have hd_v : HasDerivAt v (-(deriv (rescaledMollifier η ε) (t - u) * (0 - 1))) u :=
      (HasDerivAt.comp (h₂ := rescaledMollifier η ε) (h := fun s : ℝ ↦ t - s) u hd_φ hd_sub).neg
    rw [show -(deriv (rescaledMollifier η ε) (t - u) * (0 - 1)) = v' u by dsimp [v']; ring] at hd_v
    exact hd_v.hasDerivWithinAt
  have hg'_int : IntervalIntegrable (derivWithin g (Set.Icc a₀ b₀)) volume a₀ b₀ :=
    (hg.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).intervalIntegrable_of_Icc hab.le
  have hv'_cont : Continuous v' := by
    have hd_cont : Continuous (deriv (rescaledMollifier η ε)) := by
      rw [← iteratedDeriv_one]
      exact (contDiff_top_iteratedDeriv (hη.contDiff_rescaledMollifier ε) 1).continuous
    exact hd_cont.comp (continuous_const.sub continuous_id)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hg_deriv hv_deriv hg'_int (hv'_cont.intervalIntegrable a₀ b₀)
  have hvb : v b₀ = 0 := neg_eq_zero.mpr <|
    hη.rescaledMollifier_eq_zero_of_notMem_Icc hε fun h ↦ by linarith [ht.2, h.1]
  have hva : v a₀ = 0 := neg_eq_zero.mpr <|
    hη.rescaledMollifier_eq_zero_of_notMem_Icc hε fun h ↦ by linarith [ht.1, h.2]
  rw [hibp, hvb, hva, mul_zero, mul_zero, sub_self, zero_sub,
    cutoffMollify_eq_intervalIntegral η hab.le ε _ t]
  simp only [v, mul_neg, intervalIntegral.integral_neg, neg_neg]

/-- **Derivative commutation for `cutoffMollify` on `C^k([a₀, b₀])`** for `j ≤ k` and
`t ∈ (a₀ + ε, b₀ - ε)`. -/
theorem IsUnitMollifier.iteratedDeriv_cutoffMollify_eq_cutoffMollify_iteratedDerivWithin
    (hη : IsUnitMollifier η) {k j : ℕ} {a₀ b₀ ε t : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Set.Icc a₀ b₀)) (hj : j ≤ k) (ht : t ∈ Set.Ioo (a₀ + ε) (b₀ - ε)) :
    iteratedDeriv j (cutoffMollify η a₀ b₀ ε f) t =
      cutoffMollify η a₀ b₀ ε (iteratedDerivWithin j f (Set.Icc a₀ b₀)) t := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    have hg_cd1 : ContDiffOn ℝ 1 (iteratedDerivWithin j f (Set.Icc a₀ b₀)) (Set.Icc a₀ b₀) :=
      ((contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
        (uniqueDiffOn_Icc (by linarith [ht.1, ht.2]))).mp (hf.of_le (by exact_mod_cast hj))).2
    have hev : iteratedDeriv j (cutoffMollify η a₀ b₀ ε f) =ᶠ[𝓝 t]
        cutoffMollify η a₀ b₀ ε (iteratedDerivWithin j f (Set.Icc a₀ b₀)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using ih (Nat.le_of_succ_le hj) hs
    rw [iteratedDeriv_succ, hev.deriv_eq,
      deriv_cutoffMollify_eq_cutoffMollify_derivWithin hη hε hg_cd1 ht, ← iteratedDerivWithin_succ]

/-- **Derivative commutation for `cutoffMollify` when `f ∈ C^k(I)` on an open set `I ⊇ [a₀, b₀]`.**
-/
theorem IsUnitMollifier.iteratedDeriv_cutoffMollify_eq_cutoffMollify_iteratedDeriv
    (hη : IsUnitMollifier η) {k j : ℕ} {I : Set ℝ} (hI : IsOpen I) {a₀ b₀ ε t : ℝ}
    (hsub : Set.Icc a₀ b₀ ⊆ I) (hε : 0 < ε) {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f I) (hj : j ≤ k)
    (ht : t ∈ Set.Ioo (a₀ + ε) (b₀ - ε)) :
    iteratedDeriv j (cutoffMollify η a₀ b₀ ε f) t =
      cutoffMollify η a₀ b₀ ε (iteratedDeriv j f) t := by
  rw [hη.iteratedDeriv_cutoffMollify_eq_cutoffMollify_iteratedDerivWithin hε (hf.mono hsub) hj ht,
    cutoffMollify_apply, cutoffMollify_apply]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith [ht.1, ht.2]))
    ((hf.contDiffAt (hI.mem_nhds (hsub hu))).of_le (by exact_mod_cast hj)) hu]

/-- **Derivative commutation for `localMollify` on open intervals** for `t ∈ erodedSet I ε`. -/
theorem IsUnitMollifier.iteratedDeriv_localMollify_eq_localMollify_iteratedDeriv
    (hη : IsUnitMollifier η) {k j : ℕ} {I : Set ℝ} (hI_ord : OrdConnected I) (hI : IsOpen I)
    {ε t : ℝ} (hε : 0 < ε) {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f I) (hj : j ≤ k)
    (ht : t ∈ erodedSet I ε) :
    iteratedDeriv j (localMollify η ε f) t = localMollify η ε (iteratedDeriv j f) t := by
  have ht_int : t ∈ interior (erodedSet I ε) := by rwa [(isOpen_erodedSet hI ε).interior_eq]
  obtain ⟨a₀, b₀, hab_sub, ht_Ioo, hev⟩ :=
    exists_cutoff_window_of_mem_interior_erodedSet hη hI_ord hε ht_int f
  rw [(eventuallyEq_iteratedDeriv hev j).self_of_nhds,
    hη.iteratedDeriv_cutoffMollify_eq_cutoffMollify_iteratedDeriv hI hab_sub hε hf hj ht_Ioo,
    hη.cutoffMollify_eq_localMollify hε (Set.Ioo_subset_Icc_self ht_Ioo)]

end ConvergenceAndCommutation

end PaperLib.Function

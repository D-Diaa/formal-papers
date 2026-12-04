/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.EulerSingular

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Two-Simple-Pole Fuchsian Differential Equations and Resonant Dichotomy

Complex-analytic and real-analytic theory of the general two-simple-pole first-order linear Fuchsian
differential equation `(x - a)(x - b) y' + c y = g(x)` over nontrivially normed fields and over `ℂ`
and `ℝ`, including its symmetric unfolding specialization `(x² - s²) y' + α y = g(x)` and its
confluence (`a = b = 0, c = 1`) to the irregular rank-`1` generalized Euler equation
`x² y' + y = g(x)` (`ODE.IsGeneralizedEulerSolOn`):

1. **Two-pole Fuchsian solution predicate**: `PaperLib.ODE.IsTwoPoleFuchsianSolOn` over arbitrary
   nontrivially normed fields, symmetry in `(a, b)`, linear closure, monotonicity, congruence,
   symmetric unfolding characterization, and confluence to `ODE.IsGeneralizedEulerSolOn`.
2. **Complex slit geometry, homogeneous kernels, monodromy, and pole uniqueness**: openness and
   preconnectedness of `ℂ \ segment ℝ a b` (`PaperLib.ODE.isOpen_compl_segment`,
   `PaperLib.ODE.isPreconnected_compl_segment`), exact slit-plane characterization
   `(z - b) / (z - a) ∈ Complex.slitPlane ↔ z ∉ segment ℝ a b`
   (`PaperLib.ODE.div_sub_mem_slitPlane_iff`), the complex slit kernel
   `PaperLib.ODE.twoPoleFuchsianHomKernelℂ`, the monodromy factor
   `PaperLib.ODE.twoPoleFuchsianMonodromyFactor` and ramification criteria
   (`PaperLib.ODE.twoPoleFuchsianMonodromyFactor_eq_one_iff`,
   `PaperLib.ODE.twoPoleFuchsianMonodromyFactor_ofReal_eq_one_iff`), the real kernel
   `PaperLib.ODE.twoPoleFuchsianHomKernelℝ`, complex and real difference classification, and
   right-side boundedness uniqueness at `x = a` for `b < a` and `0 < c`
   (`PaperLib.ODE.eqOn_Ioi_of_isTwoPoleFuchsianSolOn_of_bdd`).
3. **General-`n` resonant dichotomy at `c = n (a - b)` (`b < a`, `n ≥ 1`)**: for every real
   polynomial `P : ℝ[X]`, `PaperLib.ODE.fuchsianResonantLogCoeff a b n P` governs the
   `((x - b) / (a - x))^n log (x - b)` term in the complete closed-form solution family on `(b, a)`
   (`PaperLib.ODE.isTwoPoleFuchsianSolOn_Ioo_resonant_iff`), yielding the sharp dichotomy between
   failure of `C^n`/analytic extension at `b` when
   `PaperLib.ODE.fuchsianResonantLogCoeff a b n P ≠ 0`
   (`PaperLib.ODE.not_contDiffWithinAt_of_fuchsianResonantLogCoeff_ne_zero`) and full analytic
   continuation on `ℝ \ {a}` when `PaperLib.ODE.fuchsianResonantLogCoeff a b n P = 0`
   (`PaperLib.ODE.exists_analyticAt_extension_of_fuchsianResonantLogCoeff_eq_zero`,
   `PaperLib.ODE.exists_analyticAt_extension_iff_fuchsianResonantLogCoeff_eq_zero`).

## Main definitions

* `PaperLib.ODE.IsTwoPoleFuchsianSolOn`: solution predicate `(x - a)(x - b) y' + c y = g(x)` on
  `S ⊆ 𝕜` via `HasDerivWithinAt`.
* `PaperLib.ODE.twoPoleFuchsianHomKernelℂ`, `PaperLib.ODE.twoPoleFuchsianMonodromyFactor`,
  `PaperLib.ODE.twoPoleFuchsianHomKernelℝ`: complex slit kernel, monodromy factor, and real
  homogeneous kernel.
* `PaperLib.ODE.fuchsianResonantForcingPoly`, `PaperLib.ODE.fuchsianResonantLogCoeff`,
  `PaperLib.ODE.fuchsianResonantSolPoly`, `PaperLib.ODE.fuchsianResonantAnalyticPart`: transformed
  forcing polynomial `F_P`, logarithmic obstruction `c_n(P) = [u^n] F_P`, polynomial Euler
  solution `Q_P`, and rational analytic part `A_{n,P}`.

## Main results

* `PaperLib.ODE.isTwoPoleFuchsianSolOn_iff`, `PaperLib.ODE.isTwoPoleFuchsianSolOn_comm`,
  `PaperLib.ODE.IsTwoPoleFuchsianSolOn.mono`, `PaperLib.ODE.IsTwoPoleFuchsianSolOn.congr`,
  `PaperLib.ODE.IsTwoPoleFuchsianSolOn.zero`, `PaperLib.ODE.IsTwoPoleFuchsianSolOn.add`,
  `PaperLib.ODE.IsTwoPoleFuchsianSolOn.neg`, `PaperLib.ODE.IsTwoPoleFuchsianSolOn.sub`,
  `PaperLib.ODE.IsTwoPoleFuchsianSolOn.smul`, `PaperLib.ODE.isTwoPoleFuchsianSolOn_neg_self_iff`,
  `PaperLib.ODE.isTwoPoleFuchsianSolOn_zero_zero_one`: structural properties, symmetric unfolding,
  and irregular Euler confluence.
* `PaperLib.ODE.isOpen_compl_segment`, `PaperLib.ODE.isPreconnected_compl_segment`,
  `PaperLib.ODE.div_sub_mem_slitPlane_iff`: exact characterization and topology of
  `ℂ \ segment ℝ a b`.
* `PaperLib.ODE.twoPoleFuchsianHomKernelℝ_pos`,
  `PaperLib.ODE.twoPoleFuchsianHomKernelℝ_eq_of_mem_Ioi`,
  `PaperLib.ODE.twoPoleFuchsianHomKernelℝ_eq_of_mem_Ioo`,
  `PaperLib.ODE.hasDerivAt_twoPoleFuchsianHomKernelℂ`,
  `PaperLib.ODE.twoPoleFuchsianHomKernelℂ_ne_zero`,
  `PaperLib.ODE.differentiableOn_twoPoleFuchsianHomKernelℂ`,
  `PaperLib.ODE.isTwoPoleFuchsianSolOn_twoPoleFuchsianHomKernelℂ`,
  `PaperLib.ODE.twoPoleFuchsianMonodromyFactor_eq_one_iff`,
  `PaperLib.ODE.twoPoleFuchsianMonodromyFactor_ofReal_eq_one_iff`,
  `PaperLib.ODE.hasDerivAt_twoPoleFuchsianHomKernelℝ`,
  `PaperLib.ODE.isTwoPoleFuchsianSolOn_twoPoleFuchsianHomKernelℝ`,
  `PaperLib.ODE.sub_eq_const_mul_twoPoleFuchsianHomKernelℂ_of_isTwoPoleFuchsianSolOn`,
  `PaperLib.ODE.sub_eq_const_mul_twoPoleFuchsianHomKernelℝ_of_isTwoPoleFuchsianSolOn`,
  `PaperLib.ODE.tendsto_twoPoleFuchsianHomKernelℝ_nhdsGT`,
  `PaperLib.ODE.eqOn_Ioi_of_isTwoPoleFuchsianSolOn_of_bdd`: holomorphy, monodromy ramification,
  difference classification, and right-side boundedness uniqueness at `a`.
* `PaperLib.ODE.analyticOnNhd_and_deriv_fuchsianResonantAnalyticPart`,
  `PaperLib.ODE.isTwoPoleFuchsianSolOn_Ioo_resonant_iff`,
  `PaperLib.ODE.not_contDiffWithinAt_of_fuchsianResonantLogCoeff_ne_zero`,
  `PaperLib.ODE.exists_analyticAt_extension_of_fuchsianResonantLogCoeff_eq_zero`,
  `PaperLib.ODE.exists_analyticAt_extension_iff_fuchsianResonantLogCoeff_eq_zero`: complete
  general-`n` resonant solution family and sharp logarithmic-versus-analytic dichotomy at `b`.

## References

* Y. Ilyashenko and S. Yakovenko, *Lectures on Analytic Differential Equations*, Graduate Studies in
  Mathematics 86, American Mathematical Society, Providence, RI (2007), DOI `10.1090/gsm/086`.
* P. Hartman, *Ordinary Differential Equations*, Classics in Applied Mathematics 38, SIAM,
  Philadelphia, PA (2002), DOI `10.1137/1.9780898719222`.
-/

public section

open Filter Set
open scoped Topology Polynomial

namespace PaperLib.ODE

/-! ### 1. Two-Simple-Pole Fuchsian Equation Predicate -/

section FuchsianPredicate

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- `y : 𝕜 → 𝕜` solves `(x - a) * (x - b) * y' + c * y = g(x)` on `S ⊆ 𝕜` via
`HasDerivWithinAt`. -/
@[expose]
def IsTwoPoleFuchsianSolOn (a b c : 𝕜) (g y : 𝕜 → 𝕜) (S : Set 𝕜) : Prop :=
  ∀ x ∈ S, ∃ y', HasDerivWithinAt y y' S x ∧ (x - a) * (x - b) * y' + c * y x = g x

/-- Characterization of `PaperLib.ODE.IsTwoPoleFuchsianSolOn` as a pointwise derivative
identity. -/
@[grind =]
theorem isTwoPoleFuchsianSolOn_iff {a b c : 𝕜} {g y : 𝕜 → 𝕜} {S : Set 𝕜} :
    IsTwoPoleFuchsianSolOn a b c g y S ↔
      ∀ x ∈ S, ∃ y', HasDerivWithinAt y y' S x ∧ (x - a) * (x - b) * y' + c * y x = g x := by rfl

/-- Swapping the two poles `a` and `b` leaves `PaperLib.ODE.IsTwoPoleFuchsianSolOn` unchanged. -/
theorem isTwoPoleFuchsianSolOn_comm {a b c : 𝕜} {g y : 𝕜 → 𝕜} {S : Set 𝕜} :
    IsTwoPoleFuchsianSolOn a b c g y S ↔ IsTwoPoleFuchsianSolOn b a c g y S := by
  simp only [isTwoPoleFuchsianSolOn_iff]
  constructor <;> intro h x hx <;> obtain ⟨y', hdy, heq⟩ := h x hx <;>
    exact ⟨y', hdy, by linear_combination heq⟩

/-- Subset monotonicity for `PaperLib.ODE.IsTwoPoleFuchsianSolOn`. -/
theorem IsTwoPoleFuchsianSolOn.mono {a b c : 𝕜} {g y : 𝕜 → 𝕜} {S T : Set 𝕜}
    (hy : IsTwoPoleFuchsianSolOn a b c g y T) (hST : S ⊆ T) :
    IsTwoPoleFuchsianSolOn a b c g y S :=
  fun x hx ↦ let ⟨y', hdy, heq⟩ := hy x (hST hx); ⟨y', hdy.mono hST, heq⟩

/-- Congruence of `PaperLib.ODE.IsTwoPoleFuchsianSolOn` under pointwise equality on `S`. -/
theorem IsTwoPoleFuchsianSolOn.congr {a b c : 𝕜} {g₁ g₂ y₁ y₂ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hy : IsTwoPoleFuchsianSolOn a b c g₁ y₁ S) (hg : Set.EqOn g₁ g₂ S)
    (hyeq : Set.EqOn y₁ y₂ S) : IsTwoPoleFuchsianSolOn a b c g₂ y₂ S := fun x hx ↦
  let ⟨y', hdy, heq⟩ := hy x hx
  ⟨y', hdy.congr hyeq.symm (hyeq hx).symm, by rw [← hyeq hx, ← hg hx, heq]⟩

/-- The zero function solves the homogeneous two-pole Fuchsian equation on any subset `S`. -/
theorem IsTwoPoleFuchsianSolOn.zero (a b c : 𝕜) (S : Set 𝕜) :
    IsTwoPoleFuchsianSolOn a b c (0 : 𝕜 → 𝕜) (0 : 𝕜 → 𝕜) S := fun x _ ↦
  ⟨0, hasDerivWithinAt_const x S (0 : 𝕜), by simp⟩

/-- Sum of two two-pole Fuchsian solutions on `S`. -/
theorem IsTwoPoleFuchsianSolOn.add {a b c : 𝕜} {g₁ g₂ y₁ y₂ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hy₁ : IsTwoPoleFuchsianSolOn a b c g₁ y₁ S)
    (hy₂ : IsTwoPoleFuchsianSolOn a b c g₂ y₂ S) :
    IsTwoPoleFuchsianSolOn a b c (g₁ + g₂) (y₁ + y₂) S := fun x hx ↦ by
  obtain ⟨y₁', hdy₁, heq₁⟩ := hy₁ x hx
  obtain ⟨y₂', hdy₂, heq₂⟩ := hy₂ x hx
  refine ⟨y₁' + y₂', hdy₁.add hdy₂, ?_⟩
  simp only [Pi.add_apply]
  linear_combination heq₁ + heq₂

/-- Negation of a two-pole Fuchsian solution on `S`. -/
theorem IsTwoPoleFuchsianSolOn.neg {a b c : 𝕜} {g y : 𝕜 → 𝕜} {S : Set 𝕜}
    (hy : IsTwoPoleFuchsianSolOn a b c g y S) :
    IsTwoPoleFuchsianSolOn a b c (-g) (-y) S := fun x hx ↦ by
  obtain ⟨y', hdy, heq⟩ := hy x hx
  refine ⟨-y', hdy.neg, ?_⟩
  simp only [Pi.neg_apply]
  linear_combination -heq

/-- Difference of two two-pole Fuchsian solutions on `S`. -/
theorem IsTwoPoleFuchsianSolOn.sub {a b c : 𝕜} {g₁ g₂ y₁ y₂ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hy₁ : IsTwoPoleFuchsianSolOn a b c g₁ y₁ S)
    (hy₂ : IsTwoPoleFuchsianSolOn a b c g₂ y₂ S) :
    IsTwoPoleFuchsianSolOn a b c (g₁ - g₂) (y₁ - y₂) S := fun x hx ↦ by
  obtain ⟨y₁', hdy₁, heq₁⟩ := hy₁ x hx
  obtain ⟨y₂', hdy₂, heq₂⟩ := hy₂ x hx
  refine ⟨y₁' - y₂', hdy₁.sub hdy₂, ?_⟩
  simp only [Pi.sub_apply]
  linear_combination heq₁ - heq₂

/-- Scalar multiple of a two-pole Fuchsian solution on `S`. -/
theorem IsTwoPoleFuchsianSolOn.smul {a b c : 𝕜} {g y : 𝕜 → 𝕜} {S : Set 𝕜}
    (hy : IsTwoPoleFuchsianSolOn a b c g y S) (k : 𝕜) :
    IsTwoPoleFuchsianSolOn a b c (k • g) (k • y) S := fun x hx ↦ by
  obtain ⟨y', hdy, heq⟩ := hy x hx
  refine ⟨k * y', hdy.const_smul k, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination k * heq

/-- Symmetric unfolding `(x² - s²) y' + α y = g(x)` as the `a = s, b = -s, c = α` case of
`PaperLib.ODE.IsTwoPoleFuchsianSolOn`. -/
theorem isTwoPoleFuchsianSolOn_neg_self_iff {s α : 𝕜} {g y : 𝕜 → 𝕜} {S : Set 𝕜} :
    IsTwoPoleFuchsianSolOn s (-s) α g y S ↔
      ∀ x ∈ S, ∃ y', HasDerivWithinAt y y' S x ∧ (x ^ 2 - s ^ 2) * y' + α * y x = g x := by
  simp only [isTwoPoleFuchsianSolOn_iff]
  constructor <;> intro h x hx <;> obtain ⟨y', hdy, heq⟩ := h x hx <;>
    exact ⟨y', hdy, by linear_combination heq⟩

/-- Confluence at `a = 0, b = 0, c = 1`: `PaperLib.ODE.IsTwoPoleFuchsianSolOn` recovers
`_root_.ODE.IsGeneralizedEulerSolOn`. -/
theorem isTwoPoleFuchsianSolOn_zero_zero_one {g y : 𝕜 → 𝕜} {S : Set 𝕜} :
    IsTwoPoleFuchsianSolOn 0 0 1 g y S ↔ _root_.ODE.IsGeneralizedEulerSolOn g y S := by
  simp only [isTwoPoleFuchsianSolOn_iff, _root_.ODE.isGeneralizedEulerSolOn_iff]
  constructor <;> intro h x hx <;> obtain ⟨y', hdy, heq⟩ := h x hx <;>
    exact ⟨y', hdy, by linear_combination heq⟩

private lemma hasDerivWithinAt_sub_twoPoleFuchsian {a b c : 𝕜} {g y₁ y₂ : 𝕜 → 𝕜} {S : Set 𝕜}
    (hy₁ : IsTwoPoleFuchsianSolOn a b c g y₁ S) (hy₂ : IsTwoPoleFuchsianSolOn a b c g y₂ S)
    {x : 𝕜} (hx : x ∈ S) (hxa : x ≠ a) (hxb : x ≠ b) :
    HasDerivWithinAt (fun t ↦ y₁ t - y₂ t)
      (-(c * (y₁ x - y₂ x)) / ((x - a) * (x - b))) S x := by
  obtain ⟨y₁', hdy₁, heq₁⟩ := hy₁ x hx
  obtain ⟨y₂', hdy₂, heq₂⟩ := hy₂ x hx
  have hden : (x - a) * (x - b) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hxa) (sub_ne_zero.mpr hxb)
  refine (hdy₁.sub hdy₂).congr_deriv ?_
  field_simp [hden]
  linear_combination heq₁ - heq₂

end FuchsianPredicate

/-! ### 2. Complex Slit Geometry -/

section SlitGeometry

private lemma mem_segment_ofReal_neg_one_one_iff {z : ℂ} :
    z ∈ segment ℝ (-1 : ℂ) (1 : ℂ) ↔ z.im = 0 ∧ -1 ≤ z.re ∧ z.re ≤ 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_im, Complex.one_im, mul_zero, Complex.add_re, Complex.mul_re,
      Complex.neg_re, Complex.one_re, sub_zero]
    exact ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨him, hlo, hhi⟩
    refine ⟨(1 - z.re) / 2, (z.re + 1) / 2, by linarith, by linarith, by ring, Complex.ext ?_ ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
        mul_zero, sub_zero]
      ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.neg_im, Complex.one_im, mul_zero, add_zero, zero_mul, neg_zero,
        him]

/-- The slit domain `ℂ \ segment ℝ a b` is open in `ℂ` for all `a, b : ℂ`. -/
theorem isOpen_compl_segment (a b : ℂ) : IsOpen (segment ℝ a b)ᶜ := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed.isOpen_compl

/-- The slit domain `ℂ \ segment ℝ a b` is preconnected for all `a, b : ℂ`. -/
theorem isPreconnected_compl_segment (a b : ℂ) : IsPreconnected (segment ℝ a b)ᶜ := by
  rcases eq_or_ne a b with rfl | hab
  · have hunion : (segment ℝ a a)ᶜ =
        ((({z : ℂ | a.im < z.im} ∪ {z : ℂ | a.re < z.re}) ∪ {z : ℂ | z.im < a.im}) ∪
          {z : ℂ | z.re < a.re}) := by
      rw [segment_same]
      ext z
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · intro hne
        by_cases hi : z.im = a.im
        · have hre : z.re ≠ a.re := fun hr ↦ hne (Complex.ext hr hi)
          rcases lt_or_gt_of_ne hre with h | h
          · exact Or.inr h
          · exact Or.inl (Or.inl (Or.inr h))
        · rcases lt_or_gt_of_ne hi with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl (Or.inl h))
      · rintro (((h | h) | h) | h) rfl <;> linarith
    rw [hunion]
    have hp1 := (convex_halfSpace_im_gt a.im).isPreconnected.union'
      ⟨a + 1 + Complex.I, by simp, by simp⟩ (convex_halfSpace_re_gt a.re).isPreconnected
    have hp2 := hp1.union' ⟨a + 1 - Complex.I, Or.inr (by simp), by simp⟩
      (convex_halfSpace_im_lt a.im).isPreconnected
    exact hp2.union' ⟨a - 1 + Complex.I, Or.inl (Or.inl (by simp)), by simp⟩
      (convex_halfSpace_re_lt a.re).isPreconnected
  · have hunit : IsPreconnected (segment ℝ (-1 : ℂ) (1 : ℂ))ᶜ := by
      have hunion : (segment ℝ (-1 : ℂ) (1 : ℂ))ᶜ =
          ((({z : ℂ | 0 < z.im} ∪ {z : ℂ | 1 < z.re}) ∪ {z : ℂ | z.im < 0}) ∪
            {z : ℂ | z.re < -1}) := by
        ext z
        rw [Set.mem_compl_iff, mem_segment_ofReal_neg_one_one_iff]
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        refine ⟨fun h ↦ ?_, fun h ⟨hi, hlo, hhi⟩ ↦ ?_⟩
        · by_cases hi : z.im = 0
          · by_cases hlo : z.re < -1
            · exact Or.inr hlo
            · exact Or.inl <| Or.inl <| Or.inr <|
                lt_of_not_ge fun hhi ↦ h ⟨hi, le_of_not_gt hlo, hhi⟩
          · rcases lt_or_gt_of_ne hi with hlt | hgt
            · exact Or.inl (Or.inr hlt)
            · exact Or.inl (Or.inl (Or.inl hgt))
        · rcases h with (((h | h) | h) | h) <;> linarith
      rw [hunion]
      have hp1 := (convex_halfSpace_im_gt 0).isPreconnected.union'
        ⟨(2 : ℂ) + Complex.I, by simp, by simp⟩ (convex_halfSpace_re_gt 1).isPreconnected
      have hp2 := hp1.union' ⟨(2 : ℂ) - Complex.I, Or.inr (by simp), by simp⟩
        (convex_halfSpace_im_lt 0).isPreconnected
      exact hp2.union' ⟨(-2 : ℂ) + Complex.I, Or.inl (Or.inl (by simp)), by simp⟩
        (convex_halfSpace_re_lt (-1)).isPreconnected
    let f : ℂ → ℂ := fun w ↦ ((b - a) / 2) * w + (a + b) / 2
    have hf_cont : Continuous f := (continuous_const.mul continuous_id).add continuous_const
    have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have hlin_eq : ∀ {u v : ℝ}, u + v = 1 →
        f (u • (-1 : ℂ) + v • (1 : ℂ)) = u • a + v • b := fun {u v} huv ↦ by
      have huvc : (u : ℂ) + (v : ℂ) = 1 := by exact_mod_cast huv
      simp only [f, Complex.real_smul, mul_neg, mul_one]
      linear_combination -((a + b) / 2) * huvc
    have himg : f '' (segment ℝ (-1 : ℂ) (1 : ℂ))ᶜ = (segment ℝ a b)ᶜ := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩ hmem
        apply hw
        obtain ⟨u, v, hu, hv, huv, heq⟩ := hmem
        refine ⟨u, v, hu, hv, huv, ?_⟩
        have hinj : Function.Injective f := fun w₁ w₂ h ↦ by
          have h1 : ((b - a) / 2) * (w₁ - w₂) = 0 := by dsimp only [f] at h; linear_combination h
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (div_ne_zero hba_ne two_ne_zero))
        exact hinj ((hlin_eq huv).trans heq)
      · intro hz
        refine ⟨(2 / (b - a)) * (z - (a + b) / 2), fun hmem ↦ hz ?_, ?_⟩
        · obtain ⟨u, v, hu, hv, huv, heq⟩ := hmem
          refine ⟨u, v, hu, hv, huv, ?_⟩
          rw [← hlin_eq huv, heq]
          dsimp only [f]
          field_simp [hba_ne]
          ring
        · dsimp only [f]
          field_simp [hba_ne]
          ring
    rw [← himg]
    exact hunit.image f hf_cont.continuousOn

/-- **Exact slit characterization**: for `a ≠ b` in `ℂ`,
`(z - b) / (z - a) ∈ Complex.slitPlane ↔ z ∉ segment ℝ a b`. -/
theorem div_sub_mem_slitPlane_iff {a b z : ℂ} (hab : a ≠ b) :
    (z - b) / (z - a) ∈ Complex.slitPlane ↔ z ∉ segment ℝ a b := by
  by_cases hza : z = a
  · rw [hza]
    simp [Complex.slitPlane, left_mem_segment ℝ a b]
  have hza_ne : z - a ≠ 0 := sub_ne_zero.mpr hza
  constructor
  · intro hslit hz_seg
    obtain ⟨u, v, hu, hv, huv, heq⟩ := hz_seg
    have hv_ne : v ≠ 0 := by
      rintro rfl
      rw [add_zero] at huv
      subst huv
      exact hza (by simpa using heq.symm)
    have huvc : (u : ℂ) + (v : ℂ) = 1 := by exact_mod_cast huv
    have hnum : z - b = (u : ℂ) * (a - b) := by
      rw [← heq]
      simp only [Complex.real_smul]
      linear_combination b * huvc
    have hden : z - a = -(v : ℂ) * (a - b) := by
      rw [← heq]
      simp only [Complex.real_smul]
      linear_combination a * huvc
    have hq : (z - b) / (z - a) = ((-(u / v) : ℝ) : ℂ) := by
      rw [hnum, hden]
      have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
      have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_ne
      push_cast
      field_simp [hab_ne, hvc]
    rw [hq, Complex.mem_slitPlane_iff] at hslit
    rcases hslit with hre | him
    · have : 0 ≤ u / v := div_nonneg hu hv
      simp only [Complex.ofReal_re] at hre
      linarith
    · simp at him
  · intro hnot
    rw [Complex.mem_slitPlane_iff]
    by_contra hnslit
    push Not at hnslit
    obtain ⟨hre, him⟩ := hnslit
    set t : ℝ := -((z - b) / (z - a)).re
    have ht : 0 ≤ t := neg_nonneg.mpr hre
    have hqt : (z - b) / (z - a) = (-t : ℂ) := by
      apply Complex.ext
      · simp [t]
      · simp [him]
    have h1t : 0 < 1 + t := by linarith
    have hzb : z - b = (-t : ℂ) * (z - a) := (div_eq_iff hza_ne).mp hqt
    apply hnot
    refine ⟨t / (1 + t), 1 / (1 + t), div_nonneg ht h1t.le, div_nonneg zero_le_one h1t.le,
      by field_simp [h1t.ne']; ring, ?_⟩
    simp only [Complex.real_smul]
    have h1tc : (1 : ℂ) + (t : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
    push_cast
    field_simp [h1tc]
    linear_combination -hzb

end SlitGeometry

/-! ### 3. Two-Pole Fuchsian Kernels, Monodromy, Difference Classification, and Pole Uniqueness -/

section FuchsianKernels

/-- Complex slit homogeneous kernel `((z - b) / (z - a)) ^ (c / (a - b))` for
`(z - a)(z - b) y' + c y = 0`. -/
@[expose]
noncomputable def twoPoleFuchsianHomKernelℂ (a b c z : ℂ) : ℂ :=
  ((z - b) / (z - a)) ^ (c / (a - b))

/-- Complex monodromy factor `exp (2π i c / (a - b))` across `segment ℝ a b`. -/
@[expose]
noncomputable def twoPoleFuchsianMonodromyFactor (a b c : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (c / (a - b)))

/-- Real homogeneous kernel `(|x - b| / |x - a|) ^ (c / (a - b))` for
`(x - a)(x - b) y' + c y = 0`. -/
@[expose]
noncomputable def twoPoleFuchsianHomKernelℝ (a b c x : ℝ) : ℝ :=
  (|x - b| / |x - a|) ^ (c / (a - b))

/-- Strict positivity of `PaperLib.ODE.twoPoleFuchsianHomKernelℝ a b c x` away from `a` and `b`. -/
theorem twoPoleFuchsianHomKernelℝ_pos {a b c x : ℝ} (h1 : x ≠ a) (h2 : x ≠ b) :
    0 < twoPoleFuchsianHomKernelℝ a b c x :=
  Real.rpow_pos_of_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr h2))
    (abs_pos.mpr (sub_ne_zero.mpr h1))) _

/-- Explicit positive-ratio formula for `PaperLib.ODE.twoPoleFuchsianHomKernelℝ a b c` on
`(a, ∞)` (`b < a`). -/
theorem twoPoleFuchsianHomKernelℝ_eq_of_mem_Ioi {a b c x : ℝ} (hba : b < a)
    (hx : x ∈ Set.Ioi a) :
    twoPoleFuchsianHomKernelℝ a b c x = ((x - b) / (x - a)) ^ (c / (a - b)) := by
  rw [twoPoleFuchsianHomKernelℝ, abs_of_pos (by linarith [hx.out]),
    abs_of_pos (sub_pos.mpr hx)]

/-- Explicit positive-ratio formula for `PaperLib.ODE.twoPoleFuchsianHomKernelℝ a b c` on
`(b, a)`. -/
theorem twoPoleFuchsianHomKernelℝ_eq_of_mem_Ioo {a b c x : ℝ} (hx : x ∈ Set.Ioo b a) :
    twoPoleFuchsianHomKernelℝ a b c x = ((x - b) / (a - x)) ^ (c / (a - b)) := by
  rw [twoPoleFuchsianHomKernelℝ, abs_of_pos (sub_pos.mpr hx.1),
    abs_of_neg (sub_neg.mpr hx.2), neg_sub]

private lemma sub_ne_zero_of_not_mem_segment {a b z : ℂ} (hz : z ∉ segment ℝ a b) :
    z - a ≠ 0 ∧ z - b ≠ 0 :=
  ⟨fun h ↦ hz (sub_eq_zero.mp h ▸ left_mem_segment ℝ a b),
    fun h ↦ hz (sub_eq_zero.mp h ▸ right_mem_segment ℝ a b)⟩

/-- Complex derivative of `PaperLib.ODE.twoPoleFuchsianHomKernelℂ a b c` on
`ℂ \ segment ℝ a b`. -/
theorem hasDerivAt_twoPoleFuchsianHomKernelℂ {a b c z : ℂ} (hab : a ≠ b)
    (hz : z ∉ segment ℝ a b) :
    HasDerivAt (twoPoleFuchsianHomKernelℂ a b c)
      (-(c * twoPoleFuchsianHomKernelℂ a b c z) / ((z - a) * (z - b))) z := by
  obtain ⟨hza, hzb⟩ := sub_ne_zero_of_not_mem_segment hz
  have hslit := (div_sub_mem_slitPlane_iff hab).mpr hz
  have hq : HasDerivAt (fun w : ℂ ↦ (w - b) / (w - a)) ((b - a) / (z - a) ^ 2) z := by
    refine (((hasDerivAt_id z).sub_const b).div ((hasDerivAt_id z).sub_const a) hza).congr_deriv ?_
    simp only [id_eq]
    field_simp [hza]
    ring
  refine ((hq.cpow_const (c := c / (a - b)) hslit).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hslit), Complex.cpow_one]
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  change (c / (a - b)) * (twoPoleFuchsianHomKernelℂ a b c z / ((z - b) / (z - a))) *
      ((b - a) / (z - a) ^ 2) =
    -(c * twoPoleFuchsianHomKernelℂ a b c z) / ((z - a) * (z - b))
  field_simp [hab_ne, hza, hzb]
  ring

/-- Nonvanishing of `PaperLib.ODE.twoPoleFuchsianHomKernelℂ a b c` on `ℂ \ segment ℝ a b`. -/
theorem twoPoleFuchsianHomKernelℂ_ne_zero {a b c z : ℂ} (hab : a ≠ b)
    (hz : z ∉ segment ℝ a b) :
    twoPoleFuchsianHomKernelℂ a b c z ≠ 0 := by
  have hslit := (div_sub_mem_slitPlane_iff hab).mpr hz
  rw [twoPoleFuchsianHomKernelℂ, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hslit)]
  exact Complex.exp_ne_zero _

/-- Holomorphy of `PaperLib.ODE.twoPoleFuchsianHomKernelℂ a b c` on `ℂ \ segment ℝ a b`. -/
theorem differentiableOn_twoPoleFuchsianHomKernelℂ {a b c : ℂ} (hab : a ≠ b) :
    DifferentiableOn ℂ (twoPoleFuchsianHomKernelℂ a b c) (segment ℝ a b)ᶜ := fun _ hz ↦
  (hasDerivAt_twoPoleFuchsianHomKernelℂ hab hz).differentiableAt.differentiableWithinAt

/-- `PaperLib.ODE.twoPoleFuchsianHomKernelℂ a b c` solves `(z - a)(z - b) y' + c y = 0` on
`ℂ \ segment ℝ a b`. -/
theorem isTwoPoleFuchsianSolOn_twoPoleFuchsianHomKernelℂ {a b c : ℂ} (hab : a ≠ b) :
    IsTwoPoleFuchsianSolOn a b c 0 (twoPoleFuchsianHomKernelℂ a b c) (segment ℝ a b)ᶜ :=
  fun z hz ↦ by
    obtain ⟨hza, hzb⟩ := sub_ne_zero_of_not_mem_segment hz
    have hz2 : (z - a) * (z - b) ≠ 0 := mul_ne_zero hza hzb
    exact ⟨_, (hasDerivAt_twoPoleFuchsianHomKernelℂ hab hz).hasDerivWithinAt,
      by simp only [Pi.zero_apply]; field_simp [hz2]; ring⟩

/-- **General monodromy triviality criterion**: `twoPoleFuchsianMonodromyFactor a b c = 1` iff
`c / (a - b) ∈ ℤ`. -/
theorem twoPoleFuchsianMonodromyFactor_eq_one_iff {a b c : ℂ} :
    twoPoleFuchsianMonodromyFactor a b c = 1 ↔ ∃ k : ℤ, c / (a - b) = (k : ℂ) := by
  rw [twoPoleFuchsianMonodromyFactor, Complex.exp_eq_one_iff]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, mul_left_cancel₀ hpi ?_⟩
    simpa [mul_comm] using hk
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk]; ring⟩

/-- **Positive-exponent monodromy ramification criterion**: for real `b < a` and `0 < c`,
`twoPoleFuchsianMonodromyFactor (a : ℂ) (b : ℂ) (c : ℂ) = 1 ↔ ∃ n ≥ 1, c / (a - b) = n`. -/
theorem twoPoleFuchsianMonodromyFactor_ofReal_eq_one_iff {a b c : ℝ} (hba : b < a) (hc : 0 < c) :
    twoPoleFuchsianMonodromyFactor (a : ℂ) (b : ℂ) (c : ℂ) = 1 ↔
      ∃ n : ℕ, 1 ≤ n ∧ c / (a - b) = (n : ℝ) := by
  rw [twoPoleFuchsianMonodromyFactor_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hkr : c / (a - b) = (k : ℝ) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_div] at hk
      exact_mod_cast hk
    have hk_pos : 0 < k := by
      exact_mod_cast (hkr ▸ div_pos hc (sub_pos.mpr hba) : (0 : ℝ) < k)
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk_pos.le
    exact ⟨n, by omega, by simpa using hkr⟩
  · rintro ⟨n, -, hn⟩
    refine ⟨(n : ℤ), ?_⟩
    exact_mod_cast hn

/-- Real derivative of `PaperLib.ODE.twoPoleFuchsianHomKernelℝ a b c` on `ℝ \ {a, b}`. -/
theorem hasDerivAt_twoPoleFuchsianHomKernelℝ {a b c x : ℝ} (hab : a ≠ b)
    (hx : x ∉ ({a, b} : Set ℝ)) :
    HasDerivAt (twoPoleFuchsianHomKernelℝ a b c)
      (-(c * twoPoleFuchsianHomKernelℝ a b c x) / ((x - a) * (x - b))) x := by
  have hxa : x - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (Or.inl h)
  have hxb : x - b ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (Or.inr h)
  have hfn : ∀ᶠ t in 𝓝 x, twoPoleFuchsianHomKernelℝ a b c t =
      Real.exp ((c / (a - b)) * (Real.log (t - b) - Real.log (t - a))) := by
    filter_upwards [(((Set.finite_singleton b).insert a).isClosed.isOpen_compl).mem_nhds hx]
      with t (ht : t ∉ ({a, b} : Set ℝ))
    have hta : t - a ≠ 0 := sub_ne_zero.mpr fun h ↦ ht (Or.inl h)
    have htb : t - b ≠ 0 := sub_ne_zero.mpr fun h ↦ ht (Or.inr h)
    rw [twoPoleFuchsianHomKernelℝ,
      Real.rpow_def_of_pos (div_pos (abs_pos.mpr htb) (abs_pos.mpr hta)),
      Real.log_div (abs_pos.mpr htb).ne' (abs_pos.mpr hta).ne',
      Real.log_abs, Real.log_abs, mul_comm]
  have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (t - b)) (x - b)⁻¹ x := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (Real.hasDerivAt_log hxb).comp x ((hasDerivAt_id x).sub_const b)
  have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (t - a)) (x - a)⁻¹ x := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (Real.hasDerivAt_log hxa).comp x ((hasDerivAt_id x).sub_const a)
  refine ((((hd1.sub hd2).const_mul (c / (a - b))).exp).congr_of_eventuallyEq hfn).congr_deriv ?_
  dsimp only [Pi.sub_apply]
  rw [← hfn.self_of_nhds]
  have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  field_simp [hab_ne, hxa, hxb]
  ring

/-- `PaperLib.ODE.twoPoleFuchsianHomKernelℝ a b c` solves `(x - a)(x - b) y' + c y = 0` on
`ℝ \ {a, b}`. -/
theorem isTwoPoleFuchsianSolOn_twoPoleFuchsianHomKernelℝ {a b c : ℝ} (hab : a ≠ b) :
    IsTwoPoleFuchsianSolOn a b c 0 (twoPoleFuchsianHomKernelℝ a b c) ({a, b} : Set ℝ)ᶜ :=
  fun x hx ↦ by
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (Or.inl h)
    have hxb : x - b ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (Or.inr h)
    have hx2 : (x - a) * (x - b) ≠ 0 := mul_ne_zero hxa hxb
    exact ⟨_, (hasDerivAt_twoPoleFuchsianHomKernelℝ hab hx).hasDerivWithinAt,
      by simp only [Pi.zero_apply]; field_simp [hx2]; ring⟩

/-- **Complex difference classification on connected slit domains** `U ⊆ ℂ \ segment ℝ a b`. -/
theorem sub_eq_const_mul_twoPoleFuchsianHomKernelℂ_of_isTwoPoleFuchsianSolOn {a b c : ℂ}
    (hab : a ≠ b) {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hU : U ⊆ (segment ℝ a b)ᶜ) {g y₁ y₂ : ℂ → ℂ}
    (hy₁ : IsTwoPoleFuchsianSolOn a b c g y₁ U)
    (hy₂ : IsTwoPoleFuchsianSolOn a b c g y₂ U) :
    ∃ C : ℂ, ∀ z ∈ U, y₁ z - y₂ z = C * twoPoleFuchsianHomKernelℂ a b c z := by
  let q (z : ℂ) : ℂ := (y₁ z - y₂ z) / twoPoleFuchsianHomKernelℂ a b c z
  have hq : ∀ z ∈ U, HasDerivAt q 0 z := fun z hz ↦ by
    have hz_slit := hU hz
    have hK_ne := twoPoleFuchsianHomKernelℂ_ne_zero (c := c) hab hz_slit
    obtain ⟨hza, hzb⟩ := sub_ne_zero_of_not_mem_segment hz_slit
    have hz2 : (z - a) * (z - b) ≠ 0 := mul_ne_zero hza hzb
    have hd := (hasDerivWithinAt_sub_twoPoleFuchsian hy₁ hy₂ hz
      (sub_ne_zero.mp hza) (sub_ne_zero.mp hzb)).hasDerivAt (hUo.mem_nhds hz)
    refine (hd.div (hasDerivAt_twoPoleFuchsianHomKernelℂ (c := c) hab hz_slit) hK_ne).congr_deriv
      ?_
    field_simp [hK_ne, hz2]
    ring
  obtain ⟨C, hC⟩ := hUo.exists_is_const_of_fderiv_eq_zero hUc
    (fun z hz ↦ (hq z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ by simp [(hq z hz).hasFDerivAt.fderiv])
  exact ⟨C, fun z hz ↦ (div_eq_iff (twoPoleFuchsianHomKernelℂ_ne_zero hab (hU hz))).mp (hC z hz)⟩

/-- **Real difference classification on intervals `J ⊆ ℝ` avoiding `a` and `b`**. -/
theorem sub_eq_const_mul_twoPoleFuchsianHomKernelℝ_of_isTwoPoleFuchsianSolOn {a b c : ℝ}
    (hab : a ≠ b) {J : Set ℝ} (hJ : J.OrdConnected) (ha : a ∉ J) (hb : b ∉ J)
    {g y₁ y₂ : ℝ → ℝ} (hy₁ : IsTwoPoleFuchsianSolOn a b c g y₁ J)
    (hy₂ : IsTwoPoleFuchsianSolOn a b c g y₂ J) :
    ∃ C : ℝ, ∀ x ∈ J, y₁ x - y₂ x = C * twoPoleFuchsianHomKernelℝ a b c x := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  let q (x : ℝ) : ℝ := (y₁ x - y₂ x) / twoPoleFuchsianHomKernelℝ a b c x
  have hq_within : ∀ x ∈ J, HasDerivWithinAt q 0 J x := fun x hx ↦ by
    have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
    have hxb : x ≠ b := fun h ↦ hb (h ▸ hx)
    have hx_ne : x ∉ ({a, b} : Set ℝ) := by rintro (rfl | rfl) <;> contradiction
    have hK_ne : twoPoleFuchsianHomKernelℝ a b c x ≠ 0 :=
      (twoPoleFuchsianHomKernelℝ_pos hxa hxb).ne'
    have hd := hasDerivWithinAt_sub_twoPoleFuchsian hy₁ hy₂ hx hxa hxb
    have hKd : HasDerivWithinAt (twoPoleFuchsianHomKernelℝ a b c)
        (-(c * twoPoleFuchsianHomKernelℝ a b c x) / ((x - a) * (x - b))) J x :=
      (hasDerivAt_twoPoleFuchsianHomKernelℝ (c := c) hab hx_ne).hasDerivWithinAt
    refine (hd.div hKd hK_ne).congr_deriv ?_
    have hz2 : (x - a) * (x - b) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hxa) (sub_ne_zero.mpr hxb)
    field_simp [hK_ne, hz2]
    ring
  have hq_const : ∀ u v : ℝ, u ∈ J → v ∈ J → u ≤ v → q u = q v := by
    intro u v hu hv huv
    rcases huv.eq_or_lt with rfl | hlt
    · rfl
    have hIcc : Set.Icc u v ⊆ J := hJ.out hu hv
    have hcont : ContinuousOn q (Set.Icc u v) := fun t ht ↦
      ((hq_within t (hIcc ht)).mono hIcc).continuousWithinAt
    have hd_Ioo : ∀ t ∈ Set.Ioo u v, HasDerivAt q 0 t := fun t ht ↦
      ((hq_within t (hIcc (Set.Ioo_subset_Icc_self ht))).mono hIcc).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope q (fun _ ↦ 0) hlt hcont hd_Ioo
    have huv_ne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have : q v - q u = 0 := by
      calc q v - q u = ((q v - q u) / (v - u)) * (v - u) := by field_simp [huv_ne]
        _ = 0 * (v - u) := by rw [← hξ]
        _ = 0 := zero_mul _
    linarith
  refine ⟨q x₀, fun x hx ↦ ?_⟩
  have hqx : q x = q x₀ := by
    rcases le_total x₀ x with h | h
    · exact (hq_const x₀ x hx₀ hx h).symm
    · exact hq_const x x₀ hx hx₀ h
  have hK_ne : twoPoleFuchsianHomKernelℝ a b c x ≠ 0 :=
    (twoPoleFuchsianHomKernelℝ_pos (a := a) (b := b) (c := c)
      (fun h ↦ ha (h ▸ hx)) (fun h ↦ hb (h ▸ hx))).ne'
  exact (div_eq_iff hK_ne).mp hqx

/-- Right-side blowup of `PaperLib.ODE.twoPoleFuchsianHomKernelℝ a b c` as `x → a⁺` (`b < a`,
`0 < c`). -/
theorem tendsto_twoPoleFuchsianHomKernelℝ_nhdsGT {a b c : ℝ} (hba : b < a) (hc : 0 < c) :
    Tendsto (twoPoleFuchsianHomKernelℝ a b c) (𝓝[>] a) atTop := by
  have hnum : Tendsto (fun x : ℝ ↦ x - b) (𝓝[>] a) (𝓝 (a - b)) := by
    simpa only [id_eq] using
      ((tendsto_id.sub_const b).mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ ↦ id x - b) (𝓝[>] a) (𝓝 (a - b)))
  have hden : Tendsto (fun x : ℝ ↦ (x - a)⁻¹) (𝓝[>] a) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa only [sub_self, id_eq] using
        ((tendsto_id.sub_const a).mono_left nhdsWithin_le_nhds :
          Tendsto (fun x : ℝ ↦ id x - a) (𝓝[>] a) (𝓝 (a - a)))
    · filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
      exact sub_pos.mpr hx
  have hraw : Tendsto (fun x : ℝ ↦ ((x - b) / (x - a)) ^ (c / (a - b))) (𝓝[>] a) atTop :=
    (tendsto_rpow_atTop (div_pos hc (sub_pos.mpr hba))).comp <| by
      simpa only [div_eq_mul_inv] using hnum.pos_mul_atTop (sub_pos.mpr hba) hden
  refine hraw.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
  exact (twoPoleFuchsianHomKernelℝ_eq_of_mem_Ioi hba hx).symm

/-- **Right-side boundedness uniqueness at `a`**: for `b < a` and `0 < c`, two solutions of
`(x - a)(x - b) y' + c y = g(x)` on `(a, ∞)` bounded in a right neighborhood of `a` coincide on
`(a, ∞)`. -/
theorem eqOn_Ioi_of_isTwoPoleFuchsianSolOn_of_bdd {a b c : ℝ} (hba : b < a) (hc : 0 < c)
    {g y₁ y₂ : ℝ → ℝ} (hy₁ : IsTwoPoleFuchsianSolOn a b c g y₁ (Set.Ioi a))
    (hy₂ : IsTwoPoleFuchsianSolOn a b c g y₂ (Set.Ioi a))
    (hbdd₁ : ∃ M₁ : ℝ, ∀ᶠ x in 𝓝[>] a, |y₁ x| ≤ M₁)
    (hbdd₂ : ∃ M₂ : ℝ, ∀ᶠ x in 𝓝[>] a, |y₂ x| ≤ M₂) :
    Set.EqOn y₁ y₂ (Set.Ioi a) := by
  obtain ⟨C, hC⟩ := sub_eq_const_mul_twoPoleFuchsianHomKernelℝ_of_isTwoPoleFuchsianSolOn hba.ne'
    Set.ordConnected_Ioi (lt_irrefl _) (fun h ↦ by linarith [h.out]) hy₁ hy₂
  have hC0 : C = 0 := by
    by_contra hne
    obtain ⟨M₁, hM₁⟩ := hbdd₁
    obtain ⟨M₂, hM₂⟩ := hbdd₂
    have htop : Tendsto (fun x : ℝ ↦ |y₁ x - y₂ x|) (𝓝[>] a) atTop := by
      refine ((tendsto_twoPoleFuchsianHomKernelℝ_nhdsGT hba hc).const_mul_atTop
        (abs_pos.mpr hne)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
      rw [hC x hx, abs_mul, abs_of_pos (twoPoleFuchsianHomKernelℝ_pos hx.ne' (by linarith))]
    have hle : ∀ᶠ x in 𝓝[>] a, |y₁ x - y₂ x| ≤ M₁ + M₂ := by
      filter_upwards [hM₁, hM₂] with x h1 h2
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    obtain ⟨x, hx1, hx2⟩ := ((htop.eventually_gt_atTop (M₁ + M₂)).and hle).exists
    linarith
  intro x hx
  have hx0 := hC x hx
  rw [hC0, zero_mul, sub_eq_zero] at hx0
  exact hx0

end FuchsianKernels

/-! ### 4. General-`n` Resonant Solution Family and Dichotomy at `c = n (a - b)` -/

section ResonantDichotomy

/-- Transformed forcing polynomial `F_P(u) = -((a - b) - u)^{n - 1} P(u + b)`. -/
@[expose]
noncomputable def fuchsianResonantForcingPoly (a b : ℝ) (n : ℕ) (P : ℝ[X]) : ℝ[X] :=
  -(Polynomial.C (a - b) - Polynomial.X) ^ (n - 1) * (P.comp (Polynomial.X + Polynomial.C b))

/-- Resonant logarithmic obstruction `c_n(P) = [u^n] F_P` at `x = b`. -/
@[expose]
noncomputable def fuchsianResonantLogCoeff (a b : ℝ) (n : ℕ) (P : ℝ[X]) : ℝ :=
  (fuchsianResonantForcingPoly a b n P).coeff n

/-- Explicit polynomial `Q_P(u)` solving `u Q_P'(u) - n Q_P(u) = F_P(u) - c_n(P) u^n`. -/
@[expose]
noncomputable def fuchsianResonantSolPoly (a b : ℝ) (n : ℕ) (P : ℝ[X]) : ℝ[X] :=
  let F := fuchsianResonantForcingPoly a b n P
  ∑ j ∈ Finset.range (F.natDegree + 1),
    if j = n then 0 else Polynomial.monomial j (F.coeff j / ((j : ℝ) - n))

/-- Explicit rational analytic part `Q_P(x - b) / (a - x)^n` on `ℝ \ {a}`. -/
@[expose]
noncomputable def fuchsianResonantAnalyticPart (a b : ℝ) (n : ℕ) (P : ℝ[X]) (x : ℝ) : ℝ :=
  (fuchsianResonantSolPoly a b n P).eval (x - b) / (a - x) ^ n

private lemma coeff_X_mul_derivative_poly (q : ℝ[X]) (k : ℕ) :
    (Polynomial.X * Polynomial.derivative q).coeff k = q.coeff k * (k : ℝ) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

private lemma coeff_fuchsianResonantSolPoly (a b : ℝ) (n : ℕ) (P : ℝ[X]) (k : ℕ) :
    (fuchsianResonantSolPoly a b n P).coeff k =
      if k = n then 0 else (fuchsianResonantForcingPoly a b n P).coeff k / ((k : ℝ) - n) := by
  rw [fuchsianResonantSolPoly, Polynomial.finsetSum_coeff]
  split_ifs with hk
  · subst hk
    exact Finset.sum_eq_zero fun j _ ↦ by
      split_ifs with hjn
      · simp
      · rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff]
        exact fun h ↦ absurd h hjn
  · by_cases hd : k ∈ Finset.range ((fuchsianResonantForcingPoly a b n P).natDegree + 1)
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
          split_ifs
          · simp
          · rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff]
            exact fun h ↦ absurd h hjk)
        (fun h ↦ absurd hd h), ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        Polynomial.coeff_monomial_same]
    · rw [Finset.mem_range, not_lt] at hd
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd, zero_div]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj
        split_ifs
        · simp
        · rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff]
          omega

private lemma polynomial_euler_identity_fuchsianResonantSolPoly (a b : ℝ) (n : ℕ) (P : ℝ[X]) :
    Polynomial.X * Polynomial.derivative (fuchsianResonantSolPoly a b n P) -
        Polynomial.C (n : ℝ) * fuchsianResonantSolPoly a b n P =
      fuchsianResonantForcingPoly a b n P -
        Polynomial.monomial n (fuchsianResonantLogCoeff a b n P) := by
  ext k
  rw [Polynomial.coeff_sub, coeff_X_mul_derivative_poly, Polynomial.coeff_C_mul,
    Polynomial.coeff_sub, Polynomial.coeff_monomial_apply, coeff_fuchsianResonantSolPoly]
  by_cases hk : k = n
  · subst hk
    simp [fuchsianResonantLogCoeff]
  · have hne : (k : ℝ) - n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk), sub_zero]
    field_simp [hne]

private lemma hasDerivAt_div_sub_pow_fuchsian {a b : ℝ} {n : ℕ} (hn : 1 ≤ n) {v : ℝ → ℝ}
    {v' x : ℝ} (hv : HasDerivAt v v' x) (hxa : x ≠ a) :
    HasDerivAt (fun t ↦ v t / (a - t) ^ n) ((v' * (a - x) + n * v x) / (a - x) ^ (n + 1)) x ∧
      (x - a) * (x - b) * ((v' * (a - x) + n * v x) / (a - x) ^ (n + 1)) +
          (n : ℝ) * (a - b) * (v x / (a - x) ^ n) =
        (-((x - b) * v' - n * v x)) / (a - x) ^ (n - 1) := by
  have hax : a - x ≠ 0 := sub_ne_zero.mpr hxa.symm
  have hpn : (a - x) ^ (n - 1) ≠ 0 := pow_ne_zero _ hax
  have hpp : (a - x) ^ n = (a - x) * (a - x) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hps : (a - x) ^ (n + 1) = (a - x) ^ 2 * (a - x) ^ (n - 1) := by
    rw [pow_succ', hpp]
    ring
  have hden : HasDerivAt (fun t ↦ (a - t) ^ n) (-(n : ℝ) * (a - x) ^ (n - 1)) x := by
    refine (((hasDerivAt_const x a).sub (hasDerivAt_id x)).pow n).congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]
    ring
  refine ⟨(hv.div hden (pow_ne_zero n hax)).congr_deriv
    (by rw [hps, hpp]; field_simp [hax, hpn]; ring), ?_⟩
  rw [hps, hpp]
  field_simp [hax, hpn]
  ring

/-- On `ℝ \ {a}`, `PaperLib.ODE.fuchsianResonantAnalyticPart a b n P` is real-analytic and
satisfies `(x - a)(x - b) A'(x) + n (a - b) A(x) = P(x) + c_n(P) (x - b)^n / (a - x)^(n - 1)`. -/
theorem analyticOnNhd_and_deriv_fuchsianResonantAnalyticPart {a b : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (P : ℝ[X]) :
    AnalyticOnNhd ℝ (fuchsianResonantAnalyticPart a b n P) {a}ᶜ ∧
      ∀ x ≠ a, ∃ y', HasDerivAt (fuchsianResonantAnalyticPart a b n P) y' x ∧
        (x - a) * (x - b) * y' + (n : ℝ) * (a - b) * fuchsianResonantAnalyticPart a b n P x =
          P.eval x + fuchsianResonantLogCoeff a b n P * (x - b) ^ n / (a - x) ^ (n - 1) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hpoly : AnalyticAt ℝ (fun u ↦ (fuchsianResonantSolPoly a b n P).eval u) (x - b) := by
      rw [show (fun u ↦ (fuchsianResonantSolPoly a b n P).eval u) =
          fun u ↦ ∑ i ∈ Finset.range ((fuchsianResonantSolPoly a b n P).natDegree + 1),
            (fuchsianResonantSolPoly a b n P).coeff i * u ^ i from
        funext fun u ↦ (fuchsianResonantSolPoly a b n P).eval_eq_sum_range u]
      exact Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (analyticAt_id.pow i)
    exact (hpoly.comp (f := fun t : ℝ ↦ t - b) (analyticAt_id.sub analyticAt_const)).div
      ((analyticAt_const.sub analyticAt_id).pow n) (pow_ne_zero n (sub_ne_zero.mpr (Ne.symm hx)))
  · have hQ : HasDerivAt (fun t ↦ (fuchsianResonantSolPoly a b n P).eval (t - b))
        ((Polynomial.derivative (fuchsianResonantSolPoly a b n P)).eval (x - b)) x := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        ((fuchsianResonantSolPoly a b n P).hasDerivAt (x - b)).comp x
          ((hasDerivAt_id x).sub_const b)
    obtain ⟨hd, heq⟩ := hasDerivAt_div_sub_pow_fuchsian (b := b) hn hQ hx
    refine ⟨_, hd, ?_⟩
    rw [fuchsianResonantAnalyticPart]
    rw [heq]
    have hpe := congrArg (Polynomial.eval (x - b))
      (polynomial_euler_identity_fuchsianResonantSolPoly a b n P)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_monomial] at hpe
    have hFe : (fuchsianResonantForcingPoly a b n P).eval (x - b) =
        -(a - x) ^ (n - 1) * P.eval x := by
      rw [fuchsianResonantForcingPoly]
      simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add]
      rw [show x - b + b = x by ring, show (a - b) - (x - b) = a - x by ring]
    change (-((x - b) * (Polynomial.derivative (fuchsianResonantSolPoly a b n P)).eval (x - b) -
        (n : ℝ) * (fuchsianResonantSolPoly a b n P).eval (x - b))) / (a - x) ^ (n - 1) = _
    rw [hpe, hFe]
    field_simp [pow_ne_zero (n - 1) (sub_ne_zero.mpr hx.symm)]
    ring

/-- **Complete general-`n` resonant solution family on `(b, a)`**: for `b < a`, `n ≥ 1`, and
`P : ℝ[X]`, `y` solves `(x - a)(x - b) y' + n (a - b) y = P(x)` on `(b, a)` iff
`y(x) = fuchsianResonantAnalyticPart a b n P x + fuchsianResonantLogCoeff a b n P *
((x - b) / (a - x))^n * log (x - b) + C₂ * ((x - b) / (a - x))^n`. -/
theorem isTwoPoleFuchsianSolOn_Ioo_resonant_iff {a b : ℝ} (hba : b < a) {n : ℕ} (hn : 1 ≤ n)
    (P : ℝ[X]) (y : ℝ → ℝ) :
    IsTwoPoleFuchsianSolOn a b ((n : ℝ) * (a - b)) (fun x ↦ P.eval x) y (Set.Ioo b a) ↔
      ∃ C₂ : ℝ, ∀ x ∈ Set.Ioo b a,
        y x = fuchsianResonantAnalyticPart a b n P x +
          fuchsianResonantLogCoeff a b n P * ((x - b) / (a - x)) ^ n * Real.log (x - b) +
          C₂ * ((x - b) / (a - x)) ^ n := by
  have hexp : (n : ℝ) * (a - b) / (a - b) = (n : ℝ) := by
    have hab : a - b ≠ 0 := sub_ne_zero.mpr hba.ne'
    field_simp [hab]
  let y₀ (x : ℝ) : ℝ := fuchsianResonantAnalyticPart a b n P x +
      fuchsianResonantLogCoeff a b n P * ((x - b) / (a - x)) ^ n * Real.log (x - b)
  have hy₀ : IsTwoPoleFuchsianSolOn a b ((n : ℝ) * (a - b)) (fun x ↦ P.eval x) y₀ (Set.Ioo b a) :=
    fun x hx ↦ by
      have hpos : 0 < x - b := sub_pos.mpr hx.1
      obtain ⟨A', hdA, heqA⟩ :=
        (analyticOnNhd_and_deriv_fuchsianResonantAnalyticPart (a := a) (b := b) hn P).2 x hx.2.ne
      let v (t : ℝ) : ℝ := fuchsianResonantLogCoeff a b n P * (t - b) ^ n * Real.log (t - b)
      let v' : ℝ := fuchsianResonantLogCoeff a b n P *
          ((n : ℝ) * (x - b) ^ (n - 1) * Real.log (x - b) + (x - b) ^ (n - 1))
      have hpe : (x - b) ^ n = (x - b) * (x - b) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      have hv : HasDerivAt v v' x := by
        have hp : HasDerivAt (fun t : ℝ ↦ (t - b) ^ n) ((n : ℝ) * (x - b) ^ (n - 1)) x := by
          simpa only [Function.comp_def, id_eq, mul_one] using
            (hasDerivAt_pow n (x - b)).comp x ((hasDerivAt_id x).sub_const b)
        have hl : HasDerivAt (fun t : ℝ ↦ Real.log (t - b)) (x - b)⁻¹ x := by
          simpa only [Function.comp_def, id_eq, mul_one] using
            (Real.hasDerivAt_log hpos.ne').comp x ((hasDerivAt_id x).sub_const b)
        refine ((hp.const_mul (fuchsianResonantLogCoeff a b n P)).mul hl).congr_deriv ?_
        dsimp only [v']
        rw [hpe]
        field_simp [hpos.ne']
      obtain ⟨hdL, heqL⟩ := hasDerivAt_div_sub_pow_fuchsian (b := b) hn hv hx.2.ne
      have hveq (t : ℝ) : v t / (a - t) ^ n =
          fuchsianResonantLogCoeff a b n P * ((t - b) / (a - t)) ^ n * Real.log (t - b) := by
        rw [div_pow]
        dsimp only [v]
        ring
      refine ⟨_, hdA.hasDerivWithinAt.add
        (hdL.hasDerivWithinAt.congr (fun t _ ↦ (hveq t).symm) (hveq x).symm), ?_⟩
      rw [show (x - b) * v' - (n : ℝ) * v x = fuchsianResonantLogCoeff a b n P * (x - b) ^ n by
        dsimp only [v', v]
        rw [hpe]
        ring] at heqL
      dsimp only [y₀]
      rw [← hveq x]
      linear_combination heqA + heqL
  have hK_eq : ∀ x ∈ Set.Ioo b a,
      twoPoleFuchsianHomKernelℝ a b ((n : ℝ) * (a - b)) x = ((x - b) / (a - x)) ^ n :=
    fun x hx ↦ by
      rw [twoPoleFuchsianHomKernelℝ_eq_of_mem_Ioo hx, hexp, Real.rpow_natCast]
  have hK_sol : IsTwoPoleFuchsianSolOn a b ((n : ℝ) * (a - b)) 0
      (fun x ↦ ((x - b) / (a - x)) ^ n) (Set.Ioo b a) :=
    ((isTwoPoleFuchsianSolOn_twoPoleFuchsianHomKernelℝ (c := (n : ℝ) * (a - b)) hba.ne').mono
      fun x hx h ↦ by
        rcases h with rfl | rfl
        exacts [lt_irrefl _ hx.2, lt_irrefl _ hx.1]).congr (fun _ _ ↦ rfl) hK_eq
  constructor
  · intro hy
    obtain ⟨C₂, hC₂⟩ := sub_eq_const_mul_twoPoleFuchsianHomKernelℝ_of_isTwoPoleFuchsianSolOn hba.ne'
      Set.ordConnected_Ioo (fun h ↦ lt_irrefl _ h.2) (fun h ↦ lt_irrefl _ h.1) hy hy₀
    exact ⟨C₂, fun x hx ↦ by
      have hCx := hC₂ x hx
      rw [hK_eq x hx] at hCx
      dsimp only [y₀] at hCx
      linarith⟩
  · rintro ⟨C₂, hC₂⟩
    exact (hy₀.add (hK_sol.smul C₂)).congr (fun _ _ ↦ by simp) fun x hx ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y₀]
      exact (hC₂ x hx).symm

private lemma iteratedDeriv_pow_mul_log (n : ℕ) :
    ∃ C : ℝ, ∀ u : ℝ, 0 < u →
      iteratedDeriv n (fun t : ℝ ↦ t ^ n * Real.log t) u =
        (n.factorial : ℝ) * Real.log u + C := by
  induction n with
  | zero => exact ⟨0, fun _ _ ↦ by simp⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨(n + 1 : ℝ) * C + (n.factorial : ℝ), fun u hu ↦ ?_⟩
    have hev : deriv (fun t : ℝ ↦ t ^ (n + 1) * Real.log t) =ᶠ[𝓝 u]
        fun t : ℝ ↦ (n + 1 : ℝ) * (t ^ n * Real.log t) + t ^ n := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with t (ht : 0 < t)
      have hd : HasDerivAt (fun x : ℝ ↦ x ^ (n + 1) * Real.log x)
          (((n + 1 : ℕ) : ℝ) * t ^ (n + 1 - 1) * Real.log t + t ^ (n + 1) * t⁻¹) t :=
        (hasDerivAt_pow (n + 1) t).mul (Real.hasDerivAt_log ht.ne')
      rw [hd.deriv, Nat.add_sub_cancel, pow_succ]
      push_cast
      field_simp [ht.ne']
    have hcd1 : ContDiffAt ℝ n (fun t : ℝ ↦ (n + 1 : ℝ) * (t ^ n * Real.log t)) u :=
      contDiffAt_const.mul ((contDiffAt_id.pow n).mul (Real.contDiffAt_log.mpr hu.ne'))
    have hcd2 : ContDiffAt ℝ n (fun t : ℝ ↦ t ^ n) u := contDiffAt_id.pow n
    rw [iteratedDeriv_succ', (hev.iteratedDeriv n).eq_of_nhds,
      iteratedDeriv_fun_add hcd1 hcd2,
      iteratedDeriv_const_mul_field, hC u hu, iteratedDeriv_pow, Nat.descFactorial_self,
      Nat.sub_self, pow_zero, mul_one, Nat.factorial_succ]
    push_cast
    ring

private lemma exists_eventually_abs_le_of_tendsto {f : ℝ → ℝ} {a L : ℝ}
    (h : Tendsto f (𝓝[>] a) (𝓝 L)) : ∃ M : ℝ, ∀ᶠ x in 𝓝[>] a, |f x| ≤ M := by
  refine ⟨|L| + 1, ?_⟩
  filter_upwards [h (Metric.ball_mem_nhds L zero_lt_one)] with x hx
  have hx' : |f x - L| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
  linarith [abs_sub_abs_le_abs_sub (f x) L]

/-- **Logarithmic obstruction at `b`**: whenever `b < a`, `1 ≤ n`, and
`PaperLib.ODE.fuchsianResonantLogCoeff a b n P ≠ 0`, no solution on `(b, a)` agrees in a right
neighborhood of `b` with any function `C^n` within `[b, ∞)` at `b`. -/
theorem not_contDiffWithinAt_of_fuchsianResonantLogCoeff_ne_zero {a b : ℝ} (hba : b < a)
    {n : ℕ} (hn : 1 ≤ n) {P : ℝ[X]} (hres : fuchsianResonantLogCoeff a b n P ≠ 0)
    {y y_ext : ℝ → ℝ}
    (hy : IsTwoPoleFuchsianSolOn a b ((n : ℝ) * (a - b)) (fun x ↦ P.eval x) y (Set.Ioo b a))
    (hext : ∀ᶠ x in 𝓝[>] b, y x = y_ext x) :
    ¬ ContDiffWithinAt ℝ n y_ext (Set.Ici b) b := by
  intro hcd
  obtain ⟨C₂, hC₂⟩ := (isTwoPoleFuchsianSolOn_Ioo_resonant_iff hba hn P y).mp hy
  let w (t : ℝ) : ℝ := (a - t) ^ n * y_ext t
  obtain ⟨u, hu, _, hcd_on⟩ := (((contDiffWithinAt_const.sub contDiffWithinAt_id).pow n).mul hcd :
    ContDiffWithinAt ℝ n w (Set.Ici b) b).contDiffOn (m := n) le_rfl (by simp)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hu
  have hδ' : 0 < min δ (a - b) := lt_min hδ (sub_pos.mpr hba)
  let I : Set ℝ := Set.Ico b (b + min δ (a - b))
  have hcd_I : ContDiffOn ℝ n w I := hcd_on.mono fun t ht ↦ hδ_sub
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2, min_le_left δ (a - b)]⟩,
      Set.mem_insert_of_mem _ ht.1⟩
  have htend_w : Tendsto (iteratedDeriv n w) (𝓝[>] b) (𝓝 (iteratedDerivWithin n w I b)) := by
    have htw := ((hcd_I.continuousOn_iteratedDerivWithin le_rfl
      (uniqueDiffOn_Ico b (b + min δ (a - b)))) b
      (Set.left_mem_Ico.mpr (by linarith))).tendsto.mono_left (nhdsWithin_le_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : b < b + min δ (a - b)))
          fun _ hx ↦ ⟨hx.1.le, hx.2⟩))
    refine htw.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : b < b + min δ (a - b))] with x hx
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico b (b + min δ (a - b)))
      (hcd_I.contDiffAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) Set.Ioo_subset_Ico_self))
      (Set.Ioo_subset_Ico_self hx)
  obtain ⟨M, hM⟩ := exists_eventually_abs_le_of_tendsto htend_w
  let Q₀ (t : ℝ) : ℝ := (fuchsianResonantSolPoly a b n P).eval (t - b) + C₂ * (t - b) ^ n
  have hQ₀_cd : ContDiff ℝ n Q₀ := by
    have hpoly : ContDiff ℝ n (fun t : ℝ ↦ (fuchsianResonantSolPoly a b n P).eval (t - b)) := by
      simpa [Function.comp_def, Polynomial.aeval_def] using
        (Polynomial.contDiff_aeval (𝕜 := ℝ) (fuchsianResonantSolPoly a b n P) n).comp
          (contDiff_id.sub contDiff_const : ContDiff ℝ n fun t : ℝ ↦ t - b)
    exact hpoly.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow n))
  obtain ⟨M₀, hM₀⟩ := exists_eventually_abs_le_of_tendsto <|
    (hQ₀_cd.continuous_iteratedDeriv n le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨C_log, hC_log⟩ := iteratedDeriv_pow_mul_log n
  have hw_eq : ∀ᶠ x in 𝓝[>] b, iteratedDeriv n w x = iteratedDeriv n Q₀ x +
      fuchsianResonantLogCoeff a b n P * ((n.factorial : ℝ) * Real.log (x - b) + C_log) := by
    obtain ⟨δₑ, hδₑ, hδₑ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hext
    have hδ'' : 0 < min δₑ (a - b) := lt_min hδₑ (sub_pos.mpr hba)
    filter_upwards [Ioo_mem_nhdsGT (by linarith : b < b + min δₑ (a - b))] with x hx_Ioo
    have hloc : w =ᶠ[𝓝 x]
        fun t ↦ Q₀ t + fuchsianResonantLogCoeff a b n P * ((t - b) ^ n * Real.log (t - b)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx_Ioo] with t ht_Ioo
      have htm : t ∈ Set.Ioo b a :=
        ⟨ht_Ioo.1, by linarith [ht_Ioo.2, min_le_right δₑ (a - b)]⟩
      have hte : y t = y_ext t := hδₑ_sub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2, min_le_left δₑ (a - b)]⟩, ht_Ioo.1⟩
      have hts : y t = (fuchsianResonantSolPoly a b n P).eval (t - b) / (a - t) ^ n +
          fuchsianResonantLogCoeff a b n P * ((t - b) ^ n / (a - t) ^ n) * Real.log (t - b) +
          C₂ * ((t - b) ^ n / (a - t) ^ n) := by
        simpa only [fuchsianResonantAnalyticPart, div_pow] using hC₂ t htm
      dsimp only [w, Q₀]
      rw [← hte, hts]
      field_simp [pow_ne_zero n (sub_pos.mpr htm.2).ne']
      ring
    have hxp : 0 < x - b := sub_pos.mpr hx_Ioo.1
    have hLcd : ContDiffAt ℝ n
        (fun t : ℝ ↦ fuchsianResonantLogCoeff a b n P * ((t - b) ^ n * Real.log (t - b))) x :=
      contDiffAt_const.mul (((contDiffAt_id.sub contDiffAt_const).pow n).mul
        ((Real.contDiffAt_log.mpr hxp.ne').comp x (contDiffAt_id.sub contDiffAt_const)))
    have hshift :
        iteratedDeriv n (fun t : ℝ ↦ (t - b) ^ n * Real.log (t - b)) x =
          iteratedDeriv n (fun u : ℝ ↦ u ^ n * Real.log u) (x - b) := by
      simpa only [sub_eq_add_neg] using
        congrFun (iteratedDeriv_comp_add_const (n := n) (f := fun u : ℝ ↦ u ^ n * Real.log u)
          (-b)) x
    rw [(hloc.iteratedDeriv n).eq_of_nhds, iteratedDeriv_fun_add hQ₀_cd.contDiffAt hLcd,
      iteratedDeriv_const_mul_field, hshift, hC_log (x - b) hxp]
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (x - b)) (𝓝[>] b) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · simpa only [sub_self, id_eq] using
        ((tendsto_id.sub_const b).mono_left nhdsWithin_le_nhds :
          Tendsto (fun x : ℝ ↦ id x - b) (𝓝[>] b) (𝓝 (b - b)))
    · filter_upwards [self_mem_nhdsWithin] with x (hx : b < x)
      exact sub_pos.mpr hx
  have htop : Tendsto (fun x : ℝ ↦
      |fuchsianResonantLogCoeff a b n P * ((n.factorial : ℝ) * Real.log (x - b) + C_log)|)
      (𝓝[>] b) atTop :=
    (tendsto_abs_atBot_atTop.comp ((hlog.const_mul_atBot
      (Nat.cast_pos.mpr (Nat.factorial_pos n))).atBot_add tendsto_const_nhds)).const_mul_atTop
      (abs_pos.mpr hres) |>.congr fun x ↦ (abs_mul _ _).symm
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ :=
    ((htop.eventually_gt_atTop (M + M₀)).and (hM.and (hM₀.and hw_eq))).exists
  have hle :
      |fuchsianResonantLogCoeff a b n P * ((n.factorial : ℝ) * Real.log (x - b) + C_log)| ≤
        M + M₀ := by
    rw [show fuchsianResonantLogCoeff a b n P * ((n.factorial : ℝ) * Real.log (x - b) + C_log) =
        iteratedDeriv n w x - iteratedDeriv n Q₀ x by linarith]
    exact (abs_sub _ _).trans (add_le_add hx2 hx3)
  linarith

/-- **Resonant analytic continuation through `b`**: when `b < a`, `1 ≤ n`, and
`PaperLib.ODE.fuchsianResonantLogCoeff a b n P = 0`, every solution on `(b, a)` agrees on `(b, a)`
with a real-analytic solution on all of `ℝ \ {a}`. -/
theorem exists_analyticAt_extension_of_fuchsianResonantLogCoeff_eq_zero {a b : ℝ} (hba : b < a)
    {n : ℕ} (hn : 1 ≤ n) {P : ℝ[X]} (hres : fuchsianResonantLogCoeff a b n P = 0)
    {y : ℝ → ℝ}
    (hy : IsTwoPoleFuchsianSolOn a b ((n : ℝ) * (a - b)) (fun x ↦ P.eval x) y (Set.Ioo b a)) :
    ∃ y_ext : ℝ → ℝ,
      Set.EqOn y y_ext (Set.Ioo b a) ∧
      AnalyticOnNhd ℝ y_ext {a}ᶜ ∧
      IsTwoPoleFuchsianSolOn a b ((n : ℝ) * (a - b)) (fun x ↦ P.eval x) y_ext {a}ᶜ := by
  obtain ⟨C₂, hC₂⟩ := (isTwoPoleFuchsianSolOn_Ioo_resonant_iff hba hn P y).mp hy
  refine ⟨fun x ↦ fuchsianResonantAnalyticPart a b n P x + C₂ * ((x - b) / (a - x)) ^ n,
    fun x hx ↦ by
      have hCx := hC₂ x hx
      rw [hres, zero_mul, zero_mul, add_zero] at hCx
      exact hCx,
    fun x hx ↦ ((analyticOnNhd_and_deriv_fuchsianResonantAnalyticPart hn P).1 x hx).add <|
      analyticAt_const.mul (((analyticAt_id.sub analyticAt_const).div
        (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr (Ne.symm hx))).pow n),
    fun x hx ↦ ?_⟩
  obtain ⟨A', hdA, heqA⟩ := (analyticOnNhd_and_deriv_fuchsianResonantAnalyticPart hn P).2 x hx
  have hv : HasDerivAt (fun t : ℝ ↦ C₂ * (t - b) ^ n) (C₂ * ((n : ℝ) * (x - b) ^ (n - 1))) x :=
    (by simpa only [Function.comp_def, id_eq, mul_one] using
      (hasDerivAt_pow n (x - b)).comp x ((hasDerivAt_id x).sub_const b) :
      HasDerivAt (fun t : ℝ ↦ (t - b) ^ n) _ x).const_mul C₂
  obtain ⟨hdK, heqK⟩ := hasDerivAt_div_sub_pow_fuchsian (b := b) hn hv hx
  have hKe (t : ℝ) : C₂ * (t - b) ^ n / (a - t) ^ n = C₂ * ((t - b) / (a - t)) ^ n := by
    rw [div_pow]
    ring
  refine ⟨_, (hdA.add (hdK.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (hKe t).symm))).hasDerivWithinAt, ?_⟩
  have hpx : (x - b) ^ n = (x - b) * (x - b) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [show (x - b) * (C₂ * ((n : ℝ) * (x - b) ^ (n - 1))) -
      (n : ℝ) * (C₂ * (x - b) ^ n) = 0 by rw [hpx]; ring, neg_zero, zero_div] at heqK
  rw [hres, zero_mul, zero_div, add_zero] at heqA
  dsimp only
  rw [← hKe x]
  linear_combination heqA + heqK

/-- **Sharp logarithmic-versus-analytic equivalence at `b`**: for `b < a` and `1 ≤ n`, a solution on
`(b, a)` extends analytically to `b` iff `PaperLib.ODE.fuchsianResonantLogCoeff a b n P = 0`. -/
theorem exists_analyticAt_extension_iff_fuchsianResonantLogCoeff_eq_zero {a b : ℝ} (hba : b < a)
    {n : ℕ} (hn : 1 ≤ n) (P : ℝ[X]) {y : ℝ → ℝ}
    (hy : IsTwoPoleFuchsianSolOn a b ((n : ℝ) * (a - b)) (fun x ↦ P.eval x) y (Set.Ioo b a)) :
    (∃ y_ext : ℝ → ℝ, (∀ᶠ x in 𝓝[>] b, y x = y_ext x) ∧ AnalyticAt ℝ y_ext b) ↔
      fuchsianResonantLogCoeff a b n P = 0 := by
  constructor
  · rintro ⟨y_ext, hext, hana⟩
    exact by_contra fun hne ↦ not_contDiffWithinAt_of_fuchsianResonantLogCoeff_ne_zero hba hn hne
      hy hext hana.contDiffAt.contDiffWithinAt
  · intro hres
    obtain ⟨y_ext, heq, hana, -⟩ :=
      exists_analyticAt_extension_of_fuchsianResonantLogCoeff_eq_zero hba hn hres hy
    refine ⟨y_ext, Filter.mem_of_superset (Ioo_mem_nhdsGT hba) heq,
      hana b (by simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact hba.ne)⟩

end ResonantDichotomy

/-! ### 5. Non-Vacuity and Sharpness Checks -/

section Examples

example (a b c : ℝ) : ∃ (g y : ℝ → ℝ), IsTwoPoleFuchsianSolOn a b c g y Set.univ :=
  ⟨fun x ↦ (x - a) * (x - b) + c * x, id,
    fun x _ ↦ ⟨1, (hasDerivAt_id x).hasDerivWithinAt, by simp [id_eq]⟩⟩

example (a b c : ℝ) (hc : c ≠ 0) :
    ∃ (g y : ℝ → ℝ), ¬ IsTwoPoleFuchsianSolOn a b c g y Set.univ := by
  refine ⟨0, fun _ ↦ 1, fun h ↦ ?_⟩
  obtain ⟨y', hdy, heq⟩ := h 0 (Set.mem_univ 0)
  have hy'0 : y' = 0 := (hasDerivWithinAt_univ.mp hdy).unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  simp [hy'0, hc] at heq

example : fuchsianResonantLogCoeff 1 0 1 Polynomial.X ≠ 0 := by
  simp [fuchsianResonantLogCoeff, fuchsianResonantForcingPoly]

example :
    fuchsianResonantLogCoeff 1 0 1 (Polynomial.X * (Polynomial.X - 1) + Polynomial.X) = 0 := by
  simp [fuchsianResonantLogCoeff, fuchsianResonantForcingPoly]

end Examples

end PaperLib.ODE

end

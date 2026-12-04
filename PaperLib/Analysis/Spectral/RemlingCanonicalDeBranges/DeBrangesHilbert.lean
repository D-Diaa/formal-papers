module

public import PaperLib.Analysis.Complex.DeBranges.Space
public import PaperLib.Analysis.Spectral.RemlingCanonicalDeBranges.HalfPlaneHardy
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.Complex.DeBranges.Parseval
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Complex.RealIdentity

/-!
# De Branges Hilbert Spaces, Reproducing Kernels, Sampling Bases, and `(H1)–(H3)` Characterization

This module develops de Branges reproducing kernel Hilbert spaces
`PaperLib.DeBranges.DeBrangesSpace` (built on `PaperLib.Complex.IsInDeBrangesSpace` from
`PaperLib.Analysis.Complex.DeBranges.Space`), their reproducing kernel
`PaperLib.DeBranges.deBrangesKernel` (`PaperLib.Complex.deBrangesKernel`), the orthogonal
phase-point sampling `HilbertBasis`, the de Branges `(H1)–(H3)` axiomatic characterization theorem,
and concrete non-vacuity and sharpness witnesses, proved under standard Lean axioms.

## Main definitions

* `PaperLib.DeBranges.IsInDeBrangesSpace`: predicate for entire functions `F` with `F / E` and
  `F# / E` in `H²(ℂ₊)` (`PaperLib.Complex.IsInDeBrangesSpace E 2 F`).
* `PaperLib.DeBranges.deBrangesKernel`: global `dslope`-defined reproducing kernel `K_E(w, z)`
  (`PaperLib.Complex.deBrangesKernel`).
* `PaperLib.DeBranges.DeBrangesSpace`: concrete de Branges reproducing kernel Hilbert space `ℋ(E)`
  associated to a Hermite–Biehler function `E` without real zeros.
* `PaperLib.DeBranges.DeBrangesSpace.phaseKernelBasisVec`,
  `PaperLib.DeBranges.DeBrangesSpace.hilbertBasisOfPhaseZero`: normalized kernel vectors and
  orthogonal sampling `HilbertBasis` at the real zeros of `deBrangesA E`.
* `PaperLib.DeBranges.IsDeBrangesAxiomaticSpace`: de Branges's `(H1)–(H3)` axioms for an RKHS of
  entire functions.
* `PaperLib.DeBranges.ExpLineRKHS`: one-dimensional exponential RKHS spanned by `z ↦ exp(i z)`.

## Main results

* `PaperLib.DeBranges.differentiable_deBrangesKernel`,
  `PaperLib.DeBranges.deBrangesKernel_conj_symm`,
  `PaperLib.DeBranges.deBrangesKernel_self_pos`,
  `PaperLib.DeBranges.isInDeBrangesSpace_deBrangesKernel`: entireness, Hermitian symmetry, diagonal
  positivity, and space membership of the reproducing kernel.
* `PaperLib.DeBranges.DeBrangesSpace.inner_kernelFun_toFun`,
  `PaperLib.DeBranges.DeBrangesSpace.instCompleteSpace`,
  `PaperLib.DeBranges.DeBrangesSpace.instRKHS`,
  `PaperLib.DeBranges.DeBrangesSpace.h1_blaschke`: reproducing property, completeness, RKHS
  structure, and Blaschke division invariance `(H1)`.
* `PaperLib.DeBranges.DeBrangesSpace.orthogonal_phaseKernelBasisVec_eq_bot`,
  `PaperLib.DeBranges.DeBrangesSpace.hasSum_phaseZero_sampling`,
  `PaperLib.DeBranges.exists_rotation_not_mem_deBrangesSpace`: completeness of the phase-zero
  system, Whittaker–Shannon sampling expansion, and phase-rotation dichotomy.
* `PaperLib.DeBranges.deBrangesSpace_isDeBrangesAxiomaticSpace`,
  `PaperLib.DeBranges.IsDeBrangesAxiomaticSpace.exists_isHermiteBiehler_equiv`: concrete `(H1)–(H3)`
  verification and de Branges's axiomatic characterization theorem.
* `PaperLib.DeBranges.finrank_deBrangesSpace_add_I`,
  `PaperLib.DeBranges.hasSum_expNegI_sampling`,
  `PaperLib.DeBranges.not_isDeBrangesAxiomaticSpace_expLineRKHS`: one-dimensional model,
  Paley–Wiener sampling model, and sharpness of `(H3)`.

## References

* L. de Branges, *Hilbert Spaces of Entire Functions*, Prentice–Hall, 1968.
* C. Remling, *Spectral Theory of Canonical Systems*, De Gruyter Studies in Mathematics 70, 2018.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace PaperLib.DeBranges

private lemma dslope_const_mul (c : ℂ) (f : ℂ → ℂ) (a z : ℂ) :
    dslope (fun u ↦ c * f u) a z = c * dslope f a z :=
  (eq_or_ne z a).elim (fun h ↦ by subst h; simp [dslope_same, deriv_const_mul_field]) fun h ↦ by
    rw [dslope_of_ne _ h, dslope_of_ne _ h, slope_def_field, slope_def_field]; ring

/-! ### 1. De Branges Space Predicate and Reproducing Kernel -/

section DeBrangesPredicate

/-- Entire `F` lies in `ℋ(E)` iff `F / E` and `F# / E` lie in upper-half-plane `H²(ℂ₊)`. -/
public abbrev IsInDeBrangesSpace (E F : ℂ → ℂ) : Prop :=
  Complex.IsInDeBrangesSpace E 2 F

/-- Definitional characterization of `IsInDeBrangesSpace E F`. -/
theorem isInDeBrangesSpace_def (E F : ℂ → ℂ) :
    IsInDeBrangesSpace E F ↔
      Differentiable ℂ F ∧
        IsInUpperHalfPlaneHardy (fun z ↦ F z / E z) ∧
        IsInUpperHalfPlaneHardy (fun z ↦ Complex.conjMirror F z / E z) :=
  Complex.isInDeBrangesSpace_def E 2 F

/-- Every function in `IsInDeBrangesSpace E` is entire. -/
theorem IsInDeBrangesSpace.differentiable {E F : ℂ → ℂ} (hF : IsInDeBrangesSpace E F) :
    Differentiable ℂ F :=
  Complex.IsInDeBrangesSpace.differentiable hF

/-- For `F ∈ ℋ(E)`, the quotient `z ↦ F z / E z` belongs to `H²(ℂ₊)`. -/
theorem IsInDeBrangesSpace.div_mem {E F : ℂ → ℂ} (hF : IsInDeBrangesSpace E F) :
    IsInUpperHalfPlaneHardy (fun z ↦ F z / E z) :=
  Complex.IsInDeBrangesSpace.div_mem hF

/-- For `F ∈ ℋ(E)`, the reflected quotient `z ↦ F# z / E z` belongs to `H²(ℂ₊)`. -/
theorem IsInDeBrangesSpace.conjMirror_div_mem {E F : ℂ → ℂ} (hF : IsInDeBrangesSpace E F) :
    IsInUpperHalfPlaneHardy (fun z ↦ Complex.conjMirror F z / E z) :=
  Complex.IsInDeBrangesSpace.conjMirror_div_mem hF

/-- The zero function belongs to `IsInDeBrangesSpace E` for every `E`. -/
theorem isInDeBrangesSpace_zero (E : ℂ → ℂ) : IsInDeBrangesSpace E 0 :=
  Complex.isInDeBrangesSpace_zero E 2

/-- `IsInDeBrangesSpace E` is closed under addition. -/
theorem IsInDeBrangesSpace.add {E F G : ℂ → ℂ} (hF : IsInDeBrangesSpace E F)
    (hG : IsInDeBrangesSpace E G) : IsInDeBrangesSpace E (F + G) :=
  Complex.IsInDeBrangesSpace.add one_le_two hF hG

/-- `IsInDeBrangesSpace E` is closed under complex scalar multiplication. -/
theorem IsInDeBrangesSpace.smul (c : ℂ) {E F : ℂ → ℂ} (hF : IsInDeBrangesSpace E F) :
    IsInDeBrangesSpace E (c • F) :=
  Complex.IsInDeBrangesSpace.smul c hF

/-- `IsInDeBrangesSpace E` is closed under negation. -/
theorem IsInDeBrangesSpace.neg {E F : ℂ → ℂ} (hF : IsInDeBrangesSpace E F) :
    IsInDeBrangesSpace E (-F) :=
  Complex.IsInDeBrangesSpace.neg hF

/-- `IsInDeBrangesSpace E` is closed under subtraction. -/
theorem IsInDeBrangesSpace.sub {E F G : ℂ → ℂ} (hF : IsInDeBrangesSpace E F)
    (hG : IsInDeBrangesSpace E G) : IsInDeBrangesSpace E (F - G) :=
  Complex.IsInDeBrangesSpace.sub one_le_two hF hG

/-- `IsInDeBrangesSpace E` is invariant under the Schwarz reflection `Complex.conjMirror`. -/
theorem IsInDeBrangesSpace.conjMirror {E F : ℂ → ℂ} (hF : IsInDeBrangesSpace E F) :
    IsInDeBrangesSpace E (Complex.conjMirror F) :=
  Complex.IsInDeBrangesSpace.conjMirror hF

/-- Characterization of `IsInDeBrangesSpace E (Complex.conjMirror F)` as
`IsInDeBrangesSpace E F`. -/
theorem isInDeBrangesSpace_conjMirror_iff (E F : ℂ → ℂ) :
    IsInDeBrangesSpace E (Complex.conjMirror F) ↔ IsInDeBrangesSpace E F :=
  Complex.isInDeBrangesSpace_conjMirror_iff E 2 F

/-- Scaling `E` by a nonzero complex constant leaves `IsInDeBrangesSpace E` unchanged. -/
theorem isInDeBrangesSpace_const_mul_iff {E : ℂ → ℂ} {u : ℂ} (hu : u ≠ 0) (F : ℂ → ℂ) :
    IsInDeBrangesSpace (fun z ↦ u * E z) F ↔ IsInDeBrangesSpace E F := by
  let h1 (G : ℂ → ℂ) : IsInUpperHalfPlaneHardy (fun z ↦ G z / (u * E z)) ↔
      IsInUpperHalfPlaneHardy (fun z ↦ G z / E z) :=
    ⟨fun h ↦ (h.smul u).congr fun _ _ ↦ by field_simp [hu],
      fun h ↦ (h.smul u⁻¹).congr fun _ _ ↦ by field_simp [hu]⟩
  rw [isInDeBrangesSpace_def, isInDeBrangesSpace_def]
  exact and_congr_right fun _ ↦ and_congr (h1 F) (h1 (Complex.conjMirror F))

/-- For Hermite–Biehler `E` without real zeros and `F ∈ ℋ(E)`, `F / E` is continuous on
`closedUpperHalfPlane`. -/
theorem IsInDeBrangesSpace.continuousOn_div_closedUpperHalfPlane {E F : ℂ → ℂ}
    (hE : IsHermiteBiehler E) (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) (hF : IsInDeBrangesSpace E F) :
    ContinuousOn (fun z ↦ F z / E z) closedUpperHalfPlane := by
  rw [closedUpperHalfPlane_def]
  exact Complex.IsHermiteBiehler.continuousOn_div_im_nonneg hE hE0 hF.differentiable

/-- For Hermite–Biehler `E` without real zeros and `F ∈ ℋ(E)`, `x ↦ ‖F x / E x‖ ^ 2` is
integrable on `ℝ`. -/
theorem IsInDeBrangesSpace.integrable_sq_div_boundary {E F : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) (hF : IsInDeBrangesSpace E F) :
    Integrable (fun x : ℝ ↦ ‖F (x : ℂ) / E (x : ℂ)‖ ^ 2) volume :=
  Complex.IsInDeBrangesSpace.integrable_sq_div hE hE0 hF

/-- For Hermite–Biehler `E` without real zeros and `F ∈ ℋ(E)`, the boundary trace
`x ↦ F x / E x` lies in `L²(ℝ)`. -/
theorem IsInDeBrangesSpace.memLp_div_boundary {E F : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) (hF : IsInDeBrangesSpace E F) :
    MemLp (fun x : ℝ ↦ F (x : ℂ) / E (x : ℂ)) 2 volume :=
  Complex.IsInDeBrangesSpace.memLp_boundary hE hE0 hF

/-- For Hermite–Biehler `E` without real zeros and `F ∈ ℋ(E)`, the reflected boundary trace
`x ↦ F# x / E x` lies in `L²(ℝ)`. -/
theorem IsInDeBrangesSpace.memLp_conjMirror_div_boundary {E F : ℂ → ℂ}
    (hE : IsHermiteBiehler E) (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) (hF : IsInDeBrangesSpace E F) :
    MemLp (fun x : ℝ ↦ Complex.conjMirror F (x : ℂ) / E (x : ℂ)) 2 volume :=
  Complex.IsInDeBrangesSpace.memLp_boundary hE hE0 hF.conjMirror

end DeBrangesPredicate

section ReproducingKernel

/-- Reproducing kernel `K_E(w, z)`, defined globally via `dslope` with no piecewise branch. -/
public abbrev deBrangesKernel (E : ℂ → ℂ) (w z : ℂ) : ℂ :=
  Complex.deBrangesKernel E w z

/-- Definitional unfolding of `PaperLib.DeBranges.deBrangesKernel`. -/
theorem deBrangesKernel_def (E : ℂ → ℂ) (w z : ℂ) :
    deBrangesKernel E w z =
      dslope (fun u ↦ (E (starRingEnd ℂ w) * Complex.conjMirror E u -
        E u * Complex.conjMirror E (starRingEnd ℂ w)) / (2 * (Real.pi : ℂ) * Complex.I))
        (starRingEnd ℂ w) z :=
  Complex.deBrangesKernel_def E w z

/-- For an entire function `E`, `z ↦ deBrangesKernel E w z` is entire. -/
theorem differentiable_deBrangesKernel {E : ℂ → ℂ} (hE : Differentiable ℂ E) (w : ℂ) :
    Differentiable ℂ (deBrangesKernel E w) :=
  Complex.differentiable_deBrangesKernel hE w

/-- Closed-form quotient formula for `deBrangesKernel E w z` when `z ≠ star w`. -/
theorem deBrangesKernel_of_ne (E : ℂ → ℂ) {w z : ℂ} (hz : z ≠ starRingEnd ℂ w) :
    deBrangesKernel E w z = (Complex.conjMirror E z * E (starRingEnd ℂ w) -
      E z * starRingEnd ℂ (E w)) / (2 * Real.pi * Complex.I * (z - starRingEnd ℂ w)) := by
  rw [deBrangesKernel, Complex.deBrangesKernel_of_ne E hz]
  simp only [Complex.conjMirror_apply, starRingEnd_self_apply]
  rw [mul_comm (E (starRingEnd ℂ w))]

/-- Global representation of `deBrangesKernel E` in terms of `deBrangesA E` and
`deBrangesB E`. -/
theorem deBrangesKernel_eq_deBrangesAB (E : ℂ → ℂ) (w z : ℂ) :
    deBrangesKernel E w z = dslope (fun u ↦ deBrangesB E u * deBrangesA E (starRingEnd ℂ w) -
      deBrangesA E u * deBrangesB E (starRingEnd ℂ w)) (starRingEnd ℂ w) z / Real.pi := by
  rw [deBrangesKernel, Complex.deBrangesKernel_eq_deBrangesAB]
  have hfun : (fun u ↦ (deBrangesA E (starRingEnd ℂ w) * deBrangesB E u -
      deBrangesA E u * deBrangesB E (starRingEnd ℂ w)) / (Real.pi : ℂ)) =
      fun u ↦ (Real.pi : ℂ)⁻¹ * (deBrangesB E u * deBrangesA E (starRingEnd ℂ w) -
        deBrangesA E u * deBrangesB E (starRingEnd ℂ w)) := funext fun u ↦ by
    rw [div_eq_inv_mul, mul_comm (deBrangesA E (starRingEnd ℂ w))]
  rw [hfun, dslope_const_mul, inv_mul_eq_div]

/-- Off-diagonal `A, B` quotient formula for `deBrangesKernel E w z` when `z ≠ star w`. -/
theorem deBrangesKernel_of_ne_deBrangesAB (E : ℂ → ℂ) {w z : ℂ} (hz : z ≠ starRingEnd ℂ w) :
    deBrangesKernel E w z = (deBrangesB E z * deBrangesA E (starRingEnd ℂ w) -
      deBrangesA E z * deBrangesB E (starRingEnd ℂ w)) / (Real.pi * (z - starRingEnd ℂ w)) := by
  rw [deBrangesKernel, Complex.deBrangesKernel_eq_deBrangesAB_of_ne E hz,
    mul_comm (deBrangesB E z)]

/-- Conjugate-mirror symmetry in the first argument:
`Complex.conjMirror (deBrangesKernel E w) = deBrangesKernel E (star w)`. -/
theorem conjMirror_deBrangesKernel (E : ℂ → ℂ) (w : ℂ) :
    Complex.conjMirror (deBrangesKernel E w) = deBrangesKernel E (starRingEnd ℂ w) := by
  ext z
  let k : ℂ → ℂ → ℂ := fun w' u ↦ (E (starRingEnd ℂ w') * Complex.conjMirror E u -
    E u * Complex.conjMirror E (starRingEnd ℂ w')) / (2 * (Real.pi : ℂ) * Complex.I)
  have hcm : Complex.conjMirror (k w) = k (starRingEnd ℂ w) := funext fun u ↦ by
    simp only [k, Complex.conjMirror_apply, map_div₀, map_sub, map_mul, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I, starRingEnd_self_apply]
    ring
  have hds := congrFun (conjMirror_dslope (k w) (starRingEnd ℂ w)) z
  rw [Complex.conjMirror_apply] at hds
  rw [Complex.conjMirror_apply, deBrangesKernel_def, deBrangesKernel_def]
  change starRingEnd ℂ (dslope (k w) (starRingEnd ℂ w) (starRingEnd ℂ z)) =
    dslope (k (starRingEnd ℂ w)) (starRingEnd ℂ (starRingEnd ℂ w)) z
  rw [hds, hcm, starRingEnd_self_apply]

/-- Hermitian symmetry `deBrangesKernel E w z = star (deBrangesKernel E z w)` for entire `E`. -/
theorem deBrangesKernel_conj_symm {E : ℂ → ℂ} (hE : Differentiable ℂ E) (w z : ℂ) :
    deBrangesKernel E w z = starRingEnd ℂ (deBrangesKernel E z w) :=
  (Complex.star_deBrangesKernel hE z w).symm

/-- The diagonal kernel value `deBrangesKernel E w w` is real for every entire `E`. -/
theorem deBrangesKernel_self_im {E : ℂ → ℂ} (hE : Differentiable ℂ E) (w : ℂ) :
    (deBrangesKernel E w w).im = 0 :=
  Complex.deBrangesKernel_self_im hE w

private lemma continuous_deriv_of_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Continuous (deriv f) :=
  continuousOn_univ.mp ((hf.differentiableOn.analyticOnNhd isOpen_univ).deriv).continuousOn

private lemma dslope_eq_integral {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a z : ℂ) :
    dslope f a z = ∫ t in (0 : ℝ)..1, deriv f (a + (t : ℂ) * (z - a)) := by
  by_cases hz : z = a
  · subst hz; simp [dslope_same]
  · have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ f (a + (s : ℂ) * (z - a)))
        (deriv f (a + (t : ℂ) * (z - a)) * (z - a)) t := fun t _ ↦ (hf _).hasDerivAt.comp t
      (by simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (z - a)).const_add a)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((((continuous_deriv_of_diff
      hf).comp (by fun_prop)).mul continuous_const).continuousOn.intervalIntegrable)
    simp only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul,
      add_zero, intervalIntegral.integral_mul_const] at hint
    rw [dslope_of_ne _ hz, slope_def_field, ← hint, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hz)]

/-- Joint continuity of `(w, z) ↦ deBrangesKernel E w z` on `ℂ × ℂ` for entire `E`. -/
theorem continuous_deBrangesKernel {E : ℂ → ℂ} (hE : Differentiable ℂ E) :
    Continuous (fun p : ℂ × ℂ ↦ deBrangesKernel E p.1 p.2) := by
  let p (q : (ℂ × ℂ) × ℝ) := starRingEnd ℂ q.1.1 + (q.2 : ℂ) * (q.1.2 - starRingEnd ℂ q.1.1)
  let g (q : (ℂ × ℂ) × ℝ) : ℂ := (E (starRingEnd ℂ q.1.1) * deriv (Complex.conjMirror E) (p q) -
    deriv E (p q) * Complex.conjMirror E (starRingEnd ℂ q.1.1)) / (2 * (Real.pi : ℂ) * Complex.I)
  have hp : Continuous p := by fun_prop
  have hg : Continuous g :=
    ((((hE.continuous.comp (by fun_prop)).mul ((continuous_deriv_of_diff
      (Complex.differentiable_conjMirror hE)).comp hp)).sub
      (((continuous_deriv_of_diff hE).comp hp).mul ((Complex.differentiable_conjMirror
        hE).continuous.comp (by fun_prop)))).div_const _)
  have hfun : (fun x : ℂ × ℂ ↦ deBrangesKernel E x.1 x.2) =
      fun x ↦ ∫ t in (0 : ℝ)..1, g (x, t) := funext fun x ↦ by
    rw [deBrangesKernel_def]
    let k : ℂ → ℂ := fun u ↦ (E (starRingEnd ℂ x.1) * Complex.conjMirror E u -
      E u * Complex.conjMirror E (starRingEnd ℂ x.1)) / (2 * (Real.pi : ℂ) * Complex.I)
    have hk_diff : Differentiable ℂ k :=
      (((Complex.differentiable_conjMirror hE).const_mul _).sub (hE.mul_const _)).div_const _
    have hk_der (u : ℂ) : deriv k u = (E (starRingEnd ℂ x.1) * deriv (Complex.conjMirror E) u -
        deriv E u * Complex.conjMirror E (starRingEnd ℂ x.1)) /
          (2 * (Real.pi : ℂ) * Complex.I) :=
      (((((Complex.differentiable_conjMirror hE u).hasDerivAt.const_mul _).sub
        ((hE u).hasDerivAt.mul_const _)).div_const _).deriv)
    change dslope k (starRingEnd ℂ x.1) x.2 = _
    rw [dslope_eq_integral hk_diff]
    exact intervalIntegral.integral_congr fun t _ ↦ hk_der _
  rw [hfun]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t ↦ g (x, t)) hg 0 1

/-- Upper-half-plane diagonal formula
`Re K_E(w, w) = (‖E w‖² - ‖E# w‖²) / (4 π Im w)` for `0 < w.im`. -/
theorem deBrangesKernel_self_re_of_im_pos (E : ℂ → ℂ) {w : ℂ} (hw : 0 < w.im) :
    (deBrangesKernel E w w).re =
      (‖E w‖ ^ 2 - ‖Complex.conjMirror E w‖ ^ 2) / (4 * Real.pi * w.im) := by
  have hne : w ≠ starRingEnd ℂ w :=
    fun h ↦ by have h1 := congrArg Complex.im h; simp only [Complex.conj_im] at h1; linarith
  rw [deBrangesKernel_of_ne E hne, show Complex.conjMirror E w * E (starRingEnd ℂ w) -
      E w * starRingEnd ℂ (E w) = (((‖Complex.conjMirror E w‖ ^ 2 - ‖E w‖ ^ 2) : ℝ) : ℂ) by
    rw [Complex.conjMirror_apply, Complex.conj_mul', Complex.mul_conj', Complex.norm_conj]
    push_cast; ring,
    show 2 * (Real.pi : ℂ) * Complex.I * (w - starRingEnd ℂ w) = ((-4 * Real.pi * w.im : ℝ) : ℂ)
      by rw [show w - starRingEnd ℂ w = 2 * Complex.I * (w.im : ℂ) from Complex.ext (by simp)
        (by simp [Complex.mul_im]; ring)]; push_cast; ring_nf; simp [Complex.I_sq],
    ← Complex.ofReal_div, Complex.ofReal_re]; field_simp [(by positivity : 4 * Real.pi * w.im ≠ 0)]
  ring

/-- Lower-half-plane diagonal formula
`Re K_E(w, w) = (‖E (star w)‖² - ‖E# (star w)‖²) / (4 π (-Im w))` for `w.im < 0`. -/
theorem deBrangesKernel_self_re_of_im_neg {E : ℂ → ℂ} (hE : Differentiable ℂ E) {w : ℂ}
    (hw : w.im < 0) : (deBrangesKernel E w w).re = (‖E (starRingEnd ℂ w)‖ ^ 2 -
      ‖Complex.conjMirror E (starRingEnd ℂ w)‖ ^ 2) / (4 * Real.pi * (-w.im)) := by
  have h := congrFun (conjMirror_deBrangesKernel E w) (starRingEnd ℂ w)
  rw [Complex.conjMirror_apply, starRingEnd_self_apply, ← deBrangesKernel_conj_symm hE] at h
  rw [h, deBrangesKernel_self_re_of_im_pos E (by simpa using neg_pos.mpr hw)]; simp

/-- Real-axis diagonal formula `Re K_E(x, x) = deriv φ x * ‖E x‖² / π` for entire `E` without
real zeros and phase function `φ`. -/
theorem deBrangesKernel_self_re_ofReal {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) {φ : ℝ → ℝ} (hφ : IsDeBrangesPhase E φ) (x : ℝ) :
    (deBrangesKernel E (x : ℂ) (x : ℂ)).re = deriv φ x * ‖E (x : ℂ)‖ ^ 2 / Real.pi := by
  rw [deBrangesKernel_eq_deBrangesAB, Complex.conj_ofReal, dslope_same,
    ((((differentiable_deBrangesB hE (x : ℂ)).hasDerivAt).mul_const _).fun_sub
      (((differentiable_deBrangesA hE (x : ℂ)).hasDerivAt).mul_const _)).deriv,
    Complex.div_ofReal_re, hφ.deriv_eq hE hE0 x,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hE0 x)))]; congr 2; ring

/-- Strict diagonal positivity `0 < (deBrangesKernel E w w).re` for Hermite–Biehler `E`
without real zeros. -/
theorem deBrangesKernel_self_pos {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) (w : ℂ) : 0 < (deBrangesKernel E w w).re :=
  Complex.deBrangesKernel_self_pos hE hE0 w

/-- For Hermite–Biehler `E` without real zeros, every kernel `deBrangesKernel E w` lies in
`IsInDeBrangesSpace E`. -/
theorem isInDeBrangesSpace_deBrangesKernel {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) (w : ℂ) : IsInDeBrangesSpace E (deBrangesKernel E w) :=
  Complex.deBrangesKernel_mem_deBrangesSpace hE hE0 (by norm_num) w

/-- For Hermite–Biehler `E` without real zeros, `z ↦ deBrangesKernel E w z / E z` belongs to
`H²(ℂ₊)`. -/
theorem isInUpperHalfPlaneHardy_deBrangesKernel_div {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) (w : ℂ) :
    IsInUpperHalfPlaneHardy (fun z ↦ deBrangesKernel E w z / E z) :=
  (isInDeBrangesSpace_deBrangesKernel hE hE0 w).div_mem

end ReproducingKernel

/-! ### 2. Concrete Hilbert Space `DeBrangesSpace`, `RKHS`, and Blaschke Invariance -/

section DeBrangesSpaceCore

/-- The de Branges RKHS `ℋ(E)` of a Hermite–Biehler entire `E` without real zeros. -/
structure DeBrangesSpace {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) : Type where
  /-- The underlying entire function `ℂ → ℂ`. -/
  toFun : ℂ → ℂ
  /-- Proof that `toFun` lies in the de Branges space of `E`. -/
  mem : IsInDeBrangesSpace E toFun

namespace DeBrangesSpace

variable {E : ℂ → ℂ} {hE : IsHermiteBiehler E} {hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0}

/-- Extensionality for `DeBrangesSpace` via equality of underlying functions. -/
@[ext] theorem ext_toFun {F G : DeBrangesSpace hE hE0} (h : F.toFun = G.toFun) : F = G := by
  cases F; cases G; simp only [mk.injEq]; exact h

instance : Zero (DeBrangesSpace hE hE0) := ⟨⟨0, isInDeBrangesSpace_zero E⟩⟩

instance : Add (DeBrangesSpace hE hE0) := ⟨fun F G ↦ ⟨F.toFun + G.toFun, F.mem.add G.mem⟩⟩

instance : Neg (DeBrangesSpace hE hE0) := ⟨fun F ↦ ⟨-F.toFun, F.mem.neg⟩⟩

instance : Sub (DeBrangesSpace hE hE0) := ⟨fun F G ↦ ⟨F.toFun - G.toFun, F.mem.sub G.mem⟩⟩

instance : SMul ℂ (DeBrangesSpace hE hE0) := ⟨fun c F ↦ ⟨c • F.toFun, F.mem.smul c⟩⟩

/-- Underlying function of `0 : DeBrangesSpace hE hE0`. -/
@[simp] theorem zero_toFun : (0 : DeBrangesSpace hE hE0).toFun = 0 := by rfl

/-- Underlying function of `F + G` in `DeBrangesSpace hE hE0`. -/
@[simp] theorem add_toFun (F G : DeBrangesSpace hE hE0) :
    (F + G).toFun = F.toFun + G.toFun := by rfl

/-- Underlying function of `-F` in `DeBrangesSpace hE hE0`. -/
@[simp] theorem neg_toFun (F : DeBrangesSpace hE hE0) : (-F).toFun = -F.toFun := by rfl

/-- Underlying function of `F - G` in `DeBrangesSpace hE hE0`. -/
@[simp] theorem sub_toFun (F G : DeBrangesSpace hE hE0) :
    (F - G).toFun = F.toFun - G.toFun := by rfl

/-- Underlying function of `c • F` in `DeBrangesSpace hE hE0`. -/
@[simp] theorem smul_toFun (c : ℂ) (F : DeBrangesSpace hE hE0) :
    (c • F).toFun = c • F.toFun := by rfl

instance instAddCommGroup : AddCommGroup (DeBrangesSpace hE hE0) where
  add_assoc _ _ _ := ext_toFun (add_assoc _ _ _); zero_add _ := ext_toFun (zero_add _)
  add_zero _ := ext_toFun (add_zero _); nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := ext_toFun (neg_add_cancel _); add_comm _ _ := ext_toFun (add_comm _ _)
  sub_eq_add_neg _ _ := ext_toFun (sub_eq_add_neg _ _)

instance instModule : Module ℂ (DeBrangesSpace hE hE0) where
  one_smul _ := ext_toFun (one_smul ℂ _); mul_smul _ _ _ := ext_toFun (mul_smul _ _ _)
  smul_zero _ := ext_toFun (smul_zero _); smul_add _ _ _ := ext_toFun (smul_add _ _ _)
  add_smul _ _ _ := ext_toFun (add_smul _ _ _); zero_smul _ := ext_toFun (zero_smul ℂ _)

/-- Linear map sending `F ∈ ℋ(E)` to its boundary `L²(ℝ)` trace `x ↦ F x / E x`. -/
def toLpLinearMap (hE : IsHermiteBiehler E) (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) :
    DeBrangesSpace hE hE0 →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun F := (F.mem.memLp_div_boundary hE hE0).toLp (fun x : ℝ ↦ F.toFun (x : ℂ) / E (x : ℂ))
  map_add' F G := Lp.ext <| by
    filter_upwards [(F + G).mem.memLp_div_boundary hE hE0 |>.coeFn_toLp,
      F.mem.memLp_div_boundary hE hE0 |>.coeFn_toLp, G.mem.memLp_div_boundary hE hE0 |>.coeFn_toLp,
      Lp.coeFn_add ((F.mem.memLp_div_boundary hE hE0).toLp _)
        ((G.mem.memLp_div_boundary hE hE0).toLp _)] with x h0 h1 h2 h3
    rw [h0, h3, Pi.add_apply, h1, h2, add_toFun, Pi.add_apply, add_div]
  map_smul' c F := Lp.ext <| by
    filter_upwards [(c • F).mem.memLp_div_boundary hE hE0 |>.coeFn_toLp,
      F.mem.memLp_div_boundary hE hE0 |>.coeFn_toLp,
      Lp.coeFn_smul c ((F.mem.memLp_div_boundary hE hE0).toLp _)] with x h0 h1 h2
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h2 ⊢
    rw [h0, h2, h1, smul_toFun, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

/-- The boundary `L²(ℝ)` trace map `toLpLinearMap` is injective. -/
theorem toLpLinearMap_injective (hE : IsHermiteBiehler E) (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) :
    Function.Injective (toLpLinearMap hE hE0) := fun F G hFG ↦ by
  have hsub : toLpLinearMap hE hE0 (F - G) = 0 := by rw [map_sub, hFG, sub_self]
  have hae : (fun x : ℝ ↦ (F - G).toFun (x : ℂ) / E (x : ℂ)) =ᵐ[volume] (0 : ℝ → ℂ) :=
    ((F - G).mem.memLp_div_boundary hE hE0).coeFn_toLp.symm.trans
      (by have h0 := Lp.coeFn_zero ℂ 2 (volume : Measure ℝ); rwa [← hsub] at h0)
  have hcont : Continuous (fun x : ℝ ↦ (F - G).toFun (x : ℂ) / E (x : ℂ)) :=
    ((F - G).mem.continuousOn_div_closedUpperHalfPlane hE hE0).comp_continuous
      Complex.continuous_ofReal fun _ ↦ by simp [mem_closedUpperHalfPlane]
  exact ext_toFun (Differentiable.eq_of_ofReal_eq F.mem.differentiable G.mem.differentiable
    fun x ↦ by
    have hx := congrFun ((hcont.ae_eq_iff_eq (μ := volume) continuous_zero).mp hae) x
    simp only [sub_toFun, Pi.sub_apply, Pi.zero_apply, div_eq_zero_iff] at hx
    exact sub_eq_zero.mp (hx.resolve_right (hE0 x)))

instance instNorm : Norm (DeBrangesSpace hE hE0) where norm F := ‖toLpLinearMap hE hE0 F‖

/-- `NormedSpace.Core` instance on `DeBrangesSpace hE hE0` induced by `toLpLinearMap`. -/
theorem normedCore (hE : IsHermiteBiehler E) (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) :
    NormedSpace.Core ℂ (DeBrangesSpace hE hE0) where
  norm_nonneg F := norm_nonneg (toLpLinearMap hE hE0 F)
  norm_eq_zero_iff F := ⟨fun h ↦ toLpLinearMap_injective hE hE0 ((norm_eq_zero.mp h).trans
    (map_zero _).symm), fun h ↦ by change ‖toLpLinearMap hE hE0 F‖ = 0; rw [h, map_zero, norm_zero]⟩
  norm_smul c F := by change ‖toLpLinearMap hE hE0 (c • F)‖ = _; rw [map_smul, norm_smul]; rfl
  norm_triangle F G := by
    change ‖toLpLinearMap hE hE0 (F + G)‖ ≤ _; rw [map_add]; exact norm_add_le _ _

instance instNormedAddCommGroup : NormedAddCommGroup (DeBrangesSpace hE hE0) :=
  NormedAddCommGroup.ofCore (normedCore hE hE0)

instance instNormedSpace : NormedSpace ℂ (DeBrangesSpace hE hE0) :=
  NormedSpace.ofCore (normedCore hE hE0)

instance instInner : Inner ℂ (DeBrangesSpace hE hE0) where
  inner F G := ⟪toLpLinearMap hE hE0 F, toLpLinearMap hE hE0 G⟫_ℂ

instance instInnerProductSpace : InnerProductSpace ℂ (DeBrangesSpace hE hE0) where
  norm_sq_eq_re_inner F := norm_sq_eq_re_inner (𝕜 := ℂ) (toLpLinearMap hE hE0 F)
  conj_inner_symm F G := inner_conj_symm (𝕜 := ℂ) (toLpLinearMap hE hE0 F) _
  add_left F G H := by
    change ⟪toLpLinearMap hE hE0 (F + G), _⟫_ℂ = _; rw [map_add, inner_add_left]; rfl
  smul_left F G c := by
    change ⟪toLpLinearMap hE hE0 (c • F), _⟫_ℂ = _; rw [map_smul, inner_smul_left]; rfl

/-- Canonical linear isometric embedding `F ↦ (x ↦ F x / E x)` into `L²(ℝ)`. -/
def toLp (hE : IsHermiteBiehler E) (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) :
    DeBrangesSpace hE hE0 →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toLinearMap := toLpLinearMap hE hE0; norm_map' _ := rfl

/-- Definitional expansion of `toLp hE hE0 F` as an `L²(ℝ)` representative of `F / E`. -/
theorem toLp_def (F : DeBrangesSpace hE hE0) :
    toLp hE hE0 F = (F.mem.memLp_div_boundary hE hE0).toLp (fun x : ℝ ↦ F.toFun x / E x) := by rfl

/-- Almost-everywhere equality between `toLp hE hE0 F` and `x ↦ F x / E x`. -/
theorem coeFn_toLp (F : DeBrangesSpace hE hE0) :
    (toLp hE hE0 F : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ F.toFun x / E x :=
  (F.mem.memLp_div_boundary hE hE0).coeFn_toLp

/-- Equality between the `DeBrangesSpace` norm and the `L²(ℝ)` norm of `toLp hE hE0 F`. -/
theorem norm_eq_norm_toLp (F : DeBrangesSpace hE hE0) : ‖F‖ = ‖toLp hE hE0 F‖ := by rfl

/-- Equality between the `L²(ℝ)` inner product of traces and the `DeBrangesSpace` inner
product. -/
theorem inner_toLp (F G : DeBrangesSpace hE hE0) :
    ⟪toLp hE hE0 F, toLp hE hE0 G⟫_ℂ = ⟪F, G⟫_ℂ := by rfl

/-- Integral representation of the `DeBrangesSpace` inner product in terms of `toFun`. -/
theorem inner_toFun_eq_integral (F G : DeBrangesSpace hE hE0) : ⟪F, G⟫_ℂ =
    ∫ x : ℝ, starRingEnd ℂ (F.toFun (x : ℂ) / E (x : ℂ)) * (G.toFun (x : ℂ) / E (x : ℂ)) := by
  rw [← inner_toLp F G, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_toLp F, coeFn_toLp G] with x hxF hxG
  rw [hxF, hxG, RCLike.inner_apply, mul_comm]

/-- Integral representation of `‖F‖²` in terms of `toFun`. -/
theorem norm_sq_eq_integral_toFun (F : DeBrangesSpace hE hE0) :
    ‖F‖ ^ 2 = ∫ x : ℝ, ‖F.toFun (x : ℂ) / E (x : ℂ)‖ ^ 2 := by
  have hint : (∫ x : ℝ, starRingEnd ℂ (F.toFun (x : ℂ) / E (x : ℂ)) *
      (F.toFun (x : ℂ) / E (x : ℂ))) = ∫ x : ℝ, ((‖F.toFun (x : ℂ) / E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq])
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) F, inner_toFun_eq_integral, hint, RCLike.re_eq_complex_re]
  exact ((Complex.reCLM.integral_comp_comm (F.mem.integrable_sq_div_boundary hE hE0).ofReal).symm
    |>.trans (integral_congr_ae (ae_of_all _ fun _ ↦ Complex.ofReal_re _)))

/-- The reproducing kernel function `deBrangesKernel E w` packaged in `DeBrangesSpace hE hE0`. -/
def kernelFun (w : ℂ) : DeBrangesSpace hE hE0 :=
  ⟨deBrangesKernel E w, isInDeBrangesSpace_deBrangesKernel hE hE0 w⟩

/-- The underlying function of `kernelFun w` is `deBrangesKernel E w`. -/
theorem kernelFun_toFun (w : ℂ) :
    (kernelFun (hE := hE) (hE0 := hE0) w).toFun = deBrangesKernel E w := by rfl

/-- Reproducing kernel property `⟪kernelFun w, F⟫_ℂ = F.toFun w` in `DeBrangesSpace hE hE0`. -/
theorem inner_kernelFun_toFun (w : ℂ) (F : DeBrangesSpace hE hE0) :
    ⟪kernelFun (hE := hE) (hE0 := hE0) w, F⟫_ℂ = F.toFun w := by
  rw [inner_toFun_eq_integral, kernelFun_toFun]
  have heq : (fun x : ℝ ↦ starRingEnd ℂ (deBrangesKernel E w (x : ℂ) / E (x : ℂ)) *
      (F.toFun (x : ℂ) / E (x : ℂ))) = fun x : ℝ ↦
      F.toFun (x : ℂ) * starRingEnd ℂ (deBrangesKernel E w (x : ℂ)) /
        ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := funext fun x ↦ by
    have hE_mul : ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = E (x : ℂ) * starRingEnd ℂ (E (x : ℂ)) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    rw [map_div₀, hE_mul]; field_simp [hE0 x, star_ne_zero.mpr (hE0 x)]
  rw [heq]
  exact Complex.deBranges_reproducing_integral hE hE0 F.mem w

/-- Pointwise evaluation bound `‖F.toFun w‖ ≤ ‖kernelFun w‖ * ‖F‖` via Cauchy–Schwarz. -/
theorem norm_toFun_le (F : DeBrangesSpace hE hE0) (w : ℂ) :
    ‖F.toFun w‖ ≤ ‖kernelFun (hE := hE) (hE0 := hE0) w‖ * ‖F‖ :=
  (inner_kernelFun_toFun w F).symm ▸ norm_inner_le_norm _ _

/-- Squared norm formula `‖kernelFun w‖² = (deBrangesKernel E w w).re`. -/
theorem norm_kernelFun_sq (w : ℂ) :
    ‖kernelFun (hE := hE) (hE0 := hE0) w‖ ^ 2 = (deBrangesKernel E w w).re := by
  have h1 := inner_self_eq_norm_sq (𝕜 := ℂ) (kernelFun (hE := hE) (hE0 := hE0) w)
  rw [inner_kernelFun_toFun, kernelFun_toFun] at h1; simpa using h1.symm

/-- Every reproducing kernel vector `kernelFun w` is nonzero. -/
theorem kernelFun_ne_zero (w : ℂ) : kernelFun (hE := hE) (hE0 := hE0) w ≠ 0 := fun h0 ↦ by
  have hsq : ‖kernelFun (hE := hE) (hE0 := hE0) w‖ ^ 2 = 0 := by rw [h0, norm_zero]; norm_num
  rw [norm_kernelFun_sq] at hsq; exact (deBrangesKernel_self_pos hE hE0 w).ne' hsq

private lemma isInUpperHalfPlaneHardy_of_tendsto_boundary {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    {G : ℕ → ℂ → ℂ} {G_lim : ℂ → ℂ} (hG_diff : Differentiable ℂ G_lim)
    (hG_mem : ∀ n : ℕ, IsInUpperHalfPlaneHardy (fun z ↦ G n z / E z))
    (hG_cont : ∀ n : ℕ, ContinuousOn (fun z ↦ G n z / E z) closedUpperHalfPlane)
    {B₀ : ℝ} (hG_bd : ∀ n : ℕ, ∫ x : ℝ, ‖G n (x : ℂ) / E (x : ℂ)‖ ^ 2 ≤ B₀ ^ 2)
    (hG_lim : ∀ z : ℂ, Tendsto (fun n ↦ G n z) atTop (𝓝 (G_lim z))) :
    IsInUpperHalfPlaneHardy (fun z ↦ G_lim z / E z) := by
  refine (isInUpperHalfPlaneHardy_def _).mpr ⟨hG_diff.differentiableOn.div
    hE.differentiable.differentiableOn fun z hz ↦
      hE.ne_zero_of_im_pos (mem_openUpperHalfPlane.mp hz), ⟨B₀ ^ 2, by positivity, fun y hy ↦ ?_⟩⟩
  let z (x : ℝ) : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
  let f_lim : ℝ → ℂ := fun x ↦ G_lim (z x) / E (z x)
  have hcont_y : Continuous f_lim := (hG_diff.continuous.comp (Complex.continuous_ofReal.add
    continuous_const)).div (hE.differentiable.continuous.comp (Complex.continuous_ofReal.add
    continuous_const)) fun x ↦ hE.ne_zero_of_im_pos (by simp [z, hy])
  have hpt (x : ℝ) : Tendsto (fun n : ℕ ↦ ‖G n (z x) / E (z x)‖ₑ ^ 2) atTop
      (𝓝 (‖f_lim x‖ₑ ^ 2)) :=
    (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
      (continuous_eNorm.continuousAt.tendsto.comp ((hG_lim (z x)).div_const _))
  have hfatou := MeasureTheory.lintegral_liminf_le (u := atTop) (μ := (volume : Measure ℝ))
    (fun n : ℕ ↦ (((hG_mem n).continuous_horizontal hy).eNorm.measurable.pow_const 2))
  dsimp only [z] at hpt; simp_rw [fun x : ℝ ↦ (hpt x).liminf_eq] at hfatou
  have htot := hfatou.trans (liminf_le_of_frequently_le (Frequently.of_forall fun n ↦ by
    rw [← lintegral_congr fun x ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)],
      ← ofReal_integral_eq_lintegral_ofReal ((hG_mem n).integrable_sq_horizontal hy)
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (((hG_mem n).integral_norm_sq_horizontal_le_boundary (hG_cont n) hy).trans (hG_bd n))))
  have hint_y := (memLp_two_iff_integrable_sq_norm hcont_y.aestronglyMeasurable).mp (by
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hcont_y.aestronglyMeasurable, show (2 : ℝ≥0∞).toReal = 2 by norm_num, one_div]
    exact (ENNReal.rpow_le_rpow (by simpa only [ENNReal.rpow_two] using htot)
      (by norm_num)).trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))
  rw [lintegral_congr fun x ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)],
    ← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun _ ↦ sq_nonneg _)] at htot
  exact ⟨hint_y, (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B₀)).mp htot⟩

instance instCompleteSpace : CompleteSpace (DeBrangesSpace hE hE0) := by
  refine Metric.complete_of_cauchySeq_tendsto fun F hF ↦ ?_
  have h_cauchy_pt (w : ℂ) : CauchySeq (fun n ↦ (F n).toFun w) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨‖kernelFun (hE := hE) (hE0 := hE0) w‖, norm_nonneg _⟩)
      (f := fun H : DeBrangesSpace hE hE0 ↦ H.toFun w) fun H₁ H₂ ↦ by
        change dist (H₁.toFun w) (H₂.toFun w) ≤ ‖kernelFun (hE := hE) (hE0 := hE0) w‖ * dist H₁ H₂
        simpa [dist_eq_norm, ← Pi.sub_apply, ← sub_toFun] using
          norm_toFun_le (H₁ - H₂) w).uniformContinuous.comp_cauchySeq hF
  choose F_lim hF_lim using fun w ↦ cauchySeq_tendsto_of_complete (h_cauchy_pt w)
  have hF_loc : TendstoLocallyUniformlyOn (fun n ↦ (F n).toFun) F_lim atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]; intro K _ hK
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hk_cont : Continuous (fun w : ℂ ↦ ‖kernelFun (hE := hE) (hE0 := hE0) w‖) := by
      rw [show (fun w : ℂ ↦ ‖kernelFun (hE := hE) (hE0 := hE0) w‖) = fun w : ℂ ↦
        Real.sqrt (deBrangesKernel E w w).re from funext fun w ↦ by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_kernelFun_sq]]
      exact (Complex.continuous_re.comp ((continuous_deBrangesKernel hE.differentiable).comp
        (continuous_id.prodMk continuous_id))).sqrt
    obtain ⟨M_K, hM_K⟩ := hK.exists_bound_of_continuousOn hk_cont.continuousOn
    set C_K : ℝ := max M_K 1; have hC_K : 0 < C_K := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hF (ε / (2 * C_K)) (div_pos hε (by positivity))
    refine eventually_atTop.mpr ⟨N, fun n hn w hw ↦ ?_⟩
    have hle_m (b : ℕ) (hb : N ≤ b) : ‖(F b).toFun w - (F n).toFun w‖ ≤ ε / 2 := by
      have hwK : ‖kernelFun (hE := hE) (hE0 := hE0) w‖ ≤ M_K := by simpa using hM_K w hw
      rw [← Pi.sub_apply, ← sub_toFun]
      exact ((norm_toFun_le (F b - F n) w).trans (mul_le_mul_of_nonneg_right
        (hwK.trans (le_max_left M_K 1)) (norm_nonneg _))).trans ((mul_le_mul_of_nonneg_left
        (by simpa [dist_eq_norm] using (hN b hb n hn).le : ‖F b - F n‖ ≤ ε / (2 * C_K))
        hC_K.le).trans_eq (by field_simp [hC_K.ne']))
    rw [dist_eq_norm]; exact (le_of_tendsto (((hF_lim w).sub tendsto_const_nhds).norm)
      (eventually_atTop.mpr ⟨N, hle_m⟩)).trans_lt (half_lt_self hε)
  have hF_lim_diff : Differentiable ℂ F_lim := differentiableOn_univ.mp (hF_loc.differentiableOn
    (Eventually.of_forall fun n ↦ (F n).mem.differentiable.differentiableOn) isOpen_univ)
  obtain ⟨B, hB⟩ := hF.isBounded_range.exists_norm_le
  have hB_sq (n : ℕ) : ‖F n‖ ^ 2 ≤ (max B 0) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((hB _ (mem_range_self n)).trans (le_max_left B 0)) 2
  let F₀ : DeBrangesSpace hE hE0 := ⟨F_lim, (isInDeBrangesSpace_def _ _).mpr ⟨hF_lim_diff,
    isInUpperHalfPlaneHardy_of_tendsto_boundary hE hF_lim_diff (fun n ↦ (F n).mem.div_mem)
      (fun n ↦ (F n).mem.continuousOn_div_closedUpperHalfPlane hE hE0)
      (fun n ↦ (norm_sq_eq_integral_toFun (F n)).symm.le.trans (hB_sq n)) hF_lim,
    isInUpperHalfPlaneHardy_of_tendsto_boundary hE (Complex.differentiable_conjMirror hF_lim_diff)
      (fun n ↦ (F n).mem.conjMirror_div_mem)
      (fun n ↦ (F n).mem.conjMirror.continuousOn_div_closedUpperHalfPlane hE hE0) (fun n ↦ by
        rw [show (fun x : ℝ ↦ ‖Complex.conjMirror (F n).toFun (x : ℂ) / E (x : ℂ)‖ ^ 2) =
          fun x : ℝ ↦ ‖(F n).toFun (x : ℂ) / E (x : ℂ)‖ ^ 2 from funext fun x ↦ by
            simp [Complex.conjMirror_apply], ← norm_sq_eq_integral_toFun (F n)]
        exact hB_sq n)
      (fun z ↦ Complex.continuous_conj.continuousAt.tendsto.comp (hF_lim (starRingEnd ℂ z)))⟩⟩
  obtain ⟨g, hg_lim⟩ := cauchySeq_tendsto_of_complete
    ((toLp hE hE0).isometry.uniformContinuous.comp_cauchySeq hF)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hg_lim).exists_seq_tendsto_ae
  have hg_eq : toLp hE hE0 F₀ = g := Lp.ext <| by
    filter_upwards [coeFn_toLp F₀, hφ_ae, ae_all_iff.mpr fun k ↦ coeFn_toLp (F (φ k))] with
      x hx0 hxg hxk
    rw [hx0]; exact tendsto_nhds_unique ((((hF_lim (x : ℂ)).div_const (E (x : ℂ))).comp
      hφ_mono.tendsto_atTop).congr fun k ↦ (hxk k).symm) hxg
  exact ⟨F₀, (toLp hE hE0).isometry.tendsto_nhds_iff.mpr (hg_eq.symm ▸ hg_lim)⟩

/-- Continuous point evaluation functional `F ↦ F w` on `DeBrangesSpace hE hE0`. -/
def evalCLM (hE : IsHermiteBiehler E) (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) (w : ℂ) :
    DeBrangesSpace hE hE0 →L[ℂ] ℂ :=
  LinearMap.mkContinuous ⟨⟨fun F ↦ F.toFun w, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    ‖kernelFun (hE := hE) (hE0 := hE0) w‖
    fun F ↦ by simpa [mul_comm] using (norm_toFun_le F w).trans_eq (mul_comm _ _)

/-- Evaluation formula for `evalCLM hE hE0 w`. -/
@[simp] theorem evalCLM_apply (w : ℂ) (F : DeBrangesSpace hE hE0) :
    evalCLM hE hE0 w F = F.toFun w := by rfl

instance instRKHS : RKHS ℂ (DeBrangesSpace hE hE0) ℂ ℂ where
  coeCLM := ContinuousLinearMap.pi (evalCLM hE hE0)
  coeCLM_injective F G h := ext_toFun (funext fun z ↦ by simpa [evalCLM_apply] using congrFun h z)

/-- Coercion-to-function evaluation of `F : DeBrangesSpace hE hE0` agrees with `F.toFun`. -/
theorem coe_apply (F : DeBrangesSpace hE hE0) (z : ℂ) : F z = F.toFun z := by rfl

/-- Pointwise evaluation of `kernelFun w` equals `deBrangesKernel E w`. -/
@[simp] theorem kernelFun_apply (w z : ℂ) :
    kernelFun (hE := hE) (hE0 := hE0) w z = deBrangesKernel E w z := by rfl

/-- Reproducing inner-product identity `⟪kernelFun w, F⟫_ℂ = F w` via function coercion. -/
theorem inner_kernelFun (w : ℂ) (F : DeBrangesSpace hE hE0) :
    ⟪kernelFun (hE := hE) (hE0 := hE0) w, F⟫_ℂ = F w := inner_kernelFun_toFun w F

/-- Integral formula for `⟪F, G⟫_ℂ` in terms of coerced functions on `ℝ`. -/
theorem inner_eq_integral (F G : DeBrangesSpace hE hE0) :
    ⟪F, G⟫_ℂ = ∫ x : ℝ, starRingEnd ℂ (F (x : ℂ) / E (x : ℂ)) * (G (x : ℂ) / E (x : ℂ)) :=
  inner_toFun_eq_integral F G

/-- The abstract RKHS kernel function `RKHS.kerFun` at `1` coincides with `kernelFun`. -/
theorem kerFun_eq (w : ℂ) : RKHS.kerFun (DeBrangesSpace hE hE0) w 1 = kernelFun w :=
  ext_inner_right ℂ fun F ↦ by
    rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one, inner_kernelFun]

/-- The abstract two-point RKHS kernel coincides with `deBrangesKernel E`. -/
theorem kernel_eq (z w : ℂ) : (RKHS.kernel (DeBrangesSpace hE hE0) z w) 1 =
    deBrangesKernel E w z := by rw [← RKHS.kerFun_apply, kerFun_eq, kernelFun_apply]

/-- Anti-unitary conjugate-mirror involution `F ↦ F#` on `DeBrangesSpace hE hE0`. -/
def conjMirror (F : DeBrangesSpace hE hE0) : DeBrangesSpace hE hE0 :=
  ⟨Complex.conjMirror F.toFun, F.mem.conjMirror⟩

/-- Pointwise evaluation of `F.conjMirror` in `DeBrangesSpace hE hE0`. -/
@[simp] theorem conjMirror_apply (F : DeBrangesSpace hE hE0) (z : ℂ) :
    F.conjMirror z = Complex.conjMirror (⇑F) z := by rfl

/-- Involution identity `F.conjMirror.conjMirror = F` in `DeBrangesSpace hE hE0`. -/
@[simp] theorem conjMirror_conjMirror (F : DeBrangesSpace hE hE0) : F.conjMirror.conjMirror = F :=
  ext_toFun (Complex.conjMirror_conjMirror F.toFun)

/-- Anti-unitarity of `conjMirror` on `DeBrangesSpace hE hE0`. -/
theorem inner_conjMirror (F G : DeBrangesSpace hE hE0) :
    ⟪F.conjMirror, G.conjMirror⟫_ℂ = ⟪G, F⟫_ℂ := by
  rw [inner_eq_integral, inner_eq_integral]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [conjMirror_apply, Complex.conjMirror_apply, Complex.conj_ofReal, map_div₀,
    starRingEnd_self_apply]; field_simp [hE0 x, star_ne_zero.mpr (hE0 x)]

/-- Norm preservation under `conjMirror` in `DeBrangesSpace hE hE0`. -/
@[simp] theorem norm_conjMirror (F : DeBrangesSpace hE hE0) : ‖F.conjMirror‖ = ‖F‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_conjMirror]

private lemma isInDeBrangesSpace_dslope_of_im_pos (hE : IsHermiteBiehler E)
    {F : ℂ → ℂ} (hF : IsInDeBrangesSpace E F) {w : ℂ} (hw : w ∈ openUpperHalfPlane)
    (hFw : F w = 0) : IsInDeBrangesSpace E (fun z ↦ (z - starRingEnd ℂ w) * dslope F w z) := by
  let G : ℂ → ℂ := fun z ↦ (z - starRingEnd ℂ w) * dslope F w z
  have hG_diff : Differentiable ℂ G := (differentiable_id.sub_const _).mul (differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope univ_mem).mpr hF.differentiable.differentiableOn))
  have hw0 := mem_openUpperHalfPlane.mp hw; have hEw := hE.ne_zero_of_im_pos hw0
  have hd_eq : EqOn (fun z ↦ G z / E z)
      (fun z ↦ (z - starRingEnd ℂ w) * dslope (fun u ↦ F u / E u) w z) openUpperHalfPlane := by
    intro z hz; by_cases hzw : z = w
    · subst hzw; have hder : HasDerivAt (fun u ↦ F u / E u) (deriv F z / E z) z := by
        convert (hF.differentiable z).hasDerivAt.div (hE.differentiable z).hasDerivAt hEw using 1
        field_simp [hEw]; simp [hFw]
      simp [G, dslope_same, hder.deriv, mul_div_assoc]
    · simp only [G, dslope_of_ne _ hzw, slope_def_field, hFw, zero_div, sub_zero]
      field_simp [hE.ne_zero_of_im_pos (mem_openUpperHalfPlane.mp hz), sub_ne_zero.mpr hzw]
  have hGc_eq : EqOn (fun z ↦ Complex.conjMirror G z / E z)
      (fun z ↦ blaschkeFactor w z * (Complex.conjMirror F z / E z)) openUpperHalfPlane := by
    intro z hz; have hds := congrFun (conjMirror_dslope F w) z
    rw [Complex.conjMirror_apply] at hds
    simp only [G, Complex.conjMirror_apply, map_mul, map_sub, starRingEnd_self_apply]
    rw [hds, dslope_of_ne _ (sub_ne_zero.mp (sub_conj_ne_zero_of_im_nonneg hw0
      (mem_openUpperHalfPlane.mp hz).le)), slope_def_field, show Complex.conjMirror F
      (starRingEnd ℂ w) = 0 by simp [Complex.conjMirror_apply, hFw], sub_zero, blaschkeFactor_def]
    simp only [Complex.conjMirror_apply]; ring
  exact (isInDeBrangesSpace_def _ _).mpr
    ⟨hG_diff, (hF.div_mem.dslope_mem_of_mem_openUpperHalfPlane hw (by simp [hFw])).congr
      hd_eq.symm, (hF.conjMirror_div_mem.mul_blaschkeFactor hw).congr hGc_eq.symm⟩

/-- Blaschke division invariance `(H1)`: dividing a zero `F w = 0` (`w.im ≠ 0`) by `(z - w)` and
multiplying by `(z - star w)` preserves `DeBrangesSpace hE hE0` and the norm. -/
theorem h1_blaschke (F : DeBrangesSpace hE hE0) {w : ℂ} (hw : w.im ≠ 0) (hFw : F w = 0) :
    ∃ G : DeBrangesSpace hE hE0,
      (∀ z : ℂ, G z = (z - starRingEnd ℂ w) * dslope (⇑F) w z) ∧ ‖G‖ = ‖F‖ := by
  have hFw' : F.toFun w = 0 := (coe_apply F w).symm.trans hFw
  have hG_mem : IsInDeBrangesSpace E (fun z ↦ (z - starRingEnd ℂ w) * dslope (⇑F) w z) := by
    rw [show (⇑F : ℂ → ℂ) = F.toFun from funext fun z ↦ coe_apply F z]
    rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
    · have hH := (isInDeBrangesSpace_dslope_of_im_pos hE F.mem.conjMirror (w := starRingEnd ℂ w)
        (mem_openUpperHalfPlane.mpr (by simpa using neg_pos.mpr hw_neg))
        (by simp [Complex.conjMirror_apply, hFw'])).conjMirror
      rwa [show Complex.conjMirror (fun z ↦ (z - starRingEnd ℂ (starRingEnd ℂ w)) *
          dslope (Complex.conjMirror F.toFun) (starRingEnd ℂ w) z) =
          fun z ↦ (z - starRingEnd ℂ w) * dslope F.toFun w z from funext fun z ↦ by
        have hds := congrFun (conjMirror_dslope F.toFun w) (starRingEnd ℂ z)
        rw [Complex.conjMirror_apply, starRingEnd_self_apply] at hds
        simp only [Complex.conjMirror_apply, map_mul, map_sub, starRingEnd_self_apply]
        rw [← hds, starRingEnd_self_apply]] at hH
    · exact isInDeBrangesSpace_dslope_of_im_pos hE F.mem (mem_openUpperHalfPlane.mpr hw_pos) hFw'
  let G : DeBrangesSpace hE hE0 := ⟨_, hG_mem⟩
  refine ⟨G, fun z ↦ coe_apply G z, (sq_eq_sq₀ (norm_nonneg G) (norm_nonneg F)).mp ?_⟩
  rw [norm_sq_eq_integral_toFun G, norm_sq_eq_integral_toFun F]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only [G]; rw [norm_div, norm_dslope_mul_ofReal hw hFw x, coe_apply, ← norm_div])

end DeBrangesSpace

/-- Sharpness: a Hermite–Biehler `E` never belongs to `ℋ(E)`. -/
theorem not_isInDeBrangesSpace_self {E : ℂ → ℂ} (hE : IsHermiteBiehler E) :
    ¬ IsInDeBrangesSpace E E := fun h ↦ not_isInUpperHalfPlaneHardy_const_one
  (h.div_mem.congr fun _ hz ↦ div_self (hE.ne_zero_of_im_pos (mem_openUpperHalfPlane.mp hz)))

end DeBrangesSpaceCore

/-! ### 3. Orthogonal Phase-Point Sampling `HilbertBasis` -/

section PhaseSampling

namespace DeBrangesSpace

variable {E : ℂ → ℂ} {hE : IsHermiteBiehler E} {hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0}

/-- Normalized reproducing kernel vectors at the real zeros of `deBrangesA E`. -/
def phaseKernelBasisVec (t : {t : ℝ // deBrangesA E (t : ℂ) = 0}) : DeBrangesSpace hE hE0 :=
  ((‖kernelFun (hE := hE) (hE0 := hE0) (t.1 : ℂ)‖⁻¹ : ℝ) : ℂ) • kernelFun (t.1 : ℂ)

/-- The normalized reproducing kernel family `phaseKernelBasisVec` is orthonormal in
`DeBrangesSpace hE hE0`. -/
theorem orthonormal_phaseKernelBasisVec :
    Orthonormal ℂ (phaseKernelBasisVec (hE := hE) (hE0 := hE0)) := by
  rw [orthonormal_iff_ite]; intro s t
  simp only [phaseKernelBasisVec, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_kernelFun, kernelFun_apply]
  split_ifs with hst
  · subst hst; rw [show deBrangesKernel E (s.1 : ℂ) (s.1 : ℂ) =
      ((‖kernelFun (hE := hE) (hE0 := hE0) (s.1 : ℂ)‖ ^ 2 : ℝ) : ℂ) from Complex.ext
        (by rw [Complex.ofReal_re, norm_kernelFun_sq])
        (by rw [Complex.ofReal_im, deBrangesKernel_self_im hE.differentiable])]; push_cast
    field_simp [norm_ne_zero_iff.mpr (kernelFun_ne_zero (hE := hE) (hE0 := hE0) (s.1 : ℂ))]
  · rw [deBrangesKernel_of_ne_deBrangesAB E fun h ↦ hst (Subtype.ext (Complex.ofReal_inj.mp
      (by simpa using h))), Complex.conj_ofReal, s.2, t.2]; simp

/-- If `deBrangesA E ∉ ℋ(E)`, the orthogonal complement of `span (range phaseKernelBasisVec)` is
`⊥`. -/
theorem orthogonal_phaseKernelBasisVec_eq_bot (hA_not : ¬ IsInDeBrangesSpace E (deBrangesA E)) :
    (Submodule.span ℂ (Set.range (phaseKernelBasisVec (hE := hE) (hE0 := hE0))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro F hF_orth
  refine ext_toFun (Complex.IsInDeBrangesSpace.eq_zero_of_forall_deBrangesA_eq_zero hE hE0 hA_not
    F.mem fun t ht ↦ ?_)
  have h_in := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self ⟨t, ht⟩)) hF_orth
  simp only [phaseKernelBasisVec, inner_smul_left, Complex.conj_ofReal, inner_kernelFun,
    coe_apply, mul_eq_zero] at h_in
  exact h_in.resolve_left
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (kernelFun_ne_zero _))))

/-- Orthogonal Hilbert basis of `DeBrangesSpace hE hE0` over real zeros of `deBrangesA E`. -/
def hilbertBasisOfPhaseZero (hA_not : ¬ IsInDeBrangesSpace E (deBrangesA E)) :
    HilbertBasis {t : ℝ // deBrangesA E (t : ℂ) = 0} ℂ (DeBrangesSpace hE hE0) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_phaseKernelBasisVec
    (orthogonal_phaseKernelBasisVec_eq_bot hA_not)

/-- Coercion of `hilbertBasisOfPhaseZero` equals `phaseKernelBasisVec`. -/
@[simp] theorem coe_hilbertBasisOfPhaseZero (hA_not : ¬ IsInDeBrangesSpace E (deBrangesA E)) :
    ⇑(hilbertBasisOfPhaseZero (hE := hE) (hE0 := hE0) hA_not) = phaseKernelBasisVec :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- Pointwise sampling expansion at the real zeros of `deBrangesA E` when `deBrangesA E ∉ ℋ(E)`. -/
theorem hasSum_phaseZero_sampling (hA_not : ¬ IsInDeBrangesSpace E (deBrangesA E))
    (F : DeBrangesSpace hE hE0) (z : ℂ) : HasSum (fun t : {t : ℝ // deBrangesA E (t : ℂ) = 0} ↦
      (F (t.1 : ℂ) / ((deBrangesKernel E (t.1 : ℂ) (t.1 : ℂ)).re : ℂ)) *
        deBrangesKernel E (t.1 : ℂ) z) (F z) := by
  let b := hilbertBasisOfPhaseZero (hE := hE) (hE0 := hE0) hA_not
  refine ((b.hasSum_repr F).map (evalCLM hE hE0 z)
    (evalCLM hE hE0 z).continuous).congr_fun fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [b.repr_apply_apply F t, congrFun (coe_hilbertBasisOfPhaseZero hA_not) t, map_smul,
    evalCLM_apply, ← coe_apply]
  simp only [phaseKernelBasisVec, inner_smul_left, Complex.conj_ofReal, inner_kernelFun,
    smul_eq_mul, coe_apply, smul_toFun, Pi.smul_apply, kernelFun_toFun]
  rw [← norm_kernelFun_sq (hE := hE) (hE0 := hE0) (t.1 : ℂ), Complex.ofReal_pow,
    Complex.ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (kernelFun_ne_zero _))]

end DeBrangesSpace

/-- For every Hermite–Biehler `E` without real zeros, at least one of the two phase rotations
`α = 0` or `α = π / 2` yields `deBrangesA E₀ ∉ ℋ(E₀)`. -/
theorem exists_rotation_not_mem_deBrangesSpace {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) : ∃ α : ℝ, (α = 0 ∨ α = Real.pi / 2) ∧
      let E₀ : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * (α : ℂ)) * E z
      IsHermiteBiehler E₀ ∧ (∀ x : ℝ, E₀ (x : ℂ) ≠ 0) ∧
        ¬ IsInDeBrangesSpace E₀ (deBrangesA E₀) := by
  by_cases h0 : IsInDeBrangesSpace E (deBrangesA E)
  · refine ⟨Real.pi / 2, Or.inr rfl, ?_⟩
    rw [show (fun z ↦ Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * E z) =
      fun z ↦ Complex.I * E z from funext fun z ↦ by
        rw [mul_comm Complex.I, Complex.exp_mul_I]; simp]
    refine ⟨(isHermiteBiehler_def _).mpr ⟨hE.differentiable.const_mul _, fun z hz ↦ by
      simpa [norm_mul] using hE.norm_conj_lt hz⟩, fun x ↦ mul_ne_zero Complex.I_ne_zero (hE0 x),
      fun hB ↦ ?_⟩
    have hA_eq : deBrangesA (fun z ↦ Complex.I * E z) = deBrangesB E := funext fun z ↦ by
      simp [Complex.conjMirror_apply]; ring
    rw [hA_eq, isInDeBrangesSpace_const_mul_iff Complex.I_ne_zero] at hB
    have hE_eq : deBrangesA E - Complex.I • deBrangesB E = E := funext fun z ↦ by
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, deBrangesA_sub_I_mul_deBrangesB]
    exact not_isInDeBrangesSpace_self hE (by simpa [hE_eq] using h0.sub (hB.smul Complex.I))
  · exact ⟨0, Or.inl rfl, by
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]; exact ⟨hE, hE0, h0⟩⟩

end PhaseSampling

/-! ### 4. De Branges Axiomatic Characterization `(H1)–(H3)` -/

section AxiomaticCharacterization

/-- De Branges's `(H1)–(H3)` axioms for an RKHS `ℋ` of entire functions (`(H2)` via `[RKHS]`). -/
structure IsDeBrangesAxiomaticSpace (ℋ : Type*) [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] [RKHS ℂ ℋ ℂ ℂ] : Prop where
  /-- The Hilbert space `ℋ` is nontrivial. -/
  nontrivial : Nontrivial ℋ
  /-- Every function in `ℋ` is entire. -/
  entire : ∀ F : ℋ, Differentiable ℂ (⇑F)
  /-- There is no common real zero for all functions in `ℋ`. -/
  no_common_real_zero : ∀ x : ℝ, ∃ F : ℋ, F (x : ℂ) ≠ 0
  /-- Axiom `(H1)`: Blaschke zero division preserves `ℋ` and norms. -/
  h1_blaschke : ∀ (F : ℋ) {w : ℂ}, w.im ≠ 0 → F w = 0 →
    ∃ G : ℋ, (∀ z : ℂ, G z = (z - starRingEnd ℂ w) * dslope (⇑F) w z) ∧ ‖G‖ = ‖F‖
  /-- Axiom `(H3)`: Schwarz reflection preserves `ℋ` and norms. -/
  h3_conjMirror : ∀ F : ℋ,
    ∃ Fs : ℋ, (∀ z : ℂ, Fs z = Complex.conjMirror (⇑F) z) ∧ ‖Fs‖ = ‖F‖

/-- Every concrete de Branges space `DeBrangesSpace hE hE0` satisfies axioms `(H1)–(H3)`. -/
theorem deBrangesSpace_isDeBrangesAxiomaticSpace {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) : IsDeBrangesAxiomaticSpace (DeBrangesSpace hE hE0) where
  nontrivial := ⟨⟨DeBrangesSpace.kernelFun 0, 0, DeBrangesSpace.kernelFun_ne_zero 0⟩⟩
  entire F := F.mem.differentiable
  no_common_real_zero x := ⟨DeBrangesSpace.kernelFun (x : ℂ), fun h0 ↦
    (deBrangesKernel_self_pos hE hE0 (x : ℂ)).ne' (by
      rw [← DeBrangesSpace.kernelFun_apply (hE := hE) (hE0 := hE0) (x : ℂ) (x : ℂ), h0,
        Complex.zero_re])⟩
  h1_blaschke F _ hw hFw := DeBrangesSpace.h1_blaschke F hw hFw
  h3_conjMirror F := ⟨F.conjMirror, F.conjMirror_apply, F.norm_conjMirror⟩

private lemma eq_of_eq_off_finite {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {S : Set ℂ} (hS : S.Finite) (heq : ∀ z ∉ S, f z = g z) (z₀ : ℂ) : f z₀ = g z₀ := by
  let p : ℕ → ℂ := fun n ↦ z₀ + (((n : ℝ) + 1)⁻¹ : ℂ)
  have hp_inj : Function.Injective p :=
    fun _ _ h ↦ Nat.cast_injective (add_right_cancel (inv_injective (add_left_cancel h)))
  have hp_lim : Tendsto p atTop (𝓝 z₀) := by
    simpa [p, one_div] using (tendsto_const_nhds (x := z₀)).add
      ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨N, hN⟩ := (hS.preimage hp_inj.injOn).bddAbove
  exact tendsto_nhds_unique ((hf.tendsto z₀).comp hp_lim) (((hg.tendsto z₀).comp hp_lim).congr'
    (eventually_atTop.mpr ⟨N + 1, fun n hn ↦ (heq (p n) fun h ↦ by have := hN h; omega).symm⟩))

private def axK (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    [RKHS ℂ ℋ ℂ ℂ] (w z : ℂ) : ℂ := ((RKHS.kerFun ℋ w) 1) z

private noncomputable def axE (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] [RKHS ℂ ℋ ℂ ℂ] (z : ℂ) : ℂ :=
  (Real.sqrt (Real.pi / (axK ℋ Complex.I Complex.I).re) : ℂ) * (z + Complex.I) * axK ℋ Complex.I z

section AxiomaticAux

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
  [RKHS ℂ ℋ ℂ ℂ]

private lemma exists_ne_zero_of_axiomatic (hax : IsDeBrangesAxiomaticSpace ℋ) (w : ℂ) :
    ∃ F : ℋ, F w ≠ 0 := by
  by_cases hw : w.im = 0
  · rw [show w = (w.re : ℂ) from Complex.ext rfl hw]; exact hax.no_common_real_zero w.re
  · have hAn (H : ℋ) (z : ℂ) : AnalyticAt ℂ (⇑H) z :=
      (hax.entire H).differentiableOn.analyticOnNhd isOpen_univ z (mem_univ z)
    have hTop (H : ℋ) (hH : H ≠ 0) : analyticOrderAt (⇑H) w ≠ ⊤ := fun ht ↦ hH (RKHS.ext fun z ↦
      by rw [congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero w (hAn H)).mp ht) z]; simp)
    have hind : ∀ n : ℕ, ∀ F : ℋ, F ≠ 0 → analyticOrderNatAt (⇑F) w ≤ n → ∃ G : ℋ, G w ≠ 0 := by
      intro n; induction n with
      | zero => exact fun F hF0 ho ↦ ⟨F, (hAn F w).analyticOrderAt_eq_zero.mp (by
          rw [← Nat.cast_analyticOrderNatAt (hTop F hF0), Nat.le_zero.mp ho]; rfl)⟩
      | succ n ih =>
        intro F hF0 ho; by_cases hFw : F w = 0
        · obtain ⟨G, hG_eq, hG_norm⟩ := hax.h1_blaschke F hw hFw
          have hG0 : G ≠ 0 := fun h ↦ hF0 (norm_eq_zero.mp (by rw [← hG_norm, h, norm_zero]))
          have hF_ord : analyticOrderAt (⇑F) w = 1 + analyticOrderAt (dslope (⇑F) w) w := by
            conv_lhs => rw [show (⇑F : ℂ → ℂ) = (fun z ↦ z - w) * dslope (⇑F) w from
              funext fun z ↦ by simpa [smul_eq_mul] using (sub_smul_dslope_of_zero hFw z).symm]
            rw [analyticOrderAt_mul (f := fun z ↦ z - w) (analyticAt_id.sub analyticAt_const)
              ((hAn F w).dslope w), analyticOrderAt_id_sub_const_self]
          have hG_ord : analyticOrderAt (⇑G) w = analyticOrderAt (dslope (⇑F) w) w := by
            rw [show (⇑G : ℂ → ℂ) = (fun z ↦ z - starRingEnd ℂ w) * dslope (⇑F) w from
              funext hG_eq, analyticOrderAt_mul (f := fun z ↦ z - starRingEnd ℂ w)
              (analyticAt_id.sub analyticAt_const) ((hAn F w).dslope w),
              analyticOrderAt_id_sub_const_of_ne (fun h ↦ hw (Complex.conj_eq_iff_im.mp h.symm)),
              zero_add]
          have hnat : analyticOrderNatAt (⇑F) w = 1 + analyticOrderNatAt (⇑G) w :=
            Nat.cast_injective (R := ℕ∞) (by rw [Nat.cast_add, Nat.cast_one,
              Nat.cast_analyticOrderNatAt (hTop F hF0), Nat.cast_analyticOrderNatAt (hTop G hG0),
              hF_ord, hG_ord])
          exact ih G hG0 (by omega)
        · exact ⟨F, hFw⟩
    have := hax.nontrivial; obtain ⟨F₀, hF₀⟩ := exists_ne (0 : ℋ)
    exact hind (analyticOrderNatAt (⇑F₀) w) F₀ hF₀ le_rfl

private lemma axiomatic_h1_inner_eq (hax : IsDeBrangesAxiomaticSpace ℋ) {w : ℂ} (hw : w.im ≠ 0)
    {F₁ F₂ G₁ G₂ : ℋ} (hF₁ : F₁ w = 0) (hF₂ : F₂ w = 0)
    (hG₁ : ∀ z : ℂ, G₁ z = (z - starRingEnd ℂ w) * dslope (⇑F₁) w z)
    (hG₂ : ∀ z : ℂ, G₂ z = (z - starRingEnd ℂ w) * dslope (⇑F₂) w z) :
    ⟪G₁, G₂⟫_ℂ = ⟪F₁, F₂⟫_ℂ := by
  have hc (c : ℂ) : ‖G₁ + c • G₂‖ = ‖F₁ + c • F₂‖ := by
    obtain ⟨H, hH_eq, hH_norm⟩ :=
      hax.h1_blaschke (F₁ + c • F₂) hw (by simp [RKHS.coe_add, RKHS.coe_smul, hF₁, hF₂])
    rwa [← show H = G₁ + c • G₂ from RKHS.ext (eq_of_eq_off_finite (hax.entire H).continuous
      (hax.entire _).continuous (Set.finite_singleton w) fun z hz ↦ by
        simp only [hH_eq, hG₁, hG₂, RKHS.coe_add, RKHS.coe_smul, dslope_of_ne _ (hz : z ≠ w),
          slope_def_field, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hF₁, hF₂]; ring)]
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four]
  simp only [RCLike.I_to_complex, show ‖G₁ + G₂‖ = ‖F₁ + F₂‖ by simpa using hc 1,
    show ‖G₁ - G₂‖ = ‖F₁ - F₂‖ by simpa [sub_eq_add_neg] using hc (-1), hc Complex.I,
    show ‖G₁ - Complex.I • G₂‖ = ‖F₁ - Complex.I • F₂‖ by
      simpa [sub_eq_add_neg, neg_smul] using hc (-Complex.I)]

private lemma axiomatic_h3_inner_eq (hax : IsDeBrangesAxiomaticSpace ℋ) {F₁ F₂ Fs₁ Fs₂ : ℋ}
    (hFs₁ : ∀ z : ℂ, Fs₁ z = Complex.conjMirror (⇑F₁) z)
    (hFs₂ : ∀ z : ℂ, Fs₂ z = Complex.conjMirror (⇑F₂) z) : ⟪Fs₁, Fs₂⟫_ℂ = ⟪F₂, F₁⟫_ℂ := by
  have hc (c : ℂ) : ‖Fs₁ + c • Fs₂‖ = ‖F₁ + starRingEnd ℂ c • F₂‖ := by
    obtain ⟨H, hH_eq, hH_norm⟩ := hax.h3_conjMirror (F₁ + starRingEnd ℂ c • F₂)
    rwa [← show H = Fs₁ + c • Fs₂ from RKHS.ext fun z ↦ by
      simp [hH_eq, hFs₁, hFs₂, RKHS.coe_add, RKHS.coe_smul, Complex.conjMirror_apply]]
  rw [inner_eq_sum_norm_sq_div_four, ← inner_conj_symm F₂ F₁, inner_eq_sum_norm_sq_div_four]
  simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat, RCLike.conj_ofReal,
    RCLike.I_to_complex, Complex.conj_I, show ‖Fs₁ + Fs₂‖ = ‖F₁ + F₂‖ by simpa using hc 1,
    show ‖Fs₁ - Fs₂‖ = ‖F₁ - F₂‖ by simpa [sub_eq_add_neg] using hc (-1),
    show ‖Fs₁ + Complex.I • Fs₂‖ = ‖F₁ - Complex.I • F₂‖ by
      simpa [Complex.conj_I, neg_smul, sub_eq_add_neg] using hc Complex.I,
    show ‖Fs₁ - Complex.I • Fs₂‖ = ‖F₁ + Complex.I • F₂‖ by
      simpa [sub_eq_add_neg, neg_smul, Complex.conj_I] using hc (-Complex.I)]; ring

private lemma axK_symm (w z : ℂ) : axK ℋ w z = starRingEnd ℂ (axK ℋ z w) := by
  have hzw := RKHS.kerFun_inner (H := ℋ) z 1 (RKHS.kerFun ℋ w 1)
  have hwz := RKHS.kerFun_inner (H := ℋ) w 1 (RKHS.kerFun ℋ z 1)
  simp only [RCLike.inner_apply, map_one, mul_one] at hzw hwz
  change _ = axK ℋ w z at hzw; change _ = axK ℋ z w at hwz
  rw [← hzw, ← hwz]; exact (inner_conj_symm _ _).symm

private lemma axK_pos (hax : IsDeBrangesAxiomaticSpace ℋ) (w : ℂ) : 0 < (axK ℋ w w).re := by
  obtain ⟨F, hFw⟩ := exists_ne_zero_of_axiomatic hax w
  have hk0 : RKHS.kerFun ℋ w 1 ≠ 0 := fun h0 ↦
    hFw <| by simpa [h0, RCLike.inner_apply] using (RKHS.kerFun_inner (H := ℋ) w 1 F).symm
  have h1 := RKHS.kerFun_inner (H := ℋ) w 1 (RKHS.kerFun ℋ w 1)
  simp only [RCLike.inner_apply, map_one, mul_one] at h1
  change ⟪RKHS.kerFun ℋ w 1, RKHS.kerFun ℋ w 1⟫_ℂ = axK ℋ w w at h1
  rw [show (axK ℋ w w).re = ‖RKHS.kerFun ℋ w 1‖ ^ 2 by
    rw [← h1]; exact inner_self_eq_norm_sq (𝕜 := ℂ) _]; exact pow_pos (norm_pos_iff.mpr hk0) 2

private lemma axK_im0 (w : ℂ) : (axK ℋ w w).im = 0 :=
  Complex.conj_eq_iff_im.mp (axK_symm w w).symm

private lemma axK_conjMirror (hax : IsDeBrangesAxiomaticSpace ℋ) (w z : ℂ) :
    axK ℋ (starRingEnd ℂ w) (starRingEnd ℂ z) = axK ℋ z w := by
  obtain ⟨ks, hks_eq, _⟩ := hax.h3_conjMirror (RKHS.kerFun ℋ w 1)
  have hks_id : ks = RKHS.kerFun ℋ (starRingEnd ℂ w) 1 := ext_inner_right ℂ fun F ↦ by
    obtain ⟨Fs, hFs_eq, _⟩ := hax.h3_conjMirror F
    obtain ⟨Fss, hFss_eq, _⟩ := hax.h3_conjMirror Fs
    calc ⟪ks, F⟫_ℂ = ⟪ks, Fss⟫_ℂ := by rw [show Fss = F from
          RKHS.ext fun u ↦ by simp [hFss_eq, hFs_eq, Complex.conjMirror_apply]]
      _ = ⟪Fs, RKHS.kerFun ℋ w 1⟫_ℂ := axiomatic_h3_inner_eq hax hks_eq hFss_eq
      _ = starRingEnd ℂ (Fs w) := by rw [← inner_conj_symm]; simp [RKHS.kerFun_inner]
      _ = ⟪RKHS.kerFun ℋ (starRingEnd ℂ w) 1, F⟫_ℂ := by
          simp [hFs_eq, Complex.conjMirror_apply, RKHS.kerFun_inner, RCLike.inner_apply]
  have h1 := congrFun (congrArg (fun f : ℋ ↦ ⇑f) hks_id) (starRingEnd ℂ z)
  rw [hks_eq, Complex.conjMirror_apply, starRingEnd_self_apply] at h1
  change starRingEnd ℂ (axK ℋ w z) = axK ℋ (starRingEnd ℂ w) (starRingEnd ℂ z) at h1
  rw [← h1, ← axK_symm]

private lemma differentiable_axE (hax : IsDeBrangesAxiomaticSpace ℋ) : Differentiable ℂ (axE ℋ) :=
  ((differentiable_const _).mul (differentiable_id.add_const _)).mul
    (hax.entire (RKHS.kerFun ℋ Complex.I 1))

private lemma axK_eq_deBrangesKernel_off (hax : IsDeBrangesAxiomaticSpace ℋ) {u z : ℂ}
    (hu : u ∉ ({Complex.I, -Complex.I} : Set ℂ))
    (hz : z ∉ ({Complex.I, -Complex.I, starRingEnd ℂ u} : Set ℂ)) :
    axK ℋ u z = deBrangesKernel (axE ℋ) u z := by
  have hu2 : u ≠ -Complex.I := fun h ↦ hu (Or.inr h)
  have hz1 : z ≠ Complex.I := fun h ↦ hz (Or.inl h)
  have huz : u ≠ starRingEnd ℂ z :=
    fun h ↦ hz (Or.inr (Or.inr (by simpa using (congrArg (starRingEnd ℂ) h).symm)))
  let k : ℂ → ℋ := fun w ↦ RKHS.kerFun ℋ w 1; have hk_ax (a b : ℂ) : (k a) b = axK ℋ a b := rfl
  have hk_inn (a) (F : ℋ) : ⟪k a, F⟫_ℂ = F a := by simp [k, RKHS.kerFun_inner, RCLike.inner_apply]
  have hinn_k (a) (F : ℋ) : ⟪F, k a⟫_ℂ = starRingEnd ℂ (F a) := by rw [← inner_conj_symm, hk_inn]
  have hK_real : axK ℋ Complex.I Complex.I = ((axK ℋ Complex.I Complex.I).re : ℂ) :=
    Complex.ext rfl (axK_im0 Complex.I)
  have hK_neg : axK ℋ (-Complex.I) (-Complex.I) = axK ℋ Complex.I Complex.I := by
    simpa [Complex.conj_I] using axK_conjMirror hax Complex.I Complex.I
  let F₁ : ℋ := axK ℋ Complex.I Complex.I • k u - axK ℋ u Complex.I • k Complex.I
  let F₂ : ℋ := axK ℋ (-Complex.I) (-Complex.I) • k z - axK ℋ z (-Complex.I) • k (-Complex.I)
  have hF₁ : F₁ Complex.I = 0 := by simp [F₁, RKHS.coe_sub, RKHS.coe_smul, hk_ax, mul_comm]
  have hF₂ : F₂ (-Complex.I) = 0 := by simp [F₂, RKHS.coe_sub, RKHS.coe_smul, hk_ax, mul_comm]
  obtain ⟨G₁, hG₁_eq, _⟩ := hax.h1_blaschke F₁ (by simp) hF₁
  obtain ⟨H₂, hH₂_eq, _⟩ := hax.h1_blaschke F₂ (by simp) hF₂
  have hH₂_I : H₂ Complex.I = 0 := by simp [hH₂_eq, Complex.conj_I]
  obtain ⟨G₂, hG₂_eq, _⟩ := hax.h1_blaschke H₂ (by simp) hH₂_I
  have hG₂_id : G₂ = F₂ := RKHS.ext (eq_of_eq_off_finite (hax.entire G₂).continuous
    (hax.entire F₂).continuous ({Complex.I, -Complex.I} : Set ℂ).toFinite fun w hw ↦ by
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hw
      rw [hG₂_eq, dslope_of_ne _ hw.1, slope_def_field, hH₂_I, sub_zero, hH₂_eq,
        dslope_of_ne _ hw.2, slope_def_field, hF₂, sub_zero]
      simp only [map_neg, Complex.conj_I, neg_neg, sub_neg_eq_add]
      field_simp [sub_ne_zero.mpr hw.1, sub_neg_eq_add w Complex.I ▸ sub_ne_zero.mpr hw.2])
  have hKII_ne : axK ℋ Complex.I Complex.I ≠ 0 :=
    fun h0 ↦ (axK_pos hax Complex.I).ne' (by rw [h0, Complex.zero_re])
  have h1 : ⟪G₁, F₂⟫_ℂ = axK ℋ Complex.I Complex.I * starRingEnd ℂ (G₁ z) := by
    rw [show F₂ = axK ℋ (-Complex.I) (-Complex.I) • k z - axK ℋ z (-Complex.I) • k (-Complex.I)
        from rfl, inner_sub_right, inner_smul_right, inner_smul_right, hinn_k, hinn_k,
      show G₁ (-Complex.I) = 0 by simp [hG₁_eq, Complex.conj_I], map_zero, mul_zero, sub_zero,
      hK_neg]
  have h2 : ⟪G₁, F₂⟫_ℂ = axK ℋ Complex.I Complex.I * H₂ u := by
    rw [← hG₂_id, axiomatic_h1_inner_eq hax (by simp) hF₁ hH₂_I hG₁_eq hG₂_eq,
      show F₁ = axK ℋ Complex.I Complex.I • k u - axK ℋ u Complex.I • k Complex.I from rfl,
      inner_sub_left, inner_smul_left, inner_smul_left, hk_inn, hk_inn, hH₂_I, mul_zero,
      sub_zero, hK_real, Complex.conj_ofReal]
  have hdiv_K := mul_left_cancel₀ hKII_ne (h1.symm.trans h2)
  rw [show G₁ z = ((z + Complex.I) / (z - Complex.I)) * (axK ℋ Complex.I Complex.I *
      axK ℋ u z - axK ℋ u Complex.I * axK ℋ Complex.I z) from by
    rw [hG₁_eq, dslope_of_ne _ hz1, slope_def_field, hF₁, sub_zero, Complex.conj_I]
    simp only [F₁, RKHS.coe_sub, RKHS.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hk_ax]
    ring, show H₂ u = ((u - Complex.I) / (u + Complex.I)) * (axK ℋ Complex.I Complex.I *
      axK ℋ z u - axK ℋ z (-Complex.I) * axK ℋ (-Complex.I) u) from by
    rw [hH₂_eq, dslope_of_ne _ hu2, slope_def_field, hF₂, sub_zero]
    simp only [F₂, RKHS.coe_sub, RKHS.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      map_neg, Complex.conj_I, neg_neg, sub_neg_eq_add, hK_neg, hk_ax]; ring] at hdiv_K
  simp only [map_mul, map_div₀, map_sub, map_add, Complex.conj_I, sub_neg_eq_add,
    ← axK_symm] at hdiv_K
  have hcross : (starRingEnd ℂ z - Complex.I) * (u + Complex.I) * (axK ℋ Complex.I Complex.I *
      axK ℋ z u - axK ℋ Complex.I u * axK ℋ z Complex.I) = (u - Complex.I) *
      (starRingEnd ℂ z + Complex.I) * (axK ℋ Complex.I Complex.I * axK ℋ z u -
        axK ℋ z (-Complex.I) * axK ℋ (-Complex.I) u) := by
    have hsz1 : starRingEnd ℂ z + Complex.I ≠ 0 := fun h ↦ hz1 (eq_of_sub_eq_zero
      ((starRingEnd ℂ).injective (by simpa [map_sub, Complex.conj_I, sub_neg_eq_add] using h)))
    have := congrArg (fun t ↦ (starRingEnd ℂ z + Complex.I) * (u + Complex.I) * t) hdiv_K
    field_simp [hsz1, sub_neg_eq_add u Complex.I ▸ sub_ne_zero.mpr hu2] at this ⊢
    linear_combination this
  set c : ℝ := Real.sqrt (Real.pi / (axK ℋ Complex.I Complex.I).re)
  rw [axK_symm, show axK ℋ z u = deBrangesKernel (axE ℋ) z u from by
    rw [deBrangesKernel_of_ne (axE ℋ) huz, eq_div_iff (by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, sub_ne_zero.mpr huz])]
    have hE1 : axE ℋ u * starRingEnd ℂ (axE ℋ z) = (c : ℂ) ^ 2 * ((starRingEnd ℂ z - Complex.I) *
        (u + Complex.I) * (axK ℋ Complex.I u * axK ℋ z Complex.I)) := by
      simp only [axE, c, map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, ← axK_symm]; ring
    have hE2 : Complex.conjMirror (axE ℋ) u * axE ℋ (starRingEnd ℂ z) = (c : ℂ) ^ 2 *
        ((u - Complex.I) * (starRingEnd ℂ z + Complex.I) *
          (axK ℋ z (-Complex.I) * axK ℋ (-Complex.I) u)) := by
      rw [show axK ℋ z (-Complex.I) = axK ℋ Complex.I (starRingEnd ℂ z) by
          rw [← axK_conjMirror hax (-Complex.I) z, map_neg, Complex.conj_I, neg_neg],
        show axK ℋ (-Complex.I) u = starRingEnd ℂ (axK ℋ Complex.I (starRingEnd ℂ u)) by
          rw [← axK_symm, ← axK_conjMirror hax Complex.I]; simp]
      simp only [axE, c, Complex.conjMirror_apply, map_mul, map_add, Complex.conj_I,
        Complex.conj_ofReal, starRingEnd_self_apply]; ring
    rw [hE1, hE2, ← mul_sub, ← Complex.ofReal_pow, Real.sq_sqrt (div_pos Real.pi_pos
      (axK_pos hax Complex.I)).le, Complex.ofReal_div, ← hK_real, div_mul_eq_mul_div,
      eq_div_iff hKII_ne]
    linear_combination -((Real.pi : ℂ) * hcross),
    ← deBrangesKernel_conj_symm (differentiable_axE hax)]

private lemma axK_eq_deBrangesKernel (hax : IsDeBrangesAxiomaticSpace ℋ) (u z : ℂ) :
    axK ℋ u z = deBrangesKernel (axE ℋ) u z :=
  eq_of_eq_off_finite (Complex.continuous_conj.comp
    (hax.entire (RKHS.kerFun ℋ z 1)).continuous |>.congr fun w ↦ (axK_symm w z).symm)
    ((continuous_deBrangesKernel (differentiable_axE hax)).comp
      (continuous_id.prodMk continuous_const)) ({Complex.I, -Complex.I} : Set ℂ).toFinite
    (fun w hw ↦ eq_of_eq_off_finite (hax.entire (RKHS.kerFun ℋ w 1)).continuous
      (differentiable_deBrangesKernel (differentiable_axE hax) w).continuous
      ({Complex.I, -Complex.I, starRingEnd ℂ w} : Set ℂ).toFinite
      (fun _ hz'' ↦ axK_eq_deBrangesKernel_off hax hw hz'') z) u

end AxiomaticAux

/-- De Branges `(H1)–(H3)` characterization: `ℋ ≃ₗᵢ[ℂ] DeBrangesSpace hE hE0` pointwise via
`E(z) = √(π / K(i, i)) * (z + i) * K(i, z)`. -/
theorem IsDeBrangesAxiomaticSpace.exists_isHermiteBiehler_equiv {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] [RKHS ℂ ℋ ℂ ℂ]
    (hax : IsDeBrangesAxiomaticSpace ℋ) :
    ∃ (E : ℂ → ℂ) (hE : IsHermiteBiehler E) (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0)
      (e : ℋ ≃ₗᵢ[ℂ] DeBrangesSpace hE hE0), ∀ (F : ℋ) (z : ℂ), (e F) z = F z := by
  have hE : IsHermiteBiehler (axE ℋ) := (isHermiteBiehler_def (axE ℋ)).mpr
    ⟨differentiable_axE hax, fun w hw ↦ (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_pos.mp
      ((div_pos_iff_of_pos_right (by positivity : 0 < 4 * Real.pi * w.im)).mp (by
        have h := axK_pos hax w
        rw [axK_eq_deBrangesKernel hax w w, deBrangesKernel_self_re_of_im_pos (axE ℋ) hw] at h
        simpa [Complex.conjMirror_apply] using h)))⟩
  have hE0 : ∀ x : ℝ, axE ℋ (x : ℂ) ≠ 0 := fun x hx ↦ (axK_pos hax (x : ℂ)).ne' <| by
    rw [axK_eq_deBrangesKernel hax (x : ℂ) (x : ℂ), deBrangesKernel_def]
    have hzero : (fun u ↦ (axE ℋ (starRingEnd ℂ (x : ℂ)) * Complex.conjMirror (axE ℋ) u -
        axE ℋ u * Complex.conjMirror (axE ℋ) (starRingEnd ℂ (x : ℂ))) /
          (2 * (Real.pi : ℂ) * Complex.I)) = 0 := funext fun _ ↦ by
      simp [Complex.conjMirror_apply, hx]
    rw [hzero]; simp
  have h_ker_mat : RKHS.kernel ℋ = RKHS.kernel (DeBrangesSpace hE hE0) := by
    ext u v; rw [← RKHS.kerFun_apply, DeBrangesSpace.kernel_eq]
    exact axK_eq_deBrangesKernel hax v u
  exact ⟨axE ℋ, hE, hE0, RKHS.equiv h_ker_mat, fun F z ↦ congrFun (RKHS.coe_equiv h_ker_mat F) z⟩

end AxiomaticCharacterization

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open DeBrangesSpace (kernelFun kernelFun_ne_zero ext_toFun kernelFun_toFun coe_apply
  inner_kernelFun smul_toFun phaseKernelBasisVec orthonormal_phaseKernelBasisVec
  orthogonal_phaseKernelBasisVec_eq_bot hasSum_phaseZero_sampling)

/-- `E(z) = z + i` is a Hermite–Biehler entire function. -/
theorem isHermiteBiehler_add_I : IsHermiteBiehler (fun z : ℂ ↦ z + Complex.I) :=
  (isHermiteBiehler_def _).mpr ⟨differentiable_id.add_const _, fun z hz ↦
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith)⟩

/-- `z ↦ z + i` has no zeros on `ℝ`. -/
theorem add_I_ne_zero_ofReal (x : ℝ) : (x : ℂ) + Complex.I ≠ 0 :=
  fun h ↦ by have := congrArg Complex.im h; simp at this

/-- Reproducing kernel of `z ↦ z + i` is identically `π⁻¹`. -/
theorem deBrangesKernel_add_I (w z : ℂ) :
    deBrangesKernel (fun u : ℂ ↦ u + Complex.I) w z = ((Real.pi : ℂ)⁻¹) := by
  rw [deBrangesKernel_def]
  have hfun : (fun u : ℂ ↦ ((starRingEnd ℂ w + Complex.I) *
      Complex.conjMirror (fun v : ℂ ↦ v + Complex.I) u - (u + Complex.I) *
      Complex.conjMirror (fun v : ℂ ↦ v + Complex.I) (starRingEnd ℂ w)) /
        (2 * (Real.pi : ℂ) * Complex.I)) =
      fun u : ℂ ↦ (Real.pi : ℂ)⁻¹ * (u - starRingEnd ℂ w) := funext fun u ↦ by
    simp only [Complex.conjMirror_apply, map_add, Complex.conj_I, starRingEnd_self_apply]
    have hden : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp [hden]; ring
  rw [hfun, dslope_const_mul, show dslope (fun u ↦ u - starRingEnd ℂ w) (starRingEnd ℂ w) z = 1
    from (eq_or_ne z (starRingEnd ℂ w)).elim (fun h ↦ by subst h; simp [dslope_same])
      (fun h ↦ by simp [dslope_of_ne _ h, slope_def_field, sub_ne_zero.mpr h]), mul_one]

/-- The de Branges space `ℋ(z + i)` has complex dimension `1`. -/
theorem finrank_deBrangesSpace_add_I :
    Module.finrank ℂ (DeBrangesSpace isHermiteBiehler_add_I add_I_ne_zero_ofReal) = 1 := by
  rw [finrank_eq_one_iff_of_ne_zero (kernelFun 0) (kernelFun_ne_zero 0), Submodule.eq_top_iff']
  intro F; rw [Submodule.mem_span_singleton]
  have hk (w : ℂ) : kernelFun (hE := isHermiteBiehler_add_I) (hE0 := add_I_ne_zero_ofReal) w =
      kernelFun 0 := ext_toFun (funext fun _ ↦ by simp [kernelFun_toFun, deBrangesKernel_add_I])
  refine ⟨(Real.pi : ℂ) * F 0, ext_toFun (funext fun z ↦ ?_)⟩
  rw [smul_toFun, Pi.smul_apply, smul_eq_mul, kernelFun_toFun, deBrangesKernel_add_I,
    show F.toFun z = F 0 from by rw [← coe_apply, ← inner_kernelFun z F, hk z, inner_kernelFun]]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- The one-dimensional space `ℋ(z + i)` satisfies axioms `(H1)–(H3)`. -/
theorem deBrangesSpace_add_I_isDeBrangesAxiomaticSpace :
    IsDeBrangesAxiomaticSpace (DeBrangesSpace isHermiteBiehler_add_I add_I_ne_zero_ofReal) :=
  deBrangesSpace_isDeBrangesAxiomaticSpace isHermiteBiehler_add_I add_I_ne_zero_ofReal

/-- `E(z) = exp (-i z)` is a Hermite–Biehler entire function. -/
theorem isHermiteBiehler_exp_neg_I : IsHermiteBiehler (fun z : ℂ ↦ Complex.exp (-Complex.I * z)) :=
  by simpa using isHermiteBiehler_exp_neg_I_mul one_pos

/-- For `E(z) = exp (-i z)`, the real-entire part `deBrangesA E` equals `Complex.cos`. -/
theorem deBrangesA_exp_neg_I (z : ℂ) :
    deBrangesA (fun w : ℂ ↦ Complex.exp (-Complex.I * w)) z = Complex.cos z := by
  rw [deBrangesA_def, Complex.conjMirror_apply, ← Complex.exp_conj, Complex.cos]
  simp only [map_mul, map_neg, Complex.conj_I, starRingEnd_self_apply, neg_neg]; ring_nf

/-- `deBrangesA (exp (-i z)) = cos z` does not belong to `ℋ(exp (-i z))`. -/
theorem not_isInDeBrangesSpace_exp_neg_I_deBrangesA :
    ¬ IsInDeBrangesSpace (fun z : ℂ ↦ Complex.exp (-Complex.I * z))
      (deBrangesA (fun z : ℂ ↦ Complex.exp (-Complex.I * z))) := by
  intro h; let E₁ : ℂ → ℂ := fun z ↦ Complex.exp (-Complex.I * z)
  set B : ℝ := ∫ x : ℝ, ‖deBrangesA E₁ (x : ℂ) / E₁ (x : ℂ)‖ ^ 2; set y : ℝ := B / Real.pi + 1
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hy_pos : 0 < ((y : ℂ) * Complex.I).im := by simpa using (by positivity : 0 < y)
  have hbd := h.div_mem.norm_le_of_mem_openUpperHalfPlane
    (h.continuousOn_div_closedUpperHalfPlane isHermiteBiehler_exp_neg_I
      fun _ ↦ Complex.exp_ne_zero _) (mem_openUpperHalfPlane.mpr hy_pos)
  have hval : deBrangesA E₁ ((y : ℂ) * Complex.I) / E₁ ((y : ℂ) * Complex.I) =
      (((1 + Real.exp (-2 * y)) / 2 : ℝ) : ℂ) := by
    rw [deBrangesA_exp_neg_I, Complex.cos, show ((y : ℂ) * Complex.I) * Complex.I = -y by
      ring_nf; simp [Complex.I_sq], show -((y : ℂ) * Complex.I) * Complex.I = y by
      ring_nf; simp [Complex.I_sq], show E₁ ((y : ℂ) * Complex.I) = Complex.exp y by
      simp only [E₁]; congr 1; ring_nf; simp [Complex.I_sq]]
    push_cast; rw [show -(y : ℂ) = -(2 * (y : ℂ)) + y by ring, Complex.exp_add]
    field_simp [Complex.exp_ne_zero (y : ℂ)]; ring
  rw [hval, show ((y : ℂ) * Complex.I).im = y by simp, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hbd
  have hsq := (pow_le_pow_left₀ (by positivity) ((show (1 : ℝ) / 2 ≤ (1 + Real.exp (-2 * y)) / 2 by
    linarith [Real.exp_pos (-2 * y)]).trans hbd) 2).trans_eq
      (Real.sq_sqrt (div_nonneg hB0 (by positivity)))
  rw [le_div_iff₀ (by positivity)] at hsq
  linarith [Real.pi_pos, show Real.pi * y = B + Real.pi by
    simp only [y, mul_add, mul_one, mul_div_cancel₀ _ Real.pi_ne_zero]]

/-- Explicit equivalence between the real zeros of `cos x` and `ℤ` via `k ↦ (k + 1/2)π`. -/
noncomputable def phaseZeroEquivInt :
    {t : ℝ // deBrangesA (fun z : ℂ ↦ Complex.exp (-Complex.I * z)) (t : ℂ) = 0} ≃ ℤ where
  toFun t := Int.floor (t.1 / Real.pi)
  invFun k := ⟨(2 * (k : ℝ) + 1) * Real.pi / 2, by
    rw [deBrangesA_exp_neg_I, ← Complex.ofReal_cos, Complex.ofReal_eq_zero, Real.cos_eq_zero_iff]
    exact ⟨k, rfl⟩⟩
  left_inv t := Subtype.ext (by
    dsimp only; obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp (by
      have h := t.2; rwa [deBrangesA_exp_neg_I, ← Complex.ofReal_cos, Complex.ofReal_eq_zero] at h)
    have hdiv : t.1 / Real.pi = (k : ℝ) + 1 / 2 := by rw [hk]; field_simp [Real.pi_ne_zero]
    rw [show Int.floor (t.1 / Real.pi) = k from
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩, hk])
  right_inv k := by
    dsimp only; rw [show ((2 * (k : ℝ) + 1) * Real.pi / 2) / Real.pi = (k : ℝ) + 1 / 2 by
      field_simp [Real.pi_ne_zero]]; exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- Orthogonal sampling `HilbertBasis` indexed by `ℤ` for `E(z) = exp (-i z)`. -/
def hilbertBasisExpNegI : HilbertBasis ℤ ℂ
    (DeBrangesSpace isHermiteBiehler_exp_neg_I (fun _ ↦ Complex.exp_ne_zero _)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_iff_ite.mpr fun j k ↦ by
    simpa [phaseZeroEquivInt.symm.injective.eq_iff] using (orthonormal_iff_ite.mp
      (orthonormal_phaseKernelBasisVec (hE := isHermiteBiehler_exp_neg_I)
        (hE0 := fun _ ↦ Complex.exp_ne_zero _)))
      (phaseZeroEquivInt.symm j) (phaseZeroEquivInt.symm k))
    (by rw [show (fun j ↦ phaseKernelBasisVec (hE := isHermiteBiehler_exp_neg_I)
            (hE0 := fun _ ↦ Complex.exp_ne_zero _) (phaseZeroEquivInt.symm j)) =
          phaseKernelBasisVec ∘ phaseZeroEquivInt.symm from rfl, Set.range_comp,
          phaseZeroEquivInt.symm.range_eq_univ, Set.image_univ]
        exact orthogonal_phaseKernelBasisVec_eq_bot not_isInDeBrangesSpace_exp_neg_I_deBrangesA)

/-- Explicit `dslope` formula for the reproducing kernel of `ℋ(exp (-i z))`. -/
theorem deBrangesKernel_exp_neg_I (w z : ℂ) :
    deBrangesKernel (fun u : ℂ ↦ Complex.exp (-Complex.I * u)) w z =
      dslope (fun u ↦ Complex.sin (u - starRingEnd ℂ w)) (starRingEnd ℂ w) z / Real.pi := by
  rw [deBrangesKernel_def]
  have hfun : (fun u : ℂ ↦ (Complex.exp (-Complex.I * starRingEnd ℂ w) *
      Complex.conjMirror (fun v : ℂ ↦ Complex.exp (-Complex.I * v)) u -
      Complex.exp (-Complex.I * u) *
        Complex.conjMirror (fun v : ℂ ↦ Complex.exp (-Complex.I * v)) (starRingEnd ℂ w)) /
        (2 * (Real.pi : ℂ) * Complex.I)) =
      fun u : ℂ ↦ (Real.pi : ℂ)⁻¹ * Complex.sin (u - starRingEnd ℂ w) := funext fun u ↦ by
    simp only [Complex.conjMirror_apply, Complex.sin, ← Complex.exp_conj, map_mul, map_neg,
      Complex.conj_I, starRingEnd_self_apply, neg_neg]
    rw [show -(u - starRingEnd ℂ w) * Complex.I = -Complex.I * u + Complex.I * starRingEnd ℂ w
        by ring,
      Complex.exp_add,
      show (u - starRingEnd ℂ w) * Complex.I = Complex.I * u + -Complex.I * starRingEnd ℂ w
        by ring,
      Complex.exp_add]
    have hden : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp [hden]; ring_nf; simp [Complex.I_sq]; ring
  rw [hfun, dslope_const_mul, inv_mul_eq_div]

/-- Explicit Whittaker–Shannon sampling expansion at `(k + 1/2)π` for `ℋ(exp(-i z))`. -/
theorem hasSum_expNegI_sampling
    (F : DeBrangesSpace isHermiteBiehler_exp_neg_I (fun _ ↦ Complex.exp_ne_zero _)) (z : ℂ) :
    HasSum (fun k : ℤ ↦ F (((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) *
      dslope (fun u ↦ Complex.sin (u - (((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ)))
        (((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) z) (F z) := by
  refine ((phaseZeroEquivInt.symm.hasSum_iff).mpr (hasSum_phaseZero_sampling
    not_isInDeBrangesSpace_exp_neg_I_deBrangesA F z)).congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply, phaseZeroEquivInt, Equiv.coe_fn_symm_mk]
  set t : ℝ := (2 * (k : ℝ) + 1) * Real.pi / 2
  have hdiag : (deBrangesKernel (fun u ↦ Complex.exp (-Complex.I * u)) (t : ℂ) (t : ℂ)).re =
      Real.pi⁻¹ := by
    have hder : HasDerivAt (fun u : ℂ ↦ Complex.sin (u - (t : ℂ)))
        (Complex.cos ((t : ℂ) - (t : ℂ))) (t : ℂ) := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_sin ((t : ℂ) - (t : ℂ))).comp (t : ℂ)
        (h := fun u : ℂ ↦ u - (t : ℂ)) ((hasDerivAt_id (t : ℂ)).sub_const (t : ℂ))
    rw [deBrangesKernel_exp_neg_I, Complex.conj_ofReal, dslope_same, hder.deriv]; simp
  rw [hdiag, Complex.ofReal_inv, div_inv_eq_mul, deBrangesKernel_exp_neg_I, Complex.conj_ofReal]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Sharpness witness failing `(H3)`: the 1-dimensional RKHS spanned by `z ↦ exp(i z)`. -/
abbrev ExpLineRKHS :=
  RKHS.OfKernel (RKHS.outerKernel ℂ (fun z : ℂ ↦ Complex.exp (Complex.I * z)))

private lemma expLineRKHS_kerFun_zero (z : ℂ) :
    (RKHS.kerFun ExpLineRKHS 0 1) z = Complex.exp (Complex.I * z) := by
  simp [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel, RKHS.outerKernel_apply]

private lemma expLineRKHS_eq_smul (F : ExpLineRKHS) :
    ∃ c : ℂ, F = c • RKHS.kerFun ExpLineRKHS 0 1 := by
  let k₀ : ExpLineRKHS := RKHS.kerFun ExpLineRKHS 0 1
  have hle : Submodule.span ℂ {x : ExpLineRKHS | ∃ y v, RKHS.kerFun ExpLineRKHS y v = x} ≤
      ℂ ∙ k₀ := by
    rw [Submodule.span_le]; rintro x ⟨y, v, rfl⟩; refine Submodule.mem_span_singleton.mpr
      ⟨v * starRingEnd ℂ (Complex.exp (Complex.I * y)), (RKHS.ext fun z ↦ ?_).symm⟩
    simp [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel, RKHS.outerKernel_apply,
      InnerProductSpace.rankOne_apply, RKHS.coe_smul, k₀, RCLike.inner_apply]
  have hcl := Submodule.topologicalClosure_minimal _ hle
    (Submodule.isClosed_of_finiteDimensional (ℂ ∙ k₀))
  rw [RKHS.kerFun_dense ExpLineRKHS, top_le_iff] at hcl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hcl ▸ Submodule.mem_top); exact ⟨c, hc.symm⟩

/-- `ExpLineRKHS` satisfies nontriviality, entirety, no common real zero, and axiom `(H1)`. -/
theorem expLineRKHS_axioms_hold :
    Nontrivial ExpLineRKHS ∧ (∀ F : ExpLineRKHS, Differentiable ℂ (⇑F)) ∧
      (∀ x : ℝ, ∃ F : ExpLineRKHS, F (x : ℂ) ≠ 0) ∧
      (∀ (F : ExpLineRKHS) {w : ℂ}, w.im ≠ 0 → F w = 0 → ∃ G : ExpLineRKHS,
        (∀ z : ℂ, G z = (z - starRingEnd ℂ w) * dslope (⇑F) w z) ∧ ‖G‖ = ‖F‖) := by
  refine ⟨⟨⟨RKHS.kerFun ExpLineRKHS 0 1, 0, fun h0 ↦ by
    simpa [expLineRKHS_kerFun_zero] using congrArg (fun f : ExpLineRKHS ↦ f 0) h0⟩⟩, ?_, ?_, ?_⟩
  · intro F; obtain ⟨c, rfl⟩ := expLineRKHS_eq_smul F
    rw [show ⇑(c • RKHS.kerFun ExpLineRKHS 0 1) = fun z ↦ c * Complex.exp (Complex.I * z) from
      funext fun z ↦ by simp [RKHS.coe_smul]]
    exact ((differentiable_id.const_mul Complex.I).cexp).const_mul c
  · exact fun x ↦ ⟨RKHS.kerFun ExpLineRKHS 0 1, by simp⟩
  · intro F w _ hFw; obtain ⟨c, rfl⟩ := expLineRKHS_eq_smul F
    simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, expLineRKHS_kerFun_zero, mul_eq_zero,
      Complex.exp_ne_zero, or_false] at hFw
    subst hFw; exact ⟨0, fun z ↦ (eq_or_ne z w).elim (fun h ↦ by simp [h])
      (fun h ↦ by simp [dslope_of_ne _ h, slope_def_field]), by simp⟩

/-- Sharpness witness: `ExpLineRKHS` fails `(H3)` and is not a de Branges axiomatic space. -/
theorem not_isDeBrangesAxiomaticSpace_expLineRKHS :
    ¬ IsDeBrangesAxiomaticSpace ExpLineRKHS := fun hax ↦ by
  obtain ⟨Fs, hFs_eq, _⟩ := hax.h3_conjMirror (RKHS.kerFun ExpLineRKHS 0 1)
  obtain ⟨c, hc⟩ := expLineRKHS_eq_smul Fs
  have hpt (z : ℂ) : c * Complex.exp (Complex.I * z) = Complex.exp (-Complex.I * z) := by
    simpa [hc, RKHS.coe_smul, expLineRKHS_kerFun_zero, Complex.conjMirror_apply,
      ← Complex.exp_conj, map_mul, Complex.conj_I] using hFs_eq z
  have hI := hpt Complex.I; rw [show c = 1 by simpa using hpt 0, one_mul] at hI
  exact (Real.exp_strictMono (by norm_num : (-1 : ℝ) < 1)).ne (Complex.ofReal_inj.mp (by
    simpa [Complex.ofReal_exp, Complex.I_mul_I, mul_assoc] using hI))

end Witnesses

end PaperLib.DeBranges

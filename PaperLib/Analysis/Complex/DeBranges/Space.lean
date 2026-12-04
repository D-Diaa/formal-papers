module

public import PaperLib.Analysis.Complex.DeBranges.HermiteBiehler
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space

/-!
# De Branges Spaces, Reproducing Kernels, and Reproducing / Growth Properties

This module defines the de Branges space `\mathcal{H}^p(E)`
(`PaperLib.Complex.IsInDeBrangesSpace`) and the reproducing kernel
`PaperLib.Complex.deBrangesKernel` associated to a Hermite--Biehler entire function `E : ℂ → ℂ`,
and proves the reproducing property and exponential-type inheritance:

1. **De Branges Space (`PaperLib.Complex.IsInDeBrangesSpace`)**:
   entire functions `F : ℂ → ℂ` such that both `z ↦ F z / E z` and `z ↦ conjMirror F z / E z`
   belong to `IsInUpperHalfPlaneHardy p`, closed under addition, negation, subtraction, scalar
   multiplication, and `conjMirror`, with `L²(ℝ, ‖E x‖⁻² dx)` boundary integrability when
   `IsHermiteBiehler E` and `∀ x : ℝ, E x ≠ 0`.
2. **Reproducing Kernel (`PaperLib.Complex.deBrangesKernel`)**:
   defined globally via `dslope` as
   `K_E(w, z) = (E(w̄) E^*(z) - E(z) E^*(w̄)) / (2 π i (z - w̄))`, with its real-entire
   `A, B` formula `(A(w̄) B(z) - A(z) B(w̄)) / (π (z - w̄))`, entireness, conjugation symmetry
   `star (K_E(w, z)) = K_E(z, w)`, diagonal positivity `0 < (K_E(w, w)).re`, exact real
   diagonal formula `π K_E(x, x) = φ'(x) ‖E(x)‖²`, uniform compact `(1 + |x - Re w|)⁻¹`
   decay on `{z | 0 ≤ z.im}`, and membership `K_E(w, ·) ∈ \mathcal{H}^p(E)` for `1 < p`.
3. **Reproducing Integral & Exponential Type**:
   `∫ x : ℝ, F x * star (K_E(w, x)) / ‖E x‖² = F w` for all `F ∈ \mathcal{H}^2(E)` and `w : ℂ`,
   reproducing identity for kernels, and `HasEntireExponentialType E τ → F ∈ \mathcal{H}^2(E) →
   HasEntireExponentialType F τ`.

## Main declarations

* `PaperLib.Complex.IsInDeBrangesSpace`: de Branges space predicate `\mathcal{H}^p(E)`.
* `PaperLib.Complex.deBrangesKernel`, `PaperLib.Complex.deBrangesKernel_eq_deBrangesAB`,
  `PaperLib.Complex.differentiable_deBrangesKernel`, `PaperLib.Complex.conjMirror_deBrangesKernel`,
  `PaperLib.Complex.star_deBrangesKernel`, `PaperLib.Complex.pi_mul_deBrangesKernel_self_eq`,
  `PaperLib.Complex.deBrangesKernel_self_pos`, `PaperLib.Complex.deBrangesKernel_compact_div_bound`,
  `PaperLib.Complex.deBrangesKernel_mem_deBrangesSpace`: reproducing kernel theory.
* `PaperLib.Complex.deBranges_reproducing_integral`, `PaperLib.Complex.deBrangesKernel_reproducing`,
  `PaperLib.Complex.IsInDeBrangesSpace.hasEntireExponentialType`: reproducing formula and
  exponential-type inheritance.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Real

open Complex

namespace PaperLib.Complex

/-! ### De Branges spaces `\mathcal{H}^p(E)` -/

section DeBrangesSpaceDef

/-- Membership in the de Branges space `\mathcal{H}^p(E)`: `F` is entire and both `F / E` and
`conjMirror F / E` belong to `IsInUpperHalfPlaneHardy p`. -/
def IsInDeBrangesSpace (E : ℂ → ℂ) (p : ℝ≥0∞) (F : ℂ → ℂ) : Prop :=
  Differentiable ℂ F ∧
    IsInUpperHalfPlaneHardy p (fun z ↦ F z / E z) ∧
    IsInUpperHalfPlaneHardy p (fun z ↦ conjMirror F z / E z)

/-- Definitional unfolding of `PaperLib.Complex.IsInDeBrangesSpace`. -/
theorem isInDeBrangesSpace_def (E : ℂ → ℂ) (p : ℝ≥0∞) (F : ℂ → ℂ) :
    IsInDeBrangesSpace E p F ↔
      Differentiable ℂ F ∧
        IsInUpperHalfPlaneHardy p (fun z ↦ F z / E z) ∧
        IsInUpperHalfPlaneHardy p (fun z ↦ conjMirror F z / E z) :=
  Iff.rfl

/-- Characterization of membership in `PaperLib.Complex.IsInDeBrangesSpace`. -/
@[grind =]
theorem isInDeBrangesSpace_iff (E : ℂ → ℂ) (p : ℝ≥0∞) (F : ℂ → ℂ) :
    IsInDeBrangesSpace E p F ↔
      Differentiable ℂ F ∧
        IsInUpperHalfPlaneHardy p (fun z ↦ F z / E z) ∧
        IsInUpperHalfPlaneHardy p (fun z ↦ conjMirror F z / E z) :=
  Iff.rfl

/-- Any function in `IsInDeBrangesSpace E p` is entire. -/
theorem IsInDeBrangesSpace.differentiable {E : ℂ → ℂ} {p : ℝ≥0∞} {F : ℂ → ℂ}
    (hF : IsInDeBrangesSpace E p F) : Differentiable ℂ F := hF.1

/-- For `F ∈ IsInDeBrangesSpace E p`, `z ↦ F z / E z` belongs to `IsInUpperHalfPlaneHardy p`. -/
theorem IsInDeBrangesSpace.div_mem {E : ℂ → ℂ} {p : ℝ≥0∞} {F : ℂ → ℂ}
    (hF : IsInDeBrangesSpace E p F) : IsInUpperHalfPlaneHardy p (fun z ↦ F z / E z) := hF.2.1

/-- For `F ∈ IsInDeBrangesSpace E p`, `z ↦ conjMirror F z / E z` belongs to
`IsInUpperHalfPlaneHardy p`. -/
theorem IsInDeBrangesSpace.conjMirror_div_mem {E : ℂ → ℂ} {p : ℝ≥0∞} {F : ℂ → ℂ}
    (hF : IsInDeBrangesSpace E p F) :
    IsInUpperHalfPlaneHardy p (fun z ↦ conjMirror F z / E z) := hF.2.2

/-- The zero function belongs to `IsInDeBrangesSpace E p` for every `E` and `p`. -/
theorem isInDeBrangesSpace_zero (E : ℂ → ℂ) (p : ℝ≥0∞) : IsInDeBrangesSpace E p (0 : ℂ → ℂ) := by
  refine ⟨differentiable_const 0, ?_, ?_⟩
  · have h0 : (fun z : ℂ ↦ (0 : ℂ → ℂ) z / E z) = 0 := by ext z; simp
    rw [h0]; exact isInUpperHalfPlaneHardy_zero p
  · have h0 : (fun z : ℂ ↦ conjMirror (0 : ℂ → ℂ) z / E z) = 0 := by
      ext z; simp [conjMirror_apply]
    rw [h0]; exact isInUpperHalfPlaneHardy_zero p

/-- `IsInDeBrangesSpace E p` is closed under addition for `1 ≤ p`. -/
theorem IsInDeBrangesSpace.add {E : ℂ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsInDeBrangesSpace E p F₁) (h₂ : IsInDeBrangesSpace E p F₂) :
    IsInDeBrangesSpace E p (F₁ + F₂) := by
  refine ⟨h₁.1.add h₂.1, ?_, ?_⟩
  · have hfun : (fun z ↦ (F₁ + F₂) z / E z) =
        (fun z ↦ F₁ z / E z) + (fun z ↦ F₂ z / E z) := by ext z; simp [add_div]
    rw [hfun]; exact h₁.2.1.add hp h₂.2.1
  · have hfun : (fun z ↦ conjMirror (F₁ + F₂) z / E z) =
        (fun z ↦ conjMirror F₁ z / E z) + (fun z ↦ conjMirror F₂ z / E z) := by
      ext z; simp [conjMirror_apply, add_div]
    rw [hfun]; exact h₁.2.2.add hp h₂.2.2

/-- `IsInDeBrangesSpace E p` is closed under scalar multiplication. -/
theorem IsInDeBrangesSpace.smul {E : ℂ → ℂ} {p : ℝ≥0∞} (c : ℂ) {F : ℂ → ℂ}
    (hF : IsInDeBrangesSpace E p F) : IsInDeBrangesSpace E p (fun z ↦ c * F z) := by
  refine ⟨differentiable_const c |>.mul hF.1, ?_, ?_⟩
  · have hfun : (fun z ↦ c * F z / E z) = fun z ↦ c * (F z / E z) := by ext z; ring
    rw [hfun]; exact hF.2.1.smul c
  · have hfun : (fun z ↦ conjMirror (fun w ↦ c * F w) z / E z) =
        fun z ↦ starRingEnd ℂ c * (conjMirror F z / E z) := by
      ext z; simp only [conjMirror_apply, map_mul]; ring
    rw [hfun]; exact hF.2.2.smul (starRingEnd ℂ c)

/-- `IsInDeBrangesSpace E p` is closed under negation. -/
theorem IsInDeBrangesSpace.neg {E : ℂ → ℂ} {p : ℝ≥0∞} {F : ℂ → ℂ}
    (hF : IsInDeBrangesSpace E p F) : IsInDeBrangesSpace E p (-F) := by
  simpa only [Pi.neg_def, neg_mul, one_mul] using hF.smul (-1 : ℂ)

/-- `IsInDeBrangesSpace E p` is closed under subtraction for `1 ≤ p`. -/
theorem IsInDeBrangesSpace.sub {E : ℂ → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p) {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsInDeBrangesSpace E p F₁) (h₂ : IsInDeBrangesSpace E p F₂) :
    IsInDeBrangesSpace E p (F₁ - F₂) := by
  rw [sub_eq_add_neg]; exact h₁.add hp h₂.neg

/-- `IsInDeBrangesSpace E p` is invariant under `conjMirror`. -/
theorem IsInDeBrangesSpace.conjMirror {E : ℂ → ℂ} {p : ℝ≥0∞} {F : ℂ → ℂ}
    (hF : IsInDeBrangesSpace E p F) : IsInDeBrangesSpace E p (conjMirror F) :=
  ⟨differentiable_conjMirror hF.1, hF.2.2, by simpa only [conjMirror_conjMirror] using hF.2.1⟩

/-- Symmetry of `IsInDeBrangesSpace E p` under `conjMirror`. -/
theorem isInDeBrangesSpace_conjMirror_iff (E : ℂ → ℂ) (p : ℝ≥0∞) (F : ℂ → ℂ) :
    IsInDeBrangesSpace E p (conjMirror F) ↔ IsInDeBrangesSpace E p F :=
  ⟨fun h ↦ by simpa only [conjMirror_conjMirror] using h.conjMirror, fun h ↦ h.conjMirror⟩

/-- If `E` is Hermite--Biehler without real zeros and `F` is entire, then `F / E` is continuous
on `{z | 0 ≤ z.im}`. -/
theorem IsHermiteBiehler.continuousOn_div_im_nonneg {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    ContinuousOn (fun z ↦ F z / E z) {z | 0 ≤ z.im} := fun _ hz ↦
  (hF.continuous.continuousAt.div hE.differentiable.continuous.continuousAt
    (hE.ne_zero_of_im_nonneg hE0 hz)).continuousWithinAt

/-- For `F ∈ IsInDeBrangesSpace E 2`, `x ↦ F x / E x` belongs to `L²(ℝ)`. -/
theorem IsInDeBrangesSpace.memLp_boundary {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {F : ℂ → ℂ} (hF : IsInDeBrangesSpace E 2 F) :
    MemLp (fun x : ℝ ↦ F (x : ℂ) / E (x : ℂ)) 2 volume := by
  obtain ⟨_, hM, hb⟩ := hF.div_mem.exists_bound
  exact (hF.div_mem.memLp_boundary_of_continuousOn hM hb
    (hE.continuousOn_div_im_nonneg hE0 hF.1)).1

/-- For `F ∈ IsInDeBrangesSpace E 2`, `x ↦ ‖F x / E x‖ ^ 2` is integrable on `ℝ`. -/
theorem IsInDeBrangesSpace.integrable_sq_div {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {F : ℂ → ℂ} (hF : IsInDeBrangesSpace E 2 F) :
    Integrable (fun x : ℝ ↦ ‖F (x : ℂ) / E (x : ℂ)‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (hF.memLp_boundary hE hE0).aestronglyMeasurable).mp
    (hF.memLp_boundary hE hE0)

/-- For `F, G ∈ IsInDeBrangesSpace E 2`, `x ↦ F x * star (G x) / ‖E x‖²` is integrable on `ℝ`. -/
theorem IsInDeBrangesSpace.integrable_mul_star_div_norm_sq {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {F G : ℂ → ℂ}
    (hF : IsInDeBrangesSpace E 2 F) (hG : IsInDeBrangesSpace E 2 G) :
    Integrable
      (fun x : ℝ ↦ F (x : ℂ) * starRingEnd ℂ (G (x : ℂ)) / ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ))
      volume := by
  have hmF := hF.memLp_boundary hE hE0
  have hmG := hG.memLp_boundary hE hE0
  have hsqF := hF.integrable_sq_div hE hE0
  have hsqG := hG.integrable_sq_div hE hE0
  have heq : (fun x : ℝ ↦ F (x : ℂ) * starRingEnd ℂ (G (x : ℂ)) / ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
      fun x : ℝ ↦ (F (x : ℂ) / E (x : ℂ)) * starRingEnd ℂ (G (x : ℂ) / E (x : ℂ)) := by
    ext x
    have hE_mul : E (x : ℂ) * starRingEnd ℂ (E (x : ℂ)) = ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    rw [map_div₀, div_mul_div_comm, hE_mul]
  rw [heq]
  have haes : AEStronglyMeasurable
      (fun x : ℝ ↦ (F (x : ℂ) / E (x : ℂ)) * starRingEnd ℂ (G (x : ℂ) / E (x : ℂ))) volume :=
    hmF.aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable hmG.aestronglyMeasurable)
  refine ((hsqF.add hsqG).div_const 2).mono' haes (ae_of_all _ fun x ↦ ?_)
  change ‖(F (x : ℂ) / E (x : ℂ)) * starRingEnd ℂ (G (x : ℂ) / E (x : ℂ))‖ ≤
    (‖F (x : ℂ) / E (x : ℂ)‖ ^ 2 + ‖G (x : ℂ) / E (x : ℂ)‖ ^ 2) / 2
  rw [norm_mul, RingHomIsometric.norm_map]
  nlinarith [sq_nonneg (‖F (x : ℂ) / E (x : ℂ)‖ - ‖G (x : ℂ) / E (x : ℂ)‖)]

end DeBrangesSpaceDef

/-! ### The de Branges reproducing kernel -/

section ReproducingKernel

/-- The de Branges reproducing kernel
`deBrangesKernel E w z = (E(w̄) E^*(z) - E(z) E^*(w̄)) / (2 π i (z - w̄))`
extended holomorphically to `z = w̄` via `dslope`. -/
def deBrangesKernel (E : ℂ → ℂ) (w z : ℂ) : ℂ :=
  dslope (fun u ↦ (E (starRingEnd ℂ w) * conjMirror E u -
    E u * conjMirror E (starRingEnd ℂ w)) / (2 * (Real.pi : ℂ) * I)) (starRingEnd ℂ w) z

/-- Definitional unfolding of `PaperLib.Complex.deBrangesKernel`. -/
theorem deBrangesKernel_def (E : ℂ → ℂ) (w z : ℂ) :
    deBrangesKernel E w z =
      dslope (fun u ↦ (E (starRingEnd ℂ w) * conjMirror E u -
        E u * conjMirror E (starRingEnd ℂ w)) / (2 * (Real.pi : ℂ) * I))
        (starRingEnd ℂ w) z := by
  rw [deBrangesKernel]

/-- Closed-form quotient formula for `deBrangesKernel E w z` when `z ≠ starRingEnd ℂ w`. -/
theorem deBrangesKernel_of_ne (E : ℂ → ℂ) {w z : ℂ} (hz : z ≠ starRingEnd ℂ w) :
    deBrangesKernel E w z =
      (E (starRingEnd ℂ w) * conjMirror E z - E z * conjMirror E (starRingEnd ℂ w)) /
        (2 * (Real.pi : ℂ) * I * (z - starRingEnd ℂ w)) := by
  rw [deBrangesKernel_def, dslope_of_ne _ hz, slope_def_field, sub_self, zero_div, sub_zero,
    div_div]

/-- Global representation of `deBrangesKernel E` in terms of `deBrangesA E` and `deBrangesB E`. -/
theorem deBrangesKernel_eq_deBrangesAB (E : ℂ → ℂ) (w z : ℂ) :
    deBrangesKernel E w z =
      dslope (fun u ↦ (deBrangesA E (starRingEnd ℂ w) * deBrangesB E u -
        deBrangesA E u * deBrangesB E (starRingEnd ℂ w)) / (Real.pi : ℂ))
        (starRingEnd ℂ w) z := by
  rw [deBrangesKernel_def]
  congr 1; ext u
  have h1 : E (starRingEnd ℂ w) =
      deBrangesA E (starRingEnd ℂ w) - I * deBrangesB E (starRingEnd ℂ w) :=
    (deBrangesA_sub_I_mul_deBrangesB E _).symm
  have h2 : E u = deBrangesA E u - I * deBrangesB E u :=
    (deBrangesA_sub_I_mul_deBrangesB E _).symm
  have h3 : conjMirror E u = deBrangesA E u + I * deBrangesB E u :=
    (deBrangesA_add_I_mul_deBrangesB E _).symm
  have h4 : conjMirror E (starRingEnd ℂ w) =
      deBrangesA E (starRingEnd ℂ w) + I * deBrangesB E (starRingEnd ℂ w) :=
    (deBrangesA_add_I_mul_deBrangesB E _).symm
  rw [h1, h2, h3, h4]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, I_ne_zero]; ring

/-- Closed-form `A, B` quotient formula for `deBrangesKernel E w z` when `z ≠ starRingEnd ℂ w`. -/
theorem deBrangesKernel_eq_deBrangesAB_of_ne (E : ℂ → ℂ) {w z : ℂ} (hz : z ≠ starRingEnd ℂ w) :
    deBrangesKernel E w z =
      (deBrangesA E (starRingEnd ℂ w) * deBrangesB E z -
        deBrangesA E z * deBrangesB E (starRingEnd ℂ w)) /
        ((Real.pi : ℂ) * (z - starRingEnd ℂ w)) := by
  rw [deBrangesKernel_eq_deBrangesAB, dslope_of_ne _ hz, slope_def_field, sub_self, zero_div,
    sub_zero, div_div]

/-- For an entire function `E`, `z ↦ deBrangesKernel E w z` is entire. -/
theorem differentiable_deBrangesKernel {E : ℂ → ℂ} (hE : Differentiable ℂ E) (w : ℂ) :
    Differentiable ℂ (deBrangesKernel E w) := fun z ↦ by
  have hg_diff : Differentiable ℂ (fun u ↦ (E (starRingEnd ℂ w) * conjMirror E u -
      E u * conjMirror E (starRingEnd ℂ w)) / (2 * (Real.pi : ℂ) * I)) :=
    (((differentiable_conjMirror hE).const_mul _).sub (hE.mul_const _)).div_const _
  rw [show deBrangesKernel E w = dslope (fun u ↦ (E (starRingEnd ℂ w) * conjMirror E u -
      E u * conjMirror E (starRingEnd ℂ w)) / (2 * (Real.pi : ℂ) * I)) (starRingEnd ℂ w) from
    funext (deBrangesKernel_def E w)]
  exact ((hg_diff.analyticAt z).dslope (starRingEnd ℂ w)).differentiableAt

/-- Conjugate-mirror symmetry in the first argument:
`conjMirror (deBrangesKernel E w) = deBrangesKernel E (starRingEnd ℂ w)`. -/
theorem conjMirror_deBrangesKernel {E : ℂ → ℂ} (hE : Differentiable ℂ E) (w : ℂ) :
    conjMirror (deBrangesKernel E w) = deBrangesKernel E (starRingEnd ℂ w) := by
  have hc1 : Continuous (conjMirror (deBrangesKernel E w)) :=
    (differentiable_conjMirror (differentiable_deBrangesKernel hE w)).continuous
  have hc2 : Continuous (deBrangesKernel E (starRingEnd ℂ w)) :=
    (differentiable_deBrangesKernel hE (starRingEnd ℂ w)).continuous
  refine hc1.ext_on (dense_compl_singleton w) hc2 fun z hz ↦ ?_
  have hz' : starRingEnd ℂ z ≠ starRingEnd ℂ w := fun h0 ↦
    hz (mem_singleton_iff.mpr ((starRingEnd ℂ).injective h0))
  have hz_ne : z ≠ starRingEnd ℂ (starRingEnd ℂ w) := by simpa using hz
  rw [conjMirror_apply, deBrangesKernel_of_ne E hz', deBrangesKernel_of_ne E hz_ne]
  simp only [map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    starRingEnd_self_apply]
  have h1 : starRingEnd ℂ (conjMirror E (starRingEnd ℂ z)) = E z := by simp [conjMirror_apply]
  have h2 : starRingEnd ℂ (conjMirror E (starRingEnd ℂ w)) = E w := by simp [conjMirror_apply]
  have h3 : starRingEnd ℂ (E (starRingEnd ℂ z)) = conjMirror E z := by simp [conjMirror_apply]
  have h4 : starRingEnd ℂ (E (starRingEnd ℂ w)) = conjMirror E w := by simp [conjMirror_apply]
  rw [h1, h2, h3, h4]
  have hden1 : z - w ≠ 0 := sub_ne_zero.mpr (by simpa using hz)
  have hden2 : w - z ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hz))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, I_ne_zero, hden1, hden2]; ring

/-- Hermitian symmetry `starRingEnd ℂ (deBrangesKernel E w z) = deBrangesKernel E z w`. -/
theorem star_deBrangesKernel {E : ℂ → ℂ} (hE : Differentiable ℂ E) (w z : ℂ) :
    starRingEnd ℂ (deBrangesKernel E w z) = deBrangesKernel E z w := by
  by_cases hz : z = starRingEnd ℂ w
  · subst hz
    simpa only [conjMirror_apply] using congrFun (conjMirror_deBrangesKernel hE w) w
  · have hw : w ≠ starRingEnd ℂ z := fun h0 ↦ hz (by rw [h0, starRingEnd_self_apply])
    rw [deBrangesKernel_of_ne E hz, deBrangesKernel_of_ne E hw]
    simp only [map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      starRingEnd_self_apply]
    have h1 : starRingEnd ℂ (E (starRingEnd ℂ w)) = conjMirror E w := by simp [conjMirror_apply]
    have h2 : starRingEnd ℂ (conjMirror E z) = E (starRingEnd ℂ z) := by simp [conjMirror_apply]
    have h3 : starRingEnd ℂ (E z) = conjMirror E (starRingEnd ℂ z) := by simp [conjMirror_apply]
    have h4 : starRingEnd ℂ (conjMirror E (starRingEnd ℂ w)) = E w := by simp [conjMirror_apply]
    rw [h1, h2, h3, h4]; ring

/-- The diagonal kernel value `deBrangesKernel E w w` is real for every entire `E`. -/
@[simp]
theorem deBrangesKernel_self_im {E : ℂ → ℂ} (hE : Differentiable ℂ E) (w : ℂ) :
    (deBrangesKernel E w w).im = 0 :=
  Complex.conj_eq_iff_im.mp (star_deBrangesKernel hE w w)

/-- Exact real diagonal formula: if `φ` is a de Branges phase function for `E` (without real
zeros), then `π * deBrangesKernel E x x = deriv φ x * ‖E x‖²` for every `x : ℝ`. -/
theorem pi_mul_deBrangesKernel_self_eq {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {φ : ℝ → ℝ} (hφ : IsDeBrangesPhase E φ) (x : ℝ) :
    (Real.pi : ℂ) * deBrangesKernel E (x : ℂ) (x : ℂ) =
      ((_root_.deriv φ x * ‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdA := (differentiable_deBrangesA hE.differentiable).differentiableAt (x := (x : ℂ))
  have hdB := (differentiable_deBrangesB hE.differentiable).differentiableAt (x := (x : ℂ))
  have hder : HasDerivAt (fun u : ℂ ↦ (deBrangesA E (x : ℂ) * deBrangesB E u -
        deBrangesA E u * deBrangesB E (x : ℂ)) / (Real.pi : ℂ))
      ((deBrangesA E (x : ℂ) * deriv (deBrangesB E) (x : ℂ) -
        deriv (deBrangesA E) (x : ℂ) * deBrangesB E (x : ℂ)) / (Real.pi : ℂ)) (x : ℂ) :=
    ((hdB.hasDerivAt.const_mul _).sub (hdA.hasDerivAt.mul_const _)).div_const _
  have hker : deBrangesKernel E (x : ℂ) (x : ℂ) =
      (deBrangesA E (x : ℂ) * deriv (deBrangesB E) (x : ℂ) -
        deriv (deBrangesA E) (x : ℂ) * deBrangesB E (x : ℂ)) / (Real.pi : ℂ) := by
    rw [deBrangesKernel_eq_deBrangesAB, Complex.conj_ofReal, dslope_same, hder.deriv]
  have hreal_im : (deBrangesA E (x : ℂ) * deriv (deBrangesB E) (x : ℂ) -
      deriv (deBrangesA E) (x : ℂ) * deBrangesB E (x : ℂ)).im = 0 := by
    simp [Complex.sub_im, Complex.mul_im]
  have hre : (deBrangesA E (x : ℂ) * deriv (deBrangesB E) (x : ℂ) -
      deriv (deBrangesA E) (x : ℂ) * deBrangesB E (x : ℂ)).re =
      _root_.deriv φ x * ‖E (x : ℂ)‖ ^ 2 := by
    have hphi := hφ.deriv_eq hE.differentiable hE0 x
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re] at hphi
    have hn0 : ‖E (x : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hE0 x))
    rw [hphi, div_mul_cancel₀ _ hn0]
  rw [hker, mul_div_cancel₀ _ hpi]
  apply Complex.ext
  · rw [Complex.ofReal_re]; exact hre
  · rw [Complex.ofReal_im]; exact hreal_im

/-- Strict diagonal positivity: for any Hermite--Biehler function `E` without real zeros,
`0 < (deBrangesKernel E w w).re` for all `w : ℂ`. -/
theorem deBrangesKernel_self_pos {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) (w : ℂ) : 0 < (deBrangesKernel E w w).re := by
  rcases lt_trichotomy w.im 0 with hneg | h0 | hpos
  · have hne : w ≠ starRingEnd ℂ w := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hlt : ‖E w‖ < ‖E (starRingEnd ℂ w)‖ := by
      simpa only [starRingEnd_self_apply] using
        hE.norm_conj_lt (by simpa using hneg : 0 < (starRingEnd ℂ w).im)
    have hsq : ‖E w‖ ^ 2 < ‖E (starRingEnd ℂ w)‖ ^ 2 :=
      pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    have heq : deBrangesKernel E w w =
        (((‖E (starRingEnd ℂ w)‖ ^ 2 - ‖E w‖ ^ 2) / (-4 * Real.pi * w.im) : ℝ) : ℂ) := by
      rw [deBrangesKernel_of_ne E hne]
      have h1 : E (starRingEnd ℂ w) * conjMirror E w = ((‖E (starRingEnd ℂ w)‖ ^ 2 : ℝ) : ℂ) := by
        rw [conjMirror_apply, Complex.mul_conj', Complex.ofReal_pow]
      have h2 : E w * conjMirror E (starRingEnd ℂ w) = ((‖E w‖ ^ 2 : ℝ) : ℂ) := by
        rw [conjMirror_apply, starRingEnd_self_apply, Complex.mul_conj', Complex.ofReal_pow]
      have hden : 2 * (Real.pi : ℂ) * I * (w - starRingEnd ℂ w) =
          ((-4 * Real.pi * w.im : ℝ) : ℂ) := by
        have hw : w - starRingEnd ℂ w = 2 * I * (w.im : ℂ) := by
          apply Complex.ext
          · simp
          · simp; ring
        rw [hw]; push_cast
        rw [show 2 * (Real.pi : ℂ) * I * (2 * I * (w.im : ℂ)) =
          4 * (Real.pi : ℂ) * (w.im : ℂ) * (I * I) by ring, I_mul_I]
        ring
      rw [h1, h2, hden, ← Complex.ofReal_sub, ← Complex.ofReal_div]
    rw [heq, Complex.ofReal_re]
    exact div_pos (sub_pos.mpr hsq) (by nlinarith [Real.pi_pos])
  · obtain ⟨φ, hφ⟩ := exists_isDeBrangesPhase hE hE0
    have hw_r : w = (w.re : ℂ) := Complex.ext rfl h0
    rw [hw_r]
    have hpi_eq := pi_mul_deBrangesKernel_self_eq hE hE0 hφ w.re
    have hre := congrArg Complex.re hpi_eq
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    have hprod_pos : 0 < _root_.deriv φ w.re * ‖E (w.re : ℂ)‖ ^ 2 :=
      mul_pos (hφ.deriv_pos hE hE0 w.re) (sq_pos_of_pos (norm_pos_iff.mpr (hE0 w.re)))
    exact pos_of_mul_pos_right (hre ▸ hprod_pos) Real.pi_pos.le
  · have hne : w ≠ starRingEnd ℂ w := fun h ↦ by
      have := congrArg Complex.im h; simp at this; linarith
    have hlt := hE.norm_conj_lt hpos
    have hsq : ‖E (starRingEnd ℂ w)‖ ^ 2 < ‖E w‖ ^ 2 :=
      pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    have heq : deBrangesKernel E w w =
        (((‖E w‖ ^ 2 - ‖E (starRingEnd ℂ w)‖ ^ 2) / (4 * Real.pi * w.im) : ℝ) : ℂ) := by
      rw [deBrangesKernel_of_ne E hne]
      have h1 : E (starRingEnd ℂ w) * conjMirror E w = ((‖E (starRingEnd ℂ w)‖ ^ 2 : ℝ) : ℂ) := by
        rw [conjMirror_apply, Complex.mul_conj', Complex.ofReal_pow]
      have h2 : E w * conjMirror E (starRingEnd ℂ w) = ((‖E w‖ ^ 2 : ℝ) : ℂ) := by
        rw [conjMirror_apply, starRingEnd_self_apply, Complex.mul_conj', Complex.ofReal_pow]
      have hden : 2 * (Real.pi : ℂ) * I * (w - starRingEnd ℂ w) =
          ((-4 * Real.pi * w.im : ℝ) : ℂ) := by
        have hw : w - starRingEnd ℂ w = 2 * I * (w.im : ℂ) := by
          apply Complex.ext
          · simp
          · simp; ring
        rw [hw]; push_cast
        rw [show 2 * (Real.pi : ℂ) * I * (2 * I * (w.im : ℂ)) =
          4 * (Real.pi : ℂ) * (w.im : ℂ) * (I * I) by ring, I_mul_I]
        ring
      rw [h1, h2, hden, ← Complex.ofReal_sub, ← Complex.ofReal_div]
      congr 1; ring
    rw [heq, Complex.ofReal_re]
    exact div_pos (sub_pos.mpr hsq) (mul_pos (mul_pos (by norm_num) Real.pi_pos) hpos)

/-- Uniform compact decay estimate for `z ↦ deBrangesKernel E w z / E z` on `{z | 0 ≤ z.im}`:
for any compact `K : Set ℂ`, there exists `C > 0` such that
`‖deBrangesKernel E w z / E z‖ ≤ C / (1 + |z.re - w.re|)` for all `w ∈ K` and `0 ≤ z.im`. -/
theorem deBrangesKernel_compact_div_bound {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {K : Set ℂ} (hK : IsCompact K) :
    ∃ C > 0, ∀ w ∈ K, ∀ z : ℂ, 0 ≤ z.im →
      ‖deBrangesKernel E w z / E z‖ ≤ C / (1 + |z.re - w.re|) := by
  by_cases hK_empty : K = ∅
  · subst hK_empty; exact ⟨1, one_pos, fun _ h ↦ False.elim h⟩
  obtain ⟨w₀, hw₀⟩ := Set.nonempty_iff_ne_empty.mpr hK_empty
  obtain ⟨R, hR⟩ := hK.bddAbove_image continuous_norm.continuousOn
  have hR_nn : 0 ≤ R := (norm_nonneg w₀).trans (hR ⟨w₀, hw₀, rfl⟩)
  let cBall : Set ℂ := closedBall (0 : ℂ) (R + 1)
  have hcBall : IsCompact cBall := isCompact_closedBall 0 (R + 1)
  obtain ⟨B₀, hB₀⟩ := hcBall.bddAbove_image
    (hE.differentiable.continuous.norm.add
      (differentiable_conjMirror hE.differentiable).continuous.norm).continuousOn
  have hB₀_nn : (0 : ℝ) ≤ B₀ := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans
    (hB₀ ⟨0, mem_closedBall_self (by linarith), rfl⟩)
  obtain ⟨M₁, hM₁⟩ := hcBall.bddAbove_image
    ((hE.differentiable.deriv.continuous.norm).add
      ((differentiable_conjMirror hE.differentiable).deriv.continuous.norm)).continuousOn
  have hM₁_nn : (0 : ℝ) ≤ M₁ := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans
    (hM₁ ⟨0, mem_closedBall_self (by linarith), rfl⟩)
  let S_half : Set ℂ := cBall ∩ {z : ℂ | 0 ≤ z.im}
  have hS_half : IsCompact S_half :=
    hcBall.inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hS_ne : S_half.Nonempty := ⟨0, mem_closedBall_self (by linarith), by simp⟩
  obtain ⟨z_min, hz_min, hmin_le⟩ :=
    hS_half.exists_isMinOn hS_ne hE.differentiable.continuous.norm.continuousOn
  have hmE_pos : 0 < ‖E z_min‖ := norm_pos_iff.mpr (hE.ne_zero_of_im_nonneg hE0 hz_min.2)
  let C : ℝ := max (B₀ * M₁ / (Real.pi * ‖E z_min‖)) (B₀ / Real.pi) + 1
  refine ⟨C, by positivity, fun w hw z hz ↦ ?_⟩
  have hwR : ‖w‖ ≤ R := hR ⟨w, hw, rfl⟩
  have hws_ball : starRingEnd ℂ w ∈ cBall := by
    simp only [cBall, mem_closedBall_zero_iff, RingHomIsometric.norm_map]; linarith
  have hB_w : ‖E (starRingEnd ℂ w)‖ + ‖conjMirror E (starRingEnd ℂ w)‖ ≤ B₀ :=
    hB₀ ⟨starRingEnd ℂ w, hws_ball, rfl⟩
  have hre_le : |z.re - w.re| ≤ ‖z - starRingEnd ℂ w‖ := by
    have hre_eq : (z - starRingEnd ℂ w).re = z.re - w.re := by simp
    simpa only [hre_eq] using Complex.abs_re_le_norm (z - starRingEnd ℂ w)
  by_cases hnear : ‖z - starRingEnd ℂ w‖ ≤ 1
  · have hz_ball : z ∈ cBall := by
      simp only [cBall, mem_closedBall_zero_iff]
      calc ‖z‖ ≤ ‖z - starRingEnd ℂ w‖ + ‖starRingEnd ℂ w‖ := norm_le_norm_sub_add _ _
        _ ≤ 1 + R := by rw [RingHomIsometric.norm_map]; linarith
        _ = R + 1 := add_comm 1 R
    have hmE_z : ‖E z_min‖ ≤ ‖E z‖ := hmin_le ⟨hz_ball, hz⟩
    let g : ℂ → ℂ := fun u ↦ (E (starRingEnd ℂ w) * conjMirror E u -
      E u * conjMirror E (starRingEnd ℂ w)) / (2 * (Real.pi : ℂ) * I)
    have hg_diff : Differentiable ℂ g :=
      (((differentiable_conjMirror hE.differentiable).const_mul _).sub
        (hE.differentiable.mul_const _)).div_const _
    have hg_deriv : ∀ u ∈ closedBall (starRingEnd ℂ w) 1,
        ‖deriv g u‖ ≤ B₀ * M₁ / (2 * Real.pi) := fun u hu ↦ by
      have hu_ball : u ∈ cBall := by
        simp only [cBall, mem_closedBall_zero_iff]
        calc ‖u‖ ≤ ‖u - starRingEnd ℂ w‖ + ‖starRingEnd ℂ w‖ := norm_le_norm_sub_add _ _
          _ ≤ 1 + R := by
            rw [RingHomIsometric.norm_map]; linarith [mem_closedBall_iff_norm.mp hu]
          _ = R + 1 := add_comm 1 R
      have hM_u : ‖deriv E u‖ + ‖deriv (conjMirror E) u‖ ≤ M₁ := hM₁ ⟨u, hu_ball, rfl⟩
      have hd_eq : deriv g u = (E (starRingEnd ℂ w) * deriv (conjMirror E) u -
          deriv E u * conjMirror E (starRingEnd ℂ w)) / (2 * (Real.pi : ℂ) * I) := by
        have h1 : HasDerivAt (fun t ↦ E (starRingEnd ℂ w) * conjMirror E t -
            E t * conjMirror E (starRingEnd ℂ w))
            (E (starRingEnd ℂ w) * deriv (conjMirror E) u -
              deriv E u * conjMirror E (starRingEnd ℂ w)) u :=
          ((differentiable_conjMirror hE.differentiable).differentiableAt.hasDerivAt.const_mul
            _).sub (hE.differentiable.differentiableAt.hasDerivAt.mul_const _)
        exact (h1.div_const _).deriv
      rw [hd_eq, norm_div]
      have hden_n : ‖2 * (Real.pi : ℂ) * I‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      rw [hden_n]
      have hnum_le : ‖E (starRingEnd ℂ w) * deriv (conjMirror E) u -
          deriv E u * conjMirror E (starRingEnd ℂ w)‖ ≤ B₀ * M₁ :=
        (norm_sub_le _ _).trans (by
          rw [norm_mul, norm_mul]
          nlinarith [norm_nonneg (E (starRingEnd ℂ w)), norm_nonneg (deriv (conjMirror E) u),
            norm_nonneg (deriv E u), norm_nonneg (conjMirror E (starRingEnd ℂ w))])
      exact div_le_div_of_nonneg_right hnum_le (by positivity)
    have hker_le : ‖deBrangesKernel E w z‖ ≤ B₀ * M₁ / (2 * Real.pi) := by
      rw [deBrangesKernel_def]
      by_cases hzeq : z = starRingEnd ℂ w
      · subst hzeq; rw [dslope_same]
        exact hg_deriv _ (mem_closedBall_self zero_le_one)
      · have hslope_eq : dslope g (starRingEnd ℂ w) z = g z / (z - starRingEnd ℂ w) := by
          rw [dslope_of_ne _ hzeq, slope_def_field]
          simp [g]
        change ‖dslope g (starRingEnd ℂ w) z‖ ≤ B₀ * M₁ / (2 * Real.pi)
        rw [hslope_eq, norm_div]
        have hconv := (convex_closedBall (starRingEnd ℂ w) 1).norm_image_sub_le_of_norm_deriv_le
          (fun u _ ↦ hg_diff.differentiableAt) (fun u hu ↦ hg_deriv u hu)
          (mem_closedBall_self zero_le_one) (mem_closedBall_iff_norm.mpr hnear)
        have hgz0 : g (starRingEnd ℂ w) = 0 := by simp [g]
        rw [hgz0, sub_zero] at hconv
        exact div_le_of_le_mul₀ (norm_nonneg _) (by positivity) (by simpa [mul_comm] using hconv)
    have h1re : 1 + |z.re - w.re| ≤ 2 := by linarith only [hre_le, hnear]
    calc ‖deBrangesKernel E w z / E z‖ = ‖deBrangesKernel E w z‖ / ‖E z‖ := norm_div _ _
      _ ≤ (B₀ * M₁ / (2 * Real.pi)) / ‖E z_min‖ :=
          div_le_div₀ (by positivity) hker_le hmE_pos hmE_z
      _ = (B₀ * M₁ / (Real.pi * ‖E z_min‖)) / 2 := by ring
      _ ≤ C / (1 + |z.re - w.re|) :=
          div_le_div₀ (by positivity)
            (le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one))
            (by positivity) h1re
  · push Not at hnear
    have hzne : z ≠ starRingEnd ℂ w := fun h0 ↦ by
      rw [h0, sub_self, norm_zero] at hnear; linarith only [hnear]
    have hEz : E z ≠ 0 := hE.ne_zero_of_im_nonneg hE0 hz
    have hcm := hE.norm_conjMirror_div_le_one hE0 hz
    have hEq : deBrangesKernel E w z / E z =
        (E (starRingEnd ℂ w) * (conjMirror E z / E z) - conjMirror E (starRingEnd ℂ w)) /
          (2 * (Real.pi : ℂ) * I * (z - starRingEnd ℂ w)) := by
      rw [deBrangesKernel_of_ne E hzne]; field_simp [hEz]
    rw [hEq, norm_div]
    have hnum : ‖E (starRingEnd ℂ w) * (conjMirror E z / E z) -
        conjMirror E (starRingEnd ℂ w)‖ ≤ B₀ := by
      refine (norm_sub_le _ _).trans ?_
      have h1 : ‖E (starRingEnd ℂ w) * (conjMirror E z / E z)‖ ≤ ‖E (starRingEnd ℂ w)‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hcm
      linarith only [h1, hB_w]
    have hden : ‖2 * (Real.pi : ℂ) * I * (z - starRingEnd ℂ w)‖ =
        2 * Real.pi * ‖z - starRingEnd ℂ w‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have h1re : 1 + |z.re - w.re| ≤ 2 * ‖z - starRingEnd ℂ w‖ := by linarith only [hre_le, hnear]
    rw [hden]
    calc ‖E (starRingEnd ℂ w) * (conjMirror E z / E z) - conjMirror E (starRingEnd ℂ w)‖ /
          (2 * Real.pi * ‖z - starRingEnd ℂ w‖)
        ≤ B₀ / (2 * Real.pi * ‖z - starRingEnd ℂ w‖) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = (B₀ / Real.pi) / (2 * ‖z - starRingEnd ℂ w‖) := by ring
      _ ≤ C / (1 + |z.re - w.re|) :=
          div_le_div₀ (by positivity)
            (le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one))
            (by positivity) h1re

private lemma memLp_inv_one_add_abs_shift {p : ℝ≥0∞} (hp : 1 < p) (C x₀ : ℝ) (hC : 0 ≤ C) :
    MemLp (fun x : ℝ ↦ C / (1 + |x - x₀|)) p volume := by
  have haes : AEStronglyMeasurable (fun x : ℝ ↦ C / (1 + |x - x₀|)) volume :=
    (continuous_const.div (continuous_const.add (continuous_id.sub continuous_const).abs)
      fun x ↦ by change 1 + |x - x₀| ≠ 0; positivity).aestronglyMeasurable
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine memLp_top_of_bound haes C (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg hC (by positivity))]
    exact div_le_self hC (by linarith [abs_nonneg (x - x₀)])
  · have _hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_trans zero_lt_one hp).ne' hp_top
    have hp_gt1 : 1 < p.toReal := by
      have hp1 : (1 : ℝ≥0∞).toReal < p.toReal := ENNReal.toReal_strict_mono hp_top hp
      simpa using hp1
    have hp_ne0 : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
    have h_pos_side : IntegrableOn (fun t : ℝ ↦ (t + 1) ^ (-p.toReal)) (Ioi 0) :=
      integrableOn_add_rpow_Ioi_of_lt (by linarith) (by norm_num)
    have h_abs_int : Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-p.toReal)) volume := by
      have h_ioi : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ (-p.toReal)) (Ioi 0) :=
        h_pos_side.congr_fun (fun t ht ↦ by rw [abs_of_pos (mem_Ioi.mp ht), add_comm])
          measurableSet_Ioi
      have h_ici_on : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ (-p.toReal)) (Ici 0) :=
        (integrableOn_Ici_iff_integrableOn_Ioi (by simp)).mpr h_ioi
      have h_ici : Integrable (Set.indicator (Ici (0 : ℝ))
          (fun t : ℝ ↦ (1 + |t|) ^ (-p.toReal))) volume :=
        (integrable_indicator_iff measurableSet_Ici).mpr h_ici_on
      have h_iic : Integrable (Set.indicator (Iic (0 : ℝ))
          (fun t : ℝ ↦ (1 + |t|) ^ (-p.toReal))) volume := by
        have hcomp := h_ici.comp_neg
        refine hcomp.congr (ae_of_all _ fun t ↦ ?_)
        by_cases ht : t ≤ 0
        · have ht' : 0 ≤ -t := neg_nonneg.mpr ht
          simp [Set.indicator_of_mem, ht, ht', abs_neg]
        · have ht' : ¬ (0 ≤ -t) := fun h ↦ ht (neg_nonneg.mp h)
          simp [Set.indicator_of_notMem, ht, ht']
      have haes_t : AEStronglyMeasurable (fun t : ℝ ↦ (1 + |t|) ^ (-p.toReal)) volume :=
        ((continuous_const.add continuous_abs).rpow_const fun t ↦
          Or.inl (by change 1 + |t| ≠ 0; positivity)).aestronglyMeasurable
      refine (h_ici.add h_iic).mono' haes_t (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      rcases le_total t 0 with ht | ht
      · rw [Pi.add_apply, Set.indicator_of_mem (show t ∈ Iic (0 : ℝ) from ht)]
        linarith [Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) t
          (s := Ici (0 : ℝ)) (f := fun s : ℝ ↦ (1 + |s|) ^ (-p.toReal))]
      · rw [Pi.add_apply, Set.indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht)]
        linarith [Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) t
          (s := Iic (0 : ℝ)) (f := fun s : ℝ ↦ (1 + |s|) ^ (-p.toReal))]
    have h_shift : Integrable (fun x : ℝ ↦ (1 + |x - x₀|) ^ (-p.toReal)) volume := by
      simpa using h_abs_int.comp_sub_right x₀
    have h_rpow : Integrable (fun x : ℝ ↦ ‖C / (1 + |x - x₀|)‖ ^ p.toReal) volume := by
      have heq : (fun x : ℝ ↦ ‖C / (1 + |x - x₀|)‖ ^ p.toReal) =
          fun x : ℝ ↦ C ^ p.toReal * (1 + |x - x₀|) ^ (-p.toReal) := by
        ext x
        rw [Real.norm_of_nonneg (div_nonneg hC (by positivity)), div_eq_mul_inv,
          Real.mul_rpow hC (by positivity), Real.inv_rpow (by positivity),
          Real.rpow_neg (by positivity)]
      rw [heq]; exact h_shift.const_mul _
    exact (integrable_norm_rpow_iff haes hp_ne0 hp_top).mp h_rpow

private lemma isInUpperHalfPlaneHardy_deBrangesKernel_div {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {p : ℝ≥0∞} (hp : 1 < p) (w : ℂ) :
    IsInUpperHalfPlaneHardy p (fun z ↦ deBrangesKernel E w z / E z) := by
  obtain ⟨C, hC, hbd⟩ := deBrangesKernel_compact_div_bound hE hE0 isCompact_singleton (K := {w})
  have hm0 := memLp_inv_one_add_abs_shift hp C w.re hC.le
  rw [isInUpperHalfPlaneHardy_def]
  refine ⟨fun z hz ↦ ((differentiable_deBrangesKernel hE.differentiable w).analyticAt z).div
    (hE.differentiable.analyticAt z) (hE.ne_zero_of_mem_openUpperHalfPlane hz),
    ⟨(eLpNorm (fun x : ℝ ↦ C / (1 + |x - w.re|)) p volume).toReal, ENNReal.toReal_nonneg,
      fun y hy ↦ ?_⟩⟩
  have hcont : Continuous (fun x : ℝ ↦ deBrangesKernel E w ((x : ℂ) + I * (y : ℂ)) /
      E ((x : ℂ) + I * (y : ℂ))) :=
    ((differentiable_deBrangesKernel hE.differentiable w).continuous.comp
      (continuous_ofReal.add continuous_const)).div
      (hE.differentiable.continuous.comp (continuous_ofReal.add continuous_const))
      fun x ↦ hE.ne_zero_of_mem_openUpperHalfPlane (mem_openUpperHalfPlane_iff.mpr (by simp [hy]))
  have hle : ∀ x : ℝ, ‖deBrangesKernel E w ((x : ℂ) + I * (y : ℂ)) /
      E ((x : ℂ) + I * (y : ℂ))‖ ≤ C / (1 + |x - w.re|) := fun x ↦ by
    simpa using hbd w rfl ((x : ℂ) + I * (y : ℂ)) (by simp [hy.le])
  have hnorm_le : ∀ x : ℝ, ‖deBrangesKernel E w ((x : ℂ) + I * (y : ℂ)) /
      E ((x : ℂ) + I * (y : ℂ))‖ ≤ ‖C / (1 + |x - w.re|)‖ := fun x ↦
    (hle x).trans (le_abs_self _)
  refine ⟨hm0.mono hcont.aestronglyMeasurable (ae_of_all _ hnorm_le), ?_⟩
  exact (eLpNorm_mono hcont.aestronglyMeasurable hnorm_le).trans_eq
    (ENNReal.ofReal_toReal hm0.eLpNorm_ne_top).symm

/-- For any Hermite--Biehler function `E` without real zeros, `1 < p`, and `w : ℂ`,
`deBrangesKernel E w` belongs to `IsInDeBrangesSpace E p`. -/
theorem deBrangesKernel_mem_deBrangesSpace {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {p : ℝ≥0∞} (hp : 1 < p) (w : ℂ) :
    IsInDeBrangesSpace E p (deBrangesKernel E w) := by
  refine ⟨differentiable_deBrangesKernel hE.differentiable w,
    isInUpperHalfPlaneHardy_deBrangesKernel_div hE hE0 hp w, ?_⟩
  rw [conjMirror_deBrangesKernel hE.differentiable w]
  exact isInUpperHalfPlaneHardy_deBrangesKernel_div hE hE0 hp (starRingEnd ℂ w)

end ReproducingKernel

/-! ### Reproducing formula and exponential-type inheritance -/

section ReproducingAndExponentialType

/-- **Reproducing kernel formula**: for any Hermite--Biehler `E` without real zeros,
`F ∈ IsInDeBrangesSpace E 2`, and `w : ℂ`,
`∫ x : ℝ, F x * star (deBrangesKernel E w x) / ‖E x‖² = F w`. -/
theorem deBranges_reproducing_integral {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {F : ℂ → ℂ} (hF : IsInDeBrangesSpace E 2 F) (w : ℂ) :
    ∫ x : ℝ, F (x : ℂ) * starRingEnd ℂ (deBrangesKernel E w (x : ℂ)) /
        ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = F w := by
  let I_val : ℂ → ℂ := fun u ↦
    ∫ x : ℝ, F (x : ℂ) * starRingEnd ℂ (deBrangesKernel E u (x : ℂ)) /
      ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ)
  have h_off_real : ∀ u : ℂ, u.im ≠ 0 → I_val u = F u := fun u hu_im ↦ by
    have hsplit : ∀ x : ℝ,
        F (x : ℂ) * starRingEnd ℂ (deBrangesKernel E u (x : ℂ)) /
          ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        (E u / (2 * (Real.pi : ℂ) * I)) * ((F (x : ℂ) / E (x : ℂ)) / ((x : ℂ) - u)) -
        (conjMirror E u / (2 * (Real.pi : ℂ) * I)) *
          starRingEnd ℂ ((conjMirror F (x : ℂ) / E (x : ℂ)) / ((x : ℂ) - starRingEnd ℂ u)) :=
      fun x ↦ by
        have hxu : (x : ℂ) ≠ starRingEnd ℂ u := fun h0 ↦
          hu_im (by simpa using (congrArg Complex.im h0).symm)
        have hxu' : (x : ℂ) ≠ u := fun h0 ↦
          hu_im (by simpa using (congrArg Complex.im h0).symm)
        have hE_mul : ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = E (x : ℂ) * starRingEnd ℂ (E (x : ℂ)) := by
          rw [Complex.mul_conj', Complex.ofReal_pow]
        have hK_star : starRingEnd ℂ (deBrangesKernel E u (x : ℂ)) =
            (E (x : ℂ) * conjMirror E u - E u * starRingEnd ℂ (E (x : ℂ))) /
              (2 * (Real.pi : ℂ) * I * (u - (x : ℂ))) := by
          rw [deBrangesKernel_of_ne E hxu]
          simp only [map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            starRingEnd_self_apply]
          have hcm1 : starRingEnd ℂ (conjMirror E (x : ℂ)) = E (x : ℂ) := by
            simp [conjMirror_apply]
          have hcm2 : starRingEnd ℂ (E (starRingEnd ℂ u)) = conjMirror E u := by
            simp [conjMirror_apply]
          have hcm3 : starRingEnd ℂ (conjMirror E (starRingEnd ℂ u)) = E u := by
            simp [conjMirror_apply]
          rw [hcm1, hcm2, hcm3]; ring
        have hstar_F : starRingEnd ℂ ((conjMirror F (x : ℂ) / E (x : ℂ)) /
            ((x : ℂ) - starRingEnd ℂ u)) =
            (F (x : ℂ) / starRingEnd ℂ (E (x : ℂ))) / ((x : ℂ) - u) := by
          simp only [map_div₀, map_sub, Complex.conj_ofReal, starRingEnd_self_apply,
            conjMirror_apply]
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hden1 : E (x : ℂ) ≠ 0 := hE0 x
        have hden2 : starRingEnd ℂ (E (x : ℂ)) ≠ 0 := star_ne_zero.mpr (hE0 x)
        have hden3 : (x : ℂ) - u ≠ 0 := sub_ne_zero.mpr hxu'
        have hden4 : u - (x : ℂ) ≠ 0 := sub_ne_zero.mpr hxu'.symm
        rw [hK_star, hE_mul, hstar_F]
        field_simp [hpi, I_ne_zero, hden1, hden2, hden3, hden4]; ring
    have hcont1 := hE.continuousOn_div_im_nonneg hE0 hF.1
    have hcont2 := hE.continuousOn_div_im_nonneg hE0 (differentiable_conjMirror hF.1)
    rcases lt_or_gt_of_ne hu_im with hu_neg | hu_pos
    · have hu_l : u ∈ openLowerHalfPlane := mem_openLowerHalfPlane_iff.mpr hu_neg
      have hus_u : starRingEnd ℂ u ∈ openUpperHalfPlane := star_mem_openUpperHalfPlane_iff.mpr hu_l
      obtain ⟨h1_int, h1_eq⟩ :=
        hF.div_mem.integral_div_sub_eq_zero_of_mem_openLowerHalfPlane hcont1 hu_l
      obtain ⟨h2_int, h2_eq⟩ :=
        hF.conjMirror_div_mem.integral_div_sub_eq_of_mem_openUpperHalfPlane hcont2 hus_u
      have h2_conj_int : Integrable (fun x : ℝ ↦ starRingEnd ℂ ((conjMirror F (x : ℂ) /
          E (x : ℂ)) / ((x : ℂ) - starRingEnd ℂ u))) volume :=
        Complex.conjCLE.toContinuousLinearMap.integrable_comp h2_int
      have h2_conj_eq : (∫ x : ℝ, starRingEnd ℂ ((conjMirror F (x : ℂ) /
          E (x : ℂ)) / ((x : ℂ) - starRingEnd ℂ u))) =
          starRingEnd ℂ (2 * (Real.pi : ℂ) * I * (conjMirror F (starRingEnd ℂ u) /
            E (starRingEnd ℂ u))) := by
        rw [integral_conj, h2_eq]
      dsimp [I_val]; simp_rw [hsplit]
      rw [integral_sub (h1_int.const_mul _) (h2_conj_int.const_mul _),
        integral_const_mul, integral_const_mul, h1_eq, h2_conj_eq]
      have hF_cm : starRingEnd ℂ (conjMirror F (starRingEnd ℂ u)) = F u := by
        simp [conjMirror_apply]
      have hE_cm : starRingEnd ℂ (E (starRingEnd ℂ u)) = conjMirror E u := by
        simp [conjMirror_apply]
      have hE_ne : conjMirror E u ≠ 0 := by
        have hEsu : E (starRingEnd ℂ u) ≠ 0 := hE.ne_zero_of_mem_openUpperHalfPlane hus_u
        simpa [conjMirror_apply] using star_ne_zero.mpr hEsu
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, hF_cm, hE_cm,
        mul_zero, zero_sub]
      field_simp [hpi, I_ne_zero, hE_ne]
    · have hu_u : u ∈ openUpperHalfPlane := mem_openUpperHalfPlane_iff.mpr hu_pos
      have hus_l : starRingEnd ℂ u ∈ openLowerHalfPlane := star_mem_openLowerHalfPlane_iff.mpr hu_u
      obtain ⟨h1_int, h1_eq⟩ := hF.div_mem.integral_div_sub_eq_of_mem_openUpperHalfPlane hcont1 hu_u
      obtain ⟨h2_int, h2_eq⟩ :=
        hF.conjMirror_div_mem.integral_div_sub_eq_zero_of_mem_openLowerHalfPlane hcont2 hus_l
      have h2_conj_int : Integrable (fun x : ℝ ↦ starRingEnd ℂ ((conjMirror F (x : ℂ) /
          E (x : ℂ)) / ((x : ℂ) - starRingEnd ℂ u))) volume :=
        Complex.conjCLE.toContinuousLinearMap.integrable_comp h2_int
      have h2_conj_eq : (∫ x : ℝ, starRingEnd ℂ ((conjMirror F (x : ℂ) /
          E (x : ℂ)) / ((x : ℂ) - starRingEnd ℂ u))) = 0 := by
        rw [integral_conj, h2_eq, map_zero]
      dsimp [I_val]; simp_rw [hsplit]
      rw [integral_sub (h1_int.const_mul _) (h2_conj_int.const_mul _),
        integral_const_mul, integral_const_mul, h1_eq, h2_conj_eq]
      have hEu : E u ≠ 0 := hE.ne_zero_of_mem_openUpperHalfPlane hu_u
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp only [mul_zero, sub_zero]
      field_simp [hpi, I_ne_zero, hEu]
  by_cases hw_im : w.im ≠ 0
  · exact h_off_real w hw_im
  · push Not at hw_im
    let u : ℕ → ℂ := fun n ↦ w + I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hu_im : ∀ n : ℕ, (u n).im ≠ 0 := fun n ↦ by
      simp only [u, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, hw_im, zero_mul, one_mul, zero_add]
      exact (div_pos one_pos (by positivity)).ne'
    have hu_lim : Tendsto u atTop (𝓝 w) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [u] using tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
    let K_seg : Set ℂ := (fun t : ℝ ↦ w + I * (t : ℂ)) '' Icc 0 1
    have hK_seg : IsCompact K_seg := isCompact_Icc.image
      (continuous_const.add (continuous_const.mul continuous_ofReal))
    obtain ⟨C, hC_pos, hbd⟩ := deBrangesKernel_compact_div_bound hE hE0 hK_seg
    let bound : ℝ → ℝ := fun x ↦ ‖F (x : ℂ) / E (x : ℂ)‖ * (C / (1 + |x - w.re|))
    have hbound_int : Integrable bound volume := by
      have hmF := hF.memLp_boundary hE hE0
      have hmK := memLp_inv_one_add_abs_shift (p := 2) (by norm_num) C w.re hC_pos.le
      have hsq1 := hF.integrable_sq_div hE hE0
      have hsq2 := (memLp_two_iff_integrable_sq_norm hmK.aestronglyMeasurable).mp hmK
      have haes := hmF.norm.aestronglyMeasurable.mul hmK.aestronglyMeasurable
      refine ((hsq1.add hsq2).div_const 2).mono' haes (ae_of_all _ fun x ↦ ?_)
      change ‖‖F (x : ℂ) / E (x : ℂ)‖ * (C / (1 + |x - w.re|))‖ ≤
        (‖F (x : ℂ) / E (x : ℂ)‖ ^ 2 + ‖C / (1 + |x - w.re|)‖ ^ 2) / 2
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
      have hnormK : ‖C / (1 + |x - w.re|)‖ ^ 2 = (C / (1 + |x - w.re|)) ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs]
      rw [hnormK]
      nlinarith [sq_nonneg (‖F (x : ℂ) / E (x : ℂ)‖ - C / (1 + |x - w.re|))]
    have hdct : Tendsto (fun n : ℕ ↦ I_val (u n)) atTop (𝓝 (I_val w)) := by
      refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
      · intro n
        exact (hF.integrable_mul_star_div_norm_sq hE hE0
          (deBrangesKernel_mem_deBrangesSpace hE hE0 (by norm_num) (u n))).aestronglyMeasurable
      · intro n
        refine ae_of_all _ fun x ↦ ?_
        have hE_mul : ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = E (x : ℂ) * starRingEnd ℂ (E (x : ℂ)) := by
          rw [Complex.mul_conj', Complex.ofReal_pow]
        have heq_n : F (x : ℂ) * starRingEnd ℂ (deBrangesKernel E (u n) (x : ℂ)) /
            ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
            (F (x : ℂ) / E (x : ℂ)) *
              starRingEnd ℂ (deBrangesKernel E (u n) (x : ℂ) / E (x : ℂ)) := by
          rw [map_div₀, div_mul_div_comm, hE_mul]
        rw [heq_n, norm_mul, RingHomIsometric.norm_map]
        have hun_mem : u n ∈ K_seg :=
          ⟨1 / ((n : ℝ) + 1), ⟨by positivity, div_le_one_of_le₀
            (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩, rfl⟩
        have hure : (u n).re = w.re := by simp [u]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        simpa only [hure, Complex.ofReal_re, Complex.ofReal_im] using
          hbd (u n) hun_mem (x : ℂ) le_rfl
      · refine ae_of_all _ fun x ↦ ?_
        have hcont_x : Continuous (fun z : ℂ ↦ F (x : ℂ) *
            deBrangesKernel E (x : ℂ) z / ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ)) :=
          (continuous_const.mul
            (differentiable_deBrangesKernel hE.differentiable (x : ℂ)).continuous).div_const _
        have hrew : (fun n : ℕ ↦ F (x : ℂ) * starRingEnd ℂ (deBrangesKernel E (u n) (x : ℂ)) /
            ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
            fun n : ℕ ↦ F (x : ℂ) * deBrangesKernel E (x : ℂ) (u n) /
              ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
          ext n; rw [star_deBrangesKernel hE.differentiable]
        rw [hrew, star_deBrangesKernel hE.differentiable]
        exact (hcont_x.continuousAt.tendsto.comp hu_lim)
    have hF_lim : Tendsto (fun n : ℕ ↦ I_val (u n)) atTop (𝓝 (F w)) := by
      have heq : (fun n : ℕ ↦ I_val (u n)) = fun n : ℕ ↦ F (u n) := funext fun n ↦
        h_off_real (u n) (hu_im n)
      rw [heq]; exact hF.1.continuous.continuousAt.tendsto.comp hu_lim
    exact tendsto_nhds_unique hdct hF_lim

/-- **Reproducing identity for de Branges kernels**:
`∫ x : ℝ, deBrangesKernel E u x * star (deBrangesKernel E w x) / ‖E x‖² = deBrangesKernel E u w`. -/
theorem deBrangesKernel_reproducing {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) (u w : ℂ) :
    ∫ x : ℝ, deBrangesKernel E u (x : ℂ) * starRingEnd ℂ (deBrangesKernel E w (x : ℂ)) /
        ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = deBrangesKernel E u w :=
  deBranges_reproducing_integral hE hE0
    (deBrangesKernel_mem_deBrangesSpace hE hE0 (by norm_num) u) w

/-- **Exponential-type inheritance**: if `E` is Hermite--Biehler without real zeros and has
exponential type `τ ≥ 0`, then every `F ∈ IsInDeBrangesSpace E 2` also has exponential type `τ`. -/
theorem IsInDeBrangesSpace.hasEntireExponentialType {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E x ≠ 0) {τ : ℝ} (hτ : 0 ≤ τ) (hE_exp : HasEntireExponentialType E τ)
    {F : ℂ → ℂ} (hF : IsInDeBrangesSpace E 2 F) : HasEntireExponentialType F τ := by
  rw [hasEntireExponentialType_def] at hE_exp ⊢
  refine ⟨hF.1, fun ε hε ↦ ?_⟩
  obtain ⟨C₁, hC₁, hE_bd⟩ := hE_exp.2 (ε / 2) (half_pos hε)
  let N_F : ℝ := Real.sqrt (∫ x : ℝ, ‖F (x : ℂ) / E (x : ℂ)‖ ^ 2)
  have _hN_F : 0 ≤ N_F := Real.sqrt_nonneg _
  have hCS_F : ∀ z : ℂ, ‖F z‖ ≤ N_F * Real.sqrt (deBrangesKernel E z z).re := fun z ↦ by
    have hrep := deBranges_reproducing_integral hE hE0 hF z
    have hK_rep := deBrangesKernel_reproducing hE hE0 z z
    have hK_norm_sq : ∫ x : ℝ, ‖deBrangesKernel E z (x : ℂ) / E (x : ℂ)‖ ^ 2 =
        (deBrangesKernel E z z).re := by
      have heq : (fun x : ℝ ↦ ((‖deBrangesKernel E z (x : ℂ) / E (x : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
          fun x : ℝ ↦ deBrangesKernel E z (x : ℂ) *
            starRingEnd ℂ (deBrangesKernel E z (x : ℂ)) / ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        ext x
        rw [norm_div, div_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow,
          ← Complex.mul_conj', ← Complex.mul_conj']
      have hre_int := congrArg Complex.re hK_rep
      have hK_sq_int :=
        (deBrangesKernel_mem_deBrangesSpace hE hE0 (by norm_num) z).integrable_sq_div hE hE0
      have hre_swap : (∫ x : ℝ, ((‖deBrangesKernel E z (x : ℂ) / E (x : ℂ)‖ ^ 2 : ℝ) : ℂ)).re =
          ∫ x : ℝ, ‖deBrangesKernel E z (x : ℂ) / E (x : ℂ)‖ ^ 2 := by
        have hcomp := (Complex.reCLM.integral_comp_comm hK_sq_int.ofReal).symm
        simp only [Complex.reCLM_apply] at hcomp
        exact hcomp
      rw [← heq, hre_swap] at hre_int
      exact hre_int
    have hmF := hF.memLp_boundary hE hE0
    have hmK := (deBrangesKernel_mem_deBrangesSpace hE hE0 (by norm_num) z).memLp_boundary hE hE0
    have heq_f : (fun x : ℝ ↦ F (x : ℂ) * starRingEnd ℂ (deBrangesKernel E z (x : ℂ)) /
          ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ)) =
        fun x : ℝ ↦ (F (x : ℂ) / E (x : ℂ)) * starRingEnd ℂ (deBrangesKernel E z (x : ℂ) /
          E (x : ℂ)) := by
      ext x
      have hE_mul : ((‖E (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = E (x : ℂ) * starRingEnd ℂ (E (x : ℂ)) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [map_div₀, div_mul_div_comm, hE_mul]
    have hnorm_le : ‖F z‖ ≤ ∫ x : ℝ, ‖F (x : ℂ) / E (x : ℂ)‖ *
        ‖deBrangesKernel E z (x : ℂ) / E (x : ℂ)‖ := by
      rw [← hrep, heq_f]
      refine (norm_integral_le_integral_norm _).trans_eq
        (integral_congr_ae (ae_of_all _ fun x ↦ ?_))
      dsimp only
      rw [norm_mul, RingHomIsometric.norm_map]
    have h2_le : ∫ x : ℝ, ‖F (x : ℂ) / E (x : ℂ)‖ *
        ‖deBrangesKernel E z (x : ℂ) / E (x : ℂ)‖ ≤
        N_F * Real.sqrt (deBrangesKernel E z z).re := by
      let uF := hmF.norm.toLp (fun x : ℝ ↦ ‖F (x : ℂ) / E (x : ℂ)‖)
      let uK := hmK.norm.toLp (fun x : ℝ ↦ ‖deBrangesKernel E z (x : ℂ) / E (x : ℂ)‖)
      have hinner : ∫ x : ℝ, ‖F (x : ℂ) / E (x : ℂ)‖ *
          ‖deBrangesKernel E z (x : ℂ) / E (x : ℂ)‖ = ⟪uF, uK⟫_ℝ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hmF.norm.coeFn_toLp, hmK.norm.coeFn_toLp] with x hx hy
        dsimp only [uF, uK]
        rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
      have hnF : ‖uF‖ = N_F := by
        rw [← Real.sqrt_sq (norm_nonneg uF), ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [hmF.norm.coeFn_toLp] with x hx
        dsimp only [uF]
        rw [hx, RCLike.inner_apply, conj_trivial, ← sq]
      have hnK : ‖uK‖ = Real.sqrt (deBrangesKernel E z z).re := by
        rw [← Real.sqrt_sq (norm_nonneg uK), ← real_inner_self_eq_norm_sq, L2.inner_def,
          ← hK_norm_sq]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [hmK.norm.coeFn_toLp] with x hx
        dsimp only [uK]
        rw [hx, RCLike.inner_apply, conj_trivial, ← sq]
      exact (le_of_eq_of_le hinner (real_inner_le_norm uF uK)).trans_eq (by rw [hnF, hnK])
    exact hnorm_le.trans h2_le
  let M_strip : ℝ := (C₁ * Real.exp ((τ + ε / 2) * 3)) ^ 2 / Real.pi
  let M_far : ℝ := C₁ ^ 2 / (2 * Real.pi)
  let C_tot : ℝ := N_F * Real.sqrt (max M_strip M_far + 1) + 1
  refine ⟨C_tot, by positivity, fun z ↦ ?_⟩
  have hK_re_bd : (deBrangesKernel E z z).re ≤
      (max M_strip M_far + 1) * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by
    by_cases him1 : |z.im| ≤ 1
    · have hdist : ‖z - starRingEnd ℂ z‖ ≤ 2 := by
        have hdz : z - starRingEnd ℂ z = (2 * z.im : ℝ) * I := by
          apply Complex.ext
          · simp
          · simp; ring
        rw [hdz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      let g : ℂ → ℂ := fun u ↦ (E (starRingEnd ℂ z) * Complex.conjMirror E u -
        E u * Complex.conjMirror E (starRingEnd ℂ z)) / (2 * (Real.pi : ℂ) * I)
      have hg_diff : Differentiable ℂ g :=
        (((differentiable_conjMirror hE.differentiable).const_mul _).sub
          (hE.differentiable.mul_const _)).div_const _
      have hderiv_bd : ∀ u ∈ closedBall z 2,
          ‖deriv g u‖ ≤ (C₁ * Real.exp ((τ + ε / 2) * 3)) ^ 2 / Real.pi *
            Real.exp (2 * (τ + ε / 2) * ‖z‖) := fun u hu ↦ by
        have hu_norm : ‖u‖ ≤ ‖z‖ + 2 :=
          (norm_le_norm_sub_add u z).trans (by linarith [mem_closedBall_iff_norm.mp hu])
        have hE_der : ‖deriv E u‖ ≤ C₁ * Real.exp ((τ + ε / 2) * (‖z‖ + 3)) := by
          have hsph : ∀ w ∈ sphere u 1, ‖E w‖ ≤ C₁ * Real.exp ((τ + ε / 2) * (‖z‖ + 3)) :=
            fun w hw ↦ by
              have hw_n : ‖w‖ ≤ ‖z‖ + 3 :=
                (norm_le_norm_sub_add w u).trans (by
                  rw [mem_sphere_iff_norm.mp hw]; linarith)
              exact (hE_bd w).trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw_n (by positivity))) hC₁.le)
          simpa only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, div_one,
            iteratedDeriv_one] using
            Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 one_pos
              hE.differentiable.diffContOnCl hsph
        have hEs_der :
            ‖deriv (Complex.conjMirror E) u‖ ≤ C₁ * Real.exp ((τ + ε / 2) * (‖z‖ + 3)) := by
          have hsph : ∀ w ∈ sphere u 1,
              ‖Complex.conjMirror E w‖ ≤ C₁ * Real.exp ((τ + ε / 2) * (‖z‖ + 3)) := fun w hw ↦ by
            have hw_n : ‖w‖ ≤ ‖z‖ + 3 :=
              (norm_le_norm_sub_add w u).trans (by rw [mem_sphere_iff_norm.mp hw]; linarith)
            rw [conjMirror_apply, RingHomIsometric.norm_map]
            exact (hE_bd (starRingEnd ℂ w)).trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by simpa using hw_n)
                (by positivity))) hC₁.le)
          simpa only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, div_one,
            iteratedDeriv_one] using
            Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1 one_pos
              (differentiable_conjMirror hE.differentiable).diffContOnCl hsph
        have hE_sz : ‖E (starRingEnd ℂ z)‖ ≤ C₁ * Real.exp ((τ + ε / 2) * ‖z‖) := by
          simpa using hE_bd (starRingEnd ℂ z)
        have hEs_sz :
            ‖Complex.conjMirror E (starRingEnd ℂ z)‖ ≤ C₁ * Real.exp ((τ + ε / 2) * ‖z‖) := by
          simpa [conjMirror_apply] using hE_bd z
        have hd_eq : deriv g u = (E (starRingEnd ℂ z) * deriv (Complex.conjMirror E) u -
            deriv E u * Complex.conjMirror E (starRingEnd ℂ z)) / (2 * (Real.pi : ℂ) * I) := by
          have h1 : HasDerivAt (fun t ↦ E (starRingEnd ℂ z) * Complex.conjMirror E t -
              E t * Complex.conjMirror E (starRingEnd ℂ z))
              (E (starRingEnd ℂ z) * deriv (Complex.conjMirror E) u -
                deriv E u * Complex.conjMirror E (starRingEnd ℂ z)) u :=
            ((differentiable_conjMirror hE.differentiable).differentiableAt.hasDerivAt.const_mul
              _).sub (hE.differentiable.differentiableAt.hasDerivAt.mul_const _)
          exact (h1.div_const _).deriv
        rw [hd_eq, norm_div]
        have hden_n : ‖2 * (Real.pi : ℂ) * I‖ = 2 * Real.pi := by
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
        rw [hden_n]
        have hprod_bd : ‖E (starRingEnd ℂ z)‖ * ‖deriv (Complex.conjMirror E) u‖ +
            ‖deriv E u‖ * ‖Complex.conjMirror E (starRingEnd ℂ z)‖ ≤
            2 * (C₁ * Real.exp ((τ + ε / 2) * 3)) ^ 2 * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by
          have hexp1 : Real.exp ((τ + ε / 2) * ‖z‖) * Real.exp ((τ + ε / 2) * (‖z‖ + 3)) =
              Real.exp ((τ + ε / 2) * 3) * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have hexp_le : Real.exp ((τ + ε / 2) * 3) ≤ Real.exp ((τ + ε / 2) * 3) ^ 2 := by
            rw [sq]
            exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (by positivity))
          have h1 : ‖E (starRingEnd ℂ z)‖ * ‖deriv (Complex.conjMirror E) u‖ ≤
              (C₁ * Real.exp ((τ + ε / 2) * 3)) ^ 2 * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by
            calc ‖E (starRingEnd ℂ z)‖ * ‖deriv (Complex.conjMirror E) u‖
                ≤ (C₁ * Real.exp ((τ + ε / 2) * ‖z‖)) *
                    (C₁ * Real.exp ((τ + ε / 2) * (‖z‖ + 3))) :=
                  mul_le_mul hE_sz hEs_der (norm_nonneg _) (by positivity)
              _ = C₁ ^ 2 * Real.exp ((τ + ε / 2) * 3) * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by
                  nlinarith [hexp1]
              _ ≤ C₁ ^ 2 * Real.exp ((τ + ε / 2) * 3) ^ 2 * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by
                  gcongr
              _ = (C₁ * Real.exp ((τ + ε / 2) * 3)) ^ 2 * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by
                  ring
          have h2 : ‖deriv E u‖ * ‖Complex.conjMirror E (starRingEnd ℂ z)‖ ≤
              (C₁ * Real.exp ((τ + ε / 2) * 3)) ^ 2 * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by
            calc ‖deriv E u‖ * ‖Complex.conjMirror E (starRingEnd ℂ z)‖
                ≤ (C₁ * Real.exp ((τ + ε / 2) * (‖z‖ + 3))) *
                    (C₁ * Real.exp ((τ + ε / 2) * ‖z‖)) :=
                  mul_le_mul hE_der hEs_sz (norm_nonneg _) (by positivity)
              _ = C₁ ^ 2 * Real.exp ((τ + ε / 2) * 3) * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by
                  nlinarith [hexp1]
              _ ≤ C₁ ^ 2 * Real.exp ((τ + ε / 2) * 3) ^ 2 * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by
                  gcongr
              _ = (C₁ * Real.exp ((τ + ε / 2) * 3)) ^ 2 * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by
                  ring
          linarith
        have hnum_bd : ‖E (starRingEnd ℂ z) * deriv (Complex.conjMirror E) u -
            deriv E u * Complex.conjMirror E (starRingEnd ℂ z)‖ ≤
            2 * (C₁ * Real.exp ((τ + ε / 2) * 3)) ^ 2 * Real.exp (2 * (τ + ε / 2) * ‖z‖) :=
          (norm_sub_le _ _).trans (by simpa only [norm_mul] using hprod_bd)
        refine (div_le_div_of_nonneg_right hnum_bd (by positivity)).trans_eq ?_
        ring
      have hK_norm : ‖deBrangesKernel E z z‖ ≤ M_strip * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by
        rw [deBrangesKernel_def]
        by_cases hzeq : z = starRingEnd ℂ z
        · have hbd0 := hderiv_bd z (mem_closedBall_self (by norm_num))
          dsimp only [g] at hbd0
          rw [← hzeq] at hbd0 ⊢
          rw [dslope_same]
          exact hbd0
        · have hslope_eq : dslope g (starRingEnd ℂ z) z = g z / (z - starRingEnd ℂ z) := by
            rw [dslope_of_ne _ hzeq, slope_def_field]
            simp [g]
          change ‖dslope g (starRingEnd ℂ z) z‖ ≤ M_strip * Real.exp (2 * (τ + ε / 2) * ‖z‖)
          rw [hslope_eq, norm_div]
          have hz_sz : starRingEnd ℂ z ∈ closedBall z 2 := by
            simpa only [mem_closedBall_iff_norm, norm_sub_rev] using hdist
          have hconv := (convex_closedBall z 2).norm_image_sub_le_of_norm_deriv_le
            (fun u _ ↦ hg_diff.differentiableAt) hderiv_bd hz_sz
            (mem_closedBall_self (by norm_num))
          have hgz0 : g (starRingEnd ℂ z) = 0 := by simp [g]
          rw [hgz0, sub_zero] at hconv
          exact div_le_of_le_mul₀ (norm_nonneg _) (by positivity) (by simpa [mul_comm] using hconv)
      refine (Complex.re_le_norm _).trans (hK_norm.trans ?_)
      gcongr; exact (le_max_left _ _).trans (by linarith)
    · push Not at him1
      have hne : z ≠ starRingEnd ℂ z := fun h ↦ by
        have him0 : z.im = 0 := by
          have := congrArg Complex.im h; simp at this; linarith
        rw [him0, abs_zero] at him1; linarith
      have hK_norm : ‖deBrangesKernel E z z‖ ≤ M_far * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by
        rw [deBrangesKernel_of_ne E hne, norm_div]
        have hden : ‖2 * (Real.pi : ℂ) * I * (z - starRingEnd ℂ z)‖ = 4 * Real.pi * |z.im| := by
          have hdz : z - starRingEnd ℂ z = (2 * z.im : ℝ) * I := by
            apply Complex.ext
            · simp
            · simp; ring
          rw [hdz, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
        have hden_ge : 4 * Real.pi ≤ 4 * Real.pi * |z.im| := by nlinarith [Real.pi_pos]
        have hnum : ‖E (starRingEnd ℂ z) * Complex.conjMirror E z -
            E z * Complex.conjMirror E (starRingEnd ℂ z)‖ ≤
            2 * C₁ ^ 2 * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by
          have h1 : ‖E (starRingEnd ℂ z)‖ ≤ C₁ * Real.exp ((τ + ε / 2) * ‖z‖) := by
            simpa using hE_bd (starRingEnd ℂ z)
          have h2 : ‖Complex.conjMirror E z‖ ≤ C₁ * Real.exp ((τ + ε / 2) * ‖z‖) := by
            simpa [conjMirror_apply] using hE_bd (starRingEnd ℂ z)
          have h3 : ‖E z‖ ≤ C₁ * Real.exp ((τ + ε / 2) * ‖z‖) := hE_bd z
          have h4 :
              ‖Complex.conjMirror E (starRingEnd ℂ z)‖ ≤ C₁ * Real.exp ((τ + ε / 2) * ‖z‖) := by
            simpa [conjMirror_apply] using hE_bd z
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          have he2 : Real.exp ((τ + ε / 2) * ‖z‖ + (τ + ε / 2) * ‖z‖) =
              Real.exp (2 * (τ + ε / 2) * ‖z‖) := by congr 1; ring
          have hm1 : ‖E (starRingEnd ℂ z)‖ * ‖Complex.conjMirror E z‖ ≤
              C₁ ^ 2 * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by
            calc ‖E (starRingEnd ℂ z)‖ * ‖Complex.conjMirror E z‖
                ≤ (C₁ * Real.exp ((τ + ε / 2) * ‖z‖)) *
                    (C₁ * Real.exp ((τ + ε / 2) * ‖z‖)) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              _ = C₁ ^ 2 * (Real.exp ((τ + ε / 2) * ‖z‖) * Real.exp ((τ + ε / 2) * ‖z‖)) := by
                  ring
              _ = C₁ ^ 2 * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by rw [← Real.exp_add, he2]
          have hm2 : ‖E z‖ * ‖Complex.conjMirror E (starRingEnd ℂ z)‖ ≤
              C₁ ^ 2 * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by
            calc ‖E z‖ * ‖Complex.conjMirror E (starRingEnd ℂ z)‖
                ≤ (C₁ * Real.exp ((τ + ε / 2) * ‖z‖)) *
                    (C₁ * Real.exp ((τ + ε / 2) * ‖z‖)) :=
                  mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
              _ = C₁ ^ 2 * (Real.exp ((τ + ε / 2) * ‖z‖) * Real.exp ((τ + ε / 2) * ‖z‖)) := by
                  ring
              _ = C₁ ^ 2 * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by rw [← Real.exp_add, he2]
          linarith
        rw [hden]
        calc ‖E (starRingEnd ℂ z) * Complex.conjMirror E z -
              E z * Complex.conjMirror E (starRingEnd ℂ z)‖ / (4 * Real.pi * |z.im|)
            ≤ (2 * C₁ ^ 2 * Real.exp (2 * (τ + ε / 2) * ‖z‖)) / (4 * Real.pi) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden_ge
          _ = M_far * Real.exp (2 * (τ + ε / 2) * ‖z‖) := by dsimp [M_far]; ring
      refine (Complex.re_le_norm _).trans (hK_norm.trans ?_)
      gcongr; exact (le_max_right _ _).trans (by linarith)
  have hsqrt_bd : Real.sqrt (deBrangesKernel E z z).re ≤
      Real.sqrt (max M_strip M_far + 1) * Real.exp ((τ + ε / 2) * ‖z‖) := by
    calc Real.sqrt (deBrangesKernel E z z).re
        ≤ Real.sqrt ((max M_strip M_far + 1) * Real.exp (2 * (τ + ε / 2) * ‖z‖)) :=
          Real.sqrt_le_sqrt hK_re_bd
      _ = Real.sqrt (max M_strip M_far + 1) * Real.sqrt (Real.exp ((τ + ε / 2) * ‖z‖) ^ 2) := by
          rw [Real.sqrt_mul (by positivity),
            show 2 * (τ + ε / 2) * ‖z‖ = ((2 : ℕ) : ℝ) * ((τ + ε / 2) * ‖z‖) by norm_num; ring,
            Real.exp_nat_mul]
      _ = Real.sqrt (max M_strip M_far + 1) * Real.exp ((τ + ε / 2) * ‖z‖) := by
          rw [Real.sqrt_sq (Real.exp_pos _).le]
  calc ‖F z‖ ≤ N_F * Real.sqrt (deBrangesKernel E z z).re := hCS_F z
    _ ≤ N_F * (Real.sqrt (max M_strip M_far + 1) * Real.exp ((τ + ε / 2) * ‖z‖)) := by gcongr
    _ ≤ C_tot * Real.exp ((τ + ε) * ‖z‖) := by
        have h1 : N_F * Real.sqrt (max M_strip M_far + 1) ≤ C_tot := by dsimp [C_tot]; linarith
        have h2 : Real.exp ((τ + ε / 2) * ‖z‖) ≤ Real.exp ((τ + ε) * ‖z‖) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))
        rw [← mul_assoc]
        exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

end ReproducingAndExponentialType

end PaperLib.Complex

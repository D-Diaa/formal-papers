/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.K3Surface.Lattice
public import PaperLib.AlgebraicGeometry.K3Surface.ShiodaInose
public import PaperLib.LinearAlgebra.IntegralLattice.Primitive
public import TauCeti.Geometry.Hodge.BaseChange

import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Complexification, Minimal Defining Sublattices, and Binary Hyperbolic Embeddings

Realification `ℝ ⊗[ℚ] V` and complexification `ℂ ⊗[ℚ] V` of an integral symmetric lattice
`L : IntegralLattice V`, extended bilinear forms `realForm L` and `complexForm L`, complex
conjugation `ratComplexConj V`, real and imaginary part maps `ratRealPart V` and `ratImagPart V`,
integral orthogonal complement `complexOrthogonal L ψ`, minimal primitive defining sublattice
`minimalSublattice L ψ`, Hodge `2`-plane rank and signature bounds, rank-`2` rationality
criterion, constructive primitive isometric embedding `evenBinaryToHyperbolicTwo`, and concrete
`[Nontrivial]` witnesses. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `TauCeti.IntegralLattice.realEmbed`, `TauCeti.IntegralLattice.complexEmbed`,
  `TauCeti.IntegralLattice.realToComplex`: canonical embeddings `V →ₗ[ℚ] ℝ ⊗[ℚ] V`,
  `V →ₗ[ℚ] ℂ ⊗[ℚ] V`, and `ℝ ⊗[ℚ] V →ₗ[ℝ] ℂ ⊗[ℚ] V`.
* `TauCeti.IntegralLattice.ratComplexConj`, `TauCeti.IntegralLattice.ratTensorRealLinear`,
  `TauCeti.IntegralLattice.ratRealPart`, `TauCeti.IntegralLattice.ratImagPart`: complex
  conjugation and real/imaginary part projections on `ℂ ⊗[ℚ] V`.
* `TauCeti.IntegralLattice.latticeToReal`, `TauCeti.IntegralLattice.latticeToComplex`,
  `TauCeti.IntegralLattice.realForm`, `TauCeti.IntegralLattice.complexForm`: lattice embeddings
  and scalar-extended bilinear forms on `ℝ ⊗[ℚ] V` and `ℂ ⊗[ℚ] V`.
* `TauCeti.IntegralLattice.realSpan`, `TauCeti.IntegralLattice.complexOrthogonal`,
  `TauCeti.IntegralLattice.complexSpan`, `TauCeti.IntegralLattice.minimalSublattice`: real/complex
  spans, complex orthogonal sublattice `ψ⊥ ∩ L`, and minimal primitive defining sublattice
  `T_L(ψ) = (ψ⊥_L)⊥`.
* `TauCeti.IntegralLattice.evenBinaryToHyperbolicTwo`: constructive primitive isometric embedding
  of `evenBinaryLattice a b c` into `AlgebraicGeometry.hyperbolicPlaneTwo`.

## Main results

* `TauCeti.IntegralLattice.complexForm_self_eq`,
  `TauCeti.IntegralLattice.complexForm_self_ratComplexConj_eq`,
  `TauCeti.IntegralLattice.linearIndependent_ratRealPart_ratImagPart`,
  `TauCeti.IntegralLattice.finrank_span_ratRealPart_ratImagPart`,
  `TauCeti.IntegralLattice.posDef_realForm_restrict_span_ratRealPart_ratImagPart`: real/imaginary
  form expansions and positive-definite Hodge `2`-plane under `(ψ, ψ) = 0`, `Re ⟨ψ, conj ψ⟩ > 0`.
* `TauCeti.IntegralLattice.isSaturated_complexOrthogonal`,
  `TauCeti.IntegralLattice.isSaturated_minimalSublattice`,
  `TauCeti.IntegralLattice.mem_complexSpan_iff_orthogonal`,
  `TauCeti.IntegralLattice.mem_complexSpan_iff_minimalSublattice_le`,
  `TauCeti.IntegralLattice.two_le_finrank_minimalSublattice`,
  `TauCeti.IntegralLattice.sigPos_restrict_complexOrthogonal_add_two_le`,
  `TauCeti.IntegralLattice.finrank_minimalSublattice_eq_two_iff_exists_realSpan`,
  `TauCeti.IntegralLattice.finrank_minimalSublattice_eq_two_iff_span_eq_realSpan`: primitivity,
  universal defining property, rank/signature bounds, and rank-`2` rationality criterion.
* `TauCeti.IntegralLattice.evenBinaryToHyperbolicTwo_injective`,
  `TauCeti.IntegralLattice.integralForm_evenBinaryToHyperbolicTwo`,
  `TauCeti.IntegralLattice.integralNorm_evenBinaryToHyperbolicTwo`,
  `TauCeti.IntegralLattice.isSaturated_range_evenBinaryToHyperbolicTwo`: injectivity, isometry,
  and primitivity of `evenBinaryToHyperbolicTwo a b c`.

## References

* W. Ebeling, *Lattices and Codes*, 3rd ed., Springer, 2012, `doi:10.1007/978-3-658-00360-9`.
* C. A. M. Peters and J. H. M. Steenbrink, *Mixed Hodge Structures*, Springer, 2008,
  `doi:10.1007/978-3-540-77017-6`.
* C. Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Cambridge University Press, 2002,
  `doi:10.1017/cbo9780511615344`.
* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, Math.
  USSR-Izv. 14 (1980), no. 1, 103–167, `doi:10.1070/im1980v014n01abeh001060`.

## Tags

integral lattice, complexification, Hodge theory, minimal sublattice, hyperbolic plane
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace TauCeti.IntegralLattice

universe u

section RealComplex

variable (V : Type u) [AddCommGroup V] [Module ℚ V]

/-- Canonical rational-linear embedding `V →ₗ[ℚ] ℝ ⊗[ℚ] V` sending `v ↦ 1 ⊗ₜ v`. -/
@[expose] noncomputable def realEmbed : V →ₗ[ℚ] (ℝ ⊗[ℚ] V) := TensorProduct.mk ℚ ℝ V 1

/-- Evaluation of `realEmbed V` on a vector `v : V`. -/
@[simp, grind =] theorem realEmbed_apply (v : V) : realEmbed V v = (1 : ℝ) ⊗ₜ[ℚ] v := rfl

/-- The canonical rational-linear embedding `realEmbed V` is injective. -/
theorem realEmbed_injective : Function.Injective (realEmbed V) :=
  (injective_iff_map_eq_zero _).mpr fun v hv ↦
    (Module.FaithfullyFlat.one_tmul_eq_zero_iff ℚ V v).mp hv

/-- Canonical rational-linear embedding `V →ₗ[ℚ] ℂ ⊗[ℚ] V` sending `v ↦ 1 ⊗ₜ v`. -/
@[expose] noncomputable def complexEmbed : V →ₗ[ℚ] (ℂ ⊗[ℚ] V) := TensorProduct.mk ℚ ℂ V 1

/-- Evaluation of `complexEmbed V` on a vector `v : V`. -/
@[simp, grind =] theorem complexEmbed_apply (v : V) : complexEmbed V v = (1 : ℂ) ⊗ₜ[ℚ] v := rfl

/-- The canonical rational-linear embedding `complexEmbed V` is injective. -/
theorem complexEmbed_injective : Function.Injective (complexEmbed V) :=
  (injective_iff_map_eq_zero _).mpr fun v hv ↦
    (Module.FaithfullyFlat.one_tmul_eq_zero_iff ℚ V v).mp hv

/-- Canonical `ℝ`-linear map `ℝ ⊗[ℚ] V →ₗ[ℝ] ℂ ⊗[ℚ] V` induced by `algebraMap ℝ ℂ`. -/
@[expose] noncomputable def realToComplex : (ℝ ⊗[ℚ] V) →ₗ[ℝ] (ℂ ⊗[ℚ] V) :=
  LinearMap.liftBaseChange ℝ (complexEmbed V)

/-- Action of `realToComplex V` on a pure tensor `r ⊗ₜ[ℚ] v`. -/
@[simp, grind =] theorem realToComplex_tmul (r : ℝ) (v : V) :
    realToComplex V (r ⊗ₜ[ℚ] v) = (r : ℂ) ⊗ₜ[ℚ] v := by
  change r • ((1 : ℂ) ⊗ₜ[ℚ] v) = (r : ℂ) ⊗ₜ[ℚ] v
  rw [TensorProduct.smul_tmul', Complex.real_smul, mul_one]

/-- Compatibility of `realToComplex V` with `realEmbed V` and `complexEmbed V`. -/
@[grind =] theorem realToComplex_realEmbed (v : V) :
    realToComplex V (realEmbed V v) = complexEmbed V v := by
  simp [realEmbed_apply, complexEmbed_apply]

/-- Complex conjugation on `ℂ ⊗[ℚ] V` (`z ⊗ₜ v ↦ conj z ⊗ₜ v`), via `TauCeti.Hodge.latticeConj`. -/
@[expose] noncomputable def ratComplexConj : (ℂ ⊗[ℚ] V) ≃ₛₗ[starRingEnd ℂ] (ℂ ⊗[ℚ] V) :=
  LinearEquiv.ofInvolutive
    (TauCeti.Hodge.latticeConj (TauCeti.isBaseChange_ratTensorMap ℂ V))
    (TauCeti.Hodge.latticeConj_involutive (TauCeti.isBaseChange_ratTensorMap ℂ V))

/-- Action of `ratComplexConj V` on a pure tensor `z ⊗ₜ[ℚ] v`. -/
@[simp, grind =] theorem ratComplexConj_tmul (z : ℂ) (v : V) :
    ratComplexConj V (z ⊗ₜ[ℚ] v) = (starRingEnd ℂ) z ⊗ₜ[ℚ] v :=
  TauCeti.Hodge.latticeConj_ratTensorMap_tmul V z v

/-- `ratComplexConj V` is an involution. -/
theorem ratComplexConj_involutive : Function.Involutive (ratComplexConj V) :=
  TauCeti.Hodge.latticeConj_involutive (TauCeti.isBaseChange_ratTensorMap ℂ V)

/-- Applying `ratComplexConj V` twice returns the original vector. -/
@[simp] theorem ratComplexConj_apply_apply (x : ℂ ⊗[ℚ] V) :
    ratComplexConj V (ratComplexConj V x) = x := ratComplexConj_involutive V x

/-- Realification vectors are fixed by `ratComplexConj V`. -/
@[simp] theorem ratComplexConj_realToComplex (x : ℝ ⊗[ℚ] V) :
    ratComplexConj V (realToComplex V x) = realToComplex V x := by
  induction x with | tmul _ _ => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Rational vectors embedded via `complexEmbed V` are fixed by `ratComplexConj V`. -/
@[grind =] theorem ratComplexConj_complexEmbed (v : V) :
    ratComplexConj V (complexEmbed V v) = complexEmbed V v := by simp [complexEmbed_apply]

/-- Lift an `ℝ`-linear functional `f : ℂ →ₗ[ℝ] ℝ` to an `ℝ`-linear map `ℂ ⊗[ℚ] V →ₗ[ℝ] ℝ ⊗[ℚ] V`. -/
@[expose] noncomputable def ratTensorRealLinear (f : ℂ →ₗ[ℝ] ℝ) : (ℂ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V) where
  toFun := (f.restrictScalars ℚ).rTensor V
  map_add' := map_add _
  map_smul' r x := by
    induction x with
    | tmul z v =>
      change ((f.restrictScalars ℚ).rTensor V) (r • (z ⊗ₜ[ℚ] v)) =
        r • (((f.restrictScalars ℚ).rTensor V) (z ⊗ₜ[ℚ] v))
      rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        TensorProduct.smul_tmul']
      exact congrArg (· ⊗ₜ[ℚ] v) (f.map_smul r z)
    | add _ _ h₁ h₂ => simp only [smul_add, map_add, RingHom.id_apply, h₁, h₂]

/-- The real part map `ℂ ⊗[ℚ] V →ₗ[ℝ] ℝ ⊗[ℚ] V` sending `z ⊗ₜ v ↦ z.re ⊗ₜ v`. -/
@[expose] noncomputable def ratRealPart : (ℂ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V) :=
  ratTensorRealLinear V Complex.reLm

/-- Action of `ratRealPart V` on a pure tensor `z ⊗ₜ[ℚ] v`. -/
@[simp, grind =] theorem ratRealPart_tmul (z : ℂ) (v : V) :
    ratRealPart V (z ⊗ₜ[ℚ] v) = z.re ⊗ₜ[ℚ] v := rfl

/-- The imaginary part map `ℂ ⊗[ℚ] V →ₗ[ℝ] ℝ ⊗[ℚ] V` sending `z ⊗ₜ v ↦ z.im ⊗ₜ v`. -/
@[expose] noncomputable def ratImagPart : (ℂ ⊗[ℚ] V) →ₗ[ℝ] (ℝ ⊗[ℚ] V) :=
  ratTensorRealLinear V Complex.imLm

/-- Action of `ratImagPart V` on a pure tensor `z ⊗ₜ[ℚ] v`. -/
@[simp, grind =] theorem ratImagPart_tmul (z : ℂ) (v : V) :
    ratImagPart V (z ⊗ₜ[ℚ] v) = z.im ⊗ₜ[ℚ] v := rfl

/-- `ratRealPart V` is a left inverse to `realToComplex V`. -/
@[simp] theorem ratRealPart_realToComplex (x : ℝ ⊗[ℚ] V) :
    ratRealPart V (realToComplex V x) = x := by
  induction x with | tmul _ _ => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

/-- `ratImagPart V` vanishes on the image of `realToComplex V`. -/
@[simp] theorem ratImagPart_realToComplex (x : ℝ ⊗[ℚ] V) :
    ratImagPart V (realToComplex V x) = 0 := by
  induction x with | tmul _ _ => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

/-- The canonical real-to-complex embedding `realToComplex V` is injective. -/
theorem realToComplex_injective : Function.Injective (realToComplex V) :=
  Function.LeftInverse.injective (ratRealPart_realToComplex V)

/-- Formula for `ratRealPart V` under complex scalar multiplication. -/
@[simp] theorem ratRealPart_smul (c : ℂ) (x : ℂ ⊗[ℚ] V) :
    ratRealPart V (c • x) = c.re • ratRealPart V x - c.im • ratImagPart V x := by
  induction x with
  | tmul _ _ =>
    simp only [TensorProduct.smul_tmul', smul_eq_mul, ratRealPart_tmul, ratImagPart_tmul,
      ← TensorProduct.sub_tmul, Complex.mul_re]
  | add _ _ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, map_add, smul_add, smul_add]; abel

/-- Formula for `ratImagPart V` under complex scalar multiplication. -/
@[simp] theorem ratImagPart_smul (c : ℂ) (x : ℂ ⊗[ℚ] V) :
    ratImagPart V (c • x) = c.re • ratImagPart V x + c.im • ratRealPart V x := by
  induction x with
  | tmul _ _ =>
    simp only [TensorProduct.smul_tmul', smul_eq_mul, ratImagPart_tmul, ratRealPart_tmul,
      ← TensorProduct.add_tmul, Complex.mul_im]
  | add _ _ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, map_add, smul_add, smul_add]; abel

/-- Complex conjugation preserves `ratRealPart V`. -/
@[simp] theorem ratRealPart_ratComplexConj (x : ℂ ⊗[ℚ] V) :
    ratRealPart V (ratComplexConj V x) = ratRealPart V x := by
  induction x with | tmul _ _ => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Complex conjugation negates `ratImagPart V`. -/
@[simp] theorem ratImagPart_ratComplexConj (x : ℂ ⊗[ℚ] V) :
    ratImagPart V (ratComplexConj V x) = -ratImagPart V x := by
  induction x with
  | tmul _ _ => simp [TensorProduct.neg_tmul]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂, add_comm]

/-- Exact real/imaginary splitting `realToComplex V (re x) + I • realToComplex V (im x) = x`. -/
theorem realToComplex_ratRealPart_add_I_smul_ratImagPart (x : ℂ ⊗[ℚ] V) :
    realToComplex V (ratRealPart V x) + Complex.I • realToComplex V (ratImagPart V x) = x := by
  induction x with
  | tmul _ _ =>
    rw [ratRealPart_tmul, ratImagPart_tmul, realToComplex_tmul, realToComplex_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, ← TensorProduct.add_tmul, mul_comm Complex.I,
      Complex.re_add_im]
  | add x₁ x₂ h₁ h₂ =>
    conv_rhs => rw [← h₁, ← h₂]
    simp only [map_add, smul_add]; abel

/-- Real/imaginary splitting of the complex conjugate `ratComplexConj V x`. -/
theorem ratComplexConj_eq_realPart_sub_imagPart (x : ℂ ⊗[ℚ] V) :
    ratComplexConj V x =
      realToComplex V (ratRealPart V x) - Complex.I • realToComplex V (ratImagPart V x) := by
  conv_lhs => rw [← realToComplex_ratRealPart_add_I_smul_ratImagPart V x]
  simp only [map_add, map_smulₛₗ, Complex.conj_I, ratComplexConj_realToComplex, neg_smul,
    sub_eq_add_neg]

end RealComplex

section LatticeForms

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- Canonical `ℤ`-linear embedding of `L` into `ℝ ⊗[ℚ] V`. -/
@[expose] noncomputable def latticeToReal (L : IntegralLattice V) : L →ₗ[ℤ] (ℝ ⊗[ℚ] V) :=
  ((realEmbed V).restrictScalars ℤ).comp L.carrier.subtype

/-- Evaluation of `latticeToReal L` on a lattice element `x : L`. -/
@[simp, grind =] theorem latticeToReal_apply (L : IntegralLattice V) (x : L) :
    latticeToReal L x = (1 : ℝ) ⊗ₜ[ℚ] (x : V) := rfl

/-- The canonical `ℤ`-linear embedding `latticeToReal L` is injective. -/
theorem latticeToReal_injective (L : IntegralLattice V) : Function.Injective (latticeToReal L) :=
  (realEmbed_injective V).comp L.carrier.injective_subtype

/-- Canonical `ℤ`-linear embedding of `L` into `ℂ ⊗[ℚ] V`. -/
@[expose] noncomputable def latticeToComplex (L : IntegralLattice V) : L →ₗ[ℤ] (ℂ ⊗[ℚ] V) :=
  ((complexEmbed V).restrictScalars ℤ).comp L.carrier.subtype

/-- Evaluation of `latticeToComplex L` on a lattice element `x : L`. -/
@[simp, grind =] theorem latticeToComplex_apply (L : IntegralLattice V) (x : L) :
    latticeToComplex L x = (1 : ℂ) ⊗ₜ[ℚ] (x : V) := rfl

/-- The canonical `ℤ`-linear embedding `latticeToComplex L` is injective. -/
theorem latticeToComplex_injective (L : IntegralLattice V) :
    Function.Injective (latticeToComplex L) :=
  (complexEmbed_injective V).comp L.carrier.injective_subtype

/-- Compatibility of `realToComplex V` with `latticeToReal L` and `latticeToComplex L`. -/
@[grind =] theorem realToComplex_latticeToReal (L : IntegralLattice V) (x : L) :
    realToComplex V (latticeToReal L x) = latticeToComplex L x := realToComplex_realEmbed V (x : V)

/-- Lattice elements in `ℂ ⊗[ℚ] V` are fixed by `ratComplexConj V`. -/
@[grind =] theorem ratComplexConj_latticeToComplex (L : IntegralLattice V) (x : L) :
    ratComplexConj V (latticeToComplex L x) = latticeToComplex L x :=
  ratComplexConj_complexEmbed V (x : V)

/-- The real bilinear form `L.form.baseChange ℝ` on `ℝ ⊗[ℚ] V`. -/
@[expose] noncomputable def realForm (L : IntegralLattice V) :
    LinearMap.BilinForm ℝ (ℝ ⊗[ℚ] V) :=
  L.form.baseChange ℝ

/-- Definitional expansion of `realForm L`. -/
theorem realForm_def (L : IntegralLattice V) : realForm L = L.form.baseChange ℝ := rfl

/-- The complex bilinear form `L.form.baseChange ℂ` on `ℂ ⊗[ℚ] V`. -/
@[expose] noncomputable def complexForm (L : IntegralLattice V) :
    LinearMap.BilinForm ℂ (ℂ ⊗[ℚ] V) :=
  L.form.baseChange ℂ

/-- Definitional expansion of `complexForm L`. -/
theorem complexForm_def (L : IntegralLattice V) : complexForm L = L.form.baseChange ℂ := rfl

/-- Evaluation of `realForm L` on pure tensors. -/
@[simp, grind =] theorem realForm_tmul (L : IntegralLattice V) (r s : ℝ) (u v : V) :
    realForm L (r ⊗ₜ[ℚ] u) (s ⊗ₜ[ℚ] v) = r * s * (L.form u v : ℝ) := by
  rw [realForm_def, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def, mul_comm]; rfl

/-- Evaluation of `complexForm L` on pure tensors. -/
@[simp, grind =] theorem complexForm_tmul (L : IntegralLattice V) (z w : ℂ) (u v : V) :
    complexForm L (z ⊗ₜ[ℚ] u) (w ⊗ₜ[ℚ] v) = z * w * (L.form u v : ℂ) := by
  rw [complexForm_def, LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def, mul_comm]; rfl

/-- `realForm L` extends `L.form` along `realEmbed V`. -/
@[grind =] theorem realForm_realEmbed (L : IntegralLattice V) (u v : V) :
    realForm L (realEmbed V u) (realEmbed V v) = (L.form u v : ℝ) := by simp [realEmbed_apply]

/-- `complexForm L` extends `L.form` along `complexEmbed V`. -/
@[grind =] theorem complexForm_complexEmbed (L : IntegralLattice V) (u v : V) :
    complexForm L (complexEmbed V u) (complexEmbed V v) = (L.form u v : ℂ) := by
  simp [complexEmbed_apply]

/-- `realForm L` extends `L.integralForm` along `latticeToReal L`. -/
@[grind =] theorem realForm_latticeToReal (L : IntegralLattice V) (x y : L) :
    realForm L (latticeToReal L x) (latticeToReal L y) = (L.integralForm x y : ℝ) := by
  rw [latticeToReal_apply, latticeToReal_apply, realForm_tmul, one_mul, one_mul,
    ← L.integralForm_cast x y, Rat.cast_intCast]

/-- `complexForm L` extends `L.integralForm` along `latticeToComplex L`. -/
@[grind =] theorem complexForm_latticeToComplex (L : IntegralLattice V) (x y : L) :
    complexForm L (latticeToComplex L x) (latticeToComplex L y) = (L.integralForm x y : ℂ) := by
  rw [latticeToComplex_apply, latticeToComplex_apply, complexForm_tmul, one_mul, one_mul,
    ← L.integralForm_cast x y, Rat.cast_intCast]

/-- `complexForm L` restricts along `realToComplex V` to `realForm L`. -/
@[simp, grind =] theorem complexForm_realToComplex (L : IntegralLattice V) (x y : ℝ ⊗[ℚ] V) :
    complexForm L (realToComplex V x) (realToComplex V y) = (realForm L x y : ℂ) := by
  induction x with
  | tmul _ _ =>
    induction y with
    | tmul _ _ => simp
    | add _ _ h₁ h₂ => simp only [map_add, Complex.ofReal_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, Complex.ofReal_add, h₁, h₂]

/-- Symmetry of the real extended bilinear form `realForm L`. -/
theorem isSymm_realForm (L : IntegralLattice V) : (realForm L).IsSymm :=
  LinearMap.BilinForm.isSymm_iff.mpr
    (LinearMap.BilinForm.IsSymm.baseChange ℝ (LinearMap.BilinForm.isSymm_iff.mp L.isSymm))

/-- Symmetry of the complex extended bilinear form `complexForm L`. -/
theorem isSymm_complexForm (L : IntegralLattice V) : (complexForm L).IsSymm :=
  LinearMap.BilinForm.isSymm_iff.mpr
    (LinearMap.BilinForm.IsSymm.baseChange ℂ (LinearMap.BilinForm.isSymm_iff.mp L.isSymm))

/-- Nondegeneracy of `realForm L` when `L` is nondegenerate. -/
theorem nondegenerate_realForm (L : IntegralLattice V) [L.IsNondegenerate] :
    (realForm L).Nondegenerate := L.form_nondegenerate.baseChange ℝ

/-- Nondegeneracy of `complexForm L` when `L` is nondegenerate. -/
theorem nondegenerate_complexForm (L : IntegralLattice V) [L.IsNondegenerate] :
    (complexForm L).Nondegenerate := L.form_nondegenerate.baseChange ℂ

/-- Conjugation equivariance of `complexForm L`. -/
@[simp] theorem complexForm_ratComplexConj (L : IntegralLattice V) (x y : ℂ ⊗[ℚ] V) :
    complexForm L (ratComplexConj V x) (ratComplexConj V y) = star (complexForm L x y) := by
  induction x with
  | tmul _ _ =>
    induction y with | tmul _ _ => simp | add _ _ h₁ h₂ => simp only [map_add, star_add, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, star_add, h₁, h₂]

/-- Expansion of `complexForm L ψ ψ` in terms of `realForm L` on real and imaginary parts. -/
theorem complexForm_self_eq (L : IntegralLattice V) (ψ : ℂ ⊗[ℚ] V) :
    complexForm L ψ ψ =
      ((realForm L (ratRealPart V ψ) (ratRealPart V ψ) -
          realForm L (ratImagPart V ψ) (ratImagPart V ψ) : ℝ) : ℂ) +
        ((2 * realForm L (ratRealPart V ψ) (ratImagPart V ψ) : ℝ) : ℂ) * Complex.I := by
  have hwu : realForm L (ratImagPart V ψ) (ratRealPart V ψ) =
      realForm L (ratRealPart V ψ) (ratImagPart V ψ) := (isSymm_realForm L).eq _ _
  conv_lhs => rw [← realToComplex_ratRealPart_add_I_smul_ratImagPart V ψ]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    complexForm_realToComplex, hwu, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination (realForm L (ratImagPart V ψ) (ratImagPart V ψ) : ℂ) * Complex.I_mul_I

/-- Expansion of `complexForm L ψ (ratComplexConj V ψ)` in terms of `realForm L`. -/
theorem complexForm_self_ratComplexConj_eq (L : IntegralLattice V) (ψ : ℂ ⊗[ℚ] V) :
    complexForm L ψ (ratComplexConj V ψ) =
      ((realForm L (ratRealPart V ψ) (ratRealPart V ψ) +
          realForm L (ratImagPart V ψ) (ratImagPart V ψ) : ℝ) : ℂ) := by
  have hwu : realForm L (ratImagPart V ψ) (ratRealPart V ψ) =
      realForm L (ratRealPart V ψ) (ratImagPart V ψ) := (isSymm_realForm L).eq _ _
  rw [ratComplexConj_eq_realPart_sub_imagPart V ψ]
  conv_lhs => arg 1; arg 2; rw [← realToComplex_ratRealPart_add_I_smul_ratImagPart V ψ]
  simp only [map_add, map_sub, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    complexForm_realToComplex, hwu, Complex.ofReal_add]
  linear_combination -(realForm L (ratImagPart V ψ) (ratImagPart V ψ) : ℂ) * Complex.I_mul_I

/-- The Hermitian pairing `complexForm L ψ (ratComplexConj V ψ)` has zero imaginary part. -/
@[simp] theorem complexForm_self_ratComplexConj_im (L : IntegralLattice V) (ψ : ℂ ⊗[ℚ] V) :
    (complexForm L ψ (ratComplexConj V ψ)).im = 0 := by
  rw [complexForm_self_ratComplexConj_eq, Complex.ofReal_im]

/-- Real part of the Hermitian pairing `complexForm L ψ (ratComplexConj V ψ)`. -/
theorem complexForm_self_ratComplexConj_re (L : IntegralLattice V) (ψ : ℂ ⊗[ℚ] V) :
    (complexForm L ψ (ratComplexConj V ψ)).re =
      realForm L (ratRealPart V ψ) (ratRealPart V ψ) +
        realForm L (ratImagPart V ψ) (ratImagPart V ψ) := by
  rw [complexForm_self_ratComplexConj_eq, Complex.ofReal_re]

/-- For an isotropic vector `ψ`, `realForm L` assigns equal self-pairings to `Re ψ` and `Im ψ`. -/
theorem realForm_ratRealPart_eq_ratImagPart_of_isotropic {L : IntegralLattice V} {ψ : ℂ ⊗[ℚ] V}
    (hiso : complexForm L ψ ψ = 0) :
    realForm L (ratRealPart V ψ) (ratRealPart V ψ) =
      realForm L (ratImagPart V ψ) (ratImagPart V ψ) := by
  have hre := congrArg Complex.re (hiso.symm.trans (complexForm_self_eq L ψ))
  simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at hre
  linarith

/-- For an isotropic vector `ψ`, `Re ψ` and `Im ψ` are orthogonal under `realForm L`. -/
theorem realForm_ratRealPart_ratImagPart_of_isotropic {L : IntegralLattice V} {ψ : ℂ ⊗[ℚ] V}
    (hiso : complexForm L ψ ψ = 0) :
    realForm L (ratRealPart V ψ) (ratImagPart V ψ) = 0 := by
  have him := congrArg Complex.im (hiso.symm.trans (complexForm_self_eq L ψ))
  simp only [Complex.zero_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
  linarith

/-- For isotropic `ψ`, `(Re ψ)^2` equals `(1 / 2) Re ⟨ψ, conj ψ⟩`. -/
theorem realForm_ratRealPart_eq_half_of_isotropic {L : IntegralLattice V} {ψ : ℂ ⊗[ℚ] V}
    (hiso : complexForm L ψ ψ = 0) :
    realForm L (ratRealPart V ψ) (ratRealPart V ψ) =
      (complexForm L ψ (ratComplexConj V ψ)).re / 2 := by
  linarith [complexForm_self_ratComplexConj_re L ψ,
    realForm_ratRealPart_eq_ratImagPart_of_isotropic hiso]

/-- For isotropic `ψ`, `(Im ψ)^2` equals `(1 / 2) Re ⟨ψ, conj ψ⟩`. -/
theorem realForm_ratImagPart_eq_half_of_isotropic {L : IntegralLattice V} {ψ : ℂ ⊗[ℚ] V}
    (hiso : complexForm L ψ ψ = 0) :
    realForm L (ratImagPart V ψ) (ratImagPart V ψ) =
      (complexForm L ψ (ratComplexConj V ψ)).re / 2 := by
  rw [← realForm_ratRealPart_eq_ratImagPart_of_isotropic hiso,
    realForm_ratRealPart_eq_half_of_isotropic hiso]

private theorem realForm_comb_of_isotropic {L : IntegralLattice V} {ψ : ℂ ⊗[ℚ] V}
    (hiso : complexForm L ψ ψ = 0) (a b : ℝ) :
    realForm L (a • ratRealPart V ψ + b • ratImagPart V ψ)
      (a • ratRealPart V ψ + b • ratImagPart V ψ) =
      (a ^ 2 + b ^ 2) * ((complexForm L ψ (ratComplexConj V ψ)).re / 2) := by
  have huw := realForm_ratRealPart_ratImagPart_of_isotropic hiso
  have hwu : realForm L (ratImagPart V ψ) (ratRealPart V ψ) = 0 := (isSymm_realForm L).eq _ _ ▸ huw
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, huw, hwu,
    realForm_ratRealPart_eq_half_of_isotropic hiso, realForm_ratImagPart_eq_half_of_isotropic hiso,
    mul_zero, add_zero, zero_add]; ring

/-- Under the Hodge period relations, `ratRealPart V ψ` and `ratImagPart V ψ` are `ℝ`-linearly
independent. -/
theorem linearIndependent_ratRealPart_ratImagPart {L : IntegralLattice V} {ψ : ℂ ⊗[ℚ] V}
    (hiso : complexForm L ψ ψ = 0) (hpos : 0 < (complexForm L ψ (ratComplexConj V ψ)).re) :
    LinearIndependent ℝ ![ratRealPart V ψ, ratImagPart V ψ] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have hcomb : g 0 • ratRealPart V ψ + g 1 • ratImagPart V ψ = 0 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hg
  have hq : (g 0 ^ 2 + g 1 ^ 2) * ((complexForm L ψ (ratComplexConj V ψ)).re / 2) = 0 := by
    rw [← realForm_comb_of_isotropic hiso, hcomb, map_zero]
  have hsq : g 0 ^ 2 + g 1 ^ 2 = 0 := (mul_eq_zero.mp hq).resolve_right (by linarith)
  have hg0 : g 0 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
  have hg1 : g 1 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
  fin_cases i <;> assumption

/-- Under the Hodge period relations, `ratRealPart V ψ` and `ratImagPart V ψ` span a real
`2`-plane inside `ℝ ⊗[ℚ] V`. -/
theorem finrank_span_ratRealPart_ratImagPart {L : IntegralLattice V} {ψ : ℂ ⊗[ℚ] V}
    (hiso : complexForm L ψ ψ = 0) (hpos : 0 < (complexForm L ψ (ratComplexConj V ψ)).re) :
    Module.finrank ℝ (Submodule.span ℝ ({ratRealPart V ψ, ratImagPart V ψ} : Set (ℝ ⊗[ℚ] V))) =
      2 := by
  have hrange : Set.range ![ratRealPart V ψ, ratImagPart V ψ] =
      ({ratRealPart V ψ, ratImagPart V ψ} : Set (ℝ ⊗[ℚ] V)) := by
    ext x
    exact ⟨by rintro ⟨k, rfl⟩; fin_cases k <;> simp,
      by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩
  rw [← hrange, finrank_span_eq_card (linearIndependent_ratRealPart_ratImagPart hiso hpos),
    Fintype.card_fin]

/-- Under the Hodge period relations, `realForm L` is positive definite on `span ℝ {re ψ, im ψ}`. -/
theorem posDef_realForm_restrict_span_ratRealPart_ratImagPart {L : IntegralLattice V}
    {ψ : ℂ ⊗[ℚ] V} (hiso : complexForm L ψ ψ = 0)
    (hpos : 0 < (complexForm L ψ (ratComplexConj V ψ)).re) :
    ((realForm L).toQuadraticMap.restrict
      (Submodule.span ℝ ({ratRealPart V ψ, ratImagPart V ψ} : Set (ℝ ⊗[ℚ] V)))).PosDef := by
  rintro ⟨x, hx⟩ hx0; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
  rw [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
    realForm_comb_of_isotropic hiso]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h; push Not at h; exact hx0 (Subtype.ext (by simp [h.1, h.2]))
  refine mul_pos ?_ (by linarith)
  rcases hab with ha | hb
  · linarith [sq_pos_of_ne_zero ha, sq_nonneg b]
  · linarith [sq_nonneg a, sq_pos_of_ne_zero hb]

end LatticeForms

/-! ## Complex orthogonal sublattice, minimal primitive defining sublattice, and signature bounds -/

section MinimalSublattice

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- The real scalar extension `W.baseChange ℝ ≤ ℝ ⊗[ℚ] V` of a rational subspace `W ≤ V`. -/
@[expose] noncomputable def realSpan (W : Submodule ℚ V) : Submodule ℝ (ℝ ⊗[ℚ] V) :=
  W.baseChange ℝ

/-- Definitional expansion of `realSpan W`. -/
theorem realSpan_def (W : Submodule ℚ V) : realSpan W = W.baseChange ℝ := rfl

/-- `realSpan W` coincides with the `ℝ`-span of `realEmbed V '' W`. -/
theorem realSpan_eq_span (W : Submodule ℚ V) :
    realSpan W = Submodule.span ℝ (realEmbed V '' (W : Set V)) := by
  rw [realSpan_def, Submodule.baseChange_eq_span]; rfl

/-- Monotonicity of `realSpan` under inclusion of rational subspaces. -/
theorem realSpan_mono {W₁ W₂ : Submodule ℚ V} (h : W₁ ≤ W₂) : realSpan W₁ ≤ realSpan W₂ := by
  rw [realSpan_eq_span, realSpan_eq_span]; exact Submodule.span_mono (Set.image_mono h)

/-- Every `v ∈ W` maps into `realSpan W` under `realEmbed V`. -/
theorem realEmbed_mem_realSpan {W : Submodule ℚ V} {v : V} (hv : v ∈ W) :
    realEmbed V v ∈ realSpan W := by
  rw [realSpan_eq_span]; exact Submodule.subset_span ⟨v, hv, rfl⟩

/-- The real dimension of `realSpan W` equals the rational dimension of `W`. -/
@[simp] theorem finrank_realSpan (W : Submodule ℚ V) :
    Module.finrank ℝ (realSpan W) = Module.finrank ℚ W := by
  rw [realSpan_def, ← (Submodule.toBaseChange.toLinearEquiv ℝ W).finrank_eq,
    Module.finrank_baseChange]

/-- `ψ ∈ W.baseChange ℂ` iff both `ratRealPart V ψ` and `ratImagPart V ψ` lie in `realSpan W`. -/
theorem mem_baseChange_complex_iff_ratRealPart_and_ratImagPart (W : Submodule ℚ V)
    (ψ : ℂ ⊗[ℚ] V) :
    ψ ∈ W.baseChange ℂ ↔ ratRealPart V ψ ∈ realSpan W ∧ ratImagPart V ψ ∈ realSpan W := by
  constructor
  · -- Step 1: Forward direction by `Submodule.span_induction` on `W.baseChange ℂ`.
    intro hψ; rw [Submodule.baseChange_eq_span] at hψ
    induction hψ using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨v, hv, rfl⟩; exact ⟨by simpa using realEmbed_mem_realSpan hv, by simp⟩
    | zero => simp
    | add _ _ _ _ hx hy =>
      exact ⟨by rw [map_add]; exact add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
    | smul _ _ _ hx =>
      rw [ratRealPart_smul, ratImagPart_smul]
      exact ⟨sub_mem (Submodule.smul_mem _ _ hx.1) (Submodule.smul_mem _ _ hx.2),
        add_mem (Submodule.smul_mem _ _ hx.2) (Submodule.smul_mem _ _ hx.1)⟩
  · -- Step 2: Converse by transporting `realSpan W` along `realToComplex V` and recombining.
    rintro ⟨hre, him⟩
    have hmap : ∀ x ∈ realSpan W, realToComplex V x ∈ W.baseChange ℂ := by
      intro x hx; rw [realSpan_eq_span] at hx
      induction hx using Submodule.span_induction with
      | mem _ hy =>
        rcases hy with ⟨v, hv, rfl⟩
        rw [realToComplex_realEmbed, Submodule.baseChange_eq_span]
        exact Submodule.subset_span ⟨v, hv, rfl⟩
      | zero => simp
      | add _ _ _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul r _ _ hy =>
        rw [map_smul, ← algebraMap_smul ℂ r]; exact Submodule.smul_mem _ (algebraMap ℝ ℂ r) hy
    rw [← realToComplex_ratRealPart_add_I_smul_ratImagPart V ψ]
    exact add_mem (hmap _ hre) (Submodule.smul_mem _ Complex.I (hmap _ him))

/-- The complex orthogonal sublattice `{x : L | complexForm L (latticeToComplex L x) ψ = 0}`. -/
@[expose] noncomputable def complexOrthogonal (L : IntegralLattice V) (ψ : ℂ ⊗[ℚ] V) :
    Submodule ℤ L where
  carrier := {x : L | complexForm L (latticeToComplex L x) ψ = 0}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_add, LinearMap.add_apply] at hx hy ⊢; rw [hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, map_zsmul, LinearMap.smul_apply] at hx ⊢; rw [hx, smul_zero]

/-- Definitional carrier expansion of `complexOrthogonal L ψ`. -/
theorem complexOrthogonal_def (L : IntegralLattice V) (ψ : ℂ ⊗[ℚ] V) :
    (complexOrthogonal L ψ : Set L) = {x : L | complexForm L (latticeToComplex L x) ψ = 0} := rfl

/-- Membership characterization in `complexOrthogonal L ψ`. -/
@[simp, grind =] theorem mem_complexOrthogonal_iff (L : IntegralLattice V) (ψ : ℂ ⊗[ℚ] V)
    (x : L) :
    x ∈ complexOrthogonal L ψ ↔ complexForm L (latticeToComplex L x) ψ = 0 := Iff.rfl

/-- Real-part/imaginary-part orthogonality characterization of `complexOrthogonal L ψ`. -/
theorem mem_complexOrthogonal_iff_realForm (L : IntegralLattice V) (ψ : ℂ ⊗[ℚ] V) (x : L) :
    x ∈ complexOrthogonal L ψ ↔
      realForm L (latticeToReal L x) (ratRealPart V ψ) = 0 ∧
        realForm L (latticeToReal L x) (ratImagPart V ψ) = 0 := by
  rw [mem_complexOrthogonal_iff]
  have hval : complexForm L (latticeToComplex L x) ψ =
      ((realForm L (latticeToReal L x) (ratRealPart V ψ) : ℝ) : ℂ) +
        ((realForm L (latticeToReal L x) (ratImagPart V ψ) : ℝ) : ℂ) * Complex.I := by
    conv_lhs =>
      rw [← realToComplex_latticeToReal L x, ← realToComplex_ratRealPart_add_I_smul_ratImagPart V ψ]
    simp only [map_add, map_smul, smul_eq_mul, complexForm_realToComplex]; ring
  rw [hval, Complex.ext_iff]; simp

/-- Unconditionally, `complexOrthogonal L ψ` is primitive (`Submodule.IsSaturated`) in `L`. -/
@[simp] theorem isSaturated_complexOrthogonal (L : IntegralLattice V) (ψ : ℂ ⊗[ℚ] V) :
    (complexOrthogonal L ψ).IsSaturated := by
  rw [Submodule.isSaturated_iff_forall_ne_zero]; intro c hc x hcx
  rw [mem_complexOrthogonal_iff, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ,
    LinearMap.BilinForm.smul_left] at hcx
  exact (mul_eq_zero.mp hcx).resolve_left (Int.cast_ne_zero.mpr hc)

/-- Nonzero complex scaling preserves `complexOrthogonal L ψ`. -/
@[simp] theorem complexOrthogonal_smul (L : IntegralLattice V) {c : ℂ} (hc : c ≠ 0)
    (ψ : ℂ ⊗[ℚ] V) : complexOrthogonal L (c • ψ) = complexOrthogonal L ψ := by
  ext x; simp only [mem_complexOrthogonal_iff, map_smul, smul_eq_mul, mul_eq_zero, hc, false_or]

/-- Complex conjugation preserves `complexOrthogonal L ψ`. -/
@[simp] theorem complexOrthogonal_ratComplexConj (L : IntegralLattice V) (ψ : ℂ ⊗[ℚ] V) :
    complexOrthogonal L (ratComplexConj V ψ) = complexOrthogonal L ψ := by
  ext x; rw [mem_complexOrthogonal_iff, mem_complexOrthogonal_iff]
  nth_rw 1 [← ratComplexConj_latticeToComplex L x]; rw [complexForm_ratComplexConj, star_eq_zero]

/-- The complex span `span_ℂ(latticeToComplex L '' S) ≤ ℂ ⊗[ℚ] V` of a sublattice `S ≤ L`. -/
@[expose] noncomputable def complexSpan (L : IntegralLattice V) (S : Submodule ℤ L) :
    Submodule ℂ (ℂ ⊗[ℚ] V) := Submodule.span ℂ (latticeToComplex L '' (S : Set L))

/-- Definitional expansion of `complexSpan L S`. -/
theorem complexSpan_def (L : IntegralLattice V) (S : Submodule ℤ L) :
    complexSpan L S = Submodule.span ℂ (latticeToComplex L '' (S : Set L)) := rfl

/-- Identification of `complexSpan L S` with `(L.ambientSpan S).baseChange ℂ`. -/
theorem complexSpan_eq_baseChange_ambientSpan (L : IntegralLattice V) (S : Submodule ℤ L) :
    complexSpan L S = (L.ambientSpan S).baseChange ℂ := by
  rw [complexSpan_def, Submodule.baseChange_eq_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨x, hx, rfl⟩; exact Submodule.subset_span ⟨(x : V), L.coe_mem_ambientSpan hx, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩; rw [ambientSpan_def] at hv
    induction hv using Submodule.span_induction with
    | mem _ hy => rcases hy with ⟨x, hx, rfl⟩; exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add _ _ _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul q _ _ hy =>
      rw [map_smul, ← algebraMap_smul ℂ q]; exact Submodule.smul_mem _ (q : ℂ) hy

/-- The complex dimension of `complexSpan L S` equals the `ℤ`-rank of `S`. -/
@[simp] theorem finrank_complexSpan (L : IntegralLattice V) (S : Submodule ℤ L) :
    Module.finrank ℂ (complexSpan L S) = Module.finrank ℤ S := by
  rw [complexSpan_eq_baseChange_ambientSpan,
    ← (Submodule.toBaseChange.toLinearEquiv ℂ (L.ambientSpan S)).finrank_eq,
    Module.finrank_baseChange, L.finrank_ambientSpan_eq_finrank S]

/-- Passing from `S` to its saturation preserves `complexSpan L S`. -/
@[simp] theorem complexSpan_saturation (L : IntegralLattice V) (S : Submodule ℤ L) :
    complexSpan L S.saturation = complexSpan L S := by
  rw [complexSpan_eq_baseChange_ambientSpan, complexSpan_eq_baseChange_ambientSpan,
    L.ambientSpan_saturation S]

private theorem baseChange_form_orthogonal_eq_complexForm_orthogonal
    (L : IntegralLattice V) [L.IsNondegenerate] (W : Submodule ℚ V) :
    (L.form.orthogonal W).baseChange ℂ = (complexForm L).orthogonal (W.baseChange ℂ) := by
  have := L.finiteDimensional
  have hle : (L.form.orthogonal W).baseChange ℂ ≤ (complexForm L).orthogonal (W.baseChange ℂ) := by
    rw [Submodule.baseChange_eq_span, Submodule.span_le]; rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy; rw [Submodule.baseChange_eq_span] at hy
    induction hy using Submodule.span_induction with
    | mem _ hz =>
      rcases hz with ⟨w, hw, rfl⟩; simp [LinearMap.BilinForm.mem_orthogonal_iff.mp hv w hw]
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
    | smul _ _ _ hy' => rw [LinearMap.BilinForm.smul_left, hy', mul_zero]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hdim (U : Submodule ℚ V) : Module.finrank ℂ (U.baseChange ℂ) = Module.finrank ℚ U := by
    rw [← (Submodule.toBaseChange.toLinearEquiv ℂ U).finrank_eq, Module.finrank_baseChange]
  have hQ := L.form.finrank_add_finrank_orthogonal' W
  rw [L.form_nondegenerate.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero] at hQ
  have hC := (complexForm L).finrank_add_finrank_orthogonal' (W.baseChange ℂ)
  rw [(nondegenerate_complexForm L).ker_eq_bot, inf_bot_eq, finrank_bot, add_zero,
    Module.finrank_baseChange, hdim W] at hC
  rw [hdim]; omega

/-- **Orthogonal membership characterization for `complexSpan`**: in a nondegenerate lattice `L`,
`ψ ∈ complexSpan L S ↔ L.integralForm.orthogonal S ≤ complexOrthogonal L ψ`. -/
theorem mem_complexSpan_iff_orthogonal (L : IntegralLattice V) [L.IsNondegenerate]
    (S : Submodule ℤ L) (ψ : ℂ ⊗[ℚ] V) :
    ψ ∈ complexSpan L S ↔ L.integralForm.orthogonal S ≤ complexOrthogonal L ψ := by
  have := L.finiteDimensional
  have hdouble : complexSpan L S =
      (complexForm L).orthogonal (complexSpan L (L.integralForm.orthogonal S)) := by
    rw [complexSpan_eq_baseChange_ambientSpan, complexSpan_eq_baseChange_ambientSpan,
      L.ambientSpan_orthogonal_eq_form_orthogonal S,
      baseChange_form_orthogonal_eq_complexForm_orthogonal L (L.ambientSpan S),
      (complexForm L).orthogonal_orthogonal (nondegenerate_complexForm L)
        (isSymm_complexForm L).isRefl]
  rw [hdouble, LinearMap.BilinForm.mem_orthogonal_iff, complexSpan_def]
  refine ⟨fun hψ x hx ↦ hψ (latticeToComplex L x) (Submodule.subset_span ⟨x, hx, rfl⟩),
    fun hle y hy ↦ ?_⟩
  induction hy using Submodule.span_induction with
  | mem _ hz => rcases hz with ⟨x, hx, rfl⟩; exact (mem_complexOrthogonal_iff L ψ x).mp (hle hx)
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  | smul _ _ _ hy' => rw [LinearMap.BilinForm.smul_left, hy', mul_zero]

/-- The **minimal primitive defining sublattice** of `ψ : ℂ ⊗[ℚ] V` in `L`, defined as
`(complexOrthogonal L ψ)⊥` inside `L`. -/
@[expose] noncomputable def minimalSublattice (L : IntegralLattice V) (ψ : ℂ ⊗[ℚ] V) :
    Submodule ℤ L :=
  L.integralForm.orthogonal (complexOrthogonal L ψ)

/-- Definitional expansion of `minimalSublattice L ψ`. -/
theorem minimalSublattice_def (L : IntegralLattice V) (ψ : ℂ ⊗[ℚ] V) :
    minimalSublattice L ψ = L.integralForm.orthogonal (complexOrthogonal L ψ) := rfl

/-- `minimalSublattice L ψ` is always a primitive (saturated) sublattice of `L`. -/
@[simp] theorem isSaturated_minimalSublattice (L : IntegralLattice V) (ψ : ℂ ⊗[ℚ] V) :
    (minimalSublattice L ψ).IsSaturated := L.isSaturated_orthogonal (complexOrthogonal L ψ)

/-- Nonzero complex scaling preserves `minimalSublattice L ψ`. -/
@[simp] theorem minimalSublattice_smul (L : IntegralLattice V) {c : ℂ} (hc : c ≠ 0)
    (ψ : ℂ ⊗[ℚ] V) : minimalSublattice L (c • ψ) = minimalSublattice L ψ := by
  rw [minimalSublattice_def, complexOrthogonal_smul L hc ψ, ← minimalSublattice_def]

/-- Complex conjugation preserves `minimalSublattice L ψ`. -/
@[simp] theorem minimalSublattice_ratComplexConj (L : IntegralLattice V) (ψ : ℂ ⊗[ℚ] V) :
    minimalSublattice L (ratComplexConj V ψ) = minimalSublattice L ψ := by
  rw [minimalSublattice_def, complexOrthogonal_ratComplexConj L ψ, ← minimalSublattice_def]

/-- Under nondegeneracy, `(minimalSublattice L ψ)⊥ = complexOrthogonal L ψ`. -/
@[simp] theorem orthogonal_minimalSublattice_eq_complexOrthogonal (L : IntegralLattice V)
    [L.IsNondegenerate] (ψ : ℂ ⊗[ℚ] V) :
    L.integralForm.orthogonal (minimalSublattice L ψ) = complexOrthogonal L ψ := by
  rw [minimalSublattice_def, L.orthogonal_orthogonal_eq_saturation,
    Submodule.isSaturated_iff_saturation_eq_self.mp (isSaturated_complexOrthogonal L ψ)]

/-- Ranks of `minimalSublattice L ψ` and `complexOrthogonal L ψ` sum to `finrank ℤ L`. -/
theorem finrank_minimalSublattice_add_complexOrthogonal (L : IntegralLattice V) [L.IsNondegenerate]
    (ψ : ℂ ⊗[ℚ] V) :
    Module.finrank ℤ (minimalSublattice L ψ) + Module.finrank ℤ (complexOrthogonal L ψ) =
      Module.finrank ℤ L := by
  rw [add_comm, minimalSublattice_def]
  exact L.finrank_add_finrank_orthogonal (complexOrthogonal L ψ)

/-- **Universal property of `minimalSublattice`**: for every primitive `S ≤ L`,
`ψ ∈ complexSpan L S ↔ minimalSublattice L ψ ≤ S`. -/
theorem mem_complexSpan_iff_minimalSublattice_le (L : IntegralLattice V) [L.IsNondegenerate]
    (ψ : ℂ ⊗[ℚ] V) {S : Submodule ℤ L} (hS : S.IsSaturated) :
    ψ ∈ complexSpan L S ↔ minimalSublattice L ψ ≤ S := by
  rw [mem_complexSpan_iff_orthogonal]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [minimalSublattice_def, (L.orthogonal_orthogonal_eq_self_iff S).mpr hS] using
      L.integralForm.orthogonal_le h
  · simpa only [orthogonal_minimalSublattice_eq_complexOrthogonal] using
      L.integralForm.orthogonal_le h

/-- Every `ψ` lies in the complexification `(minimalSublattice L ψ)_ℂ`. -/
theorem mem_complexSpan_minimalSublattice (L : IntegralLattice V) [L.IsNondegenerate]
    (ψ : ℂ ⊗[ℚ] V) : ψ ∈ complexSpan L (minimalSublattice L ψ) :=
  (mem_complexSpan_iff_minimalSublattice_le L ψ (isSaturated_minimalSublattice L ψ)).mpr le_rfl

/-- For an arbitrary sublattice `S ≤ L`, `ψ ∈ complexSpan L S` holds iff
`minimalSublattice L ψ ≤ S.saturation`. -/
theorem mem_complexSpan_iff_minimalSublattice_le_saturation (L : IntegralLattice V)
    [L.IsNondegenerate] (ψ : ℂ ⊗[ℚ] V) (S : Submodule ℤ L) :
    ψ ∈ complexSpan L S ↔ minimalSublattice L ψ ≤ S.saturation := by
  rw [← complexSpan_saturation L S,
    mem_complexSpan_iff_minimalSublattice_le L ψ S.isSaturated_saturation]

/-- Base change from `ℚ` to `ℝ` preserves the positive index of inertia `sigPos`. -/
theorem sigPos_realForm (L : IntegralLattice V) :
    _root_.sigPos (realForm L).toQuadraticMap = L.sigPos := by
  classical
  have := L.finiteDimensional
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp L.isSymm)
  have hv_ortho : L.form.iIsOrtho v := LinearMap.BilinForm.iIsOrtho_def.mpr fun _ _ hij ↦ hv hij
  let w : Basis (Fin (Module.finrank ℚ V)) ℝ (ℝ ⊗[ℚ] V) := v.baseChange ℝ
  have hw_ortho : (realForm L).iIsOrtho w :=
    LinearMap.BilinForm.iIsOrtho_def.mpr fun _ _ hij ↦ by simp [w, hv hij]
  rw [sigPos,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares hv_ortho.equivalent_weightedSumSquares,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares hw_ortho.equivalent_weightedSumSquares,
    Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
    Set.toFinset_ofPred]
  congr 1; ext i; simp [w, Rat.cast_pos]

/-- **Rank lower bound**: under the Hodge period relations in a nondegenerate lattice `L`,
`2 ≤ Module.finrank ℤ (minimalSublattice L ψ)`. -/
theorem two_le_finrank_minimalSublattice (L : IntegralLattice V) [L.IsNondegenerate]
    {ψ : ℂ ⊗[ℚ] V} (hiso : complexForm L ψ ψ = 0)
    (hpos : 0 < (complexForm L ψ (ratComplexConj V ψ)).re) :
    2 ≤ Module.finrank ℤ (minimalSublattice L ψ) := by
  have := L.finiteDimensional
  obtain ⟨hre, him⟩ := (mem_baseChange_complex_iff_ratRealPart_and_ratImagPart _ ψ).mp
    (by rw [← complexSpan_eq_baseChange_ambientSpan]; exact mem_complexSpan_minimalSublattice L ψ)
  have hle : Submodule.span ℝ ({ratRealPart V ψ, ratImagPart V ψ} : Set (ℝ ⊗[ℚ] V)) ≤
      realSpan (L.ambientSpan (minimalSublattice L ψ)) :=
    Submodule.span_le.mpr (by rintro x (rfl | rfl) <;> assumption)
  calc 2 = Module.finrank ℝ
        (Submodule.span ℝ ({ratRealPart V ψ, ratImagPart V ψ} : Set (ℝ ⊗[ℚ] V))) :=
      (finrank_span_ratRealPart_ratImagPart hiso hpos).symm
    _ ≤ Module.finrank ℝ (realSpan (L.ambientSpan (minimalSublattice L ψ))) :=
      Submodule.finrank_mono hle
    _ = Module.finrank ℤ (minimalSublattice L ψ) := by
      rw [finrank_realSpan, L.finrank_ambientSpan_eq_finrank]

/-- **Signature bound**: under the Hodge period relations,
`(L.restrict (complexOrthogonal L ψ)).sigPos + 2 ≤ L.sigPos`. -/
theorem sigPos_restrict_complexOrthogonal_add_two_le (L : IntegralLattice V)
    {ψ : ℂ ⊗[ℚ] V} (hiso : complexForm L ψ ψ = 0)
    (hpos : 0 < (complexForm L ψ (ratComplexConj V ψ)).re) :
    (L.restrict (complexOrthogonal L ψ)).sigPos + 2 ≤ L.sigPos := by
  have := L.finiteDimensional
  -- Step 1: Extract a maximal positive-definite rational orthogonal basis `u` of `ψ⊥_L`.
  set S := complexOrthogonal L ψ
  obtain ⟨U₀, hU₀rank, hU₀pos⟩ :=
    QuadraticForm.exists_submodule_finrank_eq_sigPos_and_posDef (L.restrict S).form.toQuadraticMap
  have hsymm : LinearMap.IsSymm ((L.restrict S).form.restrict U₀) :=
    ⟨fun x y ↦ (L.restrict S).isSymm.eq x.1 y.1⟩
  obtain ⟨u, hu⟩ := LinearMap.BilinForm.exists_orthogonal_basis hsymm
  -- Step 2: Verify `realForm L` pairs `L.ambientSpan S` trivially with `Re ψ` and `Im ψ`.
  have hcross : ∀ x ∈ L.ambientSpan S,
      realForm L (realEmbed V x) (ratRealPart V ψ) = 0 ∧
        realForm L (realEmbed V x) (ratImagPart V ψ) = 0 := by
    intro x hx; rw [ambientSpan_def] at hx
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨s, hs, rfl⟩; exact (mem_complexOrthogonal_iff_realForm L ψ s).mp hs
    | zero => simp
    | add _ _ _ _ h₁ h₂ =>
      exact ⟨by rw [map_add, map_add, LinearMap.add_apply, h₁.1, h₂.1, add_zero],
        by rw [map_add, map_add, LinearMap.add_apply, h₁.2, h₂.2, add_zero]⟩
    | smul q _ _ hy =>
      exact ⟨by rw [map_smul, ← algebraMap_smul ℝ q, LinearMap.BilinForm.smul_left, hy.1, mul_zero],
        by rw [map_smul, ← algebraMap_smul ℝ q, LinearMap.BilinForm.smul_left, hy.2, mul_zero]⟩
  have hmemS (i : Fin (Module.finrank ℚ U₀)) : L.restrictMap S (u i).1 ∈ L.ambientSpan S := by
    rw [← L.range_restrictMap_eq_ambientSpan]; exact LinearMap.mem_range_self _ _
  -- Step 3: Adjoin `Re ψ` and `Im ψ` to obtain `sigPos(L|_S) + 2` positive orthogonal vectors.
  let w : Fin (Module.finrank ℚ U₀) ⊕ Fin 2 → ℝ ⊗[ℚ] V :=
    Sum.elim (fun i ↦ realEmbed V (L.restrictMap S (u i).1)) ![ratRealPart V ψ, ratImagPart V ψ]
  have hw_ortho : (realForm L).iIsOrtho w := by
    rw [LinearMap.BilinForm.iIsOrtho_def]; rintro (i | i) (j | j) hij
    · simp only [w, Sum.elim_inl, realForm_realEmbed, L.form_restrictMap S]
      rw [show (L.restrict S).form (u i).1 (u j).1 = 0 from hu (fun h ↦ hij (congrArg Sum.inl h)),
        Rat.cast_zero]
    · fin_cases j <;> [exact (hcross _ (hmemS i)).1; exact (hcross _ (hmemS i)).2]
    · rw [(isSymm_realForm L).eq]
      fin_cases i <;> [exact (hcross _ (hmemS j)).1; exact (hcross _ (hmemS j)).2]
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact realForm_ratRealPart_ratImagPart_of_isotropic hiso
      · exact (isSymm_realForm L).eq _ _ ▸ realForm_ratRealPart_ratImagPart_of_isotropic hiso
      · exact absurd rfl hij
  have hw_pos : ∀ k, 0 < realForm L (w k) (w k) := by
    rintro (i | j)
    · simp only [w, Sum.elim_inl, realForm_realEmbed, L.form_restrictMap S, Rat.cast_pos]
      exact hU₀pos (u i) (u.ne_zero i)
    · fin_cases j
      · simp only [w, Sum.elim_inr, Fin.zero_eta, Matrix.cons_val_zero,
          realForm_ratRealPart_eq_half_of_isotropic hiso]; linarith
      · simp only [w, Sum.elim_inr, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
          realForm_ratImagPart_eq_half_of_isotropic hiso]; linarith
  simpa only [Fintype.card_sum, Fintype.card_fin, hU₀rank, sigPos_realForm] using
    (realForm L).card_le_sigPos_toQuadraticMap_of_iIsOrtho hw_ortho hw_pos

private theorem ambientSpan_comap_eq_self (L : IntegralLattice V) (W : Submodule ℚ V) :
    L.ambientSpan ((W.restrictScalars ℤ).comap L.carrier.subtype) = W := by
  refine le_antisymm (by rw [ambientSpan_def, Submodule.span_le]; rintro _ ⟨_, hx, rfl⟩; exact hx)
    fun w hw ↦ ?_
  obtain ⟨c, hc, hcw⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ L.carrier
    Submodule.IsFullLattice.span_eq_top w
  have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  let x : L := ⟨c • w, hcw⟩
  have hx : x ∈ (W.restrictScalars ℤ).comap L.carrier.subtype := by
    change c • w ∈ W; rw [← Int.cast_smul_eq_zsmul ℚ]; exact W.smul_mem (c : ℚ) hw
  have hw_eq : (c : ℚ)⁻¹ • (x : V) = w := by
    change (c : ℚ)⁻¹ • (c • w) = w; rw [← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ hc0]
  exact hw_eq ▸ (L.ambientSpan _).smul_mem (c : ℚ)⁻¹ (L.coe_mem_ambientSpan hx)

private theorem isSaturated_comap_ratSubspace (L : IntegralLattice V) (W : Submodule ℚ V) :
    ((W.restrictScalars ℤ).comap L.carrier.subtype).IsSaturated := by
  rw [Submodule.isSaturated_iff_forall_ne_zero]; intro c hc x hcx
  change (x : V) ∈ W; change ((c • x : L) : V) ∈ W at hcx
  have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
  rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℚ] at hcx
  simpa only [inv_smul_smul₀ hc0] using W.smul_mem (c : ℚ)⁻¹ hcx

/-- **Rank-`2` rationality characterization**: under the Hodge period relations in a nondegenerate
lattice `L`, `Module.finrank ℤ (minimalSublattice L ψ) = 2` iff there exists a `2`-dimensional
rational subspace `W ≤ V` with `ratRealPart V ψ ∈ realSpan W ∧ ratImagPart V ψ ∈ realSpan W`. -/
theorem finrank_minimalSublattice_eq_two_iff_exists_realSpan (L : IntegralLattice V)
    [L.IsNondegenerate] {ψ : ℂ ⊗[ℚ] V} (hiso : complexForm L ψ ψ = 0)
    (hpos : 0 < (complexForm L ψ (ratComplexConj V ψ)).re) :
    Module.finrank ℤ (minimalSublattice L ψ) = 2 ↔
      ∃ W : Submodule ℚ V, Module.finrank ℚ W = 2 ∧
        ratRealPart V ψ ∈ realSpan W ∧ ratImagPart V ψ ∈ realSpan W := by
  have := L.finiteDimensional
  refine ⟨fun hrank ↦ ⟨L.ambientSpan (minimalSublattice L ψ),
      by rw [L.finrank_ambientSpan_eq_finrank, hrank],
      (mem_baseChange_complex_iff_ratRealPart_and_ratImagPart _ ψ).mp
        (by rw [← complexSpan_eq_baseChange_ambientSpan]
            exact mem_complexSpan_minimalSublattice L ψ)⟩, ?_⟩
  rintro ⟨W, hWrank, hre, him⟩
  set S : Submodule ℤ L := (W.restrictScalars ℤ).comap L.carrier.subtype
  have hSpan : L.ambientSpan S = W := ambientSpan_comap_eq_self L W
  have hψS : ψ ∈ complexSpan L S := by
    rw [complexSpan_eq_baseChange_ambientSpan, hSpan,
      mem_baseChange_complex_iff_ratRealPart_and_ratImagPart]; exact ⟨hre, him⟩
  have hle := (mem_complexSpan_iff_minimalSublattice_le L ψ
    (isSaturated_comap_ratSubspace L W)).mp hψS
  have hupper : Module.finrank ℤ (minimalSublattice L ψ) ≤ 2 :=
    (Submodule.finrank_mono hle).trans_eq
      (by rw [← L.finrank_ambientSpan_eq_finrank S, hSpan, hWrank])
  have hlower := two_le_finrank_minimalSublattice L hiso hpos
  omega

/-- Equivalent `2`-plane form of the rank-`2` rationality characterization:
`Module.finrank ℤ (minimalSublattice L ψ) = 2` iff `span ℝ {re ψ, im ψ} = realSpan W` for some
rational subspace `W ≤ V`. -/
theorem finrank_minimalSublattice_eq_two_iff_span_eq_realSpan (L : IntegralLattice V)
    [L.IsNondegenerate] {ψ : ℂ ⊗[ℚ] V} (hiso : complexForm L ψ ψ = 0)
    (hpos : 0 < (complexForm L ψ (ratComplexConj V ψ)).re) :
    Module.finrank ℤ (minimalSublattice L ψ) = 2 ↔
      ∃ W : Submodule ℚ V,
        Submodule.span ℝ ({ratRealPart V ψ, ratImagPart V ψ} : Set (ℝ ⊗[ℚ] V)) = realSpan W := by
  have := L.finiteDimensional
  rw [finrank_minimalSublattice_eq_two_iff_exists_realSpan L hiso hpos]
  refine ⟨fun ⟨W, hWrank, hre, him⟩ ↦ ⟨W, Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (by rintro x (rfl | rfl) <;> assumption))
      (by rw [finrank_span_ratRealPart_ratImagPart hiso hpos, finrank_realSpan, hWrank])⟩,
    fun ⟨W, hW⟩ ↦ ⟨W,
      by rw [← finrank_realSpan, ← hW, finrank_span_ratRealPart_ratImagPart hiso hpos],
      hW ▸ Submodule.subset_span (Set.mem_insert _ _),
      hW ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩⟩

end MinimalSublattice

/-! ## Constructive primitive isometric embedding of even binary lattices into `U ⊕ U` -/

section EvenBinaryEmbedding

open PaperLib.IntegralLattice

/-- Explicit `ℤ`-linear embedding of `evenBinaryLattice a b c` into
`AlgebraicGeometry.hyperbolicPlaneTwo` ($U^{\oplus 2}$), sending the standard basis vectors
$e_0, e_1$ to $v_1 = ((1, a), (0, b))$ and $v_2 = ((0, 0), (1, c))$. -/
@[expose] noncomputable def evenBinaryToHyperbolicTwo (a b c : ℤ) :
    evenBinaryLattice a b c →ₗ[ℤ] AlgebraicGeometry.hyperbolicPlaneTwo where
  toFun x :=
    ⟨(![(x : Fin 2 → ℚ) 0, (a : ℚ) * (x : Fin 2 → ℚ) 0],
      ![(x : Fin 2 → ℚ) 1, (b : ℚ) * (x : Fin 2 → ℚ) 0 + (c : ℚ) * (x : Fin 2 → ℚ) 1]), by
      change _ ∈ (hyperbolicPlane.orthogonalSum hyperbolicPlane).carrier
      rw [orthogonalSum_carrier, Submodule.mem_prod, mem_hyperbolicPlane_carrier_iff,
        mem_hyperbolicPlane_carrier_iff]
      obtain ⟨z₀, hz₀⟩ := (mem_evenBinaryLattice_carrier_iff a b c _).mp x.2 0
      obtain ⟨z₁, hz₁⟩ := (mem_evenBinaryLattice_carrier_iff a b c _).mp x.2 1
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
      · exact ⟨z₀, by simpa using hz₀⟩
      · exact ⟨a * z₀, by simp [← hz₀]⟩
      · exact ⟨z₁, by simpa using hz₁⟩
      · exact ⟨b * z₀ + c * z₁, by simp [← hz₀, ← hz₁]⟩⟩
  map_add' _ _ := by
    apply Subtype.ext; apply Prod.ext <;> ext i <;> fin_cases i <;>
      simp only [Fin.isValue, Submodule.coe_add, Pi.add_apply, Fin.zero_eta,
        Matrix.cons_val_zero, AddMemClass.mk_add_mk, Prod.mk_add_mk, Matrix.add_cons,
        Matrix.head_cons, Matrix.tail_cons, Matrix.empty_add_empty] <;> ring
  map_smul' _ _ := by
    apply Subtype.ext; apply Prod.ext <;> ext i <;> fin_cases i <;>
      simp only [Fin.isValue, SetLike.val_smul, Pi.smul_apply, zsmul_eq_mul, Fin.zero_eta,
        Matrix.cons_val_zero, eq_intCast, Int.cast_eq, SetLike.mk_smul_mk, Prod.smul_mk,
        Matrix.smul_cons, Matrix.smul_empty, smul_add] <;> ring

/-- Coordinate formula for `evenBinaryToHyperbolicTwo a b c x`. -/
@[simp, grind =] theorem evenBinaryToHyperbolicTwo_apply (a b c : ℤ)
    (x : evenBinaryLattice a b c) :
    (evenBinaryToHyperbolicTwo a b c x : (Fin 2 → ℚ) × (Fin 2 → ℚ)) =
      (![(x : Fin 2 → ℚ) 0, (a : ℚ) * (x : Fin 2 → ℚ) 0],
       ![(x : Fin 2 → ℚ) 1, (b : ℚ) * (x : Fin 2 → ℚ) 0 + (c : ℚ) * (x : Fin 2 → ℚ) 1]) := rfl

private noncomputable def hyperbolicTwoToEvenBinary (a b c : ℤ) :
    AlgebraicGeometry.hyperbolicPlaneTwo →ₗ[ℤ] evenBinaryLattice a b c where
  toFun p :=
    ⟨![(p : (Fin 2 → ℚ) × (Fin 2 → ℚ)).1 0, (p : (Fin 2 → ℚ) × (Fin 2 → ℚ)).2 0], by
      rw [mem_evenBinaryLattice_carrier_iff]
      have hp : (p : (Fin 2 → ℚ) × (Fin 2 → ℚ)) ∈
          (hyperbolicPlane.orthogonalSum hyperbolicPlane).carrier := p.2
      rw [orthogonalSum_carrier, Submodule.mem_prod, mem_hyperbolicPlane_carrier_iff,
        mem_hyperbolicPlane_carrier_iff] at hp
      intro i; fin_cases i <;> [exact hp.1 0; exact hp.2 0]⟩
  map_add' _ _ := by apply Subtype.ext; ext i; fin_cases i <;> simp
  map_smul' _ _ := by apply Subtype.ext; ext i; fin_cases i <;> simp

private theorem hyperbolicTwoToEvenBinary_leftInverse (a b c : ℤ) :
    Function.LeftInverse (hyperbolicTwoToEvenBinary a b c) (evenBinaryToHyperbolicTwo a b c) := by
  intro x; apply Subtype.ext; ext i; fin_cases i <;> simp [hyperbolicTwoToEvenBinary]

/-- `evenBinaryToHyperbolicTwo a b c` is injective for every `(a, b, c)`. -/
theorem evenBinaryToHyperbolicTwo_injective (a b c : ℤ) :
    Function.Injective (evenBinaryToHyperbolicTwo a b c) :=
  (hyperbolicTwoToEvenBinary_leftInverse a b c).injective

/-- `evenBinaryToHyperbolicTwo a b c` preserves the integral bilinear form identically. -/
@[simp, grind =] theorem integralForm_evenBinaryToHyperbolicTwo (a b c : ℤ)
    (x y : evenBinaryLattice a b c) :
    AlgebraicGeometry.hyperbolicPlaneTwo.integralForm
        (evenBinaryToHyperbolicTwo a b c x) (evenBinaryToHyperbolicTwo a b c y) =
      (evenBinaryLattice a b c).integralForm x y := by
  apply Int.cast_injective (α := ℚ)
  rw [AlgebraicGeometry.hyperbolicPlaneTwo.integralForm_cast,
    (evenBinaryLattice a b c).integralForm_cast]
  change (hyperbolicPlane.orthogonalSum hyperbolicPlane).form
      (evenBinaryToHyperbolicTwo a b c x : (Fin 2 → ℚ) × (Fin 2 → ℚ))
      (evenBinaryToHyperbolicTwo a b c y : (Fin 2 → ℚ) × (Fin 2 → ℚ)) =
    (evenBinaryLattice a b c).form (x : Fin 2 → ℚ) (y : Fin 2 → ℚ)
  rw [orthogonalSum_form, LinearMap.BilinForm.prod_apply, evenBinaryToHyperbolicTwo_apply,
    evenBinaryToHyperbolicTwo_apply, hyperbolicPlane_form_apply, hyperbolicPlane_form_apply,
    evenBinaryLattice_form_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- `evenBinaryToHyperbolicTwo a b c` preserves the integral quadratic norm identically. -/
@[simp, grind =] theorem integralNorm_evenBinaryToHyperbolicTwo (a b c : ℤ)
    (x : evenBinaryLattice a b c) :
    AlgebraicGeometry.hyperbolicPlaneTwo.integralNorm (evenBinaryToHyperbolicTwo a b c x) =
      (evenBinaryLattice a b c).integralNorm x := by
  rw [AlgebraicGeometry.hyperbolicPlaneTwo.integralNorm_apply,
    (evenBinaryLattice a b c).integralNorm_apply, integralForm_evenBinaryToHyperbolicTwo]

/-- The image of `evenBinaryToHyperbolicTwo a b c` is primitive (`Submodule.IsSaturated`) in
`AlgebraicGeometry.hyperbolicPlaneTwo`. -/
theorem isSaturated_range_evenBinaryToHyperbolicTwo (a b c : ℤ) :
    (LinearMap.range (evenBinaryToHyperbolicTwo a b c)).IsSaturated := by
  rw [Submodule.isSaturated_iff_forall_ne_zero]; intro d hd p ⟨x, hx⟩
  refine ⟨hyperbolicTwoToEvenBinary a b c p, ?_⟩
  have hret : d • hyperbolicTwoToEvenBinary a b c p = x := by
    rw [← map_zsmul, ← hx, hyperbolicTwoToEvenBinary_leftInverse a b c x]
  have hsub :
      d • (evenBinaryToHyperbolicTwo a b c (hyperbolicTwoToEvenBinary a b c p) - p) = 0 := by
    rw [smul_sub, ← map_zsmul, hret, hx, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hd)

end EvenBinaryEmbedding

/-! ## Concrete `[Nontrivial]` witnesses on `hyperbolicPlane` and `hyperbolicPlaneTwo` -/

section Witnesses

private theorem mem_span_hyperbolicPlaneBasis_zero_iff (x : hyperbolicPlane) :
    x ∈ (ℤ ∙ hyperbolicPlaneBasis 0 : Submodule ℤ hyperbolicPlane) ↔ (x : Fin 2 → ℚ) 1 = 0 := by
  refine ⟨fun hx ↦ by obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hx; simp, fun hx1 ↦ ?_⟩
  obtain ⟨z₀, hz₀⟩ := (mem_hyperbolicPlane_carrier_iff _).mp x.2 0
  refine Submodule.mem_span_singleton.mpr ⟨z₀, Subtype.ext ?_⟩
  ext i; fin_cases i <;> simp [hz₀, hx1]

/-- Witness 1 on `hyperbolicPlane`: `complexOrthogonal` of `e₀` equals `ℤ ∙ e₀`. -/
theorem complexOrthogonal_hyperbolicPlane_basis_zero :
    complexOrthogonal hyperbolicPlane
        (latticeToComplex hyperbolicPlane (hyperbolicPlaneBasis 0)) =
      ℤ ∙ hyperbolicPlaneBasis 0 := by
  ext x
  rw [mem_complexOrthogonal_iff, complexForm_latticeToComplex, Int.cast_eq_zero,
    ← Int.cast_eq_zero (α := ℚ), hyperbolicPlane.integralForm_cast, hyperbolicPlane_form_apply,
    coe_hyperbolicPlaneBasis, mem_span_hyperbolicPlaneBasis_zero_iff]; simp

/-- Witness 1 (continued): `minimalSublattice` of `e₀` equals `ℤ ∙ e₀`. -/
theorem minimalSublattice_hyperbolicPlane_basis_zero :
    minimalSublattice hyperbolicPlane
        (latticeToComplex hyperbolicPlane (hyperbolicPlaneBasis 0)) =
      ℤ ∙ hyperbolicPlaneBasis 0 := by
  rw [minimalSublattice_def, complexOrthogonal_hyperbolicPlane_basis_zero]
  ext x; rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_span_hyperbolicPlaneBasis_zero_iff]
  refine ⟨fun hx ↦ ?_, fun hx1 y hy ↦ ?_⟩
  · have hq := congrArg (Int.cast (R := ℚ))
      (hx (hyperbolicPlaneBasis 0) (Submodule.mem_span_singleton_self _))
    rw [hyperbolicPlane.integralForm_cast, hyperbolicPlane_form_apply, coe_hyperbolicPlaneBasis,
      Int.cast_zero] at hq
    simpa [Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] using hq
  · obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.mp hy
    apply Int.cast_injective (α := ℚ)
    rw [hyperbolicPlane.integralForm_cast, Int.cast_zero, hyperbolicPlane_form_apply]; simp [hx1]

/-- Witness 2 on `hyperbolicPlane`: for `ψ = 1 ⊗ₜ e₀ + I ⊗ₜ e₁`, `complexOrthogonal` is `⊥`. -/
theorem complexOrthogonal_hyperbolicPlane_irrational :
    complexOrthogonal hyperbolicPlane
        ((1 : ℂ) ⊗ₜ[ℚ] (hyperbolicPlaneBasis 0 : Fin 2 → ℚ) +
          Complex.I ⊗ₜ[ℚ] (hyperbolicPlaneBasis 1 : Fin 2 → ℚ)) = ⊥ := by
  ext x
  rw [mem_complexOrthogonal_iff, Submodule.mem_bot, latticeToComplex_apply, map_add,
    complexForm_tmul, complexForm_tmul, hyperbolicPlane_form_apply, hyperbolicPlane_form_apply,
    coe_hyperbolicPlaneBasis, coe_hyperbolicPlaneBasis]
  simp only [one_mul, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, mul_one, zero_add, add_zero]
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  have hx1 : (x : Fin 2 → ℚ) 1 = 0 := by
    exact_mod_cast (by simpa using congrArg Complex.re h : ((x : Fin 2 → ℚ) 1 : ℝ) = 0)
  have hx0 : (x : Fin 2 → ℚ) 0 = 0 := by
    exact_mod_cast (by simpa using congrArg Complex.im h : ((x : Fin 2 → ℚ) 0 : ℝ) = 0)
  apply Subtype.ext; ext i; fin_cases i <;> simp [hx0, hx1]

/-- Witness 2 (continued): for `ψ = 1 ⊗ₜ e₀ + I ⊗ₜ e₁`, `minimalSublattice` is `⊤`. -/
theorem minimalSublattice_hyperbolicPlane_irrational :
    minimalSublattice hyperbolicPlane
        ((1 : ℂ) ⊗ₜ[ℚ] (hyperbolicPlaneBasis 0 : Fin 2 → ℚ) +
          Complex.I ⊗ₜ[ℚ] (hyperbolicPlaneBasis 1 : Fin 2 → ℚ)) = ⊤ := by
  rw [minimalSublattice_def, complexOrthogonal_hyperbolicPlane_irrational]; ext x; simp

/-- Negative witness: since `hyperbolicPlane.sigPos = 1 < 2`, no vector satisfies the Hodge period
relations on `hyperbolicPlane`. -/
theorem not_exists_isotropic_pos_hyperbolicPlane :
    ¬ ∃ ψ : ℂ ⊗[ℚ] (Fin 2 → ℚ),
        complexForm hyperbolicPlane ψ ψ = 0 ∧
          0 < (complexForm hyperbolicPlane ψ (ratComplexConj (Fin 2 → ℚ) ψ)).re := by
  rintro ⟨ψ, hiso, hpos⟩
  have hsig := sigPos_restrict_complexOrthogonal_add_two_le hyperbolicPlane hiso hpos
  have h1 : hyperbolicPlane.sigPos = 1 := congrArg Prod.fst hyperbolicPlane_signature
  omega

/-- Positive witness on `AlgebraicGeometry.hyperbolicPlaneTwo` ($U^{\oplus 2}$):
`ψ = 1 ⊗ₜ ((1, 1), (0, 0)) + I ⊗ₜ ((0, 0), (1, 1))` satisfies the Hodge period relations with
rank-`2` minimal primitive defining sublattice. -/
theorem exists_isotropic_pos_hyperbolicPlaneTwo :
    ∃ ψ : ℂ ⊗[ℚ] ((Fin 2 → ℚ) × (Fin 2 → ℚ)),
      complexForm AlgebraicGeometry.hyperbolicPlaneTwo ψ ψ = 0 ∧
        0 < (complexForm AlgebraicGeometry.hyperbolicPlaneTwo ψ
          (ratComplexConj ((Fin 2 → ℚ) × (Fin 2 → ℚ)) ψ)).re ∧
        Module.finrank ℤ (minimalSublattice AlgebraicGeometry.hyperbolicPlaneTwo ψ) = 2 := by
  let v₁ : (Fin 2 → ℚ) × (Fin 2 → ℚ) := (![1, 1], ![0, 0])
  let v₂ : (Fin 2 → ℚ) × (Fin 2 → ℚ) := (![0, 0], ![1, 1])
  let ψ : ℂ ⊗[ℚ] ((Fin 2 → ℚ) × (Fin 2 → ℚ)) := (1 : ℂ) ⊗ₜ[ℚ] v₁ + Complex.I ⊗ₜ[ℚ] v₂
  have hform (p q : (Fin 2 → ℚ) × (Fin 2 → ℚ)) :
      AlgebraicGeometry.hyperbolicPlaneTwo.form p q =
        p.1 0 * q.1 1 + p.1 1 * q.1 0 + (p.2 0 * q.2 1 + p.2 1 * q.2 0) := by
    change (hyperbolicPlane.orthogonalSum hyperbolicPlane).form p q = _
    rw [orthogonalSum_form, LinearMap.BilinForm.prod_apply, hyperbolicPlane_form_apply,
      hyperbolicPlane_form_apply]
  have hre : ratRealPart _ ψ = realEmbed _ v₁ := by simp [ψ, realEmbed_apply]
  have him : ratImagPart _ ψ = realEmbed _ v₂ := by simp [ψ, realEmbed_apply]
  have hiso : complexForm AlgebraicGeometry.hyperbolicPlaneTwo ψ ψ = 0 := by
    rw [complexForm_self_eq, hre, him, realForm_realEmbed, realForm_realEmbed, realForm_realEmbed]
    norm_num [hform, v₁, v₂]
  have hpos : 0 < (complexForm AlgebraicGeometry.hyperbolicPlaneTwo ψ
      (ratComplexConj ((Fin 2 → ℚ) × (Fin 2 → ℚ)) ψ)).re := by
    rw [complexForm_self_ratComplexConj_re, hre, him, realForm_realEmbed, realForm_realEmbed]
    norm_num [hform, v₁, v₂]
  refine ⟨ψ, hiso, hpos, (finrank_minimalSublattice_eq_two_iff_exists_realSpan _ hiso hpos).mpr ?_⟩
  have hli : LinearIndependent ℚ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hcomb : g 0 • v₁ + g 1 • v₂ = 0 := by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hg
    fin_cases i
    · simpa [v₁, v₂] using congrFun (congrArg Prod.fst hcomb) 0
    · simpa [v₁, v₂] using congrFun (congrArg Prod.snd hcomb) 0
  refine ⟨Submodule.span ℚ (Set.range ![v₁, v₂]),
    by rw [finrank_span_eq_card hli, Fintype.card_fin], ?_, ?_⟩
  · rw [hre]; exact realEmbed_mem_realSpan (Submodule.subset_span ⟨0, rfl⟩)
  · rw [him]; exact realEmbed_mem_realSpan (Submodule.subset_span ⟨1, rfl⟩)

end Witnesses

end TauCeti.IntegralLattice

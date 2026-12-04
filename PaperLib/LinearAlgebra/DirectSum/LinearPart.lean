module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Algebra.Star.Basic
public import TauCeti.LinearAlgebra.Complex.LinearPart
public import TauCeti.LinearAlgebra.Complex.Module

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import TauCeti.Geometry.Symplectic.Complex.Complexification
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.Complex.Orientation
import TauCeti.LinearAlgebra.SesquilinearForm.Balance
import TauCeti.LinearAlgebra.Trace.RestrictScalars

/-!
# Wirtinger Operator Calculus, Scalar-Restriction Traces, and Conjugate-Linear Determinants

This module extends `TauCeti.LinearAlgebra.Complex.LinearPart` and
`TauCeti.LinearAlgebra.Complex.Module` with the projector algebra and `ℤ/2ℤ`-graded composition
calculus of real-linear Wirtinger operators, the bundled `ℂ`-linear Wirtinger equivalence on
complex vector spaces carrying compatible real scalar actions, and exact scalar-restriction trace
and real determinant formulas for complex-linear, conjugate-linear, and general real-linear
endomorphisms.

## Main declarations

- `PaperLib.LinearAlgebra.complexPartProdEquiv`, `PaperLib.LinearAlgebra.complexLinearPart_comp`,
  `PaperLib.LinearAlgebra.complexAntilinearPart_comp`: projector algebra, kernels/ranges,
  sign-reversal identities, direct-sum isomorphism, and graded composition calculus of Wirtinger
  operators.
- `PaperLib.LinearMap.toRealLinearMap`, `PaperLib.LinearMap.antilinearOfMapISmul`,
  `PaperLib.LinearMap.linearPartComplex`, `PaperLib.LinearMap.antilinearPartComplex`,
  `PaperLib.LinearMap.wirtingerEquiv`, `PaperLib.LinearMap.finrank_complex_conjLinearMap`,
  `PaperLib.LinearMap.finrank_real_conjLinearMap`: scalar restriction, conjugate-linear upgrade,
  Wirtinger equivalence, and conjugate-linear dimensions.
- `PaperLib.LinearMap.trace_restrictScalars_complex`,
  `PaperLib.LinearMap.trace_toRealLinearMap_eq_zero`,
  `PaperLib.LinearMap.trace_real_eq_two_mul_re_trace_linearPartComplex`,
  `PaperLib.LinearMap.det_toRealLinearMap_of_involutive`,
  `PaperLib.LinearMap.det_toRealLinearMap_of_sq_eq_neg`,
  `PaperLib.LinearMap.det_real_coe_complex_eq_normSq_mul_det_schur`,
  `PaperLib.LinearMap.im_det_schur_linearPartComplex_eq_zero`,
  `PaperLib.LinearMap.det_real_eq_normSq_mul_re_det_schur`: unconditional real traces and real
  determinants.

## References

- Daniel Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005
  (DOI: `10.1007/b137952`).
- Raymond O. Wells, *Differential Analysis on Complex Manifolds*, Springer, 2008
  (DOI: `10.1007/978-0-387-73892-5`).
- Nicolas Bourbaki, *Algebra. I. Chapters 1–3*, Springer, 1989 (ISBN: `3-540-64243-9`).
-/

public section

open scoped TensorProduct

namespace PaperLib

/-! ### Projector algebra, sign reversal, and graded composition of Wirtinger operators -/

namespace LinearAlgebra

section ProjectorAndGradedCalculus

open _root_.TauCeti

variable {V W U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup U] [Module ℝ U] {J : V →ₗ[ℝ] V} {J' : W →ₗ[ℝ] W} {J'' : U →ₗ[ℝ] U}

/-- Idempotence of the complex-linear part operator `complexLinearPart J J'`. -/
theorem complexLinearPart_complexLinearPart (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (F : V →ₗ[ℝ] W) :
    complexLinearPart J J' (complexLinearPart J J' F) = complexLinearPart J J' F :=
  (isComplexLinear_complexLinearPart hJ hJ' F).complexLinearPart_eq hJ'

/-- Idempotence of the complex-antilinear part operator `complexAntilinearPart J J'`. -/
theorem complexAntilinearPart_complexAntilinearPart (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (F : V →ₗ[ℝ] W) :
    complexAntilinearPart J J' (complexAntilinearPart J J' F) = complexAntilinearPart J J' F :=
  (isComplexAntilinear_complexAntilinearPart hJ hJ' F).complexAntilinearPart_eq hJ'

/-- Orthogonality: the complex-linear part of a complex-antilinear part vanishes. -/
theorem complexLinearPart_complexAntilinearPart_eq_zero (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (F : V →ₗ[ℝ] W) :
    complexLinearPart J J' (complexAntilinearPart J J' F) = 0 :=
  (isComplexAntilinear_complexAntilinearPart hJ hJ' F).complexLinearPart_eq_zero hJ'

/-- Orthogonality: the complex-antilinear part of a complex-linear part vanishes. -/
theorem complexAntilinearPart_complexLinearPart_eq_zero (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (F : V →ₗ[ℝ] W) :
    complexAntilinearPart J J' (complexLinearPart J J' F) = 0 :=
  (isComplexLinear_complexLinearPart hJ hJ' F).complexAntilinearPart_eq_zero hJ'

/-- Idempotence `Π¹⁰ ∘ₗ Π¹⁰ = Π¹⁰` of the bundled complex-linear part operator on `V →ₗ[ℝ] W`. -/
theorem complexLinearPartLinearMap_comp_self (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) :
    complexLinearPartLinearMap J J' ∘ₗ complexLinearPartLinearMap J J' =
      complexLinearPartLinearMap J J' := by
  ext F; simp [complexLinearPart_complexLinearPart hJ hJ']

/-- Idempotence `Π⁰¹ ∘ₗ Π⁰¹ = Π⁰¹` of the bundled antilinear-part operator on `V →ₗ[ℝ] W`. -/
theorem complexAntilinearPartLinearMap_comp_self (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) :
    complexAntilinearPartLinearMap J J' ∘ₗ complexAntilinearPartLinearMap J J' =
      complexAntilinearPartLinearMap J J' := by
  ext F; simp [complexAntilinearPart_complexAntilinearPart hJ hJ']

/-- Orthogonality `Π¹⁰ ∘ₗ Π⁰¹ = 0` of the bundled Wirtinger operators on `V →ₗ[ℝ] W`. -/
theorem complexLinearPartLinearMap_comp_complexAntilinearPartLinearMap
    (hJ : J ∘ₗ J = -LinearMap.id) (hJ' : J' ∘ₗ J' = -LinearMap.id) :
    complexLinearPartLinearMap J J' ∘ₗ complexAntilinearPartLinearMap J J' = 0 := by
  ext F; simp [complexLinearPart_complexAntilinearPart_eq_zero hJ hJ']

/-- Orthogonality `Π⁰¹ ∘ₗ Π¹⁰ = 0` of the bundled Wirtinger operators on `V →ₗ[ℝ] W`. -/
theorem complexAntilinearPartLinearMap_comp_complexLinearPartLinearMap
    (hJ : J ∘ₗ J = -LinearMap.id) (hJ' : J' ∘ₗ J' = -LinearMap.id) :
    complexAntilinearPartLinearMap J J' ∘ₗ complexLinearPartLinearMap J J' = 0 := by
  ext F; simp [complexAntilinearPart_complexLinearPart_eq_zero hJ hJ']

/-- The range of `complexLinearPartLinearMap J J'` is `complexLinearMaps J J'`. -/
theorem range_complexLinearPartLinearMap (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) :
    LinearMap.range (complexLinearPartLinearMap J J') = complexLinearMaps J J' := by
  ext F; rw [LinearMap.mem_range, mem_complexLinearMaps]
  exact ⟨fun ⟨G, hG⟩ ↦ hG ▸ by simpa using isComplexLinear_complexLinearPart hJ hJ' G,
    fun hF ↦ ⟨F, by simpa using hF.complexLinearPart_eq hJ'⟩⟩

/-- The kernel of `complexAntilinearPartLinearMap J J'` is `complexLinearMaps J J'`. -/
theorem ker_complexAntilinearPartLinearMap (hJ' : J' ∘ₗ J' = -LinearMap.id) :
    LinearMap.ker (complexAntilinearPartLinearMap J J') = complexLinearMaps J J' := by
  ext F; rw [LinearMap.mem_ker, mem_complexLinearMaps]
  simpa using (isComplexLinear_iff_complexAntilinearPart_eq_zero hJ' F).symm

/-- The range of `complexAntilinearPartLinearMap J J'` is `complexAntilinearMaps J J'`. -/
theorem range_complexAntilinearPartLinearMap (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) :
    LinearMap.range (complexAntilinearPartLinearMap J J') = complexAntilinearMaps J J' := by
  ext F; rw [LinearMap.mem_range, mem_complexAntilinearMaps]
  exact ⟨fun ⟨G, hG⟩ ↦ hG ▸ by simpa using isComplexAntilinear_complexAntilinearPart hJ hJ' G,
    fun hF ↦ ⟨F, by simpa using hF.complexAntilinearPart_eq hJ'⟩⟩

/-- The kernel of `complexLinearPartLinearMap J J'` is `complexAntilinearMaps J J'`. -/
theorem ker_complexLinearPartLinearMap (hJ' : J' ∘ₗ J' = -LinearMap.id) :
    LinearMap.ker (complexLinearPartLinearMap J J') = complexAntilinearMaps J J' := by
  ext F; rw [LinearMap.mem_ker, mem_complexAntilinearMaps]
  simpa using (isComplexAntilinear_iff_complexLinearPart_eq_zero hJ' F).symm

/-- Bundled `ℝ`-linear direct-sum isomorphism splitting `V →ₗ[ℝ] W` into its `(J, J')`-complex
linear and `(J, J')`-complex-antilinear parts, with inverse `(A, B) ↦ A + B`. -/
@[expose] noncomputable def complexPartProdEquiv (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) :
    (V →ₗ[ℝ] W) ≃ₗ[ℝ] complexLinearMaps J J' × complexAntilinearMaps J J' where
  toFun F :=
    (⟨complexLinearPart J J' F,
        mem_complexLinearMaps.mpr (isComplexLinear_complexLinearPart hJ hJ' F)⟩,
      ⟨complexAntilinearPart J J' F,
        mem_complexAntilinearMaps.mpr (isComplexAntilinear_complexAntilinearPart hJ hJ' F)⟩)
  map_add' F G := by ext <;> simp
  map_smul' c F := by ext <;> simp
  invFun p := p.1.1 + p.2.1
  left_inv F := complexLinearPart_add_complexAntilinearPart J J' F
  right_inv := fun ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ ↦ by
    have hA' : IsComplexLinear J J' A := mem_complexLinearMaps.mp hA
    have hB' : IsComplexAntilinear J J' B := mem_complexAntilinearMaps.mp hB
    apply Prod.ext <;> apply Subtype.ext
    · change complexLinearPart J J' (A + B) = A
      rw [complexLinearPart_add, hA'.complexLinearPart_eq hJ',
        hB'.complexLinearPart_eq_zero hJ', add_zero]
    · change complexAntilinearPart J J' (A + B) = B
      rw [complexAntilinearPart_add, hA'.complexAntilinearPart_eq_zero hJ',
        hB'.complexAntilinearPart_eq hJ', zero_add]

/-- Definitional expansion of `PaperLib.LinearAlgebra.complexPartProdEquiv`. -/
theorem complexPartProdEquiv_def (hJ : J ∘ₗ J = -LinearMap.id) (hJ' : J' ∘ₗ J' = -LinearMap.id)
    (F : V →ₗ[ℝ] W) : complexPartProdEquiv hJ hJ' F =
      (⟨complexLinearPart J J' F,
          mem_complexLinearMaps.mpr (isComplexLinear_complexLinearPart hJ hJ' F)⟩,
        ⟨complexAntilinearPart J J' F,
          mem_complexAntilinearMaps.mpr (isComplexAntilinear_complexAntilinearPart hJ hJ' F)⟩) := by
  rfl

/-- First projection of `PaperLib.LinearAlgebra.complexPartProdEquiv`. -/
@[simp, grind =] theorem complexPartProdEquiv_apply_fst (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (F : V →ₗ[ℝ] W) :
    ((complexPartProdEquiv hJ hJ' F).1 : V →ₗ[ℝ] W) = complexLinearPart J J' F := by rfl

/-- Second projection of `PaperLib.LinearAlgebra.complexPartProdEquiv`. -/
@[simp, grind =] theorem complexPartProdEquiv_apply_snd (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (F : V →ₗ[ℝ] W) :
    ((complexPartProdEquiv hJ hJ' F).2 : V →ₗ[ℝ] W) = complexAntilinearPart J J' F := by rfl

/-- Inverse action of `PaperLib.LinearAlgebra.complexPartProdEquiv`. -/
@[simp, grind =] theorem complexPartProdEquiv_symm_apply (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id)
    (p : complexLinearMaps J J' × complexAntilinearMaps J J') :
    (complexPartProdEquiv hJ hJ').symm p = (p.1 : V →ₗ[ℝ] W) + (p.2 : V →ₗ[ℝ] W) := by rfl

/-- Negating the source endomorphism sends `∂` to `∂̄` without requiring `J² = -1`. -/
theorem complexLinearPart_neg_left (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W) :
    complexLinearPart (-J) J' F = complexAntilinearPart J J' F := by ext v; simp [sub_neg_eq_add]

/-- Negating the source endomorphism sends `∂̄` to `∂` without requiring `J² = -1`. -/
theorem complexAntilinearPart_neg_left (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W) :
    complexAntilinearPart (-J) J' F = complexLinearPart J J' F := by ext v; simp [sub_eq_add_neg]

/-- Negating the target endomorphism sends `∂` to `∂̄` without requiring `(J')² = -1`. -/
theorem complexLinearPart_neg_right (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W) :
    complexLinearPart J (-J') F = complexAntilinearPart J J' F := by ext v; simp [sub_neg_eq_add]

/-- Negating the target endomorphism sends `∂̄` to `∂` without requiring `(J')² = -1`. -/
theorem complexAntilinearPart_neg_right (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W) :
    complexAntilinearPart J (-J') F = complexLinearPart J J' F := by ext v; simp [sub_eq_add_neg]

/-- Negating both source and target endomorphisms leaves `∂` unchanged. -/
theorem complexLinearPart_neg_neg (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W) :
    complexLinearPart (-J) (-J') F = complexLinearPart J J' F := by
  rw [complexLinearPart_neg_left, complexAntilinearPart_neg_right]

/-- Negating both source and target endomorphisms leaves `∂̄` unchanged. -/
theorem complexAntilinearPart_neg_neg (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) (F : V →ₗ[ℝ] W) :
    complexAntilinearPart (-J) (-J') F = complexAntilinearPart J J' F := by
  rw [complexAntilinearPart_neg_left, complexLinearPart_neg_right]

/-- Negating the source endomorphism exchanges `complexLinearMaps` and `complexAntilinearMaps`. -/
theorem complexLinearMaps_neg_left (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) :
    complexLinearMaps (-J) J' = (complexAntilinearMaps J J' : Submodule ℝ (V →ₗ[ℝ] W)) := by
  ext F; rw [mem_complexLinearMaps, mem_complexAntilinearMaps, isComplexLinear_iff,
    isComplexAntilinear_iff, LinearMap.comp_neg, neg_eq_iff_eq_neg]

/-- Negating the target endomorphism exchanges `complexLinearMaps` and `complexAntilinearMaps`. -/
theorem complexLinearMaps_neg_right (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) :
    complexLinearMaps J (-J') = (complexAntilinearMaps J J' : Submodule ℝ (V →ₗ[ℝ] W)) := by
  ext F; rw [mem_complexLinearMaps, mem_complexAntilinearMaps, isComplexLinear_iff,
    isComplexAntilinear_iff, LinearMap.neg_comp]

/-- Negating the source endomorphism turns `complexAntilinearMaps` into `complexLinearMaps`. -/
theorem complexAntilinearMaps_neg_left (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) :
    complexAntilinearMaps (-J) J' = (complexLinearMaps J J' : Submodule ℝ (V →ₗ[ℝ] W)) := by
  ext F; rw [mem_complexAntilinearMaps, mem_complexLinearMaps, isComplexAntilinear_iff,
    isComplexLinear_iff, LinearMap.comp_neg, neg_inj]

/-- Negating the target endomorphism turns `complexAntilinearMaps` into `complexLinearMaps`. -/
theorem complexAntilinearMaps_neg_right (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) :
    complexAntilinearMaps J (-J') = (complexLinearMaps J J' : Submodule ℝ (V →ₗ[ℝ] W)) := by
  ext F; rw [mem_complexAntilinearMaps, mem_complexLinearMaps, isComplexAntilinear_iff,
    isComplexLinear_iff, LinearMap.neg_comp, neg_neg]

private theorem comp_eq_even_add_odd (J : V →ₗ[ℝ] V) (J' : W →ₗ[ℝ] W) (J'' : U →ₗ[ℝ] U)
    (G : W →ₗ[ℝ] U) (F : V →ₗ[ℝ] W) : G ∘ₗ F =
      (complexLinearPart J' J'' G ∘ₗ complexLinearPart J J' F +
          complexAntilinearPart J' J'' G ∘ₗ complexAntilinearPart J J' F) +
        (complexLinearPart J' J'' G ∘ₗ complexAntilinearPart J J' F +
          complexAntilinearPart J' J'' G ∘ₗ complexLinearPart J J' F) := by
  conv_lhs => rw [← complexLinearPart_add_complexAntilinearPart J' J'' G,
    ← complexLinearPart_add_complexAntilinearPart J J' F]
  ext v; simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]; abel

private theorem isComplexLinear_add {A B : V →ₗ[ℝ] U}
    (hA : IsComplexLinear J J'' A) (hB : IsComplexLinear J J'' B) : IsComplexLinear J J'' (A + B) :=
  mem_complexLinearMaps.mp ((complexLinearMaps J J'').add_mem (mem_complexLinearMaps.mpr hA)
    (mem_complexLinearMaps.mpr hB))

private theorem isComplexAntilinear_add {A B : V →ₗ[ℝ] U} (hA : IsComplexAntilinear J J'' A)
    (hB : IsComplexAntilinear J J'' B) : IsComplexAntilinear J J'' (A + B) :=
  mem_complexAntilinearMaps.mp
    ((complexAntilinearMaps J J'').add_mem (mem_complexAntilinearMaps.mpr hA)
      (mem_complexAntilinearMaps.mpr hB))

/-- Graded composition law for the complex-linear part: `∂(G ∘ F) = ∂G ∘ ∂F + ∂̄G ∘ ∂̄F`. -/
theorem complexLinearPart_comp (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (hJ'' : J'' ∘ₗ J'' = -LinearMap.id)
    (G : W →ₗ[ℝ] U) (F : V →ₗ[ℝ] W) : complexLinearPart J J'' (G ∘ₗ F) =
      complexLinearPart J' J'' G ∘ₗ complexLinearPart J J' F +
        complexAntilinearPart J' J'' G ∘ₗ complexAntilinearPart J J' F :=
  (complexLinearPart_eq_and_complexAntilinearPart_eq_of_eq_add hJ''
    (isComplexLinear_add ((isComplexLinear_complexLinearPart hJ' hJ'' G).comp
        (isComplexLinear_complexLinearPart hJ hJ' F))
      ((isComplexAntilinear_complexAntilinearPart hJ' hJ'' G).comp
        (isComplexAntilinear_complexAntilinearPart hJ hJ' F)))
    (isComplexAntilinear_add
      ((isComplexLinear_complexLinearPart hJ' hJ'' G).comp_isComplexAntilinear
        (isComplexAntilinear_complexAntilinearPart hJ hJ' F))
      ((isComplexAntilinear_complexAntilinearPart hJ' hJ'' G).comp_isComplexLinear
        (isComplexLinear_complexLinearPart hJ hJ' F)))
    (comp_eq_even_add_odd J J' J'' G F)).1

/-- Graded composition law for the complex-antilinear part: `∂̄(G ∘ F) = ∂G ∘ ∂̄F + ∂̄G ∘ ∂F`. -/
theorem complexAntilinearPart_comp (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (hJ'' : J'' ∘ₗ J'' = -LinearMap.id)
    (G : W →ₗ[ℝ] U) (F : V →ₗ[ℝ] W) : complexAntilinearPart J J'' (G ∘ₗ F) =
      complexLinearPart J' J'' G ∘ₗ complexAntilinearPart J J' F +
        complexAntilinearPart J' J'' G ∘ₗ complexLinearPart J J' F :=
  (complexLinearPart_eq_and_complexAntilinearPart_eq_of_eq_add hJ''
    (isComplexLinear_add ((isComplexLinear_complexLinearPart hJ' hJ'' G).comp
        (isComplexLinear_complexLinearPart hJ hJ' F))
      ((isComplexAntilinear_complexAntilinearPart hJ' hJ'' G).comp
        (isComplexAntilinear_complexAntilinearPart hJ hJ' F)))
    (isComplexAntilinear_add
      ((isComplexLinear_complexLinearPart hJ' hJ'' G).comp_isComplexAntilinear
        (isComplexAntilinear_complexAntilinearPart hJ hJ' F))
      ((isComplexAntilinear_complexAntilinearPart hJ' hJ'' G).comp_isComplexLinear
        (isComplexLinear_complexLinearPart hJ hJ' F)))
    (comp_eq_even_add_odd J J' J'' G F)).2

/-- Post-composing `F` with a complex-linear map `G` commutes with `complexLinearPart`. -/
theorem IsComplexLinear.complexLinearPart_comp_left {G : W →ₗ[ℝ] U}
    (hG : IsComplexLinear J' J'' G) (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (hJ'' : J'' ∘ₗ J'' = -LinearMap.id) (F : V →ₗ[ℝ] W) :
    complexLinearPart J J'' (G ∘ₗ F) = G ∘ₗ complexLinearPart J J' F := by
  rw [complexLinearPart_comp hJ hJ' hJ'' G F, hG.complexLinearPart_eq hJ'',
    hG.complexAntilinearPart_eq_zero hJ'', LinearMap.zero_comp, add_zero]

/-- Post-composing `F` with a complex-linear map `G` commutes with `complexAntilinearPart`. -/
theorem IsComplexLinear.complexAntilinearPart_comp_left {G : W →ₗ[ℝ] U}
    (hG : IsComplexLinear J' J'' G) (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (hJ'' : J'' ∘ₗ J'' = -LinearMap.id) (F : V →ₗ[ℝ] W) :
    complexAntilinearPart J J'' (G ∘ₗ F) = G ∘ₗ complexAntilinearPart J J' F := by
  rw [complexAntilinearPart_comp hJ hJ' hJ'' G F, hG.complexLinearPart_eq hJ'',
    hG.complexAntilinearPart_eq_zero hJ'', LinearMap.zero_comp, add_zero]

/-- Pre-composing `G` with a complex-linear map `F` commutes with `complexLinearPart`. -/
theorem IsComplexLinear.complexLinearPart_comp_right {F : V →ₗ[ℝ] W}
    (hF : IsComplexLinear J J' F) (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (hJ'' : J'' ∘ₗ J'' = -LinearMap.id) (G : W →ₗ[ℝ] U) :
    complexLinearPart J J'' (G ∘ₗ F) = complexLinearPart J' J'' G ∘ₗ F := by
  rw [complexLinearPart_comp hJ hJ' hJ'' G F, hF.complexLinearPart_eq hJ',
    hF.complexAntilinearPart_eq_zero hJ', LinearMap.comp_zero, add_zero]

/-- Pre-composing `G` with a complex-linear map `F` commutes with `complexAntilinearPart`. -/
theorem IsComplexLinear.complexAntilinearPart_comp_right {F : V →ₗ[ℝ] W}
    (hF : IsComplexLinear J J' F) (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (hJ'' : J'' ∘ₗ J'' = -LinearMap.id) (G : W →ₗ[ℝ] U) :
    complexAntilinearPart J J'' (G ∘ₗ F) = complexAntilinearPart J' J'' G ∘ₗ F := by
  rw [complexAntilinearPart_comp hJ hJ' hJ'' G F, hF.complexLinearPart_eq hJ',
    hF.complexAntilinearPart_eq_zero hJ', LinearMap.comp_zero, zero_add]

/-- Post-composing `F` with a complex-antilinear map `G` swaps `∂` to `∂̄`. -/
theorem IsComplexAntilinear.complexLinearPart_comp_left {G : W →ₗ[ℝ] U}
    (hG : IsComplexAntilinear J' J'' G) (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (hJ'' : J'' ∘ₗ J'' = -LinearMap.id) (F : V →ₗ[ℝ] W) :
    complexLinearPart J J'' (G ∘ₗ F) = G ∘ₗ complexAntilinearPart J J' F := by
  rw [complexLinearPart_comp hJ hJ' hJ'' G F, hG.complexLinearPart_eq_zero hJ'',
    hG.complexAntilinearPart_eq hJ'', LinearMap.zero_comp, zero_add]

/-- Post-composing `F` with a complex-antilinear map `G` swaps `∂̄` to `∂`. -/
theorem IsComplexAntilinear.complexAntilinearPart_comp_left {G : W →ₗ[ℝ] U}
    (hG : IsComplexAntilinear J' J'' G) (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (hJ'' : J'' ∘ₗ J'' = -LinearMap.id) (F : V →ₗ[ℝ] W) :
    complexAntilinearPart J J'' (G ∘ₗ F) = G ∘ₗ complexLinearPart J J' F := by
  rw [complexAntilinearPart_comp hJ hJ' hJ'' G F, hG.complexLinearPart_eq_zero hJ'',
    hG.complexAntilinearPart_eq hJ'', LinearMap.zero_comp, zero_add]

/-- Pre-composing `G` with a complex-antilinear map `F` swaps `∂` to `∂̄`. -/
theorem IsComplexAntilinear.complexLinearPart_comp_right {F : V →ₗ[ℝ] W}
    (hF : IsComplexAntilinear J J' F) (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (hJ'' : J'' ∘ₗ J'' = -LinearMap.id) (G : W →ₗ[ℝ] U) :
    complexLinearPart J J'' (G ∘ₗ F) = complexAntilinearPart J' J'' G ∘ₗ F := by
  rw [complexLinearPart_comp hJ hJ' hJ'' G F, hF.complexLinearPart_eq_zero hJ',
    hF.complexAntilinearPart_eq hJ', LinearMap.comp_zero, zero_add]

/-- Pre-composing `G` with a complex-antilinear map `F` swaps `∂̄` to `∂`. -/
theorem IsComplexAntilinear.complexAntilinearPart_comp_right {F : V →ₗ[ℝ] W}
    (hF : IsComplexAntilinear J J' F) (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (hJ'' : J'' ∘ₗ J'' = -LinearMap.id) (G : W →ₗ[ℝ] U) :
    complexAntilinearPart J J'' (G ∘ₗ F) = complexLinearPart J' J'' G ∘ₗ F := by
  rw [complexAntilinearPart_comp hJ hJ' hJ'' G F, hF.complexLinearPart_eq_zero hJ',
    hF.complexAntilinearPart_eq hJ', LinearMap.comp_zero, add_zero]

end ProjectorAndGradedCalculus

end LinearAlgebra

/-! ### Bundled Wirtinger equivalence, scalar-restriction traces, and real determinants -/

namespace LinearMap

section BundledWirtinger

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  [AddCommGroup F] [Module ℝ F] [Module ℂ F] [IsScalarTower ℝ ℂ F]

/-- The underlying `ℝ`-linear map of a conjugate-linear map `g : E →ₛₗ[starRingEnd ℂ] F` between
`ℂ`-vector spaces carrying compatible `ℝ`-scalar actions. -/
@[expose] def toRealLinearMap (g : E →ₛₗ[starRingEnd ℂ] F) : E →ₗ[ℝ] F where
  toFun := g
  map_add' := g.map_add
  map_smul' r v := by
    rw [RingHom.id_apply, ← algebraMap_smul ℂ r v, map_smulₛₗ, ← algebraMap_smul ℂ r (g v),
      Complex.coe_algebraMap, Complex.conj_ofReal]

/-- The underlying function of `toRealLinearMap g` is `g`. -/
theorem toRealLinearMap_def (g : E →ₛₗ[starRingEnd ℂ] F) :
    (toRealLinearMap g : E → F) = g := by rfl

/-- Pointwise evaluation formula for `PaperLib.LinearMap.toRealLinearMap`. -/
@[simp, grind =]
theorem toRealLinearMap_apply (g : E →ₛₗ[starRingEnd ℂ] F) (v : E) :
    toRealLinearMap g v = g v := by rfl

/-- A scalar-restricted conjugate-linear map anti-intertwines multiplication by `Complex.I`. -/
theorem toRealLinearMap_map_I_smul (g : E →ₛₗ[starRingEnd ℂ] F) (v : E) :
    toRealLinearMap g (Complex.I • v) = -(Complex.I • toRealLinearMap g v) := by
  simp [map_smulₛₗ, Complex.conj_I]

/-- Scalar restriction `toRealLinearMap` is injective. -/
theorem toRealLinearMap_injective :
    Function.Injective (toRealLinearMap : (E →ₛₗ[starRingEnd ℂ] F) → E →ₗ[ℝ] F) :=
  fun _ _ h ↦ _root_.LinearMap.ext fun v ↦ _root_.LinearMap.congr_fun h v

/-- Scalar restriction sends `0` to `0`. -/
@[simp, grind =]
theorem toRealLinearMap_zero : toRealLinearMap (0 : E →ₛₗ[starRingEnd ℂ] F) = 0 := by ext v; simp

/-- Scalar restriction `toRealLinearMap` preserves addition. -/
@[simp, grind =] theorem toRealLinearMap_add (g₁ g₂ : E →ₛₗ[starRingEnd ℂ] F) :
    toRealLinearMap (g₁ + g₂) = toRealLinearMap g₁ + toRealLinearMap g₂ := by ext v; simp

/-- Scalar restriction `toRealLinearMap` preserves negation. -/
@[simp, grind =] theorem toRealLinearMap_neg (g : E →ₛₗ[starRingEnd ℂ] F) :
    toRealLinearMap (-g) = -toRealLinearMap g := by ext v; simp

/-- Scalar restriction `toRealLinearMap` preserves subtraction. -/
@[simp, grind =] theorem toRealLinearMap_sub (g₁ g₂ : E →ₛₗ[starRingEnd ℂ] F) :
    toRealLinearMap (g₁ - g₂) = toRealLinearMap g₁ - toRealLinearMap g₂ := by ext v; simp

/-- Scalar restriction `toRealLinearMap` commutes with `ℂ`-scalar multiplication on the target. -/
@[simp, grind =] theorem toRealLinearMap_smul_complex (c : ℂ) (g : E →ₛₗ[starRingEnd ℂ] F) :
    toRealLinearMap (c • g) = c • toRealLinearMap g := by ext v; simp

/-- Scalar restriction `toRealLinearMap` commutes with `ℝ`-scalar multiplication on the target. -/
@[simp, grind =] theorem toRealLinearMap_smul_real (r : ℝ) (g : E →ₛₗ[starRingEnd ℂ] F) :
    toRealLinearMap (r • g) = r • toRealLinearMap g := by ext v; simp

/-- Compatibility between `PaperLib.LinearMap.toRealLinearMap` and
`LinearEquiv.restrictScalarsₛₗ`. -/
theorem coe_toRealLinearEquiv_eq_toRealLinearMap (e : E ≃ₛₗ[starRingEnd ℂ] F) :
    (e.restrictScalarsₛₗ ℝ : E →ₗ[ℝ] F) = toRealLinearMap e.toLinearMap := by ext v; simp

/-- Upgrade an `ℝ`-linear map `u : E →ₗ[ℝ] F` anti-intertwining multiplication by `Complex.I`
(`u (I • v) = -(I • u v)`) to a conjugate-linear map `E →ₛₗ[starRingEnd ℂ] F`. -/
@[expose] def antilinearOfMapISmul (u : E →ₗ[ℝ] F)
    (h : ∀ v, u (Complex.I • v) = -(Complex.I • u v)) :
    E →ₛₗ[starRingEnd ℂ] F where
  toFun := u
  map_add' := u.map_add
  map_smul' c v := by
    rw [← Complex.re_smul_add_im_smul c v, ← Complex.re_smul_add_im_smul (starRingEnd ℂ c) (u v),
      map_add, map_smul, map_smul, h v, smul_neg, Complex.conj_re, Complex.conj_im, neg_smul]

/-- Underlying function of `PaperLib.LinearMap.antilinearOfMapISmul`. -/
theorem antilinearOfMapISmul_def (u : E →ₗ[ℝ] F)
    (h : ∀ v, u (Complex.I • v) = -(Complex.I • u v)) :
    (antilinearOfMapISmul u h : E → F) = u := by rfl

/-- Pointwise evaluation formula for `PaperLib.LinearMap.antilinearOfMapISmul`. -/
@[simp, grind =] theorem antilinearOfMapISmul_apply (u : E →ₗ[ℝ] F)
    (h : ∀ v, u (Complex.I • v) = -(Complex.I • u v)) (v : E) :
    antilinearOfMapISmul u h v = u v := by rfl

/-- Restricting scalars of `antilinearOfMapISmul u h` back to `ℝ` recovers `u`. -/
@[simp, grind =] theorem toRealLinearMap_antilinearOfMapISmul (u : E →ₗ[ℝ] F)
    (h : ∀ v, u (Complex.I • v) = -(Complex.I • u v)) :
    toRealLinearMap (antilinearOfMapISmul u h) = u := by ext v; simp

/-- Upgrading `toRealLinearMap g` back to a conjugate-linear map recovers `g`. -/
@[simp, grind =] theorem antilinearOfMapISmul_toRealLinearMap (g : E →ₛₗ[starRingEnd ℂ] F) :
    antilinearOfMapISmul (toRealLinearMap g) (toRealLinearMap_map_I_smul g) = g := by ext v; simp

/-- Bundled complex-linear Wirtinger part `T_{\mathbb{C}}^{1,0} : E →ₗ[ℂ] F` of an `ℝ`-linear map
`T : E →ₗ[ℝ] F`, defined pointwise by `v ↦ (1/2) • (T v - I • T (I • v))`. -/
@[expose] noncomputable def linearPartComplex (T : E →ₗ[ℝ] F) : E →ₗ[ℂ] F :=
  (_root_.TauCeti.complexLinearPart (DistribSMul.toLinearMap ℝ E Complex.I)
    (DistribSMul.toLinearMap ℝ F Complex.I) T).complexOfMapISmul fun v ↦
    (_root_.TauCeti.isComplexLinear_complexLinearPart Complex.toLinearMap_I_comp_toLinearMap_I
      Complex.toLinearMap_I_comp_toLinearMap_I T).apply v

/-- Underlying function of `PaperLib.LinearMap.linearPartComplex`. -/
theorem linearPartComplex_def (T : E →ₗ[ℝ] F) : (linearPartComplex T : E → F) =
    _root_.TauCeti.complexLinearPart (DistribSMul.toLinearMap ℝ E Complex.I)
      (DistribSMul.toLinearMap ℝ F Complex.I) T :=
  _root_.LinearMap.coe_complexOfMapISmul _ _

/-- Pointwise evaluation formula for `PaperLib.LinearMap.linearPartComplex`. -/
@[simp, grind =] theorem linearPartComplex_apply (T : E →ₗ[ℝ] F) (v : E) :
    linearPartComplex T v = (2⁻¹ : ℝ) • (T v - Complex.I • T (Complex.I • v)) := by
  simpa using congrFun (linearPartComplex_def T) v

/-- Bridge from `PaperLib.LinearMap.linearPartComplex` to `TauCeti.complexLinearPart`. -/
theorem restrictScalars_linearPartComplex (T : E →ₗ[ℝ] F) :
    (linearPartComplex T).restrictScalars ℝ =
      _root_.TauCeti.complexLinearPart (DistribSMul.toLinearMap ℝ E Complex.I)
        (DistribSMul.toLinearMap ℝ F Complex.I) T :=
  _root_.LinearMap.restrictScalars_complexOfMapISmul _ _

/-- Bundled conjugate-linear Wirtinger part `T_{\mathbb{C}}^{0,1} : E →ₛₗ[starRingEnd ℂ] F` of an
`ℝ`-linear map `T : E →ₗ[ℝ] F`, defined pointwise by `v ↦ (1/2) • (T v + I • T (I • v))`. -/
@[expose] noncomputable def antilinearPartComplex (T : E →ₗ[ℝ] F) : E →ₛₗ[starRingEnd ℂ] F :=
  antilinearOfMapISmul
    (_root_.TauCeti.complexAntilinearPart (DistribSMul.toLinearMap ℝ E Complex.I)
      (DistribSMul.toLinearMap ℝ F Complex.I) T)
    fun v ↦
      (_root_.TauCeti.isComplexAntilinear_complexAntilinearPart
        Complex.toLinearMap_I_comp_toLinearMap_I
        Complex.toLinearMap_I_comp_toLinearMap_I T).apply v

/-- Underlying function of `PaperLib.LinearMap.antilinearPartComplex`. -/
theorem antilinearPartComplex_def (T : E →ₗ[ℝ] F) : (antilinearPartComplex T : E → F) =
    _root_.TauCeti.complexAntilinearPart (DistribSMul.toLinearMap ℝ E Complex.I)
      (DistribSMul.toLinearMap ℝ F Complex.I) T := by rfl

/-- Pointwise evaluation formula for `PaperLib.LinearMap.antilinearPartComplex`. -/
@[simp, grind =] theorem antilinearPartComplex_apply (T : E →ₗ[ℝ] F) (v : E) :
    antilinearPartComplex T v = (2⁻¹ : ℝ) • (T v + Complex.I • T (Complex.I • v)) := by
  simpa using congrFun (antilinearPartComplex_def T) v

/-- Bridge from `PaperLib.LinearMap.antilinearPartComplex` to `TauCeti.complexAntilinearPart`. -/
theorem toRealLinearMap_antilinearPartComplex (T : E →ₗ[ℝ] F) :
    toRealLinearMap (antilinearPartComplex T) =
      _root_.TauCeti.complexAntilinearPart (DistribSMul.toLinearMap ℝ E Complex.I)
        (DistribSMul.toLinearMap ℝ F Complex.I) T :=
  toRealLinearMap_antilinearOfMapISmul _ _

/-- Pointwise Wirtinger decomposition
`linearPartComplex T v + antilinearPartComplex T v = T v`. -/
@[grind =] theorem linearPartComplex_add_antilinearPartComplex_apply (T : E →ₗ[ℝ] F) (v : E) :
    linearPartComplex T v + antilinearPartComplex T v = T v := by
  simp only [linearPartComplex_apply, antilinearPartComplex_apply, ← smul_add,
    sub_add_add_cancel, ← two_smul ℝ (T v), smul_smul]
  norm_num

/-- Bundled `ℝ`-linear Wirtinger decomposition of `T : E →ₗ[ℝ] F`. -/
theorem restrictScalars_linearPartComplex_add_toRealLinearMap_antilinearPartComplex
    (T : E →ₗ[ℝ] F) :
    (linearPartComplex T).restrictScalars ℝ + toRealLinearMap (antilinearPartComplex T) = T :=
  _root_.LinearMap.ext (linearPartComplex_add_antilinearPartComplex_apply T)

/-- The complex-linear Wirtinger part of a `ℂ`-linear map is itself. -/
@[simp, grind =] theorem linearPartComplex_restrictScalars (f : E →ₗ[ℂ] F) :
    linearPartComplex (f.restrictScalars ℝ) = f := by
  ext v; simp only [linearPartComplex_apply, _root_.LinearMap.restrictScalars_apply, map_smul,
    smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]; module

/-- The conjugate-linear Wirtinger part of a `ℂ`-linear map vanishes. -/
@[simp, grind =] theorem antilinearPartComplex_restrictScalars (f : E →ₗ[ℂ] F) :
    antilinearPartComplex (f.restrictScalars ℝ) = 0 := by
  ext v; simp only [antilinearPartComplex_apply, _root_.LinearMap.restrictScalars_apply,
    _root_.LinearMap.zero_apply, map_smul, smul_smul, Complex.I_mul_I, neg_one_smul,
    add_neg_cancel, smul_zero]

/-- The complex-linear Wirtinger part of a conjugate-linear map vanishes. -/
@[simp, grind =] theorem linearPartComplex_toRealLinearMap (g : E →ₛₗ[starRingEnd ℂ] F) :
    linearPartComplex (toRealLinearMap g) = 0 := by
  ext v; simp only [linearPartComplex_apply, toRealLinearMap_apply, _root_.LinearMap.zero_apply,
    map_smulₛₗ, Complex.conj_I, neg_smul, smul_neg, smul_smul, Complex.I_mul_I, neg_neg, one_smul,
    sub_self, smul_zero]

/-- The conjugate-linear Wirtinger part of a conjugate-linear map is itself. -/
@[simp, grind =] theorem antilinearPartComplex_toRealLinearMap (g : E →ₛₗ[starRingEnd ℂ] F) :
    antilinearPartComplex (toRealLinearMap g) = g := by
  ext v; simp only [antilinearPartComplex_apply, toRealLinearMap_apply, map_smulₛₗ, Complex.conj_I,
    neg_smul, smul_neg, smul_smul, Complex.I_mul_I, neg_neg, one_smul]; module

/-- The complex-linear Wirtinger part of `0` is `0`. -/
@[simp, grind =]
theorem linearPartComplex_zero : linearPartComplex (0 : E →ₗ[ℝ] F) = 0 := by ext v; simp

/-- The conjugate-linear Wirtinger part of `0` is `0`. -/
@[simp, grind =]
theorem antilinearPartComplex_zero : antilinearPartComplex (0 : E →ₗ[ℝ] F) = 0 := by ext v; simp

/-- `PaperLib.LinearMap.linearPartComplex` is additive. -/
@[simp, grind =] theorem linearPartComplex_add (T S : E →ₗ[ℝ] F) :
    linearPartComplex (T + S) = linearPartComplex T + linearPartComplex S := by
  ext v; simp only [linearPartComplex_apply, _root_.LinearMap.add_apply]; module

/-- `PaperLib.LinearMap.antilinearPartComplex` is additive. -/
@[simp, grind =] theorem antilinearPartComplex_add (T S : E →ₗ[ℝ] F) :
    antilinearPartComplex (T + S) = antilinearPartComplex T + antilinearPartComplex S := by
  ext v; simp only [antilinearPartComplex_apply, _root_.LinearMap.add_apply]; module

/-- `PaperLib.LinearMap.linearPartComplex` commutes with `ℂ`-scalar multiplication on the
target. -/
@[simp, grind =] theorem linearPartComplex_smul_complex (c : ℂ) (T : E →ₗ[ℝ] F) :
    linearPartComplex (c • T) = c • linearPartComplex T := by
  ext v; simp only [linearPartComplex_apply, _root_.LinearMap.smul_apply]
  rw [smul_comm Complex.I c, ← smul_sub, smul_comm (2⁻¹ : ℝ) c]

/-- `PaperLib.LinearMap.antilinearPartComplex` commutes with `ℂ`-scalar multiplication on the
target. -/
@[simp, grind =] theorem antilinearPartComplex_smul_complex (c : ℂ) (T : E →ₗ[ℝ] F) :
    antilinearPartComplex (c • T) = c • antilinearPartComplex T := by
  ext v; simp only [antilinearPartComplex_apply, _root_.LinearMap.smul_apply]
  rw [smul_comm Complex.I c, ← smul_add, smul_comm (2⁻¹ : ℝ) c]

/-- Bundled `ℂ`-linear Wirtinger equivalence
`𝒲_{E, F} : (E →ₗ[ℝ] F) ≃ₗ[ℂ] (E →ₗ[ℂ] F) × (E →ₛₗ[starRingEnd ℂ] F)` sending
`T ↦ (linearPartComplex T, antilinearPartComplex T)` with inverse
`(f, g) ↦ f.restrictScalars ℝ + toRealLinearMap g`. -/
@[expose] noncomputable def wirtingerEquiv :
    (E →ₗ[ℝ] F) ≃ₗ[ℂ] (E →ₗ[ℂ] F) × (E →ₛₗ[starRingEnd ℂ] F) where
  toFun T := (linearPartComplex T, antilinearPartComplex T)
  map_add' T S := Prod.ext (linearPartComplex_add T S) (antilinearPartComplex_add T S)
  map_smul' c T :=
    Prod.ext (linearPartComplex_smul_complex c T) (antilinearPartComplex_smul_complex c T)
  invFun p := p.1.restrictScalars ℝ + toRealLinearMap p.2
  left_inv T := restrictScalars_linearPartComplex_add_toRealLinearMap_antilinearPartComplex T
  right_inv := fun ⟨f, g⟩ ↦ by ext v <;> simp

/-- Forward action of `PaperLib.LinearMap.wirtingerEquiv`. -/
@[simp, grind =] theorem wirtingerEquiv_apply (T : E →ₗ[ℝ] F) :
    wirtingerEquiv T = (linearPartComplex T, antilinearPartComplex T) := by rfl

/-- Inverse action of `PaperLib.LinearMap.wirtingerEquiv`. -/
@[simp, grind =] theorem wirtingerEquiv_symm_apply (p : (E →ₗ[ℂ] F) × (E →ₛₗ[starRingEnd ℂ] F)) :
    wirtingerEquiv.symm p = p.1.restrictScalars ℝ + toRealLinearMap p.2 := by rfl

/-- Complex dimension of the space of conjugate-linear maps `E →ₛₗ[starRingEnd ℂ] F`:
`finrank ℂ (E →ₛₗ[starRingEnd ℂ] F) = finrank ℂ E * finrank ℂ F`. -/
theorem finrank_complex_conjLinearMap [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] :
    Module.finrank ℂ (E →ₛₗ[starRingEnd ℂ] F) = Module.finrank ℂ E * Module.finrank ℂ F := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have : FiniteDimensional ℂ (E →ₗ[ℝ] F) := Module.Finite.linearMap ℝ ℂ E F
  let eW := (wirtingerEquiv (E := E) (F := F))
  have : FiniteDimensional ℂ ((E →ₗ[ℂ] F) × (E →ₛₗ[starRingEnd ℂ] F)) := Module.Finite.equiv eW
  have : FiniteDimensional ℂ (E →ₛₗ[starRingEnd ℂ] F) :=
    Module.Finite.of_surjective (_root_.LinearMap.snd ℂ (E →ₗ[ℂ] F) (E →ₛₗ[starRingEnd ℂ] F))
      Prod.snd_surjective
  have hW := eW.finrank_eq
  rw [Module.finrank_linearMap ℝ ℂ E F, _root_.TauCeti.finrank_real_eq_two_mul_finrank_complex,
    Module.finrank_prod, Module.finrank_linearMap ℂ ℂ E F] at hW
  linarith

/-- Real dimension of the space of conjugate-linear maps `E →ₛₗ[starRingEnd ℂ] F`:
`finrank ℝ (E →ₛₗ[starRingEnd ℂ] F) = 2 * (finrank ℂ E * finrank ℂ F)`. -/
theorem finrank_real_conjLinearMap [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] :
    Module.finrank ℝ (E →ₛₗ[starRingEnd ℂ] F) = 2 * (Module.finrank ℂ E * Module.finrank ℂ F) := by
  rw [_root_.TauCeti.finrank_real_eq_two_mul_finrank_complex, finrank_complex_conjLinearMap]

end BundledWirtinger

section TraceAndDet

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]

/-- Unconditional real trace formula for a scalar-restricted `ℂ`-linear endomorphism:
`trace ℝ E (f.restrictScalars ℝ) = 2 * (trace ℂ E f).re` (valid without `FiniteDimensional`). -/
theorem trace_restrictScalars_complex (f : E →ₗ[ℂ] E) :
    _root_.LinearMap.trace ℝ E (f.restrictScalars ℝ) = 2 * (_root_.LinearMap.trace ℂ E f).re := by
  rw [_root_.LinearMap.trace_restrictScalars, Algebra.trace_complex_apply]

/-- Every scalar-restricted conjugate-linear endomorphism has vanishing real trace (valid without
`FiniteDimensional`). -/
@[simp, grind =] theorem trace_toRealLinearMap_eq_zero (g : E →ₛₗ[starRingEnd ℂ] E) :
    _root_.LinearMap.trace ℝ E (toRealLinearMap g) = 0 := by
  let JE : E ≃ₗ[ℝ] E :=
    { toFun := fun v ↦ Complex.I • v, invFun := fun v ↦ -Complex.I • v
      map_add' := smul_add Complex.I, map_smul' := fun r v ↦ by simp [smul_comm r Complex.I v]
      left_inv := Complex.neg_I_smul_I_smul, right_inv := Complex.I_smul_neg_I_smul }
  have hconj : JE.conj (toRealLinearMap g) = -toRealLinearMap g := by
    ext v; simp [JE, LinearEquiv.conj_apply, map_smulₛₗ, Complex.conj_I, smul_smul]
  have ht :
      _root_.LinearMap.trace ℝ E (toRealLinearMap g) =
        -_root_.LinearMap.trace ℝ E (toRealLinearMap g) :=
    ((_root_.LinearMap.trace_conj' (toRealLinearMap g) JE).symm.trans (congrArg _ hconj)).trans
      (map_neg _ _)
  linarith

/-- Unconditional real trace formula for an arbitrary `ℝ`-linear endomorphism `T` of a complex
vector space `E`: `trace ℝ E T = 2 * (trace ℂ E (linearPartComplex T)).re`. -/
theorem trace_real_eq_two_mul_re_trace_linearPartComplex (T : E →ₗ[ℝ] E) :
    _root_.LinearMap.trace ℝ E T = 2 * (_root_.LinearMap.trace ℂ E (linearPartComplex T)).re := by
  conv_lhs =>
    rw [← restrictScalars_linearPartComplex_add_toRealLinearMap_antilinearPartComplex T]
  rw [map_add, trace_restrictScalars_complex, trace_toRealLinearMap_eq_zero, add_zero]

/-- Real determinant of a conjugate-linear involution `K` (`K (K v) = v`) on a finite-dimensional
complex vector space `E`: `det (toRealLinearMap K) = (-1) ^ finrank ℂ E`. -/
theorem det_toRealLinearMap_of_involutive [FiniteDimensional ℂ E]
    {K : E →ₛₗ[starRingEnd ℂ] E} (hK : Function.Involutive K) :
    (toRealLinearMap K).det = (-1 : ℝ) ^ Module.finrank ℂ E := by
  let eK : E ≃ₛₗ[starRingEnd ℂ] E :=
    { toLinearMap := K, invFun := K, left_inv := hK, right_inv := hK }
  have hpos := eK.neg_one_pow_mul_det_restrictScalarsₛₗ_pos
  have hpos' : 0 < (-1 : ℝ) ^ Module.finrank ℂ E * (toRealLinearMap K).det := by
    simpa [coe_toRealLinearEquiv_eq_toRealLinearMap] using hpos
  have hsq : (toRealLinearMap K).det ^ 2 = 1 := by
    rw [sq, ← _root_.LinearMap.det_comp,
      show toRealLinearMap K ∘ₗ toRealLinearMap K = _root_.LinearMap.id from
        _root_.LinearMap.ext fun v ↦ hK v, _root_.LinearMap.det_id]
  rcases sq_eq_one_iff.mp hsq with h1 | h1 <;>
    rcases neg_one_pow_eq_or ℝ (Module.finrank ℂ E) with h2 | h2
  · rw [h1, h2]
  · rw [h1, h2] at hpos'; norm_num at hpos'
  · rw [h1, h2] at hpos'; norm_num at hpos'
  · rw [h1, h2]

open scoped ComplexOrder in
/-- Real determinant of a conjugate-linear quaternionic structure `j` (`j (j v) = -v`) on a
finite-dimensional complex vector space `E`: `det (toRealLinearMap j) = 1`. -/
theorem det_toRealLinearMap_of_sq_eq_neg [FiniteDimensional ℂ E]
    {j : E →ₛₗ[starRingEnd ℂ] E} (hj : ∀ v, j (j v) = -v) :
    (toRealLinearMap j).det = 1 := by
  let b := Module.finBasis ℂ E
  let H0 : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ { toFun := fun w ↦ ∑ i, star (b.repr u i) * b.repr w i
                         map_add' := fun w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
                         map_smul' := fun c w ↦ by simp [mul_left_comm, Finset.mul_sum] }
      map_add' := fun u₁ u₂ ↦ by ext w; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by ext w; simp [mul_assoc, Finset.mul_sum] }
  have hH0_nonneg : H0.IsNonneg :=
    ⟨fun u ↦ Finset.sum_nonneg fun i _ ↦ star_mul_self_nonneg (b.repr u i)⟩
  have hH0_aniso : ∀ u, H0 u u = 0 → u = 0 := fun u hu ↦ b.repr.injective <| by
    ext i; simpa using (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      star_mul_self_nonneg (b.repr u k)).mp hu i (Finset.mem_univ i)
  let H := H0.balance j
  have hH_symm : H.IsSymm := H0.isSymm_balance ⟨fun u w ↦ by simp [H0, mul_comm]⟩ j
  have hH_compat : ∀ u w, H (j u) (j w) = star (H u w) :=
    H0.balance_map_map (ε := -1) (by simp) (fun x ↦ by simp [hj x])
  have hH_aniso : ∀ u, H u u = 0 → u = 0 := fun u hu ↦ by
    by_contra hu0; exact H0.balance_apply_self_ne_zero hH0_nonneg j (mt (hH0_aniso u) hu0) hu
  let Ω : _root_.LinearMap.BilinForm ℂ E :=
    { toFun := fun u ↦ H (j u), map_add' := fun u₁ u₂ ↦ by simp [map_add]
      map_smul' := fun c u ↦ by simp [map_smulₛₗ] }
  have hΩ_alt : Ω.IsAlt := fun u ↦ CharZero.eq_neg_self_iff.mp <| by
    calc Ω u u = star (H (j (j u)) (j u)) := by
          change H (j u) u = _; rw [hH_compat (j u) u, star_star]
      _ = -H (j u) u := by
          rw [hj u, map_neg, _root_.LinearMap.neg_apply, star_neg, ← starRingEnd_apply,
            hH_symm.eq u (j u)]
  have hΩ_nd : Ω.Nondegenerate :=
    (_root_.LinearMap.IsRefl.nondegenerate_iff_separatingLeft hΩ_alt.isRefl).mpr fun u hu ↦ by
      simpa [hj u] using congrArg j (hH_aniso (j u) (hu (j u)))
  obtain ⟨m, hm⟩ := hΩ_alt.even_finrank hΩ_nd
  let ej : E ≃ₛₗ[starRingEnd ℂ] E :=
    { toLinearMap := j, invFun := -j
      left_inv := fun v ↦ by simp [hj v], right_inv := fun v ↦ by simp [hj v] }
  have hpos := ej.neg_one_pow_mul_det_restrictScalarsₛₗ_pos
  have hpow1 : (-1 : ℝ) ^ Module.finrank ℂ E = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
  rw [coe_toRealLinearEquiv_eq_toRealLinearMap, hpow1, one_mul] at hpos
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have hsq : (toRealLinearMap j).det ^ 2 = 1 := by
    rw [sq, ← _root_.LinearMap.det_comp,
      show toRealLinearMap j ∘ₗ toRealLinearMap j = -_root_.LinearMap.id from
        _root_.LinearMap.ext hj,
      ← neg_one_smul ℝ (_root_.LinearMap.id : E →ₗ[ℝ] E),
      _root_.LinearMap.det_smul, _root_.LinearMap.det_id, mul_one,
      _root_.TauCeti.finrank_real_eq_two_mul_finrank_complex, pow_mul]; norm_num
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · exact h1
  · rw [h1] at hpos; norm_num at hpos

private theorem complexification_wirtinger_conj_eq
    (T : E →ₗ[ℝ] E) {K : E →ₛₗ[starRingEnd ℂ] E} (hK : Function.Involutive K) :
    ∃ ePsi : (E × E) ≃ₗ[ℂ] (ℂ ⊗[ℝ] E), ePsi.symm.conj (T.baseChange ℂ) =
      (((linearPartComplex T).comp (_root_.LinearMap.fst ℂ E E) +
          (antilinearPartComplex T ∘ₛₗ K).comp (_root_.LinearMap.snd ℂ E E)).prod
        ((K ∘ₛₗ antilinearPartComplex T).comp (_root_.LinearMap.fst ℂ E E) +
          (K ∘ₛₗ (linearPartComplex T ∘ₛₗ K)).comp (_root_.LinearMap.snd ℂ E E))) := by
  let JE : _root_.TauCeti.AlmostComplexStructure E :=
    { toLinearMap := DistribSMul.toLinearMap ℝ E Complex.I
      square_neg := Complex.toLinearMap_I_comp_toLinearMap_I }
  have hJE : ∀ v, JE v = Complex.I • v := fun _ ↦ rfl
  let holC : E →ₗ[ℂ] (ℂ ⊗[ℝ] E) :=
    JE.holomorphicPart.complexOfMapISmul JE.holomorphicPart_apply_apply
  let antiK : E →ₗ[ℂ] (ℂ ⊗[ℝ] E) :=
    (JE.antiholomorphicPart ∘ₗ toRealLinearMap K).complexOfMapISmul fun w ↦ by
      simp only [_root_.LinearMap.comp_apply, toRealLinearMap_apply, map_smulₛₗ, Complex.conj_I,
        neg_smul, map_neg, ← hJE (K w), JE.antiholomorphicPart_apply_apply, neg_neg]
  have hholC : ∀ u, holC u = JE.holomorphicPart u :=
    congrFun (_root_.LinearMap.coe_complexOfMapISmul _ _)
  have hantiK : ∀ w, antiK w = JE.antiholomorphicPart (K w) :=
    congrFun (_root_.LinearMap.coe_complexOfMapISmul _ _)
  have hinj : Function.Injective (holC.coprod antiK) := by
    rw [injective_iff_map_eq_zero]; rintro ⟨u, w⟩ huw
    rw [_root_.LinearMap.coprod_apply, hholC, hantiK] at huw
    have hu0 : JE.holomorphicPart u = 0 :=
      Submodule.disjoint_def.mp JE.isCompl_eigenspace_baseChange_I_neg_I.disjoint _
        (JE.holomorphicPart_mem_eigenspace_baseChange_I u) (eq_neg_of_add_eq_zero_left huw ▸
          Submodule.neg_mem _ (JE.antiholomorphicPart_mem_eigenspace_baseChange_neg_I (K w)))
    have hw0 : JE.antiholomorphicPart (K w) = 0 := by simpa [hu0] using huw
    exact Prod.ext (JE.holomorphicPart_injective (hu0.trans (map_zero _).symm))
      (by simpa [hK w] using
        congrArg K (JE.antiholomorphicPart_injective (hw0.trans (map_zero _).symm)))
  have hsurj : Function.Surjective (holC.coprod antiK) := fun z ↦
    TensorProduct.inductionOn z
      (fun c v ↦ ⟨(c • v, c • K v), by
        rw [_root_.LinearMap.coprod_apply, map_smul, map_smul, ← smul_add, hholC, hantiK, hK v,
          JE.holomorphicPart_add_antiholomorphicPart, TensorProduct.smul_tmul', smul_eq_mul,
          mul_one]⟩)
      (fun _ _ ⟨p, hp⟩ ⟨q, hq⟩ ↦ ⟨p + q, by rw [map_add, hp, hq]⟩)
  let ePsi : (E × E) ≃ₗ[ℂ] (ℂ ⊗[ℝ] E) := LinearEquiv.ofBijective (holC.coprod antiK) ⟨hinj, hsurj⟩
  refine ⟨ePsi, ?_⟩
  let P := linearPartComplex T; let Q := antilinearPartComplex T
  have hT_split : ∀ v, T v = P v + Q v ∧ T (Complex.I • v) = Complex.I • P v - Complex.I • Q v :=
    fun v ↦ ⟨(linearPartComplex_add_antilinearPartComplex_apply T v).symm, by
      rw [← linearPartComplex_add_antilinearPartComplex_apply T (Complex.I • v),
        P.map_smul, map_smulₛₗ Q, Complex.conj_I, neg_smul, sub_eq_add_neg]⟩
  have hTC_hol : ∀ u, T.baseChange ℂ (holC u) = holC (P u) + antiK (K (Q u)) := fun u ↦ by
    rw [hholC, hholC, hantiK, hK (Q u)]; apply _root_.TauCeti.complexification_ext
    · rw [_root_.TauCeti.realPart_baseChange, JE.realPart_holomorphicPart, map_add,
        JE.realPart_holomorphicPart, JE.realPart_antiholomorphicPart, T.map_smul,
        (hT_split u).1, smul_add]
    · rw [_root_.TauCeti.imaginaryPart_baseChange, JE.imaginaryPart_holomorphicPart, map_add,
        JE.imaginaryPart_holomorphicPart, JE.imaginaryPart_antiholomorphicPart,
        hJE, hJE, hJE, map_neg, T.map_smul, (hT_split u).2]; module
  have hTC_anti : ∀ w, T.baseChange ℂ (antiK w) = holC (Q (K w)) + antiK (K (P (K w))) :=
    fun w ↦ by
      rw [hantiK, hholC, hantiK, hK (P (K w))]; apply _root_.TauCeti.complexification_ext
      · rw [_root_.TauCeti.realPart_baseChange, JE.realPart_antiholomorphicPart, map_add,
          JE.realPart_holomorphicPart, JE.realPart_antiholomorphicPart, T.map_smul,
          (hT_split (K w)).1, smul_add, add_comm]
      · rw [_root_.TauCeti.imaginaryPart_baseChange, JE.imaginaryPart_antiholomorphicPart, map_add,
          JE.imaginaryPart_holomorphicPart, JE.imaginaryPart_antiholomorphicPart,
          hJE, hJE, hJE, T.map_smul, (hT_split (K w)).2]; module
  apply _root_.LinearMap.ext; rintro ⟨u, w⟩; apply ePsi.injective
  have heq_app : ∀ p, ePsi p = holC p.1 + antiK p.2 := fun p ↦ _root_.LinearMap.coprod_apply _ _ p
  have hconj_app : ePsi (ePsi.symm.conj (T.baseChange ℂ) (u, w)) =
      T.baseChange ℂ (ePsi (u, w)) := by
    simp [LinearEquiv.conj_apply]
  rw [hconj_app, heq_app, map_add, hTC_hol u, hTC_anti w]
  change _ = ePsi (P u + Q (K w), K (Q u) + K (P (K w)))
  rw [heq_app, map_add, map_add]; abel

/-- Block-Schur `ℂ`-cast identity for the real determinant of `T : E →ₗ[ℝ] E` when its
complex-linear part `linearPartComplex T` is represented by an automorphism `eP : E ≃ₗ[ℂ] E`:
`((T.det : ℝ) : ℂ) = normSq (linearPartComplex T).det * det (id - (P⁻¹ ∘ Q)²)` in `ℂ`. -/
theorem det_real_coe_complex_eq_normSq_mul_det_schur [FiniteDimensional ℂ E]
    (T : E →ₗ[ℝ] E) (eP : E ≃ₗ[ℂ] E) (heP : eP.toLinearMap = linearPartComplex T) :
    ((T.det : ℝ) : ℂ) = Complex.normSq (linearPartComplex T).det *
      (_root_.LinearMap.id - (eP.symm.toLinearMap ∘ₛₗ antilinearPartComplex T) ∘ₛₗ
        (eP.symm.toLinearMap ∘ₛₗ antilinearPartComplex T)).det := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let b := Module.finBasis ℂ E
  let K : E →ₛₗ[starRingEnd ℂ] E := b.semilinearMap (starRingEnd ℂ) b
  have hK : Function.Involutive K := fun v ↦ b.repr.injective <| by ext i; simp [K]
  obtain ⟨ePsi, hinter⟩ := complexification_wirtinger_conj_eq T hK
  let P := linearPartComplex T; let Q := antilinearPartComplex T
  let QK : E →ₗ[ℂ] E := Q ∘ₛₗ K; let KQ : E →ₗ[ℂ] E := K ∘ₛₗ Q
  let KPK : E →ₗ[ℂ] E := K ∘ₛₗ (P ∘ₛₗ K)
  let M_op : (E × E) →ₗ[ℂ] (E × E) :=
    (P.comp (_root_.LinearMap.fst ℂ E E) + QK.comp (_root_.LinearMap.snd ℂ E E)).prod
      (KQ.comp (_root_.LinearMap.fst ℂ E E) + KPK.comp (_root_.LinearMap.snd ℂ E E))
  have hdet1 : ((T.det : ℝ) : ℂ) = M_op.det :=
    ((congrFun Complex.coe_algebraMap T.det).symm.trans
      (_root_.LinearMap.det_baseChange T).symm).trans
      ((_root_.LinearMap.det_conj (T.baseChange ℂ) ePsi.symm).symm.trans
        (congrArg _root_.LinearMap.det hinter))
  let Bprod := b.prod b
  have hmat : _root_.LinearMap.toMatrix Bprod Bprod M_op =
      Matrix.fromBlocks (_root_.LinearMap.toMatrix b b P) (_root_.LinearMap.toMatrix b b QK)
        (_root_.LinearMap.toMatrix b b KQ) (_root_.LinearMap.toMatrix b b KPK) := by
    ext (i | i) (j | j) <;> simp [Bprod, M_op, _root_.LinearMap.toMatrix_apply]
  have hK_det : ∀ A : E →ₗ[ℂ] E, (K ∘ₛₗ (A ∘ₛₗ K)).det = starRingEnd ℂ A.det := fun A ↦ by
    have hK_conj : _root_.LinearMap.toMatrix b b (K ∘ₛₗ (A ∘ₛₗ K)) =
        (starRingEnd ℂ).mapMatrix (_root_.LinearMap.toMatrix b b A) := by
      ext i j; simp [_root_.LinearMap.toMatrix_apply, K]
    rw [← _root_.LinearMap.det_toMatrix b, hK_conj, ← RingHom.map_det,
      _root_.LinearMap.det_toMatrix b]
  let AP := _root_.LinearMap.toMatrix b b P
  let APinv := _root_.LinearMap.toMatrix b b eP.symm.toLinearMap
  have hAP_eq : AP = _root_.LinearMap.toMatrix b b eP.toLinearMap :=
    congrArg (_root_.LinearMap.toMatrix b b) heP.symm
  let _ : Invertible AP :=
    { invOf := APinv
      invOf_mul_self := by
        rw [hAP_eq, ← _root_.LinearMap.toMatrix_comp (v₁ := b) (v₂ := b) (v₃ := b)]; simp
      mul_invOf_self := by
        rw [hAP_eq, ← _root_.LinearMap.toMatrix_comp (v₁ := b) (v₂ := b) (v₃ := b)]; simp }
  have hdet2 : M_op.det = P.det * (KPK - KQ ∘ₗ (eP.symm.toLinearMap ∘ₗ QK)).det := by
    rw [← _root_.LinearMap.det_toMatrix Bprod, hmat, Matrix.det_fromBlocks₁₁,
      _root_.LinearMap.det_toMatrix b]
    congr 2; rw [← _root_.LinearMap.det_toMatrix b]; congr 1; change _ - _ * APinv * _ = _
    rw [map_sub, _root_.LinearMap.toMatrix_comp (v₁ := b) (v₂ := b) (v₃ := b),
      _root_.LinearMap.toMatrix_comp (v₁ := b) (v₂ := b) (v₃ := b), Matrix.mul_assoc]
  let S : E →ₗ[ℂ] E :=
    _root_.LinearMap.id - (eP.symm.toLinearMap ∘ₛₗ Q) ∘ₛₗ (eP.symm.toLinearMap ∘ₛₗ Q)
  have hschur_eq : KPK - KQ ∘ₗ (eP.symm.toLinearMap ∘ₗ QK) = K ∘ₛₗ ((P ∘ₗ S) ∘ₛₗ K) := by
    ext v
    have hPeP : ∀ x, P (eP.symm x) = x := fun x ↦ by
      change linearPartComplex T (eP.symm x) = x; rw [← heP]; exact eP.apply_symm_apply x
    simp only [KPK, KQ, QK, S, _root_.LinearMap.sub_apply, _root_.LinearMap.comp_apply,
      _root_.LinearMap.id_apply, map_sub, LinearEquiv.coe_coe, hPeP]
  have hconj_eq : ((T.det : ℝ) : ℂ) = Complex.normSq P.det * starRingEnd ℂ S.det := by
    rw [hdet1, hdet2, hschur_eq, hK_det, _root_.LinearMap.det_comp, map_mul, ← mul_assoc,
      Complex.mul_conj]
  have hP_nz : (Complex.normSq P.det : ℂ) ≠ 0 := by
    have hdetP_nz : P.det ≠ 0 := by
      change (linearPartComplex T).det ≠ 0; rw [← heP]; exact eP.isUnit_det'.ne_zero
    exact_mod_cast (Complex.normSq_pos.mpr hdetP_nz).ne'
  have hS_conj : starRingEnd ℂ S.det = S.det := by
    have h1 := congrArg (starRingEnd ℂ) hconj_eq
    simp only [Complex.conj_ofReal, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at h1
    exact mul_left_cancel₀ hP_nz (hconj_eq.symm.trans h1)
  rw [hconj_eq, hS_conj]

/-- When `linearPartComplex T` is represented by an automorphism `eP : E ≃ₗ[ℂ] E`, the complex
determinant of the Schur operator `id - (eP.symm ∘ Q)²` has vanishing imaginary part. -/
theorem im_det_schur_linearPartComplex_eq_zero [FiniteDimensional ℂ E]
    (T : E →ₗ[ℝ] E) (eP : E ≃ₗ[ℂ] E) (heP : eP.toLinearMap = linearPartComplex T) :
    ((_root_.LinearMap.id - (eP.symm.toLinearMap ∘ₛₗ antilinearPartComplex T) ∘ₛₗ
        (eP.symm.toLinearMap ∘ₛₗ antilinearPartComplex T)).det).im = 0 := by
  have h := congrArg Complex.im (det_real_coe_complex_eq_normSq_mul_det_schur T eP heP)
  rw [Complex.ofReal_im, Complex.im_ofReal_mul] at h
  have hpos : 0 < Complex.normSq (linearPartComplex T).det := by
    rw [← heP]; exact Complex.normSq_pos.mpr eP.isUnit_det'.ne_zero
  exact (mul_eq_zero.mp h.symm).resolve_left hpos.ne'

/-- Block-Schur real determinant identity on a finite-dimensional complex vector space `E`:
`T.det = normSq (linearPartComplex T).det * (det (id - (eP.symm ∘ Q)²)).re`. -/
theorem det_real_eq_normSq_mul_re_det_schur [FiniteDimensional ℂ E]
    (T : E →ₗ[ℝ] E) (eP : E ≃ₗ[ℂ] E) (heP : eP.toLinearMap = linearPartComplex T) :
    T.det = Complex.normSq (linearPartComplex T).det *
      ((_root_.LinearMap.id - (eP.symm.toLinearMap ∘ₛₗ antilinearPartComplex T) ∘ₛₗ
        (eP.symm.toLinearMap ∘ₛₗ antilinearPartComplex T)).det).re := by
  have h := congrArg Complex.re (det_real_coe_complex_eq_normSq_mul_det_schur T eP heP)
  simpa only [Complex.ofReal_re, Complex.re_ofReal_mul] using h

/-- `IsUnit` form of the block-Schur `ℂ`-cast determinant identity, using `hP.unit⁻¹` on
`Module.End ℂ E`. -/
theorem det_real_coe_complex_eq_normSq_mul_det_schur_of_isUnit [FiniteDimensional ℂ E]
    (T : E →ₗ[ℝ] E) (hP : IsUnit (linearPartComplex T : Module.End ℂ E)) :
    ((T.det : ℝ) : ℂ) = Complex.normSq (linearPartComplex T).det *
      (_root_.LinearMap.id - (((hP.unit⁻¹ : (Module.End ℂ E)ˣ) : E →ₗ[ℂ] E) ∘ₛₗ
          antilinearPartComplex T) ∘ₛₗ
        (((hP.unit⁻¹ : (Module.End ℂ E)ˣ) : E →ₗ[ℂ] E) ∘ₛₗ antilinearPartComplex T)).det := by
  let eP : E ≃ₗ[ℂ] E := _root_.LinearMap.GeneralLinearGroup.toLinearEquiv hP.unit
  have heP : eP.toLinearMap = linearPartComplex T := _root_.LinearMap.ext fun _ ↦ rfl
  have heP_symm : eP.symm.toLinearMap = ((hP.unit⁻¹ : (Module.End ℂ E)ˣ) : E →ₗ[ℂ] E) :=
    _root_.LinearMap.ext fun _ ↦ rfl
  rw [← heP_symm]; exact det_real_coe_complex_eq_normSq_mul_det_schur T eP heP

/-- `IsUnit` form of the block-Schur real determinant identity on `E`. -/
theorem det_real_eq_normSq_mul_re_det_schur_of_isUnit [FiniteDimensional ℂ E]
    (T : E →ₗ[ℝ] E) (hP : IsUnit (linearPartComplex T : Module.End ℂ E)) :
    T.det = Complex.normSq (linearPartComplex T).det *
      ((_root_.LinearMap.id - (((hP.unit⁻¹ : (Module.End ℂ E)ˣ) : E →ₗ[ℂ] E) ∘ₛₗ
          antilinearPartComplex T) ∘ₛₗ
        (((hP.unit⁻¹ : (Module.End ℂ E)ˣ) : E →ₗ[ℂ] E) ∘ₛₗ antilinearPartComplex T)).det).re := by
  let eP : E ≃ₗ[ℂ] E := _root_.LinearMap.GeneralLinearGroup.toLinearEquiv hP.unit
  have heP : eP.toLinearMap = linearPartComplex T := _root_.LinearMap.ext fun _ ↦ rfl
  have heP_symm : eP.symm.toLinearMap = ((hP.unit⁻¹ : (Module.End ℂ E)ˣ) : E →ₗ[ℂ] E) :=
    _root_.LinearMap.ext fun _ ↦ rfl
  rw [← heP_symm]; exact det_real_eq_normSq_mul_re_det_schur T eP heP

end TraceAndDet

section Witnesses

/-- Non-vacuity witness on `ℂ`: `(2 : ℂ) • id + conj` has both `linearPartComplex = 2 • id ≠ 0`
and `antilinearPartComplex = conj ≠ 0`, real trace `4`, and real determinant `3`. -/
private theorem exists_wirtinger_nonvacuous_witness_complex :
    ∃ T : ℂ →ₗ[ℝ] ℂ, linearPartComplex T ≠ 0 ∧ antilinearPartComplex T ≠ 0 ∧
      _root_.LinearMap.trace ℝ ℂ T = 4 ∧ T.det = 3 := by
  let K : ℂ →ₛₗ[starRingEnd ℂ] ℂ :=
    { toFun := starRingEnd ℂ, map_add' := map_add _, map_smul' := fun c z ↦ map_mul _ c z }
  let f : ℂ →ₗ[ℂ] ℂ := (2 : ℂ) • _root_.LinearMap.id
  let T : ℂ →ₗ[ℝ] ℂ := f.restrictScalars ℝ + toRealLinearMap K
  have hlin : linearPartComplex T = f := by
    rw [linearPartComplex_add, linearPartComplex_restrictScalars, linearPartComplex_toRealLinearMap,
      add_zero]
  have hanti : antilinearPartComplex T = K := by
    rw [antilinearPartComplex_add, antilinearPartComplex_restrictScalars,
      antilinearPartComplex_toRealLinearMap, zero_add]
  refine ⟨T, fun h0 ↦ ?_, fun h0 ↦ ?_, ?_, ?_⟩
  · have h1 : f 1 = 0 := by simpa using _root_.LinearMap.congr_fun (hlin.symm.trans h0) (1 : ℂ)
    simp [f] at h1
  · have h1 : K 1 = 0 := by simpa using _root_.LinearMap.congr_fun (hanti.symm.trans h0) (1 : ℂ)
    simp [K] at h1
  · rw [trace_real_eq_two_mul_re_trace_linearPartComplex, hlin]
    simp [f, _root_.LinearMap.trace_id, Module.finrank_self]; norm_num
  · rw [_root_.LinearMap.det_complex]; simp [T, f, K]; norm_num

/-- Non-vacuity witness on `ℂ × ℂ`: the symplectic conjugate-linear anti-involution
`(z, w) ↦ (-conj w, conj z)` satisfies `j (j v) = -v` and has real determinant `1`. -/
private theorem exists_quaternionic_antiInvolution_det_one_witness :
    ∃ j : (ℂ × ℂ) →ₛₗ[starRingEnd ℂ] (ℂ × ℂ),
      (∀ v, j (j v) = -v) ∧ (toRealLinearMap j).det = 1 := by
  let j : (ℂ × ℂ) →ₛₗ[starRingEnd ℂ] (ℂ × ℂ) :=
    { toFun := fun p ↦ (-starRingEnd ℂ p.2, starRingEnd ℂ p.1)
      map_add' := fun p q ↦ by apply Prod.ext <;> [ (simp; abel); simp ]
      map_smul' := fun z p ↦ by ext <;> simp }
  have hj : ∀ v, j (j v) = -v := fun ⟨z, w⟩ ↦ by ext <;> simp [j]
  exact ⟨j, hj, det_toRealLinearMap_of_sq_eq_neg hj⟩

end Witnesses

end LinearMap

end PaperLib

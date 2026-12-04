/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Subspace Images in Quotient Rings via Normal Forms

Given a Gröbner basis `G` of an ideal `I ⊆ MvPolynomial σ R` whose nonzero elements have unit
leading coefficients, `MonomialOrder.IsGroebnerBasis.normalForm` projects onto the submodule
`MvPolynomial.restrictSupport R (m.standardMonomials I)` with kernel `I`. For any `R`-submodule
`W ≤ MvPolynomial σ R`, this module constructs the normal-form image
`MonomialOrder.IsGroebnerBasis.normalFormSpan`, proves that it is canonically `R`-linearly
isomorphic to `W ⧸ (I.restrictScalars R).comap W.subtype` (equivalently `W ⧸ (W ⊓ I)`), derives
exact finite-dimensional `finrank` formulas over a field `K`, and shows that linear-map kernels
modulo `I` coincide with kernels after composing with `normalForm`.

## Main definitions

- `MonomialOrder.IsGroebnerBasis.normalFormSpan`: the normal-form image `W.map (h.normalForm hG)`
  of an `R`-submodule `W ≤ MvPolynomial σ R`.
- `MonomialOrder.IsGroebnerBasis.normalFormSpanEquivQuotient`: the canonical `R`-linear
  isomorphism `h.normalFormSpan hG W ≃ₗ[R] (W ⧸ (I.restrictScalars R).comap W.subtype)`.

## Main results

- `MonomialOrder.IsGroebnerBasis.normalFormSpan_def`,
  `MonomialOrder.IsGroebnerBasis.mem_normalFormSpan_iff`,
  `MonomialOrder.IsGroebnerBasis.normalForm_mem_normalFormSpan`,
  `MonomialOrder.IsGroebnerBasis.normalFormSpan_le_restrictSupport`,
  `MonomialOrder.IsGroebnerBasis.normalFormSpan_eq_span_image`: membership, standard-monomial
  support, and spanning-set characterization of `normalFormSpan`.
- `MonomialOrder.comap_inf_eq_comap`,
  `MonomialOrder.IsGroebnerBasis.normalFormSpanEquivQuotient_apply`,
  `MonomialOrder.IsGroebnerBasis.normalFormSpanEquivQuotient_symm_mk`,
  `MonomialOrder.IsGroebnerBasis.finite_normalFormSpan`,
  `MonomialOrder.IsGroebnerBasis.finrank_normalFormSpan_eq`: quotient isomorphism evaluation
  identities, preservation of finite generation, and rank equality.
- `MonomialOrder.IsGroebnerBasis.ker_normalForm_comp_eq_ker_quotientMk_comp`,
  `MonomialOrder.IsGroebnerBasis.mem_ker_normalForm_comp_iff`: kernel equivalence between
  `(h.normalForm hG).comp T` and `(Ideal.Quotient.mkₐ R I).toLinearMap.comp T`.
- `MonomialOrder.IsGroebnerBasis.finrank_normalFormSpan_add_finrank_inf`,
  `MonomialOrder.IsGroebnerBasis.finrank_normalFormSpan_eq_sub`,
  `MonomialOrder.IsGroebnerBasis.finrank_inf_eq_sub`: finite-dimensional rank-nullity identities
  relating `h.normalFormSpan hG W`, `W ⊓ I.restrictScalars K`, and `W` over a field `K`.

## References

* D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms: An Introduction to
  Computational Algebraic Geometry and Commutative Algebra*, 2nd ed., Springer, 1997,
  doi:10.1007/978-1-4757-2693-0, ISBN 978-0-387-94680-1.
* M. Kreuzer and L. Robbiano, *Computational Commutative Algebra 1*, Springer-Verlag, Berlin,
  2000, doi:10.1007/978-3-540-70628-1.
-/

public section

namespace MonomialOrder

open MvPolynomial
open scoped MonomialOrder

/-! ### 1. Normal-form image of a submodule and quotient isomorphism -/

section CommRing

variable {σ R : Type*} [CommRing R] {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ R)}
  {G : Set (MvPolynomial σ R)} (h : m.IsGroebnerBasis G I)
  (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))

/-- The `R`-submodule spanned by the normal forms of elements of
`W : Submodule R (MvPolynomial σ R)` modulo `I` with respect to the Gröbner basis `G`. -/
@[expose] noncomputable def IsGroebnerBasis.normalFormSpan (W : Submodule R (MvPolynomial σ R)) :
    Submodule R (MvPolynomial σ R) :=
  W.map (h.normalForm hG)

/-- Definitional specification of `MonomialOrder.IsGroebnerBasis.normalFormSpan`. -/
theorem IsGroebnerBasis.normalFormSpan_def (W : Submodule R (MvPolynomial σ R)) :
    h.normalFormSpan hG W = W.map (h.normalForm hG) :=
  rfl

/-- An element belongs to `h.normalFormSpan hG W` if and only if it is the normal form of some
element of `W`. -/
theorem IsGroebnerBasis.mem_normalFormSpan_iff {W : Submodule R (MvPolynomial σ R)}
    {p : MvPolynomial σ R} :
    p ∈ h.normalFormSpan hG W ↔ ∃ f ∈ W, h.normalForm hG f = p :=
  Submodule.mem_map

/-- The normal form of any element of `W` belongs to `h.normalFormSpan hG W`. -/
theorem IsGroebnerBasis.normalForm_mem_normalFormSpan {W : Submodule R (MvPolynomial σ R)}
    {f : MvPolynomial σ R} (hf : f ∈ W) :
    h.normalForm hG f ∈ h.normalFormSpan hG W :=
  Submodule.mem_map_of_mem hf

/-- Every polynomial in `h.normalFormSpan hG W` is supported on the standard monomials of `I`. -/
theorem IsGroebnerBasis.normalFormSpan_le_restrictSupport (W : Submodule R (MvPolynomial σ R)) :
    h.normalFormSpan hG W ≤ restrictSupport R (m.standardMonomials I) := by
  rintro p ⟨f, _, rfl⟩
  exact h.normalForm_mem_restrictSupport hG f

/-- If `B` spans `W`, then the normal forms of elements of `B` span `h.normalFormSpan hG W`. -/
theorem IsGroebnerBasis.normalFormSpan_eq_span_image {W : Submodule R (MvPolynomial σ R)}
    {B : Set (MvPolynomial σ R)} (hB : Submodule.span R B = W) :
    h.normalFormSpan hG W = Submodule.span R (h.normalForm hG '' B) := by
  rw [normalFormSpan_def, ← hB, Submodule.map_span]

/-- Pullback of `W ⊓ I.restrictScalars R` along `W.subtype` equals the pullback of
`I.restrictScalars R` along `W.subtype`. -/
theorem comap_inf_eq_comap {W : Submodule R (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)} :
    Submodule.comap W.subtype (W ⊓ I.restrictScalars R) =
      (I.restrictScalars R).comap W.subtype := by
  simp

/-- The canonical `R`-linear isomorphism between `h.normalFormSpan hG W` and the quotient
`W ⧸ (I.restrictScalars R).comap W.subtype` (isomorphic to `W ⧸ (W ⊓ I)`). -/
@[expose] noncomputable def IsGroebnerBasis.normalFormSpanEquivQuotient
    (W : Submodule R (MvPolynomial σ R)) :
    h.normalFormSpan hG W ≃ₗ[R] (W ⧸ (I.restrictScalars R).comap W.subtype) where
  toFun y :=
    let hy := (h.mem_normalFormSpan_iff hG).1 y.2
    Submodule.Quotient.mk ⟨hy.choose, hy.choose_spec.1⟩
  invFun :=
    ((I.restrictScalars R).comap W.subtype).liftQ
      ((h.normalForm hG ∘ₗ W.subtype).codRestrict (h.normalFormSpan hG W) fun x ↦
        h.normalForm_mem_normalFormSpan hG x.2)
      fun x hx ↦ by
        rw [LinearMap.mem_ker]
        exact Subtype.ext ((h.normalForm_eq_zero_iff hG).2 hx)
  left_inv y := by
    let hy := (h.mem_normalFormSpan_iff hG).1 y.2
    exact Subtype.ext hy.choose_spec.2
  right_inv q := Quotient.inductionOn' q fun x ↦ by
    apply (Submodule.Quotient.eq _).2
    let y : h.normalFormSpan hG W :=
      ⟨h.normalForm hG x.1, h.normalForm_mem_normalFormSpan hG x.2⟩
    let hy := (h.mem_normalFormSpan_iff hG).1 y.2
    exact (h.normalForm_eq_normalForm_iff hG).1 hy.choose_spec.2
  map_add' y₁ y₂ := by
    apply (Submodule.Quotient.eq _).2
    let hy₁ := (h.mem_normalFormSpan_iff hG).1 y₁.2
    let hy₂ := (h.mem_normalFormSpan_iff hG).1 y₂.2
    let hy₁₂ := (h.mem_normalFormSpan_iff hG).1 (y₁ + y₂).2
    refine (h.normalForm_eq_normalForm_iff hG).1 ?_
    calc h.normalForm hG hy₁₂.choose
        = (y₁ + y₂ : MvPolynomial σ R) := hy₁₂.choose_spec.2
      _ = y₁.1 + y₂.1 := rfl
      _ = h.normalForm hG hy₁.choose + h.normalForm hG hy₂.choose := by
          rw [hy₁.choose_spec.2, hy₂.choose_spec.2]
      _ = h.normalForm hG (hy₁.choose + hy₂.choose) := (map_add (h.normalForm hG) _ _).symm
  map_smul' c y := by
    apply (Submodule.Quotient.eq _).2
    let hy := (h.mem_normalFormSpan_iff hG).1 y.2
    let hcy := (h.mem_normalFormSpan_iff hG).1 (c • y).2
    refine (h.normalForm_eq_normalForm_iff hG).1 ?_
    calc h.normalForm hG hcy.choose
        = ((c • y : h.normalFormSpan hG W) : MvPolynomial σ R) := hcy.choose_spec.2
      _ = c • (y : MvPolynomial σ R) := rfl
      _ = c • h.normalForm hG hy.choose := by rw [hy.choose_spec.2]
      _ = h.normalForm hG (c • hy.choose) := (map_smul (h.normalForm hG) c _).symm

@[simp]
theorem IsGroebnerBasis.normalFormSpanEquivQuotient_symm_mk {W : Submodule R (MvPolynomial σ R)}
    (x : W) :
    (h.normalFormSpanEquivQuotient hG W).symm (Submodule.Quotient.mk x) =
      ⟨h.normalForm hG x.1, h.normalForm_mem_normalFormSpan hG x.2⟩ :=
  rfl

@[simp]
theorem IsGroebnerBasis.normalFormSpanEquivQuotient_apply {W : Submodule R (MvPolynomial σ R)}
    (x : W) :
    h.normalFormSpanEquivQuotient hG W
        ⟨h.normalForm hG x.1, h.normalForm_mem_normalFormSpan hG x.2⟩ =
      Submodule.Quotient.mk x := by
  rw [← h.normalFormSpanEquivQuotient_symm_mk hG x, LinearEquiv.apply_symm_apply]

/-- If `W` is a finite `R`-module, then so is `h.normalFormSpan hG W`. -/
instance IsGroebnerBasis.finite_normalFormSpan (W : Submodule R (MvPolynomial σ R))
    [Module.Finite R W] : Module.Finite R (h.normalFormSpan hG W) :=
  Module.Finite.map W (h.normalForm hG)

/-- The `R`-rank of `h.normalFormSpan hG W` equals that of the quotient
`W ⧸ (I.restrictScalars R).comap W.subtype`. -/
theorem IsGroebnerBasis.finrank_normalFormSpan_eq (W : Submodule R (MvPolynomial σ R)) :
    Module.finrank R (h.normalFormSpan hG W) =
      Module.finrank R (W ⧸ (I.restrictScalars R).comap W.subtype) :=
  (h.normalFormSpanEquivQuotient hG W).finrank_eq

/-! ### 2. Kernel reduction under linear maps -/

section KernelReduction

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Composing a linear map `T : M →ₗ[R] MvPolynomial σ R` with `h.normalForm hG` has the exact
same kernel as composing `T` with the quotient algebra map `Ideal.Quotient.mkₐ R I`. -/
theorem IsGroebnerBasis.ker_normalForm_comp_eq_ker_quotientMk_comp
    (T : M →ₗ[R] MvPolynomial σ R) :
    LinearMap.ker ((h.normalForm hG).comp T) =
      LinearMap.ker ((Ideal.Quotient.mkₐ R I).toLinearMap.comp T) := by
  ext x
  simp [LinearMap.mem_ker, h.normalForm_eq_zero_iff hG, Ideal.Quotient.eq_zero_iff_mem]

/-- Membership in the kernel of `(h.normalForm hG).comp T` reduces to ideal membership in `I`. -/
theorem IsGroebnerBasis.mem_ker_normalForm_comp_iff {T : M →ₗ[R] MvPolynomial σ R} {x : M} :
    x ∈ LinearMap.ker ((h.normalForm hG).comp T) ↔ T x ∈ I := by
  simp

end KernelReduction

end CommRing

/-! ### 3. Finite-dimensional dimension formulas over a field -/

section FieldFinrank

variable {σ K : Type*} [Field K] {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ K)}
  {G : Set (MvPolynomial σ K)} (h : m.IsGroebnerBasis G I)
  (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
  (W : Submodule K (MvPolynomial σ K)) [Module.Finite K W]

/-- Rank-nullity decomposition for `h.normalFormSpan hG W`: the dimensions of
`h.normalFormSpan hG W` and `W ⊓ I.restrictScalars K` sum to `Module.finrank K W`. -/
theorem IsGroebnerBasis.finrank_normalFormSpan_add_finrank_inf :
    Module.finrank K (h.normalFormSpan hG W) +
        Module.finrank K ↥(W ⊓ I.restrictScalars K) =
      Module.finrank K W := by
  have hcomap : ((I.restrictScalars K).comap W.subtype) ≃ₗ[K] ↥(W ⊓ I.restrictScalars K) :=
    (LinearEquiv.ofEq _ _ comap_inf_eq_comap.symm).trans
      (Submodule.comapSubtypeEquivOfLe inf_le_left)
  have hadd := Submodule.finrank_quotient_add_finrank ((I.restrictScalars K).comap W.subtype)
  rw [← h.finrank_normalFormSpan_eq hG W, hcomap.finrank_eq] at hadd
  exact hadd

/-- Dimension of `h.normalFormSpan hG W` as `Module.finrank K W - Module.finrank K ↥(W ⊓ I)`. -/
theorem IsGroebnerBasis.finrank_normalFormSpan_eq_sub :
    Module.finrank K (h.normalFormSpan hG W) =
      Module.finrank K W - Module.finrank K ↥(W ⊓ I.restrictScalars K) :=
  Nat.eq_sub_of_add_eq (h.finrank_normalFormSpan_add_finrank_inf hG W)

/-- Dimension of the intersection `W ⊓ I.restrictScalars K` as
`Module.finrank K W - Module.finrank K (h.normalFormSpan hG W)`. -/
theorem IsGroebnerBasis.finrank_inf_eq_sub :
    Module.finrank K ↥(W ⊓ I.restrictScalars K) =
      Module.finrank K W - Module.finrank K (h.normalFormSpan hG W) :=
  Nat.eq_sub_of_add_eq' (h.finrank_normalFormSpan_add_finrank_inf hG W)

end FieldFinrank

end MonomialOrder

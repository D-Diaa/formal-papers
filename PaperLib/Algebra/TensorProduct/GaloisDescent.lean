/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.Algebra.TensorProduct.Galois
public import TauCeti.Algebra.TensorProduct.Ideal

import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Submodule
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Galois Descent of Linear Maps, Algebra Equivalences, Subalgebras, and Ideals

This module extends `TauCeti.Algebra.TensorProduct.Galois` and `TauCeti.Algebra.TensorProduct.Ideal`
unconditionally under standard Lean axioms to develop Galois descent for linear maps, algebra
morphisms, algebra equivalences, subalgebras, and left as well as two-sided ideals over arbitrary
(not necessarily finite) Galois extensions `L / k`:

1. **Galois descent of linear maps, algebra morphisms, and algebra equivalences**: over a Galois
   extension `L / k`, equivariant `L`-linear maps `T : L ⊗[k] V →ₗ[L] L ⊗[k] W` descend uniquely to
   `k`-linear maps `PaperLib.LinearMap.galoisDescend T hT : V →ₗ[k] W`, functorially in identities
   and composition, and faithfully reflecting injectivity, surjectivity, and bijectivity via
   faithful flatness of `L / k`. Equivariant `L`-algebra morphisms `F : L ⊗[k] A →ₐ[L] L ⊗[k] B`
   likewise respect identities, composition, and base change over semiring algebras and reflect
   injectivity, surjectivity, and bijectivity over ring algebras. Equivariant `L`-algebra
   equivalences `E : L ⊗[k] A ≃ₐ[L] L ⊗[k] B` have automatically equivariant inverses and descend
   uniquely to `PaperLib.AlgEquiv.galoisDescend E hE : A ≃ₐ[k] B` without commutativity assumptions
   on `A` or `B`.
2. **Galois descent of subalgebras, left ideals, and two-sided ideals**: for any associative unital
   `k`-algebra `A` whose underlying additive monoid is a ring (not necessarily commutative), an
   `L`-subalgebra `S ≤ L ⊗[k] A` is of the form `C.baseChange L` for a unique `k`-subalgebra
   `C ≤ A` if and only if `S` is Galois-stable. Similarly, `Ideal.rightTensorIdeal k L` is
   split-injective via preimage along `includeRight`, a left ideal `J : Ideal (L ⊗[k] A)` arises as
   `I.rightTensorIdeal k L` for a unique left ideal `I : Ideal A` if and only if `J` is
   Galois-stable, and two-sidedness is both preserved and reflected under Galois descent.
3. **Sharpness over quadratic finite fields**: over `GaloisField 2 2 / ZMod 2`, there exists an
   explicit proper nontrivial `1`-dimensional subspace that is not Galois-stable and therefore fails
   to descend.

## Main definitions

* `PaperLib.LinearMap.galoisDescend`: Galois descent of a Galois-equivariant `L`-linear map
  `L ⊗[k] V →ₗ[L] L ⊗[k] W` to a `k`-linear map `V →ₗ[k] W`.
* `PaperLib.AlgEquiv.galoisDescend`: Galois descent of a Galois-equivariant `L`-algebra equivalence
  `L ⊗[k] A ≃ₐ[L] L ⊗[k] B` to a `k`-algebra equivalence `A ≃ₐ[k] B`.

## Main results

* `PaperLib.LinearMap.galoisDescend_def`, `PaperLib.LinearMap.one_tmul_galoisDescend`,
  `PaperLib.LinearMap.baseChange_galoisDescend`,
  `PaperLib.LinearMap.existsUnique_baseChange_eq_iff`,
  `PaperLib.LinearMap.galoisDescend_id`, `PaperLib.LinearMap.galoisDescend_comp`,
  `PaperLib.LinearMap.galoisDescend_baseChange`, `PaperLib.LinearMap.galoisDescend_injective_iff`,
  `PaperLib.LinearMap.galoisDescend_surjective_iff`,
  `PaperLib.LinearMap.galoisDescend_bijective_iff`: Galois descent, functoriality, and faithfulness
  for `L`-linear maps.
* `PaperLib.AlgHom.galoisDescend_id`, `PaperLib.AlgHom.galoisDescend_comp`,
  `PaperLib.AlgHom.galoisDescend_map`, `PaperLib.AlgHom.galoisDescend_injective_iff`,
  `PaperLib.AlgHom.galoisDescend_surjective_iff`, `PaperLib.AlgHom.galoisDescend_bijective_iff`:
  functoriality and exactness reflection for `AlgHom.galoisDescend`.
* `PaperLib.AlgEquiv.symm_map_eq`, `PaperLib.AlgEquiv.galoisDescend_def`,
  `PaperLib.AlgEquiv.toAlgHom_galoisDescend`, `PaperLib.AlgEquiv.one_tmul_galoisDescend`,
  `PaperLib.AlgEquiv.congr_galoisDescend`, `PaperLib.AlgEquiv.symm_galoisDescend`,
  `PaperLib.AlgEquiv.galoisDescend_refl`, `PaperLib.AlgEquiv.galoisDescend_trans`,
  `PaperLib.AlgEquiv.galoisDescend_congr`, `PaperLib.AlgEquiv.existsUnique_congr_eq_iff`: Galois
  descent for `L`-algebra equivalences.
* `PaperLib.Subalgebra.baseChange_comap_eq_of_forall_map_mem`,
  `PaperLib.Subalgebra.existsUnique_baseChange_eq_iff_forall_map_mem`: Galois descent of
  subalgebras.
* `PaperLib.Ideal.comap_includeRight_rightTensorIdeal`, `PaperLib.Ideal.rightTensorIdeal_injective`,
  `PaperLib.Ideal.rightTensorIdeal_comap_eq_of_forall_map_mem`,
  `PaperLib.Ideal.existsUnique_rightTensorIdeal_eq_iff`,
  `PaperLib.Ideal.isTwoSided_comap_includeRight_iff`: Galois descent of left and two-sided ideals.
* `PaperLib.GaloisDescent.exists_galoisField_not_exists_baseChange_eq`: explicit non-Galois-stable
  `1`-dimensional subspace over `GaloisField 2 2 / ZMod 2` failing to descend.

## References

* [N. Bourbaki, *Algebra. II. Chapters 4--7*][bourbaki1981] (1990), Elements of Mathematics, Ch. V,
  §10, no. 4, ISBN 3-540-19375-8, MR1080964.
* A. Borel, *Linear Algebraic Groups* (1991), Graduate Texts in Mathematics 126, §AG.14,
  doi:10.1007/978-1-4612-0941-6, ISBN 978-0-387-97370-8.
* J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field* (2017),
  Cambridge Studies in Advanced Mathematics 170, Appendix A.64, doi:10.1017/9781316711736, ISBN
  978-1-107-16748-3.
-/

public section

open scoped TensorProduct

namespace PaperLib

/-! ### Galois descent of linear maps -/

namespace LinearMap

section Helper

variable {k L W : Type*} [Field k] [Field L] [Algebra k L] [AddCommGroup W] [Module k W]

private theorem mk_one_injective : Function.Injective (TensorProduct.mk k L W 1) := by
  have heq : TensorProduct.mk k L W 1 =
      ((Algebra.linearMap k L).rTensor W).comp (TensorProduct.lid k W).symm.toLinearMap := by
    ext w
    simp
  rw [heq]
  exact (Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap k L).injective).comp
    (TensorProduct.lid k W).symm.injective

end Helper

section GaloisDescent

variable {k L V W U : Type*} [Field k] [Field L] [Algebra k L] [IsGalois k L]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

private theorem galoisDescend_mem_range (T : L ⊗[k] V →ₗ[L] L ⊗[k] W)
    (hT : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] V),
      T (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (T x))
    (v : V) :
    ((T.restrictScalars k).comp (TensorProduct.mk k L V 1)) v ∈
      _root_.LinearMap.range (TensorProduct.mk k L W 1) := by
  apply (TauCeti.GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq
    (T (1 ⊗ₜ[k] v))).mp
  intro σ
  simpa using (hT σ (1 ⊗ₜ[k] v)).symm

/-- Galois descent of an `L`-linear map `T : L ⊗[k] V →ₗ[L] L ⊗[k] W` commuting with the
scalar-factor Galois action along a Galois extension `L / k`. -/
noncomputable def galoisDescend (T : L ⊗[k] V →ₗ[L] L ⊗[k] W)
    (hT : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] V),
      T (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (T x)) :
    V →ₗ[k] W :=
  (LinearEquiv.ofInjective (TensorProduct.mk k L W 1) mk_one_injective).symm.toLinearMap.comp
    (((T.restrictScalars k).comp (TensorProduct.mk k L V 1)).codRestrict _
      (galoisDescend_mem_range T hT))

/-- Explicit characterization of `PaperLib.LinearMap.galoisDescend` via `TensorProduct.mk k L W 1`
on the Galois-invariant slice `1 ⊗ₜ v`. -/
theorem galoisDescend_def (T : L ⊗[k] V →ₗ[L] L ⊗[k] W)
    (hT : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] V),
      T (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (T x))
    (v : V) :
    TensorProduct.mk k L W 1 (galoisDescend T hT v) = T (1 ⊗ₜ[k] v) := by
  let e := LinearEquiv.ofInjective (TensorProduct.mk k L W 1) mk_one_injective
  let g := ((T.restrictScalars k).comp (TensorProduct.mk k L V 1)).codRestrict _
    (galoisDescend_mem_range T hT)
  have h := congrArg Subtype.val (e.apply_symm_apply (g v))
  simpa only [e, LinearEquiv.ofInjective_apply, g, _root_.LinearMap.codRestrict_apply,
    _root_.LinearMap.comp_apply, _root_.LinearMap.restrictScalars_apply, TensorProduct.mk_apply,
    galoisDescend, LinearEquiv.coe_toLinearMap] using h

/-- The descended `k`-linear map is characterized by
`(1 : L) ⊗ₜ (galoisDescend T hT v) = T (1 ⊗ₜ v)`. -/
@[simp, grind =]
theorem one_tmul_galoisDescend (T : L ⊗[k] V →ₗ[L] L ⊗[k] W)
    (hT : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] V),
      T (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (T x))
    (v : V) :
    (1 : L) ⊗ₜ[k] galoisDescend T hT v = T (1 ⊗ₜ[k] v) := by
  exact galoisDescend_def T hT v

/-- Base-changing the descended `k`-linear map back to `L` recovers the original equivariant
`L`-linear map. -/
@[simp, grind =]
theorem baseChange_galoisDescend (T : L ⊗[k] V →ₗ[L] L ⊗[k] W)
    (hT : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] V),
      T (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (T x)) :
    (galoisDescend T hT).baseChange L = T := by
  ext v
  simp [one_tmul_galoisDescend]

/-- Over a Galois extension `L / k`, an `L`-linear map `T : L ⊗[k] V →ₗ[L] L ⊗[k] W` arises by base
change from a unique `k`-linear map `t : V →ₗ[k] W` if and only if `T` commutes with the
scalar-factor Galois action. -/
theorem existsUnique_baseChange_eq_iff (T : L ⊗[k] V →ₗ[L] L ⊗[k] W) :
    (∃! t : V →ₗ[k] W, t.baseChange L = T) ↔
      ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] V),
        T (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
          TensorProduct.map σ.toLinearMap _root_.LinearMap.id (T x) := by
  constructor
  · rintro ⟨t, rfl, -⟩ σ x
    induction x using TensorProduct.inductionOn with
    | tmul l v => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro hT
    refine ⟨galoisDescend T hT, baseChange_galoisDescend T hT, fun t ht ↦ ?_⟩
    ext v
    apply mk_one_injective (k := k) (L := L)
    have h := DFunLike.congr_fun ht (1 ⊗ₜ[k] v)
    simpa using h.trans (one_tmul_galoisDescend T hT v).symm

/-- Galois descent of the identity `L`-linear map on `L ⊗[k] V` is the identity `k`-linear map on
`V`. -/
@[simp, grind =]
theorem galoisDescend_id
    (hid : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] V),
      _root_.LinearMap.id (R := L) (M := L ⊗[k] V)
          (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (_root_.LinearMap.id x) :=
      fun _ _ ↦ rfl) :
    galoisDescend (_root_.LinearMap.id : L ⊗[k] V →ₗ[L] L ⊗[k] V) hid = _root_.LinearMap.id := by
  ext v
  apply mk_one_injective (k := k) (L := L)
  simp

/-- Galois descent of `L`-linear maps commutes with composition. -/
theorem galoisDescend_comp (S : L ⊗[k] W →ₗ[L] L ⊗[k] U) (T : L ⊗[k] V →ₗ[L] L ⊗[k] W)
    (hS : ∀ (σ : L ≃ₐ[k] L) (y : L ⊗[k] W),
      S (TensorProduct.map σ.toLinearMap _root_.LinearMap.id y) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (S y))
    (hT : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] V),
      T (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (T x))
    (hST : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] V),
      (S.comp T) (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id ((S.comp T) x) :=
      fun σ x ↦ by simp [hT σ x, hS σ (T x)]) :
    galoisDescend (S.comp T) hST = (galoisDescend S hS).comp (galoisDescend T hT) := by
  ext v
  apply mk_one_injective (k := k) (L := L)
  simp

/-- Descending the scalar extension `t.baseChange L` of a `k`-linear map `t : V →ₗ[k] W` recovers
`t`. -/
@[simp, grind =]
theorem galoisDescend_baseChange (t : V →ₗ[k] W)
    (ht : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] V),
      t.baseChange L (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (t.baseChange L x) :=
      fun σ x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul l v => simp
        | add x y hx hy => simp only [map_add, hx, hy]) :
    galoisDescend (t.baseChange L) ht = t := by
  ext v
  apply mk_one_injective (k := k) (L := L)
  simp

/-- Over a Galois extension `L / k`, the descended `k`-linear map `galoisDescend T hT` is injective
if and only if `T` is injective. -/
theorem galoisDescend_injective_iff (T : L ⊗[k] V →ₗ[L] L ⊗[k] W)
    (hT : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] V),
      T (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (T x)) :
    Function.Injective (galoisDescend T hT) ↔ Function.Injective T := by
  conv_rhs => rw [← baseChange_galoisDescend T hT, _root_.LinearMap.baseChange_eq_lTensor]
  exact (Module.FaithfullyFlat.lTensor_injective_iff_injective k L (galoisDescend T hT)).symm

/-- Over a Galois extension `L / k`, the descended `k`-linear map `galoisDescend T hT` is surjective
if and only if `T` is surjective. -/
theorem galoisDescend_surjective_iff (T : L ⊗[k] V →ₗ[L] L ⊗[k] W)
    (hT : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] V),
      T (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (T x)) :
    Function.Surjective (galoisDescend T hT) ↔ Function.Surjective T := by
  conv_rhs => rw [← baseChange_galoisDescend T hT, _root_.LinearMap.baseChange_eq_lTensor]
  exact (Module.FaithfullyFlat.lTensor_surjective_iff_surjective k L (galoisDescend T hT)).symm

/-- Over a Galois extension `L / k`, the descended `k`-linear map `galoisDescend T hT` is bijective
if and only if `T` is bijective. -/
theorem galoisDescend_bijective_iff (T : L ⊗[k] V →ₗ[L] L ⊗[k] W)
    (hT : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] V),
      T (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (T x)) :
    Function.Bijective (galoisDescend T hT) ↔ Function.Bijective T := by
  conv_rhs => rw [← baseChange_galoisDescend T hT, _root_.LinearMap.baseChange_eq_lTensor]
  exact (Module.FaithfullyFlat.lTensor_bijective_iff_bijective k L (galoisDescend T hT)).symm

end GaloisDescent

end LinearMap

/-! ### Functoriality and exactness reflection for `AlgHom.galoisDescend` -/

namespace AlgHom

section Semiring

variable {k L A B C : Type*} [Field k] [Field L] [Algebra k L] [IsGalois k L]
  [Semiring A] [Semiring B] [Semiring C] [Algebra k A] [Algebra k B] [Algebra k C]

/-- Galois descent of the identity `L`-algebra endomorphism on `L ⊗[k] A` is the identity
`k`-algebra endomorphism on `A`. -/
@[scoped simp, scoped grind =]
theorem galoisDescend_id
    (hid : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      _root_.AlgHom.id L (L ⊗[k] A) (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (_root_.AlgHom.id L (L ⊗[k] A) x) :=
      fun _ _ ↦ rfl) :
    (_root_.AlgHom.id L (L ⊗[k] A)).galoisDescend hid = _root_.AlgHom.id k A := by
  let _ := Module.addCommMonoidToAddCommGroup k (M := A)
  ext a
  apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
  simp

/-- Galois descent of `L`-algebra homomorphisms commutes with composition. -/
theorem galoisDescend_comp (G : L ⊗[k] B →ₐ[L] L ⊗[k] C) (F : L ⊗[k] A →ₐ[L] L ⊗[k] B)
    (hG : ∀ (σ : L ≃ₐ[k] L) (y : L ⊗[k] B),
      G (TensorProduct.map σ.toLinearMap _root_.LinearMap.id y) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (G y))
    (hF : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      F (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (F x))
    (hGF : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      (G.comp F) (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id ((G.comp F) x) :=
      fun σ x ↦ by simp [hF σ x, hG σ (F x)]) :
    (G.comp F).galoisDescend hGF = (G.galoisDescend hG).comp (F.galoisDescend hF) := by
  let _ := Module.addCommMonoidToAddCommGroup k (M := C)
  ext a
  apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
  simp

/-- Descending the scalar extension `Algebra.TensorProduct.map (AlgHom.id L L) f` of a `k`-algebra
homomorphism `f : A →ₐ[k] B` recovers `f`. -/
@[scoped simp, scoped grind =]
theorem galoisDescend_map (f : A →ₐ[k] B)
    (hf : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      Algebra.TensorProduct.map (_root_.AlgHom.id L L) f
          (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id
          (Algebra.TensorProduct.map (_root_.AlgHom.id L L) f x) :=
      fun σ x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul l a => simp
        | add x y hx hy => simp only [map_add, hx, hy]) :
    (Algebra.TensorProduct.map (_root_.AlgHom.id L L) f).galoisDescend hf = f := by
  let _ := Module.addCommMonoidToAddCommGroup k (M := B)
  ext a
  apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
  simp

end Semiring

section Ring

variable {k L A B : Type*} [Field k] [Field L] [Algebra k L] [IsGalois k L]
  [Ring A] [Ring B] [Algebra k A] [Algebra k B]

private theorem coe_eq_lTensor_galoisDescend (F : L ⊗[k] A →ₐ[L] L ⊗[k] B)
    (hF : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      F (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (F x)) :
    (F : L ⊗[k] A → L ⊗[k] B) = (F.galoisDescend hF).toLinearMap.lTensor L := by
  ext x
  exact (DFunLike.congr_fun (F.map_galoisDescend hF) x).symm.trans
    ((F.galoisDescend hF).lTensor_toLinearMap_apply L x).symm

/-- Over a Galois extension `L / k` and ring `k`-algebras `A` and `B`, the descended `k`-algebra
homomorphism `F.galoisDescend hF` is injective if and only if `F` is injective. -/
theorem galoisDescend_injective_iff (F : L ⊗[k] A →ₐ[L] L ⊗[k] B)
    (hF : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      F (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (F x)) :
    Function.Injective (F.galoisDescend hF) ↔ Function.Injective F := by
  rw [coe_eq_lTensor_galoisDescend F hF]
  exact (Module.FaithfullyFlat.lTensor_injective_iff_injective k L
    (F.galoisDescend hF).toLinearMap).symm

/-- Over a Galois extension `L / k` and ring `k`-algebras `A` and `B`, the descended `k`-algebra
homomorphism `F.galoisDescend hF` is surjective if and only if `F` is surjective. -/
theorem galoisDescend_surjective_iff (F : L ⊗[k] A →ₐ[L] L ⊗[k] B)
    (hF : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      F (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (F x)) :
    Function.Surjective (F.galoisDescend hF) ↔ Function.Surjective F := by
  rw [coe_eq_lTensor_galoisDescend F hF]
  exact (Module.FaithfullyFlat.lTensor_surjective_iff_surjective k L
    (F.galoisDescend hF).toLinearMap).symm

/-- Over a Galois extension `L / k` and ring `k`-algebras `A` and `B`, the descended `k`-algebra
homomorphism `F.galoisDescend hF` is bijective if and only if `F` is bijective. -/
theorem galoisDescend_bijective_iff (F : L ⊗[k] A →ₐ[L] L ⊗[k] B)
    (hF : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      F (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (F x)) :
    Function.Bijective (F.galoisDescend hF) ↔ Function.Bijective F := by
  rw [Function.Bijective, Function.Bijective, galoisDescend_injective_iff F hF,
    galoisDescend_surjective_iff F hF]

end Ring

end AlgHom

/-! ### Galois descent of algebra equivalences -/

namespace AlgEquiv

section SymmEquivariance

variable {k L A B : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]
  [Semiring A] [Semiring B] [Algebra k A] [Algebra k B]

/-- If an `L`-algebra equivalence `E : L ⊗[k] A ≃ₐ[L] L ⊗[k] B` commutes with the scalar-factor
automorphism action, then its inverse `E.symm` automatically commutes with that action. -/
theorem symm_map_eq (E : L ⊗[k] A ≃ₐ[L] L ⊗[k] B)
    (hE : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      E (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (E x))
    (σ : L ≃ₐ[k] L) (y : L ⊗[k] B) :
    E.symm (TensorProduct.map σ.toLinearMap _root_.LinearMap.id y) =
      TensorProduct.map σ.toLinearMap _root_.LinearMap.id (E.symm y) := by
  apply E.injective
  rw [E.apply_symm_apply, hE σ (E.symm y), E.apply_symm_apply]

end SymmEquivariance

section GaloisDescent

variable {k L A B C : Type*} [Field k] [Field L] [Algebra k L] [IsGalois k L]
  [Semiring A] [Semiring B] [Semiring C] [Algebra k A] [Algebra k B] [Algebra k C]

/-- Galois descent of an `L`-algebra equivalence `E : L ⊗[k] A ≃ₐ[L] L ⊗[k] B` commuting with the
scalar-factor Galois action along a Galois extension `L / k`, without commutativity assumptions on
`A` or `B`. -/
noncomputable def galoisDescend (E : L ⊗[k] A ≃ₐ[L] L ⊗[k] B)
    (hE : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      E (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (E x)) :
    A ≃ₐ[k] B :=
  _root_.AlgEquiv.ofAlgHom
    (E.toAlgHom.galoisDescend hE)
    (E.symm.toAlgHom.galoisDescend (symm_map_eq E hE))
    (by
      let _ := Module.addCommMonoidToAddCommGroup k (M := B)
      ext b
      apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
      exact (E.toAlgHom.one_tmul_galoisDescend hE _).trans
        ((congrArg E (E.symm.toAlgHom.one_tmul_galoisDescend (symm_map_eq E hE) b)).trans
          (E.apply_symm_apply (1 ⊗ₜ[k] b))))
    (by
      let _ := Module.addCommMonoidToAddCommGroup k (M := A)
      ext a
      apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
      exact (E.symm.toAlgHom.one_tmul_galoisDescend (symm_map_eq E hE) _).trans
        ((congrArg E.symm (E.toAlgHom.one_tmul_galoisDescend hE a)).trans
          (E.symm_apply_apply (1 ⊗ₜ[k] a))))

/-- Explicit characterization of `PaperLib.AlgEquiv.galoisDescend` in terms of
`AlgEquiv.ofAlgHom` on the descended forward and inverse `AlgHom`s. -/
theorem galoisDescend_def (E : L ⊗[k] A ≃ₐ[L] L ⊗[k] B)
    (hE : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      E (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (E x))
    (a : A) :
    galoisDescend E hE a = E.toAlgHom.galoisDescend hE a := by
  rfl

/-- The underlying `k`-algebra homomorphism of `galoisDescend E hE` is the `AlgHom` Galois descent
of `E.toAlgHom`. -/
@[simp, grind =]
theorem toAlgHom_galoisDescend (E : L ⊗[k] A ≃ₐ[L] L ⊗[k] B)
    (hE : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      E (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (E x)) :
    (galoisDescend E hE).toAlgHom = E.toAlgHom.galoisDescend hE := by
  rfl

/-- The descended `k`-algebra equivalence is characterized on `1 ⊗ₜ a` by
`(1 : L) ⊗ₜ (galoisDescend E hE a) = E (1 ⊗ₜ a)`. -/
@[simp, grind =]
theorem one_tmul_galoisDescend (E : L ⊗[k] A ≃ₐ[L] L ⊗[k] B)
    (hE : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      E (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (E x))
    (a : A) :
    (1 : L) ⊗ₜ[k] galoisDescend E hE a = E (1 ⊗ₜ[k] a) := by
  simpa only [← _root_.AlgEquiv.coe_toAlgHom, toAlgHom_galoisDescend] using
    E.toAlgHom.one_tmul_galoisDescend hE a

/-- Extending scalars of `galoisDescend E hE` via `Algebra.TensorProduct.congr` recovers `E`. -/
@[simp, grind =]
theorem congr_galoisDescend (E : L ⊗[k] A ≃ₐ[L] L ⊗[k] B)
    (hE : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      E (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (E x)) :
    Algebra.TensorProduct.congr (_root_.AlgEquiv.refl : L ≃ₐ[L] L) (galoisDescend E hE) = E := by
  ext x
  exact DFunLike.congr_fun (E.toAlgHom.map_galoisDescend hE) x

/-- The inverse of a Galois-descended `k`-algebra equivalence is the Galois descent of `E.symm`. -/
@[simp, grind =]
theorem symm_galoisDescend (E : L ⊗[k] A ≃ₐ[L] L ⊗[k] B)
    (hE : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      E (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (E x)) :
    (galoisDescend E hE).symm = galoisDescend E.symm (symm_map_eq E hE) := by
  rfl

/-- Galois descent of the identity `L`-algebra equivalence on `L ⊗[k] A` is `AlgEquiv.refl`. -/
@[simp, grind =]
theorem galoisDescend_refl
    (hrefl : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      (_root_.AlgEquiv.refl : L ⊗[k] A ≃ₐ[L] L ⊗[k] A)
          (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (_root_.AlgEquiv.refl x) :=
      fun _ _ ↦ rfl) :
    galoisDescend (_root_.AlgEquiv.refl : L ⊗[k] A ≃ₐ[L] L ⊗[k] A) hrefl =
      _root_.AlgEquiv.refl := by
  let _ := Module.addCommMonoidToAddCommGroup k (M := A)
  ext a
  apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
  simp

/-- Galois descent of `L`-algebra equivalences respects transitivity. -/
theorem galoisDescend_trans (E₁ : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) (E₂ : L ⊗[k] B ≃ₐ[L] L ⊗[k] C)
    (hE₁ : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      E₁ (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (E₁ x))
    (hE₂ : ∀ (σ : L ≃ₐ[k] L) (y : L ⊗[k] B),
      E₂ (TensorProduct.map σ.toLinearMap _root_.LinearMap.id y) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id (E₂ y))
    (hE₁₂ : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      (E₁.trans E₂) (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id ((E₁.trans E₂) x) :=
      fun σ x ↦ by simp [hE₁ σ x, hE₂ σ (E₁ x)]) :
    galoisDescend (E₁.trans E₂) hE₁₂ = (galoisDescend E₁ hE₁).trans (galoisDescend E₂ hE₂) := by
  let _ := Module.addCommMonoidToAddCommGroup k (M := C)
  ext a
  apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
  simp

/-- Descending the scalar extension `Algebra.TensorProduct.congr AlgEquiv.refl e` of a `k`-algebra
equivalence `e : A ≃ₐ[k] B` recovers `e`. -/
@[simp, grind =]
theorem galoisDescend_congr (e : A ≃ₐ[k] B)
    (he : ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
      Algebra.TensorProduct.congr (_root_.AlgEquiv.refl : L ≃ₐ[L] L) e
          (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id
          (Algebra.TensorProduct.congr (_root_.AlgEquiv.refl : L ≃ₐ[L] L) e x) :=
      fun σ x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul l a => simp
        | add x y hx hy => simp only [map_add, hx, hy]) :
    galoisDescend (Algebra.TensorProduct.congr (_root_.AlgEquiv.refl : L ≃ₐ[L] L) e) he = e := by
  let _ := Module.addCommMonoidToAddCommGroup k (M := B)
  ext a
  apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
  simp

/-- Over a Galois extension `L / k`, an `L`-algebra equivalence `E : L ⊗[k] A ≃ₐ[L] L ⊗[k] B` is
the scalar extension of a unique `k`-algebra equivalence `e : A ≃ₐ[k] B` if and only if `E`
commutes with the scalar-factor Galois action. -/
theorem existsUnique_congr_eq_iff (E : L ⊗[k] A ≃ₐ[L] L ⊗[k] B) :
    (∃! e : A ≃ₐ[k] B,
        Algebra.TensorProduct.congr (_root_.AlgEquiv.refl : L ≃ₐ[L] L) e = E) ↔
      ∀ (σ : L ≃ₐ[k] L) (x : L ⊗[k] A),
        E (TensorProduct.map σ.toLinearMap _root_.LinearMap.id x) =
          TensorProduct.map σ.toLinearMap _root_.LinearMap.id (E x) := by
  constructor
  · rintro ⟨e, rfl, -⟩ σ x
    exact TauCeti.ScalarAut.baseChangeMap_smul e.toAlgHom σ x
  · intro hE
    let _ := Module.addCommMonoidToAddCommGroup k (M := B)
    refine ⟨galoisDescend E hE, congr_galoisDescend E hE, fun e he ↦ ?_⟩
    ext a
    apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap k L).injective
    have h := DFunLike.congr_fun he (1 ⊗ₜ[k] a)
    simpa using h.trans (one_tmul_galoisDescend E hE a).symm

end GaloisDescent

end AlgEquiv

/-! ### Galois descent of subalgebras, left ideals, and two-sided ideals -/

namespace Subalgebra

section GaloisDescent

variable {k L A : Type*} [Field k] [Field L] [Algebra k L] [IsGalois k L]
  [Ring A] [Algebra k A]

/-- **Galois descent of subalgebras.** Over a Galois extension `L / k` and a (not necessarily
commutative) ring `k`-algebra `A`, a Galois-stable `L`-subalgebra `S ≤ L ⊗[k] A` is the base change
of its preimage `(S.restrictScalars k).comap includeRight` in `A`. -/
theorem baseChange_comap_eq_of_forall_map_mem (S : _root_.Subalgebra L (L ⊗[k] A))
    (hS : ∀ σ : L ≃ₐ[k] L, ∀ x ∈ S,
      TensorProduct.map σ.toLinearMap _root_.LinearMap.id x ∈ S) :
    ((S.restrictScalars k).comap
      (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A))).baseChange L = S := by
  apply _root_.Subalgebra.toSubmodule_injective
  rw [_root_.Subalgebra.toSubmodule_baseChange]
  have hcomap : _root_.Subalgebra.toSubmodule
      ((S.restrictScalars k).comap
        (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A))) =
      ((_root_.Subalgebra.toSubmodule S).restrictScalars k).comap (TensorProduct.mk k L A 1) := rfl
  rw [hcomap]
  exact (_root_.Subalgebra.toSubmodule S).baseChange_comap_eq_of_forall_map_mem hS

/-- Along a Galois extension `L / k`, an `L`-subalgebra `S ≤ L ⊗[k] A` is the scalar extension of a
unique `k`-subalgebra `C ≤ A` if and only if `S` is stable under the scalar-factor Galois action. -/
theorem existsUnique_baseChange_eq_iff_forall_map_mem (S : _root_.Subalgebra L (L ⊗[k] A)) :
    (∃! C : _root_.Subalgebra k A, C.baseChange L = S) ↔
      ∀ σ : L ≃ₐ[k] L, ∀ x ∈ S,
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id x ∈ S := by
  constructor
  · rintro ⟨C, rfl, -⟩ σ x hx
    change TensorProduct.map σ.toLinearMap _root_.LinearMap.id x ∈
      _root_.Subalgebra.toSubmodule (C.baseChange L)
    rw [_root_.Subalgebra.toSubmodule_baseChange]
    exact (_root_.Subalgebra.toSubmodule C).map_mem_baseChange σ.toLinearMap
      (by rwa [← _root_.Subalgebra.toSubmodule_baseChange])
  · intro hS
    refine ⟨(S.restrictScalars k).comap
        (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A)),
      baseChange_comap_eq_of_forall_map_mem S hS, fun C hC ↦ ?_⟩
    apply _root_.Subalgebra.toSubmodule_injective
    apply Submodule.baseChange_injective (A := L)
    rw [← _root_.Subalgebra.toSubmodule_baseChange, ← _root_.Subalgebra.toSubmodule_baseChange, hC,
      baseChange_comap_eq_of_forall_map_mem S hS]

end GaloisDescent

end Subalgebra

namespace Ideal

section FieldExtension

variable {k L A : Type*} [Field k] [Field L] [Algebra k L] [Ring A] [Algebra k A]

private theorem restrictScalars_rightTensorIdeal (I : _root_.Ideal A) :
    (I.rightTensorIdeal k L).restrictScalars L = (I.restrictScalars k).baseChange L := by
  ext x
  simp [_root_.Ideal.mem_rightTensorIdeal_iff, Submodule.baseChange,
    _root_.LinearMap.baseChange_eq_lTensor]

/-- Over a field extension `L / k`, pulling back the extended left ideal `I.rightTensorIdeal k L`
along `Algebra.TensorProduct.includeRight` recovers `I` for any (not necessarily commutative) ring
`k`-algebra `A`. -/
@[scoped simp, scoped grind =]
theorem comap_includeRight_rightTensorIdeal (I : _root_.Ideal A) :
    _root_.Ideal.comap
        (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A) : A →+* L ⊗[k] A)
        (I.rightTensorIdeal k L) = I := by
  refine le_antisymm (fun a ha ↦ ?_) ((_root_.Ideal.rightTensorIdeal_le_iff k L).mp le_rfl)
  have hmem : (1 : L) ⊗ₜ[k] a ∈ (I.restrictScalars k).baseChange L := by
    rw [← restrictScalars_rightTensorIdeal]
    exact ha
  have hspan : Submodule.span k {a} ≤ I.restrictScalars k := by
    rw [← Submodule.baseChange_le_iff (A := L), Submodule.baseChange_le_iff_le_comap,
      Submodule.span_singleton_le_iff_mem]
    exact hmem
  exact (Submodule.span_singleton_le_iff_mem a (I.restrictScalars k)).mp hspan

/-- Extending left ideals of a ring `k`-algebra `A` to `L ⊗[k] A` along a field extension `L / k`
is injective. -/
theorem rightTensorIdeal_injective :
    Function.Injective
      (_root_.Ideal.rightTensorIdeal k L : _root_.Ideal A → _root_.Ideal (L ⊗[k] A)) :=
  Function.LeftInverse.injective comap_includeRight_rightTensorIdeal

end FieldExtension

section GaloisDescent

variable {k L A : Type*} [Field k] [Field L] [Algebra k L] [IsGalois k L]
  [Ring A] [Algebra k A]

/-- **Galois descent of left ideals.** Along a Galois extension `L / k`, a Galois-stable left ideal
`J` of `L ⊗[k] A` equals the right tensor ideal generated by its preimage in `A` along
`includeRight`. -/
theorem rightTensorIdeal_comap_eq_of_forall_map_mem (J : _root_.Ideal (L ⊗[k] A))
    (hJ : ∀ σ : L ≃ₐ[k] L, ∀ x ∈ J,
      TensorProduct.map σ.toLinearMap _root_.LinearMap.id x ∈ J) :
    (_root_.Ideal.comap (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A)).toRingHom
      J).rightTensorIdeal k L = J := by
  let I := _root_.Ideal.comap
    (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A)).toRingHom J
  have hI : I.restrictScalars k =
      ((J.restrictScalars L).restrictScalars k).comap (TensorProduct.mk k L A 1) := rfl
  have hsub : (I.rightTensorIdeal k L).restrictScalars L = J.restrictScalars L := by
    rw [restrictScalars_rightTensorIdeal, hI]
    exact (J.restrictScalars L).baseChange_comap_eq_of_forall_map_mem hJ
  ext x
  exact SetLike.ext_iff.mp hsub x

/-- Along a Galois extension `L / k`, a left ideal `J` of `L ⊗[k] A` is the scalar extension
`I.rightTensorIdeal k L` of a unique left ideal `I` of `A` if and only if `J` is stable under the
scalar-factor Galois action. -/
theorem existsUnique_rightTensorIdeal_eq_iff (J : _root_.Ideal (L ⊗[k] A)) :
    (∃! I : _root_.Ideal A, I.rightTensorIdeal k L = J) ↔
      ∀ σ : L ≃ₐ[k] L, ∀ x ∈ J,
        TensorProduct.map σ.toLinearMap _root_.LinearMap.id x ∈ J := by
  constructor
  · rintro ⟨I, rfl, -⟩ σ x hx
    change TensorProduct.map σ.toLinearMap _root_.LinearMap.id x ∈
      (I.rightTensorIdeal k L).restrictScalars L
    rw [restrictScalars_rightTensorIdeal]
    exact (I.restrictScalars k).map_mem_baseChange σ.toLinearMap
      (by rwa [← restrictScalars_rightTensorIdeal])
  · intro hJ
    refine ⟨_root_.Ideal.comap
        (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A)).toRingHom J,
      rightTensorIdeal_comap_eq_of_forall_map_mem J hJ, fun I hI ↦ ?_⟩
    exact rightTensorIdeal_injective
      (hI.trans (rightTensorIdeal_comap_eq_of_forall_map_mem J hJ).symm)

/-- Under Galois descent along `L / k`, a Galois-stable left ideal `J` of `L ⊗[k] A` is two-sided in
`L ⊗[k] A` if and only if its descended left ideal `J.comap includeRight` is two-sided in `A`. -/
theorem isTwoSided_comap_includeRight_iff (J : _root_.Ideal (L ⊗[k] A))
    (hJ : ∀ σ : L ≃ₐ[k] L, ∀ x ∈ J,
      TensorProduct.map σ.toLinearMap _root_.LinearMap.id x ∈ J) :
    (_root_.Ideal.comap (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := A)).toRingHom
      J).IsTwoSided ↔ J.IsTwoSided := by
  constructor
  · intro hI
    rw [← rightTensorIdeal_comap_eq_of_forall_map_mem J hJ,
      ← _root_.Ideal.ker_tensorProduct_map_id_quotient]
    infer_instance
  · intro hJ2
    infer_instance

end GaloisDescent

end Ideal

/-! ### Quadratic finite-field sharpness and non-vacuity -/

namespace GaloisDescent

section GaloisFieldWitnesses

private theorem exists_galoisField_two_two_not_mem_range :
    ∃ α : GaloisField 2 2, α ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 2)) ∧
      ∃ σ : GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2, σ α ≠ α := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by decide)
  have htop : (⊤ : Submodule (ZMod 2) (GaloisField 2 2)) ≠
      _root_.LinearMap.range (Algebra.linearMap (ZMod 2) (GaloisField 2 2)) := fun heq ↦ by
    have h1 : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (GaloisField 2 2)) = 2 := by
      rw [finrank_top, hfin]
    have h2 : Module.finrank (ZMod 2)
        (_root_.LinearMap.range (Algebra.linearMap (ZMod 2) (GaloisField 2 2))) = 1 := by
      rw [_root_.LinearMap.finrank_range_of_inj (algebraMap (ZMod 2) (GaloisField 2 2)).injective,
        Module.finrank_self]
    rw [heq] at h1
    omega
  obtain ⟨α, -, hα⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr htop.symm)
  have hnotfix : ¬ ∀ σ : GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2, σ α = α := by
    rwa [← InfiniteGalois.mem_range_algebraMap_iff_fixed]
  push Not at hnotfix
  exact ⟨α, hα, hnotfix⟩

private noncomputable def galoisFieldProdProjFst :
    GaloisField 2 2 ⊗[ZMod 2] (ZMod 2 × ZMod 2) →ₗ[GaloisField 2 2] GaloisField 2 2 :=
  _root_.LinearMap.liftBaseChange (GaloisField 2 2)
    ((Algebra.linearMap (ZMod 2) (GaloisField 2 2)).comp
      (_root_.LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)))

private noncomputable def galoisFieldProdProjSnd :
    GaloisField 2 2 ⊗[ZMod 2] (ZMod 2 × ZMod 2) →ₗ[GaloisField 2 2] GaloisField 2 2 :=
  _root_.LinearMap.liftBaseChange (GaloisField 2 2)
    ((Algebra.linearMap (ZMod 2) (GaloisField 2 2)).comp
      (_root_.LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)))

/-- Over the quadratic Galois extension `GaloisField 2 2 / ZMod 2`, there exists a proper nontrivial
`1`-dimensional `GaloisField 2 2`-subspace `W` of `GaloisField 2 2 ⊗[ZMod 2] (ZMod 2 × ZMod 2)`
spanned by `1 ⊗ₜ (1, 0) + α ⊗ₜ (0, 1)` (`α ∉ ZMod 2`) that is not Galois-stable and therefore
admits no `ZMod 2`-subspace `p` with `p.baseChange (GaloisField 2 2) = W`. -/
theorem exists_galoisField_not_exists_baseChange_eq :
    ∃ α : GaloisField 2 2,
      α ∉ Set.range (algebraMap (ZMod 2) (GaloisField 2 2)) ∧
      let W : Submodule (GaloisField 2 2)
          (GaloisField 2 2 ⊗[ZMod 2] (ZMod 2 × ZMod 2)) :=
        Submodule.span (GaloisField 2 2)
          {(1 : GaloisField 2 2) ⊗ₜ[ZMod 2] ((1, 0) : ZMod 2 × ZMod 2) +
            α ⊗ₜ[ZMod 2] ((0, 1) : ZMod 2 × ZMod 2)}
      ⊥ < W ∧ W < ⊤ ∧
      ¬ ∃ p : Submodule (ZMod 2) (ZMod 2 × ZMod 2),
        p.baseChange (GaloisField 2 2) = W := by
  obtain ⟨α, hα, σ, hσα⟩ := exists_galoisField_two_two_not_mem_range
  refine ⟨α, hα, ?_⟩
  set w : GaloisField 2 2 ⊗[ZMod 2] (ZMod 2 × ZMod 2) :=
    (1 : GaloisField 2 2) ⊗ₜ (1, 0) + α ⊗ₜ (0, 1)
  set W : Submodule (GaloisField 2 2) (GaloisField 2 2 ⊗[ZMod 2] (ZMod 2 × ZMod 2)) :=
    Submodule.span (GaloisField 2 2) {w}
  have hπ₁w : galoisFieldProdProjFst w = 1 := by simp [galoisFieldProdProjFst, w]
  have hπ₂w : galoisFieldProdProjSnd w = α := by simp [galoisFieldProdProjSnd, w]
  have hw_ne : w ≠ 0 := fun hw0 ↦
    one_ne_zero (hπ₁w.symm.trans (by rw [hw0, map_zero]))
  refine ⟨bot_lt_iff_ne_bot.mpr fun hbot ↦ hw_ne ?_, ?_, ?_⟩
  · have hmem : w ∈ W := Submodule.subset_span rfl
    rwa [hbot, Submodule.mem_bot] at hmem
  · refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have hmem : ((1 : GaloisField 2 2) ⊗ₜ[ZMod 2] ((0, 1) : ZMod 2 × ZMod 2)) ∈ W := by
      rw [htop]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc1 : c = 0 := by
      have h := congrArg galoisFieldProdProjFst hc
      rw [map_smul, hπ₁w, smul_eq_mul, mul_one] at h
      simpa [galoisFieldProdProjFst] using h
    have hc2 : c * α = 1 := by
      have h := congrArg galoisFieldProdProjSnd hc
      rw [map_smul, hπ₂w, smul_eq_mul] at h
      simpa [galoisFieldProdProjSnd] using h
    exact zero_ne_one ((zero_mul α).symm.trans (hc1 ▸ hc2))
  · rintro ⟨p, hp⟩
    have hw_mem : w ∈ p.baseChange (GaloisField 2 2) := hp ▸ Submodule.subset_span rfl
    have hσw_mem : TensorProduct.map σ.toLinearMap _root_.LinearMap.id w ∈ W :=
      hp ▸ p.map_mem_baseChange σ.toLinearMap hw_mem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hσw_mem
    have hc1 : c = 1 := by
      have h := congrArg galoisFieldProdProjFst hc
      rw [map_smul, hπ₁w, smul_eq_mul, mul_one] at h
      simpa [galoisFieldProdProjFst, w] using h
    have hc2 : c * α = σ α := by
      have h := congrArg galoisFieldProdProjSnd hc
      rw [map_smul, hπ₂w, smul_eq_mul] at h
      simpa [galoisFieldProdProjSnd, w] using h
    exact hσα (((one_mul α).symm.trans (hc1 ▸ hc2)).symm)

private theorem galoisField_rightTensorIdeal_witness :
    let J : _root_.Ideal (GaloisField 2 2 ⊗[ZMod 2] (ZMod 2 × ZMod 2)) :=
      (_root_.Ideal.span {((1, 0) : ZMod 2 × ZMod 2)} :
        _root_.Ideal (ZMod 2 × ZMod 2)).rightTensorIdeal (ZMod 2) (GaloisField 2 2)
    (∀ σ : GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2,
      ∀ x ∈ J, TensorProduct.map σ.toLinearMap _root_.LinearMap.id x ∈ J) ∧
      ⊥ < J ∧ J < ⊤ := by
  intro J
  let I : _root_.Ideal (ZMod 2 × ZMod 2) := _root_.Ideal.span {(1, 0)}
  have hJ : J = I.rightTensorIdeal (ZMod 2) (GaloisField 2 2) := rfl
  refine ⟨(Ideal.existsUnique_rightTensorIdeal_eq_iff J).mp
      ⟨I, hJ.symm, fun _ h ↦ Ideal.rightTensorIdeal_injective (h.trans hJ)⟩, ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
    have hmem : (1 : GaloisField 2 2) ⊗ₜ[ZMod 2] ((1, 0) : ZMod 2 × ZMod 2) ∈ J :=
      _root_.Ideal.includeRight_mem_rightTensorIdeal (ZMod 2) (GaloisField 2 2)
        (_root_.Ideal.subset_span rfl)
    rw [← hbot, _root_.Ideal.mem_bot] at hmem
    have h1 : galoisFieldProdProjFst ((1 : GaloisField 2 2) ⊗ₜ[ZMod 2] (1, 0)) = 1 := by
      simp [galoisFieldProdProjFst]
    rw [hmem, map_zero] at h1
    exact zero_ne_one h1
  · refine lt_of_le_of_ne le_top fun htop ↦ ?_
    let ev₂ : GaloisField 2 2 ⊗[ZMod 2] (ZMod 2 × ZMod 2) →ₐ[GaloisField 2 2] GaloisField 2 2 :=
      Algebra.TensorProduct.productLeftAlgHom
        (_root_.AlgHom.id (GaloisField 2 2) (GaloisField 2 2))
        ((Algebra.ofId (ZMod 2) (GaloisField 2 2)).comp
          (_root_.AlgHom.snd (ZMod 2) (ZMod 2) (ZMod 2)))
    have hle : J ≤ RingHom.ker ev₂.toRingHom := by
      rw [hJ, _root_.Ideal.rightTensorIdeal_le_iff, _root_.Ideal.span_le]
      rintro _ rfl
      simp [ev₂]
    have h1 : (1 : GaloisField 2 2 ⊗[ZMod 2] (ZMod 2 × ZMod 2)) ∈ J := by rw [htop]; trivial
    exact one_ne_zero ((map_one ev₂).symm.trans (hle h1))

end GaloisFieldWitnesses

end GaloisDescent

end PaperLib

end

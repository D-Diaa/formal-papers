/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Submodule.FixedSubmodule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.LinearAlgebra.FixedSubmodule.BaseChange

import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.LinearAlgebra.LinearMap.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar Extension, Flatness, Split Coboundaries, and Faithfully Flat Descent of Fixed Submodules

Let `R` be a commutative semiring or ring, `A` an `R`-algebra, and `f : M →ₗ[R] M` an `R`-linear
endomorphism. Extending the fixed-submodule inclusion `M^f ↪ M` along `A ⊗[R] (-)` yields
`LinearMap.fixedSubmoduleBaseChange f A : A ⊗[R] f.fixedSubmodule →ₗ[A]
(f.baseChange A).fixedSubmodule`.
This module develops functoriality, unconditional coinvariant base change, sharp injectivity and
isomorphism criteria across flat and non-flat algebras, faithfully flat descent, and arithmetic
counterexamples and witnesses, all proved unconditionally under standard Lean axioms:

1. **Functoriality and coinvariant base change**:
   ambient range and surjectivity characterization of `fixedSubmoduleBaseChange`, naturality along
   intertwining linear maps `PaperLib.LinearMap.fixedSubmoduleMap_comp_fixedSubmoduleBaseChange`,
   compatibility with binary products via `TensorProduct.prodRight`, scalar-tower transitivity along
   `R → A → B` via `TensorProduct.AlgebraTensorModule.cancelBaseChange`, and unconditional
   coinvariant base change `PaperLib.LinearMap.coinvariantBaseChangeEquiv`.
2. **Injectivity and isomorphism criteria**:
   three injectivity criteria (`Module.Flat R A`, `Module.Flat R (M ⧸ f.fixedSubmodule)`, or an
   `R`-linear retraction `r : M →ₗ[R] f.fixedSubmodule` giving an explicit `A`-linear left inverse
   `PaperLib.LinearMap.fixedSubmoduleBaseChangeRetractionOfLeftInverse`), flat-algebra isomorphism
   `PaperLib.LinearMap.fixedSubmoduleBaseChangeEquivOfFlat`, non-flat-algebra surjectivity and
   isomorphisms under flat coinvariants
   (`PaperLib.LinearMap.fixedSubmoduleBaseChangeEquivOfFlatCoinvariant`) or split coboundary
   ranges (`PaperLib.LinearMap.fixedSubmoduleBaseChangeEquivOfSplit`), and the constructive
   choice-free idempotent specialization
   `PaperLib.LinearMap.fixedSubmoduleBaseChangeEquivOfIsIdempotentElem` valid over arbitrary
   commutative semirings without flatness.
3. **Faithfully flat descent**:
   reflection of pure-tensor fixed-vector membership
   `PaperLib.LinearMap.one_tmul_mem_fixedSubmodule_baseChange_iff`, vanishing and identity
   characterizations (`PaperLib.LinearMap.fixedSubmodule_baseChange_eq_bot_iff`,
   `PaperLib.LinearMap.fixedSubmodule_baseChange_eq_top_iff`,
   `PaperLib.LinearMap.baseChange_eq_id_iff`), inclusion and equality descent
   (`PaperLib.LinearMap.fixedSubmodule_baseChange_le_iff`,
   `PaperLib.LinearMap.fixedSubmodule_baseChange_eq_iff`), and direct-sum invariant–coboundary
   splitting descent `PaperLib.LinearMap.isCompl_fixedSubmodule_range_sub_id_baseChange_iff`.
4. **Sharpness counterexamples and torsion witnesses**:
   non-injectivity of `fixedSubmoduleBaseChange` for `-id` on `ZMod 4` along `ℤ → ZMod 2`,
   non-surjectivity for `3 • id` on `ℤ` along `ℤ → ZMod 2`, and a positive non-flat torsion witness
   for `PaperLib.LinearMap.fixedSubmoduleBaseChangeEquivOfIsIdempotentElem` on `ZMod 4 × ZMod 4`
   along `ℤ → ZMod 2`.

## Main definitions

* `PaperLib.LinearMap.coinvariantBaseChangeEquiv`: unconditional `A`-linear isomorphism
  `A ⊗[R] (M ⧸ range (f - id)) ≃ₗ[A] (A ⊗[R] M) ⧸ range (f.baseChange A - id)`.
* `PaperLib.LinearMap.fixedSubmoduleBaseChangeRetractionOfLeftInverse`: explicit `A`-linear left
  inverse to `f.fixedSubmoduleBaseChange A` induced by a retraction `r : M →ₗ[R] f.fixedSubmodule`.
* `PaperLib.LinearMap.fixedSubmoduleBaseChangeEquivOfIsIdempotentElem`: constructive `A`-linear
  isomorphism for any idempotent endomorphism `e ^ 2 = e` over any commutative semiring `R`.
* `PaperLib.LinearMap.fixedSubmoduleBaseChangeEquivOfFlat`,
  `PaperLib.LinearMap.fixedSubmoduleBaseChangeEquivOfFlatCoinvariant`,
  `PaperLib.LinearMap.fixedSubmoduleBaseChangeEquivOfFlatCoinvariantOfRetraction`,
  `PaperLib.LinearMap.fixedSubmoduleBaseChangeEquivOfSplit`: flat, flat-coinvariant, and split
  base-change equivalences.
* `PaperLib.LinearMap.negOneEndZMod4`, `PaperLib.LinearMap.fstProjZMod4`: arithmetic
  counterexample and idempotent torsion projection endomorphisms on `ZMod 4` and `ZMod 4 × ZMod 4`.

## Main results

* `PaperLib.LinearMap.range_subtype_comp_fixedSubmoduleBaseChange`,
  `PaperLib.LinearMap.baseChange_fixedSubmodule_le`,
  `PaperLib.LinearMap.surjective_fixedSubmoduleBaseChange_iff`,
  `PaperLib.LinearMap.baseChange_intertwine`,
  `PaperLib.LinearMap.fixedSubmoduleMap_comp_fixedSubmoduleBaseChange`,
  `PaperLib.LinearMap.prodRight_intertwine`,
  `PaperLib.LinearMap.fixedSubmoduleCongr_prodRight_comp_fixedSubmoduleBaseChange`,
  `PaperLib.LinearMap.cancelBaseChange_intertwine`,
  `PaperLib.LinearMap.fixedSubmoduleCongr_cancelBaseChange_comp_fixedSubmoduleBaseChange`,
  `PaperLib.LinearMap.range_baseChange_sub_id`: functoriality, products, scalar towers, and
  coboundary base change.
* `PaperLib.LinearMap.injective_fixedSubmoduleBaseChange_iff`,
  `PaperLib.LinearMap.injective_fixedSubmoduleBaseChange_of_flat`,
  `PaperLib.LinearMap.injective_fixedSubmoduleBaseChange_of_flat_quotient`,
  `PaperLib.LinearMap.injective_fixedSubmoduleBaseChange_of_retraction`: injectivity criteria.
* `PaperLib.LinearMap.fixedSubmodule_baseChange_of_flat`,
  `PaperLib.LinearMap.fixedSubmodule_baseChange_of_flat_coinvariant`,
  `PaperLib.LinearMap.surjective_fixedSubmoduleBaseChange_of_flat_coinvariant`,
  `PaperLib.LinearMap.fixedSubmodule_baseChange_of_retraction_range_sub_id`,
  `PaperLib.LinearMap.surjective_fixedSubmoduleBaseChange_of_retraction_range_sub_id`,
  `PaperLib.LinearMap.fixedSubmodule_baseChange_of_isIdempotentElem`: base-change commutation and
  surjectivity criteria.
* `PaperLib.LinearMap.one_tmul_mem_fixedSubmodule_baseChange_iff`,
  `PaperLib.LinearMap.fixedSubmodule_baseChange_eq_bot_iff`,
  `PaperLib.LinearMap.fixedSubmodule_baseChange_eq_top_iff`,
  `PaperLib.LinearMap.baseChange_eq_id_iff`,
  `PaperLib.LinearMap.fixedSubmodule_baseChange_le_iff`,
  `PaperLib.LinearMap.fixedSubmodule_baseChange_eq_iff`,
  `PaperLib.LinearMap.isCompl_fixedSubmodule_range_sub_id_baseChange_iff`: faithfully flat descent.
* `PaperLib.LinearMap.not_injective_fixedSubmoduleBaseChange_negOneEndZMod4`,
  `PaperLib.LinearMap.not_surjective_fixedSubmoduleBaseChange_threeSmulInt`,
  `PaperLib.LinearMap.isIdempotentElem_fstProjZMod4`,
  `PaperLib.LinearMap.nontrivial_fixedSubmodule_fstProjZMod4_baseChange_zmod_two`: sharpness
  counterexamples and positive non-flat torsion witness.

## References

* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press, Ch.
  3, §7, doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [N. Bourbaki, *Commutative algebra. Chapters 1–7*][bourbaki1989b] (1989), Springer-Verlag, Berlin,
  Ch. I, §§2–3, ISBN 3-540-19371-5.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin, Ch. II,
  §3, ISBN 3-540-64243-9, Zbl 0904.00001.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. XVI, §§1–2,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

fixed submodule, base change, scalar extension, flatness, faithfully flat descent, coinvariants
-/

public section

open scoped TensorProduct

namespace PaperLib.LinearMap

open _root_.LinearMap

/-! ### Functoriality, Products, Scalar Towers, and Coinvariant Base Change -/

section RangeAndSurjective

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The ambient image in `A ⊗[R] M` of `f.fixedSubmoduleBaseChange A` equals the scalar-extended
submodule `f.fixedSubmodule.baseChange A`. -/
theorem range_subtype_comp_fixedSubmoduleBaseChange (f : M →ₗ[R] M) (A : Type*) [Semiring A]
    [Algebra R A] :
    range ((f.baseChange A).fixedSubmodule.subtype ∘ₗ f.fixedSubmoduleBaseChange A) =
      f.fixedSubmodule.baseChange A := by
  rw [subtype_comp_fixedSubmoduleBaseChange, ← baseChange_range, Submodule.range_subtype]

/-- Unconditionally over any `R`-algebra `A`, `f.fixedSubmodule.baseChange A` is contained in
`(f.baseChange A).fixedSubmodule`. -/
theorem baseChange_fixedSubmodule_le (f : M →ₗ[R] M) (A : Type*) [Semiring A] [Algebra R A] :
    f.fixedSubmodule.baseChange A ≤ (f.baseChange A).fixedSubmodule := by
  rw [← range_subtype_comp_fixedSubmoduleBaseChange]
  rintro _ ⟨x, rfl⟩
  exact (f.fixedSubmoduleBaseChange A x).2

/-- The canonical comparison `f.fixedSubmoduleBaseChange A` is surjective if and only if
`(f.baseChange A).fixedSubmodule = f.fixedSubmodule.baseChange A`. -/
theorem surjective_fixedSubmoduleBaseChange_iff (f : M →ₗ[R] M) (A : Type*) [Semiring A]
    [Algebra R A] :
    Function.Surjective (f.fixedSubmoduleBaseChange A) ↔
      (f.baseChange A).fixedSubmodule = f.fixedSubmodule.baseChange A := by
  constructor
  · intro hsurj
    refine le_antisymm ?_ (baseChange_fixedSubmodule_le f A)
    intro y hy
    rw [← range_subtype_comp_fixedSubmoduleBaseChange]
    obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  · intro heq y
    have hy : (y : A ⊗[R] M) ∈
        range ((f.baseChange A).fixedSubmodule.subtype ∘ₗ f.fixedSubmoduleBaseChange A) := by
      rw [range_subtype_comp_fixedSubmoduleBaseChange, ← heq]
      exact y.2
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩

end RangeAndSurjective

section NaturalityAndProd

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

/-- Extending an intertwining `R`-linear map `φ ∘ₗ f = g ∘ₗ φ` along `R → A` yields an intertwining
`A`-linear map `φ.baseChange A ∘ₗ f.baseChange A = g.baseChange A ∘ₗ φ.baseChange A`. -/
theorem baseChange_intertwine {φ : M →ₗ[R] N} {f : M →ₗ[R] M} {g : N →ₗ[R] N}
    (hφ : φ ∘ₗ f = g ∘ₗ φ) (A : Type*) [Semiring A] [Algebra R A] :
    φ.baseChange A ∘ₗ f.baseChange A = g.baseChange A ∘ₗ φ.baseChange A := by
  rw [← baseChange_comp, hφ, baseChange_comp]

/-- Naturality of `fixedSubmoduleBaseChange` with respect to intertwining linear maps:
`(φ_A)_fix ∘ κ_{f,A} = κ_{g,A} ∘ (φ_fix)_A`. -/
theorem fixedSubmoduleMap_comp_fixedSubmoduleBaseChange {φ : M →ₗ[R] N} {f : M →ₗ[R] M}
    {g : N →ₗ[R] N} (hφ : φ ∘ₗ f = g ∘ₗ φ) (A : Type*) [Semiring A] [Algebra R A] :
    fixedSubmoduleMap (φ.baseChange A) (baseChange_intertwine hφ A) ∘ₗ
        f.fixedSubmoduleBaseChange A =
      g.fixedSubmoduleBaseChange A ∘ₗ (fixedSubmoduleMap φ hφ).baseChange A := by
  refine TensorProduct.AlgebraTensorModule.ext fun a v ↦ ?_
  apply Subtype.ext
  simp

/-- `TensorProduct.prodRight R A A M N` intertwines `(f.prodMap g).baseChange A` with
`(f.baseChange A).prodMap (g.baseChange A)`. -/
theorem prodRight_intertwine (f : M →ₗ[R] M) (g : N →ₗ[R] N) (A : Type*) [Semiring A]
    [Algebra R A] :
    (TensorProduct.prodRight R A A M N).toLinearMap ∘ₗ (f.prodMap g).baseChange A =
      ((f.baseChange A).prodMap (g.baseChange A)) ∘ₗ
        (TensorProduct.prodRight R A A M N).toLinearMap :=
  TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl

/-- Binary-product compatibility of `fixedSubmoduleBaseChange`: under `TensorProduct.prodRight` and
`fixedSubmoduleProdEquiv`, `(f.prodMap g).fixedSubmoduleBaseChange A` identifies with
`(f.fixedSubmoduleBaseChange A).prodMap (g.fixedSubmoduleBaseChange A)`. -/
theorem fixedSubmoduleCongr_prodRight_comp_fixedSubmoduleBaseChange
    (f : M →ₗ[R] M) (g : N →ₗ[R] N) (A : Type*) [Semiring A] [Algebra R A] :
    (fixedSubmoduleProdEquiv (f.baseChange A) (g.baseChange A)).toLinearMap ∘ₗ
        ((TensorProduct.prodRight R A A M N).fixedSubmoduleCongr
          (prodRight_intertwine f g A)).toLinearMap ∘ₗ
          (f.prodMap g).fixedSubmoduleBaseChange A =
      ((f.fixedSubmoduleBaseChange A).prodMap (g.fixedSubmoduleBaseChange A)) ∘ₗ
        (TensorProduct.prodRight R A A f.fixedSubmodule g.fixedSubmodule).toLinearMap ∘ₗ
          (fixedSubmoduleProdEquiv f g).toLinearMap.baseChange A := by
  refine TensorProduct.AlgebraTensorModule.ext fun a v ↦ ?_
  ext <;> simp

end NaturalityAndProd

section ScalarTower

variable {R A B M : Type*} [CommSemiring R] [CommSemiring A] [Semiring B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [AddCommMonoid M] [Module R M]

/-- `TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M` intertwines
`(f.baseChange A).baseChange B` with `f.baseChange B`. -/
theorem cancelBaseChange_intertwine (f : M →ₗ[R] M) :
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).toLinearMap ∘ₗ
        (f.baseChange A).baseChange B =
      f.baseChange B ∘ₗ
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun b y ↦ ?_
  induction y using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add u v hu hv =>
    simp only [map_add, TensorProduct.tmul_add, hu, hv]

/-- Scalar-tower transitivity of `fixedSubmoduleBaseChange` along `R → A → B`: under
`cancelBaseChange` on `M` and `f.fixedSubmodule`, `(f.baseChange A).fixedSubmoduleBaseChange B ∘ₗ
(f.fixedSubmoduleBaseChange A).baseChange B` coincides with `f.fixedSubmoduleBaseChange B`. -/
theorem fixedSubmoduleCongr_cancelBaseChange_comp_fixedSubmoduleBaseChange (f : M →ₗ[R] M) :
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).fixedSubmoduleCongr
        (cancelBaseChange_intertwine (A := A) (B := B) f)).toLinearMap ∘ₗ
      (f.baseChange A).fixedSubmoduleBaseChange B ∘ₗ
        (f.fixedSubmoduleBaseChange A).baseChange B =
      f.fixedSubmoduleBaseChange B ∘ₗ
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B
          f.fixedSubmodule).toLinearMap := by
  refine TensorProduct.AlgebraTensorModule.ext fun b y ↦ ?_
  induction y using TensorProduct.inductionOn with
  | tmul a v =>
    apply Subtype.ext
    simp [Algebra.smul_def]
  | add u v hu hv =>
    simp only [TensorProduct.tmul_add, map_add, hu, hv]

end ScalarTower

section CoinvariantBaseChange

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Extending scalars commutes with the coboundary submodule `range (f - id)` unconditionally over
any `R`-algebra `A`. -/
theorem range_baseChange_sub_id (f : M →ₗ[R] M) (A : Type*) [Ring A] [Algebra R A] :
    range (f.baseChange A - _root_.LinearMap.id) =
      (range (f - _root_.LinearMap.id)).baseChange A := by
  rw [← baseChange_id (R := R) (A := A) (M := M), ← baseChange_sub, baseChange_range]

/-- **Unconditional coinvariant base change**: canonical `A`-linear isomorphism
$A \otimes_R (M / \mathrm{im}(f - \mathrm{id}_M)) \simeq_A
(A \otimes_R M) / \mathrm{im}(f_A - \mathrm{id}_{A \otimes_R M})$ requiring no flatness,
finite-generation, or periodicity hypothesis. -/
noncomputable def coinvariantBaseChangeEquiv (f : M →ₗ[R] M) (A : Type*) [CommRing A]
    [Algebra R A] :
    A ⊗[R] (M ⧸ range (f - _root_.LinearMap.id)) ≃ₗ[A]
      ((A ⊗[R] M) ⧸ range (f.baseChange A - _root_.LinearMap.id)) :=
  ((f - _root_.LinearMap.id).cokernelBaseChangeEquiv (S := A)).trans
    (Submodule.quotEquivOfEq _ _ (by rw [baseChange_sub, baseChange_id]))

/-- Evaluation of `coinvariantBaseChangeEquiv` on a pure tensor of a scalar and a quotient class. -/
@[simp, grind =]
theorem coinvariantBaseChangeEquiv_tmul_mk (f : M →ₗ[R] M) (A : Type*) [CommRing A] [Algebra R A]
    (a : A) (x : M) :
    coinvariantBaseChangeEquiv f A (a ⊗ₜ[R] Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (a ⊗ₜ[R] x) := by
  simp [coinvariantBaseChangeEquiv]

/-- Evaluation of `(coinvariantBaseChangeEquiv f A).symm` on the quotient class of a pure tensor.
-/
@[simp, grind =]
theorem coinvariantBaseChangeEquiv_symm_mk_tmul (f : M →ₗ[R] M) (A : Type*) [CommRing A]
    [Algebra R A] (a : A) (x : M) :
    (coinvariantBaseChangeEquiv f A).symm (Submodule.Quotient.mk (a ⊗ₜ[R] x)) =
      a ⊗ₜ[R] Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq]
  simp

end CoinvariantBaseChange

/-! ### Injectivity and Isomorphism Criteria for `fixedSubmoduleBaseChange` -/

section InjectivityAndRetraction

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- `f.fixedSubmoduleBaseChange A` is injective if and only if the scalar-extended inclusion
`f.fixedSubmodule.subtype.baseChange A` is injective. -/
theorem injective_fixedSubmoduleBaseChange_iff (f : M →ₗ[R] M) (A : Type*) [Semiring A]
    [Algebra R A] :
    Function.Injective (f.fixedSubmoduleBaseChange A) ↔
      Function.Injective (f.fixedSubmodule.subtype.baseChange A) := by
  rw [← subtype_comp_fixedSubmoduleBaseChange, coe_comp,
    (f.baseChange A).fixedSubmodule.injective_subtype.of_comp_iff]

/-- Over a flat `R`-algebra `A`, `f.fixedSubmoduleBaseChange A` is injective. -/
theorem injective_fixedSubmoduleBaseChange_of_flat (f : M →ₗ[R] M) (A : Type*) [Semiring A]
    [Algebra R A] [Module.Flat R A] :
    Function.Injective (f.fixedSubmoduleBaseChange A) := by
  rw [injective_fixedSubmoduleBaseChange_iff, baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap f.fixedSubmodule.subtype
    f.fixedSubmodule.injective_subtype

/-- Given an `R`-linear left inverse `r : M →ₗ[R] f.fixedSubmodule` to `f.fixedSubmodule.subtype`,
`r.baseChange A ∘ₗ (f.baseChange A).fixedSubmodule.subtype` is an explicit `A`-linear retraction
back to `A ⊗[R] f.fixedSubmodule`. -/
def fixedSubmoduleBaseChangeRetractionOfLeftInverse (f : M →ₗ[R] M)
    (r : M →ₗ[R] f.fixedSubmodule) (A : Type*) [Semiring A] [Algebra R A] :
    (f.baseChange A).fixedSubmodule →ₗ[A] A ⊗[R] f.fixedSubmodule :=
  r.baseChange A ∘ₗ (f.baseChange A).fixedSubmodule.subtype

/-- Applying `fixedSubmoduleBaseChangeRetractionOfLeftInverse` evaluates `r.baseChange A` on the
ambient tensor vector. -/
@[simp, grind =]
theorem fixedSubmoduleBaseChangeRetractionOfLeftInverse_apply (f : M →ₗ[R] M)
    (r : M →ₗ[R] f.fixedSubmodule) (A : Type*) [Semiring A] [Algebra R A]
    (y : (f.baseChange A).fixedSubmodule) :
    fixedSubmoduleBaseChangeRetractionOfLeftInverse f r A y =
      r.baseChange A (y : A ⊗[R] M) := by
  rfl

/-- If `r ∘ₗ f.fixedSubmodule.subtype = id`, then `fixedSubmoduleBaseChangeRetractionOfLeftInverse`
is a left inverse to `f.fixedSubmoduleBaseChange A`. -/
@[simp]
theorem fixedSubmoduleBaseChangeRetractionOfLeftInverse_comp (f : M →ₗ[R] M)
    {r : M →ₗ[R] f.fixedSubmodule} (hr : r ∘ₗ f.fixedSubmodule.subtype = _root_.LinearMap.id)
    (A : Type*) [Semiring A] [Algebra R A] :
    fixedSubmoduleBaseChangeRetractionOfLeftInverse f r A ∘ₗ f.fixedSubmoduleBaseChange A =
      _root_.LinearMap.id := by
  rw [fixedSubmoduleBaseChangeRetractionOfLeftInverse, comp_assoc,
    subtype_comp_fixedSubmoduleBaseChange, ← baseChange_comp, hr, baseChange_id]

/-- Whenever `f.fixedSubmodule.subtype` admits an `R`-linear left inverse `r`,
`f.fixedSubmoduleBaseChange A` is injective for *every* `R`-algebra `A` without flatness. -/
theorem injective_fixedSubmoduleBaseChange_of_retraction (f : M →ₗ[R] M)
    {r : M →ₗ[R] f.fixedSubmodule} (hr : r ∘ₗ f.fixedSubmodule.subtype = _root_.LinearMap.id)
    (A : Type*) [Semiring A] [Algebra R A] :
    Function.Injective (f.fixedSubmoduleBaseChange A) :=
  (injective_fixedSubmoduleBaseChange_iff f A).mpr (baseChange_leftInverse hr).injective

/-- **Constructive idempotent fixed-submodule base-change isomorphism**: for any idempotent
endomorphism `e ^ 2 = e` over a commutative semiring `R` and any `R`-algebra `A`,
`e.fixedSubmoduleBaseChange A` is an `A`-linear isomorphism with explicit inverse induced by `e`,
requiring no flatness or additive inverses. -/
def fixedSubmoduleBaseChangeEquivOfIsIdempotentElem {e : M →ₗ[R] M} (he : IsIdempotentElem e)
    (A : Type*) [Semiring A] [Algebra R A] :
    A ⊗[R] e.fixedSubmodule ≃ₗ[A] (e.baseChange A).fixedSubmodule :=
  LinearEquiv.ofLinearMap (e.fixedSubmoduleBaseChange A)
    (fixedSubmoduleBaseChangeRetractionOfLeftInverse e
      (e.codRestrict e.fixedSubmodule fun x ↦
        mem_fixedSubmodule_iff.mpr (_root_.LinearMap.congr_fun he.eq x)) A)
    (by
      apply _root_.LinearMap.ext
      intro y
      apply Subtype.ext
      have hsub : e.fixedSubmodule.subtype ∘ₗ
          (e.codRestrict e.fixedSubmodule fun x ↦
            mem_fixedSubmodule_iff.mpr (_root_.LinearMap.congr_fun he.eq x)) = e := by
        ext x
        rfl
      rw [comp_apply, id_apply, coe_fixedSubmoduleBaseChange,
        fixedSubmoduleBaseChangeRetractionOfLeftInverse_apply, ← comp_apply,
        ← baseChange_comp, hsub]
      exact y.2)
    (fixedSubmoduleBaseChangeRetractionOfLeftInverse_comp e (by ext x; exact x.2) A)

/-- Underlying linear map of `fixedSubmoduleBaseChangeEquivOfIsIdempotentElem`. -/
theorem fixedSubmoduleBaseChangeEquivOfIsIdempotentElem_def {e : M →ₗ[R] M}
    (he : IsIdempotentElem e) (A : Type*) [Semiring A] [Algebra R A] :
    (fixedSubmoduleBaseChangeEquivOfIsIdempotentElem he A).toLinearMap =
      e.fixedSubmoduleBaseChange A := by
  rfl

/-- Forward application of `fixedSubmoduleBaseChangeEquivOfIsIdempotentElem` equals
`e.fixedSubmoduleBaseChange A`. -/
@[simp, grind =]
theorem fixedSubmoduleBaseChangeEquivOfIsIdempotentElem_apply {e : M →ₗ[R] M}
    (he : IsIdempotentElem e) (A : Type*) [Semiring A] [Algebra R A]
    (x : A ⊗[R] e.fixedSubmodule) :
    fixedSubmoduleBaseChangeEquivOfIsIdempotentElem he A x = e.fixedSubmoduleBaseChange A x := by
  rfl

/-- Inverse application of `fixedSubmoduleBaseChangeEquivOfIsIdempotentElem` applies the
base-changed corestriction of `e` to the ambient tensor vector. -/
@[simp, grind =]
theorem fixedSubmoduleBaseChangeEquivOfIsIdempotentElem_symm_apply {e : M →ₗ[R] M}
    (he : IsIdempotentElem e) (A : Type*) [Semiring A] [Algebra R A]
    (y : (e.baseChange A).fixedSubmodule) :
    (fixedSubmoduleBaseChangeEquivOfIsIdempotentElem he A).symm y =
      (e.codRestrict e.fixedSubmodule fun x ↦
        mem_fixedSubmodule_iff.mpr (_root_.LinearMap.congr_fun he.eq x)).baseChange A
        (y : A ⊗[R] M) := by
  rfl

/-- For any idempotent endomorphism `e ^ 2 = e`, `(e.baseChange A).fixedSubmodule =
e.fixedSubmodule.baseChange A` over every `R`-algebra `A`. -/
theorem fixedSubmodule_baseChange_of_isIdempotentElem {e : M →ₗ[R] M} (he : IsIdempotentElem e)
    (A : Type*) [Semiring A] [Algebra R A] :
    (e.baseChange A).fixedSubmodule = e.fixedSubmodule.baseChange A :=
  (surjective_fixedSubmoduleBaseChange_iff e A).mp
    (fixedSubmoduleBaseChangeEquivOfIsIdempotentElem he A).surjective

end InjectivityAndRetraction

section CommRingIsomorphisms

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- When `M ⧸ f.fixedSubmodule` is flat as an `R`-module, `f.fixedSubmoduleBaseChange A` is
injective for every `R`-algebra `A`. -/
theorem injective_fixedSubmoduleBaseChange_of_flat_quotient (f : M →ₗ[R] M)
    [Module.Flat R (M ⧸ f.fixedSubmodule)] (A : Type*) [Ring A] [Algebra R A] :
    Function.Injective (f.fixedSubmoduleBaseChange A) := by
  rw [injective_fixedSubmoduleBaseChange_iff, baseChange_eq_lTensor]
  exact lTensor_injective_of_exact_of_flat _ f.fixedSubmodule.mkQ_surjective _
    f.fixedSubmodule.injective_subtype (exact_subtype_mkQ f.fixedSubmodule) A

/-- Over a flat `R`-algebra `A`, fixed submodules commute with scalar extension:
`(f.baseChange A).fixedSubmodule = f.fixedSubmodule.baseChange A`. -/
theorem fixedSubmodule_baseChange_of_flat (f : M →ₗ[R] M) (A : Type*) [Ring A] [Algebra R A]
    [Module.Flat R A] :
    (f.baseChange A).fixedSubmodule = f.fixedSubmodule.baseChange A := by
  rw [fixedSubmodule_eq_ker, fixedSubmodule_eq_ker, ← baseChange_id (R := R) (A := A) (M := M),
    ← baseChange_sub, ker_baseChange_of_flat]

/-- **Flat-algebra fixed-submodule isomorphism**: when `A` is flat over `R`,
`f.fixedSubmoduleBaseChange A` is an `A`-linear equivalence
`A ⊗[R] f.fixedSubmodule ≃ₗ[A] (f.baseChange A).fixedSubmodule`. -/
noncomputable def fixedSubmoduleBaseChangeEquivOfFlat (f : M →ₗ[R] M) (A : Type*) [Ring A]
    [Algebra R A] [Module.Flat R A] :
    A ⊗[R] f.fixedSubmodule ≃ₗ[A] (f.baseChange A).fixedSubmodule :=
  LinearEquiv.ofBijective (f.fixedSubmoduleBaseChange A)
    ⟨injective_fixedSubmoduleBaseChange_of_flat f A,
      (surjective_fixedSubmoduleBaseChange_iff f A).mpr (fixedSubmodule_baseChange_of_flat f A)⟩

/-- Underlying linear map of `fixedSubmoduleBaseChangeEquivOfFlat`. -/
theorem fixedSubmoduleBaseChangeEquivOfFlat_def (f : M →ₗ[R] M) (A : Type*) [Ring A] [Algebra R A]
    [Module.Flat R A] :
    (fixedSubmoduleBaseChangeEquivOfFlat f A).toLinearMap = f.fixedSubmoduleBaseChange A := by
  rfl

/-- Forward application of `fixedSubmoduleBaseChangeEquivOfFlat` equals
`f.fixedSubmoduleBaseChange A`. -/
@[simp, grind =]
theorem fixedSubmoduleBaseChangeEquivOfFlat_apply (f : M →ₗ[R] M) (A : Type*) [Ring A]
    [Algebra R A] [Module.Flat R A] (x : A ⊗[R] f.fixedSubmodule) :
    fixedSubmoduleBaseChangeEquivOfFlat f A x = f.fixedSubmoduleBaseChange A x := by
  rfl

/-- Inverse application of `fixedSubmoduleBaseChangeEquivOfFlat` on the image of a pure tensor
`a ⊗ₜ[R] v`. -/
@[simp]
theorem fixedSubmoduleBaseChangeEquivOfFlat_symm_tmul (f : M →ₗ[R] M) (A : Type*) [Ring A]
    [Algebra R A] [Module.Flat R A] (a : A) (v : f.fixedSubmodule)
    (hav : a ⊗ₜ[R] (v : M) ∈ (f.baseChange A).fixedSubmodule := by
      exact baseChange_fixedSubmodule_le f A (Submodule.tmul_mem_baseChange_of_mem a v.2)) :
    (fixedSubmoduleBaseChangeEquivOfFlat f A).symm ⟨a ⊗ₜ[R] (v : M), hav⟩ = a ⊗ₜ[R] v := by
  apply (fixedSubmoduleBaseChangeEquivOfFlat f A).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  simp

/-- When the coinvariant module `M ⧸ range (f - id)` is flat over `R`, fixed submodules commute
with scalar extension to *every* (possibly non-flat) `R`-algebra `A`. -/
theorem fixedSubmodule_baseChange_of_flat_coinvariant (f : M →ₗ[R] M)
    [Module.Flat R (M ⧸ range (f - _root_.LinearMap.id))] (A : Type*) [Ring A] [Algebra R A] :
    (f.baseChange A).fixedSubmodule = f.fixedSubmodule.baseChange A := by
  rw [fixedSubmodule_eq_ker, fixedSubmodule_eq_ker, ← baseChange_id (R := R) (A := A) (M := M),
    ← baseChange_sub, ker_baseChange_of_flat_quotient_range]

/-- When `M ⧸ range (f - id)` is flat over `R`, `f.fixedSubmoduleBaseChange A` is surjective for
every `R`-algebra `A`. -/
theorem surjective_fixedSubmoduleBaseChange_of_flat_coinvariant (f : M →ₗ[R] M)
    [Module.Flat R (M ⧸ range (f - _root_.LinearMap.id))] (A : Type*) [Ring A] [Algebra R A] :
    Function.Surjective (f.fixedSubmoduleBaseChange A) :=
  (surjective_fixedSubmoduleBaseChange_iff f A).mpr
    (fixedSubmodule_baseChange_of_flat_coinvariant f A)

/-- **Flat-coinvariant fixed-submodule isomorphism**: if both `M ⧸ range (f - id)` and
`M ⧸ f.fixedSubmodule` are flat over `R`, then `f.fixedSubmoduleBaseChange A` is an `A`-linear
equivalence for *every* `R`-algebra `A` without flatness of `A`. -/
noncomputable def fixedSubmoduleBaseChangeEquivOfFlatCoinvariant (f : M →ₗ[R] M)
    [Module.Flat R (M ⧸ range (f - _root_.LinearMap.id))] [Module.Flat R (M ⧸ f.fixedSubmodule)]
    (A : Type*) [Ring A] [Algebra R A] :
    A ⊗[R] f.fixedSubmodule ≃ₗ[A] (f.baseChange A).fixedSubmodule :=
  LinearEquiv.ofBijective (f.fixedSubmoduleBaseChange A)
    ⟨injective_fixedSubmoduleBaseChange_of_flat_quotient f A,
      surjective_fixedSubmoduleBaseChange_of_flat_coinvariant f A⟩

/-- Underlying linear map of `fixedSubmoduleBaseChangeEquivOfFlatCoinvariant`. -/
theorem fixedSubmoduleBaseChangeEquivOfFlatCoinvariant_def (f : M →ₗ[R] M)
    [Module.Flat R (M ⧸ range (f - _root_.LinearMap.id))] [Module.Flat R (M ⧸ f.fixedSubmodule)]
    (A : Type*) [Ring A] [Algebra R A] :
    (fixedSubmoduleBaseChangeEquivOfFlatCoinvariant f A).toLinearMap =
      f.fixedSubmoduleBaseChange A := by
  rfl

/-- Forward application of `fixedSubmoduleBaseChangeEquivOfFlatCoinvariant` equals
`f.fixedSubmoduleBaseChange A`. -/
@[simp, grind =]
theorem fixedSubmoduleBaseChangeEquivOfFlatCoinvariant_apply (f : M →ₗ[R] M)
    [Module.Flat R (M ⧸ range (f - _root_.LinearMap.id))] [Module.Flat R (M ⧸ f.fixedSubmodule)]
    (A : Type*) [Ring A] [Algebra R A] (x : A ⊗[R] f.fixedSubmodule) :
    fixedSubmoduleBaseChangeEquivOfFlatCoinvariant f A x = f.fixedSubmoduleBaseChange A x := by
  rfl

private def fixedSubmoduleBaseChangeEquivOfSurjectiveOfRetraction (f : M →ₗ[R] M)
    {r : M →ₗ[R] f.fixedSubmodule} (hr : r ∘ₗ f.fixedSubmodule.subtype = _root_.LinearMap.id)
    (A : Type*) [Ring A] [Algebra R A]
    (hsurj : Function.Surjective (f.fixedSubmoduleBaseChange A)) :
    A ⊗[R] f.fixedSubmodule ≃ₗ[A] (f.baseChange A).fixedSubmodule :=
  LinearEquiv.ofLinearMap (f.fixedSubmoduleBaseChange A)
    (fixedSubmoduleBaseChangeRetractionOfLeftInverse f r A)
    (by
      ext y
      obtain ⟨x, rfl⟩ := hsurj y
      have h1 := _root_.LinearMap.congr_fun
        (fixedSubmoduleBaseChangeRetractionOfLeftInverse_comp f hr A) x
      simp only [comp_apply, id_apply] at h1 ⊢
      rw [h1])
    (fixedSubmoduleBaseChangeRetractionOfLeftInverse_comp f hr A)

/-- **Constructive flat-coinvariant plus retraction fixed-submodule isomorphism**: if
`M ⧸ range (f - id)` is flat over `R` and `f.fixedSubmodule.subtype` admits an `R`-linear left
inverse `r`, then `f.fixedSubmoduleBaseChange A` is an `A`-linear isomorphism with explicit inverse
`fixedSubmoduleBaseChangeRetractionOfLeftInverse f r A` for *every* `R`-algebra `A`. -/
def fixedSubmoduleBaseChangeEquivOfFlatCoinvariantOfRetraction (f : M →ₗ[R] M)
    [Module.Flat R (M ⧸ range (f - _root_.LinearMap.id))]
    {r : M →ₗ[R] f.fixedSubmodule} (hr : r ∘ₗ f.fixedSubmodule.subtype = _root_.LinearMap.id)
    (A : Type*) [Ring A] [Algebra R A] :
    A ⊗[R] f.fixedSubmodule ≃ₗ[A] (f.baseChange A).fixedSubmodule :=
  fixedSubmoduleBaseChangeEquivOfSurjectiveOfRetraction f hr A
    (surjective_fixedSubmoduleBaseChange_of_flat_coinvariant f A)

/-- Underlying linear map of `fixedSubmoduleBaseChangeEquivOfFlatCoinvariantOfRetraction`. -/
theorem fixedSubmoduleBaseChangeEquivOfFlatCoinvariantOfRetraction_def (f : M →ₗ[R] M)
    [Module.Flat R (M ⧸ range (f - _root_.LinearMap.id))]
    {r : M →ₗ[R] f.fixedSubmodule} (hr : r ∘ₗ f.fixedSubmodule.subtype = _root_.LinearMap.id)
    (A : Type*) [Ring A] [Algebra R A] :
    (fixedSubmoduleBaseChangeEquivOfFlatCoinvariantOfRetraction f hr A).toLinearMap =
      f.fixedSubmoduleBaseChange A := by
  rfl

/-- Forward application of `fixedSubmoduleBaseChangeEquivOfFlatCoinvariantOfRetraction` equals
`f.fixedSubmoduleBaseChange A`. -/
@[simp, grind =]
theorem fixedSubmoduleBaseChangeEquivOfFlatCoinvariantOfRetraction_apply (f : M →ₗ[R] M)
    [Module.Flat R (M ⧸ range (f - _root_.LinearMap.id))]
    {r : M →ₗ[R] f.fixedSubmodule} (hr : r ∘ₗ f.fixedSubmodule.subtype = _root_.LinearMap.id)
    (A : Type*) [Ring A] [Algebra R A] (x : A ⊗[R] f.fixedSubmodule) :
    fixedSubmoduleBaseChangeEquivOfFlatCoinvariantOfRetraction f hr A x =
      f.fixedSubmoduleBaseChange A x := by
  rfl

/-- Inverse application of `fixedSubmoduleBaseChangeEquivOfFlatCoinvariantOfRetraction` applies
`r.baseChange A` to the ambient tensor vector. -/
@[simp, grind =]
theorem fixedSubmoduleBaseChangeEquivOfFlatCoinvariantOfRetraction_symm_apply (f : M →ₗ[R] M)
    [Module.Flat R (M ⧸ range (f - _root_.LinearMap.id))]
    {r : M →ₗ[R] f.fixedSubmodule} (hr : r ∘ₗ f.fixedSubmodule.subtype = _root_.LinearMap.id)
    (A : Type*) [Ring A] [Algebra R A] (y : (f.baseChange A).fixedSubmodule) :
    (fixedSubmoduleBaseChangeEquivOfFlatCoinvariantOfRetraction f hr A).symm y =
      r.baseChange A (y : A ⊗[R] M) := by
  rfl

private lemma ker_baseChange_of_retraction_range {N : Type*} [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] N) {ρ : N →ₗ[R] range g} (hρ : ρ ∘ₗ (range g).subtype = _root_.LinearMap.id)
    (A : Type*) [Ring A] [Algebra R A] :
    ker (g.baseChange A) = (ker g).baseChange A := by
  rw [← g.subtype_comp_rangeRestrict, baseChange_comp,
    ker_comp_of_ker_eq_bot _ (ker_eq_bot.mpr (baseChange_leftInverse hρ).injective),
    ker_baseChange_of_surjective A _ g.surjective_rangeRestrict,
    ker_comp_of_ker_eq_bot _ (range g).ker_subtype]

/-- Without any flatness assumption on `A`, `M`, or `M_f`, if `(range (f - id)).subtype` admits an
`R`-linear left inverse `ρ`, then `(f.baseChange A).fixedSubmodule = f.fixedSubmodule.baseChange A`
for every `R`-algebra `A`. -/
theorem fixedSubmodule_baseChange_of_retraction_range_sub_id (f : M →ₗ[R] M)
    {ρ : M →ₗ[R] range (f - _root_.LinearMap.id)}
    (hρ : ρ ∘ₗ (range (f - _root_.LinearMap.id)).subtype = _root_.LinearMap.id)
    (A : Type*) [Ring A] [Algebra R A] :
    (f.baseChange A).fixedSubmodule = f.fixedSubmodule.baseChange A := by
  rw [fixedSubmodule_eq_ker, fixedSubmodule_eq_ker, ← baseChange_id (R := R) (A := A) (M := M),
    ← baseChange_sub, ker_baseChange_of_retraction_range (f - _root_.LinearMap.id) hρ A]

/-- Without any flatness assumption on `A`, `M`, or `M_f`, if `(range (f - id)).subtype` admits an
`R`-linear left inverse, then `f.fixedSubmoduleBaseChange A` is surjective for every `R`-algebra
`A`. -/
theorem surjective_fixedSubmoduleBaseChange_of_retraction_range_sub_id (f : M →ₗ[R] M)
    {ρ : M →ₗ[R] range (f - _root_.LinearMap.id)}
    (hρ : ρ ∘ₗ (range (f - _root_.LinearMap.id)).subtype = _root_.LinearMap.id)
    (A : Type*) [Ring A] [Algebra R A] :
    Function.Surjective (f.fixedSubmoduleBaseChange A) :=
  (surjective_fixedSubmoduleBaseChange_iff f A).mpr
    (fixedSubmodule_baseChange_of_retraction_range_sub_id f hρ A)

/-- **Constructive split fixed-submodule base-change isomorphism**: if `f.fixedSubmodule.subtype`
and `(range (f - id)).subtype` admit `R`-linear left inverses `r` and `ρ`, then
`f.fixedSubmoduleBaseChange A` is an `A`-linear isomorphism with explicit inverse
`fixedSubmoduleBaseChangeRetractionOfLeftInverse f r A` for *every* `R`-algebra `A`, requiring zero
flatness assumptions. -/
def fixedSubmoduleBaseChangeEquivOfSplit (f : M →ₗ[R] M)
    {r : M →ₗ[R] f.fixedSubmodule} (hr : r ∘ₗ f.fixedSubmodule.subtype = _root_.LinearMap.id)
    {ρ : M →ₗ[R] range (f - _root_.LinearMap.id)}
    (hρ : ρ ∘ₗ (range (f - _root_.LinearMap.id)).subtype = _root_.LinearMap.id)
    (A : Type*) [Ring A] [Algebra R A] :
    A ⊗[R] f.fixedSubmodule ≃ₗ[A] (f.baseChange A).fixedSubmodule :=
  fixedSubmoduleBaseChangeEquivOfSurjectiveOfRetraction f hr A
    (surjective_fixedSubmoduleBaseChange_of_retraction_range_sub_id f hρ A)

/-- Underlying linear map of `fixedSubmoduleBaseChangeEquivOfSplit`. -/
theorem fixedSubmoduleBaseChangeEquivOfSplit_def (f : M →ₗ[R] M)
    {r : M →ₗ[R] f.fixedSubmodule} (hr : r ∘ₗ f.fixedSubmodule.subtype = _root_.LinearMap.id)
    {ρ : M →ₗ[R] range (f - _root_.LinearMap.id)}
    (hρ : ρ ∘ₗ (range (f - _root_.LinearMap.id)).subtype = _root_.LinearMap.id)
    (A : Type*) [Ring A] [Algebra R A] :
    (fixedSubmoduleBaseChangeEquivOfSplit f hr hρ A).toLinearMap =
      f.fixedSubmoduleBaseChange A := by
  rfl

/-- Forward application of `fixedSubmoduleBaseChangeEquivOfSplit` equals
`f.fixedSubmoduleBaseChange A`. -/
@[simp, grind =]
theorem fixedSubmoduleBaseChangeEquivOfSplit_apply (f : M →ₗ[R] M)
    {r : M →ₗ[R] f.fixedSubmodule} (hr : r ∘ₗ f.fixedSubmodule.subtype = _root_.LinearMap.id)
    {ρ : M →ₗ[R] range (f - _root_.LinearMap.id)}
    (hρ : ρ ∘ₗ (range (f - _root_.LinearMap.id)).subtype = _root_.LinearMap.id)
    (A : Type*) [Ring A] [Algebra R A] (x : A ⊗[R] f.fixedSubmodule) :
    fixedSubmoduleBaseChangeEquivOfSplit f hr hρ A x = f.fixedSubmoduleBaseChange A x := by
  rfl

/-- Inverse application of `fixedSubmoduleBaseChangeEquivOfSplit` applies `r.baseChange A` to the
ambient tensor vector. -/
@[simp, grind =]
theorem fixedSubmoduleBaseChangeEquivOfSplit_symm_apply (f : M →ₗ[R] M)
    {r : M →ₗ[R] f.fixedSubmodule} (hr : r ∘ₗ f.fixedSubmodule.subtype = _root_.LinearMap.id)
    {ρ : M →ₗ[R] range (f - _root_.LinearMap.id)}
    (hρ : ρ ∘ₗ (range (f - _root_.LinearMap.id)).subtype = _root_.LinearMap.id)
    (A : Type*) [Ring A] [Algebra R A] (y : (f.baseChange A).fixedSubmodule) :
    (fixedSubmoduleBaseChangeEquivOfSplit f hr hρ A).symm y =
      r.baseChange A (y : A ⊗[R] M) := by
  rfl

end CommRingIsomorphisms

/-! ### Faithfully Flat Descent of Fixed Vectors and Fixed-Submodule Identities -/

section FaithfullyFlatDescent

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [Module.FaithfullyFlat R A]
  [AddCommGroup M] [Module R M]

private lemma baseChange_inf_of_flat (p q : Submodule R M) :
    (p ⊓ q).baseChange A = p.baseChange A ⊓ q.baseChange A := by
  have hpq : p ⊓ q = ker (p.mkQ.prod q.mkQ) := by
    rw [ker_prod, Submodule.ker_mkQ, Submodule.ker_mkQ]
  have hpA : p.baseChange A = ker (p.mkQ.baseChange A) := by
    rw [ker_baseChange_of_flat, Submodule.ker_mkQ]
  have hqA : q.baseChange A = ker (q.mkQ.baseChange A) := by
    rw [ker_baseChange_of_flat, Submodule.ker_mkQ]
  rw [hpq, ← ker_baseChange_of_flat, hpA, hqA]
  have hprod : (TensorProduct.prodRight R A A (M ⧸ p) (M ⧸ q)).toLinearMap ∘ₗ
      (p.mkQ.prod q.mkQ).baseChange A =
      (p.mkQ.baseChange A).prod (q.mkQ.baseChange A) :=
    TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ rfl
  ext z
  rw [mem_ker, Submodule.mem_inf, mem_ker, mem_ker,
    ← (TensorProduct.prodRight R A A (M ⧸ p) (M ⧸ q)).map_eq_zero_iff]
  change (TensorProduct.prodRight R A A (M ⧸ p) (M ⧸ q)).toLinearMap
      ((p.mkQ.prod q.mkQ).baseChange A z) = 0 ↔ _
  rw [← comp_apply, hprod, _root_.LinearMap.prod_apply, Prod.mk_eq_zero]
  rfl

/-- Over a faithfully flat `R`-algebra `A`, `(1 : A) ⊗ₜ[R] x` is fixed by `f.baseChange A` if and
only if `x` is fixed by `f`. -/
theorem one_tmul_mem_fixedSubmodule_baseChange_iff (f : M →ₗ[R] M) (x : M) :
    (1 : A) ⊗ₜ[R] x ∈ (f.baseChange A).fixedSubmodule ↔ x ∈ f.fixedSubmodule := by
  rw [fixedSubmodule_baseChange_of_flat, Submodule.one_tmul_mem_baseChange_iff]

/-- Over a faithfully flat `R`-algebra `A`, `(f.baseChange A).fixedSubmodule = ⊥` if and only if
`f.fixedSubmodule = ⊥`. -/
theorem fixedSubmodule_baseChange_eq_bot_iff (f : M →ₗ[R] M) :
    (f.baseChange A).fixedSubmodule = ⊥ ↔ f.fixedSubmodule = ⊥ := by
  rw [fixedSubmodule_baseChange_of_flat, ← Submodule.baseChange_bot (R := R) (M := M) (A := A),
    Submodule.baseChange_inj]

/-- Over a faithfully flat `R`-algebra `A`, `(f.baseChange A).fixedSubmodule = ⊤` if and only if
`f.fixedSubmodule = ⊤`. -/
theorem fixedSubmodule_baseChange_eq_top_iff (f : M →ₗ[R] M) :
    (f.baseChange A).fixedSubmodule = ⊤ ↔ f.fixedSubmodule = ⊤ := by
  rw [fixedSubmodule_baseChange_of_flat, ← Submodule.baseChange_top (R := R) (M := M) (A := A),
    Submodule.baseChange_inj]

/-- Over a faithfully flat `R`-algebra `A`, `f.baseChange A = id` if and only if `f = id`. -/
theorem baseChange_eq_id_iff (f : M →ₗ[R] M) :
    f.baseChange A = _root_.LinearMap.id ↔ f = _root_.LinearMap.id := by
  rw [← baseChange_id (R := R) (A := A) (M := M), (baseChange_injective (A := A)).eq_iff]

/-- Over a faithfully flat `R`-algebra `A`, fixed-submodule inclusions descend:
`(f.baseChange A).fixedSubmodule ≤ (g.baseChange A).fixedSubmodule ↔ f.fixedSubmodule ≤
g.fixedSubmodule`. -/
theorem fixedSubmodule_baseChange_le_iff (f g : M →ₗ[R] M) :
    (f.baseChange A).fixedSubmodule ≤ (g.baseChange A).fixedSubmodule ↔
      f.fixedSubmodule ≤ g.fixedSubmodule := by
  rw [fixedSubmodule_baseChange_of_flat, fixedSubmodule_baseChange_of_flat,
    Submodule.baseChange_le_iff]

/-- Over a faithfully flat `R`-algebra `A`, equality of fixed submodules descends:
`(f.baseChange A).fixedSubmodule = (g.baseChange A).fixedSubmodule ↔ f.fixedSubmodule =
g.fixedSubmodule`. -/
theorem fixedSubmodule_baseChange_eq_iff (f g : M →ₗ[R] M) :
    (f.baseChange A).fixedSubmodule = (g.baseChange A).fixedSubmodule ↔
      f.fixedSubmodule = g.fixedSubmodule := by
  rw [fixedSubmodule_baseChange_of_flat, fixedSubmodule_baseChange_of_flat,
    Submodule.baseChange_inj]

/-- **Faithfully flat descent of invariant–coboundary direct-sum complementarity**: over a
faithfully flat `R`-algebra `A`, `(f.baseChange A).fixedSubmodule` and
`range (f.baseChange A - id)` are complementary in `A ⊗[R] M` if and only if `f.fixedSubmodule` and
`range (f - id)` are complementary in `M`. -/
theorem isCompl_fixedSubmodule_range_sub_id_baseChange_iff (f : M →ₗ[R] M) :
    IsCompl (f.baseChange A).fixedSubmodule (range (f.baseChange A - _root_.LinearMap.id)) ↔
      IsCompl f.fixedSubmodule (range (f - _root_.LinearMap.id)) := by
  rw [isCompl_iff, isCompl_iff, disjoint_iff, disjoint_iff, codisjoint_iff, codisjoint_iff,
    fixedSubmodule_baseChange_of_flat, range_baseChange_sub_id, ← baseChange_inf_of_flat,
    ← Submodule.baseChange_sup, ← Submodule.baseChange_bot (R := R) (M := M) (A := A),
    ← Submodule.baseChange_top (R := R) (M := M) (A := A), Submodule.baseChange_inj,
    Submodule.baseChange_inj]

end FaithfullyFlatDescent

/-! ### Sharpness Counterexamples and Torsion Witnesses -/

section CounterexamplesAndWitnesses

private lemma zmodTwo_one_tmul_ne_zero {N : Type*} [AddCommGroup N] [Module ℤ N]
    (g : N →ₗ[ℤ] ZMod 2) {x : N} (hx : g x = 1) :
    (1 : ZMod 2) ⊗ₜ[ℤ] x ≠ 0 := by
  intro h0
  let mulZMod2 : ZMod 2 ⊗[ℤ] ZMod 2 →ₗ[ℤ] ZMod 2 :=
    TensorProduct.lift (_root_.LinearMap.mul ℤ (ZMod 2))
  have h1 := congrArg (fun z ↦ mulZMod2 (g.baseChange (ZMod 2) z)) h0
  have hlhs : mulZMod2 (g.baseChange (ZMod 2) ((1 : ZMod 2) ⊗ₜ[ℤ] x)) = 1 := by
    change (1 : ZMod 2) * g x = 1
    rw [hx, one_mul]
  rw [hlhs, map_zero, map_zero] at h1
  exact one_ne_zero h1

/-- Negation endomorphism `x ↦ -x` on `ZMod 4` viewed as a `ℤ`-module. -/
def negOneEndZMod4 : ZMod 4 →ₗ[ℤ] ZMod 4 :=
  (-1 : ℤ) • _root_.LinearMap.id

/-- `negOneEndZMod4` acts by negation on `ZMod 4`. -/
@[simp, grind =]
theorem negOneEndZMod4_apply (x : ZMod 4) :
    negOneEndZMod4 x = -x := by
  simp [negOneEndZMod4]

private lemma halfZMod4_add_aux :
    ∀ x y : ZMod 4, -x = x → -y = y →
      (((x + y).val / 2 : ℕ) : ZMod 2) =
        ((x.val / 2 : ℕ) : ZMod 2) + ((y.val / 2 : ℕ) : ZMod 2) := by
  decide

private def halfZMod4 : negOneEndZMod4.fixedSubmodule →+ ZMod 2 where
  toFun w := ((w : ZMod 4).val / 2 : ℕ)
  map_zero' := by decide
  map_add' x y := by
    have hx : -x.1 = x.1 := by
      simpa only [mem_fixedSubmodule_iff, negOneEndZMod4_apply] using x.2
    have hy : -y.1 = y.1 := by
      simpa only [mem_fixedSubmodule_iff, negOneEndZMod4_apply] using y.2
    exact halfZMod4_add_aux x.1 y.1 hx hy

/-- **Sharpness of injectivity criteria for `fixedSubmoduleBaseChange`**: for `negOneEndZMod4` on
the `ℤ`-module `ZMod 4` (whose fixed submodule `{0, 2}` is not a direct summand and has non-flat
quotient `ZMod 4 ⧸ {0, 2} ≃ ZMod 2`), extending scalars along `ℤ → ZMod 2` fails to be injective
(`1 ⊗ ⟨2, _⟩ ≠ 0` maps to `0`). -/
theorem not_injective_fixedSubmoduleBaseChange_negOneEndZMod4 :
    ¬ Function.Injective (negOneEndZMod4.fixedSubmoduleBaseChange (ZMod 2)) := by
  intro hinj
  have hmem : (2 : ZMod 4) ∈ negOneEndZMod4.fixedSubmodule := by
    rw [mem_fixedSubmodule_iff, negOneEndZMod4_apply]
    decide
  let v : negOneEndZMod4.fixedSubmodule := ⟨2, hmem⟩
  have hzero_target :
      negOneEndZMod4.fixedSubmoduleBaseChange (ZMod 2) ((1 : ZMod 2) ⊗ₜ[ℤ] v) = 0 := by
    apply Subtype.ext
    rw [fixedSubmoduleBaseChange_tmul, ZeroMemClass.coe_zero]
    have hv : (v : ZMod 4) = (2 : ℤ) • (1 : ZMod 4) := by
      change (2 : ZMod 4) = (2 : ℤ) • (1 : ZMod 4)
      decide
    rw [hv, TensorProduct.tmul_smul, ← algebraMap_smul (ZMod 2) (2 : ℤ)]
    have h2 : algebraMap ℤ (ZMod 2) 2 = 0 := by decide
    rw [h2, zero_smul]
  have hzero_src : (1 : ZMod 2) ⊗ₜ[ℤ] v = 0 :=
    hinj (hzero_target.trans (map_zero _).symm)
  have hhalf : halfZMod4.toIntLinearMap v = 1 := by
    change (((2 : ZMod 4).val / 2 : ℕ) : ZMod 2) = 1
    decide
  exact zmodTwo_one_tmul_ne_zero halfZMod4.toIntLinearMap hhalf hzero_src

/-- **Sharpness of surjectivity criteria for `fixedSubmoduleBaseChange`**: for `f = 3 • id` on `ℤ`
(with non-flat coinvariant `ℤ / 2ℤ`), extending scalars to the non-flat algebra `ZMod 2` fails to be
surjective (`f.fixedSubmodule = ⊥`, whereas `(f.baseChange (ZMod 2)).fixedSubmodule = ⊤` is
nontrivial). -/
theorem not_surjective_fixedSubmoduleBaseChange_threeSmulInt :
    ¬ Function.Surjective (((3 : ℤ) • (_root_.LinearMap.id : ℤ →ₗ[ℤ] ℤ)).fixedSubmoduleBaseChange
        (ZMod 2)) := by
  rw [surjective_fixedSubmoduleBaseChange_iff]
  have hbot : ((3 : ℤ) • (_root_.LinearMap.id : ℤ →ₗ[ℤ] ℤ)).fixedSubmodule = ⊥ := by
    rw [fixedSubmodule_eq_bot_iff]
    intro x hx
    change (3 : ℤ) * x = x at hx
    omega
  have htop :
      (((3 : ℤ) • (_root_.LinearMap.id : ℤ →ₗ[ℤ] ℤ)).baseChange (ZMod 2)).fixedSubmodule = ⊤ := by
    have hid :
        ((3 : ℤ) • (_root_.LinearMap.id : ℤ →ₗ[ℤ] ℤ)).baseChange (ZMod 2) =
          _root_.LinearMap.id := by
      rw [baseChange_smul, baseChange_id, ← algebraMap_smul (ZMod 2) (3 : ℤ)]
      have h3 : algebraMap ℤ (ZMod 2) 3 = 1 := by decide
      rw [h3, one_smul]
    rw [hid, fixedSubmodule_id]
  rw [hbot, Submodule.baseChange_bot, htop]
  have : Nontrivial (ZMod 2 ⊗[ℤ] ℤ) := (TensorProduct.rid ℤ (ZMod 2)).toEquiv.nontrivial
  exact top_ne_bot

/-- First-coordinate idempotent projection `(x, y) ↦ (x, 0)` on the non-flat torsion `ℤ`-module
`ZMod 4 × ZMod 4`. -/
def fstProjZMod4 : (ZMod 4 × ZMod 4) →ₗ[ℤ] (ZMod 4 × ZMod 4) :=
  _root_.LinearMap.inl ℤ (ZMod 4) (ZMod 4) ∘ₗ _root_.LinearMap.fst ℤ (ZMod 4) (ZMod 4)

/-- `fstProjZMod4` projects a pair `(x, y)` onto `(x, 0)`. -/
@[simp, grind =]
theorem fstProjZMod4_apply (p : ZMod 4 × ZMod 4) :
    fstProjZMod4 p = (p.1, 0) := by
  rfl

/-- `fstProjZMod4` is an idempotent endomorphism on `ZMod 4 × ZMod 4`. -/
theorem isIdempotentElem_fstProjZMod4 : IsIdempotentElem fstProjZMod4 := by
  ext ⟨x, y⟩ <;> rfl

/-- Positive non-flat torsion witness for `fixedSubmoduleBaseChangeEquivOfIsIdempotentElem`: on
`M = ZMod 4 × ZMod 4` along the non-flat algebra `ℤ → ZMod 2`, `fstProjZMod4` induces a nontrivial
`ZMod 2`-linear isomorphism `ZMod 2 ⊗[ℤ] fstProjZMod4.fixedSubmodule ≃ₗ[ZMod 2]
(fstProjZMod4.baseChange (ZMod 2)).fixedSubmodule`. -/
theorem nontrivial_fixedSubmodule_fstProjZMod4_baseChange_zmod_two :
    Nontrivial ((fstProjZMod4.baseChange (ZMod 2)).fixedSubmodule) ∧
      Function.Bijective (fstProjZMod4.fixedSubmoduleBaseChange (ZMod 2)) := by
  refine ⟨⟨0, ⟨(1 : ZMod 2) ⊗ₜ[ℤ] ((1, 0) : ZMod 4 × ZMod 4), ?_⟩, ?_⟩,
    (fixedSubmoduleBaseChangeEquivOfIsIdempotentElem isIdempotentElem_fstProjZMod4
      (ZMod 2)).bijective⟩
  · rw [mem_fixedSubmodule_iff, baseChange_tmul, fstProjZMod4_apply]
  · intro h0
    have hval : ((1 : ZMod 2) ⊗ₜ[ℤ] ((1, 0) : ZMod 4 × ZMod 4)) = 0 :=
      (congrArg Subtype.val h0).symm
    let mod2 : ZMod 4 →+ ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
    have hmod :
        (mod2.toIntLinearMap ∘ₗ _root_.LinearMap.fst ℤ (ZMod 4) (ZMod 4)) (1, 0) = 1 := by
      change mod2 1 = 1
      decide
    exact zmodTwo_one_tmul_ne_zero
      (mod2.toIntLinearMap ∘ₗ _root_.LinearMap.fst ℤ (ZMod 4) (ZMod 4)) hmod hval

end CounterexamplesAndWitnesses

end PaperLib.LinearMap

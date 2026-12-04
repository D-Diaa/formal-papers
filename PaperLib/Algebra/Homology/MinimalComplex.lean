/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
public import TauCeti.Algebra.Homology.ModuleCat.Minimal

import Mathlib.RingTheory.Jacobson.Semiprimary

/-!
# Permanence, Radical-Quotient Criteria, and Rigidity of Minimal Complexes

This module develops the structural permanence, radical-quotient and tensor-base-change
characterizations, isomorphism uniqueness, contractibility rigidity, and separation witnesses for
minimal complexes of modules (`HomologicalComplex.IsMinimal`). All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Integer shifts of `ℤ`-indexed chain complexes in any preadditive category
  (`PaperLib.ChainComplex.shiftFunctor`, `PaperLib.ChainComplex.shiftFunctorObjXIso`,
  `PaperLib.ChainComplex.shiftFunctorZero'`, `PaperLib.ChainComplex.shiftFunctorAdd'`,
  `PaperLib.ChainComplex.instHasShiftInt`), mirroring `CochainComplex`'s `ℤ`-shift structure.
- Zero-differential and Jacobson-semisimple criteria
  (`PaperLib.HomologicalComplex.IsMinimal.of_d_eq_zero`,
  `PaperLib.HomologicalComplex.isMinimal_graded`,
  `PaperLib.HomologicalComplex.isMinimal_single`,
  `PaperLib.HomologicalComplex.isMinimal_iff_d_eq_zero_of_jacobson_eq_bot`,
  `PaperLib.HomologicalComplex.isMinimal_iff_d_eq_zero_of_isSemisimpleRing`,
  `PaperLib.HomologicalComplex.isMinimal_iff_d_eq_zero_of_field`), permanence under chain retracts
  and isomorphisms (`PaperLib.HomologicalComplex.IsMinimal.of_comp_eq_id`,
  `PaperLib.HomologicalComplex.IsMinimal.of_retract`, `PaperLib.CategoryTheory.Iso.isMinimal_iff`),
  binary biproduct decomposition (`PaperLib.HomologicalComplex.isMinimal_biprod_iff`), and `ℤ`-shift
  invariance on both cochain and chain complexes (`PaperLib.CochainComplex.isMinimal_shift_iff`,
  `PaperLib.ChainComplex.isMinimal_shift_iff`).
- Induced maps modulo `J(R) M` (`PaperLib.LinearMap.modJacobson`,
  `PaperLib.HomologicalComplex.modJacobsonMap`), their three-way `List.TFAE` equivalence with
  `IsMinimal` and vanishing of `(R ⧸ J(R)) ⊗[R] -` base-changed differentials
  (`PaperLib.HomologicalComplex.isMinimal_tfae`,
  `PaperLib.HomologicalComplex.isMinimal_iff_modJacobsonMap_eq_zero`,
  `PaperLib.HomologicalComplex.isMinimal_iff_baseChange_quotient_jacobson_eq_zero`), and the
  local-ring residue-field criterion
  (`PaperLib.HomologicalComplex.isMinimal_iff_baseChange_residueField_eq_zero`).
- Isomorphism uniqueness (`PaperLib.HomotopyEquiv.toIsoOfIsMinimal`,
  `PaperLib.HomologicalComplex.IsMinimal.degreewiseLinearEquivOfHomotopyEquiv`,
  `PaperLib.HomologicalComplex.IsMinimal.nonempty_homotopyEquiv_iff_nonempty_iso`) and the
  three-way `List.TFAE` contractibility rigidity theorem
  (`PaperLib.HomologicalComplex.IsMinimal.contractible_tfae`,
  `PaperLib.HomologicalComplex.IsMinimal.nonempty_homotopy_id_zero_iff_isZero`,
  `PaperLib.HomologicalComplex.IsMinimal.nonempty_homotopy_id_zero_iff_forall_subsingleton`) for
  minimal complexes of finitely generated modules.
- Separation witnesses over `ZMod 4` and `ℤ` distinguishing `[Nontrivial]` minimal complexes with
  nonzero differentials from zero-differential and contractible non-minimal two-term complexes.

## Main definitions

- `PaperLib.ChainComplex.shiftFunctor`, `PaperLib.ChainComplex.instHasShiftInt`: canonical `ℤ`-shift
  structure on `ChainComplex C ℤ` for any preadditive category `C`.
- `PaperLib.LinearMap.modJacobson`, `PaperLib.HomologicalComplex.modJacobsonMap`: induced
  `R`-linear maps modulo `Ring.jacobson R • ⊤`.
- `PaperLib.HomotopyEquiv.toIsoOfIsMinimal`,
  `PaperLib.HomologicalComplex.IsMinimal.degreewiseLinearEquivOfHomotopyEquiv`: isomorphism
  and degreewise `R`-linear equivalences induced by a homotopy equivalence between minimal
  complexes of finitely generated modules.

## Main results

- `PaperLib.HomologicalComplex.IsMinimal.of_d_eq_zero`,
  `PaperLib.HomologicalComplex.isMinimal_iff_d_eq_zero_of_jacobson_eq_bot`,
  `PaperLib.HomologicalComplex.IsMinimal.of_retract`,
  `PaperLib.HomologicalComplex.isMinimal_biprod_iff`,
  `PaperLib.CochainComplex.isMinimal_shift_iff`,
  `PaperLib.ChainComplex.isMinimal_shift_iff`: structural permanence of minimal complexes.
- `PaperLib.HomologicalComplex.isMinimal_tfae`,
  `PaperLib.HomologicalComplex.isMinimal_iff_modJacobsonMap_eq_zero`,
  `PaperLib.HomologicalComplex.isMinimal_iff_baseChange_quotient_jacobson_eq_zero`,
  `PaperLib.HomologicalComplex.isMinimal_iff_baseChange_residueField_eq_zero`: radical-quotient,
  base-change, and residue-field characterizations of minimal complexes.
- `PaperLib.HomologicalComplex.IsMinimal.nonempty_homotopyEquiv_iff_nonempty_iso`,
  `PaperLib.HomologicalComplex.IsMinimal.contractible_tfae`: uniqueness up to isomorphism and
  contractibility rigidity of minimal finite-module complexes.
- `PaperLib.HomologicalComplex.isMinimal_double_two_zmod_four`,
  `PaperLib.HomologicalComplex.not_d_eq_zero_double_two_zmod_four`,
  `PaperLib.HomologicalComplex.not_nonempty_homotopy_id_zero_double_two_zmod_four`,
  `PaperLib.HomologicalComplex.not_isMinimal_double_id_int`,
  `PaperLib.HomologicalComplex.exists_nontrivial_isMinimal_and_d_ne_zero`,
  `PaperLib.HomologicalComplex.exists_nontrivial_contractible_and_not_isMinimal`: separation
  witnesses.

## References

- L. L. Avramov, *Infinite Free Resolutions*, in *Six Lectures on Commutative Algebra*,
  Progr. Math. **166**, Birkhäuser, Basel, 1998, doi:10.1007/978-3-0346-0329-4_1.
- W. Bruns and J. Herzog, *Cohen-Macaulay Rings*, rev. ed., Cambridge Stud. Adv. Math. **39**,
  Cambridge Univ. Press, Cambridge, 1998, ISBN 0-521-56674-6, doi:10.1017/cbo9780511608681.
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Grad. Texts in Math.
  **150**, Springer-Verlag, New York, 1995, ISBN 978-0-387-94268-1,
  doi:10.1007/978-1-4612-5350-1.

## Tags

minimal complex, Jacobson radical, Nakayama's lemma, chain homotopy, contractible complex
-/

public section

open CategoryTheory Category Limits

namespace PaperLib

namespace ChainComplex

section Shift

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The shift functor by `n : ℤ` on `ChainComplex C ℤ`, sending `K` to the chain complex with
degree-`i` term `K.X (i + n)` and differentials multiplied by `(-1) ^ n`. -/
@[expose, implicit_reducible, simps]
def shiftFunctor (n : ℤ) : ChainComplex C ℤ ⥤ ChainComplex C ℤ where
  obj K :=
    { X := fun i ↦ K.X (i + n)
      d := fun i j ↦ n.negOnePow • K.d (i + n) (j + n)
      d_comp_d' := by simp
      shape := fun i j hij ↦ by
        rw [K.shape _ _ (by simp only [ComplexShape.down_Rel] at hij ⊢; lia), smul_zero] }
  map φ := { f := fun i ↦ φ.f (i + n) }

/-- Each shift endofunctor `PaperLib.ChainComplex.shiftFunctor C n` is additive. -/
instance instAdditiveShiftFunctor (n : ℤ) : (shiftFunctor C n).Additive where

/-- Over an `R`-linear category `C`, each `PaperLib.ChainComplex.shiftFunctor C n` is
`R`-linear. -/
instance instLinearShiftFunctor (n : ℤ) {R : Type*} [Ring R] [Linear R C] :
    Functor.Linear R (shiftFunctor C n) where

variable {C}

/-- Canonical isomorphism `((shiftFunctor C n).obj K).X i ≅ K.X m` when `m = i + n`. -/
@[expose, simp]
def shiftFunctorObjXIso (K : ChainComplex C ℤ) (n i m : ℤ) (hm : m = i + n) :
    ((shiftFunctor C n).obj K).X i ≅ K.X m :=
  K.XIsoOfEq hm.symm

section HasShiftInstance

variable (C)

attribute [local simp] HomologicalComplex.XIsoOfEq_hom_naturality

/-- Natural isomorphism identifying `PaperLib.ChainComplex.shiftFunctor C n` with the identity
functor when `n = 0`. -/
@[expose, implicit_reducible, simps!]
def shiftFunctorZero' (n : ℤ) (h : n = 0) :
    shiftFunctor C n ≅ 𝟭 (ChainComplex C ℤ) :=
  NatIso.ofComponents
    (fun K ↦ HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ shiftFunctorObjXIso K n i i (by lia))
      (fun _ _ _ ↦ by simp [h]))
    (fun _ ↦ by ext; simp)

/-- Additivity natural isomorphism for `PaperLib.ChainComplex.shiftFunctor C` when
`n₁ + n₂ = n₁₂`. -/
@[expose, implicit_reducible, simps!]
def shiftFunctorAdd' (n₁ n₂ n₁₂ : ℤ) (h : n₁ + n₂ = n₁₂) :
    shiftFunctor C n₁₂ ≅ shiftFunctor C n₁ ⋙ shiftFunctor C n₂ :=
  NatIso.ofComponents
    (fun K ↦ HomologicalComplex.Hom.isoOfComponents
      (fun i ↦ shiftFunctorObjXIso K n₁₂ i (i + n₂ + n₁) (by lia))
      (fun _ _ _ ↦ by subst h; simp [add_comm n₁ n₂, Int.negOnePow_add, smul_smul]))
    (fun _ ↦ by ext; simp)

attribute [local simp] HomologicalComplex.XIsoOfEq

/-- Canonical shift by `ℤ` on `ChainComplex C ℤ` for any preadditive category `C`. -/
scoped instance instHasShiftInt : HasShift (ChainComplex C ℤ) ℤ :=
  hasShiftMk _ _
    { F := shiftFunctor C
      zero := shiftFunctorZero' C 0 rfl
      add := fun n₁ n₂ ↦ shiftFunctorAdd' C n₁ n₂ (n₁ + n₂) rfl }

/-- The categorical shift endofunctors on `ChainComplex C ℤ` are additive. -/
scoped instance instAdditiveCategoryShiftFunctor (n : ℤ) :
    (CategoryTheory.shiftFunctor (HomologicalComplex C (ComplexShape.down ℤ)) n).Additive :=
  inferInstanceAs <| (ChainComplex.shiftFunctor C n).Additive

/-- Over an `R`-linear category `C`, the categorical shift endofunctors on `ChainComplex C ℤ` are
`R`-linear. -/
scoped instance instLinearCategoryShiftFunctor (n : ℤ) {R : Type*} [Ring R] [Linear R C] :
    Functor.Linear R
      (CategoryTheory.shiftFunctor (HomologicalComplex C (ComplexShape.down ℤ)) n) where

end HasShiftInstance

/-- Degree-`p` object of the `n`-shifted chain complex `K⟦n⟧` is `K.X (p + n)`. -/
@[scoped simp]
lemma shiftFunctor_obj_X' (K : ChainComplex C ℤ) (n p : ℤ) :
    ((CategoryTheory.shiftFunctor (ChainComplex C ℤ) n).obj K).X p = K.X (p + n) :=
  rfl

/-- Degree-`p` component of the `n`-shifted chain map `φ⟦n⟧` is `φ.f (p + n)`. -/
@[scoped simp]
lemma shiftFunctor_map_f' {K L : ChainComplex C ℤ} (φ : K ⟶ L) (n p : ℤ) :
    ((CategoryTheory.shiftFunctor (ChainComplex C ℤ) n).map φ).f p = φ.f (p + n) :=
  rfl

/-- Differential `(i, j)` of the `n`-shifted chain complex `K⟦n⟧` is
`n.negOnePow • K.d (i + n) (j + n)`. -/
@[scoped simp]
lemma shiftFunctor_obj_d' (K : ChainComplex C ℤ) (n i j : ℤ) :
    ((CategoryTheory.shiftFunctor (ChainComplex C ℤ) n).obj K).d i j =
      n.negOnePow • K.d (i + n) (j + n) :=
  rfl

end Shift

end ChainComplex

namespace LinearMap

section ModJacobson

universe u v w

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]
variable {P : Type*} [AddCommGroup P] [Module R P]

/-- For an `R`-linear map `f : M →ₗ[R] N` over a commutative ring `R`, `modJacobson f` is the
induced `R`-linear map `M ⧸ (J(R) • ⊤) →ₗ[R] N ⧸ (J(R) • ⊤)` modulo the Jacobson radical
submodules. -/
def modJacobson (f : M →ₗ[R] N) :
    (M ⧸ (Ring.jacobson R • (⊤ : Submodule R M))) →ₗ[R]
      (N ⧸ (Ring.jacobson R • (⊤ : Submodule R N))) :=
  Submodule.mapQ (Ring.jacobson R • (⊤ : Submodule R M))
    (Ring.jacobson R • (⊤ : Submodule R N)) f
    (Submodule.smul_top_le_comap_smul_top (Ring.jacobson R) f)

/-- Definitional unfolding of `PaperLib.LinearMap.modJacobson` in terms of `Submodule.mapQ`. -/
lemma modJacobson_def (f : M →ₗ[R] N) :
    modJacobson f =
      Submodule.mapQ (Ring.jacobson R • (⊤ : Submodule R M))
        (Ring.jacobson R • (⊤ : Submodule R N)) f
        (Submodule.smul_top_le_comap_smul_top (Ring.jacobson R) f) :=
  (rfl)

/-- Action of `modJacobson f` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp, grind =]
lemma modJacobson_mk (f : M →ₗ[R] N) (x : M) :
    modJacobson f (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  (rfl)

/-- Compatibility of `modJacobson f` with the canonical quotient maps `mkQ` modulo `J(R) • ⊤`. -/
@[simp]
lemma modJacobson_comp_mkQ (f : M →ₗ[R] N) :
    (modJacobson f).comp (Ring.jacobson R • (⊤ : Submodule R M)).mkQ =
      (Ring.jacobson R • (⊤ : Submodule R N)).mkQ.comp f := by
  ext x
  simp

/-- The zero linear map induces the zero map modulo `J(R) • ⊤`. -/
@[simp]
lemma modJacobson_zero :
    modJacobson (0 : M →ₗ[R] N) = 0 := by
  ext x
  simp

/-- The identity linear map induces the identity map modulo `J(R) • ⊤`. -/
@[simp]
lemma modJacobson_id :
    modJacobson (_root_.LinearMap.id : M →ₗ[R] M) = _root_.LinearMap.id := by
  ext x
  simp

/-- `PaperLib.LinearMap.modJacobson` preserves addition of linear maps. -/
@[simp]
lemma modJacobson_add (f g : M →ₗ[R] N) :
    modJacobson (f + g) = modJacobson f + modJacobson g := by
  ext x
  simp

/-- `PaperLib.LinearMap.modJacobson` preserves negation of linear maps. -/
@[simp]
lemma modJacobson_neg (f : M →ₗ[R] N) :
    modJacobson (-f) = -modJacobson f := by
  ext x
  simp

/-- `PaperLib.LinearMap.modJacobson` preserves subtraction of linear maps. -/
@[simp]
lemma modJacobson_sub (f g : M →ₗ[R] N) :
    modJacobson (f - g) = modJacobson f - modJacobson g := by
  ext x
  simp

/-- `PaperLib.LinearMap.modJacobson` is functorial with respect to composition of linear maps. -/
@[simp]
lemma modJacobson_comp (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    modJacobson (g.comp f) = (modJacobson g).comp (modJacobson f) := by
  ext x
  simp

/-- Intertwining identity between `(R ⧸ I) ⊗[R] -` base change and `Submodule.mapQ` modulo
`I • ⊤` along `TensorProduct.quotTensorEquivQuotSMul`. -/
lemma quotTensorEquivQuotSMul_comp_baseChange (I : Ideal R) (f : M →ₗ[R] N) :
    (TensorProduct.quotTensorEquivQuotSMul N I).toLinearMap.comp
        ((f.baseChange (R ⧸ I)).restrictScalars R) =
      (Submodule.mapQ (I • (⊤ : Submodule R M)) (I • (⊤ : Submodule R N)) f
          (Submodule.smul_top_le_comap_smul_top I f)).comp
        (TensorProduct.quotTensorEquivQuotSMul M I).toLinearMap := by
  refine TensorProduct.ext' fun q x ↦ ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp [Submodule.Quotient.mk_smul]

/-- An `R`-linear map `f : M →ₗ[R] N` vanishes modulo `J(R) • ⊤` if and only if its image lies in
`J(R) • ⊤`. -/
theorem modJacobson_eq_zero_iff (f : M →ₗ[R] N) :
    modJacobson f = 0 ↔ _root_.LinearMap.range f ≤ Ring.jacobson R • (⊤ : Submodule R N) := by
  constructor
  · intro hf
    rintro _ ⟨x, rfl⟩
    have hx : modJacobson f (Submodule.Quotient.mk x) = 0 := by simp [hf]
    rwa [modJacobson_mk, Submodule.Quotient.mk_eq_zero] at hx
  · intro hf
    apply _root_.LinearMap.ext
    rintro ⟨x⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 (hf (_root_.LinearMap.mem_range_self f x))

/-- For any ideal `I : Ideal R` and `f : M →ₗ[R] N`, the base-changed map
`f.baseChange (R ⧸ I)` vanishes if and only if the induced quotient map modulo `I • ⊤` vanishes. -/
theorem baseChange_quotient_eq_zero_iff_mapQ_eq_zero (I : Ideal R) (f : M →ₗ[R] N) :
    f.baseChange (R ⧸ I) = 0 ↔
      Submodule.mapQ (I • (⊤ : Submodule R M)) (I • (⊤ : Submodule R N)) f
          (Submodule.smul_top_le_comap_smul_top I f) = 0 := by
  let qf := Submodule.mapQ (I • (⊤ : Submodule R M)) (I • (⊤ : Submodule R N)) f
    (Submodule.smul_top_le_comap_smul_top I f)
  constructor
  · intro h0
    ext x
    have hcomp := quotTensorEquivQuotSMul_comp_baseChange I f
    have happ := _root_.LinearMap.congr_fun hcomp ((1 : R ⧸ I) ⊗ₜ[R] x)
    rw [h0] at happ
    simpa [qf] using happ.symm
  · intro hq0
    apply _root_.LinearMap.restrictScalars_injective R
    apply _root_.LinearMap.ext
    intro t
    apply (TensorProduct.quotTensorEquivQuotSMul N I).injective
    have hcomp := _root_.LinearMap.congr_fun (quotTensorEquivQuotSMul_comp_baseChange I f) t
    have hqf0 : qf = 0 := hq0
    change (TensorProduct.quotTensorEquivQuotSMul N I)
      ((f.baseChange (R ⧸ I)).restrictScalars R t) =
      qf ((TensorProduct.quotTensorEquivQuotSMul M I) t) at hcomp
    rw [hcomp, hqf0, _root_.LinearMap.zero_apply, _root_.LinearMap.restrictScalars_zero,
      _root_.LinearMap.zero_apply, map_zero]

/-- The base change of `f : M →ₗ[R] N` to `R ⧸ Ring.jacobson R` vanishes if and only if
`modJacobson f = 0`. -/
theorem baseChange_quotient_jacobson_eq_zero_iff (f : M →ₗ[R] N) :
    f.baseChange (R ⧸ Ring.jacobson R) = 0 ↔ modJacobson f = 0 := by
  rw [modJacobson_def]
  exact baseChange_quotient_eq_zero_iff_mapQ_eq_zero (Ring.jacobson R) f

end ModJacobson

end LinearMap

namespace HomologicalComplex

open _root_.HomologicalComplex

section Permanence

universe u v

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
variable {K L : HomologicalComplex (ModuleCat.{v} R) c}

/-- Every complex of `R`-modules whose differentials all vanish is minimal. -/
theorem IsMinimal.of_d_eq_zero (hd : ∀ i j, K.d i j = 0) : K.IsMinimal := by
  rw [isMinimal_iff]
  intro i j
  rw [hd i j, ModuleCat.hom_zero, LinearMap.range_zero]
  exact bot_le

/-- Every zero-differential graded complex `graded c E` of `R`-modules is minimal. -/
@[scoped simp]
theorem isMinimal_graded (E : ι → ModuleCat.{v} R) :
    (graded c E).IsMinimal :=
  IsMinimal.of_d_eq_zero fun _ _ ↦ rfl

/-- Every single-degree complex `(single (ModuleCat R) c j).obj M` is minimal. -/
@[scoped simp]
theorem isMinimal_single [DecidableEq ι] (j : ι) (M : ModuleCat.{v} R) :
    ((single (ModuleCat.{v} R) c j).obj M).IsMinimal :=
  IsMinimal.of_d_eq_zero fun i k ↦ single_obj_d c j M i k

/-- Every complex whose terms are all subsingleton modules is minimal. -/
theorem isMinimal_of_forall_subsingleton (h : ∀ i, Subsingleton (K.X i)) :
    K.IsMinimal := by
  refine IsMinimal.of_d_eq_zero fun i j ↦ ?_
  have hzero : IsZero (K.X j) := (ModuleCat.isZero_iff_subsingleton (M := K.X j)).2 (h j)
  exact hzero.eq_of_tgt _ _

/-- When the Jacobson radical of `R` vanishes, a complex of `R`-modules is minimal if and only if
every differential of `K` is zero. -/
theorem isMinimal_iff_d_eq_zero_of_jacobson_eq_bot (hJ : Ring.jacobson R = ⊥) :
    K.IsMinimal ↔ ∀ i j, K.d i j = 0 := by
  refine ⟨fun hK i j ↦ ?_, IsMinimal.of_d_eq_zero⟩
  ext x
  have hx := hK.d_apply_mem i j x
  rw [hJ, Submodule.bot_smul, Submodule.mem_bot] at hx
  simpa using hx

/-- Over a commutative semisimple ring `R`, a complex of `R`-modules is minimal if and only if all
of its differentials vanish. -/
theorem isMinimal_iff_d_eq_zero_of_isSemisimpleRing [IsSemisimpleRing R] :
    K.IsMinimal ↔ ∀ i j, K.d i j = 0 :=
  isMinimal_iff_d_eq_zero_of_jacobson_eq_bot (IsSemisimpleRing.jacobson_eq_bot R)

/-- Over a field `F`, a complex of `F`-vector spaces is minimal if and only if all of its
differentials vanish. -/
theorem isMinimal_iff_d_eq_zero_of_field {F : Type u} [Field F]
    {K : HomologicalComplex (ModuleCat.{v} F) c} :
    K.IsMinimal ↔ ∀ i j, K.d i j = 0 :=
  isMinimal_iff_d_eq_zero_of_isSemisimpleRing

/-- Minimality descends along any split chain retraction `s : L ⟶ K`, `r : K ⟶ L` satisfying
`s ≫ r = 𝟙 L`. -/
theorem IsMinimal.of_comp_eq_id (hK : K.IsMinimal) {s : L ⟶ K} {r : K ⟶ L} (hsr : s ≫ r = 𝟙 L) :
    L.IsMinimal := by
  rw [isMinimal_iff]
  intro i j
  rintro _ ⟨y, rfl⟩
  have hcomm : s.f i ≫ K.d i j ≫ r.f j = L.d i j := by
    rw [s.comm_assoc i j, ← comp_f, hsr, id_f, comp_id]
  have hy : (L.d i j).hom y = (r.f j).hom ((K.d i j).hom ((s.f i).hom y)) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomm.symm) y
  rw [hy]
  exact Submodule.smul_top_le_comap_smul_top (Ring.jacobson R) (r.f j).hom
    (hK.d_apply_mem i j ((s.f i).hom y))

/-- Minimality is closed under categorical retracts `Retract L K` in
`HomologicalComplex (ModuleCat R) c`. -/
theorem IsMinimal.of_retract (hK : K.IsMinimal) (h : Retract L K) : L.IsMinimal :=
  IsMinimal.of_comp_eq_id hK h.retract

end Permanence

end HomologicalComplex

namespace CategoryTheory.Iso

universe u v

/-- Isomorphic homological complexes of `R`-modules have the same minimality status. -/
theorem isMinimal_iff {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex (ModuleCat.{v} R) c} (e : K ≅ L) :
    K.IsMinimal ↔ L.IsMinimal :=
  ⟨fun hK ↦ hK.of_iso e, fun hL ↦ hL.of_iso e.symm⟩

end CategoryTheory.Iso

namespace HomologicalComplex

open _root_.HomologicalComplex

section Permanence

universe u v

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
variable {K L : HomologicalComplex (ModuleCat.{v} R) c}

/-- The binary biproduct `K ⊞ L` of two homological complexes of `R`-modules is minimal if and
only if both `K` and `L` are minimal. -/
@[scoped simp]
theorem isMinimal_biprod_iff (K L : HomologicalComplex (ModuleCat.{v} R) c) :
    (K ⊞ L).IsMinimal ↔ K.IsMinimal ∧ L.IsMinimal := by
  constructor
  · intro hKL
    exact ⟨IsMinimal.of_comp_eq_id hKL biprod.inl_fst,
      IsMinimal.of_comp_eq_id hKL biprod.inr_snd⟩
  · rintro ⟨hK, hL⟩
    rw [isMinimal_iff]
    intro i j
    rintro _ ⟨x, rfl⟩
    let π₁ : (K ⊞ L) ⟶ K := biprod.fst
    let π₂ : (K ⊞ L) ⟶ L := biprod.snd
    let ι₁ : K ⟶ (K ⊞ L) := biprod.inl
    let ι₂ : L ⟶ (K ⊞ L) := biprod.inr
    have htot : (K ⊞ L).d i j =
        (π₁.f i ≫ K.d i j ≫ ι₁.f j) + (π₂.f i ≫ L.d i j ≫ ι₂.f j) := by
      calc
        (K ⊞ L).d i j = (K ⊞ L).d i j ≫ 𝟙 ((K ⊞ L).X j) := (comp_id _).symm
        _ = (K ⊞ L).d i j ≫ (π₁.f j ≫ ι₁.f j + π₂.f j ≫ ι₂.f j) := by
          rw [biprod_total_f]
        _ = ((K ⊞ L).d i j ≫ π₁.f j) ≫ ι₁.f j + ((K ⊞ L).d i j ≫ π₂.f j) ≫ ι₂.f j := by
          simp [Preadditive.comp_add, assoc]
        _ = (π₁.f i ≫ K.d i j ≫ ι₁.f j) + (π₂.f i ≫ L.d i j ≫ ι₂.f j) := by
          rw [← π₁.comm i j, ← π₂.comm i j, assoc, assoc]
    have hx : ((K ⊞ L).d i j).hom x =
        (ι₁.f j).hom ((K.d i j).hom ((π₁.f i).hom x)) +
          (ι₂.f j).hom ((L.d i j).hom ((π₂.f i).hom x)) := by
      simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, _root_.LinearMap.add_apply,
        _root_.LinearMap.comp_apply] using
        _root_.LinearMap.congr_fun (congrArg ModuleCat.Hom.hom htot) x
    rw [hx]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_top_le_comap_smul_top (Ring.jacobson R) (ι₁.f j).hom
        (hK.d_apply_mem i j ((π₁.f i).hom x))
    · exact Submodule.smul_top_le_comap_smul_top (Ring.jacobson R) (ι₂.f j).hom
        (hL.d_apply_mem i j ((π₂.f i).hom x))

/-- For distinct related degrees `i₀ ≠ i₁`, the two-term complex `double f hi₀₁` of `R`-modules is
minimal if and only if `LinearMap.range f.hom ≤ Ring.jacobson R • ⊤`. -/
theorem isMinimal_double_iff {M₀ M₁ : ModuleCat.{v} R} (f : M₀ ⟶ M₁)
    {i₀ i₁ : ι} (hi₀₁ : c.Rel i₀ i₁) (hne : i₀ ≠ i₁) :
    (double f hi₀₁).IsMinimal ↔
      _root_.LinearMap.range f.hom ≤ Ring.jacobson R • (⊤ : Submodule R M₁) := by
  constructor
  · intro hmin
    rintro _ ⟨x, rfl⟩
    have hd : f = (doubleXIso₀ f hi₀₁).inv ≫ (double f hi₀₁).d i₀ i₁ ≫
        (doubleXIso₁ f hi₀₁ hne).hom := by
      simp [double_d f hi₀₁ hne]
    have hx : f.hom x = ((doubleXIso₁ f hi₀₁ hne).hom).hom
        (((double f hi₀₁).d i₀ i₁).hom (((doubleXIso₀ f hi₀₁).inv).hom x)) := by
      simpa only [ModuleCat.hom_comp, _root_.LinearMap.comp_apply] using
        _root_.LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hd) x
    rw [hx]
    exact Submodule.smul_top_le_comap_smul_top (Ring.jacobson R)
      ((doubleXIso₁ f hi₀₁ hne).hom).hom
      (hmin.d_apply_mem i₀ i₁ (((doubleXIso₀ f hi₀₁).inv).hom x))
  · intro hf
    rw [isMinimal_iff]
    intro i j
    by_cases hi : i = i₀
    · subst hi
      by_cases hj : j = i₁
      · subst hj
        rintro _ ⟨x, rfl⟩
        have hx : ((double f hi₀₁).d i j).hom x =
            ((doubleXIso₁ f hi₀₁ hne).inv).hom (f.hom (((doubleXIso₀ f hi₀₁).hom).hom x)) := by
          simpa only [ModuleCat.hom_comp, _root_.LinearMap.comp_apply] using
            _root_.LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (double_d f hi₀₁ hne)) x
        rw [hx]
        exact Submodule.smul_top_le_comap_smul_top (Ring.jacobson R)
          ((doubleXIso₁ f hi₀₁ hne).inv).hom
          (hf (_root_.LinearMap.mem_range_self f.hom (((doubleXIso₀ f hi₀₁).hom).hom x)))
      · rw [double_d_eq_zero₁ f hi₀₁ i j hj, ModuleCat.hom_zero, _root_.LinearMap.range_zero]
        exact bot_le
    · rw [double_d_eq_zero₀ f hi₀₁ i j hi, ModuleCat.hom_zero, _root_.LinearMap.range_zero]
      exact bot_le

private lemma isMinimal_intShift_iff {c : ComplexShape ℤ}
    {K K' : HomologicalComplex (ModuleCat.{v} R) c} (a : ℤ)
    (e : ∀ i : ℤ, K'.X i ≅ K.X (i + a))
    (hd : ∀ i j : ℤ,
      K'.d i j = (e i).hom ≫ ((a.negOnePow : ℤ) • K.d (i + a) (j + a)) ≫ (e j).inv) :
    K'.IsMinimal ↔ K.IsMinimal := by
  rw [isMinimal_iff, isMinimal_iff]
  constructor
  · intro h m n
    rintro _ ⟨x, rfl⟩
    let isoM : K.X m ≅ K'.X (m - a) :=
      K.XIsoOfEq (sub_add_cancel m a).symm ≪≫ (e (m - a)).symm
    let isoN : K'.X (n - a) ≅ K.X n :=
      e (n - a) ≪≫ K.XIsoOfEq (sub_add_cancel n a)
    have hm := h (m - a) (n - a)
      (_root_.LinearMap.mem_range_self (K'.d (m - a) (n - a)).hom (isoM.hom.hom x))
    have hcomp : isoM.hom ≫ K'.d (m - a) (n - a) ≫ isoN.hom = (a.negOnePow : ℤ) • K.d m n := by
      simp [isoM, isoN, hd, assoc, Linear.smul_comp, Linear.comp_smul]
    have hmem := Submodule.smul_top_le_comap_smul_top (Ring.jacobson R) isoN.hom.hom hm
    have hx : isoN.hom.hom ((K'.d (m - a) (n - a)).hom (isoM.hom.hom x)) =
        (a.negOnePow : ℤ) • (K.d m n).hom x := by
      simpa only [ModuleCat.hom_comp, _root_.LinearMap.comp_apply, ModuleCat.hom_zsmul,
        _root_.LinearMap.smul_apply] using
        _root_.LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp) x
    rw [Submodule.mem_comap, hx] at hmem
    have hunit := Submodule.smul_mem (Ring.jacobson R • (⊤ : Submodule R (K.X n)))
      ((a.negOnePow⁻¹ : ℤˣ) : R) hmem
    rwa [← Int.cast_smul_eq_zsmul R (a.negOnePow : ℤ), smul_smul, ← Int.cast_mul,
      Units.inv_mul, Int.cast_one, one_smul] at hunit
  · intro h i j
    rintro _ ⟨x, rfl⟩
    have hx : (K'.d i j).hom x =
        (e j).inv.hom ((a.negOnePow : ℤ) • (K.d (i + a) (j + a)).hom ((e i).hom.hom x)) := by
      simpa only [ModuleCat.hom_comp, _root_.LinearMap.comp_apply, ModuleCat.hom_zsmul,
        _root_.LinearMap.smul_apply] using
        _root_.LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hd i j)) x
    rw [hx]
    refine Submodule.smul_top_le_comap_smul_top (Ring.jacobson R) (e j).inv.hom ?_
    rw [← Int.cast_smul_eq_zsmul R (a.negOnePow : ℤ)]
    exact Submodule.smul_mem _ _ (h (i + a) (j + a) (_root_.LinearMap.mem_range_self _ _))

end Permanence

end HomologicalComplex

namespace CochainComplex

universe u v

/-- Shifting a `ℤ`-indexed cochain complex of `R`-modules by any integer `a : ℤ` preserves and
reflects minimality. -/
@[scoped simp]
theorem isMinimal_shift_iff {R : Type u} [CommRing R]
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (a : ℤ) :
    (K⟦a⟧).IsMinimal ↔ K.IsMinimal :=
  HomologicalComplex.isMinimal_intShift_iff a (fun _ ↦ Iso.refl _) fun i j ↦ by
    simp [CochainComplex.shiftFunctor_obj_d', Units.smul_def]

end CochainComplex

namespace ChainComplex

universe u v

/-- Shifting a `ℤ`-indexed chain complex of `R`-modules by any integer `a : ℤ` preserves and
reflects minimality. -/
@[scoped simp]
theorem isMinimal_shift_iff {R : Type u} [CommRing R]
    (K : ChainComplex (ModuleCat.{v} R) ℤ) (a : ℤ) :
    (K⟦a⟧).IsMinimal ↔ K.IsMinimal :=
  HomologicalComplex.isMinimal_intShift_iff a (fun _ ↦ Iso.refl _) fun i j ↦ by
    simp [ChainComplex.shiftFunctor_obj_d', Units.smul_def]

end ChainComplex

namespace HomologicalComplex

open _root_.HomologicalComplex

section RadicalQuotient

universe u v

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

/-- The `R`-linear map `(K.X i) ⧸ (J(R) • ⊤) →ₗ[R] (K.X j) ⧸ (J(R) • ⊤)` induced by the
differential `K.d i j` of a homological complex `K` modulo the Jacobson radical. -/
def modJacobsonMap (K : HomologicalComplex (ModuleCat.{v} R) c) (i j : ι) :
    (K.X i ⧸ (Ring.jacobson R • (⊤ : Submodule R (K.X i)))) →ₗ[R]
      (K.X j ⧸ (Ring.jacobson R • (⊤ : Submodule R (K.X j)))) :=
  LinearMap.modJacobson (K.d i j).hom

/-- Definitional characterization of `PaperLib.HomologicalComplex.modJacobsonMap`. -/
lemma modJacobsonMap_def (K : HomologicalComplex (ModuleCat.{v} R) c) (i j : ι) :
    modJacobsonMap K i j = LinearMap.modJacobson (K.d i j).hom :=
  (rfl)

/-- Action of `modJacobsonMap K i j` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp, grind =]
lemma modJacobsonMap_mk (K : HomologicalComplex (ModuleCat.{v} R) c) (i j : ι) (x : K.X i) :
    modJacobsonMap K i j (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ((K.d i j).hom x) := by
  simp [modJacobsonMap]

/-- Consecutive differentials modulo `J(R) • ⊤` compose to zero. -/
@[simp]
lemma modJacobsonMap_comp (K : HomologicalComplex (ModuleCat.{v} R) c) (i j k : ι) :
    (modJacobsonMap K j k).comp (modJacobsonMap K i j) = 0 := by
  rw [modJacobsonMap_def, modJacobsonMap_def, ← LinearMap.modJacobson_comp, ← ModuleCat.hom_comp,
    K.d_comp_d i j k, ModuleCat.hom_zero, LinearMap.modJacobson_zero]

/-- Three-way `List.TFAE` equivalence characterizing minimal complexes via vanishing of the
induced differential modulo `J(R) K` and vanishing of the base-changed differential over
`R ⧸ Ring.jacobson R`. -/
theorem isMinimal_tfae (K : HomologicalComplex (ModuleCat.{v} R) c) :
    List.TFAE
      [K.IsMinimal,
       ∀ i j, modJacobsonMap K i j = 0,
       ∀ i j, (K.d i j).hom.baseChange (R ⧸ Ring.jacobson R) = 0] := by
  tfae_have 1 ↔ 2 := by
    rw [isMinimal_iff]
    refine forall₂_congr fun i j ↦ ?_
    rw [modJacobsonMap_def, LinearMap.modJacobson_eq_zero_iff]
  tfae_have 2 ↔ 3 := by
    refine forall₂_congr fun i j ↦ ?_
    rw [modJacobsonMap_def, LinearMap.baseChange_quotient_jacobson_eq_zero_iff]
  tfae_finish

/-- A complex `K` of `R`-modules is minimal if and only if every induced differential
`modJacobsonMap K i j` modulo `J(R) K` is zero. -/
theorem isMinimal_iff_modJacobsonMap_eq_zero
    (K : HomologicalComplex (ModuleCat.{v} R) c) :
    K.IsMinimal ↔ ∀ i j, modJacobsonMap K i j = 0 :=
  (isMinimal_tfae K).out 1 2

/-- A complex `K` of `R`-modules is minimal if and only if every differential becomes zero after
base change along `R →+* R ⧸ Ring.jacobson R`. -/
theorem isMinimal_iff_baseChange_quotient_jacobson_eq_zero
    (K : HomologicalComplex (ModuleCat.{v} R) c) :
    K.IsMinimal ↔ ∀ i j, (K.d i j).hom.baseChange (R ⧸ Ring.jacobson R) = 0 :=
  (isMinimal_tfae K).out 1 3

/-- Over a local ring `(R, 𝔪, κ)`, a complex `K` of `R`-modules is minimal if and only if every
differential vanishes after base change to the residue field `IsLocalRing.ResidueField R`. -/
theorem isMinimal_iff_baseChange_residueField_eq_zero [IsLocalRing R]
    (K : HomologicalComplex (ModuleCat.{v} R) c) :
    K.IsMinimal ↔ ∀ i j, (K.d i j).hom.baseChange (IsLocalRing.ResidueField R) = 0 := by
  rw [isMinimal_iff_range_le_maximalIdeal_smul]
  refine forall₂_congr fun i j ↦ ?_
  change _root_.LinearMap.range (K.d i j).hom ≤ IsLocalRing.maximalIdeal R • ⊤ ↔
    (K.d i j).hom.baseChange (R ⧸ IsLocalRing.maximalIdeal R) = 0
  rw [LinearMap.baseChange_quotient_eq_zero_iff_mapQ_eq_zero]
  constructor
  · intro hf
    apply _root_.LinearMap.ext
    rintro ⟨x⟩
    exact (Submodule.Quotient.mk_eq_zero _).2
      (hf (_root_.LinearMap.mem_range_self (K.d i j).hom x))
  · intro hq
    rintro _ ⟨x, rfl⟩
    have hx : Submodule.mapQ
        (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (K.X i)))
        (IsLocalRing.maximalIdeal R • (⊤ : Submodule R (K.X j))) (K.d i j).hom
        (Submodule.smul_top_le_comap_smul_top (IsLocalRing.maximalIdeal R) (K.d i j).hom)
        (Submodule.Quotient.mk x) = 0 := by
      simp [hq]
    rwa [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx

end RadicalQuotient

end HomologicalComplex

section Rigidity

universe u v

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}
variable {K L : HomologicalComplex (ModuleCat.{v} R) c}

namespace HomotopyEquiv

/-- Every chain homotopy equivalence `e : HomotopyEquiv K L` between minimal complexes of finitely
generated `R`-modules upgrades to an isomorphism `K ≅ L` of homological complexes with forward
morphism `e.hom`. -/
noncomputable def toIsoOfIsMinimal (e : _root_.HomotopyEquiv K L)
    (hK : K.IsMinimal) (hL : L.IsMinimal)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Finite R (L.X i)] :
    K ≅ L :=
  have := hK.isIso_hom_of_homotopyEquiv hL e
  asIso e.hom

/-- The forward morphism of `toIsoOfIsMinimal e hK hL` is definitionally `e.hom`. -/
@[simp]
lemma toIsoOfIsMinimal_hom (e : _root_.HomotopyEquiv K L)
    (hK : K.IsMinimal) (hL : L.IsMinimal)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Finite R (L.X i)] :
    (toIsoOfIsMinimal e hK hL).hom = e.hom :=
  (rfl)

end HomotopyEquiv

namespace HomologicalComplex

open _root_.HomologicalComplex

namespace IsMinimal

/-- Degreewise `R`-linear equivalence `(K.X i) ≃ₗ[R] (L.X i)` induced by a chain homotopy
equivalence `e : HomotopyEquiv K L` between minimal complexes of finitely generated `R`-modules. -/
noncomputable def degreewiseLinearEquivOfHomotopyEquiv
    (hK : K.IsMinimal) (hL : L.IsMinimal)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Finite R (L.X i)]
    (e : _root_.HomotopyEquiv K L) (i : ι) :
    (K.X i) ≃ₗ[R] (L.X i) :=
  ((HomologicalComplex.eval (ModuleCat.{v} R) c i).mapIso
    (HomotopyEquiv.toIsoOfIsMinimal e hK hL)).toLinearEquiv

/-- Pointwise evaluation of `degreewiseLinearEquivOfHomotopyEquiv` agrees with `(e.hom.f i).hom`. -/
@[simp]
lemma degreewiseLinearEquivOfHomotopyEquiv_apply
    (hK : K.IsMinimal) (hL : L.IsMinimal)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Finite R (L.X i)]
    (e : _root_.HomotopyEquiv K L) (i : ι) (x : K.X i) :
    degreewiseLinearEquivOfHomotopyEquiv hK hL e i x = (e.hom.f i).hom x := by
  simp [degreewiseLinearEquivOfHomotopyEquiv]

/-- Two minimal complexes `K` and `L` of finitely generated `R`-modules are chain homotopy
equivalent if and only if they are isomorphic as homological complexes. -/
theorem nonempty_homotopyEquiv_iff_nonempty_iso
    (hK : K.IsMinimal) (hL : L.IsMinimal)
    [∀ i, Module.Finite R (K.X i)] [∀ i, Module.Finite R (L.X i)] :
    Nonempty (_root_.HomotopyEquiv K L) ↔ Nonempty (K ≅ L) :=
  ⟨fun ⟨e⟩ ↦ ⟨HomotopyEquiv.toIsoOfIsMinimal e hK hL⟩,
   fun ⟨e⟩ ↦ ⟨_root_.HomotopyEquiv.ofIso e⟩⟩

/-- Three-way `List.TFAE` contractibility rigidity theorem for a minimal complex `K` of finitely
generated `R`-modules: `K` admits a contracting null-homotopy `Homotopy (𝟙 K) 0` if and only if `K`
is a zero object in `HomologicalComplex (ModuleCat R) c`, if and only if every degreewise module
`K.X i` is subsingleton. -/
theorem contractible_tfae (hK : K.IsMinimal) [∀ i, Module.Finite R (K.X i)] :
    List.TFAE
      [Nonempty (Homotopy (𝟙 K) 0),
       IsZero K,
       ∀ i, Subsingleton (K.X i)] := by
  tfae_have 1 → 3 := by
    rintro ⟨h⟩ i
    have hiso : IsIso (0 : K ⟶ K) := hK.isIso_of_homotopy_id h.symm
    have hid : 𝟙 K = 0 := by
      calc
        𝟙 K = (0 : K ⟶ K) ≫ inv (0 : K ⟶ K) := (IsIso.hom_inv_id (0 : K ⟶ K)).symm
        _ = 0 := Limits.zero_comp
    have hid_i : 𝟙 (K.X i) = 0 := by
      simpa using congrArg (fun φ : K ⟶ K ↦ φ.f i) hid
    exact (ModuleCat.isZero_iff_subsingleton (M := K.X i)).1
      ((IsZero.iff_id_eq_zero (K.X i)).2 hid_i)
  tfae_have 3 → 2 := by
    intro hall
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.hom_ext
    intro i
    simpa only [id_f, zero_f] using
      ((IsZero.iff_id_eq_zero (K.X i)).1
        ((ModuleCat.isZero_iff_subsingleton (M := K.X i)).2 (hall i)))
  tfae_have 2 → 1 := by
    intro hzero
    exact ⟨Homotopy.ofEq (hzero.eq_of_src (𝟙 K) 0)⟩
  tfae_finish

/-- A minimal complex `K` of finitely generated `R`-modules is contractible if and only if `K` is a
zero object. -/
theorem nonempty_homotopy_id_zero_iff_isZero
    (hK : K.IsMinimal) [∀ i, Module.Finite R (K.X i)] :
    Nonempty (Homotopy (𝟙 K) 0) ↔ IsZero K :=
  (contractible_tfae hK).out 1 2

/-- A minimal complex `K` of finitely generated `R`-modules is contractible if and only if every
term `K.X i` is subsingleton. -/
theorem nonempty_homotopy_id_zero_iff_forall_subsingleton
    (hK : K.IsMinimal) [∀ i, Module.Finite R (K.X i)] :
    Nonempty (Homotopy (𝟙 K) 0) ↔ ∀ i, Subsingleton (K.X i) :=
  (contractible_tfae hK).out 1 3

end IsMinimal

end HomologicalComplex

end Rigidity

namespace HomologicalComplex

open _root_.HomologicalComplex

section SeparationWitnesses

private lemma two_mem_jacobson_zmod_four :
    (2 : ZMod 4) ∈ Ring.jacobson (ZMod 4) := by
  rw [Ring.mem_jacobson_iff]
  intro y
  have hsq : ((2 : ZMod 4) * y + 1) * ((2 : ZMod 4) * y + 1) = 1 := by
    revert y
    decide
  exact IsUnit.of_mul_eq_one ((2 : ZMod 4) * y + 1) hsq

private lemma one_not_mem_jacobson_int :
    (1 : ℤ) ∉ Ring.jacobson ℤ := by
  rw [Ring.mem_jacobson_iff]
  intro hall
  have hu := hall (-1)
  norm_num at hu

/-- Positive witness on `ChainComplex (ModuleCat (ZMod 4)) ℕ`: the two-term complex
`ZMod 4 --(2 • 𝟙)--> ZMod 4` in degrees `1` and `0` is minimal. -/
theorem isMinimal_double_two_zmod_four :
    (double ((2 : ZMod 4) • 𝟙 (ModuleCat.of (ZMod 4) (ZMod 4)))
      (by simp : (ComplexShape.down ℕ).Rel 1 0)).IsMinimal := by
  rw [isMinimal_double_iff _ _ (by decide)]
  rintro _ ⟨x, rfl⟩
  have hx : (((2 : ZMod 4) • 𝟙 (ModuleCat.of (ZMod 4) (ZMod 4))).hom) x = (2 : ZMod 4) • x :=
    rfl
  rw [hx]
  exact Submodule.smul_mem_smul two_mem_jacobson_zmod_four Submodule.mem_top

/-- Separation witness over `ZMod 4`: the minimal two-term complex `ZMod 4 --(2 • 𝟙)--> ZMod 4`
does not have identically zero differentials. -/
theorem not_d_eq_zero_double_two_zmod_four :
    ¬ (∀ i j : ℕ,
      (double ((2 : ZMod 4) • 𝟙 (ModuleCat.of (ZMod 4) (ZMod 4)))
        (by simp : (ComplexShape.down ℕ).Rel 1 0)).d i j = 0) := by
  intro hall
  let f : ModuleCat.of (ZMod 4) (ZMod 4) ⟶ ModuleCat.of (ZMod 4) (ZMod 4) :=
    (2 : ZMod 4) • 𝟙 (ModuleCat.of (ZMod 4) (ZMod 4))
  let hrel : (ComplexShape.down ℕ).Rel 1 0 := by simp
  have hd : f = (doubleXIso₀ f hrel).inv ≫ (double f hrel).d 1 0 ≫
      (doubleXIso₁ f hrel (by decide)).hom := by
    simp [double_d f hrel (by decide)]
  rw [hall 1 0, Limits.zero_comp, Limits.comp_zero] at hd
  have h20 : (2 : ZMod 4) = 0 := by
    simpa [f] using _root_.LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hd) (1 : ZMod 4)
  revert h20
  decide

/-- Non-contractibility witness over `ZMod 4`: the minimal two-term complex
`ZMod 4 --(2 • 𝟙)--> ZMod 4` is not contractible. -/
theorem not_nonempty_homotopy_id_zero_double_two_zmod_four :
    ¬ Nonempty (Homotopy
      (𝟙 (double ((2 : ZMod 4) • 𝟙 (ModuleCat.of (ZMod 4) (ZMod 4)))
        (by simp : (ComplexShape.down ℕ).Rel 1 0))) 0) := by
  let f : ModuleCat.of (ZMod 4) (ZMod 4) ⟶ ModuleCat.of (ZMod 4) (ZMod 4) :=
    (2 : ZMod 4) • 𝟙 (ModuleCat.of (ZMod 4) (ZMod 4))
  let hrel : (ComplexShape.down ℕ).Rel 1 0 := by simp
  have : Module.Finite (ZMod 4) (ModuleCat.of (ZMod 4) (ZMod 4)) :=
    inferInstanceAs (Module.Finite (ZMod 4) (ZMod 4))
  have hfin : ∀ i : ℕ, Module.Finite (ZMod 4) ((double f hrel).X i) := by
    intro i
    by_cases h1 : i = 1
    · subst h1
      exact Module.Finite.equiv (doubleXIso₀ f hrel).symm.toLinearEquiv
    · by_cases h0 : i = 0
      · subst h0
        exact Module.Finite.equiv (doubleXIso₁ f hrel (by decide)).symm.toLinearEquiv
      · have := ModuleCat.subsingleton_of_isZero (isZero_double_X f hrel i h1 h0)
        infer_instance
  rw [IsMinimal.nonempty_homotopy_id_zero_iff_forall_subsingleton isMinimal_double_two_zmod_four]
  intro hall
  have hsub : Subsingleton (ZMod 4) := by
    have : Subsingleton ((double f hrel).X 0) := hall 0
    exact (doubleXIso₁ f hrel (by decide)).symm.toLinearEquiv.toEquiv.subsingleton
  have h01 : (0 : ZMod 4) = 1 := hsub.elim 0 1
  revert h01
  decide

/-- Negative witness on `ChainComplex (ModuleCat ℤ) ℕ`: the two-term identity disk complex
`ℤ --𝟙--> ℤ` in degrees `1` and `0` is not minimal. -/
theorem not_isMinimal_double_id_int :
    ¬ (double (𝟙 (ModuleCat.of ℤ ℤ))
      (by simp : (ComplexShape.down ℕ).Rel 1 0)).IsMinimal := by
  rw [isMinimal_double_iff _ _ (by decide)]
  intro hle
  have hmem : (1 : ℤ) ∈ Ring.jacobson ℤ • (⊤ : Submodule ℤ (ModuleCat.of ℤ ℤ)) :=
    hle (_root_.LinearMap.mem_range_self _ (1 : ℤ))
  have hmem' : (1 : ℤ) ∈ (Ring.jacobson ℤ • (⊤ : Submodule ℤ ℤ)) := hmem
  simp only [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Algebra.algebraMap_self,
    Ideal.map_id] at hmem'
  exact one_not_mem_jacobson_int hmem'

/-- Existential witness exhibiting a `[Nontrivial]` minimal chain complex over `ZMod 4` with
nonzero differential that is not contractible. -/
theorem exists_nontrivial_isMinimal_and_d_ne_zero :
    ∃ K : _root_.ChainComplex (ModuleCat.{0} (ZMod 4)) ℕ,
      Nontrivial (K.X 0) ∧ K.IsMinimal ∧ (∃ i j, K.d i j ≠ 0) ∧
        ¬ Nonempty (Homotopy (𝟙 K) 0) := by
  let f : ModuleCat.of (ZMod 4) (ZMod 4) ⟶ ModuleCat.of (ZMod 4) (ZMod 4) :=
    (2 : ZMod 4) • 𝟙 (ModuleCat.of (ZMod 4) (ZMod 4))
  let hrel : (ComplexShape.down ℕ).Rel 1 0 := by simp
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨double f hrel,
    (doubleXIso₁ f hrel (by decide)).toLinearEquiv.toEquiv.nontrivial,
    isMinimal_double_two_zmod_four, ?_,
    not_nonempty_homotopy_id_zero_double_two_zmod_four⟩
  by_contra! hall
  exact not_d_eq_zero_double_two_zmod_four hall

/-- Existential witness exhibiting a `[Nontrivial]` contractible chain complex over `ℤ` that is not
minimal. -/
theorem exists_nontrivial_contractible_and_not_isMinimal :
    ∃ K : _root_.ChainComplex (ModuleCat.{0} ℤ) ℕ,
      Nontrivial (K.X 0) ∧ Nonempty (Homotopy (𝟙 K) 0) ∧ ¬ K.IsMinimal := by
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := 𝟙 (ModuleCat.of ℤ ℤ)
  let hrel : (ComplexShape.down ℕ).Rel 1 0 := by simp
  let s : ∀ i j : ℕ, (double f hrel).X i ⟶ (double f hrel).X j := fun i j ↦
    if h : i = 0 ∧ j = 1 then
      ((double f hrel).XIsoOfEq h.1).hom ≫ (doubleXIso₁ f hrel (by decide)).hom ≫
        (doubleXIso₀ f hrel).inv ≫ ((double f hrel).XIsoOfEq h.2).inv
    else 0
  have hs01 : s 0 1 = (doubleXIso₁ f hrel (by decide)).hom ≫ (doubleXIso₀ f hrel).inv := by
    simp [s]
  have hhom : Nonempty (Homotopy (𝟙 (double f hrel)) 0) := by
    refine ⟨{ hom := s
              zero := fun i j hij ↦ by
                dsimp only [s]
                rw [dite_eq_right]
                rintro ⟨rfl, rfl⟩
                exact hij hrel
              comm := fun i ↦ ?_ }⟩
    by_cases h1 : i = 1
    · subst h1
      rw [id_f, zero_f, add_zero, dNext_eq s hrel, hs01, double_d f hrel (by decide),
        prevD_eq_toPrev_dTo]
      have hdTo : (double f hrel).dTo 1 = 0 := double_d_eq_zero₁ f hrel _ 1 (by decide)
      rw [hdTo, Limits.comp_zero, add_zero]
      simp [f]
    · by_cases h0 : i = 0
      · subst h0
        rw [id_f, zero_f, add_zero, prevD_eq s hrel, hs01, double_d f hrel (by decide),
          dNext_eq_dFrom_fromNext]
        have hdFrom : (double f hrel).dFrom 0 = 0 := double_d_eq_zero₀ f hrel 0 _ (by decide)
        rw [hdFrom, Limits.zero_comp, zero_add]
        simp [f]
      · exact (isZero_double_X f hrel i h1 h0).eq_of_src _ _
  exact ⟨double f hrel,
    (doubleXIso₁ f hrel (by decide)).toLinearEquiv.toEquiv.nontrivial,
    hhom, not_isMinimal_double_id_int⟩

end SeparationWitnesses

end HomologicalComplex

end PaperLib

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Finiteness.Bilinear
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Serre Classes of Finitely Generated and Finite Abelian Groups

This module develops Serre's theory of the Serre ring $\mathcal{C}_{\mathrm{fg}}$ of finitely
generated abelian groups (`Module.Finite ℤ A`) and its two-sided torsion tensor ideal
$\mathcal{C}_{\mathrm{fin}}$ of finite abelian groups (`Finite A`) (Serre 1953; Weibel 1994).
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Algebra.Module.AbelianSerreClass.addMonoidHomIntLinearEquiv`: canonical `ℤ`-linear
  equivalence `(A →+ B) ≃ₗ[ℤ] (A →ₗ[ℤ] B)`.
* `PaperLib.Algebra.Module.AbelianSerreClass.isFinitelyGeneratedObj`: categorical
  `ObjectProperty AddCommGrpCat.{u}` cutting out $\mathcal{C}_{\mathrm{fg}}$.
* `PaperLib.Algebra.Module.AbelianSerreClass.ratTensorProdEquiv`: canonical `ℚ`-linear
  equivalence `(ℚ ⊗[ℤ] (A × B)) ≃ₗ[ℚ] (ℚ ⊗[ℤ] A) × (ℚ ⊗[ℤ] B)`.
* `PaperLib.Algebra.Module.AbelianSerreClass.isFiniteAbelianObj`: categorical
  `ObjectProperty AddCommGrpCat.{u}` cutting out $\mathcal{C}_{\mathrm{fin}}$.
* `PaperLib.Algebra.Module.AbelianSerreClass.InfiniteBooleanTorsion`: the countable Boolean
  torsion group `⨁ (_ : ℕ), ZMod 2`.

## Main results

* `finite_int_iff_isNoetherian`, `finite_int_submodule`, `finite_int_addSubgroup`,
  `finite_int_of_injective`, `finite_int_quotient_addSubgroup`, `finite_int_of_exact`,
  `finite_int_of_coker_ker_five_exact`, `finite_int_of_five_term_exact`,
  `finite_int_tensorProduct`, `finite_rat_ratTensor`, `finite_int_linearMap`,
  `finite_int_addMonoidHom`, `finite_int_prod`, `finite_int_directSum`,
  `prop_isFinitelyGeneratedObj_iff`, `isSerreClass_isFinitelyGeneratedObj`: closure and Serre
  ring properties of $\mathcal{C}_{\mathrm{fg}}$.
* `finite_of_exact`, `finite_iff_fg_and_torsion`, `subsingleton_ratTensor_iff_isTorsion`,
  `finite_iff_fg_and_subsingleton_ratTensor`, `finite_iff_fg_and_finrank_ratTensor_eq_zero`,
  `finite_tensorProduct_of_left`, `finite_tensorProduct_of_right`,
  `prop_isFiniteAbelianObj_iff`, `isSerreClass_isFiniteAbelianObj`: torsion and rationalization
  characterizations, two-sided tensor ideal closure, and Serre class structure of
  $\mathcal{C}_{\mathrm{fin}}$.
* `isTorsion_infiniteBooleanTorsion`, `subsingleton_ratTensor_infiniteBooleanTorsion`,
  `not_finite_infiniteBooleanTorsion`: sharpness counterexample showing `Module.Finite ℤ` is
  indispensable in the rationalization criteria.

## References

* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. (2) **58**
  (1953), 258–294, `doi:10.2307/1969789`.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, `doi:10.1017/cbo9781139644136`.
-/

public section

noncomputable section

open CategoryTheory DirectSum Function TensorProduct

namespace PaperLib.Algebra.Module.AbelianSerreClass

universe u

section SerreClassFG

/-- Over `ℤ`, `Module.Finite ℤ` is equivalent to `IsNoetherian ℤ`. -/
theorem finite_int_iff_isNoetherian (A : Type*) [AddCommGroup A] :
    Module.Finite ℤ A ↔ IsNoetherian ℤ A :=
  ⟨fun _ ↦ isNoetherian_of_isNoetherianRing_of_finite ℤ A, fun _ ↦ Module.IsNoetherian.finite ℤ A⟩

/-- Every `ℤ`-submodule of a finitely generated abelian group is finitely generated over `ℤ`. -/
theorem finite_int_submodule {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (S : Submodule ℤ A) : Module.Finite ℤ S := by
  have hN : IsNoetherian ℤ A := (finite_int_iff_isNoetherian A).mp inferInstance
  exact (finite_int_iff_isNoetherian S).mpr (isNoetherian_of_submodule_of_noetherian ℤ A S hN)

/-- Every additive subgroup of a finitely generated abelian group is finitely generated over `ℤ`. -/
theorem finite_int_addSubgroup {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (H : AddSubgroup A) : Module.Finite ℤ H :=
  finite_int_submodule H.toIntSubmodule

/-- Finitely generated abelian groups are closed under injective additive homomorphisms. -/
theorem finite_int_of_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ B] (f : A →+ B) (hf : Injective f) : Module.Finite ℤ A := by
  have : IsNoetherian ℤ B := (finite_int_iff_isNoetherian B).mp inferInstance
  exact Module.Finite.of_injective f.toIntLinearMap hf

/-- Quotients of finitely generated abelian groups by additive subgroups are finitely generated. -/
theorem finite_int_quotient_addSubgroup {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (H : AddSubgroup A) : Module.Finite ℤ (A ⧸ H) :=
  Module.Finite.of_surjective (QuotientAddGroup.mk' H).toIntLinearMap
    (QuotientAddGroup.mk'_surjective H)

private lemma range_eq_ker_of_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] {f : A →+ B} {g : B →+ C} (hex : Exact f g) : f.range = g.ker := by
  ext y
  exact (hex y).symm

/-- **Three-term exact extension closure of $\mathcal{C}_{\mathrm{fg}}$**: if `A →+ B →+ C` is
exact at `B` and both `A` and `C` are finitely generated over `ℤ`, then `B` is finitely generated
over `ℤ`. -/
theorem finite_int_of_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (hex : Exact f g)
    (hA : Module.Finite ℤ A) (hC : Module.Finite ℤ C) : Module.Finite ℤ B := by
  have : Module.Finite ℤ A := hA
  have : Module.Finite ℤ C := hC
  have hker_fg : Module.Finite ℤ g.ker :=
    range_eq_ker_of_exact hex ▸
      Module.Finite.of_surjective f.rangeRestrict.toIntLinearMap f.rangeRestrict_surjective
  have hquot_fg : Module.Finite ℤ (B ⧸ g.ker) :=
    (Module.Finite.equiv_iff (QuotientAddGroup.quotientKerEquivRange g).toIntLinearEquiv).mpr
      (finite_int_addSubgroup g.range)
  exact (finite_int_iff_isNoetherian B).mpr <|
    (isNoetherian_iff_submodule_quotient g.ker.toIntSubmodule).mpr
      ⟨(finite_int_iff_isNoetherian g.ker).mp hker_fg,
        (finite_int_iff_isNoetherian (B ⧸ g.ker)).mp hquot_fg⟩

/-- **Refined five-term exact middle-term closure of $\mathcal{C}_{\mathrm{fg}}$**: in an exact
sequence `A₁ →[f₁] A₂ →[f₂] B →[g₁] C₁ →[g₂] C₂`, if `A₂ ⧸ f₁.range` and `g₂.ker` are finitely
generated over `ℤ`, then `B` is finitely generated over `ℤ`. -/
theorem finite_int_of_coker_ker_five_exact {A₁ A₂ B C₁ C₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B] [AddCommGroup C₁] [AddCommGroup C₂]
    (f₁ : A₁ →+ A₂) (f₂ : A₂ →+ B) (g₁ : B →+ C₁) (g₂ : C₁ →+ C₂)
    (hex₁ : Exact f₁ f₂) (hex₂ : Exact f₂ g₁) (hex₃ : Exact g₁ g₂)
    (hcoker : Module.Finite ℤ (A₂ ⧸ f₁.range)) (hker : Module.Finite ℤ g₂.ker) :
    Module.Finite ℤ B := by
  have him_f₂ : Module.Finite ℤ f₂.range :=
    (Module.Finite.equiv_iff (QuotientAddGroup.quotientKerEquivRange f₂).toIntLinearEquiv).mp <|
      (Module.Finite.equiv_iff
        (QuotientAddGroup.quotientAddEquivOfEq (range_eq_ker_of_exact hex₁)).toIntLinearEquiv).mp
          hcoker
  let toKerG₂ : B →+ g₂.ker := g₁.codRestrict g₂.ker fun b ↦ (hex₃ (g₁ b)).mpr ⟨b, rfl⟩
  have hex_mid : Exact f₂.range.subtype toKerG₂ := fun b ↦
    ⟨fun hb ↦ let ⟨a, ha⟩ := (hex₂ b).mp (congrArg Subtype.val hb)
      ⟨⟨f₂ a, ⟨a, rfl⟩⟩, ha⟩,
      fun ⟨⟨_, a, rfl⟩, h⟩ ↦ h ▸ Subtype.ext (hex₂.apply_apply_eq_zero a)⟩
  exact finite_int_of_exact f₂.range.subtype toKerG₂ hex_mid him_f₂ hker

/-- **Five-term exact middle-term finiteness**: if `A₁ →+ A₂ →+ B →+ C₁ →+ C₂` is exact with
`A₂` and `C₁` finitely generated over `ℤ`, then `B` is finitely generated over `ℤ`. -/
theorem finite_int_of_five_term_exact {A₁ A₂ B C₁ C₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup B] [AddCommGroup C₁] [AddCommGroup C₂]
    (f₁ : A₁ →+ A₂) (f₂ : A₂ →+ B) (g₁ : B →+ C₁) (g₂ : C₁ →+ C₂)
    (hex₁ : Exact f₁ f₂) (hex₂ : Exact f₂ g₁) (hex₃ : Exact g₁ g₂)
    (hA₂ : Module.Finite ℤ A₂) (hC₁ : Module.Finite ℤ C₁) : Module.Finite ℤ B := by
  have : Module.Finite ℤ A₂ := hA₂
  have : Module.Finite ℤ C₁ := hC₁
  exact finite_int_of_coker_ker_five_exact f₁ f₂ g₁ g₂ hex₁ hex₂ hex₃
    (finite_int_quotient_addSubgroup f₁.range) (finite_int_addSubgroup g₂.ker)

/-- **Tensor product closure of $\mathcal{C}_{\mathrm{fg}}$**: if `A` and `B` are finitely
generated over `ℤ`, then `A ⊗[ℤ] B` is finitely generated over `ℤ`. -/
theorem finite_int_tensorProduct {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : Module.Finite ℤ A) (hB : Module.Finite ℤ B) : Module.Finite ℤ (A ⊗[ℤ] B) := by
  have hfg : (Submodule.map₂ (TensorProduct.mk ℤ A B) ⊤ ⊤).FG :=
    Submodule.FG.map₂ (TensorProduct.mk ℤ A B) hA.fg_top hB.fg_top
  rw [TensorProduct.map₂_mk_top_top_eq_top] at hfg
  exact ⟨hfg⟩

/-- Base change from `ℤ` to `ℚ` sends finitely generated abelian groups to finite-dimensional
`ℚ`-vector spaces (`Module.Finite ℚ (ℚ ⊗[ℤ] A)`). -/
theorem finite_rat_ratTensor {A : Type*} [AddCommGroup A] (hA : Module.Finite ℤ A) :
    Module.Finite ℚ (ℚ ⊗[ℤ] A) := by
  classical
  obtain ⟨s, hs⟩ := hA.fg_top
  refine ⟨⟨s.image (TensorProduct.mk ℤ ℚ A 1), ?_⟩⟩
  rw [Finset.coe_image, ← Submodule.baseChange_span, hs, Submodule.baseChange_top]

/-- Canonical `ℤ`-linear equivalence `(A →+ B) ≃ₗ[ℤ] (A →ₗ[ℤ] B)`. -/
@[expose]
def addMonoidHomIntLinearEquiv (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    (A →+ B) ≃ₗ[ℤ] (A →ₗ[ℤ] B) where
  toFun f := f.toIntLinearMap
  invFun g := g.toAddMonoidHom
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise evaluation of `addMonoidHomIntLinearEquiv`. -/
@[scoped simp]
theorem addMonoidHomIntLinearEquiv_apply {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (a : A) : addMonoidHomIntLinearEquiv A B f a = f a := rfl

/-- **Hom-closure of $\mathcal{C}_{\mathrm{fg}}$**: `A →ₗ[ℤ] B` is finitely generated over `ℤ`. -/
theorem finite_int_linearMap {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : Module.Finite ℤ A) (hB : Module.Finite ℤ B) : Module.Finite ℤ (A →ₗ[ℤ] B) := by
  have : Module.Finite ℤ A := hA
  have : IsNoetherian ℤ B := (finite_int_iff_isNoetherian B).mp hB
  exact (finite_int_iff_isNoetherian (A →ₗ[ℤ] B)).mpr (isNoetherian_linearMap ℤ B A)

/-- **Additive Hom-closure**: `(A →+ B)` preserves `Module.Finite ℤ`. -/
theorem finite_int_addMonoidHom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : Module.Finite ℤ A) (hB : Module.Finite ℤ B) : Module.Finite ℤ (A →+ B) :=
  (Module.Finite.equiv_iff (addMonoidHomIntLinearEquiv A B)).mpr (finite_int_linearMap hA hB)

/-- Binary direct products preserve `Module.Finite ℤ`. -/
theorem finite_int_prod {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : Module.Finite ℤ A) (hB : Module.Finite ℤ B) : Module.Finite ℤ (A × B) := by
  have : IsNoetherian ℤ A := (finite_int_iff_isNoetherian A).mp hA
  have : IsNoetherian ℤ B := (finite_int_iff_isNoetherian B).mp hB
  exact (finite_int_iff_isNoetherian (A × B)).mpr isNoetherian_prod

/-- **Direct-sum closure**: for finite `ι`, `⨁ i, M i` preserves `Module.Finite ℤ`. -/
theorem finite_int_directSum {ι : Type*} [Finite ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] (hM : ∀ i, Module.Finite ℤ (M i)) :
    Module.Finite ℤ (⨁ i, M i) := by
  classical
  cases nonempty_fintype ι
  let e : (⨁ i, M i) ≃+ (∀ i, M i) :=
    { toFun := fun x i ↦ x i
      invFun := DFinsupp.equivFunOnFintype.symm
      left_inv := DFinsupp.equivFunOnFintype.left_inv
      right_inv := DFinsupp.equivFunOnFintype.right_inv
      map_add' := fun x y ↦ funext fun i ↦ DFinsupp.add_apply x y i }
  exact (Module.Finite.equiv_iff e.toIntLinearEquiv).mpr (Module.Finite.pi_iff.mpr hM)

/-- Categorical `ObjectProperty` on `AddCommGrpCat.{u}` cutting out $\mathcal{C}_{\mathrm{fg}}$. -/
@[expose]
def isFinitelyGeneratedObj : ObjectProperty AddCommGrpCat.{u} := fun M ↦ Module.Finite ℤ M

/-- Membership characterization for `isFinitelyGeneratedObj`. -/
theorem prop_isFinitelyGeneratedObj_iff (M : AddCommGrpCat.{u}) :
    isFinitelyGeneratedObj M ↔ Module.Finite ℤ M :=
  Iff.rfl

/-- `isFinitelyGeneratedObj` forms a categorical Serre class on `AddCommGrpCat.{u}`. -/
theorem isSerreClass_isFinitelyGeneratedObj : isFinitelyGeneratedObj.{u}.IsSerreClass where
  exists_zero := ⟨AddCommGrpCat.of PUnit, AddCommGrpCat.isZero_of_subsingleton _,
    inferInstanceAs (Module.Finite ℤ PUnit)⟩
  prop_of_mono {M N} f hf hN := by
    rw [AddCommGrpCat.mono_iff_injective] at hf
    have : Module.Finite ℤ N := hN
    exact finite_int_of_injective f.hom hf
  prop_of_epi {M N} f hf hM := by
    rw [AddCommGrpCat.epi_iff_surjective] at hf
    have : Module.Finite ℤ M := hM
    exact Module.Finite.of_surjective f.hom.toIntLinearMap hf
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have hex : Exact S.f.hom S.g.hom := fun x₂ ↦
      ⟨fun hx₂ ↦ (ShortComplex.ab_exact_iff S).mp hS.exact x₂ hx₂,
        fun ⟨x₁, hx₁⟩ ↦ hx₁ ▸ by simp⟩
    exact finite_int_of_exact S.f.hom S.g.hom hex h₁ h₃

end SerreClassFG

section SerreClassFinite

open scoped nonZeroDivisors

private lemma finite_of_subgroup_and_quotient {B : Type*} [AddCommGroup B] (H : AddSubgroup B)
    (hH : Finite H) (hQ : Finite (B ⧸ H)) : Finite B := by
  have : Finite H := hH
  have : Finite (B ⧸ H) := hQ
  let toPair : B → (B ⧸ H) × H := fun b ↦
    (QuotientAddGroup.mk b, ⟨b - Quotient.out (QuotientAddGroup.mk b : B ⧸ H), by
      have hout : -(Quotient.out (QuotientAddGroup.mk b : B ⧸ H)) + b ∈ H :=
        QuotientAddGroup.eq.mp (Quotient.out_eq (QuotientAddGroup.mk b : B ⧸ H))
      rwa [sub_eq_add_neg, add_comm]⟩)
  have hinj : Injective toPair := fun b₁ b₂ h ↦ by
    have hq : (QuotientAddGroup.mk b₁ : B ⧸ H) = QuotientAddGroup.mk b₂ := congrArg Prod.fst h
    have hd : b₁ - Quotient.out (QuotientAddGroup.mk b₁ : B ⧸ H) =
        b₂ - Quotient.out (QuotientAddGroup.mk b₂ : B ⧸ H) :=
      congrArg (Subtype.val ∘ Prod.snd) h
    rw [hq] at hd
    exact sub_left_inj.mp hd
  exact Finite.of_injective toPair hinj

/-- **Three-term exact extension closure of $\mathcal{C}_{\mathrm{fin}}$**: if `A →+ B →+ C` is
exact at `B` and both `A` and `C` are finite, then `B` is finite. -/
theorem finite_of_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (hex : Exact f g) (hA : Finite A) (hC : Finite C) :
    Finite B := by
  have : Finite A := hA
  have : Finite C := hC
  have hker_g : Finite g.ker :=
    range_eq_ker_of_exact hex ▸ Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hquot_g : Finite (B ⧸ g.ker) :=
    Finite.of_equiv g.range (QuotientAddGroup.quotientKerEquivRange g).symm.toEquiv
  exact finite_of_subgroup_and_quotient g.ker hker_g hquot_g

/-- **Intersection characterization $\mathcal{C}_{\mathrm{fin}} = \mathcal{C}_{\mathrm{fg}} \cap
\mathcal{C}_{\mathrm{tor}}$**: `Finite A ↔ Module.Finite ℤ A ∧ Module.IsTorsion ℤ A`. -/
theorem finite_iff_fg_and_torsion {A : Type*} [AddCommGroup A] :
    Finite A ↔ Module.Finite ℤ A ∧ Module.IsTorsion ℤ A := by
  refine ⟨fun hA ↦ ?_, fun ⟨hfg, htor⟩ ↦ ?_⟩
  · have : Finite A := hA
    refine ⟨Module.Finite.of_finite, fun a ↦ ?_⟩
    obtain ⟨n, hn, hna⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite a)
    refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hn.ne')⟩, ?_⟩
    simpa [Submonoid.smul_def, natCast_zsmul] using hna
  · have : Module.Finite ℤ A := hfg
    exact Module.finite_of_fg_torsion A htor

/-- **Rationalization torsion equivalence**: `Subsingleton (ℚ ⊗[ℤ] A) ↔ Module.IsTorsion ℤ A`. -/
theorem subsingleton_ratTensor_iff_isTorsion (A : Type*) [AddCommGroup A] :
    Subsingleton (ℚ ⊗[ℤ] A) ↔ Module.IsTorsion ℤ A := by
  refine ⟨fun hsub a ↦ ?_, fun htor ↦ ?_⟩
  · have heq : (1 : ℚ) ⊗ₜ[ℤ] a = 0 := @Subsingleton.elim _ hsub _ _
    obtain ⟨m, hma⟩ :=
      (IsLocalizedModule.eq_zero_iff ℤ⁰ (TensorProduct.mk ℤ ℚ A 1)).mp heq
    exact ⟨m, hma⟩
  · have hzero : ∀ z : ℚ ⊗[ℤ] A, z = 0 := by
      intro z
      refine TensorProduct.inductionOn (motive := fun w ↦ w = 0) z
        (fun q a ↦ ?_) (fun x y hx hy ↦ by rw [hx, hy, add_zero])
      obtain ⟨r, hra⟩ := @htor a
      have hr0 : ((r : ℤ) : ℚ) ≠ 0 :=
        Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp r.property)
      have hq : (r : ℤ) • (q / ((r : ℤ) : ℚ)) = q := by
        rw [zsmul_eq_mul, mul_div_cancel₀ q hr0]
      rw [← hq, TensorProduct.smul_tmul, ← Submonoid.smul_def, hra, TensorProduct.tmul_zero]
    exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩

/-- **Rationalization criterion**: `Finite A ↔ Module.Finite ℤ A ∧ Subsingleton (ℚ ⊗[ℤ] A)`. -/
theorem finite_iff_fg_and_subsingleton_ratTensor {A : Type*} [AddCommGroup A] :
    Finite A ↔ Module.Finite ℤ A ∧ Subsingleton (ℚ ⊗[ℤ] A) := by
  rw [finite_iff_fg_and_torsion, subsingleton_ratTensor_iff_isTorsion]

/-- **Rational `finrank` criterion**: `Finite A ↔ Module.Finite ℤ A ∧ finrank ℚ (ℚ ⊗[ℤ] A) = 0`. -/
theorem finite_iff_fg_and_finrank_ratTensor_eq_zero {A : Type*} [AddCommGroup A] :
    Finite A ↔ Module.Finite ℤ A ∧ Module.finrank ℚ (ℚ ⊗[ℤ] A) = 0 := by
  rw [finite_iff_fg_and_subsingleton_ratTensor]
  refine ⟨fun ⟨hfg, hsub⟩ ↦ ?_, fun ⟨hfg, hfr⟩ ↦ ?_⟩
  · have : Subsingleton (ℚ ⊗[ℤ] A) := hsub
    exact ⟨hfg, Module.finrank_zero_of_subsingleton⟩
  · have : FiniteDimensional ℚ (ℚ ⊗[ℤ] A) := finite_rat_ratTensor hfg
    exact ⟨hfg, Module.finrank_zero_iff.mp hfr⟩

private lemma isTorsion_tensorProduct_left {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : Module.IsTorsion ℤ A) : Module.IsTorsion ℤ (A ⊗[ℤ] B) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨r, hr⟩ := @hA a
    refine ⟨r, ?_⟩
    rw [Submonoid.smul_def, TensorProduct.smul_tmul', ← Submonoid.smul_def, hr,
      TensorProduct.zero_tmul]
  | add x y hx hy =>
    obtain ⟨r₁, hr₁⟩ := hx
    obtain ⟨r₂, hr₂⟩ := hy
    refine ⟨r₁ * r₂, ?_⟩
    simp only [Submonoid.smul_def, Submonoid.coe_mul] at hr₁ hr₂ ⊢
    have h1 : ((r₁ : ℤ) * (r₂ : ℤ)) • x = 0 := by
      rw [mul_comm, mul_smul, hr₁, smul_zero]
    have h2 : ((r₁ : ℤ) * (r₂ : ℤ)) • y = 0 := by
      rw [mul_smul, hr₂, smul_zero]
    rw [smul_add, h1, h2, add_zero]

/-- **Serre ideal tensor property (left)**: `Finite A → Module.Finite ℤ B → Finite (A ⊗[ℤ] B)`. -/
theorem finite_tensorProduct_of_left {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : Finite A) (hB : Module.Finite ℤ B) : Finite (A ⊗[ℤ] B) := by
  have : Finite A := hA
  obtain ⟨hA_fg, hA_tor⟩ := finite_iff_fg_and_torsion.mp hA
  exact finite_iff_fg_and_torsion.mpr
    ⟨finite_int_tensorProduct hA_fg hB, isTorsion_tensorProduct_left hA_tor⟩

/-- **Serre ideal tensor property (right)**: `Module.Finite ℤ A → Finite B → Finite (A ⊗[ℤ] B)`. -/
theorem finite_tensorProduct_of_right {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : Module.Finite ℤ A) (hB : Finite B) : Finite (A ⊗[ℤ] B) := by
  have : Finite (B ⊗[ℤ] A) := finite_tensorProduct_of_left hB hA
  exact Finite.of_equiv (B ⊗[ℤ] A) (_root_.TensorProduct.comm ℤ B A).toEquiv

/-- Canonical `ℚ`-linear equivalence distributing `ℚ ⊗[ℤ] -` across binary products. -/
def ratTensorProdEquiv (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    (ℚ ⊗[ℤ] (A × B)) ≃ₗ[ℚ] (ℚ ⊗[ℤ] A) × (ℚ ⊗[ℤ] B) :=
  TensorProduct.prodRight ℤ ℚ ℚ A B

/-- Evaluation of `ratTensorProdEquiv` on pure tensors. -/
@[scoped simp]
theorem ratTensorProdEquiv_tmul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (q : ℚ) (a : A) (b : B) :
    ratTensorProdEquiv A B (q ⊗ₜ[ℤ] (a, b)) = (q ⊗ₜ[ℤ] a, q ⊗ₜ[ℤ] b) := by
  simp [ratTensorProdEquiv]

/-- Categorical `ObjectProperty` on `AddCommGrpCat.{u}` cutting out $\mathcal{C}_{\mathrm{fin}}$. -/
@[expose]
def isFiniteAbelianObj : ObjectProperty AddCommGrpCat.{u} := fun M ↦ Finite M

/-- Membership characterization for `isFiniteAbelianObj`. -/
theorem prop_isFiniteAbelianObj_iff (M : AddCommGrpCat.{u}) :
    isFiniteAbelianObj M ↔ Finite M :=
  Iff.rfl

/-- `isFiniteAbelianObj` forms a categorical Serre class (`IsSerreClass`) on `AddCommGrpCat.{u}`. -/
theorem isSerreClass_isFiniteAbelianObj : isFiniteAbelianObj.{u}.IsSerreClass where
  exists_zero :=
    ⟨AddCommGrpCat.of PUnit, AddCommGrpCat.isZero_of_subsingleton _,
      inferInstanceAs (Finite PUnit)⟩
  prop_of_mono {M N} f hf hN := by
    rw [AddCommGrpCat.mono_iff_injective] at hf
    have : Finite N := hN
    exact Finite.of_injective f.hom hf
  prop_of_epi {M N} f hf hM := by
    rw [AddCommGrpCat.epi_iff_surjective] at hf
    have : Finite M := hM
    exact Finite.of_surjective f.hom hf
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have hex : Exact S.f.hom S.g.hom := fun x₂ ↦
      ⟨fun hx₂ ↦ (ShortComplex.ab_exact_iff S).mp hS.exact x₂ hx₂,
        fun ⟨x₁, hx₁⟩ ↦ hx₁ ▸ by simp⟩
    exact finite_of_exact S.f.hom S.g.hom hex h₁ h₃

end SerreClassFinite

section SharpnessCounterexample

open scoped nonZeroDivisors

/-- **Sharpness Counterexample Carrier (`InfiniteBooleanTorsion`)**: `⨁ (_ : ℕ), ZMod 2`. -/
abbrev InfiniteBooleanTorsion : Type := ⨁ (_ : ℕ), ZMod 2

/-- Every element of `InfiniteBooleanTorsion` is annihilated by `(2 : ℤ) ∈ ℤ⁰`, hence is
`ℤ`-torsion. -/
theorem isTorsion_infiniteBooleanTorsion : Module.IsTorsion ℤ InfiniteBooleanTorsion := by
  intro x
  refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
  induction x using DirectSum.induction_on with
  | zero => simp
  | of _ a =>
    rw [Submonoid.smul_def, ← map_zsmul]
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := rfl
    have ha : (2 : ℤ) • a = 0 := by rw [zsmul_eq_mul, h2, zero_mul]
    rw [ha, map_zero]
  | add _ _ hu hv =>
    simp only [Submonoid.smul_def] at hu hv ⊢
    rw [smul_add, hu, hv, add_zero]

/-- `ℚ ⊗[ℤ] InfiniteBooleanTorsion` is `Subsingleton` and has `Module.finrank ℚ = 0`. -/
theorem subsingleton_ratTensor_infiniteBooleanTorsion :
    Subsingleton (ℚ ⊗[ℤ] InfiniteBooleanTorsion) ∧
      Module.finrank ℚ (ℚ ⊗[ℤ] InfiniteBooleanTorsion) = 0 := by
  have : Subsingleton (ℚ ⊗[ℤ] InfiniteBooleanTorsion) :=
    (subsingleton_ratTensor_iff_isTorsion InfiniteBooleanTorsion).mpr
      isTorsion_infiniteBooleanTorsion
  exact ⟨this, Module.finrank_zero_of_subsingleton⟩

/-- **Sharpness Theorem**: `InfiniteBooleanTorsion` has trivial rationalization (`finrank = 0`),
yet is **neither** finite nor finitely generated over `ℤ`, proving that `Module.Finite ℤ` is
indispensable in the rationalization criteria. -/
theorem not_finite_infiniteBooleanTorsion :
    ¬ Finite InfiniteBooleanTorsion ∧ ¬ Module.Finite ℤ InfiniteBooleanTorsion := by
  have hnot_fin : ¬ Finite InfiniteBooleanTorsion := fun hfin ↦ by
    have : Finite InfiniteBooleanTorsion := hfin
    let basisVec : ℕ → InfiniteBooleanTorsion := fun n ↦ DirectSum.of (fun _ : ℕ ↦ ZMod 2) n 1
    have hinj : Injective basisVec := fun m n hmn ↦ by
      by_contra hne
      have happly : (basisVec m) m = (basisVec n) m := congrArg (fun v ↦ v m) hmn
      have hm1 : (basisVec m) m = 1 := DirectSum.of_eq_same m 1
      have hn0 : (basisVec n) m = 0 := DirectSum.of_eq_of_ne n m 1 hne
      rw [hm1, hn0] at happly
      exact absurd happly (by decide)
    have : Finite ℕ := Finite.of_injective basisVec hinj
    exact not_finite ℕ
  exact ⟨hnot_fin, fun hfg ↦ hnot_fin <| finite_iff_fg_and_subsingleton_ratTensor.mpr
    ⟨hfg, subsingleton_ratTensor_infiniteBooleanTorsion.left⟩⟩

example : isFiniteAbelianObj (AddCommGrpCat.of (ZMod 6)) ∧
    Module.Finite ℤ (ZMod 6) ∧
    Subsingleton (ℚ ⊗[ℤ] ZMod 6) ∧
    Module.finrank ℚ (ℚ ⊗[ℤ] ZMod 6) = 0 := by
  have hfin : Finite (ZMod 6) := inferInstance
  obtain ⟨hfg, hsub⟩ := finite_iff_fg_and_subsingleton_ratTensor.mp hfin
  obtain ⟨_, hfr⟩ := finite_iff_fg_and_finrank_ratTensor_eq_zero.mp hfin
  exact ⟨hfin, hfg, hsub, hfr⟩

example : isFinitelyGeneratedObj (AddCommGrpCat.of (ℤ × ZMod 2)) ∧
    ¬ isFiniteAbelianObj (AddCommGrpCat.of (ℤ × ZMod 2)) := by
  have hZ : Module.Finite ℤ ℤ := inferInstance
  have hZ2 : Module.Finite ℤ (ZMod 2) :=
    Module.Finite.of_surjective (Int.castRingHom (ZMod 2)).toIntLinearMap ZMod.intCast_surjective
  have hprod : Module.Finite ℤ (ℤ × ZMod 2) := finite_int_prod hZ hZ2
  refine ⟨hprod, fun hfin ↦ ?_⟩
  have hinj : Injective (fun n : ℤ ↦ (n, (0 : ZMod 2))) := fun _ _ h ↦ (Prod.mk.inj h).left
  have : Finite ℤ := @Finite.of_injective ℤ (ℤ × ZMod 2) hfin _ hinj
  exact not_finite ℤ

end SharpnessCounterexample

end PaperLib.Algebra.Module.AbelianSerreClass

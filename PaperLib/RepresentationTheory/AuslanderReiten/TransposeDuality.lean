/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PoincareDuality.ProjectiveHomotopy
public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.Algebra.Module.AuslanderReiten.Transpose
public import TauCeti.LinearAlgebra.Dual.Opposite
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.DualHom

import Mathlib.RingTheory.Finiteness.Prod
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.Algebra.Module.AuslanderReiten.StableTranspose
import TauCeti.Algebra.Module.AuslanderReiten.TensorCokernel

/-!
# Auslander–Bridger Transpose Duality, `Ext¹` Sklyarenko Map, and Projective Dimension One

This module develops the functorial `Ext` duality and homological theory of the
Auslander–Bridger transpose `TauCeti.AuslanderReitenTranspose` over an arbitrary associative unital
ring `A`:

1. Transpose duals, the Hügel–Bazzoni criterion for `pd(M) ≤ 1`, presentation independence up
   to projective homotopy equivalence, and projective-homotopy invariance of projective dimension.
2. Sklyarenko's natural monomorphism `AuslanderReiten.extOneToTensor` (`μ_N`), bimodule
   linearity, and the `N = A` identification `AuslanderReiten.transposeEquivExtOne`.
3. Homological characterizations (`M* = 0 → pd(Tr M) ≤ 1`, non-projectivity → `Tr M ≠ 0`).

## Main definitions

* `AuslanderReiten.transposeDualEquivKer`: identification `Hom_{Aᵐᵒᵖ}(Tr p₁, A) ≃ₗ[A] ker p₁`.
* `AuslanderReiten.transposeTensorAddEquivCokernel`: additive equivalence
  `Tr p₁ ⊗_A N ≃+ Hom_A(P₁, N) / im(p₁*)`.
* `AuslanderReiten.extOneToTensor`: Sklyarenko's map `Ext¹_A(M, N) →+ Tr p₁ ⊗_A N`.
* `AuslanderReiten.extOneEquivTensor`: isomorphism `Ext¹_A(M, N) ≃+ Tr p₁ ⊗_A N` for injective
  `p₁`.
* `AuslanderReiten.balancedTensorSelfEquiv`: `Aᵐᵒᵖ`-linear equivalence `T ⊗_A A ≃ₗ[Aᵐᵒᵖ] T`.
* `AuslanderReiten.transposeEquivExtOne`: `Aᵐᵒᵖ`-linear equivalence `Tr p₁ ≃ₗ[Aᵐᵒᵖ] Ext¹_A(M, A)`
  for injective `p₁`.

## Main results

* `AuslanderReiten.dualTranspose_subsingleton_iff_injective` and
  `AuslanderReiten.dualTranspose_op_subsingleton_iff_injective`: vanishing of `(Tr p₁)*`
  characterizes injectivity of `p₁`.
* `AuslanderReiten.exists_dualTranspose_subsingleton_iff_hasProjectiveDimensionLE_one`: the
  Hügel–Bazzoni criterion for `pd(M) ≤ 1`.
* `AuslanderReiten.isProjectiveHomotopyEquiv_of_presentations` and
  `AuslanderReiten.hasProjectiveDimensionLE_iff_of_isProjectiveHomotopyEquiv`: presentation
  independence up to projective homotopy equivalence and projective-homotopy invariance of
  projective dimension.
* `AuslanderReiten.extOneToTensor_injective`, `AuslanderReiten.extOneToTensor_naturality`,
  `AuslanderReiten.extOneToTensor_bijective_of_injective`, and
  `AuslanderReiten.extOneToTensor_bimodule_smul`: injectivity, naturality, bimodule linearity,
  and bijectivity for `extOneToTensor`.
* `AuslanderReiten.hasProjectiveDimensionLE_one_transpose_of_subsingleton_dual` and
  `AuslanderReiten.nontrivial_transpose_of_not_projective`: dual-vanishing dimension bound for
  `Tr M` and nontriviality for non-projective `M`.

## References

* M. Auslander and M. Bridger, *Stable module theory*, Mem. Amer. Math. Soc. **94**, Amer. Math.
  Soc., Providence, RI (1969), Ch. 2 (§§2.1–2.2, Prop. 2.6).
* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge Studies in Advanced Mathematics **36**, Cambridge University Press (1995), Ch. IV,
  Sections IV.1–IV.2, ISBN 978-0-521-41134-9.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press (1994), Sections 2.4–2.7 & Ch. 4,
  doi:10.1017/CBO9781139644136, ISBN 0-521-43500-5, MR1269324.

## Tags

Auslander-Bridger transpose, projective dimension, Ext, projective homotopy, Sklyarenko map
-/

public section

open CategoryTheory CategoryTheory.Abelian TauCeti MulOpposite

/-! ### 1. Transpose Duals, Presentation Invariance, and Projective Dimension -/

namespace AuslanderReiten

section DualTranspose

universe u v w

variable {A : Type u} [Ring A]
  {P₀ : Type v} [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀]
  {P₁ : Type w} [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]

private lemma transposeDual_mem_ker (p₁ : P₁ →ₗ[A] P₀)
    (F : AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] A) :
    (opDualEvalEquiv A P₁).symm (F.comp (AuslanderReitenTranspose.mk p₁)) ∈
      LinearMap.ker p₁ := by
  rw [LinearMap.mem_ker]
  apply (opDualEval_bijective A P₀).injective
  ext φ
  rw [opDualEval_apply, map_zero, LinearMap.zero_apply]
  change (p₁.lcomp Aᵐᵒᵖ A φ)
    ((opDualEvalEquiv A P₁).symm (F.comp (AuslanderReitenTranspose.mk p₁))) = 0
  rw [apply_opDualEvalEquiv_symm, LinearMap.comp_apply, AuslanderReitenTranspose.mk_lcomp,
    map_zero]

/-- For a map `p₁ : P₁ →ₗ[A] P₀` between finite projective left `A`-modules, the opposite-linear
dual `Hom_{Aᵐᵒᵖ}(Tr p₁, A)` is canonically `A`-linearly equivalent to `LinearMap.ker p₁`. -/
noncomputable def transposeDualEquivKer (p₁ : P₁ →ₗ[A] P₀) :
    (AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A] LinearMap.ker p₁ where
  toFun F := ⟨(opDualEvalEquiv A P₁).symm (F.comp (AuslanderReitenTranspose.mk p₁)),
    transposeDual_mem_ker p₁ F⟩
  map_add' _ _ := Subtype.ext <| by simp [LinearMap.add_comp]
  map_smul' _ _ := Subtype.ext <| by simp [LinearMap.smul_comp]
  invFun x := AuslanderReitenTranspose.lift p₁ (opDualEval A P₁ x.1) fun φ ↦ by
    simp [LinearMap.mem_ker.mp x.2]
  left_inv F := AuslanderReitenTranspose.hom_ext p₁ fun φ ↦ by simp [apply_opDualEvalEquiv_symm]
  right_inv x := Subtype.ext <| (opDualEvalEquiv A P₁).injective (LinearMap.ext fun _ ↦ by simp)

/-- Definitional formula for `AuslanderReiten.transposeDualEquivKer`. -/
theorem transposeDualEquivKer_def (p₁ : P₁ →ₗ[A] P₀) (F) :
    (transposeDualEquivKer p₁ F : P₁) =
      (opDualEvalEquiv A P₁).symm (F.comp (AuslanderReitenTranspose.mk p₁)) := by rfl

@[simp]
theorem transposeDualEquivKer_apply (p₁ : P₁ →ₗ[A] P₀)
    (F : AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] A) :
    (transposeDualEquivKer p₁ F : P₁) =
      (opDualEvalEquiv A P₁).symm (F.comp (AuslanderReitenTranspose.mk p₁)) := by rfl

@[simp]
theorem transposeDualEquivKer_symm_apply_mk (p₁ : P₁ →ₗ[A] P₀)
    (x : LinearMap.ker p₁) (φ : Module.Dual A P₁) :
    (transposeDualEquivKer p₁).symm x (AuslanderReitenTranspose.mk p₁ φ) = φ x.1 := by
  simp [transposeDualEquivKer]

/-- For a map `p₁ : P₁ →ₗ[A] P₀` between finite projective left `A`-modules,
`Hom_{Aᵐᵒᵖ}(Tr p₁, A) = 0` if and only if `p₁` is injective. -/
theorem dualTranspose_subsingleton_iff_injective (p₁ : P₁ →ₗ[A] P₀) :
    Subsingleton (AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] A) ↔ Function.Injective p₁ := by
  rw [(transposeDualEquivKer p₁).toEquiv.subsingleton_congr, Submodule.subsingleton_iff_eq_bot,
    LinearMap.ker_eq_bot]

/-- Opposite-codomain variant: `Module.Dual Aᵐᵒᵖ (Tr p₁) = 0` if and only if `p₁` is
injective. -/
theorem dualTranspose_op_subsingleton_iff_injective (p₁ : P₁ →ₗ[A] P₀) :
    Subsingleton (Module.Dual Aᵐᵒᵖ (AuslanderReitenTranspose p₁)) ↔ Function.Injective p₁ := by
  rw [← (opDualCodomainEquiv A (AuslanderReitenTranspose p₁)).toEquiv.subsingleton_congr,
    dualTranspose_subsingleton_iff_injective]

end DualTranspose

section HugelBazzoni

universe u v

variable {A : Type u} [Ring A]

/-- If a module `M` admits a finite projective presentation `P₁ → P₀ → M → 0` whose transpose
has trivial dual `Hom_{Aᵐᵒᵖ}(Tr p₁, A) = 0`, then `p₁` is injective and `M` has projective
dimension at most `1`. -/
theorem hasProjectiveDimensionLE_one_of_dualTranspose_subsingleton
    {P₀ P₁ M : Type v} [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀]
    [Module.Projective A P₀] [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁]
    [Module.Projective A P₁] [AddCommGroup M] [Module A M]
    {p₁ : P₁ →ₗ[A] P₀} {p₀ : P₀ →ₗ[A] M}
    (hexact : Function.Exact p₁ p₀) (hsurj : Function.Surjective p₀)
    (hsub : Subsingleton (AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] A)) :
    Function.Injective p₁ ∧ HasProjectiveDimensionLE (ModuleCat.of A M) 1 := by
  have hinj : Function.Injective p₁ := (dualTranspose_subsingleton_iff_injective p₁).mp hsub
  have : Module.Projective A (LinearMap.ker p₀) := Module.Projective.of_equiv
    ((LinearEquiv.ofInjective p₁ hinj).trans (LinearEquiv.ofEq _ _ hexact.linearMap_ker_eq.symm))
  refine ⟨hinj, ?_⟩
  rw [p₀.hasProjectiveDimensionLE_succ_iff_ker hsurj 0,
    ← projective_iff_hasProjectiveDimensionLE_zero]
  exact ModuleCat.projective_of_categoryTheory_projective _

/-- **Hügel–Bazzoni criterion**: a finitely presented left `A`-module `M` has
projective dimension at most `1` if and only if it admits a finite projective presentation
`P₁ → P₀ → M → 0` with `Hom_{Aᵐᵒᵖ}(Tr p₁, A) = 0` (equivalently, with `p₁` injective). -/
theorem exists_dualTranspose_subsingleton_iff_hasProjectiveDimensionLE_one
    {M : Type v} [AddCommGroup M] [Module A M] [Module.FinitePresentation A M] [Small.{v} A] :
    HasProjectiveDimensionLE (ModuleCat.of A M) 1 ↔
      ∃ (P₀ P₁ : Type v) (_ : AddCommGroup P₀) (_ : Module A P₀)
        (_ : AddCommGroup P₁) (_ : Module A P₁) (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M),
        Module.Finite A P₀ ∧ Module.Projective A P₀ ∧
        Module.Finite A P₁ ∧ Module.Projective A P₁ ∧
        Function.Exact p₁ p₀ ∧ Function.Surjective p₀ ∧
        Subsingleton (AuslanderReitenTranspose p₁ →ₗ[Aᵐᵒᵖ] A) := by
  refine ⟨fun hpd ↦ ?_, fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, hex, hsurj, hsub⟩ ↦
    (hasProjectiveDimensionLE_one_of_dualTranspose_subsingleton hex hsurj hsub).2⟩
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A M
  let e := Shrink.linearEquiv.{v} A (Fin n → A)
  let p₀ : Shrink.{v} (Fin n → A) →ₗ[A] M := f.comp e.toLinearMap
  have hp₀ : Function.Surjective p₀ := hf.comp e.surjective
  have : Projective (ModuleCat.of A (LinearMap.ker p₀)) :=
    (projective_iff_hasProjectiveDimensionLE_zero _).mpr
      ((p₀.hasProjectiveDimensionLE_succ_iff_ker hp₀ 0).mp hpd)
  have hfin : Module.Finite A (LinearMap.ker p₀) :=
    Module.Finite.iff_fg.mpr (Module.FinitePresentation.fg_ker p₀ hp₀)
  have hproj : Module.Projective A (LinearMap.ker p₀) :=
    ModuleCat.projective_of_module_projective (ModuleCat.of A (LinearMap.ker p₀))
  exact ⟨Shrink.{v} (Fin n → A), LinearMap.ker p₀, inferInstance, inferInstance, inferInstance,
    inferInstance, (LinearMap.ker p₀).subtype, p₀, Module.Finite.equiv e.symm,
    Module.Projective.of_equiv e.symm, hfin, hproj,
    by rw [LinearMap.exact_iff, Submodule.range_subtype], hp₀,
    (dualTranspose_subsingleton_iff_injective _).mpr (LinearMap.ker p₀).injective_subtype⟩

end HugelBazzoni

section PresentationInvariance

universe u v w

variable {A : Type u} [Ring A]

/-- Any two finite projective presentations of the same `A`-module `M` have projectively
homotopy equivalent Auslander–Bridger transposes over `Aᵐᵒᵖ`. -/
theorem isProjectiveHomotopyEquiv_of_presentations
    {M : Type*} [AddCommMonoid M] [Module A M] {P₀ P₁ Q₀ Q₁ : Type*}
    [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀] [Module.Projective A P₀]
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    [AddCommGroup Q₀] [Module A Q₀] [Module.Finite A Q₀] [Module.Projective A Q₀]
    [AddCommGroup Q₁] [Module A Q₁] [Module.Finite A Q₁] [Module.Projective A Q₁]
    {p₁ : P₁ →ₗ[A] P₀} {p₀ : P₀ →ₗ[A] M} {q₁ : Q₁ →ₗ[A] Q₀} {q₀ : Q₀ →ₗ[A] M}
    (hp_ex : Function.Exact p₁ p₀) (hp_surj : Function.Surjective p₀)
    (hq_ex : Function.Exact q₁ q₀) (hq_surj : Function.Surjective q₀) :
    PaperLib.Module.IsProjectiveHomotopyEquiv Aᵐᵒᵖ
      (AuslanderReitenTranspose p₁) (AuslanderReitenTranspose q₁) :=
  let ⟨e⟩ := AuslanderReitenTranspose.nonempty_linearEquiv_prod_dual hp_ex hp_surj hq_ex hq_surj
  (PaperLib.Module.isProjectiveHomotopyEquiv_def _ _ _).mpr
    ⟨_, PaperLib.LinearMap.isProjectiveHomotopyEquiv_fst_comp_linearEquiv_comp_inl e⟩

private lemma factorsThroughProjective_shrink {R : Type u} [Ring R] [Small.{v} R]
    {X Y : Type v} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    {f : X →ₗ[R] Y} (hf : PaperLib.LinearMap.FactorsThroughProjective f) :
    ∃ (P : Type v) (_ : AddCommGroup P) (_ : Module R P) (_ : Module.Projective R P)
      (g : X →ₗ[R] P) (h : P →ₗ[R] Y), h.comp g = f := by
  rcases (PaperLib.LinearMap.factorsThroughProjective_def f).mp hf with ⟨P₀, _, _, _, g₀, h₀, rfl⟩
  let e : (Y →₀ Shrink.{v} R) ≃ₗ[R] (Y →₀ R) :=
    Finsupp.mapRange.linearEquiv (Shrink.linearEquiv R R)
  let π := (Finsupp.linearCombination R _root_.id).comp e.toLinearMap
  obtain ⟨ℓ, hℓ⟩ := Module.projective_lifting_property π h₀
    ((Finsupp.linearCombination_surjective R Function.surjective_id).comp e.surjective)
  exact ⟨Y →₀ Shrink.{v} R, inferInstance, inferInstance,
    Module.Projective.of_basis ⟨Finsupp.mapRange.linearEquiv (Shrink.linearEquiv R R)⟩,
    ℓ.comp g₀, π, by rw [← LinearMap.comp_assoc, hℓ]⟩

private lemma precomp_eq_zero_of_factorsThroughProjective {R : Type u} [Ring R] [Small.{v} R]
    [HasExt.{w} (ModuleCat.{v} R)] {X Y : Type v} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] {f : X →ₗ[R] Y}
    (hf : PaperLib.LinearMap.FactorsThroughProjective f)
    (Z : ModuleCat.{v} R) (n : ℕ) (e : Ext.{w} (ModuleCat.of R Y) Z (n + 1)) :
    (Ext.mk₀ (ModuleCat.ofHom f)).comp e (zero_add (n + 1)) = 0 := by
  obtain ⟨P, _, _, _, g, h, rfl⟩ := factorsThroughProjective_shrink hf
  have : Projective (ModuleCat.of R P) := ModuleCat.projective_of_categoryTheory_projective _
  rw [show ModuleCat.ofHom (h.comp g) = ModuleCat.ofHom g ≫ ModuleCat.ofHom h from rfl,
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    Ext.eq_zero_of_projective ((Ext.mk₀ (ModuleCat.ofHom h)).comp e (zero_add (n + 1))),
    Ext.comp_zero]

private lemma extSucc_comp_eq_self {R : Type u} [Ring R] [Small.{v} R]
    [HasExt.{w} (ModuleCat.{v} R)] {X Y : Type v} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] {f : X →ₗ[R] Y} {g : Y →ₗ[R] X}
    (hfg : PaperLib.LinearMap.FactorsThroughProjective (LinearMap.id - f.comp g))
    (Z : ModuleCat.{v} R) (n : ℕ) (e : Ext.{w} (ModuleCat.of R Y) Z (n + 1)) :
    (Ext.mk₀ (ModuleCat.ofHom g)).comp
      ((Ext.mk₀ (ModuleCat.ofHom f)).comp e (zero_add (n + 1))) (zero_add (n + 1)) = e := by
  have h0 := precomp_eq_zero_of_factorsThroughProjective hfg Z n e
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  refine (sub_eq_zero.mp ?_).symm
  conv_lhs => arg 1; rw [← Ext.mk₀_id_comp e]
  rw [← Ext.sub_comp, ← Ext.mk₀_sub, show 𝟙 (ModuleCat.of R Y) -
    ModuleCat.ofHom g ≫ ModuleCat.ofHom f = ModuleCat.ofHom (LinearMap.id - f.comp g) by
      ext; simp]
  exact h0

/-- A projective homotopy equivalence `f : X →ₗ[R] Y` induces an additive isomorphism on
`Ext^{n+1}(-, Z)` for every `n : ℕ` and target `Z`. -/
theorem extSucc_precomp_bijective_of_isProjectiveHomotopyEquiv
    {R : Type u} [Ring R] [Small.{v} R] [HasExt.{w} (ModuleCat.{v} R)]
    {X Y : Type v} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    {f : X →ₗ[R] Y} (hf : PaperLib.LinearMap.IsProjectiveHomotopyEquiv f)
    (Z : ModuleCat.{v} R) (n : ℕ) :
    Function.Bijective
      (fun e : Ext.{w} (ModuleCat.of R Y) Z (n + 1) ↦
        (Ext.mk₀ (ModuleCat.ofHom f)).comp e (zero_add (n + 1))) := by
  obtain ⟨g, hgf, hfg⟩ := (PaperLib.LinearMap.isProjectiveHomotopyEquiv_def f).mp hf
  refine ⟨fun e₁ e₂ he ↦ ?_, fun e ↦ ⟨_, extSucc_comp_eq_self hgf Z n e⟩⟩
  have h1 := extSucc_comp_eq_self hfg Z n e₁
  have h2 := extSucc_comp_eq_self hfg Z n e₂
  dsimp only at he; rw [← h1, he, h2]

/-- Projectively homotopy equivalent modules have simultaneously subsingleton `Ext^{n+1}(-, Z)`
for every `n : ℕ` and target `Z`. -/
theorem subsingleton_ext_succ_iff_of_isProjectiveHomotopyEquiv
    {R : Type u} [Ring R] [Small.{v} R] [HasExt.{w} (ModuleCat.{v} R)]
    {X Y : Type v} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (h : PaperLib.Module.IsProjectiveHomotopyEquiv R X Y) (Z : ModuleCat.{v} R) (n : ℕ) :
    Subsingleton (Ext.{w} (ModuleCat.of R X) Z (n + 1)) ↔
      Subsingleton (Ext.{w} (ModuleCat.of R Y) Z (n + 1)) :=
  let ⟨_, hf⟩ := (PaperLib.Module.isProjectiveHomotopyEquiv_def R X Y).mp h
  (Equiv.ofBijective _ (extSucc_precomp_bijective_of_isProjectiveHomotopyEquiv hf Z n)
    ).subsingleton_congr.symm

/-- **Projective-homotopy invariance of projective dimension**: projectively homotopy equivalent
modules over `R` have the same `HasProjectiveDimensionLE _ n` for every `n : ℕ`. -/
theorem hasProjectiveDimensionLE_iff_of_isProjectiveHomotopyEquiv
    {R : Type u} [Ring R] [Small.{v} R]
    {X Y : Type v} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (h : PaperLib.Module.IsProjectiveHomotopyEquiv R X Y) (n : ℕ) :
    HasProjectiveDimensionLE (ModuleCat.of R X) n ↔
      HasProjectiveDimensionLE (ModuleCat.of R Y) n := by
  simp only [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff.{v}]
  have imp {U V : Type v} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
      (hUV : PaperLib.Module.IsProjectiveHomotopyEquiv R U V)
      (hU : ∀ i > n, ∀ Z (e : Ext.{v} (ModuleCat.of R U) Z i), e = 0) :
      ∀ i > n, ∀ Z (e : Ext.{v} (ModuleCat.of R V) Z i), e = 0 := fun i hi Z e ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hsub : Subsingleton (Ext.{v} (ModuleCat.of R U) Z (m + 1)) :=
      ⟨fun a b ↦ by rw [hU (m + 1) hi Z a, hU (m + 1) hi Z b]⟩
    exact ((subsingleton_ext_succ_iff_of_isProjectiveHomotopyEquiv hUV Z m).mp hsub).elim e 0
  exact ⟨imp h, imp h.symm⟩

end PresentationInvariance

section ExtOneToTensor

universe u v w

variable {A : Type u} [Ring A]
  {P₀ P₁ M : Type v} [AddCommGroup P₀] [Module A P₀]
  [AddCommGroup P₁] [Module A P₁] [AddCommGroup M] [Module A M]

private noncomputable def presentationCokernelMap
    (p₁ : P₁ →ₗ[A] P₀) {p₀ : P₀ →ₗ[A] M} (hexact : Function.Exact p₁ p₀)
    (N : Type v) [AddCommGroup N] [Module A N] :
    HomCokernel ℤ p₀.shortComplexKer.f (ModuleCat.of A N) →ₗ[ℤ]
      ((P₁ →ₗ[A] N) ⧸ LinearMap.range (p₁.lcomp ℤ N)) :=
  (Linear.leftComp ℤ (ModuleCat.of A N) p₀.shortComplexKer.f).range.liftQ
    ((LinearMap.range (p₁.lcomp ℤ N)).mkQ.comp
      (((p₁.codRestrict _ hexact.apply_apply_eq_zero).lcomp ℤ N).comp
        (ModuleCat.homAddEquiv (M := ModuleCat.of A (LinearMap.ker p₀))
          (N := ModuleCat.of A N)).toAddMonoidHom.toIntLinearMap))
    (by
      rintro _ ⟨ψ, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
        AddMonoidHom.coe_toIntLinearMap, AddEquiv.coe_toAddMonoidHom, Linear.leftComp_apply,
        ModuleCat.homAddEquiv_apply, ModuleCat.hom_comp, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨ψ.hom, LinearMap.ext fun _ ↦ rfl⟩)

private lemma surjective_codRestrict_of_exact
    (p₁ : P₁ →ₗ[A] P₀) {p₀ : P₀ →ₗ[A] M} (hexact : Function.Exact p₁ p₀) :
    Function.Surjective (p₁.codRestrict (LinearMap.ker p₀) hexact.apply_apply_eq_zero) :=
  fun ⟨x, hx⟩ ↦ let ⟨y, hy⟩ := (hexact x).mp hx; ⟨y, Subtype.ext hy⟩

private lemma presentationCokernelMap_injective
    (p₁ : P₁ →ₗ[A] P₀) {p₀ : P₀ →ₗ[A] M} (hexact : Function.Exact p₁ p₀)
    (N : Type v) [AddCommGroup N] [Module A N] :
    Function.Injective (presentationCokernelMap p₁ hexact N) := by
  have hq₁ := surjective_codRestrict_of_exact p₁ hexact
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  induction x using Submodule.Quotient.induction_on with | H f =>
  obtain ⟨ψ, hψ⟩ := Submodule.Quotient.mk_eq_zero _ |>.mp hx
  rw [HomCokernel.mk_eq_zero_iff]
  refine ⟨ModuleCat.ofHom ψ, ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)⟩
  obtain ⟨z, rfl⟩ := hq₁ y
  exact LinearMap.congr_fun hψ z

private lemma presentationCokernelMap_bijective_of_injective
    (p₁ : P₁ →ₗ[A] P₀) {p₀ : P₀ →ₗ[A] M} (hexact : Function.Exact p₁ p₀)
    (hinj : Function.Injective p₁) (N : Type v) [AddCommGroup N] [Module A N] :
    Function.Bijective (presentationCokernelMap p₁ hexact N) := by
  refine ⟨presentationCokernelMap_injective p₁ hexact N, fun y ↦ ?_⟩
  let q₁ := p₁.codRestrict (LinearMap.ker p₀) hexact.apply_apply_eq_zero
  let e : P₁ ≃ₗ[A] LinearMap.ker p₀ := LinearEquiv.ofBijective q₁
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), surjective_codRestrict_of_exact p₁ hexact⟩
  induction y using Submodule.Quotient.induction_on with | H F =>
  refine ⟨Submodule.Quotient.mk (ModuleCat.ofHom (F.comp e.symm.toLinearMap)), ?_⟩
  exact congrArg Submodule.Quotient.mk (LinearMap.ext fun x ↦ congrArg F (e.symm_apply_apply x))

private noncomputable def reindexBalancedTensorInt
    {M' N' : Type*} [AddCommGroup M'] [Module Aᵐᵒᵖ M'] [AddCommGroup N'] [Module A N']
    (inst₁ inst₂ : Module ℤ M') (instN₁ instN₂ : Module ℤ N') :
    @BalancedTensorProduct ℤ A M' N' _ _ _ inst₁ _ _ instN₁ _ ≃+
      @BalancedTensorProduct ℤ A M' N' _ _ _ inst₂ _ _ instN₂ _ :=
  Subsingleton.elim inst₁ inst₂ ▸ Subsingleton.elim instN₁ instN₂ ▸ AddEquiv.refl _

private lemma reindexBalancedTensorInt_tmul
    {M' N' : Type*} [AddCommGroup M'] [Module Aᵐᵒᵖ M'] [AddCommGroup N'] [Module A N']
    (inst₁ inst₂ : Module ℤ M') (instN₁ instN₂ : Module ℤ N') (m : M') (n : N') :
    reindexBalancedTensorInt inst₁ inst₂ instN₁ instN₂
        (@BalancedTensorProduct.tmul ℤ A M' N' _ _ _ inst₁ _ _ instN₁ _ m n) =
      @BalancedTensorProduct.tmul ℤ A M' N' _ _ _ inst₂ _ _ instN₂ _ m n := by
  cases Subsingleton.elim inst₁ inst₂; cases Subsingleton.elim instN₁ instN₂; rfl

variable [Module.Finite A P₀] [Module.Projective A P₀]
  [Module.Finite A P₁] [Module.Projective A P₁]

/-- Additive equivalence `Tr_{p₁}(M) ⊗_A N ≃+ (Hom_A(P₁, N) / im(p₁*))` using the default
`ℤ`-module structure on `AuslanderReitenTranspose p₁`. -/
noncomputable def transposeTensorAddEquivCokernel (p₁ : P₁ →ₗ[A] P₀)
    (N : Type v) [AddCommGroup N] [Module A N] :
    BalancedTensorProduct ℤ A (AuslanderReitenTranspose p₁) N ≃+
      ((P₁ →ₗ[A] N) ⧸ LinearMap.range (p₁.lcomp ℤ N)) :=
  let e := LinearMap.auslanderReitenTransposeTensorEquivCokernel (k := ℤ) (N := N) p₁
  (reindexBalancedTensorInt (A := A) (AddCommGroup.toIntModule _)
    (AuslanderReitenTranspose.instModule p₁ ℤ) _ _).trans
    { toFun := e, invFun := e.toEquiv.symm, left_inv := e.toEquiv.left_inv,
      right_inv := e.toEquiv.right_inv, map_add' := fun x y ↦ e.map_add x y }

@[simp]
theorem transposeTensorAddEquivCokernel_tmul (p₁ : P₁ →ₗ[A] P₀)
    (N : Type v) [AddCommGroup N] [Module A N] (φ : Module.Dual A P₁) (n : N) :
    transposeTensorAddEquivCokernel p₁ N
        (BalancedTensorProduct.tmul ℤ A (AuslanderReitenTranspose.mk p₁ φ) n) =
      Submodule.Quotient.mk
        (balancedDualTensorHom ℤ A P₁ N
          (@BalancedTensorProduct.tmul ℤ A (Module.Dual A P₁) N _ _ _
            (inferInstanceAs (Module ℤ (Module.Dual A P₁))) _ _ _ _ φ n)) := by
  dsimp [transposeTensorAddEquivCokernel]; rw [reindexBalancedTensorInt_tmul]
  exact LinearMap.auslanderReitenTransposeTensorEquivCokernel_tmul (k := ℤ) p₁ φ n

@[simp]
theorem transposeTensorAddEquivCokernel_map (p₁ : P₁ →ₗ[A] P₀)
    {N N' : Type v} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']
    (g : N →ₗ[A] N') (z : BalancedTensorProduct ℤ A (AuslanderReitenTranspose p₁) N) :
    transposeTensorAddEquivCokernel p₁ N'
        (BalancedTensorProduct.map LinearMap.id (g.restrictScalars ℤ)
          (fun _ _ ↦ rfl) (fun a n ↦ by simp) z) =
      (LinearMap.range (p₁.lcomp ℤ N)).mapQ (LinearMap.range (p₁.lcomp ℤ N'))
        (g.compRight ℤ) (by rintro _ ⟨F, rfl⟩; exact ⟨g.comp F, rfl⟩)
        (transposeTensorAddEquivCokernel p₁ N z) := by
  induction z using BalancedTensorProduct.induction_on with
  | ht t n =>
    obtain ⟨φ, rfl⟩ := AuslanderReitenTranspose.mk_surjective p₁ t
    rw [BalancedTensorProduct.map_tmul]
    simp only [LinearMap.id_apply, LinearMap.restrictScalars_apply,
      transposeTensorAddEquivCokernel_tmul, Submodule.mapQ_apply]
    exact congrArg Submodule.Quotient.mk (LinearMap.ext fun x ↦ by simp)
  | ha z w hz hw => simp only [map_add, hz, hw]

/-- **Sklyarenko / Auslander–Bridger map `μ_N : Ext¹_A(M, N) →+ Tr_{p₁}(M) ⊗_A N`** for a
finite projective presentation `P₁ → P₀ → M → 0` and left `A`-module `N`. Always injective,
and bijective whenever `p₁` is injective. -/
noncomputable def extOneToTensor [HasExt.{w} (ModuleCat.{v} A)]
    (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M) (hexact : Function.Exact p₁ p₀)
    (hsurj : Function.Surjective p₀) (N : Type v) [AddCommGroup N] [Module A N] :
    Ext.{w} (ModuleCat.of A M) (ModuleCat.of A N) 1 →+
      BalancedTensorProduct ℤ A (AuslanderReitenTranspose p₁) N :=
  let e := (homCokernelEquivExt ℤ (p₀.shortExact_shortComplexKer hsurj) (ModuleCat.of A N)).symm
  (transposeTensorAddEquivCokernel p₁ N).symm.toAddMonoidHom.comp
    ((presentationCokernelMap p₁ hexact N).toAddMonoidHom.comp
      (AddMonoidHom.mk' (fun x ↦ e x) (fun x y ↦ e.map_add x y)))

@[simp]
theorem extOneToTensor_comp_mk₀ [HasExt.{w} (ModuleCat.{v} A)]
    (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M) (hexact : Function.Exact p₁ p₀)
    (hsurj : Function.Surjective p₀) (N : Type v) [AddCommGroup N] [Module A N]
    (f : ModuleCat.of A (LinearMap.ker p₀) ⟶ ModuleCat.of A N) :
    extOneToTensor.{u, v, w} p₁ p₀ hexact hsurj N
        ((p₀.shortExact_shortComplexKer hsurj).extClass.comp (Ext.mk₀ f) (add_zero 1)) =
      (transposeTensorAddEquivCokernel p₁ N).symm
        (Submodule.Quotient.mk
          (f.hom.comp (p₁.codRestrict (LinearMap.ker p₀) hexact.apply_apply_eq_zero))) := by
  apply (transposeTensorAddEquivCokernel p₁ N).injective
  rw [(transposeTensorAddEquivCokernel p₁ N).apply_symm_apply]
  change (transposeTensorAddEquivCokernel p₁ N) ((transposeTensorAddEquivCokernel p₁ N).symm
    (presentationCokernelMap p₁ hexact N ((homCokernelEquivExt ℤ
      (p₀.shortExact_shortComplexKer hsurj) (ModuleCat.of A N)).symm _))) = _
  rw [(transposeTensorAddEquivCokernel p₁ N).apply_symm_apply, homCokernelEquivExt_symm_comp_mk₀]
  rfl

/-- `AuslanderReiten.extOneToTensor` is always injective. -/
theorem extOneToTensor_injective [HasExt.{w} (ModuleCat.{v} A)]
    (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M) (hexact : Function.Exact p₁ p₀)
    (hsurj : Function.Surjective p₀) (N : Type v) [AddCommGroup N] [Module A N] :
    Function.Injective (extOneToTensor.{u, v, w} p₁ p₀ hexact hsurj N) :=
  (transposeTensorAddEquivCokernel p₁ N).symm.injective.comp
    ((presentationCokernelMap_injective p₁ hexact N).comp
      (homCokernelEquivExt ℤ (p₀.shortExact_shortComplexKer hsurj)
        (ModuleCat.of A N)).symm.injective)

/-- Naturality of `AuslanderReiten.extOneToTensor` in left `A`-linear maps `g : N →ₗ[A] N'`. -/
@[simp]
theorem extOneToTensor_naturality [HasExt.{w} (ModuleCat.{v} A)]
    (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M) (hexact : Function.Exact p₁ p₀)
    (hsurj : Function.Surjective p₀) {N N' : Type v} [AddCommGroup N] [Module A N]
    [AddCommGroup N'] [Module A N'] (g : N →ₗ[A] N')
    (e : Ext.{w} (ModuleCat.of A M) (ModuleCat.of A N) 1) :
    extOneToTensor.{u, v, w} p₁ p₀ hexact hsurj N'
        (e.comp (Ext.mk₀ (ModuleCat.ofHom g)) (add_zero 1)) =
      BalancedTensorProduct.map LinearMap.id (g.restrictScalars ℤ)
        (fun _ _ ↦ rfl) (fun a n ↦ by simp)
        (extOneToTensor.{u, v, w} p₁ p₀ hexact hsurj N e) := by
  have hS := p₀.shortExact_shortComplexKer hsurj
  have : Projective p₀.shortComplexKer.X₂ := ModuleCat.projective_of_categoryTheory_projective _
  obtain ⟨f, rfl⟩ := homBoundary_surjective ℤ hS (ModuleCat.of A N) e
  rw [homBoundary_apply, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    extOneToTensor_comp_mk₀, extOneToTensor_comp_mk₀]
  apply (transposeTensorAddEquivCokernel p₁ N').injective
  rw [AddEquiv.apply_symm_apply, transposeTensorAddEquivCokernel_map,
    AddEquiv.apply_symm_apply, Submodule.mapQ_apply]
  exact congrArg Submodule.Quotient.mk (LinearMap.ext fun x ↦ by simp)

/-- When `p₁` is injective, `AuslanderReiten.extOneToTensor` is bijective. -/
theorem extOneToTensor_bijective_of_injective [HasExt.{w} (ModuleCat.{v} A)]
    (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M) (hexact : Function.Exact p₁ p₀)
    (hsurj : Function.Surjective p₀) (hinj : Function.Injective p₁)
    (N : Type v) [AddCommGroup N] [Module A N] :
    Function.Bijective (extOneToTensor.{u, v, w} p₁ p₀ hexact hsurj N) :=
  (transposeTensorAddEquivCokernel p₁ N).symm.bijective.comp
    ((presentationCokernelMap_bijective_of_injective p₁ hexact hinj N).comp
      (homCokernelEquivExt ℤ (p₀.shortExact_shortComplexKer hsurj)
        (ModuleCat.of A N)).symm.bijective)

/-- When `p₁` is injective, `AuslanderReiten.extOneToTensor` refines to an additive equivalence
`Ext¹_A(M, N) ≃+ Tr_{p₁}(M) ⊗_A N`. -/
noncomputable def extOneEquivTensor [HasExt.{w} (ModuleCat.{v} A)]
    (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M) (hexact : Function.Exact p₁ p₀)
    (hsurj : Function.Surjective p₀) (hinj : Function.Injective p₁)
    (N : Type v) [AddCommGroup N] [Module A N] :
    Ext.{w} (ModuleCat.of A M) (ModuleCat.of A N) 1 ≃+
      BalancedTensorProduct ℤ A (AuslanderReitenTranspose p₁) N :=
  AddEquiv.ofBijective (extOneToTensor p₁ p₀ hexact hsurj N)
    (extOneToTensor_bijective_of_injective p₁ p₀ hexact hsurj hinj N)

/-- Definitional formula for `AuslanderReiten.extOneEquivTensor`. -/
theorem extOneEquivTensor_def [HasExt.{w} (ModuleCat.{v} A)]
    (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M) (hexact : Function.Exact p₁ p₀)
    (hsurj : Function.Surjective p₀) (hinj : Function.Injective p₁)
    (N : Type v) [AddCommGroup N] [Module A N] :
    (extOneEquivTensor.{u, v, w} p₁ p₀ hexact hsurj hinj N).toAddMonoidHom =
      extOneToTensor.{u, v, w} p₁ p₀ hexact hsurj N := by
  ext e; simp [extOneEquivTensor]

@[simp]
theorem extOneEquivTensor_apply [HasExt.{w} (ModuleCat.{v} A)]
    (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M) (hexact : Function.Exact p₁ p₀)
    (hsurj : Function.Surjective p₀) (hinj : Function.Injective p₁)
    (N : Type v) [AddCommGroup N] [Module A N] (e) :
    extOneEquivTensor.{u, v, w} p₁ p₀ hexact hsurj hinj N e =
      extOneToTensor.{u, v, w} p₁ p₀ hexact hsurj N e := by
  simp [extOneEquivTensor]

/-- **Bimodule linearity of `μ_N`**: if `N` is an `(A, S)`-bimodule
(`[Module S N] [SMulCommClass A S N]`), then `extOneToTensor` intertwines the induced
`S`-actions on `Ext¹_A(M, N)` and `Tr_{p₁}(M) ⊗_A N`. -/
theorem extOneToTensor_bimodule_smul [HasExt.{w} (ModuleCat.{v} A)]
    (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M) (hexact : Function.Exact p₁ p₀)
    (hsurj : Function.Surjective p₀) (N : Type v) [AddCommGroup N] [Module A N]
    {S : Type*} [Ring S] [Module S N] [SMulCommClass A S N] (s : S)
    (e : Ext.{w} (ModuleCat.of A M) (ModuleCat.of A N) 1) :
    let _ : SMulCommClass S A N := SMulCommClass.symm A S N
    extOneToTensor.{u, v, w} p₁ p₀ hexact hsurj N
        (e.comp (Ext.mk₀ (ModuleCat.ofHom (DistribSMul.toLinearMap A N s))) (add_zero 1)) =
      BalancedTensorProduct.map LinearMap.id
        ((DistribSMul.toLinearMap A N s).restrictScalars ℤ) (fun _ _ ↦ rfl)
        (fun a n ↦ by simp) (extOneToTensor.{u, v, w} p₁ p₀ hexact hsurj N e) := by
  intro _
  exact extOneToTensor_naturality p₁ p₀ hexact hsurj (DistribSMul.toLinearMap A N s) e

end ExtOneToTensor

section SelfSpecialization

universe u w

variable (A : Type u) [Ring A]

private noncomputable def balancedTensorMulRightMap (T : Type*) [AddCommGroup T]
    [Module Aᵐᵒᵖ T] (a : A) :=
  BalancedTensorProduct.map (k := ℤ) (A := A) (LinearMap.id : T →ₗ[ℤ] T)
    ((LinearMap.mulRight A a).restrictScalars ℤ) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp [mul_assoc])

private lemma balancedTensorMulRightMap_tmul (T : Type*) [AddCommGroup T] [Module Aᵐᵒᵖ T]
    (a : A) (t : T) (x : A) :
    balancedTensorMulRightMap A T a (BalancedTensorProduct.tmul ℤ A t x) =
      BalancedTensorProduct.tmul ℤ A t (x * a) :=
  (BalancedTensorProduct.map_tmul (k := ℤ) (A := A) _ _ _ _ t x).trans (by simp)

/-- Canonical `Aᵐᵒᵖ`-module structure on `T ⊗_A A` induced by right multiplication on `A`. -/
noncomputable scoped instance instModuleOpBalancedTensorSelf
    (T : Type*) [AddCommGroup T] [Module Aᵐᵒᵖ T] :
    Module Aᵐᵒᵖ (BalancedTensorProduct ℤ A T A) where
  smul r z := BalancedTensorProduct.map (LinearMap.id : T →ₗ[ℤ] T)
    ((LinearMap.mulRight A r.unop).restrictScalars ℤ) (fun _ _ ↦ rfl)
    (fun _ _ ↦ by simp [mul_assoc]) z
  one_smul z := by
    change balancedTensorMulRightMap A T 1 z = z
    induction z using BalancedTensorProduct.induction_on with
    | ht t a => rw [balancedTensorMulRightMap_tmul, mul_one]
    | ha _ _ hx hy => rw [map_add, hx, hy]
  mul_smul r₁ r₂ z := by
    change balancedTensorMulRightMap A T (r₁ * r₂).unop z =
      balancedTensorMulRightMap A T r₁.unop (balancedTensorMulRightMap A T r₂.unop z)
    induction z using BalancedTensorProduct.induction_on with
    | ht t a => simp only [balancedTensorMulRightMap_tmul, MulOpposite.unop_mul, mul_assoc]
    | ha _ _ hx hy => simp only [map_add, hx, hy]
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
  add_smul r₁ r₂ z := by
    change balancedTensorMulRightMap A T (r₁ + r₂).unop z =
      balancedTensorMulRightMap A T r₁.unop z + balancedTensorMulRightMap A T r₂.unop z
    induction z using BalancedTensorProduct.induction_on with
    | ht t a =>
      simp only [balancedTensorMulRightMap_tmul, MulOpposite.unop_add, mul_add,
        BalancedTensorProduct.tmul_add]
    | ha _ _ hx hy => simp only [map_add, hx, hy]; abel
  zero_smul z := by
    change balancedTensorMulRightMap A T 0 z = 0
    induction z using BalancedTensorProduct.induction_on with
    | ht t a =>
      simp only [balancedTensorMulRightMap_tmul, mul_zero, BalancedTensorProduct.tmul_zero]
    | ha _ _ hx hy => simp only [map_add, hx, hy, add_zero]

/-- Canonical `Aᵐᵒᵖ`-module structure on `Ext^n_A(X, A)` given by postcomposition with right
multiplication by `r.unop` on `A`. -/
noncomputable scoped instance instModuleOpExtSelf
    {X : ModuleCat.{u} A} {n : ℕ} [HasExt.{w} (ModuleCat.{u} A)] :
    Module Aᵐᵒᵖ (Ext.{w} X (ModuleCat.of A A) n) where
  smul r e := e.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.mulRight A r.unop))) (add_zero n)
  one_smul e := by
    change e.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.mulRight A (1 : A)))) (add_zero n) = e
    rw [show ModuleCat.ofHom (LinearMap.mulRight A (1 : A)) = 𝟙 _ from
      ModuleCat.hom_ext (LinearMap.ext fun _ ↦ by simp), Ext.comp_mk₀_id]
  mul_smul r₁ r₂ e := by
    have hm : ModuleCat.ofHom (LinearMap.mulRight A (r₂.unop * r₁.unop)) =
        ModuleCat.ofHom (LinearMap.mulRight A r₂.unop) ≫
          ModuleCat.ofHom (LinearMap.mulRight A r₁.unop) :=
      ModuleCat.hom_ext (LinearMap.ext fun _ ↦ by simp [mul_assoc])
    change e.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.mulRight A (r₁ * r₂).unop))) _ =
      (e.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.mulRight A r₂.unop))) _).comp _ _
    rw [MulOpposite.unop_mul, hm, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]
  smul_zero _ := Ext.zero_comp _ _ _ _ _
  smul_add _ _ _ := Ext.add_comp _ _ _ _
  add_smul r₁ r₂ e := by
    have ha : ModuleCat.ofHom (LinearMap.mulRight A (r₁.unop + r₂.unop)) =
        ModuleCat.ofHom (LinearMap.mulRight A r₁.unop) +
          ModuleCat.ofHom (LinearMap.mulRight A r₂.unop) :=
      ModuleCat.hom_ext (LinearMap.ext fun _ ↦ by simp [mul_add])
    change e.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.mulRight A (r₁ + r₂).unop))) _ =
      e.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.mulRight A r₁.unop))) _ +
        e.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.mulRight A r₂.unop))) _
    rw [MulOpposite.unop_add, ha, Ext.mk₀_add, Ext.comp_add]
  zero_smul e := by
    change e.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.mulRight A (0 : A)))) _ = 0
    rw [show ModuleCat.ofHom (LinearMap.mulRight A (0 : A)) = 0 from
      ModuleCat.hom_ext (LinearMap.ext fun _ ↦ by simp), Ext.mk₀_zero, Ext.comp_zero]

open scoped AuslanderReiten

@[scoped simp]
theorem smul_balancedTensorSelf_tmul (T : Type*) [AddCommGroup T] [Module Aᵐᵒᵖ T]
    (r : Aᵐᵒᵖ) (t : T) (a : A) :
    r • BalancedTensorProduct.tmul ℤ A t a = BalancedTensorProduct.tmul ℤ A t (a * r.unop) :=
  balancedTensorMulRightMap_tmul A T r.unop t a

theorem smul_extSelf_def {X : ModuleCat.{u} A} {n : ℕ} [HasExt.{w} (ModuleCat.{u} A)]
    (r : Aᵐᵒᵖ) (e : Ext.{w} X (ModuleCat.of A A) n) :
    r • e = e.comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.mulRight A r.unop))) (add_zero n) := rfl

/-- Canonical `Aᵐᵒᵖ`-linear equivalence `T ⊗_A A ≃ₗ[Aᵐᵒᵖ] T` sending `t ⊗ a` to `op a • t`. -/
noncomputable def balancedTensorSelfEquiv (T : Type*) [AddCommGroup T] [Module Aᵐᵒᵖ T] :
    BalancedTensorProduct ℤ A T A ≃ₗ[Aᵐᵒᵖ] T :=
  let fwd : BalancedTensorProduct ℤ A T A →ₗ[ℤ] T :=
    BalancedTensorProduct.lift
      { toFun := fun t ↦
          { toFun := fun a ↦ op a • t
            map_add' := fun a b ↦ by rw [MulOpposite.op_add, add_smul]
            map_smul' := fun n a ↦ by
              change (MulOpposite.opAddEquiv (n • a)) • t = n • (op a • t)
              rw [map_zsmul (MulOpposite.opAddEquiv : A ≃+ Aᵐᵒᵖ) n a]
              exact map_zsmul (LinearMap.toSpanSingleton Aᵐᵒᵖ T t) n (op a) }
        map_add' := fun t₁ t₂ ↦ by ext a; simp [smul_add]
        map_smul' := fun n t ↦ by ext a; exact (smul_comm n (op a) t).symm }
      (fun a t b ↦ by simp [smul_eq_mul, ← mul_smul, ← op_mul])
  let bwd : T →ₗ[ℤ] BalancedTensorProduct ℤ A T A :=
    { toFun := fun t ↦ BalancedTensorProduct.tmul ℤ A t 1
      map_add' := fun t₁ t₂ ↦ BalancedTensorProduct.add_tmul ℤ A t₁ t₂ 1
      map_smul' := fun n t ↦ BalancedTensorProduct.smul_tmul ℤ A n t 1 }
  have hfwd (t : T) (a : A) : fwd (BalancedTensorProduct.tmul ℤ A t a) = op a • t :=
    BalancedTensorProduct.lift_tmul _ _ t a
  { toFun := fwd, invFun := bwd, map_add' := fwd.map_add
    left_inv := fun z ↦ by
      induction z using BalancedTensorProduct.induction_on with
      | ht t a =>
        change bwd (fwd (BalancedTensorProduct.tmul ℤ A t a)) = _
        rw [hfwd]
        change BalancedTensorProduct.tmul ℤ A (op a • t) 1 = _
        rw [BalancedTensorProduct.balance]
        simp [smul_eq_mul]
      | ha _ _ hx hy => rw [map_add, map_add, hx, hy]
    right_inv := fun t ↦ by
      change fwd (BalancedTensorProduct.tmul ℤ A t 1) = t
      rw [hfwd]
      simp
    map_smul' := fun r z ↦ by
      induction z using BalancedTensorProduct.induction_on with
      | ht t a =>
        change fwd (r • BalancedTensorProduct.tmul ℤ A t a) =
          r • fwd (BalancedTensorProduct.tmul ℤ A t a)
        rw [smul_balancedTensorSelf_tmul, hfwd, hfwd, op_mul, mul_smul, op_unop]
      | ha _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }

/-- Definitional formula for `AuslanderReiten.balancedTensorSelfEquiv`. -/
theorem balancedTensorSelfEquiv_def (T : Type*) [AddCommGroup T] [Module Aᵐᵒᵖ T] (z) :
    balancedTensorSelfEquiv A T z = (balancedTensorSelfEquiv A T).toLinearMap z := rfl

@[simp]
theorem balancedTensorSelfEquiv_tmul (T : Type*) [AddCommGroup T] [Module Aᵐᵒᵖ T]
    (t : T) (a : A) :
    balancedTensorSelfEquiv A T (BalancedTensorProduct.tmul ℤ A t a) = op a • t := by
  dsimp [balancedTensorSelfEquiv]
  exact BalancedTensorProduct.lift_tmul _ _ t a

@[simp]
theorem balancedTensorSelfEquiv_symm_apply (T : Type*) [AddCommGroup T] [Module Aᵐᵒᵖ T] (t : T) :
    (balancedTensorSelfEquiv A T).symm t = BalancedTensorProduct.tmul ℤ A t 1 := by rfl

variable {A} {P₀ P₁ M : Type u} [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀]
  [Module.Projective A P₀] [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁]
  [Module.Projective A P₁] [AddCommGroup M] [Module A M]

/-- When `p₁` is injective, `Tr_{p₁}(M) ≃ₗ[Aᵐᵒᵖ] Ext¹_A(M, A)` as an `Aᵐᵒᵖ`-linear equivalence
with respect to the canonical right `A`-module structure on `Ext¹_A(M, A)`. -/
noncomputable def transposeEquivExtOne [HasExt.{w} (ModuleCat.{u} A)]
    (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M) (hexact : Function.Exact p₁ p₀)
    (hsurj : Function.Surjective p₀) (hinj : Function.Injective p₁) :
    AuslanderReitenTranspose p₁ ≃ₗ[Aᵐᵒᵖ] Ext.{w} (ModuleCat.of A M) (ModuleCat.of A A) 1 :=
  let e : AuslanderReitenTranspose p₁ ≃+ Ext.{w} (ModuleCat.of A M) (ModuleCat.of A A) 1 :=
    (balancedTensorSelfEquiv A (AuslanderReitenTranspose p₁)).symm.toAddEquiv.trans
      (extOneEquivTensor p₁ p₀ hexact hsurj hinj A).symm
  { __ := e
    map_smul' := fun r t ↦ by
      rw [RingHom.id_apply, smul_extSelf_def]
      apply (extOneEquivTensor p₁ p₀ hexact hsurj hinj A).injective
      have hL : extOneEquivTensor.{u, u, w} p₁ p₀ hexact hsurj hinj A (e (r • t)) =
          BalancedTensorProduct.tmul ℤ A t r.unop := by
        dsimp [e]
        rw [AddEquiv.apply_symm_apply, map_smul, balancedTensorSelfEquiv_symm_apply,
          smul_balancedTensorSelf_tmul, one_mul]
      have hR : extOneEquivTensor.{u, u, w} p₁ p₀ hexact hsurj hinj A
          ((e t).comp (Ext.mk₀ (ModuleCat.ofHom (LinearMap.mulRight A r.unop))) (add_zero 1)) =
          BalancedTensorProduct.tmul ℤ A t r.unop := by
        rw [extOneEquivTensor_apply, extOneToTensor_naturality]
        dsimp [e]
        rw [← extOneEquivTensor_apply (hinj := hinj), AddEquiv.apply_symm_apply,
          balancedTensorSelfEquiv_symm_apply]
        exact (balancedTensorMulRightMap_tmul A _ r.unop t 1).trans (by rw [one_mul])
      exact hL.trans hR.symm }

/-- Definitional formula for `AuslanderReiten.transposeEquivExtOne`. -/
theorem transposeEquivExtOne_def [HasExt.{w} (ModuleCat.{u} A)]
    (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M) (hexact : Function.Exact p₁ p₀)
    (hsurj : Function.Surjective p₀) (hinj : Function.Injective p₁) :
    (transposeEquivExtOne.{u, w} p₁ p₀ hexact hsurj hinj).symm.toAddEquiv =
      (extOneEquivTensor p₁ p₀ hexact hsurj hinj A).trans
        (balancedTensorSelfEquiv A (AuslanderReitenTranspose p₁)).toAddEquiv := by
  ext e; rfl

@[simp]
theorem transposeEquivExtOne_symm_apply [HasExt.{w} (ModuleCat.{u} A)]
    (p₁ : P₁ →ₗ[A] P₀) (p₀ : P₀ →ₗ[A] M) (hexact : Function.Exact p₁ p₀)
    (hsurj : Function.Surjective p₀) (hinj : Function.Injective p₁)
    (e : Ext.{w} (ModuleCat.of A M) (ModuleCat.of A A) 1) :
    (transposeEquivExtOne.{u, w} p₁ p₀ hexact hsurj hinj).symm e =
      balancedTensorSelfEquiv A (AuslanderReitenTranspose p₁)
        (extOneToTensor p₁ p₀ hexact hsurj A e) := by
  simp [transposeEquivExtOne]

end SelfSpecialization

section Homological

universe u v

/-- If `M* = 0`, then in any finite projective presentation `P₁ → P₀ → M → 0` the transposed
map `p₁* : P₀* → P₁*` is injective. -/
theorem injective_lcomp_of_subsingleton_dual {A : Type u} [Ring A] {P₀ P₁ M : Type v}
    [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁]
    [AddCommGroup M] [Module A M] {p₁ : P₁ →ₗ[A] P₀} {p₀ : P₀ →ₗ[A] M}
    (hexact : Function.Exact p₁ p₀) (hsurj : Function.Surjective p₀)
    (hdual : Subsingleton (M →ₗ[A] A)) :
    Function.Injective (p₁.lcomp Aᵐᵒᵖ A) := by
  refine (injective_iff_map_eq_zero _).mpr fun φ hφ ↦ ?_
  have hker : LinearMap.ker p₀ ≤ LinearMap.ker φ := fun x hx ↦ by
    obtain ⟨y, rfl⟩ := (hexact x).mp hx
    exact LinearMap.congr_fun hφ y
  let ψ : M →ₗ[A] A := Submodule.liftQ (LinearMap.ker p₀) φ hker ∘ₗ
    (p₀.quotKerEquivOfSurjective hsurj).symm.toLinearMap
  have hψ0 : ψ = 0 := Subsingleton.elim _ _
  ext x
  have hx := LinearMap.congr_fun hψ0 (p₀ x)
  simpa [ψ, LinearMap.quotKerEquivOfSurjective_symm_apply] using hx

/-- If `M* = 0`, then for any finite projective presentation `P₁ → P₀ → M → 0`, the transpose
`Tr_{p₁}(M)` has projective dimension at most `1` over `Aᵐᵒᵖ`. -/
theorem hasProjectiveDimensionLE_one_transpose_of_subsingleton_dual {A : Type u} [Ring A]
    {P₀ P₁ M : Type v} [AddCommGroup P₀] [Module A P₀] [Module.Finite A P₀]
    [Module.Projective A P₀] [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁]
    [Module.Projective A P₁] [AddCommGroup M] [Module A M] {p₁ : P₁ →ₗ[A] P₀}
    {p₀ : P₀ →ₗ[A] M} (hexact : Function.Exact p₁ p₀) (hsurj : Function.Surjective p₀)
    (hdual : Subsingleton (M →ₗ[A] A)) :
    HasProjectiveDimensionLE (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose p₁)) 1 := by
  have hinj : Function.Injective (p₁.lcomp Aᵐᵒᵖ A) :=
    injective_lcomp_of_subsingleton_dual hexact hsurj hdual
  have hker : LinearMap.ker (AuslanderReitenTranspose.mk p₁) =
      LinearMap.range (p₁.lcomp Aᵐᵒᵖ A) := AuslanderReitenTranspose.ker_mk p₁
  have e : Module.Dual A P₀ ≃ₗ[Aᵐᵒᵖ] LinearMap.ker (AuslanderReitenTranspose.mk p₁) :=
    (LinearEquiv.ofInjective (p₁.lcomp Aᵐᵒᵖ A) hinj).trans (LinearEquiv.ofEq _ _ hker.symm)
  have hprojKer : Module.Projective Aᵐᵒᵖ (LinearMap.ker (AuslanderReitenTranspose.mk p₁)) :=
    Module.Projective.of_equiv e
  have hcatKer : Projective (ModuleCat.of Aᵐᵒᵖ (LinearMap.ker (AuslanderReitenTranspose.mk p₁))) :=
    ModuleCat.projective_of_categoryTheory_projective _
  rw [(AuslanderReitenTranspose.mk p₁).hasProjectiveDimensionLE_succ_iff_ker
    (AuslanderReitenTranspose.mk_surjective p₁) 0, ← projective_iff_hasProjectiveDimensionLE_zero]
  exact hcatKer

/-- If a finitely presented module `M` is not projective, then its Auslander–Bridger transpose
`Tr_{p₁}(M)` is nontrivial. -/
theorem nontrivial_transpose_of_not_projective {A : Type u} [Ring A] {P₀ P₁ M : Type v}
    [AddCommGroup P₀] [Module A P₀] [Module.Projective A P₀]
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    [AddCommGroup M] [Module A M] {p₁ : P₁ →ₗ[A] P₀} {p₀ : P₀ →ₗ[A] M}
    (hexact : Function.Exact p₁ p₀) (hsurj : Function.Surjective p₀)
    (hnp : ¬ Module.Projective A M) :
    Nontrivial (AuslanderReitenTranspose p₁) := by
  rw [← not_subsingleton_iff_nontrivial]
  intro hsub
  exact hnp (hexact.projective_of_subsingleton_auslanderReitenTranspose hsurj hsub)

end Homological

end AuslanderReiten

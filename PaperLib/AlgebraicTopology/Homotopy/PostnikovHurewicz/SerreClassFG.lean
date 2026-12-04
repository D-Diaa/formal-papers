/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Homology.SpectralObject.Abutment

import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Homology.ShortComplex.SerreClass
import TauCeti.CategoryTheory.Abelian.LeftDerived
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# The Serre Class of Finitely Generated Abelian Groups

Defines the Serre class $\mathcal{C}_{\mathrm{FG}}$ of finitely generated abelian groups on both
`AddCommGrpCat.{u}` (`isFinitelyGenerated`) and `ModuleCat.{u} ℤ` (`isFinitelyGeneratedMod`), and
establishes its closure under subobjects, quotients, extensions, finite coproducts, tensor
products, all integral torsion functors $\mathrm{Tor}_n^{\mathbb{Z}}$, and finite abutment
filtrations of spectral objects:

1. **Serre Class Axioms (`isFinitelyGenerated`, `isFinitelyGeneratedMod`)**:
   proves `ObjectProperty.IsSerreClass` on `AddCommGrpCat.{u}` and `ModuleCat.{u} ℤ` using the
   Noetherianity of $\mathbb{Z}$ and the equivalence `Module.Finite.iff_addGroup_fg`.
2. **Tensor Product, `Tor`, and Finite Coproduct Closure**:
   proves that $\mathcal{C}_{\mathrm{FG}}$ is closed under tensor products
   (`isFinitelyGeneratedMod_tensorObj`), all derived functors $\mathrm{Tor}_n^{\mathbb{Z}}$
   (`isFinitelyGeneratedMod_tor`), and finite categorical coproducts
   (`isFinitelyGeneratedMod_sigma`), via length-one finitely generated free resolutions over the
   principal ideal domain $\mathbb{Z}$.
3. **Finite-Filtration Abutment Propagation (`prop_abutment_of_forall_cokernel`)**:
   for any `EInt`-indexed spectral object $X$ in an abelian category and any Serre class $P$, if
   the abutment filtration in degree $n$ starts at $0$ below $a$, reaches the full abutment at $b$,
   and every graded quotient $F_{q+1}/F_q$ for $a \le q < b$ lies in $P$, then the abutment
   $H^n(X)$ lies in $P$.

## References

* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Ann. of Math. 58 (1953),
  258–294, Chapter I.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Sections 3.1 and 5.2.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

universe u

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreClassFG

/-! ### 1. The Serre Class `C_FG` on `AddCommGrpCat` and `ModuleCat ℤ` -/

/-- The class `C_FG` of finitely generated abelian groups as an object property of
`AddCommGrpCat.{u}` (`\label{def:ph-fg-serre-class}`). -/
def isFinitelyGenerated : ObjectProperty AddCommGrpCat.{u} :=
  fun M ↦ AddGroup.FG M

/-- Membership characterization for `isFinitelyGenerated` (`\label{def:ph-fg-serre-class}`). -/
@[simp]
theorem prop_isFinitelyGenerated_iff (M : AddCommGrpCat.{u}) :
    isFinitelyGenerated M ↔ AddGroup.FG M :=
  Iff.rfl

/-- The class `C_FG` of finitely generated `ℤ`-modules as an object property of `ModuleCat.{u} ℤ`
(`\label{def:ph-fg-serre-class}`). -/
def isFinitelyGeneratedMod : ObjectProperty (ModuleCat.{u} ℤ) :=
  fun M ↦ Module.Finite ℤ M

/-- Membership characterization for `isFinitelyGeneratedMod` (`\label{def:ph-fg-serre-class}`). -/
@[simp]
theorem prop_isFinitelyGeneratedMod_iff (M : ModuleCat.{u} ℤ) :
    isFinitelyGeneratedMod M ↔ Module.Finite ℤ M :=
  Iff.rfl

/-- Equivalence between `isFinitelyGeneratedMod` on `M : ModuleCat.{u} ℤ` and
`isFinitelyGenerated` on its underlying abelian group (`\label{def:ph-fg-serre-class}`). -/
theorem prop_isFinitelyGeneratedMod_iff_addGroupFG (M : ModuleCat.{u} ℤ) :
    isFinitelyGeneratedMod M ↔ AddGroup.FG M := by
  rw [prop_isFinitelyGeneratedMod_iff]
  have hmod : M.isModule = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  have heq : @Module.Finite ℤ M _ M.isAddCommGroup.toAddCommMonoid M.isModule ↔
      @Module.Finite ℤ M _ M.isAddCommGroup.toAddCommMonoid (AddCommGroup.toIntModule M) := by
    rw [hmod]
  exact heq.trans (@Module.Finite.iff_addGroup_fg M M.isAddCommGroup)

private theorem moduleFinite_iff_addGroupFG {M : Type*} [AddCommGroup M] {mM : Module ℤ M} :
    @Module.Finite ℤ M _ _ mM ↔ AddGroup.FG M := by
  have hm : mM = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  subst hm
  exact Module.Finite.iff_addGroup_fg

private theorem moduleFinite_of_intLinearEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {mM : Module ℤ M} {mN : Module ℤ N} (hM : @Module.Finite ℤ M _ _ mM)
    (e : M ≃+ N) :
    @Module.Finite ℤ N _ _ mN := by
  rw [moduleFinite_iff_addGroupFG] at hM ⊢
  exact AddGroup.fg_of_surjective (f := e.toAddMonoidHom) e.surjective

private theorem moduleFinite_of_intSurjective {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {mM : Module ℤ M} {mN : Module ℤ N} (hM : @Module.Finite ℤ M _ _ mM)
    (f : M →+ N) (hf : Function.Surjective f) :
    @Module.Finite ℤ N _ _ mN := by
  rw [moduleFinite_iff_addGroupFG] at hM ⊢
  exact AddGroup.fg_of_surjective (f := f) hf

private theorem moduleFinite_of_shortExact_moduleCat {S : ShortComplex (ModuleCat.{u} ℤ)}
    (hS : S.ShortExact) (h₁ : Module.Finite ℤ S.X₁) (h₃ : Module.Finite ℤ S.X₃) :
    Module.Finite ℤ S.X₂ := by
  have hsurj : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g
  have hker_eq : LinearMap.ker S.g.hom = LinearMap.range S.f.hom := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    refine ⟨fun hx ↦ (ShortComplex.moduleCat_exact_iff S).1 hS.exact x hx, ?_⟩
    rintro ⟨y, rfl⟩
    change (S.f ≫ S.g) y = 0
    rw [S.zero]
    rfl
  have hker_fg : AddGroup.FG (LinearMap.ker S.g.hom) := by
    rw [hker_eq]
    have : AddGroup.FG S.X₁ := moduleFinite_iff_addGroupFG.1 h₁
    exact AddGroup.fg_of_surjective (f := S.f.hom.rangeRestrict.toAddMonoidHom)
      S.f.hom.surjective_rangeRestrict
  have hquot_fg : AddGroup.FG (S.X₂ ⧸ LinearMap.ker S.g.hom) := by
    have : AddGroup.FG S.X₃ := moduleFinite_iff_addGroupFG.1 h₃
    exact AddGroup.fg_of_surjective
      (f := (S.g.hom.quotKerEquivOfSurjective hsurj).symm.toAddMonoidHom)
      (S.g.hom.quotKerEquivOfSurjective hsurj).symm.surjective
  have : @Module.Finite ℤ (LinearMap.ker S.g.hom) _ _ (LinearMap.ker S.g.hom).module :=
    moduleFinite_iff_addGroupFG.2 hker_fg
  have : @Module.Finite ℤ (S.X₂ ⧸ LinearMap.ker S.g.hom) _ _
      (Submodule.Quotient.module (LinearMap.ker S.g.hom)) :=
    moduleFinite_iff_addGroupFG.2 hquot_fg
  exact Module.Finite.of_submodule_quotient (LinearMap.ker S.g.hom)

/-- `isFinitelyGeneratedMod` is a Serre class in `ModuleCat.{u} ℤ`: it contains zero and is closed
under subobjects (since `ℤ` is Noetherian), quotients, and extensions
(`\label{thm:ph-fg-serre-class}`). -/
instance instIsSerreClassIsFinitelyGeneratedMod :
    isFinitelyGeneratedMod.{u}.IsSerreClass where
  exists_zero := ⟨ModuleCat.of ℤ PUnit, ModuleCat.isZero_of_subsingleton _,
    (prop_isFinitelyGeneratedMod_iff _).2 (inferInstanceAs (Module.Finite ℤ PUnit))⟩
  prop_of_mono {M N} f hf hN := by
    have : Module.Finite ℤ N := hN
    have : IsNoetherian ℤ N := isNoetherian_of_isNoetherianRing_of_finite ℤ N
    exact Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).1 hf)
  prop_of_epi {M N} f hf hM := by
    exact moduleFinite_of_intSurjective hM f.hom.toAddMonoidHom
      ((ModuleCat.epi_iff_surjective f).1 hf)
  prop_X₂_of_shortExact {S} hS h₁ h₃ := moduleFinite_of_shortExact_moduleCat hS h₁ h₃

/-- `isFinitelyGenerated` is a Serre class in `AddCommGrpCat.{u}`: it contains zero and is closed
under subgroups, quotients, and extensions (`\label{thm:ph-fg-serre-class}`). -/
instance instIsSerreClassIsFinitelyGenerated :
    isFinitelyGenerated.{u}.IsSerreClass where
  exists_zero := ⟨AddCommGrpCat.of PUnit,
    ⟨fun _ ↦ ⟨⟨0⟩, fun f ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ by
        obtain rfl : x = 0 := Subsingleton.elim _ _
        simp⟩,
     fun _ ↦ ⟨⟨0⟩, fun f ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun _ ↦
        Subsingleton.elim _ _⟩⟩,
    Module.Finite.iff_addGroup_fg.1 Module.Finite.of_finite⟩
  prop_of_mono {M N} f hf hN := by
    have : Module.Finite ℤ N := Module.Finite.iff_addGroup_fg.2 hN
    have : IsNoetherian ℤ N := isNoetherian_of_isNoetherianRing_of_finite ℤ N
    exact Module.Finite.iff_addGroup_fg.1 <|
      Module.Finite.of_injective f.hom.toIntLinearMap
        ((AddCommGrpCat.mono_iff_injective f).1 hf)
  prop_of_epi {M N} f hf hM := by
    have : Module.Finite ℤ M := Module.Finite.iff_addGroup_fg.2 hM
    exact Module.Finite.iff_addGroup_fg.1 <|
      Module.Finite.of_surjective f.hom.toIntLinearMap
        ((AddCommGrpCat.epi_iff_surjective f).1 hf)
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have h1 : Module.Finite ℤ S.X₁ := Module.Finite.iff_addGroup_fg.2 h₁
    have h3 : Module.Finite ℤ S.X₃ := Module.Finite.iff_addGroup_fg.2 h₃
    have hsurj : Function.Surjective S.g.hom.toIntLinearMap :=
      (AddCommGrpCat.epi_iff_surjective S.g).1 hS.epi_g
    have hker_eq : LinearMap.ker S.g.hom.toIntLinearMap =
        LinearMap.range S.f.hom.toIntLinearMap := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_range]
      refine ⟨fun hx ↦ (ShortComplex.ab_exact_iff S).1 hS.exact x hx, ?_⟩
      rintro ⟨y, rfl⟩
      change (S.f ≫ S.g) y = 0
      rw [S.zero]
      rfl
    have hker : Module.Finite ℤ (LinearMap.ker S.g.hom.toIntLinearMap) := by
      rw [hker_eq]
      exact Module.Finite.of_surjective S.f.hom.toIntLinearMap.rangeRestrict
        S.f.hom.toIntLinearMap.surjective_rangeRestrict
    have hquot : Module.Finite ℤ (S.X₂ ⧸ LinearMap.ker S.g.hom.toIntLinearMap) :=
      moduleFinite_of_intLinearEquiv (mN := Submodule.Quotient.module _) h3
        (S.g.hom.toIntLinearMap.quotKerEquivOfSurjective hsurj).symm.toAddEquiv
    exact Module.Finite.iff_addGroup_fg.1
      (Module.Finite.of_submodule_quotient (LinearMap.ker S.g.hom.toIntLinearMap))

/-! ### 2. Closure under Tensor Products, `Tor_n`, and Finite Coproducts -/

/-- The tensor product of two finitely generated `ℤ`-modules is finitely generated
(`\label{thm:ph-fg-tensor-tor}`). -/
theorem isFinitelyGeneratedMod_tensorObj {M N : ModuleCat.{0} ℤ}
    (hM : isFinitelyGeneratedMod M) (hN : isFinitelyGeneratedMod N) :
    isFinitelyGeneratedMod (M ⊗ N) := by
  classical
  have hM' : AddGroup.FG M := moduleFinite_iff_addGroupFG.1 hM
  have hN' : AddGroup.FG N := moduleFinite_iff_addGroupFG.1 hN
  obtain ⟨sM, hsM⟩ := hM'.out
  obtain ⟨sN, hsN⟩ := hN'.out
  rw [prop_isFinitelyGeneratedMod_iff_addGroupFG]
  refine AddGroup.fg_iff.2 ⟨((sM ×ˢ sN).image fun p ↦ p.1 ⊗ₜ[ℤ] p.2 : Set (M ⊗[ℤ] N)),
    eq_top_iff.2 fun x _ ↦ ?_, Finset.finite_toSet _⟩
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => exact AddSubgroup.add_mem _ (ha trivial) (hb trivial)
  | tmul m n =>
    have hm : m ∈ AddSubsemigroup.closure (sM : Set M) := hsM.symm ▸ AddSubsemigroup.mem_top m
    have hn : n ∈ AddSubsemigroup.closure (sN : Set N) := hsN.symm ▸ AddSubsemigroup.mem_top n
    refine AddSubsemigroup.closure_induction (fun a ha ↦ ?_)
      (fun a b _ _ ha hb ↦ by
        rw [TensorProduct.add_tmul]
        exact AddSubgroup.add_mem _ ha hb) hm
    refine AddSubsemigroup.closure_induction (fun b hb ↦ ?_)
      (fun b c _ _ hb hc ↦ by
        rw [TensorProduct.tmul_add]
        exact AddSubgroup.add_mem _ hb hc) hn
    exact AddSubgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨(a, b), Finset.mem_product.2 ⟨Finset.mem_coe.1 ha, Finset.mem_coe.1 hb⟩, rfl⟩))

/-- Every derived torsion module `Tor_n(M, N)` of two finitely generated `ℤ`-modules is finitely
generated (and in fact vanishes for `n ≥ 2` since `ℤ` is a principal ideal domain)
(`\label{thm:ph-fg-tensor-tor}`). -/
theorem isFinitelyGeneratedMod_tor {M N : ModuleCat.{0} ℤ}
    (hM : isFinitelyGeneratedMod M) (hN : isFinitelyGeneratedMod N) (n : ℕ) :
    isFinitelyGeneratedMod (((Tor (ModuleCat.{0} ℤ) n).obj M).obj N) := by
  have : Module.Finite ℤ M := hM
  have : Module.Finite ℤ N := hN
  -- Choose a length-1 finite free presentation `0 → ker g → ℤ^d → N → 0`.
  obtain ⟨d, g, hg⟩ := Module.Finite.exists_fin' ℤ N
  have hS : g.shortComplexKer.ShortExact := g.shortExact_shortComplexKer hg
  have : Mono g.shortComplexKer.f := hS.mono_f
  have hX2_fg : isFinitelyGeneratedMod g.shortComplexKer.X₂ :=
    inferInstanceAs (Module.Finite ℤ (Fin d → ℤ))
  have : Projective g.shortComplexKer.X₂ :=
    ModuleCat.projective_of_categoryTheory_projective _
  have hX1_fg : isFinitelyGeneratedMod g.shortComplexKer.X₁ :=
    isFinitelyGeneratedMod.prop_of_mono g.shortComplexKer.f hX2_fg
  have : Module.Free ℤ g.shortComplexKer.X₁ :=
    Module.Free.of_injective_of_projective_of_isPrincipalIdealRing g.shortComplexKer.f.hom
      ((ModuleCat.mono_iff_injective g.shortComplexKer.f).1 hS.mono_f)
  have : Module.Projective ℤ g.shortComplexKer.X₁ := Module.Projective.of_free
  have : Projective g.shortComplexKer.X₁ :=
    ModuleCat.projective_of_categoryTheory_projective _
  let F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := (tensoringLeft (ModuleCat.{0} ℤ)).obj M
  cases n with
  | zero =>
    exact isFinitelyGeneratedMod.prop_of_iso
      ((F.leftDerivedZeroIsoSelf.app N).symm)
      (isFinitelyGeneratedMod_tensorObj hM hN)
  | succ k =>
    cases k with
    | zero =>
      -- `Tor_1(M, N) ≅ ker(M ⊗ f : M ⊗ ker g → M ⊗ ℤ^d)` embeds into `M ⊗ ker g`.
      have hiso : (((Tor (ModuleCat.{0} ℤ) 1).obj M).obj N) ≅
          kernel (F.map g.shortComplexKer.f) :=
        hS.leftDerivedOneIsoKernel F
      have hker : isFinitelyGeneratedMod (kernel (F.map g.shortComplexKer.f)) :=
        isFinitelyGeneratedMod.prop_of_mono (kernel.ι (F.map g.shortComplexKer.f))
          (isFinitelyGeneratedMod_tensorObj hM hX1_fg)
      exact isFinitelyGeneratedMod.prop_of_iso hiso.symm hker
    | succ m =>
      exact isFinitelyGeneratedMod.prop_of_isZero (hS.isZero_leftDerived_add_two F m)

/-- Specialisation of `isFinitelyGeneratedMod_tor` to `Tor_1` (`\label{thm:ph-fg-tensor-tor}`). -/
theorem isFinitelyGeneratedMod_tor_one {M N : ModuleCat.{0} ℤ}
    (hM : isFinitelyGeneratedMod M) (hN : isFinitelyGeneratedMod N) :
    isFinitelyGeneratedMod (((Tor (ModuleCat.{0} ℤ) 1).obj M).obj N) :=
  isFinitelyGeneratedMod_tor hM hN 1

/-- Finite coproducts of finitely generated `ℤ`-modules are finitely generated
(`\label{prop:ph-fg-sigma}`). -/
theorem isFinitelyGeneratedMod_sigma {ι : Type u} [Finite ι] (F : ι → ModuleCat.{u} ℤ)
    (hF : ∀ i, isFinitelyGeneratedMod (F i)) :
    isFinitelyGeneratedMod (∐ F) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : ∀ i, Module.Finite ℤ (F i) := hF
  have hpi : AddGroup.FG (∀ i : ι, F i) := by
    have hM : @Module.Finite ℤ (∀ i : ι, F i) _ Pi.addCommGroup.toAddCommMonoid
        (Pi.module ι (fun i ↦ F i) ℤ) := Module.Finite.pi
    exact moduleFinite_iff_addGroupFG.1 hM
  have hds_fg : AddGroup.FG (DirectSum ι fun i ↦ F i) :=
    AddGroup.fg_of_surjective
      (f := (DirectSum.linearEquivFunOnFintype ℤ ι (fun i ↦ F i)).symm.toAddMonoidHom)
      (DirectSum.linearEquivFunOnFintype ℤ ι (fun i ↦ F i)).symm.surjective
  have hds : isFinitelyGeneratedMod
      (@ModuleCat.of ℤ _ (DirectSum ι fun i ↦ F i) _ DirectSum.instModule) :=
    (prop_isFinitelyGeneratedMod_iff _).2 (moduleFinite_iff_addGroupFG.2 hds_fg)
  exact isFinitelyGeneratedMod.prop_of_iso (ModuleCat.coprodIsoDirectSum F).symm hds

/-- In `AddCommGrpCat.{0}`, `AddGroup.FG` is closed under `TensorProduct`
(`\label{thm:ph-fg-tensor-tor}`). -/
theorem addGroupFG_tensorProduct {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (hA : AddGroup.FG A) (hB : AddGroup.FG B) :
    AddGroup.FG (A ⊗[ℤ] B) :=
  Module.Finite.iff_addGroup_fg.1 <|
    isFinitelyGeneratedMod_tensorObj (M := ModuleCat.of ℤ A) (N := ModuleCat.of ℤ B)
      (Module.Finite.iff_addGroup_fg.2 hA) (Module.Finite.iff_addGroup_fg.2 hB)

/-- In `AddCommGrpCat.{0}`, `AddGroup.FG` is closed under `Tor_1`
(`\label{thm:ph-fg-tensor-tor}`). -/
theorem addGroupFG_tor_one {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (hA : AddGroup.FG A) (hB : AddGroup.FG B) :
    AddGroup.FG (((Tor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ A)).obj (ModuleCat.of ℤ B)) :=
  (prop_isFinitelyGeneratedMod_iff_addGroupFG _).1 <|
    isFinitelyGeneratedMod_tor_one (M := ModuleCat.of ℤ A) (N := ModuleCat.of ℤ B)
      (Module.Finite.iff_addGroup_fg.2 hA) (Module.Finite.iff_addGroup_fg.2 hB)

/-! ### 3. Finite-Filtration Abutment Propagation for Serre Classes -/

/-- If a spectral object `X` in an abelian category has abutment filtration in degree `n` starting
at `0` in filtration degree `a`, exhausting the abutment at `b` (`a ≤ b`), and every graded
quotient `cokernel (X.abutmentFiltrationMap q n)` for `a ≤ q < b` lies in a Serre class `P`, then
the abutment `X.abutment n` lies in `P` (`\label{prop:ph-fg-abutment}`). -/
theorem prop_abutment_of_forall_cokernel {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) [P.IsSerreClass] (X : Abelian.SpectralObject C EInt)
    {a b n : ℤ} (hab : a ≤ b)
    (hbot : IsZero (X.abutmentFiltration a n))
    (htop : IsIso (X.abutmentFiltrationι b n))
    (hgr : ∀ q : ℤ, a ≤ q → q < b → P (cokernel (X.abutmentFiltrationMap q n))) :
    P (X.abutment n) := by
  have hfilt : ∀ k : ℤ, a ≤ k → k ≤ b → P (X.abutmentFiltration k n) := by
    intro k hak hkb
    induction k, hak using Int.leInduction with
    | base => exact P.prop_of_isZero hbot
    | succ k hak ih =>
      have hk_lt : k < b := by omega
      have hFk : P (X.abutmentFiltration k n) := ih (le_of_lt hk_lt)
      have hCk : P (cokernel (X.abutmentFiltrationMap k n)) := hgr k hak hk_lt
      have hmono : Mono (X.abutmentFiltrationMap k n) :=
        mono_of_mono_fac (X.abutmentFiltrationMap_ι k n)
      let S : ShortComplex C :=
        ShortComplex.mk (X.abutmentFiltrationMap k n) (cokernel.π (X.abutmentFiltrationMap k n))
          (cokernel.condition _)
      have hSE : S.ShortExact := ShortComplex.ShortExact.mk'
        (ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel _))
        hmono inferInstance
      exact P.prop_X₂_of_shortExact hSE hFk hCk
  exact P.prop_of_iso (asIso (X.abutmentFiltrationι b n)) (hfilt b hab le_rfl)

/-- Variant of `prop_abutment_of_forall_cokernel` taking `EInfty` directly via `EInftyIsoCokernel`
(`\label{prop:ph-fg-abutment}`). -/
theorem prop_abutment_of_forall_EInfty {C : Type*} [Category* C] [Abelian C]
    (P : ObjectProperty C) [P.IsSerreClass] (X : Abelian.SpectralObject C EInt)
    {a b n : ℤ} (hab : a ≤ b)
    (hbot : IsZero (X.abutmentFiltration a n))
    (htop : IsIso (X.abutmentFiltrationι b n))
    (hgr : ∀ q : ℤ, a ≤ q → q < b → P (X.EInfty q n)) :
    P (X.abutment n) :=
  prop_abutment_of_forall_cokernel P X hab hbot htop fun q haq hqb ↦
    P.prop_of_iso (X.EInftyIsoCokernel q n) (hgr q haq hqb)

/-! ### 4. Ground Witness and Sharpness Counterexample -/

/-- Ground witness: `ℤ`, `ZMod 6`, and `Tor_1(ZMod 6, ZMod 4)` all lie in `isFinitelyGeneratedMod`
(`\label{prop:ph-fg-ground}`). -/
theorem isFinitelyGeneratedMod_int_zmod_tor_one :
    isFinitelyGeneratedMod (ModuleCat.of ℤ ℤ) ∧
      isFinitelyGeneratedMod (ModuleCat.of ℤ (ZMod 6)) ∧
      isFinitelyGeneratedMod (((Tor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ZMod 6))).obj (ModuleCat.of ℤ (ZMod 4))) := by
  have hZ : isFinitelyGeneratedMod (ModuleCat.of ℤ ℤ) :=
    (prop_isFinitelyGeneratedMod_iff _).2 (inferInstanceAs (Module.Finite ℤ ℤ))
  have h6 : isFinitelyGeneratedMod (ModuleCat.of ℤ (ZMod 6)) :=
    (prop_isFinitelyGeneratedMod_iff _).2 Module.Finite.of_finite
  have h4 : isFinitelyGeneratedMod (ModuleCat.of ℤ (ZMod 4)) :=
    (prop_isFinitelyGeneratedMod_iff _).2 Module.Finite.of_finite
  exact ⟨hZ, h6, isFinitelyGeneratedMod_tor_one h6 h4⟩

/-- Sharpness counterexample: the additive group `ℚ` is NOT finitely generated (`¬ AddGroup.FG ℚ`),
showing `isFinitelyGenerated` is a proper Serre class (`\label{prop:ph-fg-sharpness}`). -/
theorem not_isFinitelyGenerated_rat : ¬ isFinitelyGenerated (AddCommGrpCat.of ℚ) := by
  intro hfg
  obtain ⟨S, hS⟩ := hfg.out
  -- Clear denominators of the finite generating set `S`.
  let D : ℕ := ∏ q ∈ S, q.den
  have hD_pos : 0 < D := Finset.prod_pos fun q _ ↦ q.pos
  have hmem : ∀ x ∈ AddSubsemigroup.closure (S : Set ℚ), ∃ k : ℤ, x = (k : ℚ) / (D : ℚ) := by
    intro x hx
    refine AddSubsemigroup.closure_induction (fun q hq ↦ ?_)
      (fun a b _ _ ⟨ka, hka⟩ ⟨kb, hkb⟩ ↦ ⟨ka + kb, by rw [hka, hkb, Int.cast_add, add_div]⟩) hx
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun r : ℚ ↦ r.den) (Finset.mem_coe.1 hq)
    refine ⟨q.num * (c : ℤ), ?_⟩
    have hD_cast : (D : ℚ) = (q.den : ℚ) * (c : ℚ) := by exact_mod_cast hc
    have hc_ne : (c : ℚ) ≠ 0 := by
      have : c ≠ 0 := fun hc0 ↦ hD_pos.ne' (by
        dsimp only [D]
        rw [hc, hc0, mul_zero])
      exact_mod_cast this
    rw [hD_cast, Int.cast_mul, Int.cast_natCast, mul_div_mul_right _ _ hc_ne, Rat.num_div_den]
  have hhalf : (1 : ℚ) / (2 * (D : ℚ)) ∈ AddSubsemigroup.closure (S : Set ℚ) := by
    rw [hS]
    trivial
  obtain ⟨k, hk⟩ := hmem _ hhalf
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hD_pos.ne'
  have h2k : (2 : ℚ) * (k : ℚ) = 1 := by
    field_simp [hD_ne] at hk
    linarith
  have h2k_int : (2 : ℤ) * k = 1 := by exact_mod_cast h2k
  omega

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreClassFG

end

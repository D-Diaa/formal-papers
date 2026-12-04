/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import PaperLib.AlgebraicGeometry.Picard.Basic
public import PaperLib.AlgebraicGeometry.RelativeProj.Twist.Sections
public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.AlgebraicGeometry.Modules.Localization
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

/-!
# Projective Serre Theorem A, Cohomological Finiteness, and Serre Vanishing

This module establishes (under standard Lean axioms) projective cohomological finiteness and Serre
vanishing over a
Noetherian base ring `R`, without relying on any unproved `megatheorem`:

1. **Projection formula for invertible sheaves** (`pushforwardTensorInvertibleIso`): for any
   morphism of schemes `f : X ⟶ Y`, any `M : X.Modules`, and any invertible sheaf
   `L : InvertibleSheaf Y`, `f_* M ⊗ L ≅ f_* (M ⊗ f^* L)`.
2. **Serre's Theorem A on projective space** (`exists_epi_biproduct_twistingSheaf`): for a free
   `R`-module `M₀` with finite basis `b : Module.Basis κ R M₀` (`Finite κ`), every finite-type
   quasi-coherent sheaf `F` on `P = Proj (Sym_R M₀)` admits an epimorphism
   `⨁_{j : Fin m} 𝒪_P(-N) ⟶ F` from a finite direct sum of copies of `𝒪_P(-N)`.
3. **Projective cohomological finiteness** (`moduleFinite_cohomology_of_isClosedImmersion_proj`):
   for a Noetherian ring `R`, a finite basis `b : Module.Basis κ R M₀` (`[Nontrivial κ]`), a
   closed immersion `i : X ⟶ Proj (Sym_R M₀)` over `Spec R`, and a coherent sheaf
   `F : X.Modules`, every cohomology module `Cohomology F q` is finitely generated over `R`.
4. **Projective Serre vanishing** (`exists_forall_ge_subsingleton_cohomology_of_pow_iso_pullback`):
   under the same hypotheses, if `A : InvertibleSheaf X` satisfies `A^{⊗ M} ≅ i^* 𝒪(1)` for
   some `M > 0`, then for every coherent `F : X.Modules` there exists `n₀ : ℕ` such that
   `H^q(X, F ⊗ A^{⊗ n}) = 0` for all `n ≥ n₀` and all `q > 0`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace AlgebraicGeometry.NoriConnectivityLefschetz

universe u

private theorem hasSheafify_zariski (X : Scheme.{u}) :
    HasSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  inferInstance

private theorem hasExt_sheaf_zariski (X : Scheme.{u}) :
    let := hasSheafify_zariski X
    HasExt.{u} (CategoryTheory.Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  inferInstance

attribute [local instance 2000] hasSheafify_zariski hasExt_sheaf_zariski

/-! ### 1. Projection Formula for Invertible Sheaves and Local Surjectivity -/

section ProjectionAndEpi

private lemma isLocallyFree_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsLocallyFree :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsLocallyFree

private lemma isFiniteType_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsFiniteType :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsFiniteType

private lemma isFinitePresentation_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsFinitePresentation :=
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsFinitePresentation

/-- Tensoring on the right with an invertible sheaf is right adjoint to tensoring on the right
with its dual. -/
private def tensorRightInvertibleAdjunction {X : Scheme.{u}} (L : InvertibleSheaf X) :
    tensorRight (InvertibleSheaf.dual L).obj ⊣ tensorRight L.obj := by
  let _ : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let evalIso : L.obj ⊗ (InvertibleSheaf.dual L).obj ≅ 𝟙_ X.Modules :=
    whiskerLeftIso L.obj (eqToIso (InvertibleSheaf.dual_obj L)) ≪≫
      InvertibleSheaf.evaluationDualIsoSheaf L ≪≫
      (eqToIso (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf)).symm
  let coevalIso : (InvertibleSheaf.dual L).obj ⊗ L.obj ≅ 𝟙_ X.Modules :=
    β_ (InvertibleSheaf.dual L).obj L.obj ≪≫ evalIso
  let unitIso : 𝟭 X.Modules ≅
      tensorRight (InvertibleSheaf.dual L).obj ⋙ tensorRight L.obj :=
    NatIso.ofComponents
      (fun M ↦ (ρ_ M).symm ≪≫ whiskerLeftIso M coevalIso.symm ≪≫
        (α_ M (InvertibleSheaf.dual L).obj L.obj).symm)
      (fun {M N} f ↦ by
        change f ≫ (ρ_ N).inv ≫ (N ◁ coevalIso.inv) ≫ (α_ N _ _).inv =
          ((ρ_ M).inv ≫ (M ◁ coevalIso.inv) ≫ (α_ M _ _).inv) ≫ ((f ▷ _) ▷ _)
        simp only [Category.assoc]
        rw [← MonoidalCategory.associator_inv_naturality_left,
          MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalCategory.rightUnitor_inv_naturality_assoc])
  let counitIso : tensorRight L.obj ⋙ tensorRight (InvertibleSheaf.dual L).obj ≅
      𝟭 X.Modules :=
    NatIso.ofComponents
      (fun M ↦ α_ M L.obj (InvertibleSheaf.dual L).obj ≪≫
        whiskerLeftIso M evalIso ≪≫ ρ_ M)
      (fun {M N} f ↦ by
        change ((f ▷ _) ▷ _) ≫ (α_ N _ _).hom ≫ (N ◁ evalIso.hom) ≫ (ρ_ N).hom =
          ((α_ M _ _).hom ≫ (M ◁ evalIso.hom) ≫ (ρ_ M).hom) ≫ f
        simp only [Category.assoc]
        rw [MonoidalCategory.associator_naturality_left_assoc,
          ← MonoidalCategory.whisker_exchange_assoc,
          MonoidalCategory.rightUnitor_naturality])
  exact (CategoryTheory.Equivalence.mk (tensorRight (InvertibleSheaf.dual L).obj)
    (tensorRight L.obj) unitIso counitIso).toAdjunction

/-- **Projection formula for invertible sheaves:** for any scheme morphism `f : X ⟶ Y`, any
`M : X.Modules`, and any `L : InvertibleSheaf Y`, `f_* M ⊗ L ≅ f_* (M ⊗ f^* L)`. -/
def pushforwardTensorInvertibleIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : X.Modules) (L : InvertibleSheaf Y) :
    (Scheme.Modules.pushforward f).obj M ⊗ L.obj ≅
      (Scheme.Modules.pushforward f).obj (M ⊗ (Scheme.Modules.pullback f).obj L.obj) := by
  let L' : InvertibleSheaf X := (InvertibleSheaf.pullback f).obj L
  have _ : (InvertibleSheaf.dual L).obj.IsQuasicoherent :=
    let _ : TauCeti.SheafOfModules.IsInvertible (R := Y.ringCatSheaf)
      (InvertibleSheaf.dual L).obj := (InvertibleSheaf.dual L).property
    inferInstance
  have hdual : (Scheme.Modules.pullback f).obj (InvertibleSheaf.dual L).obj ≅
      (InvertibleSheaf.dual L').obj := by
    have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback f).obj (InvertibleSheaf.dual L)) =
        LineBundleClass.mk (InvertibleSheaf.dual L') := by
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, ← LineBundleClass.inv_mk,
        ← LineBundleClass.pullback_mk, ← LineBundleClass.pullbackHom_apply, map_inv,
        LineBundleClass.pullbackHom_apply]
    exact (eqToIso (InvertibleSheaf.pullback_obj_obj f (InvertibleSheaf.dual L))).symm ≪≫
      (LineBundleClass.mk_eq_mk_iff.mp hmk).some
  let leftIso : tensorRight (InvertibleSheaf.dual L).obj ⋙ Scheme.Modules.pullback f ≅
      Scheme.Modules.pullback f ⋙ tensorRight (InvertibleSheaf.dual L').obj :=
    Scheme.Modules.pullbackTensorRightIso f (InvertibleSheaf.dual L).obj ≪≫
      Functor.isoWhiskerLeft (Scheme.Modules.pullback f)
        (NatIso.ofComponents (fun N ↦ whiskerLeftIso N hdual)
          (fun g ↦ by simp [MonoidalCategory.whisker_exchange]))
  let adj₁ := (tensorRightInvertibleAdjunction L).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f)
  let adj₂ := (Scheme.Modules.pullbackPushforwardAdjunction f).comp
    (tensorRightInvertibleAdjunction L')
  exact (adj₁.rightAdjointUniq (adj₂.ofNatIsoLeft leftIso.symm)).app M ≪≫
    (Scheme.Modules.pushforward f).mapIso
      (whiskerLeftIso M (eqToIso (InvertibleSheaf.pullback_obj_obj f L)))

/-- Surjectivity of a morphism of quasi-coherent modules on sections over an affine open `U`
descends to every affine open `V ≤ U`. -/
private theorem surjective_app_of_le {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U)
    (h : Function.Surjective (φ.app U)) : Function.Surjective (φ.app V) := by
  let _ := (X.presheaf.map (homOfLE hVU).op).hom.toAlgebra
  let _ (P : X.Modules) : Module Γ(X, U) Γ(P, V) :=
    Module.compHom _ (algebraMap Γ(X, U) Γ(X, V))
  have _ (P : X.Modules) : IsScalarTower Γ(X, U) Γ(X, V) Γ(P, V) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have hM := M.isBaseChange_sectionsRestrictionLinearMap hU hV hVU fun _ ↦ rfl
  have hN := N.isBaseChange_sectionsRestrictionLinearMap hU hV hVU fun _ ↦ rfl
  let φU : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
    { toFun := φ.app U, map_add' := map_add _, map_smul' := φ.app_smul }
  let φV : Γ(M, V) →ₗ[Γ(X, V)] Γ(N, V) :=
    { toFun := φ.app V, map_add' := map_add _, map_smul' := φ.app_smul }
  have key : φV ∘ₗ hM.equiv.toLinearMap =
      hN.equiv.toLinearMap ∘ₗ φU.baseChange Γ(X, V) := by
    refine TensorProduct.AlgebraTensorModule.ext fun a s ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, IsBaseChange.equiv_tmul,
      LinearMap.baseChange_tmul, LinearMap.map_smul]
    congr 1
    rw [Scheme.Modules.sectionsRestrictionLinearMap_apply,
      Scheme.Modules.sectionsRestrictionLinearMap_apply]
    have hn := congr($(φ.mapPresheaf.naturality (homOfLE hVU).op) s)
    simp only [ConcreteCategory.comp_apply, Scheme.Modules.mapPresheaf_app] at hn
    exact hn
  have hbc : Function.Surjective (φU.baseChange Γ(X, V)) := LinearMap.lTensor_surjective _ h
  have hcomp : Function.Surjective (φV ∘ hM.equiv) := by
    rw [← LinearEquiv.coe_coe, ← LinearMap.coe_comp, key]
    exact hN.equiv.surjective.comp hbc
  intro y
  obtain ⟨z, hz⟩ := hcomp y
  exact ⟨hM.equiv z, hz⟩

/-- A morphism of quasi-coherent modules that is surjective on the sections over each member of
an affine open cover is an epimorphism. -/
theorem epi_of_surjective_app {X : Scheme.{u}} {M N : X.Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N) {ι : Type*} {U : ι → X.Opens}
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : ⨆ i, U i = ⊤)
    (h : ∀ i, Function.Surjective (φ.app (U i))) : Epi φ := by
  have : Sheaf.IsLocallySurjective ((Scheme.Modules.toSheaf X).map φ) := by
    constructor
    intro W s x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.ge (Set.mem_univ x))
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Opens.mem_inf.2 ⟨hx, hi⟩) (W ⊓ U i).2
    have hsurj := surjective_app_of_le φ (hU i) hV (hVW.trans inf_le_right) (h i)
    exact ⟨V, homOfLE (hVW.trans inf_le_left),
      hsurj (N.presheaf.map (homOfLE (hVW.trans inf_le_left)).op s), hxV⟩
  exact (Scheme.Modules.toSheaf X).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

end ProjectionAndEpi

/-! ### 2. Serre's Theorem A on Projective Space -/

section SerreTheoremA

variable {R M₀ : Type u} [CommRing R] [AddCommMonoid M₀] [Module R M₀]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M₀

/-- The regular function `g / f` on the standard affine open `D₊(f)` of `Proj (Sym_R M₀)`. -/
private def coordSection {f g : _root_.SymmetricAlgebra R M₀}
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) : Γ(Proj 𝒜, Proj.basicOpen 𝒜 f) :=
  Proj.awayToSection 𝒜 f
    (HomogeneousLocalization.Away.mk 𝒜 hf 1 g (by simpa only [one_smul] using hg))

private lemma coordSection_self {f : _root_.SymmetricAlgebra R M₀} (hf : f ∈ 𝒜 1) :
    coordSection hf hf = 1 := by
  refine Subtype.ext (funext fun x ↦ ?_)
  let _ := x.1.isPrime
  refine HomogeneousLocalization.val_injective _ ?_
  let xf : Proj.basicOpen 𝒜 f := ⟨x.1, x.2⟩
  refine Eq.trans (b := (1 : Localization.AtPrime x.1.asHomogeneousIdeal.toIdeal)) ?_
    HomogeneousLocalization.val_one.symm
  refine (Proj.val_awayToSection_mk_apply hf 1 f (by simpa only [one_smul] using hf) xf).trans ?_
  simpa only [pow_one] using
    Localization.mk_self (S := x.1.asHomogeneousIdeal.toIdeal.primeCompl)
      ⟨f, fun h ↦ x.2 h⟩

private lemma basicOpen_coordSection {f g : _root_.SymmetricAlgebra R M₀}
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    (Proj 𝒜).basicOpen (coordSection hf hg) =
      Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g := by
  rw [coordSection, Proj.basicOpen_awayToSection_mk, Proj.basicOpen_mul]

private lemma coordSection_mul_res {f g h : _root_.SymmetricAlgebra R M₀}
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (hh : h ∈ 𝒜 1) :
    (Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
        Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f)).op
        (coordSection hf hg) *
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_right :
        Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 g)).op
        (coordSection hg hh) =
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
        Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f)).op
        (coordSection hf hh) := by
  refine Subtype.ext (funext fun x ↦ ?_)
  let _ := x.1.isPrime
  refine HomogeneousLocalization.val_injective _ ?_
  let xf : Proj.basicOpen 𝒜 f := ⟨x.1, x.2.1⟩
  let xg : Proj.basicOpen 𝒜 g := ⟨x.1, x.2.2⟩
  have hmul_val :
      ((((Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
          Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f)).op
          (coordSection hf hg) *
        (Proj 𝒜).presheaf.map (homOfLE (inf_le_right :
          Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 g)).op
          (coordSection hg hh)).1 x).val) =
      ((coordSection hf hg).1 xf).val * ((coordSection hg hh).1 xg).val :=
    HomogeneousLocalization.val_mul _ _
  have h1 : ((coordSection hf hg).1 xf).val =
      Localization.mk g ⟨f ^ 1, fun h' ↦ xf.2 (xf.1.isPrime.mem_of_pow_mem 1 h')⟩ :=
    Proj.val_awayToSection_mk_apply hf 1 g (by simpa only [one_smul] using hg) xf
  have h2 : ((coordSection hg hh).1 xg).val =
      Localization.mk h ⟨g ^ 1, fun h' ↦ xg.2 (xg.1.isPrime.mem_of_pow_mem 1 h')⟩ :=
    Proj.val_awayToSection_mk_apply hg 1 h (by simpa only [one_smul] using hh) xg
  have h3 : ((coordSection hf hh).1 xf).val =
      Localization.mk h ⟨f ^ 1, fun h' ↦ xf.2 (xf.1.isPrime.mem_of_pow_mem 1 h')⟩ :=
    Proj.val_awayToSection_mk_apply hf 1 h (by simpa only [one_smul] using hh) xf
  refine hmul_val.trans ?_
  change ((coordSection hf hg).1 xf).val * ((coordSection hg hh).1 xg).val =
    ((coordSection hf hh).1 xf).val
  rw [h1, h2, h3, Localization.mk_mul, Localization.mk_eq_mk_iff]
  refine Localization.r_of_eq ?_
  simp only [Submonoid.coe_mul, pow_one]
  ring

private lemma res_chartGenerator_eq_smul_chartGenerator
    {f g : _root_.SymmetricAlgebra R M₀} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (n : ℕ) :
    (Proj.twistingSheaf 𝒜 (n : ℤ)).presheaf.map (homOfLE (inf_le_right :
        Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 g)).op
        (Proj.twistingSheaf.chartGenerator (n : ℤ) g hg (Proj.basicOpen 𝒜 g) le_rfl) =
      ((Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
        Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f)).op
        (coordSection hf hg)) ^ n •
      (Proj.twistingSheaf 𝒜 (n : ℤ)).presheaf.map (homOfLE (inf_le_left :
        Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f)).op
        (Proj.twistingSheaf.chartGenerator (n : ℤ) f hf (Proj.basicOpen 𝒜 f) le_rfl) := by
  apply Proj.twistingSheaf.ext
  intro x
  let _ := x.1.isPrime
  rw [Proj.twistingSheaf.res_chartGenerator, Proj.twistingSheaf.res_chartGenerator]
  erw [Proj.twistingSheaf.smul_apply, Proj.twistingSheaf.chartGenerator_apply,
    Proj.twistingSheaf.chartGenerator_apply]
  have hval_pow : ∀ (z : HomogeneousLocalization.AtPrime 𝒜 x.1.asHomogeneousIdeal.toIdeal) (k : ℕ),
      (z ^ k).val = z.val ^ k := by
    intro z k
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact HomogeneousLocalization.val_one
    | succ k ih => rw [pow_succ, pow_succ, HomogeneousLocalization.val_mul, ih]
  let xf : Proj.basicOpen 𝒜 f := ⟨x.1, x.2.1⟩
  have hpow : ((((Proj 𝒜).presheaf.map (homOfLE (inf_le_left :
      Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g ≤ Proj.basicOpen 𝒜 f)).op
      (coordSection hf hg) ^ n).1 x).val) =
      (((coordSection hf hg).1 xf).val) ^ n :=
    hval_pow ((coordSection hf hg).1 xf) n
  have h1 : ((coordSection hf hg).1 xf).val =
      Localization.mk g ⟨f ^ 1, fun h' ↦ xf.2 (xf.1.isPrime.mem_of_pow_mem 1 h')⟩ :=
    Proj.val_awayToSection_mk_apply hf 1 g (by simpa only [one_smul] using hg) xf
  rw [hpow, h1]
  simp only [Int.toNat_natCast, Int.neg_nonpos_iff, Int.natCast_nonneg, Int.toNat_of_nonpos,
    pow_zero, pow_one, Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff]
  refine Localization.r_of_eq ?_
  simp only [SubmonoidClass.coe_pow, Submonoid.coe_mul, mul_one, one_mul]
  ring

private lemma section_discrepancy_zero {X : Scheme.{u}} (M : X.Modules)
    {Ui Uj Uk W : X.Opens} (hW_jk : W ≤ Uj ⊓ Uk) (hW_i : W ≤ Ui)
    (N₁ : ℕ) (t : Γ(M, Ui)) (sj : Γ(M, Uj)) (sk : Γ(M, Uk))
    (gji : Γ(X, Uj)) (gki : Γ(X, Uk)) (gkj : Γ(X, Uk))
    (h1 : M.presheaf.map (homOfLE (hW_jk.trans inf_le_left)).op sj =
      X.presheaf.map (homOfLE (hW_jk.trans inf_le_left)).op gji ^ N₁ •
        M.presheaf.map (homOfLE hW_i).op t)
    (h2 : M.presheaf.map (homOfLE (hW_jk.trans inf_le_right)).op sk =
      X.presheaf.map (homOfLE (hW_jk.trans inf_le_right)).op gki ^ N₁ •
        M.presheaf.map (homOfLE hW_i).op t)
    (hmul : X.presheaf.map (homOfLE (hW_jk.trans inf_le_right)).op gkj *
        X.presheaf.map (homOfLE (hW_jk.trans inf_le_left)).op gji =
      X.presheaf.map (homOfLE (hW_jk.trans inf_le_right)).op gki) :
    M.presheaf.map (homOfLE hW_jk).op
      (X.presheaf.map (homOfLE (inf_le_right : Uj ⊓ Uk ≤ Uk)).op gkj ^ N₁ •
          M.presheaf.map (homOfLE (inf_le_left : Uj ⊓ Uk ≤ Uj)).op sj -
        M.presheaf.map (homOfLE (inf_le_right : Uj ⊓ Uk ≤ Uk)).op sk) = 0 := by
  rw [map_sub, M.map_smul, map_pow, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp,
    ← Functor.map_comp_apply, ← op_comp, homOfLE_comp,
    ← Functor.map_comp_apply, ← op_comp, homOfLE_comp,
    h1, h2, smul_smul, ← mul_pow, hmul, sub_self]

private lemma tmul_smul_eq_of_eq {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (a : A) {x x' : M} {y y' : N}
    (hy : y = a • y') (hx : a • x = x') :
    x ⊗ₜ[A] y = x' ⊗ₜ[A] y' := by
  rw [hy, TensorProduct.tmul_smul, TensorProduct.smul_tmul', hx]

private lemma compat_smul_eq {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {N N₁ r m : ℕ} (hN : N = N₁ + r) (hmr : m ≤ r)
    (gkj gji gki : A) (sj sk : M)
    (hmul : gkj * gji = gki)
    (hkill : gki ^ m • (gkj ^ N₁ • sj - sk) = 0) :
    gkj ^ N • (gji ^ r • sj) = gki ^ r • sk := by
  have hkill' : gki ^ r • (gkj ^ N₁ • sj - sk) = 0 := by
    rw [← Nat.sub_add_cancel hmr, pow_add, mul_smul, hkill, smul_zero]
  rw [smul_sub, sub_eq_zero] at hkill'
  have hring : gkj ^ N * gji ^ r = gki ^ r * gkj ^ N₁ := by
    rw [hN, pow_add, ← hmul, mul_pow]
    ring
  rw [smul_smul, hring, mul_smul]
  exact hkill'

private lemma compat_twisting_step {X : Scheme.{u}} (M L : X.Modules)
    {Uj Uk : X.Opens} {N N₁ r m : ℕ} (hN : N = N₁ + r) (hmr : m ≤ r)
    (gji : Γ(X, Uj)) (gki gkj : Γ(X, Uk))
    (sj : Γ(M, Uj)) (sk : Γ(M, Uk))
    (ej : Γ(L, Uj)) (ek : Γ(L, Uk))
    (he_swap : L.presheaf.map (homOfLE (inf_le_left : Uj ⊓ Uk ≤ Uj)).op ej =
      X.presheaf.map (homOfLE (inf_le_right : Uj ⊓ Uk ≤ Uk)).op gkj ^ N •
        L.presheaf.map (homOfLE (inf_le_right : Uj ⊓ Uk ≤ Uk)).op ek)
    (hmul : X.presheaf.map (homOfLE (inf_le_right : Uj ⊓ Uk ≤ Uk)).op gkj *
        X.presheaf.map (homOfLE (inf_le_left : Uj ⊓ Uk ≤ Uj)).op gji =
      X.presheaf.map (homOfLE (inf_le_right : Uj ⊓ Uk ≤ Uk)).op gki)
    (hkill : X.presheaf.map (homOfLE (inf_le_right : Uj ⊓ Uk ≤ Uk)).op gki ^ m •
        (X.presheaf.map (homOfLE (inf_le_right : Uj ⊓ Uk ≤ Uk)).op gkj ^ N₁ •
            M.presheaf.map (homOfLE (inf_le_left : Uj ⊓ Uk ≤ Uj)).op sj -
          M.presheaf.map (homOfLE (inf_le_right : Uj ⊓ Uk ≤ Uk)).op sk) = 0) :
    (M ⊗ L).presheaf.map (homOfLE (inf_le_left : Uj ⊓ Uk ≤ Uj)).op
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor Uj) M L
          (TensorProduct.tmul _ (gji ^ r • sj) ej)) =
      (M ⊗ L).presheaf.map (homOfLE (inf_le_right : Uj ⊓ Uk ≤ Uk)).op
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor Uk) M L
          (TensorProduct.tmul _ (gki ^ r • sk) ek)) := by
  rw [Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul,
    Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul]
  congr 1
  refine tmul_smul_eq_of_eq _ he_swap ?_
  rw [M.map_smul, M.map_smul, map_pow, map_pow]
  exact compat_smul_eq hN hmr _ _ _ _ _ hmul hkill

private lemma glue_twisted_section {X : Scheme.{u}} (M L : X.Modules)
    {κ : Type*} (U : κ → X.Opens) (hcov : ⨆ j, U j = ⊤)
    {N N₁ r : ℕ} (hN : N = N₁ + r) (m : κ → κ → ℕ) (hmr : ∀ j k, m j k ≤ r)
    (i : κ) (t : Γ(M, U i)) (s' : ∀ j, Γ(M, U j)) (hs'_i : s' i = t)
    (g : ∀ j, κ → Γ(X, U j)) (hgi : g i i = 1)
    (eN : ∀ j, Γ(L, U j))
    (he_swap : ∀ j k,
      L.presheaf.map (homOfLE (inf_le_left : U j ⊓ U k ≤ U j)).op (eN j) =
        X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (g k j) ^ N •
          L.presheaf.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (eN k))
    (hmul : ∀ j k,
      X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (g k j) *
        X.presheaf.map (homOfLE (inf_le_left : U j ⊓ U k ≤ U j)).op (g j i) =
      X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (g k i))
    (hkill : ∀ j k,
      X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (g k i) ^ m j k •
        (X.presheaf.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (g k j) ^ N₁ •
            M.presheaf.map (homOfLE (inf_le_left : U j ⊓ U k ≤ U j)).op (s' j) -
          M.presheaf.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (s' k)) = 0) :
    ∃ T : Γ(M ⊗ L, ⊤),
      (M ⊗ L).presheaf.map (U i).leTop.op T =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (U i)) M L
          (TensorProduct.tmul _ t (eN i)) := by
  let s'' (j : κ) : Γ(M, U j) := g j i ^ r • s' j
  let τ (j : κ) : Γ(M ⊗ L, U j) :=
    Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (U j)) M L
      (TensorProduct.tmul _ (s'' j) (eN j))
  have hcompat : TopCat.Presheaf.IsCompatible (M ⊗ L).presheaf U τ := fun j k ↦
    compat_twisting_step M L hN (hmr j k) (g j i) (g k i) (g k j)
      (s' j) (s' k) (eN j) (eN k) (he_swap j k) (hmul j k) (hkill j k)
  obtain ⟨T, hT, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨(M ⊗ L).presheaf, (M ⊗ L).isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    U ⊤ (fun j ↦ (U j).leTop) (by rw [hcov]) τ hcompat
  refine ⟨T, (hT i).trans ?_⟩
  change Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (U i)) M L
      (TensorProduct.tmul _ (g i i ^ r • s' i) (eN i)) = _
  rw [hgi, one_pow, one_smul, hs'_i]

/-- **Extension of sections from a standard coordinate open on `ℙ^n_R`**: for any quasi-coherent
`𝒪_P`-module `M`, coordinate index `i : κ`, and section `t ∈ Γ(M, D₊(x_i))`, there exists
`N₀ : ℕ` such that for every `N ≥ N₀`, the twisted section `t ⊗ x_i^N ∈ Γ(M ⊗ 𝒪(N), D₊(x_i))`
extends to a global section `T ∈ Γ(M ⊗ 𝒪(N), ⊤)`. -/
private theorem exists_globalSection_extend_basicOpen {κ : Type*} [Finite κ]
    (b : Module.Basis κ R M₀) (M : (Proj 𝒜).Modules) [M.IsQuasicoherent]
    (i : κ) (t : Γ(M, Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M₀ (b i)))) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ T : Γ(M ⊗ Proj.twistingSheaf 𝒜 (N : ℤ), ⊤),
        (M ⊗ Proj.twistingSheaf 𝒜 (N : ℤ)).presheaf.map
          (Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M₀ (b i))).leTop.op T =
          Functor.LaxMonoidal.μ
            (Scheme.Modules.sectionsFunctor
              (Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M₀ (b i))))
            M (Proj.twistingSheaf 𝒜 (N : ℤ))
            (TensorProduct.tmul _ t
              (Proj.twistingSheaf.chartGenerator (N : ℤ)
                (_root_.SymmetricAlgebra.ι R M₀ (b i))
                (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M₀ (b i))
                (Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M₀ (b i))) le_rfl)) := by
  let _ := Fintype.ofFinite κ
  let f : κ → _root_.SymmetricAlgebra R M₀ := fun j ↦ _root_.SymmetricAlgebra.ι R M₀ (b j)
  have hf : ∀ j, f j ∈ 𝒜 1 := fun j ↦
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M₀ (b j)
  let U : κ → (Proj 𝒜).Opens := fun j ↦ Proj.basicOpen 𝒜 (f j)
  have hU : ∀ j, IsAffineOpen (U j) := fun j ↦
    Proj.isAffineOpen_basicOpen 𝒜 (f j) (hf j) Nat.one_pos
  have hcov : ⨆ j, U j = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M₀ b b.span_eq
  let g (j k : κ) : Γ(Proj 𝒜, U j) := coordSection (hf j) (hf k)
  -- Step 1: On each affine chart `U j`, clear denominators for `t|_{U j ⊓ U i}`.
  have hex : ∀ j : κ, ∃ (n : ℕ) (s : Γ(M, U j)),
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op (g j i) ^ n •
        M.presheaf.map (homOfLE (inf_le_right : U j ⊓ U i ≤ U i)).op t =
      M.presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op s := fun j ↦
    M.exists_pow_smul_eq_map (hU j) (g j i) (basicOpen_coordSection (hf j) (hf i)) inf_le_left
      (M.presheaf.map (homOfLE inf_le_right).op t)
  choose n s hs using hex
  let N₁ : ℕ := Finset.univ.sup n
  let s' : ∀ j : κ, Γ(M, U j) := fun j ↦ g j i ^ (N₁ - n j) • s j
  have hs' : ∀ j : κ,
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op (g j i) ^ N₁ •
        M.presheaf.map (homOfLE (inf_le_right : U j ⊓ U i ≤ U i)).op t =
      M.presheaf.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op (s' j) := by
    intro j
    have hle : n j ≤ N₁ := Finset.le_sup (f := n) (Finset.mem_univ j)
    dsimp only [s']
    rw [M.map_smul, map_pow, ← hs j, smul_smul, ← pow_add, Nat.sub_add_cancel hle]
  have hs'_i : s' i = t := by
    have h1 := hs' i
    have hgi : g i i = 1 := coordSection_self (hf i)
    have heq : U i ⊓ U i = U i := inf_idem _
    have hmap : ∀ (x : Γ(M, U i)),
        M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U i ≤ U i)).op x =
          M.presheaf.map (eqToHom heq).op x := fun _ ↦ rfl
    have hmapR : M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U i ≤ U i)).op t =
        M.presheaf.map (eqToHom heq).op t := rfl
    rw [hgi, map_one, one_pow, one_smul, hmapR, hmap] at h1
    have hbi := ConcreteCategory.bijective_of_isIso (M.presheaf.map (eqToHom heq).op)
    exact (hbi.1 h1).symm
  -- Step 2: On each `U j ⊓ U k`, the discrepancy vanishes on `U j ⊓ U k ⊓ U i`.
  let d (j k : κ) : Γ(M, U j ⊓ U k) :=
    (Proj 𝒜).presheaf.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (g k j) ^ N₁ •
      M.presheaf.map (homOfLE (inf_le_left : U j ⊓ U k ≤ U j)).op (s' j) -
    M.presheaf.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (s' k)
  have hcomp_d : ∀ j k : κ, ∃ m : ℕ,
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (g k i) ^ m •
        d j k = 0 := by
    intro j k
    have haff_jk : IsAffineOpen (U j ⊓ U k) := by
      rw [← basicOpen_coordSection (hf j) (hf k)]
      exact (hU j).basicOpen (g j k)
    let gki_jk : Γ(Proj 𝒜, U j ⊓ U k) :=
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_right : U j ⊓ U k ≤ U k)).op (g k i)
    refine M.exists_pow_smul_eq_zero_of_isCompact haff_jk.isCompact gki_jk (d j k) ?_
    have hW : (Proj 𝒜).basicOpen gki_jk = (U j ⊓ U k) ⊓ U i := by
      rw [Scheme.basicOpen_res, basicOpen_coordSection (hf k) (hf i)]
      ext x
      exact ⟨fun ⟨⟨hj, hk⟩, _, hi⟩ ↦ ⟨⟨hj, hk⟩, hi⟩,
        fun ⟨⟨hj, hk⟩, hi⟩ ↦ ⟨⟨hj, hk⟩, hk, hi⟩⟩
    have hW_jk : (Proj 𝒜).basicOpen gki_jk ≤ U j ⊓ U k := (Proj 𝒜).basicOpen_le _
    have hW_j : (Proj 𝒜).basicOpen gki_jk ≤ U j := hW_jk.trans inf_le_left
    have hW_k : (Proj 𝒜).basicOpen gki_jk ≤ U k := hW_jk.trans inf_le_right
    have hW_i : (Proj 𝒜).basicOpen gki_jk ≤ U i := hW.le.trans inf_le_right
    have hW_ji : (Proj 𝒜).basicOpen gki_jk ≤ U j ⊓ U i := le_inf hW_j hW_i
    have hW_ki : (Proj 𝒜).basicOpen gki_jk ≤ U k ⊓ U i := le_inf hW_k hW_i
    have hW_kj : (Proj 𝒜).basicOpen gki_jk ≤ U k ⊓ U j := le_inf hW_k hW_j
    rw [Scheme.Modules.basicOpenRestrict_apply]
    have h1 : M.presheaf.map (homOfLE hW_j).op (s' j) =
        (Proj 𝒜).presheaf.map (homOfLE hW_j).op (g j i) ^ N₁ •
          M.presheaf.map (homOfLE hW_i).op t := by
      have := congrArg (M.presheaf.map (homOfLE hW_ji).op) (hs' j).symm
      simpa only [M.map_smul, map_pow, ← Functor.map_comp_apply,
        ← op_comp, homOfLE_comp] using this
    have h2 : M.presheaf.map (homOfLE hW_k).op (s' k) =
        (Proj 𝒜).presheaf.map (homOfLE hW_k).op (g k i) ^ N₁ •
          M.presheaf.map (homOfLE hW_i).op t := by
      have := congrArg (M.presheaf.map (homOfLE hW_ki).op) (hs' k).symm
      simpa only [M.map_smul, map_pow, ← Functor.map_comp_apply,
        ← op_comp, homOfLE_comp] using this
    have hmul : (Proj 𝒜).presheaf.map (homOfLE hW_k).op (g k j) *
        (Proj 𝒜).presheaf.map (homOfLE hW_j).op (g j i) =
        (Proj 𝒜).presheaf.map (homOfLE hW_k).op (g k i) := by
      have := congrArg ((Proj 𝒜).presheaf.map (homOfLE hW_kj).op)
        (coordSection_mul_res (hf k) (hf j) (hf i))
      simpa only [map_mul, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp] using this
    exact section_discrepancy_zero M hW_jk hW_i N₁ t (s' j) (s' k) (g j i) (g k i) (g k j)
      h1 h2 hmul
  choose m hm using fun p : κ × κ ↦ hcomp_d p.1 p.2
  let N₂ : ℕ := Finset.univ.sup m
  refine ⟨N₁ + N₂, fun N hN ↦ ?_⟩
  let r : ℕ := N - N₁
  have hN_eq : N = N₁ + r := (Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) hN)).symm
  have hr_ge : N₂ ≤ r := by omega
  -- Step 3: Define compatible sections of `M ⊗ 𝒪(N)` on the affine cover `U j`.
  let eN (j : κ) : Γ(Proj.twistingSheaf 𝒜 (N : ℤ), U j) :=
    Proj.twistingSheaf.chartGenerator (N : ℤ) (f j) (hf j) (U j) le_rfl
  refine glue_twisted_section M (Proj.twistingSheaf 𝒜 (N : ℤ)) U hcov hN_eq
    (fun j k ↦ m (j, k))
    (fun j k ↦ (Finset.le_sup (f := m) (Finset.mem_univ (j, k))).trans hr_ge)
    i t s' hs'_i g (coordSection_self (hf i)) eN (fun j k ↦ ?_) (fun j k ↦ ?_)
    (fun j k ↦ hm (j, k))
  · have hjk_le_kj : U j ⊓ U k ≤ U k ⊓ U j := le_inf inf_le_right inf_le_left
    have hswap := congrArg
      ((Proj.twistingSheaf 𝒜 (N : ℤ)).presheaf.map (homOfLE hjk_le_kj).op)
      (res_chartGenerator_eq_smul_chartGenerator (hf k) (hf j) N)
    simpa only [Scheme.Modules.map_smul, map_pow, ← Functor.map_comp_apply,
      ← op_comp, homOfLE_comp] using hswap
  · have hjk_le_kj : U j ⊓ U k ≤ U k ⊓ U j := le_inf inf_le_right inf_le_left
    have := congrArg ((Proj 𝒜).presheaf.map (homOfLE hjk_le_kj).op)
      (coordSection_mul_res (hf k) (hf j) (hf i))
    simpa only [map_mul, ← Functor.map_comp_apply, ← op_comp, homOfLE_comp] using this

/-- Abstract lax-monoidal contraction evaluation for any lax-monoidal functor into `ModuleCat R`.
Isolating this from `Proj 𝒜` avoids unfolding scheme definitions during monoidal rewrites. -/
private lemma eval_dual_contraction_laxMonoidal {C : Type*} [Category C] [MonoidalCategory C]
    {A : Type u} [CommRing A] (F : C ⥤ ModuleCat.{u} A) [F.LaxMonoidal]
    {M P Q : C} (Thom : 𝟙_ C ⟶ M ⊗ P) (ψ : P ⊗ Q ⟶ 𝟙_ C)
    (t : F.obj M) (ePos : F.obj P) (eNeg : F.obj Q) (v : A)
    (h1 : (Functor.LaxMonoidal.ε F ≫ F.map Thom) (1 : 𝟙_ (ModuleCat.{u} A)) =
      Functor.LaxMonoidal.μ F M P (t ⊗ₜ[A] ePos))
    (hv : F.map ψ (Functor.LaxMonoidal.μ F P Q ((v • ePos) ⊗ₜ[A] eNeg)) =
      Functor.LaxMonoidal.ε F (1 : 𝟙_ (ModuleCat.{u} A))) :
    F.map ((λ_ Q).inv ≫ (Thom ⊗ₘ 𝟙 Q) ≫ (α_ M P Q).hom ≫ (M ◁ ψ) ≫ (ρ_ M).hom)
      (v • eNeg) = t := by
  let oneA : 𝟙_ (ModuleCat.{u} A) := (1 : A)
  have hstep1 : F.map ((λ_ Q).inv ≫ (Thom ⊗ₘ 𝟙 Q)) (v • eNeg) =
      Functor.LaxMonoidal.μ F (M ⊗ P) Q
        ((Functor.LaxMonoidal.μ F M P (t ⊗ₜ[A] ePos)) ⊗ₜ[A] (v • eNeg)) := by
    have hlinv : F.map (λ_ Q).inv =
        (λ_ (F.obj Q)).inv ≫ (Functor.LaxMonoidal.ε F ▷ F.obj Q) ≫
          Functor.LaxMonoidal.μ F (𝟙_ C) Q := by
      rw [← cancel_mono (F.map (λ_ Q).hom), ← F.map_comp, Iso.inv_hom_id, F.map_id,
        Category.assoc, Category.assoc,
        ← Functor.LaxMonoidal.left_unitality F Q, Iso.inv_hom_id]
    have hmor : F.map ((λ_ Q).inv ≫ (Thom ⊗ₘ 𝟙 Q)) =
        (λ_ (F.obj Q)).inv ≫
          ((Functor.LaxMonoidal.ε F ≫ F.map Thom) ⊗ₘ 𝟙 (F.obj Q)) ≫
          Functor.LaxMonoidal.μ F (M ⊗ P) Q := by
      rw [F.map_comp, hlinv, Category.assoc, Category.assoc, ← Functor.LaxMonoidal.μ_natural,
        F.map_id, ← MonoidalCategory.tensorHom_id,
        MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.comp_id]
    have happ := ConcreteCategory.congr_hom hmor (v • eNeg)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply, h1] at happ
    exact happ
  have hstep2 : F.map (α_ M P Q).hom
      (Functor.LaxMonoidal.μ F (M ⊗ P) Q
        ((Functor.LaxMonoidal.μ F M P (t ⊗ₜ[A] ePos)) ⊗ₜ[A] (v • eNeg))) =
      Functor.LaxMonoidal.μ F M (P ⊗ Q)
        (t ⊗ₜ[A] (Functor.LaxMonoidal.μ F P Q (ePos ⊗ₜ[A] (v • eNeg)))) := by
    have hassoc := ConcreteCategory.congr_hom (Functor.LaxMonoidal.associativity F M P Q)
      ((t ⊗ₜ[A] ePos) ⊗ₜ[A] (v • eNeg))
    simp only [ModuleCat.comp_apply] at hassoc
    exact hassoc
  have hstep3 : F.map (M ◁ ψ)
      (Functor.LaxMonoidal.μ F M (P ⊗ Q)
        (t ⊗ₜ[A] (Functor.LaxMonoidal.μ F P Q (ePos ⊗ₜ[A] (v • eNeg))))) =
      Functor.LaxMonoidal.μ F M (𝟙_ C) (t ⊗ₜ[A] Functor.LaxMonoidal.ε F oneA) := by
    have hnat := ConcreteCategory.congr_hom (Functor.LaxMonoidal.μ_natural F (𝟙 M) ψ)
      (t ⊗ₜ[A] (Functor.LaxMonoidal.μ F P Q (ePos ⊗ₜ[A] (v • eNeg))))
    rw [MonoidalCategory.id_tensorHom, F.map_id, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.id_apply] at hnat
    refine hnat.symm.trans (congrArg (Functor.LaxMonoidal.μ F M (𝟙_ C)) ?_)
    congr 1
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    exact hv
  have hstep4 : F.map (ρ_ M).hom
      (Functor.LaxMonoidal.μ F M (𝟙_ C) (t ⊗ₜ[A] Functor.LaxMonoidal.ε F oneA)) = t := by
    have hru := ConcreteCategory.congr_hom (Functor.LaxMonoidal.right_unitality F M)
      (t ⊗ₜ[A] oneA)
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.whiskerLeft_apply,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply] at hru
    exact hru.symm.trans (one_smul A t)
  simp only [← Category.assoc, F.map_comp, ModuleCat.comp_apply]
  rw [show (F.map (Thom ⊗ₘ 𝟙 Q)) ((F.map (λ_ Q).inv) (v • eNeg)) =
      F.map ((λ_ Q).inv ≫ (Thom ⊗ₘ 𝟙 Q)) (v • eNeg) by
        rw [F.map_comp, ModuleCat.comp_apply]]
  rw [hstep1, hstep2, hstep3, hstep4]

private lemma hom_of_globalSection_and_contraction {X : Scheme.{u}}
    (M ON OmN : X.Modules) (ψ : ON ⊗ OmN ⟶ 𝟙_ X.Modules)
    (Ui : X.Opens) (t : Γ(M, Ui)) (ePos : Γ(ON, Ui)) (eNeg : Γ(OmN, Ui))
    (T : Γ(M ⊗ ON, ⊤))
    (hT : (M ⊗ ON).presheaf.map Ui.leTop.op T =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor Ui) M ON
        (TensorProduct.tmul _ t ePos))
    (v : Γ(X, Ui))
    (hv : (Scheme.Modules.sectionsFunctor Ui).map ψ
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor Ui) ON OmN
          ((v • ePos) ⊗ₜ[Γ(X, Ui)] eNeg)) =
      Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor Ui)
        (1 : 𝟙_ (ModuleCat.{u} Γ(X, Ui)))) :
    ∃ (φ : OmN ⟶ M) (s : Γ(OmN, Ui)), φ.app Ui s = t := by
  let Thom : 𝟙_ X.Modules ⟶ M ⊗ ON :=
    (eqToIso (TauCeti.SheafOfModules.tensorUnit_eq X.sheaf)).hom ≫
      (M ⊗ ON).unitHomEquivTop.symm T
  let φ : OmN ⟶ M :=
    (λ_ OmN).inv ≫ (Thom ⊗ₘ 𝟙 OmN) ≫ (α_ M ON OmN).hom ≫
      (M ◁ ψ) ≫ (ρ_ M).hom
  let F := Scheme.Modules.sectionsFunctor Ui
  let oneUi : 𝟙_ (ModuleCat.{u} Γ(X, Ui)) := (1 : Γ(X, Ui))
  refine ⟨φ, v • eNeg, eval_dual_contraction_laxMonoidal F Thom ψ t ePos eNeg v ?_ hv⟩
  rw [ModuleCat.comp_apply]
  have hε : Functor.LaxMonoidal.ε F oneUi =
      ((1 : Γ(X, Ui)) : F.obj (𝟙_ X.Modules)) := by
    rw [Scheme.Modules.sectionsFunctor_ε]; rfl
  rw [hε]
  change ((M ⊗ ON).unitHomEquivTop.symm T).val.app (op Ui) (1 : Γ(X, Ui)) = _
  rw [Scheme.Modules.unitHomEquivTop_symm_val_app, one_smul]
  exact hT

/-- Turning a global section `T ∈ Γ(M ⊗ 𝒪(N), ⊤)` extending `t ⊗ x_i^N` on `D₊(x_i)` into
a morphism `φ : 𝒪(-N) ⟶ M` whose sections over `D₊(x_i)` hit `t`. -/
private lemma exists_hom_twistingSheaf_hit_section {κ : Type*}
    (b : Module.Basis κ R M₀) (M : (Proj 𝒜).Modules)
    (i : κ) (t : Γ(M, Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M₀ (b i))))
    (N : ℕ) (T : Γ(M ⊗ Proj.twistingSheaf 𝒜 (N : ℤ), ⊤))
    (hT : (M ⊗ Proj.twistingSheaf 𝒜 (N : ℤ)).presheaf.map
        (Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M₀ (b i))).leTop.op T =
        Functor.LaxMonoidal.μ
          (Scheme.Modules.sectionsFunctor
            (Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M₀ (b i))))
          M (Proj.twistingSheaf 𝒜 (N : ℤ))
          (TensorProduct.tmul _ t
            (Proj.twistingSheaf.chartGenerator (N : ℤ)
              (_root_.SymmetricAlgebra.ι R M₀ (b i))
              (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M₀ (b i))
              (Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M₀ (b i))) le_rfl))) :
    ∃ (φ : Proj.twistingSheaf 𝒜 (-(N : ℤ)) ⟶ M)
      (s : Γ(Proj.twistingSheaf 𝒜 (-(N : ℤ)),
        Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M₀ (b i)))),
      φ.app (Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M₀ (b i))) s = t := by
  have hcov : ⨆ x : M₀, Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M₀ x) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M₀ id (by simp)
  have hf_all : ∀ x : M₀, _root_.SymmetricAlgebra.ι R M₀ x ∈ 𝒜 1 :=
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M₀
  let ON : (Proj 𝒜).Modules := Proj.twistingSheaf 𝒜 (N : ℤ)
  let OmN : (Proj 𝒜).Modules := Proj.twistingSheaf 𝒜 (-(N : ℤ))
  let ψ : ON ⊗ OmN ≅ 𝟙_ (Proj 𝒜).Modules :=
    Proj.twistingSheafMonoidalIso (_root_.SymmetricAlgebra.ι R M₀) hf_all hcov
        (N : ℤ) (-(N : ℤ)) ≪≫
      eqToIso (congrArg (Proj.twistingSheaf 𝒜) (add_neg_cancel (N : ℤ))) ≪≫
      (Proj.unitIsoTwistingSheafZero 𝒜).symm ≪≫
      (eqToIso (TauCeti.SheafOfModules.tensorUnit_eq (Proj 𝒜).sheaf)).symm
  let fi : _root_.SymmetricAlgebra R M₀ := _root_.SymmetricAlgebra.ι R M₀ (b i)
  have hfi : fi ∈ 𝒜 1 := hf_all (b i)
  let Ui : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 fi
  let F := Scheme.Modules.sectionsFunctor Ui
  let ePos : F.obj ON := Proj.twistingSheaf.chartGenerator (N : ℤ) fi hfi Ui le_rfl
  let eNeg : F.obj OmN := Proj.twistingSheaf.chartGenerator (-(N : ℤ)) fi hfi Ui le_rfl
  -- Show that `ψ` maps `μ(ePos ⊗ₜ eNeg)` to a unit of `Γ(Proj 𝒜, Ui)`.
  have hinv_ON : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj 𝒜) ON :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top (_root_.SymmetricAlgebra.ι R M₀) hf_all hcov _
  have hinv_OmN : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj 𝒜) OmN :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top (_root_.SymmetricAlgebra.ι R M₀) hf_all hcov _
  have _ : ON.IsQuasicoherent :=
    let _ : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf) ON := hinv_ON
    inferInstance
  let _ : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf) OmN := hinv_OmN
  have hbij_μ : Function.Bijective (fun m : Γ(ON, Ui) ↦
      Functor.LaxMonoidal.μ F ON OmN (TensorProduct.tmul Γ(Proj 𝒜, Ui) m eNeg)) :=
    bijective_sectionsFunctor_μ_of_nonvanishingLocus_eq ON OmN eNeg
      (Proj.twistingSheaf.nonvanishingLocus_chartGenerator (-(N : ℤ)) hfi Ui le_rfl)
  let eChart := Proj.twistingSheaf.chartSectionsLinearEquiv (N : ℤ) fi hfi Ui le_rfl
  have hbij_ψ : Function.Bijective (F.map ψ.hom) :=
    (ConcreteCategory.isIso_iff_bijective (F.map ψ.hom)).mp inferInstance
  have hsurj : Function.Surjective (fun r : Γ(Proj 𝒜, Ui) ↦
      F.map ψ.hom
        (Functor.LaxMonoidal.μ F ON OmN
          (TensorProduct.tmul Γ(Proj 𝒜, Ui) (eChart r) eNeg))) :=
    (hbij_ψ.comp (hbij_μ.comp eChart.bijective)).2
  let oneUi : 𝟙_ (ModuleCat.{u} Γ(Proj 𝒜, Ui)) := (1 : Γ(Proj 𝒜, Ui))
  obtain ⟨v, hv⟩ := hsurj (Functor.LaxMonoidal.ε F oneUi)
  have hv' : F.map ψ.hom (Functor.LaxMonoidal.μ F ON OmN ((v • ePos) ⊗ₜ[Γ(Proj 𝒜, Ui)] eNeg)) =
      Functor.LaxMonoidal.ε F oneUi := by
    dsimp only at hv
    rwa [Proj.twistingSheaf.chartSectionsLinearEquiv_apply] at hv
  exact hom_of_globalSection_and_contraction M ON OmN ψ.hom Ui t ePos eNeg T hT v hv'

/-- **Serre's Theorem A on projective space `ℙ^n_R`**: every finite-type quasi-coherent sheaf `M`
on `Proj (Sym_R M₀)` (where `M₀` has a finite basis `b : Module.Basis κ R M₀`) is a quotient
of a finite direct sum `⨁_{j : Fin m} 𝒪(-N)` of copies of a single negative twisting sheaf. -/
theorem exists_epi_biproduct_twistingSheaf {κ : Type*} [Finite κ]
    [HasFiniteBiproducts (Proj 𝒜).Modules]
    (b : Module.Basis κ R M₀) (M : (Proj 𝒜).Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ (N : ℕ) (m : ℕ)
      (φ : (⨁ fun _ : Fin m ↦ Proj.twistingSheaf 𝒜 (-(N : ℤ))) ⟶ M),
      Epi φ := by
  classical
  let _ := Fintype.ofFinite κ
  let f : κ → _root_.SymmetricAlgebra R M₀ := fun j ↦ _root_.SymmetricAlgebra.ι R M₀ (b j)
  have hf : ∀ j, f j ∈ 𝒜 1 := fun j ↦
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M₀ (b j)
  let U : κ → (Proj 𝒜).Opens := fun j ↦ Proj.basicOpen 𝒜 (f j)
  have hU : ∀ j, IsAffineOpen (U j) := fun j ↦
    Proj.isAffineOpen_basicOpen 𝒜 (f j) (hf j) Nat.one_pos
  have hcov : ⨆ j, U j = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M₀ b b.span_eq
  -- On each affine chart `U i`, pick a finite generating set `S i` of `Γ(M, U i)`.
  have hfin : ∀ i : κ,
      ∃ S : Finset Γ(M, U i), Submodule.span Γ(Proj 𝒜, U i) (S : Set Γ(M, U i)) = ⊤ := by
    intro i
    have _ : Module.Finite Γ(Proj 𝒜, U i) Γ(M, U i) :=
      Scheme.Modules.finite_sections_of_isAffineOpen M (U i) (hU i)
    exact Module.Finite.fg_top
  choose S hS using hfin
  -- Index all generators by a single `Fin m`.
  let J := Σ i : κ, S i
  let m : ℕ := Fintype.card J
  let eJ : Fin m ≃ J := (Fintype.equivFin J).symm
  -- Find a uniform twist `N` extending every generator across all charts.
  choose N₀ hN₀ using fun j : Fin m ↦
    exists_globalSection_extend_basicOpen b M (eJ j).1 (eJ j).2.1
  let N : ℕ := Finset.univ.sup N₀
  have hhit : ∀ j : Fin m,
      ∃ (φj : Proj.twistingSheaf 𝒜 (-(N : ℤ)) ⟶ M)
        (sj : Γ(Proj.twistingSheaf 𝒜 (-(N : ℤ)), U (eJ j).1)),
        φj.app (U (eJ j).1) sj = (eJ j).2.1 := by
    intro j
    obtain ⟨T, hT⟩ := hN₀ j N (Finset.le_sup (f := N₀) (Finset.mem_univ j))
    exact exists_hom_twistingSheaf_hit_section b M (eJ j).1 (eJ j).2.1 N T hT
  choose φj sj hsj using hhit
  let Fseq : Fin m → (Proj 𝒜).Modules := fun _ ↦ Proj.twistingSheaf 𝒜 (-(N : ℤ))
  let B : (Proj 𝒜).Modules := ⨁ Fseq
  let φ : B ⟶ M := biproduct.desc φj
  have hcov_all : ⨆ x : M₀, Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M₀ x) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M₀ id (by simp)
  have hqc_OmN : (Proj.twistingSheaf 𝒜 (-(N : ℤ))).IsQuasicoherent :=
    let _ : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf)
      (Proj.twistingSheaf 𝒜 (-(N : ℤ))) :=
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top (_root_.SymmetricAlgebra.ι R M₀)
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M₀) hcov_all _
    inferInstance
  have hqc_B : B.IsQuasicoherent :=
    (_root_.SheafOfModules.isQuasicoherent (Proj 𝒜).ringCatSheaf).prop_of_isColimit
      (biproduct.isColimit Fseq) (fun _ ↦ hqc_OmN)
  refine ⟨N, m, φ, epi_of_surjective_app φ hU hcov fun i ↦ ?_⟩
  let φUi : Γ(B, U i) →ₗ[Γ(Proj 𝒜, U i)] Γ(M, U i) :=
    { toFun := φ.app (U i), map_add' := map_add _, map_smul' := φ.app_smul }
  change Function.Surjective φUi
  rw [← LinearMap.range_eq_top, ← top_le_iff, ← hS i, Submodule.span_le]
  intro t ht
  let j : Fin m := eJ.symm ⟨i, ⟨t, ht⟩⟩
  have hj : eJ j = ⟨i, ⟨t, ht⟩⟩ := eJ.apply_symm_apply _
  have hcomp : biproduct.ι Fseq j ≫ φ = φj j := biproduct.ι_desc _ _
  have hcomp_app := ConcreteCategory.congr_hom (congrArg (fun ψ ↦ ψ.val.app (op (U i))) hcomp)
  have hhit_t : ∃ s : Γ(Proj.twistingSheaf 𝒜 (-(N : ℤ)), U i), (φj j).app (U i) s = t := by
    have h : ∀ (p : J) (s₀ : Γ(Proj.twistingSheaf 𝒜 (-(N : ℤ)), U p.1)),
        (φj j).app (U p.1) s₀ = p.2.1 → p = ⟨i, ⟨t, ht⟩⟩ →
        ∃ s : Γ(Proj.twistingSheaf 𝒜 (-(N : ℤ)), U i), (φj j).app (U i) s = t := by
      rintro _ s₀ hs₀ rfl
      exact ⟨s₀, hs₀⟩
    exact h (eJ j) (sj j) (hsj j) hj
  obtain ⟨s, hs⟩ := hhit_t
  refine ⟨(biproduct.ι Fseq j).app (U i) s, ?_⟩
  change φ.app (U i) ((biproduct.ι Fseq j).app (U i) s) = t
  exact (hcomp_app s).trans hs

end SerreTheoremA

/-! ### 3. Projective Cohomological Finiteness and Serre Vanishing on `ℙ^n_R` -/

section ProjectiveCohomology

variable {R M₀ : Type u} [CommRing R] [IsNoetherianRing R] [AddCommMonoid M₀] [Module R M₀]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M₀

private lemma moduleFinite_of_exact_noetherian {A C D : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (g : A →ₗ[R] C) (δ : C →ₗ[R] D) (hex : Function.Exact g δ)
    [Module.Finite R A] [Module.Finite R D] : Module.Finite R C := by
  have hker : LinearMap.ker δ = LinearMap.range g := by
    ext x
    exact hex x
  have hfin_ker : Module.Finite R (LinearMap.ker δ) := by
    rw [hker]
    exact Module.Finite.range g
  have hfin_ran : Module.Finite R (LinearMap.range δ) := by
    have _ : _root_.IsNoetherian R D := isNoetherian_of_isNoetherianRing_of_finite R D
    exact Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range δ))
  have hfin_quot : Module.Finite R (C ⧸ LinearMap.ker δ) :=
    Module.Finite.equiv δ.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker δ)

private lemma isCoherent_twistingSheaf_proj {κ : Type*} [Finite κ]
    (b : Module.Basis κ R M₀) (n : ℤ) :
    (Proj.twistingSheaf 𝒜 n).IsCoherent := by
  have _ : Module.Finite R M₀ := Module.Finite.of_basis b
  have hcov : ⨆ x : M₀, Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M₀ x) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M₀ id (by simp)
  have hinv : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf)
      (Proj.twistingSheaf 𝒜 n) :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top (_root_.SymmetricAlgebra.ι R M₀)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M₀) hcov n
  have _ : (Proj.twistingSheaf 𝒜 n).IsQuasicoherent := inferInstance
  have _ : (Proj.twistingSheaf 𝒜 n).IsFiniteType :=
    isFiniteType_invertibleObj ⟨Proj.twistingSheaf 𝒜 n, hinv⟩
  exact (Scheme.Modules.isCoherent_iff_isQuasicoherent_and_isFiniteType _).mpr
    ⟨inferInstance, inferInstance⟩

private lemma isCoherent_biproduct_twistingSheaf_proj {κ : Type*} [Finite κ]
    [HasFiniteBiproducts (Proj 𝒜).Modules]
    (b : Module.Basis κ R M₀) (m : ℕ) (n : ℤ) :
    (⨁ fun _ : Fin m ↦ Proj.twistingSheaf 𝒜 n).IsCoherent :=
  (Scheme.Modules.isCoherent (Proj 𝒜)).prop_of_isLimit
    (biproduct.isLimit (fun _ : Fin m ↦ Proj.twistingSheaf 𝒜 n))
    (fun _ ↦ isCoherent_twistingSheaf_proj b n)

private lemma shortExact_kernel_of_epi {X : Scheme.{u}} {A B : X.Modules} (φ : A ⟶ B) [Epi φ] :
    (ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)).ShortExact :=
  ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel φ)) inferInstance inferInstance

/-- **Cohomological finiteness on `ℙ^n_R`**: over a Noetherian ring `R`, for any finite basis
`b : Module.Basis κ R M₀` (`[Nontrivial κ]`) and any coherent `𝒪_P`-module `M` on
`P = Proj (Sym_R M₀)`, every cohomology module `H^q(P, M)` is finitely generated over `R`. -/
theorem moduleFinite_cohomology_proj {κ : Type*} [Finite κ] [Nontrivial κ]
    (b : Module.Basis κ R M₀) :
    ∀ (q : ℕ) (M : (Proj 𝒜).Modules) [M.IsCoherent], Module.Finite R (Cohomology M q) := by
  let _ := Fintype.ofFinite κ
  have _ : HasFiniteBiproducts (Proj 𝒜).Modules := Abelian.hasFiniteBiproducts
  have hstep : ∀ k : ℕ, ∀ (q : ℕ), Fintype.card κ ≤ q + k →
      ∀ (M : (Proj 𝒜).Modules) [M.IsCoherent], Module.Finite R (Cohomology M q) := by
    intro k
    induction k with
    | zero =>
      intro q hq M _
      have _ : Subsingleton (Cohomology M q) :=
        b.subsingleton_cohomology_proj_of_card_le M q (by omega)
      infer_instance
    | succ k ih =>
      intro q hq M _
      have _ : Module.Finite R M₀ := Module.Finite.of_basis b
      obtain ⟨N, m, φ, hφ⟩ := exists_epi_biproduct_twistingSheaf b M
      let B : (Proj 𝒜).Modules := ⨁ fun _ : Fin m ↦ Proj.twistingSheaf 𝒜 (-(N : ℤ))
      have _ : B.IsCoherent := isCoherent_biproduct_twistingSheaf_proj b m (-(N : ℤ))
      have _ : (kernel φ).IsCoherent := inferInstance
      have _ : Module.Finite R (Cohomology (kernel φ) (q + 1)) := ih (q + 1) (by omega) (kernel φ)
      have _ : Module.Finite R (Cohomology B q) := by
        have _ : Module.Finite R (Cohomology (Proj.twistingSheaf 𝒜 (-(N : ℤ))) q) :=
          b.finite_cohomology_twistingSheaf (-(N : ℤ)) q
        exact Module.Finite.equiv
          (Scheme.Modules.cohomologyBiproductLinearEquiv R
            (fun _ : Fin m ↦ Proj.twistingSheaf 𝒜 (-(N : ℤ))) q).symm
      let S := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)
      have hS : S.ShortExact := shortExact_kernel_of_epi φ
      exact moduleFinite_of_exact_noetherian
        (Scheme.Modules.cohomologyMapBaseLinear R (Proj 𝒜) φ q)
        (Scheme.Modules.cohomologyδBaseLinear R (Proj 𝒜) hS q (q + 1) rfl)
        (Scheme.Modules.exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R (Proj 𝒜) hS q)
  intro q M _
  exact hstep (Fintype.card κ) q (by omega) M

/-- **Serre vanishing on `ℙ^n_R` (under standard Lean axioms)**: over a Noetherian ring `R`, for
any finite basis
`b : Module.Basis κ R M₀` (`[Nontrivial κ]`) and any coherent `𝒪_P`-module `M` on
`P = Proj (Sym_R M₀)`, there exists `m₀ : ℤ` such that `H^q(P, M ⊗ 𝒪(m)) = 0` for all
`m ≥ m₀` and all `q > 0`. -/
theorem exists_forall_ge_subsingleton_cohomology_proj {κ : Type*} [Finite κ] [Nontrivial κ]
    (b : Module.Basis κ R M₀) (M : (Proj 𝒜).Modules) [M.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m ≥ m₀, ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology (M ⊗ Proj.twistingSheaf 𝒜 m) q) := by
  let _ := Fintype.ofFinite κ
  have _ : HasFiniteBiproducts (Proj 𝒜).Modules := Abelian.hasFiniteBiproducts
  have hcov : ⨆ x : M₀, Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M₀ x) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M₀ id (by simp)
  have hf_all : ∀ x : M₀, _root_.SymmetricAlgebra.ι R M₀ x ∈ 𝒜 1 :=
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M₀
  have hsingle : ∀ k : ℕ, ∀ (q : ℕ), 0 < q → Fintype.card κ ≤ q + k →
      ∀ (F : (Proj 𝒜).Modules) [F.IsCoherent],
        ∃ m₀ : ℤ, ∀ m ≥ m₀,
          Subsingleton (Cohomology (F ⊗ Proj.twistingSheaf 𝒜 m) q) := by
    intro k
    induction k with
    | zero =>
      intro q _ hq F _
      refine ⟨0, fun m _ ↦ ?_⟩
      have _ : (Proj.twistingSheaf 𝒜 m).IsQuasicoherent :=
        let _ : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf)
          (Proj.twistingSheaf 𝒜 m) :=
          Proj.isInvertible_twistingSheaf_of_iSup_eq_top
            (_root_.SymmetricAlgebra.ι R M₀) hf_all hcov m
        inferInstance
      exact b.subsingleton_cohomology_proj_of_card_le (F ⊗ Proj.twistingSheaf 𝒜 m) q (by omega)
    | succ k ih =>
      intro q hq hqk F _
      have _ : Module.Finite R M₀ := Module.Finite.of_basis b
      obtain ⟨N, m', φ, hφ⟩ := exists_epi_biproduct_twistingSheaf b F
      let Fseq : Fin m' → (Proj 𝒜).Modules := fun _ ↦ Proj.twistingSheaf 𝒜 (-(N : ℤ))
      let B : (Proj 𝒜).Modules := ⨁ Fseq
      have _ : B.IsCoherent := isCoherent_biproduct_twistingSheaf_proj b m' (-(N : ℤ))
      have _ : (kernel φ).IsCoherent := inferInstance
      obtain ⟨m₁, hm₁⟩ := ih (q + 1) (Nat.succ_pos q) (by omega) (kernel φ)
      refine ⟨max m₁ ((N : ℤ) - (Fintype.card κ : ℤ) + 1), fun m hm ↦ ?_⟩
      have hm_ge₁ : m₁ ≤ m := (le_max_left _ _).trans hm
      have hm_ge₂ : -(Fintype.card κ : ℤ) < -(N : ℤ) + m := by
        have := (le_max_right m₁ ((N : ℤ) - (Fintype.card κ : ℤ) + 1)).trans hm
        omega
      let S := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)
      have hS : S.ShortExact := shortExact_kernel_of_epi φ
      have hinv_m : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf)
          (Proj.twistingSheaf 𝒜 m) :=
        Proj.isInvertible_twistingSheaf_of_iSup_eq_top
          (_root_.SymmetricAlgebra.ι R M₀) hf_all hcov m
      let L : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 m, hinv_m⟩
      have _ : (Proj.twistingSheaf 𝒜 m).IsLocallyFree := isLocallyFree_invertibleObj L
      have _ : (Proj.twistingSheaf 𝒜 m).IsFiniteType := isFiniteType_invertibleObj L
      have hSm : (S.map (tensorRight (Proj.twistingSheaf 𝒜 m))).ShortExact :=
        Scheme.Modules.shortExact_map_tensorRight (Proj.twistingSheaf 𝒜 m) hS
      have hB_sub : Subsingleton (Cohomology (B ⊗ Proj.twistingSheaf 𝒜 m) q) := by
        -- `tensorRight L.obj` is right adjoint, hence preserves finite products = biproducts.
        let adj := tensorRightInvertibleAdjunction L
        have _ : PreservesLimitsOfSize.{0, 0} (tensorRight (Proj.twistingSheaf 𝒜 m)) :=
          adj.rightAdjoint_preservesLimits
        let Gseq : Fin m' → (Proj 𝒜).Modules := fun _ ↦ Proj.twistingSheaf 𝒜 (-(N : ℤ) + m)
        let α : Discrete.functor Fseq ⋙ tensorRight (Proj.twistingSheaf 𝒜 m) ≅
            Discrete.functor Gseq :=
          Discrete.natIso fun _ ↦
            Proj.twistingSheafMonoidalIso
              (_root_.SymmetricAlgebra.ι R M₀) hf_all hcov (-(N : ℤ)) m
        let hc1 := isLimitOfPreserves (tensorRight (Proj.twistingSheaf 𝒜 m))
          (biproduct.isLimit Fseq)
        let hc2 := (IsLimit.postcomposeInvEquiv α _).symm (biproduct.isLimit Gseq)
        let eB : B ⊗ Proj.twistingSheaf 𝒜 m ≅ ⨁ Gseq :=
          hc1.conePointUniqueUpToIso hc2
        let eCoh := ((cohomologyFunctor (Proj 𝒜) q).mapIso eB).addCommGroupIsoToAddEquiv
        let eBip := Scheme.Modules.cohomologyBiproductLinearEquiv R Gseq q
        refine eCoh.toEquiv.subsingleton_congr.mpr (eBip.toEquiv.subsingleton_congr.mpr ?_)
        have _ : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (-(N : ℤ) + m)) q) :=
          b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt hm_ge₂ hq
        infer_instance
      exact subsingleton_cohomology_X₃ hSm q (q + 1) rfl hB_sub (hm₁ m hm_ge₁)
  -- Combine finitely many thresholds for `1 ≤ q < Fintype.card κ`.
  have hq_all : ∀ q : Fin (Fintype.card κ),
      ∃ m₀ : ℤ, 0 < q.val → ∀ m ≥ m₀,
        Subsingleton (Cohomology (M ⊗ Proj.twistingSheaf 𝒜 m) q.val) := by
    intro q
    by_cases hq : 0 < q.val
    · obtain ⟨m₀, hm₀⟩ := hsingle (Fintype.card κ) q.val hq (by omega) M
      exact ⟨m₀, fun _ ↦ hm₀⟩
    · exact ⟨0, fun h ↦ (hq h).elim⟩
  choose m₀ hm₀ using hq_all
  refine ⟨Finset.univ.sup' ⟨⟨0, Fintype.card_pos⟩, Finset.mem_univ _⟩ m₀,
    fun m hm q hq ↦ ?_⟩
  by_cases hq_lt : q < Fintype.card κ
  · have hm_ge : m₀ ⟨q, hq_lt⟩ ≤ m :=
      (Finset.le_sup' m₀ (Finset.mem_univ (⟨q, hq_lt⟩ : Fin (Fintype.card κ)))).trans hm
    exact hm₀ ⟨q, hq_lt⟩ hq m hm_ge
  · have _ : (Proj.twistingSheaf 𝒜 m).IsQuasicoherent :=
      let _ : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf)
        (Proj.twistingSheaf 𝒜 m) :=
        Proj.isInvertible_twistingSheaf_of_iSup_eq_top
          (_root_.SymmetricAlgebra.ι R M₀) hf_all hcov m
      inferInstance
    exact b.subsingleton_cohomology_proj_of_card_le (M ⊗ Proj.twistingSheaf 𝒜 m) q (by omega)

end ProjectiveCohomology

/-! ### 4. Closed-Immersion Transfer for Finiteness and Serre Vanishing -/

section ClosedImmersionTransfer

variable {R M₀ : Type u} [CommRing R] [IsNoetherianRing R] [AddCommMonoid M₀] [Module R M₀]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M₀

/-- **Projective cohomological finiteness along closed immersions**: over a Noetherian ring `R`,
for any closed immersion `i : X ⟶ Proj (Sym_R M₀)` over `Spec R` (with `[Finite κ] [Nontrivial κ]`
basis `b : Module.Basis κ R M₀`) and any coherent `𝒪_X`-module `F`, every cohomology module
`H^q(X, F)` is finitely generated over `R`. -/
theorem moduleFinite_cohomology_of_isClosedImmersion_proj {κ : Type*} [Finite κ] [Nontrivial κ]
    (b : Module.Basis κ R M₀) {X : Scheme.{u}} [X.Over (Spec (.of R))]
    (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] [i.IsOver (Spec (.of R))]
    (F : X.Modules) [F.IsCoherent] (q : ℕ) :
    Module.Finite R (Cohomology F q) := by
  have _ : Module.Finite R M₀ := Module.Finite.of_basis b
  have _ : ((Scheme.Modules.pushforward i).obj F).IsCoherent := inferInstance
  exact (i.moduleFinite_cohomology_pushforward_iff R F q).mp
    (moduleFinite_cohomology_proj b q ((Scheme.Modules.pushforward i).obj F))

/-- **Projective Serre vanishing for a line bundle with a power isomorphic to `i^* 𝒪(1)`**:
over a Noetherian ring `R`, given a closed immersion `i : X ⟶ Proj (Sym_R M₀)` over `Spec R`, a
coherent `𝒪_X`-module `F`, and an invertible sheaf `A` on `X` satisfying `A^{⊗ M} ≅ i^* 𝒪(1)`
for some `M > 0`, there exists `n₀ : ℕ` such that `H^q(X, F ⊗ A^{⊗ n}) = 0` for all `n ≥ n₀`
and all `q > 0`. -/
theorem exists_forall_ge_subsingleton_cohomology_of_pow_iso_pullback
    {κ : Type*} [Finite κ] [Nontrivial κ]
    (b : Module.Basis κ R M₀) {X : Scheme.{u}} [X.Over (Spec (.of R))]
    (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] [i.IsOver (Spec (.of R))]
    (F : X.Modules) [F.IsCoherent] (A : InvertibleSheaf X)
    {M : ℕ} (hM : 0 < M)
    (eA : (A.npow M).obj ≅ (Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 1)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology (F ⊗ (A.npow n).obj) q) := by
  have _ : Module.Finite R M₀ := Module.Finite.of_basis b
  have hcov : ⨆ x : M₀, Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M₀ x) = ⊤ :=
    TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M₀ id (by simp)
  have hf_all : ∀ x : M₀, _root_.SymmetricAlgebra.ι R M₀ x ∈ 𝒜 1 :=
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M₀
  let O1 : InvertibleSheaf (Proj 𝒜) :=
    ⟨Proj.twistingSheaf 𝒜 1,
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (_root_.SymmetricAlgebra.ι R M₀) hf_all hcov 1⟩
  have hA_mk : LineBundleClass.mk A ^ M = LineBundleClass.pullback i (LineBundleClass.mk O1) := by
    rw [← InvertibleSheaf.mk_npow, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    exact ⟨eA ≪≫ (eqToIso (InvertibleSheaf.pullback_obj_obj i O1)).symm⟩
  -- For each remainder `r : Fin M`, apply projective Serre vanishing to `i_* (F ⊗ A^{⊗ r})`.
  have hrem : ∀ r : Fin M, ∃ m₀ : ℤ, ∀ m ≥ m₀, ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology (((Scheme.Modules.pushforward i).obj (F ⊗ (A.npow r.val).obj)) ⊗
        Proj.twistingSheaf 𝒜 m) q) := by
    intro r
    have _ : (A.npow r.val).obj.IsFinitePresentation :=
      isFinitePresentation_invertibleObj (A.npow r.val)
    have _ : (F ⊗ (A.npow r.val).obj).IsCoherent :=
      Scheme.Modules.isCoherent_tensorObj_of_left F (A.npow r.val).obj
    have _ : ((Scheme.Modules.pushforward i).obj (F ⊗ (A.npow r.val).obj)).IsCoherent :=
      inferInstance
    exact exists_forall_ge_subsingleton_cohomology_proj b
      ((Scheme.Modules.pushforward i).obj (F ⊗ (A.npow r.val).obj))
  choose m₀ hm₀ using hrem
  let a₀ : ℕ := Finset.univ.sup (fun r : Fin M ↦ (m₀ r).toNat)
  refine ⟨M * a₀, fun n hn q hq ↦ ?_⟩
  let a : ℕ := n / M
  let r : Fin M := ⟨n % M, Nat.mod_lt n hM⟩
  have hn_eq : n = r.val + M * a := by
    have := Nat.mod_add_div n M
    dsimp only [a, r]
    omega
  have ha_ge : m₀ r ≤ (a : ℤ) := by
    have ha_nat : (m₀ r).toNat ≤ a := by
      have h1 : (m₀ r).toNat ≤ a₀ :=
        Finset.le_sup (f := fun r : Fin M ↦ (m₀ r).toNat) (Finset.mem_univ r)
      have h2 : a₀ ≤ n / M := (Nat.le_div_iff_mul_le hM).mpr (by rwa [mul_comm])
      exact h1.trans h2
    omega
  let Oa : InvertibleSheaf (Proj 𝒜) :=
    ⟨Proj.twistingSheaf 𝒜 (a : ℤ),
      Proj.isInvertible_twistingSheaf_of_iSup_eq_top
        (_root_.SymmetricAlgebra.ι R M₀) hf_all hcov _⟩
  have hOa_mk : LineBundleClass.mk Oa = LineBundleClass.mk O1 ^ a := by
    have hz := Proj.lineBundleClass_twistingSheaf_eq_zpow
      (_root_.SymmetricAlgebra.ι R M₀) hf_all hcov (a : ℤ)
    simpa only [zpow_natCast] using hz
  have hAn_mk : LineBundleClass.mk (A.npow n) =
      LineBundleClass.mk (InvertibleSheaf.tensorProduct (A.npow r.val)
        ((InvertibleSheaf.pullback i).obj Oa)) := by
    rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.pullback_mk, InvertibleSheaf.mk_npow,
      InvertibleSheaf.mk_npow, hOa_mk, hn_eq, pow_add, pow_mul, hA_mk,
      ← LineBundleClass.pullbackHom_apply, ← LineBundleClass.pullbackHom_apply, map_pow]
  obtain ⟨eAn⟩ := LineBundleClass.mk_eq_mk_iff.mp hAn_mk
  let e1 : F ⊗ (A.npow n).obj ≅
      (F ⊗ (A.npow r.val).obj) ⊗ (Scheme.Modules.pullback i).obj Oa.obj :=
    whiskerLeftIso F (eAn ≪≫ InvertibleSheaf.tensorProductObjIso _ _ ≪≫
      whiskerLeftIso (A.npow r.val).obj (eqToIso (InvertibleSheaf.pullback_obj_obj i Oa))) ≪≫
      (α_ F (A.npow r.val).obj _).symm
  let e2 : (Scheme.Modules.pushforward i).obj (F ⊗ (A.npow n).obj) ≅
      (Scheme.Modules.pushforward i).obj (F ⊗ (A.npow r.val).obj) ⊗
        Proj.twistingSheaf 𝒜 (a : ℤ) :=
    (Scheme.Modules.pushforward i).mapIso e1 ≪≫
      (pushforwardTensorInvertibleIso i (F ⊗ (A.npow r.val).obj) Oa).symm
  let eCoh := ((cohomologyFunctor (Proj 𝒜) q).mapIso e2).addCommGroupIsoToAddEquiv
  let ePf := Scheme.Hom.cohomologyPushforwardBaseLinearEquiv i R (F ⊗ (A.npow n).obj) q
  have hsub_pf :
      Subsingleton (Cohomology ((Scheme.Modules.pushforward i).obj (F ⊗ (A.npow n).obj)) q) :=
    eCoh.toEquiv.subsingleton_congr.mpr (hm₀ r (a : ℤ) ha_ge q hq)
  exact ePf.toEquiv.subsingleton_congr.mp hsub_pf

end ClosedImmersionTransfer

end AlgebraicGeometry.NoriConnectivityLefschetz

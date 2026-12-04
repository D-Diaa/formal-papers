/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Sites.SmallFunctoriality
public import PaperLib.FieldTheory.GaloisCohomology.CohomologicalDimension
public import PaperLib.NumberTheory.Iwasawa.EtaleDim.FieldEtaleGalois
public import TauCeti.CategoryTheory.Sites.SheafCohomology.HigherDirectImage
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Leray.Edge

import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import PaperLib.RingTheory.Henselian.StrictHenselization.Transitivity
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
import TauCeti.FieldTheory.GaloisCohomology.EquivariantKummer
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.FieldTheory.GaloisCohomology.Kummer
import TauCeti.FieldTheory.GaloisCohomology.KummerCoeffProP
import TauCeti.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.RepresentationTheory.Homological.ContCohomology.ClosedSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ClosedSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.ContinuousMulEquiv
import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing
import TauCeti.RingTheory.StrictHenselization.Field
import TauCeti.RingTheory.StrictHenselization.ResidueField
import TauCeti.Topology.Algebra.Group.Profinite.ProP.DualRank
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Procyclic
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.Sylow.Existence
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.CohomologicalDimension
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.PadicInt

/-!
# Strict-Henselian Stalks of `j_*` and `R^q j_*` and Local Cohomological Dimension

Following M. Artin, A. Grothendieck, and J.-L. Verdier (*Théorie des topos et cohomologie étale des
schémas (SGA 4), Tome 2*, Lecture Notes in Math. 270, Springer, 1972, Exp. VII–VIII; *Tome 3*,
Lecture Notes in Math. 305, Springer, 1973, Exp. IX–X) and J. S. Milne (*Étale Cohomology*,
Princeton Univ. Press, 1980, Ch. II–III), this module establishes under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Locally DVR Rings and Strict-Henselian Domains**:
   introduces `IsLocallyDVR` (covering all Dedekind domains and bounded-ramification filtered
   colimits of Dedekind integer rings) and shows that every strict Henselization `R_P^{sh}` is an
   integral domain containing `R` (`isDomain_and_injective_shRing_atPrime`).
2. **Strict-Henselian Stalks of `j_*` and `R^q j_*`**:
   identifies `(j_* (galoisSheaf K Y))_Ω ≃+ Y^{H_Ω}` (`exists_genericPushGaloisStalkEquiv`) and
   establishes vanishing `(R^{m+1} j_* (galoisSheaf K Y))_Ω = 0` whenever
   `H^{m+1}_{cont}(H_Ω, Y) = 0` (`subsingleton_stalk_higherDirectImage_galoisSheaf`).
3. **Cohomological Dimension of Strictly Henselian DVRs**:
   establishes `cd_ℓ(Gal(L^s / L)) ≤ 1` for the fraction field `L` of any strictly Henselian
   discrete valuation ring `V` in which `ℓ` is invertible
   (`cohomologicalDimensionAt_strictHenselDVR_frac_le_one`).
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.EtaleDim.StrictHenselPush

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Scheme TauCeti TauCeti.StrictHenselization Limits
open scoped TensorProduct
open PaperLib.NumberTheory.Iwasawa.DedekindEtalePic
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite
open PaperLib.NumberTheory.Iwasawa.EtaleDim.FieldEtaleGalois
open PaperLib.StrictHenselization

universe u

private def localStabSubgroup {G : Type u} [Group G] (Y : TopRep.{u, 0, u} ℤ G)
    (y : Y.V) : Subgroup G where
  carrier := {σ | Y.ρ σ y = y}
  mul_mem' {σ τ} hσ hτ := by
    change Y.ρ (σ * τ) y = y
    have hm : Y.ρ (σ * τ) y = Y.ρ σ (Y.ρ τ y) := by rw [map_mul]; rfl
    rw [hm, hτ, hσ]
  one_mem' := by change Y.ρ 1 y = y; rw [map_one]; rfl
  inv_mem' {σ} hσ := by
    change Y.ρ σ⁻¹ y = y
    have hm : Y.ρ (σ⁻¹ * σ) y = Y.ρ σ⁻¹ (Y.ρ σ y) := by rw [map_mul]; rfl
    rw [inv_mul_cancel, map_one, hσ] at hm; exact hm.symm

/-! ### Section 1: Generic-Point Open Immersion and Pushforward Setup -/

section GenericPointSetup

variable (R K : Type u) [CommRing R] [CommRing K] [Algebra R K]

/-- The generic-point scheme morphism `j : Spec K ⟶ Spec R`. -/
@[expose] def genericPointHom : specScheme K ⟶ specScheme R := specHom (algebraMap R K)

/-- Small étale base change along `j : Spec K ⟶ Spec R`. -/
abbrev genericBaseChange : (specScheme R).Etale ⥤ (specScheme K).Etale :=
  (genericPointHom R K).smallEtaleBaseChange

/-- Direct image `j_* : EtSh K ⥤ EtSh R` on small étale abelian sheaves. -/
abbrev genericPushforward : EtSh K ⥤ EtSh R :=
  (genericPointHom R K).smallEtalePushforward AddCommGrpCat.{u}

/-- Inverse image `j^* : EtSh R ⥤ EtSh K` on small étale abelian sheaves. -/
abbrev genericPullback : EtSh R ⥤ EtSh K :=
  (genericPointHom R K).smallEtalePullback AddCommGrpCat.{u}

/-- The adjunction `j^* ⊣ j_*` on small étale abelian sheaves. -/
@[expose] def genericAdjunction : genericPullback R K ⊣ genericPushforward R K :=
  (genericPointHom R K).smallEtaleAdjunction AddCommGrpCat.{u}

/-- The `q`-th higher direct image functor `R^q j_* : EtSh K ⥤ EtSh R`. -/
abbrev genericHigherDirectImage (q : ℕ) : EtSh K ⥤ EtSh R :=
  (genericBaseChange R K).sheafHigherDirectImage AddCommGrpCat.{u}
    (specScheme R).smallEtaleTopology (specScheme K).smallEtaleTopology q

/-- Canonical identification `j^* ℤ_{Spec R} ≅ ℤ_{Spec K}`. -/
@[expose] def genericConstantComparison :
    (genericPullback R K).obj ((constantSheaf (specScheme R).smallEtaleTopology
      AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))) ≅
      (constantSheaf (specScheme K).smallEtaleTopology AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift.{u} ℤ)) :=
  have _ : (genericBaseChange R K).Final := final_of_representablyFlat _
  have _ : ((genericBaseChange R K).sheafPushforwardContinuous AddCommGrpCat.{u}
      (specScheme R).smallEtaleTopology (specScheme K).smallEtaleTopology).IsRightAdjoint :=
    (genericPointHom R K).instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  (genericBaseChange R K).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
    (specScheme R).smallEtaleTopology (specScheme K).smallEtaleTopology
    (AddCommGrpCat.of (ULift.{u} ℤ))

/-- Leray edge homomorphism `H^q(Spec R, j_* F) →+ H^q(Spec K, F)`. -/
@[expose] def genericLerayEdge (F : EtSh K) (q : ℕ) :
    Sheaf.H ((genericPushforward R K).obj F) q →+ Sheaf.H F q :=
  Sheaf.H.lerayEdge (genericAdjunction R K) (genericConstantComparison R K).inv F q

/-- When `R^k j_* F = 0` for `1 ≤ k ≤ q`, the Leray edge map `H^q(Spec R, j_* F) → H^q(Spec K, F)`
is bijective. -/
theorem genericLerayEdge_bijective_of_isZero (F : EtSh K) (q : ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ q → Limits.IsZero ((genericHigherDirectImage R K k).obj F)) :
    Function.Bijective (genericLerayEdge R K F q) :=
  have _ : (genericPushforward R K).Additive := Functor.additive_of_preserves_binary_products _
  Sheaf.H.lerayEdge_bijective_of_isZero_rightDerived (genericAdjunction R K)
    (genericConstantComparison R K).inv fun k hk ↦ h (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hk

/-- Identification of the underlying scheme of `(genericBaseChange R K).obj U` with the fiber
product `U ×_{Spec R} Spec K`. -/
abbrev genericBaseObjIso (U : (specScheme R).Etale) :
    ((genericBaseChange R K).obj U).left ≅ pullback U.hom (genericPointHom R K) :=
  Over.forget _ |>.mapIso ((genericPointHom R K).smallEtaleBaseChangeCompForgetIso.app U)

/-- First projection `U ×_{Spec R} Spec K ⟶ U`. -/
@[expose] def genericBaseChangeProj (U : (specScheme R).Etale) :
    ((genericBaseChange R K).obj U).left ⟶ U.left :=
  (genericBaseObjIso R K U).hom ≫ pullback.fst U.hom (genericPointHom R K)

/-- Commutativity of the base-change square for `genericBaseChangeProj`. -/
lemma genericBaseChangeProj_w (U : (specScheme R).Etale) :
    genericBaseChangeProj R K U ≫ U.hom =
      ((genericBaseChange R K).obj U).hom ≫ genericPointHom R K := by
  dsimp only [genericBaseChangeProj, genericBaseObjIso]
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ genericPointHom R K)
    (Over.w ((genericPointHom R K).smallEtaleBaseChangeCompForgetIso.hom.app U))

/-- Universal lift into `(genericBaseChange R K).obj U`. -/
@[expose] def genericBaseChangeLift {W : Scheme.{u}} {U : (specScheme R).Etale}
    (a : W ⟶ U.left) (b : W ⟶ specScheme K) (hab : a ≫ U.hom = b ≫ genericPointHom R K) :
    W ⟶ ((genericBaseChange R K).obj U).left :=
  pullback.lift a b hab ≫ (genericBaseObjIso R K U).inv

/-- First projection applied to `genericBaseChangeLift`. -/
@[simp] lemma genericBaseChangeLift_proj {W : Scheme.{u}} {U : (specScheme R).Etale}
    (a : W ⟶ U.left) (b : W ⟶ specScheme K) (hab : a ≫ U.hom = b ≫ genericPointHom R K) :
    genericBaseChangeLift R K a b hab ≫ genericBaseChangeProj R K U = a := by
  dsimp only [genericBaseChangeLift, genericBaseChangeProj]
  rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]

/-- Structure morphism applied to `genericBaseChangeLift`. -/
@[simp] lemma genericBaseChangeLift_hom {W : Scheme.{u}} {U : (specScheme R).Etale}
    (a : W ⟶ U.left) (b : W ⟶ specScheme K) (hab : a ≫ U.hom = b ≫ genericPointHom R K) :
    genericBaseChangeLift R K a b hab ≫ ((genericBaseChange R K).obj U).hom = b := by
  have hw : (genericBaseObjIso R K U).inv ≫ ((genericBaseChange R K).obj U).hom =
      pullback.snd U.hom (genericPointHom R K) :=
    Over.w ((genericPointHom R K).smallEtaleBaseChangeCompForgetIso.inv.app U)
  dsimp only [genericBaseChangeLift]; rw [Category.assoc, hw, pullback.lift_snd]

/-- Extensionality for morphisms into `((genericBaseChange R K).obj U).left`. -/
lemma genericBaseChange_hom_ext {W : Scheme.{u}} {U : (specScheme R).Etale}
    {f g : W ⟶ ((genericBaseChange R K).obj U).left}
    (h1 : f ≫ genericBaseChangeProj R K U = g ≫ genericBaseChangeProj R K U)
    (h2 : f ≫ ((genericBaseChange R K).obj U).hom = g ≫ ((genericBaseChange R K).obj U).hom) :
    f = g := by
  rw [← cancel_mono (genericBaseObjIso R K U).hom]; apply pullback.hom_ext
  · simpa only [Category.assoc, genericBaseChangeProj] using h1
  · have hw : (genericBaseObjIso R K U).hom ≫ pullback.snd U.hom (genericPointHom R K) =
        ((genericBaseChange R K).obj U).hom :=
      Over.w ((genericPointHom R K).smallEtaleBaseChangeCompForgetIso.hom.app U)
    simpa only [Category.assoc, hw] using h2

/-- Naturality of `genericBaseChangeProj` along étale morphisms `f : U ⟶ V`. -/
lemma genericBaseChange_map_proj {U V : (specScheme R).Etale} (f : U ⟶ V) :
    ((genericBaseChange R K).map f).left ≫ genericBaseChangeProj R K V =
      genericBaseChangeProj R K U ≫ f.left := by
  have hn : ((genericBaseChange R K).map f).left ≫ (genericBaseObjIso R K V).hom =
      (genericBaseObjIso R K U).hom ≫
        pullback.lift (pullback.fst _ _ ≫ f.left) (pullback.snd _ _)
          (by rw [Category.assoc, MorphismProperty.Over.w f, pullback.condition]) :=
    congrArg Over.Hom.left
      ((genericPointHom R K).smallEtaleBaseChangeCompForgetIso.hom.naturality f)
  dsimp only [genericBaseChangeProj]
  rw [← Category.assoc, hn, Category.assoc, pullback.lift_fst, Category.assoc]

/-- Global-section naturality of `genericBaseChangeProj`. -/
lemma genericBaseChangeProj_appTop_nat {U V : (specScheme R).Etale} (f : U ⟶ V)
    (x : Γ(V.left, ⊤)) :
    (genericBaseChangeProj R K U).appTop.hom (f.left.appTop.hom x) =
      ((genericBaseChange R K).map f).left.appTop.hom
        ((genericBaseChangeProj R K V).appTop.hom x) := by
  have h1 : (genericBaseChangeProj R K U ≫ f.left).appTop.hom x =
      (((genericBaseChange R K).map f).left ≫ genericBaseChangeProj R K V).appTop.hom x := by
    rw [genericBaseChange_map_proj]
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] using h1

/-- Canonical adjunction morphism `𝔾_{m, Spec R} ⟶ j_* 𝔾_{m, Spec K}`. -/
@[expose] def gmToGenericPushGm :
    gmEtaleSheaf (specScheme R) ⟶ (genericPushforward R K).obj (gmEtaleSheaf (specScheme K)) :=
  ObjectProperty.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom
        (Units.map (genericBaseChangeProj R K U.unop).appTop.hom.toMonoidHom).toAdditive
      naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun u ↦
        Additive.toMul.injective (Units.ext
          (genericBaseChangeProj_appTop_nat R K f.unop u.toMul.1))) }

/-- Canonical adjunction morphism `μ_{n, Spec R} ⟶ j_* μ_{n, Spec K}`. -/
@[expose] def muToGenericPushMu (n : ℕ) :
    muEtaleSheaf (specScheme R) n ⟶
      (genericPushforward R K).obj (muEtaleSheaf (specScheme K) n) :=
  ObjectProperty.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom
        { toFun := fun u ↦ Additive.ofMul
            ⟨Units.map (genericBaseChangeProj R K U.unop).appTop.hom.toMonoidHom u.toMul.1,
              (mem_rootsOfUnity n _).mpr
                ((map_pow (Units.map (genericBaseChangeProj R K U.unop).appTop.hom.toMonoidHom)
                  u.toMul.1 n).symm.trans
                  ((congrArg (Units.map (genericBaseChangeProj R K U.unop).appTop.hom.toMonoidHom)
                    ((mem_rootsOfUnity n _).mp u.toMul.2)).trans (map_one _)))⟩
          map_zero' := Additive.toMul.injective (Subtype.ext (Units.ext (map_one _)))
          map_add' := fun _ _ ↦ Additive.toMul.injective (Subtype.ext (Units.ext (map_mul _ _ _))) }
      naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun u ↦
        Additive.toMul.injective (Subtype.ext (Units.ext
          (genericBaseChangeProj_appTop_nat R K f.unop u.toMul.1.1)))) }

/-- Closed immersion `i_𝔪 : Spec (R ⧸ 𝔪) ⟶ Spec R`. -/
@[expose] def closedPointHom (𝔪 : Ideal R) : specScheme (R ⧸ 𝔪) ⟶ specScheme R :=
  specHom (Ideal.Quotient.mk 𝔪)

/-- Small étale base change along the closed immersion `Spec (R ⧸ 𝔪) ⟶ Spec R`. -/
abbrev closedPointBaseChange (𝔪 : Ideal R) :
    (specScheme R).Etale ⥤ (specScheme (R ⧸ 𝔪)).Etale :=
  (closedPointHom R 𝔪).smallEtaleBaseChange

/-- Closed-point pushforward `i_{𝔪,*} : EtSh (R ⧸ 𝔪) ⥤ EtSh R`. -/
abbrev closedPointPushforward (𝔪 : Ideal R) : EtSh (R ⧸ 𝔪) ⥤ EtSh R :=
  (closedPointHom R 𝔪).smallEtalePushforward AddCommGrpCat.{u}

end GenericPointSetup

/-! ### Section 2: Locally DVR Rings, Generic-Point Stalks, and `cd_ℓ(Frac V) ≤ 1` -/

/-- An integral domain whose localization at every nonzero prime ideal is a discrete valuation
ring. -/
class IsLocallyDVR (R : Type u) [CommRing R] [IsDomain R] : Prop where
  isDiscreteValuationRing_atPrime :
    ∀ (P : Ideal R) [P.IsPrime], P ≠ ⊥ → IsDiscreteValuationRing (Localization.AtPrime P)

instance instIsLocallyDVROfDedekind (R : Type u) [CommRing R]
    [IsDedekindDomain R] : IsLocallyDVR R where
  isDiscreteValuationRing_atPrime P _ hP :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hP (Localization.AtPrime P)

/-- At any prime `P` of a locally DVR domain `R`, the strict Henselization `R_P^{sh}` is a domain
into which `R` embeds injectively. -/
theorem isDomain_and_injective_shRing_atPrime (R : Type u) [CommRing R] [IsDomain R]
    [IsLocallyDVR R] (P : Ideal R) [P.IsPrime] (Ω : Type u) [Field Ω] [Algebra R Ω]
    [Algebra (Localization.AtPrime P) Ω] [IsScalarTower R (Localization.AtPrime P) Ω]
    [IsLocalHom (algebraMap (Localization.AtPrime P) Ω)] :
    IsDomain (shRing R Ω) ∧ Function.Injective (algebraMap R (shRing R Ω)) := by
  let e := localizationRingEquiv R Ω P.primeCompl (Localization.AtPrime P)
  have hcomp : e.toRingHom.comp (algebraMap R (shRing R Ω)) =
      (algebraMap (Localization.AtPrime P) (shRing (Localization.AtPrime P) Ω)).comp
        (algebraMap R (Localization.AtPrime P)) :=
    RingHom.ext fun r ↦ by
      change e (algebraMap R (shRing R Ω) r) = _
      rw [localizationRingEquiv_apply, map_algebraMap]; rfl
  have hRL : Function.Injective (algebraMap R (Localization.AtPrime P)) :=
    IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors
  by_cases hP : P = ⊥
  · have hbot : P.primeCompl = nonZeroDivisors R := by
      ext r; simp only [Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_compl_iff,
        SetLike.mem_coe, hP, Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
    have _ : IsFractionRing R (Localization.AtPrime P) := by
      rw [IsFractionRing, ← hbot]; infer_instance
    let _ : Field (Localization.AtPrime P) :=
      IsFractionRing.toField (A := R) (K := Localization.AtPrime P)
    have _ : IsDomain (shRing (Localization.AtPrime P) Ω) :=
      (toTarget_injective_of_field (Localization.AtPrime P) Ω).isDomain _
    refine ⟨e.injective.isDomain e.toRingHom, Function.Injective.of_comp (f := e) ?_⟩
    change Function.Injective (e.toRingHom.comp (algebraMap R (shRing R Ω)))
    rw [hcomp]; exact (algebraMap (Localization.AtPrime P) _).injective.comp hRL
  · have _ : IsDiscreteValuationRing (Localization.AtPrime P) :=
      IsLocallyDVR.isDiscreteValuationRing_atPrime P hP
    have _ : IsDiscreteValuationRing (shRing (Localization.AtPrime P) Ω) := inferInstance
    refine ⟨e.injective.isDomain e.toRingHom, Function.Injective.of_comp (f := e) ?_⟩
    change Function.Injective (e.toRingHom.comp (algebraMap R (shRing R Ω)))
    rw [hcomp]; exact (FaithfulSMul.algebraMap_injective (Localization.AtPrime P) _).comp hRL

section HigherDirectImageVanish

variable (R : Type u) [CommRing R] [IsDomain R] (Ω : Type u) [Field Ω] [IsSepClosed Ω] [Algebra R Ω]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] [IsDomain (shRing R Ω)]

omit [IsSepClosed Ω] in
/-- Induced `K`-algebra structure on `Frac(R^{sh})`. -/
@[expose, instance_reducible]
def shFracAlgebra (hRV : Function.Injective (algebraMap R (shRing R Ω))) :
    Algebra K (FractionRing (shRing R Ω)) :=
  (IsLocalization.lift (M := nonZeroDivisors R)
    (g := (algebraMap (shRing R Ω) (FractionRing (shRing R Ω))).comp (algebraMap R (shRing R Ω)))
    fun s ↦ isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (shRing R Ω) (FractionRing (shRing R Ω)))).mpr
        ((map_ne_zero_iff _ hRV).mpr (mem_nonZeroDivisors_iff_ne_zero.mp s.2)))).toAlgebra

omit [IsSepClosed Ω] in
/-- Scalar tower `R → K → Frac(R^{sh})`. -/
lemma shFracAlgebra_tower (hRV : Function.Injective (algebraMap R (shRing R Ω))) :
    @IsScalarTower R K (FractionRing (shRing R Ω)) _ (shFracAlgebra R Ω K hRV).toSMul _ :=
  let _ := shFracAlgebra R Ω K hRV
  IsScalarTower.of_algebraMap_eq fun r ↦ (IsLocalization.lift_eq _ r).symm

omit [IsSepClosed Ω] in
/-- `Frac(R^{sh})` is algebraic and separable over `K = Frac(R)`. -/
theorem isSeparable_shFrac (hRV : Function.Injective (algebraMap R (shRing R Ω))) :
    @Algebra.IsSeparable K (FractionRing (shRing R Ω)) _ _ (shFracAlgebra R Ω K hRV) := by
  let _ := shFracAlgebra R Ω K hRV; have _ := shFracAlgebra_tower R Ω K hRV
  have hmem (v : shRing R Ω) :
      IsSeparable K (algebraMap (shRing R Ω) (FractionRing (shRing R Ω)) v) := by
    obtain ⟨B, b, rfl⟩ := exists_stage_eq R Ω v
    let φ : K ⊗[R] B.obj.left →ₐ[K] FractionRing (shRing R Ω) :=
      Algebra.TensorProduct.lift (Algebra.ofId K _)
        ((IsScalarTower.toAlgHom R (shRing R Ω) _).comp (stage R Ω B)) (fun _ _ ↦ mul_comm _ _)
    obtain ⟨I, hIf, Ai, hAif, hAia, eBK, hsep⟩ :=
      (Algebra.Etale.iff_exists_algEquiv_prod K (K ⊗[R] B.obj.left)).mp inferInstance
    classical
    let _ : Finite I := hIf; let _ : ∀ k, Field (Ai k) := hAif
    let _ : ∀ k, Algebra K (Ai k) := hAia
    cases nonempty_fintype I
    obtain ⟨i₀, hi₀⟩ := exists_pi_factor (φ.comp eBK.symm.toAlgHom)
    have _ : Algebra.IsSeparable K (Ai i₀) := (hsep i₀).2
    have h1 : algebraMap (shRing R Ω) _ (stage R Ω B b) =
        piFactorAlgHom (φ.comp eBK.symm.toAlgHom) i₀ hi₀ (eBK (1 ⊗ₜ[R] b) i₀) := by
      have h0 : (φ.comp eBK.symm.toAlgHom)
          (eBK (1 ⊗ₜ[R] b) - Pi.single i₀ (eBK (1 ⊗ₜ[R] b) i₀)) = 0 := hi₀ _ (by simp)
      rw [map_sub, sub_eq_zero] at h0
      exact ((Algebra.TensorProduct.lift_tmul _ _ _ 1 b).trans (by simp)).symm.trans
        ((show φ (1 ⊗ₜ[R] b) = (φ.comp eBK.symm.toAlgHom) (eBK (1 ⊗ₜ[R] b)) by simp).trans h0)
    rw [h1]
    have hsep : IsSeparable K (eBK (1 ⊗ₜ[R] b) i₀) := Algebra.IsSeparable.isSeparable K _
    unfold IsSeparable at hsep ⊢
    rwa [minpoly.algHom_eq _ (piFactorAlgHom (φ.comp eBK.symm.toAlgHom) i₀ hi₀).injective]
  rw [← separableClosure.eq_top_iff]; refine top_le_iff.mp fun q _ ↦ ?_
  obtain ⟨a, d, -, rfl⟩ := IsFractionRing.div_surjective (A := shRing R Ω) q
  exact div_mem (hmem a) (hmem d)

/-- Chosen `K`-embedding `Frac(R^{sh}) →ₐ[K] K^s`. -/
@[expose] def shFracEmb (hRV : Function.Injective (algebraMap R (shRing R Ω))) :
    @AlgHom K (FractionRing (shRing R Ω)) (SeparableClosure K) _ _ _ (shFracAlgebra R Ω K hRV) _ :=
  let _ := shFracAlgebra R Ω K hRV; have _ := isSeparable_shFrac R Ω K hRV; IsSepClosed.lift

/-- Decomposition subgroup `Gal(K^s / Frac(R^{sh})) ≤ Gal(K^s / K)`. -/
@[expose] def shLocalGaloisSubgroup (hRV : Function.Injective (algebraMap R (shRing R Ω))) :
    Subgroup (AbsoluteGaloisGroup K) :=
  let _ := shFracAlgebra R Ω K hRV; (shFracEmb R Ω K hRV).fieldRange.fixingSubgroup

/-- Ring homomorphism `R^{sh} →+* K^s` induced by `shFracEmb`. -/
@[expose] def shToKsRingHom (hRV : Function.Injective (algebraMap R (shRing R Ω))) :
    shRing R Ω →+* SeparableClosure K :=
  let _ := shFracAlgebra R Ω K hRV
  (shFracEmb R Ω K hRV).toRingHom.comp (algebraMap (shRing R Ω) (FractionRing (shRing R Ω)))

omit [IsSepClosed Ω] in
/-- Compatibility of `shToKsRingHom` with `R → K → K^s`. -/
lemma shToKsRingHom_comp_algebraMap (hRV : Function.Injective (algebraMap R (shRing R Ω))) (r : R) :
    shToKsRingHom R Ω K hRV (algebraMap R (shRing R Ω) r) =
      algebraMap K (SeparableClosure K) (algebraMap R K r) := by
  let _ := shFracAlgebra R Ω K hRV; have _ := shFracAlgebra_tower R Ω K hRV
  change shFracEmb R Ω K hRV (algebraMap (shRing R Ω) _ (algebraMap R (shRing R Ω) r)) = _
  rw [← IsScalarTower.algebraMap_apply R (shRing R Ω) (FractionRing (shRing R Ω)),
    IsScalarTower.algebraMap_apply R K (FractionRing (shRing R Ω)), (shFracEmb R Ω K hRV).commutes]

omit [IsSepClosed Ω] in
/-- Canonical generic geometric fiber point over `nbhdToEtale B ×_{Spec R} Spec K`. -/
@[expose] def uNbhd (hRV : Function.Injective (algebraMap R (shRing R Ω))) (B : Neighbourhood R Ω) :
    (fieldPoint K).fiber.obj ((genericBaseChange R K).obj (nbhdToEtale B)) :=
  Over.homMk
    (genericBaseChangeLift R K (specHom (shToKsRingHom R Ω K hRV) ≫ specHom (stage R Ω B).toRingHom)
      (genericPointHom K (SeparableClosure K)) (by
        change (specHom (shToKsRingHom R Ω K hRV) ≫ specHom (stage R Ω B).toRingHom) ≫
            specHom (algebraMap R B.obj.left) =
          specHom (algebraMap K (SeparableClosure K)) ≫ specHom (algebraMap R K)
        rw [specHom_comp, specHom_comp, specHom_comp]
        exact specHom_eq fun r ↦ by
          change shToKsRingHom R Ω K hRV (stage R Ω B (algebraMap R B.obj.left r)) = _
          rw [(stage R Ω B).commutes, shToKsRingHom_comp_algebraMap]; rfl))
    (genericBaseChangeLift_hom R K _ _ _)

omit [IsSepClosed Ω] in
/-- Projection of `uNbhd` to `Spec B`. -/
lemma uNbhd_left_proj (hRV : Function.Injective (algebraMap R (shRing R Ω)))
    (B : Neighbourhood R Ω) :
    (uNbhd R Ω K hRV B).left ≫ genericBaseChangeProj R K (nbhdToEtale B) =
      specHom (shToKsRingHom R Ω K hRV) ≫ specHom (stage R Ω B).toRingHom :=
  genericBaseChangeLift_proj R K _ _ _

omit [IsSepClosed Ω] in
/-- Naturality of `uNbhd` along neighbourhood morphisms `g : B ⟶ C`. -/
lemma uNbhd_naturality (hRV : Function.Injective (algebraMap R (shRing R Ω)))
    {B C : Neighbourhood R Ω} (g : B ⟶ C) :
    (fieldPoint K).fiber.map ((genericBaseChange R K).map (nbhdHomToEtale g)) (uNbhd R Ω K hRV C) =
      uNbhd R Ω K hRV B := by
  apply Over.OverMorphism.ext; apply genericBaseChange_hom_ext R K
  · refine (Category.assoc (uNbhd R Ω K hRV C).left _ _).trans
      ((congrArg (_ ≫ ·) (genericBaseChange_map_proj R K (nbhdHomToEtale g))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (uNbhd_left_proj R Ω K hRV C)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((specHom_comp _ _).trans
            (specHom_eq (stage_hom_apply R Ω g)))).trans (uNbhd_left_proj R Ω K hRV B).symm)))))
  · exact (Over.w ((fieldPoint K).fiber.map ((genericBaseChange R K).map (nbhdHomToEtale g))
      (uNbhd R Ω K hRV C))).trans (Over.w (uNbhd R Ω K hRV B)).symm

omit [IsSepClosed Ω] in
/-- `uNbhd` is fixed by the decomposition subgroup `shLocalGaloisSubgroup`. -/
lemma uNbhd_fixed_H (hRV : Function.Injective (algebraMap R (shRing R Ω)))
    (B : Neighbourhood R Ω) {σ : AbsoluteGaloisGroup K}
    (hσ : σ ∈ shLocalGaloisSubgroup R Ω K hRV) :
    fieldFiberSmul K ((genericBaseChange R K).obj (nbhdToEtale B)) σ (uNbhd R Ω K hRV B) =
      uNbhd R Ω K hRV B := by
  let _ := shFracAlgebra R Ω K hRV
  apply Over.OverMorphism.ext; apply genericBaseChange_hom_ext R K
  · refine (Category.assoc (fieldSpecGalMap K σ) (uNbhd R Ω K hRV B).left _).trans
      ((congrArg (_ ≫ ·) (uNbhd_left_proj R Ω K hRV B)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((specHom_comp _ _).trans
          (specHom_eq fun v ↦ hσ ⟨_, algebraMap _ _ v, rfl⟩))).trans
            (uNbhd_left_proj R Ω K hRV B).symm)))
  · exact (Over.w (fieldFiberSmul K ((genericBaseChange R K).obj (nbhdToEtale B)) σ
      (uNbhd R Ω K hRV B))).trans (Over.w (uNbhd R Ω K hRV B)).symm

private lemma exists_d_eq_of_res_eq_zero {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (X : TopRep ℤ G) (hX : IsSmoothDiscrete ℤ X) (m : ℕ)
    (s : (TopRep.resolution'X X (m + 1)).V)
    (hinv : ∀ h : H, (TopRep.resolution'X X (m + 1)).ρ h.1 s = s)
    (hd : (TopRep.d X (m + 2)).hom s = 0)
    (hres : (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.subgroupSubtype H)
      (𝟙 (TopRep.res H.subtype X)) (m + 2)).hom s = 0) :
    ∃ t : (TopRep.resolution'X X m).V,
      (∀ h : H, (TopRep.resolution'X X m).ρ h.1 t = t) ∧ (TopRep.d X (m + 1)).hom t = s := by
  let XH := TopRep.res H.subtype X
  let resM (n : ℕ) := (ContinuousCohomology.resolutionMap
    (ContinuousMonoidHom.subgroupSubtype H) (𝟙 XH) n).hom
  obtain ⟨w, _, hw_cont, _, _, hw_mul, _, _⟩ := exists_continuous_rightCosetFactorization H hH
  let homot : ∀ n : ℕ, (TopRep.resolution'X X (n + 1)).V →+ (TopRep.resolution'X X n).V :=
    Nat.rec
      (AddMonoidHom.mk' (fun F ↦ ⟨fun g ↦ F (w g).1 g,
          continuous_eval.comp ((F.continuous.comp (continuous_subtype_val.comp hw_cont)).prodMk
            continuous_id)⟩) (fun _ _ ↦ ContinuousMap.ext fun _ ↦ rfl))
      (fun n ih ↦ AddMonoidHom.mk' (fun F ↦ ⟨fun g ↦ F (w g).1 g - ih (F (w g).1), by
          have _ := (hX.resolutionX (n + 2)).discreteTopology
          exact (continuous_eval.comp ((F.continuous.comp
            (continuous_subtype_val.comp hw_cont)).prodMk continuous_id)).sub
            (continuous_of_discreteTopology.comp
              (F.continuous.comp (continuous_subtype_val.comp hw_cont)))⟩)
        (fun F₁ F₂ ↦ ContinuousMap.ext fun g ↦ by
          change (F₁ (w g).1 g + F₂ (w g).1 g) - ih (F₁ (w g).1 + F₂ (w g).1) =
            (F₁ (w g).1 g - ih (F₁ (w g).1)) + (F₂ (w g).1 g - ih (F₂ (w g).1))
          rw [map_add]; abel))
  have hhomot_smul : ∀ n (h : H) F, homot n ((TopRep.resolution'X X (n + 1)).ρ h.1 F) =
      (TopRep.resolution'X X n).ρ h.1 (homot n F) := fun n ↦ by
    induction n with
    | zero =>
      intro h F; refine ContinuousMap.ext fun g ↦ ?_
      have hw' : (w (h.1⁻¹ * g)).1 = h.1⁻¹ * (w g).1 := congrArg Subtype.val (hw_mul h⁻¹ g)
      change (TopRep.resolutionX X 0).ρ h.1 (F (h.1⁻¹ * (w g).1) (h.1⁻¹ * g)) =
        (TopRep.resolutionX X 0).ρ h.1 (F (w (h.1⁻¹ * g)).1 (h.1⁻¹ * g)); rw [hw']
    | succ n ih =>
      intro h F; refine ContinuousMap.ext fun g ↦ ?_
      have hw' : (w (h.1⁻¹ * g)).1 = h.1⁻¹ * (w g).1 := congrArg Subtype.val (hw_mul h⁻¹ g)
      change (TopRep.resolution'X X n).ρ h.1 (F (h.1⁻¹ * (w g).1) (h.1⁻¹ * g)) -
          homot n ((TopRep.resolution'X X (n + 1)).ρ h.1 (F (h.1⁻¹ * (w g).1))) =
        (TopRep.resolution'X X n).ρ h.1 (F (w (h.1⁻¹ * g)).1 (h.1⁻¹ * g) -
          homot n (F (w (h.1⁻¹ * g)).1))
      rw [hw', ih, map_sub]
  have hzero (f : (TopRep.resolution'X X 0).V) (hf : resM 1 f = 0) :
      homot 0 ((TopRep.d X 1).hom f) = f := ContinuousMap.ext fun g ↦ by
    have hfg : f (w g).1 = 0 := congrFun (congrArg DFunLike.coe hf) (w g)
    change f g - f (w g).1 = f g; rw [hfg, sub_zero]
  have hsucc : ∀ n (F : (TopRep.resolution'X X (n + 1)).V), resM (n + 2) F = 0 →
      (TopRep.d X (n + 1)).hom (homot n F) + homot (n + 1) ((TopRep.d X (n + 2)).hom F) = F := by
    intro n; induction n with
    | zero =>
      intro F hF; refine ContinuousMap.ext fun g ↦ ?_
      have h0 := hzero (F (w g).1) (congrFun (congrArg DFunLike.coe hF) (w g))
      have hd2 : ((TopRep.d X 2).hom F) (w g).1 = F - (TopRep.d X 1).hom (F (w g).1) := rfl
      change (homot 0 F - (TopRep.d X 0).hom (F (w g).1 g)) +
          (((TopRep.d X 2).hom F) (w g).1 g - homot 0 (((TopRep.d X 2).hom F) (w g).1)) = F g
      rw [hd2, map_sub]; change (homot 0 F - (TopRep.d X 0).hom (F (w g).1 g)) +
        ((F g - (F (w g).1 - (TopRep.d X 0).hom (F (w g).1 g))) -
          (homot 0 F - homot 0 ((TopRep.d X 1).hom (F (w g).1)))) = F g
      rw [h0]; abel
    | succ n ih =>
      intro F hF; refine ContinuousMap.ext fun g ↦ ?_
      have hih := ih (F (w g).1) (congrFun (congrArg DFunLike.coe hF) (w g))
      have hd3 : ((TopRep.d X (n + 3)).hom F) (w g).1 =
          F - (TopRep.d X (n + 2)).hom (F (w g).1) := rfl
      change (homot (n + 1) F - (TopRep.d X (n + 1)).hom (F (w g).1 g - homot n (F (w g).1))) +
          (((TopRep.d X (n + 3)).hom F) (w g).1 g -
            homot (n + 1) (((TopRep.d X (n + 3)).hom F) (w g).1)) = F g
      rw [hd3, map_sub, map_sub]
      change (homot (n + 1) F - ((TopRep.d X (n + 1)).hom (F (w g).1 g) -
            (TopRep.d X (n + 1)).hom (homot n (F (w g).1)))) +
          ((F g - (F (w g).1 - (TopRep.d X (n + 1)).hom (F (w g).1 g))) -
            (homot (n + 1) F - homot (n + 1) ((TopRep.d X (n + 2)).hom (F (w g).1)))) = F g
      calc _ = F g - F (w g).1 + ((TopRep.d X (n + 1)).hom (homot n (F (w g).1)) +
              homot (n + 1) ((TopRep.d X (n + 2)).hom (F (w g).1))) := by abel
        _ = F g - F (w g).1 + F (w g).1 := by rw [hih]
        _ = F g := by abel
  refine ⟨homot m s, fun h ↦ by rw [← hhomot_smul m h s, hinv h], ?_⟩
  have hs := hsucc m s hres; rwa [hd, map_zero, add_zero] at hs

omit [IsSepClosed Ω] in
/-- Combined stabilizer and orbit refinement: given `B` and a finite `E ⊆ Frac(R^{sh})`, find
`B ⟶ C ⟶ D` such that `stab(uNbhd C) ≤ Gal(K^s / E)` and every generic geometric point of `D`
maps into the `Gal(K^s / K)`-orbit of `uNbhd C`. -/
lemma exists_nbhd_orbit_kill (hRV : Function.Injective (algebraMap R (shRing R Ω)))
    (B : Neighbourhood R Ω) (E : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K E]
    (hEle : ∀ e ∈ E, e ∈ (let _ := shFracAlgebra R Ω K hRV; (shFracEmb R Ω K hRV).fieldRange)) :
    ∃ (C : Neighbourhood R Ω) (_ : B ⟶ C) (D : Neighbourhood R Ω) (gCD : C ⟶ D),
      (∀ σ, fieldFiberSmul K ((genericBaseChange R K).obj (nbhdToEtale C)) σ (uNbhd R Ω K hRV C) =
          uNbhd R Ω K hRV C → σ ∈ E.fixingSubgroup) ∧
      (∀ v : (fieldPoint K).fiber.obj ((genericBaseChange R K).obj (nbhdToEtale D)),
        ∃ σ : AbsoluteGaloisGroup K,
          (fieldPoint K).fiber.map ((genericBaseChange R K).map (nbhdHomToEtale gCD)) v =
            fieldFiberSmul K ((genericBaseChange R K).obj (nbhdToEtale C)) σ
              (uNbhd R Ω K hRV C)) := by
  let _ := shFracAlgebra R Ω K hRV; have _ := shFracAlgebra_tower R Ω K hRV
  let _ : Algebra R (SeparableClosure K) :=
    ((algebraMap K (SeparableClosure K)).comp (algebraMap R K)).toAlgebra
  have _ : IsScalarTower R K (SeparableClosure K) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let bas := Module.finBasis K E
  have hrep (i) : ∃ (a d : shRing R Ω),
      shFracEmb R Ω K hRV (algebraMap (shRing R Ω) _ a / algebraMap (shRing R Ω) _ d) =
        (bas i : SeparableClosure K) := by
    obtain ⟨q, hq⟩ := hEle _ (bas i).2
    obtain ⟨a, d, -, rfl⟩ := IsFractionRing.div_surjective (A := shRing R Ω) q; exact ⟨a, d, hq⟩
  choose ai di hbas using hrep; obtain ⟨C₀, bfam, hbfam⟩ := exists_stage_family R Ω (Sum.elim ai di)
  let C := IsFiltered.max B C₀; let gBC : B ⟶ C := IsFiltered.leftToMax B C₀
  let gC₀C : C₀ ⟶ C := IsFiltered.rightToMax B C₀; let stC := stage R Ω C
  obtain ⟨I, hIf, Ai, hAif, hAia, eCK, -⟩ :=
    (Algebra.Etale.iff_exists_algEquiv_prod K (K ⊗[R] C.obj.left)).mp inferInstance
  classical
  let _ : Finite I := hIf; let _ : ∀ k, Field (Ai k) := hAif
  let _ : ∀ k, Algebra K (Ai k) := hAia
  cases nonempty_fintype I
  let ψV : K ⊗[R] C.obj.left →ₐ[K] FractionRing (shRing R Ω) :=
    Algebra.TensorProduct.lift (Algebra.ofId K _)
      ((IsScalarTower.toAlgHom R (shRing R Ω) _).comp stC) (fun _ _ ↦ mul_comm _ _)
  let φV := ψV.comp eCK.symm.toAlgHom; obtain ⟨i₀, hi₀⟩ := exists_pi_factor φV
  obtain ⟨c₀, r₀, hr₀, hcr₀⟩ := exists_tmul_inv_eq (eCK.symm (1 - Pi.single i₀ (1 : Ai i₀)))
  have hst0 : stC c₀ = 0 := by
    have hr0 : algebraMap K (FractionRing (shRing R Ω)) (algebraMap R K r₀)⁻¹ ≠ 0 :=
      (map_ne_zero _).mpr (inv_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr₀))
    have hm0 : algebraMap K (FractionRing (shRing R Ω)) (algebraMap R K r₀)⁻¹ *
        algebraMap (shRing R Ω) (FractionRing (shRing R Ω)) (stC c₀) = 0 := by
      have h1 : ψV ((algebraMap R K r₀)⁻¹ ⊗ₜ[R] c₀) =
          algebraMap K (FractionRing (shRing R Ω)) (algebraMap R K r₀)⁻¹ *
            algebraMap (shRing R Ω) (FractionRing (shRing R Ω)) (stC c₀) :=
        Algebra.TensorProduct.lift_tmul _ _ _ _ _
      rw [← h1, ← hcr₀]; exact hi₀ _ (by simp)
    exact IsFractionRing.injective (shRing R Ω) _ ((mul_eq_zero.mp hm0).resolve_left hr0 |>.trans
      (map_zero _).symm)
  obtain ⟨D, gCD, hgCD_kill⟩ := exists_nbhd_map_eq_zero c₀ hst0
  refine ⟨C, gBC, D, gCD, fun σ hσ ⟨e, he⟩ ↦ ?_, fun v ↦ ?_⟩
  · have hfix_C (c : C.obj.left) :
        σ (shToKsRingHom R Ω K hRV (stC c)) = shToKsRingHom R Ω K hRV (stC c) := by
      have hp := congrArg (·.left ≫ genericBaseChangeProj R K (nbhdToEtale C)) hσ
      have hfst :
          (specHom (σ : SeparableClosure K →+* SeparableClosure K) ≫
            specHom (shToKsRingHom R Ω K hRV)) ≫ specHom stC.toRingHom =
          specHom (shToKsRingHom R Ω K hRV) ≫ specHom stC.toRingHom :=
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (uNbhd_left_proj R Ω K hRV C).symm).trans
          ((Category.assoc _ _ _).symm.trans (hp.trans (uNbhd_left_proj R Ω K hRV C))))
      rw [specHom_comp, specHom_comp, specHom_comp] at hfst
      exact congrArg (fun h : CommRingCat.of C.obj.left ⟶ CommRingCat.of (SeparableClosure K) ↦
        h.hom c) (Spec.map_inj.mp hfst)
    change σ (⟨e, he⟩ : E).1 = (⟨e, he⟩ : E).1
    rw [← bas.sum_repr ⟨e, he⟩]
    simp only [IntermediateField.coe_sum, SetLike.val_smul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]; refine congrArg (bas.repr ⟨e, he⟩ i • ·) ?_
    rw [← hbas i, map_div₀, map_div₀]
    have ha := hfix_C (gC₀C.hom.left.hom (bfam (Sum.inl i)))
    have hd := hfix_C (gC₀C.hom.left.hom (bfam (Sum.inr i)))
    rw [show stC (gC₀C.hom.left.hom _) = stage R Ω C₀ _ from stage_hom_apply R Ω gC₀C _,
      hbfam (Sum.inl i)] at ha
    rw [show stC (gC₀C.hom.left.hom _) = stage R Ω C₀ _ from stage_hom_apply R Ω gC₀C _,
      hbfam (Sum.inr i)] at hd
    exact congrArg₂ (· / ·) ha hd
  · let wD := v.left ≫ genericBaseChangeProj R K (nbhdToEtale D)
    let ρD0 : CommRingCat.of D.obj.left ⟶ CommRingCat.of (SeparableClosure K) :=
      (Scheme.Spec.preimage wD).unop
    have hρD0 : Spec.map ρD0 = wD := Scheme.Spec.map_preimage wD
    let ρC : C.obj.left →+* SeparableClosure K := ρD0.hom.comp gCD.hom.left.hom.toRingHom
    let ρCK : K ⊗[R] C.obj.left →ₐ[K] SeparableClosure K :=
      Algebra.TensorProduct.lift (Algebra.ofId K _)
        { toRingHom := ρC
          commutes' := fun r ↦ by
            change ρD0.hom (gCD.hom.left.hom (algebraMap R _ r)) = _
            rw [gCD.hom.left.hom.commutes]
            exact congrArg (fun h : CommRingCat.of R ⟶ CommRingCat.of (SeparableClosure K) ↦
              h.hom r) (Spec.map_inj.mp (show Spec.map (CommRingCat.ofHom (algebraMap R D.obj.left)
                ≫ ρD0) = Spec.map (CommRingCat.ofHom (algebraMap R K) ≫
                CommRingCat.ofHom (algebraMap K (SeparableClosure K))) by
                rw [Spec.map_comp, Spec.map_comp, hρD0]
                exact (Category.assoc v.left (genericBaseChangeProj R K (nbhdToEtale D))
                  (nbhdToEtale D).hom).trans ((congrArg (v.left ≫ ·)
                  (genericBaseChangeProj_w R K (nbhdToEtale D))).trans
                  ((Category.assoc v.left _ _).symm.trans
                    (congrArg (· ≫ genericPointHom R K) (Over.w v)))))) }
        (fun _ _ ↦ mul_comm _ _)
    let ρProd := ρCK.comp eCK.symm.toAlgHom
    have hρProd_eq (x : ∀ k, Ai k) (hx0 : x i₀ = 0) : ρProd x = 0 := by
      have hm : x = (1 - Pi.single i₀ (1 : Ai i₀)) * x := by
        funext j; by_cases hj : j = i₀
        · subst hj; simp [hx0]
        · simp [hj]
      have h1 : ρProd (1 - Pi.single i₀ (1 : Ai i₀)) = 0 := by
        change ρCK (eCK.symm (1 - Pi.single i₀ 1)) = 0; rw [hcr₀]
        refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
        change _ * ρD0.hom (gCD.hom.left.hom c₀) = 0; rw [hgCD_kill, map_zero, mul_zero]
      rw [hm, map_mul, h1, zero_mul]
    let emb₁ := piFactorAlgHom ρProd i₀ hρProd_eq
    let emb₂ := (shFracEmb R Ω K hRV).comp (piFactorAlgHom φV i₀ hi₀)
    let σ :=
      (emb₂.equivFieldRange.symm.trans emb₁.equivFieldRange).liftNormal (SeparableClosure K)
    refine ⟨σ, Over.OverMorphism.ext (genericBaseChange_hom_ext R K ?_
      ((Over.w _).trans (Over.w _).symm))⟩
    have hL : ((fieldPoint K).fiber.map ((genericBaseChange R K).map (nbhdHomToEtale gCD)) v).left
        ≫ genericBaseChangeProj R K (nbhdToEtale C) = wD ≫ (nbhdHomToEtale gCD).left :=
      (Category.assoc v.left ((genericBaseChange R K).map (nbhdHomToEtale gCD)).left
        (genericBaseChangeProj R K (nbhdToEtale C))).trans
        ((congrArg (v.left ≫ ·) (genericBaseChange_map_proj R K (nbhdHomToEtale gCD))).trans
          (Category.assoc v.left (genericBaseChangeProj R K (nbhdToEtale D))
            (nbhdHomToEtale gCD).left).symm)
    have hR : (fieldFiberSmul K ((genericBaseChange R K).obj (nbhdToEtale C)) σ
        (uNbhd R Ω K hRV C)).left ≫ genericBaseChangeProj R K (nbhdToEtale C) =
        (fieldSpecGalMap K σ ≫ specHom (shToKsRingHom R Ω K hRV)) ≫ specHom stC.toRingHom :=
      (Category.assoc (fieldSpecGalMap K σ) (uNbhd R Ω K hRV C).left _).trans
        ((congrArg (_ ≫ ·) (uNbhd_left_proj R Ω K hRV C)).trans (Category.assoc _ _ _).symm)
    refine hL.trans (Eq.trans ?_ hR.symm)
    rw [← hρD0]; change specHom ρD0.hom ≫ specHom _ = (specHom _ ≫ specHom _) ≫ specHom _
    rw [specHom_comp, specHom_comp, specHom_comp]; refine specHom_eq fun c ↦ ?_
    have hLHS : ρC c = emb₁ (eCK (1 ⊗ₜ[R] c) i₀) :=
      ((Algebra.TensorProduct.lift_tmul _ _ _ 1 c).trans (by simp)).symm.trans
        ((show ρCK (1 ⊗ₜ[R] c) = ρProd (eCK (1 ⊗ₜ[R] c)) by simp [ρProd]).trans
          (sub_eq_zero.mp (by
            change ρProd (eCK (1 ⊗ₜ[R] c)) - ρProd (Pi.single i₀ (eCK (1 ⊗ₜ[R] c) i₀)) = 0
            rw [← map_sub]; exact hρProd_eq _ (by simp))))
    have hRHS : σ (shToKsRingHom R Ω K hRV (stC c)) = emb₁ (eCK (1 ⊗ₜ[R] c) i₀) := by
      have h1 : algebraMap (shRing R Ω) _ (stC c) = φV (Pi.single i₀ (eCK (1 ⊗ₜ[R] c) i₀)) :=
        ((Algebra.TensorProduct.lift_tmul _ _ _ 1 c).trans (by simp)).symm.trans
          ((show ψV (1 ⊗ₜ[R] c) = φV (eCK (1 ⊗ₜ[R] c)) by simp [φV]).trans
            (sub_eq_zero.mp (by rw [← map_sub]; exact hi₀ _ (by simp))))
      change σ (shFracEmb R Ω K hRV (algebraMap (shRing R Ω) _ (stC c))) = _
      rw [h1]; exact AlgHom.liftNormal_equivFieldRange_apply emb₂ emb₁ _
    exact hLHS.trans hRHS.symm

/-- Subgroup of `H`-invariant elements of a topological `G`-representation `Y`. -/
@[expose] def topRepHInv {G : Type u} [Group G] (H : Subgroup G)
    (Y : TopRep.{u, 0, u} ℤ G) : AddSubgroup Y.V where
  carrier := {y | ∀ h : H, Y.ρ h.1 y = y}
  zero_mem' h := map_zero (Y.ρ h.1).toAddMonoidHom
  add_mem' ha hb h := (topRep_ρ_add Y h.1 _ _).trans (congrArg₂ (· + ·) (ha h) (hb h))
  neg_mem' ha h := (map_neg (Y.ρ h.1).toAddMonoidHom _).trans (congrArg Neg.neg (ha h))

/-- **Stalk of `j_* (galoisSheaf K Y)`**: canonical isomorphism
`Y^{H_Ω} ≃+ (j_* (galoisSheaf K Y))_Ω` sending germs over `B` to their value at `uNbhd B`. -/
theorem exists_genericPushGaloisStalkEquiv (hRV : Function.Injective (algebraMap R (shRing R Ω)))
    (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)) (hY : IsSmoothDiscrete ℤ Y) :
    ∃ e : topRepHInv (shLocalGaloisSubgroup R Ω K hRV) Y ≃+
        ((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).obj
          ((genericPushforward R K).obj (galoisSheaf K Y)),
      ∀ (B : Neighbourhood R Ω)
        (s : ((genericPushforward R K).obj (galoisSheaf K Y)).obj.obj (op (nbhdToEtale B))),
        (e.symm (((shSitePoint R Ω).toPresheafFiber (nbhdToEtale B) (nbhdFiberPt B)
          ((genericPushforward R K).obj (galoisSheaf K Y)).obj).hom s)).1 =
          s.1 (uNbhd R Ω K hRV B) := by
  let _ := shFracAlgebra R Ω K hRV
  let P := ((genericPushforward R K).obj (galoisSheaf K Y)).obj
  let eval (B : Neighbourhood R Ω) : P.obj (op (nbhdToEtale B)) →+
      topRepHInv (shLocalGaloisSubgroup R Ω K hRV) Y :=
    { toFun := fun s ↦ ⟨s.1 (uNbhd R Ω K hRV B), fun h ↦
        (s.2 h.1 _).symm.trans (congrArg s.1 (uNbhd_fixed_H R Ω K hRV B h.2))⟩
      map_zero' := Subtype.ext rfl, map_add' := fun _ _ ↦ Subtype.ext rfl }
  obtain ⟨e, he⟩ := exists_stalkEquiv_of_nbhdEval (R := R) (Ω := Ω) P eval
    (fun g s ↦ Subtype.ext (congrArg s.1 (uNbhd_naturality R Ω K hRV g)))
    (fun {B} s hs0 ↦ by
      have hs0' : s.1 (uNbhd R Ω K hRV B) = 0 := congrArg Subtype.val hs0
      have hbot : ∀ e ∈ (⊥ : IntermediateField K (SeparableClosure K)),
          e ∈ (shFracEmb R Ω K hRV).fieldRange := fun e he ↦ by
        obtain ⟨k, rfl⟩ := IntermediateField.mem_bot.mp he
        exact ⟨algebraMap K _ k, (shFracEmb R Ω K hRV).commutes k⟩
      obtain ⟨C, gBC, D, gCD, -, horbD⟩ := exists_nbhd_orbit_kill R Ω K hRV B ⊥ hbot
      let fDB : nbhdToEtale D ⟶ nbhdToEtale B := nbhdHomToEtale gCD ≫ nbhdHomToEtale gBC
      have hmap0 : (P.map fDB.op).hom s = 0 := Subtype.ext (funext fun v ↦ by
        obtain ⟨σ, hσ⟩ := horbD v
        have hcomp : (fieldPoint K).fiber.map ((genericBaseChange R K).map fDB) v =
            (fieldPoint K).fiber.map ((genericBaseChange R K).map (nbhdHomToEtale gBC))
              ((fieldPoint K).fiber.map ((genericBaseChange R K).map (nbhdHomToEtale gCD)) v) := by
          dsimp only [fDB]; rw [Functor.map_comp]
          exact ConcreteCategory.congr_hom ((fieldPoint K).fiber.map_comp _ _) v
        change s.1 ((fieldPoint K).fiber.map ((genericBaseChange R K).map fDB) v) = 0
        rw [hcomp, hσ, fieldFiberSmul_map, uNbhd_naturality R Ω K hRV gBC]
        exact (s.2 σ (uNbhd R Ω K hRV B)).trans
          ((congrArg (Y.ρ σ) hs0').trans (map_zero (Y.ρ σ).toAddMonoidHom)))
      have hfDB : (shSitePoint R Ω).fiber.map fDB (nbhdFiberPt D) = nbhdFiberPt B := by
        dsimp only [fDB]; rw [(shSitePoint R Ω).fiber.map_comp]
        change (shSitePoint R Ω).fiber.map (nbhdHomToEtale gBC)
          ((shSitePoint R Ω).fiber.map (nbhdHomToEtale gCD) (nbhdFiberPt D)) = _
        rw [nbhdHomToEtale_fiber, nbhdHomToEtale_fiber]
      have hw := ConcreteCategory.congr_hom
        ((shSitePoint R Ω).toPresheafFiber_w fDB (nbhdFiberPt D) P) s
      simp only [ConcreteCategory.comp_apply] at hw
      rw [hfDB, hmap0, map_zero] at hw; exact hw.symm)
    (fun y ↦ by
      let Stab := localStabSubgroup Y y.1
      let E' := IntermediateField.fixedField Stab
      have hfix' : E'.fixingSubgroup = Stab := InfiniteGalois.fixingSubgroup_fixedField
        ⟨Stab, Subgroup.isClosed_of_isOpen Stab (hY.stabilizer_isOpen y.1)⟩
      have _ : FiniteDimensional K E' :=
        (InfiniteGalois.isOpen_iff_finite E').1 (hfix' ▸ hY.stabilizer_isOpen y.1)
      have hE'_le : ∀ e ∈ E', e ∈ (shFracEmb R Ω K hRV).fieldRange := fun e he ↦
        ((InfiniteGalois.fixedField_fixingSubgroup (shFracEmb R Ω K hRV).fieldRange).symm ▸
          IntermediateField.fixedField_antitone (fun σ hσ ↦ y.2 ⟨σ, hσ⟩) : E' ≤ _) he
      obtain ⟨B₀, -⟩ := exists_affineChartNbhd R Ω (etaleId (specScheme R))
        (Over.homMk (specHom (algebraMap R Ω)) (Category.comp_id _))
      obtain ⟨C, -, -, -, hstabC, -⟩ := exists_nbhd_orbit_kill R Ω K hRV B₀ E' hE'_le
      have hstabC' : ∀ σ, fieldFiberSmul K _ σ (uNbhd R Ω K hRV C) = uNbhd R Ω K hRV C →
          Y.ρ σ y.1 = y.1 := fun σ hσ ↦ (hfix' ▸ hstabC σ hσ : σ ∈ Stab)
      refine ⟨C, galoisOrbitSection K _ (uNbhd R Ω K hRV C) y.1 hstabC', Subtype.ext ?_⟩
      classical
      change (if h : ∃ τ, fieldFiberSmul K _ τ (uNbhd R Ω K hRV C) = uNbhd R Ω K hRV C
        then Y.ρ h.choose y.1 else 0) = y.1
      have hex : ∃ τ, fieldFiberSmul K _ τ (uNbhd R Ω K hRV C) = uNbhd R Ω K hRV C :=
        ⟨1, fieldFiberSmul_one K _ _⟩
      simp only [hex, dite_true]; exact hstabC' hex.choose hex.choose_spec)
  exact ⟨e, fun B s ↦ congrArg Subtype.val (he B s)⟩

/-- **Higher direct image stalk vanishing**: `(R^{m+1} j_* (galoisSheaf K Y))_Ω = 0` whenever
`H^{m+1}_{cont}(Gal(K^s / Frac(R^{sh})), Y) = 0`. -/
theorem subsingleton_stalk_higherDirectImage_galoisSheaf
    (hRV : Function.Injective (algebraMap R (shRing R Ω)))
    (Y : TopRep.{u, 0, u} ℤ (AbsoluteGaloisGroup K)) (hY : IsSmoothDiscrete ℤ Y) (m : ℕ)
    (hH : Subsingleton (continuousCohomology (m + 1)
      (TopRep.res (shLocalGaloisSubgroup R Ω K hRV).subtype Y))) :
    Subsingleton (((shSitePoint R Ω).sheafFiber (A := AddCommGrpCat.{u})).obj
      ((genericHigherDirectImage R K (m + 1)).obj (galoisSheaf K Y))) := by
  let _ := shFracAlgebra R Ω K hRV
  let Φ := shSitePoint R Ω; let H := shLocalGaloisSubgroup R Ω K hRV
  let YH := TopRep.res H.subtype Y
  let P := (genericBaseChange R K).op ⋙ (galoisSheaf K Y).cohomologyPresheaf (m + 1)
  let eSt : (Φ.sheafFiber (A := AddCommGrpCat.{u})).obj
      ((genericHigherDirectImage R K (m + 1)).obj (galoisSheaf K Y)) ≅
      (Φ.presheafFiber (A := AddCommGrpCat.{u})).obj P :=
    (Φ.sheafFiber (A := AddCommGrpCat.{u})).mapIso
      ((genericBaseChange R K).sheafHigherDirectImageObjIsoSheafify
        (specScheme R).smallEtaleTopology (specScheme K).smallEtaleTopology
        (galoisSheaf K Y) (m + 1)) ≪≫
    (Φ.presheafToSheafCompSheafFiberIso AddCommGrpCat.{u}).app P
  have hsubP : Subsingleton ((Φ.presheafFiber (A := AddCommGrpCat.{u})).obj P) := by
    refine subsingleton_iff.mpr fun a b ↦ sub_eq_zero.mp ?_
    obtain ⟨U, u, β, hβ⟩ := Φ.toPresheafFiber_jointly_surjective (P := P) (a - b)
    rw [← hβ]
    obtain ⟨B, i, _, hiU, hiu⟩ := exists_affineChartNbhd R Ω U u
    let fBU : nbhdToEtale B ⟶ U := MorphismProperty.Over.homMk i hiU
    have hfBU : Φ.fiber.map fBU (nbhdFiberPt B) = u := Over.OverMorphism.ext hiu
    let βB := P.map fBU.op β; let VB := (genericBaseChange R K).obj (nbhdToEtale B)
    have _ : Mono (galoisResolutionAug K Y) := mono_galoisResolutionAug K Y
    obtain ⟨sB, hsB_d, hβB_eq⟩ := Sheaf.H'.resolutionClass_surjective (galoisResolutionAug K Y)
      (galoisResolutionAug_comp_d K Y) (exact_galoisResolutionAug K Y hY)
      (exactAt_galoisResolution K Y hY) VB
      (fun j k ↦ subsingleton_h'_succ_galoisResolution K Y hY VB j k) βB
    let uB := uNbhd R Ω K hRV B; let y₀ : (TopRep.resolution'X Y (m + 1)).V := sB.1 uB
    have hy₀_inv (h : H) : (TopRep.resolution'X Y (m + 1)).ρ h.1 y₀ = y₀ :=
      (sB.2 h.1 uB).symm.trans (congrArg sB.1 (uNbhd_fixed_H R Ω K hRV B h.2))
    have hy₀_d : (TopRep.d Y (m + 2)).hom y₀ = 0 := by
      have hd_eq : (galoisResolution K Y).d (m + 1) (m + 1 + 1) =
          (galoisSheafFunctor K).map (TopRep.d Y (m + 2)) := galoisResolution_d K Y (m + 1)
      rw [hd_eq] at hsB_d
      exact congrArg (fun k : galoisSheafSections K _ VB ↦ k.1 uB) hsB_d
    let resMap (n : ℕ) :=
      ContinuousCohomology.resolutionMap (ContinuousMonoidHom.subgroupSubtype H) (𝟙 YH) n
    let r₀ : (TopRep.homogeneousCochains YH).X (m + 1) :=
      ⟨(resMap (m + 2)).hom y₀, fun h ↦
        (topRepHom_comm (resMap (m + 2)) h y₀).symm.trans
          (congrArg (resMap (m + 2)).hom (hy₀_inv h))⟩
    have hr₀_d : ((TopRep.homogeneousCochains YH).d (m + 1) (m + 2)).hom r₀ = 0 := Subtype.ext (by
      have hcomm := TauCeti.ContinuousCohomology.resolutionMap_d_apply
        (ContinuousMonoidHom.subgroupSubtype H) (𝟙 YH) (m + 2) y₀
      exact (TopRep.homogeneousCochains.d_apply YH (m + 1) r₀).trans
        (hcomm.trans ((congrArg (resMap (m + 3)).hom hy₀_d).trans
          (topRep_hom_zero (resMap (m + 3))))))
    obtain ⟨c, hc⟩ := (TopRep.cochainClass_eq_cochainClass_iff (X := YH) (n := m + 1) rfl hr₀_d
      (map_zero _)).mp (hH.elim _ _)
    rw [sub_zero] at hc
    obtain ⟨C_inv, hC_inv, hC_res⟩ :=
      ContinuousCohomology.exists_mem_invariants_resolutionMap_subgroupSubtype_eq hY
        (InfiniteGalois.fixingSubgroup_isClosed (shFracEmb R Ω K hRV).fieldRange) m c.2
    let y' := y₀ - (TopRep.d Y (m + 1)).hom C_inv
    have hy'_inv (h : H) : (TopRep.resolution'X Y (m + 1)).ρ h.1 y' = y' := by
      rw [topRep_ρ_sub, hy₀_inv h]
      have hc' := topRepHom_comm (TopRep.d Y (m + 1)) h.1 C_inv
      change _ - (TopRep.resolution'X Y (m + 1)).ρ h.1 _ = _; rw [← hc', hC_inv h.1]
    have hy'_d : (TopRep.d Y (m + 2)).hom y' = 0 := by
      have hd0 : (TopRep.d Y (m + 2)).hom ((TopRep.d Y (m + 1)).hom C_inv) = 0 :=
        congrArg (fun φ ↦ TopRep.Hom.hom φ C_inv) (TopRep.d_comp_d Y (m + 1))
      rw [topRep_hom_sub, hy₀_d, hd0, sub_self]
    have hy'_res : (resMap (m + 2)).hom y' = 0 := by
      have hcomm := TauCeti.ContinuousCohomology.resolutionMap_d_apply
        (ContinuousMonoidHom.subgroupSubtype H) (𝟙 YH) (m + 1) C_inv
      have hcd : (TopRep.d YH (m + 1)).hom c.1 = (resMap (m + 2)).hom y₀ :=
        (TopRep.homogeneousCochains.d_apply YH m c).symm.trans (congrArg Subtype.val hc).symm
      rw [topRep_hom_sub, ← hcomm,
        show (resMap (m + 1)).hom C_inv = c.1 from hC_res, hcd, sub_self]
    obtain ⟨t₁, ht₁_inv, ht₁_d⟩ := exists_d_eq_of_res_eq_zero
      (InfiniteGalois.fixingSubgroup_isClosed (shFracEmb R Ω K hRV).fieldRange) Y hY m y'
      hy'_inv hy'_d hy'_res
    let t₀ := C_inv + t₁
    have ht₀_inv (h : H) : (TopRep.resolution'X Y m).ρ h.1 t₀ = t₀ := by
      change (TopRep.resolution'X Y m).ρ h.1 (C_inv + t₁) = _
      rw [topRep_ρ_add, hC_inv h.1, ht₁_inv h]
    have ht₀_d : (TopRep.d Y (m + 1)).hom t₀ = y₀ := by
      change (TopRep.d Y (m + 1)).hom (C_inv + t₁) = _
      rw [topRep_hom_add, ht₁_d]; exact add_sub_cancel _ _
    let Stab := localStabSubgroup (TopRep.resolution'X Y m) t₀
    let E' := IntermediateField.fixedField Stab
    have hfix' : E'.fixingSubgroup = Stab := InfiniteGalois.fixingSubgroup_fixedField
      ⟨Stab, Subgroup.isClosed_of_isOpen Stab ((hY.resolutionX (m + 1)).stabilizer_isOpen t₀)⟩
    have _ : FiniteDimensional K E' := (InfiniteGalois.isOpen_iff_finite E').1
      (hfix' ▸ (hY.resolutionX (m + 1)).stabilizer_isOpen t₀)
    have hE'_le : ∀ e ∈ E', e ∈ (shFracEmb R Ω K hRV).fieldRange := fun e he ↦
      ((InfiniteGalois.fixedField_fixingSubgroup (shFracEmb R Ω K hRV).fieldRange).symm ▸
        IntermediateField.fixedField_antitone (fun σ hσ ↦ ht₀_inv ⟨σ, hσ⟩) : E' ≤ _) he
    obtain ⟨C, gBC, D, gCD, hstabC, horbD⟩ := exists_nbhd_orbit_kill R Ω K hRV B E' hE'_le
    let fDB : nbhdToEtale D ⟶ nbhdToEtale B := nbhdHomToEtale gCD ≫ nbhdHomToEtale gBC
    let VD := (genericBaseChange R K).obj (nbhdToEtale D)
    let jDB := (genericBaseChange R K).map fDB
    have hstabC' : ∀ σ, fieldFiberSmul K _ σ (uNbhd R Ω K hRV C) = uNbhd R Ω K hRV C →
        (TopRep.resolution'X Y m).ρ σ t₀ = t₀ := fun σ hσ ↦ (hfix' ▸ hstabC σ hσ : σ ∈ Stab)
    let tC := galoisOrbitSection K ((genericBaseChange R K).obj (nbhdToEtale C))
      (uNbhd R Ω K hRV C) t₀ hstabC'
    let tD : ((galoisResolution K Y).X m).obj.obj (op VD) :=
      (((galoisResolution K Y).X m).obj.map
        ((genericBaseChange R K).map (nbhdHomToEtale gCD)).op).hom tC
    have hdtD : (((galoisResolution K Y).d m (m + 1)).hom.app (op VD)).hom tD =
        (((galoisResolution K Y).X (m + 1)).obj.map jDB.op).hom sB := by
      apply Subtype.ext; funext v; obtain ⟨σ, hσ⟩ := horbD v
      have htCv :
          tC.1 ((fieldPoint K).fiber.map ((genericBaseChange R K).map (nbhdHomToEtale gCD)) v) =
          (TopRep.resolution'X Y m).ρ σ t₀ := by
        rw [hσ, tC.2 σ _]; classical
        change (TopRep.resolution'X Y m).ρ σ
          (if h : ∃ τ, fieldFiberSmul K _ τ (uNbhd R Ω K hRV C) = uNbhd R Ω K hRV C
           then (TopRep.resolution'X Y m).ρ h.choose t₀ else 0) = _
        have hex : ∃ τ, fieldFiberSmul K _ τ (uNbhd R Ω K hRV C) = uNbhd R Ω K hRV C :=
          ⟨1, fieldFiberSmul_one K _ _⟩
        simp only [hex, dite_true]; rw [hstabC' hex.choose hex.choose_spec]
      have hLHS : ((((galoisResolution K Y).d m (m + 1)).hom.app (op VD)).hom tD).1 v =
          (TopRep.resolution'X Y (m + 1)).ρ σ y₀ := by
        have hd_eq : (galoisResolution K Y).d m (m + 1) =
            (galoisSheafFunctor K).map (TopRep.d Y (m + 1)) := galoisResolution_d K Y m
        have heval : ((((galoisResolution K Y).d m (m + 1)).hom.app (op VD)).hom tD).1 v =
            (TopRep.d Y (m + 1)).hom (tC.1 ((fieldPoint K).fiber.map
              ((genericBaseChange R K).map (nbhdHomToEtale gCD)) v)) :=
          congrArg (fun φ : (galoisResolution K Y).X m ⟶ (galoisResolution K Y).X (m + 1) ↦
            ((φ.hom.app (op VD)).hom tD).1 v) hd_eq
        rw [heval, htCv]
        exact (topRepHom_comm (TopRep.d Y (m + 1)) σ t₀).trans (congrArg _ ht₀_d)
      have hRHS : ((((galoisResolution K Y).X (m + 1)).obj.map jDB.op).hom sB).1 v =
          (TopRep.resolution'X Y (m + 1)).ρ σ y₀ := by
        have hcomp : (fieldPoint K).fiber.map jDB v =
            (fieldPoint K).fiber.map ((genericBaseChange R K).map (nbhdHomToEtale gBC))
              ((fieldPoint K).fiber.map ((genericBaseChange R K).map (nbhdHomToEtale gCD)) v) := by
          dsimp only [jDB, fDB]; rw [Functor.map_comp]
          exact ConcreteCategory.congr_hom ((fieldPoint K).fiber.map_comp _ _) v
        change sB.1 ((fieldPoint K).fiber.map jDB v) = _
        rw [hcomp, hσ, fieldFiberSmul_map, uNbhd_naturality R Ω K hRV gBC, sB.2 σ uB]
      exact hLHS.trans hRHS.symm
    have hβD_zero : P.map fDB.op βB = 0 := by
      have hnat := Sheaf.H'.cohomologyPresheaf_map_resolutionClass (galoisResolutionAug K Y)
        (galoisResolutionAug_comp_d K Y) (exact_galoisResolutionAug K Y hY)
        (exactAt_galoisResolution K Y hY) VB jDB sB hsB_d
      change ((galoisSheaf K Y).cohomologyPresheaf (m + 1)).map jDB.op βB = 0
      rw [← hβB_eq, hnat, Sheaf.H'.resolutionClass_succ_eq_zero_iff]
      · exact ⟨tD, hdtD⟩
      · exact fun j k ↦ subsingleton_h'_succ_galoisResolution K Y hY VD j k
    have hfDU : Φ.fiber.map (fDB ≫ fBU) (nbhdFiberPt D) = u := by
      rw [Φ.fiber.map_comp, Φ.fiber.map_comp]
      change Φ.fiber.map fBU (Φ.fiber.map (nbhdHomToEtale gBC)
        (Φ.fiber.map (nbhdHomToEtale gCD) (nbhdFiberPt D))) = u
      rw [nbhdHomToEtale_fiber, nbhdHomToEtale_fiber, hfBU]
    have hw := ConcreteCategory.congr_hom (Φ.toPresheafFiber_w (fDB ≫ fBU) (nbhdFiberPt D) P) β
    rw [hfDU] at hw
    have hzero' : (P.map (fDB ≫ fBU).op).hom β = 0 := by
      rw [op_comp, P.map_comp, ConcreteCategory.comp_apply]; exact hβD_zero
    exact hw.symm.trans ((congrArg _ hzero').trans
      (map_zero (Φ.toPresheafFiber (nbhdToEtale D) (nbhdFiberPt D) P).hom))
  exact (AddEquiv.ofBijective eSt.hom.hom
    (ConcreteCategory.bijective_of_isIso eSt.hom)).injective.subsingleton

end HigherDirectImageVanish

private lemma shDVR_finExt_units_pow
    (V : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [HenselianLocalRing V]
    [IsSepClosed (IsLocalRing.ResidueField V)]
    (L : Type u) [Field L] [Algebra V L] [IsFractionRing V L]
    (M : Type u) [Field M] [Algebra L M] [FiniteDimensional L M] [Algebra.IsSeparable L M]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : V)) (hndvd : ¬ ℓ ∣ Module.finrank L M)
    {π : V} (hπ : Irreducible π) (x : Mˣ) :
    ∃ (c : ℤ) (y : Mˣ), x = (Units.mk0 (algebraMap L M (algebraMap V L π)) (by
      rw [ne_eq, map_eq_zero]; exact fun h0 ↦
        hπ.ne_zero (IsFractionRing.injective V L (h0.trans (map_zero _).symm)))) ^ c * y ^ ℓ := by
  have hp : ℓ.Prime := Fact.out
  have hπne : algebraMap V L π ≠ 0 := fun h0 ↦
    hπ.ne_zero (IsFractionRing.injective V L (h0.trans (map_zero _).symm))
  let _ : Algebra V M := ((algebraMap L M).comp (algebraMap V L)).toAlgebra
  have _ : IsScalarTower V L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let VM := integralClosure V M
  have hDedVM : IsDedekindDomain VM := integralClosure.isDedekindDomain V L M
  have _ : Module.Finite V VM := IsIntegralClosure.finite V L M VM
  have _ : IsLocalRing VM := integralClosure.isLocalRing V M
  have hlocal : ∀ a : V, IsUnit (algebraMap V VM a) → IsUnit a := fun a ha ↦ by
    obtain ⟨inv, hinv⟩ := ha.exists_right_inv
    have ha0 : algebraMap V L a ≠ 0 := fun h0 ↦ zero_ne_one <| by
      have h1 : algebraMap V VM a = 0 := Subtype.ext (by
        change algebraMap L M (algebraMap V L a) = 0; rw [h0, map_zero])
      rw [h1, zero_mul] at hinv; exact hinv
    have hinvL : (inv.1 : M) = algebraMap L M (algebraMap V L a)⁻¹ :=
      mul_left_cancel₀ (a := algebraMap L M (algebraMap V L a))
        (by rw [ne_eq, map_eq_zero]; exact ha0)
        (by rw [← map_mul, mul_inv_cancel₀ ha0, map_one]; exact congrArg Subtype.val hinv)
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (isIntegral_algebraMap_iff (R := V) (B := M).mp (hinvL ▸ inv.2))
    exact isUnit_iff_exists_inv.mpr ⟨w, IsFractionRing.injective V L (by
      rw [map_mul, hw, map_one, mul_inv_cancel₀ ha0])⟩
  have hnotField : ¬ IsField VM := fun hf ↦ by
    have hπM0 : algebraMap V VM π ≠ 0 := fun h0 ↦ hπne ((algebraMap L M).injective
      ((congrArg Subtype.val h0 : algebraMap L M (algebraMap V L π) = 0).trans (map_zero _).symm))
    obtain ⟨inv, hinv⟩ := hf.mul_inv_cancel hπM0
    exact hπ.not_isUnit (hlocal π (isUnit_iff_exists_inv.mpr ⟨inv, hinv⟩))
  have _ : IsDiscreteValuationRing VM :=
    ((IsDiscreteValuationRing.TFAE (R := VM) hnotField).out 1 3).mpr hDedVM
  have _ : HenselianLocalRing VM := HenselianLocalRing.of_finite V VM
  have _ : IsLocalHom (algebraMap V VM) := ⟨hlocal⟩
  let _ : Algebra (IsLocalRing.ResidueField V) (IsLocalRing.ResidueField VM) :=
    (IsLocalRing.ResidueField.map (algebraMap V VM)).toAlgebra
  have _ : Algebra.IsIntegral (IsLocalRing.ResidueField V) (IsLocalRing.ResidueField VM) :=
    ⟨fun y ↦ by
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y; obtain ⟨p, hpm, hpe⟩ := b.2
    have hpeVM : Polynomial.eval₂ (algebraMap V VM) b p = 0 := Subtype.ext
      ((Polynomial.hom_eval₂ p (algebraMap V VM) (algebraMap VM M) b).trans hpe)
    refine ⟨p.map (IsLocalRing.residue V), hpm.map _, ?_⟩
    have hsq : (algebraMap (IsLocalRing.ResidueField V) (IsLocalRing.ResidueField VM)).comp
        (IsLocalRing.residue V) = (IsLocalRing.residue VM).comp (algebraMap V VM) :=
      RingHom.ext (IsLocalRing.ResidueField.map_residue (algebraMap V VM))
    rw [Polynomial.eval₂_map, hsq, ← Polynomial.hom_eval₂, hpeVM, map_zero]⟩
  have _ : Algebra.IsAlgebraic (IsLocalRing.ResidueField V) (IsLocalRing.ResidueField VM) :=
    Algebra.IsIntegral.isAlgebraic
  have _ : IsSepClosed (IsLocalRing.ResidueField VM) :=
    Algebra.IsAlgebraic.isSepClosed (F := IsLocalRing.ResidueField V)
      (E := IsLocalRing.ResidueField VM)
  have hℓVM : IsUnit (ℓ : VM) := by simpa only [map_natCast] using hℓ.map (algebraMap V VM)
  have hunitPow (u : VMˣ) : ∃ w : VMˣ, w ^ ℓ = u := by
    have hℓres : ((ℓ : ℕ) : IsLocalRing.ResidueField VM) ≠ 0 := by
      simpa only [map_natCast] using (hℓVM.map (IsLocalRing.residue VM)).ne_zero
    have hures : IsLocalRing.residue VM u.1 ≠ 0 := (u.isUnit.map (IsLocalRing.residue VM)).ne_zero
    obtain ⟨y₀, hy₀⟩ := IsSepClosed.exists_root
      (Polynomial.X ^ ℓ - Polynomial.C (IsLocalRing.residue VM u.1))
      (by rw [Polynomial.degree_X_pow_sub_C hp.pos]; exact_mod_cast hp.ne_zero)
      (Polynomial.separable_X_pow_sub_C _ hℓres hures)
    have hy₀pow : y₀ ^ ℓ = IsLocalRing.residue VM u.1 := by simpa [sub_eq_zero] using hy₀
    obtain ⟨x₀, hx₀res⟩ := IsLocalRing.residue_surjective y₀
    have hx₀u : IsUnit x₀ := IsLocalRing.notMem_maximalIdeal.mp fun hm ↦ hures <| by
      rw [← hy₀pow, ← hx₀res, (IsLocalRing.residue_eq_zero_iff (x := x₀)).mpr hm,
        zero_pow hp.ne_zero]
    obtain ⟨w, hw, _⟩ := HenselianLocalRing.exists_pow_eq_of_residue_pow_eq hℓVM (u := u.1) hx₀u
      (hx₀res.symm ▸ hy₀pow)
    exact ⟨((isUnit_pow_iff hp.ne_zero).mp (hw ▸ u.isUnit)).unit, Units.ext hw⟩
  obtain ⟨πM, hπM⟩ := IsDiscreteValuationRing.exists_irreducible VM
  have _ : IsFractionRing VM M := IsIntegralClosure.isFractionRing_of_finite_extension V L M VM
  have hπM_alg : algebraMap V VM π ≠ 0 := fun h0 ↦ hπne ((algebraMap L M).injective
    ((congrArg Subtype.val h0 : algebraMap L M (algebraMap V L π) = 0).trans (map_zero _).symm))
  obtain ⟨k, hassoc0⟩ := IsDiscreteValuationRing.associated_pow_irreducible hπM_alg hπM
  obtain ⟨u₀, hu₀⟩ := hassoc0.symm
  have hkdvd : k ∣ Module.finrank L M := by
    have hnorm := congrArg (Algebra.norm L) (show algebraMap L M (algebraMap V L π) =
        (algebraMap VM M πM) ^ k * algebraMap VM M u₀.1 by rw [← map_pow, ← map_mul, hu₀]; rfl)
    rw [Algebra.norm_algebraMap, map_mul, map_pow] at hnorm
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm L πM.2)
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm L u₀.1.2)
    obtain ⟨w', hw'⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm L u₀⁻¹.1.2)
    have haddw : IsDiscreteValuationRing.addVal V w = 0 := (add_eq_zero.mp (by
      rw [← AddValuation.map_mul, show w * w' = 1 from IsFractionRing.injective V L (by
        rw [map_mul, hw, hw', ← map_mul, map_one]
        change Algebra.norm L (algebraMap VM M (u₀.1 * u₀⁻¹.1)) = 1
        rw [Units.mul_inv, map_one, map_one]), AddValuation.map_one])).1
    have hV_eq : π ^ Module.finrank L M = c ^ k * w :=
      IsFractionRing.injective V L (by rw [map_pow, map_mul, map_pow, hc, hw, hnorm]; rfl)
    have hval := congrArg (IsDiscreteValuationRing.addVal V) hV_eq
    rw [AddValuation.map_pow, AddValuation.map_mul, AddValuation.map_pow,
      IsDiscreteValuationRing.addVal_uniformizer hπ, haddw, add_zero,
      nsmul_eq_mul, mul_one, nsmul_eq_mul] at hval
    have hc0 : c ≠ 0 := fun h0 ↦ pow_ne_zero _ hπ.ne_zero (hV_eq.trans (by
      have hk0 : k ≠ 0 := fun hk ↦ by
        subst hk; rw [pow_zero, one_mul] at hu₀; exact hπ.not_isUnit (hlocal π (hu₀ ▸ u₀.isUnit))
      rw [h0, zero_pow hk0, zero_mul]))
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp
      ((IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr hc0)
    rw [← hm] at hval; exact ⟨m, Nat.cast_injective
      (show (Module.finrank L M : ℕ∞) = ((k * m : ℕ) : ℕ∞) by rw [Nat.cast_mul]; exact hval)⟩
  have hcop : Nat.Coprime k ℓ := (hp.coprime_iff_not_dvd.mpr fun h ↦ hndvd (h.trans hkdvd)).symm
  obtain ⟨num, den, hden, hfrac⟩ := IsFractionRing.div_surjective (A := VM) x.1
  have hnum0 : num ≠ 0 := fun h0 ↦ x.ne_zero (by rw [← hfrac, h0, map_zero, zero_div])
  obtain ⟨n₁, hassoc1⟩ := IsDiscreteValuationRing.associated_pow_irreducible hnum0 hπM
  obtain ⟨u₁, hu₁⟩ := hassoc1.symm
  obtain ⟨n₂, hassoc2⟩ :=
    IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.ne_zero hden) hπM
  obtain ⟨u₂, hu₂⟩ := hassoc2.symm
  let ιVM := (algebraMap VM M).toMonoidHom
  let πMM : Mˣ := Units.mk0 (algebraMap VM M πM)
    ((map_ne_zero_iff _ (IsFractionRing.injective VM M)).mpr hπM.ne_zero)
  let πLM : Mˣ :=
    Units.mk0 (algebraMap L M (algebraMap V L π)) (by rw [ne_eq, map_eq_zero]; exact hπne)
  have hπLM_eq : πLM = πMM ^ (k : ℤ) * Units.map ιVM u₀ := Units.ext (by
    change algebraMap L M (algebraMap V L π) = algebraMap VM M πM ^ k * algebraMap VM M u₀.1
    rw [← map_pow, ← map_mul, hu₀]; rfl)
  have hx_eq : x = πMM ^ ((n₁ : ℤ) - n₂) * Units.map ιVM (u₁ * u₂⁻¹) := Units.ext (by
    rw [← hfrac, ← hu₁, ← hu₂, map_mul, map_mul, map_pow, map_pow, Units.val_mul, zpow_sub,
      zpow_natCast, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val, Units.coe_map]
    change (algebraMap VM M πM ^ n₁ * algebraMap VM M u₁.1) /
        (algebraMap VM M πM ^ n₂ * algebraMap VM M u₂.1) =
      algebraMap VM M πM ^ n₁ * (algebraMap VM M πM ^ n₂)⁻¹ * algebraMap VM M (u₁.1 * (u₂⁻¹).1)
    rw [map_mul, show algebraMap VM M (u₂⁻¹).1 = (algebraMap VM M u₂.1)⁻¹ from
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one]), div_eq_mul_inv,
      mul_inv]; ring)
  let d : ℤ := (n₁ : ℤ) - n₂; let a : ℤ := Int.gcdA k ℓ; let b : ℤ := Int.gcdB k ℓ
  have hbez : (k : ℤ) * a + (ℓ : ℤ) * b = 1 := by
    have h := Int.gcd_eq_gcd_ab (k : ℤ) (ℓ : ℤ)
    rw [Int.gcd_natCast_natCast, hcop.gcd_eq_one, Nat.cast_one] at h; exact h.symm
  obtain ⟨w, hw⟩ := hunitPow (u₁ * u₂⁻¹ * u₀ ^ (-(d * a)))
  refine ⟨d * a, Units.map ιVM w * πMM ^ (d * b), ?_⟩
  change x = πLM ^ (d * a) * (Units.map ιVM w * πMM ^ (d * b)) ^ ℓ
  rw [hx_eq, hπLM_eq, mul_zpow, mul_pow, ← zpow_mul, ← map_pow, hw, map_mul, map_mul, map_zpow,
    ← zpow_natCast (πMM ^ (d * b)), ← zpow_mul,
    show (n₁ : ℤ) - n₂ = (k : ℤ) * (d * a) + (d * b) * (ℓ : ℤ) by
      dsimp only [d]; linear_combination -d * hbez,
    zpow_add, zpow_neg, map_mul (Units.map ιVM) u₁ u₂⁻¹]
  have hc : (Units.map ιVM) u₀ ^ (d * a) * ((Units.map ιVM) u₀ ^ (d * a))⁻¹ = 1 := mul_inv_cancel _
  calc _ = πMM ^ ((k : ℤ) * (d * a)) * 1 * πMM ^ (d * b * (ℓ : ℤ)) *
            ((Units.map ιVM) u₁ * (Units.map ιVM) u₂⁻¹) := by rw [mul_one]
    _ = πMM ^ ((k : ℤ) * (d * a)) *
          ((Units.map ιVM) u₀ ^ (d * a) * ((Units.map ιVM) u₀ ^ (d * a))⁻¹) *
            πMM ^ (d * b * (ℓ : ℤ)) * ((Units.map ιVM) u₁ * (Units.map ιVM) u₂⁻¹) := by rw [hc]
    _ = _ := by ac_rfl

private lemma shDVR_not_isOfFinOrder
    (V : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (L : Type u) [Field L] [Algebra V L] [IsFractionRing V L]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : V)) {π : V} (hπ : Irreducible π)
    {P : Subgroup (AbsoluteGaloisGroup L)} (hP : IsProPSylow ℓ P)
    {a : P} (hgen_a : (Subgroup.closure ({a} : Set P)).topologicalClosure = ⊤) :
    ¬ IsOfFinOrder a := fun hfin ↦ by
  classical
  have hp : ℓ.Prime := Fact.out
  have hℓL : IsUnit (ℓ : L) := by simpa only [map_natCast] using hℓ.map (algebraMap V L)
  have hπne : algebraMap V L π ≠ 0 := fun h0 ↦
    hπ.ne_zero (IsFractionRing.injective V L (h0.trans (map_zero _).symm))
  let E : IntermediateField L (SeparableClosure L) := IntermediateField.fixedField P
  have hEfix : E.fixingSubgroup = P := InfiniteGalois.fixingSubgroup_fixedField ⟨P, hP.isClosed⟩
  obtain ⟨k, efin, -⟩ :=
    hP.isProP.exists_continuousMulEquiv_multiplicative_zmod_pow_of_isOfFinOrder hgen_a hfin
  have hcardP : Nat.card P = ℓ ^ k := by
    rw [Nat.card_congr efin.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have _ : Finite P := Nat.finite_of_card_ne_zero (hcardP ▸ pow_ne_zero k hp.ne_zero)
  let _ : Fintype P := Fintype.ofFinite P
  obtain ⟨α, hα⟩ := exists_pow_eq_units_map (by rw [Nat.cast_pow]; exact hℓL.pow (k + 1))
    (Units.mk0 (algebraMap V L π) hπne)
  have hα_eq : (α : SeparableClosure L) ^ (ℓ ^ (k + 1)) =
      algebraMap L (SeparableClosure L) (algebraMap V L π) := by
    simpa using congrArg (fun u : (SeparableClosure L)ˣ ↦ (u : SeparableClosure L)) hα
  let β : SeparableClosure L := ∏ σ : P, σ.1 (α : SeparableClosure L)
  have hβE : β ∈ E := fun σ ↦ by
    change σ.1 (∏ τ : P, τ.1 _) = ∏ τ : P, τ.1 _
    rw [map_prod]; exact Fintype.prod_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl
  have hβpow :
      β ^ (ℓ ^ (k + 1)) = (algebraMap L (SeparableClosure L) (algebraMap V L π)) ^ (ℓ ^ k) := by
    dsimp only [β]; rw [← Finset.prod_pow]
    exact (Finset.prod_congr rfl fun σ _ ↦ by rw [← map_pow, hα_eq, AlgEquiv.commutes]).trans
      (by rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcardP])
  let M : IntermediateField L (SeparableClosure L) := IntermediateField.adjoin L {β}
  have hME : M ≤ E := IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact hβE)
  have _ : FiniteDimensional L M := IntermediateField.finiteDimensional_adjoin fun _ hz ↦
    (Set.mem_singleton_iff.mp hz) ▸ Algebra.IsIntegral.isIntegral _
  have hndvdM : ¬ ℓ ∣ Module.finrank L M := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index (L := M)]
    exact hP.not_dvd_index_of_le ⟨M.fixingSubgroup, M.fixingSubgroup_isOpen⟩
      (hEfix ▸ IntermediateField.fixingSubgroup_antitone hME)
  let _ : Algebra V M := ((algebraMap L M).comp (algebraMap V L)).toAlgebra
  have _ : IsScalarTower V L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let βM : M := ⟨β, IntermediateField.subset_adjoin L _ (Set.mem_singleton _)⟩
  have hβM_pow : βM ^ (ℓ ^ (k + 1)) = (algebraMap L M (algebraMap V L π)) ^ (ℓ ^ k) :=
    Subtype.ext hβpow
  have hβM_int : IsIntegral V βM := ⟨Polynomial.X ^ (ℓ ^ (k + 1)) - Polynomial.C (π ^ (ℓ ^ k)),
    Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hp.ne_zero), by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero, map_pow]
      exact hβM_pow⟩
  obtain ⟨b₀, hb₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm L hβM_int)
  have hV_eq : b₀ ^ (ℓ ^ (k + 1)) = π ^ (ℓ ^ k * Module.finrank L M) :=
    IsFractionRing.injective V L (by
      rw [map_pow, map_pow, hb₀, ← map_pow, hβM_pow, map_pow, Algebra.norm_algebraMap, ← pow_mul,
        mul_comm])
  have hval := congrArg (IsDiscreteValuationRing.addVal V) hV_eq
  rw [AddValuation.map_pow, AddValuation.map_pow, IsDiscreteValuationRing.addVal_uniformizer hπ,
    nsmul_eq_mul, nsmul_eq_mul, mul_one] at hval
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ pow_ne_zero _ hπ.ne_zero
    (hV_eq.symm.trans (by rw [h0, zero_pow (pow_ne_zero _ hp.ne_zero)]))
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp
    ((IsDiscreteValuationRing.addVal_eq_top_iff).not.mpr hb₀_ne)
  rw [← hm] at hval
  have hnat : ℓ ^ (k + 1) * m = ℓ ^ k * Module.finrank L M := Nat.cast_injective
    (show ((ℓ ^ (k + 1) * m : ℕ) : ℕ∞) = ((ℓ ^ k * Module.finrank L M : ℕ) : ℕ∞) by
      rw [Nat.cast_mul]; exact hval)
  exact hndvdM ⟨m, (Nat.mul_left_cancel (pow_pos hp.pos k)
    (by rw [← mul_assoc, ← pow_succ, hnat])).symm⟩

/-- **Local cohomological dimension of strictly Henselian DVRs**: for any strictly Henselian
discrete valuation ring `V` with fraction field `L` and any prime `ℓ` invertible in `V`,
`cd_ℓ(Gal(L^s / L)) ≤ 1`. -/
theorem cohomologicalDimensionAt_strictHenselDVR_frac_le_one
    (V : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [HenselianLocalRing V]
    [IsSepClosed (IsLocalRing.ResidueField V)]
    (L : Type u) [Field L] [Algebra V L] [IsFractionRing V L]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : V)) :
    cohomologicalDimensionAt.{u} ℓ (AbsoluteGaloisGroup L) ≤ 1 := by
  have hp : ℓ.Prime := Fact.out
  have hℓL : IsUnit (ℓ : L) := by simpa only [map_natCast] using hℓ.map (algebraMap V L)
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hπne : algebraMap V L π ≠ 0 := fun h0 ↦
    hπ.ne_zero (IsFractionRing.injective V L (h0.trans (map_zero _).symm))
  obtain ⟨P, hP⟩ := exists_isProPSylow ℓ (AbsoluteGaloisGroup L)
  rw [hP.cohomologicalDimensionAt_eq]
  have hPc : IsClosed (P : Set (AbsoluteGaloisGroup L)) := hP.isClosed
  have hPp : IsProP ℓ P := hP.isProP
  let E : IntermediateField L (SeparableClosure L) := IntermediateField.fixedField P
  have hEfix : E.fixingSubgroup = P := InfiniteGalois.fixingSubgroup_fixedField ⟨P, hPc⟩
  let πE : Eˣ :=
    Units.mk0 (algebraMap L E (algebraMap V L π)) (by rw [ne_eq, map_eq_zero]; exact hπne)
  have hfpcq : Function.Surjective
      (fun k : Fin ℓ ↦ (QuotientGroup.mk (πE ^ k.1) : powerClassQuotient Eˣ ℓ)) := by
    intro q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    let M : IntermediateField L (SeparableClosure L) :=
      IntermediateField.adjoin L ({(x.1 : SeparableClosure L)} : Set (SeparableClosure L))
    have hME : M ≤ E := IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact x.1.2)
    have _ : FiniteDimensional L M := IntermediateField.finiteDimensional_adjoin fun _ hz ↦
      (Set.mem_singleton_iff.mp hz) ▸ Algebra.IsIntegral.isIntegral _
    have hndvd : ¬ ℓ ∣ Module.finrank L M := by
      rw [IntermediateField.finrank_eq_fixingSubgroup_index (L := M)]
      exact hP.not_dvd_index_of_le ⟨M.fixingSubgroup, M.fixingSubgroup_isOpen⟩
        (hEfix ▸ IntermediateField.fixingSubgroup_antitone hME)
    let xM : Mˣ := Units.mk0 ⟨x.1, IntermediateField.subset_adjoin L _ (Set.mem_singleton _)⟩
      (fun h0 ↦ x.ne_zero (Subtype.ext (congrArg (fun z : M ↦ (z : SeparableClosure L)) h0)))
    obtain ⟨c, yM, hyM⟩ := shDVR_finExt_units_pow V L M ℓ hℓ hndvd hπ xM
    let ιM := (IntermediateField.inclusion hME).toRingHom.toMonoidHom
    have hx : x = πE ^ c * (Units.map ιM yM) ^ ℓ := by
      have h1 := congrArg (Units.map ιM) hyM; rw [map_mul, map_zpow, map_pow] at h1
      exact (Units.ext rfl : x = Units.map ιM xM).trans (h1.trans (by congr 2))
    have hℓpos : (0 : ℤ) < ℓ := Int.natCast_pos.mpr hp.pos
    let r : ℤ := c % (ℓ : ℤ); let q0 : ℤ := c / (ℓ : ℤ)
    let rn : Fin ℓ := ⟨r.toNat, by
      have := Int.emod_lt_of_pos c hℓpos; have := Int.emod_nonneg c (ne_of_gt hℓpos); omega⟩
    have hc : c = (rn.1 : ℤ) + (ℓ : ℤ) * q0 := by
      have h1 : r + (ℓ : ℤ) * q0 = c := Int.emod_add_mul_ediv c (ℓ : ℤ)
      have h2 : (rn.1 : ℤ) = r := Int.toNat_of_nonneg (Int.emod_nonneg c (ne_of_gt hℓpos))
      omega
    refine ⟨rn, ?_⟩; rw [hx, QuotientGroup.eq, mem_powerSubgroup_iff]
    refine ⟨πE ^ q0 * Units.map ιM yM, ?_⟩
    rw [mul_pow, ← zpow_natCast (πE ^ q0), ← zpow_mul, hc, zpow_add, zpow_natCast,
      mul_comm (ℓ : ℤ)]; group
  have _ : Finite (powerClassQuotient Eˣ ℓ) := Finite.of_surjective _ hfpcq
  have htriv : ∀ (g : P) (x : KummerCoeff L ℓ), g • x = x :=
    smul_kummerCoeff_eq_self_of_isProP hℓL hPp
  let eμ : ZMod ℓ ≃+ KummerCoeff L ℓ := (kummerCoeffAddEquivZMod hℓL).symm
  let homToH1 : (P →ₜ* Multiplicative (ZMod ℓ)) → ContCohomology.H1 P (KummerCoeff L ℓ) :=
    fun χ ↦ ContCohomology.H1pi P (KummerCoeff L ℓ)
      ⟨fun g ↦ eμ (Multiplicative.toAdd (χ g)), ContCohomology.mem_Z1_iff.mpr
        ⟨continuous_of_discreteTopology.comp χ.continuous, fun a b ↦ by
          simp only [htriv, map_mul, toAdd_mul, map_add]; exact add_comm _ _⟩⟩
  have hhom_inj : Function.Injective homToH1 := fun χ₁ χ₂ heq ↦ by
    obtain ⟨m, hm⟩ := ContCohomology.mem_B1_iff.mp ((ContCohomology.H1pi_eq_iff).mp heq)
    ext p; have hp' := hm p; simp only [htriv, sub_self, Pi.sub_apply] at hp'
    exact Multiplicative.toAdd.injective (eμ.injective (sub_eq_zero.mp hp'.symm))
  have hfix_eq : E.val.fieldRange.fixingSubgroup = P := by
    have : E.val.fieldRange = E := by ext x; simp
    rw [this, hEfix]
  have hfin_H1 : Finite (ContCohomology.H1 P (KummerCoeff L ℓ)) :=
    hfix_eq ▸ Finite.of_equiv (Additive (powerClassQuotient Eˣ ℓ))
      (fixingSubgroupKummerEquiv E.val hℓL).toEquiv
  have _ : Finite (P →ₜ* Multiplicative (ZMod ℓ)) := Finite.of_injective homToH1 hhom_inj
  have _ : Finite (continuousZModDual ℓ P) := Finite.of_equiv _ Additive.ofMul
  have hcard_dual : Nat.card (continuousZModDual ℓ P) ≤ ℓ := by
    have h1 := @Nat.card_le_card_of_injective _ _ hfin_H1 homToH1 hhom_inj
    have h2 : Nat.card (ContCohomology.H1 P (KummerCoeff L ℓ)) =
        Nat.card (powerClassQuotient Eˣ ℓ) := by
      rw [← hfix_eq, Nat.card_congr (fixingSubgroupKummerEquiv E.val hℓL).toEquiv.symm,
        Nat.card_congr Additive.toMul]
    exact (Nat.card_congr Additive.toMul).le.trans
      (h1.trans (h2.le.trans ((Nat.card_le_card_of_surjective _ hfpcq).trans_eq (Nat.card_fin ℓ))))
  let d := Module.finrank (ZMod ℓ) (continuousZModDual ℓ P)
  let b := Module.finBasis (ZMod ℓ) (continuousZModDual ℓ P)
  have hd_le : d ≤ 1 := by
    let _ : Fintype (continuousZModDual ℓ P) := Fintype.ofFinite _
    have hcard_eq : Nat.card (continuousZModDual ℓ P) = ℓ ^ d := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod ℓ), ZMod.card]
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (by rwa [pow_one, ← hcard_eq])
  obtain ⟨g, -, hgen, -⟩ := hPp.exists_tendsto_cofinite_topologicallyGenerates_coord_eq
    (b.reindex (Equiv.ulift (α := Fin d)).symm)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd_le with hd0 | hd1
  · have hrange : Set.range g = ∅ :=
      Set.range_eq_empty_iff.mpr ⟨fun x ↦ Fin.elim0 (hd0 ▸ x.down)⟩
    have hbot : (⊥ : Subgroup P) = ⊤ := by
      rw [← hgen, hrange, Subgroup.closure_empty]
      have h1 : IsClosed ({(1 : AbsoluteGaloisGroup L)} : Set _) :=
        @isClosed_singleton _ _ (@T2Space.t1Space _ _ krullTopology_t2) 1
      have hcl : IsClosed ((⊥ : Subgroup P) : Set P) :=
        (show (Subtype.val : P → _) ⁻¹' {1} = (⊥ : Subgroup P) by
          ext x; exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩) ▸
            h1.preimage continuous_subtype_val
      exact (SetLike.coe_injective hcl.closure_eq).symm
    have _ : Subsingleton P := ⟨fun x y ↦ (Subgroup.mem_bot.mp (hbot.symm ▸ trivial : x ∈ ⊥)).trans
      (Subgroup.mem_bot.mp (hbot.symm ▸ trivial : y ∈ ⊥)).symm⟩
    let eBot : P ≃ₜ* (⊥ : Subgroup zHat.{u}) :=
      { toFun := fun _ ↦ 1, invFun := fun _ ↦ 1, left_inv := fun _ ↦ Subsingleton.elim _ _,
        right_inv := fun x ↦ Subtype.ext (Subgroup.mem_bot.mp x.2).symm,
        map_mul' := fun _ _ ↦ by simp, continuous_toFun := continuous_const,
        continuous_invFun := continuous_const }
    exact (cohomologicalDimensionAt_congr eBot).trans_le
      ((cohomologicalDimensionAt_le_of_isClosed isClosed_singleton).trans
        (zHat.cohomologicalDimensionAt_le_one hp.ne_zero))
  · let a : P := g ⟨⟨0, hd1 ▸ Nat.zero_lt_one⟩⟩
    have hgen_a : (Subgroup.closure ({a} : Set P)).topologicalClosure = ⊤ :=
      (Set.ext fun y ↦ ⟨fun ⟨⟨i⟩, hi⟩ ↦ by
        subst hi; exact congrArg g (congrArg ULift.up (Fin.ext (by omega))),
        fun hy ↦ ⟨_, hy.symm⟩⟩ : Set.range g = {a}) ▸ hgen
    obtain ⟨Q, hQ⟩ := exists_isProPSylow ℓ zHat.{u}
    exact (cohomologicalDimensionAt_congr ((hPp.padicPowEquiv hgen_a
      (shDVR_not_isOfFinOrder V L ℓ hℓ hπ hP hgen_a)).symm.trans
        hQ.continuousMulEquivPadicInt.symm)).trans_le
      (hQ.cohomologicalDimensionAt_eq.symm.trans_le
        (zHat.cohomologicalDimensionAt_le_one hp.ne_zero))

/-! ### Ground Witness -/

/-- Closed ground witness on `ℤ[1/3]`: the localization `ℤ[1/3]` is a locally DVR integral
domain. -/
theorem groundWitness_strictHenselPush_specZAway3 :
    let R3 := Localization.Away (3 : ℤ)
    let _ : IsDomain R3 := IsLocalization.isDomain_of_le_nonZeroDivisors R3
      (Submonoid.powers_le.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mpr (by norm_num : (3 : ℤ) ≠ 0)))
    IsLocallyDVR R3 := by
  intro R3 _
  have _ : IsDedekindDomain R3 := IsLocalization.isDedekindDomain ℤ
    (Submonoid.powers_le.mpr
      (mem_nonZeroDivisors_iff_ne_zero.mpr (by norm_num : (3 : ℤ) ≠ 0))) R3
  infer_instance

end

end PaperLib.NumberTheory.Iwasawa.EtaleDim.StrictHenselPush

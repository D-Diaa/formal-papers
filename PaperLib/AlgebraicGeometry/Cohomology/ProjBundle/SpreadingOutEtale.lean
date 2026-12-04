/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.RingTheory.Smooth.NoetherianDescent
public import TauCeti.AlgebraicGeometry.Limits.AffineTransition
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.Sites.Etale.Localization
public import TauCeti.AlgebraicGeometry.Sites.Etale.TopologicalInvariance
public import TauCeti.CategoryTheory.Sites.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.Algebra.Category.Grp.IsSheafFor
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.LinearAction
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import TauCeti.CategoryTheory.Sites.ConstantSheaf
import TauCeti.CategoryTheory.Sites.Point.Category

/-!
# EGA IV §8 Spreading Out, Projective Space Base Change, and Small Étale Functoriality
EGA IV §8 spreading out, the qcqs small étale site, exact étale pullback/pushforward with stalks,
and `ℙ^{N-1}_S` base change and cofiltered limits (EGA IV §8; SGA 4 VII §5; Stacks 01YT). -/
public section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open Category (assoc id_comp comp_id)
open ConcreteCategory (congr_hom)
open IsPullback (of_hasPullback)
open MorphismProperty (of_isPullback)
open TopologicalSpace (Opens)
open QuasiCompact (compactSpace_of_compactSpace)
open Set (range range_comp mem_univ mem_iUnion mem_iUnion₂)
open AddCommGrpCat (ofHom)
open RingHom.EssFiniteType (exists_eq_comp_ι_app_of_isColimit)
open Algebra.FinitePresentation (of_finiteType)
universe u v w
namespace PaperLib.EtaleCohomology
/-! ### 1. EGA IV §8 Algebraic Spreading Out over Filtered Colimits of Rings -/
section AlgebraicSpreadingOut
variable {J : Type u} [SmallCategory J] [IsFiltered J]
  (A : J ⥤ CommRingCat.{u}) (c : Cocone A) (hc : IsColimit c)
include hc
private lemma exists_ringHom_factor_of_finitePresentation {P : Type u} [CommRing P]
    [Algebra.FinitePresentation ℤ P] (g : P →+* c.pt) :
    ∃ (j : J) (φ : P →+* A.obj j), (c.ι.app j).hom.comp φ = g := by
  let mkZ (R : Type u) [CommRing R] : CommRingCat.of (ULift.{u} ℤ) ⟶ CommRingCat.of R :=
    CommRingCat.ofHom ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)
  let α : (Functor.const J).obj (CommRingCat.of (ULift.{u} ℤ)) ⟶ A :=
    ⟨fun j ↦ mkZ (A.obj j), fun _ _ _ ↦ CommRingCat.hom_ext (RingHom.ext fun _ ↦ by simp [mkZ])⟩
  have hf : (mkZ P).hom.FinitePresentation := (show (mkZ P).hom = (algebraMap ℤ P).comp
    (ULift.ringEquiv (R := ℤ)).toRingHom by ext x; simp [mkZ]) ▸
      (RingHom.finitePresentation_algebraMap.mpr inferInstance).comp (.of_bijective
        ULift.ringEquiv.bijective)
  obtain ⟨j, g', -, hg'⟩ := exists_eq_comp_ι_app_of_isColimit _ A α (mkZ P) c hc hf
    (CommRingCat.ofHom g) fun _ ↦ by ext x; simp [mkZ, α]
  exact ⟨j, g'.hom, congrArg CommRingCat.Hom.hom hg'.symm⟩
/-- **EGA IV §8 (algebraic spreading out of finitely presented algebras).** -/
theorem exists_finitePresentation_algEquiv_tensorProduct_of_isColimit (B : Type w) [CommRing B]
    [Algebra c.pt B] [Algebra.FinitePresentation c.pt B] : ∃ (j : J) (Bⱼ : Type u) (_ : CommRing Bⱼ)
    (_ : Algebra (A.obj j) Bⱼ), Algebra.FinitePresentation (A.obj j) Bⱼ ∧
    let : Algebra (A.obj j) c.pt := (c.ι.app j).hom.toAlgebra
    Nonempty (B ≃ₐ[c.pt] c.pt ⊗[A.obj j] Bⱼ) := by
  let P := Algebra.Presentation.ofFinitePresentation c.pt B; let M := P.ModelOfHasCoeffs P.Core
  have : Algebra.FinitePresentation ℤ P.Core := of_finiteType.mp inferInstance
  obtain ⟨j, φ, hφ⟩ := exists_ringHom_factor_of_finitePresentation A c hc (algebraMap P.Core c.pt)
  let : Algebra (A.obj j) c.pt := (c.ι.app j).hom.toAlgebra
  let : Algebra P.Core (A.obj j) := φ.toAlgebra
  have : IsScalarTower P.Core (A.obj j) c.pt := IsScalarTower.of_algebraMap_eq fun x ↦
    (RingHom.congr_fun hφ x).symm
  exact ⟨j, A.obj j ⊗[P.Core] M, inferInstance, inferInstance, inferInstance,
    ⟨(P.tensorModelOfHasCoeffsEquiv P.Core).symm.trans (Algebra.TensorProduct.cancelBaseChange
      P.Core _ c.pt c.pt M).symm⟩⟩
/-- **EGA IV §8 (algebraic spreading out of étale algebras).** -/
theorem exists_etale_algEquiv_tensorProduct_of_isColimit (B : Type w) [CommRing B] [Algebra c.pt B]
    [Algebra.Etale c.pt B] : ∃ (j : J) (Bⱼ : Type u) (_ : CommRing Bⱼ) (_ : Algebra (A.obj j) Bⱼ),
    Algebra.Etale (A.obj j) Bⱼ ∧ let : Algebra (A.obj j) c.pt := (c.ι.app j).hom.toAlgebra
    Nonempty (B ≃ₐ[c.pt] c.pt ⊗[A.obj j] Bⱼ) := by
  obtain ⟨R₀, B₀, _, _, h, _, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg ℤ c.pt B
  have : Algebra.FinitePresentation ℤ R₀ := of_finiteType.mp ((Subalgebra.fg_iff_finiteType _).1 h)
  obtain ⟨j, φ, hφ⟩ := exists_ringHom_factor_of_finitePresentation A c hc (algebraMap R₀ c.pt)
  let : Algebra (A.obj j) c.pt := (c.ι.app j).hom.toAlgebra
  let : Algebra R₀ (A.obj j) := φ.toAlgebra; have : IsScalarTower R₀ (A.obj j) c.pt :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (RingHom.congr_fun hφ x).symm
  exact ⟨j, A.obj j ⊗[R₀] B₀, inferInstance, inferInstance, inferInstance,
    ⟨e.trans (Algebra.TensorProduct.cancelBaseChange R₀ (A.obj j) c.pt c.pt B₀).symm⟩⟩
private def underNat {j₀ : J} : (Functor.const (Under j₀)).obj (A.obj j₀) ⟶ Under.forget j₀ ⋙ A :=
  ⟨fun x ↦ A.map x.hom, fun _ _ h ↦ by dsimp; rw [id_comp, ← A.map_comp, Under.w h]⟩
/-- **EGA IV §8 (spreading out of ring homomorphisms from finitely presented algebras).** -/
theorem exists_ringHom_descend_of_isColimit {j₀ : J} {S₀ : CommRingCat.{u}} (f : A.obj j₀ ⟶ S₀)
    (hf : f.hom.FinitePresentation) (g : S₀ ⟶ c.pt) (hg : f ≫ g = c.ι.app j₀) :
    ∃ (k : J) (u : j₀ ⟶ k) (g' : S₀ ⟶ A.obj k), f ≫ g' = A.map u ∧ g' ≫ c.ι.app k = g :=
  let ⟨k, g', hg₁, hg₂⟩ := exists_eq_comp_ι_app_of_isColimit (A.obj j₀)
    (Under.forget j₀ ⋙ A) (underNat A) f (c.whisker (Under.forget j₀))
    ((Functor.Final.isColimitWhiskerEquiv (Under.forget j₀) c).symm hc) hf g
    fun x ↦ by dsimp [underNat]; rw [hg, c.w x.hom]
  ⟨k.right, k.hom, g', hg₁, hg₂.symm⟩
/-- **EGA IV §8 (eventual equality of ring homomorphisms from finite-type algebras).** -/
theorem exists_ringHom_eq_of_isColimit {j₀ j : J} {S₀ : CommRingCat.{u}} (f : A.obj j₀ ⟶ S₀)
    (hf : f.hom.FiniteType) (u : j₀ ⟶ j) (a b : S₀ ⟶ A.obj j) (ha : f ≫ a = A.map u)
    (hb : f ≫ b = A.map u) (hab : a ≫ c.ι.app j = b ≫ c.ι.app j) :
    ∃ (k : J) (v : j ⟶ k), a ≫ A.map v = b ≫ A.map v := by
  obtain ⟨k, hik, hjk, heq⟩ := hf.essFiniteType.exists_comp_map_eq_of_isColimit (A.obj j₀)
    (Under.forget j₀ ⋙ A) (underNat A) f (c.whisker (Under.forget j₀))
    ((Functor.Final.isColimitWhiskerEquiv (Under.forget j₀) c).symm hc)
    (i := Under.mk u) a ha (j := Under.mk u) b hb hab
  let q := IsFiltered.coeqHom hik.right hjk.right
  refine ⟨IsFiltered.coeq hik.right hjk.right, hik.right ≫ q, ?_⟩
  rw [show b ≫ A.map (hik.right ≫ q) = b ≫ A.map (hjk.right ≫ q) by
    rw [IsFiltered.coeq_condition hik.right hjk.right]]
  simpa [Functor.map_comp, assoc] using congrArg (· ≫ A.map q) heq
end AlgebraicSpreadingOut
/-! ### 2. Base Change of Cofiltered Diagrams and Spreading Out of Schemes and Covers -/
section SchemeSpreadingOut
variable {I : Type u} [SmallCategory I] [IsCofiltered I]
  (D : I ⥤ Scheme.{u}) [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
section
variable {X' X S U : Scheme.{u}} {f' : X' ⟶ S} {f : X ⟶ S}
  (h : X' ⟶ X) (hf : h ≫ f = f') (u : U ⟶ S)
/-- Canonical base-change transition morphism `X' ×_S U ⟶ X ×_S U`. -/
@[expose] def pbBaseMap : pullback f' u ⟶ pullback f u :=
  pullback.lift (pullback.fst f' u ≫ h) (pullback.snd f' u) (by rw [assoc, hf, pullback.condition])
@[reassoc (attr := simp)] lemma pbBaseMap_fst : pbBaseMap h hf u ≫ pullback.fst f u =
    pullback.fst f' u ≫ h := pullback.lift_fst ..
@[reassoc (attr := simp)] lemma pbBaseMap_snd : pbBaseMap h hf u ≫ pullback.snd f u =
    pullback.snd f' u := pullback.lift_snd ..
lemma isPullback_pbBaseMap : IsPullback (pbBaseMap h hf u) (pullback.fst f' u) (pullback.fst f u) h
    := IsPullback.of_right (by simpa [pbBaseMap_snd, hf] using (of_hasPullback f' u).flip)
    (pbBaseMap_fst h hf u) (of_hasPullback f u).flip
end
private lemma pbBaseMap_comp {X'' X' X S U : Scheme.{u}} {f'' : X'' ⟶ S} {f' : X' ⟶ S} {f : X ⟶ S}
    (h₁ : X'' ⟶ X') (h₂ : X' ⟶ X) (hf₁ : h₁ ≫ f' = f'') (hf₂ : h₂ ≫ f = f') (u : U ⟶ S) :
    pbBaseMap h₁ hf₁ u ≫ pbBaseMap h₂ hf₂ u = pbBaseMap (h₁ ≫ h₂) (by rw [assoc, hf₂, hf₁]) u := by
  apply pullback.hom_ext <;> simp
/-- Base-change diagram `Over i₀ ⥤ Scheme` sending `j ⟶ i₀` to `D.obj j ×_{D.obj i₀} U₀`. -/
@[expose, simps] def pullbackDiagram (i₀ : I) {U₀ : Scheme.{u}} (u₀ : U₀ ⟶ D.obj i₀) :
    Over i₀ ⥤ Scheme.{u} := ⟨fun j ↦ pullback (D.map j.hom) u₀, fun f ↦ pbBaseMap (D.map f.left)
  (by rw [← D.map_comp, Over.w f]) u₀, fun _ ↦ by apply pullback.hom_ext <;> simp,
  fun _ _ ↦ by apply pullback.hom_ext <;> simp⟩
/-- The cone over `pullbackDiagram D i₀ u₀` with vertex `c.pt ×_{D.obj i₀} U₀`. -/
@[expose, simps] def pullbackCone (c : Cone D) (i₀ : I) {U₀ : Scheme.{u}} (u₀ : U₀ ⟶ D.obj i₀) :
    Cone (pullbackDiagram D i₀ u₀) := ⟨pullback (c.π.app i₀) u₀,
  ⟨fun j ↦ pbBaseMap (c.π.app j.left) (c.w j.hom) u₀, fun _ _ f ↦ by
    dsimp [pullbackDiagram]; rw [id_comp, pbBaseMap_comp]; apply pullback.hom_ext <;> simp [c.w _]⟩⟩
/-- Base change along `u₀ : U₀ ⟶ D.obj i₀` commutes with the cofiltered limit `c`. -/
def isLimitPullbackCone (c : Cone D) (hc : IsLimit c) (i₀ : I) {U₀ : Scheme.{u}}
    (u₀ : U₀ ⟶ D.obj i₀) : IsLimit (pullbackCone D c i₀ u₀) :=
  have : IsConnected (Over i₀) := isConnected_of_hasTerminal (Over i₀)
  let ι : pullbackDiagram D i₀ u₀ ⟶ Over.forget i₀ ⋙ D :=
    ⟨fun j ↦ pullback.fst (D.map j.hom) u₀, fun _ _ _ ↦ by dsimp [pullbackDiagram]; simp⟩
  isLimitOfIsPullbackOfIsConnected ι (pullbackCone D c i₀ u₀) (c.whisker (Over.forget i₀))
    ⟨pullback.fst (c.π.app i₀) u₀, fun j ↦ (pbBaseMap_fst (c.π.app j.left) (c.w j.hom) u₀).symm⟩
    (fun j ↦ isPullback_pbBaseMap (c.π.app j.left) (c.w j.hom) u₀)
    ((Functor.Initial.isLimitWhiskerEquiv (Over.forget i₀) c).symm hc)
section
omit [IsCofiltered I]
instance isAffineHom_pullbackDiagram_map (i₀ : I) {U₀ : Scheme.{u}} (u₀ : U₀ ⟶ D.obj i₀)
    {j k : Over i₀} (f : j ⟶ k) : IsAffineHom ((pullbackDiagram D i₀ u₀).map f) :=
  of_isPullback (P := @IsAffineHom)
    (isPullback_pbBaseMap (D.map f.left) (by rw [← D.map_comp, Over.w f]) u₀).flip inferInstance
private lemma isAffineHom_pb_snd {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y) [IsAffineHom f] :
    IsAffineHom (pullback.snd f g) :=
  of_isPullback (P := @IsAffineHom) (of_hasPullback f g) inferInstance
lemma compact_qs_pullback_of_isAffineHom {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Z ⟶ Y) [IsAffineHom f] [CompactSpace Z] [QuasiSeparatedSpace Z] :
    CompactSpace ↥(pullback f g) ∧ QuasiSeparatedSpace ↥(pullback f g) :=
  have := isAffineHom_pb_snd f g; let s := pullback.snd f g
  ⟨compactSpace_of_compactSpace s, quasiSeparatedSpace_of_quasiSeparated s⟩
lemma compactSpace_pullbackDiagram_obj (i₀ : I) {U₀ : Scheme.{u}} (u₀ : U₀ ⟶ D.obj i₀)
    [CompactSpace U₀] (j : Over i₀) : CompactSpace ((pullbackDiagram D i₀ u₀).obj j) := by
  dsimp [pullbackDiagram]; have := isAffineHom_pb_snd (D.map j.hom) u₀
  exact compactSpace_of_compactSpace (pullback.snd (D.map j.hom) u₀)
lemma quasiSeparatedSpace_pullbackDiagram_obj (i₀ : I) {U₀ : Scheme.{u}} (u₀ : U₀ ⟶ D.obj i₀)
    [QuasiSeparatedSpace U₀] (j : Over i₀) :
    QuasiSeparatedSpace ((pullbackDiagram D i₀ u₀).obj j) := by
  dsimp [pullbackDiagram]; have := isAffineHom_pb_snd (D.map j.hom) u₀
  exact quasiSeparatedSpace_of_quasiSeparated (pullback.snd (D.map j.hom) u₀)
end
private def pbDiagToBase {i₀ : I} {U₀ : Scheme.{u}} (u₀ : U₀ ⟶ D.obj i₀) :
    pullbackDiagram D i₀ u₀ ⟶ (Functor.const (Over i₀)).obj (D.obj i₀) :=
  ⟨fun j ↦ pullback.snd (D.map j.hom) u₀ ≫ u₀,
    fun _ _ _ ↦ by dsimp [pullbackDiagram]; rw [comp_id, pbBaseMap_snd_assoc]⟩
variable (c : Cone D) (hc : IsLimit c)
section
include hc
/-- **EGA IV §8 (spreading out of morphisms between locally finitely presented schemes).** -/
theorem exists_etale_hom_descend {i₀ : I} {U₀ V₀ : Scheme.{u}} (u₀ : U₀ ⟶ D.obj i₀) (v₀ : V₀ ⟶ D.obj
    i₀) [CompactSpace U₀] [QuasiSeparatedSpace U₀] [LocallyOfFinitePresentation v₀] (φ : pullback
    (c.π.app i₀) u₀ ⟶ pullback (c.π.app i₀) v₀) (hφ : φ ≫ pullback.fst (c.π.app i₀) v₀ =
    pullback.fst (c.π.app i₀) u₀) : ∃ (j : I) (f : j ⟶ i₀) (φⱼ : pullback (D.map f) u₀ ⟶ pullback
    (D.map f) v₀), φⱼ ≫ pullback.fst (D.map f) v₀ = pullback.fst (D.map f) u₀ ∧ pbBaseMap (c.π.app
    j) (c.w f) u₀ ≫ φⱼ = φ ≫ pbBaseMap (c.π.app j) (c.w f) v₀ := by
  have := compactSpace_pullbackDiagram_obj D i₀ u₀
  have := quasiSeparatedSpace_pullbackDiagram_obj D i₀ u₀
  let pD := pullbackDiagram D i₀ u₀; let pC := pullbackCone D c i₀ u₀
  obtain ⟨j, g, hg₁, hg₂⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation pD
    (pbDiagToBase D u₀) v₀ pC (isLimitPullbackCone D c hc i₀ u₀) (φ ≫ pullback.snd (c.π.app i₀) v₀)
    (by ext j; dsimp [pD, pC, pullbackDiagram, pullbackCone, pbDiagToBase]
        rw [pbBaseMap_snd_assoc, ← pullback.condition, assoc, ← pullback.condition, reassoc_of% hφ])
  dsimp [pD, pC, pullbackDiagram, pullbackCone, pbDiagToBase] at g hg₁ hg₂
  exact ⟨j.left, j.hom, pullback.lift (pullback.fst (D.map j.hom) u₀) g
    (hg₂.symm ▸ pullback.condition), pullback.lift_fst ..,
    pullback.hom_ext (by simp [reassoc_of% hφ]) (by simp [hg₁])⟩
/-- **EGA IV §8 (eventual equality of morphisms into locally finite-type schemes).** -/
theorem exists_etale_hom_eq {i₀ j : I} {U₀ V₀ : Scheme.{u}} (u₀ : U₀ ⟶ D.obj i₀) (v₀ : V₀ ⟶ D.obj
    i₀) [CompactSpace U₀] [LocallyOfFiniteType v₀] (f : j ⟶ i₀) (φ₁ φ₂ : pullback (D.map f) u₀ ⟶
    pullback (D.map f) v₀) (hφ₁ : φ₁ ≫ pullback.fst (D.map f) v₀ = pullback.fst (D.map f) u₀) (hφ₂ :
    φ₂ ≫ pullback.fst (D.map f) v₀ = pullback.fst (D.map f) u₀) (heq : pbBaseMap (c.π.app j) (c.w f)
    u₀ ≫ φ₁ = pbBaseMap (c.π.app j) (c.w f) u₀ ≫ φ₂) : ∃ (k : I) (g : k ⟶ j), pbBaseMap (f' := D.map
    (g ≫ f)) (D.map g) (by rw [← D.map_comp]) u₀ ≫ φ₁ = pbBaseMap (f' := D.map (g ≫ f)) (D.map g)
    (by rw [← D.map_comp]) u₀ ≫ φ₂ := by
  have := compactSpace_pullbackDiagram_obj D i₀ u₀; let pB := pbDiagToBase D u₀
  let pD := pullbackDiagram D i₀ u₀; let pC := pullbackCone D c i₀ u₀
  let pL := isLimitPullbackCone D c hc i₀ u₀
  have h12 (ψ : pullback (D.map f) u₀ ⟶ pullback (D.map f) v₀)
      (hψ : ψ ≫ pullback.fst _ v₀ = pullback.fst _ u₀) :
      pB.app (Over.mk f) = (ψ ≫ pullback.snd (D.map f) v₀) ≫ v₀ := by
    dsimp [pB, pbDiagToBase]; rw [assoc, ← pullback.condition, reassoc_of% hψ]
    exact pullback.condition.symm
  obtain ⟨k, hkj, hk⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType pD pB v₀ pC pL
    (i := Over.mk f) (φ₁ ≫ pullback.snd _ v₀) (φ₂ ≫ pullback.snd _ v₀) (h12 φ₁ hφ₁) (h12 φ₂ hφ₂)
    (by dsimp [pD, pC, pullbackDiagram, pullbackCone]; rw [← assoc, ← assoc, heq])
  refine ⟨k.left, hkj.left, pullback.hom_ext (by simp [hφ₁, hφ₂]) ?_⟩
  have hwf : hkj.left ≫ f = k.hom := Over.w hkj; dsimp [pD, pullbackDiagram] at hk
  rw [assoc, assoc, show pbBaseMap (f' := D.map (hkj.left ≫ f)) (D.map hkj.left)
    (by rw [← D.map_comp]) u₀ = pbBaseMap (𝟙 (D.obj k.left)) (by rw [id_comp, congrArg D.map hwf])
    u₀ ≫ pbBaseMap (D.map hkj.left) (by rw [← D.map_comp, hwf]) u₀ by apply pullback.hom_ext <;>
    simp, assoc, assoc, hk]
end
section
variable {X' X S U V : Scheme.{u}} {f' : X' ⟶ S} {f : X ⟶ S} (h : X' ⟶ X) (hf : h ≫ f = f')
  (u : U ⟶ S) (v : V ⟶ S) (φ : pullback f u ⟶ pullback f v)
  (hφ : φ ≫ pullback.fst f v = pullback.fst f u)
private def pbLiftOver : pullback f' u ⟶ pullback f' v :=
  pullback.lift (pullback.fst f' u) (pbBaseMap h hf u ≫ φ ≫ pullback.snd f v) (by
    rw [assoc, assoc, ← pullback.condition, reassoc_of% hφ, pbBaseMap_fst_assoc, hf,
      pullback.condition])
@[reassoc (attr := simp)] private lemma pbLiftOver_fst :
    pbLiftOver h hf u v φ hφ ≫ pullback.fst f' v = pullback.fst f' u := pullback.lift_fst ..
@[reassoc (attr := simp)] private lemma pbLiftOver_snd :
    pbLiftOver h hf u v φ hφ ≫ pullback.snd f' v = pbBaseMap h hf u ≫ φ ≫ pullback.snd f v :=
  pullback.lift_snd ..
end
private lemma pbLiftOver_comp {X'' X' X S U V : Scheme.{u}} {f'' : X'' ⟶ S} {f' : X' ⟶ S} {f : X ⟶
    S} {h₁ : X'' ⟶ X'} {h₂ : X' ⟶ X} {hf₁ : h₁ ≫ f' = f''} {hf₂ : h₂ ≫ f = f'} {h₁₂ : X'' ⟶ X} {hf₁₂
    : h₁₂ ≫ f = f''} (hcomp : h₁ ≫ h₂ = h₁₂) {u : U ⟶ S} {v : V ⟶ S} {φ : pullback f u ⟶ pullback f
    v} {hφ : φ ≫ pullback.fst f v = pullback.fst f u} : pbLiftOver h₁ hf₁ u v (pbLiftOver h₂ hf₂ u v
    φ hφ) (pbLiftOver_fst ..) = pbLiftOver h₁₂ hf₁₂ u v φ hφ := by
  subst hcomp; exact pullback.hom_ext ((pbLiftOver_fst ..).trans (pbLiftOver_fst ..).symm)
    ((pbLiftOver_snd ..).trans <| by rw [pbLiftOver_snd, pbLiftOver_snd, ← assoc, pbBaseMap_comp])
include hc in
/-- **EGA IV §8 (spreading out of affine étale schemes over an affine cofiltered limit).** -/
theorem exists_spec_etale_model_of_isLimit [∀ i, IsAffine (D.obj i)] {U : Scheme.{u}} [IsAffine U]
    (u : U ⟶ c.pt) [Etale u] : ∃ (i : I) (Uᵢ : Scheme.{u}) (uᵢ : Uᵢ ⟶ D.obj i), IsAffine Uᵢ ∧ Etale
    uᵢ ∧ ∃ e : pullback (c.π.app i) uᵢ ≅ U, e.hom ≫ u = pullback.fst (c.π.app i) uᵢ := by
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  have hcΓ := (nonempty_isColimit_Γ_mapCocone D c hc).some
  let R := (Scheme.Γ.mapCocone c.op).pt; let B := Γ(U, ⊤)
  let : Algebra R B := u.appTop.hom.toAlgebra
  have hnatU : U.isoSpec.inv ≫ u ≫ c.pt.isoSpec.hom = Spec.map u.appTop := by
    rw [Iso.inv_comp_eq, ← Scheme.isoSpec_hom_naturality]
  have : Algebra.Etale R B := by
    rw [← RingHom.etale_algebraMap]; change u.appTop.hom.Etale
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), ← hnatU]; infer_instance
  obtain ⟨j, Bᵢ, _, _, hBᵢ, ⟨eB⟩⟩ := exists_etale_algEquiv_tensorProduct_of_isColimit
    (D.op ⋙ Scheme.Γ) (Scheme.Γ.mapCocone c.op) hcΓ B
  let i := j.unop; let πᵢ : c.pt ⟶ D.obj i := c.π.app i; let Ai := (D.op ⋙ Scheme.Γ).obj j
  let : Algebra Ai R := ((Scheme.Γ.mapCocone c.op).ι.app j).hom.toAlgebra
  let φᵢ : Γ(D.obj i, ⊤) ⟶ .of Bᵢ := CommRingCat.ofHom (algebraMap Ai Bᵢ)
  let uᵢ : Spec (.of Bᵢ) ⟶ D.obj i := Spec.map φᵢ ≫ (D.obj i).isoSpec.inv
  have : Etale (Spec.map φᵢ) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    ((RingHom.etale_algebraMap (R := Ai) (S := Bᵢ)).mpr hBᵢ)
  have hnat : πᵢ ≫ (D.obj i).isoSpec.hom = c.pt.isoSpec.hom ≫ Spec.map πᵢ.appTop :=
    (Scheme.isoSpec_hom_naturality πᵢ).symm
  let e₁ : pullback πᵢ uᵢ ≅ pullback (Spec.map πᵢ.appTop) (Spec.map φᵢ) :=
    ⟨pullback.map _ _ _ _ c.pt.isoSpec.hom (𝟙 _) (D.obj i).isoSpec.hom hnat (by simp [uᵢ]),
     pullback.map _ _ _ _ c.pt.isoSpec.inv (𝟙 _) (D.obj i).isoSpec.inv
       (by rw [Iso.comp_inv_eq, assoc, hnat, Iso.inv_hom_id_assoc]) (by simp [uᵢ]),
     by apply pullback.hom_ext <;> simp [pullback.map], by apply pullback.hom_ext <;> simp
       [pullback.map]⟩
  let e₂ := pullbackSpecIso Ai R Bᵢ; let e₃ := Scheme.Spec.mapIso eB.toRingEquiv.toCommRingCatIso.op
  refine ⟨i, Spec (.of Bᵢ), uᵢ, inferInstance, Etale.etale_comp _ _, e₁ ≪≫ e₂ ≪≫ e₃ ≪≫
    U.isoSpec.symm, ?_⟩
  rw [← cancel_mono c.pt.isoSpec.hom, assoc]
  have h1 : e₃.hom ≫ U.isoSpec.inv ≫ u ≫ c.pt.isoSpec.hom = Spec.map (CommRingCat.ofHom (algebraMap
    R (R ⊗[Ai] Bᵢ))) := by
    rw [hnatU]; change Spec.map (CommRingCat.ofHom eB.toRingHom) ≫ Spec.map u.appTop = _
    rw [← Spec.map_comp]; congr 1; ext x; exact eB.commutes x
  change (e₁.hom ≫ e₂.hom ≫ e₃.hom ≫ U.isoSpec.inv) ≫ u ≫ c.pt.isoSpec.hom = _
  exact (assoc _ _ _).trans <| (congrArg (e₁.hom ≫ ·) <| (assoc _ _ _).trans <|
    (congrArg (e₂.hom ≫ ·) ((assoc _ _ _).trans h1)).trans
      (pullbackSpecIso_hom_fst' _ R Bᵢ)).trans (pullback.lift_fst ..)
include hc in
/-- **EGA IV §8 (spreading out of affine étale schemes factoring through an affine open).** -/
theorem exists_etale_model_of_isAffine_factor_affineOpen [∀ i, QuasiSeparatedSpace (D.obj i)]
    {U : Scheme.{u}} [IsAffine U] (u : U ⟶ c.pt) [Etale u]
    (W : c.pt.Opens) (hW : IsAffineOpen W) (huW : range u ⊆ (W : Set c.pt)) :
    ∃ (i : I) (Uᵢ : Scheme.{u}) (uᵢ : Uᵢ ⟶ D.obj i), CompactSpace Uᵢ ∧ QuasiSeparatedSpace Uᵢ ∧
      Etale uᵢ ∧ ∃ e : pullback (c.π.app i) uᵢ ≅ U, e.hom ≫ u = pullback.fst (c.π.app i) uᵢ := by
  obtain ⟨i₀, W₀, hW₀, hpre⟩ := exists_isAffineOpen_preimage_eq D c hc W hW
  let oD := opensDiagram D i₀ W₀; let oC := opensCone D c i₀ W₀; let Wc := c.π.app i₀ ⁻¹ᵁ W₀
  have (k : Over i₀) : IsAffine (oD.obj k) := hW₀.preimage (D.map k.hom)
  let u' : U ⟶ Wc.toScheme := IsOpenImmersion.lift Wc.ι u
    (by dsimp [Wc]; rw [Scheme.Opens.range_ι, hpre]; exact huW)
  have hu'comp : u' ≫ Wc.ι = u := IsOpenImmersion.lift_fac ..; let u'' : U ⟶ oC.pt := u'
  have : Etale u'' := by
    have : Etale (u' ≫ Wc.ι) := hu'comp.symm ▸ inferInstance; exact Etale.of_comp u' Wc.ι
  obtain ⟨j, Uⱼ, uⱼ', _, hUⱼEt, e', he'⟩ := exists_spec_etale_model_of_isLimit oD oC
    (isLimitOpensCone D c hc i₀ W₀) u''
  let uⱼ'' : Uⱼ ⟶ (D.map j.hom ⁻¹ᵁ W₀).toScheme := uⱼ'; have : Etale uⱼ'' := hUⱼEt
  have hpbTot : IsPullback (pullback.fst (oC.π.app j) uⱼ' ≫ Wc.ι) (pullback.snd (oC.π.app j) uⱼ')
    (c.π.app j.left) (uⱼ'' ≫ (D.map j.hom ⁻¹ᵁ W₀).ι) := (of_hasPullback (oC.π.app j)
    uⱼ').paste_horiz (IsOpenImmersion.isPullback ((c.π.app j.left).resLE (D.map j.hom ⁻¹ᵁ W₀) Wc
    (by rw [← Scheme.Hom.comp_preimage, c.w])) Wc.ι (D.map j.hom ⁻¹ᵁ W₀).ι (c.π.app j.left)
    (by simp) (by rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι,
    ← Scheme.Hom.comp_preimage, c.w])).flip
  refine ⟨j.left, Uⱼ, uⱼ'' ≫ (D.map j.hom ⁻¹ᵁ W₀).ι, inferInstance, inferInstance,
    Etale.etale_comp _ _, hpbTot.isoPullback.symm ≪≫ e', ?_⟩
  rw [Iso.trans_hom, assoc, ← hu'comp, ← assoc e'.hom,
    show e'.hom ≫ u' = pullback.fst (oC.π.app j) uⱼ' from he', Iso.symm_hom
    ]; exact hpbTot.isoPullback_inv_fst
/-- Morphisms `X ⟶ Y` of schemes over `S` respecting structure maps `p : X ⟶ S` and `q : Y ⟶ S`. -/
abbrev OverHom {S X Y : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S) : Type u := { φ : X ⟶ Y // φ ≫ q = p }
/-- The filtered diagram of étale morphisms `Hom_{D.obj j}(U_j, V_j)` over `(Over i₀)ᵒᵖ`. -/
def etaleHomDiagram {i₀ : I} {U₀ V₀ : Scheme.{u}} (u₀ : U₀ ⟶ D.obj i₀) (v₀ : V₀ ⟶ D.obj i₀) :
    (Over i₀)ᵒᵖ ⥤ Type u where
  obj j := OverHom (pullback.fst (D.map j.unop.hom) u₀) (pullback.fst (D.map j.unop.hom) v₀)
  map f := TypeCat.ofHom fun φ ↦ ⟨pbLiftOver (D.map f.unop.left)
    (by rw [← D.map_comp, Over.w f.unop]) u₀ v₀ φ.1 φ.2, pbLiftOver_fst ..⟩
  map_id j := ConcreteCategory.hom_ext _ _ fun ⟨φ, hφ⟩ ↦ Subtype.ext <| pullback.hom_ext
    (by simp [hφ]) <| by
    have hid : pbBaseMap (D.map (Over.Hom.left (𝟙 j).unop))
      (by rw [← D.map_comp, Over.w (𝟙 j).unop]) u₀ = 𝟙 _ :=
      pullback.hom_ext (by rw [pbBaseMap_fst, id_comp, show Over.Hom.left (𝟙 j).unop = 𝟙 _ from rfl,
        D.map_id, comp_id]) (by rw [pbBaseMap_snd, id_comp])
    change pbLiftOver _ _ u₀ v₀ φ hφ ≫ pullback.snd _ _ = φ ≫ pullback.snd _ _
    rw [pbLiftOver_snd, hid, id_comp]
  map_comp {j k l} f g := ConcreteCategory.hom_ext _ _ fun ⟨φ, hφ⟩ ↦ Subtype.ext <|
    (pbLiftOver_comp (φ := φ) (hφ := hφ) (D.map_comp g.unop.left f.unop.left).symm).symm
/-- The cocone of base-change maps `Hom_{D.obj j}(U_j, V_j) → Hom_{c.pt}(U, V)`. -/
def etaleHomCocone {i₀ : I} {U₀ V₀ : Scheme.{u}} (u₀ : U₀ ⟶ D.obj i₀) (v₀ : V₀ ⟶ D.obj i₀) :
    Cocone (etaleHomDiagram D u₀ v₀) where
  pt := OverHom (pullback.fst (c.π.app i₀) u₀) (pullback.fst (c.π.app i₀) v₀)
  ι := ⟨fun j ↦ TypeCat.ofHom fun φ ↦ ⟨pbLiftOver (c.π.app j.unop.left) (c.w j.unop.hom) u₀ v₀ φ.1
    φ.2, pbLiftOver_fst ..⟩, fun {_ _} f ↦ ConcreteCategory.hom_ext _ _ fun ⟨φ, hφ⟩ ↦ Subtype.ext <|
    pbLiftOver_comp (φ := φ) (hφ := hφ) (c.w f.unop.left)⟩
include hc in
/-- **EGA IV §8.8.2 (limit equivalence on étale morphism sets).** -/
def isColimitEtaleHomCocone {i₀ : I} {U₀ V₀ : Scheme.{u}} [CompactSpace U₀] [QuasiSeparatedSpace U₀]
    (u₀ : U₀ ⟶ D.obj i₀) (v₀ : V₀ ⟶ D.obj i₀) [Etale v₀] : IsColimit (etaleHomCocone D c u₀ v₀) :=
  Types.FilteredColimit.isColimitOf _ _ (fun ⟨φ, hφ⟩ ↦ by
    obtain ⟨j, fj, φⱼ, hφⱼ_fst, hφⱼ_lim⟩ := exists_etale_hom_descend D c hc u₀ v₀ φ hφ
    refine ⟨op (Over.mk fj), ⟨φⱼ, hφⱼ_fst⟩, Subtype.ext <| pullback.hom_ext (by
      change φ ≫ pullback.fst _ _ = pbLiftOver _ _ u₀ v₀ φⱼ hφⱼ_fst ≫ pullback.fst _ _
      rw [hφ, pbLiftOver_fst]) ?_⟩
    change φ ≫ pullback.snd _ v₀ = pbLiftOver _ _ u₀ v₀ φⱼ hφⱼ_fst ≫ pullback.snd _ v₀
    dsimp only [unop_op, Over.mk_left]
    rw [pbLiftOver_snd, ← assoc, hφⱼ_lim, assoc, pbBaseMap_snd]) fun j₁ j₂ φ₁ φ₂ h12 ↦ by
      obtain ⟨j, g₁, g₂, hg⟩ := IsCofiltered.cospan j₁.unop.hom j₂.unop.hom
      let fj : j ⟶ i₀ := g₁ ≫ j₁.unop.hom; let oj : Over i₀ := Over.mk fj
      let t₁ : oj ⟶ j₁.unop := Over.homMk g₁ rfl; let t₂ : oj ⟶ j₂.unop := Over.homMk g₂ hg.symm
      let ψ₁ := (etaleHomDiagram D u₀ v₀).map t₁.op φ₁
      let ψ₂ := (etaleHomDiagram D u₀ v₀).map t₂.op φ₂; let pb := pbBaseMap (c.π.app j) (c.w fj) u₀
      have hψeq : pb ≫ ψ₁.1 = pb ≫ ψ₂.1 := pullback.hom_ext (by simp [ψ₁.2, ψ₂.2]) <| by
          have h₁ := congr_hom ((etaleHomCocone D c u₀ v₀).w t₁.op) φ₁
          have h₂ := congr_hom ((etaleHomCocone D c u₀ v₀).w t₂.op) φ₂
          have heq : ((etaleHomCocone D c u₀ v₀).ι.app (op oj) ψ₁).1 = ((etaleHomCocone D c u₀
            v₀).ι.app (op oj) ψ₂).1 := by
            simpa [ψ₁, ψ₂] using congrArg Subtype.val (h₁.trans (h12.trans h₂.symm))
          rw [assoc, assoc]
          exact (pbLiftOver_snd (c.π.app j) (c.w fj) u₀ v₀ ψ₁.1 ψ₁.2).symm.trans <| (congrArg (· ≫
            pullback.snd _ v₀) heq).trans (pbLiftOver_snd (c.π.app j) (c.w fj) u₀ v₀ ψ₂.1 ψ₂.2)
      obtain ⟨k, fkj, hk⟩ := exists_etale_hom_eq D c hc u₀ v₀ fj ψ₁.1 ψ₂.1 ψ₁.2 ψ₂.2 hψeq
      let s : Over.mk (fkj ≫ fj) ⟶ oj := Over.homMk fkj rfl
      refine ⟨op (Over.mk (fkj ≫ fj)), (s ≫ t₁).op, (s ≫ t₂).op, ?_⟩
      rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp]
      refine Subtype.ext <| pullback.hom_ext ((((etaleHomDiagram D u₀ v₀).map s.op ψ₁).2).trans
        (((etaleHomDiagram D u₀ v₀).map s.op ψ₂).2).symm) ?_
      change pbLiftOver (D.map fkj) (by rw [← D.map_comp]; rfl) u₀ v₀ ψ₁.1 ψ₁.2 ≫ pullback.snd _ _ =
        pbLiftOver (D.map fkj) (by rw [← D.map_comp]; rfl) u₀ v₀ ψ₂.1 ψ₂.2 ≫ pullback.snd _ _
      simp only [pbLiftOver_snd, ← assoc, hk]
end SchemeSpreadingOut
/-! ### 3. The QCQS Small Étale Site and Finite-Cover Coherence -/
section EtaleQCQS
/-- The property of an étale `S`-scheme being quasi-compact and quasi-separated (qcqs). -/
def isQCQSEtale (S : Scheme.{u}) : ObjectProperty S.Etale :=
  fun U ↦ CompactSpace U.left ∧ QuasiSeparatedSpace U.left
@[simp] lemma isQCQSEtale_iff {S : Scheme.{u}} (U : S.Etale) :
    isQCQSEtale S U ↔ CompactSpace U.left ∧ QuasiSeparatedSpace U.left := Iff.rfl
/-- The category of qcqs schemes étale over `S`. -/
abbrev EtaleQCQS (S : Scheme.{u}) : Type (u + 1) := (isQCQSEtale S).FullSubcategory
/-- The full inclusion of qcqs étale `S`-schemes into `S.Etale`. -/
abbrev EtaleQCQS.ι (S : Scheme.{u}) : EtaleQCQS S ⥤ S.Etale := (isQCQSEtale S).ι
/-- The Grothendieck topology on `EtaleQCQS S` induced from `Scheme.smallEtaleTopology S`. -/
def qcqsEtaleTopology (S : Scheme.{u}) : GrothendieckTopology (EtaleQCQS S) :=
  (EtaleQCQS.ι S).inducedTopology S.smallEtaleTopology
lemma quasiSeparated_of_quasiSeparatedSpace {X Y : Scheme.{u}}
    [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y] (f : X ⟶ Y) : QuasiSeparated f :=
  have : QuasiSeparated (terminal.from Y) := (quasiSeparatedSpace_iff_quasiSeparated Y).mp
    inferInstance
  have : QuasiSeparated (f ≫ terminal.from Y) :=
    (terminal.comp_from f).symm ▸ (quasiSeparatedSpace_iff_quasiSeparated X).mp inferInstance
  QuasiSeparated.of_comp f (terminal.from Y)
lemma compactSpace_pullback_of_qcqs {X Y Z : Scheme.{u}} [CompactSpace X] [CompactSpace Y]
    [QuasiSeparatedSpace Z] (f : X ⟶ Z) (g : Y ⟶ Z) : CompactSpace ↥(pullback f g) :=
  have : QuasiCompact g := quasiCompact_of_compactSpace g
  compactSpace_of_compactSpace (pullback.fst f g)
lemma quasiSeparatedSpace_pullback_of_qcqs {X Y Z : Scheme.{u}} [QuasiSeparatedSpace X]
    [QuasiSeparatedSpace Y] [QuasiSeparatedSpace Z] (f : X ⟶ Z) (g : Y ⟶ Z) :
    QuasiSeparatedSpace ↥(pullback f g) :=
  have : QuasiSeparated g := quasiSeparated_of_quasiSeparatedSpace g
  quasiSeparatedSpace_of_quasiSeparated (pullback.fst f g)
lemma exists_fin_affine_etale_cover_of_mem_smallEtaleTopology {S : Scheme.{u}} {U : S.Etale}
    [CompactSpace U.left] {R : Sieve U} (hR : R ∈ S.smallEtaleTopology U) : ∃ (m : ℕ) (V : Fin m →
    S.Etale) (f : ∀ i, V i ⟶ U), (∀ i, IsAffine (V i).left ∧ R (f i) ∧ ∃ O : U.left.Opens,
    IsAffineOpen O ∧ range (f i).left ⊆ (O : Set U.left)) ∧ (⋃ i, range (f i).left = Set.univ) := by
  have hpt (x : U.left) : ∃ (W : S.Etale) (g : W ⟶ U), IsAffine W.left ∧ R g ∧ (∃ O : U.left.Opens,
      IsAffineOpen O ∧ range g.left ⊆ (O : Set U.left)) ∧ x ∈ range g.left := by
    obtain ⟨_, ⟨O, hO, rfl⟩, hxO, -⟩ := U.left.isBasis_affineOpens.exists_subset_of_mem_open
      (mem_univ x) isOpen_univ
    obtain ⟨Y, h, y, hRh, rfl⟩ := (Scheme.mem_smallEtaleTopology_iff R).mp hR x
    obtain ⟨A, j, _, ⟨z, rfl⟩, hsub⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := y) (U
      := h.left ⁻¹ᵁ O) hxO
    have : Etale (j ≫ Y.hom) := MorphismProperty.comp_mem _ j Y.hom inferInstance Y.prop
    exact ⟨Scheme.Etale.mk (j ≫ Y.hom), (MorphismProperty.Over.homMk j rfl) ≫ h,
      inferInstanceAs (IsAffine (Spec A)), R.downward_closed hRh _,
      ⟨O, hO, fun _ ⟨w, hw⟩ ↦ hw ▸ hsub ⟨w, rfl⟩⟩, ⟨z, (Scheme.Hom.comp_apply j h.left z).symm⟩⟩
  choose W g hWaff hRg hO hmem using hpt
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ range (g x).left)
    (fun x ↦ (g x).left.isOpenMap.isOpen_range) (fun x _ ↦ mem_iUnion.mpr ⟨x, hmem x⟩)
  let e : Fin t.card ≃ t := t.equivFin.symm
  refine ⟨t.card, fun i ↦ W (e i).1, fun i ↦ g (e i).1, fun i ↦ ⟨hWaff _, hRg _, hO _⟩,
    Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  obtain ⟨u, hut, hxu⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  have heq : (e (e.symm ⟨u, hut⟩)).1 = u := congrArg Subtype.val (e.apply_symm_apply _)
  exact mem_iUnion.mpr ⟨e.symm ⟨u, hut⟩, (congrArg (fun a ↦ range (g a).left) heq).symm ▸ hxu⟩
instance isCoverDense_etaleQCQS (S : Scheme.{u}) :
    (EtaleQCQS.ι S).IsCoverDense S.smallEtaleTopology where
  is_cover U := (Scheme.mem_smallEtaleTopology_iff _).mpr fun x ↦ by
    obtain ⟨A, j, _, ⟨z, rfl⟩, -⟩ :=
      Scheme.exists_affine_mem_range_and_range_subset (x := x) (U := ⊤) trivial
    have : Etale (j ≫ U.hom) := MorphismProperty.comp_mem _ j U.hom inferInstance U.prop
    let W : EtaleQCQS S := ⟨Scheme.Etale.mk (j ≫ U.hom),
      inferInstanceAs (CompactSpace (Spec A)), inferInstanceAs (QuasiSeparatedSpace (Spec A))⟩
    exact ⟨W.obj, MorphismProperty.Over.homMk j rfl, z, ⟨⟨W, 𝟙 _, _, id_comp _⟩⟩, rfl⟩
instance isDenseSubsite_etaleQCQS (S : Scheme.{u}) :
    Functor.IsDenseSubsite (qcqsEtaleTopology S) S.smallEtaleTopology (EtaleQCQS.ι S) := by
  dsimp [qcqsEtaleTopology]; infer_instance
instance isOneHypercoverDense_etaleQCQS (S : Scheme.{u}) :
    Functor.IsOneHypercoverDense.{u} (EtaleQCQS.ι S) (qcqsEtaleTopology S) S.smallEtaleTopology :=
  Functor.IsOneHypercoverDense.of_hasPullbacks fun X ↦
    let 𝒰 := X.left.affineOpenCover; have : Etale X.hom := X.prop
    have (i : 𝒰.I₀) : Etale (𝒰.f i ≫ X.hom) := Etale.etale_comp _ _
    ⟨𝒰.I₀, fun i ↦ ⟨Scheme.Etale.mk (𝒰.f i ≫ X.hom), inferInstanceAs (CompactSpace (Spec _)),
      inferInstanceAs (QuasiSeparatedSpace (Spec _))⟩, fun i ↦ MorphismProperty.Over.homMk _ rfl,
      (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr 𝒰.openCover.iUnion_range⟩
/-- Sheaves on `EtaleQCQS S` are equivalent to sheaves on `Scheme.smallEtaleTopology S`. -/
def etaleQCQSSheafEquiv (S : Scheme.{u}) (A : Type v) [Category.{u} A] [HasLimitsOfSize.{u, u} A] :
    Sheaf (qcqsEtaleTopology S) A ≌ Sheaf S.smallEtaleTopology A :=
  have := Functor.isEquivalence_of_isOneHypercoverDense (EtaleQCQS.ι S) (qcqsEtaleTopology S)
    S.smallEtaleTopology A
  ((EtaleQCQS.ι S).sheafPushforwardContinuous A (qcqsEtaleTopology S) _).asEquivalence.symm
/-- Fiber product of two qcqs étale `S`-schemes over a third qcqs étale `S`-scheme is qcqs. -/
def qcqsPullback {S : Scheme.{u}} {U V W : EtaleQCQS S} (f : U ⟶ W) (g : V ⟶ W) : EtaleQCQS S :=
  ⟨pullback f.hom g.hom, by
    obtain ⟨_, _⟩ := U.property; obtain ⟨_, _⟩ := V.property; have := W.property.2
    let e : (pullback f.hom g.hom).left ≅ pullback f.hom.left g.hom.left :=
      PreservesPullback.iso (Scheme.Etale.forget S ⋙ Over.forget S) f.hom g.hom
    have : CompactSpace ↥(pullback f.hom.left g.hom.left) :=
      compactSpace_pullback_of_qcqs f.hom.left g.hom.left
    have : QuasiSeparatedSpace ↥(pullback f.hom.left g.hom.left) :=
      quasiSeparatedSpace_pullback_of_qcqs f.hom.left g.hom.left
    exact ⟨compactSpace_of_compactSpace e.hom,
      quasiSeparatedSpace_of_quasiSeparated e.hom⟩⟩
/-- **Finite-cover sheaf criterion on `EtaleQCQS S`.** -/
lemma isSheaf_qcqsEtaleTopology_of_fin_cover {S : Scheme.{u}} (P : (EtaleQCQS S)ᵒᵖ ⥤
    AddCommGrpCat.{u}) (hsep : ∀ (U : EtaleQCQS S) (m : ℕ) (V : Fin m → EtaleQCQS S) (f : ∀ i, V i ⟶
    U), (⋃ i, range (f i).hom.left = Set.univ) → ∀ s : P.obj (op U), (∀ i, P.map (f i).op s = 0) → s
    = 0) (hglue : ∀ (U : EtaleQCQS S) (m : ℕ) (V : Fin m → EtaleQCQS S) (f : ∀ i, V i ⟶ U), (⋃ i,
    range (f i).hom.left = Set.univ) → ∀ x : ∀ i, P.obj (op (V i)), (∀ (i j : Fin m) (W : EtaleQCQS
    S) (p₁ : W ⟶ V i) (p₂ : W ⟶ V j), p₁ ≫ f i = p₂ ≫ f j → P.map p₁.op (x i) = P.map p₂.op (x j)) →
    ∃ s : P.obj (op U), ∀ i, P.map (f i).op s = x i) : Presheaf.IsSheaf (qcqsEtaleTopology S) P
    := by
  let ιS := EtaleQCQS.ι S
  have htype : Presieve.IsSheaf (qcqsEtaleTopology S) (P ⋙ forget AddCommGrpCat.{u}) := by
    intro U R hR x hx; have hR' : R.functorPushforward ιS ∈ S.smallEtaleTopology U.obj :=
      (Functor.IsDenseSubsite.functorPushforward_mem_iff (J := qcqsEtaleTopology S)
        (K := S.smallEtaleTopology) (G := ιS)).mpr hR
    have : CompactSpace U.obj.left := U.property.1
    obtain ⟨m, V, f, hVf, hcov⟩ := exists_fin_affine_etale_cover_of_mem_smallEtaleTopology hR'
    have hlift (i : Fin m) : ∃ (W : EtaleQCQS S) (g : W ⟶ U), R g ∧ range g.hom.left = range (f
      i).left := by
      have : IsAffine (V i).left := (hVf i).1
      let W : EtaleQCQS S := ⟨V i, inferInstance, inferInstance⟩
      obtain ⟨Y, b, a, hRb, hfac⟩ := (hVf i).2.1; let a' : W ⟶ Y := ιS.preimage a
      have hfac' : (a' ≫ b).hom = f i := by
        change ιS.map (a' ≫ b) = f i; rw [Functor.map_comp, ιS.map_preimage]; exact hfac.symm
      exact ⟨W, a' ≫ b, R.downward_closed hRb a', by rw [hfac']⟩
    choose V' f' hf' hrange using hlift
    have hcov' : ⋃ i, range (f' i).hom.left = Set.univ := by simpa [hrange] using hcov
    obtain ⟨s, hs⟩ := hglue U m V' f' hcov' (fun i ↦ x (f' i) (hf' i)) fun i j _ p₁ p₂ hp ↦
      hx p₁ p₂ (hf' i) (hf' j) hp
    refine ⟨s, fun W g hRg ↦ ?_, fun t ht ↦ ?_⟩
    · let Q (i : Fin m) := qcqsPullback g (f' i)
      let p₁ (i : Fin m) : Q i ⟶ W := ObjectProperty.homMk (pullback.fst g.hom (f' i).hom)
      let p₂ (i : Fin m) : Q i ⟶ V' i := ObjectProperty.homMk (pullback.snd g.hom (f' i).hom)
      have hp (i : Fin m) : p₁ i ≫ g = p₂ i ≫ f' i := ObjectProperty.hom_ext _ pullback.condition
      have hpcov : ⋃ i, range (p₁ i).hom.left = Set.univ := Set.eq_univ_iff_forall.mpr fun w ↦ by
        obtain ⟨i, v, hv⟩ := mem_iUnion.mp (hcov'.symm ▸ mem_univ (g.hom.left w))
        let e := PreservesPullback.iso (Scheme.Etale.forget S ⋙ Over.forget S) g.hom (f' i).hom
        obtain ⟨z, hzw, -⟩ := Scheme.Pullback.exists_preimage_pullback w v hv.symm
        have hF := PreservesPullback.iso_inv_fst
          (Scheme.Etale.forget S ⋙ Over.forget S) g.hom (f' i).hom
        exact mem_iUnion.mpr ⟨i, e.inv z, (Scheme.Hom.comp_apply e.inv _ z).symm.trans
          ((congrArg (fun m : _ ⟶ W.obj.left ↦ m z) hF).trans hzw)⟩
      let xW : P.obj (op W) := x g hRg
      exact sub_eq_zero.mp <| hsep W m Q p₁ hpcov (P.map g.op s - xW) fun i ↦ by
        rw [map_sub, sub_eq_zero, ← comp_apply, ← P.map_comp, ← op_comp, hp i, op_comp, P.map_comp,
          comp_apply, hs i]; exact (hx (p₁ i) (p₂ i) hRg (hf' i) (hp i)).symm
    · let tU : P.obj (op U) := t
      exact sub_eq_zero.mp <| hsep U m V' f' hcov' (tU - s) fun i ↦ by
        rw [map_sub, sub_eq_zero]; exact (ht (f' i) (hf' i)).trans (hs i).symm
  exact fun E U R hR ↦ ((Presieve.isSheafFor_comp_forget_addCommGrpCat_iff _ P).mp (htype R hR)) _
end EtaleQCQS
/-! ### 4. Exact Pullback, Pushforward, and Stalks on Small Étale Sites -/
section SmallEtaleFunctoriality
variable {X Y Z : Scheme.{u}}
private abbrev mpMk := @MorphismProperty.Over.homMk
private abbrev mpW := @MorphismProperty.Over.w
private abbrev Ab := AddCommGrpCat.{u}
private abbrev etT (S : Scheme.{u}) := Scheme.smallEtaleTopology S
private abbrev sbc {S T : Scheme.{u}} (f : S ⟶ T) := f.smallEtaleBaseChange
private abbrev sbcI {S T : Scheme.{u}} (f : S ⟶ T) := f.smallEtaleBaseChangeCompForgetIso
private abbrev EtF (S : Scheme.{u}) := Scheme.Etale.forget S
private abbrev EtFF (S : Scheme.{u}) := Scheme.Etale.forgetFullyFaithful S
/-- Projection `(f.smallEtaleBaseChange.obj U).left ⟶ U.left`. -/
def smallEtaleBaseChangeProj (f : X ⟶ Y) (U : Y.Etale) : (f.smallEtaleBaseChange.obj U).left ⟶
    U.left := ((Over.forget X).map ((sbcI f).app U).hom) ≫ pullback.fst U.hom f
private abbrev sbcP {S T : Scheme.{u}} (f : S ⟶ T) := smallEtaleBaseChangeProj f
lemma smallEtaleBaseChange_scheme_hom_ext {T : Scheme.{u}} (f : X ⟶ Y) (U : Y.Etale) {α β : T ⟶
    (f.smallEtaleBaseChange.obj U).left} (h₁ : α ≫ smallEtaleBaseChangeProj f U = β ≫
    smallEtaleBaseChangeProj f U) (h₂ : α ≫ (f.smallEtaleBaseChange.obj U).hom = β ≫
    (f.smallEtaleBaseChange.obj U).hom) : α = β := by
  let eU : ((sbc f).obj U).left ≅ pullback U.hom f := (Over.forget X).mapIso ((sbcI f).app U)
  refine (cancel_mono eU.hom).1 <| pullback.hom_ext
    ((assoc _ _ _).trans <| h₁.trans (assoc _ _ _).symm) ?_
  have hw (γ : T ⟶ ((sbc f).obj U).left) : (γ ≫ eU.hom) ≫ pullback.snd U.hom f =
      γ ≫ ((sbc f).obj U).hom := (assoc _ _ _).trans (congrArg (γ ≫ ·) (Over.w _))
  exact (hw α).trans <| h₂.trans (hw β).symm
lemma smallEtaleBaseChange_hom_ext (f : X ⟶ Y) {W : X.Etale} {U : Y.Etale} {α β : W ⟶
    f.smallEtaleBaseChange.obj U} (h : α.left ≫ smallEtaleBaseChangeProj f U = β.left ≫
    smallEtaleBaseChangeProj f U) : α = β := (EtFF X).map_injective <| Over.OverMorphism.ext <|
    smallEtaleBaseChange_scheme_hom_ext f U h ((mpW α).trans (mpW β).symm)
lemma smallEtaleBaseChangeProj_comp_hom (f : X ⟶ Y) (U : Y.Etale) :
    smallEtaleBaseChangeProj f U ≫ U.hom = (f.smallEtaleBaseChange.obj U).hom ≫ f :=
  (assoc _ _ _).trans <| (congrArg (_ ≫ ·) (pullback.condition (f := U.hom) (g := f)))
    |>.trans <| (assoc _ _ _).symm.trans <| congrArg (· ≫ f) (Over.w _)
/-- Canonical isomorphism `(f.smallEtaleBaseChange.obj U).left ≅ pullback f U.hom`. -/
def smallEtaleBaseChangeIsoPullback (f : X ⟶ Y) (U : Y.Etale) : (f.smallEtaleBaseChange.obj U).left
    ≅ pullback f U.hom := (Over.forget X).mapIso ((sbcI f).app U) ≪≫ pullbackSymmetry U.hom f
private abbrev sbcPb {S T : Scheme.{u}} (f : S ⟶ T) := smallEtaleBaseChangeIsoPullback f
@[reassoc] lemma smallEtaleBaseChangeIsoPullback_hom_fst (f : X ⟶ Y) (U : Y.Etale) :
    (smallEtaleBaseChangeIsoPullback f U).hom ≫ pullback.fst f U.hom =
      (f.smallEtaleBaseChange.obj U).hom := (assoc _ _ _).trans <|
  (congrArg (_ ≫ ·) (pullbackSymmetry_hom_comp_fst U.hom f)).trans (Over.w _)
@[reassoc] lemma smallEtaleBaseChangeIsoPullback_hom_snd (f : X ⟶ Y) (U : Y.Etale) :
    (smallEtaleBaseChangeIsoPullback f U).hom ≫ pullback.snd f U.hom =
      smallEtaleBaseChangeProj f U :=
  (assoc _ _ _).trans (congrArg (_ ≫ ·) (pullbackSymmetry_hom_comp_snd U.hom f))
lemma isPullback_smallEtaleBaseChange_map (f : X ⟶ Y) {V U : Y.Etale} (v : V ⟶ U) :
    IsPullback (f.smallEtaleBaseChange.map v).left (smallEtaleBaseChangeProj f V)
      (smallEtaleBaseChangeProj f U) v.left := by
  let eV : ((sbc f).obj V).left ≅ pullback V.hom f := (Over.forget X).mapIso ((sbcI f).app V)
  let eU : ((sbc f).obj U).left ≅ pullback U.hom f := (Over.forget X).mapIso ((sbcI f).app U)
  let m : pullback V.hom f ⟶ pullback U.hom f := pullback.map V.hom f U.hom f v.left (𝟙 X) (𝟙 Y)
    ((comp_id V.hom).trans (mpW v).symm) ((comp_id f).trans (id_comp f).symm)
  have hpb0 : IsPullback m (pullback.fst V.hom f) (pullback.fst U.hom f) v.left :=
    IsPullback.of_right (by
      rw [show m ≫ pullback.snd U.hom f = pullback.snd V.hom f by
        dsimp [m]; rw [pullback.lift_snd, comp_id], mpW v]
      exact (of_hasPullback V.hom f).flip) (pullback.lift_fst ..) (of_hasPullback U.hom f).flip
  exact hpb0.of_iso eV.symm eU.symm (Iso.refl _) (Iso.refl _)
    (by dsimp [Iso.symm]; rw [Iso.comp_inv_eq, assoc, Iso.eq_inv_comp]
        exact (congrArg CommaMorphism.left ((sbcI f).hom.naturality v)).symm)
    (Iso.inv_hom_id_assoc eV _).symm (Iso.inv_hom_id_assoc eU _).symm (by simp)
lemma range_smallEtaleBaseChange_map (f : X ⟶ Y) {V U : Y.Etale} (v : V ⟶ U) : range
    (f.smallEtaleBaseChange.map v).left = smallEtaleBaseChangeProj f U ⁻¹' range v.left := by
  have hpb := isPullback_smallEtaleBaseChange_map f v
  have hsurj : range (hpb.isoPullback.hom : _ ⟶ _) = Set.univ :=
    hpb.isoPullback.hom.homeomorph.surjective.range_eq
  rw [hpb.isoPullback_hom_fst.symm, Scheme.Hom.comp_base, TopCat.coe_comp, range_comp, hsurj,
    Set.image_univ, Scheme.Pullback.range_fst]
lemma preservesFiniteLimits_smallEtaleBaseChange (f : X ⟶ Y) :
    PreservesFiniteLimits f.smallEtaleBaseChange :=
  have := preservesFiniteLimits_of_natIso (sbcI f).symm
  ⟨fun _ _ _ ↦ ⟨fun {_} ↦ preservesLimit_of_reflects_of_preserves _ (EtF X)⟩⟩
lemma representablyFlat_smallEtaleBaseChange (f : X ⟶ Y) :
    RepresentablyFlat f.smallEtaleBaseChange :=
  have := preservesFiniteLimits_smallEtaleBaseChange f; flat_of_preservesFiniteLimits _
lemma coverPreserving_smallEtaleBaseChange (f : X ⟶ Y) : CoverPreserving (Scheme.smallEtaleTopology
    Y) (Scheme.smallEtaleTopology X) f.smallEtaleBaseChange where
  cover_preserve {U} R hR := (Scheme.mem_smallEtaleTopology_iff _).mpr fun x ↦ by
    obtain ⟨V, g, v, hRg, hgv⟩ := (Scheme.mem_smallEtaleTopology_iff R).mp hR (sbcP f U x)
    obtain ⟨z, hz⟩ : x ∈ range ((sbc f).map g).left := by
      rw [range_smallEtaleBaseChange_map]; exact ⟨v, hgv⟩
    exact ⟨(sbc f).obj V, (sbc f).map g, z, Sieve.image_mem_functorPushforward _ _ hRg, hz⟩
lemma isContinuous_smallEtaleBaseChange (f : X ⟶ Y) : f.smallEtaleBaseChange.IsContinuous
    (Scheme.smallEtaleTopology Y) (Scheme.smallEtaleTopology X) :=
  have := representablyFlat_smallEtaleBaseChange f
  Functor.isContinuous_iff_coverPreserving.mpr (coverPreserving_smallEtaleBaseChange f)
/-- The pushforward of étale sheaves along `f : X ⟶ Y` (direct image `f_*`). -/
@[expose] def smallEtalePushforward (f : X ⟶ Y) (A : Type v) [Category.{u} A] :
    Sheaf (Scheme.smallEtaleTopology X) A ⥤ Sheaf (Scheme.smallEtaleTopology Y) A :=
  @Functor.sheafPushforwardContinuous _ _ _ _ f.smallEtaleBaseChange A _ (Scheme.smallEtaleTopology
    Y) (Scheme.smallEtaleTopology X) (isContinuous_smallEtaleBaseChange f)
@[simp] lemma smallEtalePushforward_obj_obj (f : X ⟶ Y) (A : Type v) [Category.{u} A]
    (F : Sheaf (Scheme.smallEtaleTopology X) A) (U : Y.Etaleᵒᵖ) : ((smallEtalePushforward f A).obj
    F).obj.obj U = F.obj.obj (op (f.smallEtaleBaseChange.obj U.unop)) := rfl
private def pointSmallEtaleComapFiberIso (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s :
    Spec (.of Ω) ⟶ X) : sbc f ⋙ (Scheme.pointSmallEtale s).fiber ≅ (Scheme.pointSmallEtale (s ≫
    f)).fiber :=
  let adj := Over.mapPullbackAdj f; NatIso.ofComponents (fun U ↦
    let eU := (sbcI f).app U; let eq := adj.homEquiv (Over.mk s) ((EtF Y).obj U)
    ⟨TypeCat.ofHom fun u ↦ eq.symm ((u : Over.mk s ⟶ _) ≫ eU.hom),
     TypeCat.ofHom fun v ↦ eq (v : (Over.map f).obj (Over.mk s) ⟶ _) ≫ eU.inv,
     ConcreteCategory.hom_ext _ _ fun u ↦ by
       let u' : Over.mk s ⟶ (sbc f ⋙ EtF X).obj U := u
       change eq (eq.symm (u' ≫ eU.hom)) ≫ eU.inv = u'
       rw [Equiv.apply_symm_apply, assoc, eU.hom_inv_id, comp_id],
     ConcreteCategory.hom_ext _ _ fun v ↦ (congrArg eq.symm ((assoc _ _ _).trans
       ((congrArg (_ ≫ ·) eU.inv_hom_id).trans (comp_id _)))).trans (Equiv.symm_apply_apply eq v)⟩)
    fun {U V} g ↦ ConcreteCategory.hom_ext _ _ fun u ↦ by
      let eU := (sbcI f).app U; let u' : Over.mk s ⟶ (sbc f ⋙ EtF X).obj U := u
      have h1 : (u' ≫ (sbc f ⋙ EtF X).map g) ≫ ((sbcI f).app V).hom = (u' ≫ eU.hom) ≫ (EtF Y ⋙
        Over.pullback f).map g := (assoc _ _ _).trans ((congrArg (u' ≫ ·) ((sbcI f).hom.naturality
        g)).trans (assoc _ _ _).symm)
      change (adj.homEquiv (Over.mk s) ((EtF Y).obj V)).symm ((u' ≫ (sbc f ⋙ EtF X).map g) ≫ ((sbcI
        f).app V).hom) = _
      rw [h1]; exact adj.homEquiv_naturality_right_symm (u' ≫ eU.hom) ((EtF Y).map g)
private def elementsEquivOfNatIso {C : Type*} [Category* C] {F G : C ⥤ Type u} (e : F ≅ G) :
    F.Elements ≌ G.Elements :=
  let toF {F' G' : C ⥤ Type u} (α : F' ⟶ G') : F'.Elements ⥤ G'.Elements :=
    { obj x := Functor.elementsMk G' x.1 (α.app x.1 x.2),
      map g := ⟨g.1, (congr_hom (α.naturality g.1) _).symm.trans (congrArg (α.app _) g.2)⟩ }
  ⟨toF e.hom, toF e.inv,
   NatIso.ofComponents (fun x ↦ ⟨⟨𝟙 x.1, by simp [toF]⟩, ⟨𝟙 x.1, by simp [toF]⟩,
     by ext; exact id_comp _, by ext; exact id_comp _⟩) (fun _ ↦ by ext; simp [toF]),
   NatIso.ofComponents (fun x ↦ ⟨⟨𝟙 x.1, by simp [toF]⟩, ⟨𝟙 x.1, by simp [toF]⟩,
     by ext; exact id_comp _, by ext; exact id_comp _⟩) (fun _ ↦ by ext; simp [toF]),
   fun _ ↦ by ext; exact id_comp _⟩
lemma initiallySmall_comap_smallEtale (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec
    (.of Ω) ⟶ X) : InitiallySmall.{u} (f.smallEtaleBaseChange ⋙ (Scheme.pointSmallEtale
    s).fiber).Elements := ⟨⟨InitialModel (Scheme.pointSmallEtale (s ≫ f)).fiber.Elements,
    inferInstance, fromInitialModel _ ⋙ (elementsEquivOfNatIso (pointSmallEtaleComapFiberIso f
    s)).inverse, inferInstance⟩⟩
section ConcreteA
variable (A : Type v) [Category.{u} A]
  {FA : A → A → Type*} {CA : A → Type u} [∀ a b, FunLike (FA a b) (CA a) (CA b)]
  [ConcreteCategory.{u} A FA] [PreservesLimits (forget A)] [HasColimits A] [HasLimits A]
  [(forget A).ReflectsIsomorphisms] [PreservesFilteredColimitsOfSize.{u, u} (forget A)]
include FA CA
instance isRightAdjoint_smallEtalePushforward (f : X ⟶ Y) :
    (smallEtalePushforward f A).IsRightAdjoint := by
  have := isContinuous_smallEtaleBaseChange f; let eS := equivSmallModel Y.AffineEtale
  let J := Scheme.AffineEtale.topology Y; let Js := eS.inverse.inducedTopology J
  have : eS.inverse.IsDenseSubsite Js J := by dsimp [Js]; infer_instance
  let G := eS.inverse ⋙ Scheme.AffineEtale.Spec Y ⋙ sbc f
  have : (Scheme.AffineEtale.Spec Y ⋙ sbc f).IsContinuous J (etT X) := Functor.isContinuous_comp _ _
    _ (etT Y) _
  have : G.IsContinuous Js (etT X) := Functor.isContinuous_comp _ _ Js J _
  have : (G.sheafPushforwardContinuous A Js (etT X)).IsRightAdjoint :=
    (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous G A Js _).isRightAdjoint
  let fPF := smallEtalePushforward f A
  let eqY := (Scheme.AffineEtale.sheafEquiv Y A).symm.trans (eS.sheafCongr _ Js A)
  have : (fPF ⋙ eqY.functor).IsRightAdjoint := Functor.isRightAdjoint_of_iso <| NatIso.ofComponents
    (F := G.sheafPushforwardContinuous A Js (etT X)) (G := fPF ⋙ eqY.functor) (fun _ ↦ ⟨⟨𝟙 _⟩, ⟨𝟙
    _⟩, ObjectProperty.hom_ext _ (comp_id _), ObjectProperty.hom_ext _ (comp_id _)⟩) fun φ ↦
    (fullyFaithfulSheafToPresheaf Js A).map_injective <| NatTrans.ext <| funext fun _ ↦ (comp_id
    (φ.hom.app _)).trans (id_comp _).symm
  exact Functor.isRightAdjoint_of_iso (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft fPF
    eqY.unitIso.symm ≪≫ Functor.rightUnitor _)
/-- The pullback (inverse image `f^*`) of étale sheaves along `f : X ⟶ Y`. -/
@[expose] def smallEtalePullback (f : X ⟶ Y) : Sheaf (Scheme.smallEtaleTopology Y) A ⥤
    Sheaf (Scheme.smallEtaleTopology X) A := (smallEtalePushforward f A).leftAdjoint
/-- The adjunction `f^* ⊣ f_*` between pullback and pushforward of étale sheaves along `f`. -/
@[expose] def smallEtaleAdjunction (f : X ⟶ Y) : smallEtalePullback A f ⊣
    smallEtalePushforward f A := Adjunction.ofIsRightAdjoint (smallEtalePushforward f A)
instance isLeftAdjoint_smallEtalePullback (f : X ⟶ Y) : (smallEtalePullback A f).IsLeftAdjoint :=
  (smallEtaleAdjunction A f).isLeftAdjoint
/-- **Stalk compatibility of étale pullback:** `(f^* F)_s ≅ F_{f(s)}` naturally in `F`. -/
def smallEtalePullbackStalkIso (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) : smallEtalePullback A f ⋙ (Scheme.pointSmallEtale s).sheafFiber ≅
      (Scheme.pointSmallEtale (s ≫ f)).sheafFiber := by
  have := representablyFlat_smallEtaleBaseChange f; have := isContinuous_smallEtaleBaseChange f
  have : (f.smallEtaleBaseChange.sheafPushforwardContinuous A (etT Y) (etT X)).IsRightAdjoint :=
    isRightAdjoint_smallEtalePushforward A f
  have := initiallySmall_comap_smallEtale f s
  let hPt : (Scheme.pointSmallEtale s).comap (sbc f) (coverPreserving_smallEtaleBaseChange f) ⟶
      Scheme.pointSmallEtale (s ≫ f) := ⟨(pointSmallEtaleComapFiberIso f s).inv⟩
  have : IsIso hPt := (GrothendieckTopology.Point.isIso_iff_isIso_hom hPt).mpr
    (inferInstanceAs (IsIso (pointSmallEtaleComapFiberIso f s).inv))
  exact ((Scheme.pointSmallEtale s).sheafFiberComapIso (sbc f)
    (coverPreserving_smallEtaleBaseChange f) A).symm ≪≫ (asIso hPt.sheafFiber).symm
end ConcreteA
instance additive_smallEtalePullback (f : X ⟶ Y) :
    (smallEtalePullback AddCommGrpCat.{u} f).Additive :=
  have := Functor.additive_of_preserves_binary_products (smallEtalePushforward f Ab.{u})
  (smallEtaleAdjunction Ab.{u} f).left_adjoint_additive
instance preservesFiniteColimits_smallEtalePullback (f : X ⟶ Y) :
    PreservesFiniteColimits (smallEtalePullback AddCommGrpCat.{u} f) :=
  have := (smallEtaleAdjunction Ab.{u} f).leftAdjoint_preservesColimits.{0, 0}; inferInstance
/-- **Exactness of étale pullback:** `smallEtalePullback AddCommGrpCat.{u} f` is exact. -/
instance preservesFiniteLimits_smallEtalePullback (f : X ⟶ Y) :
    PreservesFiniteLimits (smallEtalePullback AddCommGrpCat.{u} f) := by
  let P : ObjectProperty (etT X).Point := ObjectProperty.ofObj fun x : X ↦
    Scheme.pointSmallEtale ((Scheme.SpecToEquivOfField (SeparableClosure (X.residueField x)) X).symm
      ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩)
  have hcons := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
    Ab.{u}
  let pb := smallEtalePullback Ab.{u} f
  have hpres (Φ : P.FullSubcategory) : PreservesFiniteLimits (pb ⋙ Φ.obj.sheafFiber) := by
    rcases Φ with ⟨_, ⟨x⟩⟩
    exact preservesFiniteLimits_of_natIso (smallEtalePullbackStalkIso Ab.{u} f _).symm
  refine ⟨fun _ _ _ ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩
  let d := limit.cone (K ⋙ pb); let hd := limit.isLimit (K ⋙ pb); let comp := hd.lift (pb.mapCone c)
  have : ∀ Φ : P.FullSubcategory, IsIso (Φ.obj.sheafFiber.map comp) := fun Φ ↦ by
    have := hpres Φ; have h1 := isLimitOfPreserves (pb ⋙ Φ.obj.sheafFiber) hc
    have h2 := isLimitOfPreserves Φ.obj.sheafFiber hd
    rw [show Φ.obj.sheafFiber.map comp = (IsLimit.conePointUniqueUpToIso h1 h2).hom from h2.hom_ext
      fun j ↦ by
      dsimp [comp, hd]; rw [← Φ.obj.sheafFiber.map_comp, limit.lift_π]
      exact (IsLimit.conePointUniqueUpToIso_hom_comp h1 h2 j).symm]
    infer_instance
  have : IsIso comp := hcons.isIso comp
  exact ⟨IsLimit.ofIsoLimit hd (Cone.ext (c := d) (c' := pb.mapCone c) (asIso comp).symm
    fun j ↦ (IsIso.eq_inv_comp comp).mpr (hd.fac _ j))⟩
lemma isGrothendieckAbelian_smallEtaleTopology (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u} (Sheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u}) :=
  have : EssentiallySmall.{u} X.AffineEtale := inferInstance
  have := Sheaf.isGrothendieckAbelian_of_essentiallySmall (Scheme.AffineEtale.topology X) Ab.{u}
  IsGrothendieckAbelian.of_equivalence (Scheme.AffineEtale.sheafEquiv X Ab.{u})
/-- Canonical isomorphism `(𝟙 X).smallEtaleBaseChange ≅ 𝟭 X.Etale`. -/
def smallEtaleBaseChangeId (X : Scheme.{u}) : Scheme.Hom.smallEtaleBaseChange (𝟙 X) ≅ 𝟭 X.Etale :=
  NatIso.ofComponents (fun U ↦ (EtFF X).preimageIso ((sbcI (𝟙 X)).app U ≪≫
      (Over.pullbackId (C := Scheme.{u}) (X := X)).app ((EtF X).obj U)))
    (fun g ↦ (EtFF X).map_injective <| by
      simp only [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
        Functor.FullyFaithful.map_preimage, Iso.trans_hom, assoc, Functor.id_map]
      have h1 := (sbcI (𝟙 X)).hom.naturality g; simp only [Functor.comp_map] at h1
      change _ ≫ (sbcI (𝟙 X)).hom.app _ ≫ _ = _; rw [reassoc_of% h1]
      exact congrArg (_ ≫ ·) ((Over.pullbackId (C := Scheme.{u}) (X := X)).hom.naturality _))
/-- Canonical isomorphism `(f ≫ g).smallEtaleBaseChange ≅ g^* ⋙ f^*`. -/
def smallEtaleBaseChangeComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).smallEtaleBaseChange ≅ g.smallEtaleBaseChange ⋙ f.smallEtaleBaseChange :=
  NatIso.ofComponents (fun U ↦ (EtFF X).preimageIso ((sbcI (f ≫ g)).app U ≪≫
      (Over.pullbackComp f g).app ((EtF Z).obj U) ≪≫
      (Over.pullback f).mapIso ((sbcI g).app U).symm ≪≫ ((sbcI f).app ((sbc g).obj U)).symm))
    (fun h ↦ (EtFF X).map_injective <| by
      simp only [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
        Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
        Functor.comp_map, assoc]
      have h1 := (sbcI (f ≫ g)).hom.naturality h
      have h2 := (Over.pullbackComp f g).hom.naturality ((EtF Z).map h)
      have h3 := (Over.pullback f).congr_map ((sbcI g).inv.naturality h)
      have h4 := (sbcI f).inv.naturality ((sbc g).map h)
      simp only [Functor.comp_map, Functor.map_comp] at h1 h2 h3 h4
      change _ ≫ (sbcI (f ≫ g)).hom.app _ ≫ (Over.pullbackComp f g).hom.app _ ≫
          (Over.pullback f).map ((sbcI g).inv.app _) ≫ (sbcI f).inv.app _ = _
      rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, h4]; rfl)
/-- Congruence isomorphism `f₁.smallEtaleBaseChange ≅ f₂.smallEtaleBaseChange` for `f₁ = f₂`. -/
def smallEtaleBaseChangeEq {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) : f₁.smallEtaleBaseChange ≅
    f₂.smallEtaleBaseChange := eqToIso (congrArg Scheme.Hom.smallEtaleBaseChange h)
@[reassoc] lemma smallEtaleBaseChange_map_proj (f : X ⟶ Y) {U V : Y.Etale} (g : U ⟶ V) :
    (f.smallEtaleBaseChange.map g).left ≫ smallEtaleBaseChangeProj f V =
      smallEtaleBaseChangeProj f U ≫ g.left :=
  (assoc _ _ _).symm.trans <| (congrArg (· ≫ pullback.fst V.hom f)
    (congrArg CommaMorphism.left ((sbcI f).hom.naturality g))).trans <| (assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) (pullback.lift_fst ..)).trans (assoc _ _ _).symm
lemma smallEtaleBaseChangeId_hom_left (X : Scheme.{u}) (U : X.Etale) :
    ((smallEtaleBaseChangeId X).hom.app U).left = smallEtaleBaseChangeProj (𝟙 X) U :=
  (congrArg CommaMorphism.left <| (EtFF X).map_preimage (((sbcI (𝟙 X)).app U ≪≫
    (Over.pullbackId (C := Scheme.{u}) (X := X)).app ((EtF X).obj U)).hom)).trans
    (congrArg (_ ≫ ·) ((congrArg CommaMorphism.left <| conjugateEquiv_adjunction_id
      (Over.mapPullbackAdj (𝟙 X)) (Over.mapId X).inv ((EtF X).obj U)).trans (id_comp _)))
lemma smallEtaleBaseChangeComp_hom_proj (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Etale) :
    ((smallEtaleBaseChangeComp f g).hom.app U).left ≫
        smallEtaleBaseChangeProj f (g.smallEtaleBaseChange.obj U) ≫ smallEtaleBaseChangeProj g U =
      smallEtaleBaseChangeProj (f ≫ g) U := by
  let A := (EtF Z).obj U; let eG := (Over.forget Y).mapIso ((sbcI g).app U)
  let eF := (Over.forget X).mapIso ((sbcI f).app ((sbc g).obj U))
  let eFG := (Over.forget X).mapIso ((sbcI (f ≫ g)).app U)
  have hcomp : ((Over.pullbackComp f g).hom.app A).left ≫ pullback.fst (pullback.snd U.hom g) f ≫
    pullback.fst U.hom g = pullback.fst U.hom (f ≫ g) := (congrArg CommaMorphism.left <|
    conjugateEquiv_counit (Over.mapPullbackAdj (f ≫ g)) ((Over.mapPullbackAdj f).comp
    (Over.mapPullbackAdj g)) (Over.mapComp f g).inv A).trans (id_comp _)
  have hnat : ((Over.pullback f).map ((sbcI g).app U).inv).left ≫ pullback.fst _ f ≫ sbcP g U =
      pullback.fst (pullback.snd U.hom g) f ≫ pullback.fst U.hom g :=
    (assoc _ _ _).symm.trans <| (congrArg (· ≫ sbcP g U) (pullback.lift_fst ..)).trans <|
      (assoc _ _ _).trans <| congrArg (pullback.fst _ f ≫ ·) <| (assoc _ _ _).symm.trans <|
        (congrArg (· ≫ pullback.fst U.hom g) eG.inv_hom_id).trans (id_comp _)
  have h0 : ((smallEtaleBaseChangeComp f g).hom.app U).left = eFG.hom ≫ ((Over.pullbackComp f
    g).hom.app A).left ≫ ((Over.pullback f).map ((sbcI g).app U).inv).left ≫ eF.inv :=
    congrArg CommaMorphism.left <| (EtFF X).map_preimage _
  have hf : ((smallEtaleBaseChangeComp f g).hom.app U).left ≫ eF.hom = eFG.hom ≫
      ((Over.pullbackComp f g).hom.app A).left ≫ ((Over.pullback f).map ((sbcI g).app U).inv).left
        :=
    (congrArg (· ≫ eF.hom) h0).trans <| (assoc _ _ _).trans <| congrArg (eFG.hom ≫ ·) <|
      (assoc _ _ _).trans <| congrArg (_ ≫ ·) <| (assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) eF.inv_hom_id).trans (comp_id _)
  exact (assoc _ _ _).symm.trans <| (assoc _ _ _).symm.trans <| (congrArg (· ≫ pullback.fst _ f ≫
    sbcP g U) hf).trans <| (assoc _ _ _).trans <| congrArg (eFG.hom ≫ ·) <| (assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) hnat).trans hcomp
lemma smallEtaleBaseChangeEq_hom_proj {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) (U : Y.Etale) :
    ((smallEtaleBaseChangeEq h).hom.app U).left ≫ smallEtaleBaseChangeProj f₂ U =
      smallEtaleBaseChangeProj f₁ U := by subst h; exact id_comp _
lemma smallEtaleBaseChange_triple_ext {W : Scheme.{u}} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) {U :
    Z.Etale} {A : W.Etale} {a b : A ⟶ f.smallEtaleBaseChange.obj (g.smallEtaleBaseChange.obj
    (h.smallEtaleBaseChange.obj U))} (heq : a.left ≫ smallEtaleBaseChangeProj f _ ≫
    smallEtaleBaseChangeProj g _ ≫ smallEtaleBaseChangeProj h U = b.left ≫ smallEtaleBaseChangeProj
    f _ ≫ smallEtaleBaseChangeProj g _ ≫ smallEtaleBaseChangeProj h U) : a = b := by
  let U₂ := (sbc h).obj U; let U₁ := (sbc g).obj U₂
  have hw1 (γ : A ⟶ (sbc f).obj U₁) : (γ.left ≫ sbcP f U₁) ≫ U₁.hom = A.hom ≫ f := by
    rw [assoc, smallEtaleBaseChangeProj_comp_hom, ← assoc, mpW γ]
  have hw2 (γ : A ⟶ _) : ((γ.left ≫ sbcP f U₁) ≫ sbcP g U₂) ≫ U₂.hom = A.hom ≫ f ≫ g := by
    rw [assoc, smallEtaleBaseChangeProj_comp_hom, ← assoc, hw1, assoc]
  exact smallEtaleBaseChange_hom_ext f <| smallEtaleBaseChange_scheme_hom_ext g U₂
    (smallEtaleBaseChange_scheme_hom_ext h U (by simpa only [assoc] using heq)
      ((hw2 a).trans (hw2 b).symm)) ((hw1 a).trans (hw1 b).symm)
/-- Abelian sheaves on the small étale site of a scheme `S`. -/
abbrev EtaleAbSheaf (S : Scheme.{u}) := Sheaf (Scheme.smallEtaleTopology S) AddCommGrpCat.{u}
attribute [local instance low] AlgebraicGeometry.Scheme.instAbelianSheafEtaleSmallEtaleTopology
private abbrev etPf {S T : Scheme.{u}} (f : S ⟶ T) := smallEtalePushforward f AddCommGrpCat.{u}
private abbrev etPb {S T : Scheme.{u}} (f : S ⟶ T) := smallEtalePullback AddCommGrpCat.{u} f
private abbrev etAdj {S T : Scheme.{u}} (f : S ⟶ T) := smallEtaleAdjunction AddCommGrpCat.{u} f
private abbrev bcId := @smallEtaleBaseChangeId
private abbrev bcComp := @smallEtaleBaseChangeComp
private abbrev bcEq := @smallEtaleBaseChangeEq
private abbrev ZAb := AddCommGrpCat.of (ULift.{u} ℤ)
private abbrev ptEt := @Scheme.pointSmallEtale
private abbrev covPres := @coverPreserving_smallEtaleBaseChange
private abbrev shAdj (S : Scheme.{u}) := sheafificationAdjunction (etT S) Ab.{u}
private abbrev cObj (S : Scheme.{u}) := (constantSheaf (etT S) Ab.{u}).obj ZAb
scoped instance (S : Scheme.{u}) : IsGrothendieckAbelian.{u} (EtaleAbSheaf S) :=
  isGrothendieckAbelian_smallEtaleTopology S
scoped instance (S : Scheme.{u}) : HasExt.{u} (EtaleAbSheaf S) := inferInstance
scoped instance (f : X ⟶ Y) : RepresentablyFlat f.smallEtaleBaseChange :=
  representablyFlat_smallEtaleBaseChange f
scoped instance (f : X ⟶ Y) : f.smallEtaleBaseChange.Final := ⟨fun _ ↦ IsCofiltered.isConnected _⟩
scoped instance (f : X ⟶ Y) : f.smallEtaleBaseChange.IsContinuous (Scheme.smallEtaleTopology Y)
    (Scheme.smallEtaleTopology X) := isContinuous_smallEtaleBaseChange f
scoped instance (f : X ⟶ Y) : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
    (Scheme.smallEtaleTopology Y) (Scheme.smallEtaleTopology X)).IsRightAdjoint :=
  isRightAdjoint_smallEtalePushforward AddCommGrpCat.{u} f
scoped instance (f : X ⟶ Y) : PreservesFiniteLimits (f.smallEtaleBaseChange.sheafPullback
    AddCommGrpCat.{u} (Scheme.smallEtaleTopology Y) (Scheme.smallEtaleTopology X)) :=
  preservesFiniteLimits_smallEtalePullback f
private lemma toPresheafFiber_unit_smallEtalePullback (f : X ⟶ Y) (F : EtaleAbSheaf Y)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    [InitiallySmall.{u} (sbc f ⋙ (ptEt s).fiber).Elements]
    (U : Y.Etale) (u : (ptEt s).fiber.obj ((sbc f).obj U)) :
    let Φ := ptEt s; let Φc := Φ.comap (sbc f) (covPres f)
    let e : Φc.sheafFiber (A := Ab.{u}) ≅ etPb f ⋙ Φ.sheafFiber := (Φc.skyscraperSheafAdjunction (A
      := Ab.{u})).leftAdjointUniq ((etAdj f).comp Φ.skyscraperSheafAdjunction)
    Φc.toPresheafFiber U u F.obj ≫ e.hom.app F = ((etAdj f).unit.app F).hom.app (op U) ≫
      Φ.toPresheafFiber ((sbc f).obj U) u ((etPb f).obj F).obj := by
  intro Φ Φc e; let adj₁ := Φc.skyscraperSheafAdjunction (A := Ab.{u})
  let adj₂ := (etAdj f).comp Φ.skyscraperSheafAdjunction; let pbF := (etPb f).obj F
  have hL : (adj₁.unit.app F ≫ Φc.skyscraperSheafFunctor.map (e.hom.app F)).hom.app (op U) ≫
      Pi.π (fun _ ↦ Φ.sheafFiber.obj pbF) u = Φc.toPresheafFiber U u F.obj ≫ e.hom.app F := by
    rw [← Adjunction.homEquiv_apply adj₁ F _ (e.hom.app F)]
    exact (congrArg (fun α : F.obj ⟶ _ ↦ α.app (op U) ≫ Pi.π _ u)
      (Φc.skyscraperSheafAdjunction_homEquiv_apply_hom (A := Ab.{u}) (e.hom.app F))).trans
      (Φc.skyscraperPresheafHomEquiv_app_π (A := Ab.{u}) (e.hom.app F) U u)
  have hR : (adj₂.unit.app F).hom.app (op U) ≫ Pi.π (fun _ ↦ Φ.sheafFiber.obj pbF) u =
      ((etAdj f).unit.app F).hom.app (op U) ≫ Φ.toPresheafFiber ((sbc f).obj U) u pbF.obj :=
    (assoc _ _ _).trans <| congrArg (((etAdj f).unit.app F).hom.app (op U) ≫ ·) <| by
      change (Φ.skyscraperSheafAdjunction.unit.app pbF).hom.app _ ≫ _ = _
      rw [show (Φ.skyscraperSheafAdjunction.unit.app pbF).hom =
          Φ.skyscraperPresheafHomEquiv (𝟙 (Φ.presheafFiber.obj pbF.obj)) by
          rw [← Adjunction.homEquiv_id Φ.skyscraperSheafAdjunction]
          exact Φ.skyscraperSheafAdjunction_homEquiv_apply_hom (𝟙 _)]
      exact (Φ.skyscraperPresheafHomEquiv_app_π (𝟙 _) _ u).trans (comp_id _)
  exact hL.symm.trans <| (congrArg (fun α : F ⟶ Φc.skyscraperSheaf _ ↦ α.hom.app (op U) ≫ Pi.π (fun
    _ ↦ Φ.sheafFiber.obj pbF) u) (Adjunction.unit_leftAdjointUniq_hom_app adj₁ adj₂ F)).trans hR
/-- The terminal object `id_X : X ⟶ X` in `X.Etale`. -/
def etaleTop (X : Scheme.{u}) : X.Etale := Scheme.Etale.mk (𝟙 X)
/-- `etaleTop X` is terminal in `X.Etale`. -/
def isTerminalEtaleTop (X : Scheme.{u}) : IsTerminal (etaleTop X) :=
  IsTerminal.ofUniqueHom (fun U ↦ mpMk U.hom (comp_id _))
    (fun _ m ↦ MorphismProperty.Over.Hom.ext ((mpW m).trans (comp_id _).symm))
/-- `f.smallEtaleBaseChange.obj (etaleTop Y)` is terminal in `X.Etale`. -/
def isTerminalBaseChangeTop (f : X ⟶ Y) : IsTerminal (f.smallEtaleBaseChange.obj (etaleTop Y)) :=
  IsTerminal.ofUniqueHom (fun U ↦ (EtFF X).preimage
    ((Over.homMk (U := (EtF X).obj U) (V := (Over.pullback f).obj ((EtF Y).obj (etaleTop Y)))
      (pullback.lift (U.hom ≫ f) U.hom (comp_id _)) (pullback.lift_snd ..)) ≫
      ((sbcI f).app (etaleTop Y)).inv))
    (fun U m ↦ smallEtaleBaseChange_hom_ext f <| by
      have hm (g : U ⟶ (sbc f).obj (etaleTop Y)) : g.left ≫ sbcP f (etaleTop Y) = U.hom ≫ f := by
        rw [← comp_id (g.left ≫ sbcP f _)]
        change g.left ≫ sbcP f (etaleTop Y) ≫ (etaleTop Y).hom = _
        rw [smallEtaleBaseChangeProj_comp_hom, ← assoc, mpW g]
      exact (hm m).trans (hm _).symm)
private abbrev ptFiber (f : X ⟶ Y) (U : Y.Etale) (x : ((sbc f).obj U).left) :
    Spec (.of (SeparableClosure (((sbc f).obj U).left.residueField x))) ⟶ ((sbc f).obj U).left :=
  (Scheme.SpecToEquivOfField _ _).symm ⟨x, CommRingCat.ofHom
    (algebraMap (((sbc f).obj U).left.residueField x) _)⟩
private def ptComapIso (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X)
    [InitiallySmall.{u} (sbc f ⋙ (ptEt p).fiber).Elements] :
    ((ptEt p).comap (sbc f) (covPres f)).sheafFiber (A := Ab.{u}) ≅ etPb f ⋙ (ptEt p).sheafFiber :=
  (((ptEt p).comap (sbc f) (covPres f)).skyscraperSheafAdjunction (A := Ab.{u})).leftAdjointUniq
    ((etAdj f).comp (ptEt p).skyscraperSheafAdjunction)
lemma exists_etale_vanish_of_unit_eq_zero (f : X ⟶ Y) (F : EtaleAbSheaf Y) (U : Y.Etale) (s :
    F.obj.obj (op U)) (hs : ((smallEtaleAdjunction AddCommGrpCat.{u} f).unit.app F).hom.app (op U) s
    = 0) (x : (f.smallEtaleBaseChange.obj U).left) : ∃ (V : Y.Etale) (v : V ⟶ U), F.obj.map v.op s =
    0 ∧ x ∈ range (f.smallEtaleBaseChange.map v).left := by
  let q := ptFiber f U x; let p : Spec _ ⟶ X := q ≫ ((sbc f).obj U).hom
  let Φ := ptEt p; have := initiallySmall_comap_smallEtale f p
  let u : Φ.fiber.obj ((sbc f).obj U) := Over.homMk q rfl
  let Φc := Φ.comap (sbc f) (covPres f); let e := ptComapIso f p
  have h0 : Φc.toPresheafFiber U u F.obj s = Φc.toPresheafFiber U u F.obj 0 := by
    rw [map_zero]; exact (AddCommGrpCat.mono_iff_injective (e.hom.app F)).1 inferInstance <|
      (congr_hom (toPresheafFiber_unit_smallEtalePullback f F p U u) s).trans <|
        (congrArg (Φ.toPresheafFiber ((sbc f).obj U) u ((etPb f).obj F).obj) hs).trans
          ((map_zero _).trans (map_zero (e.hom.app F).hom).symm)
  obtain ⟨V, v, v_pt, hv_pt, hvs⟩ := (Φc.toPresheafFiber_eq_iff' U u s 0).mp h0
  rw [map_zero] at hvs
  let pt : Spec (.of (SeparableClosure (((sbc f).obj U).left.residueField x))) := default
  exact ⟨V, v, hvs, v_pt.left pt,
    (congrArg (fun α : Over.mk p ⟶ _ ↦ α.left pt) hv_pt).trans (by change q pt = x; simp [q])⟩
lemma exists_etale_germ_eq_of_pullback (f : X ⟶ Y) (F : EtaleAbSheaf Y) (U : Y.Etale) (t :
    ((smallEtalePullback AddCommGrpCat.{u} f).obj F).obj.obj (op (f.smallEtaleBaseChange.obj U))) (x
    : (f.smallEtaleBaseChange.obj U).left) : ∃ (V : Y.Etale) (r : F.obj.obj (op V)) (W : X.Etale) (_
    : IsAffine W.left) (a : W ⟶ f.smallEtaleBaseChange.obj V) (b : W ⟶ f.smallEtaleBaseChange.obj
    U), x ∈ range b.left ∧ (∃ O : (f.smallEtaleBaseChange.obj U).left.Opens, IsAffineOpen O ∧ range
    b.left ⊆ (O : Set (f.smallEtaleBaseChange.obj U).left)) ∧ ((smallEtalePullback AddCommGrpCat.{u}
    f).obj F).obj.map a.op (((smallEtaleAdjunction AddCommGrpCat.{u} f).unit.app F).hom.app (op V)
    r) = ((smallEtalePullback AddCommGrpCat.{u} f).obj F).obj.map b.op t := by
  let q := ptFiber f U x; let p : Spec _ ⟶ X := q ≫ ((sbc f).obj U).hom
  let Φ := ptEt p; have := initiallySmall_comap_smallEtale f p; let pbF := (etPb f).obj F
  let u : Φ.fiber.obj ((sbc f).obj U) := Over.homMk q rfl; let e := ptComapIso f p
  let Φc := Φ.comap (sbc f) (covPres f)
  obtain ⟨V₀, v₀_c, r₀, hr₀⟩ := Φc.toPresheafFiber_jointly_surjective
    (e.inv.app F (Φ.toPresheafFiber ((sbc f).obj U) u pbF.obj t))
  let v₀ : Φ.fiber.obj ((sbc f).obj V₀) := v₀_c
  let ηr₀ : pbF.obj.obj (op ((sbc f).obj V₀)) := ((etAdj f).unit.app F).hom.app _ r₀
  obtain ⟨P₀, pV₀, pU₀, -⟩ := IsCofilteredOrEmpty.cone_objs
    (Functor.elementsMk Φ.fiber ((sbc f).obj V₀) v₀) (Functor.elementsMk Φ.fiber ((sbc f).obj U) u)
  have hpV₀ : Φ.fiber.map pV₀.1 P₀.2 = v₀ := pV₀.2; have hpU₀ : Φ.fiber.map pU₀.1 P₀.2 = u := pU₀.2
  obtain ⟨W₀, g₀, w₁, hw₁, hg₀⟩ := (Φ.toPresheafFiber_eq_iff' P₀.1 P₀.2 _ _).mp <|
    (Φ.toPresheafFiber_w_apply pV₀.1 P₀.2 pbF.obj ηr₀).trans <|
      (hpV₀ ▸ ((congr_hom (toPresheafFiber_unit_smallEtalePullback f F p V₀ v₀) r₀).symm.trans <|
        (congrArg (e.hom.app F) hr₀).trans (congr_hom (e.inv_hom_id_app F) _))).trans
        (hpU₀ ▸ (Φ.toPresheafFiber_w_apply pU₀.1 P₀.2 pbF.obj t)).symm
  let b₀ : W₀ ⟶ (sbc f).obj U := g₀ ≫ pU₀.1
  let pt : Spec (.of (SeparableClosure (((sbc f).obj U).left.residueField x))) := default
  have hb₀w : b₀.left (w₁.left pt) = x := (congrArg (fun α : Over.mk p ⟶ _ ↦ α.left pt)
    ((congrArg (Φ.fiber.map pU₀.1) hw₁).trans hpU₀)).trans (by change q pt = x; simp [q])
  obtain ⟨_, ⟨OU, hOU, rfl⟩, hxOU, -⟩ :=
    ((sbc f).obj U).left.isBasis_affineOpens.exists_subset_of_mem_open (mem_univ x) isOpen_univ
  obtain ⟨RW, jW, _, ⟨zW, hzW⟩, hsub⟩ := Scheme.exists_affine_mem_range_and_range_subset (x :=
    w₁.left pt) (U := b₀.left ⁻¹ᵁ OU) (by change b₀.left (w₁.left pt) ∈ OU; rw [hb₀w]; exact hxOU)
  have : Etale (jW ≫ W₀.hom) := MorphismProperty.comp_mem _ jW W₀.hom inferInstance W₀.prop
  let W : X.Etale := Scheme.Etale.mk (jW ≫ W₀.hom); let ιW : W ⟶ W₀ := mpMk jW rfl
  refine ⟨V₀, r₀, W, inferInstanceAs (IsAffine (Spec (.of RW))), ιW ≫ g₀ ≫ pV₀.1, ιW ≫ b₀,
    ⟨zW, by change b₀.left (jW zW) = x; rw [hzW, hb₀w]⟩,
    ⟨OU, hOU, by rintro _ ⟨z, rfl⟩; exact hsub ⟨z, rfl⟩⟩, ?_⟩
  change pbF.obj.map (ιW ≫ g₀ ≫ pV₀.1).op ηr₀ = pbF.obj.map (ιW ≫ g₀ ≫ pU₀.1).op t
  simp only [op_comp, Functor.map_comp, comp_apply]; exact congrArg _ hg₀
private lemma sh_ext {S : Scheme.{u}} {F G : EtaleAbSheaf S} {α β : F ⟶ G} (h : ∀ U, α.hom.app U =
    β.hom.app U) : α = β := ObjectProperty.hom_ext _ (NatTrans.ext (funext h))
private def smallEtalePushforwardOfNatIso {u v : Y.Etale ⥤ X.Etale} (hu : u.IsContinuous (etT Y)
    (etT X)) (hv : v.IsContinuous (etT Y) (etT X)) (e : u ≅ v) : u.sheafPushforwardContinuous Ab.{u}
    (etT Y) (etT X) ≅ v.sheafPushforwardContinuous Ab.{u} (etT Y) (etT X) :=
  let mkM {u' v' : Y.Etale ⥤ X.Etale} (_ : u'.IsContinuous (etT Y) (etT X))
      (_ : v'.IsContinuous (etT Y) (etT X)) (α : v' ⟶ u') (F : EtaleAbSheaf X) :
      (u'.sheafPushforwardContinuous Ab.{u} (etT Y) (etT X)).obj F ⟶
        (v'.sheafPushforwardContinuous Ab.{u} (etT Y) (etT X)).obj F :=
    ⟨⟨fun U ↦ F.obj.map (α.app U.unop).op, fun _ _ g ↦ by
      change F.obj.map (u'.map g.unop).op ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map (v'.map g.unop).op
      rw [← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp, α.naturality]⟩⟩
  let mkC {u' v' : Y.Etale ⥤ X.Etale} (a : u' ⟶ v') (b : v' ⟶ u') (hab : a ≫ b = 𝟙 u')
      (F : EtaleAbSheaf X) (U : Y.Etaleᵒᵖ) :
      F.obj.map (b.app U.unop).op ≫ F.obj.map (a.app U.unop).op = 𝟙 _ := by
    rw [← F.obj.map_comp, ← op_comp, show a.app U.unop ≫ b.app U.unop = 𝟙 _ from
      congrArg (fun α : u' ⟶ u' ↦ α.app U.unop) hab, op_id]; exact F.obj.map_id _
  NatIso.ofComponents (fun F ↦ ⟨mkM hu hv e.inv F, mkM hv hu e.hom F, sh_ext (mkC e.hom e.inv
    e.hom_inv_id F), sh_ext (mkC e.inv e.hom e.inv_hom_id F)⟩) (fun φ ↦ sh_ext fun _ ↦
      (φ.hom.naturality _).symm)
private def shIdNatIso {F G : EtaleAbSheaf X ⥤ EtaleAbSheaf Y} (h : ∀ A, (F.obj A).obj = (G.obj
    A).obj) (hm : ∀ {A B} (φ : A ⟶ B) U, (F.map φ).hom.app U ≫ (eqToIso (h B)).hom.app U = (eqToIso
    (h A)).hom.app U ≫ (G.map φ).hom.app U) : F ≅ G := NatIso.ofComponents (fun A ↦ ⟨⟨(eqToIso (h
    A)).hom⟩, ⟨(eqToIso (h A)).inv⟩, ObjectProperty.hom_ext _ (eqToIso (h A)).hom_inv_id,
    ObjectProperty.hom_ext _ (eqToIso (h A)).inv_hom_id⟩) (fun φ ↦ sh_ext fun U ↦ hm φ U)
/-- Canonical isomorphism `(𝟙 X)_* ≅ 𝟭`. -/
def smallEtalePushforwardId (X : Scheme.{u}) : smallEtalePushforward (𝟙 X) AddCommGrpCat.{u} ≅ 𝟭
    (EtaleAbSheaf X) := smallEtalePushforwardOfNatIso inferInstance inferInstance (bcId X) ≪≫
    shIdNatIso (fun _ ↦ rfl) (fun _ _ ↦ (comp_id _).trans (id_comp _).symm)
/-- Canonical isomorphism `(f ≫ g)_* ≅ f_* ⋙ g_*`. -/
def smallEtalePushforwardComp (f : X ⟶ Y) (g : Y ⟶ Z) : smallEtalePushforward (f ≫ g)
    AddCommGrpCat.{u} ≅ smallEtalePushforward f AddCommGrpCat.{u} ⋙ smallEtalePushforward g
    AddCommGrpCat.{u} := smallEtalePushforwardOfNatIso inferInstance (Functor.isContinuous_comp (sbc
    g) (sbc f) (etT Z) (etT Y) (etT X)) (bcComp f g) ≪≫ shIdNatIso (fun _ ↦ rfl) (fun _ _ ↦ (comp_id
    _).trans (id_comp _).symm)
/-- Congruence isomorphism `f₁_* ≅ f₂_*` for `f₁ = f₂`. -/
def smallEtalePushforwardEq {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) : smallEtalePushforward f₁
    AddCommGrpCat.{u} ≅ smallEtalePushforward f₂ AddCommGrpCat.{u} := eqToIso (congrArg etPf h)
private abbrev pfId := @smallEtalePushforwardId
private abbrev pfComp := @smallEtalePushforwardComp
private abbrev pfEq := @smallEtalePushforwardEq
/-- Canonical isomorphism `(𝟙 X)^* ≅ 𝟭`. -/
def smallEtalePullbackId (X : Scheme.{u}) : smallEtalePullback AddCommGrpCat.{u} (𝟙 X) ≅ 𝟭
    (EtaleAbSheaf X) := (etAdj (𝟙 X)).leftAdjointUniq (Adjunction.id.ofNatIsoRight (pfId X).symm)
/-- Canonical isomorphism `(f ≫ g)^* ≅ g^* ⋙ f^*`. -/
def smallEtalePullbackComp (f : X ⟶ Y) (g : Y ⟶ Z) : smallEtalePullback AddCommGrpCat.{u} (f ≫ g) ≅
    smallEtalePullback AddCommGrpCat.{u} g ⋙ smallEtalePullback AddCommGrpCat.{u} f :=
  (etAdj (f ≫ g)).leftAdjointUniq (((etAdj g).comp (etAdj f)).ofNatIsoRight (pfComp f g).symm)
/-- Congruence isomorphism `f₁^* ≅ f₂^*` for `f₁ = f₂`. -/
def smallEtalePullbackEq {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) : smallEtalePullback AddCommGrpCat.{u} f₁ ≅
    smallEtalePullback AddCommGrpCat.{u} f₂ := eqToIso (congrArg etPb h)
private abbrev pbId := @smallEtalePullbackId
private abbrev pbComp := @smallEtalePullbackComp
lemma smallEtalePushforwardEq_inv_eq_symm {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) (F : EtaleAbSheaf X) :
    (smallEtalePushforwardEq h).inv.app F = (smallEtalePushforwardEq h.symm).hom.app F := by
  subst h; rfl
lemma smallEtalePushforwardEq_hom_trans {f₁ f₂ f₃ : X ⟶ Y} (h₁₂ : f₁ = f₂) (h₂₃ : f₂ = f₃)
    (F : EtaleAbSheaf X) : (smallEtalePushforwardEq (h₁₂.trans h₂₃)).hom.app F =
      (smallEtalePushforwardEq h₁₂).hom.app F ≫ (smallEtalePushforwardEq h₂₃).hom.app F := by
  subst h₁₂ h₂₃; exact (id_comp _).symm
lemma smallEtalePushforwardId_inv_app_app (F : EtaleAbSheaf X) (U : X.Etaleᵒᵖ) :
    ((smallEtalePushforwardId X).inv.app F).hom.app U =
      F.obj.map ((smallEtaleBaseChangeId X).hom.app U.unop).op := id_comp _
lemma smallEtalePushforwardComp_inv_app_app (f : X ⟶ Y) (g : Y ⟶ Z) (F : EtaleAbSheaf X)
    (U : Z.Etaleᵒᵖ) : ((smallEtalePushforwardComp f g).inv.app F).hom.app U =
      F.obj.map ((smallEtaleBaseChangeComp f g).hom.app U.unop).op := id_comp _
lemma smallEtalePushforwardEq_inv_app_app {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) (F : EtaleAbSheaf X)
    (U : Y.Etaleᵒᵖ) : ((smallEtalePushforwardEq h).inv.app F).hom.app U =
      F.obj.map ((smallEtaleBaseChangeEq h).hom.app U.unop).op := by
  subst h; exact (F.obj.map_id _).symm
private def cIso (f : X ⟶ Y) : (etPb f).obj (cObj Y) ≅ cObj X :=
  (sbc f).sheafPullbackConstantSheafIso Ab.{u} (etT Y) (etT X) ZAb
private lemma cIso_homEquiv (f : X ⟶ Y) {G : EtaleAbSheaf X} (φ : cObj X ⟶ G) :
    ((shAdj Y).comp (etAdj f)).homEquiv _ G ((cIso f).hom ≫ φ) =
      Functor.whiskerLeft (sbc f).op ((shAdj X).homEquiv _ G φ) := by
  rw [cIso, Functor.sheafPullbackConstantSheafIso_hom]
  exact (sbc f).homEquiv_sheafPullbackConstantSheafHom_comp Ab.{u} (etT Y) (etT X) _ φ
/-- The canonical pullback homomorphism `H^q_ét(Y, F) ⟶ H^q_ét(X, f^* F)` induced by `f : X ⟶ Y`. -/
def smallEtaleHMap (f : X ⟶ Y) (F : EtaleAbSheaf Y) (q : ℕ) :
    AddCommGrpCat.of (Sheaf.H F q) ⟶ AddCommGrpCat.of (Sheaf.H ((smallEtalePullback
    AddCommGrpCat.{u} f).obj F) q) := ofHom <| Sheaf.H.pullback (etPb f) (cIso f).inv F q
private lemma sheafH_pullback_of_natIso {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {J :
    GrothendieckTopology C} {K : GrothendieckTopology D} [HasSheafify J Ab.{u}] [HasSheafify K
    Ab.{u}] [HasExt.{u} (Sheaf J Ab.{u})] [HasExt.{u} (Sheaf K Ab.{u})] {F G : Sheaf J Ab.{u} ⥤
    Sheaf K Ab.{u}} [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (τ : F ⟶ G) (cF : (constantSheaf K
    Ab.{u}).obj ZAb ⟶ F.obj ((constantSheaf J Ab.{u}).obj ZAb)) (cG : (constantSheaf K Ab.{u}).obj
    ZAb ⟶ G.obj ((constantSheaf J Ab.{u}).obj ZAb)) (hc : cF ≫ τ.app ((constantSheaf J Ab.{u}).obj
    ZAb) = cG) (A : Sheaf J Ab.{u}) (q : ℕ) (x : Sheaf.H A q) : Sheaf.H.map (τ.app A) q
    (Sheaf.H.pullback F cF A q x) = Sheaf.H.pullback G cG A q x := by
  rw [Sheaf.H.map_apply, Sheaf.H.pullback_apply, Sheaf.H.pullback_apply, Abelian.Ext.comp_assoc _ _
    _ (zero_add q) (add_zero q) (by lia), Abelian.Ext.mapExactFunctor_comp_mk₀_natTransApp x τ,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add q) (by lia), Abelian.Ext.mk₀_comp_mk₀, hc]
lemma smallEtaleAdj_homEquiv_pullbackComp (f : X ⟶ Y) (g : Y ⟶ Z) {F : EtaleAbSheaf Z} {G :
    EtaleAbSheaf X} (ψ : (smallEtalePullback AddCommGrpCat.{u} f).obj ((smallEtalePullback
    AddCommGrpCat.{u} g).obj F) ⟶ G) : (smallEtaleAdjunction AddCommGrpCat.{u} (f ≫ g)).homEquiv F G
    ((smallEtalePullbackComp f g).hom.app F ≫ ψ) = ((smallEtaleAdjunction AddCommGrpCat.{u} g).comp
    (smallEtaleAdjunction AddCommGrpCat.{u} f)).homEquiv F G ψ ≫ (smallEtalePushforwardComp f
    g).inv.app G := by
  rw [Adjunction.homEquiv_apply, Functor.map_comp, ← assoc]
  have h := Adjunction.unit_leftAdjointUniq_hom_app (etAdj (f ≫ g))
    (((etAdj g).comp (etAdj f)).ofNatIsoRight (pfComp f g).symm) F
  change _ ≫ (etPf (f ≫ g)).map ψ = _
  rw [show (etAdj (f ≫ g)).unit.app F ≫ (etPf (f ≫ g)).map ((pbComp f g).hom.app F) =
    ((etAdj g).comp (etAdj f)).unit.app F ≫ (pfComp f g).inv.app _ from h, assoc]
  dsimp only [Functor.comp_obj]; rw [← (pfComp f g).inv.naturality ψ, ← assoc]; rfl
lemma smallEtaleAdj_homEquiv_pullbackEq {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) {F : EtaleAbSheaf Y} {G :
    EtaleAbSheaf X} (ψ : (smallEtalePullback AddCommGrpCat.{u} f₂).obj F ⟶ G) :
    (smallEtaleAdjunction AddCommGrpCat.{u} f₁).homEquiv F G ((smallEtalePullbackEq h).hom.app F ≫
    ψ) = (smallEtaleAdjunction AddCommGrpCat.{u} f₂).homEquiv F G ψ ≫ (smallEtalePushforwardEq
    h).inv.app G := by
  subst h; exact (congrArg _ (id_comp ψ)).trans (comp_id _).symm
lemma smallEtaleAdj_homEquiv_pullbackId {F G : EtaleAbSheaf X} (ψ : F ⟶ G) : (smallEtaleAdjunction
    AddCommGrpCat.{u} (𝟙 X)).homEquiv F G ((smallEtalePullbackId X).hom.app F ≫ ψ) = ψ ≫
    (smallEtalePushforwardId X).inv.app G := by
  rw [Adjunction.homEquiv_apply, Functor.map_comp, ← assoc]
  have h := Adjunction.unit_leftAdjointUniq_hom_app (etAdj (𝟙 X))
    (Adjunction.id.ofNatIsoRight (pfId X).symm) F
  change _ ≫ (etPf (𝟙 X)).map ψ = _
  rw [show (etAdj (𝟙 X)).unit.app F ≫ (etPf (𝟙 X)).map ((pbId X).hom.app F) =
    𝟙 F ≫ (pfId X).inv.app F from h, id_comp, ← (pfId X).inv.naturality ψ]; rfl
private lemma comp_homEquiv_apply {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F₁ : C ⥤ D} {G₁ : D ⥤ C} {F₂ : D ⥤ E} {G₂ : E ⥤ D} (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂)
    {A : C} {B : E} (f : F₂.obj (F₁.obj A) ⟶ B) : (adj₁.comp adj₂).homEquiv A B f =
      adj₁.homEquiv A (G₂.obj B) (adj₂.homEquiv (F₁.obj A) B f) := by
  simp [Adjunction.homEquiv_apply, Adjunction.comp]
lemma constantSheafAdj_unit_natural {T₁ T₂ : X.Etale} (hT₁ : IsTerminal T₁) (hT₂ : IsTerminal T₂)
    (e : T₁ ⟶ T₂) (M : AddCommGrpCat.{u}) :
    (constantSheafAdj (Scheme.smallEtaleTopology X) AddCommGrpCat.{u} hT₂).unit.app M ≫
        ((constantSheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u}).obj M).obj.map e.op =
      (constantSheafAdj (Scheme.smallEtaleTopology X) AddCommGrpCat.{u} hT₁).unit.app M := by
  simpa [constantSheafAdj, Adjunction.comp, constantSheaf] using
    ((toSheafify (etT X) ((Functor.const _).obj M)).naturality e.op).symm
lemma equiv₀_smallEtaleHMap (f : X ⟶ Y) (F : EtaleAbSheaf Y) (x : Sheaf.H F 0) : Sheaf.H.equiv₀
    ((smallEtalePullback AddCommGrpCat.{u} f).obj F) (isTerminalBaseChangeTop f) (smallEtaleHMap f F
    0 x) = ((smallEtaleAdjunction AddCommGrpCat.{u} f).unit.app F).hom.app (op (etaleTop Y))
    (Sheaf.H.equiv₀ F (isTerminalEtaleTop Y) x) := Sheaf.H.equiv₀_pullback_sheafPullback (sbc f)
    (isTerminalEtaleTop Y) (isTerminalBaseChangeTop f) F x
private abbrev cPre (S : Scheme.{u}) := (Functor.const S.Etaleᵒᵖ).obj ZAb
private lemma toSheafify_const_comp {A B : X.Etale} (α : A ⟶ B) : (toSheafify (etT X) (cPre X)).app
    (op B) ≫ (cObj X).obj.map α.op = (toSheafify (etT X) (cPre X)).app (op A) := by
  change (toSheafify (etT X) _).app (op B) ≫ (sheafify (etT X) _).map α.op = _
  rw [← (toSheafify (etT X) (cPre X)).naturality α.op, Functor.const_obj_map]; exact id_comp _
lemma smallEtaleHMap_id (F : EtaleAbSheaf X) (q : ℕ) : smallEtaleHMap (𝟙 X) F q ≫
    ofHom (Sheaf.H.map ((smallEtalePullbackId X).hom.app F) q) = 𝟙 _ := by
  let ZX := cObj X
  have hconst : (cIso (𝟙 X)).inv ≫ (pbId X).hom.app ZX = 𝟙 ZX := by
    rw [Iso.inv_comp_eq, comp_id]; apply (((shAdj X).comp (etAdj (𝟙 X))).homEquiv _ ZX).injective
    rw [← comp_id (cIso (𝟙 X)).hom, cIso_homEquiv (𝟙 X) (𝟙 ZX), comp_homEquiv_apply,
      ← comp_id ((pbId X).hom.app ZX)]
    change ((shAdj X).homEquiv _ _) ((etAdj (𝟙 X)).homEquiv ZX ZX ((pbId X).hom.app ZX ≫ 𝟙 ZX)) = _
    rw [smallEtaleAdj_homEquiv_pullbackId, id_comp, Adjunction.homEquiv_apply,
      Adjunction.homEquiv_apply]
    refine NatTrans.ext (funext fun U ↦ ?_); let ts := toSheafify (etT X) (cPre X)
    change ts.app U ≫ ((pfId X).inv.app ZX).hom.app U = ts.app ((sbc (𝟙 X)).op.obj U) ≫ 𝟙 _
    exact ((congrArg (_ ≫ ·) (smallEtalePushforwardId_inv_app_app _ U)).trans (toSheafify_const_comp
      ((bcId X).hom.app U.unop))).trans (comp_id _).symm
  ext x; exact (sheafH_pullback_of_natIso (pbId X).hom (cIso (𝟙 X)).inv (𝟙 _) hconst F q x).trans
    (Sheaf.H.pullback_id_apply F q x)
lemma smallEtaleHMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (F : EtaleAbSheaf Z) (q : ℕ) :
    smallEtaleHMap (f ≫ g) F q ≫ ofHom (Sheaf.H.map ((smallEtalePullbackComp f g).hom.app F) q) =
      smallEtaleHMap g F q ≫ smallEtaleHMap f _ q := by
  let ZX := cObj X; let ZZ := cObj Z; let cFG := cIso (f ≫ g)
  have hcomp_eq : (pbComp f g).hom.app ZZ ≫ (etPb f).map (cIso g).hom ≫ (cIso f).hom = cFG.hom := by
    apply (((shAdj Z).comp (etAdj (f ≫ g))).homEquiv _ ZX).injective
    rw [← comp_id cFG.hom, cIso_homEquiv (f ≫ g) (𝟙 ZX), comp_homEquiv_apply]
    change ((shAdj Z).homEquiv _ _) ((etAdj (f ≫ g)).homEquiv _ _ ((pbComp f g).hom.app _ ≫ _)) = _
    rw [smallEtaleAdj_homEquiv_pullbackComp, Adjunction.homEquiv_naturality_right,
      comp_homEquiv_apply, Adjunction.homEquiv_naturality_left]
    have hG := cIso_homEquiv g ((etAdj f).homEquiv _ _ (cIso f).hom); rw [comp_homEquiv_apply] at hG
    have hF := cIso_homEquiv f (𝟙 ZX); rw [comp_id, comp_homEquiv_apply] at hF
    dsimp only [Functor.comp_obj, ZZ, ZX, etPf, etAdj, cObj, constantSheaf] at hG hF ⊢
    rw [hG, hF, Adjunction.homEquiv_apply]
    refine NatTrans.ext (funext fun U ↦ ?_); let ts := toSheafify (etT X) (cPre X)
    change ts.app _ ≫ ((pfComp f g).inv.app ZX).hom.app U = ts.app ((sbc (f ≫ g)).op.obj U) ≫ 𝟙 _
    exact ((congrArg (_ ≫ ·) (smallEtalePushforwardComp_inv_app_app f g ZX U)).trans
      (toSheafify_const_comp ((bcComp f g).hom.app U.unop))).trans (comp_id _).symm
  have hconst : cFG.inv ≫ (pbComp f g).hom.app ZZ = (cIso f).inv ≫ (etPb f).map (cIso g).inv := by
    rw [Iso.inv_comp_eq, ← hcomp_eq, assoc, assoc, ← assoc (cIso f).hom _, Iso.hom_inv_id,
      id_comp, ← Functor.map_comp, Iso.hom_inv_id, (etPb f).map_id]; exact (comp_id _).symm
  ext x; exact (sheafH_pullback_of_natIso (pbComp f g).hom cFG.inv
    ((cIso f).inv ≫ (etPb f).map (cIso g).inv) hconst F q x).trans
    (Sheaf.H.pullback_comp_apply (etPb g) (cIso g).inv (etPb f) (cIso f).inv F q x)
lemma smallEtaleHMap_eq {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) (F : EtaleAbSheaf Y) (q : ℕ) :
    smallEtaleHMap f₁ F q ≫ ofHom (Sheaf.H.map ((smallEtalePullbackEq h).hom.app F) q) =
      smallEtaleHMap f₂ F q := by subst h; ext x; exact Sheaf.H.map_id_apply _
lemma smallEtaleHMap_naturality (f : X ⟶ Y) {F₁ F₂ : EtaleAbSheaf Y} (φ : F₁ ⟶ F₂) (q : ℕ)
    (x : Sheaf.H F₁ q) : smallEtaleHMap f F₂ q (Sheaf.H.map φ q x) =
      Sheaf.H.map ((smallEtalePullback AddCommGrpCat.{u} f).map φ) q (smallEtaleHMap f F₁ q x) :=
  Sheaf.H.pullback_naturality (etPb f) (cIso f).inv φ x
lemma smallEtaleHMap_δ (f : X ⟶ Y) {S : ShortComplex (EtaleAbSheaf Y)} (hS : S.ShortExact) {T :
    ShortComplex (EtaleAbSheaf X)} (hT : T.ShortExact) (φ : S.map (smallEtalePullback
    AddCommGrpCat.{u} f) ⟶ T) (q₀ q₁ : ℕ) (hq : q₀ + 1 = q₁) (x : Sheaf.H S.X₃ q₀) : Sheaf.H.map
    φ.τ₁ q₁ (smallEtaleHMap f S.X₁ q₁ (Sheaf.H.δ hS q₀ q₁ hq x)) = Sheaf.H.δ hT q₀ q₁ hq
    (Sheaf.H.map φ.τ₃ q₀ (smallEtaleHMap f S.X₃ q₀ x)) := Sheaf.H.map_pullback_δ (etPb f) (cIso
    f).inv hS hT φ q₀ q₁ hq x
lemma smallEtalePushforward_coherence_comp {W : Scheme.{u}} (pᵢ : W ⟶ X) (pⱼ : W ⟶ Y) (pₖ : W ⟶ Z)
    (d_f : X ⟶ Y) (d_g : Y ⟶ Z) (d_fg : X ⟶ Z) (hfg : d_fg = d_f ≫ d_g) (hf : pᵢ ≫ d_f = pⱼ) (hg :
    pⱼ ≫ d_g = pₖ) (hfg_p : pᵢ ≫ d_fg = pₖ) (F : EtaleAbSheaf W) : (smallEtalePushforwardComp d_f
    d_g).inv.app ((smallEtalePushforward pᵢ AddCommGrpCat.{u}).obj F) ≫ (smallEtalePushforwardEq
    hfg.symm).hom.app ((smallEtalePushforward pᵢ AddCommGrpCat.{u}).obj F) ≫
    (smallEtalePushforwardComp pᵢ d_fg).inv.app F ≫ (smallEtalePushforwardEq hfg_p.symm).inv.app F =
    (smallEtalePushforward d_g AddCommGrpCat.{u}).map ((smallEtalePushforwardComp pᵢ d_f).inv.app F
    ≫ (smallEtalePushforwardEq hf.symm).inv.app F) ≫ (smallEtalePushforwardComp pⱼ d_g).inv.app F ≫
    (smallEtalePushforwardEq hg.symm).inv.app F := by
  subst hfg hf hg; refine sh_ext fun U ↦ ?_
  let U₁ := (sbc d_g).obj U.unop; let eE := (bcEq hfg_p.symm).hom.app U.unop
  let eC1 := (bcComp pᵢ (d_f ≫ d_g)).hom.app U.unop; let eC2 := (bcComp d_f d_g).hom.app U.unop
  let eR1 := (bcComp (pᵢ ≫ d_f) d_g).hom.app U.unop; let eR2 := (bcComp pᵢ d_f).hom.app U₁
  have heq : (eE ≫ eC1) ≫ (sbc pᵢ).map eC2 = eR1 ≫ eR2 := smallEtaleBaseChange_triple_ext pᵢ d_f d_g
    <| by
    let pr := sbcP pᵢ ((sbc d_f).obj U₁) ≫ sbcP d_f U₁ ≫ sbcP d_g U.unop
    have hm : ((sbc pᵢ).map eC2).left ≫ pr = sbcP pᵢ ((sbc (d_f ≫ d_g)).obj U.unop) ≫ sbcP (d_f ≫
      d_g) U.unop := (smallEtaleBaseChange_map_proj_assoc pᵢ eC2 _).trans <| (assoc _ _ _).trans <|
      congrArg (sbcP pᵢ _ ≫ ·) (smallEtaleBaseChangeComp_hom_proj d_f d_g U.unop)
    have hL : ((eE ≫ eC1) ≫ (sbc pᵢ).map eC2).left ≫ pr = sbcP ((pᵢ ≫ d_f) ≫ d_g) U.unop :=
      (assoc _ _ _).trans <| (congrArg (eE.left ≫ ·) <| (assoc _ _ _).trans <|
        (congrArg (eC1.left ≫ ·) hm).trans (smallEtaleBaseChangeComp_hom_proj pᵢ (d_f ≫ d_g)
          U.unop)).trans (smallEtaleBaseChangeEq_hom_proj hfg_p.symm U.unop)
    have hR : (eR1 ≫ eR2).left ≫ pr = sbcP ((pᵢ ≫ d_f) ≫ d_g) U.unop :=
      (assoc _ _ _).trans <| (congrArg (_ ≫ ·) <| (assoc _ _ _).symm.trans <|
        congrArg (· ≫ sbcP d_g U.unop) (smallEtaleBaseChangeComp_hom_proj pᵢ d_f U₁)).trans
        (smallEtaleBaseChangeComp_hom_proj (pᵢ ≫ d_f) d_g U.unop)
    exact hL.trans hR.symm
  have hmap : ((etPf d_g).map ((pfComp pᵢ d_f).inv.app F ≫ (pfEq (rfl : pᵢ ≫ d_f = pᵢ ≫
    d_f).symm).inv.app F)).hom.app U = F.obj.map eR2.op := (congrArg (· ≫ 𝟙 _)
    (smallEtalePushforwardComp_inv_app_app pᵢ d_f F (op U₁))).trans (comp_id _)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    show ((pfEq (rfl : d_f ≫ d_g = d_f ≫ d_g).symm).hom.app _).hom.app U = 𝟙 _ from rfl,
    smallEtalePushforwardComp_inv_app_app, smallEtalePushforwardEq_inv_app_app, hmap, id_comp]
  change F.obj.map ((sbc pᵢ).map eC2).op ≫ F.obj.map eC1.op ≫ F.obj.map eE.op =
    F.obj.map eR2.op ≫ F.obj.map eR1.op ≫ F.obj.map (𝟙 _)
  rw [F.obj.map_id, comp_id, ← F.obj.map_comp, ← F.obj.map_comp, ← op_comp, ← op_comp, heq, op_comp,
    F.obj.map_comp]
/-! ### 5. Small Étale Base Change and Cover Descent over Cofiltered Limits -/
section ConeBaseChange
variable {I : Type u} [SmallCategory I] {D : I ⥤ Scheme.{u}} (c : Cone D)
/-- Compatibility isomorphism `(c.π.app i)^* U ≅ (c.π.app j)^* (D.map f)^* U` for `f : j ⟶ i`. -/
def coneBaseChangeIso {j i : I} (f : j ⟶ i) (U : (D.obj i).Etale) :
    (c.π.app i).smallEtaleBaseChange.obj U ≅
      (c.π.app j).smallEtaleBaseChange.obj ((D.map f).smallEtaleBaseChange.obj U) :=
  ((bcEq (c.w f).symm).trans (bcComp (c.π.app j) (D.map f))).app U
lemma coneBaseChangeIso_hom_proj_left {j i : I} (f : j ⟶ i) (U : (D.obj i).Etale) :
    (coneBaseChangeIso c f U).hom.left ≫
      smallEtaleBaseChangeProj (c.π.app j) ((D.map f).smallEtaleBaseChange.obj U) ≫
      smallEtaleBaseChangeProj (D.map f) U = smallEtaleBaseChangeProj (c.π.app i) U := by
  change (_ ≫ _) ≫ _ = _
  rw [assoc, smallEtaleBaseChangeComp_hom_proj, smallEtaleBaseChangeEq_hom_proj]
lemma coneBaseChangeIso_hom_proj {j i : I} (f : j ⟶ i) (U : (D.obj i).Etale) : (coneBaseChangeIso c
    f U).hom.left ≫ smallEtaleBaseChangeProj (c.π.app j) ((D.map f).smallEtaleBaseChange.obj U) ≫
    (smallEtaleBaseChangeIsoPullback (D.map f) U).hom = (smallEtaleBaseChangeIsoPullback (c.π.app i)
    U).hom ≫ pbBaseMap (c.π.app j) (c.w f) U.hom := by
  apply pullback.hom_ext
  · rw [assoc, assoc, smallEtaleBaseChangeIsoPullback_hom_fst, smallEtaleBaseChangeProj_comp_hom,
      assoc, pbBaseMap_fst, smallEtaleBaseChangeIsoPullback_hom_fst_assoc, ← assoc]
    exact congrArg (· ≫ c.π.app j) (mpW (coneBaseChangeIso c f U).hom)
  · rw [assoc, assoc, smallEtaleBaseChangeIsoPullback_hom_snd, assoc, pbBaseMap_snd,
      smallEtaleBaseChangeIsoPullback_hom_snd]; exact coneBaseChangeIso_hom_proj_left c f U
lemma coneBaseChangeIso_comp {k j i : I} (g : k ⟶ j) (f : j ⟶ i) (U : (D.obj i).Etale) :
    (coneBaseChangeIso c (g ≫ f) U).hom ≫ (c.π.app k).smallEtaleBaseChange.map
      (((smallEtaleBaseChangeEq (D.map_comp g f)).trans (smallEtaleBaseChangeComp (D.map g) (D.map
      f))).hom.app U) = (coneBaseChangeIso c f U).hom ≫ (coneBaseChangeIso c g ((D.map
      f).smallEtaleBaseChange.obj U)).hom :=
  smallEtaleBaseChange_triple_ext (c.π.app k) (D.map g) (D.map f) <| by
    let cbc := @coneBaseChangeIso
    let eD := ((bcEq (D.map_comp g f)).trans (bcComp (D.map g) (D.map f))).hom.app U
    have hL : ((cbc c (g ≫ f) U).hom.left ≫ ((sbc (c.π.app k)).map eD).left) ≫
        sbcP (c.π.app k) _ ≫ sbcP (D.map g) _ ≫ sbcP (D.map f) U = sbcP (c.π.app i) U := by
      rw [assoc, smallEtaleBaseChange_map_proj_assoc, show eD.left ≫ sbcP (D.map g) _ ≫ sbcP (D.map
        f) U =
          sbcP (D.map (g ≫ f)) U by
            change (_ ≫ _) ≫ _ = _
            rw [assoc, smallEtaleBaseChangeComp_hom_proj, smallEtaleBaseChangeEq_hom_proj],
        coneBaseChangeIso_hom_proj_left c (g ≫ f) U]
    have hR : ((cbc c f U).hom.left ≫ (cbc c g _).hom.left) ≫
        sbcP (c.π.app k) _ ≫ sbcP (D.map g) _ ≫ sbcP (D.map f) U = sbcP (c.π.app i) U := by
      rw [assoc, ← assoc (cbc c g _).hom.left, ← assoc ((cbc c g _).hom.left ≫ _), assoc (cbc c g
        _).hom.left, coneBaseChangeIso_hom_proj_left c g _, coneBaseChangeIso_hom_proj_left c f U]
    exact hL.trans hR.symm
/-- **EGA IV §8 (descent of morphisms on small étale sites).** -/
lemma exists_etale_hom_descend_smallEtale [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map
    f)] (hc : IsLimit c) {i₀ : I} (U₀ : EtaleQCQS (D.obj i₀)) (V₀ : (D.obj i₀).Etale) (φ : (c.π.app
    i₀).smallEtaleBaseChange.obj U₀.obj ⟶ (c.π.app i₀).smallEtaleBaseChange.obj V₀) : ∃ (j : I) (f :
    j ⟶ i₀) (φⱼ : (D.map f).smallEtaleBaseChange.obj U₀.obj ⟶ (D.map f).smallEtaleBaseChange.obj
    V₀), (coneBaseChangeIso c f U₀.obj).hom ≫ (c.π.app j).smallEtaleBaseChange.map φⱼ = φ ≫
    (coneBaseChangeIso c f V₀).hom := by
  obtain ⟨_, _⟩ := U₀.property; let u₀ : U₀.obj.left ⟶ D.obj i₀ := U₀.obj.hom
  let v₀ : V₀.left ⟶ D.obj i₀ := V₀.hom; have : Etale v₀ := V₀.prop
  let eU₀ := sbcPb (c.π.app i₀) U₀.obj; let eV₀ := sbcPb (c.π.app i₀) V₀
  obtain ⟨j, f, ψⱼ, hψⱼ, hpb⟩ := exists_etale_hom_descend D c hc u₀ v₀ (eU₀.inv ≫ φ.left ≫ eV₀.hom)
    (by rw [assoc, assoc, smallEtaleBaseChangeIsoPullback_hom_fst, mpW φ,
      ← smallEtaleBaseChangeIsoPullback_hom_fst, Iso.inv_hom_id_assoc])
  let eUj := sbcPb (D.map f) U₀.obj; let eVj := sbcPb (D.map f) V₀; let πj := c.π.app j
  let φⱼ : (sbc (D.map f)).obj U₀.obj ⟶ (sbc (D.map f)).obj V₀ := mpMk (eUj.hom ≫ ψⱼ ≫ eVj.inv)
    (by rw [assoc, assoc, ← smallEtaleBaseChangeIsoPullback_hom_fst (D.map f) V₀, ← assoc eVj.inv,
      eVj.inv_hom_id, id_comp, hψⱼ, smallEtaleBaseChangeIsoPullback_hom_fst])
  refine ⟨j, f, φⱼ, smallEtaleBaseChange_hom_ext πj <| (cancel_mono eVj.hom).1 ?_⟩
  have hL : ((coneBaseChangeIso c f U₀.obj).hom ≫ (sbc πj).map φⱼ).left ≫ sbcP πj _ ≫ eVj.hom =
      (eU₀.hom ≫ pbBaseMap πj (c.w f) u₀) ≫ ψⱼ := by
    let cU := (coneBaseChangeIso c f U₀.obj).hom.left; change (cU ≫ ((sbc πj).map φⱼ).left) ≫ _ = _
    rw [assoc, smallEtaleBaseChange_map_proj_assoc, show φⱼ.left ≫ eVj.hom = eUj.hom ≫ ψⱼ by
        change (eUj.hom ≫ ψⱼ ≫ eVj.inv) ≫ eVj.hom = _; rw [assoc, assoc, eVj.inv_hom_id, comp_id],
      ← assoc (sbcP πj _), ← assoc cU, assoc cU]
    exact congrArg (· ≫ ψⱼ) (coneBaseChangeIso_hom_proj c f U₀.obj)
  have hR : (φ ≫ (coneBaseChangeIso c f V₀).hom).left ≫ sbcP πj _ ≫ eVj.hom =
      φ.left ≫ eV₀.hom ≫ pbBaseMap πj (c.w f) v₀ := by
    change (φ.left ≫ (coneBaseChangeIso c f V₀).hom.left) ≫ _ = _
    rw [assoc, coneBaseChangeIso_hom_proj c f V₀]
  rw [assoc, assoc, hL, hR, assoc, hpb]; simp only [assoc, eU₀.hom_inv_id_assoc]; rfl
private lemma iUnion_range_comp_iso {S T : Scheme.{u}} {m : ℕ} {U : Fin m → Scheme.{u}} (f : ∀ a, U
    a ⟶ S) (e : S ≅ T) (h : ⋃ a, range (f a) = Set.univ) : ⋃ a, range (f a ≫ e.hom) = Set.univ := by
  ext y; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨a, z, hz⟩ := mem_iUnion.mp (h.symm ▸ mem_univ (e.inv y))
  refine ⟨a, z, ?_⟩; change e.hom (f a z) = y; rw [hz]
  exact congrArg (fun φ : T ⟶ T ↦ φ y) e.inv_hom_id
/-- **EGA IV §8 (descent of finite affine étale coverings on small étale sites).** -/
theorem exists_etale_cover_descend [IsCofiltered I] [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
    (hc : IsLimit c) {i₀ : I} (Z₀ : EtaleQCQS (D.obj i₀)) {m : ℕ}
    (W : Fin m → c.pt.Etale) [∀ a, IsAffine (W a).left] (b : ∀ a, W a ⟶ (c.π.app
    i₀).smallEtaleBaseChange.obj Z₀.obj) (hO : ∀ a, ∃ O : ((c.π.app i₀).smallEtaleBaseChange.obj
    Z₀.obj).left.Opens, IsAffineOpen O ∧ range (b a).left ⊆ (O : Set _)) (hcov : ⋃ a, range (b
    a).left = Set.univ) : ∃ (k : I) (f : k ⟶ i₀) (U : Fin m → EtaleQCQS (D.obj k)) (g : ∀ a, (U
    a).obj ⟶ (D.map f).smallEtaleBaseChange.obj Z₀.obj), (⋃ a, range (g a).left = Set.univ) ∧ ∀ a, ∃
    e : (c.π.app k).smallEtaleBaseChange.obj (U a).obj ≅ W a, (c.π.app k).smallEtaleBaseChange.map
    (g a) = e.hom ≫ b a ≫ (coneBaseChangeIso c f Z₀.obj).hom := by
  classical
  obtain ⟨_, _⟩ := Z₀.property; let z₀ : Z₀.obj.left ⟶ D.obj i₀ := Z₀.obj.hom
  let D' := pullbackDiagram D i₀ z₀; let c' := pullbackCone D c i₀ z₀
  have := compactSpace_pullbackDiagram_obj D i₀ z₀
  have := quasiSeparatedSpace_pullbackDiagram_obj D i₀ z₀; let eZ₀ := sbcPb (c.π.app i₀) Z₀.obj
  let g' (a : Fin m) : (W a).left ⟶ c'.pt := (b a).left ≫ eZ₀.hom
  have (a : Fin m) : Etale (g' a) := Etale.etale_comp (b a).left eZ₀.hom
  choose O hOaff hOsub using hO; choose j Vj gj _ _ hVjEt ej hej using fun a ↦
    exists_etale_model_of_isAffine_factor_affineOpen D' c' (isLimitPullbackCone D c hc i₀ z₀)
      (g' a) (eZ₀.inv ⁻¹ᵁ O a) ((hOaff a).preimage_of_isIso eZ₀.inv) (by
        rintro _ ⟨z, rfl⟩; change eZ₀.inv (eZ₀.hom ((b a).left z)) ∈ O a
        rw [← Scheme.Hom.comp_apply, eZ₀.hom_inv_id]; exact hOsub a ⟨z, rfl⟩)
  obtain ⟨j₀, fj₀⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  let hto (a : Fin m) : j₀ ⟶ j a := (fj₀ (Finset.mem_image_of_mem j (Finset.mem_univ a))).some
  let gj₀ (a : Fin m) : pullback (D'.map (hto a)) (gj a) ⟶ D'.obj j₀ := pullback.fst _ _
  let Ω : (D'.obj j₀).Opens := ⨆ a : Fin m, ⟨range (gj₀ a), (gj₀ a).isOpenMap.isOpen_range⟩
  have hΩtop : c'.π.app j₀ ⁻¹ᵁ Ω = ⊤ := Opens.ext <| by
    simp only [Opens.coe_top, Scheme.Hom.coe_preimage, Ω,
      Opens.coe_iSup, Opens.coe_mk, Set.preimage_iUnion]
    rw [show Set.univ = ⋃ a, range (g' a) from
      (iUnion_range_comp_iso (fun a ↦ (b a).left) eZ₀ hcov).symm]; congr 1; ext a : 1
    rw [← Scheme.Pullback.range_fst]
    have hpb := isPullback_pbBaseMap (c'.π.app j₀) (c'.w (hto a)) (gj a)
    let e' := hpb.flip.isoPullback.symm ≪≫ ej a
    have he' : e'.hom ≫ g' a = pullback.fst _ _ := by
      dsimp [e']; rw [assoc, hej a]; exact hpb.flip.isoPullback_inv_fst
    rw [← he', Scheme.Hom.comp_base, TopCat.coe_comp, range_comp,
      show range (e'.hom : _ ⟶ _) = Set.univ from e'.hom.homeomorph.surjective.range_eq,
      Set.image_univ]
  obtain ⟨k, fkj₀, hk⟩ := exists_map_eq_top D' c' (isLimitPullbackCone D c hc i₀ z₀) Ω hΩtop
  let gₖ (a : Fin m) : pullback (D'.map (fkj₀ ≫ hto a)) (gj a) ⟶ D'.obj k := pullback.fst _ _
  have hcovₖ : ⋃ a, range (gₖ a) = Set.univ := by
    rw [show (Set.univ : Set ↥(D'.obj k)) = (D'.map fkj₀ ⁻¹ᵁ Ω : Set ↥(D'.obj k)) by rw [hk]; rfl]
    simp only [Scheme.Hom.coe_preimage, Ω, Opens.coe_iSup, Opens.coe_mk, Set.preimage_iUnion]
    congr 1; ext a : 1; rw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst, D'.map_comp,
      Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp]
  let eZk := sbcPb (D.map k.hom) Z₀.obj
  have hfstEt : Etale (pullback.fst (D.map k.hom) z₀) := by
    have : Etale ((sbc (D.map k.hom)).obj Z₀.obj).hom := ((sbc (D.map k.hom)).obj Z₀.obj).prop
    exact ((Iso.eq_inv_comp eZk).mpr (smallEtaleBaseChangeIsoPullback_hom_fst (D.map k.hom)
      Z₀.obj)).symm ▸ Etale.etale_comp eZk.inv _
  have (a : Fin m) : Etale (gₖ a ≫ pullback.fst (D.map k.hom) z₀) := by
    have : Etale (gj a) := hVjEt a; exact @Etale.etale_comp _ _ (gₖ a) _ _ inferInstance hfstEt
  let U (a : Fin m) : EtaleQCQS (D.obj k.left) :=
    ⟨Scheme.Etale.mk (gₖ a ≫ pullback.fst (D.map k.hom) z₀), compact_qs_pullback_of_isAffineHom _ _⟩
  let g (a : Fin m) : (U a).obj ⟶ (sbc (D.map k.hom)).obj Z₀.obj := mpMk
    (gₖ a ≫ eZk.inv) <| (assoc _ _ _).trans <| congrArg (gₖ a ≫ ·) ((congrArg (eZk.inv ≫ ·)
      (smallEtaleBaseChangeIsoPullback_hom_fst (D.map k.hom) Z₀.obj).symm).trans
        (Iso.inv_hom_id_assoc eZk _))
  refine ⟨k.left, k.hom, U, g, iUnion_range_comp_iso gₖ eZk.symm hcovₖ, fun a ↦ ?_⟩
  let πk := c.π.app k.left; let pbK := pbBaseMap πk (c.w k.hom) z₀; let eU := sbcPb πk (U a).obj
  let hpb₁ := isPullback_pbBaseMap (c'.π.app k) (c'.w (fkj₀ ≫ hto a)) (gj a)
  let eW : pullback pbK (gₖ a) ≅ (W a).left := hpb₁.flip.isoPullback.symm ≪≫ ej a
  have heW : eW.hom ≫ g' a = pullback.fst _ _ := by
    change (hpb₁.flip.isoPullback.inv ≫ (ej a).hom) ≫ g' a = _
    rw [assoc, hej a, hpb₁.flip.isoPullback_inv_fst]; rfl
  let hpbB := of_hasPullback pbK (gₖ a); let hpbTot := hpbB.paste_horiz
    (isPullback_pbBaseMap πk (c.w k.hom) z₀).flip; let eLeft := eU ≪≫ hpbTot.isoPullback.symm ≪≫ eW
  let e : (sbc πk).obj (U a).obj ≅ W a := (EtFF c.pt).preimageIso (Over.isoMk eLeft <| by
    change (eU.hom ≫ hpbTot.isoPullback.inv ≫ eW.hom) ≫ (W a).hom = ((sbc πk).obj (U a).obj).hom
    have hWa : (W a).hom = g' a ≫ pullback.fst (c.π.app i₀) z₀ :=
      (mpW (b a)).symm.trans <| (congrArg ((b a).left ≫ ·)
        (smallEtaleBaseChangeIsoPullback_hom_fst (c.π.app i₀) Z₀.obj).symm).trans (assoc _ _ _).symm
    exact (assoc _ _ _).trans <| (congrArg (eU.hom ≫ ·) <| (assoc _ _ _).trans <|
      (congrArg (hpbTot.isoPullback.inv ≫ ·) <| (congrArg (eW.hom ≫ ·) hWa).trans <|
        (assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst (c.π.app i₀) z₀) heW)).trans
      hpbTot.isoPullback_inv_fst).trans (smallEtaleBaseChangeIsoPullback_hom_fst πk (U a).obj))
  refine ⟨e, smallEtaleBaseChange_hom_ext πk <| (cancel_mono eZk.hom).1 ?_⟩
  have hL : ((sbc πk).map (g a)).left ≫ sbcP πk _ ≫ eZk.hom =
      eU.hom ≫ hpbTot.isoPullback.inv ≫ pullback.snd _ (gₖ a) ≫ gₖ a := by
    rw [smallEtaleBaseChange_map_proj_assoc, show (g a).left ≫ eZk.hom = gₖ a from
        (assoc _ _ _).trans <| (congrArg (gₖ a ≫ ·) eZk.inv_hom_id).trans (comp_id _),
      ← smallEtaleBaseChangeIsoPullback_hom_snd πk (U a).obj]
    exact (assoc _ _ _).trans <| congrArg (eU.hom ≫ ·) <|
      (congrArg (· ≫ gₖ a) hpbTot.isoPullback_inv_snd.symm).trans (assoc _ _ _)
  have hR : (e.hom ≫ b a ≫ (coneBaseChangeIso c k.hom Z₀.obj).hom).left ≫ sbcP πk _ ≫ eZk.hom =
      eU.hom ≫ hpbTot.isoPullback.inv ≫ (eW.hom ≫ g' a) ≫ pbK := by
    change (e.hom.left ≫ (b a).left ≫ (coneBaseChangeIso c k.hom Z₀.obj).hom.left) ≫ _ = _
    rw [show e.hom.left = eLeft.hom from congrArg CommaMorphism.left ((EtFF c.pt).map_preimage _),
      assoc, assoc, coneBaseChangeIso_hom_proj c k.hom Z₀.obj]
    change (eU.hom ≫ hpbTot.isoPullback.inv ≫ eW.hom) ≫ (b a).left ≫ eZ₀.hom ≫ pbK = _
    simp only [assoc]; rfl
  rw [assoc, assoc, hL, hR, heW]; exact congrArg (eU.hom ≫ hpbTot.isoPullback.inv ≫ ·) hpbB.w.symm
end ConeBaseChange
lemma range_baseChange_cover {X Y : Scheme.{u}} (f : X ⟶ Y) {Z : Y.Etale} {m : ℕ}
    {U : Fin m → Y.Etale} {g : ∀ a, U a ⟶ Z} (hcov : ⋃ a, range (g a).left = Set.univ) :
    ⋃ a, range (f.smallEtaleBaseChange.map (g a)).left = Set.univ := by
  ext y; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨a, hz⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ (sbcP f Z y))
  exact ⟨a, by rw [range_smallEtaleBaseChange_map]; exact hz⟩
end SmallEtaleFunctoriality
/-! ### 6. Projective Space `ℙ^{N-1}_S`, Base Change, and Cofiltered Limits -/
section ProjectiveSpace
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec instIsProperProjToSpec)
/-- Projective space `ℙ^{N-1}_ℤ = Proj(Sym_ℤ(ℤ^N))` over `Spec (ULift ℤ)`. -/
def projSpaceBase (N : ℕ) : Scheme.{u} := Proj (homogeneousSubmodule (ULift.{u} ℤ) (Fin N →
    ULift.{u} ℤ))
/-- The structure morphism `ℙ^{N-1}_ℤ ⟶ Spec (ULift ℤ)`. -/
def projSpaceBaseToSpec (N : ℕ) : projSpaceBase.{u} N ⟶ Spec (.of (ULift.{u} ℤ)) :=
  projToSpec (ULift.{u} ℤ) (Fin N → ULift.{u} ℤ)
instance isProper_projSpaceBaseToSpec (N : ℕ) : IsProper (projSpaceBaseToSpec.{u} N) :=
  instIsProperProjToSpec (ULift.{u} ℤ) (Fin N → ULift.{u} ℤ)
/-- Projective space `ℙ^{N-1}_S = ℙ^{N-1}_ℤ ×_{Spec ℤ} S` over an arbitrary base scheme `S`. -/
abbrev projSpaceOver (S : Scheme.{u}) (N : ℕ) : Scheme.{u} :=
  pullback (projSpaceBaseToSpec.{u} N) (specULiftZIsTerminal.from S)
/-- The canonical projection `π : ℙ^{N-1}_S ⟶ S`. -/
abbrev projSpaceOverProj (S : Scheme.{u}) (N : ℕ) : projSpaceOver S N ⟶ S :=
  pullback.snd (projSpaceBaseToSpec.{u} N) (specULiftZIsTerminal.from S)
instance isProper_projSpaceOverProj (S : Scheme.{u}) (N : ℕ) : IsProper (projSpaceOverProj S N) :=
  of_isPullback (P := @IsProper) (of_hasPullback _ _) inferInstance
lemma compactSpace_projSpaceOver (S : Scheme.{u}) [CompactSpace S] (N : ℕ) :
    CompactSpace (projSpaceOver S N) := compactSpace_of_compactSpace (projSpaceOverProj S N)
lemma quasiSeparatedSpace_projSpaceOver (S : Scheme.{u}) [QuasiSeparatedSpace S] (N : ℕ) :
    QuasiSeparatedSpace (projSpaceOver S N) :=
  quasiSeparatedSpace_of_quasiSeparated (projSpaceOverProj S N)
@[instance_reducible] private def uliftIntAlg (R : Type u) [CommRing R] : Algebra (ULift.{u} ℤ) R :=
  ⟨(Int.castRingHom R).comp ULift.ringEquiv.toRingHom, fun _ _ ↦ mul_comm _ _,
    fun x y ↦ by change x.down • y = (x.down : R) * y; rw [zsmul_eq_mul]⟩
/-- Over `Spec R`, `projSpaceOver (Spec R) N` agrees with `Proj (Sym_R (Fin N → R))`. -/
def projSpaceOverSpecIso (R : Type u) [CommRing R] (N : ℕ) :
    Proj (homogeneousSubmodule R (Fin N → R)) ≅ projSpaceOver (Spec (.of R)) N :=
  let : Algebra (ULift.{u} ℤ) R := uliftIntAlg R
  have : IsScalarTower (ULift.{u} ℤ) R R := ⟨fun x y z ↦ smul_mul_assoc x.down y z⟩
  Proj.symmetricAlgebraMapIso R (TensorProduct.piScalarRight (ULift.{u} ℤ) R R (Fin N)) ≪≫
    Proj.symmetricAlgebraBaseChangeIso (ULift.{u} ℤ) R (Fin N → ULift.{u} ℤ) ≪≫
    pullback.congrHom (Proj.toSpecCoeff_homogeneousSubmodule _ _) (specULiftZIsTerminal.hom_ext _ _)
@[reassoc (attr := simp)] lemma projSpaceOverSpecIso_hom_proj (R : Type u) [CommRing R] (N : ℕ) :
    (projSpaceOverSpecIso R N).hom ≫ projSpaceOverProj (Spec (.of R)) N =
    projToSpec R (Fin N → R) := by
  let U := ULift.{u} ℤ; let : Algebra U R := uliftIntAlg R
  have : IsScalarTower U R R := ⟨fun x y z ↦ smul_mul_assoc x.down y z⟩
  let A := (Proj.symmetricAlgebraMapIso R (TensorProduct.piScalarRight U R R (Fin N))).hom
  let B := (Proj.symmetricAlgebraBaseChangeIso U R (Fin N → U)).hom
  exact (assoc _ _ _).trans <| (congrArg (A ≫ ·) ((assoc _ _ _).trans <| (congrArg (B ≫ ·)
    ((pullback.lift_snd ..).trans (comp_id _))).trans (Proj.symmetricAlgebraBaseChangeIso_hom_snd _
    _ _))).trans <| (congrArg (A ≫ ·) (Proj.toSpecCoeff_homogeneousSubmodule R _)).trans
    (Proj.symmetricAlgebraMapIso_hom_projToSpec R _)
variable {S' S : Scheme.{u}}
/-- Base-change morphism `ℙ^{N-1}_{S'} ⟶ ℙ^{N-1}_S` induced by `f : S' ⟶ S`. -/
def projSpaceOverMap (f : S' ⟶ S) (N : ℕ) : projSpaceOver S' N ⟶ projSpaceOver S N :=
  pullback.lift (pullback.fst (projSpaceBaseToSpec N) (specULiftZIsTerminal.from S'))
    (projSpaceOverProj S' N ≫ f) (specULiftZIsTerminal.hom_ext _ _)
@[reassoc (attr := simp)] lemma projSpaceOverMap_fst (f : S' ⟶ S) (N : ℕ) :
    projSpaceOverMap f N ≫ pullback.fst (projSpaceBaseToSpec N) (specULiftZIsTerminal.from S) =
      pullback.fst (projSpaceBaseToSpec N) (specULiftZIsTerminal.from S') := pullback.lift_fst ..
@[reassoc (attr := simp)] lemma projSpaceOverMap_snd (f : S' ⟶ S) (N : ℕ) :
    projSpaceOverMap f N ≫ projSpaceOverProj S N = projSpaceOverProj S' N ≫ f :=
  pullback.lift_snd ..
@[simp] lemma projSpaceOverMap_id (S : Scheme.{u}) (N : ℕ) :
    projSpaceOverMap (𝟙 S) N = 𝟙 (projSpaceOver S N) := pullback.hom_ext (by simp) (by simp)
@[simp] lemma projSpaceOverMap_comp {S'' : Scheme.{u}} (f : S'' ⟶ S') (g : S' ⟶ S) (N : ℕ) :
    projSpaceOverMap (f ≫ g) N = projSpaceOverMap f N ≫ projSpaceOverMap g N :=
  pullback.hom_ext (by simp) (by simp)
lemma isPullback_projSpaceOverMap (f : S' ⟶ S) (N : ℕ) :
    IsPullback (projSpaceOverMap f N) (projSpaceOverProj S' N) (projSpaceOverProj S N) f :=
  IsPullback.of_right (by
    simpa only [projSpaceOverMap_fst, specULiftZIsTerminal.hom_ext
      (f ≫ specULiftZIsTerminal.from S) (specULiftZIsTerminal.from S')] using
      of_hasPullback (projSpaceBaseToSpec N) (specULiftZIsTerminal.from S'))
    (projSpaceOverMap_snd f N) (of_hasPullback _ _)
lemma isAffineHom_projSpaceOverMap (f : S' ⟶ S) [IsAffineHom f] (N : ℕ) :
    IsAffineHom (projSpaceOverMap f N) :=
  of_isPullback (P := @IsAffineHom) (isPullback_projSpaceOverMap f N).flip inferInstance
variable {I : Type u} [SmallCategory I] (D : I ⥤ Scheme.{u})
/-- The diagram `i ↦ ℙ^{N-1}_{D.obj i}` induced by a diagram of base schemes `D`. -/
@[expose] def projSpaceOverDiagram (N : ℕ) : I ⥤ Scheme.{u} :=
  ⟨fun i ↦ projSpaceOver (D.obj i) N, fun f ↦ projSpaceOverMap (D.map f) N, by simp, by simp⟩
/-- The cone with vertex `ℙ^{N-1}_{c.pt}` over `projSpaceOverDiagram D N`. -/
@[expose] def projSpaceOverCone (c : Cone D) (N : ℕ) : Cone (projSpaceOverDiagram D N) :=
  ⟨projSpaceOver c.pt N, ⟨fun i ↦ projSpaceOverMap (c.π.app i) N, fun _ _ f ↦ by
    dsimp [projSpaceOverDiagram]; rw [id_comp, ← projSpaceOverMap_comp, c.w f]⟩⟩
/-- **Projective space commutes with cofiltered limits of base schemes.** -/
def isLimitProjSpaceOverCone [IsCofiltered I] (c : Cone D) (hc : IsLimit c) (N : ℕ) :
    IsLimit (projSpaceOverCone D c N) :=
  have : IsConnected I := IsCofiltered.isConnected I; let ι : projSpaceOverDiagram D N ⟶ D :=
    ⟨fun i ↦ projSpaceOverProj (D.obj i) N, fun _ _ f ↦ projSpaceOverMap_snd (D.map f) N⟩
  isLimitOfIsPullbackOfIsConnected ι (projSpaceOverCone D c N) c
    ⟨projSpaceOverProj c.pt N, fun i ↦ (projSpaceOverMap_snd (c.π.app i) N).symm⟩
    (fun i ↦ isPullback_projSpaceOverMap (c.π.app i) N) hc
end ProjectiveSpace
end PaperLib.EtaleCohomology

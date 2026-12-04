/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.BundleExactness
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.FiniteCohomology
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.SymmetricPowerSplit
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.Proper
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.TensorProduct
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.CategoryTheory.Preadditive.Biproducts
import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Functor
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType

/-!
# Projective Bundles, Tautological Quotients, and Pushforward Cohomology

For a finite locally free sheaf `E` on a scheme `X`, this file defines the projective bundle
`projectiveBundle E = Proj_X(Sym E)` with structure morphism `projectiveBundleProj E` and
invertible twisting sheaves `projectiveBundleTwist E n` (`𝒪(n)`), constructs the tautological
short exact sequence `0 → K_E → π^* E → 𝒪(1) → 0`, identifies `π_* 𝒪(j) ≅ Sym^j E` when
`E` has positive rank everywhere, and establishes the cohomology and Euler-characteristic
pushforward formula `χ(ℙ(E), 𝒪(j) ⊗ π^* N) = χ(X, Sym^j E ⊗ N)` via a Leray cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite DirectSum TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

universe u

/-! ### Section 1: Global Sections on `Proj (Sym M)` in Rank One and General Positive Rank -/

section RankOneGlobalSections

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M

/-- For a free rank-one module `M`, every homogeneous element of `Sym M` of degree `n` is a scalar
multiple of the `n`-th power of the unique basis generator. -/
private lemma exists_smul_pow_of_mem_homogeneousSubmodule_unique {κ : Type*} [Unique κ]
    (b : Module.Basis κ R M) (n : ℕ) {r : _root_.SymmetricAlgebra R M} (hr : r ∈ 𝒜 n) :
    ∃ c : R, r = c • _root_.SymmetricAlgebra.ι R M (b default) ^ n := by
  have hspan := TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span_of_span R M b b.span_eq n
  rw [hspan] at hr
  have hsub : {p : _root_.SymmetricAlgebra R M | ∃ l : List κ, l.length = n ∧
      (l.map fun i ↦ _root_.SymmetricAlgebra.ι R M (b i)).prod = p} ⊆
      {_root_.SymmetricAlgebra.ι R M (b default) ^ n} := by
    rintro p ⟨l, rfl, rfl⟩
    simp only [Set.mem_singleton_iff]
    have hmap : l.map (fun i ↦ _root_.SymmetricAlgebra.ι R M (b i)) =
        List.replicate l.length (_root_.SymmetricAlgebra.ι R M (b default)) := by
      refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
      have hk' : k < l.length := by simpa using hk
      simp [Unique.eq_default (l[k]'hk')]
    rw [hmap, List.prod_replicate]
  exact Submodule.mem_span_singleton.mp (Submodule.span_mono hsub hr) |>.imp fun c hc ↦ hc.symm

/-- Global sections of `𝒪(j)` on `Proj (Sym M)` for a free rank-one module `M` are the degree-`j`
forms of `Sym M`. -/
private theorem bijective_toTwistingSheaf_top_of_unique {κ : Type*} [Unique κ]
    (j : ℕ) (b : Module.Basis κ R M) :
    Function.Bijective (Proj.toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤) := by
  set X : _root_.SymmetricAlgebra R M := _root_.SymmetricAlgebra.ι R M (b default)
  have hX1 : X ∈ 𝒜 1 := TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M (b default)
  have hreg : IsRegular X := _root_.SymmetricAlgebra.isRegular_ι_basis b default
  have htop : Proj.basicOpen 𝒜 X = ⊤ := by
    have hsup := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M b b.span_eq
    rw [← hsup]
    exact (le_iSup (fun i : κ ↦ Proj.basicOpen 𝒜 (_root_.SymmetricAlgebra.ι R M (b i)))
      default).antisymm (iSup_le fun i ↦ by rw [Unique.eq_default i])
  refine ⟨(injective_iff_map_eq_zero _).mpr fun r hr ↦ ?_, fun s ↦ ?_⟩
  · have e := congrArg ((Proj.twistingSheaf 𝒜 j).presheaf.map
      (homOfLE (le_top (a := Proj.basicOpen 𝒜 X))).op) hr
    rw [Proj.res_toTwistingSheaf, map_zero, Proj.toTwistingSheaf_eq_const,
      Proj.twistingSheaf.const_eq_zero_iff (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 one_pos hX1)]
      at e
    obtain ⟨N, hN⟩ := e
    exact Subtype.ext ((hreg.pow N).left.mul_left_eq_zero_iff.mp hN)
  · obtain ⟨k, j', hj', r, hr, hconst⟩ := Proj.twistingSheaf.exists_eq_const_basicOpen hX1 one_pos
      ((Proj.twistingSheaf 𝒜 j).presheaf.map (homOfLE (le_top (a := Proj.basicOpen 𝒜 X))).op s)
    have hj'_eq : j' = k + j := by omega
    obtain ⟨c, hc⟩ := exists_smul_pow_of_mem_homogeneousSubmodule_unique b j' hr
    have hq_mem : c • X ^ j ∈ 𝒜 j := by
      refine Submodule.smul_mem _ c ?_
      simpa using SetLike.pow_mem_graded j hX1
    refine ⟨⟨c • X ^ j, hq_mem⟩, Proj.twistingSheaf.ext fun y ↦ ?_⟩
    have hy : y.1 ∈ Proj.basicOpen 𝒜 X := by rw [htop]; trivial
    have he := Proj.twistingSheaf.res_apply
      (homOfLE (le_top (a := Proj.basicOpen 𝒜 X))) s ⟨y.1, hy⟩
    rw [hconst] at he
    erw [Proj.twistingSheaf.const_apply] at he
    erw [Proj.toTwistingSheaf_apply_apply, ← he]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr ⟨1, ?_⟩)
    simp only [OneMemClass.coe_one, one_mul, hc, hj'_eq, pow_add, Algebra.smul_def]
    ring

/-- For any nonempty finite-rank free module `M`, the map `A_j → Γ(Proj (Sym M), 𝒪(j))` is
bijective for every `j : ℕ`. -/
private theorem bijective_toTwistingSheaf_top_of_nonempty {κ : Type*} [Finite κ] [Nonempty κ]
    (j : ℕ) (b : Module.Basis κ R M) :
    Function.Bijective (Proj.toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤) := by
  let := Fintype.ofFinite κ
  rcases subsingleton_or_nontrivial κ with hsub | hnt
  · let : Unique κ := uniqueOfSubsingleton (Classical.arbitrary κ)
    exact bijective_toTwistingSheaf_top_of_unique j b
  · exact TauCeti.SymmetricAlgebra.bijective_toTwistingSheaf_top j b

end RankOneGlobalSections

/-! ### Section 2: Graded Ring Isomorphisms on `Proj` and Twisting Sheaves -/

section GradedEquiv

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

private lemma presheaf_map_eqToHom_comp {Y : Scheme.{u}} (M : Y.Modules)
    {U V W : Y.Opens} (h1 : U = V) (h2 : V = W) (x : Γ(M, W)) :
    M.presheaf.map (eqToHom h1).op (M.presheaf.map (eqToHom h2).op x) =
      M.presheaf.map (eqToHom (h1.trans h2)).op x := by
  subst h1
  subst h2
  simp

/-- Mutually inverse graded ring homomorphisms induce an isomorphism between `𝒪_{Proj 𝒜}(n)` and
the pushforward of `𝒪_{Proj ℬ}(n)`. -/
private theorem isIso_twistingSheafMap_of_inverse
    (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜)
    (hfg : Function.RightInverse g f) (hgf : Function.LeftInverse g f) (n : ℤ) :
    IsIso (Proj.twistingSheafMap f
      (HomogeneousIdeal.irrelevant_le_map_of_surjective f hfg.surjective) n) := by
  let hf := HomogeneousIdeal.irrelevant_le_map_of_surjective f hfg.surjective
  let hg := HomogeneousIdeal.irrelevant_le_map_of_surjective g hgf.surjective
  let e : Proj ℬ ≅ Proj 𝒜 := Proj.mapIso f g hfg hgf
  have he_inv_hom : Proj.map g hg ≫ Proj.map f hf = 𝟙 (Proj 𝒜) := by
    rw [← Proj.mapIso_hom f g hfg hgf, ← Proj.mapIso_inv f g hfg hgf]
    exact e.inv_hom_id
  have hcomp_fg : g.comp f = GradedRingHom.id 𝒜 := GradedRingHom.ext hgf
  have hcomp_gf : f.comp g = GradedRingHom.id ℬ := GradedRingHom.ext hfg
  let φ : Proj.twistingSheaf 𝒜 n ⟶
      (pushforward (Proj.map f hf)).obj (Proj.twistingSheaf ℬ n) :=
    Proj.twistingSheafMap f hf n
  let ψ : (pushforward (Proj.map f hf)).obj (Proj.twistingSheaf ℬ n) ⟶
      Proj.twistingSheaf 𝒜 n :=
    (pushforward (Proj.map f hf)).map (Proj.twistingSheafMap g hg n) ≫
      (pushforwardComp (Proj.map g hg) (Proj.map f hf)).hom.app (Proj.twistingSheaf 𝒜 n) ≫
      (pushforwardCongr he_inv_hom).hom.app (Proj.twistingSheaf 𝒜 n) ≫
      (pushforwardId (Proj 𝒜)).hom.app (Proj.twistingSheaf 𝒜 n)
  refine ⟨⟨ψ, ?_, ?_⟩⟩
  · refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    have hid𝒜 : HomogeneousIdeal.irrelevant 𝒜 ≤
        HomogeneousIdeal.map (GradedRingHom.id 𝒜) (HomogeneousIdeal.irrelevant 𝒜) := by simp
    have hcomp := Proj.twistingSheafMap_app_apply_of_eq_comp f hf g hg (GradedRingHom.id 𝒜)
      hid𝒜 hcomp_fg.symm n U s
    have hid := Proj.twistingSheafMap_app_apply_of_eq_id (GradedRingHom.id 𝒜) hid𝒜 rfl n U s
    have h3 : U = Proj.map g hg ⁻¹ᵁ Proj.map f hf ⁻¹ᵁ U := by
      simpa using congrArg (fun α : Proj 𝒜 ⟶ Proj 𝒜 ↦ α ⁻¹ᵁ U) he_inv_hom.symm
    have hmap_id : Proj.map (GradedRingHom.id 𝒜) hid𝒜 = 𝟙 (Proj 𝒜) := Proj.map_id
    have h2 : Proj.map g hg ⁻¹ᵁ Proj.map f hf ⁻¹ᵁ U = Proj.map (GradedRingHom.id 𝒜) hid𝒜 ⁻¹ᵁ U :=
      h3.symm.trans (by simpa using congrArg (fun α : Proj 𝒜 ⟶ Proj 𝒜 ↦ α ⁻¹ᵁ U) hmap_id.symm)
    let x : Γ(Proj.twistingSheaf 𝒜 n, Proj.map (GradedRingHom.id 𝒜) hid𝒜 ⁻¹ᵁ U) :=
      (Proj.twistingSheafMap (GradedRingHom.id 𝒜) hid𝒜 n).app U s
    have hres : (Proj.twistingSheaf 𝒜 n).presheaf.map (eqToHom h3).op
        ((Proj.twistingSheafMap g hg n).app (Proj.map f hf ⁻¹ᵁ U)
          ((Proj.twistingSheafMap f hf n).app U s)) = s :=
      (congrArg ((Proj.twistingSheaf 𝒜 n).presheaf.map (eqToHom h3).op) hcomp.symm).trans
        ((presheaf_map_eqToHom_comp (Proj.twistingSheaf 𝒜 n) h3 h2 x).trans hid)
    have h1 : (Proj.twistingSheafMap f hf n ≫ ψ).app U s =
        (Proj.twistingSheaf 𝒜 n).presheaf.map (eqToHom h3).op
          ((Proj.twistingSheafMap g hg n).app (Proj.map f hf ⁻¹ᵁ U)
            ((Proj.twistingSheafMap f hf n).app U s)) := by
      simp only [ψ, Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
        Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
        Scheme.Modules.pushforwardId_hom_app_app]
      rfl
    exact h1.trans hres
  · refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    have hidℬ : HomogeneousIdeal.irrelevant ℬ ≤
        HomogeneousIdeal.map (GradedRingHom.id ℬ) (HomogeneousIdeal.irrelevant ℬ) := by simp
    let V : (Proj ℬ).Opens := Proj.map f hf ⁻¹ᵁ U
    let sV : Γ(Proj.twistingSheaf ℬ n, V) := s
    have h3 : U = Proj.map g hg ⁻¹ᵁ V := by
      simpa [V] using congrArg (fun α : Proj 𝒜 ⟶ Proj 𝒜 ↦ α ⁻¹ᵁ U) he_inv_hom.symm
    have h4 : V = Proj.map f hf ⁻¹ᵁ Proj.map g hg ⁻¹ᵁ V := congrArg (Proj.map f hf ⁻¹ᵁ ·) h3
    have hmap_id : Proj.map (GradedRingHom.id ℬ) hidℬ = 𝟙 (Proj ℬ) := Proj.map_id
    have h2 : Proj.map f hf ⁻¹ᵁ Proj.map g hg ⁻¹ᵁ V = Proj.map (GradedRingHom.id ℬ) hidℬ ⁻¹ᵁ V :=
      h4.symm.trans (by simpa using congrArg (fun α : Proj ℬ ⟶ Proj ℬ ↦ α ⁻¹ᵁ V) hmap_id.symm)
    have hnat := NatTrans.naturality_apply (Proj.twistingSheafMap f hf n).mapPresheaf
      (eqToHom h3).op ((Proj.twistingSheafMap g hg n).app V sV)
    have hcomp := Proj.twistingSheafMap_app_apply_of_eq_comp g hg f hf (GradedRingHom.id ℬ)
      hidℬ hcomp_gf.symm n V sV
    have hid := Proj.twistingSheafMap_app_apply_of_eq_id (GradedRingHom.id ℬ) hidℬ rfl n V sV
    let y : Γ(Proj.twistingSheaf ℬ n, Proj.map (GradedRingHom.id ℬ) hidℬ ⁻¹ᵁ V) :=
      (Proj.twistingSheafMap (GradedRingHom.id ℬ) hidℬ n).app V sV
    have hres : (Proj.twistingSheaf ℬ n).presheaf.map (eqToHom h4).op
        ((Proj.twistingSheafMap f hf n).app (Proj.map g hg ⁻¹ᵁ V)
          ((Proj.twistingSheafMap g hg n).app V sV)) = sV :=
      (congrArg ((Proj.twistingSheaf ℬ n).presheaf.map (eqToHom h4).op) hcomp.symm).trans
        ((presheaf_map_eqToHom_comp (Proj.twistingSheaf ℬ n) h4 h2 y).trans hid)
    have htot := hnat.trans hres
    have h1 : (ψ ≫ Proj.twistingSheafMap f hf n).app U s =
        (Proj.twistingSheafMap f hf n).app U
          ((Proj.twistingSheaf 𝒜 n).presheaf.map (eqToHom h3).op
            ((Proj.twistingSheafMap g hg n).app V sV)) := by
      simp only [ψ, V, sV, Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
        Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
        Scheme.Modules.pushforwardId_hom_app_app]
      rfl
    exact h1.trans htot

/-- Mutually inverse graded ring homomorphisms induce an isomorphism on cohomology of twisting
sheaves in every degree. -/
private def cohomologyTwistingSheafIsoOfGradedEquiv
    (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜)
    (hfg : Function.RightInverse g f) (hgf : Function.LeftInverse g f) (n : ℤ) (q : ℕ) :
    AddCommGrpCat.of (Cohomology (Proj.twistingSheaf 𝒜 n) q) ≅
      AddCommGrpCat.of (Cohomology (Proj.twistingSheaf ℬ n) q) := by
  let hf := HomogeneousIdeal.irrelevant_le_map_of_surjective f hfg.surjective
  let e : Proj ℬ ≅ Proj 𝒜 := Proj.mapIso f g hfg hgf
  have : IsIso (Proj.map f hf) := (Proj.mapIso_hom f g hfg hgf) ▸ inferInstanceAs (IsIso e.hom)
  have : IsClosedImmersion (Proj.map f hf) := inferInstance
  have : IsIso (Proj.twistingSheafMap f hf n) :=
    isIso_twistingSheafMap_of_inverse f g hfg hgf n
  exact (cohomologyFunctor (Proj 𝒜) q).mapIso (asIso (Proj.twistingSheafMap f hf n)) ≪≫
    TauCeti.AlgebraicGeometry.cohomologyPushforwardIso (Proj.map f hf) (Proj.twistingSheaf ℬ n) q

end GradedEquiv

/-! ### Section 3: Projective Bundle Construction, Properness, and Twisting Sheaves -/

section Construction

variable {X : Scheme.{u}}

/-- The graded symmetric algebra `⨁ₙ Symⁿ E` of a finite locally free sheaf `E`, as a commutative
monoid in `GradedObject ℕ X.Modules`. -/
def symAlg (E : FiniteLocallyFreeSheaf X) : CommMon (GradedObject ℕ X.Modules) :=
  ((gradedSymmetricAlgebra X).obj ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E)).obj

instance instIsQuasicoherentSymAlg (E : FiniteLocallyFreeSheaf X) (n : ℕ) :
    ((symAlg E).X n).IsQuasicoherent :=
  ((isGradedQuasicoherentAlgebra_iff _).mp
    ((gradedSymmetricAlgebra X).obj ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E)).property) n

/-- The graded ring isomorphism between the symmetric algebra of `Γ(E, U)` and the graded sections
of `symAlg E` over an affine open `U`. -/
private def symAlgSectionsGradedHom (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    (hU : IsAffineOpen U) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U) ((sectionsFunctor U).obj E.obj) →+*ᵍ
      (symAlg E).gradedSectionsGrading U where
  toRingHom := (gradedSymmetricAlgebraSectionsEquiv
    ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) hU).toRingHom
  map_mem {n} {a} ha :=
    (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) hU n a).mpr ha

/-- The inverse graded ring isomorphism from the graded sections of `symAlg E` over an affine open
`U` to the symmetric algebra of `Γ(E, U)`. -/
private def symAlgSectionsGradedHomInv (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    (hU : IsAffineOpen U) :
    (symAlg E).gradedSectionsGrading U →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U) ((sectionsFunctor U).obj E.obj) where
  toRingHom := (gradedSymmetricAlgebraSectionsEquiv
    ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) hU).symm.toRingHom
  map_mem {n} {b} hb := by
    let e := gradedSymmetricAlgebraSectionsEquiv
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) hU
    refine (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff
      ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) hU n (e.symm b)).mp ?_
    exact (e.apply_symm_apply b).symm ▸ hb

private lemma symAlgSectionsGradedHom_rightInverse (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Function.RightInverse (symAlgSectionsGradedHomInv E hU) (symAlgSectionsGradedHom E hU) :=
  (gradedSymmetricAlgebraSectionsEquiv
    ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) hU).apply_symm_apply

private lemma symAlgSectionsGradedHom_leftInverse (E : FiniteLocallyFreeSheaf X) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Function.LeftInverse (symAlgSectionsGradedHomInv E hU) (symAlgSectionsGradedHom E hU) :=
  (gradedSymmetricAlgebraSectionsEquiv
    ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) hU).symm_apply_apply

/-- The graded symmetric algebra of a finite locally free sheaf is generated in degree one. -/
theorem isGeneratedInDegreeOne_symAlg (E : FiniteLocallyFreeSheaf X) :
    (symAlg E).IsGeneratedInDegreeOne := by
  refine CommMon.isGeneratedInDegreeOne_of_adjoin_eq_top fun U hU ↦ ?_
  let F := (FiniteLocallyFreeSheaf.toQuasicoherent X).obj E
  let e : _root_.SymmetricAlgebra Γ(X, U) ((sectionsFunctor U).obj E.obj) ≃ₐ[Γ(X, U)]
      ⨁ n, Γ((symAlg E).X n, U) :=
    gradedSymmetricAlgebraSectionsEquiv F hU
  have hsub : e.toAlgHom ''
      (Set.range (_root_.SymmetricAlgebra.ι Γ(X, U) ((sectionsFunctor U).obj E.obj))) ⊆
      ((symAlg E).gradedSectionsGrading U 1 : Set (⨁ n, Γ((symAlg E).X n, U))) := by
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact (gradedSymmetricAlgebraSectionsEquiv_mem_grade_iff F hU 1 _).mpr
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ m)
  refine top_le_iff.mp (le_trans ?_ (Algebra.adjoin_mono hsub))
  rw [← AlgHom.map_adjoin e.toAlgHom, _root_.SymmetricAlgebra.adjoin_range_ι]
  intro y _
  exact ⟨e.symm y, Algebra.mem_top, e.apply_symm_apply y⟩

/-- The **projective bundle** `ℙ(E) = Proj_X(Sym E)` of a finite locally free sheaf `E` on `X`. -/
def projectiveBundle (E : FiniteLocallyFreeSheaf X) : Scheme.{u} :=
  (symAlg E).relativeProj

/-- The structure projection `π : ℙ(E) ⟶ X` of a projective bundle. -/
def projectiveBundleProj (E : FiniteLocallyFreeSheaf X) : projectiveBundle E ⟶ X :=
  (symAlg E).relativeProjToBase

/-- The projective bundle projection `ℙ(E) ⟶ X` is proper. -/
instance isProper_projectiveBundleProj (E : FiniteLocallyFreeSheaf X) :
    IsProper (projectiveBundleProj E) := by
  refine CommMon.isProper_relativeProjToBase (A := symAlg E) (fun U hU ↦ ?_) (fun U hU ↦ ?_)
  · have : Module.Finite Γ(X, U)
        ((sectionsFunctor U).obj ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E).obj) :=
      (finite_projective_sectionsFunctor E hU).1
    exact Algebra.FiniteType.equiv inferInstance
      (gradedSymmetricAlgebraSectionsEquiv ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) hU)
  · let e0 : Γ((symAlg E).X 0, U) ≃ₗ[Γ(X, U)] Γ(X, U) :=
      (((sectionsFunctor U).mapIso (eqToIso (gradedSymmetricAlgebra_obj_obj_X
          ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) 0) ≪≫
        (_root_.SheafOfModules.symmetricPowerZeroIso X.sheaf).app E.obj)).toLinearEquiv)
    exact Module.Finite.equiv e0.symm

/-- The twisting sheaf `𝒪_{ℙ(E)}(n)` as a finite locally free sheaf of rank `1` on `ℙ(E)`. -/
def projectiveBundleTwist (E : FiniteLocallyFreeSheaf X) (n : ℤ) :
    FiniteLocallyFreeSheaf (projectiveBundle E) :=
  (InvertibleSheaf.toFiniteLocallyFree (projectiveBundle E)).obj
    ⟨(symAlg E).relativeProjTwistingSheaf n,
      (symAlg E).isInvertible_relativeProjTwistingSheaf (isGeneratedInDegreeOne_symAlg E) n⟩

/-- The underlying `𝒪_{ℙ(E)}`-module of `projectiveBundleTwist E n` is the relative `Proj`
twisting sheaf. -/
@[simp]
theorem projectiveBundleTwist_obj (E : FiniteLocallyFreeSheaf X) (n : ℤ) :
    (projectiveBundleTwist E n).obj = (symAlg E).relativeProjTwistingSheaf n :=
  rfl

/-- Every twisting sheaf `𝒪_{ℙ(E)}(n)` has rank `1` at every point of `ℙ(E)`. -/
@[simp]
theorem rank_projectiveBundleTwist (E : FiniteLocallyFreeSheaf X) (n : ℤ)
    (y : projectiveBundle E) :
    (projectiveBundleTwist E n).rank y = 1 :=
  InvertibleSheaf.rank_toFiniteLocallyFree_apply _ y

/-- The canonical isomorphism `𝒪(m) ⊗ 𝒪(n) ≅ 𝒪(m + n)` on `ℙ(E)`. -/
def projectiveBundleTwistTensorIso (E : FiniteLocallyFreeSheaf X) (m n : ℤ) :
    (projectiveBundleTwist E m).obj ⊗ (projectiveBundleTwist E n).obj ≅
      (projectiveBundleTwist E (m + n)).obj :=
  ((projectiveBundleTwist E m).obj.tensorUnderlyingIso (projectiveBundleTwist E n).obj) ≪≫
    (TauCeti.SheafOfModules.tensorProductIso (projectiveBundle E).sheaf _ _).symm ≪≫
    (symAlg E).relativeProjTwistingSheafTensorProductIso m n fun U hU ↦
      Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _
        (CommMon.isGeneratedInDegreeOne_iff.mp (isGeneratedInDegreeOne_symAlg E) U hU)

/-- `𝒪_{ℙ(E)}(0) ≅ 𝒪_{ℙ(E)}`. -/
def projectiveBundleTwistZeroIso (E : FiniteLocallyFreeSheaf X) :
    (projectiveBundleTwist E 0).obj ≅ 𝟙_ (projectiveBundle E).Modules := by
  have hcls : TauCeti.AlgebraicGeometry.LineBundleClass.mk
      ⟨(symAlg E).relativeProjTwistingSheaf 0,
        (symAlg E).isInvertible_relativeProjTwistingSheaf (isGeneratedInDegreeOne_symAlg E) 0⟩ =
      TauCeti.AlgebraicGeometry.LineBundleClass.mk
        (InvertibleSheaf.trivial (projectiveBundle E)) := by
    rw [(symAlg E).lineBundleClass_relativeProjTwistingSheaf_eq_zpow
      (isGeneratedInDegreeOne_symAlg E) 0, zpow_zero]
    rfl
  exact (TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mp hcls).some ≪≫
    eqToIso (InvertibleSheaf.trivial_obj (projectiveBundle E)) ≪≫
    TauCeti.SheafOfModules.freePUnitIsoUnit _

end Construction

/-! ### Section 4: Direct Image of `𝒪(j)` and the Tautological Short Exact Sequence -/

section PushforwardAndTautological

variable {X : Scheme.{u}}

/-- The degree-`j` piece of `symAlg E` equals `Sym^j E` as a sheaf of `𝒪_X`-modules. -/
theorem symAlg_X_eq (E : FiniteLocallyFreeSheaf X) (j : ℕ) :
    (symAlg E).X j = ((_root_.SheafOfModules.symmetricPower X.sheaf j).obj E.obj : X.Modules) :=
  gradedSymmetricAlgebra_obj_obj_X ((FiniteLocallyFreeSheaf.toQuasicoherent X).obj E) j

/-- The canonical morphism `Sym^j E ⟶ π_* 𝒪_{ℙ(E)}(j)` for `j : ℕ`. -/
def projectiveBundleSymToPushforward (E : FiniteLocallyFreeSheaf X) (j : ℕ) :
    ((_root_.SheafOfModules.symmetricPower X.sheaf j).obj E.obj : X.Modules) ⟶
      (pushforward (projectiveBundleProj E)).obj (projectiveBundleTwist E j).obj :=
  eqToHom (symAlg_X_eq E j).symm ≫
    (symAlg E).relativeProjToTwistingSheaf (rfl : (j : ℤ) = j)

private lemma bijective_toTwistingSheaf_of_eq_top
    {R : Type u} [CommRing R] {σ : Type u} [SetLike σ R] [AddSubgroupClass σ R]
    (ℬ : ℕ → σ) [GradedRing ℬ] {j : ℕ} {W : (Proj ℬ).Opens} (hW : W = ⊤)
    (hb : Function.Bijective (Proj.toTwistingSheaf ℬ (rfl : (j : ℤ) = j) ⊤)) :
    Function.Bijective (Proj.toTwistingSheaf ℬ (rfl : (j : ℤ) = j) W) := by
  subst hW
  exact hb

private lemma bijective_toTwistingSheaf_top_of_eq_top
    {R : Type u} [CommRing R] {σ : Type u} [SetLike σ R] [AddSubgroupClass σ R]
    (ℬ : ℕ → σ) [GradedRing ℬ] {j : ℕ} {W : (Proj ℬ).Opens} (hW : W = ⊤)
    (hb : Function.Bijective (Proj.toTwistingSheaf ℬ (rfl : (j : ℤ) = j) W)) :
    Function.Bijective (Proj.toTwistingSheaf ℬ (rfl : (j : ℤ) = j) ⊤) := by
  subst hW
  exact hb

private theorem bijective_toTwistingSheaf_top_of_gradedEquiv
    {R₁ : Type u} [CommRing R₁] {σ₁ : Type u} [SetLike σ₁ R₁] [AddSubgroupClass σ₁ R₁]
    (𝒜 : ℕ → σ₁) [GradedRing 𝒜]
    {R₂ : Type u} [CommRing R₂] {σ₂ : Type u} [SetLike σ₂ R₂] [AddSubgroupClass σ₂ R₂]
    (ℬ : ℕ → σ₂) [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜)
    (hfg : Function.RightInverse g f) (hgf : Function.LeftInverse g f)
    (j : ℕ) (hb : Function.Bijective (Proj.toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤)) :
    Function.Bijective (Proj.toTwistingSheaf ℬ (rfl : (j : ℤ) = j) ⊤) := by
  have hf := HomogeneousIdeal.irrelevant_le_map_of_surjective f hfg.surjective
  have htw_iso : IsIso (Proj.twistingSheafMap f hf (j : ℤ)) :=
    isIso_twistingSheafMap_of_inverse f g hfg hgf (j : ℤ)
  have htw_bij : Function.Bijective ((Proj.twistingSheafMap f hf (j : ℤ)).app ⊤) :=
    (ConcreteCategory.isIso_iff_bijective _).mp
      (Scheme.Modules.Hom.isIso_iff_isIso_app.mp htw_iso ⊤)
  let fj : 𝒜 j → ℬ j := fun x ↦ ⟨f x, Graded.map_mem f x.2⟩
  let gj : ℬ j → 𝒜 j := fun y ↦ ⟨g y, Graded.map_mem g y.2⟩
  have hfj_bij : Function.Bijective fj :=
    ⟨fun x₁ x₂ h ↦ Subtype.ext ((hgf x₁.1).symm.trans ((congrArg (fun z : ℬ j ↦ g z.1) h).trans
        (hgf x₂.1))),
     fun y ↦ ⟨gj y, Subtype.ext (hfg y.1)⟩⟩
  have hcomp : Function.Bijective
      ((Proj.toTwistingSheaf ℬ (rfl : (j : ℤ) = j) (Proj.map f hf ⁻¹ᵁ ⊤)) ∘ fj) := by
    have heq : (Proj.toTwistingSheaf ℬ (rfl : (j : ℤ) = j) (Proj.map f hf ⁻¹ᵁ ⊤)) ∘ fj =
        (fun t ↦ (Proj.twistingSheafMap f hf (j : ℤ)).app ⊤ t) ∘
          (Proj.toTwistingSheaf 𝒜 (rfl : (j : ℤ) = j) ⊤) := by
      funext x
      exact (Proj.twistingSheafMap_app_toTwistingSheaf f hf ⊤ (rfl : (j : ℤ) = j) x).symm
    rw [heq]
    exact htw_bij.comp hb
  have hpre : Function.Bijective
      (Proj.toTwistingSheaf ℬ (rfl : (j : ℤ) = j) (Proj.map f hf ⁻¹ᵁ ⊤)) :=
    ⟨fun y₁ y₂ h ↦ by
      obtain ⟨x₁, rfl⟩ := hfj_bij.2 y₁
      obtain ⟨x₂, rfl⟩ := hfj_bij.2 y₂
      exact congrArg fj (hcomp.1 h),
     fun s ↦ let ⟨x, hx⟩ := hcomp.2 s; ⟨fj x, hx⟩⟩
  exact bijective_toTwistingSheaf_top_of_eq_top ℬ (Scheme.Hom.preimage_top (Proj.map f hf)) hpre

private lemma chartPreimage_eq_top
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (U' : X.AffineZariskiSite) :
    colimit.ι A.relativeProjGluingData.functor U' ⁻¹ᵁ
      (A.relativeProjToBase ⁻¹ᵁ U'.toOpens) = ⊤ := by
  refine le_antisymm le_top fun y _ ↦ ?_
  change (A.relativeProjCover.f U').base y ∈ A.relativeProjToBase ⁻¹ᵁ U'.toOpens
  rw [A.relativeProjToBase_preimage U']
  exact ⟨y, rfl⟩

private lemma bijective_of_comp_eq {α β γ : Type*} {f : α → β} {g : β → γ} {h : α → γ}
    (hg : Function.Bijective g) (hh : Function.Bijective h) (hcomm : ∀ a, g (f a) = h a) :
    Function.Bijective f :=
  ⟨fun a₁ a₂ e ↦ hh.1 ((hcomm a₁).symm.trans ((congrArg g e).trans (hcomm a₂))),
   fun y ↦ let ⟨a, ha⟩ := hh.2 (g y); ⟨a, hg.1 ((hcomm a).trans ha)⟩⟩

private lemma bijective_ofGrade_sections
    (A : CommMon (GradedObject ℕ X.Modules)) (U' : X.AffineZariskiSite) (j : ℕ) :
    Function.Bijective
      (fun a : Γ(A.X j, U'.toOpens) ↦
        (⟨DirectSum.of _ j a, A.of_mem_gradedSectionsGrading j a⟩ :
          A.gradedSectionsGrading U'.toOpens j)) :=
  ⟨fun _ _ h ↦ DirectSum.of_injective j (congrArg Subtype.val h),
   fun ⟨_, hx⟩ ↦ let ⟨a, ha⟩ := DirectSum.mem_summand.mp hx; ⟨a, Subtype.ext ha⟩⟩

private lemma bijective_glueData_π_preimage
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (U' : X.AffineZariskiSite) (n : ℤ) :
    Function.Bijective
      (fun s : Γ((pushforward A.relativeProjToBase).obj (A.relativeProjTwistingSheaf n),
          U'.toOpens) ↦
        (((A.relativeProjTwistingSheafGlueData n).π U').app
            (A.relativeProjToBase ⁻¹ᵁ U'.toOpens) s :
          Γ(Proj.twistingSheaf (A.gradedSectionsGrading U'.toOpens) n,
            colimit.ι A.relativeProjGluingData.functor U' ⁻¹ᵁ
              (A.relativeProjToBase ⁻¹ᵁ U'.toOpens)))) :=
  (A.relativeProjTwistingSheafGlueData n).bijective_π_app
    (A.bijective_relativeProjTwistingSheafGlueData_map_app n)
    (A.relativeProjToBase_preimage U').le

private theorem bijective_relativeProjToTwistingSheaf_app_of_toTwistingSheaf
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (U' : X.AffineZariskiSite) (j : ℕ)
    (hb : Function.Bijective
      (Proj.toTwistingSheaf (A.gradedSectionsGrading U'.toOpens) (rfl : (j : ℤ) = j) ⊤)) :
    Function.Bijective
      ((A.relativeProjToTwistingSheaf (rfl : (j : ℤ) = j)).app U'.toOpens) :=
  bijective_of_comp_eq
    (bijective_glueData_π_preimage A U' (j : ℤ))
    ((bijective_toTwistingSheaf_of_eq_top (A.gradedSectionsGrading U'.toOpens)
        (chartPreimage_eq_top A U') hb).comp
      (bijective_ofGrade_sections A U' j))
    (fun a ↦ A.π_app_relativeProjToTwistingSheaf_app (rfl : (j : ℤ) = j) U' a)

/-- On an affine open `U` where `Γ(E, U)` has a finite nonempty basis, `Sym^j E ⟶ π_* 𝒪(j)` is
bijective on sections over `U`. -/
private theorem bijective_projectiveBundleSymToPushforward_app (E : FiniteLocallyFreeSheaf X)
    (j : ℕ) {U : X.Opens} (hU : IsAffineOpen U) {κ : Type*} [Finite κ] [Nonempty κ]
    (b : Module.Basis κ Γ(X, U) ((sectionsFunctor U).obj E.obj)) :
    Function.Bijective (Scheme.Modules.Hom.app (projectiveBundleSymToPushforward E j) U) := by
  let A := symAlg E
  let U' : X.AffineZariskiSite := ⟨U, hU⟩
  have hto : Function.Bijective
      (Proj.toTwistingSheaf (A.gradedSectionsGrading U'.toOpens) (rfl : (j : ℤ) = j) ⊤) :=
    bijective_toTwistingSheaf_top_of_gradedEquiv
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, U) ((sectionsFunctor U).obj E.obj))
      (A.gradedSectionsGrading U'.toOpens)
      (symAlgSectionsGradedHom E hU) (symAlgSectionsGradedHomInv E hU)
      (symAlgSectionsGradedHom_rightInverse E hU) (symAlgSectionsGradedHom_leftInverse E hU)
      j (bijective_toTwistingSheaf_top_of_nonempty j b)
  have hrel : Function.Bijective
      ((A.relativeProjToTwistingSheaf (rfl : (j : ℤ) = j)).app U) :=
    bijective_relativeProjToTwistingSheaf_app_of_toTwistingSheaf A U' j hto
  have heq : Function.Bijective
      (((sectionsFunctor U).map (eqToHom (symAlg_X_eq E j).symm)).hom) :=
    ((sectionsFunctor U).mapIso (eqToIso (symAlg_X_eq E j).symm)).toLinearEquiv.bijective
  exact hrel.comp heq

/-- **Pushforward of `𝒪(j)` on a projective bundle.** If `E` has positive rank everywhere, then
`Sym^j E ⟶ π_* 𝒪_{ℙ(E)}(j)` is an isomorphism for every `j : ℕ`. -/
theorem isIso_projectiveBundleSymToPushforward (E : FiniteLocallyFreeSheaf X)
    (hE : ∀ x : X, 1 ≤ E.rank x) (j : ℕ) :
    IsIso (projectiveBundleSymToPushforward E j) := by
  have : ((_root_.SheafOfModules.symmetricPower X.sheaf j).obj E.obj).IsQuasicoherent :=
    isQuasicoherent_symmetricPower_of_finiteLocallyFree E j
  have : ((projectiveBundleTwist E j).obj).IsQuasicoherent :=
    (symAlg E).isQuasicoherent_relativeProjTwistingSheaf j
  have : ((pushforward (projectiveBundleProj E)).obj (projectiveBundleTwist E j).obj
      ).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward _ _
  choose U hxU hU hb using fun x : X ↦ exists_affineOpen_basis E x
  have hcover : ⨆ x : X, U x = ⊤ := eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩
  refine Scheme.Modules.Hom.isIso_of_bijective_app _ hU hcover fun x ↦ ?_
  obtain ⟨b⟩ := hb x
  have : Nonempty (Fin (E.rank x)) := ⟨⟨0, hE x⟩⟩
  exact bijective_projectiveBundleSymToPushforward_app E j (hU x) b

/-- The tautological quotient morphism `π^* E ⟶ 𝒪_{ℙ(E)}(1)` adjoint to `E ≅ Sym^1 E ⟶ π_* 𝒪(1)`. -/
def tautologicalQuot (E : FiniteLocallyFreeSheaf X) :
    ((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj E).obj ⟶
      (projectiveBundleTwist E 1).obj :=
  eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (projectiveBundleProj E) E) ≫
    ((Scheme.Modules.pullbackPushforwardAdjunction (projectiveBundleProj E)).homEquiv
        E.obj (projectiveBundleTwist E 1).obj).symm
      ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app E.obj ≫
        projectiveBundleSymToPushforward E 1)

private lemma pushforward_smul_eq {Y Z : Scheme.{u}} (f : Y ⟶ Z) (M : Y.Modules)
    (V : Z.Opens) (r : Γ(Z, V)) (m : Γ(M, f ⁻¹ᵁ V)) :
    @Eq Γ(M, f ⁻¹ᵁ V) (r • (show Γ((pushforward f).obj M, V) from m)) ((f.app V) r • m) :=
  rfl

private lemma pushforward_map_homOfLE {Y Z : Scheme.{u}} (f : Y ⟶ Z) (M : Y.Modules)
    {U V : Z.Opens} (h : U ≤ V) (s : Γ(M, f ⁻¹ᵁ V)) :
    @Eq Γ(M, f ⁻¹ᵁ U) (((pushforward f).obj M).presheaf.map (homOfLE h).op s)
      (M.presheaf.map (homOfLE (fun _ hx ↦ h hx : f ⁻¹ᵁ U ≤ f ⁻¹ᵁ V)).op s) :=
  rfl

private lemma twistingSheaf_res_toTwistingSheaf_eq_chartGenerator
    {R : Type u} [CommRing R] {σ : Type u} [SetLike σ R] [AddSubgroupClass σ R]
    (ℬ : ℕ → σ) [GradedRing ℬ]
    {g : R} (hg : g ∈ ℬ 1) (x : ℬ 1) (hx : (x : R) = g)
    {W₁ W₂ : (Proj ℬ).Opens} (hW : W₁ ≤ W₂) (hW₁ : W₁ ≤ Proj.basicOpen ℬ g) :
    (Proj.twistingSheaf ℬ 1).presheaf.map (homOfLE hW).op
      (Proj.toTwistingSheaf ℬ (rfl : ((1 : ℕ) : ℤ) = 1) W₂ x) =
      Proj.twistingSheaf.chartGenerator 1 g hg W₁ hW₁ := by
  have hx' : x = ⟨g, hg⟩ := Subtype.ext hx
  subst hx'
  refine Proj.twistingSheaf.ext fun y ↦ ?_
  have h1 := Proj.toTwistingSheaf_apply_apply (rfl : ((1 : ℕ) : ℤ) = 1) W₂ ⟨g, hg⟩ ⟨y.1, hW y.2⟩
  have h2 := Proj.twistingSheaf.chartGenerator_apply (𝒜 := ℬ) 1 g hg W₁ hW₁ y
  refine h1.trans (Eq.trans ?_ h2.symm)
  simp only [Int.toNat_one, pow_one, Int.toNat_of_nonpos (by omega : (-1 : ℤ) ≤ 0), pow_zero]
  rfl

private lemma chart_smul_eq_of_eq_chartGenerator
    {R : Type u} [CommRing R] {σ : Type u} [SetLike σ R] [AddSubgroupClass σ R]
    (ℬ : ℕ → σ) [GradedRing ℬ]
    {g : R} (hg : g ∈ ℬ 1) (W : (Proj ℬ).Opens) (hW : W ≤ Proj.basicOpen ℬ g)
    (r : Γ(Proj ℬ, W)) (s t : Γ(Proj.twistingSheaf ℬ 1, W))
    (hr : r = (Proj.twistingSheaf.chartSectionsLinearEquiv 1 g hg W hW).symm t)
    (hs : s = Proj.twistingSheaf.chartGenerator 1 g hg W hW) :
    r • s = t := by
  subst hr hs
  exact (Proj.twistingSheaf.chartSectionsLinearEquiv_apply (n := 1) (f := g) (hf := hg)
    (U := W) (hU := hW) _).symm.trans
    ((Proj.twistingSheaf.chartSectionsLinearEquiv 1 g hg W hW).apply_symm_apply t)

private lemma surjective_adjoint_app_on_chart
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (U' : X.AffineZariskiSite)
    (V : A.relativeProj.Opens)
    (g : ⨁ n, Γ(A.X n, U'.toOpens)) (hg : g ∈ A.gradedSectionsGrading U'.toOpens 1)
    (a : Γ(A.X 1, U'.toOpens)) (ha : DirectSum.of (fun n ↦ Γ(A.X n, U'.toOpens)) 1 a = g)
    (hV_le_range : V ≤ (colimit.ι A.relativeProjGluingData.functor U').opensRange)
    (hV_le_pre : V ≤ A.relativeProjToBase ⁻¹ᵁ U'.toOpens)
    (hpreV_le : colimit.ι A.relativeProjGluingData.functor U' ⁻¹ᵁ V ≤
      Proj.basicOpen (A.gradedSectionsGrading U'.toOpens) g) :
    Function.Surjective
      ((((Scheme.Modules.pullbackPushforwardAdjunction A.relativeProjToBase).homEquiv
        (A.X 1) (A.relativeProjTwistingSheaf 1)).symm
        (A.relativeProjToTwistingSheaf (rfl : ((1 : ℕ) : ℤ) = 1))).app V) := by
  let π := A.relativeProjToBase
  let adj := Scheme.Modules.pullbackPushforwardAdjunction π
  let φ : A.X 1 ⟶ (pushforward π).obj (A.relativeProjTwistingSheaf 1) :=
    A.relativeProjToTwistingSheaf (rfl : ((1 : ℕ) : ℤ) = 1)
  let ψ : (Scheme.Modules.pullback π).obj (A.X 1) ⟶ A.relativeProjTwistingSheaf 1 :=
    (adj.homEquiv (A.X 1) (A.relativeProjTwistingSheaf 1)).symm φ
  have hadj : adj.unit.app (A.X 1) ≫ (pushforward π).map ψ = φ :=
    (adj.homEquiv_apply _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  let ιU := colimit.ι A.relativeProjGluingData.functor U'
  have hι_open : IsOpenImmersion ιU := A.isOpenImmersion_relativeProjCover_f U'
  intro t
  let m0 : Γ((Scheme.Modules.pullback π).obj (A.X 1), π ⁻¹ᵁ U'.toOpens) :=
    (adj.unit.app (A.X 1)).app U'.toOpens a
  let mV : Γ((Scheme.Modules.pullback π).obj (A.X 1), V) :=
    ((Scheme.Modules.pullback π).obj (A.X 1)).presheaf.map (homOfLE hV_le_pre).op m0
  have hψ_m0 : ψ.app (π ⁻¹ᵁ U'.toOpens) m0 = φ.app U'.toOpens a := by
    have h1 := ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app U'.toOpens) hadj) a
    rw [Scheme.Modules.Hom.comp_app] at h1
    exact h1
  have hψ_mV : ψ.app V mV =
      (A.relativeProjTwistingSheaf 1).presheaf.map (homOfLE hV_le_pre).op (φ.app U'.toOpens a) :=
    (NatTrans.naturality_apply ψ.mapPresheaf (homOfLE hV_le_pre).op m0).trans
      (congrArg _ hψ_m0)
  have hπV_bij : Function.Bijective (((A.relativeProjTwistingSheafGlueData 1).π U').app V) :=
    (A.relativeProjTwistingSheafGlueData 1).bijective_π_app
      (A.bijective_relativeProjTwistingSheafGlueData_map_app 1) hV_le_range
  let eR : Γ(A.relativeProj, V) ≃+*
      Γ(Proj (A.gradedSectionsGrading U'.toOpens), ιU ⁻¹ᵁ V) :=
    RingEquiv.ofBijective (ιU.app V).hom
      ((ConcreteCategory.isIso_iff_bijective _).mp (Scheme.Hom.isIso_app ιU V hV_le_range))
  let chartT : Γ(Proj.twistingSheaf (A.gradedSectionsGrading U'.toOpens) 1, ιU ⁻¹ᵁ V) :=
    ((A.relativeProjTwistingSheafGlueData 1).π U').app V t
  let rChart : Γ(Proj (A.gradedSectionsGrading U'.toOpens), ιU ⁻¹ᵁ V) :=
    (Proj.twistingSheaf.chartSectionsLinearEquiv 1 g hg (ιU ⁻¹ᵁ V) hpreV_le).symm chartT
  let rV : Γ(A.relativeProj, V) := eR.symm rChart
  refine ⟨rV • mV, hπV_bij.1 ?_⟩
  have hnat := NatTrans.naturality_apply
    ((A.relativeProjTwistingSheafGlueData 1).π U').mapPresheaf (homOfLE hV_le_pre).op
    (φ.app U'.toOpens a)
  have hchart := A.π_app_relativeProjToTwistingSheaf_app (rfl : ((1 : ℕ) : ℤ) = 1) U' a
  have hres_gen :
      (Proj.twistingSheaf (A.gradedSectionsGrading U'.toOpens) 1).presheaf.map
        (homOfLE (fun _ hw ↦ hV_le_pre hw : ιU ⁻¹ᵁ V ≤ ιU ⁻¹ᵁ (π ⁻¹ᵁ U'.toOpens))).op
        (Proj.toTwistingSheaf (A.gradedSectionsGrading U'.toOpens) (rfl : ((1 : ℕ) : ℤ) = 1)
          (ιU ⁻¹ᵁ (π ⁻¹ᵁ U'.toOpens))
          ⟨DirectSum.of _ 1 a, A.of_mem_gradedSectionsGrading 1 a⟩) =
        Proj.twistingSheaf.chartGenerator 1 g hg (ιU ⁻¹ᵁ V) hpreV_le :=
    twistingSheaf_res_toTwistingSheaf_eq_chartGenerator
      (A.gradedSectionsGrading U'.toOpens) hg
      ⟨DirectSum.of _ 1 a, A.of_mem_gradedSectionsGrading 1 a⟩ ha
      (fun _ hw ↦ hV_le_pre hw) hpreV_le
  have hgen_eq :
      ((A.relativeProjTwistingSheafGlueData 1).π U').app V (ψ.app V mV) =
        Proj.twistingSheaf.chartGenerator 1 g hg (ιU ⁻¹ᵁ V) hpreV_le := by
    have h1 := (congrArg (((A.relativeProjTwistingSheafGlueData 1).π U').app V) hψ_mV).trans hnat
    have h2 := pushforward_map_homOfLE ιU
      (Proj.twistingSheaf (A.gradedSectionsGrading U'.toOpens) 1) hV_le_pre
      (((A.relativeProjTwistingSheafGlueData 1).π U').app (π ⁻¹ᵁ U'.toOpens) (φ.app U'.toOpens a))
    have h3 := congrArg
      ((Proj.twistingSheaf (A.gradedSectionsGrading U'.toOpens) 1).presheaf.map
        (homOfLE (fun _ hw ↦ hV_le_pre hw : ιU ⁻¹ᵁ V ≤ ιU ⁻¹ᵁ (π ⁻¹ᵁ U'.toOpens))).op) hchart
    exact h1.trans (h2.trans (h3.trans hres_gen))
  have hstep1 := congrArg (((A.relativeProjTwistingSheafGlueData 1).π U').app V)
    (Scheme.Modules.Hom.app_smul ψ rV mV)
  have hπ_smul := Scheme.Modules.Hom.app_smul ((A.relativeProjTwistingSheafGlueData 1).π U')
    (U := V) rV (ψ.app V mV)
  have hpush_smul := pushforward_smul_eq ιU
    (Proj.twistingSheaf (A.gradedSectionsGrading U'.toOpens) 1) V rV
    (((A.relativeProjTwistingSheafGlueData 1).π U').app V (ψ.app V mV))
  have hsmul_eq := chart_smul_eq_of_eq_chartGenerator
    (A.gradedSectionsGrading U'.toOpens) hg (ιU ⁻¹ᵁ V) hpreV_le
    ((ιU.app V) rV) (((A.relativeProjTwistingSheafGlueData 1).π U').app V (ψ.app V mV)) chartT
    (eR.apply_symm_apply rChart) hgen_eq
  exact hstep1.trans (hπ_smul.trans (hpush_smul.trans hsmul_eq))

private lemma epi_adjoint_relativeProjToTwistingSheaf_one
    (A : CommMon (GradedObject ℕ X.Modules)) [∀ n, (A.X n).IsQuasicoherent]
    (hgen : A.IsGeneratedInDegreeOne) :
    Epi (((Scheme.Modules.pullbackPushforwardAdjunction A.relativeProjToBase).homEquiv
      (A.X 1) (A.relativeProjTwistingSheaf 1)).symm
      (A.relativeProjToTwistingSheaf (rfl : ((1 : ℕ) : ℤ) = 1))) := by
  let ψ := ((Scheme.Modules.pullbackPushforwardAdjunction A.relativeProjToBase).homEquiv
    (A.X 1) (A.relativeProjTwistingSheaf 1)).symm
    (A.relativeProjToTwistingSheaf (rfl : ((1 : ℕ) : ℤ) = 1))
  have hloc : ∀ (O : A.relativeProj.Opens) (y : O),
      ∃ (V : A.relativeProj.Opens) (_ : V ≤ O) (_ : y.1 ∈ V),
        Function.Surjective (ψ.app V) := by
    intro O ⟨y, hyO⟩
    obtain ⟨U', z, hz⟩ := A.relativeProjCover.exists_eq y
    let ιU := colimit.ι A.relativeProjGluingData.functor U'
    have hι_open : IsOpenImmersion ιU := A.isOpenImmersion_relativeProjCover_f U'
    have hcov1 : ⨆ f : A.gradedSectionsGrading U'.toOpens 1,
        Proj.basicOpen (A.gradedSectionsGrading U'.toOpens) f = ⊤ :=
      Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _
        (CommMon.isGeneratedInDegreeOne_iff.mp hgen U'.toOpens U'.2)
    obtain ⟨⟨g, hg⟩, hzg⟩ := Opens.mem_iSup.mp (hcov1.ge (Opens.mem_top z))
    obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp hg
    let W0 := Proj.basicOpen (A.gradedSectionsGrading U'.toOpens) g
    let V : A.relativeProj.Opens := (ιU ''ᵁ W0) ⊓ O
    have hyV : y ∈ V := ⟨⟨z, hzg, hz⟩, hyO⟩
    have hV_le_range : V ≤ ιU.opensRange :=
      inf_le_left.trans (Scheme.Hom.image_le_opensRange ιU W0)
    have hV_le_pre : V ≤ A.relativeProjToBase ⁻¹ᵁ U'.toOpens := by
      rw [A.relativeProjToBase_preimage U']
      exact hV_le_range
    have hpreV_le : ιU ⁻¹ᵁ V ≤ W0 := by
      intro w hw
      obtain ⟨w', hw'0, hww'⟩ := (hw : _ ∈ V).1
      exact ιU.isOpenEmbedding.injective hww' ▸ hw'0
    exact ⟨V, inf_le_right, hyV,
      surjective_adjoint_app_on_chart A U' V g hg a ha hV_le_range hV_le_pre hpreV_le⟩
  refine ⟨fun {Z} α β h ↦
    Scheme.Modules.hom_ext _ _ fun O ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_⟩
  choose V hVO hyV hsurj using hloc O
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨Z.presheaf, Z.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat _)
    V O (fun y ↦ homOfLE (hVO y)) (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hyV ⟨x, hx⟩⟩) _ _
    fun y ↦ ?_
  obtain ⟨m, hm⟩ := hsurj y ((A.relativeProjTwistingSheaf 1).presheaf.map (homOfLE (hVO y)).op s)
  have hα : Z.presheaf.map (homOfLE (hVO y)).op (α.app O s) =
      α.app (V y) ((A.relativeProjTwistingSheaf 1).presheaf.map (homOfLE (hVO y)).op s) :=
    (NatTrans.naturality_apply α.mapPresheaf (homOfLE (hVO y)).op s).symm
  have hβ : Z.presheaf.map (homOfLE (hVO y)).op (β.app O s) =
      β.app (V y) ((A.relativeProjTwistingSheaf 1).presheaf.map (homOfLE (hVO y)).op s) :=
    (NatTrans.naturality_apply β.mapPresheaf (homOfLE (hVO y)).op s).symm
  have hcomp := ConcreteCategory.congr_hom (congrArg (fun γ ↦ γ.app (V y)) h) m
  exact hα.trans ((congrArg (α.app (V y)) hm.symm).trans
    (hcomp.trans ((congrArg (β.app (V y)) hm).trans hβ.symm)))

/-- The tautological morphism `π^* E ⟶ 𝒪_{ℙ(E)}(1)` is an epimorphism. -/
instance epi_tautologicalQuot (E : FiniteLocallyFreeSheaf X) : Epi (tautologicalQuot E) := by
  let A := symAlg E
  let π := projectiveBundleProj E
  let adj := Scheme.Modules.pullbackPushforwardAdjunction π
  let e1Iso : E.obj ≅ ((_root_.SheafOfModules.symmetricPower X.sheaf 1).obj E.obj : X.Modules) :=
    ((_root_.SheafOfModules.symmetricPowerOneIso X.sheaf).app E.obj).symm
  let e2Iso : ((_root_.SheafOfModules.symmetricPower X.sheaf 1).obj E.obj : X.Modules) ≅ A.X 1 :=
    eqToIso (symAlg_X_eq E 1).symm
  let eIso : E.obj ≅ A.X 1 := e1Iso ≪≫ e2Iso
  let e0Iso := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj π E)
  let ψ : (Scheme.Modules.pullback π).obj (A.X 1) ⟶ (projectiveBundleTwist E 1).obj :=
    (adj.homEquiv (A.X 1) (A.relativeProjTwistingSheaf 1)).symm
      (A.relativeProjToTwistingSheaf (rfl : ((1 : ℕ) : ℤ) = 1))
  have hfac : tautologicalQuot E =
      e0Iso.hom ≫ ((Scheme.Modules.pullback π).mapIso eIso).hom ≫ ψ := by
    refine congrArg (e0Iso.hom ≫ ·) ?_
    have hcomp :
        e1Iso.hom ≫ (e2Iso.hom ≫ A.relativeProjToTwistingSheaf (rfl : ((1 : ℕ) : ℤ) = 1)) =
        eIso.hom ≫ A.relativeProjToTwistingSheaf (rfl : ((1 : ℕ) : ℤ) = 1) :=
      (Category.assoc e1Iso.hom e2Iso.hom _).symm
    exact (congrArg ((adj.homEquiv E.obj (A.relativeProjTwistingSheaf 1)).symm) hcomp).trans
      (adj.homEquiv_naturality_left_symm eIso.hom _)
  rw [hfac, epi_comp_iff_of_epi e0Iso.hom,
    epi_comp_iff_of_epi ((Scheme.Modules.pullback π).mapIso eIso).hom]
  exact epi_adjoint_relativeProjToTwistingSheaf_one A (isGeneratedInDegreeOne_symAlg E)

/-- The tautological kernel bundle `K_E = ker(π^* E ⟶ 𝒪_{ℙ(E)}(1))` on `ℙ(E)`. -/
def tautologicalKernel (E : FiniteLocallyFreeSheaf X) :
    FiniteLocallyFreeSheaf (projectiveBundle E) :=
  ⟨kernel (tautologicalQuot E), isFiniteLocallyFree_kernel_of_epi (tautologicalQuot E)⟩

/-- The tautological short exact sequence `0 → K_E → π^* E → 𝒪_{ℙ(E)}(1) → 0` on `ℙ(E)`. -/
theorem tautologicalShortExact (E : FiniteLocallyFreeSheaf X) :
    (ShortComplex.mk
      (X₁ := (tautologicalKernel E).obj)
      (X₂ := ((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj E).obj)
      (X₃ := (projectiveBundleTwist E 1).obj)
      (kernel.ι (tautologicalQuot E))
      (tautologicalQuot E)
      (kernel.condition (tautologicalQuot E))).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (tautologicalQuot E))
    (inferInstanceAs (Mono (kernel.ι (tautologicalQuot E)))) inferInstance

/-- The tautological kernel bundle has rank `E.rank (π y) - 1` at every point `y` of `ℙ(E)`. -/
theorem rank_tautologicalKernel (E : FiniteLocallyFreeSheaf X) (y : projectiveBundle E) :
    (tautologicalKernel E).rank y = E.rank ((projectiveBundleProj E).base y) - 1 := by
  have h := rank_shortExact
    (A := tautologicalKernel E)
    (B := (FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj E)
    (C := projectiveBundleTwist E 1)
    (tautologicalShortExact E) y
  rw [rank_projectiveBundleTwist, FiniteLocallyFreeSheaf.rank_pullback_apply] at h
  omega

end PushforwardAndTautological

/-! ### Section 5: Cohomology and Euler Characteristic Pushforward on `ℙ(E)` -/

section CohomologyPushforward

variable (k : Type u) [Field k] {X : Scheme.{u}}

/-- Restricting a finite basis of sections of a quasi-coherent sheaf from an affine open `U` to a
smaller affine open `V ≤ U`. -/
private def restrictBasisOfLe {M : X.Modules} [M.IsQuasicoherent] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U) {κ : Type*}
    (b : Module.Basis κ Γ(X, U) ((sectionsFunctor U).obj M)) :
    Module.Basis κ Γ(X, V) ((sectionsFunctor V).obj M) :=
  let := (X.presheaf.map (homOfLE hVU).op).hom.toAlgebra
  let : Module Γ(X, U) Γ(M, V) := Module.compHom _ (algebraMap Γ(X, U) Γ(X, V))
  have : IsScalarTower Γ(X, U) Γ(X, V) Γ(M, V) := .of_algebraMap_smul fun _ _ ↦ rfl
  let hM := M.isBaseChange_sectionsRestrictionLinearMap hU hV hVU fun _ ↦ rfl
  (b.baseChange Γ(X, V)).map hM.equiv

/-- On an affine open `V`, a finite basis of `Γ(N, V)` trivializes
`(pullback hV.fromSpec).obj N`. -/
private def pullbackFromSpecIsoBiproductUnit {N : X.Modules} [N.IsQuasicoherent] {V : X.Opens}
    (hV : IsAffineOpen V) {d : ℕ}
    (b : Module.Basis (Fin d) Γ(X, V) ((sectionsFunctor V).obj N)) :
    have : HasFiniteBiproducts (Spec Γ(X, V)).Modules := Abelian.hasFiniteBiproducts
    (⨁ fun _ : Fin d ↦ (𝟙_ (Spec Γ(X, V)).Modules)) ≅
      (Scheme.Modules.pullback hV.fromSpec).obj N := by
  have : HasFiniteBiproducts (Spec Γ(X, V)).Modules := Abelian.hasFiniteBiproducts
  have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  let R : CommRingCat.{u} := Γ(X, V)
  let N' : (Spec R).Modules := (Scheme.Modules.restrictFunctor hV.fromSpec).obj N
  have : N'.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor hV.fromSpec N
  have : (tilde.functor R).Additive :=
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (tilde.functor R)
    Functor.additive_of_preservesBinaryBiproducts _
  let eMod : (⨁ fun _ : Fin d ↦ ModuleCat.of R R) ≅ (moduleSpecΓFunctor (R := R)).obj N' :=
    ModuleCat.biproductIsoPi (fun _ : Fin d ↦ ModuleCat.of R R) ≪≫
      b.equivFun.symm.toModuleIso ≪≫
      (hV.restrictFromSpecCompModuleSpecΓFunctorIso.app N).symm
  exact biproduct.mapIso (fun _ : Fin d ↦ (tildeSelf (R := R)).symm) ≪≫
    ((tilde.functor R).mapBiproduct (fun _ : Fin d ↦ ModuleCat.of R R)).symm ≪≫
    (tilde.functor R).mapIso eMod ≪≫
    (@asIso _ _ _ _ N'.fromTildeΓ
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := R) N')) ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).app N

/-- For a scheme `X` over `S`, the projective bundle `ℙ(E)` is canonically a scheme over `S`
via its projection `π : ℙ(E) ⟶ X`. -/
instance projectiveBundleOver {S : Scheme.{u}} [Scheme.Over X S] (E : FiniteLocallyFreeSheaf X) :
    Scheme.Over (projectiveBundle E) S where
  hom := projectiveBundleProj E ≫ (X ↘ S)

/-- The projection `ℙ(E) ⟶ X` is a morphism over `S`. -/
instance projectiveBundleProj_isOver {S : Scheme.{u}} [Scheme.Over X S]
    (E : FiniteLocallyFreeSheaf X) : (projectiveBundleProj E).IsOver S where
  comp_over := rfl

/-- If `X` is proper over `S`, then `ℙ(E)` is proper over `S`. -/
instance isProper_projectiveBundle_over {S : Scheme.{u}} [Scheme.Over X S]
    [IsProper (X ↘ S)] (E : FiniteLocallyFreeSheaf X) :
    IsProper ((projectiveBundle E) ↘ S) :=
  inferInstanceAs (IsProper (projectiveBundleProj E ≫ (X ↘ S)))

/-- Over an affine open `V` trivializing both `E` (of positive rank) and `T`, the sheaf
`π^* T ⊗ 𝒪_{ℙ(E)}(j)` has vanishing higher cohomology for every `j : ℕ`. -/
private lemma subsingleton_cohomologyOn_preimage_projectiveBundle
    (E T : FiniteLocallyFreeSheaf X) (j : ℕ) {V : X.Opens} (hV : IsAffineOpen V)
    {r d : ℕ} (hr : 1 ≤ r)
    (bE : Module.Basis (Fin r) Γ(X, V) ((sectionsFunctor V).obj E.obj))
    (bT : Module.Basis (Fin d) Γ(X, V) ((sectionsFunctor V).obj T.obj)) (q : ℕ) :
    Subsingleton (cohomologyOn
      (((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj T).obj ⊗
        (projectiveBundleTwist E j).obj)
      (q + 1) (projectiveBundleProj E ⁻¹ᵁ V)) := by
  let V' : X.AffineZariskiSite := ⟨V, hV⟩
  let YV : Scheme.{u} := (symAlg E).relativeProjCover.X V'
  let ιV : YV ⟶ projectiveBundle E := (symAlg E).relativeProjCover.f V'
  let LV : YV.Modules := Proj.twistingSheaf ((symAlg E).gradedSectionsGrading V) (j : ℤ)
  have : HasFiniteBiproducts (Spec Γ(X, V)).Modules := Abelian.hasFiniteBiproducts
  have : HasFiniteBiproducts YV.Modules := Abelian.hasFiniteBiproducts
  have : IsOpenImmersion ιV := (symAlg E).relativeProjCover.map_prop V'
  have : (((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj T).obj
      ).IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent (projectiveBundle E)).obj
      ((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj T)).property
  have hpre : projectiveBundleProj E ⁻¹ᵁ V = ιV.opensRange :=
    (symAlg E).relativeProjToBase_preimage V'
  -- Step 1: Restrict `M` to the chart `YV = Proj (⨁ Γ(Sym^m E, V))`.
  have hpullT : (Scheme.Modules.pullback ιV).obj
        ((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj T).obj ≅
      (⨁ fun _ : Fin d ↦ (𝟙_ YV.Modules)) := by
    let pV : YV ⟶ Spec Γ(X, V) :=
      Proj.toSpecCoeff ((symAlg E).gradedSectionsGrading V)
    have : (Scheme.Modules.pullback pV).Additive :=
      have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (Scheme.Modules.pullback pV)
      Functor.additive_of_preservesBinaryBiproducts _
    exact (Scheme.Modules.pullback ιV).mapIso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (projectiveBundleProj E) T)) ≪≫
      (Scheme.Modules.pullbackComp ιV (projectiveBundleProj E)).app T.obj ≪≫
      (Scheme.Modules.pullbackCongr
        ((symAlg E).relativeProjCover_f_relativeProjToBase V')).app T.obj ≪≫
      (Scheme.Modules.pullbackComp pV hV.fromSpec).symm.app T.obj ≪≫
      (Scheme.Modules.pullback pV).mapIso (pullbackFromSpecIsoBiproductUnit hV bT).symm ≪≫
      (Scheme.Modules.pullback pV).mapBiproduct (fun _ : Fin d ↦ (𝟙_ (Spec Γ(X, V)).Modules)) ≪≫
      biproduct.mapIso (fun _ : Fin d ↦ Scheme.Modules.pullbackObjUnitIso pV)
  have hpullL : (Scheme.Modules.pullback ιV).obj (projectiveBundleTwist E j).obj ≅ LV :=
    (Scheme.Modules.restrictFunctorIsoPullback ιV).symm.app _ ≪≫
      (symAlg E).restrictRelativeProjTwistingSheafIso (j : ℤ) V'
  have : (tensorRight LV).Additive :=
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorRight LV)
    Functor.additive_of_preservesBinaryBiproducts _
  have hMrest :
      ((((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj T).obj ⊗
        (projectiveBundleTwist E j).obj).restrict ιV) ≅
      (⨁ fun _ : Fin d ↦ LV) :=
    (Scheme.Modules.restrictFunctorIsoPullback ιV).app _ ≪≫
      (Scheme.Modules.pullbackTensorLeftIso ιV _).app _ ≪≫
      (hpullT ⊗ᵢ hpullL) ≪≫
      (tensorRight LV).mapBiproduct (fun _ : Fin d ↦ (𝟙_ YV.Modules)) ≪≫
      biproduct.mapIso (fun _ : Fin d ↦ λ_ LV)
  -- Step 2: Vanishing of `H^{q+1}(YV, LV)` via the graded equivalence with `Proj (Sym Γ(E, V))`.
  have hLvan : Subsingleton (Cohomology LV (q + 1)) := by
    let eG := cohomologyTwistingSheafIsoOfGradedEquiv
      (symAlgSectionsGradedHom E hV) (symAlgSectionsGradedHomInv E hV)
      (symAlgSectionsGradedHom_rightInverse E hV) (symAlgSectionsGradedHom_leftInverse E hV)
      (j : ℤ) (q + 1)
    have hvan0 : Subsingleton (Cohomology
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, V)
          ((sectionsFunctor V).obj E.obj)) (j : ℤ)) (q + 1)) :=
      bE.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (m := (j : ℤ)) (by
        simp only [Fintype.card_fin]
        omega) (Nat.succ_pos q)
    exact eG.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp hvan0
  -- Step 3: Transfer through the finite biproduct and open-immersion comparison.
  have hBvan : Subsingleton (Cohomology (⨁ fun _ : Fin d ↦ LV) (q + 1)) := by
    have hZ : IsZero (⨁ fun _ : Fin d ↦ (cohomologyFunctor YV (q + 1)).obj LV) :=
      (Limits.IsZero.iff_id_eq_zero _).mpr <| biproduct.hom_ext _ _ fun _ ↦
        (AddCommGrpCat.isZero_iff_subsingleton.mpr hLvan).eq_of_tgt _ _
    have hZ' : IsZero ((cohomologyFunctor YV (q + 1)).obj (⨁ fun _ : Fin d ↦ LV)) :=
      hZ.of_iso ((cohomologyFunctor YV (q + 1)).mapBiproduct _)
    exact AddCommGrpCat.isZero_iff_subsingleton.mp hZ'
  have hRestVan : Subsingleton (Cohomology
      ((((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj T).obj ⊗
        (projectiveBundleTwist E j).obj).restrict ιV) (q + 1)) :=
    (((cohomologyFunctor YV (q + 1)).mapIso hMrest).addCommGroupIsoToAddEquiv.toEquiv
      ).subsingleton_congr.mpr hBvan
  have hOpenVan : Subsingleton (cohomologyOn
      (((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj T).obj ⊗
        (projectiveBundleTwist E j).obj)
      (q + 1) ιV.opensRange) :=
    ((Scheme.Modules.cohomologyOnOpensRangeIso ιV _ (q + 1)).addCommGroupIsoToAddEquiv.toEquiv
      ).subsingleton_congr.mpr hRestVan
  rw [hpre]
  exact hOpenVan

private lemma exists_joint_trivializing_cover
    [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (E T : FiniteLocallyFreeSheaf X) (hE : ∀ x : X, 1 ≤ E.rank x) (j : ℕ) :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → X.Opens),
      (∀ t : Finset ι, t.Nonempty → IsAffineOpen (t.inf U)) ∧
      (⨆ i : ι, U i = ⊤) ∧
      (∀ t : Finset ι, t.Nonempty → ∀ q : ℕ,
        Subsingleton (cohomologyOn
          (((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj T).obj ⊗
            (projectiveBundleTwist E j).obj)
          (q + 1) (t.inf fun i ↦ projectiveBundleProj E ⁻¹ᵁ U i))) := by
  have hComp : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have hterm : terminal.from X = (X ↘ Spec (.of k)) ≫ terminal.from (Spec (.of k)) :=
    terminal.hom_ext _ _
  have hSep : IsSeparated (terminal.from X) := hterm ▸ inferInstance
  have hAffDiag : IsAffineHom (pullback.diagonal (terminal.from X)) := inferInstance
  have hcovPoint : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (hU : IsAffineOpen U),
      Nonempty (Module.Basis (Fin (E.rank x)) Γ(X, U) ((sectionsFunctor U).obj E.obj)) ∧
      Nonempty (Module.Basis (Fin (T.rank x)) Γ(X, U) ((sectionsFunctor U).obj T.obj)) := by
    intro x
    obtain ⟨UE, hxE, hUE, ⟨bE⟩⟩ := exists_affineOpen_basis E x
    obtain ⟨UT, hxT, hUT, ⟨bT⟩⟩ := exists_affineOpen_basis T x
    have hinter : IsAffineOpen (UE ⊓ UT) := hUE.inf hUT
    exact ⟨UE ⊓ UT, ⟨hxE, hxT⟩, hinter,
      ⟨restrictBasisOfLe hUE hinter inf_le_left bE⟩,
      ⟨restrictBasisOfLe hUT hinter inf_le_right bT⟩⟩
  choose Ux hxUx hUx hbE hbT using hcovPoint
  have hopen : (Set.univ : Set X) ⊆ ⋃ x : X, (Ux x : Set X) :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxUx x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ (Ux x : Set X))
    (fun x ↦ (Ux x).isOpen) hopen
  refine ⟨{x : X // x ∈ s}, inferInstance, fun i ↦ Ux i.1, ?_, ?_, ?_⟩
  · exact fun t ht ↦ IsAffineOpen.finset_inf t ht fun i _ ↦ hUx i.1
  · refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxy⟩
  · intro t ht q
    rw [← Scheme.Hom.preimage_finset_inf (projectiveBundleProj E) t (fun i ↦ Ux i.1)]
    obtain ⟨a, ha⟩ := ht
    have hV : IsAffineOpen (t.inf fun i ↦ Ux i.1) :=
      IsAffineOpen.finset_inf t ⟨a, ha⟩ fun i _ ↦ hUx i.1
    have hle : (t.inf fun i ↦ Ux i.1) ≤ Ux a.1 := Finset.inf_le ha
    obtain ⟨bE⟩ := hbE a.1
    obtain ⟨bT⟩ := hbT a.1
    exact subsingleton_cohomologyOn_preimage_projectiveBundle E T j hV (hE a.1)
      (restrictBasisOfLe (hUx a.1) hV hle bE)
      (restrictBasisOfLe (hUx a.1) hV hle bT) q

private def projectiveBundlePushforwardTwistIso
    (E T : FiniteLocallyFreeSheaf X) (hE : ∀ x : X, 1 ≤ E.rank x) (j : ℕ) :
    (pushforward (projectiveBundleProj E)).obj
        (((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj T).obj ⊗
          (projectiveBundleTwist E j).obj) ≅
      T.obj ⊗ (_root_.SheafOfModules.symmetricPower X.sheaf j).obj E.obj :=
  have : IsIso (projectiveBundleSymToPushforward E j) :=
    isIso_projectiveBundleSymToPushforward E hE j
  ((FiniteLocallyFreeSheaf.pushforwardTensorLeftIso (projectiveBundleProj E) T).app
      (projectiveBundleTwist E j).obj).symm ≪≫
    (Iso.refl T.obj ⊗ᵢ (asIso (projectiveBundleSymToPushforward E j)).symm)

/-- **Cohomology and Euler characteristic pushforward on a projective bundle.**
For a proper scheme `X` over a field `k`, a finite locally free sheaf `E` of positive rank on `X`,
any finite locally free sheaf `T` on `X`, and any `j : ℕ`:
1. `π^* T ⊗ 𝒪_{ℙ(E)}(j)` has finite cohomology iff `T ⊗ Sym^j E` does;
2. when it does, `χ(ℙ(E), π^* T ⊗ 𝒪_{ℙ(E)}(j)) = χ(X, T ⊗ Sym^j E)`. -/
theorem hasFiniteCohom_and_eulerChar_projectiveBundle_twist_nat
    [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (E T : FiniteLocallyFreeSheaf X) (hE : ∀ x : X, 1 ≤ E.rank x) (j : ℕ) :
    (HasFiniteCohom k (projectiveBundle E)
        (((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj T).obj ⊗
          (projectiveBundleTwist E j).obj) ↔
      HasFiniteCohom k X (T.obj ⊗ (_root_.SheafOfModules.symmetricPower X.sheaf j).obj E.obj)) ∧
    (HasFiniteCohom k X (T.obj ⊗ (_root_.SheafOfModules.symmetricPower X.sheaf j).obj E.obj) →
      eulerChar k (X := projectiveBundle E)
        (((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj T).obj ⊗
          (projectiveBundleTwist E j).obj) =
      eulerChar k (X := X)
        (T.obj ⊗ (_root_.SheafOfModules.symmetricPower X.sheaf j).obj E.obj)) := by
  obtain ⟨ι, hFin, U, hU_aff, hU_cov, hM_leray⟩ :=
    exists_joint_trivializing_cover k E T hE j
  let ePush := projectiveBundlePushforwardTwistIso E T hE j
  have : (((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj T).obj
      ).IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent (projectiveBundle E)).obj
      ((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj T)).property
  have : (projectiveBundleTwist E j).obj.IsQuasicoherent :=
    (symAlg E).isQuasicoherent_relativeProjTwistingSheaf j
  have : (((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj T).obj ⊗
      (projectiveBundleTwist E j).obj).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_tensorObj (projectiveBundle E) _ _
  have : ((pushforward (projectiveBundleProj E)).obj
      (((FiniteLocallyFreeSheaf.pullback (projectiveBundleProj E)).obj T).obj ⊗
        (projectiveBundleTwist E j).obj)).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward _ (projectiveBundleProj E)
  constructor
  · exact (hasFiniteCohom_of_lerayCover (projectiveBundleProj E) U hU_aff hU_cov k _
        hM_leray).symm.trans
      ⟨HasFiniteCohom.of_iso k ePush, HasFiniteCohom.of_iso k ePush.symm⟩
  · intro hfin
    have hfinPush := HasFiniteCohom.of_iso k ePush.symm hfin
    exact (eulerChar_of_lerayCover (projectiveBundleProj E) U hU_aff hU_cov k _
        hM_leray hfinPush).trans
      (eulerChar_congr k ePush)

end CohomologyPushforward

end AlgebraicGeometry

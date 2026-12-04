module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarBundleForm
public import PaperLib.AlgebraicGeometry.Cohomology.KollarPoincare
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Forget

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.Sheaves.Stalks
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
import TauCeti.Algebra.Homology.Single.Kernel
import TauCeti.CategoryTheory.Abelian.AcyclicResolution
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Topology.Sheaves.Exact
import TauCeti.Topology.Sheaves.Flasque.Basic
import TauCeti.Topology.Sheaves.Flasque.Module
import TauCeti.Topology.Sheaves.Godement

/-!
# Dolbeault Resolution and Sheaf-to-Dolbeault Cohomology Isomorphism for Line Bundles

Building on `KollarBundleForm` and `KollarPoincare`, this module constructs the sheaves
`𝓐^{p, q}(L)` of smooth `L`-valued `(p, q)`-forms and `Ω^p(L)` of holomorphic `L`-valued
`p`-forms on a complex manifold `M`, proves exactness of the Dolbeault sheaf resolution
`0 → Ω^p(L) → 𝓐^{p, •}(L)`, proves fine-sheaf acyclicity of `𝓐^{p, q}(L)` on compact Hausdorff
complex manifolds, and establishes the natural Dolbeault isomorphism identifying sheaf cohomology
`R^q Γ(M, Ω^p(L))` (and `Sheaf.H'`) with Dolbeault cohomology `H^{p, q}(M, L)`.

## Main declarations

* `AlgebraicGeometry.Kollar.bundleDolbeaultPresheaf`,
  `AlgebraicGeometry.Kollar.bundleDolbeaultSheaf`,
  `AlgebraicGeometry.Kollar.holomorphicBundleFormSheaf`: the sheaves `𝓐^{p, q}(L)` and `Ω^p(L)`.
* `AlgebraicGeometry.Kollar.dolbeaultSheafComplex`,
  `AlgebraicGeometry.Kollar.dolbeaultSheafAugmentation`,
  `AlgebraicGeometry.Kollar.quasiIso_dolbeaultSheafAugmentation`: the Dolbeault sheaf resolution
  and its quasi-isomorphism property.
* `AlgebraicGeometry.Kollar.subsingleton_H'_bundleDolbeaultSheaf_succ`: vanishing of higher
  sheaf cohomology of `𝓐^{p, q}(L)` on compact Hausdorff finite-dimensional complex manifolds.
* `AlgebraicGeometry.Kollar.dolbeaultCohomologyIsoRightDerivedΓ`,
  `AlgebraicGeometry.Kollar.dolbeaultCohomologyIsoRightDerivedΓ_naturality`,
  `AlgebraicGeometry.Kollar.dolbeaultCohomologyIsoRightDerivedΓ_mulSectionHom`,
  `AlgebraicGeometry.Kollar.dolbeaultCohomologyIsoSheafH'`, and
  `AlgebraicGeometry.Kollar.dolbeaultCohomologyTrivialIsoRightDerivedΓ`: the Dolbeault
  isomorphism `R^q Γ(M, Ω^p(L)) ≅ H^{p, q}(M, L)` (and its `Sheaf.H'` and trivial-bundle forms),
  natural in holomorphic line bundle morphisms and multiplication by global holomorphic sections.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology Opposite TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate

namespace AlgebraicGeometry.Kollar

/-! ### 1. Dolbeault sheaves, resolution exactness, and fine-sheaf acyclicity -/

section DolbeaultSheaves

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The presheaf of `ℂ`-vector spaces of smooth `L`-valued `(p, q)`-forms on `M`. -/
def bundleDolbeaultPresheaf (L : HolomorphicLineBundle E M) (p q : ℕ) :
    TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of M) where
  obj W := ModuleCat.of ℂ (BundleDolbeaultForm L W.unop p q)
  map h := ModuleCat.ofHom (BundleDolbeaultForm.restrict h.unop.le p q)
  map_id _ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
    exact BundleDolbeaultForm.restrict_refl α
  map_comp f g := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
    exact (BundleDolbeaultForm.restrict_comp g.unop.le f.unop.le α).symm

/-- **The sheaf `𝓐^{p, q}(L)` of smooth `L`-valued `(p, q)`-forms** on `M`, as a sheaf of
`ℂ`-vector spaces. -/
def bundleDolbeaultSheaf (L : HolomorphicLineBundle E M) (p q : ℕ) :
    TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of M) where
  obj := bundleDolbeaultPresheaf L p q
  property := by
    have : Limits.HasLimitsOfSize.{0, 0} (ModuleCat.{0} ℂ) := ModuleCat.hasLimitsOfSize.{0, 0, 0}
    have : Limits.ReflectsLimitsOfSize.{0, 0} (forget (ModuleCat.{0} ℂ)) :=
      Limits.reflectsLimits_of_reflectsIsomorphisms
    refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget (ModuleCat.{0} ℂ)) ?_
    refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι U sf hsf ↦ ?_
    classical
    change ∀ k : ι, BundleDolbeaultForm L (U k) p q at sf
    have hcomp (k₁ k₂ : ι) (i : L.ι) (x : M) (hx₁ : x ∈ U k₁) (hx₂ : x ∈ U k₂)
        (hi : x ∈ L.cover i) :
        ((sf k₁).localForm i).1.1 ⟨x, hx₁, hi⟩ = ((sf k₂).localForm i).1.1 ⟨x, hx₂, hi⟩ := by
      let V₁ : Opens M := U k₁
      let V₂ : Opens M := U k₂
      have h : BundleDolbeaultForm.restrict (V := V₁ ⊓ V₂) (W := V₁) inf_le_left p q (sf k₁) =
          BundleDolbeaultForm.restrict (V := V₁ ⊓ V₂) (W := V₂) inf_le_right p q (sf k₂) :=
        hsf k₁ k₂
      apply ContinuousAlternatingMap.ext; intro v
      have hv := congrArg (fun α : BundleDolbeaultForm L (V₁ ⊓ V₂) p q ↦
        (α.localForm i).1.1 ⟨x, ⟨hx₁, hx₂⟩, hi⟩ v) h
      exact (BundleDolbeaultForm.restrict_apply (V := V₁ ⊓ V₂) (W := V₁) inf_le_left
          (sf k₁) i ⟨x, ⟨hx₁, hx₂⟩, hi⟩ v).symm.trans
        (hv.trans (BundleDolbeaultForm.restrict_apply (V := V₁ ⊓ V₂) (W := V₂) inf_le_right
          (sf k₂) i ⟨x, ⟨hx₁, hx₂⟩, hi⟩ v))
    have hmem (x : (iSup U : Opens (TopCat.of M))) : ∃ k, x.1 ∈ U k := Opens.mem_iSup.mp x.2
    let γ (i : L.ι) : RoughForm 𝓘(ℝ, E) ((iSup U : Opens M) ⊓ L.cover i : Opens M) ℂ (p + q) :=
      fun x ↦
        let k := (hmem ⟨x.1, x.2.1⟩).choose
        let hk : x.1 ∈ U k := (hmem ⟨x.1, x.2.1⟩).choose_spec
        ((sf k).localForm i).1.1 ⟨x.1, hk, x.2.2⟩
    have hγ_eq (i : L.ι) (k : ι) (x : ((iSup U : Opens M) ⊓ L.cover i : Opens M))
        (hxk : x.1 ∈ U k) : γ i x = ((sf k).localForm i).1.1 ⟨x.1, hxk, x.2.2⟩ :=
      hcomp _ k i x.1 (hmem ⟨x.1, x.2.1⟩).choose_spec hxk x.2.2
    have hγ_smooth (i : L.ι) : IsSmoothForm 𝓘(ℝ, E) ∞ (γ i) := by
      rw [isSmoothForm_def]
      intro x
      obtain ⟨k, hk⟩ := hmem ⟨x.1, x.2.1⟩
      have heq : mpullback 𝓘(ℝ, E) 𝓘(ℝ, E)
          (Opens.inclusion (inf_le_inf_right (L.cover i) (le_iSup U k))) (γ i) =
          ((sf k).localForm i).1.1 := funext fun y ↦ by
        rw [mpullback_inclusion_apply]; exact hγ_eq i k _ y.2.1
      refine (TauCeti.contMDiffAt_mpullback_inclusion_iff
        (inf_le_inf_right (L.cover i) (le_iSup U k)) (γ i) ⟨x.1, hk, x.2.2⟩).mp ?_
      rw [heq]; exact ((sf k).localForm i).1.isSmoothForm.contMDiff _
    let gl : BundleDolbeaultForm L (iSup U) p q :=
      ⟨fun i ↦ ⟨⟨γ i, (hγ_smooth i).mem_smoothBundleForms⟩,
          ((ofComplexManifold E _).mem_typeForms p q _).mpr <|
            SmoothForm.isOfType_iff_forall.mpr ⟨rfl, fun x ↦ by
              obtain ⟨k, hk⟩ := hmem ⟨x.1, x.2.1⟩
              change (γ i x).IsOfType _ p q
              rw [hγ_eq i k x hk]
              have hT := (((ofComplexManifold E _).mem_typeForms p q _).mp
                ((sf k).localForm i).2).apply ⟨x.1, hk, x.2.2⟩
              rw [toEndomorphism_ofComplexManifold] at hT ⊢
              exact hT⟩⟩,
        fun i j x hx hi hj v ↦ by
          obtain ⟨k, hk⟩ := hmem ⟨x, hx⟩
          change (γ i ⟨x, hx, hi⟩) v = L.cocycle i j x * (γ j ⟨x, hx, hj⟩) v
          rw [hγ_eq i k _ hk, hγ_eq j k _ hk]
          exact (sf k).compat i j x hk hi hj v⟩
    refine ⟨gl, fun k ↦ ?_, fun s hs ↦ ?_⟩
    · change BundleDolbeaultForm.restrict (le_iSup U k) p q gl = sf k
      apply BundleDolbeaultForm.ext; intro i x v
      rw [BundleDolbeaultForm.restrict_apply]
      exact congrFun (congrArg DFunLike.coe (hγ_eq i k _ x.2.1)) v
    · change BundleDolbeaultForm L (iSup U) p q at s
      change s = gl
      apply BundleDolbeaultForm.ext; intro i x v
      obtain ⟨k, hk⟩ := hmem ⟨x.1, x.2.1⟩
      have hsk : BundleDolbeaultForm.restrict (le_iSup U k) p q s = sf k := hs k
      have hskv := congrArg (fun α : BundleDolbeaultForm L (U k) p q ↦
        (α.localForm i).1.1 ⟨x.1, hk, x.2.2⟩ v) hsk
      rw [BundleDolbeaultForm.restrict_apply] at hskv
      change (s.localForm i).1.1 x v = (γ i x) v
      rw [hγ_eq i k x hk]
      exact hskv

/-- The sections of `bundleDolbeaultSheaf L p q` over `W` are `BundleDolbeaultForm L W p q`. -/
def bundleDolbeaultSheafSectionsEquiv (L : HolomorphicLineBundle E M) (p q : ℕ)
    (W : Opens (TopCat.of M)) :
    (bundleDolbeaultSheaf L p q).obj.obj (op W) ≃ₗ[ℂ] BundleDolbeaultForm L W p q :=
  LinearEquiv.refl ℂ _

/-- The `∂̄_L` differential as a morphism of sheaves `𝓐^{p, q}(L) ⟶ 𝓐^{p, q + 1}(L)`. -/
def dolbeaultSheafD (L : HolomorphicLineBundle E M) (p q : ℕ) :
    bundleDolbeaultSheaf L p q ⟶ bundleDolbeaultSheaf L p (q + 1) where
  hom :=
    { app := fun W ↦ ModuleCat.ofHom (BundleDolbeaultForm.delBarBundle L W.unop p q)
      naturality := fun _ _ h ↦ by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
        exact (BundleDolbeaultForm.restrict_delBarBundle h.unop.le p q α).symm }

/-- Consecutive Dolbeault sheaf differentials compose to zero. -/
@[simp]
theorem dolbeaultSheafD_comp (L : HolomorphicLineBundle E M) (p q : ℕ) :
    dolbeaultSheafD L p q ≫ dolbeaultSheafD L p (q + 1) = 0 := by
  apply Sheaf.hom_ext; ext W α
  exact BundleDolbeaultForm.delBarBundle_delBarBundle L W.unop p q α

/-- The Dolbeault cochain complex of sheaves `0 ⟶ 𝓐^{p, 0}(L) ⟶ 𝓐^{p, 1}(L) ⟶ ⋯`. -/
def dolbeaultSheafComplex (L : HolomorphicLineBundle E M) (p : ℕ) :
    CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of M)) ℕ :=
  CochainComplex.of (fun q ↦ bundleDolbeaultSheaf L p q)
    (fun q ↦ dolbeaultSheafD L p q) (fun q ↦ dolbeaultSheafD_comp L p q)

/-- Holomorphic `L`-valued `p`-forms on an open subset `W` of `M`, defined as `∂̄_L`-closed
smooth `L`-valued `(p, 0)`-forms on `W`. -/
abbrev HolomorphicBundleForm (L : HolomorphicLineBundle E M) (W : Opens M) (p : ℕ) :
    Submodule ℂ (BundleDolbeaultForm L W p 0) :=
  LinearMap.ker (BundleDolbeaultForm.delBarBundle L W p 0)

/-- Multiplication by a holomorphic function preserves holomorphic `L`-valued `p`-forms, giving
the `𝒪_M`-module structure on `Ω^p(L)`. -/
theorem holomorphicBundleForm_smul_holomorphic (L : HolomorphicLineBundle E M) {W : Opens M}
    {p : ℕ} (f : W → ℂ) (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f)
    (α : HolomorphicBundleForm L W p) :
    let hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f := by
      simpa only [modelWithCornersSelf_restrictScalars] using hf.restrictScalars ℝ
    let fα : BundleDolbeaultForm L W p 0 :=
      ⟨fun i ↦ smulSmoothTypeForm (fun y : (W ⊓ L.cover i : Opens M) ↦ f ⟨y.1, y.2.1⟩)
          (hfR.comp (contMDiff_inclusion inf_le_left)) (α.1.localForm i),
        fun i j x hx hi hj v ↦ by
          rw [smulSmoothTypeForm_apply, smulSmoothTypeForm_apply, α.1.compat i j x hx hi hj v]
          ring⟩
    fα ∈ HolomorphicBundleForm L W p := by
  intro hfR fα
  rw [LinearMap.mem_ker]
  ext i y v
  rw [BundleDolbeaultForm.delBarBundle_localForm]
  have hfC : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞
      (fun z : (W ⊓ L.cover i : Opens M) ↦ f ⟨z.1, z.2.1⟩) :=
    hf.comp (contMDiff_inclusion (I := 𝓘(ℂ, E)) inf_le_left)
  exact (delBar_smulSmoothTypeForm_holomorphic
      (fun z : (W ⊓ L.cover i : Opens M) ↦ f ⟨z.1, z.2.1⟩) hfC (α.1.localForm i) y v).trans <| by
    have h0 : ((ofComplexManifold E _).delBarType p 0 (α.1.localForm i)).1.1 y v = 0 := by
      have hα := congrArg (fun β : BundleDolbeaultForm L W p 1 ↦ (β.localForm i).1.1 y v) α.2
      rw [BundleDolbeaultForm.delBarBundle_localForm] at hα
      exact hα
    rw [h0, mul_zero]; rfl

/-- Restriction of holomorphic `L`-valued `p`-forms along an inclusion of open subsets. -/
def holomorphicBundleFormRestrict (L : HolomorphicLineBundle E M) {V W : Opens M} (h : V ≤ W)
    (p : ℕ) : HolomorphicBundleForm L W p →ₗ[ℂ] HolomorphicBundleForm L V p :=
  (BundleDolbeaultForm.restrict h p 0).restrict fun α hα ↦ by
    rw [LinearMap.mem_ker, ← BundleDolbeaultForm.restrict_delBarBundle,
      LinearMap.mem_ker.mp hα, map_zero]

/-- **The sheaf `Ω^p(L)` of holomorphic `L`-valued `p`-forms** on `M`, as a sheaf of `ℂ`-vector
spaces. -/
def holomorphicBundleFormSheaf (L : HolomorphicLineBundle E M) (p : ℕ) :
    TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of M) where
  obj :=
    { obj := fun W ↦ ModuleCat.of ℂ (HolomorphicBundleForm L W.unop p)
      map := fun h ↦ ModuleCat.ofHom (holomorphicBundleFormRestrict L h.unop.le p)
      map_id := fun _ ↦ by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
        exact Subtype.ext (BundleDolbeaultForm.restrict_refl α.1)
      map_comp := fun f g ↦ by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
        exact Subtype.ext (BundleDolbeaultForm.restrict_comp g.unop.le f.unop.le α.1).symm }
  property := by
    have : Limits.HasLimitsOfSize.{0, 0} (ModuleCat.{0} ℂ) := ModuleCat.hasLimitsOfSize.{0, 0, 0}
    have : Limits.ReflectsLimitsOfSize.{0, 0} (forget (ModuleCat.{0} ℂ)) :=
      Limits.reflectsLimits_of_reflectsIsomorphisms
    refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget (ModuleCat.{0} ℂ)) ?_
    refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun ι U sf hsf ↦ ?_
    change ∀ k : ι, HolomorphicBundleForm L (U k) p at sf
    have h0 := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mp
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget (ModuleCat.{0} ℂ))
        (bundleDolbeaultSheaf L p 0).property) U (fun k ↦ (sf k).1) fun k₁ k₂ ↦
        congrArg Subtype.val (hsf k₁ k₂)
    obtain ⟨α, hα, hαu⟩ := h0
    change BundleDolbeaultForm L (iSup U) p 0 at α
    have hker : α ∈ HolomorphicBundleForm L (iSup U) p := by
      rw [LinearMap.mem_ker]
      apply BundleDolbeaultForm.ext; intro i x v
      obtain ⟨k, hxk⟩ := Opens.mem_iSup.mp x.2.1
      have hk : BundleDolbeaultForm.restrict (V := (U k : Opens M)) (W := (iSup U : Opens M))
          (le_iSup U k) p 0 α = (sf k).1 := hα k
      have hres := BundleDolbeaultForm.restrict_apply (V := (U k : Opens M))
        (W := (iSup U : Opens M)) (le_iSup U k)
        (BundleDolbeaultForm.delBarBundle L (iSup U) p 0 α) i ⟨x.1, hxk, x.2.2⟩ v
      have hcomm := congrArg (fun β : BundleDolbeaultForm L (U k) p 1 ↦
        (β.localForm i).1.1 ⟨x.1, hxk, x.2.2⟩ v)
        (BundleDolbeaultForm.restrict_delBarBundle (V := (U k : Opens M))
          (W := (iSup U : Opens M)) (le_iSup U k) p 0 α)
      have hsf0 := congrArg (fun β : BundleDolbeaultForm L (U k) p 1 ↦
        (β.localForm i).1.1 ⟨x.1, hxk, x.2.2⟩ v) (hk ▸ (sf k).2)
      exact hres.symm.trans (hcomm.trans hsf0)
    refine ⟨⟨α, hker⟩, fun k ↦ Subtype.ext (hα k), fun β hβ ↦ ?_⟩
    change HolomorphicBundleForm L (iSup U) p at β
    exact Subtype.ext (hαu β.1 fun k ↦ congrArg Subtype.val (hβ k))

/-- The canonical inclusion `Ω^p(L) ⟶ 𝓐^{p, 0}(L)`. -/
def dolbeaultSheafIncl (L : HolomorphicLineBundle E M) (p : ℕ) :
    holomorphicBundleFormSheaf L p ⟶ bundleDolbeaultSheaf L p 0 where
  hom :=
    { app := fun W ↦ ModuleCat.ofHom (HolomorphicBundleForm L W.unop p).subtype
      naturality := fun _ _ _ ↦ rfl }

/-- The coaugmentation `Ω^p(L)[0] ⟶ 𝓐^{p, •}(L)` of the Dolbeault sheaf resolution. -/
def dolbeaultSheafAugmentation (L : HolomorphicLineBundle E M) (p : ℕ) :
    (CochainComplex.single₀ _).obj (holomorphicBundleFormSheaf L p) ⟶ dolbeaultSheafComplex L p :=
  (CochainComplex.fromSingle₀Equiv (dolbeaultSheafComplex L p)
    (holomorphicBundleFormSheaf L p)).symm
    ⟨dolbeaultSheafIncl L p, by
      apply Sheaf.hom_ext; ext W α
      exact α.2⟩

/-- **Exactness of the Dolbeault sheaf resolution.** On a finite-dimensional complex manifold `M`,
the coaugmentation `Ω^p(L)[0] ⟶ 𝓐^{p, •}(L)` is a quasi-isomorphism of complexes of sheaves. -/
instance quasiIso_dolbeaultSheafAugmentation [FiniteDimensional ℂ E]
    (L : HolomorphicLineBundle E M) (p : ℕ) :
    QuasiIso (dolbeaultSheafAugmentation L p) := by
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff]
    refine (ShortComplex.quasiIso_iff_of_zeros
      ((HomologicalComplex.shortComplexFunctor' _ (ComplexShape.up ℕ) 0 0 1).map
        (dolbeaultSheafAugmentation L p))
      (HomologicalComplex.single_obj_d (ComplexShape.up ℕ) 0 _ 0 0)
      (HomologicalComplex.single_obj_d (ComplexShape.up ℕ) 0 _ 0 1)
      ((dolbeaultSheafComplex L p).shape _ _ (by simp))).mpr ⟨?_, ?_⟩
    · refine (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr fun x ↦ ?_
      rw [ShortComplex.moduleCat_exact_iff]
      intro y hy
      obtain ⟨W, hxW, α, rfl⟩ := TopCat.Presheaf.exists_germ_eq (bundleDolbeaultSheaf L p 0).obj y
      change (TopCat.Presheaf.stalkFunctor _ x).map (dolbeaultSheafD L p 0).hom _ = 0 at hy
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hy
      have h0 : TopCat.Presheaf.germ (bundleDolbeaultSheaf L p 1).obj W x hxW
          ((dolbeaultSheafD L p 0).hom.app (op W) α) =
          TopCat.Presheaf.germ (bundleDolbeaultSheaf L p 1).obj W x hxW 0 := by rwa [map_zero]
      obtain ⟨V, hxV, iVW, _, hV⟩ :=
        TopCat.Presheaf.germ_eq (bundleDolbeaultSheaf L p 1).obj x hxW hxW _ _ h0
      rw [map_zero] at hV
      let α' : BundleDolbeaultForm L W p 0 := α
      have hker : BundleDolbeaultForm.restrict iVW.le p 0 α' ∈ HolomorphicBundleForm L V p := by
        rw [LinearMap.mem_ker, ← BundleDolbeaultForm.restrict_delBarBundle]; exact hV
      let β : (holomorphicBundleFormSheaf L p).obj.obj (op V) :=
        (⟨BundleDolbeaultForm.restrict iVW.le p 0 α', hker⟩ : HolomorphicBundleForm L V p)
      refine ⟨TopCat.Presheaf.germ (holomorphicBundleFormSheaf L p).obj V x hxV β, ?_⟩
      change (TopCat.Presheaf.stalkFunctor _ x).map (dolbeaultSheafIncl L p).hom _ = _
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
      exact TopCat.Presheaf.germ_res_apply (bundleDolbeaultSheaf L p 0).obj iVW x hxV α
    · have hinj (W : (Opens (TopCat.of M))ᵒᵖ) :
          Function.Injective ((dolbeaultSheafIncl L p).hom.app W) := Subtype.val_injective
      have : ∀ W, Mono ((dolbeaultSheafIncl L p).hom.app W) :=
        fun W ↦ (ModuleCat.mono_iff_injective _).mpr (hinj W)
      have hmono : Mono (dolbeaultSheafIncl L p).hom := NatTrans.mono_of_mono_app _
      exact (sheafToPresheaf _ _).mono_of_mono_map hmono
  | succ q =>
    refine (quasiIsoAt_iff_exactAt (dolbeaultSheafAugmentation L p) (q + 1)
      (CochainComplex.exactAt_succ_single_obj _ _)).mpr ?_
    refine (HomologicalComplex.exactAt_iff' (dolbeaultSheafComplex L p) q (q + 1) (q + 2)
      (by simp) (by simp only [CochainComplex.next]; rfl)).mpr ?_
    refine (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr fun x ↦ ?_
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    let d1 : bundleDolbeaultSheaf L p (q + 1) ⟶ bundleDolbeaultSheaf L p (q + 2) :=
      (dolbeaultSheafComplex L p).d (q + 1) (q + 2)
    let d0 : bundleDolbeaultSheaf L p q ⟶ bundleDolbeaultSheaf L p (q + 1) :=
      (dolbeaultSheafComplex L p).d q (q + 1)
    have hd1 : d1 = dolbeaultSheafD L p (q + 1) := CochainComplex.of_d _ _ (q + 1)
    have hd0 : d0 = dolbeaultSheafD L p q := CochainComplex.of_d _ _ q
    obtain ⟨W, hxW, α, rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq (bundleDolbeaultSheaf L p (q + 1)).obj y
    have hy' : (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℂ) x).map d1.hom
        (TopCat.Presheaf.germ (bundleDolbeaultSheaf L p (q + 1)).obj W x hxW α) = 0 := hy
    rw [hd1, TopCat.Presheaf.stalkFunctor_map_germ_apply] at hy'
    have h0 : TopCat.Presheaf.germ (bundleDolbeaultSheaf L p (q + 2)).obj W x hxW
        ((dolbeaultSheafD L p (q + 1)).hom.app (op W) α) =
        TopCat.Presheaf.germ (bundleDolbeaultSheaf L p (q + 2)).obj W x hxW 0 := by rwa [map_zero]
    obtain ⟨W', hxW', iW'W, _, hW'⟩ :=
      TopCat.Presheaf.germ_eq (bundleDolbeaultSheaf L p (q + 2)).obj x hxW hxW _ _ h0
    rw [map_zero] at hW'
    let α' : BundleDolbeaultForm L W p (q + 1) := α
    have hcl : BundleDolbeaultForm.delBarBundle L W' p (q + 1)
        (BundleDolbeaultForm.restrict iW'W.le p (q + 1) α') = 0 := by
      rw [← BundleDolbeaultForm.restrict_delBarBundle]; exact hW'
    obtain ⟨V, hVW', hxV, θ, hθ⟩ := localExactness_bundleDolbeaultForm L _ hcl hxW'
    let θ' : (bundleDolbeaultSheaf L p q).obj.obj (op V) := θ
    refine ⟨TopCat.Presheaf.germ (bundleDolbeaultSheaf L p q).obj V x hxV θ', ?_⟩
    change (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℂ) x).map d0.hom
      (TopCat.Presheaf.germ (bundleDolbeaultSheaf L p q).obj V x hxV θ') = _
    rw [hd0, TopCat.Presheaf.stalkFunctor_map_germ_apply]
    change TopCat.Presheaf.germ (bundleDolbeaultSheaf L p (q + 1)).obj V x hxV
      (BundleDolbeaultForm.delBarBundle L V p q θ) = _
    rw [hθ, BundleDolbeaultForm.restrict_comp]
    exact TopCat.Presheaf.germ_res_apply (bundleDolbeaultSheaf L p (q + 1)).obj
      (homOfLE (hVW'.trans iW'W.le)) x hxV α

/-- Morphism of sheaves `𝓐^{p, q}(L₁) ⟶ 𝓐^{p, q}(L₂)` induced by a holomorphic line bundle
morphism. -/
def bundleDolbeaultSheafMap {L₁ L₂ : HolomorphicLineBundle E M}
    (φ : HolomorphicLineBundleHom L₁ L₂) (p q : ℕ) :
    bundleDolbeaultSheaf L₁ p q ⟶ bundleDolbeaultSheaf L₂ p q where
  hom :=
    { app := fun W ↦ ModuleCat.ofHom (BundleDolbeaultForm.mapHom φ W.unop p q)
      naturality := fun _ _ h ↦ by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
        exact (BundleDolbeaultForm.restrict_mapHom φ h.unop.le p q α).symm }

/-- Morphism of sheaves `Ω^p(L₁) ⟶ Ω^p(L₂)` induced by a holomorphic line bundle morphism. -/
def holomorphicBundleFormSheafMap {L₁ L₂ : HolomorphicLineBundle E M}
    (φ : HolomorphicLineBundleHom L₁ L₂) (p : ℕ) :
    holomorphicBundleFormSheaf L₁ p ⟶ holomorphicBundleFormSheaf L₂ p where
  hom :=
    { app := fun W ↦ ModuleCat.ofHom <|
        (BundleDolbeaultForm.mapHom φ W.unop p 0).restrict fun α hα ↦ by
          rw [LinearMap.mem_ker, BundleDolbeaultForm.delBarBundle_mapHom,
            LinearMap.mem_ker.mp hα, map_zero]
      naturality := fun _ _ h ↦ by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro α
        exact Subtype.ext (BundleDolbeaultForm.restrict_mapHom φ h.unop.le p 0 α.1).symm }

/-- Morphism of Dolbeault sheaf complexes `𝓐^{p, •}(L₁) ⟶ 𝓐^{p, •}(L₂)` induced by a holomorphic
line bundle morphism. -/
def dolbeaultSheafComplexMap {L₁ L₂ : HolomorphicLineBundle E M}
    (φ : HolomorphicLineBundleHom L₁ L₂) (p : ℕ) :
    dolbeaultSheafComplex L₁ p ⟶ dolbeaultSheafComplex L₂ p where
  f q := bundleDolbeaultSheafMap φ p q
  comm' q q' h := by
    obtain rfl : q + 1 = q' := h
    simp only [dolbeaultSheafComplex, CochainComplex.of_d]
    apply Sheaf.hom_ext; ext W α
    exact BundleDolbeaultForm.delBarBundle_mapHom φ W.unop p q α

/-- Naturality of the Dolbeault sheaf augmentation under holomorphic line bundle morphisms. -/
theorem dolbeaultSheafAugmentation_naturality {L₁ L₂ : HolomorphicLineBundle E M}
    (φ : HolomorphicLineBundleHom L₁ L₂) (p : ℕ) :
    dolbeaultSheafAugmentation L₁ p ≫ dolbeaultSheafComplexMap φ p =
      (CochainComplex.single₀ _).map (holomorphicBundleFormSheafMap φ p) ≫
        dolbeaultSheafAugmentation L₂ p := by
  ext : 1
  apply Sheaf.hom_ext; ext W α; rfl

section FineAcyclicity

/-- A global `C^∞(M, ℝ)`-module action on an abelian sheaf `𝒢` on `M` which vanishes on open sets
where the acting smooth function vanishes. -/
private structure FineAction (𝒢 : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M)) where
  act : ∀ (φ : M → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ → (𝒢 ⟶ 𝒢)
  act_add : ∀ {φ ψ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ), act (φ + ψ) (hφ.add hψ) = act φ hφ + act ψ hψ
  act_one : act (fun _ ↦ 1) contMDiff_const = 𝟙 𝒢
  act_zero : act (fun _ ↦ 0) contMDiff_const = 0
  act_zero_of_eq_zero : ∀ {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    {W : Opens (TopCat.of M)}, (∀ x ∈ W, φ x = 0) → (act φ hφ).hom.app (op W) = 0

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma FineAction.act_sum {𝒢 : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M)}
    (A : FineAction (E := E) (M := M) 𝒢) {ι : Type*} (s : Finset ι) {f : ι → M → ℝ}
    (hf : ∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f k)) :
    A.act (fun x ↦ ∑ k ∈ s, f k x) (ContMDiff.sum fun k _ ↦ hf k) =
      ∑ k ∈ s, A.act (f k) (hf k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact A.act_zero
  | insert a t ha ih =>
    have hfn : (fun x ↦ ∑ k ∈ insert a t, f k x) = f a + fun x ↦ ∑ k ∈ t, f k x :=
      funext fun x ↦ Finset.sum_insert ha
    have heq : A.act (fun x ↦ ∑ k ∈ insert a t, f k x) (ContMDiff.sum fun k _ ↦ hf k) =
        A.act (f a + fun x ↦ ∑ k ∈ t, f k x) ((hf a).add (ContMDiff.sum fun k _ ↦ hf k)) := by
      congr 1
    rw [heq, A.act_add (hf a) (ContMDiff.sum fun k _ ↦ hf k), Finset.sum_insert ha, ih]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma FineAction.stalkMap_eq_zero {𝒢 : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M)}
    (A : FineAction (E := E) (M := M) 𝒢) {φ : M → ℝ} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    {W : Opens (TopCat.of M)} (hW : ∀ y ∈ W, φ y = 0) {x : M} (hx : x ∈ W) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (A.act φ hφ).hom = 0 := by
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro t
  obtain ⟨U, hUW, hxU, s, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq 𝒢.obj t hx
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    A.act_zero_of_eq_zero hφ (fun y hy ↦ hW y (hUW hy))]
  simp; rfl

private lemma skyscraperSheafFunctor_map_add (y : TopCat.of M)
    [∀ U : Opens (TopCat.of M), Decidable (y ∈ U)] {A B : AddCommGrpCat.{0}} (f g : A ⟶ B) :
    (skyscraperSheafFunctor y).map (f + g) =
      (skyscraperSheafFunctor y).map f + (skyscraperSheafFunctor y).map g := by
  have : Limits.PreservesLimits (skyscraperSheafFunctor (C := AddCommGrpCat.{0}) y) :=
    (stalkSkyscraperSheafAdjunction y).rightAdjoint_preservesLimits
  have : (skyscraperSheafFunctor (C := AddCommGrpCat.{0}) y).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact Functor.map_add (F := skyscraperSheafFunctor (C := AddCommGrpCat.{0}) y)

private lemma skyscraperSheafFunctor_map_zero (y : TopCat.of M)
    [∀ U : Opens (TopCat.of M), Decidable (y ∈ U)] {A B : AddCommGrpCat.{0}} :
    (skyscraperSheafFunctor y).map (0 : A ⟶ B) = 0 := by
  have : Limits.PreservesLimits (skyscraperSheafFunctor (C := AddCommGrpCat.{0}) y) :=
    (stalkSkyscraperSheafAdjunction y).rightAdjoint_preservesLimits
  have : (skyscraperSheafFunctor (C := AddCommGrpCat.{0}) y).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact Functor.map_zero (F := skyscraperSheafFunctor (C := AddCommGrpCat.{0}) y) A B

private lemma stalkFunctor_map_add (y : TopCat.of M)
    {F G : TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of M)} (f g : F ⟶ G) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (f + g) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map f +
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map g := by
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro t
  obtain ⟨U, hyU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F t
  simp

private lemma godement_map_add {𝒢₁ 𝒢₂ : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M)}
    (f g : 𝒢₁ ⟶ 𝒢₂) :
    (TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).map (f + g) =
      (TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).map f +
        (TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).map g := by
  classical
  let F₂ (y : TopCat.of M) := (skyscraperSheafFunctor y).obj (𝒢₂.presheaf.stalk y)
  let mFG : (TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).obj 𝒢₁ ⟶ ∏ᶜ F₂ :=
    (TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).map (f + g)
  let mF : (TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).obj 𝒢₁ ⟶ ∏ᶜ F₂ :=
    (TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).map f
  let mG : (TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).obj 𝒢₁ ⟶ ∏ᶜ F₂ :=
    (TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).map g
  refine Limits.Pi.hom_ext mFG (mF + mG) fun y ↦ ?_
  rw [Preadditive.add_comp]
  exact (TauCeti.Topology.godement_map_π AddCommGrpCat.{0} (TopCat.of M) (f + g) y).trans <| by
    have hst : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (f + g).hom =
        (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map f.hom +
          (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map g.hom :=
      stalkFunctor_map_add y f.hom g.hom
    have hsky : (skyscraperSheafFunctor y).map
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (f + g).hom) =
        (skyscraperSheafFunctor y).map
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map f.hom) +
          (skyscraperSheafFunctor y).map
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map g.hom) := by
      rw [hst]
      exact skyscraperSheafFunctor_map_add y _ _
    have h1 : Pi.π (fun y ↦ (skyscraperSheafFunctor y).obj (𝒢₁.presheaf.stalk y)) y ≫
        (skyscraperSheafFunctor y).map
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (f + g).hom) =
      Pi.π (fun y ↦ (skyscraperSheafFunctor y).obj (𝒢₁.presheaf.stalk y)) y ≫
        ((skyscraperSheafFunctor y).map
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map f.hom) +
          (skyscraperSheafFunctor y).map
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map g.hom)) :=
      congrArg (Pi.π (fun y ↦ (skyscraperSheafFunctor y).obj (𝒢₁.presheaf.stalk y)) y ≫ ·) hsky
    exact h1.trans <| (Preadditive.comp_add _ _ _ _ _ _).trans <|
      congrArg₂ (· + ·)
        (TauCeti.Topology.godement_map_π AddCommGrpCat.{0} (TopCat.of M) f y).symm
        (TauCeti.Topology.godement_map_π AddCommGrpCat.{0} (TopCat.of M) g y).symm

private lemma godement_map_zero {𝒢₁ 𝒢₂ : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M)} :
    (TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).map (0 : 𝒢₁ ⟶ 𝒢₂) = 0 := by
  let z := (TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).map (0 : 𝒢₁ ⟶ 𝒢₂)
  have h : z = z + z := by
    have h0 := godement_map_add (0 : 𝒢₁ ⟶ 𝒢₂) 0
    rwa [add_zero] at h0
  calc z = z + z - z := (add_sub_cancel_right z z).symm
    _ = z - z := by rw [← h]
    _ = 0 := sub_self z

private def FineAction.godement {𝒢 : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M)}
    (A : FineAction (E := E) (M := M) 𝒢) :
    FineAction (E := E) (M := M)
      ((TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).obj 𝒢) where
  act φ hφ := (TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).map (A.act φ hφ)
  act_add hφ hψ := by rw [A.act_add hφ hψ, godement_map_add]
  act_one := by rw [A.act_one, CategoryTheory.Functor.map_id]
  act_zero := by rw [A.act_zero, godement_map_zero]
  act_zero_of_eq_zero {φ} hφ {W} hW := by
    classical
    let F_y (y : TopCat.of M) := (skyscraperSheafFunctor y).obj (𝒢.presheaf.stalk y)
    have hπ (y : TopCat.of M) :
        ((TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).map (A.act φ hφ)).hom.app
            (op W) ≫ (Pi.π F_y y).hom.app (op W) = 0 := by
      have hgm : ((TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).map
            (A.act φ hφ)).hom.app (op W) ≫ (Pi.π F_y y).hom.app (op W) =
          (Pi.π F_y y).hom.app (op W) ≫
            ((skyscraperSheafFunctor y).map
              ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (A.act φ hφ).hom)).hom.app
              (op W) :=
        NatTrans.congr_app
          (congrArg (fun f : (TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).obj 𝒢 ⟶
              F_y y ↦ f.hom)
            (TauCeti.Topology.godement_map_π AddCommGrpCat.{0} (TopCat.of M) (A.act φ hφ) y))
          (op W)
      rw [hgm]
      by_cases hy : y ∈ W
      · rw [A.stalkMap_eq_zero hφ hW hy, skyscraperSheafFunctor_map_zero]
        change (Pi.π F_y y).hom.app (op W) ≫ 0 = 0
        exact comp_zero
      · have hterm : IsTerminal ((F_y y).obj.obj (op W)) := by
          change IsTerminal (if y ∈ W then _ else _)
          simp only [hy, ↓reduceIte]
          exact Limits.terminalIsTerminal
        exact (isZero_zero AddCommGrpCat.{0}).of_iso
          ((isZero_zero AddCommGrpCat.{0}).isoIsTerminal hterm).symm |>.eq_of_tgt _ _
    let evalW : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M) ⥤ AddCommGrpCat.{0} :=
      sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op W)
    have hlim : IsLimit (evalW.mapCone (limit.cone (Discrete.functor F_y))) :=
      isLimitOfPreserves evalW (limit.isLimit _)
    refine hlim.hom_ext fun ⟨y⟩ ↦ ?_
    change ((TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).map (A.act φ hφ)).hom.app
        (op W) ≫ (Pi.π F_y y).hom.app (op W) = 0 ≫ (Pi.π F_y y).hom.app (op W)
    rw [zero_comp]
    exact hπ y

private def FineAction.cokernelGodement {𝒢 : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M)}
    (A : FineAction (E := E) (M := M) 𝒢) :
    FineAction (E := E) (M := M)
      (cokernel ((TauCeti.Topology.toGodement AddCommGrpCat.{0} (TopCat.of M)).app 𝒢)) where
  act φ hφ := cokernel.desc _
      ((TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).map (A.act φ hφ) ≫
        cokernel.π _) <| by
    rw [← Category.assoc,
      ← (TauCeti.Topology.toGodement AddCommGrpCat.{0} (TopCat.of M)).naturality,
      Category.assoc, cokernel.condition, comp_zero]
  act_add hφ hψ := by
    apply (cancel_epi (cokernel.π _)).mp
    rw [Preadditive.comp_add, cokernel.π_desc, cokernel.π_desc, cokernel.π_desc,
      A.act_add hφ hψ, godement_map_add, Preadditive.add_comp]
  act_one := by
    apply (cancel_epi (cokernel.π _)).mp
    rw [cokernel.π_desc, A.act_one, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  act_zero := by
    apply (cancel_epi (cokernel.π _)).mp
    rw [cokernel.π_desc, A.act_zero, godement_map_zero, zero_comp, comp_zero]
  act_zero_of_eq_zero {φ} hφ {W} hW := by
    classical
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro s
    let ιG := (TauCeti.Topology.toGodement AddCommGrpCat.{0} (TopCat.of M)).app 𝒢
    let 𝒬 := cokernel ιG
    have hcond : ιG ≫
        (TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).map (A.act φ hφ) ≫
          cokernel.π ιG = 0 := by
      rw [← Category.assoc,
        ← (TauCeti.Topology.toGodement AddCommGrpCat.{0} (TopCat.of M)).naturality,
        Category.assoc, cokernel.condition, comp_zero]
    refine TopCat.Presheaf.section_ext 𝒬 _ _ _ fun x hx ↦ ?_
    change TopCat.Presheaf.germ 𝒬.obj W x hx _ = TopCat.Presheaf.germ 𝒬.obj W x hx 0
    rw [map_zero, ← TopCat.Presheaf.stalkFunctor_map_germ_apply]
    have hst : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
        (cokernel.desc ιG
          ((TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).map (A.act φ hφ) ≫
            cokernel.π ιG) hcond).hom = 0 := by
      have : (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of M) ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).IsLeftAdjoint :=
        (stalkSkyscraperSheafAdjunction (C := AddCommGrpCat.{0}) x).isLeftAdjoint
      have : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (cokernel.π ιG).hom) :=
        Functor.map_epi (TopCat.Sheaf.forget AddCommGrpCat.{0} (TopCat.of M) ⋙
          TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x) (cokernel.π ιG)
      apply (cancel_epi
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map (cokernel.π ιG).hom)).mp
      rw [← Functor.map_comp]
      change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
          (cokernel.π ιG ≫ cokernel.desc ιG _ hcond).hom = _
      rw [cokernel.π_desc]
      change (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
          ((A.godement.act φ hφ).hom ≫ (cokernel.π ιG).hom) = _
      rw [Functor.map_comp, A.godement.stalkMap_eq_zero hφ hW hx, zero_comp, comp_zero]
    rw [hst]; rfl

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma FineAction.cokernelGodement_π_act
    {𝒢 : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M)}
    (A : FineAction (E := E) (M := M) 𝒢) {φ : M → ℝ}
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) :
    cokernel.π ((TauCeti.Topology.toGodement AddCommGrpCat.{0} (TopCat.of M)).app 𝒢) ≫
      A.cokernelGodement.act φ hφ =
    A.godement.act φ hφ ≫
      cokernel.π ((TauCeti.Topology.toGodement AddCommGrpCat.{0} (TopCat.of M)).app 𝒢) :=
  cokernel.π_desc _ _ _

private lemma surjective_app_top_cokernelGodement [FiniteDimensional ℂ E] [CompactSpace M]
    [T2Space M] {𝒢 : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M)}
    (A : FineAction (E := E) (M := M) 𝒢) :
    Function.Surjective
      ((cokernel.π ((TauCeti.Topology.toGodement AddCommGrpCat.{0} (TopCat.of M)).app 𝒢)).hom.app
        (op ⊤)) := by
  classical
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  let ιG := (TauCeti.Topology.toGodement AddCommGrpCat.{0} (TopCat.of M)).app 𝒢
  let ℐ := (TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).obj 𝒢
  let 𝒬 := cokernel ιG
  let π : ℐ ⟶ 𝒬 := cokernel.π ιG
  intro s
  have hcov (x : M) : ∃ (U : Opens (TopCat.of M)) (_ : x ∈ U) (t : ℐ.obj.obj (op U)),
      π.hom.app (op U) t = 𝒬.obj.map (homOfLE le_top).op s := by
    obtain ⟨U, -, hxU, hUtop, t, ht⟩ := TopCat.Sheaf.exists_mem_lift_of_epi (B := Set.univ)
      (fun _ _ V _ y hy ↦ ⟨V, trivial, hy, le_rfl⟩) π (Set.mem_univ (⊤ : Opens (TopCat.of M))) s
      x trivial
    exact ⟨U, hxU, t, ht⟩
  choose Ux hxUx tx htx using hcov
  obtain ⟨K, hK⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ (Ux x : Set M))
    (fun x ↦ (Ux x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxUx x⟩)
  let U : K → Opens (TopCat.of M) := fun k ↦ Ux k.1
  have hUcov : Set.univ ⊆ ⋃ k : K, (U k : Set M) := fun x hx ↦ by
    obtain ⟨y, hyK, hxy⟩ := Set.mem_iUnion₂.mp (hK hx)
    exact Set.mem_iUnion.mpr ⟨⟨y, hyK⟩, hxy⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ
    (fun k : K ↦ (U k : Set M)) (fun k ↦ (U k).isOpen) hUcov
  have hglue (k : K) : ∃ u : ℐ.obj.obj (op ⊤),
      π.hom.app (op ⊤) u = (A.cokernelGodement.act (ρ k) (ρ k).contMDiff).hom.app (op ⊤) s := by
    let V : Opens (TopCat.of M) := ⟨(tsupport (ρ k))ᶜ, (isClosed_tsupport (ρ k)).isOpen_compl⟩
    let B : Bool → Opens (TopCat.of M) := fun b ↦ cond b (U k) V
    have hsup : iSup B = ⊤ := eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr <| by
      by_cases hx : x ∈ tsupport (ρ k)
      · exact ⟨true, by dsimp only [B, cond]; exact hρ k hx⟩
      · exact ⟨false, by dsimp only [B, cond]; exact hx⟩
    have hρV : ∀ x ∈ V, ρ k x = 0 := fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx
    have hρUV : ∀ x ∈ U k ⊓ V, ρ k x = 0 := fun x hx ↦ hρV x hx.2
    let sf : ∀ b : Bool, (ℐ.obj ⋙ forget AddCommGrpCat.{0}).obj (op (B b)) := fun b ↦ match b with
      | true => (A.godement.act (ρ k) (ρ k).contMDiff).hom.app (op (U k)) (tx k.1)
      | false => (0 : ℐ.obj.obj (op V))
    have hcompat : TopCat.Presheaf.IsCompatible (ℐ.obj ⋙ forget AddCommGrpCat.{0}) B sf := by
      intro b₁ b₂
      cases b₁ <;> cases b₂
      · exact congrArg (fun f ↦ ℐ.obj.map f (sf false)) (Subsingleton.elim _ _)
      · change ℐ.obj.map (homOfLE (inf_le_left : V ⊓ U k ≤ V)).op 0 =
          ℐ.obj.map (homOfLE (inf_le_right : V ⊓ U k ≤ U k)).op
            ((A.godement.act (ρ k) (ρ k).contMDiff).hom.app (op (U k)) (tx k.1))
        rw [map_zero, ← ConcreteCategory.comp_apply, ← NatTrans.naturality,
          ConcreteCategory.comp_apply,
          A.godement.act_zero_of_eq_zero (ρ k).contMDiff (W := V ⊓ U k) (fun x hx ↦ hρV x hx.1)]
        rfl
      · change ℐ.obj.map (homOfLE (inf_le_left : U k ⊓ V ≤ U k)).op
            ((A.godement.act (ρ k) (ρ k).contMDiff).hom.app (op (U k)) (tx k.1)) =
          ℐ.obj.map (homOfLE (inf_le_right : U k ⊓ V ≤ V)).op 0
        rw [map_zero, ← ConcreteCategory.comp_apply, ← NatTrans.naturality,
          ConcreteCategory.comp_apply,
          A.godement.act_zero_of_eq_zero (ρ k).contMDiff (W := U k ⊓ V) hρUV]
        rfl
      · exact congrArg (fun f ↦ ℐ.obj.map f (sf true)) (Subsingleton.elim _ _)
    have hsh := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mp
      (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget AddCommGrpCat.{0}) ℐ.property) B sf hcompat
    obtain ⟨u0, hu0, -⟩ := hsh
    let u : ℐ.obj.obj (op ⊤) := ℐ.obj.map (eqToHom hsup.symm).op u0
    refine ⟨u, ?_⟩
    refine TopCat.Presheaf.section_ext 𝒬 _ _ _ fun x _ ↦ ?_
    change TopCat.Presheaf.germ 𝒬.obj ⊤ x trivial _ = TopCat.Presheaf.germ 𝒬.obj ⊤ x trivial _
    by_cases hx : x ∈ U k
    · rw [← TopCat.Presheaf.germ_res_apply 𝒬.obj (homOfLE (le_top : U k ≤ ⊤)) x hx,
        ← TopCat.Presheaf.germ_res_apply 𝒬.obj (homOfLE (le_top : U k ≤ ⊤)) x hx]
      refine congrArg (TopCat.Presheaf.germ 𝒬.obj (U k) x hx) ?_
      rw [← ConcreteCategory.comp_apply, ← π.hom.naturality, ConcreteCategory.comp_apply,
        show ℐ.obj.map (homOfLE (le_top : U k ≤ ⊤)).op u = sf true by
          dsimp only [u]
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          exact (congrArg (fun f ↦ ℐ.obj.map f u0) (Subsingleton.elim _ _)).trans (hu0 true)]
      dsimp only [sf]
      have hcomm : (A.godement.act (ρ k) (ρ k).contMDiff).hom.app (op (U k)) ≫
          π.hom.app (op (U k)) =
          π.hom.app (op (U k)) ≫
            (A.cokernelGodement.act (ρ k) (ρ k).contMDiff).hom.app (op (U k)) :=
        (NatTrans.congr_app
          (congrArg (fun f : ℐ ⟶ 𝒬 ↦ f.hom) (A.cokernelGodement_π_act (ρ k).contMDiff))
          (op (U k))).symm
      calc π.hom.app (op (U k))
            ((A.godement.act (ρ k) (ρ k).contMDiff).hom.app (op (U k)) (tx k.1))
          = ((A.godement.act (ρ k) (ρ k).contMDiff).hom.app (op (U k)) ≫
              π.hom.app (op (U k))) (tx k.1) := rfl
        _ = (π.hom.app (op (U k)) ≫
              (A.cokernelGodement.act (ρ k) (ρ k).contMDiff).hom.app (op (U k))) (tx k.1) := by
            rw [hcomm]
        _ = (A.cokernelGodement.act (ρ k) (ρ k).contMDiff).hom.app (op (U k))
              (𝒬.obj.map (homOfLE (le_top : U k ≤ ⊤)).op s) := by
            rw [ConcreteCategory.comp_apply, htx k.1]
        _ = (𝒬.obj.map (homOfLE (le_top : U k ≤ ⊤)).op ≫
              (A.cokernelGodement.act (ρ k) (ρ k).contMDiff).hom.app (op (U k))) s := rfl
        _ = ((A.cokernelGodement.act (ρ k) (ρ k).contMDiff).hom.app (op ⊤) ≫
              𝒬.obj.map (homOfLE (le_top : U k ≤ ⊤)).op) s :=
            ConcreteCategory.congr_hom
              ((A.cokernelGodement.act (ρ k) (ρ k).contMDiff).hom.naturality
                (homOfLE (le_top : U k ≤ ⊤)).op) s
        _ = 𝒬.obj.map (homOfLE (le_top : U k ≤ ⊤)).op
              ((A.cokernelGodement.act (ρ k) (ρ k).contMDiff).hom.app (op ⊤) s) := rfl
    · have hxV : x ∈ V := fun h ↦ hx (hρ k h)
      rw [← TopCat.Presheaf.germ_res_apply 𝒬.obj (homOfLE (le_top : V ≤ ⊤)) x hxV,
        ← TopCat.Presheaf.germ_res_apply 𝒬.obj (homOfLE (le_top : V ≤ ⊤)) x hxV]
      refine congrArg (TopCat.Presheaf.germ 𝒬.obj V x hxV) ?_
      rw [← ConcreteCategory.comp_apply, ← π.hom.naturality, ConcreteCategory.comp_apply,
        show ℐ.obj.map (homOfLE (le_top : V ≤ ⊤)).op u = sf false by
          dsimp only [u]
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          exact (congrArg (fun f ↦ ℐ.obj.map f u0) (Subsingleton.elim _ _)).trans (hu0 false),
        map_zero]
      calc (0 : 𝒬.obj.obj (op V))
          = (A.cokernelGodement.act (ρ k) (ρ k).contMDiff).hom.app (op V)
              (𝒬.obj.map (homOfLE (le_top : V ≤ ⊤)).op s) := by
            rw [A.cokernelGodement.act_zero_of_eq_zero (ρ k).contMDiff hρV]; rfl
        _ = (𝒬.obj.map (homOfLE (le_top : V ≤ ⊤)).op ≫
              (A.cokernelGodement.act (ρ k) (ρ k).contMDiff).hom.app (op V)) s := rfl
        _ = ((A.cokernelGodement.act (ρ k) (ρ k).contMDiff).hom.app (op ⊤) ≫
              𝒬.obj.map (homOfLE (le_top : V ≤ ⊤)).op) s :=
            ConcreteCategory.congr_hom
              ((A.cokernelGodement.act (ρ k) (ρ k).contMDiff).hom.naturality
                (homOfLE (le_top : V ≤ ⊤)).op) s
        _ = 𝒬.obj.map (homOfLE (le_top : V ≤ ⊤)).op
              ((A.cokernelGodement.act (ρ k) (ρ k).contMDiff).hom.app (op ⊤) s) := rfl
  choose u hu using hglue
  refine ⟨∑ k : K, u k, ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun k _ ↦ hu k]
  have hsum_act := A.cokernelGodement.act_sum Finset.univ (f := fun k : K ↦ (ρ k : M → ℝ))
    (fun k ↦ (ρ k).contMDiff)
  have hsum_one : (fun x : M ↦ ∑ k : K, ρ k x) = fun _ ↦ 1 := funext fun x ↦ by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (Set.mem_univ x)
  have hact1 : ∑ k : K, A.cokernelGodement.act (ρ k) (ρ k).contMDiff = 𝟙 𝒬 := by
    rw [← hsum_act]
    refine Eq.trans ?_ A.cokernelGodement.act_one
    congr 1
  have happ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun f : 𝒬 ⟶ 𝒬 ↦ f.hom) hact1) (op ⊤)) s
  have hsum_app (T : Finset K) :
      ((∑ k ∈ T, A.cokernelGodement.act (ρ k) (ρ k).contMDiff).hom.app (op ⊤)) s =
        ∑ k ∈ T, (A.cokernelGodement.act (ρ k) (ρ k).contMDiff).hom.app (op ⊤) s := by
    induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rfl
    | insert a t ha ih =>
      have hadd (u v : 𝒬 ⟶ 𝒬) :
          (u + v).hom.app (op ⊤) s = u.hom.app (op ⊤) s + v.hom.app (op ⊤) s := rfl
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  rw [← hsum_app Finset.univ, happ]; rfl

private theorem subsingleton_H'_succ_of_fineAction [FiniteDimensional ℂ E] [CompactSpace M]
    [T2Space M] {𝒢 : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M)}
    (A : FineAction (E := E) (M := M) 𝒢) (n : ℕ) : Subsingleton (𝒢.H' (n + 1) ⊤) := by
  induction n generalizing 𝒢 with
  | zero =>
    let ιG := (TauCeti.Topology.toGodement AddCommGrpCat.{0} (TopCat.of M)).app 𝒢
    have hmono : Mono ιG :=
      TauCeti.Topology.mono_toGodement_app (C := AddCommGrpCat.{0}) (X := TopCat.of M) 𝒢
    have : TopCat.Presheaf.IsFlasque
        ((TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).obj 𝒢).obj :=
      TauCeti.Topology.isFlasque_godement_obj (C := AddCommGrpCat.{0}) (X := TopCat.of M) 𝒢
    let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M)) :=
      ShortComplex.mk ιG (cokernel.π ιG) (cokernel.condition ιG)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ιG)) hmono inferInstance
    exact CategoryTheory.Sheaf.H'.subsingleton_X₁_one hS ⊤
      (show Function.Surjective (S.g.hom.app (op ⊤)) from surjective_app_top_cokernelGodement A)
      (TauCeti.Topology.subsingleton_H'_succ_of_isFlasque
        ((TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).obj 𝒢) 0 ⊤)
  | succ n ih =>
    let ιG := (TauCeti.Topology.toGodement AddCommGrpCat.{0} (TopCat.of M)).app 𝒢
    have hmono : Mono ιG :=
      TauCeti.Topology.mono_toGodement_app (C := AddCommGrpCat.{0}) (X := TopCat.of M) 𝒢
    have : TopCat.Presheaf.IsFlasque
        ((TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).obj 𝒢).obj :=
      TauCeti.Topology.isFlasque_godement_obj (C := AddCommGrpCat.{0}) (X := TopCat.of M) 𝒢
    let S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of M)) :=
      ShortComplex.mk ιG (cokernel.π ιG) (cokernel.condition ιG)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel ιG)) hmono inferInstance
    exact CategoryTheory.Sheaf.H'.subsingleton_X₁ hS ⊤ (n + 1)
      (ih A.cokernelGodement)
      (TauCeti.Topology.subsingleton_H'_succ_of_isFlasque
        ((TauCeti.Topology.godement AddCommGrpCat.{0} (TopCat.of M)).obj 𝒢) (n + 1) ⊤)

private def bundleDolbeaultSmulAddHom (L : HolomorphicLineBundle E M) (W : Opens M) (p q : ℕ)
    (φ : M → ℝ) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) :
    BundleDolbeaultForm L W p q →+ BundleDolbeaultForm L W p q where
  toFun α :=
    ⟨fun i ↦ smulSmoothTypeForm (fun y : (W ⊓ L.cover i : Opens M) ↦ (φ y.1 : ℂ))
        ((Complex.ofRealCLM.contDiff.contMDiff.comp hφ).comp contMDiff_subtype_val)
        (α.localForm i),
      fun i j x hx hi hj v ↦ by
        let xi : (W ⊓ L.cover i : Opens M) := ⟨x, hx, hi⟩
        let xj : (W ⊓ L.cover j : Opens M) := ⟨x, hx, hj⟩
        have h1 := smulSmoothTypeForm_apply
          (g := fun y : (W ⊓ L.cover i : Opens M) ↦ (φ y.1 : ℂ))
          ((Complex.ofRealCLM.contDiff.contMDiff.comp hφ).comp contMDiff_subtype_val)
          (α.localForm i) xi v
        have h2 := smulSmoothTypeForm_apply
          (g := fun y : (W ⊓ L.cover j : Opens M) ↦ (φ y.1 : ℂ))
          ((Complex.ofRealCLM.contDiff.contMDiff.comp hφ).comp contMDiff_subtype_val)
          (α.localForm j) xj v
        rw [h1, h2, α.compat i j x hx hi hj v]
        ring⟩
  map_zero' := by
    ext i x v
    let g : (W ⊓ L.cover i : Opens M) → ℂ := fun y ↦ (φ y.1 : ℂ)
    let hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g :=
      (Complex.ofRealCLM.contDiff.contMDiff.comp hφ).comp contMDiff_subtype_val
    have h1 := smulSmoothTypeForm_apply g hg ((0 : BundleDolbeaultForm L W p q).localForm i) x v
    change ((smulSmoothTypeForm g hg ((0 : BundleDolbeaultForm L W p q).localForm i)).1.1 x) v = 0
    rw [h1]; exact mul_zero _
  map_add' α β := by
    ext i x v
    let g : (W ⊓ L.cover i : Opens M) → ℂ := fun y ↦ (φ y.1 : ℂ)
    let hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g :=
      (Complex.ofRealCLM.contDiff.contMDiff.comp hφ).comp contMDiff_subtype_val
    have h1 := smulSmoothTypeForm_apply g hg ((α + β).localForm i) x v
    have h2 := smulSmoothTypeForm_apply g hg (α.localForm i) x v
    have h3 := smulSmoothTypeForm_apply g hg (β.localForm i) x v
    change ((smulSmoothTypeForm g hg ((α + β).localForm i)).1.1 x) v =
      ((smulSmoothTypeForm g hg (α.localForm i)).1.1 x) v +
        ((smulSmoothTypeForm g hg (β.localForm i)).1.1 x) v
    rw [h1, h2, h3]
    change (φ x.1 : ℂ) * ((α.localForm i).1.1 x v + (β.localForm i).1.1 x v) = _
    ring

private lemma bundleDolbeaultSmulAddHom_apply (L : HolomorphicLineBundle E M) (W : Opens M)
    (p q : ℕ) (φ : M → ℝ) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (α : BundleDolbeaultForm L W p q) (i : L.ι) (x : (W ⊓ L.cover i : Opens M))
    (v : Fin (p + q) → E) :
    ((bundleDolbeaultSmulAddHom L W p q φ hφ α).localForm i).1.1 x v =
      (φ x.1 : ℂ) * (α.localForm i).1.1 x v :=
  smulSmoothTypeForm_apply (g := fun y : (W ⊓ L.cover i : Opens M) ↦ (φ y.1 : ℂ))
    ((Complex.ofRealCLM.contDiff.contMDiff.comp hφ).comp contMDiff_subtype_val)
    (α.localForm i) x v

private def bundleDolbeaultFineAction (L : HolomorphicLineBundle E M) (p q : ℕ) :
    FineAction (E := E) (M := M)
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj (bundleDolbeaultSheaf L p q)) where
  act φ hφ :=
    { hom :=
        { app := fun W ↦ AddCommGrpCat.ofHom (bundleDolbeaultSmulAddHom L W.unop p q φ hφ)
          naturality := fun U V h ↦ by
            apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro α
            change BundleDolbeaultForm L U.unop p q at α
            apply BundleDolbeaultForm.ext; intro i x v
            change ((bundleDolbeaultSmulAddHom L V.unop p q φ hφ
                (BundleDolbeaultForm.restrict h.unop.le p q α)).localForm i).1.1 x v =
              ((BundleDolbeaultForm.restrict h.unop.le p q
                (bundleDolbeaultSmulAddHom L U.unop p q φ hφ α)).localForm i).1.1 x v
            rw [bundleDolbeaultSmulAddHom_apply, BundleDolbeaultForm.restrict_apply,
              BundleDolbeaultForm.restrict_apply, bundleDolbeaultSmulAddHom_apply] } }
  act_add {φ ψ} hφ hψ := by
    apply Sheaf.hom_ext; ext W α
    change BundleDolbeaultForm L W.unop p q at α
    apply BundleDolbeaultForm.ext; intro i x v
    change ((bundleDolbeaultSmulAddHom L W.unop p q (φ + ψ) (hφ.add hψ) α).localForm i).1.1 x v =
      ((bundleDolbeaultSmulAddHom L W.unop p q φ hφ α).localForm i).1.1 x v +
        ((bundleDolbeaultSmulAddHom L W.unop p q ψ hψ α).localForm i).1.1 x v
    rw [bundleDolbeaultSmulAddHom_apply, bundleDolbeaultSmulAddHom_apply,
      bundleDolbeaultSmulAddHom_apply]
    simp only [Pi.add_apply, Complex.ofReal_add, add_mul]
  act_one := by
    apply Sheaf.hom_ext; ext W α
    change BundleDolbeaultForm L W.unop p q at α
    apply BundleDolbeaultForm.ext; intro i x v
    change ((bundleDolbeaultSmulAddHom L W.unop p q (fun _ ↦ 1) contMDiff_const α).localForm
        i).1.1 x v = (α.localForm i).1.1 x v
    rw [bundleDolbeaultSmulAddHom_apply]; simp
  act_zero := by
    apply Sheaf.hom_ext; ext W α
    change BundleDolbeaultForm L W.unop p q at α
    apply BundleDolbeaultForm.ext; intro i x v
    change ((bundleDolbeaultSmulAddHom L W.unop p q (fun _ ↦ 0) contMDiff_const α).localForm
        i).1.1 x v = 0
    rw [bundleDolbeaultSmulAddHom_apply]; simp
  act_zero_of_eq_zero {φ} hφ {W} hW := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro α
    change BundleDolbeaultForm L W p q at α
    apply BundleDolbeaultForm.ext; intro i x v
    change ((bundleDolbeaultSmulAddHom L W p q φ hφ α).localForm i).1.1 x v = 0
    rw [bundleDolbeaultSmulAddHom_apply, hW x.1 x.2.1]; simp

/-- **Soft-sheaf acyclicity of `𝓐^{p, q}(L)`.** On a compact Hausdorff finite-dimensional complex
manifold `M`, the sheaf of smooth `L`-valued `(p, q)`-forms has vanishing higher cohomology
`H^{n+1}(M, 𝓐^{p, q}(L)) = 0` for all `n`. -/
theorem subsingleton_H'_bundleDolbeaultSheaf_succ [FiniteDimensional ℂ E] [CompactSpace M]
    [T2Space M] (L : HolomorphicLineBundle E M) (p q n : ℕ) :
    Subsingleton (((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
        (bundleDolbeaultSheaf L p q)).H' (n + 1) ⊤) :=
  subsingleton_H'_succ_of_fineAction (bundleDolbeaultFineAction L p q) n

end FineAcyclicity

end DolbeaultSheaves

end AlgebraicGeometry.Kollar

end

end

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Topology Opposite TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TauCeti.ComplexManifold ComplexConjugate

namespace AlgebraicGeometry.Kollar

/-! ### 2. Dolbeault isomorphism for holomorphic line bundles -/

section DolbeaultIsomorphism

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Identification of the global sections of the Dolbeault sheaf complex `Γ(𝓐^{p, •}(L))` with
the global Dolbeault complex `dolbeaultBundleComplex L p`. -/
def globalSectionsDolbeaultSheafComplexIso (L : HolomorphicLineBundle E M) (p : ℕ) :
    ((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).mapHomologicalComplex
      _).obj (dolbeaultSheafComplex L p) ≅ dolbeaultBundleComplex L p :=
  let e := Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology (TopCat.of M))
    (ModuleCat.{0} ℂ) isTerminalTop ≪≫
    sheafSectionsNatIsoEvaluation (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)
  HomologicalComplex.Hom.isoOfComponents
    (fun q ↦ e.app (bundleDolbeaultSheaf L p q))
    (fun q q' h ↦ by
      obtain rfl : q + 1 = q' := h
      rw [Functor.mapHomologicalComplex_obj_d, dolbeaultBundleComplex_d_succ]
      change e.hom.app (bundleDolbeaultSheaf L p q) ≫
          ModuleCat.ofHom (BundleDolbeaultForm.delBarBundle L ⊤ p q) =
        (Sheaf.Γ _ _).map ((dolbeaultSheafComplex L p).d q (q + 1)) ≫
          e.hom.app (bundleDolbeaultSheaf L p (q + 1))
      have hd : (dolbeaultSheafComplex L p).d q (q + 1) = dolbeaultSheafD L p q := by
        simp only [dolbeaultSheafComplex, CochainComplex.of_d]
      rw [hd]
      exact (e.hom.naturality (dolbeaultSheafD L p q)).symm)

private lemma globalSectionsDolbeaultSheafComplexIso_naturality
    {L₁ L₂ : HolomorphicLineBundle E M} (φ : HolomorphicLineBundleHom L₁ L₂) (p : ℕ) :
    ((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).mapHomologicalComplex
      _).map (dolbeaultSheafComplexMap φ p) ≫ (globalSectionsDolbeaultSheafComplexIso L₂ p).hom =
      (globalSectionsDolbeaultSheafComplexIso L₁ p).hom ≫ dolbeaultBundleComplexMap φ p := by
  let e := Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology (TopCat.of M))
    (ModuleCat.{0} ℂ) isTerminalTop ≪≫
    sheafSectionsNatIsoEvaluation (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)
  ext q : 1
  change (Sheaf.Γ _ _).map (bundleDolbeaultSheafMap φ p q) ≫
      e.hom.app (bundleDolbeaultSheaf L₂ p q) =
    e.hom.app (bundleDolbeaultSheaf L₁ p q) ≫
      ModuleCat.ofHom (BundleDolbeaultForm.mapHom φ ⊤ p q)
  exact e.hom.naturality (bundleDolbeaultSheafMap φ p q)

private def isGlobalAcyclic :
    ObjectProperty (Sheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)) :=
  fun ℱ ↦ ∀ n : ℕ, Subsingleton (CategoryTheory.Sheaf.H'.{0}
    ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj ℱ) (n + 1) ⊤)

private instance :
    (isGlobalAcyclic (M := M)).IsClosedUnderIsomorphisms where
  of_iso e h n :=
    have : Subsingleton (CategoryTheory.Sheaf.H'.{0}
        ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
          (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj _) (n + 1) ⊤) := h n
    ((CategoryTheory.Sheaf.cohomologyPresheafFunctor.{0}
      (Opens.grothendieckTopology (TopCat.of M)) (n + 1)).mapIso
        ((sheafCompose _ (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).mapIso e)).app (op ⊤)
      |>.addCommGroupIsoToAddEquiv.symm.injective.subsingleton

private lemma isGlobalAcyclic_of_injective
    (ℱ : Sheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)) (hI : Injective ℱ) :
    (isGlobalAcyclic (M := M)) ℱ := fun n ↦ by
  have : Injective ℱ := hI
  have hflM : TopCat.Presheaf.IsFlasque ℱ.obj :=
    CategoryTheory.Sheaf.isFlasque_of_injective_moduleCat ℱ
  have : TopCat.Presheaf.IsFlasque ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj ℱ).obj :=
    ⟨fun i ↦ (AddCommGrpCat.epi_iff_surjective _).mpr
      ((ModuleCat.epi_iff_surjective _).mp (hflM.epi i))⟩
  exact TauCeti.Topology.subsingleton_H'_succ_of_isFlasque
    ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj ℱ) n ⊤

private lemma isGlobalAcyclic_X₃
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)))
    (hS : S.ShortExact) (h₁ : (isGlobalAcyclic (M := M)) S.X₁)
    (h₂ : (isGlobalAcyclic (M := M)) S.X₂) :
    (isGlobalAcyclic (M := M)) S.X₃ := fun n ↦
  CategoryTheory.Sheaf.H'.subsingleton_X₃
    (CategoryTheory.Sheaf.shortExact_map_sheafCompose_forget₂_moduleCat hS) ⊤ (n + 1) (h₂ n)
    (h₁ (n + 1))

private lemma shortExact_map_Γ_of_isGlobalAcyclic
    [(Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).Additive]
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)))
    (hS : S.ShortExact) (h₁ : (isGlobalAcyclic (M := M)) S.X₁)
    (_ : (isGlobalAcyclic (M := M)) S.X₂) :
    (S.map (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ))).ShortExact := by
  have hsurj : Function.Surjective (S.g.hom.app (op ⊤)) :=
    CategoryTheory.Sheaf.H'.g_hom_app_surjective
      (CategoryTheory.Sheaf.shortExact_map_sheafCompose_forget₂_moduleCat hS) ⊤ (h₁ 0)
  have hepi_sec : Epi (((sheafSections (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat.{0} ℂ)).obj (op ⊤)).map S.g) := (ModuleCat.epi_iff_surjective _).mpr hsurj
  have hepi_Γ : Epi ((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).map
      S.g) := by
    let e := Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology (TopCat.of M))
      (ModuleCat.{0} ℂ) isTerminalTop
    have hcomp : Epi ((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).map
        S.g ≫ e.hom.app S.X₃) := by
      rw [e.hom.naturality S.g]; exact epi_comp _ _
    have hfac : ((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).map S.g ≫
        e.hom.app S.X₃) ≫ e.inv.app S.X₃ =
        (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).map S.g := by
      rw [Category.assoc, e.hom_inv_id_app, Category.comp_id]
    exact hfac ▸ epi_comp _ _
  have := hS.mono_f
  exact ShortComplex.ShortExact.mk'
    (hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance)
    (Functor.map_mono _ S.f) hepi_Γ

variable [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M]

/-- **Dolbeault isomorphism for holomorphic line bundles (derived global sections).** On a compact
Hausdorff finite-dimensional complex manifold `M`, the derived sheaf cohomology
`R^q Γ(M, Ω^p(L))` is canonically isomorphic as a `ℂ`-vector space to the Dolbeault cohomology
`H^{p, q}(M, L)`. -/
def dolbeaultCohomologyIsoRightDerivedΓ
    [(Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).Additive]
    (L : HolomorphicLineBundle E M) (p q : ℕ) :
    ((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).rightDerived q).obj
        (holomorphicBundleFormSheaf L p) ≅
      (dolbeaultBundleComplex L p).homology q :=
  Functor.rightDerivedObjIsoOfResolution
      (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ))
      (isGlobalAcyclic (M := M)) (isGlobalAcyclic_of_injective (M := M))
      (isGlobalAcyclic_X₃ (M := M)) (shortExact_map_Γ_of_isGlobalAcyclic (M := M))
      (dolbeaultSheafAugmentation L p)
      (fun j ↦ subsingleton_H'_bundleDolbeaultSheaf_succ L p j) q ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).mapIso
      (globalSectionsDolbeaultSheafComplexIso L p)

/-- **Naturality of the Dolbeault isomorphism** under every holomorphic line bundle morphism
`φ : L₁ → L₂`. -/
theorem dolbeaultCohomologyIsoRightDerivedΓ_naturality
    [(Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).Additive]
    {L₁ L₂ : HolomorphicLineBundle E M} (φ : HolomorphicLineBundleHom L₁ L₂) (p q : ℕ) :
    ((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).rightDerived q).map
        (holomorphicBundleFormSheafMap φ p) ≫ (dolbeaultCohomologyIsoRightDerivedΓ L₂ p q).hom =
      (dolbeaultCohomologyIsoRightDerivedΓ L₁ p q).hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map
          (dolbeaultBundleComplexMap φ p) := by
  have h₁ : ∀ j, (isGlobalAcyclic (M := M)) ((dolbeaultSheafComplex L₁ p).X j) :=
    fun j ↦ subsingleton_H'_bundleDolbeaultSheaf_succ L₁ p j
  have h₂ : ∀ j, (isGlobalAcyclic (M := M)) ((dolbeaultSheafComplex L₂ p).X j) :=
    fun j ↦ subsingleton_H'_bundleDolbeaultSheaf_succ L₂ p j
  let e₁ := Functor.rightDerivedObjIsoOfResolution
      (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ))
      (isGlobalAcyclic (M := M)) (isGlobalAcyclic_of_injective (M := M))
      (isGlobalAcyclic_X₃ (M := M)) (shortExact_map_Γ_of_isGlobalAcyclic (M := M))
      (dolbeaultSheafAugmentation L₁ p) h₁ q
  let e₂ := Functor.rightDerivedObjIsoOfResolution
      (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ))
      (isGlobalAcyclic (M := M)) (isGlobalAcyclic_of_injective (M := M))
      (isGlobalAcyclic_X₃ (M := M)) (shortExact_map_Γ_of_isGlobalAcyclic (M := M))
      (dolbeaultSheafAugmentation L₂ p) h₂ q
  change _ ≫ (e₂.hom ≫ (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map
      (globalSectionsDolbeaultSheafComplexIso L₂ p).hom) =
    (e₁.hom ≫ (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map
      (globalSectionsDolbeaultSheafComplexIso L₁ p).hom) ≫ _
  rw [← Category.assoc, Functor.rightDerivedObjIsoOfResolution_hom_naturality
      (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ))
      (isGlobalAcyclic (M := M)) (isGlobalAcyclic_of_injective (M := M))
      (isGlobalAcyclic_X₃ (M := M)) (shortExact_map_Γ_of_isGlobalAcyclic (M := M))
      (dolbeaultSheafAugmentation L₁ p) h₁
      (dolbeaultSheafAugmentation L₂ p) h₂
      (holomorphicBundleFormSheafMap φ p) (dolbeaultSheafComplexMap φ p)
      (dolbeaultSheafAugmentation_naturality φ p) q, Category.assoc, Category.assoc]
  refine congrArg (e₁.hom ≫ ·) ?_
  change (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map _ ≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map _ = _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (globalSectionsDolbeaultSheafComplexIso_naturality φ p)

/-- **Naturality of the Dolbeault isomorphism under multiplication by a global holomorphic
section** `s ∈ H⁰(M, L₂)`: the induced map `R^q Γ(M, Ω^p(L₁)) ⟶ R^q Γ(M, Ω^p(L₁ ⊗ L₂))`
corresponds to multiplication by `s` on Dolbeault cohomology. -/
theorem dolbeaultCohomologyIsoRightDerivedΓ_mulSectionHom
    [(Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).Additive]
    (L₁ L₂ : HolomorphicLineBundle E M) (s : HolomorphicSection L₂) (p q : ℕ) :
    ((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).rightDerived q).map
        (holomorphicBundleFormSheafMap (HolomorphicLineBundleHom.mulSectionHom L₁ L₂ s) p) ≫
      (dolbeaultCohomologyIsoRightDerivedΓ (L₁.tensor L₂) p q).hom =
      (dolbeaultCohomologyIsoRightDerivedΓ L₁ p q).hom ≫
        (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map
          (dolbeaultBundleComplexMap (HolomorphicLineBundleHom.mulSectionHom L₁ L₂ s) p) :=
  dolbeaultCohomologyIsoRightDerivedΓ_naturality
    (HolomorphicLineBundleHom.mulSectionHom L₁ L₂ s) p q

/-- **Dolbeault isomorphism for `Ext`-based sheaf cohomology `Sheaf.H'`.** On a compact Hausdorff
finite-dimensional complex manifold `M`, the `Ext`-based sheaf cohomology of the underlying
abelian sheaf of `Ω^p(L)` is canonically isomorphic as an abelian group to the Dolbeault
cohomology `H^{p, q}(M, L)`. -/
def dolbeaultCohomologyIsoSheafH'
    [(Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).Additive]
    (L : HolomorphicLineBundle E M) (p q : ℕ) :
    ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
          (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj (holomorphicBundleFormSheaf L p)).H'
        q (⊤ : Opens (TopCat.of M)) ≅
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).obj ((dolbeaultBundleComplex L p).homology q) :=
  (CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH
      (Opens.grothendieckTopology (TopCat.of M)) q isTerminalTop).app _ ≪≫
    ((TauCeti.Topology.moduleCohomologyForgetComparison (TopCat.of M) ℂ q).app
      (holomorphicBundleFormSheaf L p)).symm ≪≫
    (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).mapIso
      (dolbeaultCohomologyIsoRightDerivedΓ L p q)

/-- **Trivial-bundle Dolbeault isomorphism.** For `L = 𝒪_M`, the Dolbeault isomorphism identifies
`R^q Γ(M, Ω^p_M)` with `TauCeti.dolbeaultCohomology E M ℂ p q`. -/
def dolbeaultCohomologyTrivialIsoRightDerivedΓ
    [(Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).Additive]
    (p q : ℕ) :
    ((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).rightDerived q).obj
        (holomorphicBundleFormSheaf (HolomorphicLineBundle.trivial E M) p) ≅
      ModuleCat.of ℂ (TauCeti.dolbeaultCohomology E M ℂ p q) :=
  dolbeaultCohomologyIsoRightDerivedΓ (HolomorphicLineBundle.trivial E M) p q ≪≫
    (dolbeaultBundleCohomologyTrivialEquiv E M p q).toModuleIso

end DolbeaultIsomorphism

end AlgebraicGeometry.Kollar

end

end

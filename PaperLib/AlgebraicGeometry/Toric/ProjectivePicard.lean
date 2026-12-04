module

public import PaperLib.AlgebraicGeometry.Toric.SmoothPicard
public import TauCeti.Geometry.Toric.Algebraic.Fan.ProjectiveSpace.Proj

import PaperLib.AlgebraicGeometry.Picard.Basic
import PaperLib.AlgebraicGeometry.Toric.EquivariantBundle.FiltrationSplitting
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Projective-Space Toric Class Group and Twisting-Sheaf Comparison

For a nonempty finite index type `ι` and an integral lattice basis `b : Module.Basis ι ℤ N`
generating the projective-space fan `Fan.projectiveSpace b hi`, this module proves:
- `PaperLib.AlgebraicGeometry.Toric.projectiveSpaceToricClassGroupEquivInt`: canonical degree
  isomorphism `Cl(Fan.projectiveSpace b hi) ≃+ ℤ`,
- `PaperLib.AlgebraicGeometry.Toric.nonempty_pullback_twistingSheaf_iso_divisorLineBundle` and
  `PaperLib.AlgebraicGeometry.Toric.nonempty_pullback_twistingSheaf_obj_iso_divisorLineBundle_obj`:
  the pullback of `Proj.twistingSheaf 𝒜 k` along `Fan.projectiveSpaceToProj b hi` is isomorphic to
  `divisorLineBundle (Fan.projectiveSpace b hi) (Fan.isRegular_projectiveSpace b hi) D` for any
  invariant Weil divisor `D` of total degree `k`.

## Main declarations

- `PaperLib.AlgebraicGeometry.Toric.projectiveSpaceDegreeHom`,
  `PaperLib.AlgebraicGeometry.Toric.projectiveSpaceDegreeHom_apply`,
  `PaperLib.AlgebraicGeometry.Toric.projectiveSpaceDegreeHom_eq_sum`,
  `PaperLib.AlgebraicGeometry.Toric.projectiveSpaceDegreeHom_principalDivisorHom`,
  `PaperLib.AlgebraicGeometry.Toric.projectiveSpaceToricClassGroupEquivInt`,
  `PaperLib.AlgebraicGeometry.Toric.projectiveSpaceToricClassGroupEquivInt_toToricClassGroup`.
- `PaperLib.AlgebraicGeometry.Toric.projectiveSpaceTwistingSheaf`,
  `PaperLib.AlgebraicGeometry.Toric.projectiveSpaceTwistingSheaf_obj`,
  `PaperLib.AlgebraicGeometry.Toric.nonempty_pullback_twistingSheaf_iso_divisorLineBundle`,
  `PaperLib.AlgebraicGeometry.Toric.nonempty_pullback_twistingSheaf_obj_iso_divisorLineBundle_obj`.

## References

- D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, Graduate Studies in Mathematics 124,
  American Mathematical Society, 2011.
- W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993.
- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Multiplicative Opposite
  TopologicalSpace

namespace PaperLib.AlgebraicGeometry.Toric

open TauCeti.AlgebraicGeometry TauCeti.Toric

section ProjectiveSpaceClassGroup

variable {N V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]

section WithFintype

variable [Fintype ι] {i : N →+ V}

/-- Total degree homomorphism `D ↦ ∑ ρ, D ρ` on torus-invariant Weil divisors of
`Fan.projectiveSpace b hi`. -/
noncomputable def projectiveSpaceDegreeHom (b : Module.Basis ι ℤ N) (hi : IsIntegralLattice i) :
    ((Fan.projectiveSpace b hi).Ray →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun _ ↦ AddMonoidHom.id ℤ

/-- Evaluation of `projectiveSpaceDegreeHom b hi` on a divisor `D`. -/
@[simp, grind =]
theorem projectiveSpaceDegreeHom_apply (b : Module.Basis ι ℤ N) (hi : IsIntegralLattice i)
    (D : (Fan.projectiveSpace b hi).Ray →₀ ℤ) :
    projectiveSpaceDegreeHom b hi D = D.sum fun _ a ↦ a := by
  dsimp only [projectiveSpaceDegreeHom]
  rw [Finsupp.liftAddHom_apply]
  rfl

/-- In `Fintype` sum form, `projectiveSpaceDegreeHom b hi D = ∑ ρ, D ρ`. -/
theorem projectiveSpaceDegreeHom_eq_sum (b : Module.Basis ι ℤ N) (hi : IsIntegralLattice i)
    [Fintype (Fan.projectiveSpace b hi).Ray] (D : (Fan.projectiveSpace b hi).Ray →₀ ℤ) :
    projectiveSpaceDegreeHom b hi D = ∑ ρ, D ρ := by
  rw [projectiveSpaceDegreeHom_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]

/-- Every principal character divisor on `Fan.projectiveSpace b hi` has total degree `0`. -/
theorem projectiveSpaceDegreeHom_principalDivisorHom [Nonempty ι] (b : Module.Basis ι ℤ N)
    (hi : IsIntegralLattice i) (m : N →+ ℤ) :
    projectiveSpaceDegreeHom b hi ((Fan.projectiveSpace b hi).principalDivisorHom m) = 0 := by
  classical
  let _ : Fintype (Fan.projectiveSpace b hi).Ray := Fintype.ofFinite _
  rw [projectiveSpaceDegreeHom_eq_sum, ← (projectiveSpaceRayEquiv b hi ‹Nonempty ι›).sum_comp]
  simp only [Fan.principalDivisorHom_apply, projectiveSpaceRayEquiv_apply,
    rayGenerator_projectiveSpaceRay, ← map_sum, sum_projectiveSpaceGenerator, map_zero]

/-- **Projective-space toric class group isomorphism**: for `[Nonempty ι]`, the degree map
`[D] ↦ ∑ ρ, D ρ` induces a canonical additive group isomorphism
`(Fan.projectiveSpace b hi).ToricClassGroup ≃+ ℤ`. -/
noncomputable def projectiveSpaceToricClassGroupEquivInt [Nonempty ι] (b : Module.Basis ι ℤ N)
    (hi : IsIntegralLattice i) : (Fan.projectiveSpace b hi).ToricClassGroup ≃+ ℤ :=
  AddEquiv.ofBijective
    ((Fan.projectiveSpace b hi).liftToricClassGroup (projectiveSpaceDegreeHom b hi)
      (projectiveSpaceDegreeHom_principalDivisorHom b hi))
    ⟨by
      classical
      let hn : Nonempty ι := ‹Nonempty ι›
      let _ : Fintype (Fan.projectiveSpace b hi).Ray := Fintype.ofFinite _
      rw [injective_iff_map_eq_zero]; intro c hc
      obtain ⟨D, rfl⟩ := (Fan.projectiveSpace b hi).toToricClassGroup_surjective c
      rw [Fan.liftToricClassGroup_toToricClassGroup, projectiveSpaceDegreeHom_eq_sum,
        ← (projectiveSpaceRayEquiv b hi hn).sum_comp] at hc
      rw [Fan.toToricClassGroup_eq_zero_iff]
      let m : N →+ ℤ :=
        (b.constr ℤ fun j : ι ↦ D (projectiveSpaceRayEquiv b hi hn (some j))).toAddMonoidHom
      refine ⟨m, ?_⟩
      ext ρ
      obtain ⟨k, rfl⟩ := (projectiveSpaceRayEquiv b hi hn).surjective ρ
      change ((Fan.projectiveSpace b hi).principalDivisorHom m)
          (projectiveSpaceRayEquiv b hi hn k) =
        D (projectiveSpaceRayEquiv b hi hn k)
      rw [Fan.principalDivisorHom_apply, projectiveSpaceRayEquiv_apply,
        rayGenerator_projectiveSpaceRay]
      cases k with
      | some j =>
        rw [projectiveSpaceGenerator_some]
        change ((b.constr ℤ fun j' ↦
          D (projectiveSpaceRayEquiv b hi hn (some j'))) (b j) : ℤ) = _
        rw [Module.Basis.constr_basis, projectiveSpaceRayEquiv_apply]
      | none =>
        rw [projectiveSpaceGenerator_none, map_neg, map_sum]
        have hsome (j : ι) : m (b j) = D (projectiveSpaceRayEquiv b hi hn (some j)) := by
          change ((b.constr ℤ fun j' ↦
            D (projectiveSpaceRayEquiv b hi hn (some j'))) (b j) : ℤ) = _
          rw [Module.Basis.constr_basis]
        simp_rw [hsome, projectiveSpaceRayEquiv_apply] at hc ⊢
        rw [Fintype.sum_option] at hc; omega,
     fun k ↦ ⟨(Fan.projectiveSpace b hi).toToricClassGroup
        (k • (Fan.projectiveSpace b hi).primeDivisor
          (projectiveSpaceRayEquiv b hi ‹Nonempty ι› none)), by
      rw [Fan.liftToricClassGroup_toToricClassGroup, map_zsmul, projectiveSpaceDegreeHom_apply,
        Fan.primeDivisor_def, Finsupp.sum_single_index rfl, smul_eq_mul, mul_one]⟩⟩

/-- Evaluation of `projectiveSpaceToricClassGroupEquivInt b hi` on a divisor class `[D]` gives
`D.sum fun _ a ↦ a`. -/
@[simp, grind =]
theorem projectiveSpaceToricClassGroupEquivInt_toToricClassGroup [Nonempty ι]
    (b : Module.Basis ι ℤ N) (hi : IsIntegralLattice i)
    (D : (Fan.projectiveSpace b hi).Ray →₀ ℤ) :
    projectiveSpaceToricClassGroupEquivInt b hi ((Fan.projectiveSpace b hi).toToricClassGroup D) =
      D.sum fun _ a ↦ a := by
  dsimp only [projectiveSpaceToricClassGroupEquivInt, AddEquiv.ofBijective_apply]
  exact ((Fan.projectiveSpace b hi).liftToricClassGroup_toToricClassGroup
    (projectiveSpaceDegreeHom b hi) (projectiveSpaceDegreeHom_principalDivisorHom b hi) D).trans
    (projectiveSpaceDegreeHom_apply b hi D)

end WithFintype

end ProjectiveSpaceClassGroup

section ProjectiveSpaceTwistingSheaf

open TauCeti.Toric.Fan

variable {N ι : Type} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Option ι → ℂ)
local notation "X" j => SymmetricAlgebra.ι ℂ (Option ι → ℂ) (Pi.single j 1)

/-- The twisting sheaf `𝒪_{Proj ℂ[X_j]}(k)` bundled as an `InvertibleSheaf (Proj 𝒜)`. -/
@[expose]
noncomputable def projectiveSpaceTwistingSheaf (k : ℤ) : InvertibleSheaf (Proj 𝒜) :=
  ⟨Proj.twistingSheaf 𝒜 k, inferInstance⟩

/-- Definitional unfolding of `(projectiveSpaceTwistingSheaf k).obj`. -/
@[simp]
theorem projectiveSpaceTwistingSheaf_obj (k : ℤ) :
    (projectiveSpaceTwistingSheaf (ι := ι) k).obj = Proj.twistingSheaf 𝒜 k := rfl

section WithBasis

variable [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ N) {i : N →+ V}
  (hi : IsIntegralLattice i)

private lemma preimage_basicOpen_projectiveSpaceToProj (k : Option ι) :
    Fan.projectiveSpaceToProj b hi ⁻¹ᵁ Proj.basicOpen 𝒜 (X k) =
      chartOpen (Fan.projectiveSpace b hi) (projectiveSpaceMaximalCone b hi k) := by
  ext x
  change Fan.projectiveSpaceToProj b hi x ∈ Proj.basicOpen 𝒜 (X k) ↔
    x ∈ Set.range ((Fan.projectiveSpace b hi).affineToricChartι (projectiveSpaceMaximalCone b hi k))
  rw [← opensRange_projectiveSpaceChartToProj (b := b) (hi := hi) k]
  constructor
  · rintro ⟨y, hy⟩
    have hcomp := congrArg (fun f : affineToricScheme hi _ ⟶ Proj 𝒜 ↦ f y)
      (affineToricChartι_comp_projectiveSpaceToProj (projectiveSpaceMaximalCone b hi k) le_rfl)
    rw [Scheme.Hom.comp_apply] at hcomp
    have hinj : Function.Injective (Fan.projectiveSpaceToProj b hi) :=
      (Scheme.homeoOfIso (asIso (Fan.projectiveSpaceToProj b hi))).injective
    exact ⟨y, hinj (hcomp.trans hy)⟩
  · rintro ⟨y, rfl⟩
    refine ⟨y, ?_⟩
    rw [← Scheme.Hom.comp_apply,
      affineToricChartι_comp_projectiveSpaceToProj (projectiveSpaceMaximalCone b hi k) le_rfl]

private lemma chartSectionsIso_hom_ratioMonomial_eq_awayToSection (k l : Option ι) :
    (Fan.projectiveSpaceToProj b hi).appLE (Proj.basicOpen 𝒜 (X k))
        (chartOpen (Fan.projectiveSpace b hi) (projectiveSpaceMaximalCone b hi k))
        (preimage_basicOpen_projectiveSpaceToProj b hi k).ge
        (Proj.awayToSection 𝒜 (X k)
          (HomogeneousLocalization.Away.mk 𝒜
            (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) 1
            (X l) (by simp))) =
      (chartSectionsIso (Fan.projectiveSpace b hi) (projectiveSpaceMaximalCone b hi k)).hom
        (projectiveSpaceRatioMonomial b hi le_rfl l) := by
  let Φ := Fan.projectiveSpace b hi
  let σk := projectiveSpaceMaximalCone b hi k
  let f := Fan.projectiveSpaceToProj b hi
  let ιk := Φ.affineToricChartι σk
  let eσ := Φ.algebraicRealization.presheaf.mapIso
    (eqToIso (Scheme.Hom.image_top_eq_opensRange ιk).symm).op
  have hcomp : ιk ≫ f = Spec.map (CommRingCat.ofHom
      (projectiveSpaceAwayEquiv b hi k).toAlgHom.toRingHom) ≫
      Proj.awayι 𝒜 (X k) (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) one_pos :=
    (affineToricChartι_comp_projectiveSpaceToProj σk le_rfl).trans
      (projectiveSpaceChartToProj_self k)
  let post : Γ(Φ.algebraicRealization, chartOpen Φ σk) ⟶
      CommRingCat.of (affineCoordinateRing hi σk.1) :=
    eσ.inv ≫ (ιk.appIso ⊤).hom ≫ (Scheme.ΓSpecIso _).hom
  have hpost_iso : IsIso post := inferInstance
  apply (ConcreteCategory.bijective_of_isIso post).1
  have hRHS : post ((chartSectionsIso Φ σk).hom (projectiveSpaceRatioMonomial b hi le_rfl l)) =
      projectiveSpaceRatioMonomial b hi le_rfl l := by
    have hid : (chartSectionsIso Φ σk).hom ≫ post = 𝟙 _ := by
      dsimp only [post, eσ]
      rw [chartSectionsIso_def Φ σk]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
        Category.assoc]
      change (Scheme.ΓSpecIso _).inv ≫ (ιk.appIso ⊤).inv ≫
          (Φ.algebraicRealization.presheaf.map _ ≫ Φ.algebraicRealization.presheaf.map _) ≫
          (ιk.appIso ⊤).hom ≫ (Scheme.ΓSpecIso _).hom = 𝟙 _
      rw [← Functor.map_comp, Iso.hom_inv_id, Φ.algebraicRealization.presheaf.map_id,
        Category.id_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    rw [← CommRingCat.comp_apply, hid, CommRingCat.id_apply]
  rw [hRHS]
  have hle_away : (⊤ : (Spec (.of (HomogeneousLocalization.Away 𝒜 (X k)))).Opens) ≤
      Proj.awayι 𝒜 (X k) (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) one_pos ⁻¹ᵁ
        Proj.basicOpen 𝒜 (X k) := by
    rw [← Proj.opensRange_awayι 𝒜 (X k)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) one_pos]
    exact (Scheme.Hom.preimage_opensRange _).ge
  have haway : Proj.awayToSection 𝒜 (X k) ≫
      (Proj.awayι 𝒜 (X k) (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) one_pos).appLE
        (Proj.basicOpen 𝒜 (X k)) ⊤ hle_away =
      (Scheme.ΓSpecIso _).inv := by
    have _ : IsIso (Proj.awayToSection 𝒜 (X k)) := by
      rw [← Proj.basicOpenIsoAway_hom 𝒜 (X k)
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) one_pos]
      infer_instance
    rw [← IsIso.eq_inv_comp, Iso.eq_comp_inv]
    refine IsIso.eq_inv_of_inv_hom_id ?_
    rw [← cancel_mono (Proj.basicOpen 𝒜 (X k)).topIso.inv]
    simp only [Category.assoc, Category.id_comp]
    rw [← Proj.basicOpenToSpec_app_top, ← Proj.basicOpenIsoSpec_hom 𝒜 _
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) one_pos, Scheme.Hom.app_eq_appLE]
    refine (Scheme.Hom.appLE_comp_appLE _ (Proj.awayι 𝒜 (X k) _ one_pos) _ ⊤ _ _ le_rfl).trans ?_
    simp only [Proj.awayι, Iso.hom_inv_id_assoc]; rfl
  have hle_comp : (⊤ : (Φ.affineToricChart σk).Opens) ≤
      (ιk ≫ f) ⁻¹ᵁ Proj.basicOpen 𝒜 (X k) := fun x _ ↦
    (preimage_basicOpen_projectiveSpaceToProj b hi k).ge ⟨x, rfl⟩
  have heσ : eσ.inv ≫ (ιk.appIso ⊤).hom =
      ιk.appLE (chartOpen Φ σk) ⊤ (Scheme.Hom.preimage_opensRange ιk).ge := by
    change Φ.algebraicRealization.presheaf.map _ ≫ (ιk.appIso ⊤).hom = _
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  have happLE : f.appLE (Proj.basicOpen 𝒜 (X k)) (chartOpen Φ σk)
        (preimage_basicOpen_projectiveSpaceToProj b hi k).ge ≫
      eσ.inv ≫ (ιk.appIso ⊤).hom =
      (ιk ≫ f).appLE (Proj.basicOpen 𝒜 (X k)) ⊤ hle_comp := by
    rw [heσ, Scheme.Hom.appLE_comp_appLE]
  have hspec_app : (ιk ≫ f).appLE (Proj.basicOpen 𝒜 (X k)) ⊤ hle_comp =
      (Proj.awayι 𝒜 (X k) (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) one_pos).appLE
        (Proj.basicOpen 𝒜 (X k)) ⊤ hle_away ≫
      (Spec.map (CommRingCat.ofHom
        (projectiveSpaceAwayEquiv b hi k).toAlgHom.toRingHom)).appTop := by
    let g := Spec.map (CommRingCat.ofHom (projectiveSpaceAwayEquiv b hi k).toAlgHom.toRingHom)
    have hcomp_app := Scheme.Hom.appLE_comp_appLE g
      (Proj.awayι 𝒜 (X k) (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) one_pos)
      (Proj.basicOpen 𝒜 (X k)) ⊤ ⊤ hle_away
      (show (⊤ : (Φ.affineToricChart σk).Opens) ≤ g ⁻¹ᵁ ⊤ from fun _ _ ↦ trivial)
    have hg_top : g.appLE ⊤ ⊤ (fun _ _ ↦ trivial) = g.appTop := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]; rfl
    have hcongr {u₁ u₂ : Φ.affineToricChart σk ⟶ Proj 𝒜} (hu : u₁ = u₂)
        (h₁ : ⊤ ≤ u₁ ⁻¹ᵁ Proj.basicOpen 𝒜 (X k)) (h₂ : ⊤ ≤ u₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (X k)) :
        u₁.appLE (Proj.basicOpen 𝒜 (X k)) ⊤ h₁ = u₂.appLE (Proj.basicOpen 𝒜 (X k)) ⊤ h₂ := by
      subst hu; rfl
    rw [← hg_top, hcomp_app]
    exact hcongr hcomp _ _
  have hLHS : Proj.awayToSection 𝒜 (X k) ≫
      f.appLE (Proj.basicOpen 𝒜 (X k)) (chartOpen Φ σk)
        (preimage_basicOpen_projectiveSpaceToProj b hi k).ge ≫ post =
      CommRingCat.ofHom (projectiveSpaceAwayEquiv b hi k).toAlgHom.toRingHom := by
    dsimp only [post]
    have hassoc : Proj.awayToSection 𝒜 (X k) ≫
          f.appLE (Proj.basicOpen 𝒜 (X k)) (chartOpen Φ σk)
            (preimage_basicOpen_projectiveSpaceToProj b hi k).ge ≫
          eσ.inv ≫ (ιk.appIso ⊤).hom ≫ (Scheme.ΓSpecIso (.of (affineCoordinateRing hi σk.1))).hom =
        (Proj.awayToSection 𝒜 (X k) ≫
          (f.appLE (Proj.basicOpen 𝒜 (X k)) (chartOpen Φ σk)
            (preimage_basicOpen_projectiveSpaceToProj b hi k).ge ≫
            eσ.inv ≫ (ιk.appIso ⊤).hom)) ≫
          (Scheme.ΓSpecIso (.of (affineCoordinateRing hi σk.1))).hom := by
      simp only [Category.assoc]
    rw [hassoc, happLE, hspec_app]
    have hreassoc : (Proj.awayToSection 𝒜 (X k) ≫
          (Proj.awayι 𝒜 (X k)
            (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) one_pos).appLE
            (Proj.basicOpen 𝒜 (X k)) ⊤ hle_away ≫
          (Spec.map (CommRingCat.ofHom
            (projectiveSpaceAwayEquiv b hi k).toAlgHom.toRingHom)).appTop) ≫
          (Scheme.ΓSpecIso (.of (affineCoordinateRing hi σk.1))).hom =
        ((Proj.awayToSection 𝒜 (X k) ≫
          (Proj.awayι 𝒜 (X k)
            (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) one_pos).appLE
            (Proj.basicOpen 𝒜 (X k)) ⊤ hle_away) ≫
          (Spec.map (CommRingCat.ofHom
            (projectiveSpaceAwayEquiv b hi k).toAlgHom.toRingHom)).appTop) ≫
          (Scheme.ΓSpecIso (.of (affineCoordinateRing hi
            (projectiveSpaceCone b i {k}ᶜ)))).hom := by
      simp only [Category.assoc]; rfl
    rw [hreassoc, haway, Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  have heval := ConcreteCategory.congr_hom hLHS
    (HomogeneousLocalization.Away.mk 𝒜 (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) 1
      (X l) (by simp))
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at heval
  simpa only [CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_toAlgHom, projectiveSpaceAwayEquiv_mk, one_smul,
    projectiveSpaceHomogeneousCoordinates_coord] using heval

end WithBasis

/-- Support function of the prime divisor `D_{none}` on `Fan.projectiveSpace b hi` agrees with
`projectiveSpaceRatioCharacter b k none` on every maximal cone `{k}ᶜ`. -/
private theorem supportFunction_primeDivisor_none_eq [Fintype ι] [Nonempty ι]
    (b : Module.Basis ι ℤ N) {i : N →+ V} (hi : IsIntegralLattice i)
    (k : Option ι) (x : V) (hx : x ∈ (projectiveSpaceMaximalCone b hi k).1) :
    ((Fan.projectiveSpace b hi).supportFunctionEquivDivisor
        (Fan.isRegular_projectiveSpace b hi)).symm
        ((Fan.projectiveSpace b hi).primeDivisor (projectiveSpaceRayEquiv b hi ‹Nonempty ι› none))
        ⟨x, (Fan.projectiveSpace b hi).subset_support
          (projectiveSpaceMaximalCone b hi k).2 hx⟩ =
      hi.realCharacter (projectiveSpaceRatioCharacter b k none) x := by
  classical
  let Φ := Fan.projectiveSpace b hi
  let hreg := Fan.isRegular_projectiveSpace b hi
  let D₀ := Φ.primeDivisor (projectiveSpaceRayEquiv b hi ‹Nonempty ι› none)
  let ψ₀ : Φ.SupportFunction := (Φ.supportFunctionEquivDivisor hreg).symm D₀
  obtain ⟨m, hm⟩ := ψ₀.exists_character (projectiveSpaceMaximalCone b hi k).1
    (projectiveSpaceMaximalCone b hi k).2
  have hm_eq : m = projectiveSpaceRatioCharacter b k none := by
    apply projectiveSpaceCharacter_ext b k; intro l hlk
    have hρ_le :
        (projectiveSpaceRayEquiv b hi ‹Nonempty ι› l).toCone ≤
          projectiveSpaceMaximalCone b hi k := by
      rw [projectiveSpaceRayEquiv_apply, projectiveSpaceRay_le_maximalCone_iff]
      exact hlk
    have hdiv := Φ.divisorOfSupportFunction_apply_of_eq_realCharacter
      (σ := projectiveSpaceMaximalCone b hi k) hm hρ_le
    rw [Φ.divisorOfSupportFunction_supportFunctionEquivDivisor_symm hreg D₀,
      projectiveSpaceRayEquiv_apply, rayGenerator_projectiveSpaceRay] at hdiv
    rw [projectiveSpaceRatioCharacter_apply_generator]
    have hkl_not : ¬k = l := fun h ↦ hlk h.symm
    have hite₁ : ∀ {inst : Decidable (k = l)}, @ite _ (k = l) inst (1 : ℤ) 0 = 0 :=
      fun {inst} ↦ @ite_eq_right_iff ℤ (k = l) inst 1 0 |>.mpr (fun h ↦ absurd h hkl_not)
    rw [hite₁, zero_sub]
    by_cases hl : none = l
    · subst hl
      have hite₂ : ∀ {inst : Decidable (none = (none : Option ι))},
          @ite _ (none = (none : Option ι)) inst (1 : ℤ) 0 = 1 :=
        fun {inst} ↦ @ite_eq_left_iff ℤ (none = (none : Option ι)) inst 1 0 |>.mpr
          (fun h ↦ absurd rfl h)
      rw [hite₂]
      simp only [D₀, projectiveSpaceRayEquiv_apply, Fan.primeDivisor_apply_self] at hdiv
      omega
    · have hne :
          projectiveSpaceRayEquiv b hi ‹Nonempty ι› l ≠
            projectiveSpaceRayEquiv b hi ‹Nonempty ι› none :=
        (projectiveSpaceRayEquiv b hi ‹Nonempty ι›).injective.ne (fun h ↦ hl h.symm)
      have hite₂ : ∀ {inst : Decidable (none = l)}, @ite _ (none = l) inst (1 : ℤ) 0 = 0 :=
        fun {inst} ↦ @ite_eq_right_iff ℤ (none = l) inst 1 0 |>.mpr (fun h ↦ absurd h hl)
      rw [hite₂, neg_zero]
      rw [← projectiveSpaceRayEquiv_apply, Φ.primeDivisor_apply_of_ne hne] at hdiv
      omega
  rw [← hm_eq]
  exact hm x hx

/-- Helper lemma: on `U₁₂ = D₊(X_{k₁}) ⊓ D₊(X_{k₂})`, `X_{k₂} = (X_{k₂} / X_{k₁}) • X_{k₁}`
in `Γ(𝒪(1), U₁₂)`. -/
private lemma twistingSheaf_one_chartGenerator_overlap [DecidableEq ι] (k₁ k₂ : Option ι) :
    (Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE inf_le_right :
        Proj.basicOpen 𝒜 (X k₁) ⊓ Proj.basicOpen 𝒜 (X k₂) ⟶ Proj.basicOpen 𝒜 (X k₂)).op
        (Proj.twistingSheaf.chartGenerator 1 (X k₂)
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _)
            (Proj.basicOpen 𝒜 (X k₂)) le_rfl) =
      (Proj 𝒜).presheaf.map (homOfLE inf_le_left :
          Proj.basicOpen 𝒜 (X k₁) ⊓ Proj.basicOpen 𝒜 (X k₂) ⟶ Proj.basicOpen 𝒜 (X k₁)).op
        (Proj.awayToSection 𝒜 (X k₁) (HomogeneousLocalization.Away.mk 𝒜
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) 1 (X k₂) (by simp))) •
      (Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE inf_le_left :
          Proj.basicOpen 𝒜 (X k₁) ⊓ Proj.basicOpen 𝒜 (X k₂) ⟶ Proj.basicOpen 𝒜 (X k₁)).op
        (Proj.twistingSheaf.chartGenerator 1 (X k₁)
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _)
          (Proj.basicOpen 𝒜 (X k₁)) le_rfl) := by
  let U₁₂ := Proj.basicOpen 𝒜 (X k₁) ⊓ Proj.basicOpen 𝒜 (X k₂)
  rw [Proj.twistingSheaf.res_chartGenerator, Proj.twistingSheaf.res_chartGenerator]
  apply Proj.twistingSheaf.ext; intro y
  erw [Proj.twistingSheaf.smul_apply]
  have hresA : (((Proj 𝒜).presheaf.map (homOfLE inf_le_left : U₁₂ ⟶ _).op)
        (Proj.awayToSection 𝒜 (X k₁) (HomogeneousLocalization.Away.mk 𝒜
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) 1 (X k₂) (by simp)))).1 y =
      (Proj.awayToSection 𝒜 (X k₁) (HomogeneousLocalization.Away.mk 𝒜
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) 1 (X k₂) (by simp))).1
        ⟨y.1, y.2.1⟩ := rfl
  rw [hresA]
  erw [Proj.val_awayToSection_mk_apply]
  have := y.1.isPrime
  change (Proj.twistingSheaf.chartGenerator 1 (X k₂) _ U₁₂ inf_le_right).1 y =
    Localization.mk (X k₂) ⟨(X k₁) ^ 1, by
        simpa only [pow_one] using
          show (X k₁) ∈ y.1.asHomogeneousIdeal.toIdeal.primeCompl from y.2.1⟩ *
      (Proj.twistingSheaf.chartGenerator 1 (X k₁) _ U₁₂ inf_le_left).1 y
  erw [Proj.twistingSheaf.chartGenerator_apply, Proj.twistingSheaf.chartGenerator_apply,
    Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr; apply Localization.r_of_eq
  dsimp only [Submonoid.coe_mul, Subtype.coe_mk]
  have hneg : (-1 : ℤ).toNat = 0 := rfl
  simp only [Int.toNat_one, pow_one, hneg, pow_zero, one_mul, mul_comm]

section WithBasis2

variable [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ N) {i : N →+ V}
  (hi : IsIntegralLattice i)

/-- **Twisting-sheaf comparison at `k = 1`**: on `Fan.projectiveSpace b hi`, pulling back `𝒪(1)`
along `Fan.projectiveSpaceToProj b hi` yields the divisor line bundle `𝒪(D_{none})`. -/
private theorem pullback_twistingSheaf_one_iso_primeDivisor_none [Nonempty ι] :
    Nonempty (((InvertibleSheaf.pullback (Fan.projectiveSpaceToProj b hi)).obj
        (projectiveSpaceTwistingSheaf (ι := ι) 1)).obj ≅
      (divisorLineBundle (Fan.projectiveSpace b hi) (Fan.isRegular_projectiveSpace b hi)
        ((Fan.projectiveSpace b hi).primeDivisor
          (projectiveSpaceRayEquiv b hi ‹Nonempty ι› none))).obj) := by
  let Φ := Fan.projectiveSpace b hi
  let f := Fan.projectiveSpaceToProj b hi
  let hreg := Fan.isRegular_projectiveSpace b hi
  let D₀ := Φ.primeDivisor (projectiveSpaceRayEquiv b hi ‹Nonempty ι› none)
  let ψ₀ : Φ.SupportFunction := (Φ.supportFunctionEquivDivisor hreg).symm D₀
  let L₁ := (Scheme.Modules.pullback f).obj (Proj.twistingSheaf 𝒜 1)
  have hL₁_inv : SheafOfModules.isInvertible Φ.algebraicRealization L₁ :=
    ((InvertibleSheaf.pullback f).obj (projectiveSpaceTwistingSheaf 1)).property
  let kOf : coneIndex Φ → Option ι := fun a ↦
    (Fan.exists_le_projectiveSpaceCone_compl b hi (coneIndexEquiv Φ a).2).choose
  have hkOf (a : coneIndex Φ) : (coneIndexEquiv Φ a).1 ≤ projectiveSpaceCone b i {kOf a}ᶜ :=
    (Fan.exists_le_projectiveSpaceCone_compl b hi (coneIndexEquiv Φ a).2).choose_spec
  have hψ₀_eq (k : Option ι) (x : V) (hx : x ∈ (projectiveSpaceMaximalCone b hi k).1) :
      ψ₀ ⟨x, Φ.subset_support (projectiveSpaceMaximalCone b hi k).2 hx⟩ =
        hi.realCharacter (projectiveSpaceRatioCharacter b k none) x :=
    supportFunction_primeDivisor_none_eq b hi k x hx
  have hle_pre (a : coneIndex Φ) :
      chartOpenFamily Φ a ≤ f ⁻¹ᵁ Proj.basicOpen 𝒜 (X (kOf a)) := by
    rw [preimage_basicOpen_projectiveSpaceToProj b hi (kOf a)]
    exact chartOpen_mono Φ (hkOf a)
  let e_loc (a : coneIndex Φ) : Γ(L₁, chartOpenFamily Φ a) :=
    f.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) (Proj.basicOpen 𝒜 (X (kOf a)))
      (chartOpenFamily Φ a) (hle_pre a)
      (Proj.twistingSheaf.chartGenerator 1 (X (kOf a))
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _)
        (Proj.basicOpen 𝒜 (X (kOf a))) le_rfl)
  have hnv_e (a : coneIndex Φ) : L₁.nonvanishingLocus (e_loc a) = chartOpenFamily Φ a := by
    dsimp only [e_loc, L₁]
    rw [Scheme.Modules.nonvanishingLocus_pullbackSectionsLE,
      Proj.twistingSheaf.nonvanishingLocus_chartGenerator, inf_eq_left.mpr (hle_pre a)]
  have hbij_e (a : coneIndex Φ) (W : Φ.algebraicRealization.Opens)
      (j : W ⟶ chartOpenFamily Φ a) :
      Function.Bijective fun r : Γ(Φ.algebraicRealization, W) ↦
        r • L₁.presheaf.map j.op (e_loc a) :=
    (Scheme.Modules.le_nonvanishingLocus_iff (e_loc a) (𝟙 _)).mp (hnv_e a).ge W j
  have hdiff_zero (σ τ : Φ.cones) (x : V) (hx : x ∈ (σ ⊓ τ).1) :
      hi.realCharacter
        (projectiveSpaceRatioCharacter b (kOf ((coneIndexEquiv Φ).symm τ)) none -
          projectiveSpaceRatioCharacter b (kOf ((coneIndexEquiv Φ).symm σ)) none) x = 0 := by
    have hle_σ : σ.1 ≤ (projectiveSpaceMaximalCone b hi (kOf ((coneIndexEquiv Φ).symm σ))).1 := by
      have := hkOf ((coneIndexEquiv Φ).symm σ); rwa [Equiv.apply_symm_apply] at this
    have hle_τ : τ.1 ≤ (projectiveSpaceMaximalCone b hi (kOf ((coneIndexEquiv Φ).symm τ))).1 := by
      have := hkOf ((coneIndexEquiv Φ).symm τ); rwa [Equiv.apply_symm_apply] at this
    rw [map_sub, LinearMap.sub_apply, ← hψ₀_eq _ x (hle_τ hx.2), ← hψ₀_eq _ x (hle_σ hx.1),
      sub_self]
  let g_ref : UnitOneCocycle (chartOpenFamily Φ) :=
    characterCocycle Φ
      (fun σ ↦ projectiveSpaceRatioCharacter b (kOf ((coneIndexEquiv Φ).symm σ)) none) hdiff_zero
  have hov_e (a₁ a₂ : coneIndex Φ) :
      L₁.presheaf.map (homOfLE inf_le_right).op (e_loc a₂) =
        (g_ref.1 a₁ a₂ : Γ(Φ.algebraicRealization, chartOpenFamily Φ a₁ ⊓ chartOpenFamily Φ a₂)) •
          L₁.presheaf.map (homOfLE inf_le_left).op (e_loc a₁) := by
    let k₁ := kOf a₁
    let k₂ := kOf a₂
    let U₁₂ := Proj.basicOpen 𝒜 (X k₁) ⊓ Proj.basicOpen 𝒜 (X k₂)
    have hU₁₂ : chartOpenFamily Φ a₁ ⊓ chartOpenFamily Φ a₂ ≤ f ⁻¹ᵁ U₁₂ := by
      rw [Scheme.Hom.preimage_inf]; exact inf_le_inf (hle_pre a₁) (hle_pre a₂)
    have hpull := congrArg (f.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) U₁₂
        (chartOpenFamily Φ a₁ ⊓ chartOpenFamily Φ a₂) hU₁₂)
      (twistingSheaf_one_chartGenerator_overlap (ι := ι) k₁ k₂)
    rw [LinearMap.map_smulₛₗ] at hpull
    have hpull_L : f.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) U₁₂
          (chartOpenFamily Φ a₁ ⊓ chartOpenFamily Φ a₂) hU₁₂
          ((Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE inf_le_right : U₁₂ ⟶ _).op
            (Proj.twistingSheaf.chartGenerator 1 (X k₂)
              (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _)
              (Proj.basicOpen 𝒜 (X k₂)) le_rfl)) =
        L₁.presheaf.map (homOfLE inf_le_right).op (e_loc a₂) := by
      rw [Scheme.Hom.pullbackSectionsLE_map (hV := inf_le_right.trans (hle_pre a₂))]
      dsimp only [e_loc, L₁]
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    have hpull_R : f.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) U₁₂
          (chartOpenFamily Φ a₁ ⊓ chartOpenFamily Φ a₂) hU₁₂
          ((Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE inf_le_left : U₁₂ ⟶ _).op
            (Proj.twistingSheaf.chartGenerator 1 (X k₁)
              (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _)
              (Proj.basicOpen 𝒜 (X k₁)) le_rfl)) =
        L₁.presheaf.map (homOfLE inf_le_left).op (e_loc a₁) := by
      rw [Scheme.Hom.pullbackSectionsLE_map (hV := inf_le_left.trans (hle_pre a₁))]
      dsimp only [e_loc, L₁]
      rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    rw [hpull_L, hpull_R] at hpull
    have hscalar : f.appLE U₁₂ (chartOpenFamily Φ a₁ ⊓ chartOpenFamily Φ a₂) hU₁₂
          ((Proj 𝒜).presheaf.map (homOfLE inf_le_left : U₁₂ ⟶ _).op
            (Proj.awayToSection 𝒜 (X k₁) (HomogeneousLocalization.Away.mk 𝒜
              (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) 1 (X k₂) (by simp)))) =
        (g_ref.1 a₁ a₂ : Γ(Φ.algebraicRealization,
          chartOpenFamily Φ a₁ ⊓ chartOpenFamily Φ a₂)) := by
      have h1 := ConcreteCategory.congr_hom
        (Scheme.Hom.map_appLE f (U := U₁₂) (U' := Proj.basicOpen 𝒜 (X k₁))
          (V := chartOpenFamily Φ a₁ ⊓ chartOpenFamily Φ a₂)
          hU₁₂ ((homOfLE (inf_le_left : U₁₂ ≤ Proj.basicOpen 𝒜 (X k₁))).op))
        (Proj.awayToSection 𝒜 (X k₁) (HomogeneousLocalization.Away.mk 𝒜
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) 1 (X k₂) (by simp)))
      have hle_k₁ : chartOpenFamily Φ a₁ ⊓ chartOpenFamily Φ a₂ ≤
          chartOpen Φ (projectiveSpaceMaximalCone b hi k₁) :=
        inf_le_left.trans (chartOpen_mono Φ (hkOf a₁))
      have h2 := ConcreteCategory.congr_hom
        (Scheme.Hom.appLE_map f (U := Proj.basicOpen 𝒜 (X k₁))
          (V := chartOpen Φ (projectiveSpaceMaximalCone b hi k₁))
          (V' := chartOpenFamily Φ a₁ ⊓ chartOpenFamily Φ a₂)
          (preimage_basicOpen_projectiveSpaceToProj b hi k₁).ge (homOfLE hle_k₁).op)
        (Proj.awayToSection 𝒜 (X k₁) (HomogeneousLocalization.Away.mk 𝒜
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ _ _) 1 (X k₂) (by simp)))
      rw [CommRingCat.comp_apply] at h1
      rw [CommRingCat.comp_apply] at h2
      rw [h1, ← h2, chartSectionsIso_hom_ratioMonomial_eq_awayToSection b hi k₁ k₂]
      have hcone_le : coneIndexEquiv Φ a₁ ⊓ coneIndexEquiv Φ a₂ ≤
          projectiveSpaceMaximalCone b hi k₁ := inf_le_left.trans (hkOf a₁)
      have hres_fac : Φ.algebraicRealization.presheaf.map (homOfLE hle_k₁).op =
          Φ.algebraicRealization.presheaf.map (homOfLE (chartOpen_mono Φ hcone_le)).op ≫
          Φ.algebraicRealization.presheaf.map (homOfLE (le_of_eq (chartOpen_inf Φ _ _))).op := by
        rw [← Functor.map_comp]; rfl
      rw [hres_fac, CommRingCat.comp_apply]
      have hnat := ConcreteCategory.congr_hom (chartSectionsIso_naturality Φ hcone_le)
        (projectiveSpaceRatioMonomial b hi le_rfl k₂)
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hnat
      rw [hnat]
      dsimp only [g_ref]
      rw [characterCocycle_apply, Scheme.resUnits_coe, coe_chartCharacterUnit]
      change Φ.algebraicRealization.presheaf.map (homOfLE (le_of_eq (chartOpen_inf Φ _ _))).op
          ((chartSectionsIso Φ _).hom
            (faceAffineCoordinateRingMap hi _ (projectiveSpaceRatioMonomial b hi le_rfl k₂))) =
        Φ.algebraicRealization.presheaf.map (homOfLE (le_of_eq (chartOpen_inf Φ _ _))).op
          ((chartSectionsIso Φ _).hom (MonoidAlgebra.single _ (1 : ℂ)))
      rw [faceAffineCoordinateRingMap_projectiveSpaceRatioMonomial,
        projectiveSpaceRatioMonomial_def]
      congr 2
      have hsub : projectiveSpaceRatioCharacter b k₂ k₁ =
          projectiveSpaceRatioCharacter b (kOf ((coneIndexEquiv Φ).symm (coneIndexEquiv Φ a₂)))
            none -
          projectiveSpaceRatioCharacter b (kOf ((coneIndexEquiv Φ).symm (coneIndexEquiv Φ a₁)))
            none := by
        simp only [Equiv.symm_apply_apply]
        exact eq_sub_of_add_eq (projectiveSpaceRatioCharacter_add b k₂ k₁ none)
      exact congrArg (fun d ↦ MonoidAlgebra.single (ofAdd d) (1 : ℂ)) (Subtype.ext hsub)
    rw [hscalar] at hpull
    exact hpull
  let coord (V : Φ.algebraicRealization.Opens) (s : Γ(L₁, V)) (a : coneIndex Φ) :
      Γ(Φ.algebraicRealization, V ⊓ chartOpenFamily Φ a) :=
    Function.surjInv (hbij_e a (V ⊓ chartOpenFamily Φ a) (homOfLE inf_le_right)).2
      (L₁.presheaf.map (homOfLE inf_le_left).op s)
  have hcoord_spec (V : Φ.algebraicRealization.Opens) (s : Γ(L₁, V)) (a : coneIndex Φ) :
      coord V s a • L₁.presheaf.map (homOfLE inf_le_right).op (e_loc a) =
        L₁.presheaf.map (homOfLE inf_le_left).op s :=
    Function.surjInv_eq (hbij_e a (V ⊓ chartOpenFamily Φ a) (homOfLE inf_le_right)).2 _
  have hcoord_cocycle (V : Φ.algebraicRealization.Opens) (s : Γ(L₁, V)) :
      IsCocycleSectionTuple (chartOpenFamily Φ) g_ref (coord V s) :=
    (isCocycleSectionTuple_iff (chartOpenFamily Φ) g_ref).mpr fun a₁ a₂ ↦
      (hbij_e a₁ ((V ⊓ chartOpenFamily Φ a₁) ⊓ chartOpenFamily Φ a₂)
        (homOfLE (inf_le_left.trans inf_le_right))).1 <| by
      let W := (V ⊓ chartOpenFamily Φ a₁) ⊓ chartOpenFamily Φ a₂
      have h1 := congrArg (L₁.presheaf.map (homOfLE inf_le_left : W ⟶ V ⊓ chartOpenFamily Φ a₁).op)
        (hcoord_spec V s a₁)
      have h2 := congrArg (L₁.presheaf.map
        (homOfLE (inf_le_inf_right (chartOpenFamily Φ a₂) inf_le_left :
          W ≤ V ⊓ chartOpenFamily Φ a₂)).op) (hcoord_spec V s a₂)
      have h3 := congrArg (L₁.presheaf.map
        (homOfLE (inf_le_inf inf_le_right le_rfl :
          W ≤ chartOpenFamily Φ a₁ ⊓ chartOpenFamily Φ a₂)).op) (hov_e a₁ a₂)
      rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h1 h2 h3
      have hL : Φ.algebraicRealization.presheaf.map (homOfLE inf_le_left : W ⟶ _).op
            (coord V s a₁) •
          L₁.presheaf.map (homOfLE (inf_le_left.trans inf_le_right) : W ⟶ _).op (e_loc a₁) =
          L₁.presheaf.map (homOfLE (inf_le_left.trans inf_le_left) : W ⟶ _).op s := h1
      have hR : Φ.algebraicRealization.presheaf.map
            (homOfLE (inf_le_inf_right (chartOpenFamily Φ a₂) inf_le_left) : W ⟶ _).op
            (coord V s a₂) •
          L₁.presheaf.map (homOfLE inf_le_right : W ⟶ _).op (e_loc a₂) =
          L₁.presheaf.map (homOfLE (inf_le_left.trans inf_le_left) : W ⟶ _).op s := h2
      have hov' : L₁.presheaf.map (homOfLE inf_le_right : W ⟶ _).op (e_loc a₂) =
          Φ.algebraicRealization.presheaf.map
            (homOfLE (inf_le_inf inf_le_right le_rfl) : W ⟶ _).op
            (g_ref.1 a₁ a₂ : Γ(Φ.algebraicRealization,
              chartOpenFamily Φ a₁ ⊓ chartOpenFamily Φ a₂)) •
          L₁.presheaf.map (homOfLE (inf_le_left.trans inf_le_right) : W ⟶ _).op (e_loc a₁) := h3
      change Φ.algebraicRealization.presheaf.map (homOfLE inf_le_left : W ⟶ _).op
            (coord V s a₁) •
          L₁.presheaf.map (homOfLE (inf_le_left.trans inf_le_right) : W ⟶ _).op (e_loc a₁) =
        (Φ.algebraicRealization.presheaf.map
            (homOfLE (inf_le_inf inf_le_right le_rfl) : W ⟶ _).op
            (g_ref.1 a₁ a₂ : Γ(Φ.algebraicRealization,
              chartOpenFamily Φ a₁ ⊓ chartOpenFamily Φ a₂)) *
          Φ.algebraicRealization.presheaf.map
            (homOfLE (inf_le_inf_right (chartOpenFamily Φ a₂) inf_le_left) : W ⟶ _).op
            (coord V s a₂)) •
          L₁.presheaf.map (homOfLE (inf_le_left.trans inf_le_right) : W ⟶ _).op (e_loc a₁)
      rw [mul_comm, mul_smul, ← hov', hR, ← hL]
  let φ : L₁ ⟶ gluedModuleOfCocycle (chartOpenFamily Φ) g_ref :=
    liftToGluedModule (chartOpenFamily Φ) g_ref coord
      (fun V s t a ↦ (hbij_e a (V ⊓ chartOpenFamily Φ a) (homOfLE inf_le_right)).1 <| by
        change coord V (s + t) a • _ = (coord V s a + coord V t a) • _
        rw [add_smul, hcoord_spec, hcoord_spec, hcoord_spec, map_add])
      (fun V r s a ↦ (hbij_e a (V ⊓ chartOpenFamily Φ a) (homOfLE inf_le_right)).1 <| by
        change coord V (r • s) a • _ = _ • _
        rw [mul_smul, hcoord_spec, hcoord_spec, Scheme.Modules.map_smul])
      (fun {V W} j s a ↦ (hbij_e a (W ⊓ chartOpenFamily Φ a) (homOfLE inf_le_right)).1 <| by
        change coord W _ a • _ = _ • _
        rw [hcoord_spec]
        have h1 := congrArg (L₁.presheaf.map
          (homOfLE (inf_le_inf_right (chartOpenFamily Φ a) j.le)).op) (hcoord_spec V s a)
        rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← ConcreteCategory.comp_apply, ← Functor.map_comp] at h1
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        exact h1.symm)
      hcoord_cocycle
  have hIso_φ : IsIso φ :=
    @Scheme.Modules.isIso_of_forall_exists_bijective_smul _ _ _ hL₁_inv φ fun x ↦ by
      obtain ⟨a₁, hxa⟩ := (isOpenCover_chartOpenFamily Φ).exists_mem x
      refine ⟨chartOpenFamily Φ a₁, hxa, e_loc a₁, fun W j ↦ ?_⟩
      have hφa : φ.app (chartOpenFamily Φ a₁) (e_loc a₁) =
          gluedBasisSection (chartOpenFamily Φ) g_ref a₁ := by
        apply gluedSection_ext (chartOpenFamily Φ); intro a₂
        rw [gluedSectionVal_liftToGluedModule_app, gluedSectionVal_gluedBasisSection]
        refine (hbij_e a₂ (chartOpenFamily Φ a₁ ⊓ chartOpenFamily Φ a₂) (homOfLE inf_le_right)).1 ?_
        change coord (chartOpenFamily Φ a₁) (e_loc a₁) a₂ •
            L₁.presheaf.map (homOfLE inf_le_right).op (e_loc a₂) =
          (Scheme.resUnits (le_of_eq (inf_comm (chartOpenFamily Φ a₁) (chartOpenFamily Φ a₂)))
            (g_ref.1 a₂ a₁) : Γ(Φ.algebraicRealization,
              chartOpenFamily Φ a₁ ⊓ chartOpenFamily Φ a₂)) •
            L₁.presheaf.map (homOfLE inf_le_right).op (e_loc a₂)
        rw [hcoord_spec]
        have hba := congrArg
          (L₁.presheaf.map (homOfLE (le_of_eq (inf_comm (chartOpenFamily Φ a₁)
            (chartOpenFamily Φ a₂)))).op) (hov_e a₂ a₁)
        have hba1 : L₁.presheaf.map (homOfLE (le_of_eq (inf_comm (chartOpenFamily Φ a₁)
            (chartOpenFamily Φ a₂)))).op (L₁.presheaf.map (homOfLE inf_le_right).op (e_loc a₁)) =
            L₁.presheaf.map (homOfLE inf_le_left).op (e_loc a₁) := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
        have hba2 : L₁.presheaf.map (homOfLE (le_of_eq (inf_comm (chartOpenFamily Φ a₁)
            (chartOpenFamily Φ a₂)))).op ((g_ref.1 a₂ a₁ : Γ(Φ.algebraicRealization,
              chartOpenFamily Φ a₂ ⊓ chartOpenFamily Φ a₁)) •
            L₁.presheaf.map (homOfLE inf_le_left).op (e_loc a₂)) =
            (Scheme.resUnits (le_of_eq (inf_comm (chartOpenFamily Φ a₁) (chartOpenFamily Φ a₂)))
              (g_ref.1 a₂ a₁) : Γ(Φ.algebraicRealization,
                chartOpenFamily Φ a₁ ⊓ chartOpenFamily Φ a₂)) •
            L₁.presheaf.map (homOfLE inf_le_right).op (e_loc a₂) := by
          rw [Scheme.Modules.map_smul, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
            Scheme.resUnits_coe]; rfl
        exact hba1.symm.trans (hba.trans hba2)
      rw [hφa]
      exact bijective_smul_gluedBasisSection (chartOpenFamily Φ) g_ref a₁ W j
  have hcoh : IsUnitCohomologous (chartOpenFamily Φ) (supportCocycle Φ ψ₀) g_ref :=
    isUnitCohomologous_supportCocycle_of_eq Φ ψ₀
      (fun σ ↦ projectiveSpaceRatioCharacter b (kOf ((coneIndexEquiv Φ).symm σ)) none)
      (fun σ x hx ↦ by
        have hle : σ.1 ≤ (projectiveSpaceMaximalCone b hi (kOf ((coneIndexEquiv Φ).symm σ))).1 := by
          have := hkOf ((coneIndexEquiv Φ).symm σ); rwa [Equiv.apply_symm_apply] at this
        exact hψ₀_eq _ x (hle hx))
      g_ref fun a₁ a₂ ↦ by
        dsimp only [g_ref]
        rw [characterCocycle_apply]
  obtain ⟨e_toric⟩ := (nonempty_iso_gluedInvertibleSheaf_iff (chartOpenFamily Φ)
    (isOpenCover_chartOpenFamily Φ) (supportCocycle Φ ψ₀) g_ref).mpr hcoh
  have hiso_glued :
      ((InvertibleSheaf.pullback (Fan.projectiveSpaceToProj b hi)).obj
          (projectiveSpaceTwistingSheaf (ι := ι) 1)).obj ≅
        (divisorLineBundle (Fan.projectiveSpace b hi) (Fan.isRegular_projectiveSpace b hi)
          ((Fan.projectiveSpace b hi).primeDivisor
            (projectiveSpaceRayEquiv b hi ‹Nonempty ι› none))).obj := by
    rw [divisorLineBundle_def, supportLineBundle_def]
    exact @asIso _ _ _ _ φ hIso_φ ≪≫ e_toric.symm
  exact ⟨hiso_glued⟩

/-- **Projective-space twisting-sheaf comparison (in `InvertibleSheaf`)**: for every `k : ℤ` and
every invariant Weil divisor `D : (Fan.projectiveSpace b hi).Ray →₀ ℤ` of total degree `k`,
the pullback of `𝒪_{Proj ℂ[X_j]}(k)` along `Fan.projectiveSpaceToProj b hi` is isomorphic in
`InvertibleSheaf (Fan.projectiveSpace b hi).algebraicRealization` to
`divisorLineBundle (Fan.projectiveSpace b hi) (Fan.isRegular_projectiveSpace b hi) D`. -/
theorem nonempty_pullback_twistingSheaf_iso_divisorLineBundle [Nonempty ι] (k : ℤ)
    (D : (Fan.projectiveSpace b hi).Ray →₀ ℤ) (hdeg : D.sum (fun _ a ↦ a) = k) :
    Nonempty ((InvertibleSheaf.pullback (Fan.projectiveSpaceToProj b hi)).obj
        (projectiveSpaceTwistingSheaf (ι := ι) k) ≅
      divisorLineBundle (Fan.projectiveSpace b hi) (Fan.isRegular_projectiveSpace b hi) D) := by
  let Φ := Fan.projectiveSpace b hi
  let hreg := Fan.isRegular_projectiveSpace b hi
  let hne : Nonempty Φ.cones := ⟨⟨⊥, bot_mem_projectiveSpace_cones b hi⟩⟩
  let D₀ := Φ.primeDivisor (projectiveSpaceRayEquiv b hi ‹Nonempty ι› none)
  suffices hcls :
      LineBundleClass.mk ((InvertibleSheaf.pullback (Fan.projectiveSpaceToProj b hi)).obj
        (projectiveSpaceTwistingSheaf (ι := ι) k)) =
      LineBundleClass.mk (divisorLineBundle Φ hreg D) by
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hcls
    exact ⟨ObjectProperty.isoMk (SheafOfModules.isInvertible Φ.algebraicRealization) e⟩
  have hpow : LineBundleClass.mk (projectiveSpaceTwistingSheaf (ι := ι) k) =
      (LineBundleClass.mk (projectiveSpaceTwistingSheaf (ι := ι) 1)) ^ k :=
    Proj.lineBundleClass_twistingSheaf_eq_zpow (SymmetricAlgebra.ι ℂ (Option ι → ℂ))
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ (Option ι → ℂ))
      (TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top ℂ (Option ι → ℂ) id (by simp)) k
  have h1 : LineBundleClass.pullback (Fan.projectiveSpaceToProj b hi)
        (LineBundleClass.mk (projectiveSpaceTwistingSheaf (ι := ι) 1)) =
      LineBundleClass.mk (divisorLineBundle Φ hreg D₀) :=
    (LineBundleClass.pullback_mk _ _).trans
      (LineBundleClass.mk_eq_mk_iff.mpr (pullback_twistingSheaf_one_iso_primeDivisor_none b hi))
  have hD_eq : Φ.toToricClassGroup D = k • Φ.toToricClassGroup D₀ := by
    apply (projectiveSpaceToricClassGroupEquivInt b hi).injective
    rw [map_zsmul, projectiveSpaceToricClassGroupEquivInt_toToricClassGroup,
      projectiveSpaceToricClassGroupEquivInt_toToricClassGroup, hdeg,
      show D₀.sum (fun _ a ↦ a) = 1 from by simp [D₀, Fan.primeDivisor_def], smul_eq_mul, mul_one]
  rw [← LineBundleClass.pullback_mk (Fan.projectiveSpaceToProj b hi)
    (projectiveSpaceTwistingSheaf k),
    hpow, ← LineBundleClass.pullbackHom_apply, map_zpow, LineBundleClass.pullbackHom_apply, h1]
  apply Additive.ofMul.injective
  have hpic := congrArg (toricClassGroupEquivPicard Φ hne hreg) hD_eq
  rw [map_zsmul, toricClassGroupEquivPicard_toToricClassGroup Φ hne hreg D,
    toricClassGroupEquivPicard_toToricClassGroup Φ hne hreg D₀] at hpic
  exact hpic.symm

/-- **Projective-space twisting-sheaf comparison (underlying `𝒪`-modules)**: for every `k : ℤ` and
every divisor `D` with total degree `k`,
`(Scheme.Modules.pullback (Fan.projectiveSpaceToProj b hi)).obj (Proj.twistingSheaf 𝒜 k) ≅`
`(divisorLineBundle (Fan.projectiveSpace b hi) (Fan.isRegular_projectiveSpace b hi) D).obj`. -/
theorem nonempty_pullback_twistingSheaf_obj_iso_divisorLineBundle_obj [Nonempty ι] (k : ℤ)
    (D : (Fan.projectiveSpace b hi).Ray →₀ ℤ) (hdeg : D.sum (fun _ a ↦ a) = k) :
    Nonempty ((Scheme.Modules.pullback (Fan.projectiveSpaceToProj b hi)).obj
        (Proj.twistingSheaf 𝒜 k) ≅
      (divisorLineBundle (Fan.projectiveSpace b hi)
        (Fan.isRegular_projectiveSpace b hi) D).obj) := by
  obtain ⟨e⟩ := nonempty_pullback_twistingSheaf_iso_divisorLineBundle b hi k D hdeg
  exact ⟨(SheafOfModules.isInvertible (Fan.projectiveSpace b hi).algebraicRealization).ι.mapIso e⟩

end WithBasis2

end ProjectiveSpaceTwistingSheaf

end PaperLib.AlgebraicGeometry.Toric

module

public import PaperLib.Topology.Surface.KleinBottle.Basic
public import PaperLib.Topology.Surface.KleinBottle.DoubleCover
public import PaperLib.Topology.Surface.KleinBottle.MoebiusDouble
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Wang

import PaperLib.AlgebraicTopology.Singular.WangSequence.Betti
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Geometry.Sphere.Circle

/-!
# Conjugacy Symmetries and Surface Witnesses for Mapping Tori

This module establishes conjugacy and circle orientation-reversal symmetries for mapping tori
`TauCeti.MappingTorus φ` on spaces, singular homology, and Betti numbers, together with concrete
two-torus and `TauCeti.KleinBottle` Betti-number and Euler-sum witnesses over `ℚ` and `ZMod 2`.

## Main declarations

* `TauCeti.MappingTorus.semiconjHomeomorph`, `TauCeti.MappingTorus.semiconjSingularHomologyIso`,
  `TauCeti.MappingTorus.wangInclusion_comp_semiconjSingularHomologyIso_hom`,
  `TauCeti.MappingTorus.conjSingularHomologyIso`,
  `TauCeti.MappingTorus.wangInclusion_comp_conjSingularHomologyIso_hom`,
  `TauCeti.MappingTorus.invSingularHomologyIso`,
  `TauCeti.MappingTorus.wangInclusion_comp_invSingularHomologyIso_hom`,
  `TauCeti.MappingTorus.bettiNumber_eq_of_semiconj`, `TauCeti.MappingTorus.bettiNumber_conj`,
  `TauCeti.MappingTorus.bettiNumber_inv`: conjugacy and orientation-reversal symmetries.
* `TauCeti.MappingTorus.homologyMap_monodromyChainMap_circleInvHomeomorph`,
  `TauCeti.MappingTorus.bettiNumber_refl_circle_zero`,
  `TauCeti.MappingTorus.bettiNumber_refl_circle_one`,
  `TauCeti.MappingTorus.bettiNumber_refl_circle_two`,
  `TauCeti.MappingTorus.alternating_sum_bettiNumber_refl_circle`,
  `TauCeti.MappingTorus.bettiNumber_rat_kleinBottle_zero`,
  `TauCeti.MappingTorus.bettiNumber_rat_kleinBottle_one`,
  `TauCeti.MappingTorus.bettiNumber_rat_kleinBottle_two`,
  `TauCeti.MappingTorus.alternating_sum_bettiNumber_rat_kleinBottle`,
  `TauCeti.MappingTorus.bettiNumber_zmod_two_kleinBottle_zero`,
  `TauCeti.MappingTorus.bettiNumber_zmod_two_kleinBottle_one`,
  `TauCeti.MappingTorus.bettiNumber_zmod_two_kleinBottle_two`,
  `TauCeti.MappingTorus.alternating_sum_bettiNumber_zmod_two_kleinBottle`: two-torus and
  `TauCeti.KleinBottle` witnesses over `ℚ` and `ZMod 2`.
-/

public section

open AlgebraicTopology CategoryTheory Limits HomologicalComplex

universe w v u

namespace TauCeti.MappingTorus

section Symmetries

variable {F G : Type w} [TopologicalSpace F] [TopologicalSpace G]

/-- A homeomorphism `θ : F ≃ₜ G` semiconjugating `φ : F ≃ₜ F` to `ψ : G ≃ₜ G` (`θ ∘ φ = ψ ∘ θ`)
induces a canonical homeomorphism `MappingTorus φ ≃ₜ MappingTorus ψ`. -/
def semiconjHomeomorph (φ : F ≃ₜ F) (ψ : G ≃ₜ G) (θ : F ≃ₜ G)
    (hθ : Function.Semiconj θ φ ψ) : MappingTorus φ ≃ₜ MappingTorus ψ where
  toFun := map φ ψ ⟨θ, θ.continuous⟩ hθ
  invFun := map ψ φ ⟨θ.symm, θ.symm.continuous⟩ (hθ.inverse_left θ.left_inv θ.right_inv)
  left_inv z := by
    obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ z
    change map ψ φ ⟨θ.symm, θ.symm.continuous⟩ (hθ.inverse_left θ.left_inv θ.right_inv)
      (map φ ψ ⟨θ, θ.continuous⟩ hθ (mk φ x t)) = mk φ x t
    rw [map_mk, map_mk]; simp
  right_inv z := by
    obtain ⟨⟨y, t⟩, rfl⟩ := mk_surjective ψ z
    change map φ ψ ⟨θ, θ.continuous⟩ hθ
      (map ψ φ ⟨θ.symm, θ.symm.continuous⟩ (hθ.inverse_left θ.left_inv θ.right_inv)
        (mk ψ y t)) = mk ψ y t
    rw [map_mk, map_mk]; simp
  continuous_toFun := (map _ _ _ _).continuous
  continuous_invFun := (map _ _ _ _).continuous

/-- Definitional characterization of `semiconjHomeomorph` via `MappingTorus.map`. -/
theorem semiconjHomeomorph_def (φ : F ≃ₜ F) (ψ : G ≃ₜ G) (θ : F ≃ₜ G)
    (hθ : Function.Semiconj θ φ ψ) :
    ⇑(semiconjHomeomorph φ ψ θ hθ) = ⇑(map φ ψ ⟨θ, θ.continuous⟩ hθ) := (rfl)

/-- Action of `semiconjHomeomorph` on a quotient point `mk φ x t`. -/
@[simp, grind =] theorem semiconjHomeomorph_apply_mk (φ : F ≃ₜ F) (ψ : G ≃ₜ G) (θ : F ≃ₜ G)
    (hθ : Function.Semiconj θ φ ψ) (x : F) (t : ℝ) :
    semiconjHomeomorph φ ψ θ hθ (mk φ x t) = mk ψ (θ x) t := by
  rw [semiconjHomeomorph_def, map_mk]; rfl

/-- Action of the inverse of `semiconjHomeomorph` on a quotient point `mk ψ y t`. -/
@[simp, grind =] theorem semiconjHomeomorph_symm_apply_mk (φ : F ≃ₜ F) (ψ : G ≃ₜ G) (θ : F ≃ₜ G)
    (hθ : Function.Semiconj θ φ ψ) (y : G) (t : ℝ) :
    (semiconjHomeomorph φ ψ θ hθ).symm (mk ψ y t) = mk φ (θ.symm y) t := by
  change map ψ φ ⟨θ.symm, θ.symm.continuous⟩ (hθ.inverse_left θ.left_inv θ.right_inv)
    (mk ψ y t) = mk φ (θ.symm y) t
  rw [map_mk]; rfl

/-- Compatibility of `semiconjHomeomorph` with the canonical fiber inclusions `incl`. -/
@[grind =] theorem semiconjHomeomorph_incl (φ : F ≃ₜ F) (ψ : G ≃ₜ G) (θ : F ≃ₜ G)
    (hθ : Function.Semiconj θ φ ψ) (x : F) :
    semiconjHomeomorph φ ψ θ hθ (incl φ x) = incl ψ (θ x) := by
  rw [incl_apply, incl_apply, semiconjHomeomorph_apply_mk]

/-- `semiconjHomeomorph` commutes with the circle bundle projections `proj`. -/
@[simp, grind =] theorem proj_semiconjHomeomorph (φ : F ≃ₜ F) (ψ : G ≃ₜ G) (θ : F ≃ₜ G)
    (hθ : Function.Semiconj θ φ ψ) (z : MappingTorus φ) :
    proj ψ (semiconjHomeomorph φ ψ θ hθ z) = proj φ z := by
  obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ z; simp

/-- `semiconjHomeomorph` for the identity homeomorphism `Homeomorph.refl F` is the identity on
`MappingTorus φ`. -/
@[simp, grind =] theorem semiconjHomeomorph_refl (φ : F ≃ₜ F)
    (h : Function.Semiconj (Homeomorph.refl F) φ φ := fun _ ↦ rfl) :
    semiconjHomeomorph φ φ (Homeomorph.refl F) h = Homeomorph.refl (MappingTorus φ) := by
  ext z; obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ z
  exact semiconjHomeomorph_apply_mk φ φ (Homeomorph.refl F) h x t

/-- Functorial composition of `semiconjHomeomorph` along composed conjugating homeomorphisms. -/
@[simp, grind =] theorem semiconjHomeomorph_trans {H : Type w} [TopologicalSpace H]
    (φ : F ≃ₜ F) (ψ : G ≃ₜ G) (χ : H ≃ₜ H) (θ₁ : F ≃ₜ G) (θ₂ : G ≃ₜ H)
    (h₁ : Function.Semiconj θ₁ φ ψ) (h₂ : Function.Semiconj θ₂ ψ χ)
    (h₁₂ : Function.Semiconj (θ₁.trans θ₂) φ χ := h₂.comp_left h₁) :
    (semiconjHomeomorph φ ψ θ₁ h₁).trans (semiconjHomeomorph ψ χ θ₂ h₂) =
      semiconjHomeomorph φ χ (θ₁.trans θ₂) h₁₂ := by
  ext z; obtain ⟨⟨x, t⟩, rfl⟩ := mk_surjective φ z
  simp only [Homeomorph.trans_apply, semiconjHomeomorph_apply_mk]

section HomologySymmetries

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- The singular homology isomorphism `H_n(T_φ; R) ≅ H_n(T_ψ; R)` induced by a conjugating
homeomorphism `θ : F ≃ₜ G` satisfying `Function.Semiconj θ φ ψ`. -/
noncomputable def semiconjSingularHomologyIso (φ : F ≃ₜ F) (ψ : G ≃ₜ G) (θ : F ≃ₜ G)
    (hθ : Function.Semiconj θ φ ψ) (n : ℕ) :
    ((singularHomologyFunctor A n).obj R).obj (TopCat.of (MappingTorus φ)) ≅
      ((singularHomologyFunctor A n).obj R).obj (TopCat.of (MappingTorus ψ)) :=
  ((singularHomologyFunctor A n).obj R).mapIso (TopCat.isoOfHomeo (semiconjHomeomorph φ ψ θ hθ))

/-- Definitional characterization of `semiconjSingularHomologyIso`. -/
theorem semiconjSingularHomologyIso_def (φ : F ≃ₜ F) (ψ : G ≃ₜ G) (θ : F ≃ₜ G)
    (hθ : Function.Semiconj θ φ ψ) (n : ℕ) :
    semiconjSingularHomologyIso R φ ψ θ hθ n =
      ((singularHomologyFunctor A n).obj R).mapIso
        (TopCat.isoOfHomeo (semiconjHomeomorph φ ψ θ hθ)) := (rfl)

/-- Forward morphism of `semiconjSingularHomologyIso`. -/
@[simp, grind =] theorem semiconjSingularHomologyIso_hom (φ : F ≃ₜ F) (ψ : G ≃ₜ G) (θ : F ≃ₜ G)
    (hθ : Function.Semiconj θ φ ψ) (n : ℕ) :
    (semiconjSingularHomologyIso R φ ψ θ hθ n).hom =
      ((singularHomologyFunctor A n).obj R).map
        (TopCat.ofHom ⟨semiconjHomeomorph φ ψ θ hθ,
          (semiconjHomeomorph φ ψ θ hθ).continuous⟩) := (rfl)

/-- Inverse morphism of `semiconjSingularHomologyIso`. -/
@[simp, grind =] theorem semiconjSingularHomologyIso_inv (φ : F ≃ₜ F) (ψ : G ≃ₜ G) (θ : F ≃ₜ G)
    (hθ : Function.Semiconj θ φ ψ) (n : ℕ) :
    (semiconjSingularHomologyIso R φ ψ θ hθ n).inv =
      ((singularHomologyFunctor A n).obj R).map
        (TopCat.ofHom ⟨(semiconjHomeomorph φ ψ θ hθ).symm,
          (semiconjHomeomorph φ ψ θ hθ).symm.continuous⟩) := by rfl

/-- `semiconjSingularHomologyIso` for `Homeomorph.refl F` is `Iso.refl`. -/
@[simp, grind =] theorem semiconjSingularHomologyIso_refl (φ : F ≃ₜ F)
    (h : Function.Semiconj (Homeomorph.refl F) φ φ := fun _ ↦ rfl) (n : ℕ) :
    semiconjSingularHomologyIso R φ φ (Homeomorph.refl F) h n = Iso.refl _ := by
  ext; rw [semiconjSingularHomologyIso_hom, Iso.refl_hom, semiconjHomeomorph_refl φ h]
  exact ((singularHomologyFunctor A n).obj R).map_id _

/-- Functorial composition of `semiconjSingularHomologyIso` along composed conjugacies. -/
@[simp, grind =] theorem semiconjSingularHomologyIso_trans {H : Type w} [TopologicalSpace H]
    (φ : F ≃ₜ F) (ψ : G ≃ₜ G) (χ : H ≃ₜ H) (θ₁ : F ≃ₜ G) (θ₂ : G ≃ₜ H)
    (h₁ : Function.Semiconj θ₁ φ ψ) (h₂ : Function.Semiconj θ₂ ψ χ)
    (h₁₂ : Function.Semiconj (θ₁.trans θ₂) φ χ := h₂.comp_left h₁) (n : ℕ) :
    (semiconjSingularHomologyIso R φ ψ θ₁ h₁ n).trans
        (semiconjSingularHomologyIso R ψ χ θ₂ h₂ n) =
      semiconjSingularHomologyIso R φ χ (θ₁.trans θ₂) h₁₂ n := by
  ext; rw [Iso.trans_hom, semiconjSingularHomologyIso_hom, semiconjSingularHomologyIso_hom,
    semiconjSingularHomologyIso_hom, ← Functor.map_comp,
    ← semiconjHomeomorph_trans φ ψ χ θ₁ θ₂ h₁ h₂ h₁₂]; rfl

/-- Compatibility of `semiconjSingularHomologyIso` with the fiber inclusions `wangInclusion`. -/
@[reassoc]
theorem wangInclusion_comp_semiconjSingularHomologyIso_hom (φ : F ≃ₜ F) (ψ : G ≃ₜ G) (θ : F ≃ₜ G)
    (hθ : Function.Semiconj θ φ ψ) (n : ℕ) :
    wangInclusion φ R n ≫ (semiconjSingularHomologyIso R φ ψ θ hθ n).hom =
      ((singularHomologyFunctor A n).obj R).map (TopCat.ofHom ⟨θ, θ.continuous⟩) ≫
        wangInclusion ψ R n := by
  rw [wangInclusion_def, wangInclusion_def, semiconjSingularHomologyIso_hom,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 1; ext x; exact semiconjHomeomorph_incl φ ψ θ hθ x

/-- The singular homology isomorphism `H_n(T_{ψ⁻¹ ∘ φ ∘ ψ}; R) ≅ H_n(T_φ; R)` induced by
`PaperLib.MappingTorus.conjHomeomorph φ ψ`. -/
noncomputable def conjSingularHomologyIso (φ : F ≃ₜ F) (ψ : F ≃ₜ G) (n : ℕ) :
    ((singularHomologyFunctor A n).obj R).obj
        (TopCat.of (MappingTorus (ψ.symm.trans (φ.trans ψ)))) ≅
      ((singularHomologyFunctor A n).obj R).obj (TopCat.of (MappingTorus φ)) :=
  ((singularHomologyFunctor A n).obj R).mapIso
    (TopCat.isoOfHomeo (PaperLib.MappingTorus.conjHomeomorph φ ψ))

/-- Definitional characterization of `conjSingularHomologyIso`. -/
theorem conjSingularHomologyIso_def (φ : F ≃ₜ F) (ψ : F ≃ₜ G) (n : ℕ) :
    conjSingularHomologyIso R φ ψ n =
      ((singularHomologyFunctor A n).obj R).mapIso
        (TopCat.isoOfHomeo (PaperLib.MappingTorus.conjHomeomorph φ ψ)) := (rfl)

/-- Forward morphism of `conjSingularHomologyIso`. -/
@[simp, grind =] theorem conjSingularHomologyIso_hom (φ : F ≃ₜ F) (ψ : F ≃ₜ G) (n : ℕ) :
    (conjSingularHomologyIso R φ ψ n).hom =
      ((singularHomologyFunctor A n).obj R).map
        (TopCat.ofHom ⟨PaperLib.MappingTorus.conjHomeomorph φ ψ,
          (PaperLib.MappingTorus.conjHomeomorph φ ψ).continuous⟩) := (rfl)

/-- Inverse morphism of `conjSingularHomologyIso`. -/
@[simp, grind =] theorem conjSingularHomologyIso_inv (φ : F ≃ₜ F) (ψ : F ≃ₜ G) (n : ℕ) :
    (conjSingularHomologyIso R φ ψ n).inv =
      ((singularHomologyFunctor A n).obj R).map
        (TopCat.ofHom ⟨(PaperLib.MappingTorus.conjHomeomorph φ ψ).symm,
          (PaperLib.MappingTorus.conjHomeomorph φ ψ).symm.continuous⟩) := by rfl

/-- Compatibility of `conjSingularHomologyIso` with the fiber inclusions `wangInclusion`. -/
@[reassoc]
theorem wangInclusion_comp_conjSingularHomologyIso_hom (φ : F ≃ₜ F) (ψ : F ≃ₜ G) (n : ℕ) :
    wangInclusion (ψ.symm.trans (φ.trans ψ)) R n ≫ (conjSingularHomologyIso R φ ψ n).hom =
      ((singularHomologyFunctor A n).obj R).map (TopCat.ofHom ⟨ψ.symm, ψ.symm.continuous⟩) ≫
        wangInclusion φ R n := by
  rw [wangInclusion_def, wangInclusion_def, conjSingularHomologyIso_hom,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 1; ext y; exact PaperLib.MappingTorus.conjHomeomorph_incl φ ψ y

/-- The singular homology isomorphism `H_n(T_{φ⁻¹}; R) ≅ H_n(T_φ; R)` induced by the circle
orientation-reversal homeomorphism `PaperLib.MappingTorus.invHomeomorph φ`. -/
noncomputable def invSingularHomologyIso (φ : F ≃ₜ F) (n : ℕ) :
    ((singularHomologyFunctor A n).obj R).obj (TopCat.of (MappingTorus φ⁻¹)) ≅
      ((singularHomologyFunctor A n).obj R).obj (TopCat.of (MappingTorus φ)) :=
  ((singularHomologyFunctor A n).obj R).mapIso
    (TopCat.isoOfHomeo (PaperLib.MappingTorus.invHomeomorph φ))

/-- Definitional characterization of `invSingularHomologyIso`. -/
theorem invSingularHomologyIso_def (φ : F ≃ₜ F) (n : ℕ) :
    invSingularHomologyIso R φ n =
      ((singularHomologyFunctor A n).obj R).mapIso
        (TopCat.isoOfHomeo (PaperLib.MappingTorus.invHomeomorph φ)) := (rfl)

/-- Forward morphism of `invSingularHomologyIso`. -/
@[simp, grind =] theorem invSingularHomologyIso_hom (φ : F ≃ₜ F) (n : ℕ) :
    (invSingularHomologyIso R φ n).hom =
      ((singularHomologyFunctor A n).obj R).map
        (TopCat.ofHom ⟨PaperLib.MappingTorus.invHomeomorph φ,
          (PaperLib.MappingTorus.invHomeomorph φ).continuous⟩) := (rfl)

/-- Inverse morphism of `invSingularHomologyIso`. -/
@[simp, grind =] theorem invSingularHomologyIso_inv (φ : F ≃ₜ F) (n : ℕ) :
    (invSingularHomologyIso R φ n).inv =
      ((singularHomologyFunctor A n).obj R).map
        (TopCat.ofHom ⟨(PaperLib.MappingTorus.invHomeomorph φ).symm,
          (PaperLib.MappingTorus.invHomeomorph φ).symm.continuous⟩) := by rfl

/-- `invSingularHomologyIso` commutes directly with the fiber inclusions `wangInclusion`. -/
@[reassoc, grind =]
theorem wangInclusion_comp_invSingularHomologyIso_hom (φ : F ≃ₜ F) (n : ℕ) :
    wangInclusion φ⁻¹ R n ≫ (invSingularHomologyIso R φ n).hom = wangInclusion φ R n := by
  rw [wangInclusion_def, wangInclusion_def, invSingularHomologyIso_hom, ← Functor.map_comp]
  congr 1; ext x; exact PaperLib.MappingTorus.invHomeomorph_incl φ x

end HomologySymmetries

section BettiSymmetries

variable (K : Type w) [DivisionRing K]

/-- Semiconjugating monodromies by a homeomorphism preserves singular Betti numbers. -/
theorem bettiNumber_eq_of_semiconj (φ : F ≃ₜ F) (ψ : G ≃ₜ G) (θ : F ≃ₜ G)
    (hθ : Function.Semiconj θ φ ψ) (n : ℕ) :
    TauCeti.bettiNumber K (MappingTorus φ) n = TauCeti.bettiNumber K (MappingTorus ψ) n :=
  (semiconjHomeomorph φ ψ θ hθ).toHomotopyEquiv.bettiNumber_eq K n

/-- Conjugating a monodromy `φ` by a homeomorphism `ψ` preserves singular Betti numbers. -/
@[simp] theorem bettiNumber_conj (φ : F ≃ₜ F) (ψ : F ≃ₜ G) (n : ℕ) :
    TauCeti.bettiNumber K (MappingTorus (ψ.symm.trans (φ.trans ψ))) n =
      TauCeti.bettiNumber K (MappingTorus φ) n :=
  (PaperLib.MappingTorus.conjHomeomorph φ ψ).toHomotopyEquiv.bettiNumber_eq K n

/-- Replacing a monodromy `φ` by its inverse `φ⁻¹` preserves singular Betti numbers. -/
@[simp] theorem bettiNumber_inv (φ : F ≃ₜ F) (n : ℕ) :
    TauCeti.bettiNumber K (MappingTorus φ⁻¹) n = TauCeti.bettiNumber K (MappingTorus φ) n :=
  (PaperLib.MappingTorus.invHomeomorph φ).toHomotopyEquiv.bettiNumber_eq K n

end BettiSymmetries

end Symmetries

section CircleWitnesses

private noncomputable def topCatSphereOneIsoCircle : TopCat.sphere.{0} 1 ≅ TopCat.of Circle :=
  TopCat.isoOfHomeo (Homeomorph.ulift.trans TauCeti.EuclideanSpace.sphereHomeomorphCircle)

private instance finite_singularHomology_circle (K : Type) [DivisionRing K] (q : ℕ) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) q).obj
      (ModuleCat.of K K)).obj (TopCat.of Circle)) :=
  Module.Finite.equiv (((singularHomologyFunctor (ModuleCat.{0} K) q).obj
    (ModuleCat.of K K)).mapIso topCatSphereOneIsoCircle).toLinearEquiv

private lemma finrank_homology_circle (K : Type) [DivisionRing K] (q : ℕ) :
    Module.finrank K ((((singularChainComplexFunctor (ModuleCat.{0} K)).obj
      (ModuleCat.of K K)).obj (TopCat.of Circle)).homology q) =
      (if q = 1 then 1 else 0) + (if q = 0 then 1 else 0) := by
  have heq : Module.finrank K ((((singularChainComplexFunctor (ModuleCat.{0} K)).obj
      (ModuleCat.of K K)).obj (TopCat.of Circle)).homology q) =
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) q).obj
        (ModuleCat.of K K)).obj (TopCat.of Circle)) := rfl
  rw [heq, ← (((singularHomologyFunctor (ModuleCat.{0} K) q).obj
      (ModuleCat.of K K)).mapIso topCatSphereOneIsoCircle).toLinearEquiv.finrank_eq,
    ModuleCat.finrank_singularHomology_sphere (ModuleCat.of K K) 1 q, Module.finrank_self]

private lemma bettiNumber_circle (K : Type) [DivisionRing K] (q : ℕ) :
    TauCeti.bettiNumber K Circle q = (if q = 1 then 1 else 0) + (if q = 0 then 1 else 0) := by
  rw [TauCeti.bettiNumber_def]; exact finrank_homology_circle K q

private lemma isZero_singularHomology_circle_of_gt_one {A : Type u} [Category.{v} A]
    [HasCoproducts.{0} A] [Abelian A] (R : A) {q : ℕ} (hq : q > 1) :
    IsZero (((singularHomologyFunctor A q).obj R).obj (TopCat.of Circle)) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  exact (TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne R (by omega)).of_iso
    (((singularHomologyFunctor A (m + 1)).obj R).mapIso topCatSphereOneIsoCircle).symm

/-- The circle inversion `TauCeti.circleInvHomeomorph` (`z ↦ z⁻¹`) acts as `-𝟙` on
`H_1(Circle; R)` for any coefficient object `R` in an abelian category with small coproducts. -/
theorem homologyMap_monodromyChainMap_circleInvHomeomorph {A : Type u} [Category.{v} A]
    [HasCoproducts.{0} A] [Abelian A] (R : A) :
    homologyMap (monodromyChainMap TauCeti.circleInvHomeomorph R) 1 = -𝟙 _ := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : E := EuclideanSpace.single 1 (1 : ℝ)
  have he₁ : e₁ ≠ 0 := fun h ↦ by
    have h1 : e₁.ofLp 1 = 0 := by rw [h]; rfl
    simp [e₁, EuclideanSpace.single] at h1
  let reflMap : TopCat.of (Metric.sphere (0 : E) 1) ⟶ TopCat.of (Metric.sphere (0 : E) 1) :=
    TopCat.ofHom ⟨(ℝ ∙ e₁)ᗮ.reflection.toLinearIsometry.unitSphereMap,
      (ℝ ∙ e₁)ᗮ.reflection.toLinearIsometry.continuous_unitSphereMap⟩
  let e : TopCat.of (Metric.sphere (0 : E) 1) ≅ TopCat.of Circle :=
    TopCat.isoOfHomeo TauCeti.EuclideanSpace.sphereHomeomorphCircle
  have hcomm : e.hom ≫ TopCat.ofHom ⟨TauCeti.circleInvHomeomorph,
      TauCeti.circleInvHomeomorph.continuous⟩ = reflMap ≫ e.hom :=
    TopCat.ext fun x ↦ Subtype.ext <| by
    change ((TauCeti.circleInvHomeomorph (TauCeti.EuclideanSpace.sphereHomeomorphCircle x) :
        Circle) : ℂ) = (TauCeti.EuclideanSpace.sphereHomeomorphCircle (reflMap x) : ℂ)
    rw [TauCeti.circleInvHomeomorph_apply, Circle.coe_inv_eq_conj,
      TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply,
      TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply]
    have hx_refl : (reflMap x : E) = (ℝ ∙ e₁)ᗮ.reflection (x : E) :=
      LinearIsometry.coe_unitSphereMap_apply _ x
    have hx_decomp : (x : E) = (x : E).ofLp 0 • e₀ + (x : E).ofLp 1 • e₁ := by
      apply WithLp.ofLp_injective; ext j
      rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]
      fin_cases j <;> simp [e₀, e₁, EuclideanSpace.single]
    have he₀_mem : e₀ ∈ (ℝ ∙ e₁)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      change inner ℝ (EuclideanSpace.single 1 (1 : ℝ)) (EuclideanSpace.single 0 (1 : ℝ)) = 0
      rw [EuclideanSpace.inner_single_left]; simp
    have hrefl_pt : (ℝ ∙ e₁)ᗮ.reflection (x : E) = (x : E).ofLp 0 • e₀ - (x : E).ofLp 1 • e₁ := by
      conv_lhs => rw [hx_decomp]
      rw [map_add, map_smul, map_smul, Submodule.reflection_mem_subspace_eq_self he₀_mem,
        Submodule.reflection_orthogonalComplement_singleton_eq_neg, smul_neg, sub_eq_add_neg]
    have h0 : ((x : E).ofLp 0 • e₀ - (x : E).ofLp 1 • e₁).ofLp 0 = (x : E).ofLp 0 := by
      rw [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_smul]; simp [e₀, e₁, EuclideanSpace.single]
    have h1 : ((x : E).ofLp 0 • e₀ - (x : E).ofLp 1 • e₁).ofLp 1 = -(x : E).ofLp 1 := by
      rw [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_smul]; simp [e₀, e₁, EuclideanSpace.single]
    rw [hx_refl, hrefl_pt]; apply Complex.ext
    · simpa [Complex.orthonormalBasisOneI] using h0.symm
    · simpa [Complex.orthonormalBasisOneI] using h1.symm
  have hrefl_red := TauCeti.reducedSingularHomologyFunctor_map_reflection_unitSphereMap R
    (show Module.finrank ℝ E = 1 + 1 by simp [E]) he₁
  have hnat := (TauCeti.reducedSingularHomologySuccIso R 0).hom.naturality reflMap
  rw [hrefl_red, Preadditive.neg_comp, Category.id_comp] at hnat
  have hrefl : ((singularHomologyFunctor A 1).obj R).map reflMap = -𝟙 _ := by
    rw [← cancel_epi ((TauCeti.reducedSingularHomologySuccIso R 0).hom.app _), ← hnat,
      Preadditive.comp_neg, Category.comp_id]
  rw [monodromyChainMap_def]
  change ((singularHomologyFunctor A 1).obj R).map
    (TopCat.ofHom (⟨TauCeti.circleInvHomeomorph,
      TauCeti.circleInvHomeomorph.continuous⟩ : C(Circle, Circle))) = -𝟙 _
  rw [← cancel_epi (((singularHomologyFunctor A 1).obj R).map e.hom), ← Functor.map_comp,
    hcomm, Functor.map_comp, hrefl, Preadditive.neg_comp, Preadditive.comp_neg,
    Category.id_comp, Category.comp_id]

/-- For the trivial monodromy `Homeomorph.refl Circle`, the two-torus mapping torus has rational
Betti number `b_0 = 1`. -/
@[simp, grind =] theorem bettiNumber_refl_circle_zero :
    TauCeti.bettiNumber ℚ (MappingTorus (Homeomorph.refl Circle)) 0 = 1 := by
  rw [bettiNumber_zero_of_homotopic_id (Homeomorph.refl Circle) (ContinuousMap.Homotopic.refl _),
    bettiNumber_circle]; decide

/-- For the trivial monodromy `Homeomorph.refl Circle`, the two-torus mapping torus has rational
Betti number `b_1 = 2`. -/
@[simp, grind =] theorem bettiNumber_refl_circle_one :
    TauCeti.bettiNumber ℚ (MappingTorus (Homeomorph.refl Circle)) 1 = 2 := by
  rw [bettiNumber_succ_of_homotopic_id (Homeomorph.refl Circle) 0 (ContinuousMap.Homotopic.refl _),
    bettiNumber_circle, bettiNumber_circle]; decide

/-- For the trivial monodromy `Homeomorph.refl Circle`, the two-torus mapping torus has rational
Betti number `b_2 = 1`. -/
@[simp, grind =] theorem bettiNumber_refl_circle_two :
    TauCeti.bettiNumber ℚ (MappingTorus (Homeomorph.refl Circle)) 2 = 1 := by
  rw [bettiNumber_succ_of_homotopic_id (Homeomorph.refl Circle) 1 (ContinuousMap.Homotopic.refl _),
    bettiNumber_circle, bettiNumber_circle]; decide

/-- Alternating Betti sum `b_0 - b_1 + b_2 = 0` for the trivial mapping torus on `Circle`. -/
theorem alternating_sum_bettiNumber_refl_circle :
    ∑ k ∈ Finset.range 3,
      (-1 : ℤ) ^ k * (TauCeti.bettiNumber ℚ (MappingTorus (Homeomorph.refl Circle)) k : ℤ) = 0 :=
  (alternating_sum_bettiNumber_eq_zero (K := ℚ) (Homeomorph.refl Circle)
    (N := 1) (finite_singularHomology_circle ℚ)
    (fun _ hq ↦ isZero_singularHomology_circle_of_gt_one _ hq)).2.2

/-- The topological Klein bottle `TauCeti.KleinBottle` has rational Betti number `b_0 = 1`. -/
@[simp, grind =] theorem bettiNumber_rat_kleinBottle_zero :
    TauCeti.bettiNumber ℚ TauCeti.KleinBottle 0 = 1 := by
  rw [bettiNumber_zero_of_monodromy_eq_id TauCeti.circleInvHomeomorph
    (homologyMap_monodromyChainMap_zero TauCeti.circleInvHomeomorph _),
    bettiNumber_circle]; decide

private lemma ker_wang_kleinBottle_rat_one :
    LinearMap.ker (LinearMap.id -
      (homologyMap (monodromyChainMap TauCeti.circleInvHomeomorph (ModuleCat.of ℚ ℚ)) 1).hom) =
      ⊥ := by
  rw [homologyMap_monodromyChainMap_circleInvHomeomorph (ModuleCat.of ℚ ℚ),
    ModuleCat.hom_neg, ModuleCat.hom_id, sub_neg_eq_add]
  ext x
  simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, Submodule.mem_bot]
  exact ⟨fun hx ↦ (smul_eq_zero.mp ((two_smul ℚ x).trans hx)).resolve_left (by norm_num),
    fun hx ↦ by rw [hx, add_zero]⟩

/-- The topological Klein bottle `TauCeti.KleinBottle` has rational Betti number `b_1 = 1`. -/
@[simp, grind =] theorem bettiNumber_rat_kleinBottle_one :
    TauCeti.bettiNumber ℚ TauCeti.KleinBottle 1 = 1 := by
  rw [bettiNumber_succ TauCeti.circleInvHomeomorph 0, ker_wang_kleinBottle_rat_one,
    homologyMap_monodromyChainMap_zero TauCeti.circleInvHomeomorph _,
    ModuleCat.hom_id, sub_self, LinearMap.ker_zero, finrank_bot, finrank_top, zero_add,
    finrank_homology_circle]; decide

private lemma subsingleton_homology_circle_two (K : Type) [DivisionRing K] :
    Subsingleton ((((singularChainComplexFunctor (ModuleCat.{0} K)).obj
      (ModuleCat.of K K)).obj (TopCat.of Circle)).homology 2) :=
  ModuleCat.isZero_iff_subsingleton.mp
    (isZero_singularHomology_circle_of_gt_one (ModuleCat.of K K) (by omega))

/-- The topological Klein bottle `TauCeti.KleinBottle` has rational Betti number `b_2 = 0`. -/
@[simp, grind =] theorem bettiNumber_rat_kleinBottle_two :
    TauCeti.bettiNumber ℚ TauCeti.KleinBottle 2 = 0 := by
  have := subsingleton_homology_circle_two ℚ
  rw [bettiNumber_succ TauCeti.circleInvHomeomorph 1, ker_wang_kleinBottle_rat_one,
    finrank_bot, add_zero]
  exact Module.finrank_zero_of_subsingleton

/-- Alternating Betti sum `b_0 - b_1 + b_2 = 1 - 1 + 0 = 0` for `TauCeti.KleinBottle` over `ℚ`. -/
theorem alternating_sum_bettiNumber_rat_kleinBottle :
    ∑ k ∈ Finset.range 3,
      (-1 : ℤ) ^ k * (TauCeti.bettiNumber ℚ TauCeti.KleinBottle k : ℤ) = 0 :=
  (alternating_sum_bettiNumber_eq_zero (K := ℚ) TauCeti.circleInvHomeomorph
    (N := 1) (finite_singularHomology_circle ℚ)
    (fun _ hq ↦ isZero_singularHomology_circle_of_gt_one _ hq)).2.2

private lemma ker_wang_kleinBottle_zmod2_one :
    LinearMap.ker (LinearMap.id -
      (homologyMap (monodromyChainMap TauCeti.circleInvHomeomorph
        (ModuleCat.of (ZMod 2) (ZMod 2))) 1).hom) = ⊤ := by
  rw [homologyMap_monodromyChainMap_circleInvHomeomorph (ModuleCat.of (ZMod 2) (ZMod 2)),
    ModuleCat.hom_neg, ModuleCat.hom_id, sub_neg_eq_add]
  ext x; simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, Submodule.mem_top,
    iff_true]
  rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod 2) 2 x, (by decide : ((2 : ℕ) : ZMod 2) = 0),
    zero_smul]

/-- Over `ZMod 2`, `TauCeti.KleinBottle` has `b_0 = 1`. -/
@[simp, grind =] theorem bettiNumber_zmod_two_kleinBottle_zero :
    TauCeti.bettiNumber (ZMod 2) TauCeti.KleinBottle 0 = 1 := by
  rw [bettiNumber_zero_of_monodromy_eq_id TauCeti.circleInvHomeomorph
    (homologyMap_monodromyChainMap_zero TauCeti.circleInvHomeomorph _),
    bettiNumber_circle]; decide

/-- Over `ZMod 2`, `TauCeti.KleinBottle` has `b_1 = 2` (in contrast to `b_1 = 1` over `ℚ`). -/
@[simp, grind =] theorem bettiNumber_zmod_two_kleinBottle_one :
    TauCeti.bettiNumber (ZMod 2) TauCeti.KleinBottle 1 = 2 := by
  rw [bettiNumber_succ TauCeti.circleInvHomeomorph 0, ker_wang_kleinBottle_zmod2_one,
    homologyMap_monodromyChainMap_zero TauCeti.circleInvHomeomorph _,
    ModuleCat.hom_id, sub_self, LinearMap.ker_zero, finrank_top, finrank_top,
    finrank_homology_circle, finrank_homology_circle]; decide

/-- Over `ZMod 2`, `TauCeti.KleinBottle` has `b_2 = 1` (in contrast to `b_2 = 0` over `ℚ`). -/
@[simp, grind =] theorem bettiNumber_zmod_two_kleinBottle_two :
    TauCeti.bettiNumber (ZMod 2) TauCeti.KleinBottle 2 = 1 := by
  have := subsingleton_homology_circle_two (ZMod 2)
  rw [bettiNumber_succ TauCeti.circleInvHomeomorph 1, ker_wang_kleinBottle_zmod2_one, finrank_top,
    Module.finrank_zero_of_subsingleton, zero_add, finrank_homology_circle]; decide

/-- Alternating Betti sum `b_0 - b_1 + b_2 = 0` for `TauCeti.KleinBottle` over `ZMod 2`. -/
theorem alternating_sum_bettiNumber_zmod_two_kleinBottle :
    ∑ k ∈ Finset.range 3,
      (-1 : ℤ) ^ k * (TauCeti.bettiNumber (ZMod 2) TauCeti.KleinBottle k : ℤ) = 0 :=
  (alternating_sum_bettiNumber_eq_zero (K := ZMod 2) TauCeti.circleInvHomeomorph
    (N := 1) (finite_singularHomology_circle (ZMod 2))
    (fun _ hq ↦ isZero_singularHomology_circle_of_gt_one _ hq)).2.2

end CircleWitnesses

end TauCeti.MappingTorus

end

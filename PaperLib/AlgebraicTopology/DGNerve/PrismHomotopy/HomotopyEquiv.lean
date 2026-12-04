module

public import PaperLib.AlgebraicTopology.DGNerve.PrismHomotopy.Naturality
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakEquivalence

import PaperLib.AlgebraicTopology.DGNerve.PrismHomotopy.Prism
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization

/-!
# Dold–Kan Homotopies, Universe-Lift Homotopy Invariance, and Weak Equivalences

This module transports the explicit prism homotopy on `CochainComplex.simplexChainMaps` along the
normalized-chain Dold–Kan isomorphism to `TauCeti.cochainToSSet` and `Idempotents.DoldKan.Γ`,
proves that `SSet.uliftFunctor` both preserves and reflects simplicial homotopies and homotopy
equivalences via a canonical cylinder isomorphism, and deduces simplicial homotopy equivalences and
Kan–Quillen weak equivalences from homotopy equivalences of cochain complexes and of their good
truncations $\tau_{\le 0}$.

## Main declarations

* `TauCeti.cochainToSSetHomotopy`, `ChainComplex.doldKanΓHomotopy`: explicit simplicial homotopies
  on `cochainToSSet` and on the Dold–Kan functor $\Gamma$ induced by cochain and chain homotopies.
* `SSet.uliftCylinderIso`, `SSet.ι₀_uliftCylinderIso_hom`, `SSet.ι₁_uliftCylinderIso_hom`,
  `SSet.unliftHom`, `SSet.Homotopy.ulift`, `SSet.Homotopy.unlift`,
  `SSet.nonempty_homotopy_uliftFunctor_map_iff`,
  `SSet.exists_homotopy_inverse_uliftFunctor_map_iff`: preservation and reflection of simplicial
  homotopies and homotopy equivalences across universe lifts.
* `CochainComplex.exists_homotopy_inverse_simplexChainMapsMap_of_homotopyEquiv`,
  `CochainComplex.exists_homotopy_inverse_simplexChainMapsMap_of_homotopyEquiv_truncLE'`,
  `CochainComplex.weakEquivalence_ulift_simplexChainMapsMap_of_homotopyEquiv`,
  `TauCeti.weakEquivalence_ulift_cochainToSSet_map_of_homotopyEquiv`: simplicial homotopy
  equivalences and Kan–Quillen weak equivalences induced by homotopy equivalences of cochain
  complexes and of their good truncations.
-/

public section

open CategoryTheory Opposite Simplicial HomologicalComplex ComplexShape
open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra TauCeti
open scoped SSet.modelCategoryQuillen

namespace TauCeti

universe v

/-- Every cochain homotopy `H : Homotopy φ ψ` over a commutative ring `R` induces a simplicial
homotopy between `(cochainToSSet R).map φ` and `(cochainToSSet R).map ψ`. -/
noncomputable def cochainToSSetHomotopy {R : Type v} [CommRing R]
    {K L : CochainComplex (ModuleCat.{v} R) ℤ} {φ ψ : K ⟶ L} (H : Homotopy φ ψ) :
    SSet.Homotopy ((cochainToSSet R).map φ) ((cochainToSSet R).map ψ) := by
  let eK := K.simplexChainMapsIso ≪≫ eqToIso (cochainToSSet_obj R K).symm
  let eL := L.simplexChainMapsIso ≪≫ eqToIso (cochainToSSet_obj R L).symm
  have hcomm (u : K ⟶ L) :
      eK.inv ≫ CochainComplex.simplexChainMapsMap u ≫ eL.hom = (cochainToSSet R).map u := by
    simp only [eK, eL, Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom, Category.assoc]
    rw [← CochainComplex.simplexChainMapsIso_cochainToSSet_map u]; simp
  have h0 := ((CochainComplex.simplexChainMapsHomotopy H).postcomp eL.hom).precomp eK.inv
  rwa [hcomm φ, hcomm ψ] at h0

end TauCeti

namespace ChainComplex

universe v

section DoldKanHomotopy

variable {R : Type v} [Ring R]

private noncomputable def extendTruncLE'Iso (A : ChainComplex (ModuleCat.{v} R) ℕ) :
    (A.extend embeddingDownNat).truncLE' embeddingDownNat ≅ A :=
  { hom := (A.extend embeddingDownNat).truncLE'ToRestriction embeddingDownNat
    inv := liftTruncLE' (𝟙 _) (fun i hi i' hi' j' ↦ by
      obtain rfl := (boundaryLE_embeddingDownNat_iff i).1 hi
      obtain rfl : i' = 0 := hi'.symm.trans (embeddingDownNat_f 0)
      by_cases hj' : j' = 1
      · subst hj'
        exact (A.isZero_extend_X embeddingDownNat 1
          (fun k hk ↦ by simp [embeddingDownNat_f] at hk; omega)).eq_of_tgt _ _
      · rw [(A.extend embeddingDownNat).shape 0 j' (by simp; omega),
          Limits.comp_zero, Limits.comp_zero])
    hom_inv_id := by
      rw [← cancel_mono ((A.extend embeddingDownNat).truncLE'ToRestriction embeddingDownNat),
        Category.assoc, liftTruncLE'_truncLE'ToRestriction, Category.id_comp, Category.comp_id]
    inv_hom_id := liftTruncLE'_truncLE'ToRestriction _ _ } ≪≫
    HomologicalComplex.Hom.isoOfComponents
      (fun _ ↦ ((A.extend embeddingDownNat).restrictionXIso embeddingDownNat rfl) ≪≫
        (A.extendXIso embeddingDownNat rfl))
      (fun _ _ _ ↦ by
        rw [(A.extend embeddingDownNat).restriction_d_eq embeddingDownNat rfl rfl,
          A.extend_d_eq embeddingDownNat rfl rfl]; simp)

private lemma extendTruncLE'Iso_naturality {A B : ChainComplex (ModuleCat.{v} R) ℕ} (f : A ⟶ B) :
    truncLE'Map (extendMap f embeddingDownNat) embeddingDownNat ≫ (extendTruncLE'Iso B).hom =
      (extendTruncLE'Iso A).hom ≫ f := by
  ext n : 1
  dsimp only [extendTruncLE'Iso, Iso.trans_hom, HomologicalComplex.comp_f,
    HomologicalComplex.Hom.isoOfComponents_hom_f]
  have hnat := congrArg (fun g ↦ g.f n)
    (truncLE'ToRestriction_naturality (extendMap f embeddingDownNat) embeddingDownNat)
  simp only [HomologicalComplex.comp_f] at hnat
  rw [reassoc_of% hnat, restrictionMap_f' (extendMap f embeddingDownNat) embeddingDownNat rfl]
  simp [extendMap_f f embeddingDownNat rfl]

/-- Every chain homotopy `H : Homotopy f g` in `ChainComplex (ModuleCat.{v} R) ℕ` induces a
simplicial homotopy on the underlying simplicial sets of `Idempotents.DoldKan.Γ`. -/
noncomputable def doldKanΓHomotopy {A B : ChainComplex (ModuleCat.{v} R) ℕ} {f g : A ⟶ B}
    (H : Homotopy f g) :
    SSet.Homotopy
      (Functor.whiskerRight (Idempotents.DoldKan.Γ.map f) (forget (ModuleCat.{v} R)))
      (Functor.whiskerRight (Idempotents.DoldKan.Γ.map g) (forget (ModuleCat.{v} R))) := by
  let eA := CochainComplex.simplexChainMapsIso (A.extend embeddingDownNat) ≪≫
    ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{v} R))).mapIso
      (Idempotents.DoldKan.Γ.mapIso (extendTruncLE'Iso A))
  let eB := CochainComplex.simplexChainMapsIso (B.extend embeddingDownNat) ≪≫
    ((Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{v} R))).mapIso
      (Idempotents.DoldKan.Γ.mapIso (extendTruncLE'Iso B))
  have hcomm (u : A ⟶ B) :
      eA.inv ≫ CochainComplex.simplexChainMapsMap (extendMap u embeddingDownNat) ≫ eB.hom =
        Functor.whiskerRight (Idempotents.DoldKan.Γ.map u) (forget (ModuleCat.{v} R)) := by
    simp only [eA, eB, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom,
      Functor.whiskeringRight_obj_map, Category.assoc]
    rw [← CochainComplex.simplexChainMapsIso_hom_naturality_assoc, Iso.inv_hom_id_assoc,
      ← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp, ← Idempotents.DoldKan.Γ.map_comp,
      ← Idempotents.DoldKan.Γ.map_comp, extendTruncLE'Iso_naturality, Iso.inv_hom_id_assoc]
  have h0 := ((CochainComplex.simplexChainMapsHomotopy (H.extend embeddingDownNat)).postcomp
    eB.hom).precomp eA.inv
  rwa [hcomm f, hcomm g] at h0

end DoldKanHomotopy

end ChainComplex

namespace SSet

section UliftHomotopy

universe u v

variable {X Y : SSet.{v}}

/-- Canonical cylinder isomorphism identifying `SSet.uliftFunctor.{u, v}.obj X ⊗ Δ[1]` with
`SSet.uliftFunctor.{u, v}.obj (X ⊗ Δ[1])`. -/
noncomputable def uliftCylinderIso (X : SSet.{v}) :
    SSet.uliftFunctor.{u, v}.obj X ⊗ (Δ[1] : SSet.{max v u}) ≅
      SSet.uliftFunctor.{u, v}.obj (X ⊗ (Δ[1] : SSet.{v})) where
  hom :=
    { app _ := ↾fun p ↦ ULift.up.{u, v} (p.1.down,
        stdSimplex.objEquiv.symm (stdSimplex.objEquiv p.2))
      naturality _ _ _ := by
        ext p; exact ULift.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl)) }
  inv :=
    { app _ := ↾fun z ↦ (ULift.up.{u, v} z.down.1,
        stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.down.2))
      naturality _ _ _ := by ext z; exact Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl) }
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · ext _ _; rfl
    · ext ⟨m⟩ _; induction m using SimplexCategory.rec with | _ n =>
      exact stdSimplex.ext _ _ fun _ ↦ rfl
  inv_hom_id := by
    ext ⟨m⟩ _; induction m using SimplexCategory.rec with | _ n =>
    exact ULift.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl))

/-- The canonical cylinder isomorphism `uliftCylinderIso` intertwines the bottom cylinder
inclusion `ι₀` with `SSet.uliftFunctor.map ι₀`. -/
@[reassoc (attr := simp)]
theorem ι₀_uliftCylinderIso_hom (X : SSet.{v}) :
    (ι₀ : SSet.uliftFunctor.{u, v}.obj X ⟶ _) ≫ (uliftCylinderIso.{u, v} X).hom =
      SSet.uliftFunctor.{u, v}.map ι₀ := by
  ext ⟨m⟩ _; induction m using SimplexCategory.rec with | _ n =>
  exact ULift.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl))

/-- The canonical cylinder isomorphism `uliftCylinderIso` intertwines the top cylinder
inclusion `ι₁` with `SSet.uliftFunctor.map ι₁`. -/
@[reassoc (attr := simp)]
theorem ι₁_uliftCylinderIso_hom (X : SSet.{v}) :
    (ι₁ : SSet.uliftFunctor.{u, v}.obj X ⟶ _) ≫ (uliftCylinderIso.{u, v} X).hom =
      SSet.uliftFunctor.{u, v}.map ι₁ := by
  ext ⟨m⟩ _; induction m using SimplexCategory.rec with | _ n =>
  exact ULift.ext (Prod.ext rfl (stdSimplex.ext _ _ fun _ ↦ rfl))

/-- Unlifting a morphism between universe-lifted simplicial sets back to the original universe. -/
def unliftHom (G : SSet.uliftFunctor.{u, v}.obj X ⟶ SSet.uliftFunctor.{u, v}.obj Y) : X ⟶ Y where
  app Δ := ↾fun x ↦ (G.app Δ (ULift.up.{u, v} x)).down
  naturality _ _ θ := by ext x; exact congrArg ULift.down (NatTrans.naturality_apply G θ _)

/-- Propositional unfolding of `SSet.unliftHom` on simplices. -/
theorem unliftHom_def (G : SSet.uliftFunctor.{u, v}.obj X ⟶ SSet.uliftFunctor.{u, v}.obj Y)
    (Δ : SimplexCategoryᵒᵖ) (x : X.obj Δ) :
    (unliftHom G).app Δ x = (G.app Δ (ULift.up.{u, v} x)).down := by rfl

/-- Lifting `unliftHom G` via `SSet.uliftFunctor.map` recovers `G`. -/
@[simp, grind =] theorem uliftFunctor_map_unliftHom
    (G : SSet.uliftFunctor.{u, v}.obj X ⟶ SSet.uliftFunctor.{u, v}.obj Y) :
    SSet.uliftFunctor.{u, v}.map (unliftHom G) = G := by
  ext Δ ⟨x⟩; exact ULift.ext (unliftHom_def G Δ x)

/-- Unlifting `SSet.uliftFunctor.map f` via `unliftHom` recovers `f`. -/
@[simp, grind =] theorem unliftHom_uliftFunctor_map (f : X ⟶ Y) :
    unliftHom (SSet.uliftFunctor.{u, v}.map f) = f := by ext Δ x; exact unliftHom_def _ Δ x

/-- Unlifting the identity morphism on a universe-lifted simplicial set yields the identity. -/
@[simp, grind =] theorem unliftHom_id : unliftHom (𝟙 (SSet.uliftFunctor.{u, v}.obj X)) = 𝟙 X := by
  rw [← SSet.uliftFunctor.map_id, unliftHom_uliftFunctor_map]

/-- Unlifting morphisms of universe-lifted simplicial sets preserves composition. -/
@[simp, grind =] theorem unliftHom_comp {Z : SSet.{v}}
    (F : SSet.uliftFunctor.{u, v}.obj X ⟶ SSet.uliftFunctor.{u, v}.obj Y)
    (G : SSet.uliftFunctor.{u, v}.obj Y ⟶ SSet.uliftFunctor.{u, v}.obj Z) :
    unliftHom (F ≫ G) = unliftHom F ≫ unliftHom G := by
  conv_lhs => rw [← uliftFunctor_map_unliftHom F, ← uliftFunctor_map_unliftHom G,
    ← SSet.uliftFunctor.map_comp, unliftHom_uliftFunctor_map]

/-- Universe lifting preserves simplicial homotopies. -/
noncomputable def Homotopy.ulift {f g : X ⟶ Y} (H : Homotopy f g) :
    Homotopy (SSet.uliftFunctor.{u, v}.map f) (SSet.uliftFunctor.{u, v}.map g) :=
  Homotopy.mk' ((uliftCylinderIso.{u, v} X).hom ≫ SSet.uliftFunctor.{u, v}.map H.h)
    (by rw [ι₀_uliftCylinderIso_hom_assoc, ← SSet.uliftFunctor.map_comp, H.h₀])
    (by rw [ι₁_uliftCylinderIso_hom_assoc, ← SSet.uliftFunctor.map_comp, H.h₁])

/-- Universe lifting reflects simplicial homotopies. -/
noncomputable def Homotopy.unlift {f g : X ⟶ Y}
    (H : Homotopy (SSet.uliftFunctor.{u, v}.map f) (SSet.uliftFunctor.{u, v}.map g)) :
    Homotopy f g :=
  Homotopy.mk' (unliftHom ((uliftCylinderIso.{u, v} X).inv ≫ H.h))
    (by simpa using congrArg unliftHom (show SSet.uliftFunctor.{u, v}.map ι₀ ≫
          (uliftCylinderIso.{u, v} X).inv ≫ H.h = SSet.uliftFunctor.{u, v}.map f by
          rw [← ι₀_uliftCylinderIso_hom, Category.assoc, Iso.hom_inv_id_assoc, H.h₀]))
    (by simpa using congrArg unliftHom (show SSet.uliftFunctor.{u, v}.map ι₁ ≫
          (uliftCylinderIso.{u, v} X).inv ≫ H.h = SSet.uliftFunctor.{u, v}.map g by
          rw [← ι₁_uliftCylinderIso_hom, Category.assoc, Iso.hom_inv_id_assoc, H.h₁]))

/-- `SSet.uliftFunctor` both preserves and reflects the existence of simplicial homotopies. -/
@[simp] theorem nonempty_homotopy_uliftFunctor_map_iff (f g : X ⟶ Y) :
    Nonempty (Homotopy (SSet.uliftFunctor.{u, v}.map f) (SSet.uliftFunctor.{u, v}.map g)) ↔
      Nonempty (Homotopy f g) :=
  ⟨fun ⟨H⟩ ↦ ⟨H.unlift⟩, fun ⟨H⟩ ↦ ⟨H.ulift⟩⟩

/-- `SSet.uliftFunctor` both preserves and reflects simplicial homotopy equivalences. -/
theorem exists_homotopy_inverse_uliftFunctor_map_iff (f : X ⟶ Y) :
    (∃ G : SSet.uliftFunctor.{u, v}.obj Y ⟶ SSet.uliftFunctor.{u, v}.obj X,
      Nonempty (Homotopy (SSet.uliftFunctor.{u, v}.map f ≫ G) (𝟙 _)) ∧
        Nonempty (Homotopy (G ≫ SSet.uliftFunctor.{u, v}.map f) (𝟙 _))) ↔
      ∃ g : Y ⟶ X, Nonempty (Homotopy (f ≫ g) (𝟙 X)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 Y)) := by
  refine ⟨fun ⟨G, ⟨H₁⟩, ⟨H₂⟩⟩ ↦ ⟨unliftHom G, ?_, ?_⟩,
    fun ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ ↦ ⟨SSet.uliftFunctor.{u, v}.map g, ?_, ?_⟩⟩
  · rw [← nonempty_homotopy_uliftFunctor_map_iff.{u, v}, SSet.uliftFunctor.map_comp,
      uliftFunctor_map_unliftHom, SSet.uliftFunctor.map_id]; exact ⟨H₁⟩
  · rw [← nonempty_homotopy_uliftFunctor_map_iff.{u, v}, SSet.uliftFunctor.map_comp,
      uliftFunctor_map_unliftHom, SSet.uliftFunctor.map_id]; exact ⟨H₂⟩
  · rw [← SSet.uliftFunctor.map_comp, ← SSet.uliftFunctor.map_id]; exact ⟨H₁.ulift⟩
  · rw [← SSet.uliftFunctor.map_comp, ← SSet.uliftFunctor.map_id]; exact ⟨H₂.ulift⟩

end UliftHomotopy

end SSet

namespace CochainComplex

section HomotopyEquivConsequences

universe u v

/-- A homotopy equivalence of cochain complexes induces a simplicial homotopy equivalence on
`simplexChainMaps`. -/
theorem exists_homotopy_inverse_simplexChainMapsMap_of_homotopyEquiv
    {R : Type*} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℤ} {φ : K ⟶ L} {ψ : L ⟶ K}
    (H₁ : Homotopy (φ ≫ ψ) (𝟙 K)) (H₂ : Homotopy (ψ ≫ φ) (𝟙 L)) :
    ∃ g : L.simplexChainMaps ⟶ K.simplexChainMaps,
      Nonempty (SSet.Homotopy (simplexChainMapsMap φ ≫ g) (𝟙 K.simplexChainMaps)) ∧
        Nonempty (SSet.Homotopy (g ≫ simplexChainMapsMap φ) (𝟙 L.simplexChainMaps)) := by
  have h₁ := simplexChainMapsHomotopy H₁; have h₂ := simplexChainMapsHomotopy H₂
  rw [simplexChainMapsMap_comp, simplexChainMapsMap_id] at h₁ h₂
  exact ⟨simplexChainMapsMap ψ, ⟨h₁⟩, ⟨h₂⟩⟩

/-- A chain homotopy equivalence on good truncations `τ_{≤ 0}` induces a simplicial homotopy
equivalence on `simplexChainMaps`. -/
theorem exists_homotopy_inverse_simplexChainMapsMap_of_homotopyEquiv_truncLE'
    {R : Type v} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℤ} {φ : K ⟶ L}
    {ψ : L.truncLE' embeddingDownNat ⟶ K.truncLE' embeddingDownNat}
    (H₁ : Homotopy (truncLE'Map φ embeddingDownNat ≫ ψ) (𝟙 _))
    (H₂ : Homotopy (ψ ≫ truncLE'Map φ embeddingDownNat) (𝟙 _)) :
    ∃ g : L.simplexChainMaps ⟶ K.simplexChainMaps,
      Nonempty (SSet.Homotopy (simplexChainMapsMap φ ≫ g) (𝟙 K.simplexChainMaps)) ∧
        Nonempty (SSet.Homotopy (g ≫ simplexChainMapsMap φ) (𝟙 L.simplexChainMaps)) := by
  have h₁ := ChainComplex.doldKanΓHomotopy H₁; have h₂ := ChainComplex.doldKanΓHomotopy H₂
  simp only [Idempotents.DoldKan.Γ.map_comp, Functor.whiskerRight_comp,
    Idempotents.DoldKan.Γ.map_id, Functor.whiskerRight_id'] at h₁ h₂
  let gΓ := Functor.whiskerRight (Idempotents.DoldKan.Γ.map ψ) (forget (ModuleCat.{v} R))
  refine ⟨L.simplexChainMapsIso.hom ≫ gΓ ≫ K.simplexChainMapsIso.inv, ?_, ?_⟩
  · have k₁ := (h₁.postcomp K.simplexChainMapsIso.inv).precomp K.simplexChainMapsIso.hom
    rw [Category.id_comp, Iso.hom_inv_id, ← Category.assoc,
      simplexChainMapsIso_hom_naturality_assoc] at k₁
    exact ⟨k₁⟩
  · have k₂ := (h₂.postcomp L.simplexChainMapsIso.inv).precomp L.simplexChainMapsIso.hom
    have hsq : Functor.whiskerRight (Idempotents.DoldKan.Γ.map (truncLE'Map φ embeddingDownNat))
        (forget (ModuleCat.{v} R)) ≫ L.simplexChainMapsIso.inv =
        K.simplexChainMapsIso.inv ≫ simplexChainMapsMap φ := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, simplexChainMapsIso_hom_naturality]
    rw [Category.id_comp, Iso.hom_inv_id, Category.assoc gΓ, hsq] at k₂
    exact ⟨by simpa [Category.assoc] using k₂⟩

/-- A homotopy equivalence of cochain complexes induces a Kan–Quillen weak equivalence on
universe-lifted `simplexChainMaps`. -/
theorem weakEquivalence_ulift_simplexChainMapsMap_of_homotopyEquiv
    {R : Type*} [Ring R] {K L : CochainComplex (ModuleCat.{v} R) ℤ} {φ : K ⟶ L} {ψ : L ⟶ K}
    (H₁ : Homotopy (φ ≫ ψ) (𝟙 K)) (H₂ : Homotopy (ψ ≫ φ) (𝟙 L)) :
    WeakEquivalence (SSet.uliftFunctor.{u, v}.map (simplexChainMapsMap φ)) := by
  obtain ⟨g, ⟨h₁⟩, ⟨h₂⟩⟩ := (SSet.exists_homotopy_inverse_uliftFunctor_map_iff.{u, v} _).2
    (exists_homotopy_inverse_simplexChainMapsMap_of_homotopyEquiv H₁ H₂)
  exact SSet.modelCategoryQuillen.weakEquivalence_of_homotopyEquiv _ g h₁ h₂

end HomotopyEquivConsequences

end CochainComplex

namespace TauCeti

universe u v

/-- A homotopy equivalence of cochain complexes over a commutative ring induces a Kan–Quillen weak
equivalence on universe-lifted `cochainToSSet`. -/
theorem weakEquivalence_ulift_cochainToSSet_map_of_homotopyEquiv
    {R : Type v} [CommRing R] {K L : CochainComplex (ModuleCat.{v} R) ℤ} {φ : K ⟶ L} {ψ : L ⟶ K}
    (H₁ : Homotopy (φ ≫ ψ) (𝟙 K)) (H₂ : Homotopy (ψ ≫ φ) (𝟙 L)) :
    WeakEquivalence (SSet.uliftFunctor.{u, v}.map ((cochainToSSet R).map φ)) := by
  have h₁ := cochainToSSetHomotopy H₁; have h₂ := cochainToSSetHomotopy H₂
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h₁ h₂
  obtain ⟨g, ⟨k₁⟩, ⟨k₂⟩⟩ := (SSet.exists_homotopy_inverse_uliftFunctor_map_iff.{u, v} _).2
    ⟨(cochainToSSet R).map ψ, ⟨h₁⟩, ⟨h₂⟩⟩
  exact SSet.modelCategoryQuillen.weakEquivalence_of_homotopyEquiv _ g k₁ k₂

end TauCeti

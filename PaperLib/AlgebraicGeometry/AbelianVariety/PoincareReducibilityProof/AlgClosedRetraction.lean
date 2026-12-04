module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange

import PaperLib.AlgebraicGeometry.AbelianVariety.PoincareReducibilityProof.PointTrace
import PaperLib.AlgebraicGeometry.AbelianVariety.PoincareReducibilityProof.TransverseSlice
import PaperLib.AlgebraicGeometry.AbelianVariety.PoincareReducibilityProof.WeilExtension
import PaperLib.AlgebraicGeometry.Morphisms.Separable
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity

/-!
# Algebraically Closed Retraction for Poincaré Complete Reducibility

Over an algebraically closed field `Ω`, given abelian varieties `A B : AbelianVariety Ω` and a
homomorphism `j : B ⟶ A` whose underlying scheme morphism is a closed immersion, this module
constructs a positive integer `m > 0` and an abelian-variety homomorphism `r : A ⟶ B` satisfying
`j ≫ r = mulBy B m`.

## Proof architecture

1. **Transverse slice (`TransverseSlice`):** Choose a proper integral closed subscheme
   `jW : W ⟶ A.toScheme` such that `X := pullback B.toOver.hom pW` is integral of Krull dimension
   equal to `dim A`, and the difference morphism `δ := sliceDiff j pW jW hjW : X ⟶ A.toScheme` is
   surjective, dominant, and induces a finite extension of function fields `E → F`, where
   `E := δ.functionFieldMap.hom.fieldRange ⊆ F := X.functionField` (`Ω(A) ≃ₐ[Ω] E`).
2. **Function-field point trace (`PointTrace`):** View the first projection `pullback.fst : X ⟶ B`
   at the generic point of `X` as a `Spec F`-valued `Ω`-point `ξ_F` of `B`, trace it across the
   finite extension `E → F` via `pointTraceHom E F B` to obtain a `Spec E`-valued `Ω`-point of `B`,
   and transport along `Ω(A) ≃ₐ[Ω] E` to obtain a generic-point morphism
   `φ_gen : Spec A.toScheme.functionField ⟶ B.toScheme` over `Spec Ω`.
3. **Weil rational map extension (`WeilExtension`):** Extend `φ_gen` uniquely to a global
   `Ω`-morphism `g₀ : A.toScheme ⟶ B.toScheme`.
4. **Equivariance on generic points and rigidity (`Hom.Rigidity`):** For every `Ω`-rational point
   `b₀` of `B`, the translation automorphisms `sliceTranslateProd pW b₀ hb₀` on `X` and
   `rightTranslateScheme (j(b₀))` on `A` intertwine `δ` (`sliceTranslateProd_sliceDiff`), hence
   induce compatible `Ω`-automorphisms of `F` and `E`. By `pointTraceHom_equivariant` and
   `pointTraceHom_res` (with `m = pointTraceMult Ω E F B > 0`), `g₀` satisfies the generic-point
   identity `g₀(a · j(b₀)) = g₀(a) · [m]_B(b₀)`, which extends to all of `A` by density of the
   generic point and separatedness of `B`. Restricting to `a = 0_A` and centering at `g₀(0_A)⁻¹`
   produces a pointed `Ω`-morphism `r_over : A.toOver ⟶ B.toOver` (hence a homomorphism `r : A ⟶ B`
   by `Hom.equivPointed`) whose restriction along `j` agrees with `mulBy B m` on all `Ω`-rational
   points of `B`, hence globally by `ext_of_apply_eq`.

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.isClosedImmersion_baseChange`: base change of a
  closed-immersion homomorphism of abelian varieties along a field extension remains a closed
  immersion.
* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_retraction_of_isAlgClosed`: over an
  algebraically closed field `Ω`, every closed-immersion homomorphism `j : B ⟶ A` admits `r : A ⟶ B`
  and `0 < m` with `j ≫ r = mulBy B m`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom CategoryTheory.MonObj

universe u

noncomputable section

section BaseChangeClosedImmersion

/-- Base change of an abelian-variety homomorphism whose underlying scheme morphism is a closed
immersion along any field extension `K → L` again has a closed immersion as its underlying scheme
morphism. -/
theorem isClosedImmersion_baseChange {K : Type u} [Field K] (L : Type u) [Field L] [Algebra K L]
    {A B : AbelianVariety K} (f : B ⟶ A) (hf : IsClosedImmersion (Hom.toSchemeHom f)) :
    IsClosedImmersion (Hom.toSchemeHom (Hom.baseChange f L)) := by
  let s : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have _ : IsClosedImmersion (Hom.toSchemeHom f) := hf
  let pbMap : pullback B.toOver.hom s ⟶ pullback A.toOver.hom s :=
    ((Over.pullback s).map (Hom.toOverHom f)).left
  have hpb_eq : pbMap =
      (pullback.congrHom (Hom.toSchemeHom_comp_hom f).symm rfl).hom ≫
        (pullbackRightPullbackFstIso A.toOver.hom s (Hom.toSchemeHom f)).inv ≫
        pullback.snd (Hom.toSchemeHom f) (pullback.fst A.toOver.hom s) := by
    apply pullback.hom_ext
    · simp only [pbMap, Over.pullback_map_left, pullback.lift_fst, Category.assoc,
        pullback.congrHom_hom, pullback.lift_fst_assoc, Category.id_comp,
        pullbackRightPullbackFstIso_inv_snd_fst]
    · simp only [pbMap, Over.pullback_map_left, pullback.lift_snd, Category.assoc,
        pullback.congrHom_hom, Category.comp_id, pullbackRightPullbackFstIso_inv_snd_snd]
  have _ : IsClosedImmersion pbMap := by
    rw [hpb_eq]
    infer_instance
  have hsch : Hom.toSchemeHom (Hom.baseChange f L) =
      eqToHom (baseChange_toScheme B L) ≫ pbMap ≫ eqToHom (baseChange_toScheme A L).symm := by
    rw [Hom.toSchemeHom_baseChange, Over.comp_left, Over.comp_left]
    have heB : (eqToHom (baseChange_toOver B L)).left = eqToHom (baseChange_toScheme B L) := by
      simp
    have heA : (eqToHom (baseChange_toOver A L).symm).left =
        eqToHom (baseChange_toScheme A L).symm := by
      simp
    rw [heB, heA]
  rw [hsch]
  infer_instance

end BaseChangeClosedImmersion

section FunctionFieldAut

variable {Ω : Type u} [Field Ω]

/-- Any isomorphism `τ : Y ⟶ Y` of an integral `Ω`-scheme over `Spec Ω` induces an `Ω`-algebra
automorphism `(inv τ)^* : Y.functionField ≃ₐ[Ω] Y.functionField`. -/
private def functionFieldAutOfOverIso {Y : Scheme.{u}} [Y.Over (Spec (.of Ω))] [IsIntegral Y]
    (τ : Y ⟶ Y) [IsIso τ] [hτ : τ.IsOver (Spec (.of Ω))] :
    Y.functionField ≃ₐ[Ω] Y.functionField := by
  have hinv_over : (inv τ).IsOver (Spec (.of Ω)) :=
    ⟨by rw [IsIso.inv_comp_eq, hτ.comp_over]⟩
  exact AlgEquiv.ofAlgHom
    ((inv τ).functionFieldAlgHom Ω)
    (τ.functionFieldAlgHom Ω)
    (AlgHom.ext fun z ↦ by
      rw [AlgHom.comp_apply, Scheme.Hom.functionFieldAlgHom_apply,
        Scheme.Hom.functionFieldAlgHom_apply, ← CommRingCat.comp_apply,
        ← Scheme.Hom.functionFieldMap_comp,
        Scheme.Hom.functionFieldMap_congr (IsIso.inv_hom_id τ),
        Scheme.Hom.functionFieldMap_id]
      rfl)
    (AlgHom.ext fun z ↦ by
      rw [AlgHom.comp_apply, Scheme.Hom.functionFieldAlgHom_apply,
        Scheme.Hom.functionFieldAlgHom_apply, ← CommRingCat.comp_apply,
        ← Scheme.Hom.functionFieldMap_comp,
        Scheme.Hom.functionFieldMap_congr (IsIso.hom_inv_id τ),
        Scheme.Hom.functionFieldMap_id]
      rfl)

private lemma functionFieldAutOfOverIso_apply {Y : Scheme.{u}} [Y.Over (Spec (.of Ω))]
    [IsIntegral Y] (τ : Y ⟶ Y) [IsIso τ] [hτ : τ.IsOver (Spec (.of Ω))] (z : Y.functionField) :
    functionFieldAutOfOverIso (Ω := Ω) τ z = (inv τ).functionFieldMap z := by
  have hinv_over : (inv τ).IsOver (Spec (.of Ω)) :=
    ⟨by rw [IsIso.inv_comp_eq, hτ.comp_over]⟩
  exact Scheme.Hom.functionFieldAlgHom_apply Ω (inv τ) z

private lemma specMap_functionFieldAutOfOverIso_fromSpecStalk {Y : Scheme.{u}}
    [Y.Over (Spec (.of Ω))] [IsIntegral Y] (τ : Y ⟶ Y) [IsIso τ] [τ.IsOver (Spec (.of Ω))] :
    Spec.map (CommRingCat.ofHom (functionFieldAutOfOverIso (Ω := Ω) τ :
        Y.functionField →+* Y.functionField)) ≫
      Y.fromSpecStalk (genericPoint Y) =
    Y.fromSpecStalk (genericPoint Y) ≫ inv τ := by
  have hhom : CommRingCat.ofHom (functionFieldAutOfOverIso (Ω := Ω) τ :
      Y.functionField →+* Y.functionField) = (inv τ).functionFieldMap := by
    ext z
    exact functionFieldAutOfOverIso_apply (Ω := Ω) τ z
  rw [hhom, Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk]

end FunctionFieldAut

section AlgClosedRetraction

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

/-- Two `Ω`-morphisms from a reduced locally-finite-type `Ω`-scheme `Y` to a separated locally
finite-type `Ω`-scheme `Z` are equal if they agree on every `Ω`-rational point `p : Spec Ω ⟶ Y`. -/
private lemma ext_schemeHom_of_forall_rationalPoint {Y Z : Scheme.{u}}
    (pY : Y ⟶ Spec (.of Ω)) (pZ : Z ⟶ Spec (.of Ω))
    [IsReduced Y] [LocallyOfFiniteType pY] [IsSeparated pZ] [LocallyOfFiniteType pZ]
    {f₁ f₂ : Y ⟶ Z} (hf₁ : f₁ ≫ pZ = pY) (hf₂ : f₂ ≫ pZ = pY)
    (hpts : ∀ (p : Spec (.of Ω) ⟶ Y), p ≫ pY = 𝟙 (Spec (.of Ω)) → p ≫ f₁ = p ≫ f₂) :
    f₁ = f₂ := by
  have _ : LocallyOfFiniteType (f₁ ≫ pZ) := hf₁.symm ▸ (inferInstance : LocallyOfFiniteType pY)
  refine ext_of_apply_eq pZ Set.univ isClosed_univ.isLocallyClosed dense_univ
    (fun y _ hy ↦ ?_) (hf₁.trans hf₂.symm)
  let p : Spec (.of Ω) ⟶ Y := pointOfClosedPoint pY y hy
  have hp : p ≫ pY = 𝟙 (Spec (.of Ω)) := pointOfClosedPoint_comp pY y hy
  let ptΩ : Spec (.of Ω) := IsLocalRing.closedPoint Ω
  have heq : (p ≫ f₁).base ptΩ = (p ≫ f₂).base ptΩ :=
    congrArg (fun h : Spec (.of Ω) ⟶ Z ↦ h.base ptΩ) (hpts p hp)
  have h1 : (p ≫ f₁).base ptΩ = f₁.base y := by
    rw [Scheme.Hom.comp_apply, pointOfClosedPoint_apply]
  have h2 : (p ≫ f₂).base ptΩ = f₂.base y := by
    rw [Scheme.Hom.comp_apply, pointOfClosedPoint_apply]
  exact h1.symm.trans (heq.trans h2)

/-- Abstract retraction assembly from a dominant morphism `δ : X ⟶ A.toScheme` whose function-field
extension is finite and intertwines `B`-translations on `X` with `j(B)`-translations on `A`. -/
private lemma exists_retraction_of_slice_data {A B : AbelianVariety Ω} (j : B ⟶ A)
    {X : Scheme.{u}} (pX : X ⟶ Spec (.of Ω)) [IsIntegral X]
    (πB : X ⟶ B.toScheme) (hπB : πB ≫ B.toOver.hom = pX)
    (δ : X ⟶ A.toScheme) [IsDominant δ] (hδ : δ ≫ A.toOver.hom = pX)
    (hFinDim : FiniteDimensional δ.functionFieldMap.hom.fieldRange X.functionField)
    (hInter : ∀ (b₀ : Spec (.of Ω) ⟶ B.toScheme) (hb₀ : b₀ ≫ B.toOver.hom = 𝟙 (Spec (.of Ω))),
      ∃ (τX : X ⟶ X) (_ : IsIso τX),
        τX ≫ pX = pX ∧
        τX ≫ πB = πB ≫ rightTranslateScheme b₀ hb₀ ∧
        τX ≫ δ = δ ≫ rightTranslateScheme (b₀ ≫ Hom.toSchemeHom j)
          (comp_toSchemeHom_comp_over j b₀ hb₀)) :
    ∃ (r : A ⟶ B) (m : ℕ), 0 < m ∧ j ≫ r = mulBy B m := by
  let S₀ : Scheme.{u} := Spec (.of Ω)
  let _ : X.Over S₀ := ⟨pX⟩
  let _ : A.toScheme.Over S₀ := ⟨A.toOver.hom⟩
  let _ : B.toScheme.Over S₀ := ⟨B.toOver.hom⟩
  have _ : δ.IsOver S₀ := ⟨hδ⟩
  -- Finite field extension `E → F` and isomorphism `eEA : Ω(A) ≃ₐ[Ω] E`.
  let F : Type u := X.functionField
  let E_sub : IntermediateField Ω F := (δ.functionFieldAlgHom Ω).fieldRange
  let E : Type u := ↥E_sub
  let E_ring := δ.functionFieldMap.hom.fieldRange
  have hE_carrier : ∀ y : F, y ∈ E_ring ↔ y ∈ E_sub := by
    intro y
    change (∃ z, δ.functionFieldMap z = y) ↔ (∃ z, δ.functionFieldAlgHom Ω z = y)
    simp only [Scheme.Hom.functionFieldAlgHom_apply]
  let eERing : E_ring ≃+* E :=
    { toFun := fun x ↦ ⟨x.1, (hE_carrier x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (hE_carrier x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have _ : FiniteDimensional E F := by
    have _ : FiniteDimensional E_ring F := hFinDim
    exact Module.Finite.of_equiv_equiv eERing (.refl F) (by ext r; rfl)
  let eEA : A.toScheme.functionField ≃ₐ[Ω] E :=
    AlgEquiv.ofInjectiveField (δ.functionFieldAlgHom Ω)
  have heEA_val (z : A.toScheme.functionField) : (eEA z : F) = δ.functionFieldMap z :=
    Scheme.Hom.functionFieldAlgHom_apply Ω δ z
  let SE : Over S₀ := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Ω E)))
  let SF : Over S₀ := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Ω F)))
  let SA : Over S₀ := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Ω A.toScheme.functionField)))
  let resEF : SF ⟶ SE :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap E F)))
      (by
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])
  let isoAE : SA ⟶ SE :=
    Over.homMk (Spec.map (CommRingCat.ofHom (eEA.symm.toAlgHom : E →+* A.toScheme.functionField)))
      (by
        change Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, eEA.symm.toAlgHom.comp_algebraMap])
  -- Obtain abstract point trace `tr` and multiplier `m > 0` (opaque `tr` avoids whnf unfolding!).
  obtain ⟨tr, m, hm_pos, htr_res, htr_equiv⟩ := exists_pointTrace_hom (Ω := Ω) (E := E) (F := F) B
  have hgenX_over : X.fromSpecStalk (genericPoint X) ≫ pX =
      Spec.map (CommRingCat.ofHom (algebraMap Ω F)) :=
    Scheme.fromSpecStalk_genericPoint_comp_over Ω X
  have hgenA_over : A.toScheme.fromSpecStalk (genericPoint A.toScheme) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap Ω A.toScheme.functionField)) :=
    Scheme.fromSpecStalk_genericPoint_comp_over Ω A.toScheme
  let ξ_F : SF ⟶ B.toOver :=
    Over.homMk (X.fromSpecStalk (genericPoint X) ≫ πB)
      (by
        change (X.fromSpecStalk (genericPoint X) ≫ πB) ≫ B.toOver.hom = _
        rw [Category.assoc, hπB]
        exact hgenX_over)
  let η_E : SE ⟶ B.toOver := tr ξ_F
  let φ_gen : Spec (.of A.toScheme.functionField) ⟶ B.toScheme := (isoAE ≫ η_E).left
  have hφ_gen_over : φ_gen ≫ B.toOver.hom =
      A.toScheme.fromSpecStalk (genericPoint A.toScheme) ≫ A.toOver.hom := by
    rw [hgenA_over]
    exact (isoAE ≫ η_E).w
  obtain ⟨g₀, ⟨hg₀_over, hg₀_ff⟩, -⟩ :=
    existsUnique_schemeHom_of_fromFunctionField A B φ_gen hφ_gen_over
  let g_over : A.toOver ⟶ B.toOver := Over.homMk g₀ hg₀_over
  have hsEA_inv_id :
      Spec.map (CommRingCat.ofHom (eEA.toAlgHom : A.toScheme.functionField →+* E)) ≫
        Spec.map (CommRingCat.ofHom (eEA.symm.toAlgHom : E →+* A.toScheme.functionField)) =
      𝟙 (Spec (.of E)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hid : (eEA.toAlgHom : A.toScheme.functionField →+* E).comp
        (eEA.symm.toAlgHom : E →+* A.toScheme.functionField) = RingHom.id E :=
      RingHom.ext fun x ↦ eEA.apply_symm_apply x
    rw [hid, CommRingCat.ofHom_id, Spec.map_id]
  have hsEA_hom_id :
      Spec.map (CommRingCat.ofHom (eEA.symm.toAlgHom : E →+* A.toScheme.functionField)) ≫
        Spec.map (CommRingCat.ofHom (eEA.toAlgHom : A.toScheme.functionField →+* E)) =
      𝟙 (Spec (.of A.toScheme.functionField)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hid : (eEA.symm.toAlgHom : E →+* A.toScheme.functionField).comp
        (eEA.toAlgHom : A.toScheme.functionField →+* E) = RingHom.id _ :=
      RingHom.ext fun x ↦ eEA.symm_apply_apply x
    rw [hid, CommRingCat.ofHom_id, Spec.map_id]
  have hη_eq_g₀ : η_E.left =
      Spec.map (CommRingCat.ofHom (eEA.toAlgHom : A.toScheme.functionField →+* E)) ≫
        A.toScheme.fromSpecStalk (genericPoint A.toScheme) ≫ g₀ := by
    rw [hg₀_ff]
    change η_E.left =
      (Spec.map (CommRingCat.ofHom (eEA.toAlgHom : A.toScheme.functionField →+* E)) ≫
        Spec.map (CommRingCat.ofHom (eEA.symm.toAlgHom : E →+* A.toScheme.functionField))) ≫
        η_E.left
    rw [hsEA_inv_id, Category.id_comp]
  -- Translation equivariance of `g_over` under every `Ω`-rational point `b₀` of `B`.
  have htrans_eq (b₀ : S₀ ⟶ B.toScheme) (hb₀ : b₀ ≫ B.toOver.hom = 𝟙 S₀) :
      rightTranslateScheme (b₀ ≫ Hom.toSchemeHom j) (comp_toSchemeHom_comp_over j b₀ hb₀) ≫ g₀ =
        (g_over * (toUnit A.toOver ≫
          (Over.homMk b₀ (by simpa only [Over.tensorUnit_hom] using hb₀) :
            𝟙_ (Over S₀) ⟶ B.toOver) ≫ Hom.toOverHom (mulBy B m))).left := by
    set a₀ : S₀ ⟶ A.toScheme := b₀ ≫ Hom.toSchemeHom j
    set ha₀ : a₀ ≫ A.toOver.hom = 𝟙 S₀ := comp_toSchemeHom_comp_over j b₀ hb₀
    set xb₀ : 𝟙_ (Over S₀) ⟶ B.toOver :=
      Over.homMk b₀ (by simpa only [Over.tensorUnit_hom] using hb₀)
    obtain ⟨τX, hIso_τX, hτX_over, hτX_πB, hτX_δ⟩ := hInter b₀ hb₀
    set τA : A.toScheme ⟶ A.toScheme := rightTranslateScheme a₀ ha₀
    have _ : τX.IsOver S₀ := ⟨hτX_over⟩
    have hinter_inv : inv τX ≫ δ = δ ≫ inv τA := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, hτX_δ, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
    let eA_aut : A.toScheme.functionField ≃ₐ[Ω] A.toScheme.functionField :=
      functionFieldAutOfOverIso (Ω := Ω) τA
    let eF : F ≃ₐ[Ω] F := functionFieldAutOfOverIso (Ω := Ω) τX
    let eE : E ≃ₐ[Ω] E := eEA.symm.trans (eA_aut.trans eEA)
    have heEF (x : E) : eF (algebraMap E F x) = algebraMap E F (eE x) := by
      have hx : algebraMap E F x = δ.functionFieldMap (eEA.symm x) := by
        have h1 : algebraMap E F x = (eEA (eEA.symm x) : F) := by
          rw [eEA.apply_symm_apply]; rfl
        exact h1.trans (heEA_val (eEA.symm x))
      have heEx : algebraMap E F (eE x) = δ.functionFieldMap (eA_aut (eEA.symm x)) :=
        heEA_val (eA_aut (eEA.symm x))
      rw [hx, heEx, functionFieldAutOfOverIso_apply (Ω := Ω) τX,
        functionFieldAutOfOverIso_apply (Ω := Ω) τA]
      have hcomp1 : (δ ≫ inv τA).functionFieldMap (eEA.symm x) =
          (inv τX ≫ δ).functionFieldMap (eEA.symm x) := by
        rw [Scheme.Hom.functionFieldMap_congr hinter_inv.symm]
      simpa only [Scheme.Hom.functionFieldMap_comp, CommRingCat.comp_apply] using hcomp1.symm
    let autE : SE ⟶ SE :=
      Over.homMk (Spec.map (CommRingCat.ofHom (eE.toAlgHom : E →+* E)))
        (by
          change Spec.map _ ≫ Spec.map _ = Spec.map _
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, eE.toAlgHom.comp_algebraMap])
    let autF : SF ⟶ SF :=
      Over.homMk (Spec.map (CommRingCat.ofHom (eF.toAlgHom : F →+* F)))
        (by
          change Spec.map _ ≫ Spec.map _ = Spec.map _
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, eF.toAlgHom.comp_algebraMap])
    have hτX_inv_πB : inv τX ≫ πB = πB ≫ inv (rightTranslateScheme b₀ hb₀) := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, hτX_πB, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]
    have hautF_ξ : autF ≫ ξ_F = ξ_F * (toUnit SF ≫ xb₀)⁻¹ := by
      apply Over.OverMorphism.ext
      have h1 : (autF ≫ ξ_F).left =
          X.fromSpecStalk (genericPoint X) ≫ inv τX ≫ πB := by
        change (Spec.map (CommRingCat.ofHom (functionFieldAutOfOverIso (Ω := Ω) τX : F →+* F)) ≫
            X.fromSpecStalk (genericPoint X)) ≫ πB = _
        rw [specMap_functionFieldAutOfOverIso_fromSpecStalk (Ω := Ω) τX, Category.assoc]
      rw [h1, hτX_inv_πB]
      have hB_inv : inv (rightTranslateScheme b₀ hb₀) =
          ((TauCeti.rightTranslation xb₀).inv).left := by
        apply IsIso.inv_eq_of_hom_inv_id
        rw [rightTranslateScheme_def b₀ hb₀, ← Over.comp_left, Iso.hom_inv_id, Over.id_left]
      rw [hB_inv, ← Category.assoc]
      let ξ_X : Over.mk pX ⟶ B.toOver := Over.homMk πB hπB
      let genF : SF ⟶ Over.mk pX := Over.homMk (X.fromSpecStalk (genericPoint X)) hgenX_over
      have hOverEq : genF ≫ ξ_X ≫ (TauCeti.rightTranslation xb₀).inv =
          (genF ≫ ξ_X) * (toUnit SF ≫ xb₀)⁻¹ := by
        rw [TauCeti.rightTranslation_inv, TauCeti.comp_rightTranslation_hom, MonObj.comp_mul]
        congr 1
        have h1 : genF ≫ (toUnit (Over.mk pX) ≫ xb₀⁻¹) =
            (genF ≫ toUnit (Over.mk pX)) ≫ xb₀⁻¹ := (Category.assoc _ _ _).symm
        rw [h1, Subsingleton.elim (genF ≫ toUnit _) (toUnit SF), GrpObj.comp_inv]
      exact congrArg Over.Hom.left hOverEq
    have htr_aut : autE ≫ η_E = η_E * (toUnit SE ≫ xb₀ ≫ Hom.toOverHom (mulBy B m))⁻¹ := by
      have hpt_eq := htr_equiv eE eF heEF ξ_F
      change autE ≫ tr ξ_F = _
      rw [hpt_eq, hautF_ξ, map_mul, map_inv]
      congr 2
      have hunit : toUnit SF ≫ xb₀ = resEF ≫ (toUnit SE ≫ xb₀) := by
        rw [← Category.assoc, Subsingleton.elim (resEF ≫ toUnit SE) (toUnit SF)]
      rw [hunit, htr_res (toUnit SE ≫ xb₀), Category.assoc]
    suffices hinv_eq : inv τA ≫ g₀ =
        (g_over * (toUnit A.toOver ≫ xb₀ ≫ Hom.toOverHom (mulBy B m))⁻¹).left by
      let u_over : A.toOver ⟶ B.toOver := toUnit A.toOver ≫ xb₀ ≫ Hom.toOverHom (mulBy B m)
      let τA_inv_over : A.toOver ⟶ A.toOver :=
        Over.homMk (inv τA) (by rw [IsIso.inv_comp_eq, rightTranslateScheme_comp_over a₀ ha₀])
      have hinv_over : τA_inv_over ≫ g_over = g_over * u_over⁻¹ :=
        Over.OverMorphism.ext hinv_eq
      let τA_over : A.toOver ⟶ A.toOver :=
        Over.homMk τA (rightTranslateScheme_comp_over a₀ ha₀)
      have hτ_id : τA_over ≫ τA_inv_over = 𝟙 A.toOver :=
        Over.OverMorphism.ext (IsIso.hom_inv_id τA)
      have hmul : τA_over ≫ g_over = g_over * u_over := by
        have hstep1 : τA_over ≫ (τA_inv_over ≫ g_over) = g_over := by
          rw [← Category.assoc, hτ_id, Category.id_comp]
        have hstep2 : τA_over ≫ u_over = u_over := by
          dsimp only [u_over]
          rw [← Category.assoc τA_over,
            Subsingleton.elim (τA_over ≫ toUnit A.toOver) (toUnit A.toOver)]
        have hstep3 : τA_over ≫ ((τA_inv_over ≫ g_over) * u_over) = g_over * u_over := by
          rw [MonObj.comp_mul, hstep1, hstep2]
        rw [hinv_over, inv_mul_cancel_right] at hstep3
        exact hstep3
      exact congrArg Over.Hom.left hmul
    have : B.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated B.toOver.hom
    refine ext_of_isDominant (A.toScheme.fromSpecStalk (genericPoint A.toScheme)) ?_
    let sEA : Spec (.of E) ⟶ Spec (.of A.toScheme.functionField) :=
      Spec.map (CommRingCat.ofHom (eEA.toAlgHom : A.toScheme.functionField →+* E))
    let sEA_inv : Spec (.of A.toScheme.functionField) ⟶ Spec (.of E) :=
      Spec.map (CommRingCat.ofHom (eEA.symm.toAlgHom : E →+* A.toScheme.functionField))
    suffices hpre : sEA ≫ (A.toScheme.fromSpecStalk (genericPoint A.toScheme) ≫ inv τA ≫ g₀) =
        sEA ≫ (A.toScheme.fromSpecStalk (genericPoint A.toScheme) ≫
          (g_over * (toUnit A.toOver ≫ xb₀ ≫ Hom.toOverHom (mulBy B m))⁻¹).left) by
      have hcongr := sEA_inv ≫= hpre
      rw [← Category.assoc sEA_inv sEA, ← Category.assoc sEA_inv sEA,
        hsEA_hom_id, Category.id_comp, Category.id_comp] at hcongr
      exact hcongr
    have hLHS : sEA ≫ (A.toScheme.fromSpecStalk (genericPoint A.toScheme) ≫ inv τA ≫ g₀) =
        (autE ≫ η_E).left := by
      have hsEA_aut :
          sEA ≫ Spec.map (CommRingCat.ofHom (functionFieldAutOfOverIso (Ω := Ω) τA :
            A.toScheme.functionField →+* A.toScheme.functionField)) =
          Spec.map (CommRingCat.ofHom (eE.toAlgHom : E →+* E)) ≫ sEA := by
        dsimp only [sEA]
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
        have hring : (eEA.toAlgHom : A.toScheme.functionField →+* E).comp
            (functionFieldAutOfOverIso (Ω := Ω) τA :
              A.toScheme.functionField →+* A.toScheme.functionField) =
            (eE.toAlgHom : E →+* E).comp (eEA.toAlgHom : A.toScheme.functionField →+* E) :=
          RingHom.ext fun z ↦ congrArg eEA (congrArg eA_aut (eEA.symm_apply_apply z).symm)
        rw [hring]
      rw [← Category.assoc (A.toScheme.fromSpecStalk _),
        ← specMap_functionFieldAutOfOverIso_fromSpecStalk (Ω := Ω) τA,
        ← Category.assoc sEA, ← Category.assoc sEA, hsEA_aut,
        Category.assoc, Category.assoc, ← hη_eq_g₀]
      rfl
    have hRHS : sEA ≫ (A.toScheme.fromSpecStalk (genericPoint A.toScheme) ≫
        (g_over * (toUnit A.toOver ≫ xb₀ ≫ Hom.toOverHom (mulBy B m))⁻¹).left) =
        (η_E * (toUnit SE ≫ xb₀ ≫ Hom.toOverHom (mulBy B m))⁻¹).left := by
      let qEA : SE ⟶ A.toOver :=
        Over.homMk (sEA ≫ A.toScheme.fromSpecStalk (genericPoint A.toScheme))
          (by
            change (sEA ≫ A.toScheme.fromSpecStalk (genericPoint A.toScheme)) ≫ A.toOver.hom = _
            rw [Category.assoc, hgenA_over]
            change Spec.map _ ≫ Spec.map _ = Spec.map _
            rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, eEA.toAlgHom.comp_algebraMap])
      have hq_g : qEA ≫ g_over = η_E := Over.OverMorphism.ext hη_eq_g₀.symm
      have hOverRHS : qEA ≫ (g_over * (toUnit A.toOver ≫ xb₀ ≫ Hom.toOverHom (mulBy B m))⁻¹) =
          η_E * (toUnit SE ≫ xb₀ ≫ Hom.toOverHom (mulBy B m))⁻¹ := by
        rw [MonObj.comp_mul, hq_g, GrpObj.comp_inv]
        congr 2
        rw [← Category.assoc qEA (toUnit A.toOver),
          Subsingleton.elim (qEA ≫ toUnit A.toOver) (toUnit SE)]
      have hleftRHS := congrArg Over.Hom.left hOverRHS
      change (sEA ≫ A.toScheme.fromSpecStalk (genericPoint A.toScheme)) ≫ _ = _ at hleftRHS
      rwa [Category.assoc] at hleftRHS
    rw [hLHS, hRHS, htr_aut]
  -- Center `g_over` by `(η[A.toOver] ≫ g_over)⁻¹` and invoke `Hom.equivPointed`.
  let c₀ : 𝟙_ (Over S₀) ⟶ B.toOver := η[A.toOver] ≫ g_over
  let r_over : A.toOver ⟶ B.toOver := g_over * (toUnit A.toOver ≫ c₀)⁻¹
  have hr_zero : η[A.toOver] ≫ r_over = η[B.toOver] := by
    dsimp only [r_over]
    rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc,
      Subsingleton.elim (η[A.toOver] ≫ toUnit A.toOver) (𝟙 _), Category.id_comp,
      mul_inv_cancel, CategoryTheory.Hom.one_def,
      Subsingleton.elim (toUnit (𝟙_ (Over S₀))) (𝟙 _), Category.id_comp]
  let r : A ⟶ B := (Hom.equivPointed A B).symm ⟨r_over, hr_zero⟩
  have hr_toOver : Hom.toOverHom r = r_over :=
    Hom.toOverHom_equivPointed_symm_apply ⟨r_over, hr_zero⟩
  refine ⟨r, m, hm_pos, ?_⟩
  apply Hom.toOverHom_injective
  apply Over.OverMorphism.ext
  have h1_w : (Hom.toOverHom (j ≫ r)).left ≫ B.toOver.hom = B.toOver.hom :=
    (Hom.toOverHom (j ≫ r)).w
  have h2_w : (Hom.toOverHom (mulBy B m)).left ≫ B.toOver.hom = B.toOver.hom :=
    (Hom.toOverHom (mulBy B m)).w
  refine ext_schemeHom_of_forall_rationalPoint B.toOver.hom B.toOver.hom h1_w h2_w fun b₀ hb₀ ↦ ?_
  let a₀ : S₀ ⟶ A.toScheme := b₀ ≫ Hom.toSchemeHom j
  have ha₀ : a₀ ≫ A.toOver.hom = 𝟙 S₀ := comp_toSchemeHom_comp_over j b₀ hb₀
  let xb₀ : 𝟙_ (Over S₀) ⟶ B.toOver :=
    Over.homMk b₀ (by simpa only [Over.tensorUnit_hom] using hb₀)
  let xa₀ : 𝟙_ (Over S₀) ⟶ A.toOver := xb₀ ≫ Hom.toOverHom j
  have hxa₀_eq : Over.homMk a₀ (by simpa only [Over.tensorUnit_hom] using ha₀) = xa₀ :=
    Over.OverMorphism.ext rfl
  have htau_eq : Over.homMk (rightTranslateScheme a₀ ha₀) (rightTranslateScheme_comp_over a₀ ha₀) =
      (TauCeti.rightTranslation xa₀).hom := by
    apply Over.OverMorphism.ext
    change rightTranslateScheme a₀ ha₀ = (TauCeti.rightTranslation xa₀).hom.left
    rw [rightTranslateScheme_def a₀ ha₀, hxa₀_eq]
  have hzero_tau : η[A.toOver] ≫ Over.homMk (rightTranslateScheme a₀ ha₀)
      (rightTranslateScheme_comp_over a₀ ha₀) = xa₀ := by
    rw [htau_eq, TauCeti.comp_rightTranslation_hom]
    have hone : η[A.toOver] = (1 : 𝟙_ (Over S₀) ⟶ A.toOver) := by
      rw [CategoryTheory.Hom.one_def, Subsingleton.elim (toUnit (𝟙_ (Over S₀))) (𝟙 _),
        Category.id_comp]
    rw [hone, one_mul, Subsingleton.elim (toUnit (𝟙_ (Over S₀))) (𝟙 _), Category.id_comp]
  have hxa₀_g : xa₀ ≫ g_over = c₀ * (xb₀ ≫ Hom.toOverHom (mulBy B m)) := by
    rw [← hzero_tau, Category.assoc]
    have hover_eq : Over.homMk (rightTranslateScheme a₀ ha₀)
        (rightTranslateScheme_comp_over a₀ ha₀) ≫ g_over =
        g_over * (toUnit A.toOver ≫ xb₀ ≫ Hom.toOverHom (mulBy B m)) :=
      Over.OverMorphism.ext (htrans_eq b₀ hb₀)
    rw [hover_eq, MonObj.comp_mul, ← Category.assoc η[A.toOver] (toUnit A.toOver),
      Subsingleton.elim (η[A.toOver] ≫ toUnit A.toOver) (𝟙 _), Category.id_comp]
  have hxa₀_r : xa₀ ≫ r_over = xb₀ ≫ Hom.toOverHom (mulBy B m) := by
    dsimp only [r_over]
    rw [MonObj.comp_mul, hxa₀_g, GrpObj.comp_inv, ← Category.assoc xa₀ (toUnit A.toOver),
      Subsingleton.elim (xa₀ ≫ toUnit A.toOver) (𝟙 _), Category.id_comp,
      mul_comm c₀ _, mul_inv_cancel_right]
  have hleft := congrArg Over.Hom.left hxa₀_r
  simpa only [Hom.toOverHom_comp, hr_toOver, xa₀, xb₀, Over.comp_left, Category.assoc,
    Over.homMk_left] using hleft

/-- Over an algebraically closed field `Ω`, every closed-immersion homomorphism `j : B ⟶ A` of
abelian varieties admits a positive integer `0 < m` and a homomorphism `r : A ⟶ B` satisfying
`j ≫ r = mulBy B m`. -/
theorem exists_retraction_of_isAlgClosed {A B : AbelianVariety Ω} (j : B ⟶ A)
    (hj : IsClosedImmersion (Hom.toSchemeHom j)) :
    ∃ (r : A ⟶ B) (m : ℕ), 0 < m ∧ j ≫ r = mulBy B m := by
  obtain ⟨W, pW, jW, hjW, _, _, _, hIntX, hDom_δ, _, _, _, hFinDim⟩ :=
    exists_transverse_slice_surjective_diff j hj
  refine @exists_retraction_of_slice_data Ω _ _ A B j
    (pullback B.toOver.hom pW) (pullback.fst B.toOver.hom pW ≫ B.toOver.hom) hIntX
    (pullback.fst B.toOver.hom pW) rfl
    (sliceDiff j pW jW hjW) hDom_δ (sliceDiff_comp_over j pW jW hjW) hFinDim ?_
  intro b₀ hb₀
  exact ⟨sliceTranslateProd pW b₀ hb₀, inferInstance,
    sliceTranslateProd_comp_over pW b₀ hb₀,
    sliceTranslateProd_fst pW b₀ hb₀,
    sliceTranslateProd_sliceDiff j pW jW hjW b₀ hb₀⟩

end AlgClosedRetraction

end

end TauCeti.AlgebraicGeometry.AbelianVariety

end

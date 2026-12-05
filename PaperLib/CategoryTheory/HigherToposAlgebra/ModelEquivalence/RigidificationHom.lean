module

public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Basic
public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Gluing
public import PaperLib.AlgebraicTopology.ModelCategory.Proper.Separation
public import PaperLib.AlgebraicTopology.ModelCategory.QuillenAdjunction.Basic
public import PaperLib.AlgebraicTopology.ModelCategory.QuillenAdjunction.DerivedAdjunction
public import PaperLib.AlgebraicTopology.ModelCategory.QuillenAdjunction.Equivalence
public import PaperLib.AlgebraicTopology.SimplicialCategory.DwyerKan.Closure
public import PaperLib.AlgebraicTopology.SimplicialCategory.DwyerKan.Naturality
public import PaperLib.AlgebraicTopology.SimplicialCategory.DwyerKan.Whiskering
public import PaperLib.AlgebraicTopology.SimplicialCategory.SimplicialNerve
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.AnodyneWeakEquiv
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.JoyalModel
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.KanColimits
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.KanQuillen
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.PinchedSimplex
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.QuillenCriteria
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.RigidificationBoundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import TauCeti.AlgebraicTopology.Quasicategory.FullyFaithful

/-!
# Homotopy Coherent Nerve Fibrations, Right Mapping Spaces, and Pinched-Simplex Quillen Equivalence

This file develops the Bergner-independent mapping-space machinery for Lurie's rigidification–nerve
Quillen equivalence `rigidification ⊣ CategoryTheory.simplicialNerveFunctor`:

1. `categoricalFibration_simplicialNerveMap_of_localKan_hoIsofibration`: if `p : C ⟶ D` between
   locally Kan simplicial categories is locally a Kan fibration and an isofibration on homotopy
   categories, then `simplicialNerveFunctor.map p` is a Joyal categorical fibration.
2. `rlp_monomorphisms_rightMappingSpace_map` and `isFullyFaithful_of_isCategoricalEquivalenceMap`:
   trivial fibrations induce trivial fibrations on `SSet.rightMappingSpace`, and every categorical
   equivalence of quasicategories is fully faithful (`SSet.IsFullyFaithful`).
3. `isQuillenEquivalence_pinchedAdj` and `weakEquivalence_pinchedComparison`: the pinched-simplex
   adjunction `pinchedAdj : pinchedLeft ⊣ pinchedRight` on `SSet.modelCategoryQuillen` is a Quillen
   equivalence, so `pinchedComparison.app K : K ⟶ pinchedRight.obj K` is a Kan–Quillen weak
   equivalence for every Kan complex `K`.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory CartesianMonoidalCategory
  MorphismProperty Opposite Simplicial HomotopicalAlgebra

universe u

namespace CategoryTheory.EnrichedCat

/-! ### 1. Locally Kan `Ho`-Isofibrations Map to Categorical Fibrations -/

section CategoricalFibrationNerve

private lemma kanComplex_exists_edge_of_eqvGen {K : SSet.{u}} [SSet.KanComplex K]
    {a b : K _⦋0⦌} (h : Relation.EqvGen (fun x y : K _⦋0⦌ ↦ Nonempty (K.Edge x y)) a b) :
    Nonempty (K.Edge a b) := by
  induction h with
  | rel x y hxy => exact hxy
  | refl x => exact ⟨SSet.Edge.id x⟩
  | symm x y _ ih =>
    obtain ⟨e⟩ := ih
    let f : ∀ (j : Fin 3) (_ : j ≠ (0 : Fin 3)), (Δ[1] : SSet.{u}) ⟶ K := fun j _ ↦
      ![SSet.yonedaEquiv.symm e.edge, SSet.yonedaEquiv.symm (SSet.Edge.id x).edge,
        SSet.yonedaEquiv.symm e.edge] j
    have hf : SSet.horn.IsCompatible f := by
      rw [SSet.horn.isCompatible_iff]
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk ⊢
      simp [f, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, -SSet.Edge.id_edge]
    obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (n := 1) (i := 0) hf.desc
    let s : K _⦋2⦌ := SSet.yonedaEquiv σ
    have hd₁ : K.δ 1 s = (SSet.Edge.id x).edge := by
      simpa [f, s, -SSet.Edge.id_edge] using hf.δ_yonedaEquiv_of_desc_eq hσ 1 (by decide)
    have hd₂ : K.δ 2 s = e.edge := by
      simpa [f, s] using hf.δ_yonedaEquiv_of_desc_eq hσ 2 (by decide)
    have hsrc : K.δ 1 (K.δ 0 s) = y := by
      rw [← e.tgt_eq, ← hd₂]
      exact (K.δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by decide) s).symm
    have htgt : K.δ 0 (K.δ 0 s) = x := by
      rw [← (SSet.Edge.id x).tgt_eq, ← hd₁]
      exact K.δ_comp_δ_self_apply (n := 0) (i := 0) s
    exact ⟨SSet.Edge.mk (K.δ 0 s) hsrc htgt⟩
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    let f : ∀ (j : Fin 3) (_ : j ≠ (1 : Fin 3)), (Δ[1] : SSet.{u}) ⟶ K := fun j _ ↦
      ![SSet.yonedaEquiv.symm e₂.edge, SSet.yonedaEquiv.symm e₁.edge,
        SSet.yonedaEquiv.symm e₁.edge] j
    have hf : SSet.horn.IsCompatible f := by
      rw [SSet.horn.isCompatible_iff]
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk ⊢
      simp [f, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e₁.tgt_eq, e₂.src_eq]
    obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (n := 1) (i := 1) hf.desc
    let s : K _⦋2⦌ := SSet.yonedaEquiv σ
    have hd₀ : K.δ 0 s = e₂.edge := by
      simpa [f, s] using hf.δ_yonedaEquiv_of_desc_eq hσ 0 (by decide)
    have hd₂ : K.δ 2 s = e₁.edge := by
      simpa [f, s] using hf.δ_yonedaEquiv_of_desc_eq hσ 2 (by decide)
    have hsrc : K.δ 1 (K.δ 1 s) = x := by
      rw [← e₁.src_eq, ← hd₂]
      exact K.δ_comp_δ_self_apply (n := 0) (i := 1) s
    have htgt : K.δ 0 (K.δ 1 s) = z := by
      rw [← e₂.tgt_eq, ← hd₀]
      exact (K.δ_comp_δ_self_apply (n := 0) (i := 0) s).symm
    exact ⟨SSet.Edge.mk (K.δ 1 s) hsrc htgt⟩

private lemma exists_edge_lift_of_kanFibration {E B : SSet.{u}} (q : E ⟶ B)
    (hq : SSet.modelCategoryQuillen.J.rlp q) (u₀ : E _⦋0⦌) {v₁ : B _⦋0⦌}
    (γ : B.Edge (q.app _ u₀) v₁) :
    ∃ (u₁ : E _⦋0⦌) (γ' : E.Edge u₀ u₁), q.app _ γ'.edge = γ.edge ∧ q.app _ u₁ = v₁ := by
  have : HasLiftingProperty (Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{u}).Subcomplex).ι q :=
    hq _ (SSet.modelCategoryQuillen.horn_ι_mem_J 1 0)
  have hhorn : IsIso (SSet.horn.ι.{u} (n := 0) (0 : Fin 2) 1 (by decide)) := by
    have hmono : Mono (SSet.horn.ι.{u} (n := 0) (0 : Fin 2) 1 (by decide)) := by
      have h1 : SSet.horn.ι.{u} (n := 0) (0 : Fin 2) 1 (by decide) ≫ Λ[1, (0 : Fin 2)].ι =
          SSet.stdSimplex.δ 1 := SSet.horn.ι_ι _ _ _
      exact mono_of_mono_fac h1
    rw [NatTrans.isIso_iff_isIso_app]
    rintro ⟨⟨k⟩⟩
    rw [isIso_iff_bijective]
    refine ⟨(mono_iff_injective _).1 inferInstance, fun ⟨s, hs⟩ ↦ ?_⟩
    refine ⟨SSet.stdSimplex.objMk (OrderHom.const _ 0), Subtype.ext ?_⟩
    rw [SSet.mem_horn_iff] at hs
    ext i
    have hne : s i ≠ (1 : Fin 2) := by
      intro h1
      apply hs
      ext j
      simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      fin_cases j
      · exact Or.inr rfl
      · exact Or.inl ⟨i, h1⟩
    have hlt := (s i).isLt
    have hne' : (s i).val ≠ 1 := fun h ↦ hne (Fin.ext h)
    have hi0 : (s i).val = 0 := by omega
    exact hi0.symm
  let eHorn := @asIso _ _ _ _ (SSet.horn.ι.{u} (n := 0) (0 : Fin 2) 1 (by decide)) hhorn
  let t : (Λ[1, (0 : Fin 2)] : SSet.{u}) ⟶ E := eHorn.inv ≫ SSet.yonedaEquiv.symm u₀
  have hcomm : CommSq t Λ[1, (0 : Fin 2)].ι q (SSet.yonedaEquiv.symm γ.edge) := by
    refine ⟨?_⟩
    apply (cancel_epi eHorn.hom).1
    dsimp only [t]
    rw [← Category.assoc, ← Category.assoc, eHorn.hom_inv_id, Category.id_comp, ← Category.assoc]
    change _ = (SSet.horn.ι.{u} (n := 0) (0 : Fin 2) 1 (by decide) ≫ Λ[1, (0 : Fin 2)].ι) ≫ _
    rw [SSet.horn.ι_ι, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_comp, γ.src_eq]
  let l : Δ[1] ⟶ E := hcomm.lift
  let e : E _⦋1⦌ := SSet.yonedaEquiv l
  have hsrc : E.δ 1 e = u₀ := by
    have h1 := congrArg (eHorn.hom ≫ ·) hcomm.fac_left
    dsimp only [t] at h1
    rw [← Category.assoc, eHorn.hom_inv_id_assoc] at h1
    change SSet.horn.ι.{u} (n := 0) (0 : Fin 2) 1 (by decide) ≫ Λ[1, (0 : Fin 2)].ι ≫ l = _ at h1
    rw [← Category.assoc, SSet.horn.ι_ι] at h1
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h2
    exact h2
  have hq_e : q.app _ e = γ.edge := by
    have h2 := congrArg SSet.yonedaEquiv hcomm.fac_right
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
    exact h2
  have htgt : q.app _ (E.δ 0 e) = v₁ := by
    rw [SSet.δ_naturality_apply, hq_e, γ.tgt_eq]
  exact ⟨E.δ 0 e, SSet.Edge.mk e hsrc rfl, hq_e, htgt⟩

private lemma edgeMk_eqToHom_edge {A : Type u} [Category.{u} A] [SimplicialCategory A]
    {a₁ a₂ b₁ b₂ : A} (h₁ : a₁ = a₂) (h₂ : b₁ = b₂) (g : a₂ ⟶ b₁) :
    (SimplicialNerve.edgeMk ((eqToHom h₁ ≫ g) ≫ eqToHom h₂)).edge =
      (SimplicialNerve.edgeMk g).edge := by
  subst h₁; subst h₂; simp

/-- If `p : C ⟶ D` between locally Kan simplicial categories is locally a Kan fibration and an
isofibration on homotopy categories, then `simplicialNerveFunctor.map p` is a Joyal categorical
fibration. -/
theorem categoricalFibration_simplicialNerveMap_of_localKan_hoIsofibration
    {C D : EnrichedCat.{u, u + 1, u} SSet.{u}}
    [SimplicialCategory.IsLocallyKan C] [SimplicialCategory.IsLocallyKan D]
    (p : C ⟶ D)
    (hp_kan : ∀ x y : C, SSet.modelCategoryQuillen.J.rlp (p.map x y))
    (hp_iso : ∀ (x₀ : C) {y₁ : D}
      (e : TauCeti.SimplicialHomotopyCategory.of (p.obj x₀) ≅
        TauCeti.SimplicialHomotopyCategory.of y₁),
      ∃ (x₁ : C) (e' : TauCeti.SimplicialHomotopyCategory.of x₀ ≅
          TauCeti.SimplicialHomotopyCategory.of x₁)
        (h : p.obj x₁ = y₁),
        (functorOfHom p).mapHomotopyCategory.map e'.hom =
          e.hom ≫ eqToHom (congrArg TauCeti.SimplicialHomotopyCategory.of h.symm)) :
    SSet.CategoricalFibration (CategoryTheory.simplicialNerveFunctor.{u, u}.map p) where
  mem := innerFibrations_simplicialNerveMap_of_localKanFibration p hp_kan
  exists_isEquivalence_lift v₀ {w₁} e he := by
    let C' := ForgetEnrichment SSet.{u} C
    let D' := ForgetEnrichment SSet.{u} D
    have : SimplicialCategory.IsLocallyKan C' :=
      ⟨fun x y ↦ SimplicialCategory.IsLocallyKan.kanComplex_sHom
        (ForgetEnrichment.to SSet.{u} x) (ForgetEnrichment.to SSet.{u} y)⟩
    have : SimplicialCategory.IsLocallyKan D' :=
      ⟨fun x y ↦ SimplicialCategory.IsLocallyKan.kanComplex_sHom
        (ForgetEnrichment.to SSet.{u} x) (ForgetEnrichment.to SSet.{u} y)⟩
    let pF : EnrichedFunctor SSet.{u} C' D' := functorOfHom p
    let x₀ : C' := SimplicialNerve.vertexEquiv C' v₀
    let y₁ : D' := SimplicialNerve.vertexEquiv D' w₁
    have hv₀ : (CategoryTheory.simplicialNerveFunctor.{u, u}.map p).app (op ⦋0⦌) v₀ =
        (SimplicialNerve.vertexEquiv D').symm (pF.obj x₀) := by
      have h1 : v₀ = (SimplicialNerve.vertexEquiv C').symm x₀ :=
        ((SimplicialNerve.vertexEquiv C').symm_apply_apply v₀).symm
      rw [h1]
      exact SimplicialNerve.simplicialNerveMap_app_zero_vertexEquiv_symm pF x₀
    have he_eqv : SimplicialCategory.IsHomotopyEquiv (SimplicialNerve.edgeHomEquiv e) :=
      (SimplicialNerve.edge_isEquivalence_iff e).1 he
    have he_iso_raw : IsIso ((SimplicialCategory.toHomotopyCategory D').map
        (SimplicialNerve.edgeHomEquiv e)) :=
      (SimplicialCategory.isIso_toHomotopyCategory_map_iff_isHomotopyEquiv _).2 he_eqv
    have hsrcD : SimplicialNerve.vertexEquiv D'
        ((CategoryTheory.simplicialNerveFunctor.{u, u}.map p).app (op ⦋0⦌) v₀) = pF.obj x₀ := by
      rw [hv₀, Equiv.apply_symm_apply]
    let eHom : pF.obj x₀ ⟶ y₁ := eqToHom hsrcD.symm ≫ SimplicialNerve.edgeHomEquiv e
    have heHom_iso : IsIso ((SimplicialCategory.toHomotopyCategory D').map eHom) := by
      dsimp only [eHom]
      rw [Functor.map_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance he_iso_raw
    let eIso : TauCeti.SimplicialHomotopyCategory.of (p.obj (ForgetEnrichment.to SSet.{u} x₀)) ≅
        TauCeti.SimplicialHomotopyCategory.of (ForgetEnrichment.to SSet.{u} y₁) :=
      @asIso _ _ _ _ ((SimplicialCategory.toHomotopyCategory D').map eHom) heHom_iso
    obtain ⟨x₁, e', hx₁, hmap_e'⟩ := hp_iso (ForgetEnrichment.to SSet.{u} x₀) eIso
    let x₁' : C' := ForgetEnrichment.of SSet.{u} x₁
    have hx₁' : pF.obj x₁' = y₁ := hx₁
    obtain ⟨u₀, hu₀⟩ := TauCeti.SimplicialHomotopyCategory.homMk_surjective e'.hom
    let u₀' : (x₀ ⟶[SSet.{u}] x₁') _⦋0⦌ := u₀
    have he_u : TauCeti.SimplicialHomotopyCategory.homMk ((pF.map x₀ x₁').app (op ⦋0⦌) u₀') =
        TauCeti.SimplicialHomotopyCategory.homMk
          (SimplicialCategory.homEquiv' (pF.obj x₀) (pF.obj x₁')
            (eHom ≫ eqToHom hx₁'.symm)) := by
      have h1 : (pF.mapHomotopyCategory).map (TauCeti.SimplicialHomotopyCategory.homMk u₀') =
          TauCeti.SimplicialHomotopyCategory.homMk ((pF.map x₀ x₁').app (op ⦋0⦌) u₀') :=
        pF.mapHomotopyCategory_map_homMk u₀'
      have h2 : (pF.mapHomotopyCategory).map (TauCeti.SimplicialHomotopyCategory.homMk u₀') =
          (functorOfHom p).mapHomotopyCategory.map e'.hom := congrArg _ hu₀
      rw [← h1, h2, hmap_e']
      dsimp only [eIso, asIso_hom]
      rw [← SimplicialCategory.toHomotopyCategory_map, Functor.map_comp, eqToHom_map]
      rfl
    have hEqv : Relation.EqvGen
        (fun a b : (pF.obj x₀ ⟶[SSet.{u}] pF.obj x₁') _⦋0⦌ ↦ Nonempty (SSet.Edge a b))
        ((pF.map x₀ x₁').app (op ⦋0⦌) u₀)
        (SimplicialCategory.homEquiv' (pF.obj x₀) (pF.obj x₁') (eHom ≫ eqToHom hx₁'.symm)) :=
      (TauCeti.SimplicialHomotopyCategory.homMk_eq_homMk_iff _ _).1 he_u
    have : SSet.KanComplex (pF.obj x₀ ⟶[SSet.{u}] pF.obj x₁') :=
      SimplicialCategory.IsLocallyKan.kanComplex_sHom (pF.obj x₀) (pF.obj x₁')
    obtain ⟨γ⟩ := kanComplex_exists_edge_of_eqvGen hEqv
    obtain ⟨u₁, γ', _, hu₁_p⟩ := exists_edge_lift_of_kanFibration (pF.map x₀ x₁')
      (hp_kan (ForgetEnrichment.to SSet.{u} x₀) x₁) u₀ γ
    have hu₁_hom : TauCeti.SimplicialHomotopyCategory.homMk u₁ = e'.hom := by
      rw [← hu₀]
      exact ((TauCeti.SimplicialHomotopyCategory.homMk_eq_homMk_iff u₀ u₁).2
        (Relation.EqvGen.rel _ _ ⟨γ'⟩)).symm
    let f₁ : x₀ ⟶ x₁' := (SimplicialCategory.homEquiv' x₀ x₁').symm u₁
    have hf₁_iso : IsIso ((SimplicialCategory.toHomotopyCategory C').map f₁) := by
      have htmp : (SimplicialCategory.toHomotopyCategory C').map f₁ =
          TauCeti.SimplicialHomotopyCategory.homMk u₁ := by
        rw [SimplicialCategory.toHomotopyCategory_map, Equiv.apply_symm_apply]
      rw [htmp, hu₁_hom]
      exact e'.isIso_hom
    have hf₁_eqv : SimplicialCategory.IsHomotopyEquiv f₁ :=
      (SimplicialCategory.isIso_toHomotopyCategory_map_iff_isHomotopyEquiv f₁).1 hf₁_iso
    let v₁ : (CategoryTheory.simplicialNerveFunctor.{u, u}.obj C) _⦋0⦌ :=
      (SimplicialNerve.vertexEquiv C').symm x₁'
    have hv₀_eq : (SimplicialNerve.vertexEquiv C').symm x₀ = v₀ :=
      (SimplicialNerve.vertexEquiv C').symm_apply_apply v₀
    let eLift : (CategoryTheory.simplicialNerveFunctor.{u, u}.obj C).Edge v₀ v₁ :=
      (SimplicialNerve.edgeMk f₁).ofEq hv₀_eq rfl
    have heLift_eqv : eLift.IsEquivalence :=
      (SSet.Edge.isEquivalence_ofEq_iff _ _).2
        ((SimplicialNerve.edgeMk_isEquivalence_iff f₁).2 hf₁_eqv)
    refine ⟨v₁, eLift, heLift_eqv, ?_⟩
    have hp_f₁ : pF.toFunctor.map f₁ = eHom ≫ eqToHom hx₁'.symm := by
      apply (SimplicialCategory.homEquiv' (pF.obj x₀) (pF.obj x₁')).injective
      have hmap_eq : SimplicialCategory.homEquiv' (pF.obj x₀) (pF.obj x₁') (pF.toFunctor.map f₁) =
          (pF.map x₀ x₁').app (op ⦋0⦌) (SimplicialCategory.homEquiv' x₀ x₁' f₁) := rfl
      rw [hmap_eq, Equiv.apply_symm_apply, hu₁_p]
    have hmap_edge : (CategoryTheory.simplicialNerveFunctor.{u, u}.map p).app (op ⦋1⦌)
        eLift.edge = (SimplicialNerve.edgeMk (pF.toFunctor.map f₁)).edge :=
      congrArg SSet.Edge.edge (SimplicialNerve.edgeMk_map_simplicialNerveMap pF f₁)
    rw [hmap_edge, hp_f₁]
    exact (edgeMk_eqToHom_edge hsrcD.symm hx₁'.symm (SimplicialNerve.edgeHomEquiv e)).trans
      ((SimplicialNerve.edgeMk_edge _).trans (SimplicialNerve.edgeMk_edgeHomEquiv_edge e))

end CategoricalFibrationNerve

/-! ### 2. Categorical Equivalences Are Fully Faithful -/

section CategoricalEquivFullyFaithful

/-- Any trivial fibration (`monomorphisms.rlp`) induces trivial fibrations on all right mapping
spaces. -/
theorem rlp_monomorphisms_rightMappingSpace_map {E B : SSet.{u}} (p : E ⟶ B)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) (x y : E _⦋0⦌) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (SSet.rightMappingSpace.map x y p) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {s₀ τ} sq ↦ ?_⟩
  let t : B _⦋n + 1⦌ := (SSet.yonedaEquiv τ).1
  have ht_mem := (SSet.mem_rightMappingSpace_iff t).1 (SSet.yonedaEquiv τ).2
  cases n with
  | zero =>
    let f : Fin 2 → ((Δ[0] : SSet.{u}) ⟶ E) := ![SSet.yonedaEquiv.symm y, SSet.yonedaEquiv.symm x]
    have hf : SSet.boundary.IsCompatible f := (SSet.boundary.isCompatible_zero_iff_true f).2 trivial
    have hcomm : CommSq hf.desc (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι p
        (SSet.yonedaEquiv.symm t) := by
      refine ⟨SSet.boundary.hom_ext fun j ↦ ?_⟩
      rw [hf.ι_desc_assoc, SSet.boundary.ι_ι_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      fin_cases j
      · change SSet.yonedaEquiv.symm y ≫ p = _
        rw [SSet.yonedaEquiv_symm_comp]
        congr 1
        simpa [SimplicialObject.δ, SimplexCategory.δ_zero_eq_const] using ht_mem.2.symm
      · change SSet.yonedaEquiv.symm x ≫ p = _
        rw [SSet.yonedaEquiv_symm_comp]
        congr 1
        simpa [SimplexCategory.const_eq_id] using ht_mem.1.symm
    have : HasLiftingProperty (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι p :=
      hp _ (MorphismProperty.monomorphisms.infer_property _)
    let σ : E _⦋1⦌ := SSet.yonedaEquiv hcomm.lift
    have hσ_mem : σ ∈ (E.rightMappingSpace x y).obj (op ⦋0⦌) := by
      rw [SSet.mem_rightMappingSpace_iff]
      have h0 : E.δ 0 σ = y := by
        have h1 := congrArg (SSet.boundary.ι (0 : Fin 2) ≫ ·) hcomm.fac_left
        rw [SSet.boundary.ι_ι_assoc, hf.ι_desc] at h1
        have h2 := congrArg SSet.yonedaEquiv h1
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h2
        change E.δ 0 σ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm y) at h2
        rw [Equiv.apply_symm_apply] at h2
        exact h2
      have h1 : E.δ 1 σ = x := by
        have h1' := congrArg (SSet.boundary.ι (1 : Fin 2) ≫ ·) hcomm.fac_left
        rw [SSet.boundary.ι_ι_assoc, hf.ι_desc] at h1'
        have h2 := congrArg SSet.yonedaEquiv h1'
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h2
        change E.δ 1 σ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm x) at h2
        rw [Equiv.apply_symm_apply] at h2
        exact h2
      exact ⟨by simpa [SimplexCategory.const_eq_id] using h1,
        by simpa [SimplicialObject.δ, SimplexCategory.δ_zero_eq_const] using h0⟩
    refine ⟨⟨{
      l := SSet.yonedaEquiv.symm ⟨σ, hσ_mem⟩
      fac_left := SSet.boundary.hom_ext₀
      fac_right := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        apply Subtype.ext
        rw [SSet.rightMappingSpace.map_app_coe]
        have h2 := congrArg SSet.yonedaEquiv hcomm.fac_right
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
        exact h2 }⟩⟩
  | succ m =>
    let faceE (j : Fin (m + 3)) : E _⦋m + 1⦌ :=
      if h : j = Fin.last (m + 2) then
        E.map (SimplexCategory.const ⦋m + 1⦌ ⦋0⦌ 0).op x
      else
        ((SSet.yonedaEquiv (SSet.boundary.ι (j.castPred h) ≫ s₀)).1 : E _⦋m + 1⦌)
    have hface_cast (j : Fin (m + 2)) :
        faceE j.castSucc = ((SSet.yonedaEquiv (SSet.boundary.ι j ≫ s₀)).1 : E _⦋m + 1⦌) := by
      simp only [faceE, Fin.castSucc_ne_last, ↓reduceDIte]
      rfl
    have hface_last : faceE (Fin.last (m + 2)) =
        E.map (SimplexCategory.const ⦋m + 1⦌ ⦋0⦌ 0).op x := by
      simp [faceE]
    let f : Fin (m + 3) → ((Δ[m + 1] : SSet.{u}) ⟶ E) := fun j ↦ SSet.yonedaEquiv.symm (faceE j)
    have hf : SSet.boundary.IsCompatible f := by
      rw [SSet.boundary.isCompatible_iff]
      intro j k hjk
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      congr 1
      obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hjk)
      rw [hface_cast]
      cases k using Fin.lastCases with
      | last =>
        rw [hface_last, Fin.pred_last,
          ((SSet.mem_rightMappingSpace_iff _).1
            (SSet.yonedaEquiv (SSet.boundary.ι j ≫ s₀)).2).1,
          SimplicialObject.δ, SSet.map_map_const_zero]
      | cast k =>
        rw [hface_cast]
        have hjk' : j < k := Fin.castSucc_lt_castSucc_iff.1 hjk
        cases m with
        | zero =>
          fin_cases j <;> fin_cases k <;> simp at hjk'
          have h0 : E.δ (0 : Fin 2)
              ((SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin 2) ≫ s₀)).1 : E _⦋1⦌) = y := by
            simpa [SimplicialObject.δ, SimplexCategory.δ_zero_eq_const] using
              ((SSet.mem_rightMappingSpace_iff _).1
                (SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin 2) ≫ s₀)).2).2
          have h1 : E.δ (0 : Fin 2)
              ((SSet.yonedaEquiv (SSet.boundary.ι (1 : Fin 2) ≫ s₀)).1 : E _⦋1⦌) = y := by
            simpa [SimplicialObject.δ, SimplexCategory.δ_zero_eq_const] using
              ((SSet.mem_rightMappingSpace_iff _).1
                (SSet.yonedaEquiv (SSet.boundary.ι (1 : Fin 2) ≫ s₀)).2).2
          exact h0.trans h1.symm
        | succ m =>
          have hcompat := SSet.boundary.IsCompatible.of_hom
            (s₀ ≫ (E.rightMappingSpace x y).ι)
          rw [SSet.boundary.isCompatible_iff] at hcompat
          have h1 := congrArg SSet.yonedaEquiv (hcompat j k hjk')
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
            ← Category.assoc, ← Category.assoc,
            SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h1
          exact (ConcreteCategory.congr_hom (E.joinVertex_op_comp_δ _) _).symm.trans
            (h1.trans (ConcreteCategory.congr_hom (E.joinVertex_op_comp_δ _) _))
    have hcomm : CommSq hf.desc (∂Δ[m + 2] : (Δ[m + 2] : SSet.{u}).Subcomplex).ι p
        (SSet.yonedaEquiv.symm t) := by
      refine ⟨SSet.boundary.hom_ext fun j ↦ ?_⟩
      rw [hf.ι_desc_assoc, SSet.boundary.ι_ι_assoc, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_comp]
      congr 1
      cases j using Fin.lastCases with
      | last =>
        rw [hface_last, ht_mem.1, NatTrans.naturality_apply]
      | cast j =>
        rw [hface_cast]
        have hsq_j := congrArg (SSet.boundary.ι j ≫ ·) sq.w
        rw [SSet.boundary.ι_ι_assoc] at hsq_j
        have hy := congrArg (fun φ : (Δ[m] : SSet.{u}) ⟶
            (B.rightMappingSpace (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y) : SSet.{u}) ↦
          (SSet.yonedaEquiv φ).1) hsq_j
        rw [← Category.assoc, SSet.yonedaEquiv_comp,
          SSet.rightMappingSpace.map_app_coe, SSet.stdSimplex.yonedaEquiv_δ_comp] at hy
        exact hy.trans (SSet.rightMappingSpace.coe_δ j (SSet.yonedaEquiv τ))
    have : HasLiftingProperty (∂Δ[m + 2] : (Δ[m + 2] : SSet.{u}).Subcomplex).ι p :=
      hp _ (MorphismProperty.monomorphisms.infer_property _)
    let σ : E _⦋m + 2⦌ := SSet.yonedaEquiv hcomm.lift
    have hσ_face (j : Fin (m + 3)) : E.δ j σ = faceE j := by
      have h1 := congrArg (SSet.boundary.ι j ≫ ·) hcomm.fac_left
      rw [SSet.boundary.ι_ι_assoc, hf.ι_desc] at h1
      simpa [f, σ, SSet.stdSimplex.yonedaEquiv_δ_comp] using congrArg SSet.yonedaEquiv h1
    have hσ_mem : σ ∈ (E.rightMappingSpace x y).obj (op ⦋m + 1⦌) := by
      rw [SSet.mem_rightMappingSpace_iff]
      refine ⟨by rw [hσ_face (Fin.last (m + 2)), hface_last], ?_⟩
      have h0 := ((SSet.mem_rightMappingSpace_iff _).1
        (SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin (m + 2)) ≫ s₀)).2).2
      rw [← hface_cast 0, ← hσ_face (0 : Fin (m + 2)).castSucc, SimplicialObject.δ,
        ← Functor.map_comp_apply, ← op_comp] at h0
      rw [← SimplexCategory.joinVertexInr_mk] at h0 ⊢
      exact (congrArg (fun g ↦ E.map g.op σ)
        (SimplexCategory.joinVertexInr_comp_δ_castSucc 0)).symm.trans h0
    refine ⟨⟨{
      l := SSet.yonedaEquiv.symm ⟨σ, hσ_mem⟩
      fac_left := by
        refine SSet.boundary.hom_ext fun j ↦ ?_
        apply SSet.yonedaEquiv.injective
        rw [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        apply Subtype.ext
        rw [SSet.rightMappingSpace.coe_δ, hσ_face j.castSucc, hface_cast j]
      fac_right := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        apply Subtype.ext
        rw [SSet.rightMappingSpace.map_app_coe]
        have h2 := congrArg SSet.yonedaEquiv hcomm.fac_right
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
        exact h2 }⟩⟩

private lemma weakEquivalence_rightMappingSpace_of_areNaturallyEquivalent
    {X : SSet.{u}} [SSet.Quasicategory X] (h : X ⟶ X)
    (heqv : SSet.AreNaturallyEquivalent (𝟙 X) h) (x y : X _⦋0⦌) :
    @WeakEquivalence SSet.{u} _ _ _ (SSet.rightMappingSpace.map x y h)
      SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences := by
  let _ := SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences.{u}
  obtain ⟨H, hH₀, hH₁⟩ :=
    (SSet.areNaturallyEquivalent_iff_exists_codiscreteBool_homotopy (𝟙 X) h).1 heqv
  let J : SSet.{u} := SSet.codiscreteBool.{u}
  let H' : X ⟶ (ihom J).obj X := MonoidalClosed.curry ((β_ J X).hom ≫ H)
  let ev₀ : (ihom J).obj X ⟶ X := SSet.evalAt SSet.codiscreteBoolPt₀ X
  let ev₁ : (ihom J).obj X ⟶ X := SSet.evalAt SSet.codiscreteBoolPt₁ X
  have hcomp₀ : H' ≫ ev₀ = 𝟙 X := by
    dsimp only [H', ev₀]
    rw [SSet.curry_evalAt]
    have hbr : lift (SSet.const SSet.codiscreteBoolPt₀) (𝟙 X) ≫ (β_ J X).hom =
        lift (𝟙 X) (SSet.const SSet.codiscreteBoolPt₀) := by
      dsimp only [J]
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hbr, hH₀]
  have hcomp₁ : H' ≫ ev₁ = h := by
    dsimp only [H', ev₁]
    rw [SSet.curry_evalAt]
    have hbr : lift (SSet.const SSet.codiscreteBoolPt₁) (𝟙 X) ≫ (β_ J X).hom =
        lift (𝟙 X) (SSet.const SSet.codiscreteBoolPt₁) := by
      dsimp only [J]
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hbr, hH₁]
  have hev₀_rlp : (MorphismProperty.monomorphisms SSet.{u}).rlp ev₀ :=
    SSet.evalAt_nerve_codiscrete_rlp_monomorphisms SSet.codiscreteBoolPt₀ X
  have hev₁_rlp : (MorphismProperty.monomorphisms SSet.{u}).rlp ev₁ :=
    SSet.evalAt_nerve_codiscrete_rlp_monomorphisms SSet.codiscreteBoolPt₁ X
  have : WeakEquivalence (SSet.rightMappingSpace.map (H'.app _ x) (H'.app _ y) ev₀) :=
    SSet.modelCategoryQuillen.weakEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_rightMappingSpace_map ev₀ hev₀_rlp _ _)
  have : WeakEquivalence (SSet.rightMappingSpace.map (H'.app _ x) (H'.app _ y) ev₁) :=
    SSet.modelCategoryQuillen.weakEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_rightMappingSpace_map ev₁ hev₁_rlp _ _)
  have h0_comp : SSet.rightMappingSpace.map x y H' ≫
      SSet.rightMappingSpace.map (H'.app _ x) (H'.app _ y) ev₀ =
      SSet.rightMappingSpace.map x y (H' ≫ ev₀) :=
    (SSet.rightMappingSpace.map_comp x y H' ev₀).symm
  have : WeakEquivalence (SSet.rightMappingSpace.map x y H') := by
    have hcomp_id : WeakEquivalence (SSet.rightMappingSpace.map x y (H' ≫ ev₀)) := by
      rw [hcomp₀, SSet.rightMappingSpace.map_id]
      exact SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
    have : WeakEquivalence (SSet.rightMappingSpace.map x y H' ≫
        SSet.rightMappingSpace.map (H'.app _ x) (H'.app _ y) ev₀) := by
      rwa [h0_comp]
    exact weakEquivalence_of_postcomp (SSet.rightMappingSpace.map x y H')
      (SSet.rightMappingSpace.map (H'.app _ x) (H'.app _ y) ev₀)
  rw [← hcomp₁, SSet.rightMappingSpace.map_comp]
  infer_instance

/-- Every categorical equivalence of quasicategories is fully faithful (`SSet.IsFullyFaithful`),
i.e. induces Kan–Quillen weak equivalences on all right mapping spaces. -/
theorem isFullyFaithful_of_isCategoricalEquivalenceMap
    {X Y : SSet.{u}} [SSet.Quasicategory X] [SSet.Quasicategory Y]
    (f : X ⟶ Y) (hf : SSet.IsCategoricalEquivalenceMap f) :
    SSet.IsFullyFaithful f := by
  let _ := SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences.{u}
  rw [SSet.isCategoricalEquivalenceMap_iff,
    SSet.QCat.isCategoricalEquivalence_iff_exists_equivalence] at hf
  obtain ⟨e, he⟩ := hf
  let g : Y ⟶ X := e.inv.hom
  have hfg : SSet.AreNaturallyEquivalent (𝟙 X) (f ≫ g) := by
    have hunit : (𝟙 (⟨X, inferInstance⟩ : SSet.QCat.{u})) ≅ ObjectProperty.homMk f ≫ e.inv :=
      he ▸ e.unit
    have hη : Nonempty ((ObjectProperty.homMk (𝟙 X) :
        (⟨X, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨X, inferInstance⟩) ≅
        ObjectProperty.homMk (f ≫ g)) := ⟨hunit⟩
    exact (SSet.areNaturallyEquivalent_iff_nonempty_qcat_iso (𝟙 X) (f ≫ g)).2 hη
  have hgf : SSet.AreNaturallyEquivalent (𝟙 Y) (g ≫ f) := by
    have hcounit : e.inv ≫ ObjectProperty.homMk f ≅ 𝟙 (⟨Y, inferInstance⟩ : SSet.QCat.{u}) :=
      he ▸ e.counit
    have hε : Nonempty ((ObjectProperty.homMk (g ≫ f) :
        (⟨Y, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨Y, inferInstance⟩) ≅
        ObjectProperty.homMk (𝟙 Y)) := ⟨hcounit⟩
    exact ((SSet.areNaturallyEquivalent_iff_nonempty_qcat_iso (g ≫ f) (𝟙 Y)).2 hε).symm
  refine ⟨fun x y ↦ ?_⟩
  have h1 : WeakEquivalence (SSet.rightMappingSpace.map x y f ≫
      SSet.rightMappingSpace.map (f.app _ x) (f.app _ y) g) := by
    rw [← SSet.rightMappingSpace.map_comp]
    exact weakEquivalence_rightMappingSpace_of_areNaturallyEquivalent (f ≫ g) hfg x y
  have h2 : WeakEquivalence (SSet.rightMappingSpace.map (f.app _ x) (f.app _ y) g ≫
      SSet.rightMappingSpace.map (g.app _ (f.app _ x)) (g.app _ (f.app _ y)) f) := by
    rw [← SSet.rightMappingSpace.map_comp]
    exact weakEquivalence_rightMappingSpace_of_areNaturallyEquivalent (g ≫ f) hgf
      (f.app _ x) (f.app _ y)
  exact SSet.modelCategoryQuillen.weakEquivalence_of_two_out_of_six_first
    (SSet.rightMappingSpace.map x y f)
    (SSet.rightMappingSpace.map (f.app _ x) (f.app _ y) g)
    (SSet.rightMappingSpace.map (g.app _ (f.app _ x)) (g.app _ (f.app _ y)) f)

end CategoricalEquivFullyFaithful

/-! ### 3. Pinched-Simplex Quillen Equivalence `pinchedLeft ⊣ pinchedRight` -/

section PinchedAdjunction

/-- Left adjoint `pinchedLeft : SSet.{u} ⥤ SSet.{u}` to `pinchedRight`. -/
@[expose] noncomputable def pinchedLeft : SSet.{u} ⥤ SSet.{u} :=
  (uliftYoneda.{u} (C := SimplexCategory)).leftKanExtension pinchedSimplex.{u}

/-- The pinched-simplex adjunction `pinchedLeft ⊣ pinchedRight`. -/
noncomputable def pinchedAdj : pinchedLeft.{u} ⊣ pinchedRight.{u} :=
  (Presheaf.restrictedULiftYonedaAdjunction.{u}
    ((uliftYoneda.{u} (C := SimplexCategory)).leftKanExtensionUnit
      pinchedSimplex.{u})).ofNatIsoRight
    pinchedRightIsoRestrictedULiftYoneda.{u}

instance instJbrU24 : pinchedLeft.{u}.IsLeftAdjoint := pinchedAdj.{u}.isLeftAdjoint

instance instJbrU25 : PreservesColimitsOfSize.{u, u} pinchedLeft.{u} :=
  pinchedAdj.{u}.leftAdjoint_preservesColimits

/-- `pinchedRight` preserves Kan trivial fibrations (`monomorphisms.rlp`). -/
theorem rlp_monomorphisms_pinchedRight_map {K L : SSet.{u}} (p : K ⟶ L)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pinchedRight.{u}.map p) := by
  have hsurj : Function.Surjective (twoObjCatFunctor.{u}.map p).obj := fun x ↦ ⟨x, rfl⟩
  have hloc (x y : twoObjCatFunctor.{u}.obj K) :
      SSet.modelCategoryQuillen.I.rlp ((twoObjCatFunctor.{u}.map p).map x y) := by
    rw [← SSet.rlp_monomorphisms]
    cases x <;> cases y
    · exact MorphismProperty.of_isIso _ (𝟙 _)
    · exact hp
    · exact MorphismProperty.of_isIso _ (𝟙 _)
    · exact MorphismProperty.of_isIso _ (𝟙 _)
  let φ := CategoryTheory.simplicialNerveFunctor.{u, u}.map (twoObjCatFunctor.{u}.map p)
  have hnerve := rlp_monomorphisms_simplicialNerveMap_of_surj_localTrivFib
    (twoObjCatFunctor.{u}.map p) hsurj hloc
  let v₀ := (SimplicialNerve.vertexEquiv (ForgetEnrichment SSet.{u} (twoObjCat.{u} K))).symm
    (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) TwoObj.src)
  let v₁ := (SimplicialNerve.vertexEquiv (ForgetEnrichment SSet.{u} (twoObjCat.{u} K))).symm
    (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) TwoObj.tgt)
  have hrm := rlp_monomorphisms_rightMappingSpace_map φ hnerve v₀ v₁
  let F : EnrichedFunctor SSet.{u}
      (ForgetEnrichment SSet.{u} (twoObjCat.{u} K))
      (ForgetEnrichment SSet.{u} (twoObjCat.{u} L)) :=
    twoObjCatFunctor.{u}.map p
  have hv₀ : φ.app (op ⦋0⦌) v₀ =
      (SimplicialNerve.vertexEquiv (ForgetEnrichment SSet.{u} (twoObjCat.{u} L))).symm
        (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} L) TwoObj.src) :=
    SimplicialNerve.simplicialNerveMap_app_zero_vertexEquiv_symm F
      (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) TwoObj.src)
  have hv₁ : φ.app (op ⦋0⦌) v₁ =
      (SimplicialNerve.vertexEquiv (ForgetEnrichment SSet.{u} (twoObjCat.{u} L))).symm
        (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} L) TwoObj.tgt) :=
    SimplicialNerve.simplicialNerveMap_app_zero_vertexEquiv_symm F
      (ForgetEnrichment.of SSet.{u} (C := twoObjCat.{u} K) TwoObj.tgt)
  have heq : (CategoryTheory.simplicialNerveFunctor.{u, u}.obj (twoObjCat.{u} L)).rightMappingSpace
      (φ.app (op ⦋0⦌) v₀) (φ.app (op ⦋0⦌) v₁) = pinchedRightSubcomplex.{u} L := by
    rw [hv₀, hv₁]
  have hfac : pinchedRight.{u}.map p =
      SSet.rightMappingSpace.map v₀ v₁ φ ≫ (SSet.Subcomplex.eqToIso heq).hom := by
    ext d s
    apply Subtype.ext
    change φ.app (op (SimplexCategory.joinVertex.obj d.unop)) s.1 =
      ((SSet.rightMappingSpace.map v₀ v₁ φ).app d s).1
    exact (SSet.rightMappingSpace.map_app_coe φ s).symm
  rw [hfac]
  exact MorphismProperty.comp_mem _ _ _ hrm (MorphismProperty.of_isIso _ _)

/-- `pinchedLeft` preserves all monomorphisms. -/
theorem mono_pinchedLeft_map {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Mono (pinchedLeft.{u}.map f) := by
  have hllp : (MorphismProperty.monomorphisms SSet.{u}).rlp.llp (pinchedLeft.{u}.map f) := by
    intro X Y p hp
    exact (pinchedAdj.{u}.hasLiftingProperty_iff f p).2
      (rlp_monomorphisms_pinchedRight_map p hp f (MorphismProperty.monomorphisms.infer_property f))
  rw [SSet.llp_rlp_monomorphisms_eq] at hllp
  exact hllp

/-- The natural transformation `pinchedLeft ⟶ 𝟭 SSet.{u}` induced by `pinchedSimplexProj`. -/
noncomputable def pinchedLeftToId : pinchedLeft.{u} ⟶ 𝟭 SSet.{u} :=
  Functor.descOfIsLeftKanExtension _
    ((uliftYoneda.{u} (C := SimplexCategory)).leftKanExtensionUnit pinchedSimplex.{u})
    (𝟭 SSet.{u}) pinchedSimplexProj.{u}

@[simp] lemma pinchedLeftToId_stdSimplex_eq (n : SimplexCategory) :
    ((uliftYoneda.{u} (C := SimplexCategory)).leftKanExtensionUnit pinchedSimplex.{u}).app n ≫
      pinchedLeftToId.{u}.app (SSet.stdSimplex.{u}.obj n) = pinchedSimplexProj.{u}.app n := by
  have h := Functor.descOfIsLeftKanExtension_fac _
    ((uliftYoneda.{u} (C := SimplexCategory)).leftKanExtensionUnit pinchedSimplex.{u})
    (𝟭 SSet.{u}) pinchedSimplexProj.{u}
  exact congrArg (fun α ↦ α.app n) h

private lemma weakEquivalence_pinchedLeftToId_stdSimplex (n : SimplexCategory) :
    @WeakEquivalence SSet.{u} _ _ _ (pinchedLeftToId.{u}.app (SSet.stdSimplex.{u}.obj n))
      SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences := by
  let _ := SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences.{u}
  have hiso : IsIso (((uliftYoneda.{u} (C := SimplexCategory)).leftKanExtensionUnit
      pinchedSimplex.{u}).app n) := inferInstance
  have h1 : WeakEquivalence
      (((uliftYoneda.{u} (C := SimplexCategory)).leftKanExtensionUnit pinchedSimplex.{u}).app n) :=
    SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
  have h2 : WeakEquivalence
      (((uliftYoneda.{u} (C := SimplexCategory)).leftKanExtensionUnit pinchedSimplex.{u}).app n ≫
        pinchedLeftToId.{u}.app (SSet.stdSimplex.{u}.obj n)) := by
    rw [pinchedLeftToId_stdSimplex_eq]
    exact (HomotopicalAlgebra.weakEquivalence_iff _).2 (weakEquivalence_pinchedSimplexProj n)
  exact weakEquivalence_of_precomp
    (((uliftYoneda.{u} (C := SimplexCategory)).leftKanExtensionUnit pinchedSimplex.{u}).app n)
    (pinchedLeftToId.{u}.app (SSet.stdSimplex.{u}.obj n))

private lemma sigma_fst_eq_const {J T : Type*} {Y : J → Type*}
    [TopologicalSpace T] [PreconnectedSpace T] [∀ j, TopologicalSpace (Y j)]
    (f : C(T, Σ j, Y j)) (t₀ t : T) : (f t).1 = (f t₀).1 := by
  let s : Set T := f ⁻¹' (Set.range (Sigma.mk (f t₀).1))
  have hs_clopen : IsClopen s :=
    ⟨(isClosed_range_sigmaMk (i := (f t₀).1)).preimage f.continuous,
     (isOpen_range_sigmaMk (i := (f t₀).1)).preimage f.continuous⟩
  have hs_eq : s = Set.univ :=
    IsClopen.eq_univ hs_clopen ⟨t₀, Set.mem_range.2 ⟨(f t₀).2, rfl⟩⟩
  obtain ⟨y, hy⟩ := hs_eq ▸ Set.mem_univ t
  exact (congrArg Sigma.fst hy).symm

private def sigmaLift {J T : Type*} {Y : J → Type*}
    [TopologicalSpace T] [∀ j, TopologicalSpace (Y j)]
    (f : C(T, Σ j, Y j)) (j : J) (hf : ∀ t, (f t).1 = j) : C(T, Y j) where
  toFun t := cast (congrArg Y (hf t)) (f t).2
  continuous_toFun := by
    have hemb : Topology.IsEmbedding (Sigma.mk j : Y j → Σ j', Y j') :=
      Topology.IsEmbedding.sigmaMk
    rw [hemb.continuous_iff]
    have heq : (Sigma.mk j ∘ fun t ↦ cast (congrArg Y (hf t)) (f t).2) = f := by
      funext t; exact Sigma.ext (hf t).symm (cast_heq _ _)
    rw [heq]; exact f.continuous

private lemma sigmaMk_sigmaLift {J T : Type*} {Y : J → Type*}
    [TopologicalSpace T] [∀ j, TopologicalSpace (Y j)]
    (f : C(T, Σ j, Y j)) (j : J) (hf : ∀ t, (f t).1 = j) (t : T) :
    Sigma.mk j (sigmaLift f j hf t) = f t :=
  Sigma.ext (hf t).symm (cast_heq _ _)

private lemma sigmaLift_eq {J T : Type*} {Y : J → Type*}
    [TopologicalSpace T] [∀ j, TopologicalSpace (Y j)]
    (f : C(T, Σ j, Y j)) (j : J) (hf : ∀ t, (f t).1 = j) {t : T} {y : Y j}
    (h : f t = ⟨j, y⟩) : sigmaLift f j hf t = y :=
  eq_of_heq (Sigma.mk.inj ((sigmaMk_sigmaLift f j hf t).trans h)).2

/-- A coproduct of Kan–Quillen weak equivalences in `SSet.{u}` is a Kan–Quillen weak equivalence. -/
theorem weakEquivalence_sigmaMap {J : Type u} {A B : J → SSet.{u}}
    (f : ∀ j, A j ⟶ B j)
    (hf : ∀ j, @WeakEquivalence SSet.{u} _ _ _ (f j)
      SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences) :
    @WeakEquivalence SSet.{u} _ _ _ (Limits.Sigma.map f)
      SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences := by
  let _ := SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences.{u}
  rw [SSet.modelCategoryQuillen.weakEquivalence_iff]
  let eA : |∐ A| ≅ (∐ fun j ↦ |A j|) := Limits.PreservesCoproduct.iso SSet.toTop A
  let eB : |∐ B| ≅ (∐ fun j ↦ |B j|) := Limits.PreservesCoproduct.iso SSet.toTop B
  have hsq : eA.inv ≫ SSet.toTop.map (Limits.Sigma.map f) =
      Limits.Sigma.map (fun j ↦ SSet.toTop.map (f j)) ≫ eB.inv := by
    apply Limits.Sigma.hom_ext
    intro j
    rw [← Category.assoc, PreservesCoproduct.inv_hom, ι_comp_sigmaComparison,
      ← SSet.toTop.map_comp, Sigma.ι_map, SSet.toTop.map_comp, Sigma.ι_map_assoc,
      PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
  have htop : (Limits.Sigma.map (fun j ↦ SSet.toTop.map (f j))).hom.IsWeakHomotopyEquivalence := by
    have htop_j (j : J) : (SSet.toTop.map (f j)).hom.IsWeakHomotopyEquivalence :=
      (SSet.modelCategoryQuillen.weakEquivalence_iff (f j)).1 (hf j)
    let eTopA : TopCat.of (Σ j : J, |A j|) ≅ (∐ fun j ↦ |A j|) :=
      (TopCat.sigmaCofanIsColimit (fun j ↦ |A j|)).coconePointUniqueUpToIso (coproductIsCoproduct _)
    let eTopB : TopCat.of (Σ j : J, |B j|) ≅ (∐ fun j ↦ |B j|) :=
      (TopCat.sigmaCofanIsColimit (fun j ↦ |B j|)).coconePointUniqueUpToIso (coproductIsCoproduct _)
    let g : TopCat.of (Σ j : J, |A j|) ⟶ TopCat.of (Σ j : J, |B j|) :=
      TopCat.ofHom ⟨Sigma.map id fun j ↦ (SSet.toTop.map (f j)).hom,
        continuous_sigma fun j ↦ continuous_sigmaMk.comp (SSet.toTop.map (f j)).hom.continuous⟩
    have hgsq : eTopA.hom ≫ Limits.Sigma.map (fun j ↦ SSet.toTop.map (f j)) = g ≫ eTopB.hom := by
      refine (TopCat.sigmaCofanIsColimit (fun j ↦ |A j|)).hom_ext fun ⟨j⟩ ↦ ?_
      have h1 := (TopCat.sigmaCofanIsColimit (fun j ↦ |A j|)).comp_coconePointUniqueUpToIso_hom
        (coproductIsCoproduct _) ⟨j⟩
      have h2 := (TopCat.sigmaCofanIsColimit (fun j ↦ |B j|)).comp_coconePointUniqueUpToIso_hom
        (coproductIsCoproduct _) ⟨j⟩
      have hg_inj : (TopCat.sigmaCofan (fun j ↦ |A j|)).ι.app ⟨j⟩ ≫ g =
          SSet.toTop.map (f j) ≫ (TopCat.sigmaCofan (fun j ↦ |B j|)).ι.app ⟨j⟩ :=
        TopCat.ext fun _ ↦ rfl
      calc (TopCat.sigmaCofan (fun j ↦ |A j|)).ι.app ⟨j⟩ ≫
            (eTopA.hom ≫ Limits.Sigma.map (fun j ↦ SSet.toTop.map (f j)))
          = ((TopCat.sigmaCofan (fun j ↦ |A j|)).ι.app ⟨j⟩ ≫ eTopA.hom) ≫
              Limits.Sigma.map (fun j ↦ SSet.toTop.map (f j)) := (Category.assoc _ _ _).symm
        _ = Sigma.ι (fun j ↦ |A j|) j ≫ Limits.Sigma.map (fun j ↦ SSet.toTop.map (f j)) := by
            rw [h1]; rfl
        _ = SSet.toTop.map (f j) ≫ Sigma.ι (fun j ↦ |B j|) j := Sigma.ι_map _ j
        _ = SSet.toTop.map (f j) ≫ ((TopCat.sigmaCofan (fun j ↦ |B j|)).ι.app ⟨j⟩ ≫ eTopB.hom) := by
            rw [h2]; rfl
        _ = (SSet.toTop.map (f j) ≫ (TopCat.sigmaCofan (fun j ↦ |B j|)).ι.app ⟨j⟩) ≫ eTopB.hom :=
            (Category.assoc _ _ _).symm
        _ = ((TopCat.sigmaCofan (fun j ↦ |A j|)).ι.app ⟨j⟩ ≫ g) ≫ eTopB.hom := by
            rw [← hg_inj]; rfl
        _ = (TopCat.sigmaCofan (fun j ↦ |A j|)).ι.app ⟨j⟩ ≫ g ≫ eTopB.hom := Category.assoc _ _ _
    have hg_whe : g.hom.IsWeakHomotopyEquivalence := by
      rw [ContinuousMap.isWeakHomotopyEquivalence_iff_joined]
      refine ⟨fun ⟨j, y⟩ ↦ ?_, fun ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ ⟨p⟩ ↦ ?_, fun k ⟨j, x⟩ ↦ ⟨?_, ?_⟩⟩
      · obtain ⟨a, ha⟩ := (htop_j j).exists_joined y
        exact ⟨⟨j, a⟩, ha.map continuous_sigmaMk⟩
      · have hp_fst (t : unitInterval) : (p t).1 = j₁ :=
          (sigma_fst_eq_const p.toContinuousMap 0 t).trans (congrArg Sigma.fst p.source)
        have hj : j₂ = j₁ := (congrArg Sigma.fst p.target).symm.trans (hp_fst 1)
        subst hj
        let p' : Path ((SSet.toTop.map (f j₂)).hom x₁) ((SSet.toTop.map (f j₂)).hom x₂) :=
          { toContinuousMap := sigmaLift p.toContinuousMap j₂ hp_fst
            source' := sigmaLift_eq p.toContinuousMap j₂ hp_fst p.source
            target' := sigmaLift_eq p.toContinuousMap j₂ hp_fst p.target }
        exact ((htop_j j₂).joined_iff.1 ⟨p'⟩).map continuous_sigmaMk
      · intro a b hab
        induction a using _root_.Quotient.inductionOn with | h α =>
        induction b using _root_.Quotient.inductionOn with | h β =>
        have hbd0 : (0 : Fin (k + 1) → unitInterval) ∈ Cube.boundary (Fin (k + 1)) :=
          ⟨0, Or.inl rfl⟩
        have hα_fst (t : Fin (k + 1) → unitInterval) : (α t).1 = j :=
          (sigma_fst_eq_const α.1 0 t).trans (congrArg Sigma.fst (α.2 0 hbd0))
        have hβ_fst (t : Fin (k + 1) → unitInterval) : (β t).1 = j :=
          (sigma_fst_eq_const β.1 0 t).trans (congrArg Sigma.fst (β.2 0 hbd0))
        let α' : GenLoop (Fin (k + 1)) |A j| x :=
          ⟨sigmaLift α.1 j hα_fst, fun t ht ↦ sigmaLift_eq α.1 j hα_fst (α.2 t ht)⟩
        let β' : GenLoop (Fin (k + 1)) |A j| x :=
          ⟨sigmaLift β.1 j hβ_fst, fun t ht ↦ sigmaLift_eq β.1 j hβ_fst (β.2 t ht)⟩
        obtain ⟨H⟩ := _root_.Quotient.exact hab
        have hH_fst (p : unitInterval × (Fin (k + 1) → unitInterval)) : (H p).1 = j :=
          (sigma_fst_eq_const H.toContinuousMap (0, 0) p).trans (by
            have h0 : H (0, 0) = g.hom (α 0) := by
              have := H.apply_zero 0
              simp only [GenLoop.coe_coe, GenLoop.map_apply] at this
              exact this
            change (H (0, 0)).1 = j
            rw [h0]; exact hα_fst 0)
        have hH' : GenLoop.Homotopic
            (GenLoop.map (SSet.toTop.map (f j)).hom rfl α')
            (GenLoop.map (SSet.toTop.map (f j)).hom rfl β') :=
          ⟨{ toContinuousMap := sigmaLift H.toContinuousMap j hH_fst
             map_zero_left := fun t ↦ sigmaLift_eq H.toContinuousMap j hH_fst (by
               have h0 : H (0, t) = g.hom (α t) := by
                 have := H.apply_zero t
                 simp only [GenLoop.coe_coe, GenLoop.map_apply] at this
                 exact this
               exact h0.trans (by
                 change g.hom (α.1 t) = _
                 rw [← sigmaMk_sigmaLift α.1 j hα_fst t]
                 simp only [GenLoop.coe_coe, GenLoop.map_apply]; rfl))
             map_one_left := fun t ↦ sigmaLift_eq H.toContinuousMap j hH_fst (by
               have h1 : H (1, t) = g.hom (β t) := by
                 have := H.apply_one t
                 simp only [GenLoop.coe_coe, GenLoop.map_apply] at this
                 exact this
               exact h1.trans (by
                 change g.hom (β.1 t) = _
                 rw [← sigmaMk_sigmaLift β.1 j hβ_fst t]
                 simp only [GenLoop.coe_coe, GenLoop.map_apply]; rfl))
             prop' := fun s t ht ↦ sigmaLift_eq H.toContinuousMap j hH_fst (by
               have hb : H (s, t) = g.hom (α t) := by
                 have := H.prop' s t ht
                 simp only [GenLoop.coe_coe, GenLoop.map_apply] at this
                 exact this
               exact hb.trans (by
                 change g.hom (α.1 t) = _
                 rw [← sigmaMk_sigmaLift α.1 j hα_fst t]
                 simp only [GenLoop.coe_coe, GenLoop.map_apply]; rfl)) }⟩
        obtain ⟨K⟩ := _root_.Quotient.exact (((htop_j j).bijective (k + 1) x).1
          (_root_.Quotient.sound hH'))
        refine _root_.Quotient.sound ⟨{
          toFun := fun p ↦ ⟨j, K p⟩
          continuous_toFun := continuous_sigmaMk.comp K.continuous
          map_zero_left := fun t ↦ by
            have h0 : K (0, t) = α' t := K.apply_zero t
            change Sigma.mk j (K (0, t)) = α t
            rw [h0]; exact sigmaMk_sigmaLift α.1 j hα_fst t
          map_one_left := fun t ↦ by
            have h1 : K (1, t) = β' t := K.apply_one t
            change Sigma.mk j (K (1, t)) = β t
            rw [h1]; exact sigmaMk_sigmaLift β.1 j hβ_fst t
          prop' := fun s t ht ↦ by
            have hb : K (s, t) = α' t := K.prop' s t ht
            change Sigma.mk j (K (s, t)) = α t
            rw [hb]; exact sigmaMk_sigmaLift α.1 j hα_fst t }⟩
      · intro z
        induction z using _root_.Quotient.inductionOn with | h γ =>
        have hbd0 : (0 : Fin (k + 1) → unitInterval) ∈ Cube.boundary (Fin (k + 1)) :=
          ⟨0, Or.inl rfl⟩
        have hγ_fst (t : Fin (k + 1) → unitInterval) : (γ t).1 = j :=
          (sigma_fst_eq_const γ.1 0 t).trans (congrArg Sigma.fst (γ.2 0 hbd0))
        let γ' : GenLoop (Fin (k + 1)) |B j| ((SSet.toTop.map (f j)).hom x) :=
          ⟨sigmaLift γ.1 j hγ_fst, fun t ht ↦ sigmaLift_eq γ.1 j hγ_fst (γ.2 t ht)⟩
        obtain ⟨a, ha⟩ := ((htop_j j).bijective (k + 1) x).2 ⟦γ'⟧
        induction a using _root_.Quotient.inductionOn with | h α =>
        obtain ⟨H⟩ := _root_.Quotient.exact ha
        let αS : GenLoop (Fin (k + 1)) (TopCat.of (Σ j : J, |A j|)) ⟨j, x⟩ :=
          ⟨⟨fun t ↦ ⟨j, α t⟩, continuous_sigmaMk.comp α.1.continuous⟩,
           fun t ht ↦ Sigma.ext rfl (heq_of_eq (α.2 t ht))⟩
        refine ⟨⟦αS⟧, _root_.Quotient.sound ⟨{
          toFun := fun p ↦ ⟨j, H p⟩
          continuous_toFun := continuous_sigmaMk.comp H.continuous
          map_zero_left := fun t ↦ by
            have h0 : H (0, t) = (SSet.toTop.map (f j)).hom (α t) := by
              have := H.apply_zero t
              simp only [GenLoop.coe_coe, GenLoop.map_apply] at this
              exact this
            change (⟨j, H (0, t)⟩ : Σ j' : J, |B j'|) = _
            rw [h0]; simp only [GenLoop.coe_coe, GenLoop.map_apply]; rfl
          map_one_left := fun t ↦ by
            have h1 : H (1, t) = γ' t := H.apply_one t
            change (⟨j, H (1, t)⟩ : Σ j' : J, |B j'|) = γ t
            rw [h1]; exact sigmaMk_sigmaLift γ.1 j hγ_fst t
          prop' := fun s t ht ↦ by
            have hb : H (s, t) = (SSet.toTop.map (f j)).hom (α t) := by
              have := H.prop' s t ht
              simp only [GenLoop.coe_coe, GenLoop.map_apply] at this
              exact this
            change (⟨j, H (s, t)⟩ : Σ j' : J, |B j'|) = _
            rw [hb]; simp only [GenLoop.coe_coe, GenLoop.map_apply]; rfl }⟩⟩
    have hcomp : TauCeti.TopCat.weakEquivalences (g ≫ eTopB.hom) :=
      TauCeti.TopCat.weakEquivalences.comp_mem _ _
        ((TauCeti.TopCat.mem_weakEquivalences_iff g).2 hg_whe)
        (MorphismProperty.of_isIso _ eTopB.hom)
    rw [← hgsq] at hcomp
    exact (TauCeti.TopCat.mem_weakEquivalences_iff _).1
      ((TauCeti.TopCat.weakEquivalences.cancel_left_of_respectsIso eTopA.hom _).1 hcomp)
  have hcomp : TauCeti.TopCat.weakEquivalences
      (Limits.Sigma.map (fun j ↦ SSet.toTop.map (f j)) ≫ eB.inv) :=
    TauCeti.TopCat.weakEquivalences.comp_mem _ _
      ((TauCeti.TopCat.mem_weakEquivalences_iff _).2 htop)
      (MorphismProperty.of_isIso _ eB.inv)
  rw [← hsq] at hcomp
  exact (TauCeti.TopCat.mem_weakEquivalences_iff _).1
    ((TauCeti.TopCat.weakEquivalences.cancel_left_of_respectsIso eA.inv _).1 hcomp)

private lemma weakEquivalence_natTrans_sigma {F G : SSet.{u} ⥤ SSet.{u}}
    [PreservesColimitsOfSize.{u, u} F] [PreservesColimitsOfSize.{u, u} G]
    (α : F ⟶ G) {J : Type u} (A : J → SSet.{u})
    (hA : ∀ j, @WeakEquivalence SSet.{u} _ _ _ (α.app (A j))
      SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences) :
    @WeakEquivalence SSet.{u} _ _ _ (α.app (∐ A))
      SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences := by
  let _ := SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences.{u}
  let eF : F.obj (∐ A) ≅ (∐ fun j ↦ F.obj (A j)) := Limits.PreservesCoproduct.iso F A
  let eG : G.obj (∐ A) ≅ (∐ fun j ↦ G.obj (A j)) := Limits.PreservesCoproduct.iso G A
  have hcomp : eF.inv ≫ α.app (∐ A) = Limits.Sigma.map (fun j ↦ α.app (A j)) ≫ eG.inv := by
    apply Limits.Sigma.hom_ext
    intro j
    rw [← Category.assoc, PreservesCoproduct.inv_hom, ι_comp_sigmaComparison, α.naturality,
      Sigma.ι_map_assoc, PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
  have h1 : WeakEquivalence eF.inv := SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
  have h2 : WeakEquivalence (Limits.Sigma.map (fun j ↦ α.app (A j))) :=
    weakEquivalence_sigmaMap (fun j ↦ α.app (A j)) hA
  have h3 : WeakEquivalence eG.inv := SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
  have h4 : WeakEquivalence (eF.inv ≫ α.app (∐ A)) := by rw [hcomp]; infer_instance
  exact weakEquivalence_of_precomp eF.inv (α.app (∐ A))

/-- If `F, G : SSet.{u} ⥤ SSet.{u}` preserve colimits and monomorphisms and `α : F ⟶ G` is a
Kan–Quillen weak equivalence on every standard simplex `Δ[n]`, then `α.app X` is a Kan–Quillen weak
equivalence for every simplicial set `X`. -/
theorem weakEquivalence_natTrans_of_stdSimplex {F G : SSet.{u} ⥤ SSet.{u}}
    [PreservesColimitsOfSize.{u, u} F] [PreservesColimitsOfSize.{u, u} G]
    (hF_mono : ∀ ⦃A B : SSet.{u}⦄ (f : A ⟶ B) [Mono f], Mono (F.map f))
    (hG_mono : ∀ ⦃A B : SSet.{u}⦄ (f : A ⟶ B) [Mono f], Mono (G.map f))
    (α : F ⟶ G)
    (hα : ∀ n : SimplexCategory, @WeakEquivalence SSet.{u} _ _ _
      (α.app (SSet.stdSimplex.{u}.obj n))
      SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences)
    (X : SSet.{u}) :
    @WeakEquivalence SSet.{u} _ _ _ (α.app X)
      SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences := by
  let _ := SSet.modelCategoryQuillen.instModelCategory.{u}
  have hCof_mono : ∀ {A B : SSet.{u}} (f : A ⟶ B) [Mono f], Cofibration f := fun f _ ↦
    (cofibration_iff f).2 (by
      rw [SSet.modelCategoryQuillen.cofibrations_eq]
      exact MorphismProperty.monomorphisms.infer_property f)
  have hSkel : ∀ (n : ℕ) (Y : SSet.{u}),
      WeakEquivalence (α.app ((SSet.relativeCellComplex Y).F.obj n)) := by
    intro n
    induction n with
    | zero =>
      intro Y
      have hbot : IsInitial ((SSet.relativeCellComplex Y).F.obj 0) :=
        IsInitial.ofIso SSet.Subcomplex.isInitialBot
          ((SSet.relativeCellComplex Y).isoBot.symm)
      have hFbot : IsInitial (F.obj ((SSet.relativeCellComplex Y).F.obj 0)) :=
        IsInitial.isInitialObj F _ hbot
      have hGbot : IsInitial (G.obj ((SSet.relativeCellComplex Y).F.obj 0)) :=
        IsInitial.isInitialObj G _ hbot
      have : IsIso (α.app ((SSet.relativeCellComplex Y).F.obj 0)) :=
        ⟨hGbot.to _, hFbot.hom_ext _ _, hGbot.hom_ext _ _⟩
      exact SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
    | succ d ih =>
      intro Y
      have hBdry_weq : WeakEquivalence (α.app (∂Δ[d] : SSet.{u})) := by
        have htop : SSet.skeletonOfMono
            ((⊥ : (∂Δ[d] : SSet.{u}).Subcomplex).ι) d = ⊤ := by
          rw [SSet.Subcomplex.eq_top_iff_of_hasDimensionLT _ d]
          intro i hi
          rw [SSet.skeletonOfMono_obj_eq_top _ hi]
          exact Set.subset_univ _
        let eB : ((SSet.relativeCellComplex (∂Δ[d] : SSet.{u})).F.obj d) ≅ (∂Δ[d] : SSet.{u}) :=
          SSet.Subcomplex.eqToIso htop ≪≫ SSet.Subcomplex.topIso _
        have h1 : WeakEquivalence (F.map eB.hom) :=
          SSet.modelCategoryQuillen.weakEquivalence_of_isIso _
        have h2 : WeakEquivalence (F.map eB.hom ≫ α.app (∂Δ[d] : SSet.{u})) := by
          rw [α.naturality]
          have := ih (∂Δ[d] : SSet.{u})
          have := SSet.modelCategoryQuillen.weakEquivalence_of_isIso (G.map eB.hom)
          infer_instance
        exact weakEquivalence_of_precomp (F.map eB.hom) (α.app (∂Δ[d] : SSet.{u}))
      let iY := (⊥ : Y.Subcomplex).ι
      have hpo : IsPushout (SSet.relativeCellComplexOfMono.l iY d)
          (SSet.relativeCellComplexOfMono.t iY d)
          (SSet.relativeCellComplexOfMono.b iY d)
          (SSet.relativeCellComplexOfMono.r iY d) :=
        (SSet.relativeCellComplexOfMono.isPushout iY d).flip
      have hpoF := hpo.map F
      have hpoG := hpo.map G
      have : Mono (SSet.relativeCellComplexOfMono.l iY d) := inferInstance
      have : Mono (F.map (SSet.relativeCellComplexOfMono.l iY d)) := hF_mono _
      have : Mono (G.map (SSet.relativeCellComplexOfMono.l iY d)) := hG_mono _
      have : Cofibration (F.map (SSet.relativeCellComplexOfMono.l iY d)) := hCof_mono _
      have : Cofibration (G.map (SSet.relativeCellComplexOfMono.l iY d)) := hCof_mono _
      have : WeakEquivalence (α.app (SSet.relativeCellComplexOfMono.sigmaBoundary iY d)) :=
        weakEquivalence_natTrans_sigma α _ (fun _ ↦ hBdry_weq)
      have : WeakEquivalence (α.app (SSet.relativeCellComplexOfMono.sigmaStdSimplex iY d)) :=
        weakEquivalence_natTrans_sigma α _ (fun _ ↦ hα ⦋d⦌)
      have : WeakEquivalence (α.app ((SSet.skeletonOfMono iY d : SSet.{u}))) := ih Y
      exact HomotopicalAlgebra.weakEquivalence_of_isPushout_gluing hpoF hpoG
        (α.naturality _) (α.naturality _) (α.naturality _) (α.naturality _)
  let rc := SSet.relativeCellComplex X
  let cX : Cocone rc.F := Cocone.mk X rc.incl
  have hcX : IsColimit cX := rc.isColimit
  let down : AsSmall.{u} ℕ ⥤ ℕ := AsSmall.down
  have : down.Final := inferInstanceAs AsSmall.equiv.inverse.Final
  have hcX' : IsColimit (cX.whisker down) :=
    (Functor.Final.isColimitWhiskerEquiv down cX).2 hcX
  have hcF : IsColimit (F.mapCocone (cX.whisker down)) := isColimitOfPreserves F hcX'
  have hcG : IsColimit (G.mapCocone (cX.whisker down)) := isColimitOfPreserves G hcX'
  have hMonoRc : ∀ ⦃m n : ℕ⦄ (ψ : m ⟶ n), Mono (rc.F.map ψ) := by
    intro m n ψ
    change Mono (SSet.Subcomplex.homOfLE
      ((SSet.skeletonOfMono ((⊥ : X.Subcomplex).ι)).monotone (leOfHom ψ)))
    infer_instance
  have hMonoF : ∀ ⦃i j : AsSmall.{u} ℕ⦄ (φ : i ⟶ j), Mono (((down ⋙ rc.F) ⋙ F).map φ) := by
    intro i j φ
    have : Mono (rc.F.map (down.map φ)) := hMonoRc (down.map φ)
    exact hF_mono (rc.F.map (down.map φ))
  have hMonoG : ∀ ⦃i j : AsSmall.{u} ℕ⦄ (φ : i ⟶ j), Mono (((down ⋙ rc.F) ⋙ G).map φ) := by
    intro i j φ
    have : Mono (rc.F.map (down.map φ)) := hMonoRc (down.map φ)
    exact hG_mono (rc.F.map (down.map φ))
  exact SSet.modelCategoryQuillen.weakEquivalence_colimit_map_of_mono hcF hcG hMonoF hMonoG
    (Functor.whiskerLeft (down ⋙ rc.F) α) (fun j ↦ hSkel (down.obj j) X)
    (α.app X) (fun j ↦ α.naturality (rc.incl.app (down.obj j)))

/-- For every simplicial set `X`, `pinchedLeftToId.app X : pinchedLeft.obj X ⟶ X` is a
Kan–Quillen weak equivalence. -/
theorem weakEquivalence_pinchedLeftToId (X : SSet.{u}) :
    @WeakEquivalence SSet.{u} _ _ _ (pinchedLeftToId.{u}.app X)
      SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences :=
  weakEquivalence_natTrans_of_stdSimplex
    (fun _ _ f _ ↦ mono_pinchedLeft_map f)
    (fun _ _ _ h ↦ h)
    pinchedLeftToId.{u}
    weakEquivalence_pinchedLeftToId_stdSimplex X

/-- `pinchedAdj : pinchedLeft ⊣ pinchedRight` is a Quillen adjunction on
`SSet.modelCategoryQuillen`. -/
theorem isQuillen_pinchedAdj :
    @Adjunction.IsQuillen SSet.{u} _ SSet.{u} _
      SSet.modelCategoryQuillen.instModelCategory.categoryWithCofibrations
      SSet.modelCategoryQuillen.instModelCategory.categoryWithWeakEquivalences
      SSet.modelCategoryQuillen.instModelCategory.categoryWithCofibrations
      SSet.modelCategoryQuillen.instModelCategory.categoryWithWeakEquivalences
      _ _ pinchedAdj.{u} := by
  let _ := SSet.modelCategoryQuillen.instModelCategory.{u}
  rw [pinchedAdj.{u}.isQuillen_iff, Functor.isLeftQuillen_iff]
  refine ⟨fun {A B} i hi ↦ ?_, fun {A B} j hj hjW ↦ ?_⟩
  · have : Mono i := (SSet.modelCategoryQuillen.cofibration_iff i).1 hi
    have : Mono (pinchedLeft.{u}.map i) := mono_pinchedLeft_map i
    exact SSet.modelCategoryQuillen.cofibration_of_mono _
  · have : WeakEquivalence (pinchedLeftToId.{u}.app A) := weakEquivalence_pinchedLeftToId A
    have : WeakEquivalence (pinchedLeftToId.{u}.app B) := weakEquivalence_pinchedLeftToId B
    have hcomp : WeakEquivalence (pinchedLeft.{u}.map j ≫ pinchedLeftToId.{u}.app B) := by
      rw [pinchedLeftToId.{u}.naturality]
      infer_instance
    exact weakEquivalence_of_postcomp (pinchedLeft.{u}.map j) (pinchedLeftToId.{u}.app B)

/-- `pinchedAdj : pinchedLeft ⊣ pinchedRight` is a Quillen equivalence on
`SSet.modelCategoryQuillen`. -/
theorem isQuillenEquivalence_pinchedAdj :
    @Adjunction.IsQuillenEquivalence SSet.{u} _ SSet.modelCategoryQuillen.instModelCategory
      SSet.{u} _ SSet.modelCategoryQuillen.instModelCategory _ _ pinchedAdj.{u} := by
  let _ := SSet.modelCategoryQuillen.instModelCategory.{u}
  have : pinchedAdj.{u}.IsQuillen := isQuillen_pinchedAdj.{u}
  let W := weakEquivalences SSet.{u}
  let L := W.Q
  rw [pinchedAdj.{u}.isQuillenEquivalence_iff_isEquivalence_totalLeftDerived L L]
  have hAllCof : ∀ X : SSet.{u}, IsCofibrant X := fun X ↦ by
    rw [isCofibrant_iff, cofibration_iff, SSet.modelCategoryQuillen.cofibrations_eq]
    exact MorphismProperty.monomorphisms.infer_property _
  have hIso₁ : IsIso (pinchedAdj.{u}.totalLeftDerivedCounit L L) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    have : IsCofibrant X := hAllCof X
    infer_instance
  have hIso₂ : IsIso (Functor.whiskerRight pinchedLeftToId.{u} L) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    exact Localization.inverts L W (pinchedLeftToId.{u}.app X)
      (weakEquivalence_pinchedLeftToId X).mem
  let e : L ⋙ pinchedAdj.{u}.totalLeftDerived L L ≅ L :=
    asIso (pinchedAdj.{u}.totalLeftDerivedCounit L L) ≪≫
      asIso (Functor.whiskerRight pinchedLeftToId.{u} L) ≪≫ Functor.leftUnitor L
  let e' : pinchedAdj.{u}.totalLeftDerived L L ≅ 𝟭 _ :=
    Localization.liftNatIso L W (L ⋙ pinchedAdj.{u}.totalLeftDerived L L) L
      (pinchedAdj.{u}.totalLeftDerived L L) (𝟭 _) e
  exact Functor.isEquivalence_of_iso e'.symm

/-- Comparison morphism `K ⟶ pinchedRight.obj K` adjoint to
`pinchedLeftToId.app K : pinchedLeft.obj K ⟶ K`. -/
noncomputable def pinchedComparison : 𝟭 SSet.{u} ⟶ pinchedRight.{u} where
  app K := pinchedAdj.{u}.homEquiv K K (pinchedLeftToId.{u}.app K)
  naturality K L f := by
    dsimp only [Functor.id_obj, Functor.id_map]
    rw [← pinchedAdj.{u}.homEquiv_naturality_left, ← pinchedAdj.{u}.homEquiv_naturality_right]
    congr 1
    exact pinchedLeftToId.{u}.naturality f

@[simp] lemma pinchedComparison_app (K : SSet.{u}) :
    pinchedComparison.{u}.app K = pinchedAdj.{u}.homEquiv K K (pinchedLeftToId.{u}.app K) := by
  rfl

/-- For every Kan complex `K`, `pinchedComparison.app K : K ⟶ pinchedRight.obj K` is a
Kan–Quillen weak equivalence. -/
theorem weakEquivalence_pinchedComparison (K : SSet.{u}) [SSet.KanComplex K] :
    @WeakEquivalence SSet.{u} _ _ _ (pinchedComparison.{u}.app K)
      SSet.modelCategoryQuillen.instCategoryWithWeakEquivalences := by
  let _ := SSet.modelCategoryQuillen.instModelCategory.{u}
  have : pinchedAdj.{u}.IsQuillenEquivalence := isQuillenEquivalence_pinchedAdj.{u}
  have : IsCofibrant K := by
    rw [isCofibrant_iff, cofibration_iff, SSet.modelCategoryQuillen.cofibrations_eq]
    exact MorphismProperty.monomorphisms.infer_property _
  have : IsFibrant ((𝟭 SSet.{u}).obj K) := by
    dsimp only [Functor.id_obj]
    rw [isFibrant_iff, fibration_iff, SSet.modelCategoryQuillen.fibrations_eq]
    intro _ _ i hi
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hi
    obtain ⟨n, ⟨j⟩⟩ := hi
    refine ⟨fun {f _} _ ↦ ?_⟩
    obtain ⟨l, hl⟩ := SSet.KanComplex.hornFilling f
    exact ⟨⟨{ l := l, fac_left := hl.symm, fac_right := terminal.hom_ext _ _ }⟩⟩
  have hwe : WeakEquivalence (pinchedLeftToId.{u}.app K) := weakEquivalence_pinchedLeftToId K
  change WeakEquivalence
    (pinchedAdj.{u}.homEquiv K ((𝟭 SSet.{u}).obj K) (pinchedLeftToId.{u}.app K))
  exact (pinchedAdj.{u}.weakEquivalence_homEquiv_iff (pinchedLeftToId.{u}.app K)).2 hwe

end PinchedAdjunction

end CategoryTheory.EnrichedCat

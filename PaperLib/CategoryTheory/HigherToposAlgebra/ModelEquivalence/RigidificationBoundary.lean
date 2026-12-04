module

public import Mathlib.CategoryTheory.LiftingProperties.Limits
public import PaperLib.CategoryTheory.HigherToposAlgebra.ModelEquivalence.RigidificationAdj

/-!
# Rigidification of Simplicial Boundaries and Lifting Properties

This file computes the Cordier–Lurie rigidification of simplicial boundary inclusions
`∂Δ[n].ι : ∂Δ[n] ⟶ Δ[n]` for all `n : ℕ` and derives the lifting properties relating
`rigidification ⊣ simplicialNerveFunctor` to Kan fibrations, Kan trivial fibrations,
inner fibrations, inner anodyne extensions, and monomorphisms of simplicial sets.

## Main results

* `rigidificationBoundaryZeroIso`, `rigidificationSimplexZeroIso`, and
  `rigidification_map_boundaryZero_comp_iso`: `rigidification.map ∂Δ[0].ι` is isomorphic to
  `emptyEnrichedCatTo ptEnrichedCat` (`∅ ↪ *`).
* `boundaryPaths`: the boundary subcomplex of `Hom_{ℭ[Δ^J]}(⊥, ⊤)`.
* `rigidificationBoundarySuccIso` and `isPushout_rigidification_boundarySucc`: for every `m : ℕ`,
  `rigidification.map ∂Δ[m + 1].ι` is a pushout of
  `twoObjCatFunctor.map (boundaryPaths (⊥ : ULift (Fin (m + 2))) ⊤).ι`.
* `hasLiftingProperty_twoObjCat_iff` and `hasLiftingProperty_emptyEnrichedCatToPt_iff`: lifting
  characterizations for `twoObjCatFunctor.map g` and `∅ ↪ *`.
* `innerFibrations_simplicialNerveMap_of_localKanFibration` and
  `hasLiftingProperty_rigidification_innerAnodyne_of_localKanFibration`: every locally Kan
  fibration in `EnrichedCat SSet` is sent by `simplicialNerveFunctor` to an inner fibration, and
  `rigidification` sends every inner anodyne extension to a morphism with the left lifting property
  against all locally Kan fibrations.
* `rlp_monomorphisms_simplicialNerveMap_of_surj_localTrivFib` and
  `hasLiftingProperty_rigidification_mono_of_surj_localTrivFib`: every morphism in
  `EnrichedCat SSet` that is surjective on objects and locally a Kan trivial fibration is sent by
  `simplicialNerveFunctor` to a trivial fibration (`monomorphisms.rlp`), and `rigidification` sends
  every monomorphism of simplicial sets to a morphism with the left lifting property against all
  such morphisms.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory CartesianMonoidalCategory
  Opposite Simplicial

universe u

namespace CategoryTheory.EnrichedCat

/-! ### 1. Rigidification of Boundaries -/

section Boundaries

private def isoOfRepresentable {R H : EnrichedCat.{u, u + 1, u} SSet.{u}}
    (e : ∀ D : EnrichedCat.{u, u + 1, u} SSet.{u}, (H ⟶ D) ≃ (R ⟶ D))
    (he : ∀ {D E : EnrichedCat.{u, u + 1, u} SSet.{u}} (F : H ⟶ D) (G : D ⟶ E),
      e E (F ≫ G) = e D F ≫ G) : R ≅ H where
  hom := e H (𝟙 H)
  inv := (e R).symm (𝟙 R)
  hom_inv_id := by
    rw [← he, Category.id_comp, Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (e H).injective
    rw [he, Equiv.apply_symm_apply, Category.id_comp]

/-! #### 1a. Dimension `0`: `∂Δ[0] ↪ Δ[0]` -/

private def emptyBoundaryToNerve (D : EnrichedCat.{u, u + 1, u} SSet.{u}) :
    (∂Δ[0] : SSet.{u}) ⟶ CategoryTheory.simplicialNerveFunctor.{u, u}.obj D where
  app _ := ↾fun ⟨_, hx⟩ ↦ False.elim (by simp at hx)
  naturality _ _ _ := by
    ext ⟨_, hx⟩
    simp at hx

/-- The rigidification of the empty boundary `∂Δ[0]` is canonically isomorphic to
`emptyEnrichedCat`. -/
noncomputable def rigidificationBoundaryZeroIso :
    rigidification.{u}.obj (∂Δ[0] : SSet.{u}) ≅ emptyEnrichedCat.{u} :=
  isoOfRepresentable
    (fun D ↦
      { toFun _ := (rigidificationAdj.{u}.homEquiv _ D).symm (emptyBoundaryToNerve D)
        invFun _ := emptyEnrichedCatTo D
        left_inv _ := (emptyEnrichedCatTo_eq _).symm
        right_inv f := by
          apply (rigidificationAdj.{u}.homEquiv _ D).injective
          rw [Equiv.apply_symm_apply]
          exact SSet.boundary.hom_ext₀ })
    (fun {D E} _ G ↦ by
      dsimp only [Equiv.coe_fn_mk]
      rw [← Adjunction.homEquiv_naturality_right_symm]
      exact congrArg (rigidificationAdj.{u}.homEquiv _ E).symm SSet.boundary.hom_ext₀)

private lemma path_ulift_fin1_eq_id {q : SimplexCategoryᵒᵖ}
    (s : (SimplicialThickening.mk (ULift.up.{u} (0 : Fin 1)) ⟶[SSet.{u}]
      SimplicialThickening.mk (ULift.up.{u} (0 : Fin 1))).obj q) :
    s = (eId SSet.{u}
      (SimplicialThickening.mk (ULift.up.{u} (0 : Fin 1)))).app q PUnit.unit := by
  refine ComposableArrows.ext (fun k ↦ SimplicialThickening.Path.ext (Set.ext fun z ↦ ?_))
    (fun _ _ ↦ rfl)
  rcases z with ⟨z⟩
  obtain rfl : z = 0 := Fin.eq_zero z
  exact ⟨fun _ ↦ (((eId SSet.{u}
      (SimplicialThickening.mk (ULift.up.{u} (0 : Fin 1)))).app q PUnit.unit).obj k).left,
    fun _ ↦ (s.obj k).left⟩

/-- The simplicial thickening `ℭ[Δ^0]` is canonically isomorphic to `ptEnrichedCat`. -/
def simplicialThickeningZeroIsoPt :
    simplicialThickeningCosimplicial.{u}.obj ⦋0⦌ ≅ ptEnrichedCat.{u} where
  hom :=
    { obj _ := PUnit.unit
      map _ _ :=
        { app _ := ↾fun _ ↦ PUnit.unit
          naturality _ _ _ := rfl }
      map_id _ := by ext q ⟨⟩; rfl
      map_comp _ _ _ := by ext q ⟨_, _⟩; rfl }
  inv :=
    { obj _ := SimplicialThickening.mk (ULift.up.{u} (0 : Fin 1))
      map _ _ := eId SSet.{u} (SimplicialThickening.mk (ULift.up.{u} (0 : Fin 1)))
      map_id _ := Category.id_comp _
      map_comp _ _ _ := by
        ext q ⟨⟨⟩, ⟨⟩⟩
        exact (path_ulift_fin1_eq_id _).symm }
  hom_inv_id := by
    refine EnrichedFunctor.ext SSet.{u} (fun x ↦ ?_) fun x y ↦ ?_
    · rcases x with ⟨⟨x⟩⟩
      exact congrArg (fun a : Fin 1 ↦ SimplicialThickening.mk (ULift.up.{u} a)) (Fin.eq_zero x).symm
    · rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
      obtain rfl : x = 0 := Fin.eq_zero x
      obtain rfl : y = 0 := Fin.eq_zero y
      ext q s
      exact (path_ulift_fin1_eq_id s).symm
  inv_hom_id := by
    refine EnrichedFunctor.ext SSet.{u} (fun ⟨⟩ ↦ rfl) fun ⟨⟩ ⟨⟩ ↦ ?_
    ext q ⟨⟩
    rfl

/-- The rigidification of `Δ[0]` is canonically isomorphic to `ptEnrichedCat`. -/
noncomputable def rigidificationSimplexZeroIso :
    rigidification.{u}.obj Δ[0] ≅ ptEnrichedCat.{u} :=
  rigidificationStdSimplexIso.{u} 0 ≪≫ simplicialThickeningZeroIsoPt.{u}

/-- The isomorphisms `rigidificationBoundaryZeroIso` and `rigidificationSimplexZeroIso` identify
`rigidification.map ∂Δ[0].ι` with `emptyEnrichedCatTo ptEnrichedCat`. -/
@[reassoc]
lemma rigidification_map_boundaryZero_comp_iso :
    rigidificationBoundaryZeroIso.{u}.hom ≫ emptyEnrichedCatTo ptEnrichedCat.{u} =
      rigidification.{u}.map (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι ≫
        rigidificationSimplexZeroIso.{u}.hom := by
  rw [← Iso.eq_inv_comp]
  exact (emptyEnrichedCatTo_eq _).symm

/-! #### 1b. Boundary path subcomplexes `boundaryPaths` -/

/-- The boundary path subcomplex of `N(Path i j)`: chains of paths from `i` to `j` which all omit
a common interior vertex `k` (`i < k < j`), or all pass through a common interior vertex `k`. -/
@[expose] def boundaryPaths {J : Type u} [LinearOrder J] (i j : J) :
    (nerve (SimplicialThickening.Path i j)).Subcomplex where
  obj _ := {x | (∃ k, i < k ∧ k < j ∧ k ∉ (x.obj (Fin.last _)).I) ∨
    ∃ k, i < k ∧ k < j ∧ k ∈ (x.obj 0).I}
  map _ x hx := by
    rcases hx with ⟨k, h₁, h₂, h₄⟩ | ⟨k, h₁, h₂, h₄⟩
    · exact Or.inl ⟨k, h₁, h₂, fun h ↦
        h₄ (SimplicialThickening.monotone_chain x (Fin.le_last _) h)⟩
    · exact Or.inr ⟨k, h₁, h₂, SimplicialThickening.monotone_chain x (Fin.zero_le _) h₄⟩

lemma mem_boundaryPaths_iff {J : Type u} [LinearOrder J] {i j : J}
    {n : SimplexCategoryᵒᵖ} (x : (nerve (SimplicialThickening.Path i j)).obj n) :
    x ∈ (boundaryPaths i j).obj n ↔
      (∃ k, i < k ∧ k < j ∧ k ∉ (x.obj (Fin.last _)).I) ∨
        ∃ k, i < k ∧ k < j ∧ k ∈ (x.obj 0).I :=
  Iff.rfl

/-- `boundaryPaths ⊥ ⊤` contains all non-trivial interior composites. -/
lemma containsInteriorComp_boundaryPaths {J : Type u} [LinearOrder J] [BoundedOrder J] :
    ContainsInteriorComp (boundaryPaths (⊥ : J) ⊤) := by
  rintro y hy₁ hy₂ q _ ⟨⟨s, t⟩, rfl⟩
  exact Or.inr ⟨y, hy₁, hy₂, Or.inl (s.obj 0).right⟩

lemma hornPaths_le_boundaryPaths {J : Type u} [LinearOrder J] {i j : J} (c : J) :
    TauCeti.hornPaths i j c ≤ boundaryPaths i j := by
  intro q x hx
  rw [TauCeti.mem_hornPaths_iff] at hx
  rcases hx with ⟨k, h₁, h₂, _, h₄⟩ | ⟨k, h₁, h₂, h₄⟩
  · exact Or.inl ⟨k, h₁, h₂, h₄⟩
  · exact Or.inr ⟨k, h₁, h₂, h₄⟩

@[simp] lemma boundaryPaths_ulift_fin2 :
    boundaryPaths (⊥ : ULift.{u} (Fin 2)) ⊤ = ⊥ := by
  ext q s
  simp only [mem_boundaryPaths_iff, Subfunctor.bot_obj, Set.mem_empty_iff_false, iff_false]
  rintro (⟨⟨k⟩, h₁, h₂, _⟩ | ⟨⟨k⟩, h₁, h₂, _⟩)
  · have h1 : (0 : ℕ) < k.val := h₁
    have h2 : k.val < 1 := h₂
    omega
  · have h1 : (0 : ℕ) < k.val := h₁
    have h2 : k.val < 1 := h₂
    omega

/-! #### 1c. Base case `m = 0`: `∂Δ[1] ↪ Δ[1]` -/

private lemma isPushout_boundary_one :
    IsPushout
      (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι
      (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι
      (SSet.boundary.ι (1 : Fin 2))
      (SSet.boundary.ι (0 : Fin 2)) := by
  have hsq : SSet.Subcomplex.BicartSq
      (⊥ : (Δ[1] : SSet.{u}).Subcomplex)
      (SSet.stdSimplex.face ({(1 : Fin 2)}ᶜ))
      (SSet.stdSimplex.face ({(0 : Fin 2)}ᶜ))
      ∂Δ[1] :=
    { sup_eq := by
        rw [SSet.boundary_eq_iSup]
        apply le_antisymm
        · exact sup_le (le_iSup (fun i : Fin 2 ↦ SSet.stdSimplex.face ({i}ᶜ)) 1)
            (le_iSup (fun i : Fin 2 ↦ SSet.stdSimplex.face ({i}ᶜ)) 0)
        · refine iSup_le fun i ↦ ?_
          fin_cases i
          · exact le_sup_right
          · exact le_sup_left
      inf_eq := by
        ext ⟨⟨d⟩⟩ s
        simp only [Subfunctor.bot_obj, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h0⟩
        have h1' : s 0 ≠ (1 : Fin 2) := by
          simpa using (SSet.stdSimplex.mem_face_iff ({(1 : Fin 2)}ᶜ) s).1 h1 0
        have h0' : s 0 ≠ (0 : Fin 2) := by
          simpa using (SSet.stdSimplex.mem_face_iff ({(0 : Fin 2)}ᶜ) s).1 h0 0
        have hv : (s 0).val = 0 ∨ (s 0).val = 1 := by omega
        rcases hv with h | h
        · exact h0' (Fin.ext h)
        · exact h1' (Fin.ext h) }
  have e0 : (∂Δ[0] : SSet.{u}) ≅ ((⊥ : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    { hom :=
        { app _ := ↾fun ⟨_, hx⟩ ↦ False.elim (by simp at hx)
          naturality _ _ _ := by ext ⟨_, hx⟩; simp at hx }
      inv :=
        { app _ := ↾fun ⟨_, hx⟩ ↦ False.elim hx
          naturality _ _ _ := by ext ⟨_, hx⟩; exact False.elim hx }
      hom_inv_id := SSet.boundary.hom_ext₀
      inv_hom_id := by ext _ ⟨_, hx⟩; exact False.elim hx }
  refine hsq.isPushout.of_iso e0.symm
    (SSet.stdSimplex.faceSingletonComplIso (1 : Fin 2)).symm
    (SSet.stdSimplex.faceSingletonComplIso (0 : Fin 2)).symm (Iso.refl _)
    ?_ ?_ ?_ ?_
  · ext
  · ext
  · exact (Category.comp_id _).trans (SSet.boundary.faceSingletonComplIso_inv_ι (1 : Fin 2)).symm
  · exact (Category.comp_id _).trans (SSet.boundary.faceSingletonComplIso_inv_ι (0 : Fin 2)).symm

private lemma subThickening_fin2_hom_empty
    {x y : SubThickening (ULift.{u} (Fin 2)) (boundaryPaths ⊥ ⊤)
      containsInteriorComp_boundaryPaths}
    (hxy : x ≠ y) {q : SimplexCategoryᵒᵖ}
    (s : (x ⟶[SSet.{u}] y).obj q) : False := by
  rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
  fin_cases x <;> fin_cases y
  · exact hxy rfl
  · rcases s with ⟨s, hs⟩
    change s ∈ (subHom (boundaryPaths (⊥ : ULift.{u} (Fin 2)) ⊤) ⟨0⟩ ⟨1⟩).obj q at hs
    have hbot : subHom (boundaryPaths (⊥ : ULift.{u} (Fin 2)) ⊤) ⟨0⟩ ⟨1⟩ = ⊥ :=
      (subHom_bot_top _).trans boundaryPaths_ulift_fin2
    rw [hbot] at hs
    exact hs
  · exact absurd ((s.1.obj 0).left_le _ (s.1.obj 0).right) (by decide)
  · exact hxy rfl

private lemma path_ulift_fin2_diag {x : ULift.{u} (Fin 2)} {q : SimplexCategoryᵒᵖ}
    (s : (SimplicialThickening.mk x ⟶[SSet.{u}] SimplicialThickening.mk x).obj q) :
    s = (eId SSet.{u} (SimplicialThickening.mk x)).app q PUnit.unit := by
  refine ComposableArrows.ext (fun k ↦ SimplicialThickening.Path.ext (Set.ext fun z ↦ ?_))
    (fun _ _ ↦ rfl)
  constructor
  · intro hz
    have hzx : z = x := le_antisymm ((s.obj k).le_right z hz) ((s.obj k).left_le z hz)
    exact hzx ▸ (((eId SSet.{u} (SimplicialThickening.mk x)).app q PUnit.unit).obj k).left
  · intro hz
    have hzx : z = x := le_antisymm
      ((((eId SSet.{u} (SimplicialThickening.mk x)).app q PUnit.unit).obj k).le_right z hz)
      ((((eId SSet.{u} (SimplicialThickening.mk x)).app q PUnit.unit).obj k).left_le z hz)
    exact hzx ▸ (s.obj k).left

private noncomputable def ptToSubThickeningFin2 (a : Fin 2) :
    ptEnrichedCat.{u} ⟶
      EnrichedCat.of SSet.{u}
        (SubThickening (ULift.{u} (Fin 2)) (boundaryPaths ⊥ ⊤)
          containsInteriorComp_boundaryPaths) :=
  (ptEnrichedCatHomEquiv _).symm ⟨⟨a⟩⟩

private noncomputable def boundaryOneDesc
    (s : PushoutCocone (emptyEnrichedCatTo ptEnrichedCat.{u})
      (emptyEnrichedCatTo ptEnrichedCat.{u})) :
    EnrichedCat.of SSet.{u}
        (SubThickening (ULift.{u} (Fin 2)) (boundaryPaths ⊥ ⊤)
          containsInteriorComp_boundaryPaths) ⟶ s.pt := by
  classical
  let objFn : SubThickening (ULift.{u} (Fin 2)) (boundaryPaths ⊥ ⊤)
      containsInteriorComp_boundaryPaths → s.pt :=
    fun x ↦ if x.as.down = 0 then s.inl.obj PUnit.unit else s.inr.obj PUnit.unit
  refine homOfFunctor
    { obj := objFn
      map x y :=
        if hxy : x = y then
          hxy ▸ ({ app _ := ↾fun _ ↦ PUnit.unit
                   naturality _ _ _ := rfl } ≫ eId SSet.{u} (objFn x))
        else
          { app _ := ↾fun v ↦ False.elim (subThickening_fin2_hom_empty hxy v)
            naturality _ _ _ := by
              ext v; exact False.elim (subThickening_fin2_hom_empty hxy v) }
      map_id x := by
        rw [dite_eq_left rfl]
        ext q ⟨⟩
        rfl
      map_comp x y z := by
        by_cases hxy : x = y
        · subst hxy
          by_cases hyz : x = z
          · subst hyz
            rw [dite_eq_left rfl]
            ext q ⟨_, _⟩
            exact (Category.id_comp (𝟙 (LevelCat.mk (objFn x) : LevelCat s.pt q))).symm
          · ext q ⟨_, v⟩
            exact False.elim (subThickening_fin2_hom_empty hyz v)
        · ext q ⟨u, _⟩
          exact False.elim (subThickening_fin2_hom_empty hxy u) }

private lemma boundaryOneDesc_map_diag
    (s : PushoutCocone (emptyEnrichedCatTo ptEnrichedCat.{u})
      (emptyEnrichedCatTo ptEnrichedCat.{u}))
    (x : EnrichedCat.of SSet.{u}
      (SubThickening (ULift.{u} (Fin 2)) (boundaryPaths ⊥ ⊤)
        containsInteriorComp_boundaryPaths)) :
    (boundaryOneDesc s).map x x =
      ({ app _ := ↾fun _ ↦ PUnit.unit
         naturality _ _ _ := rfl } : (x ⟶[SSet.{u}] x) ⟶ 𝟙_ SSet.{u}) ≫
        eId SSet.{u} ((boundaryOneDesc s).obj x) := by
  dsimp only [boundaryOneDesc]
  exact dite_eq_left rfl

private lemma isPushout_subThickening_boundaryOne :
    IsPushout
      (emptyEnrichedCatTo ptEnrichedCat.{u})
      (emptyEnrichedCatTo ptEnrichedCat.{u})
      (ptToSubThickeningFin2.{u} 0)
      (ptToSubThickeningFin2.{u} 1) := by
  refine IsPushout.mk ⟨(emptyEnrichedCatTo_eq _).trans (emptyEnrichedCatTo_eq _).symm⟩
    ⟨PushoutCocone.IsColimit.mk _ boundaryOneDesc (fun s ↦ ?_) (fun s ↦ ?_)
      (fun s m hml hmr ↦ ?_)⟩
  · apply (ptEnrichedCatHomEquiv s.pt).injective
    rfl
  · apply (ptEnrichedCatHomEquiv s.pt).injective
    rfl
  · have hobj0 : m.obj ⟨⟨0⟩⟩ = s.inl.obj PUnit.unit :=
      congrArg (fun φ ↦ φ.obj PUnit.unit) hml
    have hobj1 : m.obj ⟨⟨1⟩⟩ = s.inr.obj PUnit.unit :=
      congrArg (fun φ ↦ φ.obj PUnit.unit) hmr
    have hobj : ∀ x : SubThickening (ULift.{u} (Fin 2)) (boundaryPaths ⊥ ⊤)
        containsInteriorComp_boundaryPaths,
        m.obj x = (boundaryOneDesc s).obj x := by
      rintro ⟨⟨x⟩⟩
      fin_cases x
      · exact hobj0
      · exact hobj1
    refine EnrichedFunctor.ext SSet.{u} hobj fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy
      have hterm : ∀ {q : SimplexCategoryᵒᵖ} (u : (x ⟶[SSet.{u}] x).obj q),
          u = (eId SSet.{u} x).app q PUnit.unit := fun {q} u ↦ by
        apply Subtype.ext
        exact (path_ulift_fin2_diag u.1).trans
          (congrArg (fun φ ↦ φ.app q PUnit.unit) (SubThickening.eId_ι x)).symm
      have hmeq : m.map x x =
          ({ app _ := ↾fun _ ↦ PUnit.unit
             naturality _ _ _ := rfl } : (x ⟶[SSet.{u}] x) ⟶ 𝟙_ SSet.{u}) ≫
            eId SSet.{u} (m.obj x) := by
        ext q u
        rw [hterm u]
        exact congrArg (fun φ ↦ φ.app q PUnit.unit) (m.map_id x)
      have heid : ∀ {a b : s.pt} (hab : a = b),
          eId SSet.{u} a ≫ (eqToHom (by rw [hab]) : (a ⟶[SSet.{u}] a) ⟶ (b ⟶[SSet.{u}] b)) =
            eId SSet.{u} b := by
        intro a b hab; subst hab; exact Category.comp_id _
      rw [hmeq, Category.assoc, heid (hobj x)]
      exact (boundaryOneDesc_map_diag s x).symm
    · ext q v
      exact False.elim (subThickening_fin2_hom_empty hxy v)

private lemma rigidification_boundary_one_exists :
    ∃ (e : rigidification.{u}.obj (∂Δ[1] : SSet.{u}) ≅
        EnrichedCat.of SSet.{u}
          (SubThickening (ULift.{u} (Fin 2)) (boundaryPaths ⊥ ⊤)
            containsInteriorComp_boundaryPaths)),
      e.hom ≫ SubThickening.ι containsInteriorComp_boundaryPaths =
        rigidification.{u}.map (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫
          (rigidificationStdSimplexIso.{u} 1).hom := by
  have hL : IsPushout
      (emptyEnrichedCatTo ptEnrichedCat.{u})
      (emptyEnrichedCatTo ptEnrichedCat.{u})
      (rigidificationSimplexZeroIso.{u}.inv ≫
        rigidification.{u}.map (SSet.boundary.ι (1 : Fin 2)))
      (rigidificationSimplexZeroIso.{u}.inv ≫
        rigidification.{u}.map (SSet.boundary.ι (0 : Fin 2))) := by
    refine (isPushout_boundary_one.{u}.map rigidification.{u}).of_iso
      rigidificationBoundaryZeroIso.{u}
      rigidificationSimplexZeroIso.{u}
      rigidificationSimplexZeroIso.{u}
      (Iso.refl _)
      rigidification_map_boundaryZero_comp_iso.{u}.symm
      rigidification_map_boundaryZero_comp_iso.{u}.symm
      (by simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc])
      (by simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc])
  have hR := isPushout_subThickening_boundaryOne.{u}
  let e : rigidification.{u}.obj (∂Δ[1] : SSet.{u}) ≅
      EnrichedCat.of SSet.{u}
        (SubThickening (ULift.{u} (Fin 2)) (boundaryPaths ⊥ ⊤)
          containsInteriorComp_boundaryPaths) :=
    hL.isoPushout ≪≫ hR.isoPushout.symm
  let T₁ : EnrichedCat.{u, u + 1, u} SSet.{u} :=
    EnrichedCat.of SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
  have hleg (j : Fin 2) (a : Fin 2)
      (hja : (SimplexCategory.δ j).toOrderHom (0 : Fin 1) = a)
      (he : (rigidificationSimplexZeroIso.{u}.inv ≫
          rigidification.{u}.map (SSet.boundary.ι j)) ≫ e.hom =
          ptToSubThickeningFin2.{u} a) :
      (rigidificationSimplexZeroIso.{u}.inv ≫
        rigidification.{u}.map (SSet.boundary.ι j)) ≫
        e.hom ≫ SubThickening.ι containsInteriorComp_boundaryPaths =
      (rigidificationSimplexZeroIso.{u}.inv ≫
        rigidification.{u}.map (SSet.boundary.ι j)) ≫
        rigidification.{u}.map (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫
          (rigidificationStdSimplexIso.{u} 1).hom := by
    rw [← Category.assoc, he]
    have hδ : SSet.boundary.ι j ≫ ∂Δ[1].ι =
        SSet.stdSimplex.map (SimplexCategory.δ j) :=
      SSet.boundary.ι_ι j
    have hrhs : (rigidificationSimplexZeroIso.{u}.inv ≫
        rigidification.{u}.map (SSet.boundary.ι j)) ≫
        rigidification.{u}.map (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫
          (rigidificationStdSimplexIso.{u} 1).hom =
        simplicialThickeningZeroIsoPt.{u}.inv ≫
          simplicialThickeningCosimplicial.{u}.map (SimplexCategory.δ j) := by
      dsimp only [rigidificationSimplexZeroIso]
      rw [Iso.trans_inv, Category.assoc, Category.assoc,
        ← Functor.map_comp_assoc, hδ, rigidification_map_stdSimplex_comp_iso,
        Iso.inv_hom_id_assoc]
    change ptToSubThickeningFin2.{u} a ≫ SubThickening.ι containsInteriorComp_boundaryPaths =
      ((rigidificationSimplexZeroIso.{u}.inv ≫ rigidification.{u}.map (SSet.boundary.ι j)) ≫
        rigidification.{u}.map (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫
          (rigidificationStdSimplexIso.{u} 1).hom)
    rw [hrhs]
    apply (ptEnrichedCatHomEquiv T₁).injective
    exact congrArg (fun x : Fin 2 ↦ SimplicialThickening.mk (ULift.up.{u} x)) hja.symm
  refine ⟨e, hL.hom_ext ?_ ?_⟩
  · exact hleg 1 0 rfl (by
      dsimp only [e]
      rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
        hL.inl_isoPushout_hom, hR.inl_isoPushout_inv])
  · exact hleg 0 1 rfl (by
      dsimp only [e]
      rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
        hL.inr_isoPushout_hom, hR.inr_isoPushout_inv])

/-! #### 1d. Inductive step `m → m + 1`: `∂Δ[m + 2]` via `∂Δ[m + 1]` and `Λ[m + 2, 1]` -/

private abbrev innerIdx (m : ℕ) : Fin (m + 3) := ⟨1, by omega⟩

private lemma innerIdx_pos (m : ℕ) : (0 : Fin (m + 3)) < innerIdx m := by
  change (0 : ℕ) < 1; omega

private lemma innerIdx_lt_last (m : ℕ) : innerIdx m < Fin.last (m + 2) := by
  change (1 : ℕ) < m + 2; omega

private def innerδMap (m : ℕ) : ULift.{u} (Fin (m + 2)) →o ULift.{u} (Fin (m + 3)) :=
  (SimplexCategory.δ (innerIdx m)).toOrderHom.uliftMap

private lemma horn_le_boundary {n : ℕ} (i : Fin (n + 1)) :
    (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex) ≤ ∂Δ[n] := by
  rw [SSet.horn_eq_iSup, SSet.boundary_eq_iSup]
  refine iSup_le fun j ↦ le_iSup (fun k : Fin (n + 1) ↦ SSet.stdSimplex.face ({k}ᶜ)) j.1

private lemma range_boundary_δ_le_horn (m : ℕ) :
    SSet.Subcomplex.range
      ((∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫
        SSet.stdSimplex.δ (innerIdx m)) ≤ Λ[m + 2, innerIdx m] := by
  rintro q _ ⟨⟨s, hs⟩, rfl⟩
  rw [SSet.mem_boundary_iff_notMem_range] at hs
  obtain ⟨k, hk⟩ := hs
  rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
  refine ⟨⟨(innerIdx m).succAbove k, Fin.succAbove_ne _ _⟩, ?_⟩
  rw [SSet.stdSimplex.mem_face_iff]
  intro t
  simp only [Finset.mem_compl, Finset.mem_singleton]
  intro ht
  apply hk
  refine ⟨t, Fin.succAbove_right_injective (p := innerIdx m) ?_⟩
  exact ht

private lemma isPushout_boundary_succ (m : ℕ) :
    IsPushout
      (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι
      (SSet.Subcomplex.lift
        ((∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫ SSet.stdSimplex.δ (innerIdx m))
        (range_boundary_δ_le_horn m))
      (SSet.boundary.ι (innerIdx m))
      (SSet.Subcomplex.homOfLE (horn_le_boundary (innerIdx m))) := by
  let i₁ := innerIdx m
  let A₂ : (Δ[m + 2] : SSet.{u}).Subcomplex := Λ[m + 2, i₁]
  let A₃ : (Δ[m + 2] : SSet.{u}).Subcomplex := SSet.stdSimplex.face ({i₁}ᶜ)
  let A₁ : (Δ[m + 2] : SSet.{u}).Subcomplex := A₂ ⊓ A₃
  have hsq : SSet.Subcomplex.BicartSq A₁ A₂ A₃ ∂Δ[m + 2] :=
    { sup_eq := by
        apply le_antisymm
        · exact sup_le (horn_le_boundary i₁)
            (SSet.face_singleton_compl_le_boundary i₁)
        · rw [SSet.boundary_eq_iSup]
          refine iSup_le fun j ↦ ?_
          by_cases hj : j = i₁
          · subst hj; exact le_sup_right
          · refine le_trans ?_ le_sup_left
            change SSet.stdSimplex.face ({j}ᶜ) ≤ Λ[m + 2, i₁]
            rw [SSet.horn_eq_iSup]
            exact le_iSup (fun r : ({i₁}ᶜ : Set (Fin (m + 3))) ↦
              SSet.stdSimplex.face ({r.1}ᶜ)) ⟨j, hj⟩
      inf_eq := rfl }
  have hmem_iff {q : SimplexCategoryᵒᵖ} (s : Δ[m + 1].obj q) :
      (SSet.stdSimplex.δ i₁).app q s ∈ A₁.obj q ↔ s ∈ (∂Δ[m + 1]).obj q := by
    rcases q with ⟨⟨d⟩⟩
    constructor
    · rintro ⟨h2, _⟩
      change (SSet.stdSimplex.δ i₁).app (op ⦋d⦌) s ∈ (Λ[m + 2, i₁]).obj (op ⦋d⦌) at h2
      rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at h2
      obtain ⟨⟨j, hj⟩, hface⟩ := h2
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [SSet.mem_boundary_iff_notMem_range]
      refine ⟨k, fun ⟨t, ht⟩ ↦ ?_⟩
      have hnt := (SSet.stdSimplex.mem_face_iff ({i₁.succAbove k}ᶜ) _).1 hface t
      simp only [Finset.mem_compl, Finset.mem_singleton] at hnt
      exact hnt (congrArg i₁.succAbove ht)
    · intro hs
      refine ⟨range_boundary_δ_le_horn m (op ⦋d⦌) ⟨⟨s, hs⟩, rfl⟩, ?_⟩
      rw [SSet.stdSimplex.mem_face_iff]
      intro t
      simp only [Finset.mem_compl, Finset.mem_singleton]
      exact Fin.succAbove_ne i₁ (s t)
  have hface_inv_δ :
      (SSet.stdSimplex.faceSingletonComplIso i₁).inv ≫ SSet.stdSimplex.δ i₁ = A₃.ι := by
    rw [← SSet.stdSimplex.faceSingletonComplIso_hom_ι i₁, Iso.inv_hom_id_assoc]
  have hhom_le : SSet.Subcomplex.range (∂Δ[m + 1].ι ≫ SSet.stdSimplex.δ i₁) ≤ A₁ := by
    rintro q _ ⟨⟨s, hs⟩, rfl⟩
    exact (hmem_iff s).2 hs
  have hinv_le : SSet.Subcomplex.range
      (SSet.Subcomplex.homOfLE (inf_le_right : A₁ ≤ A₃) ≫
        (SSet.stdSimplex.faceSingletonComplIso i₁).inv) ≤ ∂Δ[m + 1] := by
    rintro q _ ⟨⟨s, hs⟩, rfl⟩
    have hδ : (SSet.stdSimplex.δ i₁).app q
        (((SSet.stdSimplex.faceSingletonComplIso i₁).inv).app q ⟨s, hs.2⟩) = s :=
      congrArg (fun φ ↦ φ.app q ⟨s, hs.2⟩) hface_inv_δ
    exact (hmem_iff _).1 (hδ.symm ▸ hs)
  let e₁ : (∂Δ[m + 1] : SSet.{u}) ≅ (A₁ : SSet.{u}) :=
    { hom := SSet.Subcomplex.lift (∂Δ[m + 1].ι ≫ SSet.stdSimplex.δ i₁) hhom_le
      inv := SSet.Subcomplex.lift
        (SSet.Subcomplex.homOfLE (inf_le_right : A₁ ≤ A₃) ≫
          (SSet.stdSimplex.faceSingletonComplIso i₁).inv) hinv_le
      hom_inv_id := by
        apply (cancel_mono ∂Δ[m + 1].ι).1
        apply (cancel_mono (SSet.stdSimplex.δ i₁)).1
        rw [Category.assoc, Category.assoc, SSet.Subcomplex.lift_ι_assoc,
          Category.assoc, hface_inv_δ, SSet.Subcomplex.homOfLE_ι,
          SSet.Subcomplex.lift_ι, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono A₁.ι).1
        rw [Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc,
          Category.assoc, hface_inv_δ, SSet.Subcomplex.homOfLE_ι, Category.id_comp] }
  have he₁_inv_ι : e₁.inv ≫ ∂Δ[m + 1].ι =
      SSet.Subcomplex.homOfLE (inf_le_right : A₁ ≤ A₃) ≫
        (SSet.stdSimplex.faceSingletonComplIso i₁).inv :=
    SSet.Subcomplex.lift_ι _ hinv_le
  refine hsq.isPushout.flip.of_iso e₁.symm
    (SSet.stdSimplex.faceSingletonComplIso i₁).symm (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · exact he₁_inv_ι.symm
  · apply (cancel_mono A₂.ι).1
    rw [Iso.refl_hom, Category.comp_id, SSet.Subcomplex.homOfLE_ι, Iso.symm_hom, Category.assoc,
      SSet.Subcomplex.lift_ι, ← Category.assoc, he₁_inv_ι, Category.assoc, hface_inv_δ,
      SSet.Subcomplex.homOfLE_ι]
  · exact (Category.comp_id _).trans (SSet.boundary.faceSingletonComplIso_inv_ι i₁).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

private lemma innerδ_bot (m : ℕ) :
    innerδMap.{u} m (⊥ : ULift.{u} (Fin (m + 2))) = ⊥ := by
  ext
  change ((innerIdx m).succAbove (0 : Fin (m + 2))).val = 0
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · change (0 : ℕ) < 1; omega

private lemma innerδ_top (m : ℕ) :
    innerδMap.{u} m (⊤ : ULift.{u} (Fin (m + 2))) = ⊤ := by
  ext
  change ((innerIdx m).succAbove (Fin.last (m + 1))).val = m + 2
  rw [Fin.succAbove_of_le_castSucc]
  · simp
  · change (1 : ℕ) ≤ m + 1; omega

private lemma innerδ_injective (m : ℕ) : Function.Injective (innerδMap.{u} m) := by
  intro ⟨a⟩ ⟨b⟩ h
  exact congrArg ULift.up (Fin.succAbove_right_injective (congrArg ULift.down h))

private lemma innerδ_ne_innerIdx (m : ℕ) (a : ULift.{u} (Fin (m + 2))) :
    innerδMap.{u} m a ≠ ULift.up.{u} (innerIdx m) := by
  intro h
  exact Fin.succAbove_ne (innerIdx m) a.down (congrArg ULift.down h)

private def innerδHom (m : ℕ) :
    (SimplicialThickening.mk (⊥ : ULift.{u} (Fin (m + 2))) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : ULift.{u} (Fin (m + 2)))) ⟶
    (SimplicialThickening.mk (⊥ : ULift.{u} (Fin (m + 3))) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : ULift.{u} (Fin (m + 3)))) :=
  (SimplicialThickening.functor (innerδMap.{u} m)).map ⟨⊥⟩ ⟨⊤⟩ ≫
    eqToHom (by
      change (SimplicialThickening.mk (innerδMap.{u} m ⊥) ⟶[SSet.{u}]
          SimplicialThickening.mk (innerδMap.{u} m ⊤)) = _
      rw [innerδ_bot m, innerδ_top m])

private lemma innerδHom_mem_obj {m : ℕ} {q : SimplexCategoryᵒᵖ}
    (s : (SimplicialThickening.mk (⊥ : ULift.{u} (Fin (m + 2))) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : ULift.{u} (Fin (m + 2)))).obj q)
    (k : Fin ((unop q).len + 1)) (z : ULift.{u} (Fin (m + 3))) :
    z ∈ (((innerδHom.{u} m).app q s).obj k).I ↔
      z ∈ innerδMap.{u} m '' (s.obj k).I := by
  dsimp only [innerδHom]
  have h : ∀ {a b : ULift.{u} (Fin (m + 3))} (ha : a = ⊥) (hb : b = ⊤)
      (t : (SimplicialThickening.mk a ⟶[SSet.{u}] SimplicialThickening.mk b).obj q),
      (((eqToHom (by rw [ha, hb]) :
        (SimplicialThickening.mk a ⟶[SSet.{u}] SimplicialThickening.mk b) ⟶
        (SimplicialThickening.mk (⊥ : ULift.{u} (Fin (m + 3))) ⟶[SSet.{u}]
          SimplicialThickening.mk (⊤ : ULift.{u} (Fin (m + 3))))).app q t).obj k).I =
        (t.obj k).I := by
    intro a b ha hb t; subst ha hb; rfl
  let F := SimplicialThickening.functor (innerδMap.{u} m)
  change z ∈ (((eqToHom (by rw [innerδ_bot m, innerδ_top m]) :
      (SimplicialThickening.mk (innerδMap.{u} m ⊥) ⟶[SSet.{u}]
        SimplicialThickening.mk (innerδMap.{u} m ⊤)) ⟶
      (SimplicialThickening.mk (⊥ : ULift.{u} (Fin (m + 3))) ⟶[SSet.{u}]
        SimplicialThickening.mk (⊤ : ULift.{u} (Fin (m + 3))))).app q
    ((F.map ⟨⊥⟩ ⟨⊤⟩).app q s)).obj k).I ↔ _
  rw [h (innerδ_bot m) (innerδ_top m) ((F.map ⟨⊥⟩ ⟨⊤⟩).app q s)]
  simp only [F, SimplicialThickening.functor_map, nerveMap_app]
  rfl

private lemma mono_innerδHom (m : ℕ) : Mono (innerδHom.{u} m) := by
  rw [NatTrans.mono_iff_mono_app]
  intro q
  rw [mono_iff_injective]
  intro s t hst
  refine ComposableArrows.ext (fun k ↦ SimplicialThickening.Path.ext (Set.ext fun a ↦ ?_))
    (fun _ _ ↦ rfl)
  have h1 : innerδMap.{u} m a ∈ innerδMap.{u} m '' (s.obj k).I ↔
      innerδMap.{u} m a ∈ innerδMap.{u} m '' (t.obj k).I := by
    rw [← innerδHom_mem_obj s k, hst, innerδHom_mem_obj t k]
  constructor
  · intro ha
    obtain ⟨b, hb, hba⟩ := h1.1 ⟨a, ha, rfl⟩
    exact (innerδ_injective m hba) ▸ hb
  · intro ha
    obtain ⟨b, hb, hba⟩ := h1.2 ⟨a, ha, rfl⟩
    exact (innerδ_injective m hba) ▸ hb

private lemma mem_range_innerδHom_iff {m : ℕ} {q : SimplexCategoryᵒᵖ}
    (t : (SimplicialThickening.mk (⊥ : ULift.{u} (Fin (m + 3))) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : ULift.{u} (Fin (m + 3)))).obj q) :
    t ∈ (SSet.Subcomplex.range (innerδHom.{u} m)).obj q ↔
      ULift.up.{u} (innerIdx m) ∉ (t.obj (Fin.last _)).I := by
  constructor
  · rintro ⟨s, rfl⟩ hmem
    obtain ⟨a, _, ha⟩ := (innerδHom_mem_obj s (Fin.last _) (ULift.up.{u} (innerIdx m))).1 hmem
    exact innerδ_ne_innerIdx m a ha
  · intro hnot
    let f := innerδMap.{u} m
    have hnot_k (k : Fin ((unop q).len + 1)) : ULift.up.{u} (innerIdx m) ∉ (t.obj k).I := fun h ↦
      hnot (SimplicialThickening.monotone_chain t (Fin.le_last k) h)
    let pathOf (k : Fin ((unop q).len + 1)) :
        SimplicialThickening.Path (⊥ : ULift.{u} (Fin (m + 2))) ⊤ :=
      { I := f ⁻¹' (t.obj k).I
        left := by change f ⊥ ∈ (t.obj k).I; rw [innerδ_bot m]; exact (t.obj k).left
        right := by change f ⊤ ∈ (t.obj k).I; rw [innerδ_top m]; exact (t.obj k).right
        left_le _ _ := bot_le
        le_right _ _ := le_top }
    let s : (SimplicialThickening.mk (⊥ : ULift.{u} (Fin (m + 2))) ⟶[SSet.{u}]
        SimplicialThickening.mk (⊤ : ULift.{u} (Fin (m + 2)))).obj q :=
      SimplicialThickening.chainMk pathOf fun k₁ k₂ hk a ha ↦
        SimplicialThickening.monotone_chain t hk ha
    have hs_obj (k : Fin ((unop q).len + 1)) : (s.obj k).I = f ⁻¹' (t.obj k).I :=
      congrArg SimplicialThickening.Path.I (SimplicialThickening.chainMk_obj pathOf _ k)
    refine ⟨s, ComposableArrows.ext (fun k ↦ SimplicialThickening.Path.ext (Set.ext fun z ↦ ?_))
      (fun _ _ ↦ rfl)⟩
    rw [innerδHom_mem_obj, hs_obj k]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hz
      have hne : z.down ≠ innerIdx m := fun h ↦ hnot_k k (by cases z; cases h; exact hz)
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne
      refine ⟨⟨a⟩, ?_, by cases z; exact congrArg ULift.up ha⟩
      change f ⟨a⟩ ∈ (t.obj k).I
      have hfa : f ⟨a⟩ = z := by cases z; exact congrArg ULift.up ha
      rwa [hfa]

private lemma range_innerδHom_le_boundaryPaths (m : ℕ) :
    SSet.Subcomplex.range (innerδHom.{u} m) ≤
      boundaryPaths (⊥ : ULift.{u} (Fin (m + 3))) ⊤ := by
  rintro q t ht
  exact Or.inl ⟨ULift.up.{u} (innerIdx m), innerIdx_pos m, innerIdx_lt_last m,
    (mem_range_innerδHom_iff t).1 ht⟩

private lemma innerδHom_mem_hornPaths_iff {m : ℕ} {q : SimplexCategoryᵒᵖ}
    (s : (SimplicialThickening.mk (⊥ : ULift.{u} (Fin (m + 2))) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : ULift.{u} (Fin (m + 2)))).obj q) :
    (innerδHom.{u} m).app q s ∈
        (TauCeti.hornPaths (⊥ : ULift.{u} (Fin (m + 3))) ⊤ (ULift.up (innerIdx m))).obj q ↔
      s ∈ (boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤).obj q := by
  let f := innerδMap.{u} m
  have hf_strict : StrictMono f := fun ⟨a⟩ ⟨b⟩ hab ↦ Fin.succAbove_lt_succAbove_iff.2 hab
  have hf_bot : f ⊥ = ⊥ := innerδ_bot m
  have hf_top : f ⊤ = ⊤ := innerδ_top m
  rw [TauCeti.mem_hornPaths_iff, mem_boundaryPaths_iff]
  constructor
  · rintro (⟨k, hk₁, hk₂, hkne, hnot⟩ | ⟨k, hk₁, hk₂, hmem⟩)
    · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (fun h ↦ hkne (ULift.ext h))
      have hfa : f ⟨a⟩ = k := by cases k; exact congrArg ULift.up ha
      refine Or.inl ⟨⟨a⟩, hf_strict.lt_iff_lt.1 (by rwa [hf_bot, hfa]),
        hf_strict.lt_iff_lt.1 (by rwa [hf_top, hfa]), fun ha' ↦ hnot ?_⟩
      exact (innerδHom_mem_obj s (Fin.last _) k).2 ⟨⟨a⟩, ha', hfa⟩
    · obtain ⟨⟨a⟩, ha', hfa⟩ := (innerδHom_mem_obj s 0 k).1 hmem
      refine Or.inr ⟨⟨a⟩, hf_strict.lt_iff_lt.1 (by rwa [hf_bot, hfa]),
        hf_strict.lt_iff_lt.1 (by rwa [hf_top, hfa]), ha'⟩
  · rintro (⟨a, ha₁, ha₂, hnot⟩ | ⟨a, ha₁, ha₂, hmem⟩)
    · refine Or.inl ⟨f a, hf_bot ▸ hf_strict ha₁, hf_top ▸ hf_strict ha₂,
        innerδ_ne_innerIdx m a, fun h ↦ ?_⟩
      obtain ⟨b, hb, hba⟩ := (innerδHom_mem_obj s (Fin.last _) (f a)).1 h
      exact hnot ((innerδ_injective m hba) ▸ hb)
    · refine Or.inr ⟨f a, hf_bot ▸ hf_strict ha₁, hf_top ▸ hf_strict ha₂,
        (innerδHom_mem_obj s 0 (f a)).2 ⟨a, hmem, rfl⟩⟩

private noncomputable def innerδBoundaryToHorn (m : ℕ) :
    (boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤ : SSet.{u}) ⟶
      (TauCeti.hornPaths (⊥ : ULift.{u} (Fin (m + 3))) ⊤ (ULift.up (innerIdx m)) : SSet.{u}) :=
  SSet.Subcomplex.lift
    ((boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤).ι ≫ innerδHom.{u} m)
    (by
      rintro q _ ⟨⟨s, hs⟩, rfl⟩
      exact (innerδHom_mem_hornPaths_iff s).2 hs)

private noncomputable def innerδToBoundaryPaths (m : ℕ) :
    (SimplicialThickening.mk (⊥ : ULift.{u} (Fin (m + 2))) ⟶[SSet.{u}]
      SimplicialThickening.mk (⊤ : ULift.{u} (Fin (m + 2)))) ⟶
    (boundaryPaths (⊥ : ULift.{u} (Fin (m + 3))) ⊤ : SSet.{u}) :=
  SSet.Subcomplex.lift (innerδHom.{u} m) (range_innerδHom_le_boundaryPaths m)

private lemma isPushout_boundaryPaths_succ (m : ℕ) :
    IsPushout
      (boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤).ι
      (innerδBoundaryToHorn.{u} m)
      (innerδToBoundaryPaths.{u} m)
      (SSet.Subcomplex.homOfLE (hornPaths_le_boundaryPaths (ULift.up.{u} (innerIdx m)))) := by
  let B₂ := TauCeti.hornPaths (⊥ : ULift.{u} (Fin (m + 3))) ⊤ (ULift.up (innerIdx m))
  let B₃ := SSet.Subcomplex.range (innerδHom.{u} m)
  let B₄ := boundaryPaths (⊥ : ULift.{u} (Fin (m + 3))) ⊤
  let B₁ := B₂ ⊓ B₃
  have hsq : SSet.Subcomplex.BicartSq B₁ B₂ B₃ B₄ :=
    { sup_eq := by
        ext q t
        change t ∈ B₂.obj q ∨ t ∈ B₃.obj q ↔ t ∈ B₄.obj q
        rw [TauCeti.mem_hornPaths_iff, mem_range_innerδHom_iff, mem_boundaryPaths_iff]
        constructor
        · rintro ((⟨k, h₁, h₂, _, h₄⟩ | ⟨k, h₁, h₂, h₄⟩) | hnot)
          · exact Or.inl ⟨k, h₁, h₂, h₄⟩
          · exact Or.inr ⟨k, h₁, h₂, h₄⟩
          · exact Or.inl ⟨ULift.up (innerIdx m), innerIdx_pos m, innerIdx_lt_last m, hnot⟩
        · rintro (⟨k, h₁, h₂, h₄⟩ | ⟨k, h₁, h₂, h₄⟩)
          · by_cases hk : k = ULift.up (innerIdx m)
            · exact Or.inr (hk ▸ h₄)
            · exact Or.inl (Or.inl ⟨k, h₁, h₂, hk, h₄⟩)
          · exact Or.inl (Or.inr ⟨k, h₁, h₂, h₄⟩)
      inf_eq := rfl }
  let _ : Mono (innerδHom.{u} m) := mono_innerδHom m
  let e₃ : (SimplicialThickening.mk (⊥ : ULift.{u} (Fin (m + 2))) ⟶[SSet.{u}]
        SimplicialThickening.mk (⊤ : ULift.{u} (Fin (m + 2)))) ≅ (B₃ : SSet.{u}) :=
    asIso (SSet.Subcomplex.toRange (innerδHom.{u} m))
  have he₃_ι : e₃.hom ≫ B₃.ι = innerδHom.{u} m := SSet.Subcomplex.toRange_ι (innerδHom.{u} m)
  have he₃_inv : e₃.inv ≫ innerδHom.{u} m = B₃.ι := by
    rw [← he₃_ι, Iso.inv_hom_id_assoc]
  have hhom_le : SSet.Subcomplex.range
      ((boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤).ι ≫ innerδHom.{u} m) ≤ B₁ := by
    rintro q _ ⟨⟨s, hs⟩, rfl⟩
    exact ⟨(innerδHom_mem_hornPaths_iff s).2 hs, ⟨s, rfl⟩⟩
  have hinv_le : SSet.Subcomplex.range
      (SSet.Subcomplex.homOfLE (inf_le_right : B₁ ≤ B₃) ≫ e₃.inv) ≤
        boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤ := by
    rintro q _ ⟨⟨t, ht⟩, rfl⟩
    have h : (innerδHom.{u} m).app q (e₃.inv.app q ⟨t, ht.2⟩) = t :=
      congrArg (fun φ ↦ φ.app q ⟨t, ht.2⟩) he₃_inv
    exact (innerδHom_mem_hornPaths_iff _).1 (h.symm ▸ ht.1)
  let e₁ : (boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤ : SSet.{u}) ≅ (B₁ : SSet.{u}) :=
    { hom := SSet.Subcomplex.lift
        ((boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤).ι ≫ innerδHom.{u} m) hhom_le
      inv := SSet.Subcomplex.lift
        (SSet.Subcomplex.homOfLE (inf_le_right : B₁ ≤ B₃) ≫ e₃.inv) hinv_le
      hom_inv_id := by
        apply (cancel_mono (boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤).ι).1
        apply (cancel_mono (innerδHom.{u} m)).1
        rw [Category.assoc, Category.assoc, SSet.Subcomplex.lift_ι_assoc,
          Category.assoc, he₃_inv, SSet.Subcomplex.homOfLE_ι,
          SSet.Subcomplex.lift_ι, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono B₁.ι).1
        rw [Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc,
          Category.assoc, he₃_inv, SSet.Subcomplex.homOfLE_ι, Category.id_comp] }
  have he₁_inv_ι : e₁.inv ≫ (boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤).ι =
      SSet.Subcomplex.homOfLE (inf_le_right : B₁ ≤ B₃) ≫ e₃.inv :=
    SSet.Subcomplex.lift_ι _ hinv_le
  have hB_ι : innerδBoundaryToHorn.{u} m ≫ B₂.ι =
      (boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤).ι ≫ innerδHom.{u} m :=
    SSet.Subcomplex.lift_ι _ _
  have hT_ι : innerδToBoundaryPaths.{u} m ≫ B₄.ι = innerδHom.{u} m :=
    SSet.Subcomplex.lift_ι _ _
  refine hsq.isPushout.flip.of_iso e₁.symm e₃.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact he₁_inv_ι.symm
  · apply (cancel_mono B₂.ι).1
    rw [Iso.refl_hom, Category.comp_id, SSet.Subcomplex.homOfLE_ι, Iso.symm_hom, Category.assoc,
      hB_ι, ← Category.assoc, he₁_inv_ι, Category.assoc, he₃_inv, SSet.Subcomplex.homOfLE_ι]
  · apply (cancel_mono B₄.ι).1
    rw [Iso.refl_hom, Category.comp_id, SSet.Subcomplex.homOfLE_ι, Iso.symm_hom, Category.assoc,
      hT_ι, he₃_inv]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

private lemma mem_subHom_of_eqToHom {J : Type u} [LinearOrder J] [BoundedOrder J]
    {A : (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J)).Subcomplex}
    {a b : J} (ha : a = ⊥) (hb : b = ⊤) {q : SimplexCategoryᵒᵖ}
    (v : (SimplicialThickening.mk a ⟶[SSet.{u}] SimplicialThickening.mk b).obj q)
    (hv : (eqToHom (by rw [ha, hb]) :
      (SimplicialThickening.mk a ⟶[SSet.{u}] SimplicialThickening.mk b) ⟶
      (SimplicialThickening.mk (⊥ : J) ⟶[SSet.{u}] SimplicialThickening.mk (⊤ : J))).app q v ∈
      A.obj q) :
    v ∈ (subHom A a b).obj q := by
  subst ha hb
  rw [subHom_bot_top]
  exact hv

private noncomputable def δ₁ToSubBoundary (m : ℕ) :
    EnrichedCat.of SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m + 2)))) ⟶
      EnrichedCat.of SSet.{u}
        (SubThickening (ULift.{u} (Fin (m + 3))) (boundaryPaths ⊥ ⊤)
          containsInteriorComp_boundaryPaths) :=
  let f := innerδMap.{u} m
  let F := SimplicialThickening.functor f
  let fMap (x y : SimplicialThickening (ULift.{u} (Fin (m + 2)))) :
      (x ⟶[SSet.{u}] y) ⟶
        (SimplicialThickening.mk (f x.as) ⟶[SSet.{u}] SimplicialThickening.mk (f y.as)) :=
    F.map x y
  homOfFunctor
    { obj x := ⟨f x.as⟩
      map x y := SSet.Subcomplex.lift (fMap x y) (by
        by_cases hxy : f x.as = ⊥ ∧ f y.as = ⊤
        · have hx : x.as = ⊥ := innerδ_injective m (hxy.1.trans (innerδ_bot m).symm)
          have hy : y.as = ⊤ := innerδ_injective m (hxy.2.trans (innerδ_top m).symm)
          rcases x with ⟨x⟩; rcases y with ⟨y⟩
          subst hx hy
          rintro q _ ⟨s, rfl⟩
          exact mem_subHom_of_eqToHom hxy.1 hxy.2 _
            (range_innerδHom_le_boundaryPaths m q ⟨s, rfl⟩)
        · rw [subHom_eq_top _ hxy]; exact le_top)
      map_id x := by
        apply (cancel_mono (subHom (boundaryPaths ⊥ ⊤) (f x.as) (f x.as)).ι).1
        rw [Category.assoc, SSet.Subcomplex.lift_ι, SubThickening.eId_ι]
        exact F.map_id x
      map_comp x y z := by
        apply (cancel_mono (subHom (boundaryPaths ⊥ ⊤) (f x.as) (f z.as)).ι).1
        rw [Category.assoc, Category.assoc, SSet.Subcomplex.lift_ι, SubThickening.eComp_ι,
          tensorHom_comp_tensorHom_assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι]
        exact F.map_comp x y z }

private lemma δ₁ToSubBoundary_map_ι (m : ℕ)
    (x y : SimplicialThickening (ULift.{u} (Fin (m + 2)))) :
    (δ₁ToSubBoundary.{u} m).map x y ≫
        (subHom (boundaryPaths ⊥ ⊤) (innerδMap.{u} m x.as) (innerδMap.{u} m y.as)).ι =
      (SimplicialThickening.functor (innerδMap.{u} m)).map x y := by
  ext q s
  rfl

@[reassoc]
private lemma δ₁ToSubBoundary_comp_ι (m : ℕ) :
    δ₁ToSubBoundary.{u} m ≫ SubThickening.ι containsInteriorComp_boundaryPaths =
      simplicialThickeningCosimplicial.{u}.map (SimplexCategory.δ (innerIdx m)) := by
  rw [SubThickening.ι_def, simplicialThickeningCosimplicial_map]
  dsimp only [δ₁ToSubBoundary]
  rw [← homOfFunctor_comp]
  refine congrArg homOfFunctor (EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_)
  ext q s
  rfl

private noncomputable def δ₁SubBoundaryToSubHorn (m : ℕ) :
    EnrichedCat.of SSet.{u}
        (SubThickening (ULift.{u} (Fin (m + 2))) (boundaryPaths ⊥ ⊤)
          containsInteriorComp_boundaryPaths) ⟶
      EnrichedCat.of SSet.{u}
        (SubThickening (ULift.{u} (Fin (m + 3)))
          (TauCeti.hornPaths ⊥ ⊤ (ULift.up (innerIdx m)))
          (containsInteriorComp_hornPaths (ULift.up (innerIdx m)))) :=
  let f := innerδMap.{u} m
  let F := SimplicialThickening.functor f
  let fMap (x y : SubThickening (ULift.{u} (Fin (m + 2))) (boundaryPaths ⊥ ⊤)
      containsInteriorComp_boundaryPaths) :
      (x ⟶[SSet.{u}] y) ⟶
        (SimplicialThickening.mk (f x.as) ⟶[SSet.{u}] SimplicialThickening.mk (f y.as)) :=
    (subHom (boundaryPaths ⊥ ⊤) x.as y.as).ι ≫ F.map ⟨x.as⟩ ⟨y.as⟩
  homOfFunctor
    { obj x := ⟨f x.as⟩
      map x y := SSet.Subcomplex.lift (fMap x y) (by
        by_cases hxy : f x.as = ⊥ ∧ f y.as = ⊤
        · have hx : x.as = ⊥ := innerδ_injective m (hxy.1.trans (innerδ_bot m).symm)
          have hy : y.as = ⊤ := innerδ_injective m (hxy.2.trans (innerδ_top m).symm)
          rcases x with ⟨x⟩; rcases y with ⟨y⟩
          subst hx hy
          rintro q _ ⟨⟨s, hs⟩, rfl⟩
          rw [subHom_bot_top] at hs
          exact mem_subHom_of_eqToHom hxy.1 hxy.2 _
            ((innerδHom_mem_hornPaths_iff s).2 hs)
        · rw [subHom_eq_top _ hxy]; exact le_top)
      map_id x := by
        apply (cancel_mono
          (subHom (TauCeti.hornPaths ⊥ ⊤ (ULift.up (innerIdx m))) (f x.as) (f x.as)).ι).1
        rw [Category.assoc, SSet.Subcomplex.lift_ι, SubThickening.eId_ι]
        change eId SSet.{u} x ≫ (subHom (boundaryPaths ⊥ ⊤) x.as x.as).ι ≫
            F.map ⟨x.as⟩ ⟨x.as⟩ = _
        rw [SubThickening.eId_ι_assoc]
        exact F.map_id ⟨x.as⟩
      map_comp x y z := by
        ext q ⟨u, v⟩
        exact Subtype.ext
          (congrArg (fun φ ↦ φ.app q (u.1, v.1)) (F.map_comp ⟨x.as⟩ ⟨y.as⟩ ⟨z.as⟩)) }

private lemma δ₁SubBoundaryToSubHorn_map_ι (m : ℕ)
    (x y : SubThickening (ULift.{u} (Fin (m + 2))) (boundaryPaths ⊥ ⊤)
      containsInteriorComp_boundaryPaths) :
    (δ₁SubBoundaryToSubHorn.{u} m).map x y ≫
        (subHom (TauCeti.hornPaths ⊥ ⊤ (ULift.up (innerIdx m)))
          (innerδMap.{u} m x.as) (innerδMap.{u} m y.as)).ι =
      (subHom (boundaryPaths ⊥ ⊤) x.as y.as).ι ≫
        (SimplicialThickening.functor (innerδMap.{u} m)).map ⟨x.as⟩ ⟨y.as⟩ := by
  ext q s
  rfl

private lemma δ₁SubBoundaryToSubHorn_comp_homOfLE (m : ℕ) :
    δ₁SubBoundaryToSubHorn.{u} m ≫
        SubThickening.homOfLE (hA := containsInteriorComp_hornPaths (ULift.up (innerIdx m)))
          (hB := containsInteriorComp_boundaryPaths)
          (hornPaths_le_boundaryPaths (ULift.up (innerIdx m))) =
      SubThickening.ι containsInteriorComp_boundaryPaths ≫ δ₁ToSubBoundary.{u} m := by
  apply (cancel_mono (SubThickening.ι containsInteriorComp_boundaryPaths)).1
  rw [Category.assoc, SubThickening.homOfLE_comp_ι, Category.assoc, δ₁ToSubBoundary_comp_ι,
    SubThickening.ι_def, SubThickening.ι_def, simplicialThickeningCosimplicial_map]
  dsimp only [δ₁SubBoundaryToSubHorn]
  rw [← homOfFunctor_comp, ← homOfFunctor_comp]
  refine congrArg homOfFunctor (EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_)
  ext q s
  rfl

private lemma isPushout_subThickening_boundary_succ (m : ℕ) :
    IsPushout
      (SubThickening.ι (J := ULift.{u} (Fin (m + 2))) containsInteriorComp_boundaryPaths)
      (δ₁SubBoundaryToSubHorn.{u} m)
      (δ₁ToSubBoundary.{u} m)
      (SubThickening.homOfLE (hA := containsInteriorComp_hornPaths (ULift.up (innerIdx m)))
        (hB := containsInteriorComp_boundaryPaths)
        (hornPaths_le_boundaryPaths (ULift.up (innerIdx m)))) := by
  let X₁ := SimplicialThickening.mk (⊥ : ULift.{u} (Fin (m + 2))) ⟶[SSet.{u}]
    SimplicialThickening.mk (⊤ : ULift.{u} (Fin (m + 2)))
  have hleft : IsPushout
      (twoObjCatFunctor.map (boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤).ι)
      (SubThickening.fromTwoObjCat (J := ULift.{u} (Fin (m + 2)))
        containsInteriorComp_boundaryPaths)
      ((twoObjCatFunctor.mapIso (SSet.Subcomplex.topIso X₁)).inv ≫
        SubThickening.fromTwoObjCat containsInteriorComp_top ≫ SubThickening.isoTop.hom)
      (SubThickening.ι (J := ULift.{u} (Fin (m + 2))) containsInteriorComp_boundaryPaths) := by
    have h1 := SubThickening.isPushout_homOfLE
      (J := ULift.{u} (Fin (m + 2)))
      (hA := containsInteriorComp_boundaryPaths) (hB := containsInteriorComp_top) le_top
    refine h1.of_iso (Iso.refl _) (twoObjCatFunctor.mapIso (SSet.Subcomplex.topIso X₁))
      (Iso.refl _) SubThickening.isoTop
      (by
        rw [Iso.refl_hom, Category.id_comp, Functor.mapIso_hom, ← Functor.map_comp]
        rfl)
      (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
      (by
        rw [Functor.mapIso_hom, Functor.mapIso_inv, ← Functor.map_comp_assoc,
          Iso.hom_inv_id, Functor.map_id, Category.id_comp])
      (by rw [Iso.refl_hom, Category.id_comp, SubThickening.isoTop_hom,
        SubThickening.homOfLE_comp_ι])
  have hmid := preservesPushout_twoObjCatFunctor (isPushout_boundaryPaths_succ.{u} m)
  have hright := SubThickening.isPushout_homOfLE
    (J := ULift.{u} (Fin (m + 3)))
    (hA := containsInteriorComp_hornPaths (ULift.up (innerIdx m)))
    (hB := containsInteriorComp_boundaryPaths)
    (hornPaths_le_boundaryPaths (ULift.up (innerIdx m)))
  have houter := hmid.paste_vert hright
  have hsubComm : ∀ {A : (SimplicialThickening.mk (⊥ : ULift.{u} (Fin (m + 3))) ⟶[SSet.{u}]
        SimplicialThickening.mk (⊤ : ULift.{u} (Fin (m + 3)))).Subcomplex}
      {a b : ULift.{u} (Fin (m + 3))} (ha : a = ⊥) (hb : b = ⊤),
      eqToHom (by rw [ha, hb]) ≫ (subHom A ⊥ ⊤).ι =
        (subHom A a b).ι ≫ eqToHom (by rw [ha, hb]) := by
    intro A a b ha hb; subst ha hb; simp
  have hmap_eq : ∀ {K L : SSet.{u}} {C : EnrichedCat.{u, u + 1, u} SSet.{u}} (g : K ⟶ L)
      {F : twoObjCatFunctor.obj L ⟶ C} {x y : C} {k : L ⟶ (x ⟶[SSet.{u}] y)},
      twoObjCatHomEquiv L C F = ⟨x, y, k⟩ →
      twoObjCatHomEquiv K C (twoObjCatFunctor.map g ≫ F) = ⟨x, y, g ≫ k⟩ :=
    fun {K L C} g {F _ _ _} hF ↦ (twoObjCatHomEquiv_map_comp C g F).trans <|
      congrArg (fun v : Σ u w : C, L ⟶ (u ⟶[SSet.{u}] w) ↦
        (⟨v.1, v.2.1, g ≫ v.2.2⟩ : Σ u w : C, K ⟶ (u ⟶[SSet.{u}] w))) hF
  have hcomp_eq : ∀ {K : SSet.{u}} {C D : EnrichedCat.{u, u + 1, u} SSet.{u}}
      {F : twoObjCatFunctor.obj K ⟶ C} (H : C ⟶ D) {x y : C} {k : K ⟶ (x ⟶[SSet.{u}] y)},
      twoObjCatHomEquiv K C F = ⟨x, y, k⟩ →
      twoObjCatHomEquiv K D (F ≫ H) = ⟨H.obj x, H.obj y, k ≫ H.map x y⟩ :=
    fun {K C D} {F} H {_ _ _} hF ↦ (twoObjCatHomEquiv_comp_right F H).trans <|
      congrArg (fun v : Σ u w : C, K ⟶ (u ⟶[SSet.{u}] w) ↦
        (⟨H.obj v.1, H.obj v.2.1, v.2.2 ≫ H.map v.1 v.2.1⟩ :
          Σ u w : D, K ⟶ (u ⟶[SSet.{u}] w))) hF
  have heqSub : ∀ {A : (SimplicialThickening.mk (⊥ : ULift.{u} (Fin (m + 3))) ⟶[SSet.{u}]
        SimplicialThickening.mk (⊤ : ULift.{u} (Fin (m + 3)))).Subcomplex}
      {a b : ULift.{u} (Fin (m + 3))}, a = ⊥ → b = ⊤ →
      (subHom A a b : SSet.{u}) = (subHom A ⊥ ⊤ : SSet.{u}) :=
    fun ha hb ↦ by rw [ha, hb]
  have htop : SubThickening.fromTwoObjCat (J := ULift.{u} (Fin (m + 2)))
        containsInteriorComp_boundaryPaths ≫ δ₁SubBoundaryToSubHorn.{u} m =
      twoObjCatFunctor.map (innerδBoundaryToHorn.{u} m) ≫
        SubThickening.fromTwoObjCat (containsInteriorComp_hornPaths (ULift.up (innerIdx m))) := by
    apply (twoObjCatHomEquiv _ _).injective
    refine (hcomp_eq _ (SubThickening.twoObjCatHomEquiv_fromTwoObjCat _)).trans <|
      Eq.trans ?_ (hmap_eq _ (SubThickening.twoObjCatHomEquiv_fromTwoObjCat _)).symm
    refine twoObjCat_triple_ext (congrArg SubThickening.mk (innerδ_bot m))
      (congrArg SubThickening.mk (innerδ_top m)) ?_
    apply (cancel_mono (subHom (TauCeti.hornPaths ⊥ ⊤ (ULift.up (innerIdx m))) ⊥ ⊤).ι).1
    have hL_eq : ((eqToHom (congrArg SSet.Subcomplex.toSSet
          (subHom_bot_top (boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤)).symm) ≫
        (δ₁SubBoundaryToSubHorn.{u} m).map ⟨⊥⟩ ⟨⊤⟩) ≫
        eqToHom (heqSub (innerδ_bot m) (innerδ_top m))) ≫
        (subHom (TauCeti.hornPaths ⊥ ⊤ (ULift.up (innerIdx m))) ⊥ ⊤).ι =
        (boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤).ι ≫ innerδHom.{u} m :=
      (Category.assoc _ _ _).trans <| (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (hsubComm (innerδ_bot m) (innerδ_top m))).trans <|
          (Category.assoc _ _ _).symm.trans <|
          congrArg (· ≫ _) (δ₁SubBoundaryToSubHorn_map_ι m ⟨⊥⟩ ⟨⊤⟩))).trans <|
        (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans <|
        (Category.assoc _ _ _).symm.trans <|
        congrArg (· ≫ innerδHom.{u} m) (eqToHom_subcomplex_ι (subHom_bot_top _).symm)
    have hR_eq : (innerδBoundaryToHorn.{u} m ≫
        eqToHom (congrArg SSet.Subcomplex.toSSet
          (subHom_bot_top (TauCeti.hornPaths (⊥ : ULift.{u} (Fin (m + 3))) ⊤
            (ULift.up (innerIdx m)))).symm)) ≫
        (subHom (TauCeti.hornPaths ⊥ ⊤ (ULift.up (innerIdx m))) ⊥ ⊤).ι =
        (boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤).ι ≫ innerδHom.{u} m := by
      rw [Category.assoc, eqToHom_subcomplex_ι (subHom_bot_top _).symm]
      exact SSet.Subcomplex.lift_ι _ _
    exact hL_eq.trans hR_eq.symm
  have hG : twoObjCatHomEquiv ((⊤ : X₁.Subcomplex) : SSet.{u})
      (EnrichedCat.of SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m + 2)))))
      (SubThickening.fromTwoObjCat (J := ULift.{u} (Fin (m + 2))) containsInteriorComp_top ≫
        SubThickening.isoTop.hom) =
      ⟨⟨⊥⟩, ⟨⊤⟩, (SSet.Subcomplex.topIso X₁).hom⟩ := by
    refine (hcomp_eq _ (SubThickening.twoObjCatHomEquiv_fromTwoObjCat _)).trans ?_
    exact twoObjCat_triple_ext rfl rfl
      ((Category.comp_id _).trans (eqToHom_subcomplex_ι (subHom_bot_top ⊤).symm))
  have hF : twoObjCatHomEquiv X₁
      (EnrichedCat.of SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m + 2)))))
      ((twoObjCatFunctor.mapIso (SSet.Subcomplex.topIso X₁)).inv ≫
        SubThickening.fromTwoObjCat containsInteriorComp_top ≫ SubThickening.isoTop.hom) =
      ⟨⟨⊥⟩, ⟨⊤⟩, 𝟙 X₁⟩ := by
    rw [Functor.mapIso_inv]
    refine (hmap_eq _ hG).trans ?_
    exact Sigma.ext rfl
      (heq_of_eq (Sigma.ext rfl (heq_of_eq (SSet.Subcomplex.topIso X₁).inv_hom_id)))
  have hbot : ((twoObjCatFunctor.mapIso (SSet.Subcomplex.topIso X₁)).inv ≫
        SubThickening.fromTwoObjCat containsInteriorComp_top ≫ SubThickening.isoTop.hom) ≫
        δ₁ToSubBoundary.{u} m =
      twoObjCatFunctor.map (innerδToBoundaryPaths.{u} m) ≫
        SubThickening.fromTwoObjCat containsInteriorComp_boundaryPaths := by
    apply (twoObjCatHomEquiv _ _).injective
    refine (hcomp_eq _ hF).trans <|
      Eq.trans ?_ (hmap_eq _ (SubThickening.twoObjCatHomEquiv_fromTwoObjCat _)).symm
    refine twoObjCat_triple_ext (congrArg SubThickening.mk (innerδ_bot m))
      (congrArg SubThickening.mk (innerδ_top m)) ?_
    apply (cancel_mono (subHom (boundaryPaths ⊥ ⊤) ⊥ ⊤).ι).1
    have hL_eq : ((𝟙 X₁ ≫ (δ₁ToSubBoundary.{u} m).map ⟨⊥⟩ ⟨⊤⟩) ≫
        eqToHom (heqSub (innerδ_bot m) (innerδ_top m))) ≫
        (subHom (boundaryPaths ⊥ ⊤) ⊥ ⊤).ι = innerδHom.{u} m :=
      (Category.assoc _ _ _).trans <|
        (congrArg (· ≫ _) (Category.id_comp _)).trans <|
        (congrArg (_ ≫ ·) (hsubComm (innerδ_bot m) (innerδ_top m))).trans <|
        (Category.assoc _ _ _).symm.trans <|
        congrArg (· ≫ _) (δ₁ToSubBoundary_map_ι m ⟨⊥⟩ ⟨⊤⟩)
    have hR_eq : (innerδToBoundaryPaths.{u} m ≫
        eqToHom (congrArg SSet.Subcomplex.toSSet
          (subHom_bot_top (boundaryPaths (⊥ : ULift.{u} (Fin (m + 3))) ⊤)).symm)) ≫
        (subHom (boundaryPaths ⊥ ⊤) ⊥ ⊤).ι = innerδHom.{u} m := by
      rw [Category.assoc, eqToHom_subcomplex_ι (subHom_bot_top _).symm]
      exact SSet.Subcomplex.lift_ι _ _
    exact hL_eq.trans hR_eq.symm
  rw [← htop, ← hbot] at houter
  exact houter.of_top (δ₁SubBoundaryToSubHorn_comp_homOfLE m).symm hleft

private lemma rigidification_boundary_succ_exists (m : ℕ) :
    ∃ (e : rigidification.{u}.obj (∂Δ[m + 1] : SSet.{u}) ≅
        EnrichedCat.of SSet.{u}
          (SubThickening (ULift.{u} (Fin (m + 2))) (boundaryPaths ⊥ ⊤)
            containsInteriorComp_boundaryPaths)),
      e.hom ≫ SubThickening.ι containsInteriorComp_boundaryPaths =
        rigidification.{u}.map (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫
          (rigidificationStdSimplexIso.{u} (m + 1)).hom := by
  induction m with
  | zero => exact rigidification_boundary_one_exists
  | succ m ih =>
    obtain ⟨em, hem⟩ := ih
    let eS₁ : rigidification.{u}.obj Δ[m + 1] ≅
        EnrichedCat.of SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m + 2)))) :=
      rigidificationStdSimplexIso.{u} (m + 1)
    let eS₂ : rigidification.{u}.obj Δ[m + 2] ≅
        EnrichedCat.of SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m + 3)))) :=
      rigidificationStdSimplexIso.{u} (m + 2)
    let eHorn := rigidificationHornIso.{u} m (innerIdx m) (innerIdx_pos m) (innerIdx_lt_last m) ≪≫
      hornThickeningIsoSubThickening (ULift.up (innerIdx m))
    have heHorn_ι : eHorn.hom ≫
        SubThickening.ι (containsInteriorComp_hornPaths (ULift.up (innerIdx m))) =
        rigidification.{u}.map (Λ[m + 2, innerIdx m] : (Δ[m + 2] : SSet.{u}).Subcomplex).ι ≫
          eS₂.hom := by
      dsimp only [eHorn]
      rw [Iso.trans_hom, Category.assoc, hornThickeningIsoSubThickening_hom_ι]
      exact rigidificationHornIso_comp_ι m (innerIdx m) (innerIdx_pos m) (innerIdx_lt_last m)
    have hδ_nat : rigidification.{u}.map (SSet.stdSimplex.δ (innerIdx m)) ≫ eS₂.hom =
        eS₁.hom ≫
          (δ₁ToSubBoundary.{u} m ≫ SubThickening.ι containsInteriorComp_boundaryPaths) := by
      rw [δ₁ToSubBoundary_comp_ι]
      exact rigidification_map_stdSimplex_comp_iso (SimplexCategory.δ (innerIdx m))
    have hL : IsPushout
        (SubThickening.ι (J := ULift.{u} (Fin (m + 2))) containsInteriorComp_boundaryPaths)
        (δ₁SubBoundaryToSubHorn.{u} m)
        (eS₁.inv ≫ rigidification.{u}.map (SSet.boundary.ι (innerIdx m)))
        (eHorn.inv ≫
          rigidification.{u}.map (SSet.Subcomplex.homOfLE (horn_le_boundary (innerIdx m)))) := by
      refine ((isPushout_boundary_succ.{u} m).map rigidification.{u}).of_iso
        em eS₁ eHorn (Iso.refl _) ?_ ?_
        (by simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc])
        (by simp only [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc])
      · exact hem.symm
      · apply (cancel_mono
          (SubThickening.ι (containsInteriorComp_hornPaths (ULift.up (innerIdx m))))).1
        rw [Category.assoc, Category.assoc, heHorn_ι, ← Functor.map_comp_assoc]
        have hlift : SSet.Subcomplex.lift
            ((∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫ SSet.stdSimplex.δ (innerIdx m))
            (range_boundary_δ_le_horn m) ≫ Λ[m + 2, innerIdx m].ι =
            ∂Δ[m + 1].ι ≫ SSet.stdSimplex.δ (innerIdx m) :=
          SSet.Subcomplex.lift_ι _ _
        rw [hlift, Functor.map_comp_assoc, hδ_nat]
        have hem' : em.hom ≫ SubThickening.ι containsInteriorComp_boundaryPaths =
            rigidification.{u}.map (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫ eS₁.hom :=
          hem
        rw [← Category.assoc, ← hem', Category.assoc,
          ← Category.assoc (SubThickening.ι containsInteriorComp_boundaryPaths),
          ← δ₁SubBoundaryToSubHorn_comp_homOfLE, Category.assoc, SubThickening.homOfLE_comp_ι]
    have hR := isPushout_subThickening_boundary_succ.{u} m
    let eNext := hL.isoPushout ≪≫ hR.isoPushout.symm
    refine ⟨eNext, hL.hom_ext ?_ ?_⟩
    · have h1 : (eS₁.inv ≫ rigidification.{u}.map (SSet.boundary.ι (innerIdx m))) ≫ eNext.hom =
          δ₁ToSubBoundary.{u} m := by
        dsimp only [eNext]
        rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
          hL.inl_isoPushout_hom, hR.inl_isoPushout_inv]
      change ((eS₁.inv ≫ rigidification.{u}.map (SSet.boundary.ι (innerIdx m))) ≫ eNext.hom) ≫
          SubThickening.ι containsInteriorComp_boundaryPaths =
        (eS₁.inv ≫ rigidification.{u}.map (SSet.boundary.ι (innerIdx m))) ≫
          rigidification.{u}.map (∂Δ[m + 2] : (Δ[m + 2] : SSet.{u}).Subcomplex).ι ≫ eS₂.hom
      rw [h1, Category.assoc, ← Functor.map_comp_assoc, SSet.boundary.ι_ι,
        hδ_nat, Iso.inv_hom_id_assoc]
    · have h2 : (eHorn.inv ≫
          rigidification.{u}.map (SSet.Subcomplex.homOfLE (horn_le_boundary (innerIdx m)))) ≫
          eNext.hom =
          SubThickening.homOfLE (hA := containsInteriorComp_hornPaths (ULift.up (innerIdx m)))
            (hB := containsInteriorComp_boundaryPaths)
            (hornPaths_le_boundaryPaths (ULift.up (innerIdx m))) := by
        dsimp only [eNext]
        rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
          hL.inr_isoPushout_hom, hR.inr_isoPushout_inv]
      change ((eHorn.inv ≫
          rigidification.{u}.map (SSet.Subcomplex.homOfLE (horn_le_boundary (innerIdx m)))) ≫
          eNext.hom) ≫ SubThickening.ι containsInteriorComp_boundaryPaths =
        (eHorn.inv ≫
          rigidification.{u}.map (SSet.Subcomplex.homOfLE (horn_le_boundary (innerIdx m)))) ≫
          rigidification.{u}.map (∂Δ[m + 2] : (Δ[m + 2] : SSet.{u}).Subcomplex).ι ≫ eS₂.hom
      rw [h2, SubThickening.homOfLE_comp_ι, Category.assoc,
        ← Functor.map_comp_assoc, SSet.Subcomplex.homOfLE_ι, ← heHorn_ι, Iso.inv_hom_id_assoc]

/-- For every `m : ℕ`, the rigidification of `∂Δ[m + 1]` is canonically isomorphic to
`SubThickening (ULift (Fin (m + 2))) (boundaryPaths ⊥ ⊤) _`. -/
noncomputable def rigidificationBoundarySuccIso (m : ℕ) :
    rigidification.{u}.obj (∂Δ[m + 1] : SSet.{u}) ≅
      EnrichedCat.of SSet.{u}
        (SubThickening (ULift.{u} (Fin (m + 2))) (boundaryPaths ⊥ ⊤)
          containsInteriorComp_boundaryPaths) :=
  (rigidification_boundary_succ_exists.{u} m).choose

/-- The isomorphism `rigidificationBoundarySuccIso m` intertwines `rigidification.map ∂Δ[m + 1].ι`
with `SubThickening.ι`. -/
@[reassoc]
lemma rigidificationBoundarySuccIso_comp_ι (m : ℕ) :
    (rigidificationBoundarySuccIso.{u} m).hom ≫
        SubThickening.ι containsInteriorComp_boundaryPaths =
      rigidification.{u}.map (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫
        (rigidificationStdSimplexIso.{u} (m + 1)).hom :=
  (rigidification_boundary_succ_exists.{u} m).choose_spec

/-- For every `m : ℕ`, the rigidified boundary inclusion `rigidification.map ∂Δ[m + 1].ι` is a
pushout of `twoObjCatFunctor.map (boundaryPaths (⊥ : ULift (Fin (m + 2))) ⊤).ι`. -/
theorem isPushout_rigidification_boundarySucc (m : ℕ) :
    IsPushout
      (twoObjCatFunctor.map (boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤).ι)
      (SubThickening.fromTwoObjCat (J := ULift.{u} (Fin (m + 2)))
        containsInteriorComp_boundaryPaths ≫ (rigidificationBoundarySuccIso.{u} m).inv)
      ((twoObjCatFunctor.mapIso
        (SSet.Subcomplex.topIso
          (SimplicialThickening.mk (⊥ : ULift.{u} (Fin (m + 2))) ⟶[SSet.{u}]
            SimplicialThickening.mk (⊤ : ULift.{u} (Fin (m + 2)))))).inv ≫
        SubThickening.fromTwoObjCat containsInteriorComp_top ≫
        SubThickening.isoTop.hom ≫ (rigidificationStdSimplexIso.{u} (m + 1)).inv)
      (rigidification.{u}.map (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι) := by
  let X := SimplicialThickening.mk (⊥ : ULift.{u} (Fin (m + 2))) ⟶[SSet.{u}]
    SimplicialThickening.mk (⊤ : ULift.{u} (Fin (m + 2)))
  let eT : rigidification.{u}.obj Δ[m + 1] ≅
      EnrichedCat.of SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m + 2)))) :=
    rigidificationStdSimplexIso.{u} (m + 1)
  have h1 := SubThickening.isPushout_homOfLE
    (J := ULift.{u} (Fin (m + 2)))
    (hA := containsInteriorComp_boundaryPaths) (hB := containsInteriorComp_top) le_top
  refine h1.of_iso (Iso.refl _) (twoObjCatFunctor.mapIso (SSet.Subcomplex.topIso X))
    (rigidificationBoundarySuccIso.{u} m).symm (SubThickening.isoTop ≪≫ eT.symm)
    (by
      rw [Iso.refl_hom, Category.id_comp, Functor.mapIso_hom, ← Functor.map_comp]
      rfl)
    (by simp only [Iso.refl_hom, Iso.symm_hom, Category.id_comp])
    (by
      rw [Functor.mapIso_hom, Functor.mapIso_inv, Iso.trans_hom, Iso.symm_hom,
        ← Functor.map_comp_assoc, Iso.hom_inv_id, Functor.map_id, Category.id_comp])
    ?_
  change SubThickening.homOfLE le_top ≫ SubThickening.isoTop.hom ≫ eT.inv =
    (rigidificationBoundarySuccIso.{u} m).inv ≫ rigidification.{u}.map ∂Δ[m + 1].ι
  rw [SubThickening.isoTop_hom, SubThickening.homOfLE_comp_ι_assoc, Iso.comp_inv_eq,
    Category.assoc]
  have hι : (rigidificationBoundarySuccIso.{u} m).hom ≫
      SubThickening.ι containsInteriorComp_boundaryPaths =
      rigidification.{u}.map (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι ≫ eT.hom :=
    rigidificationBoundarySuccIso_comp_ι m
  rw [← hι, Iso.inv_hom_id_assoc]

end Boundaries

/-! ### 2. Lifting Properties for `rigidification ⊣ simplicialNerveFunctor` -/

section LiftingProperties

private lemma eq_comp_eqToHom_symm {C : Type*} [Category C] {W X Y Z : C}
    {f : W ⟶ Y} {g : W ⟶ X} {k : X ⟶ Z} {h : Y = Z}
    (H : f ≫ eqToHom h = g ≫ k) : f = g ≫ k ≫ eqToHom h.symm := by
  subst h
  simpa only [eqToHom_refl, Category.comp_id] using H

private lemma comp_eqToHom_cancel {C : Type*} [Category C] {X Y Z : C}
    {f : X ⟶ Y} {g : X ⟶ Z} {h : Y = Z}
    (H : f = g ≫ eqToHom h.symm) : f ≫ eqToHom h = g := by
  subst h
  simpa only [eqToHom_refl, Category.comp_id] using H

/-- A morphism `p : C ⟶ D` in `EnrichedCat SSet` has the right lifting property against
`twoObjCatFunctor.map g` if and only if every mapping-space component `p.map x y` has the right
lifting property against `g`. -/
theorem hasLiftingProperty_twoObjCat_iff {A B : SSet.{u}} (g : A ⟶ B)
    {C D : EnrichedCat.{u, u + 1, u} SSet.{u}} (p : C ⟶ D) :
    HasLiftingProperty (twoObjCatFunctor.map g) p ↔
      ∀ x y : C, HasLiftingProperty g (p.map x y) := by
  constructor
  · intro hp x y
    refine ⟨fun {t b} sq ↦ ?_⟩
    let t' : twoObjCatFunctor.obj A ⟶ C := (twoObjCatHomEquiv A C).symm ⟨x, y, t⟩
    let b' : twoObjCatFunctor.obj B ⟶ D :=
      (twoObjCatHomEquiv B D).symm ⟨p.obj x, p.obj y, b⟩
    have ht' : twoObjCatHomEquiv A C t' = ⟨x, y, t⟩ := Equiv.apply_symm_apply _ _
    have hb' : twoObjCatHomEquiv B D b' = ⟨p.obj x, p.obj y, b⟩ := Equiv.apply_symm_apply _ _
    have hsq : CommSq t' (twoObjCatFunctor.map g) p b' := ⟨by
      apply (twoObjCatHomEquiv A D).injective
      refine (twoObjCatHomEquiv_comp_right t' p).trans <|
        Eq.trans ?_ (twoObjCatHomEquiv_map_comp D g b').symm
      rw [ht', hb']
      exact twoObjCat_triple_ext rfl rfl ((Category.comp_id _).trans sq.w)⟩
    let hl := hsq.lift
    have htop : (⟨hl.obj .src, hl.obj .tgt, g ≫ hl.map .src .tgt⟩ :
        Σ u v : C, A ⟶ (u ⟶[SSet.{u}] v)) = ⟨x, y, t⟩ :=
      (twoObjCatHomEquiv_map_comp C g hl).symm.trans <|
        (congrArg (twoObjCatHomEquiv A C) hsq.fac_left).trans ht'
    obtain ⟨hx, hy, hmap_top⟩ := twoObjCat_triple_eq htop
    have hbot : (⟨p.obj (hl.obj .src), p.obj (hl.obj .tgt),
        hl.map .src .tgt ≫ p.map (hl.obj .src) (hl.obj .tgt)⟩ :
        Σ u v : D, B ⟶ (u ⟶[SSet.{u}] v)) = ⟨p.obj x, p.obj y, b⟩ :=
      (twoObjCatHomEquiv_comp_right hl p).symm.trans <|
        (congrArg (twoObjCatHomEquiv B D) hsq.fac_right).trans hb'
    obtain ⟨_, _, hmap_bot⟩ := twoObjCat_triple_eq hbot
    refine ⟨⟨{
      l := hl.map .src .tgt ≫ eqToHom (by rw [hx, hy])
      fac_left := (Category.assoc _ _ _).symm.trans hmap_top
      fac_right := by
        have hnat : ∀ {x₁ x₂ y₁ y₂ : C} (hx' : x₁ = x₂) (hy' : y₁ = y₂),
            eqToHom (by rw [hx', hy']) ≫ p.map x₂ y₂ =
              p.map x₁ y₁ ≫ eqToHom (by rw [hx', hy']) := by
          intro x₁ x₂ y₁ y₂ hx' hy'; subst hx' hy'; simp
        exact (Category.assoc _ _ _).trans
          ((congrArg (hl.map .src .tgt ≫ ·) (hnat hx hy)).trans
            ((Category.assoc _ _ _).symm.trans hmap_bot)) }⟩⟩
  · intro h
    refine ⟨fun {t b} sq ↦ ?_⟩
    let x := t.obj .src
    let y := t.obj .tgt
    have hsq0 : (⟨p.obj x, p.obj y, t.map .src .tgt ≫ p.map x y⟩ :
        Σ u v : D, A ⟶ (u ⟶[SSet.{u}] v)) =
        ⟨b.obj .src, b.obj .tgt, g ≫ b.map .src .tgt⟩ :=
      (twoObjCatHomEquiv_comp_right t p).symm.trans <|
        (congrArg (twoObjCatHomEquiv A D) sq.w).trans (twoObjCatHomEquiv_map_comp D g b)
    obtain ⟨hx, hy, hm⟩ := twoObjCat_triple_eq hsq0
    have hxy : (p.obj x ⟶[SSet.{u}] p.obj y) = (b.obj .src ⟶[SSet.{u}] b.obj .tgt) := by
      rw [hx, hy]
    have hsq' : CommSq (t.map .src .tgt) g (p.map x y) (b.map .src .tgt ≫ eqToHom hxy.symm) :=
      ⟨eq_comp_eqToHom_symm hm⟩
    obtain ⟨hl₀⟩ := ((h x y).sq_hasLift hsq').exists_lift
    let l : twoObjCatFunctor.obj B ⟶ C := (twoObjCatHomEquiv B C).symm ⟨x, y, hl₀.l⟩
    have hl_eq : twoObjCatHomEquiv B C l = ⟨x, y, hl₀.l⟩ := Equiv.apply_symm_apply _ _
    refine ⟨⟨{
      l := l
      fac_left := by
        apply (twoObjCatHomEquiv A C).injective
        refine (twoObjCatHomEquiv_map_comp C g l).trans ?_
        rw [hl_eq]
        exact twoObjCat_triple_ext rfl rfl ((Category.comp_id _).trans hl₀.fac_left)
      fac_right := by
        apply (twoObjCatHomEquiv B D).injective
        refine (twoObjCatHomEquiv_comp_right l p).trans ?_
        rw [hl_eq]
        exact twoObjCat_triple_ext hx hy (comp_eqToHom_cancel hl₀.fac_right) }⟩⟩

/-- A morphism `p : C ⟶ D` in `EnrichedCat SSet` has the right lifting property against
`emptyEnrichedCatTo ptEnrichedCat` (`∅ ↪ *`) if and only if `p` is surjective on objects. -/
theorem hasLiftingProperty_emptyEnrichedCatToPt_iff
    {C D : EnrichedCat.{u, u + 1, u} SSet.{u}} (p : C ⟶ D) :
    HasLiftingProperty (emptyEnrichedCatTo ptEnrichedCat.{u}) p ↔ Function.Surjective p.obj := by
  constructor
  · intro hp d
    have hsq : CommSq (emptyEnrichedCatTo C) (emptyEnrichedCatTo ptEnrichedCat.{u}) p
        ((ptEnrichedCatHomEquiv D).symm d) :=
      ⟨(emptyEnrichedCatTo_eq _).trans (emptyEnrichedCatTo_eq _).symm⟩
    refine ⟨hsq.lift.obj PUnit.unit, ?_⟩
    exact congrArg (fun φ ↦ φ.obj PUnit.unit) hsq.fac_right
  · intro hsurj
    refine ⟨fun {t b} _ ↦ ?_⟩
    obtain ⟨c, hc⟩ := hsurj (b.obj PUnit.unit)
    refine ⟨⟨{
      l := (ptEnrichedCatHomEquiv C).symm c
      fac_left := (emptyEnrichedCatTo_eq _).trans (emptyEnrichedCatTo_eq _).symm
      fac_right := by
        apply (ptEnrichedCatHomEquiv D).injective
        exact hc }⟩⟩

/-- If every mapping-space component `p.map x y` of `p : C ⟶ D` is a Kan fibration, then `p` has
the right lifting property against every rigidified inner horn `rigidification.map Λ[n + 2, i].ι`.
-/
theorem hasLiftingProperty_rigidification_innerHorn_of_localKanFibration
    {C D : EnrichedCat.{u, u + 1, u} SSet.{u}} (p : C ⟶ D)
    (hp : ∀ x y : C, SSet.modelCategoryQuillen.J.rlp (p.map x y))
    (n : ℕ) (i : Fin (n + 3)) (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2)) :
    HasLiftingProperty
      (rigidification.{u}.map (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι) p := by
  have hanod : SSet.anodyneExtensions
      (TauCeti.hornPaths (⊥ : ULift.{u} (Fin (n + 3))) ⊤ (ULift.up i)).ι :=
    TauCeti.anodyneExtensions_hornPaths_ι
      (c := ULift.up.{u} i) h₀ h₁
  rw [SSet.anodyneExtensions_eq_llp_rlp] at hanod
  let _ : HasLiftingProperty
      (twoObjCatFunctor.map (TauCeti.hornPaths (⊥ : ULift.{u} (Fin (n + 3))) ⊤ (ULift.up i)).ι)
      p :=
    (hasLiftingProperty_twoObjCat_iff _ p).2 fun x y ↦ hanod _ (hp x y)
  exact (isPushout_rigidification_innerHorn.{u} n i h₀ h₁).flip.hasLiftingProperty p

/-- If every mapping-space component `p.map x y` of `p : C ⟶ D` is a Kan fibration, then
`simplicialNerveFunctor.map p` is an inner fibration. -/
theorem innerFibrations_simplicialNerveMap_of_localKanFibration
    {C D : EnrichedCat.{u, u + 1, u} SSet.{u}} (p : C ⟶ D)
    (hp : ∀ x y : C, SSet.modelCategoryQuillen.J.rlp (p.map x y)) :
    SSet.innerFibrations (CategoryTheory.simplicialNerveFunctor.{u, u}.map p) := by
  rintro _ _ _ ⟨i, h₀, h₁⟩
  exact (rigidificationAdj.{u}.hasLiftingProperty_iff Λ[_, i].ι p).1
    (hasLiftingProperty_rigidification_innerHorn_of_localKanFibration p hp _ i h₀ h₁)

/-- For every inner anodyne extension `f : A ⟶ B` and every locally Kan fibration `p : C ⟶ D` in
`EnrichedCat SSet`, `rigidification.map f` has the left lifting property against `p`. -/
theorem hasLiftingProperty_rigidification_innerAnodyne_of_localKanFibration
    {A B : SSet.{u}} (f : A ⟶ B) (hf : SSet.innerAnodyneExtensions f)
    {C D : EnrichedCat.{u, u + 1, u} SSet.{u}} (p : C ⟶ D)
    (hp : ∀ x y : C, SSet.modelCategoryQuillen.J.rlp (p.map x y)) :
    HasLiftingProperty (rigidification.{u}.map f) p :=
  (rigidificationAdj.{u}.hasLiftingProperty_iff f p).2
    (hf _ (innerFibrations_simplicialNerveMap_of_localKanFibration p hp))

/-- If `p : C ⟶ D` is surjective on objects and every mapping-space component `p.map x y` is a
Kan trivial fibration (`SSet.modelCategoryQuillen.I.rlp`), then `p` has the right lifting property
against every rigidified boundary inclusion `rigidification.map ∂Δ[n].ι`. -/
theorem hasLiftingProperty_rigidification_boundary_of_surj_localTrivFib
    {C D : EnrichedCat.{u, u + 1, u} SSet.{u}} (p : C ⟶ D)
    (hsurj : Function.Surjective p.obj)
    (hp : ∀ x y : C, SSet.modelCategoryQuillen.I.rlp (p.map x y)) (n : ℕ) :
    HasLiftingProperty
      (rigidification.{u}.map (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) p := by
  cases n with
  | zero =>
    let _ : HasLiftingProperty (emptyEnrichedCatTo ptEnrichedCat.{u}) p :=
      (hasLiftingProperty_emptyEnrichedCatToPt_iff p).2 hsurj
    let eArr : Arrow.mk (emptyEnrichedCatTo ptEnrichedCat.{u}) ≅
        Arrow.mk (rigidification.{u}.map (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι) :=
      Arrow.isoMk rigidificationBoundaryZeroIso.{u}.symm rigidificationSimplexZeroIso.{u}.symm
        (by
          change rigidificationBoundaryZeroIso.{u}.inv ≫ rigidification.{u}.map ∂Δ[0].ι =
            emptyEnrichedCatTo ptEnrichedCat.{u} ≫ rigidificationSimplexZeroIso.{u}.inv
          rw [Iso.eq_comp_inv, Category.assoc, ← rigidification_map_boundaryZero_comp_iso,
            Iso.inv_hom_id_assoc])
    exact HasLiftingProperty.of_arrow_iso_left eArr p
  | succ m =>
    let _ : HasLiftingProperty
        (twoObjCatFunctor.map (boundaryPaths (⊥ : ULift.{u} (Fin (m + 2))) ⊤).ι) p := by
      refine (hasLiftingProperty_twoObjCat_iff _ p).2 fun x y ↦ ?_
      have hmono : (MorphismProperty.monomorphisms SSet.{u}).rlp (p.map x y) := by
        rw [SSet.rlp_monomorphisms]
        exact hp x y
      exact hmono _ (MorphismProperty.monomorphisms.infer_property _)
    exact (isPushout_rigidification_boundarySucc.{u} m).flip.hasLiftingProperty p

/-- If `p : C ⟶ D` is surjective on objects and locally a Kan trivial fibration, then
`simplicialNerveFunctor.map p` has the right lifting property against all monomorphisms in `SSet`
(i.e. it is a trivial fibration in both the Kan–Quillen and Joyal model structures). -/
theorem rlp_monomorphisms_simplicialNerveMap_of_surj_localTrivFib
    {C D : EnrichedCat.{u, u + 1, u} SSet.{u}} (p : C ⟶ D)
    (hsurj : Function.Surjective p.obj)
    (hp : ∀ x y : C, SSet.modelCategoryQuillen.I.rlp (p.map x y)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (CategoryTheory.simplicialNerveFunctor.{u, u}.map p) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact (rigidificationAdj.{u}.hasLiftingProperty_iff ∂Δ[n].ι p).1
    (hasLiftingProperty_rigidification_boundary_of_surj_localTrivFib p hsurj hp n)

/-- For every monomorphism `f : A ⟶ B` in `SSet` and every morphism `p : C ⟶ D` in
`EnrichedCat SSet` that is surjective on objects and locally a Kan trivial fibration,
`rigidification.map f` has the left lifting property against `p`. -/
theorem hasLiftingProperty_rigidification_mono_of_surj_localTrivFib
    {A B : SSet.{u}} (f : A ⟶ B) [Mono f]
    {C D : EnrichedCat.{u, u + 1, u} SSet.{u}} (p : C ⟶ D)
    (hsurj : Function.Surjective p.obj)
    (hp : ∀ x y : C, SSet.modelCategoryQuillen.I.rlp (p.map x y)) :
    HasLiftingProperty (rigidification.{u}.map f) p :=
  (rigidificationAdj.{u}.hasLiftingProperty_iff f p).2
    (rlp_monomorphisms_simplicialNerveMap_of_surj_localTrivFib p hsurj hp _
      (MorphismProperty.monomorphisms.infer_property f))

end LiftingProperties

end CategoryTheory.EnrichedCat

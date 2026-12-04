module

public import Mathlib.Topology.NoetherianSpace
public import TauCeti.CategoryTheory.Sites.SheafCohomology.AcyclicResolution
public import TauCeti.Topology.Sheaves.Flasque.Basic

import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.Algebra.Homology.ShortComplex.Colimit
import TauCeti.Algebra.Homology.Single.Kernel
import TauCeti.Topology.Sheaves.Godement

/-!
# Filtered Colimits of Abelian Sheaves and Cohomology on Noetherian Spaces

On a Noetherian topological space `X`, every open subset is quasi-compact. Because filtered
colimits of sets and abelian groups commute with finite limits, objectwise filtered colimits of
sheaves on `X` automatically satisfy the sheaf condition, preserve flasqueness, and commute with
sheaf cohomology in all degrees (Grothendieck–Hartshorne).

## Main definitions

* `PaperLib.CategoryTheory.Sheaf.colimitCohomologyPresheafIso`: canonical isomorphism
  `colim_j Hⁿ(U, D_j) ≅ Hⁿ(U, colim_j D_j)` for a filtered diagram of abelian sheaves on a
  Noetherian space.
* `PaperLib.CategoryTheory.Sheaf.colimitHIso`: canonical isomorphism
  `colim_j Hⁿ(X, D_j) ≅ Hⁿ(X, colim_j D_j)` for global sheaf cohomology on a Noetherian space.

## Main results

* `PaperLib.TopCat.Presheaf.isSheaf_colimit_of_noetherianSpace`,
  `PaperLib.TopCat.Presheaf.isSheaf_of_isColimit_of_noetherianSpace`,
  `PaperLib.TopCat.Presheaf.isSheaf_colimit_addCommGrpCat_of_noetherianSpace`,
  `PaperLib.TopCat.Presheaf.isSheaf_of_isColimit_addCommGrpCat_of_noetherianSpace`: objectwise
  filtered colimits of type-valued and abelian-group-valued sheaves on a Noetherian space are
  sheaves.
* `PaperLib.CategoryTheory.Sheaf.preservesColimitsOfShape_sheafToPresheaf_of_noetherianSpace`,
  `PaperLib.CategoryTheory.Sheaf.preservesColimitsOfShape_sections_of_noetherianSpace`: the
  forgetful functor to presheaves and open-section functors preserve filtered colimits on a
  Noetherian space.
* `PaperLib.TopCat.Sheaf.isFlasque_colimit_of_noetherianSpace`,
  `PaperLib.TopCat.Sheaf.isFlasque_of_isColimit_of_noetherianSpace`: filtered colimits of flasque
  abelian sheaves on a Noetherian space are flasque.
* Under `PaperLib.CategoryTheory.Sheaf`:
  `preservesColimitsOfShape_cohomologyPresheafEvaluation_of_noetherianSpace`,
  `PaperLib.CategoryTheory.Sheaf.preservesColimitsOfShape_functorH_of_noetherianSpace`,
  `PaperLib.CategoryTheory.Sheaf.subsingleton_H'_of_isColimit_of_forall`,
  `PaperLib.CategoryTheory.Sheaf.subsingleton_H_of_isColimit_of_forall`: Grothendieck–Hartshorne
  commutation of sheaf cohomology with filtered colimits on Noetherian spaces and vanishing
  corollaries.

## References

* A. Grothendieck, *Sur quelques points d'algèbre homologique, I*, Tôhoku Math. J. (2) **9**
  (1957), 119–221.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer-Verlag,
  New York–Heidelberg, 1977 (Chapter III, Proposition 2.9).
* G. E. Bredon, *Sheaf Theory*, 2nd ed., Graduate Texts in Mathematics **170**, Springer-Verlag,
  New York, 1997.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopologicalSpace.Opens Opposite
  ZeroObject Topology

universe u

/-! ### Part 1: Filtered Colimits of Sheaves on Noetherian Spaces -/

namespace PaperLib.TopCat.Presheaf

section FilteredTypeSheaf

open _root_.TopCat.Presheaf

variable {X : TopCat.{u}} [NoetherianSpace X] {J : Type u} [SmallCategory J] [IsFiltered J]

private lemma exists_equalize_finset {α : Type u}
    (t : Finset α) (j₀ : J) (P : α → ∀ ⦃k : J⦄, (j₀ ⟶ k) → Prop)
    (hmono : ∀ (i : α) ⦃k l : J⦄ (f : j₀ ⟶ k) (g : k ⟶ l), P i f → P i (f ≫ g))
    (hex : ∀ i ∈ t, ∃ (k : J) (f : j₀ ⟶ k), P i f) :
    ∃ (k : J) (f : j₀ ⟶ k), ∀ i ∈ t, P i f := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨j₀, 𝟙 j₀, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  | insert a s _ ih =>
    obtain ⟨k₁, f₁, hf₁⟩ := hex a (Finset.mem_insert_self a s)
    obtain ⟨k₂, f₂, hf₂⟩ := ih (fun i hi ↦ hex i (Finset.mem_insert_of_mem hi))
    let g₁ : j₀ ⟶ IsFiltered.max k₁ k₂ := f₁ ≫ IsFiltered.leftToMax k₁ k₂
    let g₂ : j₀ ⟶ IsFiltered.max k₁ k₂ := f₂ ≫ IsFiltered.rightToMax k₁ k₂
    let h := IsFiltered.coeqHom g₁ g₂
    refine ⟨IsFiltered.coeq g₁ g₂, g₁ ≫ h, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · change P i ((f₁ ≫ IsFiltered.leftToMax k₁ k₂) ≫ h)
      rw [Category.assoc]
      exact hmono i f₁ _ hf₁
    · rw [IsFiltered.coeq_condition g₁ g₂]
      change P i ((f₂ ≫ IsFiltered.rightToMax k₁ k₂) ≫ h)
      rw [Category.assoc]
      exact hmono i f₂ _ (hf₂ i his)

private lemma exists_finset_subcover_opens {ι : Type u} (U : ι → Opens X) (V : Opens X)
    (hcover : V ≤ iSup U) : ∃ t : Finset ι, V ≤ ⨆ i : ↥t, U i.1 := by
  have hcov_set : (V : Set X) ⊆ ⋃ i : ι, (U i : Set X) := fun x hx ↦
    let ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover hx); Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht⟩ := (NoetherianSpace.isCompact (V : Set X)).elim_finite_subcover
    (fun i ↦ (U i : Set X)) (fun i ↦ (U i).isOpen) hcov_set
  refine ⟨t, fun x hx ↦ ?_⟩
  obtain ⟨i, hi_mem⟩ := Set.mem_iUnion.mp (ht hx)
  obtain ⟨hit, hxi⟩ := Set.mem_iUnion.mp hi_mem
  exact Opens.mem_iSup.mpr ⟨⟨i, hit⟩, hxi⟩

private lemma colimit_sections_eq_of_locally_eq
    (D : J ⥤ X.Presheaf (Type u)) (hD : ∀ j : J, (D.obj j).IsSheaf)
    {ι : Type u} (U : ι → Opens X) (V : Opens X) (iUV : ∀ i : ι, U i ⟶ V)
    (hcover : V ≤ iSup U) (s₁ s₂ : (colimit D).obj (op V))
    (hloc : ∀ i : ι, (colimit D).map (iUV i).op s₁ = (colimit D).map (iUV i).op s₂) :
    s₁ = s₂ := by
  obtain ⟨t, hcover_t⟩ := exists_finset_subcover_opens U V hcover
  let ev (W : Opens X) := (evaluation (Opens X)ᵒᵖ (Type u)).obj (op W)
  have hc (W : Opens X) : IsColimit ((ev W).mapCocone (colimit.cocone D)) :=
    isColimitOfPreserves (ev W) (colimit.isColimit D)
  obtain ⟨j₀, x₁, x₂, hx₁, hx₂⟩ :=
    Types.FilteredColimit.jointly_surjective_of_isColimit₂ (hc V) s₁ s₂
  have hex : ∀ i ∈ t, ∃ (k : J) (f : j₀ ⟶ k),
      (D.obj k).map (iUV i).op (((D.map f).app (op V)) x₁) =
        (D.obj k).map (iUV i).op (((D.map f).app (op V)) x₂) := fun i _ ↦ by
    have h1 : ((ev (U i)).mapCocone (colimit.cocone D)).ι.app j₀ ((D.obj j₀).map (iUV i).op x₁) =
        (colimit D).map (iUV i).op s₁ := by
      rw [← hx₁]; exact ConcreteCategory.congr_hom ((colimit.ι D j₀).naturality (iUV i).op) x₁
    have h2 : ((ev (U i)).mapCocone (colimit.cocone D)).ι.app j₀ ((D.obj j₀).map (iUV i).op x₂) =
        (colimit D).map (iUV i).op s₂ := by
      rw [← hx₂]; exact ConcreteCategory.congr_hom ((colimit.ι D j₀).naturality (iUV i).op) x₂
    obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' (hc (U i)) _ _).mp
      (h1.trans ((hloc i).trans h2.symm))
    exact ⟨k, f, (ConcreteCategory.congr_hom ((D.map f).naturality (iUV i).op) x₁).symm.trans
      (hf.trans (ConcreteCategory.congr_hom ((D.map f).naturality (iUV i).op) x₂))⟩
  obtain ⟨k, f, hf⟩ := exists_equalize_finset t j₀
    (fun i l g ↦ (D.obj l).map (iUV i).op (((D.map g).app (op V)) x₁) =
      (D.obj l).map (iUV i).op (((D.map g).app (op V)) x₂))
    (fun i l₁ l₂ g₁ g₂ hg ↦ by
      have h1 := ConcreteCategory.congr_hom ((D.map g₂).naturality (iUV i).op)
        (((D.map g₁).app (op V)) x₁)
      have h2 := ConcreteCategory.congr_hom ((D.map g₂).naturality (iUV i).op)
        (((D.map g₁).app (op V)) x₂)
      rw [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply]
      exact h1.symm.trans ((congrArg ((D.map g₂).app (op (U i))) hg).trans h2))
    hex
  have heq_k : ((D.map f).app (op V)) x₁ = ((D.map f).app (op V)) x₂ :=
    TopCat.Sheaf.eq_of_locally_eq' (⟨D.obj k, hD k⟩ : X.Sheaf (Type u))
      (fun i : ↥t ↦ U i.1) V (fun i ↦ iUV i.1) hcover_t _ _ (fun i ↦ hf i.1 i.2)
  have hw₁ : (colimit.ι D k).app (op V) (((D.map f).app (op V)) x₁) =
      (colimit.ι D j₀).app (op V) x₁ :=
    ConcreteCategory.congr_hom (((ev V).mapCocone (colimit.cocone D)).w f) x₁
  have hw₂ : (colimit.ι D k).app (op V) (((D.map f).app (op V)) x₂) =
      (colimit.ι D j₀).app (op V) x₂ :=
    ConcreteCategory.congr_hom (((ev V).mapCocone (colimit.cocone D)).w f) x₂
  exact hx₁.symm.trans ((hw₁.symm.trans (congrArg ((colimit.ι D k).app (op V)) heq_k)).trans
    (hw₂.trans hx₂))

/-- On a Noetherian topological space, the objectwise filtered colimit of a diagram of sheaves of
types is a sheaf. -/
theorem isSheaf_colimit_of_noetherianSpace (D : J ⥤ X.Presheaf (Type u))
    (hD : ∀ j : J, (D.obj j).IsSheaf) : (colimit D).IsSheaf := by
  classical
  refine (isSheaf_iff_isSheafUniqueGluing_types (colimit D)).mpr fun ι U sf hsf ↦ ?_
  obtain ⟨t, ht_le⟩ := exists_finset_subcover_opens U (iSup U) le_rfl
  have ht_sup : iSup U = ⨆ i : ↥t, U i.1 :=
    le_antisymm ht_le (iSup_le fun i ↦ le_iSup U i.1)
  let evU (W : Opens X) := (evaluation (Opens X)ᵒᵖ (Type u)).obj (op W)
  have hcU (W : Opens X) : IsColimit ((evU W).mapCocone (colimit.cocone D)) :=
    isColimitOfPreserves (evU W) (colimit.isColimit D)
  have hlift : ∃ (j₀ : J) (tf : ∀ i : ↥t, (D.obj j₀).obj (op (U i.1))),
      ∀ i : ↥t, (colimit.ι D j₀).app (op (U i.1)) (tf i) = sf i.1 := by
    suffices ∀ s : Finset ι, ∃ (j₀ : J) (tf : ∀ i : ↥s, (D.obj j₀).obj (op (U i.1))),
        ∀ i : ↥s, (colimit.ι D j₀).app (op (U i.1)) (tf i) = sf i.1 from this t
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨IsFiltered.nonempty.some, fun i ↦ False.elim (Finset.notMem_empty _ i.2),
        fun i ↦ False.elim (Finset.notMem_empty _ i.2)⟩
    | insert a s' _ ih =>
      obtain ⟨j₁, ya, hya⟩ := Types.jointly_surjective_of_isColimit (hcU (U a)) (sf a)
      obtain ⟨j₂, ys, hys⟩ := ih
      refine ⟨IsFiltered.max j₁ j₂, fun i ↦
        if h : i.1 = a then
          (D.map (IsFiltered.leftToMax j₁ j₂)).app (op (U i.1))
            ((D.obj j₁).map (eqToHom (congrArg U h)).op ya)
        else
          (D.map (IsFiltered.rightToMax j₁ j₂)).app (op (U i.1))
            (ys ⟨i.1, Finset.mem_of_mem_insert_of_ne i.2 h⟩), fun ⟨i, hi⟩ ↦ ?_⟩
      by_cases h : i = a
      · subst h
        simp only [↓reduceDIte, eqToHom_refl, op_id]
        rw [(D.obj j₁).map_id, ConcreteCategory.id_apply]
        exact (ConcreteCategory.congr_hom
          (((evU (U i)).mapCocone (colimit.cocone D)).w (IsFiltered.leftToMax j₁ j₂)) ya).trans hya
      · simp only [h, ↓reduceDIte]
        exact (ConcreteCategory.congr_hom
          (((evU (U i)).mapCocone (colimit.cocone D)).w (IsFiltered.rightToMax j₁ j₂)) _).trans
            (hys ⟨i, Finset.mem_of_mem_insert_of_ne hi h⟩)
  obtain ⟨j₀, tf, htf⟩ := hlift
  have hex_pair : ∀ p ∈ t ×ˢ t, ∃ (k : J) (f : j₀ ⟶ k), ∀ (hp : p ∈ t ×ˢ t),
      (D.obj k).map (infLELeft (U p.1) (U p.2)).op
        (((D.map f).app (op (U p.1))) (tf ⟨p.1, (Finset.mem_product.mp hp).1⟩)) =
      (D.obj k).map (infLERight (U p.1) (U p.2)).op
        (((D.map f).app (op (U p.2))) (tf ⟨p.2, (Finset.mem_product.mp hp).2⟩)) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    let W := U p.1 ⊓ U p.2
    have h1 := ConcreteCategory.congr_hom
      ((colimit.ι D j₀).naturality (infLELeft (U p.1) (U p.2)).op) (tf ⟨p.1, hp1⟩)
    have h2 := ConcreteCategory.congr_hom
      ((colimit.ι D j₀).naturality (infLERight (U p.1) (U p.2)).op) (tf ⟨p.2, hp2⟩)
    have heq_colim : ((evU W).mapCocone (colimit.cocone D)).ι.app j₀
        ((D.obj j₀).map (infLELeft (U p.1) (U p.2)).op (tf ⟨p.1, hp1⟩)) =
        ((evU W).mapCocone (colimit.cocone D)).ι.app j₀
        ((D.obj j₀).map (infLERight (U p.1) (U p.2)).op (tf ⟨p.2, hp2⟩)) :=
      h1.trans (((congrArg ((colimit D).map _) (htf ⟨p.1, hp1⟩)).trans (hsf p.1 p.2)).trans
        ((congrArg ((colimit D).map _) (htf ⟨p.2, hp2⟩)).symm.trans h2.symm))
    obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' (hcU W) _ _).mp heq_colim
    exact ⟨k, f, fun _ ↦ (ConcreteCategory.congr_hom
      ((D.map f).naturality (infLELeft (U p.1) (U p.2)).op) (tf ⟨p.1, hp1⟩)).symm.trans
      (hf.trans (ConcreteCategory.congr_hom
        ((D.map f).naturality (infLERight (U p.1) (U p.2)).op) (tf ⟨p.2, hp2⟩)))⟩
  obtain ⟨k, f, hcompat_k⟩ := exists_equalize_finset (t ×ˢ t) j₀
    (fun p l g ↦ ∀ (hp : p ∈ t ×ˢ t),
      (D.obj l).map (infLELeft (U p.1) (U p.2)).op
        (((D.map g).app (op (U p.1))) (tf ⟨p.1, (Finset.mem_product.mp hp).1⟩)) =
      (D.obj l).map (infLERight (U p.1) (U p.2)).op
        (((D.map g).app (op (U p.2))) (tf ⟨p.2, (Finset.mem_product.mp hp).2⟩)))
    (fun p l₁ l₂ g₁ g₂ hg hp ↦ by
      have h1 := ConcreteCategory.congr_hom ((D.map g₂).naturality (infLELeft (U p.1) (U p.2)).op)
        (((D.map g₁).app (op (U p.1))) (tf ⟨p.1, (Finset.mem_product.mp hp).1⟩))
      have h2 := ConcreteCategory.congr_hom ((D.map g₂).naturality (infLERight (U p.1) (U p.2)).op)
        (((D.map g₁).app (op (U p.2))) (tf ⟨p.2, (Finset.mem_product.mp hp).2⟩))
      rw [Functor.map_comp, NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply]
      exact h1.symm.trans ((congrArg ((D.map g₂).app _) (hg hp)).trans h2))
    hex_pair
  let tf_k : ∀ i : ↥t, (D.obj k).obj (op (U i.1)) := fun i ↦ ((D.map f).app (op (U i.1))) (tf i)
  have hcompat_tf_k : IsCompatible (D.obj k) (fun i : ↥t ↦ U i.1) tf_k := fun i j ↦
    hcompat_k (i.1, j.1) (Finset.mem_product.mpr ⟨i.2, j.2⟩) (Finset.mem_product.mpr ⟨i.2, j.2⟩)
  obtain ⟨sk, hsk, -⟩ := TopCat.Sheaf.existsUnique_gluing' (⟨D.obj k, hD k⟩ : X.Sheaf (Type u))
    (fun i : ↥t ↦ U i.1) (iSup U) (fun i ↦ Opens.leSupr U i.1) ht_le tf_k hcompat_tf_k
  let s : (colimit D).obj (op (iSup U)) := (colimit.ι D k).app (op (iSup U)) sk
  have hs_t : ∀ i : ↥t, (colimit D).map (Opens.leSupr U i.1).op s = sf i.1 := fun i ↦
    (ConcreteCategory.congr_hom ((colimit.ι D k).naturality (Opens.leSupr U i.1).op) sk).symm.trans
      ((congrArg ((colimit.ι D k).app (op (U i.1))) (hsk i)).trans
        ((ConcreteCategory.congr_hom
          (((evU (U i.1)).mapCocone (colimit.cocone D)).w f) (tf i)).trans (htf i)))
  have hs_all : ∀ m : ι, (colimit D).map (Opens.leSupr U m).op s = sf m := fun m ↦ by
    have hcov_m : U m ≤ ⨆ i : ↥t, U m ⊓ U i.1 := fun x hx ↦
      let ⟨i, hxi⟩ := Opens.mem_iSup.mp (ht_sup ▸ (Opens.leSupr U m).le hx)
      Opens.mem_iSup.mpr ⟨i, hx, hxi⟩
    refine colimit_sections_eq_of_locally_eq D hD (fun i : ↥t ↦ U m ⊓ U i.1) (U m)
      (fun i ↦ infLELeft (U m) (U i.1)) hcov_m _ _ fun i ↦ ?_
    have hcomp_eq : (infLELeft (U m) (U i.1) ≫ Opens.leSupr U m) =
        (infLERight (U m) (U i.1) ≫ Opens.leSupr U i.1) := Subsingleton.elim _ _
    calc
      (colimit D).map (infLELeft (U m) (U i.1)).op ((colimit D).map (Opens.leSupr U m).op s)
        = (colimit D).map (infLERight (U m) (U i.1)).op
            ((colimit D).map (Opens.leSupr U i.1).op s) := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hcomp_eq,
            op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      _ = (colimit D).map (infLERight (U m) (U i.1)).op (sf i.1) := by rw [hs_t i]
      _ = (colimit D).map (infLELeft (U m) (U i.1)).op (sf m) := (hsf m i.1).symm
  exact ⟨s, hs_all, fun s' hs' ↦ colimit_sections_eq_of_locally_eq D hD U (iSup U)
    (Opens.leSupr U) le_rfl s' s fun m ↦ (hs' m).trans (hs_all m).symm⟩

/-- On a Noetherian topological space, any colimit cocone in presheaves of types over a filtered
diagram of sheaves has a sheaf as its cocone point. -/
theorem isSheaf_of_isColimit_of_noetherianSpace {D : J ⥤ X.Presheaf (Type u)}
    {c : Cocone D} (hc : IsColimit c) (hD : ∀ j : J, (D.obj j).IsSheaf) : c.pt.IsSheaf :=
  isSheaf_of_iso ((colimit.isColimit D).coconePointUniqueUpToIso hc)
    (isSheaf_colimit_of_noetherianSpace D hD)

/-- On a Noetherian topological space, the objectwise filtered colimit of a diagram of presheaves
of abelian groups that satisfy the sheaf condition is again a sheaf. -/
theorem isSheaf_colimit_addCommGrpCat_of_noetherianSpace (D : J ⥤ X.Presheaf AddCommGrpCat.{u})
    (hD : ∀ j : J, (D.obj j).IsSheaf) : (colimit D).IsSheaf := by
  rw [isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat.{u}) (colimit D)]
  let G : ((Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ ((Opens X)ᵒᵖ ⥤ Type u) :=
    (Functor.whiskeringRight (Opens X)ᵒᵖ AddCommGrpCat.{u} (Type u)).obj (forget AddCommGrpCat.{u})
  have hG : PreservesColimitsOfShape J G :=
    preservesColimitsOfShape_of_evaluation G J fun U ↦ by
      change PreservesColimitsOfShape J
        ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj U ⋙ forget AddCommGrpCat.{u})
      exact Limits.comp_preservesColimitsOfShape _ _
  exact isSheaf_of_iso (preservesColimitIso G D).symm
    (isSheaf_colimit_of_noetherianSpace (D ⋙ G) fun j ↦
      (isSheaf_iff_isSheaf_comp' (forget AddCommGrpCat.{u}) (D.obj j)).mp (hD j))

/-- On a Noetherian topological space, any colimit cocone in abelian presheaves over a filtered
diagram of sheaves has a sheaf as its cocone point. -/
theorem isSheaf_of_isColimit_addCommGrpCat_of_noetherianSpace
    {D : J ⥤ X.Presheaf AddCommGrpCat.{u}} {c : Cocone D} (hc : IsColimit c)
    (hD : ∀ j : J, (D.obj j).IsSheaf) : c.pt.IsSheaf :=
  isSheaf_of_iso ((colimit.isColimit D).coconePointUniqueUpToIso hc)
    (isSheaf_colimit_addCommGrpCat_of_noetherianSpace D hD)

end FilteredTypeSheaf

end PaperLib.TopCat.Presheaf

namespace PaperLib.CategoryTheory.Sheaf

section FilteredColimitPreservation

open _root_.CategoryTheory.Sheaf

variable {X : TopCat.{u}} [NoetherianSpace X] {J : Type u} [SmallCategory J] [IsFiltered J]

/-- On a Noetherian topological space, the forgetful functor from abelian sheaves to presheaves
preserves filtered colimits. -/
noncomputable scoped instance preservesColimitsOfShape_sheafToPresheaf_of_noetherianSpace :
    PreservesColimitsOfShape J
      (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) where
  preservesColimit {D} := by
    have : CreatesColimit D (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
      createsColimitOfIsSheaf D fun c hc ↦
        PaperLib.TopCat.Presheaf.isSheaf_of_isColimit_addCommGrpCat_of_noetherianSpace hc
          fun j ↦ (D.obj j).property
    infer_instance

/-- On a Noetherian topological space, evaluating sections of abelian sheaves over any open set
`U` preserves filtered colimits. -/
noncomputable scoped instance preservesColimitsOfShape_sections_of_noetherianSpace (U : Opens X) :
    PreservesColimitsOfShape J
      (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
        (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)) :=
  Limits.comp_preservesColimitsOfShape _ _

end FilteredColimitPreservation

end PaperLib.CategoryTheory.Sheaf

namespace PaperLib.TopCat.Sheaf

section FlasqueColimit

open scoped PaperLib.CategoryTheory.Sheaf

variable {X : TopCat.{u}} [NoetherianSpace X] {J : Type u} [SmallCategory J] [IsFiltered J]

/-- On a Noetherian topological space, a filtered colimit of flasque abelian sheaves is flasque. -/
theorem isFlasque_colimit_of_noetherianSpace
    (D : J ⥤ _root_.CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hD : ∀ j : J, _root_.TopCat.Presheaf.IsFlasque (D.obj j).obj) :
    _root_.TopCat.Presheaf.IsFlasque (colimit D).obj where
  epi {U V} i := by
    let secU := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U.unop)
    let secV := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op V.unop)
    let ρ : D ⋙ secU ⟶ D ⋙ secV :=
      Functor.whiskerLeft D
        (Functor.whiskerLeft (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
          ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).map i))
    have : Epi ρ := @NatTrans.epi_of_epi_app _ _ _ _ _ _ ρ fun j ↦ (hD j).epi i
    have : Epi ((colim (J := J) (C := AddCommGrpCat.{u})).map ρ) :=
      (colim (J := J) (C := AddCommGrpCat.{u})).map_epi ρ
    have hcomm : (preservesColimitIso secU D).inv ≫ (colimit D).obj.map i =
        (colim (J := J) (C := AddCommGrpCat.{u})).map ρ ≫
          (preservesColimitIso secV D).inv := by
      apply colimit.hom_ext
      intro j
      change colimit.ι (D ⋙ secU) j ≫ (preservesColimitIso secU D).inv ≫
          (colimit D).obj.map i =
        colimit.ι (D ⋙ secU) j ≫ colimMap ρ ≫ (preservesColimitIso secV D).inv
      rw [ι_preservesColimitIso_inv_assoc, ι_colimMap_assoc, ι_preservesColimitIso_inv]
      exact ((colimit.ι D j).hom.naturality i).symm
    have hepi_rhs : Epi ((colim (J := J) (C := AddCommGrpCat.{u})).map ρ ≫
        (preservesColimitIso secV D).inv) := epi_comp _ _
    rw [← hcomm] at hepi_rhs
    exact epi_of_epi (preservesColimitIso secU D).inv ((colimit D).obj.map i)

/-- On a Noetherian topological space, the cocone point of any filtered colimit cocone of flasque
abelian sheaves is flasque. -/
theorem isFlasque_of_isColimit_of_noetherianSpace
    {D : J ⥤ _root_.CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {c : Cocone D} (hc : IsColimit c)
    (hD : ∀ j : J, _root_.TopCat.Presheaf.IsFlasque (D.obj j).obj) :
    _root_.TopCat.Presheaf.IsFlasque c.pt.obj :=
  have := isFlasque_colimit_of_noetherianSpace D hD
  _root_.TopCat.Presheaf.IsFlasque.of_iso (F := (colimit D).obj)
    ((sheafToPresheaf _ _).mapIso ((colimit.isColimit D).coconePointUniqueUpToIso hc))

end FlasqueColimit

end PaperLib.TopCat.Sheaf

/-! ### Godement Resolutions and Grothendieck–Hartshorne Cohomology Commutation -/

namespace PaperLib.CategoryTheory.Sheaf

section GrothendieckHartshorne

open _root_.CategoryTheory.Sheaf

private theorem quasiIso_colim_map {C : Type*} [Category.{u} C] [Abelian C]
    {J : Type u} [SmallCategory J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
    {K L : J ⥤ CochainComplex C ℕ} (α : K ⟶ L) [∀ j, QuasiIso (α.app j)] :
    QuasiIso ((colim (J := J) (C := CochainComplex C ℕ)).map α) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let HF := HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) n
  have h1 : ∀ j, IsIso ((Functor.whiskerRight α HF).app j) := fun j ↦ by
    change IsIso (HomologicalComplex.homologyMap (α.app j) n); infer_instance
  have hiso_w : IsIso (Functor.whiskerRight α HF) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ h1
  have := TauCeti.homologicalComplexHomologyFunctor_preservesColimitsOfShape
    (C := C) (J := J) (ComplexShape.up ℕ) n
  have hnat : (colim (J := J) (C := C)).map (Functor.whiskerRight α HF) ≫
      (preservesColimitIso HF L).inv =
      (preservesColimitIso HF K).inv ≫
        HF.map ((colim (J := J) (C := CochainComplex C ℕ)).map α) := by
    apply colimit.hom_ext
    intro j
    change colimit.ι (K ⋙ HF) j ≫ colimMap (Functor.whiskerRight α HF) ≫
        (preservesColimitIso HF L).inv = _
    rw [ι_colimMap_assoc, Functor.whiskerRight_app, ι_preservesColimitIso_inv,
      ι_preservesColimitIso_inv_assoc, ← HF.map_comp, ← HF.map_comp]
    exact congrArg HF.map (ι_colimMap α j).symm
  have hiso_lhs : IsIso ((colim (J := J) (C := C)).map (Functor.whiskerRight α HF) ≫
      (preservesColimitIso HF L).inv) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _
      ((colim (J := J) (C := C)).map_isIso (Functor.whiskerRight α HF))
      (preservesColimitIso HF L).isIso_inv
  rw [hnat] at hiso_lhs
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (preservesColimitIso HF K).isIso_inv hiso_lhs

private lemma exact_resolution_app_d {C : Type*} [Category.{u} C] [Abelian C]
    {G : C ⥤ C} (η : 𝟭 C ⟶ G) [∀ F, Mono (η.app F)] (F : C) :
    (ShortComplex.mk (η.app F) ((η.resolution.obj F).d 0 1)
      (η.app_comp_resolution_obj_d_zero_one F)).Exact := by
  have hq := CochainComplex.exact_f_zero_of_quasiIsoAt (η.toResolution.app F)
  let e : ShortComplex.mk ((η.toResolution.app F).f 0) ((η.resolution.obj F).d 0 1)
      (HomologicalComplex.single_f_d (η.toResolution.app F) 1) ⟶
      ShortComplex.mk (η.app F) ((η.resolution.obj F).d 0 1)
        (η.app_comp_resolution_obj_d_zero_one F) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := 𝟙 _
      comm₁₂ := (Category.id_comp _).trans
        ((η.toResolution_app_f_zero F).symm.trans (Category.comp_id _).symm) }
  have : Epi e.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso e.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono e.τ₃ := inferInstanceAs (Mono (𝟙 _))
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono e).mp hq

private noncomputable def resolutionHomologyNatIso (X : TopCat.{u})
    {G : X.Sheaf AddCommGrpCat.{u} ⥤ X.Sheaf AddCommGrpCat.{u}}
    (η : 𝟭 (X.Sheaf AddCommGrpCat.{u}) ⟶ G) [∀ F, Mono (η.app F)]
    (hH' : ∀ (F : X.Sheaf AddCommGrpCat.{u}) (V : Opens X) (j k : ℕ),
      Subsingleton (((η.resolution.obj F).X j).H' (k + 1) V))
    (n : ℕ) :
    η.resolution ⋙
      (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).mapHomologicalComplex
        (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n ≅
      cohomologyPresheafFunctor (Opens.grothendieckTopology X) n :=
  NatIso.ofComponents
    (fun F ↦ H'.homologyIsoCohomologyPresheaf (J := Opens.grothendieckTopology X)
      (F := F) (K := η.resolution.obj F) (η.app F)
      (η.app_comp_resolution_obj_d_zero_one F) (exact_resolution_app_d η F)
      (η.resolution_obj_exactAt_succ F) (hH' F) n)
    (fun {F F'} φ ↦ H'.homologyMap_comp_homologyIsoCohomologyPresheaf_hom
      (J := Opens.grothendieckTopology X)
      (F := F) (K := η.resolution.obj F) (η.app F)
      (η.app_comp_resolution_obj_d_zero_one F) (exact_resolution_app_d η F)
      (η.resolution_obj_exactAt_succ F) (hH' F) n
      (F' := F') (K' := η.resolution.obj F') (η.app F')
      (η.app_comp_resolution_obj_d_zero_one F') (exact_resolution_app_d η F')
      (η.resolution_obj_exactAt_succ F') (hH' F')
      (φ := φ) (ψ := η.resolution.map φ)
      (by
        have hn := (η.naturality φ).symm
        dsimp only [Functor.id_map] at hn
        exact (congrArg (η.app F ≫ ·) (NatTrans.resolution_map_f η φ 0)).trans hn))

private lemma subsingleton_toGodement_resolution_H' {X : TopCat.{u}}
    (F : X.Sheaf AddCommGrpCat.{u}) (V : Opens X) (j k : ℕ) :
    Subsingleton ((((TauCeti.Topology.toGodement AddCommGrpCat.{u} X).resolution.obj F).X j).H'
      (k + 1) V) := by
  have : _root_.TopCat.Presheaf.IsFlasque
      ((((TauCeti.Topology.toGodement AddCommGrpCat.{u} X).resolution.obj F).X j).obj) :=
    TauCeti.Topology.isFlasque_godementResolution_obj_X AddCommGrpCat.{u} X F j
  infer_instance

variable {X : TopCat.{u}} {J : Type u} [SmallCategory J]

/-- **Grothendieck–Hartshorne Theorem (local section form).** On a Noetherian topological space
`X`, for every degree `n : ℕ` and open subset `U : Opens X`, the sheaf cohomology functor
`F ↦ Hⁿ(U, F)` preserves filtered colimits. -/
noncomputable scoped instance
    preservesColimitsOfShape_cohomologyPresheafEvaluation_of_noetherianSpace
    [NoetherianSpace X] [IsFiltered J] (n : ℕ) (U : Opens X) :
    PreservesColimitsOfShape J
      (cohomologyPresheafFunctor (Opens.grothendieckTopology X) n ⋙
        (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)) where
  preservesColimit {D} := by
    let Sh := X.Sheaf AddCommGrpCat.{u}
    let η := TauCeti.Topology.toGodement AddCommGrpCat.{u} X
    let K : J ⥤ CochainComplex Sh ℕ := D ⋙ η.resolution
    let α : D ⋙ CochainComplex.single₀ Sh ⟶ K := Functor.whiskerLeft D η.toResolution
    have : ∀ j : J, QuasiIso (α.app j) := fun _ ↦ inferInstanceAs (QuasiIso (η.toResolution.app _))
    have : QuasiIso ((colim (J := J) (C := CochainComplex Sh ℕ)).map α) := quasiIso_colim_map α
    let pIso := preservesColimitIso (CochainComplex.single₀ Sh) D
    let aug : (CochainComplex.single₀ Sh).obj (colimit D) ⟶ colimit K :=
      pIso.hom ≫ (colim (J := J) (C := CochainComplex Sh ℕ)).map α
    have : QuasiIso aug := inferInstance
    let ι₀ : colimit D ⟶ (colimit K).X 0 := aug.f 0
    have : Mono ι₀ := CochainComplex.mono_f_zero_of_quasiIsoAt aug
    have hι₀ : ι₀ ≫ (colimit K).d 0 1 = 0 := HomologicalComplex.single_f_d aug 1
    have hex₀ : (ShortComplex.mk ι₀ ((colimit K).d 0 1) hι₀).Exact :=
      CochainComplex.exact_f_zero_of_quasiIsoAt aug
    have hex_succ : ∀ m : ℕ, (colimit K).ExactAt (m + 1) :=
      fun m ↦ CochainComplex.exactAt_succ_of_quasiIsoAt aug m
    have hflasque : ∀ m : ℕ, _root_.TopCat.Presheaf.IsFlasque ((colimit K).X m).obj := fun m ↦ by
      let evm := HomologicalComplex.eval Sh (ComplexShape.up ℕ) m
      have : _root_.TopCat.Presheaf.IsFlasque (colimit (K ⋙ evm)).obj :=
        PaperLib.TopCat.Sheaf.isFlasque_colimit_of_noetherianSpace (K ⋙ evm) fun j ↦
          TauCeti.Topology.isFlasque_godementResolution_obj_X AddCommGrpCat.{u} X (D.obj j) m
      exact _root_.TopCat.Presheaf.IsFlasque.of_iso (F := (colimit (K ⋙ evm)).obj)
        ((sheafToPresheaf _ _).mapIso (preservesColimitIso evm K).symm)
    have hKV : ∀ V m k, Subsingleton (((colimit K).X m).H' (k + 1) V) := fun V m k ↦ by
      have := hflasque m; infer_instance
    let HcolimIso := H'.homologyIsoCohomologyPresheaf (J := Opens.grothendieckTopology X)
      (F := colimit D) (K := colimit K) ι₀ hι₀ hex₀ hex_succ hKV n
    let evU := (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)
    let secF := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}
    let G₁ := (secF ⋙ evU).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n
    have : PreservesColimitsOfShape J G₁ := by
      have := TauCeti.homologicalComplexHomologyFunctor_preservesColimitsOfShape
        (C := AddCommGrpCat.{u}) (J := J) (ComplexShape.up ℕ) n
      exact Limits.comp_preservesColimitsOfShape _ _
    let cohU := cohomologyPresheafFunctor (Opens.grothendieckTopology X) n ⋙ evU
    let cIso : G₁ ≅ (secF.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n) ⋙ evU :=
      Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso (Iso.refl (secF ⋙ evU)) (ComplexShape.up ℕ)).symm
        (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n) ≪≫
      Functor.isoWhiskerLeft (secF.mapHomologicalComplex (ComplexShape.up ℕ))
        (evU.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℕ) n)
    let gIso := resolutionHomologyNatIso X η subsingleton_toGodement_resolution_H' n
    let natIso : η.resolution ⋙ G₁ ≅ cohU :=
      Functor.isoWhiskerLeft η.resolution cIso ≪≫ Functor.isoWhiskerRight gIso evU
    let HcolimHomU : ((secF.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n) ⋙ evU).obj (colimit K) ⟶
        cohU.obj (colimit D) :=
      HcolimIso.hom.app (op U)
    let ptIso : G₁.obj (colimit K) ≅ cohU.obj (colimit D) :=
      cIso.app (colimit K) ≪≫ evU.mapIso HcolimIso
    have hc_pre : IsColimit
        ((Cocone.precompose (Functor.whiskerLeft D natIso.inv)).obj
          (G₁.mapCocone (colimit.cocone K))) :=
      (IsColimit.precomposeInvEquiv (Functor.isoWhiskerLeft D natIso) _).symm
        (isColimitOfPreserves G₁ (colimit.isColimit K))
    refine preservesColimit_of_preserves_colimit_cocone (colimit.isColimit D)
      (IsColimit.ofIsoColimit hc_pre (Cocone.ext ptIso fun j ↦ ?_))
    have hψ : (η.app (D.obj j)) ≫ (colimit.ι K j).f 0 = (colimit.ι D j) ≫ ι₀ := by
      have h1 : colimit.ι (D ⋙ CochainComplex.single₀ Sh) j ≫ colimMap α =
          α.app j ≫ colimit.ι K j := ι_colimMap α j
      have h2 : (CochainComplex.single₀ Sh).map (colimit.ι D j) ≫ pIso.hom =
          colimit.ι (D ⋙ CochainComplex.single₀ Sh) j := by
        rw [← Iso.eq_comp_inv]
        exact (ι_preservesColimitIso_inv (CochainComplex.single₀ Sh) D j).symm
      have haug_j : α.app j ≫ colimit.ι K j =
          (CochainComplex.single₀ Sh).map (colimit.ι D j) ≫ aug := by
        dsimp [aug]; rw [← Category.assoc]
        exact h1.symm.trans (congrArg (· ≫ colimMap α) h2.symm)
      have hf0 := congrArg (fun g ↦ HomologicalComplex.Hom.f g 0) haug_j
      dsimp only [HomologicalComplex.comp_f, Functor.whiskerLeft_app,
        CochainComplex.single₀_map_f_zero, α, K, ι₀] at hf0
      rwa [η.toResolution_app_f_zero] at hf0
    have hpresU := congrArg (fun τ ↦ τ.app (op U))
      (H'.homologyMap_comp_homologyIsoCohomologyPresheaf_hom
        (J := Opens.grothendieckTopology X)
        (F := D.obj j) (K := K.obj j)
        (η.app (D.obj j)) (η.app_comp_resolution_obj_d_zero_one (D.obj j))
        (exact_resolution_app_d η (D.obj j)) (η.resolution_obj_exactAt_succ (D.obj j))
        (subsingleton_toGodement_resolution_H' (D.obj j)) n
        (F' := colimit D) (K' := colimit K) ι₀ hι₀ hex₀ hex_succ hKV hψ)
    let inv_j : cohU.obj (D.obj j) ⟶
        ((secF.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n) ⋙ evU).obj (K.obj j) :=
      (gIso.inv.app (D.obj j)).app (op U)
    let hom_j : ((secF.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n) ⋙ evU).obj (K.obj j) ⟶
        cohU.obj (D.obj j) :=
      (gIso.hom.app (D.obj j)).app (op U)
    have hpt : ptIso.hom = cIso.hom.app (colimit K) ≫ HcolimHomU := rfl
    have hnat_inv : natIso.inv.app (D.obj j) = inv_j ≫ cIso.inv.app (K.obj j) := rfl
    change (natIso.inv.app (D.obj j)) ≫ G₁.map (colimit.ι K j) ≫ ptIso.hom =
      cohU.map (colimit.ι D j)
    rw [hpt, hnat_inv, Category.assoc inv_j, ← Category.assoc (G₁.map (colimit.ι K j)),
      cIso.hom.naturality (colimit.ι K j)]
    have hcancel : cIso.inv.app (K.obj j) ≫
        (cIso.hom.app (K.obj j) ≫
          ((secF.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
            HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n) ⋙ evU).map
              (colimit.ι K j)) =
        ((secF.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
          HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n) ⋙ evU).map
            (colimit.ι K j) := by
      rw [← Category.assoc, cIso.inv_hom_id_app, Category.id_comp]
    rw [← Category.assoc (cIso.inv.app (K.obj j)), hcancel]
    have hmid : ((secF.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
            HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n) ⋙ evU).map
          (colimit.ι K j) ≫ HcolimHomU =
        hom_j ≫ cohU.map (colimit.ι D j) := hpresU
    rw [hmid, ← Category.assoc]
    have hinv_hom : inv_j ≫ hom_j = 𝟙 (cohU.obj (D.obj j)) := by
      dsimp only [inv_j, hom_j]
      rw [← NatTrans.comp_app, gIso.inv_hom_id_app]
      rfl
    rw [hinv_hom]; exact Category.id_comp _

/-- **Grothendieck–Hartshorne Theorem (global form).** On a Noetherian topological space `X`, for
every degree `n : ℕ`, the global sheaf cohomology functor
`functorH (Opens.grothendieckTopology X) n` preserves filtered colimits. -/
noncomputable scoped instance preservesColimitsOfShape_functorH_of_noetherianSpace
    [NoetherianSpace X] [IsFiltered J] (n : ℕ) :
    PreservesColimitsOfShape J (functorH (Opens.grothendieckTopology X) n) :=
  preservesColimitsOfShape_of_natIso
    (cohomologyPresheafEvaluationIsoFunctorH (Opens.grothendieckTopology X) n isTerminalTop)

/-- Canonical isomorphism `colim_j Hⁿ(U, D_j) ≅ Hⁿ(U, colim_j D_j)` for a filtered diagram `D` of
abelian sheaves on a Noetherian topological space `X`. -/
@[expose] noncomputable def colimitCohomologyPresheafIso [NoetherianSpace X] [IsFiltered J]
    (D : J ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ) (U : Opens X) :
    colimit (D ⋙ cohomologyPresheafFunctor (Opens.grothendieckTopology X) n ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)) ≅
      (colimit D).H' n U :=
  (preservesColimitIso
    (cohomologyPresheafFunctor (Opens.grothendieckTopology X) n ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)) D).symm

lemma colimitCohomologyPresheafIso_def [NoetherianSpace X] [IsFiltered J]
    (D : J ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ) (U : Opens X) :
    colimitCohomologyPresheafIso D n U =
      (preservesColimitIso
        (cohomologyPresheafFunctor (Opens.grothendieckTopology X) n ⋙
          (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)) D).symm :=
  rfl

@[reassoc (attr := simp)]
lemma ι_colimitCohomologyPresheafIso_hom [NoetherianSpace X] [IsFiltered J]
    (D : J ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ) (U : Opens X)
    (j : J) :
    colimit.ι (D ⋙ cohomologyPresheafFunctor (Opens.grothendieckTopology X) n ⋙
        (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)) j ≫
      (colimitCohomologyPresheafIso D n U).hom =
      ((cohomologyPresheafFunctor (Opens.grothendieckTopology X) n).map (colimit.ι D j)).app
        (op U) := by
  dsimp [colimitCohomologyPresheafIso]
  exact ι_preservesColimitIso_inv _ D j

/-- Canonical isomorphism `colim_j Hⁿ(X, D_j) ≅ Hⁿ(X, colim_j D_j)` in `AddCommGrpCat` for a
filtered diagram `D` of abelian sheaves on a Noetherian topological space `X`. -/
@[expose] noncomputable def colimitHIso [NoetherianSpace X] [IsFiltered J]
    (D : J ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    colimit (D ⋙ functorH (Opens.grothendieckTopology X) n) ≅
      AddCommGrpCat.of (H (colimit D) n) :=
  (preservesColimitIso (functorH (Opens.grothendieckTopology X) n) D).symm

lemma colimitHIso_def [NoetherianSpace X] [IsFiltered J]
    (D : J ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    colimitHIso D n =
      (preservesColimitIso (functorH (Opens.grothendieckTopology X) n) D).symm :=
  rfl

@[reassoc (attr := simp)]
lemma ι_colimitHIso_hom [NoetherianSpace X] [IsFiltered J]
    (D : J ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ) (j : J) :
    colimit.ι (D ⋙ functorH (Opens.grothendieckTopology X) n) j ≫ (colimitHIso D n).hom =
      (functorH (Opens.grothendieckTopology X) n).map (colimit.ι D j) := by
  dsimp [colimitHIso]
  exact ι_preservesColimitIso_inv _ D j

/-- On a Noetherian topological space, if every sheaf in a filtered diagram has vanishing
cohomology `Hⁿ(U, D_j)` over `U`, then any colimit cocone `c` of `D` has vanishing `Hⁿ(U, c.pt)`. -/
theorem subsingleton_H'_of_isColimit_of_forall [NoetherianSpace X] [IsFiltered J]
    {D : J ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {c : Cocone D} (hc : IsColimit c) (n : ℕ) (U : Opens X)
    (hD : ∀ j : J, Subsingleton ((D.obj j).H' n U)) :
    Subsingleton (c.pt.H' n U) := by
  let cohU := cohomologyPresheafFunctor (Opens.grothendieckTopology X) n ⋙
    (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op U)
  have hc_coh : IsColimit (cohU.mapCocone c) := isColimitOfPreserves cohU hc
  rw [← AddCommGrpCat.isZero_iff_subsingleton, IsZero.iff_id_eq_zero]
  exact hc_coh.hom_ext fun j ↦ ((AddCommGrpCat.isZero_iff_subsingleton).mpr (hD j)).eq_of_src _ _

/-- On a Noetherian topological space, if every sheaf in a filtered diagram has vanishing global
cohomology `Hⁿ(X, D_j)`, then any colimit cocone `c` of `D` has vanishing `Hⁿ(X, c.pt)`. -/
theorem subsingleton_H_of_isColimit_of_forall [NoetherianSpace X] [IsFiltered J]
    {D : J ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    {c : Cocone D} (hc : IsColimit c) (n : ℕ)
    (hD : ∀ j : J, Subsingleton (H (D.obj j) n)) :
    Subsingleton (H c.pt n) := by
  have hc_H : IsColimit ((functorH (Opens.grothendieckTopology X) n).mapCocone c) :=
    isColimitOfPreserves (functorH (Opens.grothendieckTopology X) n) hc
  change Subsingleton ((functorH (Opens.grothendieckTopology X) n).obj c.pt)
  rw [← AddCommGrpCat.isZero_iff_subsingleton, IsZero.iff_id_eq_zero]
  exact hc_H.hom_ext fun j ↦ ((AddCommGrpCat.isZero_iff_subsingleton).mpr (hD j)).eq_of_src _ _

end GrothendieckHartshorne

end PaperLib.CategoryTheory.Sheaf

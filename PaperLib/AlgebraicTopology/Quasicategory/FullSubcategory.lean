module

public import PaperLib.CategoryTheory.InfinityCategory.EssentialImage
public import TauCeti.AlgebraicTopology.Quasicategory.Limit

import PaperLib.CategoryTheory.InfinityCategory.TerminalPermanence
import TauCeti.AlgebraicTopology.SimplicialSet.Fiber

/-!
# Reflection, Creation, and Preservation of Limits and Colimits in Full Subcategories

For a simplicial set `C`, a vertex predicate `P : C _⦋0⦌ → Prop`, and the inclusion
`ι : (C.fullEnhancedSubcategory P : SSet) ⟶ C` of the full enhanced subcategory `D` spanned by `P`,
this module proves:
1. Reflection of terminal and initial vertices along `ι`.
2. Canonical isomorphisms identifying `slice p` with the full enhanced subcategory of
   `slice (p ≫ ι)` on cones with cone point in `P`, and `coslice p` with the full enhanced
   subcategory of `coslice (p ≫ ι)` on cocones with cone point in `P`, together with unconditional
   reflection of limit cones and colimit cocones along `ι`.
3. Creation of limit cones and colimit cocones whose ambient cone point lies in `P`, automatic
   membership in `P` of all limit/colimit cone points when `P` is replete and one such cone point
   lies in `P`, and preservation-and-reflection (`iff`) of limits and colimits in quasicategories,
   complemented by a `[Nontrivial]` sharpness witness on `Δ[1]`.

## Main declarations

- `SSet.IsTerminalVertex.fullEnhancedSubcategory`, `SSet.IsInitialVertex.fullEnhancedSubcategory`:
  reflection of terminal and initial vertices in full enhanced subcategories.
- `SSet.slice.fullEnhancedSubcategoryIso`,
  `SSet.slice.isLimit_of_isLimit_map_fullEnhancedSubcategory_ι`,
  `SSet.slice.conePoint_mem_of_isLimit_of_isReplete`,
  `SSet.slice.exists_isLimit_of_isLimit_comp_fullEnhancedSubcategory_ι`,
  `SSet.slice.isLimit_iff_isLimit_map_fullEnhancedSubcategory_ι`: slice identification and
  reflection, creation, and preservation of limits in full enhanced subcategories.
- `SSet.coslice.fullEnhancedSubcategoryIso`,
  `SSet.coslice.isColimit_of_isColimit_map_fullEnhancedSubcategory_ι`,
  `SSet.coslice.conePoint_mem_of_isColimit_of_isReplete`,
  `SSet.coslice.exists_isColimit_of_isColimit_comp_fullEnhancedSubcategory_ι`,
  `SSet.coslice.isColimit_iff_isColimit_map_fullEnhancedSubcategory_ι`: coslice identification and
  reflection, creation, and preservation of colimits in full enhanced subcategories.
- `SSet.fullSubcategory_replete_outside_limit_witness`: `[Nontrivial]` sharpness witness on `Δ[1]`.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe u

namespace SSet

private lemma surjective_boundary_ι_app_zero (n : ℕ) :
    Function.Surjective ((boundary.{u} (n + 1)).ι.app (op ⦋0⦌)) := fun y ↦
  ⟨boundary.vertex n (stdSimplex.obj₀Equiv y), by
    change (boundary.vertex.{u} n (stdSimplex.obj₀Equiv y)).val = y
    rw [boundary.vertex_val, Equiv.symm_apply_apply]⟩

/-- Full enhanced subcategories reflect terminal vertices: if `x.1` is terminal in `C`, then `x` is
terminal in `C.fullEnhancedSubcategory P`. -/
theorem IsTerminalVertex.fullEnhancedSubcategory {C : SSet.{u}} {P : C _⦋0⦌ → Prop}
    {x : (C.fullEnhancedSubcategory P : SSet.{u}) _⦋0⦌} (hx : C.IsTerminalVertex x.1) :
    (C.fullEnhancedSubcategory P : SSet.{u}).IsTerminalVertex x := by
  rw [isTerminalVertex_iff] at hx ⊢; intro n σ₀ hlast
  obtain ⟨σ, hσ⟩ := hx (σ₀ ≫ (C.fullEnhancedSubcategory P).ι) (by
    rw [← Category.assoc, yonedaEquiv_comp, ← NatTrans.naturality_apply, hlast]; rfl)
  have := hasLiftingProperty_fullEnhancedSubcategory_ι P ∂Δ[n + 1].ι
    (surjective_boundary_ι_app_zero n)
  let sq : CommSq σ₀ ∂Δ[n + 1].ι (C.fullEnhancedSubcategory P).ι σ := ⟨hσ⟩
  exact ⟨sq.lift, sq.fac_left.symm⟩

/-- Full enhanced subcategories reflect initial vertices: if `x.1` is initial in `C`, then `x` is
initial in `C.fullEnhancedSubcategory P`. -/
theorem IsInitialVertex.fullEnhancedSubcategory {C : SSet.{u}} {P : C _⦋0⦌ → Prop}
    {x : (C.fullEnhancedSubcategory P : SSet.{u}) _⦋0⦌} (hx : C.IsInitialVertex x.1) :
    (C.fullEnhancedSubcategory P : SSet.{u}).IsInitialVertex x := by
  rw [isInitialVertex_iff] at hx ⊢; intro n σ₀ hfirst
  obtain ⟨σ, hσ⟩ := hx (σ₀ ≫ (C.fullEnhancedSubcategory P).ι) (congrArg Subtype.val hfirst)
  have := hasLiftingProperty_fullEnhancedSubcategory_ι P ∂Δ[n + 1].ι
    (surjective_boundary_ι_app_zero n)
  let sq : CommSq σ₀ ∂Δ[n + 1].ι (C.fullEnhancedSubcategory P).ι σ := ⟨hσ⟩
  exact ⟨sq.lift, sq.fac_left.symm⟩

private lemma join_obj_zero_cases {K L : SSet.{u}} (v : (join K L) _⦋0⦌) :
    (∃ k : K _⦋0⦌, (join.inl K L).app (op ⦋0⦌) k = v) ∨
      (∃ l : L _⦋0⦌, (join.inr K L).app (op ⦋0⦌) l = v) := by
  by_cases hv : yonedaEquiv (join.objEquiv v).p 0 = 0
  · left
    have hmem : v ∈ (joinFiber (join.univ K L).p 0).obj (op ⦋0⦌) := by
      rw [join.univ_p, join.mem_joinFiber_π_iff, mem_joinFiber_iff]
      intro t; fin_cases t; simpa [stdSimplex.hom_app_apply] using hv
    exact ⟨(join.univ K L).left.app (op ⦋0⦌) ⟨v, hmem⟩,
      ConcreteCategory.congr_hom (NatTrans.congr_app (join.univ_left_comp_inl K L) _) ⟨v, hmem⟩⟩
  · right
    have hmem : v ∈ (joinFiber (join.univ K L).p 1).obj (op ⦋0⦌) := by
      rw [join.univ_p, join.mem_joinFiber_π_iff, joinFiber_one_eq_top hv]; trivial
    exact ⟨(join.univ K L).right.app (op ⦋0⦌) ⟨v, hmem⟩,
      ConcreteCategory.congr_hom (NatTrans.congr_app (join.univ_right_comp_inr K L) _) ⟨v, hmem⟩⟩

namespace slice

private lemma range_map_fullEnhancedSubcategory_le {K C : SSet.{u}} (P : C _⦋0⦌ → Prop)
    (p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})) :
    Subcomplex.range (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)) ≤
      (slice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
        (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c)) := by
  rw [range_le_fullEnhancedSubcategory_iff]; intro c
  have hπ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (map_π (p := p) (𝟙 K) (C.fullEnhancedSubcategory P).ι
      (Category.id_comp _)) (op ⦋0⦌)) c
  dsimp at hπ; rw [hπ]
  exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 ((π p).app (op ⦋0⦌) c).2

private lemma range_homEquiv_fullEnhancedSubcategory_le {K C : SSet.{u}} (P : C _⦋0⦌ → Prop)
    (p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})) :
    Subcomplex.range (homEquiv
      ((slice (p ≫ (C.fullEnhancedSubcategory P).ι) |>.fullEnhancedSubcategory
        (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c))).ι)).1 ≤
      C.fullEnhancedSubcategory P := by
  let ι := (C.fullEnhancedSubcategory P).ι
  let S := (slice (p ≫ ι)).fullEnhancedSubcategory (fun c ↦ P ((π (p ≫ ι)).app (op ⦋0⦌) c))
  rw [range_le_fullEnhancedSubcategory_iff]; intro v
  rcases join_obj_zero_cases v with ⟨s, rfl⟩ | ⟨k, rfl⟩
  · have hv := ConcreteCategory.congr_hom (NatTrans.congr_app (comp_π S.ι).symm _) s
    dsimp at hv; rw [hv]; exact (mem_fullEnhancedSubcategory_obj_zero_iff _ s.1).1 s.2
  · have hv := ConcreteCategory.congr_hom (NatTrans.congr_app (homEquiv S.ι).2 _) k
    dsimp at hv; rw [hv]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (p.app (op ⦋0⦌) k).2

private noncomputable def fullEnhancedSubcategoryInv {K C : SSet.{u}} (P : C _⦋0⦌ → Prop)
    (p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})) :
    ((slice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
      (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c)) : SSet.{u}) ⟶
      slice p :=
  homEquiv.symm ⟨Subcomplex.lift _ (range_homEquiv_fullEnhancedSubcategory_le P p), by
    rw [← cancel_mono (C.fullEnhancedSubcategory P).ι, Category.assoc, Subcomplex.lift_ι,
      (homEquiv _).2]⟩

/-- Canonical isomorphism identifying `D_{/p}` (for `D = C.fullEnhancedSubcategory P`) with the full
enhanced subcategory of `C_{/p ≫ ι}` spanned by cones whose cone point lies in `P`. -/
noncomputable def fullEnhancedSubcategoryIso {K C : SSet.{u}} (P : C _⦋0⦌ → Prop)
    (p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})) :
    slice p ≅
      ((slice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
        (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c)) : SSet.{u}) where
  hom := Subcomplex.lift (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _))
    (range_map_fullEnhancedSubcategory_le P p)
  inv := fullEnhancedSubcategoryInv P p
  hom_inv_id := hom_ext (by
    dsimp [fullEnhancedSubcategoryInv]
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply, ← cancel_mono (C.fullEnhancedSubcategory P).ι,
      Category.assoc, Subcomplex.lift_ι, ← homEquiv_comp_coe, Subcomplex.lift_ι,
      homEquiv_map_coe, join.map_id, Category.id_comp])
  inv_hom_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    refine hom_ext ?_; dsimp [fullEnhancedSubcategoryInv]
    rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp,
      Subcomplex.lift_ι]

/-- Compatibility of `(slice.fullEnhancedSubcategoryIso P p).hom` with the subcomplex inclusion. -/
@[reassoc (attr := simp)]
lemma fullEnhancedSubcategoryIso_hom_ι {K C : SSet.{u}} (P : C _⦋0⦌ → Prop)
    (p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})) :
    (fullEnhancedSubcategoryIso P p).hom ≫ Subcomplex.ι _ =
      map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _) :=
  Subcomplex.lift_ι (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _))
    (range_map_fullEnhancedSubcategory_le P p)

/-- Unfolding characterization of `(slice.fullEnhancedSubcategoryIso P p).hom` on cones. -/
lemma fullEnhancedSubcategoryIso_hom_def {K C : SSet.{u}} (P : C _⦋0⦌ → Prop)
    (p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})) (x : (slice p) _⦋0⦌) :
    (((fullEnhancedSubcategoryIso P p).hom.app (op ⦋0⦌) x).1) =
      (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app (op ⦋0⦌) x := by
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (fullEnhancedSubcategoryIso_hom_ι P p) (op ⦋0⦌)) x

/-- Full enhanced subcategories unconditionally reflect limit cones. -/
theorem isLimit_of_isLimit_map_fullEnhancedSubcategory_ι {K C : SSet.{u}} {P : C _⦋0⦌ → Prop}
    {p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})} (c : (slice p) _⦋0⦌)
    (hc : IsLimit (p ≫ (C.fullEnhancedSubcategory P).ι)
      ((map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app (op ⦋0⦌) c)) :
    IsLimit p c := by
  rw [isLimit_iff] at hc ⊢
  rw [← isTerminalVertex_iff_of_iso (fullEnhancedSubcategoryIso P p) c]
  refine IsTerminalVertex.fullEnhancedSubcategory ?_
  rwa [fullEnhancedSubcategoryIso_hom_def]

/-- If `P` is replete in `C` and `p ≫ ι` admits a limit cone `c₀` in `C` whose cone point lies in
`P`, then every limit cone of `p ≫ ι` in `C` has cone point in `P`. -/
theorem conePoint_mem_of_isLimit_of_isReplete {K C : SSet.{u}}
    {P : C _⦋0⦌ → Prop} (hP : C.IsReplete P) {p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})}
    {c₀ c : (slice (p ≫ (C.fullEnhancedSubcategory P).ι)) _⦋0⦌}
    (hc₀ : IsLimit (p ≫ (C.fullEnhancedSubcategory P).ι) c₀)
    (hP₀ : P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c₀))
    (hc : IsLimit (p ≫ (C.fullEnhancedSubcategory P).ι) c) :
    P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c) := by
  have hc₀_term := (isLimit_iff c₀).1 hc₀
  have hc_term := (isLimit_iff c).1 hc
  obtain ⟨e⟩ := hc_term.nonempty_edge c₀
  have he := (hc₀_term.nonempty_invStruct hc_term e).some.isEquivalence
  exact (hP.iff_of_isEquivalence (e.map (π (p ≫ (C.fullEnhancedSubcategory P).ι)))
    (he.map (π (p ≫ (C.fullEnhancedSubcategory P).ι)))).1 hP₀

/-- Creation of limit cones: if `p ≫ ι` admits a limit cone `c₀` in `C` with cone point in `P`,
then `p` admits a limit cone `d₀` in `C.fullEnhancedSubcategory P` mapping to `c₀`. -/
theorem exists_isLimit_of_isLimit_comp_fullEnhancedSubcategory_ι {K C : SSet.{u}}
    {P : C _⦋0⦌ → Prop} {p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})}
    {c₀ : (slice (p ≫ (C.fullEnhancedSubcategory P).ι)) _⦋0⦌}
    (hc₀ : IsLimit (p ≫ (C.fullEnhancedSubcategory P).ι) c₀)
    (hP₀ : P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c₀)) :
    ∃ d₀ : (slice p) _⦋0⦌,
      (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app (op ⦋0⦌) d₀ = c₀ ∧
        IsLimit p d₀ := by
  let c₀' : ((slice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
      (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c)) :
        SSet.{u}) _⦋0⦌ := ⟨c₀, (mem_fullEnhancedSubcategory_obj_zero_iff _ c₀).2 hP₀⟩
  let d₀ : (slice p) _⦋0⦌ := (fullEnhancedSubcategoryIso P p).inv.app (op ⦋0⦌) c₀'
  have hd₀ : (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app
      (op ⦋0⦌) d₀ = c₀ := by
    rw [← fullEnhancedSubcategoryIso_hom_ι]
    exact congrArg Subtype.val
      (Iso.inv_hom_id_app_apply (fullEnhancedSubcategoryIso P p) (op ⦋0⦌) c₀')
  exact ⟨d₀, hd₀, isLimit_of_isLimit_map_fullEnhancedSubcategory_ι d₀ (hd₀.symm ▸ hc₀)⟩

/-- For a quasicategory `C` and any vertex predicate `P` on `C`, whenever `p ≫ ι` admits a limit
cone `c₀` in `C` with cone point in `P` (in particular when `P` is replete and any limit cone of
`p ≫ ι` lies in `P`), a cone `c` in `D_{/p}` is a limit cone of `p` if and only if its image in
`C_{/p ≫ ι}` is a limit cone of `p ≫ ι`. -/
theorem isLimit_iff_isLimit_map_fullEnhancedSubcategory_ι {K C : SSet.{u}} [Quasicategory C]
    {P : C _⦋0⦌ → Prop} {p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})}
    {c₀ : (slice (p ≫ (C.fullEnhancedSubcategory P).ι)) _⦋0⦌}
    (hc₀ : IsLimit (p ≫ (C.fullEnhancedSubcategory P).ι) c₀)
    (hP₀ : P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c₀)) (c : (slice p) _⦋0⦌) :
    IsLimit p c ↔
      IsLimit (p ≫ (C.fullEnhancedSubcategory P).ι)
        ((map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app (op ⦋0⦌) c) := by
  refine ⟨fun hc ↦ ?_, isLimit_of_isLimit_map_fullEnhancedSubcategory_ι c⟩
  obtain ⟨d₀, hd₀, hd₀_lim⟩ := exists_isLimit_of_isLimit_comp_fullEnhancedSubcategory_ι hc₀ hP₀
  have hc_term := (isLimit_iff c).1 hc
  have hd₀_term := (isLimit_iff d₀).1 hd₀_lim
  obtain ⟨e⟩ := hc_term.nonempty_edge d₀
  have he := (hd₀_term.nonempty_invStruct hc_term e).some.isEquivalence
  let f : slice p ⟶ slice (p ≫ (C.fullEnhancedSubcategory P).ι) :=
    map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)
  exact (isLimit_iff_of_isEquivalence (e.map f) (he.map f)).1 (hd₀.symm ▸ hc₀)

end slice

namespace coslice

private lemma range_map_fullEnhancedSubcategory_le {K C : SSet.{u}} (P : C _⦋0⦌ → Prop)
    (p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})) :
    Subcomplex.range (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)) ≤
      (coslice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
        (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c)) := by
  rw [range_le_fullEnhancedSubcategory_iff]; intro c
  have hπ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (map_π (p := p) (𝟙 K) (C.fullEnhancedSubcategory P).ι
      (Category.id_comp _)) (op ⦋0⦌)) c
  dsimp at hπ; rw [hπ]
  exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 ((π p).app (op ⦋0⦌) c).2

private lemma range_homEquiv_fullEnhancedSubcategory_le {K C : SSet.{u}} (P : C _⦋0⦌ → Prop)
    (p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})) :
    Subcomplex.range (homEquiv
      ((coslice (p ≫ (C.fullEnhancedSubcategory P).ι) |>.fullEnhancedSubcategory
        (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c))).ι)).1 ≤
      C.fullEnhancedSubcategory P := by
  let ι := (C.fullEnhancedSubcategory P).ι
  let S := (coslice (p ≫ ι)).fullEnhancedSubcategory (fun c ↦ P ((π (p ≫ ι)).app (op ⦋0⦌) c))
  rw [range_le_fullEnhancedSubcategory_iff]; intro v
  rcases join_obj_zero_cases v with ⟨k, rfl⟩ | ⟨s, rfl⟩
  · have hv := ConcreteCategory.congr_hom (NatTrans.congr_app (homEquiv S.ι).2 _) k
    dsimp at hv; rw [hv]
    exact (mem_fullEnhancedSubcategory_obj_zero_iff P _).1 (p.app (op ⦋0⦌) k).2
  · have hv := ConcreteCategory.congr_hom (NatTrans.congr_app (comp_π S.ι).symm _) s
    dsimp at hv; rw [hv]; exact (mem_fullEnhancedSubcategory_obj_zero_iff _ s.1).1 s.2

private noncomputable def fullEnhancedSubcategoryInv {K C : SSet.{u}} (P : C _⦋0⦌ → Prop)
    (p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})) :
    ((coslice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
      (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c)) : SSet.{u}) ⟶
      coslice p :=
  homEquiv.symm ⟨Subcomplex.lift _ (range_homEquiv_fullEnhancedSubcategory_le P p), by
    rw [← cancel_mono (C.fullEnhancedSubcategory P).ι, Category.assoc, Subcomplex.lift_ι,
      (homEquiv _).2]⟩

/-- Canonical isomorphism identifying `D_{p/}` (for `D = C.fullEnhancedSubcategory P`) with the full
enhanced subcategory of `C_{(p ≫ ι)/}` spanned by cocones whose cone point lies in `P`. -/
noncomputable def fullEnhancedSubcategoryIso {K C : SSet.{u}} (P : C _⦋0⦌ → Prop)
    (p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})) :
    coslice p ≅
      ((coslice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
        (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c)) : SSet.{u}) where
  hom := Subcomplex.lift (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _))
    (range_map_fullEnhancedSubcategory_le P p)
  inv := fullEnhancedSubcategoryInv P p
  hom_inv_id := hom_ext (by
    dsimp [fullEnhancedSubcategoryInv]
    rw [homEquiv_comp_coe, Equiv.apply_symm_apply, ← cancel_mono (C.fullEnhancedSubcategory P).ι,
      Category.assoc, Subcomplex.lift_ι, ← homEquiv_comp_coe, Subcomplex.lift_ι,
      ← Category.id_comp (map (𝟙 K) _ _), homEquiv_comp_map_coe, join.map_id, Category.id_comp])
  inv_hom_id := by
    rw [← cancel_mono (Subcomplex.ι _), Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    refine hom_ext ?_; dsimp [fullEnhancedSubcategoryInv]
    rw [homEquiv_comp_map_coe, Equiv.apply_symm_apply, join.map_id, Category.id_comp,
      Subcomplex.lift_ι]

/-- Compatibility of `(coslice.fullEnhancedSubcategoryIso P p).hom` with the subcomplex
inclusion. -/
@[reassoc (attr := simp)]
lemma fullEnhancedSubcategoryIso_hom_ι {K C : SSet.{u}} (P : C _⦋0⦌ → Prop)
    (p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})) :
    (fullEnhancedSubcategoryIso P p).hom ≫ Subcomplex.ι _ =
      map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _) :=
  Subcomplex.lift_ι (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _))
    (range_map_fullEnhancedSubcategory_le P p)

/-- Unfolding characterization of `(coslice.fullEnhancedSubcategoryIso P p).hom` on cocones. -/
lemma fullEnhancedSubcategoryIso_hom_def {K C : SSet.{u}} (P : C _⦋0⦌ → Prop)
    (p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})) (x : (coslice p) _⦋0⦌) :
    (((fullEnhancedSubcategoryIso P p).hom.app (op ⦋0⦌) x).1) =
      (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app (op ⦋0⦌) x := by
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (fullEnhancedSubcategoryIso_hom_ι P p) (op ⦋0⦌)) x

/-- Full enhanced subcategories unconditionally reflect colimit cocones. -/
theorem isColimit_of_isColimit_map_fullEnhancedSubcategory_ι {K C : SSet.{u}} {P : C _⦋0⦌ → Prop}
    {p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})} (c : (coslice p) _⦋0⦌)
    (hc : IsColimit (p ≫ (C.fullEnhancedSubcategory P).ι)
      ((map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app (op ⦋0⦌) c)) :
    IsColimit p c := by
  rw [isColimit_iff] at hc ⊢
  rw [← isInitialVertex_iff_of_iso (fullEnhancedSubcategoryIso P p) c]
  refine IsInitialVertex.fullEnhancedSubcategory ?_
  rwa [fullEnhancedSubcategoryIso_hom_def]

/-- If `P` is replete in `C` and `p ≫ ι` admits a colimit cocone `c₀` in `C` whose cone point lies
in `P`, then every colimit cocone of `p ≫ ι` in `C` has cone point in `P`. -/
theorem conePoint_mem_of_isColimit_of_isReplete {K C : SSet.{u}}
    {P : C _⦋0⦌ → Prop} (hP : C.IsReplete P) {p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})}
    {c₀ c : (coslice (p ≫ (C.fullEnhancedSubcategory P).ι)) _⦋0⦌}
    (hc₀ : IsColimit (p ≫ (C.fullEnhancedSubcategory P).ι) c₀)
    (hP₀ : P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c₀))
    (hc : IsColimit (p ≫ (C.fullEnhancedSubcategory P).ι) c) :
    P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c) := by
  have hc₀_init := (isColimit_iff c₀).1 hc₀
  have hc_init := (isColimit_iff c).1 hc
  obtain ⟨e⟩ := hc₀_init.nonempty_edge c
  have he := (hc₀_init.nonempty_invStruct hc_init e).some.isEquivalence
  exact (hP.iff_of_isEquivalence (e.map (π (p ≫ (C.fullEnhancedSubcategory P).ι)))
    (he.map (π (p ≫ (C.fullEnhancedSubcategory P).ι)))).1 hP₀

/-- Creation of colimit cocones: if `p ≫ ι` admits a colimit cocone `c₀` in `C` with cone point in
`P`, then `p` admits a colimit cocone `d₀` in `C.fullEnhancedSubcategory P` mapping to `c₀`. -/
theorem exists_isColimit_of_isColimit_comp_fullEnhancedSubcategory_ι {K C : SSet.{u}}
    {P : C _⦋0⦌ → Prop} {p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})}
    {c₀ : (coslice (p ≫ (C.fullEnhancedSubcategory P).ι)) _⦋0⦌}
    (hc₀ : IsColimit (p ≫ (C.fullEnhancedSubcategory P).ι) c₀)
    (hP₀ : P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c₀)) :
    ∃ d₀ : (coslice p) _⦋0⦌,
      (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app (op ⦋0⦌) d₀ = c₀ ∧
        IsColimit p d₀ := by
  let c₀' : ((coslice (p ≫ (C.fullEnhancedSubcategory P).ι)).fullEnhancedSubcategory
      (fun c ↦ P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c)) :
        SSet.{u}) _⦋0⦌ := ⟨c₀, (mem_fullEnhancedSubcategory_obj_zero_iff _ c₀).2 hP₀⟩
  let d₀ : (coslice p) _⦋0⦌ := (fullEnhancedSubcategoryIso P p).inv.app (op ⦋0⦌) c₀'
  have hd₀ : (map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app
      (op ⦋0⦌) d₀ = c₀ := by
    rw [← fullEnhancedSubcategoryIso_hom_ι]
    exact congrArg Subtype.val
      (Iso.inv_hom_id_app_apply (fullEnhancedSubcategoryIso P p) (op ⦋0⦌) c₀')
  exact ⟨d₀, hd₀, isColimit_of_isColimit_map_fullEnhancedSubcategory_ι d₀ (hd₀.symm ▸ hc₀)⟩

/-- For a quasicategory `C` and any vertex predicate `P` on `C`, whenever `p ≫ ι` admits a colimit
cocone `c₀` in `C` with cone point in `P`, a cocone `c` in `D_{p/}` is a colimit cocone of `p` if
and only if its image in `C_{(p ≫ ι)/}` is a colimit cocone of `p ≫ ι`. -/
theorem isColimit_iff_isColimit_map_fullEnhancedSubcategory_ι {K C : SSet.{u}} [Quasicategory C]
    {P : C _⦋0⦌ → Prop} {p : K ⟶ (C.fullEnhancedSubcategory P : SSet.{u})}
    {c₀ : (coslice (p ≫ (C.fullEnhancedSubcategory P).ι)) _⦋0⦌}
    (hc₀ : IsColimit (p ≫ (C.fullEnhancedSubcategory P).ι) c₀)
    (hP₀ : P ((π (p ≫ (C.fullEnhancedSubcategory P).ι)).app (op ⦋0⦌) c₀)) (c : (coslice p) _⦋0⦌) :
    IsColimit p c ↔
      IsColimit (p ≫ (C.fullEnhancedSubcategory P).ι)
        ((map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)).app (op ⦋0⦌) c) := by
  refine ⟨fun hc ↦ ?_, isColimit_of_isColimit_map_fullEnhancedSubcategory_ι c⟩
  obtain ⟨d₀, hd₀, hd₀_colim⟩ :=
    exists_isColimit_of_isColimit_comp_fullEnhancedSubcategory_ι hc₀ hP₀
  have hc_init := (isColimit_iff c).1 hc
  have hd₀_init := (isColimit_iff d₀).1 hd₀_colim
  obtain ⟨e⟩ := hd₀_init.nonempty_edge c
  have he := (hd₀_init.nonempty_invStruct hc_init e).some.isEquivalence
  let f : coslice p ⟶ coslice (p ≫ (C.fullEnhancedSubcategory P).ι) :=
    map (𝟙 K) (C.fullEnhancedSubcategory P).ι (Category.id_comp _)
  exact (isColimit_iff_of_isEquivalence (e.map f) (he.map f)).1 (hd₀.symm ▸ hc₀)

end coslice

/-- Sharpness witness on `Δ[1]`: `P := (· = 0)` is replete in `Δ[1]`, and the empty diagram in `D`
has a limit cone in `D` (since `D ≅ Δ[0]`), yet its image in `Δ[1]` is not a limit cone because the
ambient limit cone point `1` lies outside `P`. -/
theorem fullSubcategory_replete_outside_limit_witness :
    ∃ (P : (Δ[1] : SSet.{u}) _⦋0⦌ → Prop)
        (p : ((⊥ : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
          ((Δ[1] : SSet.{u}).fullEnhancedSubcategory P : SSet.{u}))
        (c : (slice p) _⦋0⦌),
      Nontrivial ((Δ[1] : SSet.{u}) _⦋0⦌) ∧ (Δ[1] : SSet.{u}).IsReplete P ∧ slice.IsLimit p c ∧
        ¬ slice.IsLimit (p ≫ ((Δ[1] : SSet.{u}).fullEnhancedSubcategory P).ι)
          ((slice.map (𝟙 ((⊥ : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}))
            ((Δ[1] : SSet.{u}).fullEnhancedSubcategory P).ι (Category.id_comp _)).app
              (op ⦋0⦌) c) := by
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let P : (Δ[1] : SSet.{u}) _⦋0⦌ → Prop := (· = v₀)
  let D := (Δ[1] : SSet.{u}).fullEnhancedSubcategory P
  let K : SSet.{u} := (⊥ : (Δ[1] : SSet.{u}).Subcomplex)
  let p : K ⟶ (D : SSet.{u}) := Subcomplex.isInitialBot.to (D : SSet.{u})
  have hK : ¬ K.Nonempty := fun ⟨x⟩ ↦ x.2
  have := slice.isIso_π p hK; have := slice.isIso_π (p ≫ D.ι) hK
  have hD_eq : D = Subcomplex.ofSimplex v₀ := by
    ext ⟨m⟩ z; cases m using SimplexCategory.rec with | _ n =>
    rw [mem_fullEnhancedSubcategory_obj_iff_forall_fin, Subcomplex.mem_ofSimplex₀_obj_iff]
    exact ⟨fun hz ↦ stdSimplex.ext _ _ fun i ↦ congrArg stdSimplex.obj₀Equiv (hz i),
      fun hz _ ↦ by rw [hz]; exact stdSimplex.ext _ _ fun _ ↦ rfl⟩
  let eD : (D : SSet.{u}) ≅ Δ[0] := Subcomplex.eqToIso hD_eq ≪≫
    IsTerminal.uniqueUpToIso (Subcomplex.isTerminalOfSimplex v₀) stdSimplex.isTerminalObj₀
  let d₀ : (D : SSet.{u}) _⦋0⦌ := ⟨v₀, (mem_fullEnhancedSubcategory_obj_zero_iff P v₀).2 rfl⟩
  let c : (slice p) _⦋0⦌ := (asIso (slice.π p)).inv.app (op ⦋0⦌) d₀
  refine ⟨P, p, c, inferInstance, ?_, ?_, ?_⟩
  · rw [isReplete_iff]; rintro x y e he rfl
    have h0i : (he.invStruct.inv.edge 0 : ℕ) = (stdSimplex.obj₀Equiv y : ℕ) :=
      congrArg (fun z ↦ (stdSimplex.obj₀Equiv z : ℕ)) he.invStruct.inv.src_eq
    have h1i : (he.invStruct.inv.edge 1 : ℕ) = 0 :=
      congrArg (fun z ↦ (stdSimplex.obj₀Equiv z : ℕ)) he.invStruct.inv.tgt_eq |>.trans
        (congrArg Fin.val (stdSimplex.obj₀Equiv.{u}.apply_symm_apply 0))
    have hmi : (he.invStruct.inv.edge 0 : ℕ) ≤ (he.invStruct.inv.edge 1 : ℕ) :=
      (stdSimplex.objEquiv he.invStruct.inv.edge).toOrderHom.monotone (Fin.zero_le 1)
    have hy0 : stdSimplex.obj₀Equiv y = 0 := Fin.ext (Nat.eq_zero_of_le_zero (by omega))
    exact stdSimplex.obj₀Equiv.injective
      (hy0.trans (stdSimplex.obj₀Equiv.{u}.apply_symm_apply 0).symm)
  · rw [slice.isLimit_iff]
    have hd₀ : (D : SSet.{u}).IsTerminalVertex d₀ := by
      rw [← isTerminalVertex_iff_of_iso eD d₀,
        show eD.hom.app (op ⦋0⦌) d₀ = stdSimplex.obj₀Equiv.symm (Fin.last 0) from
          stdSimplex.ext _ _ fun _ ↦ Fin.eq_zero _]
      exact stdSimplex.isTerminalVertex_last 0
    have hcπ : (asIso (slice.π p)).hom.app (op ⦋0⦌) c = d₀ :=
      Iso.inv_hom_id_app_apply (asIso (slice.π p)) (op ⦋0⦌) d₀
    exact (isTerminalVertex_iff_of_iso (asIso (slice.π p)) c).1 (hcπ.symm ▸ hd₀)
  · intro hlim; rw [slice.isLimit_iff] at hlim
    have hπ : (slice.π (p ≫ D.ι)).app (op ⦋0⦌)
        ((slice.map (𝟙 K) D.ι (Category.id_comp _)).app (op ⦋0⦌) c) = v₀ := by
      have hm := ConcreteCategory.congr_hom
        (NatTrans.congr_app (slice.map_π (p := p) (𝟙 K) D.ι (Category.id_comp _)) (op ⦋0⦌)) c
      dsimp at hm; rw [hm]
      have hcπ : (slice.π p).app (op ⦋0⦌) c = d₀ :=
        Iso.inv_hom_id_app_apply (asIso (slice.π p)) (op ⦋0⦌) d₀
      rw [hcπ]; rfl
    have hv₀_term : (Δ[1] : SSet.{u}).IsTerminalVertex v₀ :=
      hπ ▸ (isTerminalVertex_iff_of_iso (asIso (slice.π (p ≫ D.ι))) _).2 hlim
    have hne : Nonempty ((Δ[1] : SSet.{u}).Edge v₁ v₀) := hv₀_term.nonempty_edge v₁
    rw [stdSimplex.nonempty_edge_iff] at hne; exact absurd hne (by decide)

end SSet

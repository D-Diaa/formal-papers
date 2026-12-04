module

public import PaperLib.Combinatorics.AbstractCubeComplex.ThickeningFlag
public import PaperLib.Combinatorics.AbstractCubeComplex.ThickeningHomotopy
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Join Decomposition and Outer Cube Complex in Alpha-Thickenings

This module provides the join decomposition and outer-cube-complex infrastructure for active
links in `α`-thickenings (`\label{thm:acc-three-props}`):
1. the inner and outer link subcomplexes `X.thickeningLinkInner α hσ` (`lk'(σ, Th_α(X))`) and
   `X.thickeningLinkOuter α hσ` (`lk''(σ, Th_α(X))`), together with the simplicial join
   decomposition `linkActiveThickeningEquivJoin` and contractibility of nonempty inner links;
2. the outer cube complex `X.outerCubeComplex hcσ` (`\hat{Z}`), the opposite-vertex subcube
   extension lemma `exists_opposite_and_extend_subcube`, and the outer-link homotopy equivalence
   `outerRealizationHomotopyEquivZHatThickening`.

## Main declarations

- `AbstractCubeComplex.thickeningLinkInner`, `AbstractCubeComplex.thickeningLinkOuter`,
  `AbstractCubeComplex.mem_thickeningLinkInner_iff`,
  `AbstractCubeComplex.mem_thickeningLinkOuter_iff`,
  `AbstractCubeComplex.mem_thickeningLinkOuter_iff_exists_cube`.
- `AbstractCubeComplex.linkActiveThickeningEquivJoin`,
  `AbstractCubeComplex.linkActiveThickeningRealizationHomeomorphJoin`.
- `AbstractCubeComplex.isCone_thickeningLinkInner`,
  `AbstractCubeComplex.contractibleSpace_thickeningLinkInner`,
  `AbstractCubeComplex.isCone_linkActive_thickening`,
  `AbstractCubeComplex.contractibleSpace_linkActive_thickening`.
- `AbstractCubeComplex.outerCubeComplex`, `AbstractCubeComplex.outerProj`,
  `AbstractCubeComplex.outerProj_surjective`,
  `AbstractCubeComplex.exists_opposite_and_extend_subcube`,
  `AbstractCubeComplex.outerRealizationHomotopyEquivZHatThickening`.
-/

public section

noncomputable section

open Finset Set ContinuousMap Topology
open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

universe u

namespace AbstractCubeComplex

/-! ### 1. Inner and Outer Link Subcomplexes and Join Decomposition -/

section JoinDecomposition

variable {V Y : Type*} [DecidableEq Y]

private lemma mem_link_singleton_iff {X : AbstractCubeComplex V} {α : Y → V}
    {σ : Finset Y} {w : Y} :
    ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ↔
      w ∉ σ ∧ insert w σ ∈ X.thickening α := by
  rw [PreAbstractSimplicialComplex.mem_link_nonempty]
  simp only [Finset.singleton_nonempty, true_and, Finset.disjoint_singleton_left,
    Finset.singleton_union, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]

/-- The inner link subcomplex `lk'(σ, Th_α(X))`, spanned by active vertices `w ∉ σ` whose
`α`-image lies in the minimal cube `□_σ = X.minCubeOfThickening hσ`. -/
@[expose] def thickeningLinkInner (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α) :
    AbstractSimplicialComplex { w : Y //
      ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∈ (X.minCubeOfThickening hσ).1 } where
  faces := { τ | τ.Nonempty }
  isRelLowerSet_faces := fun {_} hne ↦ ⟨hne, fun _ _ hne' ↦ hne'⟩
  singleton_mem w := Finset.singleton_nonempty w

lemma thickeningLinkInner_def (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α) :
    (X.thickeningLinkInner α hσ).faces = { τ | τ.Nonempty } := rfl

@[simp, grind =] lemma mem_thickeningLinkInner_iff {X : AbstractCubeComplex V} {α : Y → V}
    {σ : Finset Y} {hσ : σ ∈ X.thickening α}
    {τ : Finset { w : Y //
      ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∈ (X.minCubeOfThickening hσ).1 }} :
    τ ∈ X.thickeningLinkInner α hσ ↔ τ.Nonempty := Iff.rfl

lemma thickeningLinkInner_eq_top (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α) :
    X.thickeningLinkInner α hσ = ⊤ :=
  SetLike.ext fun _ ↦ (TauCeti.AbstractSimplicialComplex.mem_top_iff).symm

/-- The outer link subcomplex `lk''(σ, Th_α(X))`, spanned by active vertices `w ∉ σ` whose
`α`-image lies strictly outside the minimal cube `□_σ = X.minCubeOfThickening hσ`. -/
@[expose] def thickeningLinkOuter (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α) :
    AbstractSimplicialComplex { w : Y //
      ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∉ (X.minCubeOfThickening hσ).1 } where
  faces := { τ |
    τ.image Subtype.val ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ }
  isRelLowerSet_faces := fun {_} hτ ↦
    let hr := ((X.thickening α).toPreAbstractSimplicialComplex.link σ).isRelLowerSet_faces hτ
    ⟨Finset.image_nonempty.mp hr.1,
      fun _ hsub hne ↦ hr.2 (Finset.image_subset_image hsub) (hne.image _)⟩
  singleton_mem w := by
    change ({w} : Finset _).image Subtype.val ∈
      (X.thickening α).toPreAbstractSimplicialComplex.link σ
    rw [Finset.image_singleton]
    exact w.2.1

lemma thickeningLinkOuter_def (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α) :
    (X.thickeningLinkOuter α hσ).faces = { τ |
      τ.image Subtype.val ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ } := rfl

@[simp, grind =] lemma mem_thickeningLinkOuter_iff {X : AbstractCubeComplex V} {α : Y → V}
    {σ : Finset Y} {hσ : σ ∈ X.thickening α}
    {τ : Finset { w : Y //
      ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∉ (X.minCubeOfThickening hσ).1 }} :
    τ ∈ X.thickeningLinkOuter α hσ ↔
      τ.image Subtype.val ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ := Iff.rfl

lemma mem_thickeningLinkOuter_iff_exists_cube {X : AbstractCubeComplex V} {α : Y → V}
    {σ : Finset Y} {hσ : σ ∈ X.thickening α}
    {τ : Finset { w : Y //
      ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∉ (X.minCubeOfThickening hσ).1 }} :
    τ ∈ X.thickeningLinkOuter α hσ ↔
      τ.Nonempty ∧ ∃ ρ ∈ X, (X.minCubeOfThickening hσ).1 ⊂ ρ ∧ ∀ w ∈ τ, α w.1 ∈ ρ := by
  classical
  rw [mem_thickeningLinkOuter_iff, PreAbstractSimplicialComplex.mem_link_nonempty]
  constructor
  · rintro ⟨hne, _, hth⟩
    obtain ⟨_, ρ, hρ, hsub⟩ := mem_thickening_iff.mp hth
    have hcσρ : (X.minCubeOfThickening hσ).1 ⊆ ρ :=
      (minCubeOfThickening_subset_iff hσ hρ).mpr
        fun y hy ↦ hsub y (Finset.mem_union_right _ hy)
    obtain ⟨w, hw⟩ := Finset.image_nonempty.mp hne
    have hwρ : α w.1 ∈ ρ :=
      hsub w.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hw))
    refine ⟨⟨w, hw⟩, ρ, hρ, ⟨hcσρ, fun hsub' ↦ w.2.2 (hsub' hwρ)⟩,
      fun u hu ↦ hsub u.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu))⟩
  · rintro ⟨hne, ρ, hρ, hssub, hall⟩
    refine ⟨hne.image _, Finset.disjoint_left.mpr fun y hy hys ↦ ?_,
      mem_thickening_iff.mpr ⟨Finset.Nonempty.mono Finset.subset_union_left (hne.image _),
        ρ, hρ, fun y hy ↦ ?_⟩⟩
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
      exact (mem_link_singleton_iff.mp w.2.1).1 hys
    · rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy; exact hall w hw
      · exact hssub.subset (mem_minCubeOfThickening_of_mem hσ hy)

private lemma mem_link_of_subset_cube {X : AbstractCubeComplex V} {α : Y → V}
    {σ : Finset Y} (hσ : σ ∈ X.thickening α) {τ : Finset Y} (hτne : τ.Nonempty)
    {ρ : Finset V} (hρ : ρ ∈ X) (hcσρ : (X.minCubeOfThickening hσ).1 ⊆ ρ)
    (hdis : Disjoint τ σ) (hall : ∀ y ∈ τ, α y ∈ ρ) :
    τ ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ := by
  rw [PreAbstractSimplicialComplex.mem_link_nonempty]
  refine ⟨hτne, hdis, hτne.mono Finset.subset_union_left, ρ, hρ, fun y hy ↦ ?_⟩
  rcases Finset.mem_union.mp hy with hy | hy
  · exact hall y hy
  · exact hcσρ (mem_minCubeOfThickening_of_mem hσ hy)

private def splitActiveEquiv (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α) [DecidablePred (· ∈ (X.minCubeOfThickening hσ).1)] :
    { w : Y // ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ } ≃
      { w : Y // ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∈ (X.minCubeOfThickening hσ).1 } ⊕
      { w : Y // ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∉ (X.minCubeOfThickening hσ).1 } where
  toFun w := if hw : α w.1 ∈ (X.minCubeOfThickening hσ).1 then
    Sum.inl ⟨w.1, w.2, hw⟩ else Sum.inr ⟨w.1, w.2, hw⟩
  invFun := Sum.elim (fun w ↦ ⟨w.1, w.2.1⟩) (fun w ↦ ⟨w.1, w.2.1⟩)
  left_inv w := by by_cases hw : α w.1 ∈ (X.minCubeOfThickening hσ).1 <;> simp [hw]
  right_inv z := by rcases z with w | w <;> simp [w.2.2]

/-- **Inner/outer join decomposition of active links**: the active link `linkActive σ` in
`X.thickening α` is simplicially equivalent to the join
`(X.thickeningLinkInner α hσ).join (X.thickeningLinkOuter α hσ)`. -/
def linkActiveThickeningEquivJoin [DecidableEq V] (X : AbstractCubeComplex V) (α : Y → V)
    {σ : Finset Y} (hσ : σ ∈ X.thickening α) :
    PreAbstractSimplicialComplex.SimplicialEquiv
      ((X.thickening α).toPreAbstractSimplicialComplex.linkActive σ).toPreAbstractSimplicialComplex
      ((X.thickeningLinkInner α hσ).join
        (X.thickeningLinkOuter α hσ)).toPreAbstractSimplicialComplex
    where
  toEquiv := splitActiveEquiv X α hσ
  map_mem_iff' τ := by
    simp only [Finset.map_eq_image, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      AbstractSimplicialComplex.mem_join_iff, PreAbstractSimplicialComplex.mem_linkActive_iff,
      Finset.image_nonempty, mem_thickeningLinkInner_iff, mem_thickeningLinkOuter_iff]
    constructor
    · rintro ⟨hne, _, hR⟩
      rcases hR with hR | hR
      · refine mem_link_of_subset_cube hσ (Finset.image_nonempty.mpr hne)
          (X.minCubeOfThickening hσ).2 Finset.Subset.rfl
          (Finset.disjoint_left.mpr fun y hy hys ↦ by
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
            exact (mem_link_singleton_iff.mp u.2).1 hys)
          fun y hy ↦ ?_
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        by_cases hmem : α u.1 ∈ (X.minCubeOfThickening hσ).1
        · exact hmem
        · have hmemR : ⟨u.1, u.2, hmem⟩ ∈
              (τ.image (X.splitActiveEquiv α hσ).toEmbedding).toRight :=
            Finset.mem_toRight.mpr
              (Finset.mem_image.mpr ⟨u, hu, by simp [splitActiveEquiv, hmem]⟩)
          rw [hR] at hmemR; simp at hmemR
      · obtain ⟨_, _, _, ρ, hρ, hsub⟩ :=
          PreAbstractSimplicialComplex.mem_link_nonempty.mp hR
        have hcσρ : (X.minCubeOfThickening hσ).1 ⊆ ρ :=
          (minCubeOfThickening_subset_iff hσ hρ).mpr fun y hy ↦
            hsub y (Finset.mem_union_right _ hy)
        refine mem_link_of_subset_cube hσ (Finset.image_nonempty.mpr hne) hρ hcσρ
          (Finset.disjoint_left.mpr fun y hy hys ↦ by
            obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
            exact (mem_link_singleton_iff.mp u.2).1 hys)
          fun y hy ↦ ?_
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
        by_cases hmem : α u.1 ∈ (X.minCubeOfThickening hσ).1
        · exact hcσρ hmem
        · refine hsub u.1 (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨⟨u.1, u.2, hmem⟩, ?_, rfl⟩))
          rw [Finset.mem_toRight, Finset.mem_image]
          exact ⟨u, hu, by simp [splitActiveEquiv, hmem]⟩
    · intro hτ
      have hne := Finset.image_nonempty.mp
        ((X.thickening α).toPreAbstractSimplicialComplex.link σ |>.isRelLowerSet_faces hτ).1
      refine ⟨hne, ?_, ?_⟩
      · by_cases hL : (τ.image (splitActiveEquiv X α hσ)).toLeft = ∅
        · exact Or.inl hL
        · exact Or.inr (Finset.nonempty_iff_ne_empty.mpr hL)
      · by_cases hR : (τ.image (splitActiveEquiv X α hσ)).toRight = ∅
        · exact Or.inl hR
        · refine Or.inr (((X.thickening α).toPreAbstractSimplicialComplex.link σ
              |>.isRelLowerSet_faces hτ).2 (fun y hy ↦ ?_)
            ((Finset.nonempty_iff_ne_empty.mpr hR).image _))
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
          rw [Finset.mem_toRight, Finset.mem_image] at hu
          obtain ⟨w, hw, hweq⟩ := hu
          refine Finset.mem_image.mpr ⟨w, hw, ?_⟩
          by_cases hmem : α w.1 ∈ (X.minCubeOfThickening hσ).1
          · simp [splitActiveEquiv, hmem] at hweq
          · have hweq' : (X.splitActiveEquiv α hσ) w = Sum.inr u := hweq
            simp only [splitActiveEquiv, Equiv.coe_fn_mk, dite_eq_right hmem,
              Sum.inr.injEq] at hweq'
            exact congrArg Subtype.val hweq'

/-- Homeomorphism between geometric realizations realizing `linkActiveThickeningEquivJoin`. -/
def linkActiveThickeningRealizationHomeomorphJoin [DecidableEq V] (X : AbstractCubeComplex V)
    (α : Y → V) {σ : Finset Y} (hσ : σ ∈ X.thickening α) :
    ((X.thickening α).toPreAbstractSimplicialComplex.linkActive σ).Realization ≃ₜ
      ((X.thickeningLinkInner α hσ).join (X.thickeningLinkOuter α hσ)).Realization :=
  let e := X.linkActiveThickeningEquivJoin α hσ
  SimplicialMap.realizationHomeomorph e.toSimplicialMap e.symm.toSimplicialMap
    (SimplicialMap.ext (funext fun x ↦ by
      change (e.symm.toSimplicialMap.comp e.toSimplicialMap) x = SimplicialMap.id _ x
      rw [SimplicialMap.comp_apply, SimplicialMap.id_apply]
      exact e.symm_apply_apply x))
    (SimplicialMap.ext (funext fun x ↦ by
      change (e.toSimplicialMap.comp e.symm.toSimplicialMap) x = SimplicialMap.id _ x
      rw [SimplicialMap.comp_apply, SimplicialMap.id_apply]
      exact e.apply_symm_apply x))

/-- **Inner-link cone property**: whenever `lk'(σ, Th_α(X))` has a vertex, it is a cone on that
vertex. -/
lemma isCone_thickeningLinkInner (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α)
    (w₀ : { w : Y //
      ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∈ (X.minCubeOfThickening hσ).1 }) :
    (X.thickeningLinkInner α hσ).toPreAbstractSimplicialComplex.IsCone w₀ where
  apex_mem := Finset.singleton_nonempty w₀
  insert_mem _ _ := Finset.insert_nonempty w₀ _

/-- **Inner-link contractibility**: if `lk'(σ, Th_α(X))` is nonempty, its geometric realization
is contractible. -/
theorem contractibleSpace_thickeningLinkInner (X : AbstractCubeComplex V) (α : Y → V)
    {σ : Finset Y} (hσ : σ ∈ X.thickening α)
    (hne : Nonempty { w : Y //
      ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∈ (X.minCubeOfThickening hσ).1 }) :
    ContractibleSpace (X.thickeningLinkInner α hσ).Realization :=
  AbstractSimplicialComplex.contractibleSpace_realization_of_isCone
    (X.isCone_thickeningLinkInner α hσ (Classical.choice hne))

/-- Whenever `lk'(σ, Th_α(X))` has a vertex `w₀`, the entire active link `linkActive σ` of
`X.thickening α` is a cone with apex `w₀`. -/
lemma isCone_linkActive_thickening (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α)
    (w₀ : { w : Y //
      ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∈ (X.minCubeOfThickening hσ).1 }) :
    ((X.thickening α).toPreAbstractSimplicialComplex.linkActive σ).toPreAbstractSimplicialComplex
      |>.IsCone ⟨w₀.1, w₀.2.1⟩ where
  apex_mem := by simpa using w₀.2.1
  insert_mem τ hτ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.mem_linkActive_iff] at hτ ⊢
    obtain ⟨_, hdis, _, ρ, hρ, hsub⟩ := PreAbstractSimplicialComplex.mem_link_nonempty.mp hτ
    have hcσρ : (X.minCubeOfThickening hσ).1 ⊆ ρ :=
      (minCubeOfThickening_subset_iff hσ hρ).mpr fun y hy ↦ hsub y (Finset.mem_union_right _ hy)
    rw [Finset.image_insert]
    refine mem_link_of_subset_cube hσ (Finset.insert_nonempty _ _) hρ hcσρ
      (Finset.disjoint_insert_left.mpr ⟨(mem_link_singleton_iff.mp w₀.2.1).1, hdis⟩) fun y hy ↦ ?_
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hcσρ w₀.2.2
    · exact hsub y (Finset.mem_union_left _ hy)

/-- If `lk'(σ, Th_α(X))` is nonempty, the geometric realization of the active link
`linkActive σ` in `X.thickening α` is contractible. -/
theorem contractibleSpace_linkActive_thickening (X : AbstractCubeComplex V) (α : Y → V)
    {σ : Finset Y} (hσ : σ ∈ X.thickening α)
    (hne : Nonempty { w : Y //
      ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∈ (X.minCubeOfThickening hσ).1 }) :
    ContractibleSpace
      ((X.thickening α).toPreAbstractSimplicialComplex.linkActive σ).Realization :=
  AbstractSimplicialComplex.contractibleSpace_realization_of_isCone
    (X.isCone_linkActive_thickening α hσ (Classical.choice hne))

end JoinDecomposition

/-! ### 2. Homotopy Equivalence `|lk''(σ, Th_α(X))| ≃ₕ |lk(□_σ, X)|` -/

section OuterLinkHomotopy

variable {V Y : Type*} [DecidableEq Y]

/-- The outer cube complex `\hat{Z}` at a cube `cσ ∈ X`, whose vertices are vertices of `X`
outside `cσ` that lie in some cube strictly containing `cσ`. -/
def outerCubeComplex [DecidableEq V] (X : AbstractCubeComplex V) (cσ : Finset V) :
    AbstractCubeComplex { v : V // v ∉ cσ ∧ ∃ ρ ∈ X, cσ ⊂ ρ ∧ v ∈ ρ } where
  cubes := { η | η.Nonempty ∧ η.image Subtype.val ∈ X ∧
    ∃ ρ ∈ X, cσ ⊂ ρ ∧ ∀ v ∈ η, v.1 ∈ ρ }
  nonempty_of_mem _ h := h.1
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simpa using X.singleton_mem v.1,
    let ⟨ρ, hρ, hsub, hv⟩ := v.2.2; ⟨ρ, hρ, hsub, fun u hu ↦ by
      rw [Finset.mem_singleton.mp hu]; exact hv⟩⟩
  inter_mem := fun {_ η₁ η₂} ⟨_, h1X, ρ₁, hρ₁, hsub₁, hmem₁⟩ ⟨_, h2X, _⟩ ⟨v, hv⟩ ↦ by
    refine ⟨⟨v, hv⟩, ?_, ρ₁, hρ₁, hsub₁, fun u hu ↦ hmem₁ u (Finset.mem_inter.mp hu).1⟩
    have heq_img : (η₁ ∩ η₂).image Subtype.val = η₁.image Subtype.val ∩ η₂.image Subtype.val :=
      Finset.coe_injective (by simp [Set.image_inter Subtype.val_injective])
    rw [heq_img]
    exact X.inter_mem h1X h2X
      ⟨v.1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.mp hv).1,
        Finset.mem_image_of_mem _ (Finset.mem_inter.mp hv).2⟩⟩
  hypercube_faces := fun {η} ⟨_, hηX, ρ, hρ, hssub, hmem⟩ ↦ by
    obtain ⟨d, eη, heη⟩ := X.hypercube_faces hηX
    let idxEquiv : η ≃ η.image Subtype.val :=
      { toFun := fun v ↦ ⟨v.1.1, Finset.mem_image_of_mem _ v.2⟩
        invFun := fun v ↦
          let h := Finset.mem_image.mp v.2
          ⟨h.choose, h.choose_spec.1⟩
        left_inv := fun v ↦ Subtype.ext (Subtype.ext
          (Finset.mem_image.mp (Finset.mem_image_of_mem Subtype.val v.2)).choose_spec.2)
        right_inv := fun v ↦ Subtype.ext (Finset.mem_image.mp v.2).choose_spec.2 }
    refine ⟨d, idxEquiv.trans eη, fun τ hτη ↦ ?_⟩
    have hτsub : τ.image Subtype.val ⊆ η.image Subtype.val := Finset.image_subset_image hτη
    have hq : (τ.Nonempty ∧ τ.image Subtype.val ∈ X ∧
        ∃ ρ' ∈ X, cσ ⊂ ρ' ∧ ∀ v ∈ τ, v.1 ∈ ρ') ↔ τ.image Subtype.val ∈ X :=
      ⟨fun h ↦ h.2.1, fun hτX ↦ ⟨Finset.image_nonempty.mp (X.nonempty_of_mem hτX),
        hτX, ρ, hρ, hssub, fun v hv ↦ hmem v (hτη hv)⟩⟩
    change (τ.Nonempty ∧ τ.image Subtype.val ∈ X ∧ _) ↔ _
    rw [hq]
    change τ.image Subtype.val ∈ X.cubes ↔ _
    rw [heη (τ.image Subtype.val) hτsub]
    refine exists_congr fun f ↦ ⟨fun hf ↦ Set.ext fun x ↦ ?_, fun hf ↦ Set.ext fun y ↦ ?_⟩
    · refine ⟨fun hx ↦ ?_, fun ⟨hx, hfx⟩ ↦ ?_⟩
      · have hx' : (x.1 : V) ∈ (τ.image Subtype.val : Set V) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)
        rw [hf] at hx'; exact ⟨hτη hx, hx'.choose_spec⟩
      · have hx' : (x.1 : V) ∈ (τ.image Subtype.val : Set V) := by
          rw [hf]; exact ⟨Finset.mem_image_of_mem _ hx, hfx⟩
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx')
        rwa [← Subtype.ext hyx]
    · refine ⟨fun hy ↦ ?_, fun ⟨hy, hfy⟩ ↦ ?_⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        have hx' : x ∈ (τ : Set _) := hx; rw [hf] at hx'
        exact ⟨Finset.mem_image_of_mem _ hx'.1, hx'.2⟩
      · obtain ⟨x, hxη, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (by change x ∈ (τ : Set _); rw [hf]; exact ⟨hxη, hfy⟩))

@[simp] lemma mem_outerCubeComplex_iff [DecidableEq V] {X : AbstractCubeComplex V}
    {cσ : Finset V}
    {η : Finset { v : V // v ∉ cσ ∧ ∃ ρ ∈ X, cσ ⊂ ρ ∧ v ∈ ρ }} :
    η ∈ X.outerCubeComplex cσ ↔
      η.Nonempty ∧ η.image Subtype.val ∈ X ∧ ∃ ρ ∈ X, cσ ⊂ ρ ∧ ∀ v ∈ η, v.1 ∈ ρ := Iff.rfl

/-- Canonical projection from vertices of `lk''(σ, Th_α(X))` to vertices of the outer cube complex
`X.outerCubeComplex □_σ` induced by `α`. -/
def outerProj (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α)
    (w : { w : Y //
      ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∉ (X.minCubeOfThickening hσ).1 }) :
    { v : V // v ∉ (X.minCubeOfThickening hσ).1 ∧
      ∃ ρ ∈ X, (X.minCubeOfThickening hσ).1 ⊂ ρ ∧ v ∈ ρ } :=
  ⟨α w.1, w.2.2,
    let ⟨_, ρ, hρ, hsub, hw⟩ :=
      (mem_thickeningLinkOuter_iff_exists_cube.mp ((X.thickeningLinkOuter α hσ).singleton_mem w))
    ⟨ρ, hρ, hsub, hw w (Finset.mem_singleton_self w)⟩⟩

lemma outerProj_surjective (X : AbstractCubeComplex V) {α : Y → V}
    (hα : Function.Surjective α) {σ : Finset Y} (hσ : σ ∈ X.thickening α) :
    Function.Surjective (X.outerProj α hσ) := by
  rintro ⟨v, hvnot, ρ, hρ, hcσρ, hvρ⟩
  obtain ⟨y, rfl⟩ := hα v
  have hy_not_σ : y ∉ σ := fun hys ↦ hvnot (mem_minCubeOfThickening_of_mem hσ hys)
  have hlink : ({y} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ :=
    mem_link_of_subset_cube hσ (Finset.singleton_nonempty y) hρ hcσρ.subset
      (Finset.disjoint_singleton_left.mpr hy_not_σ)
      fun z hz ↦ by rw [Finset.mem_singleton.mp hz]; exact hvρ
  exact ⟨⟨y, hlink, hvnot⟩, Subtype.ext rfl⟩

lemma exists_opposite_and_extend_subcube {X : AbstractCubeComplex V}
    {cσ ρ : Finset V} (hcσ : cσ ∈ X) (hρ : ρ ∈ X) (hssub : cσ ⊂ ρ) :
    ∃ u ∈ ρ, u ∉ cσ ∧ ∀ η ∈ X, η ⊆ ρ → Disjoint η cσ →
      ∃ η' ∈ X, η' ⊆ ρ ∧ Disjoint η' cσ ∧ η ⊆ η' ∧ u ∈ η' := by
  classical
  obtain ⟨e, he⟩ := exists_coordEquiv hρ
  obtain ⟨fσ, hfσ⟩ := (he cσ hssub.subset).mp hcσ
  have hi₀ : ∃ i₀ : Fin (X.cubeDim ρ), fσ i₀ ≠ none := by
    by_contra hall; push Not at hall
    have hsub : ρ ⊆ cσ := fun x hx ↦ by
      change x ∈ (cσ : Set V); rw [hfσ]; exact ⟨hx, fun i b hb ↦ by simp [hall i] at hb⟩
    exact hssub.not_subset hsub
  let y_opp : Fin (X.cubeDim ρ) → Bool := fun i ↦
    match fσ i with
    | some b => !b
    | none => false
  let u : V := (e.symm y_opp).1
  have huρ : u ∈ ρ := (e.symm y_opp).2
  have hu_not : u ∉ cσ := fun huc ↦ by
    obtain ⟨i₀, hi₀⟩ := hi₀
    obtain ⟨b₀, hb₀⟩ := Option.ne_none_iff_exists'.mp hi₀
    have huc' : u ∈ (cσ : Set V) := huc; rw [hfσ] at huc'
    have h1 := huc'.choose_spec i₀ b₀ hb₀
    have h2 : e ⟨u, huρ⟩ i₀ = !b₀ := by
      have : e ⟨u, huρ⟩ = y_opp := e.apply_symm_apply y_opp
      rw [this]; dsimp only [y_opp]; rw [hb₀]
    rw [h2] at h1; cases b₀ <;> simp at h1
  refine ⟨u, huρ, hu_not, fun η hη hηρ hdis ↦ ?_⟩
  obtain ⟨g, hg⟩ := (he η hηρ).mp hη
  have hsep : ∃ i₁ : Fin (X.cubeDim ρ), ∃ b₁ : Bool,
      fσ i₁ = some b₁ ∧ g i₁ = some (!b₁) := by
    by_contra hnone; push Not at hnone
    let z : Fin (X.cubeDim ρ) → Bool := fun i ↦
      match fσ i, g i with
      | some b, _ => b
      | none, some b => b
      | none, none => false
    let w : V := (e.symm z).1
    have hwρ : w ∈ ρ := (e.symm z).2
    have hwc : w ∈ cσ := by
      change w ∈ (cσ : Set V); rw [hfσ]
      refine ⟨hwρ, fun i b hb ↦ ?_⟩
      have hew : e ⟨w, hwρ⟩ = z := e.apply_symm_apply z
      rw [hew]; dsimp only [z]; rw [hb]
    have hwη : w ∈ η := by
      change w ∈ (η : Set V); rw [hg]
      refine ⟨hwρ, fun i b hb ↦ ?_⟩
      have hew : e ⟨w, hwρ⟩ = z := e.apply_symm_apply z
      rw [hew]; dsimp only [z]
      cases hf : fσ i with
      | none => rw [hb]
      | some b₁ =>
        by_cases hb_eq : b = b₁
        · subst hb_eq; rfl
        · have hbnot : b = !b₁ := by cases b <;> cases b₁ <;> simp_all
          exact absurd (hbnot ▸ hb) (hnone i b₁ hf)
    exact Finset.disjoint_left.mp hdis hwη hwc
  obtain ⟨i₁, b₁, hf₁, hg₁⟩ := hsep
  let h : Fin (X.cubeDim ρ) → Option Bool := fun i ↦ if i = i₁ then some (!b₁) else none
  obtain ⟨η', hη'ρ, hη'X, hη'mem⟩ := subcube_mem_of_subset he h
  refine ⟨η', hη'X, hη'ρ, Finset.disjoint_left.mpr fun x hxη' hxc ↦ ?_,
    fun x hxη ↦ (hη'mem x).mpr ⟨hηρ hxη, fun i b hb ↦ ?_⟩,
    (hη'mem u).mpr ⟨huρ, fun i b hb ↦ ?_⟩⟩
  · have hx' := (hη'mem x).mp hxη'
    have hxc' : x ∈ (cσ : Set V) := hxc; rw [hfσ] at hxc'
    have h1 := hx'.2 i₁ (!b₁) (by simp [h])
    have h2 := hxc'.choose_spec i₁ b₁ hf₁
    rw [h1] at h2; cases b₁ <;> simp at h2
  · by_cases hi : i = i₁
    · subst hi; simp only [h, ↓reduceIte, Option.mem_def, Option.some.injEq] at hb
      have hx' : x ∈ (η : Set V) := hxη; rw [hg] at hx'
      exact (hx'.choose_spec i (!b₁) hg₁).trans hb
    · simp [h, hi] at hb
  · by_cases hi : i = i₁
    · subst hi; simp only [h, ↓reduceIte, Option.mem_def, Option.some.injEq] at hb
      have heu : e ⟨u, huρ⟩ = y_opp := e.apply_symm_apply y_opp
      rw [heu]; dsimp only [y_opp]; rw [hf₁]; exact hb
    · simp [h, hi] at hb

/-! #### Stage 3a: `|lk''(σ, Th_α(X))| ≃ₕ |ZHat.thickening αZ|` -/

private def outerSub (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α) (S : Set (Finset V)) :
    PreAbstractSimplicialComplex { w : Y //
      ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∉ (X.minCubeOfThickening hσ).1 } where
  faces := { τ | τ ∈ X.thickeningLinkOuter α hσ ∧
    ∃ ρ ∈ S, ρ ∈ X ∧ (X.minCubeOfThickening hσ).1 ⊂ ρ ∧ ∀ w ∈ τ, α w.1 ∈ ρ }
  isRelLowerSet_faces := fun {_} ⟨hτ, ρ, hρS, hρX, hsub, hall⟩ ↦
    ⟨((X.thickeningLinkOuter α hσ).isRelLowerSet_faces hτ).1,
      fun _ hle hne ↦ ⟨((X.thickeningLinkOuter α hσ).isRelLowerSet_faces hτ).2 hle hne,
        ρ, hρS, hρX, hsub, fun w hw ↦ hall w (hle hw)⟩⟩

private def zThSub [DecidableEq V] (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α) (S : Set (Finset V)) :
    PreAbstractSimplicialComplex { w : Y //
      ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∉ (X.minCubeOfThickening hσ).1 } where
  faces := { τ | τ.Nonempty ∧
    ∃ ρ ∈ S, ρ ∈ X ∧ (X.minCubeOfThickening hσ).1 ⊂ ρ ∧
      ∃ η ∈ X.outerCubeComplex (X.minCubeOfThickening hσ).1,
        (∀ v ∈ η, v.1 ∈ ρ) ∧ ∀ w ∈ τ, X.outerProj α hσ w ∈ η }
  isRelLowerSet_faces := fun {_} ⟨hne, ρ, hρS, hρX, hsub, η, hη, hηρ, hall⟩ ↦
    ⟨hne, fun _ hle hne' ↦ ⟨hne', ρ, hρS, hρX, hsub, η, hη, hηρ, fun w hw ↦ hall w (hle hw)⟩⟩

private lemma zThSub_le_outerSub [DecidableEq V] (X : AbstractCubeComplex V) (α : Y → V)
    {σ : Finset Y} (hσ : σ ∈ X.thickening α) (S : Set (Finset V)) :
    zThSub X α hσ S ≤ outerSub X α hσ S := by
  rintro τ ⟨hne, ρ, hρS, hρX, hsub, η, _, hηρ, hall⟩
  refine ⟨mem_thickeningLinkOuter_iff_exists_cube.mpr
      ⟨hne, ρ, hρX, hsub, fun w hw ↦ hηρ _ (hall w hw)⟩,
    ρ, hρS, hρX, hsub, fun w hw ↦ hηρ _ (hall w hw)⟩

private def outerCubeSub (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α) (ρ : Finset V) :
    PreAbstractSimplicialComplex { w : Y //
      ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∉ (X.minCubeOfThickening hσ).1 } where
  faces := { τ | τ ∈ X.thickeningLinkOuter α hσ ∧ ∀ w ∈ τ, α w.1 ∈ ρ }
  isRelLowerSet_faces := fun {_} ⟨hτ, hall⟩ ↦
    ⟨((X.thickeningLinkOuter α hσ).isRelLowerSet_faces hτ).1,
      fun _ hle hne ↦ ⟨((X.thickeningLinkOuter α hσ).isRelLowerSet_faces hτ).2 hle hne,
        fun w hw ↦ hall w (hle hw)⟩⟩

private def zThCubeSub [DecidableEq V] (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α) (ρ : Finset V) :
    PreAbstractSimplicialComplex { w : Y //
      ({w} : Finset Y) ∈ (X.thickening α).toPreAbstractSimplicialComplex.link σ ∧
        α w ∉ (X.minCubeOfThickening hσ).1 } where
  faces := { τ | τ.Nonempty ∧ ∃ η ∈ X.outerCubeComplex (X.minCubeOfThickening hσ).1,
    (∀ v ∈ η, v.1 ∈ ρ) ∧ ∀ w ∈ τ, X.outerProj α hσ w ∈ η }
  isRelLowerSet_faces := fun {_} ⟨hne, η, hη, hηρ, hall⟩ ↦
    ⟨hne, fun _ hle hne' ↦ ⟨hne', η, hη, hηρ, fun w hw ↦ hall w (hle hw)⟩⟩

private lemma outerSub_insert_eq (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α) (S : Set (Finset V)) {ρ : Finset V}
    (hρ : ρ ∈ X) (hcσρ : (X.minCubeOfThickening hσ).1 ⊂ ρ) :
    outerSub X α hσ (insert ρ S) = outerSub X α hσ S ⊔ outerCubeSub X α hσ ρ := by
  ext τ
  change τ ∈ outerSub X α hσ (insert ρ S) ↔
    τ ∈ outerSub X α hσ S ∨ τ ∈ outerCubeSub X α hσ ρ
  constructor
  · rintro ⟨hτ, ρ', (rfl | hρ'S), hρ'X, hsub', hall⟩
    · exact Or.inr ⟨hτ, hall⟩
    · exact Or.inl ⟨hτ, ρ', hρ'S, hρ'X, hsub', hall⟩
  · rintro (⟨hτ, ρ', hρ'S, hρ'X, hsub', hall⟩ | ⟨hτ, hall⟩)
    · exact ⟨hτ, ρ', Or.inr hρ'S, hρ'X, hsub', hall⟩
    · exact ⟨hτ, ρ, Or.inl rfl, hρ, hcσρ, hall⟩

private lemma outerSub_inf_eq (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α) (S : Set (Finset V)) {ρ : Finset V}
    (hρ : ρ ∈ X) (hcσρ : (X.minCubeOfThickening hσ).1 ⊂ ρ) (hρS : ρ ∉ S)
    (hdown : ∀ τ ∈ S, ∀ η ∈ X, (X.minCubeOfThickening hσ).1 ⊂ η → η ⊆ τ → η ∈ S) :
    outerSub X α hσ S ⊓ outerCubeSub X α hσ ρ =
      outerSub X α hσ { τ ∈ S | τ ⊂ ρ } := by
  classical
  ext τ
  change (τ ∈ outerSub X α hσ S ∧ τ ∈ outerCubeSub X α hσ ρ) ↔
    τ ∈ outerSub X α hσ { τ ∈ S | τ ⊂ ρ }
  constructor
  · rintro ⟨⟨hτ, ρ', hρ'S, hρ'X, hsub', hall'⟩, ⟨_, hall⟩⟩
    obtain ⟨w, hw⟩ := ((X.thickeningLinkOuter α hσ).isRelLowerSet_faces hτ).1
    have hinter := X.inter_mem hρ'X hρ ⟨α w.1, Finset.mem_inter.mpr ⟨hall' w hw, hall w hw⟩⟩
    have hcσ_inter : (X.minCubeOfThickening hσ).1 ⊂ ρ' ∩ ρ :=
      ⟨Finset.subset_inter hsub'.subset hcσρ.subset,
        fun hsub ↦ w.2.2 (hsub (Finset.mem_inter.mpr ⟨hall' w hw, hall w hw⟩))⟩
    have hinterS : ρ' ∩ ρ ∈ S := hdown ρ' hρ'S (ρ' ∩ ρ) hinter hcσ_inter Finset.inter_subset_left
    have hinter_lt : ρ' ∩ ρ ⊂ ρ :=
      Finset.inter_subset_right.ssubset_of_ne fun heq ↦ hρS (heq ▸ hinterS)
    exact ⟨hτ, ρ' ∩ ρ, ⟨hinterS, hinter_lt⟩, hinter, hcσ_inter,
      fun u hu ↦ Finset.mem_inter.mpr ⟨hall' u hu, hall u hu⟩⟩
  · rintro ⟨hτ, ρ', ⟨hρ'S, hρ'ρ⟩, hρ'X, hsub', hall⟩
    exact ⟨⟨hτ, ρ', hρ'S, hρ'X, hsub', hall⟩,
      ⟨hτ, fun u hu ↦ hρ'ρ.subset (hall u hu)⟩⟩

private lemma zThSub_insert_eq [DecidableEq V] (X : AbstractCubeComplex V) (α : Y → V)
    {σ : Finset Y} (hσ : σ ∈ X.thickening α) (S : Set (Finset V)) {ρ : Finset V}
    (hρ : ρ ∈ X) (hcσρ : (X.minCubeOfThickening hσ).1 ⊂ ρ) :
    zThSub X α hσ (insert ρ S) = zThSub X α hσ S ⊔ zThCubeSub X α hσ ρ := by
  ext τ
  change τ ∈ zThSub X α hσ (insert ρ S) ↔ τ ∈ zThSub X α hσ S ∨ τ ∈ zThCubeSub X α hσ ρ
  constructor
  · rintro ⟨hne, ρ', (rfl | hρ'S), hρ'X, hsub', η, hη, hηρ', hall⟩
    · exact Or.inr ⟨hne, η, hη, hηρ', hall⟩
    · exact Or.inl ⟨hne, ρ', hρ'S, hρ'X, hsub', η, hη, hηρ', hall⟩
  · rintro (⟨hne, ρ', hρ'S, hρ'X, hsub', η, hη, hηρ', hall⟩ | ⟨hne, η, hη, hηρ, hall⟩)
    · exact ⟨hne, ρ', Or.inr hρ'S, hρ'X, hsub', η, hη, hηρ', hall⟩
    · exact ⟨hne, ρ, Or.inl rfl, hρ, hcσρ, η, hη, hηρ, hall⟩

private lemma zThSub_inf_eq [DecidableEq V] (X : AbstractCubeComplex V) (α : Y → V) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α) (S : Set (Finset V)) {ρ : Finset V}
    (hρ : ρ ∈ X) (hcσρ : (X.minCubeOfThickening hσ).1 ⊂ ρ) (hρS : ρ ∉ S)
    (hdown : ∀ τ ∈ S, ∀ η ∈ X, (X.minCubeOfThickening hσ).1 ⊂ η → η ⊆ τ → η ∈ S) :
    zThSub X α hσ S ⊓ zThCubeSub X α hσ ρ = zThSub X α hσ { τ ∈ S | τ ⊂ ρ } := by
  ext τ
  change (τ ∈ zThSub X α hσ S ∧ τ ∈ zThCubeSub X α hσ ρ) ↔ τ ∈ zThSub X α hσ { τ ∈ S | τ ⊂ ρ }
  constructor
  · rintro ⟨⟨hne, ρ', hρ'S, hρ'X, hsub', η₁, hη₁, hη₁ρ', hall₁⟩,
        ⟨_, η₂, hη₂, hη₂ρ, hall₂⟩⟩
    obtain ⟨w, hw⟩ := hne
    have hw_inter : X.outerProj α hσ w ∈ η₁ ∩ η₂ :=
      Finset.mem_inter.mpr ⟨hall₁ w hw, hall₂ w hw⟩
    have hinter_cube := (X.outerCubeComplex (X.minCubeOfThickening hσ).1).inter_mem hη₁ hη₂
      ⟨_, hw_inter⟩
    have hinter := X.inter_mem hρ'X hρ
      ⟨(X.outerProj α hσ w).1, Finset.mem_inter.mpr
        ⟨hη₁ρ' _ (hall₁ w hw), hη₂ρ _ (hall₂ w hw)⟩⟩
    have hcσ_inter : (X.minCubeOfThickening hσ).1 ⊂ ρ' ∩ ρ :=
      ⟨Finset.subset_inter hsub'.subset hcσρ.subset, fun hsub ↦
        w.2.2 (hsub (Finset.mem_inter.mpr ⟨hη₁ρ' _ (hall₁ w hw), hη₂ρ _ (hall₂ w hw)⟩))⟩
    have hinterS : ρ' ∩ ρ ∈ S :=
      hdown ρ' hρ'S (ρ' ∩ ρ) hinter hcσ_inter Finset.inter_subset_left
    have hinter_lt : ρ' ∩ ρ ⊂ ρ :=
      Finset.inter_subset_right.ssubset_of_ne fun heq ↦ hρS (heq ▸ hinterS)
    exact ⟨⟨w, hw⟩, ρ' ∩ ρ, ⟨hinterS, hinter_lt⟩, hinter, hcσ_inter, η₁ ∩ η₂, hinter_cube,
      fun v hv ↦ Finset.mem_inter.mpr
        ⟨hη₁ρ' v (Finset.mem_inter.mp hv).1, hη₂ρ v (Finset.mem_inter.mp hv).2⟩,
      fun u hu ↦ Finset.mem_inter.mpr ⟨hall₁ u hu, hall₂ u hu⟩⟩
  · rintro ⟨hne, ρ', ⟨hρ'S, hρ'ρ⟩, hρ'X, hsub', η, hη, hηρ', hall⟩
    exact ⟨⟨hne, ρ', hρ'S, hρ'X, hsub', η, hη, hηρ', hall⟩,
      ⟨hne, η, hη, fun v hv ↦ hρ'ρ.subset (hηρ' v hv), hall⟩⟩

private lemma zThCubeSub_le_outerCubeSub [DecidableEq V] (X : AbstractCubeComplex V) (α : Y → V)
    {σ : Finset Y} (hσ : σ ∈ X.thickening α) {ρ : Finset V}
    (hρ : ρ ∈ X) (hcσρ : (X.minCubeOfThickening hσ).1 ⊂ ρ) :
    zThCubeSub X α hσ ρ ≤ outerCubeSub X α hσ ρ := by
  rintro τ ⟨hne, _, _, hηρ, hall⟩
  exact ⟨mem_thickeningLinkOuter_iff_exists_cube.mpr
    ⟨hne, ρ, hρ, hcσρ, fun w hw ↦ hηρ _ (hall w hw)⟩, fun w hw ↦ hηρ _ (hall w hw)⟩

private lemma isCone_outerCubeSub (X : AbstractCubeComplex V) {α : Y → V}
    (hα : Function.Surjective α) {σ : Finset Y} (hσ : σ ∈ X.thickening α)
    {ρ : Finset V} (hρ : ρ ∈ X) (hcσρ : (X.minCubeOfThickening hσ).1 ⊂ ρ) :
    ∃ w₀, (outerCubeSub X α hσ ρ).IsCone w₀ := by
  obtain ⟨u, huρ, hu_not, _⟩ :=
    exists_opposite_and_extend_subcube (X.minCubeOfThickening hσ).2 hρ hcσρ
  obtain ⟨v, hw₀⟩ := X.outerProj_surjective hα hσ ⟨u, hu_not, ρ, hρ, hcσρ, huρ⟩
  have hwu : α v.1 = u := congrArg Subtype.val hw₀
  refine ⟨v, ⟨⟨(X.thickeningLinkOuter α hσ).singleton_mem v, fun x hx ↦ by
      rw [Finset.mem_singleton.mp hx, hwu]; exact huρ⟩,
    fun τ ⟨_, hall⟩ ↦ ⟨mem_thickeningLinkOuter_iff_exists_cube.mpr
      ⟨Finset.insert_nonempty v τ, ρ, hρ, hcσρ, fun w hw ↦ ?_⟩, fun w hw ↦ ?_⟩⟩⟩
  · rcases Finset.mem_insert.mp hw with rfl | hwτ
    · rw [hwu]; exact huρ
    · exact hall w hwτ
  · rcases Finset.mem_insert.mp hw with rfl | hwτ
    · rw [hwu]; exact huρ
    · exact hall w hwτ

private lemma isCone_zThCubeSub [DecidableEq V] (X : AbstractCubeComplex V) {α : Y → V}
    (hα : Function.Surjective α) {σ : Finset Y} (hσ : σ ∈ X.thickening α)
    {ρ : Finset V} (hρ : ρ ∈ X) (hcσρ : (X.minCubeOfThickening hσ).1 ⊂ ρ) :
    ∃ w₀, (zThCubeSub X α hσ ρ).IsCone w₀ := by
  obtain ⟨u, huρ, hu_not, hext⟩ :=
    exists_opposite_and_extend_subcube (X.minCubeOfThickening hσ).2 hρ hcσρ
  obtain ⟨v₀, hw₀⟩ := X.outerProj_surjective hα hσ ⟨u, hu_not, ρ, hρ, hcσρ, huρ⟩
  let uHat := X.outerProj α hσ v₀
  have huHat : uHat = ⟨u, hu_not, ρ, hρ, hcσρ, huρ⟩ := hw₀
  refine ⟨v₀, ⟨⟨Finset.singleton_nonempty v₀, {uHat},
      (X.outerCubeComplex (X.minCubeOfThickening hσ).1).singleton_mem uHat,
      fun z hz ↦ by rw [Finset.mem_singleton.mp hz, huHat]; exact huρ,
      fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; exact Finset.mem_singleton_self _⟩,
    fun τ ⟨hne, η, hη, hηρ, hall⟩ ↦ ?_⟩⟩
  obtain ⟨η', hη'X, hη'ρ, hη'dis, hη_sub, hu_mem⟩ := hext (η.image Subtype.val) hη.2.1
    (Finset.image_subset_iff.mpr hηρ)
    (Finset.disjoint_left.mpr fun x hx hxc ↦ by
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx; exact z.2.1 hxc)
  let mkHat : ∀ x : V, x ∈ η' →
      { v : V // v ∉ (X.minCubeOfThickening hσ).1 ∧
        ∃ ρ' ∈ X, (X.minCubeOfThickening hσ).1 ⊂ ρ' ∧ v ∈ ρ' } :=
    fun x hx ↦ ⟨x, fun hxc ↦ Finset.disjoint_left.mp hη'dis hx hxc, ρ, hρ, hcσρ, hη'ρ hx⟩
  let η'Hat : Finset { v : V // v ∉ (X.minCubeOfThickening hσ).1 ∧
      ∃ ρ' ∈ X, (X.minCubeOfThickening hσ).1 ⊂ ρ' ∧ v ∈ ρ' } :=
    η'.attach.image fun ⟨x, hx⟩ ↦ mkHat x hx
  have hη'img : η'Hat.image Subtype.val = η' := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨⟨y, hy⟩, _, heq⟩ := Finset.mem_image.mp hv
      rw [← heq]; exact hy
    · intro hx
      exact Finset.mem_image.mpr ⟨mkHat x hx,
        Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  have hη'Hat : η'Hat ∈ X.outerCubeComplex (X.minCubeOfThickening hσ).1 :=
    ⟨Finset.image_nonempty.mpr (Finset.attach_nonempty_iff.mpr (X.nonempty_of_mem hη'X)),
      hη'img ▸ hη'X, ρ, hρ, hcσρ, fun z hz ↦ by
        obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hz; exact hη'ρ hx⟩
  refine ⟨Finset.insert_nonempty v₀ τ, η'Hat, hη'Hat,
    fun z hz ↦ by obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hz; exact hη'ρ hx,
    fun w hw ↦ ?_⟩
  rcases Finset.mem_insert.mp hw with rfl | hwτ
  · refine Finset.mem_image.mpr ⟨⟨u, hu_mem⟩, Finset.mem_attach _ _, Subtype.ext ?_⟩
    exact (congrArg Subtype.val hw₀).symm
  · have hmem : (X.outerProj α hσ w).1 ∈ η' := hη_sub (Finset.mem_image_of_mem _ (hall w hwτ))
    exact Finset.mem_image.mpr ⟨⟨_, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

private lemma zThSub_equiv_outerSub_aux [DecidableEq V] (X : AbstractCubeComplex V)
    {α : Y → V} (hα : Function.Surjective α) {σ : Finset Y} (hσ : σ ∈ X.thickening α) :
    ∀ (n : ℕ) (S : Finset (Finset V)),
      S.card ≤ n → (∀ ρ ∈ S, ρ ∈ X ∧ (X.minCubeOfThickening hσ).1 ⊂ ρ) →
      (∀ τ ∈ S, ∀ η ∈ X, (X.minCubeOfThickening hσ).1 ⊂ η → η ⊆ τ → η ∈ S) →
      ∃ e : (zThSub X α hσ (S : Set (Finset V))).Realization ≃ₕ
          (outerSub X α hσ (S : Set (Finset V))).Realization,
        e.toFun = PreAbstractSimplicialComplex.inclusion (zThSub_le_outerSub X α hσ S) := by
  have isEmpty_zTh : IsEmpty (zThSub X α hσ (∅ : Set (Finset V))).Realization :=
    ⟨fun x ↦ let ⟨_, _, h, _⟩ := x.2; h⟩
  have isEmpty_outer : IsEmpty (outerSub X α hσ (∅ : Set (Finset V))).Realization :=
    ⟨fun x ↦ let ⟨_, _, h, _⟩ := x.2; h⟩
  intro n
  induction n with
  | zero =>
    intro S hcard _ _
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rw [Finset.coe_empty]
    exact ⟨PreAbstractSimplicialComplex.Realization.homotopyEquivOfIsEmpty _,
      PreAbstractSimplicialComplex.Realization.homotopyEquivOfIsEmpty_toFun _⟩
  | succ n ih =>
    intro S hcard hSX hdown
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · rw [Finset.coe_empty]
      exact ⟨PreAbstractSimplicialComplex.Realization.homotopyEquivOfIsEmpty _,
        PreAbstractSimplicialComplex.Realization.homotopyEquivOfIsEmpty_toFun _⟩
    · obtain ⟨ρ, hρS, hρmax⟩ := Finset.exists_max_image S Finset.card hSne
      obtain ⟨hρX, hcσρ⟩ := hSX ρ hρS
      let S' : Finset (Finset V) := S.erase ρ
      have hρS' : ρ ∉ S' := Finset.notMem_erase ρ S
      have hS'lt : S'.card < S.card := Finset.card_erase_lt_of_mem hρS
      have hS'card : S'.card ≤ n := by omega
      have hS'X : ∀ τ ∈ S', τ ∈ X ∧ (X.minCubeOfThickening hσ).1 ⊂ τ :=
        fun τ hτ ↦ hSX τ (Finset.mem_of_mem_erase hτ)
      have hdown' : ∀ τ ∈ S', ∀ η ∈ X, (X.minCubeOfThickening hσ).1 ⊂ η → η ⊆ τ → η ∈ S' :=
        fun τ hτ η hηX hsub hητ ↦ Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hτ).1
          (Finset.eq_of_subset_of_card_le (heq ▸ hητ) (hρmax τ (Finset.mem_of_mem_erase hτ))).symm,
          hdown τ (Finset.mem_of_mem_erase hτ) η hηX hsub hητ⟩
      let Bd : Finset (Finset V) := S.filter fun τ ↦ τ ⊂ ρ
      have hBd_eq : (Bd : Set (Finset V)) = { τ ∈ (S' : Set (Finset V)) | τ ⊂ ρ } := by
        ext τ; simp only [Bd, S', Finset.mem_coe, Finset.mem_filter, Finset.mem_erase,
          Set.mem_ofPred_eq]
        exact ⟨fun ⟨hτS, hτ⟩ ↦ ⟨⟨hτ.ne, hτS⟩, hτ⟩, fun ⟨⟨_, hτS⟩, hτ⟩ ↦ ⟨hτS, hτ⟩⟩
      have hBd_sub : Bd ⊆ S' := fun τ hτ ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hτ).2.ne, (Finset.mem_filter.mp hτ).1⟩
      obtain ⟨eA, heA⟩ := ih S' hS'card hS'X hdown'
      obtain ⟨eAB0, heAB0⟩ := ih Bd ((Finset.card_le_card hBd_sub).trans hS'card)
        (fun τ hτ ↦ hSX τ (Finset.mem_filter.mp hτ).1)
        (fun τ hτ η hηX hsub hητ ↦ Finset.mem_filter.mpr
          ⟨hdown τ (Finset.mem_filter.mp hτ).1 η hηX hsub hητ,
            hητ.trans_ssubset (Finset.mem_filter.mp hτ).2⟩)
      have hS_ins : (S : Set (Finset V)) = insert ρ (S' : Set (Finset V)) := by
        ext τ; simp [S', hρS]
      have hz_sup := hS_ins ▸ zThSub_insert_eq X α hσ (S' : Set (Finset V)) hρX hcσρ
      have hz_inf := zThSub_inf_eq X α hσ (S' : Set (Finset V)) hρX hcσρ hρS' hdown'
      have ho_sup := hS_ins ▸ outerSub_insert_eq X α hσ (S' : Set (Finset V)) hρX hcσρ
      have ho_inf := outerSub_inf_eq X α hσ (S' : Set (Finset V)) hρX hcσρ hρS' hdown'
      let A := zThSub X α hσ (S' : Set (Finset V))
      let B := zThCubeSub X α hσ ρ
      let A' := outerSub X α hσ (S' : Set (Finset V))
      let B' := outerCubeSub X α hσ ρ
      let pZ : (A ⊔ B).Realization ≃ₜ (zThSub X α hσ (S : Set (Finset V))).Realization :=
        PreAbstractSimplicialComplex.Realization.cast hz_sup.symm
      let pO : (A' ⊔ B').Realization ≃ₜ (outerSub X α hσ (S : Set (Finset V))).Realization :=
        PreAbstractSimplicialComplex.Realization.cast ho_sup.symm
      let pZInf : (A ⊓ B).Realization ≃ₜ (zThSub X α hσ (Bd : Set (Finset V))).Realization :=
        PreAbstractSimplicialComplex.Realization.cast (by rw [hz_inf, hBd_eq])
      let pOInf : (A' ⊓ B').Realization ≃ₜ (outerSub X α hσ (Bd : Set (Finset V))).Realization :=
        PreAbstractSimplicialComplex.Realization.cast (by rw [ho_inf, hBd_eq])
      let F_sup : C((A ⊔ B).Realization, (A' ⊔ B').Realization) :=
        (ContinuousMap.mk pO.symm pO.symm.continuous).comp
          ((PreAbstractSimplicialComplex.inclusion (zThSub_le_outerSub X α hσ S)).comp
            (ContinuousMap.mk pZ pZ.continuous))
      have hB_con : ContractibleSpace B.Realization :=
        let ⟨_, hw⟩ := isCone_zThCubeSub X hα hσ hρX hcσρ
        PreAbstractSimplicialComplex.Realization.contractibleSpace_of_isCone hw
      have hB'_con : ContractibleSpace B'.Realization :=
        let ⟨_, hw⟩ := isCone_outerCubeSub X hα hσ hρX hcσρ
        PreAbstractSimplicialComplex.Realization.contractibleSpace_of_isCone hw
      let eB := PreAbstractSimplicialComplex.Realization.homotopyEquivOfContractible
        (PreAbstractSimplicialComplex.inclusion (zThCubeSub_le_outerCubeSub X α hσ hρX hcσρ))
      let eAB : (A ⊓ B).Realization ≃ₕ (A' ⊓ B').Realization :=
        (pZInf.toHomotopyEquiv.trans eAB0).trans pOInf.symm.toHomotopyEquiv
      have hA_eq : F_sup.comp (PreAbstractSimplicialComplex.inclusion le_sup_left) =
          (PreAbstractSimplicialComplex.inclusion le_sup_left).comp eA.toFun := by
        refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
        have h1 := congrArg (fun φ ↦ (φ x).1) heA
        change (pO.symm (PreAbstractSimplicialComplex.inclusion (zThSub_le_outerSub X α hσ S)
          (pZ (PreAbstractSimplicialComplex.inclusion le_sup_left x)))).1 = (eA.toFun x).1
        rw [PreAbstractSimplicialComplex.Realization.cast_symm_apply_val]
        change (pZ (PreAbstractSimplicialComplex.inclusion le_sup_left x)).1 = (eA.toFun x).1
        rw [PreAbstractSimplicialComplex.Realization.cast_apply_val]
        exact h1.symm
      have hB_eq : F_sup.comp (PreAbstractSimplicialComplex.inclusion le_sup_right) =
          (PreAbstractSimplicialComplex.inclusion le_sup_right).comp eB.toFun := by
        refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
        change (pO.symm (PreAbstractSimplicialComplex.inclusion (zThSub_le_outerSub X α hσ S)
          (pZ (PreAbstractSimplicialComplex.inclusion le_sup_right x)))).1 = (eB.toFun x).1
        rw [PreAbstractSimplicialComplex.Realization.cast_symm_apply_val,
          PreAbstractSimplicialComplex.Realization.homotopyEquivOfContractible_toFun]
        change (pZ (PreAbstractSimplicialComplex.inclusion le_sup_right x)).1 = x.1
        rw [PreAbstractSimplicialComplex.Realization.cast_apply_val]
        rfl
      have hAB_l : eA.toFun.comp (PreAbstractSimplicialComplex.inclusion inf_le_left) =
          (PreAbstractSimplicialComplex.inclusion inf_le_left).comp eAB.toFun := by
        refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
        have h1 := congrArg
          (fun φ ↦ (φ (PreAbstractSimplicialComplex.inclusion inf_le_left x)).1) heA
        have h2 := congrArg (fun φ ↦ (φ (pZInf x)).1) heAB0
        have heAB_val : (eAB.toFun x).1 = (pOInf.symm (eAB0.toFun (pZInf x))).1 := rfl
        change (eA.toFun (PreAbstractSimplicialComplex.inclusion inf_le_left x)).1 =
          (eAB.toFun x).1
        rw [heAB_val, PreAbstractSimplicialComplex.Realization.cast_symm_apply_val, h1, h2]
        exact (PreAbstractSimplicialComplex.Realization.cast_apply_val _ x).symm
      have hAB_r : eB.toFun.comp (PreAbstractSimplicialComplex.inclusion inf_le_right) =
          (PreAbstractSimplicialComplex.inclusion inf_le_right).comp eAB.toFun := by
        refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
        have h2 := congrArg (fun φ ↦ (φ (pZInf x)).1) heAB0
        have heAB_val : (eAB.toFun x).1 = (pOInf.symm (eAB0.toFun (pZInf x))).1 := rfl
        change (eB.toFun (PreAbstractSimplicialComplex.inclusion inf_le_right x)).1 =
          (eAB.toFun x).1
        rw [heAB_val, PreAbstractSimplicialComplex.Realization.cast_symm_apply_val,
          PreAbstractSimplicialComplex.Realization.homotopyEquivOfContractible_toFun, h2]
        exact (PreAbstractSimplicialComplex.Realization.cast_apply_val _ x).symm
      obtain ⟨eSup, heSup⟩ := PreAbstractSimplicialComplex.Realization.homotopyEquiv_of_sup_inf
        A B A' B' F_sup eA eB eAB hA_eq hB_eq hAB_l hAB_r
      refine ⟨(pZ.symm.toHomotopyEquiv.trans eSup).trans pO.toHomotopyEquiv,
        ContinuousMap.ext fun x ↦ Subtype.ext ?_⟩
      have h1 := congrArg (fun φ ↦ (φ (pZ.symm x)).1) heSup
      have htr : (((pZ.symm.toHomotopyEquiv.trans eSup).trans pO.toHomotopyEquiv).toFun x).1 =
          (pO (eSup.toFun (pZ.symm x))).1 := rfl
      rw [htr, PreAbstractSimplicialComplex.Realization.cast_apply_val, h1]
      change (pO.symm (PreAbstractSimplicialComplex.inclusion (zThSub_le_outerSub X α hσ S)
        (pZ (pZ.symm x)))).1 = _
      rw [PreAbstractSimplicialComplex.Realization.cast_symm_apply_val, pZ.apply_symm_apply]

/-- **Outer-link to outer-projection thickening equivalence**: for finite `V` and surjective
`α : Y → V`, the geometric realization of the outer link `lk''(σ, Th_α(X))` is homotopy equivalent
to the realization of the outer-projection thickening
`Th_{outerProj}((X.outerCubeComplex □_σ).barycentricSubdivision)`. -/
def outerRealizationHomotopyEquivZHatThickening [Finite V] [DecidableEq V]
    (X : AbstractCubeComplex V) {α : Y → V} (hα : Function.Surjective α) {σ : Finset Y}
    (hσ : σ ∈ X.thickening α) :
    (X.thickeningLinkOuter α hσ).Realization ≃ₕ
      ((X.outerCubeComplex (X.minCubeOfThickening hσ).1).thickening
        (X.outerProj α hσ)).Realization := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S_all : Finset (Finset V) :=
    Finset.univ.filter fun ρ ↦ ρ ∈ X ∧ (X.minCubeOfThickening hσ).1 ⊂ ρ
  have hS_mem : ∀ ρ : Finset V, ρ ∈ S_all ↔ ρ ∈ X ∧ (X.minCubeOfThickening hσ).1 ⊂ ρ := by
    intro ρ; simp [S_all]
  let e := (zThSub_equiv_outerSub_aux X hα hσ S_all.card S_all le_rfl
    (fun ρ hρ ↦ (hS_mem ρ).mp hρ)
    (fun τ _ η hη hsub _ ↦ (hS_mem η).mpr ⟨hη, hsub⟩)).choose
  have hz_eq : zThSub X α hσ (S_all : Set (Finset V)) =
      ((X.outerCubeComplex (X.minCubeOfThickening hσ).1).thickening
        (X.outerProj α hσ)).toPreAbstractSimplicialComplex := by
    ext τ
    change τ ∈ zThSub X α hσ (S_all : Set (Finset V)) ↔
      τ ∈ (X.outerCubeComplex (X.minCubeOfThickening hσ).1).thickening (X.outerProj α hσ)
    rw [mem_thickening_iff]
    constructor
    · rintro ⟨hne, _, _, _, _, η, hη, _, hall⟩; exact ⟨hne, η, hη, hall⟩
    · rintro ⟨hne, η, hη, hall⟩
      obtain ⟨ρ, hρ, hcσρ, hηρ⟩ := hη.2.2
      exact ⟨hne, ρ, Finset.mem_coe.mpr ((hS_mem ρ).mpr ⟨hρ, hcσρ⟩),
        hρ, hcσρ, η, hη, hηρ, hall⟩
  have ho_eq : outerSub X α hσ (S_all : Set (Finset V)) =
      (X.thickeningLinkOuter α hσ).toPreAbstractSimplicialComplex := by
    ext τ
    change τ ∈ outerSub X α hσ (S_all : Set (Finset V)) ↔ τ ∈ X.thickeningLinkOuter α hσ
    constructor
    · rintro ⟨hτ, _⟩; exact hτ
    · intro hτ
      obtain ⟨_, ρ, hρ, hcσρ, hall⟩ := mem_thickeningLinkOuter_iff_exists_cube.mp hτ
      exact ⟨hτ, ρ, Finset.mem_coe.mpr ((hS_mem ρ).mpr ⟨hρ, hcσρ⟩), hρ, hcσρ, hall⟩
  let eZ : ((X.outerCubeComplex (X.minCubeOfThickening hσ).1).thickening
      (X.outerProj α hσ)).Realization ≃ₜ (zThSub X α hσ (S_all : Set (Finset V))).Realization :=
    (PreAbstractSimplicialComplex.Realization.homeomorphAbstract _).symm.trans
      (PreAbstractSimplicialComplex.Realization.cast hz_eq.symm)
  let eO : (outerSub X α hσ (S_all : Set (Finset V))).Realization ≃ₜ
      (X.thickeningLinkOuter α hσ).Realization :=
    (PreAbstractSimplicialComplex.Realization.cast ho_eq).trans
      (PreAbstractSimplicialComplex.Realization.homeomorphAbstract _)
  exact ((eZ.toHomotopyEquiv.trans e).trans eO.toHomotopyEquiv).symm


end OuterLinkHomotopy

end AbstractCubeComplex

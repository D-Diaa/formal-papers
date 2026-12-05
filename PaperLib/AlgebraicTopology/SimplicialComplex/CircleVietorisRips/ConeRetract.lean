/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CircleVietorisRips.CyclicPowerGraph

import PaperLib.AlgebraicTopology.DiscreteMorse.LexicographicMatching
import PaperLib.AlgebraicTopology.SimplicialComplex.Domination
import PaperLib.AlgebraicTopology.SimplicialComplex.EdgeCollapse
import PaperLib.AlgebraicTopology.Sphere.UnreducedSuspension
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.Topology.Homotopy.Quotient

/-!
# Edge-Addition Stability via Contractible Common-Neighborhood Cone Retractions

This module proves that adjoining a single edge `{u, v}` to a finite simple graph `G` preserves the
homotopy type of the geometric realization of its clique complex `|Cl(G)|` whenever the common
neighborhood `N_G(u) ∩ N_G(v)` has contractible clique complex realization, via a cone-attaching
deformation retraction and dominated-edge/dominated-vertex collapses, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.CircleVietorisRips.homotopyEquiv_inclusion_of_contractible_commonNeighborhood`:
  adjoining a single edge whose common neighborhood has contractible clique complex induces a
  homotopy equivalence `|Cl(G)| ≃ₕ |Cl(G')|` whose forward map is the canonical simplicial
  inclusion.

## References

* M. Adamaszek, H. Adams, *The Vietoris–Rips complexes of a circle*, Pacific Journal of
  Mathematics **290** (2017), 1–40, `doi:10.2140/pjm.2017.290.1`.
-/

public section

noncomputable section

open Set Topology TauCeti TauCeti.SetLike
open PreAbstractSimplicialComplex (SimplicialMap)
open AbstractSimplicialComplex (Realization)
open scoped ContinuousMap

local notation "I" => unitInterval

namespace PaperLib.CircleVietorisRips

section ConeRetract

private lemma continuous_of_isClosed_union {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S₁ S₂ : Set X} (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂) (huniv : S₁ ∪ S₂ = Set.univ)
    {f : X → Y} (h1 : Continuous (f ∘ (Subtype.val : S₁ → X)))
    (h2 : Continuous (f ∘ (Subtype.val : S₂ → X))) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro U hU
  have heq : f ⁻¹' U = Subtype.val '' ((f ∘ (Subtype.val : S₁ → X)) ⁻¹' U) ∪
      Subtype.val '' ((f ∘ (Subtype.val : S₂ → X)) ⁻¹' U) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Function.comp_apply,
      Subtype.exists, exists_and_right, exists_eq_right]
    have hx : x ∈ S₁ ∪ S₂ := huniv ▸ Set.mem_univ x
    rcases hx with h | h <;> constructor
    · exact fun hxU ↦ Or.inl ⟨h, hxU⟩
    · rintro (⟨_, hxU⟩ | ⟨_, hxU⟩) <;> exact hxU
    · exact fun hxU ↦ Or.inr ⟨h, hxU⟩
    · rintro (⟨_, hxU⟩ | ⟨_, hxU⟩) <;> exact hxU
  rw [heq]
  exact (hS₁.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
      (hU.preimage h1)).union
    (hS₂.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
      (hU.preimage h2))

private def glueClosedId {X : Type*} [TopologicalSpace X] {S₁ S₂ : Set X}
    [DecidablePred (· ∈ S₁)]
    (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂) (huniv : S₁ ∪ S₂ = Set.univ)
    (g : C(S₂, X)) (hg : ∀ z ∈ S₁ ∩ S₂, ∀ hz : z ∈ S₂, g ⟨z, hz⟩ = z) : C(X, X) where
  toFun z := if hz : z ∈ S₁ then z else g ⟨z, (huniv ▸ Set.mem_univ z).resolve_left hz⟩
  continuous_toFun := by
    refine continuous_of_isClosed_union hS₁ hS₂ huniv ?_ ?_
    · have h1 : (fun z ↦ if hz : z ∈ S₁ then z else
          g ⟨z, (huniv ▸ Set.mem_univ z).resolve_left hz⟩) ∘ (Subtype.val : S₁ → X) =
          Subtype.val := funext fun ⟨z, hz⟩ ↦ dite_eq_left_iff.mpr fun h ↦ absurd hz h
      rw [h1]; exact continuous_subtype_val
    · have h2 : (fun z ↦ if hz : z ∈ S₁ then z else
          g ⟨z, (huniv ▸ Set.mem_univ z).resolve_left hz⟩) ∘ (Subtype.val : S₂ → X) = g := by
        ext ⟨z, hz⟩
        change (if hz1 : z ∈ S₁ then z else _) = g ⟨z, hz⟩
        split_ifs with hz1
        · exact (hg z ⟨hz1, hz⟩ hz).symm
        · rfl
      rw [h2]; exact g.continuous

private def glueClosedHomotopy {X : Type*} [TopologicalSpace X] {S₁ S₂ : Set X}
    [DecidablePred (· ∈ S₁)]
    (hS₁ : IsClosed S₁) (hS₂ : IsClosed S₂) (huniv : S₁ ∪ S₂ = Set.univ)
    {F₀ F₁ : C(X, X)} {g₀ g₁ : C(S₂, X)} (H : g₀.Homotopy g₁)
    (hH : ∀ t z, z ∈ S₁ → ∀ hz : z ∈ S₂, H (t, ⟨z, hz⟩) = z)
    (hF₀ : ∀ z, F₀ z = if hz : z ∈ S₁ then z else
      g₀ ⟨z, (huniv ▸ Set.mem_univ z).resolve_left hz⟩)
    (hF₁ : ∀ z, F₁ z = if hz : z ∈ S₁ then z else
      g₁ ⟨z, (huniv ▸ Set.mem_univ z).resolve_left hz⟩) :
    F₀.Homotopy F₁ where
  toFun q := if hz : q.2 ∈ S₁ then q.2 else
    H (q.1, ⟨q.2, (huniv ▸ Set.mem_univ q.2).resolve_left hz⟩)
  continuous_toFun := by
    refine continuous_of_isClosed_union (isClosed_univ.prod hS₁) (isClosed_univ.prod hS₂)
      (by rw [← Set.prod_union, huniv, Set.univ_prod_univ]) ?_ ?_
    · have h1 : (fun q : I × X ↦ if hz : q.2 ∈ S₁ then q.2 else
          H (q.1, ⟨q.2, (huniv ▸ Set.mem_univ q.2).resolve_left hz⟩)) ∘
          (Subtype.val : (Set.univ ×ˢ S₁) → I × X) = fun q ↦ q.1.2 :=
        funext fun ⟨⟨_, z⟩, ⟨_, hz1⟩⟩ ↦ dite_eq_left_iff.mpr fun h ↦ absurd hz1 h
      rw [h1]; exact continuous_snd.comp continuous_subtype_val
    · have h2 : (fun q : I × X ↦ if hz : q.2 ∈ S₁ then q.2 else
          H (q.1, ⟨q.2, (huniv ▸ Set.mem_univ q.2).resolve_left hz⟩)) ∘
          (Subtype.val : (Set.univ ×ˢ S₂) → I × X) = fun q ↦ H (q.1.1, ⟨q.1.2, q.2.2⟩) := by
        ext ⟨⟨t, z⟩, ⟨_, hz2⟩⟩
        change (if hz1 : z ∈ S₁ then z else _) = H (t, ⟨z, hz2⟩)
        split_ifs with hz1
        · exact (hH t z hz1 hz2).symm
        · rfl
      rw [h2]
      exact H.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _))
  map_zero_left z := by
    rw [hF₀ z]
    by_cases hz1 : z ∈ S₁
    · simp [hz1]
    · simp [hz1, H.apply_zero]
  map_one_left z := by
    rw [hF₁ z]
    by_cases hz1 : z ∈ S₁
    · simp [hz1]
    · simp [hz1, H.apply_one]

private lemma mem_cliqueComplex_realization {V : Type*} {G : SimpleGraph V} {f : V →₀ ℝ}
    (h0 : ∀ i, 0 ≤ f i) (hsum : f.sum (fun _ r ↦ r) = 1) (hcl : f.support ∈ G.cliqueComplex) :
    f ∈ (AbstractSimplicialComplex.standardGeometricComplex G.cliqueComplex).space := by
  classical
  rw [AbstractSimplicialComplex.mem_realization_iff]
  refine ⟨f.support, hcl, ?_⟩
  rw [Finset.coe_image]
  exact AbstractSimplicialComplex.mem_standardSimplex_iff.mpr ⟨h0, hsum, Subset.rfl⟩

private def abstractToPreHomeomorph {ι : Type*} (A : AbstractSimplicialComplex ι) :
    A.toPreAbstractSimplicialComplex.Realization ≃ₜ A.Realization :=
  (A.toPreAbstractSimplicialComplex.topRealizationHomeomorph le_rfl).trans
    ((Homeomorph.setCongr (Set.eq_univ_of_forall (s :=
      { x : A.Realization | x.1.support ∈ A.toPreAbstractSimplicialComplex })
      fun x ↦ A.support_mem x)).trans (Homeomorph.Set.univ _))

private lemma abstractToPreHomeomorph_comp_inclusion {ι : Type*} [DecidableEq ι]
    {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) :
    (ContinuousMap.mk (abstractToPreHomeomorph L)
        (abstractToPreHomeomorph L).continuous).comp
        (PreAbstractSimplicialComplex.inclusion hKL) =
      (SimplicialMap.inclusion hKL).realizationMap.comp
        (ContinuousMap.mk (abstractToPreHomeomorph K)
          (abstractToPreHomeomorph K).continuous) := by
  ext x i
  change ((abstractToPreHomeomorph L) ((PreAbstractSimplicialComplex.inclusion hKL) x)).1 i =
    ((SimplicialMap.inclusion hKL).realizationMap ((abstractToPreHomeomorph K) x)).1 i
  rw [SimplicialMap.realizationMap_val, SimplicialMap.coe_inclusion, Finsupp.mapDomain_id]
  dsimp only [abstractToPreHomeomorph]
  simp only [Homeomorph.trans_apply, Homeomorph.Set.univ_apply]
  change ((L.toPreAbstractSimplicialComplex.topRealizationHomeomorph le_rfl
      (PreAbstractSimplicialComplex.inclusion hKL x)).1.1 : ι → ℝ) i =
    ((K.toPreAbstractSimplicialComplex.topRealizationHomeomorph le_rfl x).1.1 : ι → ℝ) i
  rw [L.toPreAbstractSimplicialComplex.topRealizationHomeomorph_val le_rfl _,
    K.toPreAbstractSimplicialComplex.topRealizationHomeomorph_val le_rfl x]
  rfl

private def homotopyEquiv_of_collapsesTo_abstract {ι : Type*} [DecidableEq ι]
    {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L)
    (hcol : PreAbstractSimplicialComplex.CollapsesTo
      L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex) :
    { e : K.Realization ≃ₕ L.Realization //
      e.toFun = (SimplicialMap.inclusion hKL).realizationMap } := by
  let e0 := hcol.homotopyEquiv
  let eK := (abstractToPreHomeomorph K).toHomotopyEquiv
  let eL := (abstractToPreHomeomorph L).toHomotopyEquiv
  let e := (eK.symm.trans e0).trans eL
  have hto : e.toFun = (SimplicialMap.inclusion hKL).realizationMap := by
    ext x i
    have hcomp := congrArg (fun f : C(K.toPreAbstractSimplicialComplex.Realization, L.Realization) ↦
      f ((abstractToPreHomeomorph K).symm x)) (abstractToPreHomeomorph_comp_inclusion hKL)
    have hsimp : (ContinuousMap.mk (abstractToPreHomeomorph K)
        (abstractToPreHomeomorph K).continuous)
        ((abstractToPreHomeomorph K).symm x) = x :=
      (abstractToPreHomeomorph K).apply_symm_apply x
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hsimp] at hcomp
    have hev : e.toFun x =
        abstractToPreHomeomorph L (PreAbstractSimplicialComplex.inclusion hcol.le
          ((abstractToPreHomeomorph K).symm x)) := rfl
    rw [hev]
    exact congrArg (fun z : L.Realization ↦ (z.1 : ι → ℝ) i) hcomp
  exact ⟨⟨(SimplicialMap.inclusion hKL).realizationMap, e.invFun,
    by rw [← hto]; exact e.left_inv, by rw [← hto]; exact e.right_inv⟩, rfl⟩

private def extGraphMinus {V : Type*} (G : SimpleGraph V) (u v : V) :
    SimpleGraph (Option V) where
  Adj x y :=
    match x, y with
    | some a, some b => G.Adj a b
    | none, some b => b = u ∨ b = v ∨ b ∈ G.neighborSet u ∩ G.neighborSet v
    | some a, none => a = u ∨ a = v ∨ a ∈ G.neighborSet u ∩ G.neighborSet v
    | none, none => False
  symm := ⟨fun {x y} h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x h ↦ by cases x <;> first | exact h | exact G.loopless.irrefl _ h⟩

private def extGraphPlus {V : Type*} (G' : SimpleGraph V) (G : SimpleGraph V) (u v : V) :
    SimpleGraph (Option V) where
  Adj x y :=
    match x, y with
    | some a, some b => G'.Adj a b
    | none, some b => b = u ∨ b = v ∨ b ∈ G.neighborSet u ∩ G.neighborSet v
    | some a, none => a = u ∨ a = v ∨ a ∈ G.neighborSet u ∩ G.neighborSet v
    | none, none => False
  symm := ⟨fun {x y} h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x h ↦ by cases x <;> first | exact h | exact G'.loopless.irrefl _ h⟩

private lemma extGraphMinus_le_extGraphPlus {V : Type*} {G G' : SimpleGraph V} (hle : G ≤ G')
    (u v : V) : extGraphMinus G u v ≤ extGraphPlus G' G u v := fun x y h ↦ by
  cases x <;> cases y <;> first | exact h | exact hle h

private lemma extGraphMinus_eq_deleteEdges {V : Type*} {G G' : SimpleGraph V}
    {u v : V} (hnuv : ¬ G.Adj u v)
    (hdiff : ∀ a b : V, G'.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    extGraphMinus G u v =
      (extGraphPlus G' G u v).deleteEdges {s(some u, some v)} := by
  ext x y
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  cases x <;> cases y <;> simp only [extGraphMinus, extGraphPlus]
  · simp
  · constructor
    · intro h; refine ⟨h, ?_⟩; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> cases h1
    · rintro ⟨h, _⟩; exact h
  · constructor
    · intro h; refine ⟨h, ?_⟩; rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> cases h2
    · rintro ⟨h, _⟩; exact h
  · rename_i a b
    rw [hdiff a b]
    simp only [Option.some.injEq]
    constructor
    · intro hab
      refine ⟨Or.inl hab, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hnuv hab
      · exact hnuv hab.symm
    · rintro ⟨hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩
      · exact hab
      · exact absurd (Or.inl ⟨rfl, rfl⟩) hne
      · exact absurd (Or.inr ⟨rfl, rfl⟩) hne

private lemma real_realization_continuous_iff {ι : Type*} [Finite ι]
    {X : Type*} [TopologicalSpace X] (K : AbstractSimplicialComplex ι)
    (f : X → K.Realization) :
    Continuous f ↔ ∀ i : ι, Continuous fun x ↦ (f x).1 i := by
  let := Fintype.ofFinite ι
  have hcl : IsClosedEmbedding (fun z : K.Realization ↦ (z.1 : ι → ℝ)) :=
    K.isClosedEmbedding_realization_coe (Set.toFinite K.faces)
  rw [hcl.isEmbedding.continuous_iff]
  exact continuous_pi_iff

private lemma phi0_coords_valid {V : Type*} {G : SimpleGraph V} (u v : V)
    (t : I) (y : (G.cliqueComplex.restrict (G.neighborSet u ∩ G.neighborSet v)).Realization) :
    let N := G.neighborSet u ∩ G.neighborSet v
    let c1 : ℝ := max (1 - 2 * (t : ℝ)) 0
    let c2 : ℝ := max (2 * (t : ℝ) - 1) 0
    let c3 : ℝ := 1 - |2 * (t : ℝ) - 1|
    let f : Option V →₀ ℝ :=
      c1 • Finsupp.single (some u) 1 + c2 • Finsupp.single (some v) 1 +
        c3 • (y.1.mapDomain (fun a : N ↦ some a.1))
    (∀ i, 0 ≤ f i) ∧ f.sum (fun _ r ↦ r) = 1 ∧
      f.support ∈ (extGraphMinus G u v).cliqueComplex := by
  classical
  intro N c1 c2 c3 f
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hc1_nonneg : 0 ≤ c1 := le_max_right _ _
  have hc2_nonneg : 0 ≤ c2 := le_max_right _ _
  have hc3_nonneg : 0 ≤ c3 := by
    have : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hc_sum : c1 + c2 + c3 = 1 := by
    rcases le_total (t : ℝ) (1 / 2) with ht_le | ht_ge
    · have h1 : c1 = 1 - 2 * (t : ℝ) := max_eq_left (by linarith)
      have h2 : c2 = 0 := max_eq_right (by linarith)
      have h3 : |2 * (t : ℝ) - 1| = 1 - 2 * (t : ℝ) := by
        rw [abs_of_nonpos (by linarith)]; ring
      dsimp only [c3]; rw [h1, h2, h3]; ring
    · have h1 : c1 = 0 := max_eq_right (by linarith)
      have h2 : c2 = 2 * (t : ℝ) - 1 := max_eq_left (by linarith)
      have h3 : |2 * (t : ℝ) - 1| = 2 * (t : ℝ) - 1 := abs_of_nonneg (by linarith)
      dsimp only [c3]; rw [h1, h2, h3]; ring
  have hy_nonneg : ∀ a : N, 0 ≤ y.1 a := Realization.nonneg _ y
  have hy_sum : y.1.sum (fun _ r ↦ r) = 1 := Realization.sum_eq_one _ y
  have hinj : Function.Injective (fun a : N ↦ (some a.1 : Option V)) :=
    fun _ _ h ↦ Subtype.ext (Option.some.inj h)
  have hmap_sum : (y.1.mapDomain (fun a : N ↦ (some a.1 : Option V))).sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_mapDomain_index_inj hinj]; exact hy_sum
  have hmap_nonneg : ∀ x : Option V,
      0 ≤ (y.1.mapDomain (fun a : N ↦ (some a.1 : Option V))) x := by
    intro x
    rcases x with _ | x
    · have : (none : Option V) ∉ Set.range (fun a : N ↦ (some a.1 : Option V)) := by
        rintro ⟨a, ha⟩; cases ha
      rw [Finsupp.mapDomain_of_notMem_range _ _ this]
    · by_cases hx : x ∈ N
      · rw [show (some x : Option V) = (fun a : N ↦ (some a.1 : Option V)) ⟨x, hx⟩ from rfl,
          Finsupp.mapDomain_apply_of_injective hinj]
        exact hy_nonneg ⟨x, hx⟩
      · have : (some x : Option V) ∉ Set.range (fun a : N ↦ (some a.1 : Option V)) := by
          rintro ⟨a, ha⟩; exact hx ((Option.some.inj ha) ▸ a.2)
        rw [Finsupp.mapDomain_of_notMem_range _ _ this]
  have hf_nonneg : ∀ i, 0 ≤ f i := fun i ↦ by
    simp only [f, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact add_nonneg
      (add_nonneg (mul_nonneg hc1_nonneg
        (by simp only [Finsupp.single_apply]; split_ifs <;> norm_num))
        (mul_nonneg hc2_nonneg
          (by simp only [Finsupp.single_apply]; split_ifs <;> norm_num)))
      (mul_nonneg hc3_nonneg (hmap_nonneg i))
  have hf_sum : f.sum (fun _ r ↦ r) = 1 := by
    have h1 : (c1 • Finsupp.single (some u) (1 : ℝ)).sum (fun _ r ↦ r) = c1 := by
      rw [Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_single_index (mul_zero _)]
      simp [mul_one]
    have h2 : (c2 • Finsupp.single (some v) (1 : ℝ)).sum (fun _ r ↦ r) = c2 := by
      rw [Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_single_index (mul_zero _)]
      simp [mul_one]
    have h3 : (c3 • y.1.mapDomain (fun a : N ↦ (some a.1 : Option V))).sum (fun _ r ↦ r) = c3 := by
      rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]; simp_rw [smul_eq_mul]
      rw [← Finsupp.mul_sum, hmap_sum, mul_one]
    have hs1 : ((c1 • Finsupp.single (some u) (1 : ℝ)) +
        c2 • Finsupp.single (some v) (1 : ℝ)).sum (fun _ r ↦ r) = c1 + c2 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), h1, h2]
    dsimp only [f]
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hs1, h3, hc_sum]
  have hf_ne : f.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : f = 0 := Finsupp.support_eq_empty.mp hempty
    rw [h0, Finsupp.sum_zero_index] at hf_sum
    norm_num at hf_sum
  have hy_supp := (AbstractSimplicialComplex.support_mem _ y)
  rw [AbstractSimplicialComplex.mem_restrict_iff] at hy_supp
  have hy_cl := SimpleGraph.mem_cliqueComplex_iff.mp hy_supp
  have hf_cl : f.support ∈ (extGraphMinus G u v).cliqueComplex := by
    rw [SimpleGraph.mem_cliqueComplex_iff]
    refine ⟨hf_ne, fun x hx y' hy' hxy ↦ ?_⟩
    have hx_pos : 0 < f x := lt_of_le_of_ne (hf_nonneg x)
      (Ne.symm (Finsupp.mem_support_iff.mp hx))
    have hy_pos : 0 < f y' := lt_of_le_of_ne (hf_nonneg y')
      (Ne.symm (Finsupp.mem_support_iff.mp hy'))
    have hcases : ∀ z, 0 < f z →
        (z = some u ∧ 0 < c1) ∨ (z = some v ∧ 0 < c2) ∨
          (∃ a : N, z = some a.1 ∧ a ∈ y.1.support) := by
      intro z hz
      simp only [f, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hz
      by_cases h1 : 0 < c1 * (Finsupp.single (some u) (1 : ℝ)) z
      · have hzu : z = some u := by
          by_contra hne
          simp [Ne.symm hne] at h1
        have hc1_pos : 0 < c1 := by
          by_contra hc10
          have : c1 = 0 := le_antisymm (le_of_not_gt hc10) hc1_nonneg
          simp [this] at h1
        exact Or.inl ⟨hzu, hc1_pos⟩
      · by_cases h2 : 0 < c2 * (Finsupp.single (some v) (1 : ℝ)) z
        · have hzv : z = some v := by
            by_contra hne
            simp [Ne.symm hne] at h2
          have hc2_pos : 0 < c2 := by
            by_contra hc20
            have : c2 = 0 := le_antisymm (le_of_not_gt hc20) hc2_nonneg
            simp [this] at h2
          exact Or.inr (Or.inl ⟨hzv, hc2_pos⟩)
        · have h3 : 0 < c3 * (y.1.mapDomain (fun a : N ↦ (some a.1 : Option V))) z := by linarith
          have hmpos : 0 < (y.1.mapDomain (fun a : N ↦ (some a.1 : Option V))) z :=
            pos_of_mul_pos_right h3 hc3_nonneg
          have hmem_supp : z ∈ (y.1.mapDomain (fun a : N ↦ (some a.1 : Option V))).support :=
            Finsupp.mem_support_iff.mpr hmpos.ne'
          obtain ⟨a, ha, hza⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem_supp)
          exact Or.inr (Or.inr ⟨a, hza.symm, ha⟩)
    have hc12 : ¬ (0 < c1 ∧ 0 < c2) := by
      rintro ⟨h1, h2⟩
      have ha1 : 0 < 1 - 2 * (t : ℝ) := by
        by_contra hle; simp [c1, max_eq_right (not_lt.mp hle)] at h1
      have ha2 : 0 < 2 * (t : ℝ) - 1 := by
        by_contra hle; simp [c2, max_eq_right (not_lt.mp hle)] at h2
      linarith
    rcases hcases x hx_pos with ⟨rfl, hc1p⟩ | ⟨rfl, hc2p⟩ | ⟨a, rfl, ha⟩ <;>
      rcases hcases y' hy_pos with ⟨rfl, hc1q⟩ | ⟨rfl, hc2q⟩ | ⟨b, rfl, hb⟩
    · exact absurd rfl hxy
    · exact absurd ⟨hc1p, hc2q⟩ hc12
    · exact b.2.1
    · exact absurd ⟨hc1q, hc2p⟩ hc12
    · exact absurd rfl hxy
    · exact b.2.2
    · exact a.2.1.symm
    · exact a.2.2.symm
    · have ha_img : a.1 ∈ y.1.support.image Subtype.val := Finset.mem_image_of_mem _ ha
      have hb_img : b.1 ∈ y.1.support.image Subtype.val := Finset.mem_image_of_mem _ hb
      have hab_ne : a.1 ≠ b.1 := fun heq ↦ hxy (congrArg some heq)
      exact hy_cl.2 ha_img hb_img hab_ne
  exact ⟨hf_nonneg, hf_sum, hf_cl⟩

private def phi0Map {V : Type*} [Finite V] (G : SimpleGraph V) (u v : V) :
    C(I × (G.cliqueComplex.restrict (G.neighborSet u ∩ G.neighborSet v)).Realization,
      (extGraphMinus G u v).cliqueComplex.Realization) where
  toFun p :=
    ⟨max (1 - 2 * (p.1 : ℝ)) 0 • Finsupp.single (some u) 1 +
       max (2 * (p.1 : ℝ) - 1) 0 • Finsupp.single (some v) 1 +
       (1 - |2 * (p.1 : ℝ) - 1|) • (p.2.1.mapDomain (fun a ↦ some a.1)),
     by
       have hval := phi0_coords_valid u v p.1 p.2
       exact mem_cliqueComplex_realization hval.1 hval.2.1 hval.2.2⟩
  continuous_toFun := by
    classical
    rw [real_realization_continuous_iff]
    intro i
    have hcont_t : Continuous fun p : I ×
        (G.cliqueComplex.restrict (G.neighborSet u ∩ G.neighborSet v)).Realization ↦
        (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have hcont_y : ∀ a : ↑(G.neighborSet u ∩ G.neighborSet v),
        Continuous fun p : I ×
          (G.cliqueComplex.restrict (G.neighborSet u ∩ G.neighborSet v)).Realization ↦
          p.2.1 a := fun a ↦
      (continuous_apply a).comp
        ((AbstractSimplicialComplex.continuous_realization_coe _).comp continuous_snd)
    have hcont_map : Continuous fun p : I ×
        (G.cliqueComplex.restrict (G.neighborSet u ∩ G.neighborSet v)).Realization ↦
        (p.2.1.mapDomain (fun a : ↑(G.neighborSet u ∩ G.neighborSet v) ↦
          (some a.1 : Option V))) i := by
      rcases i with _ | x
      · have hnone : ∀ p : I ×
            (G.cliqueComplex.restrict (G.neighborSet u ∩ G.neighborSet v)).Realization,
            (p.2.1.mapDomain (fun a : ↑(G.neighborSet u ∩ G.neighborSet v) ↦
              (some a.1 : Option V))) none = 0 := fun p ↦ by
          apply Finsupp.mapDomain_of_notMem_range
          rintro ⟨a, ha⟩; cases ha
        simp_rw [hnone]; exact continuous_const
      · by_cases hx : x ∈ G.neighborSet u ∩ G.neighborSet v
        · have hinj : Function.Injective
              (fun a : ↑(G.neighborSet u ∩ G.neighborSet v) ↦ (some a.1 : Option V)) :=
            fun _ _ h ↦ Subtype.ext (Option.some.inj h)
          have hsome : ∀ p : I ×
              (G.cliqueComplex.restrict (G.neighborSet u ∩ G.neighborSet v)).Realization,
              (p.2.1.mapDomain (fun a : ↑(G.neighborSet u ∩ G.neighborSet v) ↦
                (some a.1 : Option V))) (some x) =
                p.2.1 (⟨x, hx⟩ : ↑(G.neighborSet u ∩ G.neighborSet v)) := fun p ↦ by
            have := Finsupp.mapDomain_apply_of_injective hinj p.2.1
              (⟨x, hx⟩ : ↑(G.neighborSet u ∩ G.neighborSet v))
            exact this
          simp_rw [hsome]; exact hcont_y ⟨x, hx⟩
        · have hnot : ∀ p : I ×
              (G.cliqueComplex.restrict (G.neighborSet u ∩ G.neighborSet v)).Realization,
              (p.2.1.mapDomain (fun a : ↑(G.neighborSet u ∩ G.neighborSet v) ↦
                (some a.1 : Option V))) (some x) = 0 := fun p ↦ by
            apply Finsupp.mapDomain_of_notMem_range
            rintro ⟨a, ha⟩; exact hx ((Option.some.inj ha) ▸ a.2)
          simp_rw [hnot]; exact continuous_const
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hc1 : Continuous fun p : I ×
        (G.cliqueComplex.restrict (G.neighborSet u ∩ G.neighborSet v)).Realization ↦
        max (1 - 2 * (p.1 : ℝ)) 0 :=
      (continuous_const.sub (continuous_const.mul hcont_t)).max continuous_const
    have hc2 : Continuous fun p : I ×
        (G.cliqueComplex.restrict (G.neighborSet u ∩ G.neighborSet v)).Realization ↦
        max (2 * (p.1 : ℝ) - 1) 0 :=
      ((continuous_const.mul hcont_t).sub continuous_const).max continuous_const
    have hc3 : Continuous fun p : I ×
        (G.cliqueComplex.restrict (G.neighborSet u ∩ G.neighborSet v)).Realization ↦
        (1 - |2 * (p.1 : ℝ) - 1|) :=
      continuous_const.sub ((continuous_const.mul hcont_t).sub continuous_const).abs
    exact ((hc1.mul continuous_const).add (hc2.mul continuous_const)).add (hc3.mul hcont_map)

private lemma homotopyEquiv_i1_of_contractible {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (huv : u ≠ v) (hnuv : ¬ G.Adj u v)
    (hc : ContractibleSpace
      (G.cliqueComplex.restrict (G.neighborSet u ∩ G.neighborSet v)).Realization) :
    let Hminus := extGraphMinus G u v
    let i1Hom : G →g Hminus := ⟨Option.some, fun h ↦ h⟩
    let i1 := i1Hom.cliqueComplexMap
    ∃ e : G.cliqueComplex.Realization ≃ₕ Hminus.cliqueComplex.Realization,
      e.toFun = i1.realizationMap := by
  classical
  let := Fintype.ofFinite V
  let N := G.neighborSet u ∩ G.neighborSet v
  let K_N := G.cliqueComplex.restrict N
  let Hminus := extGraphMinus G u v
  let i1Hom : G →g Hminus := ⟨Option.some, fun h ↦ h⟩
  let i1 := i1Hom.cliqueComplexMap
  let X := UnreducedSuspension K_N.Realization
  have : CompactSpace K_N.Realization := inferInstance
  have : CompactSpace Hminus.cliqueComplex.Realization := inferInstance
  have : T2Space Hminus.cliqueComplex.Realization :=
    (Hminus.cliqueComplex.isClosedEmbedding_realization_coe
      (Set.toFinite _)).isEmbedding.t2Space
  let S1 : Set Hminus.cliqueComplex.Realization := { z | z.1 none = 0 }
  let S2 : Set Hminus.cliqueComplex.Realization :=
    { z | ∀ a ∈ z.1.support, a = none ∨ Hminus.Adj none a }
  have hS1_closed : IsClosed S1 :=
    isClosed_eq ((continuous_apply none).comp
      (AbstractSimplicialComplex.continuous_realization_coe _)) continuous_const
  have hS2_eq : S2 = ⋂ a ∈ { a : Option V | a ≠ none ∧ ¬ Hminus.Adj none a },
      { z : Hminus.cliqueComplex.Realization | z.1 a = 0 } := by
    ext z
    simp only [S2, Set.mem_iInter, Finsupp.mem_support_iff]
    change (∀ a, z.1 a ≠ 0 → a = none ∨ Hminus.Adj none a) ↔
      ∀ a, a ≠ none ∧ ¬ Hminus.Adj none a → z.1 a = 0
    constructor
    · intro hz a ⟨hne, hnadj⟩
      by_contra hne0
      rcases hz a hne0 with rfl | hadj
      · exact hne rfl
      · exact hnadj hadj
    · intro hz a ha
      by_contra hnot
      push Not at hnot
      exact ha (hz a hnot)
  have hS2_closed : IsClosed S2 := by
    rw [hS2_eq]
    refine isClosed_biInter fun a _ ↦
      isClosed_eq ((continuous_apply a).comp
        (AbstractSimplicialComplex.continuous_realization_coe _)) continuous_const
  have hS12_univ : S1 ∪ S2 = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro z
    by_cases hz0 : z.1 none = 0
    · exact Or.inl hz0
    · right
      intro a ha
      by_cases han : a = none
      · exact Or.inl han
      · right
        have hcl := SimpleGraph.mem_cliqueComplex_iff.mp (AbstractSimplicialComplex.support_mem _ z)
        exact hcl.2 (Finsupp.mem_support_iff.mpr hz0) ha (Ne.symm han)
  let phi0 := phi0Map G u v
  let y₀ : K_N.Realization := (ContractibleSpace.hequiv_unit (X := K_N.Realization)).some.invFun ()
  let p_u : Hminus.cliqueComplex.Realization :=
    ⟨Finsupp.single (some u) 1, by
      have hv := phi0_coords_valid u v 0 y₀
      have hsub : Finsupp.single (some u) (1 : ℝ) =
          max (1 - 2 * ((0 : I) : ℝ)) 0 • Finsupp.single (some u) 1 +
            max (2 * ((0 : I) : ℝ) - 1) 0 • Finsupp.single (some v) 1 +
            (1 - |2 * ((0 : I) : ℝ) - 1|) • (y₀.1.mapDomain (fun a : N ↦ some a.1)) := by
        ext i; simp
      rw [hsub]
      exact mem_cliqueComplex_realization hv.1 hv.2.1 hv.2.2⟩
  let p_v : Hminus.cliqueComplex.Realization :=
    ⟨Finsupp.single (some v) 1, by
      have hv := phi0_coords_valid u v 1 y₀
      have hsub : Finsupp.single (some v) (1 : ℝ) =
          max (1 - 2 * ((1 : I) : ℝ)) 0 • Finsupp.single (some u) 1 +
            max (2 * ((1 : I) : ℝ) - 1) 0 • Finsupp.single (some v) 1 +
            (1 - |2 * ((1 : I) : ℝ) - 1|) • (y₀.1.mapDomain (fun a : N ↦ some a.1)) := by
        ext i; simp only [Set.Icc.coe_one, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        norm_num
      rw [hsub]
      exact mem_cliqueComplex_realization hv.1 hv.2.1 hv.2.2⟩
  let phi : C(X, Hminus.cliqueComplex.Realization) :=
    UnreducedSuspension.desc p_u p_v phi0
      (fun y ↦ Subtype.ext (by ext i; simp [p_u, phi0, phi0Map]))
      (fun y ↦ Subtype.ext (by
        ext i
        simp only [phi0, phi0Map, ContinuousMap.coe_mk, Set.Icc.coe_one, Finsupp.add_apply,
          Finsupp.smul_apply, smul_eq_mul, p_v]
        norm_num))
  have phi_north : phi UnreducedSuspension.north = p_u :=
    TauCeti.UnreducedSuspension.desc_north _ _ _ _ _
  have phi_south : phi UnreducedSuspension.south = p_v :=
    TauCeti.UnreducedSuspension.desc_south _ _ _ _ _
  have phi_mk : ∀ (t : I) (y : K_N.Realization),
      phi (UnreducedSuspension.mk (t, y)) = phi0 (t, y) := fun t y ↦
    TauCeti.UnreducedSuspension.desc_mk _ _ _ _ _ (t, y)
  have hphi_mem_S12 : ∀ x : X, phi x ∈ S1 ∩ S2 := by
    intro x
    refine UnreducedSuspension.inductionOn x ?_ ?_ ?_
    · refine ⟨?_, fun a ha ↦ ?_⟩
      · rw [phi_north]; simp [p_u, S1]
      · rw [phi_north] at ha
        simp only [p_u, Finsupp.mem_support_iff] at ha
        right
        by_cases hau : a = some u
        · subst hau; exact Or.inl rfl
        · simp [hau] at ha
    · refine ⟨?_, fun a ha ↦ ?_⟩
      · rw [phi_south]; simp [p_v, S1]
      · rw [phi_south] at ha
        simp only [p_v, Finsupp.mem_support_iff] at ha
        right
        by_cases hav : a = some v
        · subst hav; exact Or.inr (Or.inl rfl)
        · simp [hav] at ha
    · rintro ⟨t, y⟩
      refine ⟨?_, ?_⟩
      · change (phi (UnreducedSuspension.mk (t, y))).1 none = 0
        rw [phi_mk]
        simp only [phi0, phi0Map, ContinuousMap.coe_mk, Finsupp.add_apply, Finsupp.smul_apply,
          smul_eq_mul, Finsupp.single_apply]
        have hnone : (y.1.mapDomain (fun a : N ↦ (some a.1 : Option V))) none = 0 := by
          apply Finsupp.mapDomain_of_notMem_range; rintro ⟨a, ha⟩; cases ha
        rw [hnone, mul_zero]; simp
      · intro a ha
        rw [phi_mk] at ha
        simp only [phi0, phi0Map, ContinuousMap.coe_mk, Finsupp.mem_support_iff,
          Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at ha
        right
        by_cases hau : a = some u
        · subst hau; exact Or.inl rfl
        · by_cases hav : a = some v
          · subst hav; exact Or.inr (Or.inl rfl)
          · have hsu : (some u : Option V) ≠ a := fun h ↦ hau h.symm
            have hsv : (some v : Option V) ≠ a := fun h ↦ hav h.symm
            simp only [Finsupp.single_apply, hsu, hsv, ↓reduceIte, mul_zero, add_zero,
              zero_add] at ha
            have hm0 : (y.1.mapDomain (fun a : N ↦ (some a.1 : Option V))) a ≠ 0 := fun h0 ↦ by
              change (1 - |2 * (t : ℝ) - 1|) *
                (y.1.mapDomain (fun a : N ↦ (some a.1 : Option V))) a ≠ 0 at ha
              rw [h0, mul_zero] at ha; exact ha rfl
            obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp
              (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hm0))
            exact Or.inr (Or.inr b.2)
  have hphi_inj : Function.Injective phi := by
    intro x1 x2 heq
    have hcoord := fun i ↦ congrArg (fun z : Hminus.cliqueComplex.Realization ↦ z.1 i) heq
    have hu_notN : u ∉ N := fun h ↦ G.loopless.irrefl u h.1
    have hv_notN : v ∉ N := fun h ↦ G.loopless.irrefl v h.2
    have hval_u : ∀ (t : I) (y : K_N.Realization),
        (phi (UnreducedSuspension.mk (t, y))).1 (some u) = max (1 - 2 * (t : ℝ)) 0 := fun t y ↦ by
      rw [phi_mk]
      simp only [phi0, phi0Map, ContinuousMap.coe_mk, Finsupp.add_apply,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      have huv_s : (some v : Option V) ≠ some u := fun h ↦ huv (Option.some.inj h).symm
      have hmap_u : (y.1.mapDomain (fun a : N ↦ (some a.1 : Option V))) (some u) = 0 := by
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨a, ha⟩; exact hu_notN (Option.some.inj ha ▸ a.2)
      change (_ + _) + _ * (Finsupp.mapDomain (fun a : N ↦ (some a.1 : Option V)) y.1) (some u) = _
      rw [hmap_u, mul_zero, add_zero]; simp [huv_s]
    have hval_v : ∀ (t : I) (y : K_N.Realization),
        (phi (UnreducedSuspension.mk (t, y))).1 (some v) = max (2 * (t : ℝ) - 1) 0 := fun t y ↦ by
      rw [phi_mk]
      simp only [phi0, phi0Map, ContinuousMap.coe_mk, Finsupp.add_apply,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      have huv_s : (some u : Option V) ≠ some v := fun h ↦ huv (Option.some.inj h)
      have hmap_v : (y.1.mapDomain (fun a : N ↦ (some a.1 : Option V))) (some v) = 0 := by
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨a, ha⟩; exact hv_notN (Option.some.inj ha ▸ a.2)
      change (_ + _) + _ * (Finsupp.mapDomain (fun a : N ↦ (some a.1 : Option V)) y.1) (some v) = _
      rw [hmap_v, mul_zero, add_zero]; simp [huv_s]
    have ht_formula : ∀ x : X,
        (UnreducedSuspension.height K_N.Realization x : ℝ) =
          (1 + (phi x).1 (some v) - (phi x).1 (some u)) / 2 := fun x ↦ by
      refine UnreducedSuspension.inductionOn x ?_ ?_ ?_
      · rw [UnreducedSuspension.height_north, phi_north]
        simp [p_u, huv.symm]
      · rw [UnreducedSuspension.height_south, phi_south]
        simp [p_v, huv]
      · rintro ⟨t, y⟩
        rw [UnreducedSuspension.height_mk, hval_u, hval_v]
        rcases le_total (t : ℝ) (1 / 2) with h | h
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have hh : UnreducedSuspension.height K_N.Realization x1 =
        UnreducedSuspension.height K_N.Realization x2 := by
      apply Subtype.ext
      rw [ht_formula x1, ht_formula x2, hcoord (some u), hcoord (some v)]
    have hmk_of_ne : ∀ x : X,
        UnreducedSuspension.height K_N.Realization x ≠ 0 →
        UnreducedSuspension.height K_N.Realization x ≠ 1 →
        ∃ t y, x = UnreducedSuspension.mk (t, y) := by
      intro x
      refine UnreducedSuspension.inductionOn x ?_ ?_ ?_
      · intro h0 _; exact absurd UnreducedSuspension.height_north h0
      · intro _ h1; exact absurd UnreducedSuspension.height_south h1
      · intro p _ _; exact ⟨p.1, p.2, rfl⟩
    by_cases hh0 : UnreducedSuspension.height K_N.Realization x1 = 0
    · have h1 := UnreducedSuspension.height_eq_zero_iff.mp hh0
      have h2 := UnreducedSuspension.height_eq_zero_iff.mp (hh.symm.trans hh0)
      exact h1.trans h2.symm
    · by_cases hh1 : UnreducedSuspension.height K_N.Realization x1 = 1
      · have h1 := UnreducedSuspension.height_eq_one_iff.mp hh1
        have h2 := UnreducedSuspension.height_eq_one_iff.mp (hh.symm.trans hh1)
        exact h1.trans h2.symm
      · obtain ⟨t1, y1, rfl⟩ := hmk_of_ne x1 hh0 hh1
        obtain ⟨t2, y2, rfl⟩ := hmk_of_ne x2 (fun h ↦ hh0 (hh.trans h)) (fun h ↦ hh1 (hh.trans h))
        have ht12 : t1 = t2 := by
          have := hh; simp only [UnreducedSuspension.height_mk] at this; exact this
        subst ht12
        have hc3_pos : 0 < 1 - |2 * (t1 : ℝ) - 1| := by
          have ht_gt0 : (0 : ℝ) < t1 := by
            refine lt_of_le_of_ne t1.2.1 (fun h0 ↦ hh0 ?_)
            rw [UnreducedSuspension.height_mk]; exact Subtype.ext h0.symm
          have ht_lt1 : (t1 : ℝ) < 1 := by
            refine lt_of_le_of_ne t1.2.2 (fun h1 ↦ hh1 ?_)
            rw [UnreducedSuspension.height_mk]; exact Subtype.ext h1
          rcases le_total (t1 : ℝ) (1 / 2) with h | h
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith
        congr 1; congr 1
        apply Subtype.ext; ext a
        have ha_eq := hcoord (some a.1)
        rw [phi_mk, phi_mk] at ha_eq
        simp only [phi0, phi0Map, ContinuousMap.coe_mk, Finsupp.add_apply,
          Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply] at ha_eq
        have hau : (some u : Option V) ≠ some a.1 := fun h ↦ hu_notN (Option.some.inj h ▸ a.2)
        have hav : (some v : Option V) ≠ some a.1 := fun h ↦ hv_notN (Option.some.inj h ▸ a.2)
        have hinj : Function.Injective (fun b : N ↦ (some b.1 : Option V)) :=
          fun _ _ h ↦ Subtype.ext (Option.some.inj h)
        simp only [hau, hav, ↓reduceIte, mul_zero, add_zero, zero_add] at ha_eq
        rw [Finsupp.mapDomain_apply_of_injective hinj, Finsupp.mapDomain_apply_of_injective hinj]
          at ha_eq
        exact mul_left_cancel₀ hc3_pos.ne' ha_eq
  have hphi_surj : ∀ z ∈ S1 ∩ S2, ∃ x : X, phi x = z := by
    intro z ⟨hz1, hz2⟩
    set α : ℝ := z.1 (some u)
    set β : ℝ := z.1 (some v)
    have hα_nonneg : 0 ≤ α := Realization.nonneg _ z (some u)
    have hβ_nonneg : 0 ≤ β := Realization.nonneg _ z (some v)
    have hαβ_zero : α = 0 ∨ β = 0 := by
      by_contra hpos
      push Not at hpos
      have hu_mem : (some u : Option V) ∈ z.1.support := Finsupp.mem_support_iff.mpr hpos.1
      have hv_mem : (some v : Option V) ∈ z.1.support := Finsupp.mem_support_iff.mpr hpos.2
      have hcl := SimpleGraph.mem_cliqueComplex_iff.mp (AbstractSimplicialComplex.support_mem _ z)
      exact hnuv (hcl.2 hu_mem hv_mem (fun h ↦ huv (Option.some.inj h)))
    have hsum_all : z.1.sum (fun _ r ↦ r) = 1 := Realization.sum_eq_one _ z
    have hsum_fintype : ∑ i : Option V, z.1 i = 1 := by
      simpa [Finsupp.sum_fintype] using hsum_all
    have huv_s : (some u : Option V) ≠ some v := fun h ↦ huv (Option.some.inj h)
    have hαβ_le : α + β ≤ 1 := by
      have hle : ∑ i ∈ ({some u, some v} : Finset (Option V)), z.1 i ≤ ∑ i : Option V, z.1 i :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ Realization.nonneg _ z i
      rw [Finset.sum_pair huv_s, hsum_fintype] at hle
      exact hle
    have hsingle_eq : ∀ {w : Option V}, z.1 w = 1 →
        ∀ i, (Finsupp.single w (1 : ℝ)) i = z.1 i := fun {w} hw i ↦ by
      by_cases hiw : w = i
      · subst hiw; simp [hw]
      · simp only [Finsupp.single_apply, hiw, ↓reduceIte]
        have hle : z.1 w + z.1 i ≤ ∑ j : Option V, z.1 j := by
          rw [← Finset.sum_pair hiw]
          exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ Realization.nonneg _ z j
        rw [hsum_fintype] at hle
        exact (le_antisymm (by linarith) (Realization.nonneg _ z i)).symm
    by_cases hα1 : α = 1
    · refine ⟨UnreducedSuspension.north, ?_⟩
      rw [phi_north]; exact Subtype.ext (Finsupp.ext (hsingle_eq hα1))
    · by_cases hβ1 : β = 1
      · refine ⟨UnreducedSuspension.south, ?_⟩
        rw [phi_south]; exact Subtype.ext (Finsupp.ext (hsingle_eq hβ1))
      · have hα_lt : α < 1 := lt_of_le_of_ne (by linarith) hα1
        have hβ_lt : β < 1 := lt_of_le_of_ne (by linarith) hβ1
        set c : ℝ := 1 - α - β
        have hc_pos : 0 < c := by rcases hαβ_zero with h0 | h0 <;> linarith
        set t : I := ⟨(1 + β - α) / 2, ⟨by linarith, by linarith⟩⟩
        have hc1_eq : max (1 - 2 * (t : ℝ)) 0 = α := by
          have : 1 - 2 * (t : ℝ) = α - β := by dsimp [t]; ring
          rw [this]
          rcases hαβ_zero with hα0 | hβ0
          · rw [hα0]; exact max_eq_right (by linarith)
          · rw [hβ0, sub_zero]; exact max_eq_left hα_nonneg
        have hc2_eq : max (2 * (t : ℝ) - 1) 0 = β := by
          have : 2 * (t : ℝ) - 1 = β - α := by dsimp [t]; ring
          rw [this]
          rcases hαβ_zero with hα0 | hβ0
          · rw [hα0, sub_zero]; exact max_eq_left hβ_nonneg
          · rw [hβ0]; exact max_eq_right (by linarith)
        have hc3_eq : 1 - |2 * (t : ℝ) - 1| = c := by
          have : 2 * (t : ℝ) - 1 = β - α := by dsimp [t]; ring
          rw [this]
          rcases hαβ_zero with hα0 | hβ0
          · rw [hα0, sub_zero, abs_of_nonneg hβ_nonneg]; dsimp [c]; linarith
          · rw [hβ0, zero_sub, abs_neg, abs_of_nonneg hα_nonneg]; dsimp [c]; linarith
        let y_fun : N →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun a : N ↦ c⁻¹ * z.1 (some a.1))
        have hy_app : ∀ a : N, y_fun a = c⁻¹ * z.1 (some a.1) := fun a ↦ by simp [y_fun]
        have hy_nonneg : ∀ a : N, 0 ≤ y_fun a := fun a ↦ by
          rw [hy_app]; exact mul_nonneg (inv_nonneg.mpr hc_pos.le) (Realization.nonneg _ z _)
        have hsupp_in : ∀ i : Option V, z.1 i ≠ 0 →
            i = some u ∨ i = some v ∨ ∃ a : N, i = some a.1 := fun i hi0 ↦ by
          rcases hz2 i (Finsupp.mem_support_iff.mpr hi0) with rfl | hadj
          · exact absurd hz1 hi0
          · rcases i with _ | x
            · exact absurd hadj (Hminus.loopless.irrefl none)
            · simp only [Hminus, extGraphMinus] at hadj
              rcases hadj with rfl | rfl | hxN
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ⟨⟨x, hxN⟩, rfl⟩)
        have hsum_N : ∑ a : N, z.1 (some a.1) = c := by
          have hpartition : ∑ i : Option V, z.1 i =
              z.1 (some u) + z.1 (some v) + ∑ a : N, z.1 (some a.1) := by
            let emb : N ↪ Option V := ⟨fun a ↦ some a.1,
              fun _ _ h ↦ Subtype.ext (Option.some.inj h)⟩
            have hsum_map : ∑ a : N, z.1 (some a.1) =
                ∑ i ∈ Finset.univ.map emb, z.1 i := by rw [Finset.sum_map]; rfl
            rw [hsum_map]
            have hdisj1 : (some u : Option V) ∉ Finset.univ.map emb := by
              simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, emb]
              intro a ha; exact G.loopless.irrefl u (Option.some.inj ha ▸ a.2).1
            have hdisj2 : (some v : Option V) ∉ Finset.univ.map emb := by
              simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, emb]
              intro a ha; exact G.loopless.irrefl v (Option.some.inj ha ▸ a.2).2
            have hsub : insert (some u) (insert (some v) (Finset.univ.map emb)) ⊆ Finset.univ :=
              Finset.subset_univ _
            have hother : ∀ i : Option V,
                i ∉ insert (some u) (insert (some v) (Finset.univ.map emb)) → z.1 i = 0 := by
              intro i hi; by_contra hi0
              rcases hsupp_in i hi0 with rfl | rfl | ⟨a, rfl⟩
              · exact hi (Finset.mem_insert_self _ _)
              · exact hi (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              · exact hi (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)))
            rw [← Finset.sum_subset hsub (fun i _ hi ↦ hother i hi)]
            rw [Finset.sum_insert (fun h ↦ by
                rcases Finset.mem_insert.mp h with h1 | h2
                · exact huv_s h1
                · exact hdisj1 h2), Finset.sum_insert hdisj2]
            ring
          rw [hsum_fintype] at hpartition; dsimp [c, α, β] at *; linarith
        have hy_sum : y_fun.sum (fun _ r ↦ r) = 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          simp_rw [hy_app]; rw [← Finset.mul_sum, hsum_N, inv_mul_cancel₀ hc_pos.ne']
        have hy_ne : y_fun.support.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [Finsupp.support_eq_empty.mp hempty, Finsupp.sum_zero_index] at hy_sum
          norm_num at hy_sum
        have hy_cl : y_fun.support ∈ K_N := by
          rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.symm]
          rw [AbstractSimplicialComplex.restrict_toPreAbstractSimplicialComplex,
            PreAbstractSimplicialComplex.mem_restrict_iff_map,
            AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
            SimpleGraph.mem_cliqueComplex_iff]
          refine ⟨Finset.map_nonempty.mpr hy_ne, fun a ha b hb hab ↦ ?_⟩
          obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
          obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
          have ha_supp : (some a'.1 : Option V) ∈ z.1.support := by
            rw [Finsupp.mem_support_iff, hy_app] at ha'; exact Finsupp.mem_support_iff.mpr
              (right_ne_zero_of_mul ha')
          have hb_supp : (some b'.1 : Option V) ∈ z.1.support := by
            rw [Finsupp.mem_support_iff, hy_app] at hb'; exact Finsupp.mem_support_iff.mpr
              (right_ne_zero_of_mul hb')
          have hcl := SimpleGraph.mem_cliqueComplex_iff.mp
            (AbstractSimplicialComplex.support_mem _ z)
          exact hcl.2 ha_supp hb_supp (fun h ↦ hab (Option.some.inj h))
        let y : K_N.Realization := ⟨y_fun, by
          let _ := Classical.decEq N
          rw [AbstractSimplicialComplex.mem_realization_iff]
          refine ⟨y_fun.support, hy_cl, ?_⟩
          rw [Finset.coe_image]
          exact AbstractSimplicialComplex.mem_standardSimplex_iff.mpr
            ⟨hy_nonneg, hy_sum, Subset.rfl⟩⟩
        have hinj_emb : Function.Injective (fun a : N ↦ (some a.1 : Option V)) :=
          fun _ _ h ↦ Subtype.ext (Option.some.inj h)
        refine ⟨UnreducedSuspension.mk (t, y), Subtype.ext (Finsupp.ext fun i ↦ ?_)⟩
        rw [phi_mk]
        simp only [phi0, phi0Map, ContinuousMap.coe_mk, Finsupp.add_apply,
          Finsupp.smul_apply, smul_eq_mul, hc1_eq, hc2_eq, hc3_eq]
        rcases i with _ | x
        · have hnone : (y.1.mapDomain (fun a : N ↦ (some a.1 : Option V))) none = 0 := by
            apply Finsupp.mapDomain_of_notMem_range; rintro ⟨_, ha⟩; cases ha
          rw [hnone, mul_zero, add_zero]; simpa using hz1.symm
        · by_cases hxu : x = u
          · subst x
            have hm0 : (y.1.mapDomain (fun a : N ↦ (some a.1 : Option V))) (some u) = 0 := by
              apply Finsupp.mapDomain_of_notMem_range
              rintro ⟨a, ha⟩; exact G.loopless.irrefl u (Option.some.inj ha ▸ a.2).1
            rw [hm0, mul_zero, add_zero]; simp [huv, α]
          · by_cases hxv : x = v
            · subst x
              have hm0 : (y.1.mapDomain (fun a : N ↦ (some a.1 : Option V))) (some v) = 0 := by
                apply Finsupp.mapDomain_of_notMem_range
                rintro ⟨a, ha⟩; exact G.loopless.irrefl v (Option.some.inj ha ▸ a.2).2
              rw [hm0, mul_zero, add_zero]; simp [huv.symm, β]
            · simp only [Finsupp.single_apply, Option.some.injEq, Ne.symm hxu, Ne.symm hxv,
                ↓reduceIte, mul_zero, add_zero, zero_add]
              by_cases hxN : x ∈ N
              · change c * (y_fun.mapDomain (fun a : N ↦ (some a.1 : Option V)))
                  ((fun a : N ↦ (some a.1 : Option V)) ⟨x, hxN⟩) = z.1 (some x)
                rw [Finsupp.mapDomain_apply_of_injective hinj_emb, hy_app, ← mul_assoc,
                  mul_inv_cancel₀ hc_pos.ne', one_mul]
              · have hm0 : (y.1.mapDomain (fun a : N ↦ (some a.1 : Option V))) (some x) = 0 := by
                  apply Finsupp.mapDomain_of_notMem_range
                  rintro ⟨a, ha⟩; exact hxN (Option.some.inj ha ▸ a.2)
                rw [hm0, mul_zero]
                by_contra hzx
                rcases hsupp_in (some x) (Ne.symm hzx) with h1 | h2 | ⟨a, ha⟩
                · exact hxu (Option.some.inj h1)
                · exact hxv (Option.some.inj h2)
                · exact hxN (Option.some.inj ha ▸ a.2)
  have hpsi_valid : ∀ (s : I) (x : X),
      let g : Option V →₀ ℝ :=
        (1 - (s : ℝ)) • (phi x).1 + (s : ℝ) • Finsupp.single (none : Option V) 1
      (∀ i, 0 ≤ g i) ∧ g.sum (fun _ r ↦ r) = 1 ∧ g.support ∈ Hminus.cliqueComplex ∧
        (∀ a ∈ g.support, a = none ∨ Hminus.Adj none a) := by
    intro s x g
    have h1s : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
    have hg_nonneg : ∀ i, 0 ≤ g i := fun i ↦ by
      simp only [g, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      refine add_nonneg (mul_nonneg h1s (Realization.nonneg _ (phi x) i)) (mul_nonneg s.2.1 ?_)
      simp only [Finsupp.single_apply]; split_ifs <;> norm_num
    have hg_sum : g.sum (fun _ r ↦ r) = 1 := by
      have h1 : ((1 - (s : ℝ)) • (phi x).1).sum (fun _ r ↦ r) = 1 - (s : ℝ) := by
        rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]; simp_rw [smul_eq_mul]
        rw [← Finsupp.mul_sum, Realization.sum_eq_one _ (phi x), mul_one]
      have h2 : ((s : ℝ) • Finsupp.single (none : Option V) (1 : ℝ)).sum (fun _ r ↦ r) = s := by
        rw [Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_single_index (mul_zero _)]
        simp [mul_one]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), h1, h2]; ring
    have hg_ne : g.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ by
      rw [Finsupp.support_eq_empty.mp he, Finsupp.sum_zero_index] at hg_sum; norm_num at hg_sum
    have hg_supp_mem : ∀ a ∈ g.support, a = none ∨ a ∈ (phi x).1.support := by
      intro a ha
      rw [Finsupp.mem_support_iff] at ha
      simp only [g, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply] at ha
      by_cases han : a = none
      · exact Or.inl han
      · right; rw [Finsupp.mem_support_iff]
        simp only [Ne.symm han, ↓reduceIte, mul_zero, add_zero] at ha
        exact right_ne_zero_of_mul ha
    have hphi_S2 := (hphi_mem_S12 x).2
    have hg_S2 : ∀ a ∈ g.support, a = none ∨ Hminus.Adj none a := fun a ha ↦
      (hg_supp_mem a ha).elim (fun h ↦ Or.inl h) (fun h ↦ hphi_S2 a h)
    have hg_cl : g.support ∈ Hminus.cliqueComplex := by
      rw [SimpleGraph.mem_cliqueComplex_iff]
      refine ⟨hg_ne, fun a ha b hb hab ↦ ?_⟩
      rcases hg_supp_mem a ha with rfl | ha_phi <;>
        rcases hg_supp_mem b hb with rfl | hb_phi
      · exact absurd rfl hab
      · exact (hphi_S2 b hb_phi).resolve_left fun h ↦ hab h.symm
      · exact ((hphi_S2 a ha_phi).resolve_left hab).symm
      · exact (SimpleGraph.mem_cliqueComplex_iff.mp
          (AbstractSimplicialComplex.support_mem _ (phi x))).2 ha_phi hb_phi hab
    exact ⟨hg_nonneg, hg_sum, hg_cl, hg_S2⟩
  let psi0 : C(I × X, S2) :=
    { toFun := fun p ↦
        ⟨⟨(1 - (p.1 : ℝ)) • (phi p.2).1 + (p.1 : ℝ) • Finsupp.single (none : Option V) 1,
          mem_cliqueComplex_realization
            (hpsi_valid p.1 p.2).1 (hpsi_valid p.1 p.2).2.1 (hpsi_valid p.1 p.2).2.2.1⟩,
         (hpsi_valid p.1 p.2).2.2.2⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        rw [real_realization_continuous_iff]
        intro i
        have hcont_s : Continuous fun p : I × X ↦ (p.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        have hcont_phi : Continuous fun p : I × X ↦ (phi p.2).1 i :=
          (continuous_apply i).comp
            ((AbstractSimplicialComplex.continuous_realization_coe _).comp
              (phi.continuous.comp continuous_snd))
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        exact ((continuous_const.sub hcont_s).mul hcont_phi).add (hcont_s.mul continuous_const) }
  have hpsi_surj : Function.Surjective psi0 := by
    intro z
    set s : ℝ := z.1.1 none
    have hsum_fintype : ∑ i : Option V, z.1.1 i = 1 := by
      simpa [Finsupp.sum_fintype] using Realization.sum_eq_one _ z.1
    have hs_le : s ≤ 1 := hsum_fintype ▸ Finset.single_le_sum
      (fun i _ ↦ Realization.nonneg _ z.1 i) (Finset.mem_univ none)
    set sI : I := ⟨s, Realization.nonneg _ z.1 none, hs_le⟩
    by_cases hs1 : s = 1
    · refine ⟨(sI, UnreducedSuspension.north), Subtype.ext (Subtype.ext (Finsupp.ext fun i ↦ ?_))⟩
      simp only [psi0, ContinuousMap.coe_mk, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_apply, sI, hs1, sub_self, zero_mul, zero_add, one_mul]
      by_cases hin : none = i
      · subst hin; exact hs1.symm
      · simp only [hin, ↓reduceIte]
        have hle : z.1.1 none + z.1.1 i ≤ ∑ j : Option V, z.1.1 j := by
          rw [← Finset.sum_pair hin]
          exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ Realization.nonneg _ z.1 j
        rw [hsum_fintype] at hle
        exact (le_antisymm (by change s + z.1.1 i ≤ 1 at hle; linarith)
          (Realization.nonneg _ z.1 i)).symm
    · have h1s_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs_le hs1)
      let w_fun : Option V →₀ ℝ := Finsupp.equivFunOnFinite.symm
        (fun i ↦ if i = none then 0 else (1 - s)⁻¹ * z.1.1 i)
      have hw_app : ∀ i, w_fun i = if i = none then 0 else (1 - s)⁻¹ * z.1.1 i := fun i ↦ by
        simp [w_fun]
      have hw_nonneg : ∀ i, 0 ≤ w_fun i := fun i ↦ by
        rw [hw_app]; split_ifs
        · exact le_rfl
        · exact mul_nonneg (inv_nonneg.mpr h1s_pos.le) (Realization.nonneg _ z.1 i)
      have hw_sum : w_fun.sum (fun _ r ↦ r) = 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simp_rw [hw_app]
        have hsplit : ∑ i : Option V, (if i = none then (0 : ℝ) else (1 - s)⁻¹ * z.1.1 i) =
            (1 - s)⁻¹ * ((∑ i : Option V, z.1.1 i) - z.1.1 none) := by
          rw [← Finset.add_sum_erase Finset.univ z.1.1 (Finset.mem_univ none),
            ← Finset.add_sum_erase Finset.univ
              (fun i ↦ if i = none then (0 : ℝ) else (1 - s)⁻¹ * z.1.1 i) (Finset.mem_univ none)]
          simp only [↓reduceIte, zero_add, add_sub_cancel_left, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [(Finset.mem_erase.mp hi).1]
        rw [hsplit, hsum_fintype]
        exact inv_mul_cancel₀ h1s_pos.ne'
      have hw_ne : w_fun.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ by
        rw [Finsupp.support_eq_empty.mp he, Finsupp.sum_zero_index] at hw_sum; norm_num at hw_sum
      have hw_supp_sub : w_fun.support ⊆ z.1.1.support := by
        intro i hi; rw [Finsupp.mem_support_iff, hw_app] at hi; rw [Finsupp.mem_support_iff]
        split_ifs at hi with hin
        · exact absurd rfl hi
        · exact right_ne_zero_of_mul hi
      have hw_cl : w_fun.support ∈ Hminus.cliqueComplex :=
        (Hminus.cliqueComplex.isRelLowerSet_faces
          (AbstractSimplicialComplex.support_mem _ z.1)).2 hw_supp_sub hw_ne
      let w : Hminus.cliqueComplex.Realization :=
        ⟨w_fun, mem_cliqueComplex_realization hw_nonneg hw_sum hw_cl⟩
      have hw_S1 : w ∈ S1 := by simp [S1, w, hw_app]
      have hw_S2 : w ∈ S2 := fun a ha ↦ z.2 a (hw_supp_sub ha)
      obtain ⟨x, hx⟩ := hphi_surj w ⟨hw_S1, hw_S2⟩
      refine ⟨(sI, x), Subtype.ext (Subtype.ext (Finsupp.ext fun i ↦ ?_))⟩
      simp only [psi0, ContinuousMap.coe_mk, hx, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul, w, hw_app]
      by_cases hin : i = none
      · subst hin; simp [sI, s]
      · simp only [hin, ↓reduceIte, Finsupp.single_apply, Ne.symm hin, mul_zero, add_zero]
        change (1 - s) * ((1 - s)⁻¹ * z.1.1 i) = z.1.1 i
        rw [← mul_assoc, mul_inv_cancel₀ h1s_pos.ne', one_mul]
  have : CompactSpace (I × X) := inferInstance
  have : T2Space S2 := inferInstance
  have hq_psi : Topology.IsQuotientMap psi0 :=
    psi0.continuous.isClosedMap.isQuotientMap psi0.continuous hpsi_surj
  have hpsi_fiber : ∀ p1 p2 : I × X, psi0 p1 = psi0 p2 →
      p1.1 = p2.1 ∧ (p1.1 = 1 ∨ p1.2 = p2.2) := by
    intro p1 p2 heq
    have hc := fun i ↦ congrArg (fun q : S2 ↦ q.1.1 i) heq
    have hnone1 : (phi p1.2).1 none = 0 := (hphi_mem_S12 p1.2).1
    have hnone2 : (phi p2.2).1 none = 0 := (hphi_mem_S12 p2.2).1
    have hs : p1.1 = p2.1 := by
      have h0 := hc none
      simp only [psi0, ContinuousMap.coe_mk, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        hnone1, hnone2, mul_zero, zero_add, Finsupp.single_apply, ↓reduceIte, mul_one] at h0
      exact Subtype.ext h0
    refine ⟨hs, ?_⟩
    by_cases hs1 : p1.1 = 1
    · exact Or.inl hs1
    · right
      apply hphi_inj
      apply Subtype.ext; ext i
      have hi := hc i
      simp only [psi0, ContinuousMap.coe_mk, hs, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul] at hi
      have hne0 : 1 - (p2.1 : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (fun h ↦ hs1 (hs.trans (Subtype.ext h.symm)))
      exact mul_left_cancel₀ hne0 (add_right_cancel hi)
  have hcontr_X : ContractibleSpace X := by
    let hUnit : UnreducedSuspension Unit ≃ₜ I :=
      { toFun := UnreducedSuspension.height Unit
        invFun := fun t ↦ UnreducedSuspension.mk (t, ())
        left_inv := fun z ↦ UnreducedSuspension.inductionOn z
          (by simp) (by simp) (fun p ↦ by rcases p with ⟨t, ⟨⟩⟩; simp)
        right_inv := fun t ↦ by simp
        continuous_toFun := (UnreducedSuspension.height Unit).continuous
        continuous_invFun :=
          UnreducedSuspension.mk.continuous.comp (continuous_id.prodMk continuous_const) }
    have hI : ContractibleSpace I := (contractible_iff_id_nullhomotopic I).mpr ⟨0,
      ⟨{ toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) * (p.2 : ℝ),
            mul_nonneg (sub_nonneg.mpr p.1.2.2) p.2.2.1,
            by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2]⟩,
          continuous_toFun := Continuous.subtype_mk
            ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_subtype_val.comp continuous_snd)) _,
          map_zero_left := fun t ↦ Subtype.ext (by simp),
          map_one_left := fun _ ↦ Subtype.ext (by simp) }⟩⟩
    exact (((ContractibleSpace.hequiv_unit (X := K_N.Realization)).some.unreducedSuspensionCongr
      ).trans hUnit.toHomotopyEquiv).contractibleSpace
  let H_X := (ContractibleSpace.hequiv_unit (X := X)).some
  have hex_hom : ∃ F : (ContinuousMap.id X).Homotopy
      (ContinuousMap.const X UnreducedSuspension.north), True := by
    have hconst : (ContinuousMap.id X).Homotopic
        (ContinuousMap.const X UnreducedSuspension.north) := by
      have h1 : (ContinuousMap.id X).Homotopic (ContinuousMap.const X (H_X.invFun ())) := by
        have hcomp : H_X.invFun.comp H_X.toFun = ContinuousMap.const X (H_X.invFun ()) :=
          ContinuousMap.ext fun z ↦ by
            change H_X.invFun (H_X.toFun z) = H_X.invFun ()
            exact congrArg H_X.invFun (Subsingleton.elim _ _)
        rw [← hcomp]; exact H_X.left_inv.symm
      let p : Path (H_X.invFun ()) UnreducedSuspension.north := PathConnectedSpace.somePath _ _
      exact h1.trans ⟨{ toFun := fun q ↦ p q.1
                        continuous_toFun := p.continuous.comp continuous_fst
                        map_zero_left := fun _ ↦ p.source
                        map_one_left := fun _ ↦ p.target }⟩
    exact ⟨hconst.some, trivial⟩
  let F := hex_hom.choose
  let halfMap : C(I, I) :=
    { toFun := fun s ↦ ⟨min 1 (2 * (s : ℝ)),
        le_min zero_le_one (by linarith [s.2.1]), min_le_left _ _⟩
      continuous_toFun := Continuous.subtype_mk
        (continuous_const.min (continuous_const.mul continuous_subtype_val)) _ }
  let R_S2_pre : C(I × X, Hminus.cliqueComplex.Realization) :=
    phi.comp (F.toContinuousMap.comp (halfMap.prodMap (ContinuousMap.id X)))
  have hR_S2_const : ∀ p1 p2 : I × X, psi0 p1 = psi0 p2 → R_S2_pre p1 = R_S2_pre p2 := by
    intro p1 p2 heq
    obtain ⟨hs, h1or⟩ := hpsi_fiber p1 p2 heq
    rcases h1or with hs1 | hx
    · have hp1 : halfMap p1.1 = 1 := Subtype.ext (by simp [halfMap, hs1])
      have hp2 : halfMap p2.1 = 1 := Subtype.ext (by simp [halfMap, ← hs, hs1])
      dsimp only [R_S2_pre]
      simp only [ContinuousMap.comp_apply, ContinuousMap.prodMap_apply]
      change phi (F (halfMap p1.1, p1.2)) = phi (F (halfMap p2.1, p2.2))
      rw [hp1, hp2, F.apply_one, F.apply_one]; rfl
    · rw [Prod.ext hs hx]
  let R_S2 : C(S2, Hminus.cliqueComplex.Realization) :=
    hq_psi.lift R_S2_pre hR_S2_const
  have hR_S2_psi : ∀ p : I × X, R_S2 (psi0 p) = R_S2_pre p := fun p ↦
    congrArg (fun f : C(I × X, Hminus.cliqueComplex.Realization) ↦ f p)
      (hq_psi.lift_comp R_S2_pre hR_S2_const)
  have hR_S2_eq_S12 : ∀ z ∈ S1 ∩ S2, ∀ hz : z ∈ S2, R_S2 ⟨z, hz⟩ = z := by
    intro z ⟨hz1, _⟩ hz2
    obtain ⟨x, hx⟩ := hphi_surj z ⟨hz1, hz2⟩
    have hpsi0 : psi0 (0, x) = ⟨z, hz2⟩ :=
      Subtype.ext (Subtype.ext (by ext i; simp [psi0, hx]))
    rw [← hpsi0, hR_S2_psi]
    have h0 : halfMap 0 = 0 := Subtype.ext (by simp [halfMap])
    dsimp only [R_S2_pre]
    change phi (F (halfMap 0, x)) = z
    rw [h0, F.apply_zero]; exact hx
  let R_map : C(Hminus.cliqueComplex.Realization, Hminus.cliqueComplex.Realization) :=
    glueClosedId hS1_closed hS2_closed hS12_univ R_S2 hR_S2_eq_S12
  have hR_mem_S1 : ∀ z, R_map z ∈ S1 := fun z ↦ by
    change (if hz : z ∈ S1 then z else
      R_S2 ⟨z, (hS12_univ ▸ Set.mem_univ z).resolve_left hz⟩) ∈ S1
    by_cases hz1 : z ∈ S1
    · simp only [hz1, ↓reduceDIte]
    · have hz2 : z ∈ S2 := (hS12_univ ▸ Set.mem_univ z).resolve_left hz1
      simp only [hz1, ↓reduceDIte]
      have ⟨⟨s, x⟩, hpsi_eq⟩ := hpsi_surj ⟨z, hz2⟩
      rw [← hpsi_eq, hR_S2_psi]
      exact (hphi_mem_S12 _).1
  let r_fun : Hminus.cliqueComplex.Realization → G.cliqueComplex.Realization := fun z ↦
    let f : V →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun a ↦ (R_map z).1 (some a))
    have hf_sum : f.sum (fun _ r ↦ r) = 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      have hsum_all : ∑ i : Option V, (R_map z).1 i = 1 := by
        simpa [Finsupp.sum_fintype] using Realization.sum_eq_one _ (R_map z)
      rw [← hsum_all, Fintype.sum_option, (hR_mem_S1 z : (R_map z).1 none = 0), zero_add]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [f]
    ⟨f, mem_cliqueComplex_realization
      (fun a ↦ by
        simp only [f, Finsupp.equivFunOnFinite_symm_apply_apply]
        exact Realization.nonneg _ (R_map z) (some a)) hf_sum
      (by
        have hsupp : f.support.image Option.some ⊆ (R_map z).1.support := by
          intro i hi; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
          rw [Finsupp.mem_support_iff] at ha ⊢; simpa [f] using ha
        have hne : f.support.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hempty
          rw [hempty, Finsupp.sum_zero_index] at hf_sum; norm_num at hf_sum
        rw [SimpleGraph.mem_cliqueComplex_iff]
        refine ⟨hne, fun a ha b hb hab ↦ ?_⟩
        have hcl := SimpleGraph.mem_cliqueComplex_iff.mp
          (AbstractSimplicialComplex.support_mem _ (R_map z))
        exact hcl.2 (hsupp (Finset.mem_image_of_mem _ ha)) (hsupp (Finset.mem_image_of_mem _ hb))
          (fun h ↦ hab (Option.some.inj h)))⟩
  have hr_cont : Continuous r_fun := by
    rw [real_realization_continuous_iff]; intro a
    change Continuous fun z ↦ ((Finsupp.equivFunOnFinite.symm
      (fun a' ↦ (R_map z).1 (some a'))) a)
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    exact (continuous_apply (some a)).comp
      ((AbstractSimplicialComplex.continuous_realization_coe _).comp R_map.continuous)
  let r : C(Hminus.cliqueComplex.Realization, G.cliqueComplex.Realization) := ⟨r_fun, hr_cont⟩
  have hr_i1 : r.comp i1.realizationMap = ContinuousMap.id G.cliqueComplex.Realization := by
    ext y a
    have hi1_mem : i1.realizationMap y ∈ S1 := by
      change (i1.realizationMap y).1 none = 0
      rw [SimplicialMap.realizationMap_val]
      apply Finsupp.mapDomain_of_notMem_range; rintro ⟨b, hb⟩; cases hb
    have hRa : (R_map (i1.realizationMap y)).1 (some a) = (i1.realizationMap y).1 (some a) := by
      change (if hz : i1.realizationMap y ∈ S1 then i1.realizationMap y else _).1 (some a) = _
      simp [hi1_mem]
    simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply]
    change (Finsupp.equivFunOnFinite.symm (fun a' ↦ (R_map (i1.realizationMap y)).1 (some a')))
      a = y.1 a
    rw [Finsupp.equivFunOnFinite_symm_apply_apply, hRa, SimplicialMap.realizationMap_val]
    have hinj : Function.Injective (i1 : V → Option V) := fun _ _ h ↦ Option.some.inj h
    exact Finsupp.mapDomain_apply_of_injective hinj y.1 a
  have hi1_r : (i1.realizationMap).comp r = R_map := by
    ext z i
    rw [ContinuousMap.comp_apply, SimplicialMap.realizationMap_val]
    rcases i with _ | a
    · have hnone : (r z).1.mapDomain i1 none = 0 := by
        apply Finsupp.mapDomain_of_notMem_range; rintro ⟨a, ha⟩; cases ha
      exact hnone.trans (hR_mem_S1 z).symm
    · have hinj : Function.Injective (i1 : V → Option V) := fun _ _ h ↦ Option.some.inj h
      change ((r z).1.mapDomain i1) (i1 a) = (R_map z).1 (some a)
      rw [Finsupp.mapDomain_apply_of_injective hinj]
      simp [r, r_fun]
  let inclS2 : C(S2, Hminus.cliqueComplex.Realization) := ⟨Subtype.val, continuous_subtype_val⟩
  let R_mid_pre : C(I × X, Hminus.cliqueComplex.Realization) :=
    inclS2.comp (psi0.comp (ContinuousMap.fst.prodMk
      (F.toContinuousMap.comp (halfMap.prodMap (ContinuousMap.id X)))))
  have hR_mid_const : ∀ p1 p2 : I × X, psi0 p1 = psi0 p2 → R_mid_pre p1 = R_mid_pre p2 := by
    intro p1 p2 heq
    obtain ⟨hs, h1or⟩ := hpsi_fiber p1 p2 heq
    rcases h1or with hs1 | hx
    · have hleft : ∀ p : I × X, p.1 = 1 →
          R_mid_pre p = (psi0 (1, UnreducedSuspension.north)).1 := fun p hp ↦ by
        apply Subtype.ext; ext i
        change (psi0 (p.1, _)).1.1 i = (psi0 (1, UnreducedSuspension.north)).1.1 i
        rw [hp]; simp [psi0]
      rw [hleft p1 hs1, hleft p2 (hs.symm.trans hs1)]
    · rw [Prod.ext hs hx]
  let R_mid_S2 : C(S2, Hminus.cliqueComplex.Realization) := hq_psi.lift R_mid_pre hR_mid_const
  have hR_mid_psi : ∀ p : I × X, R_mid_S2 (psi0 p) = R_mid_pre p := fun p ↦
    congrArg (fun f : C(I × X, Hminus.cliqueComplex.Realization) ↦ f p)
      (hq_psi.lift_comp R_mid_pre hR_mid_const)
  let H1_pre : (inclS2.comp psi0).Homotopy R_mid_pre :=
    { toFun := fun q ↦ (psi0 (q.2.1, F (⟨(halfMap q.2.1 : ℝ) * (q.1 : ℝ),
        mul_nonneg (halfMap q.2.1).2.1 q.1.2.1,
        by nlinarith [(halfMap q.2.1).2.1, (halfMap q.2.1).2.2, q.1.2.1, q.1.2.2]⟩, q.2.2))).1
      continuous_toFun := by
        refine inclS2.continuous.comp
          (psi0.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
            (F.continuous.comp (Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)))))
        exact Continuous.subtype_mk
          ((continuous_subtype_val.comp (halfMap.continuous.comp
            (continuous_fst.comp continuous_snd))).mul (continuous_subtype_val.comp continuous_fst))
          _
      map_zero_left := fun p ↦ by
        have h0 : (⟨(halfMap p.1 : ℝ) * ((0 : I) : ℝ),
            mul_nonneg (halfMap p.1).2.1 (0 : I).2.1, by simp⟩ : I) = 0 := Subtype.ext (by simp)
        dsimp only; rw [h0, F.apply_zero]; rfl
      map_one_left := fun p ↦ by
        have h1 : (⟨(halfMap p.1 : ℝ) * ((1 : I) : ℝ),
            mul_nonneg (halfMap p.1).2.1 (1 : I).2.1,
            by simpa using (halfMap p.1).2.2⟩ : I) = halfMap p.1 := Subtype.ext (by simp)
        dsimp only; rw [h1]; rfl }
  have hH1_const : ∀ t p1 p2, psi0 p1 = psi0 p2 → H1_pre (t, p1) = H1_pre (t, p2) := by
    intro t p1 p2 heq
    obtain ⟨hs, h1or⟩ := hpsi_fiber p1 p2 heq
    rcases h1or with hs1 | hx
    · have hleft : ∀ p : I × X, p.1 = 1 →
          H1_pre (t, p) = (psi0 (1, UnreducedSuspension.north)).1 := fun p hp ↦ by
        apply Subtype.ext; ext i
        change (psi0 (p.1, _)).1.1 i = (psi0 (1, UnreducedSuspension.north)).1.1 i
        rw [hp]; simp [psi0]
      rw [hleft p1 hs1, hleft p2 (hs.symm.trans hs1)]
    · rw [Prod.ext hs hx]
  let H1_S2 : inclS2.Homotopy R_mid_S2 :=
    hq_psi.liftHomotopy H1_pre hH1_const (fun _ ↦ rfl) hR_mid_psi
  let H2_pre : R_mid_pre.Homotopy R_S2_pre :=
    { toFun := fun q ↦ (psi0 (⟨(q.2.1 : ℝ) * (1 - (q.1 : ℝ)),
        mul_nonneg q.2.1.2.1 (sub_nonneg.mpr q.1.2.2),
        by nlinarith [q.2.1.2.1, q.2.1.2.2, q.1.2.1, q.1.2.2]⟩,
        F (halfMap q.2.1, q.2.2))).1
      continuous_toFun := by
        refine inclS2.continuous.comp
          (psi0.continuous.comp (Continuous.prodMk ?_ (F.continuous.comp
            (Continuous.prodMk (halfMap.continuous.comp (continuous_fst.comp continuous_snd))
              (continuous_snd.comp continuous_snd)))))
        exact Continuous.subtype_mk
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
            (continuous_const.sub (continuous_subtype_val.comp continuous_fst))) _
      map_zero_left := fun p ↦ by
        have hz : (⟨(p.1 : ℝ) * (1 - ((0 : I) : ℝ)),
            mul_nonneg p.1.2.1 (sub_nonneg.mpr (0 : I).2.2),
            by simpa using p.1.2.2⟩ : I) = p.1 := Subtype.ext (by simp)
        dsimp only; rw [hz]; rfl
      map_one_left := fun p ↦ by
        have h1 : (⟨(p.1 : ℝ) * (1 - ((1 : I) : ℝ)),
            mul_nonneg p.1.2.1 (sub_nonneg.mpr (1 : I).2.2), by simp⟩ : I) = 0 :=
          Subtype.ext (by simp)
        dsimp only; rw [h1]
        apply Subtype.ext; ext i; simp [psi0, R_S2_pre, Prod.map] }
  have hH2_const : ∀ t p1 p2, psi0 p1 = psi0 p2 → H2_pre (t, p1) = H2_pre (t, p2) := by
    intro t p1 p2 heq
    obtain ⟨hs, h1or⟩ := hpsi_fiber p1 p2 heq
    rcases h1or with hs1 | hx
    · have hp1 : halfMap p1.1 = 1 := Subtype.ext (by simp [halfMap, hs1])
      have hp2 : halfMap p2.1 = 1 := Subtype.ext (by simp [halfMap, ← hs, hs1])
      change (psi0 (_, F (halfMap p1.1, p1.2))).1 = (psi0 (_, F (halfMap p2.1, p2.2))).1
      rw [hp1, hp2, hs, F.apply_one, F.apply_one]; rfl
    · rw [Prod.ext hs hx]
  let H2_S2 : R_mid_S2.Homotopy R_S2 := hq_psi.liftHomotopy H2_pre hH2_const hR_mid_psi hR_S2_psi
  have hH_S12 : ∀ (t : I) (z : Hminus.cliqueComplex.Realization) (hz1 : z ∈ S1) (hz2 : z ∈ S2),
      H1_S2 (t, ⟨z, hz2⟩) = z ∧ H2_S2 (t, ⟨z, hz2⟩) = z := by
    intro t z hz1 hz2
    obtain ⟨x, hx⟩ := hphi_surj z ⟨hz1, hz2⟩
    have hpsi0 : psi0 (0, x) = ⟨z, hz2⟩ :=
      Subtype.ext (Subtype.ext (by ext i; simp [psi0, hx]))
    rw [← hpsi0]
    have hm0 : halfMap 0 = 0 := Subtype.ext (by simp [halfMap])
    refine ⟨?_, ?_⟩
    · rw [hq_psi.liftHomotopy_apply]
      change (psi0 (0, F (⟨(halfMap 0 : ℝ) * (t : ℝ),
        mul_nonneg (halfMap 0).2.1 t.2.1, by simp [hm0]⟩, x))).1 = z
      rw [show (⟨(halfMap 0 : ℝ) * (t : ℝ), mul_nonneg (halfMap 0).2.1 t.2.1,
        by simp [hm0]⟩ : I) = 0 from Subtype.ext (by simp [hm0]), F.apply_zero]
      apply Subtype.ext; ext i; simp [psi0, hx]
    · rw [hq_psi.liftHomotopy_apply]
      change (psi0 (⟨((0 : I) : ℝ) * (1 - (t : ℝ)),
        mul_nonneg (0 : I).2.1 (sub_nonneg.mpr t.2.2), by simp⟩, F (halfMap 0, x))).1 = z
      rw [show (⟨((0 : I) : ℝ) * (1 - (t : ℝ)),
        mul_nonneg (0 : I).2.1 (sub_nonneg.mpr t.2.2), by simp⟩ : I) = 0 from Subtype.ext (by simp),
        hm0, F.apply_zero]
      apply Subtype.ext; ext i; simp [psi0, hx]
  have hR_mid_eq : ∀ z ∈ S1 ∩ S2, ∀ hz : z ∈ S2, R_mid_S2 ⟨z, hz⟩ = z := fun z ⟨hz1, _⟩ hz2 ↦ by
    simpa [ContinuousMap.Homotopy.apply_one] using (hH_S12 1 z hz1 hz2).1
  let R_mid : C(Hminus.cliqueComplex.Realization, Hminus.cliqueComplex.Realization) :=
    glueClosedId hS1_closed hS2_closed hS12_univ R_mid_S2 hR_mid_eq
  let H1_full : (ContinuousMap.id Hminus.cliqueComplex.Realization).Homotopy R_mid :=
    glueClosedHomotopy hS1_closed hS2_closed hS12_univ H1_S2
      (fun t z hz1 hz2 ↦ (hH_S12 t z hz1 hz2).1)
      (fun z ↦ by dsimp [inclS2]; split_ifs <;> rfl) (fun _ ↦ rfl)
  let H2_full : R_mid.Homotopy R_map :=
    glueClosedHomotopy hS1_closed hS2_closed hS12_univ H2_S2
      (fun t z hz1 hz2 ↦ (hH_S12 t z hz1 hz2).2) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hhom : ((i1.realizationMap).comp r).Homotopic
      (ContinuousMap.id Hminus.cliqueComplex.Realization) := by
    rw [hi1_r]
    exact (ContinuousMap.Homotopic.trans ⟨H1_full⟩ ⟨H2_full⟩).symm
  exact ⟨⟨i1.realizationMap, r, by rw [hr_i1], hhom⟩, rfl⟩

/-- **Flag edge addition across a contractible common neighborhood**: adjoining a single edge
`{u, v}` whose common neighborhood `N_G(u) ∩ N_G(v)` has contractible clique complex induces a
homotopy equivalence `|Cl(G)| →^≃ |Cl(G')|` via the canonical simplicial inclusion. -/
theorem homotopyEquiv_inclusion_of_contractible_commonNeighborhood
    {V : Type*} [Finite V] [DecidableEq V] {G G' : SimpleGraph V} (hle : G ≤ G')
    {u v : V} (huv : u ≠ v) (hnuv : ¬ G.Adj u v)
    (hdiff : ∀ a b : V, G'.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u))
    (hc : ContractibleSpace
      (G.cliqueComplex.restrict (G.neighborSet u ∩ G.neighborSet v)).Realization) :
    ∃ e : G.cliqueComplex.Realization ≃ₕ G'.cliqueComplex.Realization,
      e.toFun =
        (SimplicialMap.inclusion (SimpleGraph.cliqueComplex_mono hle)).realizationMap := by
  let Hminus := extGraphMinus G u v
  let Hplus := extGraphPlus G' G u v
  let i1Hom : G →g Hminus := ⟨Option.some, fun h ↦ h⟩
  let i1 := i1Hom.cliqueComplexMap
  let hHH : Hminus ≤ Hplus := extGraphMinus_le_extGraphPlus hle u v
  let j := SimplicialMap.inclusion (SimpleGraph.cliqueComplex_mono hHH)
  let piMap : SimplicialMap Hplus.cliqueComplex.toPreAbstractSimplicialComplex
      G'.cliqueComplex.toPreAbstractSimplicialComplex :=
    SimpleGraph.cliqueComplexMap (Option.elim' u id) (fun x y hadj ↦ by
      rcases x with _ | a <;> rcases y with _ | b
      · exact False.elim hadj
      · simp only [Option.elim'_none, Option.elim'_some, id_eq]
        rcases hadj with rfl | hb_eq | hbN
        · exact Or.inl rfl
        · subst hb_eq; exact Or.inr ((hdiff u b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact Or.inr (hle hbN.1)
      · simp only [Option.elim'_some, Option.elim'_none, id_eq]
        rcases hadj with rfl | ha_eq | haN
        · exact Or.inl rfl
        · subst ha_eq; exact Or.inr ((hdiff a u).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
        · exact Or.inr (hle haN.1.symm)
      · exact Or.inr hadj)
  obtain ⟨e1, he1_eq⟩ := homotopyEquiv_i1_of_contractible huv hnuv hc
  have hdom_edge : Hplus.IsEdgeDominatedBy (some u) (some v) none := by
    refine ⟨(hdiff u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by simp, by simp, fun w hw ↦ ?_⟩
    simp only [SimpleGraph.mem_edgeClosedNeighborSet, SimpleGraph.mem_closedNeighborSet] at hw ⊢
    rcases w with _ | x
    · exact Or.inl rfl
    · right
      simp only [Option.some.injEq, Hplus, extGraphPlus] at hw ⊢
      by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hxv : x = v
        · exact Or.inr (Or.inl hxv)
        · have hux' := (hdiff u x).mp (hw.1.resolve_left hxu)
          have hvx' := (hdiff v x).mp (hw.2.resolve_left hxv)
          refine Or.inr (Or.inr ⟨?_, ?_⟩)
          · rcases hux' with h | ⟨_, rfl⟩ | ⟨hvu, _⟩
            · exact h
            · exact absurd rfl hxv
            · exact absurd hvu huv
          · rcases hvx' with h | ⟨huv', _⟩ | ⟨_, rfl⟩
            · exact h
            · exact absurd huv' huv.symm
            · exact absurd rfl hxu
  have hcol : PreAbstractSimplicialComplex.CollapsesTo
      Hplus.cliqueComplex.toPreAbstractSimplicialComplex
      Hminus.cliqueComplex.toPreAbstractSimplicialComplex := by
    have hc0 := hdom_edge.collapsesTo_deleteEdges_cliqueComplex_of_finite
    rwa [← extGraphMinus_eq_deleteEdges hnuv hdiff] at hc0
  obtain ⟨e2, he2_eq⟩ := homotopyEquiv_of_collapsesTo_abstract (SimpleGraph.cliqueComplex_mono hHH)
    hcol
  have hdom_vtx : Hplus.cliqueComplex.IsDominatedBy none (some u) := by
    rw [AbstractSimplicialComplex.isDominatedBy_iff_insert]
    refine ⟨by simp, fun σ hσ hnone ↦ ?_⟩
    rw [SimpleGraph.mem_cliqueComplex_iff] at hσ ⊢
    refine ⟨Finset.insert_nonempty _ _, fun x hx y hy hxy ↦ ?_⟩
    have hadj_u : ∀ z ∈ σ, z ≠ some u → Hplus.Adj (some u) z := fun z hz hzu ↦ by
      rcases z with _ | a
      · exact Or.inl rfl
      · have hnz : Hplus.Adj none (some a) := hσ.2 hnone hz (by simp)
        simp only [Hplus, extGraphPlus] at hnz ⊢
        rcases hnz with rfl | ha_eq | haN
        · exact absurd rfl hzu
        · subst ha_eq; exact (hdiff u a).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact hle haN.1
    rcases Finset.mem_insert.mp hx with rfl | hxσ <;>
      rcases Finset.mem_insert.mp hy with rfl | hyσ
    · exact absurd rfl hxy
    · exact hadj_u y hyσ hxy.symm
    · exact (hadj_u x hxσ hxy).symm
    · exact hσ.2 hxσ hyσ hxy
  let e_dom : Hplus.cliqueComplex.Realization ≃ₕ
      (Hplus.cliqueComplex.restrict ({none}ᶜ : Set (Option V))).Realization :=
    hdom_vtx.homotopyEquivRestrictCompl
  let isoFwd : SimplicialMap G'.cliqueComplex.toPreAbstractSimplicialComplex
      (Hplus.cliqueComplex.restrict ({none}ᶜ : Set (Option V))).toPreAbstractSimplicialComplex :=
    { toFun := fun x ↦ ⟨some x, by simp⟩
      map_face' := fun σ hσ ↦ by
        rw [AbstractSimplicialComplex.restrict_toPreAbstractSimplicialComplex,
          PreAbstractSimplicialComplex.mem_restrict_iff_map,
          AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          SimpleGraph.mem_cliqueComplex_iff]
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          SimpleGraph.mem_cliqueComplex_iff] at hσ
        refine ⟨Finset.map_nonempty.mpr (hσ.1.image _), fun x hx y hy hxy ↦ ?_⟩
        obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
        obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy'
        exact hσ.2 ha hb fun h ↦ hxy (by rw [h]) }
  let isoBwd : SimplicialMap
      (Hplus.cliqueComplex.restrict ({none}ᶜ : Set (Option V))).toPreAbstractSimplicialComplex
      G'.cliqueComplex.toPreAbstractSimplicialComplex :=
    { toFun := fun x ↦ Option.get x.1 (Option.isSome_iff_ne_none.mpr x.2)
      map_face' := fun σ hσ ↦ by
        rw [AbstractSimplicialComplex.restrict_toPreAbstractSimplicialComplex,
          PreAbstractSimplicialComplex.mem_restrict_iff_map,
          AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          SimpleGraph.mem_cliqueComplex_iff] at hσ
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          SimpleGraph.mem_cliqueComplex_iff]
        refine ⟨(Finset.map_nonempty.mp hσ.1).image _, fun a ha b hb hab ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
        have hx' : some (Option.get x.1 (Option.isSome_iff_ne_none.mpr x.2)) = x.1 :=
          Option.some_get _
        have hy' : some (Option.get y.1 (Option.isSome_iff_ne_none.mpr y.2)) = y.1 :=
          Option.some_get _
        have hadj := hσ.2 (Finset.mem_map.mpr ⟨x, hx, rfl⟩) (Finset.mem_map.mpr ⟨y, hy, rfl⟩)
          (fun hxy ↦ hab (by
            have hxy' : x.1 = y.1 := hxy
            exact Option.some.inj (hx'.trans (hxy'.trans hy'.symm))))
        change Hplus.Adj x.1 y.1 at hadj
        rwa [← hx', ← hy'] at hadj }
  have hiso_lr : isoBwd.comp isoFwd = SimplicialMap.id _ :=
    DFunLike.ext _ _ fun x ↦ by simp [isoFwd, isoBwd]
  have hiso_rl : isoFwd.comp isoBwd = SimplicialMap.id _ := DFunLike.ext _ _ fun x ↦
    Subtype.ext (by
      simp only [SimplicialMap.comp_apply, SimplicialMap.id_apply]; exact Option.some_get _)
  let e_iso := isoFwd.realizationHomeomorph isoBwd hiso_lr hiso_rl
  let i2Hom : G' →g Hplus := ⟨Option.some, fun h ↦ h⟩
  let i2 := i2Hom.cliqueComplexMap
  let e_i2 := e_iso.toHomotopyEquiv.trans e_dom.symm
  have he_i2_eq : e_i2.toFun = i2.realizationMap := by
    ext x v
    change (e_dom.symm (e_iso x)).1 v = (i2.realizationMap x).1 v
    rw [AbstractSimplicialComplex.IsDominatedBy.homotopyEquivRestrictCompl_symm_apply,
      @PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ _
        (Classical.decEq (Option V)),
      AbstractSimplicialComplex.coe_restrictInclusion,
      show e_iso x = isoFwd.realizationMap x from SimplicialMap.realizationHomeomorph_apply ..,
      SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp]
    rfl
  have hpi_i2 : piMap.comp i2 =
      SimplicialMap.id G'.cliqueComplex.toPreAbstractSimplicialComplex :=
    DFunLike.ext _ _ fun _ ↦ by rw [SimplicialMap.comp_apply, SimplicialMap.id_apply]; rfl
  have hpi_comp_i2 : piMap.realizationMap.comp i2.realizationMap = ContinuousMap.id _ := by
    rw [← SimplicialMap.realizationMap_comp, hpi_i2, SimplicialMap.realizationMap_id]
  have hpi_hom_symm : piMap.realizationMap.Homotopic e_i2.symm.toFun := by
    have hleft := (ContinuousMap.Homotopic.refl piMap.realizationMap).comp e_i2.right_inv.symm
    have hright : piMap.realizationMap.comp (e_i2.toFun.comp e_i2.symm.toFun) =
        e_i2.symm.toFun := by
      rw [← ContinuousMap.comp_assoc, he_i2_eq, hpi_comp_i2, ContinuousMap.id_comp]
    exact hright ▸ hleft
  have hi2_comp_pi :
      (i2.realizationMap.comp piMap.realizationMap).Homotopic (ContinuousMap.id _) :=
    ((ContinuousMap.Homotopic.refl i2.realizationMap).comp hpi_hom_symm).trans
      (he_i2_eq ▸ e_i2.right_inv)
  let e3 : Hplus.cliqueComplex.Realization ≃ₕ G'.cliqueComplex.Realization :=
    ⟨piMap.realizationMap, i2.realizationMap, hi2_comp_pi,
      hpi_comp_i2 ▸ ContinuousMap.Homotopic.refl _⟩
  have hcomp_simplicial :
      piMap.comp (j.comp i1) = SimplicialMap.inclusion (SimpleGraph.cliqueComplex_mono hle) :=
    DFunLike.ext _ _ fun x ↦ by
      simp only [SimplicialMap.comp_apply, SimplicialMap.inclusion_apply, piMap, j, i1, i1Hom]; rfl
  refine ⟨(e1.trans e2).trans e3, ?_⟩
  change e3.toFun.comp (e2.toFun.comp e1.toFun) = _
  rw [show e3.toFun = piMap.realizationMap from rfl, he2_eq, he1_eq,
    ← SimplicialMap.realizationMap_comp, ← SimplicialMap.realizationMap_comp, hcomp_simplicial]

end ConeRetract
end PaperLib.CircleVietorisRips

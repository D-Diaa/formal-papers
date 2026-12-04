module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.CubicGoodSide
public import PaperLib.Combinatorics.SimpleGraph.GallaiTree

import PaperLib.Combinatorics.SimpleGraph.Kempe.BlockList
import PaperLib.Combinatorics.SimpleGraph.Kempe.RubinBlock
import PaperLib.Combinatorics.SimpleGraph.IntervalIndex.BlockMetric

/-!
# Degree-`2`/`3` Gallai-Tree Structure and Triangle-Free Star Swappability

Structural Gallai-tree lemmas and the triangle-free star swappability reduction for the
bridgeless diamond-free case of the Feghali–Johnson–Paulusma (2017) cubic Kempe-equivalence
theorem:

1. **Degree-`2`/`3` Gallai-tree structure**:
   `PaperLib.SimpleGraph.Kempe.not_isGallaiTree_of_twoCut_side_subset`,
   `PaperLib.SimpleGraph.Kempe.gallaiTree_deg2_dichotomy`,
   `PaperLib.SimpleGraph.Kempe.three_le_card_deg2_of_isGallaiTree`,
   `PaperLib.SimpleGraph.Kempe.gallaiTree_deg2_triangleFree_ge`.
2. **Componentwise list coloring and triangle-free star swappability**:
   `PaperLib.SimpleGraph.Kempe.hasListColoring_of_forall_component`,
   `PaperLib.SimpleGraph.Kempe.isListSwappable_const_three_of_triangleFree_star`.

## References

- C. Feghali, M. Johnson, and D. Paulusma, "Kempe equivalence of colourings of cubic graphs",
  *European J. Combin.* **59** (2017), 1–10.
- O. V. Borodin, "Criterion of chromaticity of a degree prescription", in *Abstracts of IV
  All-Union Conf. on Theoretical Cybernetics* (Novosibirsk, 1977), 127–128.
- P. Erdős, A. L. Rubin, and H. Taylor, "Choosability in graphs", *Congr. Numer.* **26** (1979),
  125–157.
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib.SimpleGraph.Kempe

variable {V W : Type*}

private def cutEdges [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) : Finset (V × V) :=
  (A ×ˢ Aᶜ).filter fun p ↦ G.Adj p.1 p.2

/-! ### 2. Degree-`2`/`3` Gallai-Tree Structure -/

private lemma ne_top_of_cubic_not_k4 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hk4 : IsEmpty (G ≃g completeGraph (Fin 4))) : G ≠ ⊤ := by
  classical
  intro htop
  obtain ⟨v₀⟩ := hconn.nonempty
  have hnf : G.neighborFinset v₀ = Finset.univ.erase v₀ := by
    ext w; simp [htop, ne_comm]
  have hdeg : G.degree v₀ = Fintype.card V - 1 := by
    rw [← card_neighborFinset_eq_degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ v₀),
      Finset.card_univ]
  have hcard : Fintype.card V = 4 := by have := hreg v₀; omega
  let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  exact hk4.false
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        rw [htop]; simp [completeGraph, e.injective.ne_iff] }

private lemma not_isClique_card_ge_four_of_cubic_not_k4 [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3) (hk4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    {C : Set V} {B : Set C} [Fintype B] (hcl : (G.induce C).IsClique B) :
    ¬ 4 ≤ Fintype.card B := by
  classical
  intro hge4
  have hBreg := isRegularOfDegree_induce_of_isClique hcl
  have hBne : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  let S : Set V := Subtype.val '' (Subtype.val '' (Set.univ : Set B))
  have hB_le : ∀ x : B, (G.induce C).degree x.1 ≤ G.degree x.1.1 := fun x ↦ by
    have hsub : ((G.induce C).neighborFinset x.1).image (fun y ↦ y.1) ⊆
        G.neighborFinset x.1.1 := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact (mem_neighborFinset G _ _).mpr ((mem_neighborFinset (G.induce C) _ _).mp hy)
    calc (G.induce C).degree x.1
        = ((G.induce C).neighborFinset x.1).card := (card_neighborFinset_eq_degree _ _).symm
      _ = (((G.induce C).neighborFinset x.1).image (fun y ↦ y.1)).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (G.neighborFinset x.1.1).card := Finset.card_le_card hsub
      _ = G.degree x.1.1 := card_neighborFinset_eq_degree _ _
  have hB_card : Fintype.card B = 4 := by
    obtain ⟨x₀⟩ := hBne
    have h1 : Fintype.card B - 1 = ((G.induce C).induce B).degree x₀ := (hBreg x₀).symm
    have h2 : ((G.induce C).induce B).degree x₀ ≤ (G.induce C).degree x₀.1 := by
      have hsub : (((G.induce C).induce B).neighborFinset x₀).image (fun y ↦ y.1) ⊆
          (G.induce C).neighborFinset x₀.1 := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        exact (mem_neighborFinset (G.induce C) _ _).mpr
          ((mem_neighborFinset ((G.induce C).induce B) _ _).mp hy)
      calc ((G.induce C).induce B).degree x₀
          = (((G.induce C).induce B).neighborFinset x₀).card :=
            (card_neighborFinset_eq_degree _ _).symm
        _ = ((((G.induce C).induce B).neighborFinset x₀).image (fun y ↦ y.1)).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ ((G.induce C).neighborFinset x₀.1).card := Finset.card_le_card hsub
        _ = (G.induce C).degree x₀.1 := card_neighborFinset_eq_degree _ _
    have h3 := (hB_le x₀).trans (hreg x₀.1.1).le
    omega
  have hcl_S : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S := by
    intro u hu v huv
    obtain ⟨⟨x, hxB⟩, _, rfl⟩ : ∃ x : B, True ∧ x.1.1 = u := by
      rcases hu with ⟨_, ⟨x, _, rfl⟩, rfl⟩; exact ⟨x, trivial, rfl⟩
    let NB : Finset V :=
      (((G.induce C).induce B).neighborFinset ⟨x, hxB⟩).image (fun y ↦ y.1.1)
    have hsub : NB ⊆ G.neighborFinset x.1 := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact (mem_neighborFinset G _ _).mpr
        ((mem_neighborFinset ((G.induce C).induce B) _ _).mp hy)
    have hcard : NB.card = (G.neighborFinset x.1).card := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Subtype.ext h)),
        card_neighborFinset_eq_degree, hBreg ⟨x, hxB⟩, hB_card,
        card_neighborFinset_eq_degree, hreg x.1]
    have heq : NB = G.neighborFinset x.1 := Finset.eq_of_subset_of_card_le hsub hcard.ge
    have hvNB : v ∈ NB := heq ▸ (mem_neighborFinset G _ _).mpr huv
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hvNB
    exact ⟨y.1, ⟨y, Set.mem_univ _, rfl⟩, rfl⟩
  have hS_univ : ∀ v : V, v ∈ S := fun v ↦ by
    obtain ⟨x₀⟩ := hBne
    obtain ⟨p⟩ := hconn x₀.1.1 v
    suffices ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∈ S from
      this p ⟨x₀.1, ⟨x₀, Set.mem_univ _, rfl⟩, rfl⟩
    intro a b q; induction q with
    | nil => exact id
    | cons h _ ih => intro ha; exact ih (hcl_S _ ha _ h)
  have htop : G = ⊤ := eq_top_iff.mpr fun a b hab ↦ by
    obtain ⟨_, ⟨xa, _, rfl⟩, rfl⟩ := hS_univ a
    obtain ⟨_, ⟨xb, _, rfl⟩, rfl⟩ := hS_univ b
    exact hcl xa.2 xb.2 (fun h ↦ hab (congrArg Subtype.val h))
  exact ne_top_of_cubic_not_k4 hconn hreg hk4 htop

private lemma degree_block_le_two_of_cubic_not_k4 [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3) (hk4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    {C : Set V} (hgt : (G.induce C).IsGallaiTree) (B : (G.induce C).BlockVertex)
    [Fintype B.1] (x : B.1) : ((G.induce C).induce B.1).degree x ≤ 2 := by
  have hfor := (isGallaiTree_iff.mp hgt).2
  rcases isGallaiForest_iff.mp hfor B.1 B.2 with hcl | hodd
  · rw [isRegularOfDegree_induce_of_isClique hcl x]
    have hlt := not_isClique_card_ge_four_of_cubic_not_k4 hconn hreg hk4 hcl
    omega
  · rw [hodd.isRegularOfDegree_two x]

/-- In a finite connected bridgeless `3`-regular graph `G ≇ K_4`, if `C` contains a vertex set `R`
(`3 ≤ R.card`) whose boundary in `G` is contained in `{v₁, v₂} ⊆ R`, then `G.induce C` is
not a Gallai tree. -/
theorem not_isGallaiTree_of_twoCut_side_subset [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3) (hk4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    (hbr : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v)
    {R : Finset V} {v₁ v₂ : V} (hR3 : 3 ≤ R.card) (hv₁ : v₁ ∈ R) (hv₂ : v₂ ∈ R)
    (hv12 : v₁ ≠ v₂)
    (hclosed : ∀ x ∈ R, x ≠ v₁ → x ≠ v₂ → ∀ y, G.Adj x y → y ∈ R)
    {C : Set V} (hRC : (R : Set V) ⊆ C) :
    ¬ (G.induce C).IsGallaiTree := by
  classical
  intro hgt
  let H := G.induce C
  have hHconn : H.Connected := (isGallaiTree_iff.mp hgt).1
  have hHfor : H.IsGallaiForest := (isGallaiTree_iff.mp hgt).2
  have hdeg_int : ∀ z : C, z.1 ∈ R → z.1 ≠ v₁ → z.1 ≠ v₂ → H.degree z = 3 :=
    fun z hz h1 h2 ↦ by
      have hbij : (H.neighborFinset z).image (fun w ↦ w.1) = G.neighborFinset z.1 := by
        ext y; simp only [Finset.mem_image, mem_neighborFinset]
        exact ⟨fun ⟨w, hw, hy⟩ ↦ hy ▸ hw,
          fun hy ↦ ⟨⟨y, hRC (hclosed z.1 hz h1 h2 y hy)⟩, hy, rfl⟩⟩
      rw [← card_neighborFinset_eq_degree,
        ← Finset.card_image_of_injective (H.neighborFinset z) Subtype.val_injective,
        hbij, card_neighborFinset_eq_degree, hreg z.1]
  -- Helper: outside component D(z, w) in H - {z}
  let comp (z w : C) : Finset C :=
    Finset.univ.filter fun u ↦ ∃ (hz : z ≠ u) (hw : z ≠ w),
      (H.induce ({z}ᶜ : Set C)).Reachable ⟨w, hw.symm⟩ ⟨u, hz.symm⟩
  -- Key claim: if {z, w} is a K_2 block of H, z ∈ R \ {v₁, v₂}, and D(z, w) avoids
  -- v₁, v₂, then (w.1, z.1) is a bridge of G.
  have hbridge : ∀ (z w : C) (B : H.BlockVertex),
      z.1 ∈ R → z.1 ≠ v₁ → z.1 ≠ v₂ → H.Adj z w →
      (hzB : z ∈ B.1) → w ∈ B.1 → (H.induce B.1).degree ⟨z, hzB⟩ = 1 →
      (∀ u ∈ comp z w, u.1 ≠ v₁ ∧ u.1 ≠ v₂) → False := by
    intro z w B hzR hz1 hz2 hzw hzB hwB hdeg1 havoid
    have hB_card : Fintype.card B.1 = 2 := by
      rcases isGallaiForest_iff.mp hHfor B.1 B.2 with hcl | hodd
      · have h1 := isRegularOfDegree_induce_of_isClique hcl ⟨z, hzB⟩
        omega
      · have h2 := hodd.isRegularOfDegree_two ⟨z, hzB⟩
        omega
    have hB_eq : ∀ u : C, u ∈ B.1 → u = z ∨ u = w := fun u huB ↦ by
      by_contra hne; push Not at hne
      have hsub : ({⟨z, hzB⟩, ⟨w, hwB⟩, ⟨u, huB⟩} : Finset B.1) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hzw.ne, Ne.symm hne.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hne.2]), Finset.card_singleton,
        Finset.card_univ, hB_card] at hcard
      omega
    have hw_mem : w ∈ comp z w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw.ne, hzw.ne, Reachable.refl _⟩
    have hcomp_R : ∀ u ∈ comp z w, u.1 ∈ R ∧ u.1 ≠ v₁ ∧ u.1 ≠ v₂ :=
      fun u hu ↦ by
        obtain ⟨_, hzu, hzw', hr⟩ := Finset.mem_filter.mp hu
        have hav := havoid u hu
        refine ⟨?_, hav.1, hav.2⟩
        obtain ⟨p⟩ := hr
        suffices ∀ {a b : ({z}ᶜ : Set C)} (q : (H.induce ({z}ᶜ : Set C)).Walk a b),
            a.1 ∈ comp z w → a.1.1 ∈ R → b.1.1 ∈ R from
          this p hw_mem (hclosed z.1 hzR hz1 hz2 w.1 hzw)
        intro a b q; induction q with
        | nil => intro _ ha; exact ha
        | @cons a m _ hadj _ ih =>
          intro haC haR
          have hmC : m.1 ∈ comp z w := by
            obtain ⟨_, _, hzw'', hra⟩ := Finset.mem_filter.mp haC
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Set.mem_compl_singleton_iff.mp m.2).symm, hzw'', hra.trans (Adj.reachable hadj)⟩
          have hav_a := havoid a.1 haC
          exact ih hmC (hclosed a.1.1 haR hav_a.1 hav_a.2 m.1.1 hadj)
    let A : Finset V := (comp z w).image (fun u ↦ u.1)
    have hA_ne : A.Nonempty := ⟨w.1, Finset.mem_image.mpr ⟨w, hw_mem, rfl⟩⟩
    have hz_notA : z.1 ∉ A := by
      intro h; obtain ⟨u, hu, huEq⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hu).2.1 (Subtype.ext huEq.symm)
    have hcut_sub : cutEdges G A ⊆ {(w.1, z.1)} := by
      intro ⟨a, b⟩ hab
      simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hab
      obtain ⟨⟨haA, hbA⟩, hGadj⟩ := hab
      obtain ⟨ua, huaC, rfl⟩ := Finset.mem_image.mp haA
      obtain ⟨huaR, hua1, hua2⟩ := hcomp_R ua huaC
      have hbR : b ∈ R := hclosed ua.1 huaR hua1 hua2 b hGadj
      let ub : C := ⟨b, hRC hbR⟩
      have hub_eq_z : ub = z := by
        by_contra hbz
        obtain ⟨_, _, hzw', hra⟩ := Finset.mem_filter.mp huaC
        have hubC : ub ∈ comp z w := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Ne.symm hbz, hzw',
            hra.trans (Adj.reachable (show (H.induce ({z}ᶜ : Set C)).Adj
              ⟨ua, (Finset.mem_filter.mp huaC).2.1.symm⟩ ⟨ub, hbz⟩ from hGadj))⟩
        exact hbA (Finset.mem_image.mpr ⟨ub, hubC, rfl⟩)
      have hua_eq_w : ua = w := by
        by_contra huaw
        obtain ⟨_, hza, hzw', hra⟩ := Finset.mem_filter.mp huaC
        obtain ⟨p⟩ := hra
        let p' := p.bypass
        have hp'_path : p'.IsPath := p.bypass_isPath
        have hp_H : (p'.map (Embedding.induce ({z}ᶜ : Set C)).toHom).IsPath :=
          hp'_path.map Subtype.val_injective
        have hz_not_sup : z ∉ (p'.map (Embedding.induce ({z}ᶜ : Set C)).toHom).support := by
          intro hmem
          rw [Walk.support_map, List.mem_map] at hmem
          obtain ⟨t, _, ht⟩ := hmem
          exact t.2 ht
        have hq_path : (Walk.cons (show H.Adj z ua from hub_eq_z ▸ hGadj.symm)
            (p'.map (Embedding.induce ({z}ᶜ : Set C)).toHom).reverse).IsPath := by
          refine hp_H.reverse.cons fun h ↦ hz_not_sup ?_
          rwa [Walk.support_reverse, List.mem_reverse] at h
        have huaB : ua ∈ B.1 := Walk.IsPath.subset_of_isBlock B.2 hq_path hzB hwB ua (by
          simp [Walk.support_cons])
        rcases hB_eq ua huaB with rfl | rfl
        · exact hza rfl
        · exact huaw rfl
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨congrArg Subtype.val hua_eq_w, congrArg Subtype.val hub_eq_z⟩
    have hle1 : (cutEdges G A).card ≤ 1 := (Finset.card_le_card hcut_sub).trans (by simp)
    have hge2 : 2 ≤ (cutEdges G A).card :=
      two_le_card_cutEdges_of_bridgeless hconn hbr hA_ne ⟨z.1, Finset.mem_compl.mpr hz_notA⟩
    omega
  -- Disjointness of D(z, w) from a block B when z ∈ B, w ∉ B
  have hcomp_disj_block : ∀ (B : H.BlockVertex) (z w : C),
      z ∈ B.1 → w ∉ B.1 → H.Adj z w → ∀ u ∈ comp z w, u ∉ B.1 := by
    intro B z w hzB hwB hzw u hu huB
    obtain ⟨_, hzu, hzw', hr⟩ := Finset.mem_filter.mp hu
    obtain ⟨p⟩ := hr
    let p' := p.bypass
    have hp_H : (p'.map (Embedding.induce ({z}ᶜ : Set C)).toHom).IsPath :=
      p.bypass_isPath.map Subtype.val_injective
    have hz_not_sup : z ∉ (p'.map (Embedding.induce ({z}ᶜ : Set C)).toHom).support := by
      intro hmem; rw [Walk.support_map, List.mem_map] at hmem
      obtain ⟨t, _, ht⟩ := hmem; exact t.2 ht
    have hq_path : (Walk.cons hzw (p'.map (Embedding.induce ({z}ᶜ : Set C)).toHom)).IsPath :=
      hp_H.cons hz_not_sup
    exact hwB (Walk.IsPath.subset_of_isBlock B.2 hq_path hzB huB w
      (List.mem_cons_of_mem _ (Walk.start_mem_support _)))
  -- Disjointness of D(z, w₁) and D(z, w₂) when {z, w₂} is a K₂ block and w₁ ≠ w₂
  have hcomp_disj_same : ∀ (z w₁ w₂ : C) (B₂ : H.BlockVertex),
      H.Adj z w₁ → H.Adj z w₂ → w₁ ≠ w₂ → (hzB₂ : z ∈ B₂.1) →
      w₂ ∈ B₂.1 → (H.induce B₂.1).degree ⟨z, hzB₂⟩ = 1 →
      Disjoint (comp z w₁) (comp z w₂) := by
    intro z w₁ w₂ B₂ hzw₁ hzw₂ hw12 hzB₂ hw₂B₂ hdeg1
    have hB₂_card : Fintype.card B₂.1 = 2 := by
      rcases isGallaiForest_iff.mp hHfor B₂.1 B₂.2 with hcl | hodd
      · have h1 := isRegularOfDegree_induce_of_isClique hcl ⟨z, hzB₂⟩; omega
      · have h2 := hodd.isRegularOfDegree_two ⟨z, hzB₂⟩; omega
    have hw₁_notB₂ : w₁ ∉ B₂.1 := fun hw₁B₂ ↦ by
      have hsub :
          ({⟨z, hzB₂⟩, ⟨w₂, hw₂B₂⟩, ⟨w₁, hw₁B₂⟩} : Finset B₂.1) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hzw₂.ne, hzw₁.ne]),
        Finset.card_insert_of_notMem (by simp [hw12.symm]), Finset.card_singleton,
        Finset.card_univ, hB₂_card] at hcard
      omega
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    obtain ⟨_, _, _, hr₁⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨_, _, _, hr₂⟩ := Finset.mem_filter.mp hu₂
    have hw₂_in : w₂ ∈ comp z w₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hzw₂.ne, hzw₁.ne, hr₁.trans hr₂.symm⟩
    exact hcomp_disj_block B₂ z w₁ hzB₂ hw₁_notB₂ hzw₁ w₂ hw₂_in hw₂B₂
  -- Disjointness of D(z₁, w₁) and D(z₂, w₂) for distinct z₁, z₂ ∈ B with w₁, w₂ ∉ B.
  have hcomp_disj_diff : ∀ (B : H.BlockVertex) (z₁ z₂ w₁ w₂ : C),
      z₁ ∈ B.1 → z₂ ∈ B.1 → z₁ ≠ z₂ → w₁ ∉ B.1 → w₂ ∉ B.1 →
      H.Adj z₁ w₁ → H.Adj z₂ w₂ → Disjoint (comp z₁ w₁) (comp z₂ w₂) := by
    intro B z₁ z₂ w₁ w₂ hz₁B hz₂B hz12 hw₁B hw₂B h1 h2
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    obtain ⟨_, h1u, h1w, hr₁⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨_, h2u, h2w, hr₂⟩ := Finset.mem_filter.mp hu₂
    obtain ⟨p₁⟩ := hr₁; obtain ⟨p₂⟩ := hr₂.symm
    let q₁ := p₁.map (Embedding.induce ({z₁}ᶜ : Set C)).toHom
    let q₂ := p₂.map (Embedding.induce ({z₂}ᶜ : Set C)).toHom
    have hq₁_disj : ∀ t ∈ q₁.support, t ∉ B.1 := fun t ht ↦ by
      rw [Walk.support_map, List.mem_map] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      have hs_reach : (H.induce ({z₁}ᶜ : Set C)).Reachable ⟨w₁, h1w.symm⟩ s :=
        ⟨p₁.takeUntil s hs⟩
      exact hcomp_disj_block B z₁ w₁ hz₁B hw₁B h1 s.1
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Set.mem_compl_singleton_iff.mp s.2).symm, h1w, hs_reach⟩)
    have hq₂_disj : ∀ t ∈ q₂.support, t ∉ B.1 := fun t ht ↦ by
      rw [Walk.support_map, List.mem_map] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      have hs_reach : (H.induce ({z₂}ᶜ : Set C)).Reachable ⟨w₂, h2w.symm⟩ s :=
        ⟨(p₂.dropUntil s hs).reverse⟩
      exact hcomp_disj_block B z₂ w₂ hz₂B hw₂B h2 s.1
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Set.mem_compl_singleton_iff.mp s.2).symm, h2w, hs_reach⟩)
    let r := (q₁.append q₂).bypass
    have hr_disj : ∀ t ∈ r.support, t ∉ B.1 := fun t ht ↦ by
      have hm := (Walk.mem_support_append_iff q₁ q₂).mp
        ((q₁.append q₂).support_bypass_subset_support ht)
      rcases hm with h | h
      · exact hq₁_disj t h
      · exact hq₂_disj t h
    have hr_path : r.IsPath := (q₁.append q₂).bypass_isPath
    have hfull_path : (Walk.cons h1 (r.concat h2.symm)).IsPath := by
      have hrc : (r.concat h2.symm).IsPath :=
        hr_path.concat (fun hm ↦ hr_disj z₂ hm hz₂B) h2.symm
      refine hrc.cons fun hm ↦ ?_
      have hm' : z₁ ∈ r.support ++ [z₂] := (Walk.support_concat r h2.symm) ▸ hm
      rw [List.mem_append, List.mem_singleton] at hm'
      rcases hm' with hm' | rfl
      · exact hr_disj z₁ hm' hz₁B
      · exact hz12 rfl
    exact hw₁B (Walk.IsPath.subset_of_isBlock B.2 hfull_path hz₁B hz₂B w₁ (by
      simp [Walk.support_cons]))
  -- Pick z₀ ∈ R \ {v₁, v₂}
  have hex_z0 : ∃ z₀ ∈ R, z₀ ≠ v₁ ∧ z₀ ≠ v₂ := by
    have hpos : 0 < ((R.erase v₁).erase v₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv12.symm, hv₂⟩),
        Finset.card_erase_of_mem hv₁]; omega
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hpos
    exact ⟨z₀, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz₀),
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz₀)).1, (Finset.mem_erase.mp hz₀).1⟩
  obtain ⟨z₀_v, hz₀R, hz₀1, hz₀2⟩ := hex_z0
  let z₀ : C := ⟨z₀_v, hRC hz₀R⟩
  have hdeg_z₀ : H.degree z₀ = 3 := hdeg_int z₀ hz₀R hz₀1 hz₀2
  -- Case split: does z₀ lie in a block B of induced degree 2?
  by_cases hbig :
      ∃ B : H.BlockVertex, ∃ hzB : z₀ ∈ B.1, (H.induce B.1).degree ⟨z₀, hzB⟩ = 2
  · obtain ⟨B, hz₀B, hdegB⟩ := hbig
    have hB_reg : (H.induce B.1).IsRegularOfDegree 2 := by
      have hregB := hHfor.isRegularOfDegree_block B
      have hEq : (H.induce B.1).chromaticNumber.toNat - 1 = 2 := by
        have := hregB ⟨z₀, hz₀B⟩; omega
      rwa [hEq] at hregB
    have hB_ge3 : 3 ≤ Fintype.card B.1 := by
      have hlt := (H.induce B.1).degree_lt_card_verts ⟨z₀, hz₀B⟩
      rw [hdegB] at hlt; exact hlt
    -- For every z ∈ B with z.1 ∈ R \ {v₁, v₂}, z has a unique neighbor w ∉ B in a K₂ block.
    have hex_out : ∀ (z : C), z ∈ B.1 → z.1 ∈ R → z.1 ≠ v₁ → z.1 ≠ v₂ →
        ∃ (w : C) (Bw : H.BlockVertex) (hzBw : z ∈ Bw.1),
          w ∉ B.1 ∧ H.Adj z w ∧ w ∈ Bw.1 ∧ (H.induce Bw.1).degree ⟨z, hzBw⟩ = 1 := by
      intro z hzB hzR hz1 hz2
      have hdeg_z := hdeg_int z hzR hz1 hz2
      have hex_w : ∃ w : C, H.Adj z w ∧ w ∉ B.1 := by
        by_contra hall; push Not at hall
        have hsub : H.neighborFinset z ⊆
            ((H.induce B.1).neighborFinset ⟨z, hzB⟩).image (fun y ↦ y.1) := by
          intro w hw
          have hadj := (mem_neighborFinset H z w).mp hw
          exact Finset.mem_image.mpr ⟨⟨w, hall w hadj⟩,
            (mem_neighborFinset (H.induce B.1) _ _).mpr hadj, rfl⟩
        have hle := Finset.card_le_card hsub
        rw [card_neighborFinset_eq_degree, hdeg_z,
          Finset.card_image_of_injective _ Subtype.val_injective,
          card_neighborFinset_eq_degree, hB_reg ⟨z, hzB⟩] at hle
        omega
      obtain ⟨w, hzw, hwB⟩ := hex_w
      obtain ⟨Bw_set, hBw, hzw_sub⟩ := hzw.exists_isBlock_superset_pair
      let Bw : H.BlockVertex := ⟨Bw_set, hBw⟩
      have hzBw : z ∈ Bw.1 := hzw_sub (Set.mem_insert z {w})
      have hwBw : w ∈ Bw.1 := hzw_sub (Set.mem_insert_of_mem z (Set.mem_singleton w))
      have hBw_ne : Bw ≠ B := fun h ↦ hwB (h ▸ hwBw)
      have hsum := degree_eq_sum_blockVertex (G := H) z
      have hpair : ({⟨B, hzB⟩, ⟨Bw, hzBw⟩} : Finset {X : H.BlockVertex // z ∈ X.1}) ⊆
          Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset
        (f := fun X : {X : H.BlockVertex // z ∈ X.1} ↦
          (H.induce X.1.1).degree ⟨z, X.2⟩) hpair
      rw [Finset.sum_pair (fun h ↦ hBw_ne (congrArg Subtype.val h).symm),
        ← hsum, hdeg_z, hB_reg ⟨z, hzB⟩] at hle
      dsimp only at hle
      have hpos : 1 ≤ (H.induce Bw.1).degree ⟨z, hzBw⟩ := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨⟨w, hwBw⟩,
          (mem_neighborFinset (H.induce Bw.1) _ _).mpr hzw⟩
      exact ⟨w, Bw, hzBw, hwB, hzw, hwBw, by omega⟩
    -- Check which of v₁, v₂ lie in B.
    let u₁ : C := ⟨v₁, hRC hv₁⟩
    let u₂ : C := ⟨v₂, hRC hv₂⟩
    have hsub1 : ∀ u : C, u.1 = v₁ → u = u₁ := fun _ h ↦ Subtype.ext h
    have hsub2 : ∀ u : C, u.1 = v₂ → u = u₂ := fun _ h ↦ Subtype.ext h
    by_cases hv₁B : u₁ ∈ B.1
    · by_cases hv₂B : u₂ ∈ B.1
      · -- Both v₁, v₂ ∈ B: D(z₀, w₀) avoids both
        obtain ⟨w₀, Bw, hzBw, hwB, hzw, hwBw, hdeg1⟩ :=
          hex_out z₀ hz₀B hz₀R hz₀1 hz₀2
        exact hbridge z₀ w₀ Bw hz₀R hz₀1 hz₀2 hzw hzBw hwBw hdeg1 fun u hu ↦
          ⟨fun h ↦ hcomp_disj_block B z₀ w₀ hz₀B hwB hzw u hu
            ((hsub1 u h).symm ▸ hv₁B),
           fun h ↦ hcomp_disj_block B z₀ w₀ hz₀B hwB hzw u hu
            ((hsub2 u h).symm ▸ hv₂B)⟩
      · -- v₁ ∈ B, v₂ ∉ B: B \ {v₁} is connected, stays in R \ {v₁, v₂}, has ≥ 2 vertices.
        let cv₁ : B.1 := ⟨u₁, hv₁B⟩
        have hB_conn : ((H.induce B.1).induce ({cv₁}ᶜ : Set B.1)).Connected := by
          have hnc : ¬ (H.induce B.1).IsCutVertex cv₁ := B.2.not_isCutVertex cv₁
          have hnt : Nontrivial B.1 := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          have hne : Nonempty ({cv₁}ᶜ : Set B.1) := by
            obtain ⟨a, ha⟩ := exists_ne cv₁; exact ⟨⟨a, ha⟩⟩
          exact Connected.mk fun a b ↦ by
            obtain ⟨p, hp⟩ :=
              (B.2.connected.preconnected a.1 b.1).exists_walk_notMem_support_of_not_isCutVertex
                hnc a.2 b.2
            exact ⟨p.induce ({cv₁}ᶜ : Set B.1) fun t ht hEq ↦ hp (hEq ▸ ht)⟩
        have hB_inR : ∀ x : B.1, x ≠ cv₁ → x.1.1 ∈ R ∧ x.1.1 ≠ v₁ ∧ x.1.1 ≠ v₂ :=
          fun x hx ↦ by
            have hx1 : x.1.1 ≠ v₁ := fun h ↦ hx (Subtype.ext (hsub1 x.1 h))
            have hx2 : x.1.1 ≠ v₂ := fun h ↦ hv₂B (hsub2 x.1 h ▸ x.2)
            refine ⟨?_, hx1, hx2⟩
            have hz₀_ne : (⟨z₀, hz₀B⟩ : B.1) ≠ cv₁ :=
              fun h ↦ hz₀1 (congrArg (fun t : B.1 ↦ t.1.1) h)
            obtain ⟨p⟩ := hB_conn ⟨⟨z₀, hz₀B⟩, hz₀_ne⟩ ⟨x, hx⟩
            suffices ∀ {a b : ({cv₁}ᶜ : Set B.1)}
                (q : ((H.induce B.1).induce ({cv₁}ᶜ : Set B.1)).Walk a b),
                a.1.1.1 ∈ R → b.1.1.1 ∈ R from this p hz₀R
            intro a b q; induction q with
            | nil => exact id
            | @cons a m _ hadj _ ih =>
              intro haR
              have ha1 : a.1.1.1 ≠ v₁ := fun h ↦ a.2 (Subtype.ext (hsub1 a.1.1 h))
              have ha2 : a.1.1.1 ≠ v₂ := fun h ↦ hv₂B (hsub2 a.1.1 h ▸ a.1.2)
              exact ih (hclosed a.1.1.1 haR ha1 ha2 m.1.1.1 hadj)
        have hcard_er : 2 ≤ (Finset.univ.erase cv₁).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ cv₁), Finset.card_univ]; omega
        obtain ⟨a, ha, b, hb, hab⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase cv₁).card)
        have ha_ne : a ≠ cv₁ := (Finset.mem_erase.mp ha).1
        have hb_ne : b ≠ cv₁ := (Finset.mem_erase.mp hb).1
        obtain ⟨haR, ha1, ha2⟩ := hB_inR a ha_ne
        obtain ⟨hbR, hb1, hb2⟩ := hB_inR b hb_ne
        obtain ⟨wa, Bwa, haBwa, hwaB, hawa, hwaBwa, hdega⟩ := hex_out a.1 a.2 haR ha1 ha2
        obtain ⟨wb, Bwb, hbBwb, hwbB, hbwb, hwbBwb, hdegb⟩ := hex_out b.1 b.2 hbR hb1 hb2
        have hdisj := hcomp_disj_diff B a.1 b.1 wa wb a.2 b.2 (Subtype.val_injective.ne hab)
          hwaB hwbB hawa hbwb
        by_cases hma : u₂ ∈ comp a.1 wa
        · exact hbridge b.1 wb Bwb hbR hb1 hb2 hbwb hbBwb hwbBwb hdegb fun u hu ↦
            ⟨fun h ↦ hcomp_disj_block B b.1 wb b.2 hwbB hbwb u hu ((hsub1 u h).symm ▸ hv₁B),
             fun h ↦ Finset.disjoint_left.mp hdisj hma (hsub2 u h ▸ hu)⟩
        · exact hbridge a.1 wa Bwa haR ha1 ha2 hawa haBwa hwaBwa hdega fun u hu ↦
            ⟨fun h ↦ hcomp_disj_block B a.1 wa a.2 hwaB hawa u hu ((hsub1 u h).symm ▸ hv₁B),
             fun h ↦ hma (hsub2 u h ▸ hu)⟩
    · by_cases hv₂B : u₂ ∈ B.1
      · -- v₂ ∈ B, v₁ ∉ B: symmetric to above
        let cv₂ : B.1 := ⟨u₂, hv₂B⟩
        have hB_conn : ((H.induce B.1).induce ({cv₂}ᶜ : Set B.1)).Connected := by
          have hnc : ¬ (H.induce B.1).IsCutVertex cv₂ := B.2.not_isCutVertex cv₂
          have hnt : Nontrivial B.1 := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          have hne : Nonempty ({cv₂}ᶜ : Set B.1) := by
            obtain ⟨a, ha⟩ := exists_ne cv₂; exact ⟨⟨a, ha⟩⟩
          exact Connected.mk fun a b ↦ by
            obtain ⟨p, hp⟩ :=
              (B.2.connected.preconnected a.1 b.1).exists_walk_notMem_support_of_not_isCutVertex
                hnc a.2 b.2
            exact ⟨p.induce ({cv₂}ᶜ : Set B.1) fun t ht hEq ↦ hp (hEq ▸ ht)⟩
        have hB_inR : ∀ x : B.1, x ≠ cv₂ → x.1.1 ∈ R ∧ x.1.1 ≠ v₁ ∧ x.1.1 ≠ v₂ :=
          fun x hx ↦ by
            have hx1 : x.1.1 ≠ v₁ := fun h ↦ hv₁B (hsub1 x.1 h ▸ x.2)
            have hx2 : x.1.1 ≠ v₂ := fun h ↦ hx (Subtype.ext (hsub2 x.1 h))
            refine ⟨?_, hx1, hx2⟩
            have hz₀_ne : (⟨z₀, hz₀B⟩ : B.1) ≠ cv₂ :=
              fun h ↦ hz₀2 (congrArg (fun t : B.1 ↦ t.1.1) h)
            obtain ⟨p⟩ := hB_conn ⟨⟨z₀, hz₀B⟩, hz₀_ne⟩ ⟨x, hx⟩
            suffices ∀ {a b : ({cv₂}ᶜ : Set B.1)}
                (q : ((H.induce B.1).induce ({cv₂}ᶜ : Set B.1)).Walk a b),
                a.1.1.1 ∈ R → b.1.1.1 ∈ R from this p hz₀R
            intro a b q; induction q with
            | nil => exact id
            | @cons a m _ hadj _ ih =>
              intro haR
              have ha1 : a.1.1.1 ≠ v₁ := fun h ↦ hv₁B (hsub1 a.1.1 h ▸ a.1.2)
              have ha2 : a.1.1.1 ≠ v₂ := fun h ↦ a.2 (Subtype.ext (hsub2 a.1.1 h))
              exact ih (hclosed a.1.1.1 haR ha1 ha2 m.1.1.1 hadj)
        have hcard_er : 2 ≤ (Finset.univ.erase cv₂).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ cv₂), Finset.card_univ]; omega
        obtain ⟨a, ha, b, hb, hab⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase cv₂).card)
        have ha_ne : a ≠ cv₂ := (Finset.mem_erase.mp ha).1
        have hb_ne : b ≠ cv₂ := (Finset.mem_erase.mp hb).1
        obtain ⟨haR, ha1, ha2⟩ := hB_inR a ha_ne
        obtain ⟨hbR, hb1, hb2⟩ := hB_inR b hb_ne
        obtain ⟨wa, Bwa, haBwa, hwaB, hawa, hwaBwa, hdega⟩ := hex_out a.1 a.2 haR ha1 ha2
        obtain ⟨wb, Bwb, hbBwb, hwbB, hbwb, hwbBwb, hdegb⟩ := hex_out b.1 b.2 hbR hb1 hb2
        have hdisj := hcomp_disj_diff B a.1 b.1 wa wb a.2 b.2 (Subtype.val_injective.ne hab)
          hwaB hwbB hawa hbwb
        by_cases hma : u₁ ∈ comp a.1 wa
        · exact hbridge b.1 wb Bwb hbR hb1 hb2 hbwb hbBwb hwbBwb hdegb fun u hu ↦
            ⟨fun h ↦ Finset.disjoint_left.mp hdisj hma (hsub1 u h ▸ hu),
             fun h ↦ hcomp_disj_block B b.1 wb b.2 hwbB hbwb u hu ((hsub2 u h).symm ▸ hv₂B)⟩
        · exact hbridge a.1 wa Bwa haR ha1 ha2 hawa haBwa hwaBwa hdega fun u hu ↦
            ⟨fun h ↦ hma (hsub1 u h ▸ hu),
             fun h ↦ hcomp_disj_block B a.1 wa a.2 hwaB hawa u hu ((hsub2 u h).symm ▸ hv₂B)⟩
      · -- Neither v₁ nor v₂ ∈ B: all of B ⊆ R \ {v₁, v₂}, has ≥ 3 vertices
        have hB_inR : ∀ x : B.1, x.1.1 ∈ R ∧ x.1.1 ≠ v₁ ∧ x.1.1 ≠ v₂ := fun x ↦ by
          have hx1 : x.1.1 ≠ v₁ := fun h ↦ hv₁B (hsub1 x.1 h ▸ x.2)
          have hx2 : x.1.1 ≠ v₂ := fun h ↦ hv₂B (hsub2 x.1 h ▸ x.2)
          refine ⟨?_, hx1, hx2⟩
          obtain ⟨p⟩ := B.2.connected ⟨z₀, hz₀B⟩ x
          suffices ∀ {a b : B.1} (q : (H.induce B.1).Walk a b), a.1.1 ∈ R → b.1.1 ∈ R from
            this p hz₀R
          intro a b q; induction q with
          | nil => exact id
          | @cons a m _ hadj _ ih =>
            intro haR
            exact ih (hclosed a.1.1 haR (fun h ↦ hv₁B (hsub1 a.1 h ▸ a.2))
              (fun h ↦ hv₂B (hsub2 a.1 h ▸ a.2)) m.1.1 hadj)
        obtain ⟨a, b, c, hab, hac, hbc⟩ : ∃ a b c : B.1, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
          obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp (by rw [Finset.card_univ]; omega :
            1 < (Finset.univ : Finset B.1).card)
          have hpos : 0 < ((Finset.univ.erase a).erase b).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
          obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
          exact ⟨a, b, c, hab, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1.symm,
            (Finset.mem_erase.mp hc).1.symm⟩
        obtain ⟨haR, ha1, ha2⟩ := hB_inR a
        obtain ⟨hbR, hb1, hb2⟩ := hB_inR b
        obtain ⟨hcR, hc1, hc2⟩ := hB_inR c
        obtain ⟨wa, Bwa, haBwa, hwaB, hawa, hwaBwa, hdega⟩ := hex_out a.1 a.2 haR ha1 ha2
        obtain ⟨wb, Bwb, hbBwb, hwbB, hbwb, hwbBwb, hdegb⟩ := hex_out b.1 b.2 hbR hb1 hb2
        obtain ⟨wc, Bwc, hcBwc, hwcB, hcwc, hwcBwc, hdegc⟩ := hex_out c.1 c.2 hcR hc1 hc2
        have hd_ab := hcomp_disj_diff B a.1 b.1 wa wb a.2 b.2 (Subtype.val_injective.ne hab)
          hwaB hwbB hawa hbwb
        have hd_ac := hcomp_disj_diff B a.1 c.1 wa wc a.2 c.2 (Subtype.val_injective.ne hac)
          hwaB hwcB hawa hcwc
        have hd_bc := hcomp_disj_diff B b.1 c.1 wb wc b.2 c.2 (Subtype.val_injective.ne hbc)
          hwbB hwcB hbwb hcwc
        by_cases h1a : u₁ ∈ comp a.1 wa ∨ u₂ ∈ comp a.1 wa
        · by_cases h1b : u₁ ∈ comp b.1 wb ∨ u₂ ∈ comp b.1 wb
          · -- One of u₁, u₂ is in comp a, the other in comp b; so comp c avoids both!
            have hc_av : ∀ u ∈ comp c.1 wc, u.1 ≠ v₁ ∧ u.1 ≠ v₂ := fun u hu ↦ by
              constructor <;> intro heq
              · have hu1 : u₁ ∈ comp c.1 wc := hsub1 u heq ▸ hu
                rcases h1a with h | h
                · exact Finset.disjoint_left.mp hd_ac h hu1
                · rcases h1b with h' | h'
                  · exact Finset.disjoint_left.mp hd_bc h' hu1
                  · exact Finset.disjoint_left.mp hd_ab h h'
              · have hu2 : u₂ ∈ comp c.1 wc := hsub2 u heq ▸ hu
                rcases h1a with h | h
                · rcases h1b with h' | h'
                  · exact Finset.disjoint_left.mp hd_ab h h'
                  · exact Finset.disjoint_left.mp hd_bc h' hu2
                · exact Finset.disjoint_left.mp hd_ac h hu2
            exact hbridge c.1 wc Bwc hcR hc1 hc2 hcwc hcBwc hwcBwc hdegc hc_av
          · push Not at h1b
            exact hbridge b.1 wb Bwb hbR hb1 hb2 hbwb hbBwb hwbBwb hdegb fun u hu ↦
              ⟨fun h ↦ h1b.1 (hsub1 u h ▸ hu), fun h ↦ h1b.2 (hsub2 u h ▸ hu)⟩
        · push Not at h1a
          exact hbridge a.1 wa Bwa haR ha1 ha2 hawa haBwa hwaBwa hdega fun u hu ↦
            ⟨fun h ↦ h1a.1 (hsub1 u h ▸ hu), fun h ↦ h1a.2 (hsub2 u h ▸ hu)⟩
  · -- All blocks containing z₀ have induced degree 1 (so 3 distinct K₂ blocks)
    push Not at hbig
    have hall1 : ∀ (w : C), H.Adj z₀ w →
        ∃ (Bw : H.BlockVertex) (hzBw : z₀ ∈ Bw.1),
          w ∈ Bw.1 ∧ (H.induce Bw.1).degree ⟨z₀, hzBw⟩ = 1 := fun w hzw ↦ by
      obtain ⟨Bw_set, hBw, hsub⟩ := hzw.exists_isBlock_superset_pair
      let Bw : H.BlockVertex := ⟨Bw_set, hBw⟩
      have hzBw : z₀ ∈ Bw.1 := hsub (Set.mem_insert z₀ {w})
      have hwBw : w ∈ Bw.1 := hsub (Set.mem_insert_of_mem z₀ (Set.mem_singleton w))
      have hle2 : (H.induce Bw.1).degree ⟨z₀, hzBw⟩ ≤ 2 :=
        degree_block_le_two_of_cubic_not_k4 hconn hreg hk4 hgt Bw ⟨z₀, hzBw⟩
      have hne2 := hbig Bw hzBw
      have hpos : 1 ≤ (H.induce Bw.1).degree ⟨z₀, hzBw⟩ := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨⟨w, hwBw⟩,
          (mem_neighborFinset (H.induce Bw.1) _ _).mpr hzw⟩
      exact ⟨Bw, hzBw, hwBw, by omega⟩
    have hcard_nf : (H.neighborFinset z₀).card = 3 := by
      rw [card_neighborFinset_eq_degree, hdeg_z₀]
    obtain ⟨w₁, hw₁, w₂, hw₂, h12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset z₀).card)
    have hpos3 : 0 < (((H.neighborFinset z₀).erase w₁).erase w₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hw₂⟩),
        Finset.card_erase_of_mem hw₁, hcard_nf]; omega
    obtain ⟨w₃, hw₃⟩ := Finset.card_pos.mp hpos3
    have h13 : w₁ ≠ w₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw₃)).1.symm
    have h23 : w₂ ≠ w₃ := (Finset.mem_erase.mp hw₃).1.symm
    have hadj₁ : H.Adj z₀ w₁ := (mem_neighborFinset H z₀ w₁).mp hw₁
    have hadj₂ : H.Adj z₀ w₂ := (mem_neighborFinset H z₀ w₂).mp hw₂
    have hadj₃ : H.Adj z₀ w₃ :=
      (mem_neighborFinset H z₀ w₃).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw₃))
    obtain ⟨B₁, hz₁, hw₁B, hd₁⟩ := hall1 w₁ hadj₁
    obtain ⟨B₂, hz₂, hw₂B, hd₂⟩ := hall1 w₂ hadj₂
    obtain ⟨B₃, hz₃, hw₃B, hd₃⟩ := hall1 w₃ hadj₃
    have hd_12 := hcomp_disj_same z₀ w₁ w₂ B₂ hadj₁ hadj₂ h12 hz₂ hw₂B hd₂
    have hd_13 := hcomp_disj_same z₀ w₁ w₃ B₃ hadj₁ hadj₃ h13 hz₃ hw₃B hd₃
    have hd_23 := hcomp_disj_same z₀ w₂ w₃ B₃ hadj₂ hadj₃ h23 hz₃ hw₃B hd₃
    let u₁ : C := ⟨v₁, hRC hv₁⟩
    let u₂ : C := ⟨v₂, hRC hv₂⟩
    have hsub1 : ∀ u : C, u.1 = v₁ → u = u₁ := fun _ h ↦ Subtype.ext h
    have hsub2 : ∀ u : C, u.1 = v₂ → u = u₂ := fun _ h ↦ Subtype.ext h
    by_cases h1 : u₁ ∈ comp z₀ w₁ ∨ u₂ ∈ comp z₀ w₁
    · by_cases h2 : u₁ ∈ comp z₀ w₂ ∨ u₂ ∈ comp z₀ w₂
      · refine hbridge z₀ w₃ B₃ hz₀R hz₀1 hz₀2 hadj₃ hz₃ hw₃B hd₃
          fun u hu ↦ ?_
        constructor <;> intro heq
        · have hu1 : u₁ ∈ comp z₀ w₃ := hsub1 u heq ▸ hu
          rcases h1 with h | h
          · exact Finset.disjoint_left.mp hd_13 h hu1
          · rcases h2 with h' | h'
            · exact Finset.disjoint_left.mp hd_23 h' hu1
            · exact Finset.disjoint_left.mp hd_12 h h'
        · have hu2 : u₂ ∈ comp z₀ w₃ := hsub2 u heq ▸ hu
          rcases h1 with h | h
          · rcases h2 with h' | h'
            · exact Finset.disjoint_left.mp hd_12 h h'
            · exact Finset.disjoint_left.mp hd_23 h' hu2
          · exact Finset.disjoint_left.mp hd_13 h hu2
      · push Not at h2
        exact hbridge z₀ w₂ B₂ hz₀R hz₀1 hz₀2 hadj₂ hz₂ hw₂B hd₂ fun u hu ↦
          ⟨fun h ↦ h2.1 (hsub1 u h ▸ hu), fun h ↦ h2.2 (hsub2 u h ▸ hu)⟩
    · push Not at h1
      exact hbridge z₀ w₁ B₁ hz₀R hz₀1 hz₀2 hadj₁ hz₁ hw₁B hd₁ fun u hu ↦
        ⟨fun h ↦ h1.1 (hsub1 u h ▸ hu), fun h ↦ h1.2 (hsub2 u h ▸ hu)⟩

private lemma degree_induce_block_eq_of_not_isCutVertex [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {B : Set W} [Fintype B] (hB : H.IsBlock B) {x : W} (hxB : x ∈ B)
    (hnc : ¬ H.IsCutVertex x) :
    (H.induce B).degree ⟨x, hxB⟩ = H.degree x := by
  classical
  have hbij :
      ((H.induce B).neighborFinset ⟨x, hxB⟩).image (fun y ↦ y.1) = H.neighborFinset x := by
    ext y; simp only [Finset.mem_image, mem_neighborFinset]
    exact ⟨fun ⟨w, hw, hy⟩ ↦ hy ▸ hw,
      fun hy ↦ ⟨⟨y, forall_adj_mem_isBlock_of_not_isCutVertex hB hxB hnc hy⟩, hy, rfl⟩⟩
  rw [← card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Subtype.val_injective, hbij, card_neighborFinset_eq_degree]

private lemma endblock_twoRegular_odd_of_deg23 [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hgt : H.IsGallaiTree)
    (hdeg_ge : ∀ u, 2 ≤ H.degree u) (hdeg_le : ∀ u, H.degree u ≤ 3)
    (hex2 : ∃ u, H.degree u = 2) {B : Set W} [Fintype B] (hB : H.IsBlock B)
    (hnc_ex : ∃ x ∈ B, ¬ H.IsCutVertex x) :
    (H.induce B).IsRegularOfDegree 2 ∧ Odd (Fintype.card B) ∧ 3 ≤ Fintype.card B ∧
      (∀ u ∈ B, ¬ H.IsCutVertex u → H.degree u = 2) := by
  classical
  obtain ⟨hconn, hfor⟩ := isGallaiTree_iff.mp hgt
  obtain ⟨x₀, hx₀B, hx₀nc⟩ := hnc_ex
  have hx₀deg : (H.induce B).degree ⟨x₀, hx₀B⟩ = H.degree x₀ :=
    degree_induce_block_eq_of_not_isCutVertex hB hx₀B hx₀nc
  have hBreg := hfor.isRegularOfDegree_block ⟨B, hB⟩
  have hdeg2 : (H.induce B).degree ⟨x₀, hx₀B⟩ = 2 := by
    have hge := hdeg_ge x₀; have hle := hdeg_le x₀
    by_contra hne2
    have h3 : (H.induce B).degree ⟨x₀, hx₀B⟩ = 3 := by omega
    have hreg3 : (H.induce B).IsRegularOfDegree 3 := fun y ↦ by
      rw [hBreg y, ← hBreg ⟨x₀, hx₀B⟩, h3]
    have hcl_B : ∀ u ∈ B, ∀ v, H.Adj u v → v ∈ B := fun u hu v huv ↦ by
      have hsub :
          ((H.induce B).neighborFinset ⟨u, hu⟩).image (fun w ↦ w.1) ⊆ H.neighborFinset u := by
        intro z hz; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        exact (mem_neighborFinset H _ _).mpr ((mem_neighborFinset (H.induce B) _ _).mp hw)
      have hcard : (((H.induce B).neighborFinset ⟨u, hu⟩).image (fun w ↦ w.1)).card =
          (H.neighborFinset u).card := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective,
          card_neighborFinset_eq_degree, hreg3 ⟨u, hu⟩, card_neighborFinset_eq_degree]
        have h1 : (((H.induce B).neighborFinset ⟨u, hu⟩).image (fun w ↦ w.1)).card ≤
            (H.neighborFinset u).card := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective,
          card_neighborFinset_eq_degree, hreg3 ⟨u, hu⟩, card_neighborFinset_eq_degree] at h1
        have h2 := hdeg_le u; omega
      have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
      have hv : v ∈ ((H.induce B).neighborFinset ⟨u, hu⟩).image (fun w ↦ w.1) :=
        heq ▸ (mem_neighborFinset H u v).mpr huv
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
      exact w.2
    obtain ⟨u₂, hu₂⟩ := hex2
    obtain ⟨p⟩ := hconn x₀ u₂
    have hu₂B : u₂ ∈ B := by
      suffices ∀ {a b : W} (q : H.Walk a b), a ∈ B → b ∈ B from this p hx₀B
      intro a b q; induction q with
      | nil => exact id
      | cons h _ ih => intro ha; exact ih (hcl_B _ ha _ h)
    have hsub : ((H.induce B).neighborFinset ⟨u₂, hu₂B⟩).image (fun w ↦ w.1) ⊆
        H.neighborFinset u₂ := by
      intro z hz; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      exact (mem_neighborFinset H _ _).mpr ((mem_neighborFinset (H.induce B) _ _).mp hw)
    have hle' := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      card_neighborFinset_eq_degree, hreg3 ⟨u₂, hu₂B⟩,
      card_neighborFinset_eq_degree, hu₂] at hle'
    omega
  have hreg2 : (H.induce B).IsRegularOfDegree 2 := fun y ↦ by
    rw [hBreg y, ← hBreg ⟨x₀, hx₀B⟩, hdeg2]
  have hodd3 : Odd (Fintype.card B) ∧ 3 ≤ Fintype.card B := by
    rcases isGallaiForest_iff.mp hfor B hB with hcl | hodd
    · have hc := isRegularOfDegree_induce_of_isClique hcl ⟨x₀, hx₀B⟩
      have hcard : Fintype.card B = 3 := by omega
      exact ⟨hcard ▸ ⟨1, rfl⟩, by omega⟩
    · exact hodd.card_odd_and_three_le.symm
  refine ⟨hreg2, hodd3.1, hodd3.2, fun u huB hunc ↦ ?_⟩
  rw [← degree_induce_block_eq_of_not_isCutVertex hB huB hunc, hreg2 ⟨u, huB⟩]

/-- **Structural dichotomy for degree-`2`/`3` Gallai trees**: every finite Gallai tree `H` with
degrees in `{2, 3}` and at least one degree-`2` vertex is either a `2`-regular odd cycle
(`K_3` or `C_{2k+1}`) with no cut vertices, or has two completely disjoint `2`-regular odd-cycle
endblocks whose non-cut vertices all have degree `2` in `H`. -/
theorem gallaiTree_deg2_dichotomy [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hgt : H.IsGallaiTree)
    (hdeg_ge : ∀ u, 2 ≤ H.degree u) (hdeg_le : ∀ u, H.degree u ≤ 3)
    (hex2 : ∃ u, H.degree u = 2) :
    ((∀ u, ¬ H.IsCutVertex u) ∧ H.IsRegularOfDegree 2 ∧
        Odd (Fintype.card W) ∧ 3 ≤ Fintype.card W) ∨
    (∃ B₁ B₂ : Finset W, ∃ c₁ c₂ : W, Disjoint B₁ B₂ ∧
      H.IsBlock (B₁ : Set W) ∧ H.IsBlock (B₂ : Set W) ∧ c₁ ∈ B₁ ∧ c₂ ∈ B₂ ∧
      (H.induce (B₁ : Set W)).IsRegularOfDegree 2 ∧
      (H.induce (B₂ : Set W)).IsRegularOfDegree 2 ∧
      Odd B₁.card ∧ 3 ≤ B₁.card ∧
      Odd B₂.card ∧ 3 ≤ B₂.card ∧
      (∀ u ∈ B₁, u ≠ c₁ → ¬ H.IsCutVertex u ∧ H.degree u = 2) ∧
      (∀ u ∈ B₂, u ≠ c₂ → ¬ H.IsCutVertex u ∧ H.degree u = 2)) := by
  classical
  obtain ⟨hconn, _⟩ := isGallaiTree_iff.mp hgt
  by_cases hcut : ∃ v, H.IsCutVertex v
  · right
    obtain ⟨B₁, B₂, hne, hB₁, hB₂, ⟨c₁, ⟨hc₁B, _⟩, hc₁u⟩,
        ⟨c₂, ⟨hc₂B, _⟩, hc₂u⟩⟩ :=
      exists_two_endblocks_of_exists_isCutVertex hconn hcut
    have hnt : Nontrivial W := by
      obtain ⟨u, hu⟩ := hex2
      have hlt := H.degree_lt_card_verts u; rw [hu] at hlt
      exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hex_nc : ∀ (B : Set W) (c : W), H.IsBlock B →
        (∀ u ∈ B, H.IsCutVertex u → u = c) →
        ∃ x ∈ B, ¬ H.IsCutVertex x := fun B c hB hu ↦ by
      obtain ⟨a, haB, b, hbB, hab⟩ := hB.nontrivial_of_connected hconn
      by_cases hac : a = c
      · exact ⟨b, hbB, fun hc ↦ hab (hac.trans (hu b hbB hc).symm)⟩
      · exact ⟨a, haB, fun hc ↦ hac (hu a haB hc)⟩
    obtain ⟨hreg1, hodd1, hge1, hdeg1⟩ :=
      endblock_twoRegular_odd_of_deg23 hgt hdeg_ge hdeg_le hex2
        hB₁ (hex_nc B₁ c₁ hB₁ fun u hu hc ↦ hc₁u u ⟨hu, hc⟩)
    obtain ⟨hreg2, hodd2, hge2, hdeg2⟩ :=
      endblock_twoRegular_odd_of_deg23 hgt hdeg_ge hdeg_le hex2
        hB₂ (hex_nc B₂ c₂ hB₂ fun u hu hc ↦ hc₂u u ⟨hu, hc⟩)
    have hdisj : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      have hsum := degree_eq_sum_blockVertex (G := H) x
      let b₁ : {X : H.BlockVertex // x ∈ X.1} := ⟨⟨B₁, hB₁⟩, hx₁⟩
      let b₂ : {X : H.BlockVertex // x ∈ X.1} := ⟨⟨B₂, hB₂⟩, hx₂⟩
      have hbne : b₁ ≠ b₂ := fun h ↦ hne (congrArg (fun t ↦ t.1.1) h)
      have hle := Finset.sum_le_sum_of_subset
        (f := fun B : {X : H.BlockVertex // x ∈ X.1} ↦ (H.induce B.1.1).degree ⟨x, B.2⟩)
        (Finset.subset_univ ({b₁, b₂} : Finset _))
      rw [Finset.sum_pair hbne, ← hsum, hreg1 ⟨x, hx₁⟩, hreg2 ⟨x, hx₂⟩] at hle
      have h3 := hdeg_le x; omega
    let F₁ : Finset W := Finset.univ.filter (· ∈ B₁)
    let F₂ : Finset W := Finset.univ.filter (· ∈ B₂)
    have hF₁_coe : (F₁ : Set W) = B₁ := by ext x; simp [F₁]
    have hF₂_coe : (F₂ : Set W) = B₂ := by ext x; simp [F₂]
    have hF₁_card : F₁.card = Fintype.card B₁ := by
      rw [Fintype.card_subtype]
    have hF₂_card : F₂.card = Fintype.card B₂ := by
      rw [Fintype.card_subtype]
    have hF₁_reg : (H.induce (F₁ : Set W)).IsRegularOfDegree 2 := by
      intro x
      have hx : x.1 ∈ B₁ := hF₁_coe ▸ x.2
      have hbij : ((H.induce (F₁ : Set W)).neighborFinset x).image (fun y ↦ y.1) =
          ((H.induce B₁).neighborFinset ⟨x.1, hx⟩).image (fun y ↦ y.1) := by
        ext y; simp only [Finset.mem_image, mem_neighborFinset, induce_adj]
        exact ⟨fun ⟨w, hw, hy⟩ ↦ ⟨⟨w.1, hF₁_coe ▸ w.2⟩, hw, hy⟩,
          fun ⟨w, hw, hy⟩ ↦ ⟨⟨w.1, hF₁_coe.symm ▸ w.2⟩, hw, hy⟩⟩
      rw [← card_neighborFinset_eq_degree,
        ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
        Finset.card_image_of_injective _ Subtype.val_injective,
        card_neighborFinset_eq_degree, hreg1 ⟨x.1, hx⟩]
    have hF₂_reg : (H.induce (F₂ : Set W)).IsRegularOfDegree 2 := by
      intro x
      have hx : x.1 ∈ B₂ := hF₂_coe ▸ x.2
      have hbij : ((H.induce (F₂ : Set W)).neighborFinset x).image (fun y ↦ y.1) =
          ((H.induce B₂).neighborFinset ⟨x.1, hx⟩).image (fun y ↦ y.1) := by
        ext y; simp only [Finset.mem_image, mem_neighborFinset, induce_adj]
        exact ⟨fun ⟨w, hw, hy⟩ ↦ ⟨⟨w.1, hF₂_coe ▸ w.2⟩, hw, hy⟩,
          fun ⟨w, hw, hy⟩ ↦ ⟨⟨w.1, hF₂_coe.symm ▸ w.2⟩, hw, hy⟩⟩
      rw [← card_neighborFinset_eq_degree,
        ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
        Finset.card_image_of_injective _ Subtype.val_injective,
        card_neighborFinset_eq_degree, hreg2 ⟨x.1, hx⟩]
    refine ⟨F₁, F₂, c₁, c₂,
      Finset.disjoint_left.mpr (fun x h1 h2 ↦
        Set.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2),
      hF₁_coe.symm ▸ hB₁, hF₂_coe.symm ▸ hB₂,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁B⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₂B⟩,
      hF₁_reg, hF₂_reg,
      hF₁_card.symm ▸ hodd1, hF₁_card.symm ▸ hge1,
      hF₂_card.symm ▸ hodd2, hF₂_card.symm ▸ hge2,
      fun u hu huc ↦ ?_, fun u hu huc ↦ ?_⟩
    · have huB : u ∈ B₁ := (Finset.mem_filter.mp hu).2
      have hnc : ¬ H.IsCutVertex u := fun hc ↦ huc (hc₁u u ⟨huB, hc⟩)
      exact ⟨hnc, hdeg1 u huB hnc⟩
    · have huB : u ∈ B₂ := (Finset.mem_filter.mp hu).2
      have hnc : ¬ H.IsCutVertex u := fun hc ↦ huc (hc₂u u ⟨huB, hc⟩)
      exact ⟨hnc, hdeg2 u huB hnc⟩
  · left; push Not at hcut
    have hB : H.IsBlock Set.univ := isBlock_univ_of_forall_not_isCutVertex hconn hcut
    have ⟨u₀, _⟩ := hex2
    obtain ⟨_, hodd, hge3, hdeg2⟩ := endblock_twoRegular_odd_of_deg23 hgt hdeg_ge hdeg_le hex2
      hB ⟨u₀, Set.mem_univ _, hcut u₀⟩
    have hcard : Fintype.card (Set.univ : Set W) = Fintype.card W := by simp
    exact ⟨hcut, fun u ↦ hdeg2 u (Set.mem_univ _) (hcut u), hcard ▸ hodd, hcard ▸ hge3⟩

/-- Every finite degree-`2`/`3` Gallai tree with at least one degree-`2` vertex has at least
`3` vertices of degree `2`. -/
theorem three_le_card_deg2_of_isGallaiTree [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hgt : H.IsGallaiTree)
    (hdeg_ge : ∀ u, 2 ≤ H.degree u) (hdeg_le : ∀ u, H.degree u ≤ 3)
    (hex2 : ∃ u, H.degree u = 2) :
    3 ≤ (Finset.univ.filter fun u ↦ H.degree u = 2).card := by
  classical
  rcases gallaiTree_deg2_dichotomy hgt hdeg_ge hdeg_le hex2 with
    ⟨_, hreg2, _, hge3⟩ |
    ⟨B₁, B₂, c₁, c₂, hdisj, _, _, hc₁, hc₂, _, _, _, hge1, _, hge2, hd1, hd2⟩
  · have heq : (Finset.univ.filter fun u ↦ H.degree u = 2) = Finset.univ :=
      Finset.filter_true_of_mem fun u _ ↦ hreg2 u
    rw [heq, Finset.card_univ]; exact hge3
  · let Q₁ : Finset W := B₁.erase c₁
    let Q₂ : Finset W := B₂.erase c₂
    have hQ1 : Q₁ ⊆ Finset.univ.filter fun u ↦ H.degree u = 2 := fun u hu ↦ by
      have hm := Finset.mem_erase.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hd1 u hm.2 hm.1).2⟩
    have hQ2 : Q₂ ⊆ Finset.univ.filter fun u ↦ H.degree u = 2 := fun u hu ↦ by
      have hm := Finset.mem_erase.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hd2 u hm.2 hm.1).2⟩
    have hdQ : Disjoint Q₁ Q₂ := Finset.disjoint_left.mpr fun u h1 h2 ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
    have hc1 : 2 ≤ Q₁.card := by rw [Finset.card_erase_of_mem hc₁]; omega
    have hc2 : 2 ≤ Q₂.card := by rw [Finset.card_erase_of_mem hc₂]; omega
    have hle := Finset.card_le_card (Finset.union_subset hQ1 hQ2)
    rw [Finset.card_union_of_disjoint hdQ] at hle; omega

/-- If a finite triangle-free degree-`2`/`3` Gallai tree has at least one degree-`2` vertex, then
the number `q` of degree-`2` vertices satisfies either `(Odd q ∧ 5 ≤ q)` or `8 ≤ q`. -/
theorem gallaiTree_deg2_triangleFree_ge [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hgt : H.IsGallaiTree)
    (hdeg_ge : ∀ u, 2 ≤ H.degree u) (hdeg_le : ∀ u, H.degree u ≤ 3)
    (hex2 : ∃ u, H.degree u = 2)
    (htf : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj a c) :
    (Odd (Finset.univ.filter fun u ↦ H.degree u = 2).card ∧
      5 ≤ (Finset.univ.filter fun u ↦ H.degree u = 2).card) ∨
    8 ≤ (Finset.univ.filter fun u ↦ H.degree u = 2).card := by
  classical
  have hne3 : ∀ (B : Finset W), (H.induce (B : Set W)).IsRegularOfDegree 2 → B.card ≠ 3 := by
    intro B hreg2 hc3
    have hcardB : Fintype.card (B : Set W) = 3 := by simpa using hc3
    obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp (by rw [Finset.card_univ, hcardB]; omega :
      1 < (Finset.univ : Finset (B : Set W)).card)
    have hpos : 0 < ((Finset.univ.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardB]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1.symm
    have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
    have hall_adj : ∀ x y : (B : Set W), x ≠ y → (H.induce (B : Set W)).Adj x y :=
      fun x y hxy ↦ by
        have hsub : (H.induce (B : Set W)).neighborFinset x ⊆ Finset.univ.erase x := fun w hw ↦
          Finset.mem_erase.mpr ⟨((mem_neighborFinset (H.induce (B : Set W)) _ _).mp hw).ne',
            Finset.mem_univ _⟩
        have hcard :
            ((H.induce (B : Set W)).neighborFinset x).card = (Finset.univ.erase x).card := by
          rw [card_neighborFinset_eq_degree, hreg2 x, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, hcardB]
        have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
        exact (mem_neighborFinset (H.induce (B : Set W)) _ _).mp
          (heq.symm ▸ Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩)
    exact htf a.1 b.1 c.1 (hall_adj a b hab) (hall_adj b c hbc) (hall_adj a c hac)
  rcases gallaiTree_deg2_dichotomy hgt hdeg_ge hdeg_le hex2 with
    ⟨_, hreg2, hodd, hge3⟩ |
    ⟨B₁, B₂, c₁, c₂, hdisj, _, _, hc₁, hc₂,
      hreg1, hreg2, hodd1, hge1, hodd2, hge2, hd1, hd2⟩
  · left
    have hne3' : Fintype.card W ≠ 3 := by
      intro h3
      have hBreg : (H.induce ((Finset.univ : Finset W) : Set W)).IsRegularOfDegree 2 := fun x ↦ by
        have hbij : ((H.induce ((Finset.univ : Finset W) : Set W)).neighborFinset x).image
            (fun y ↦ y.1) = H.neighborFinset x.1 := by
          ext y; simp only [Finset.mem_image, mem_neighborFinset]
          exact ⟨fun ⟨w, hw, hy⟩ ↦ hy ▸ hw,
            fun hy ↦ ⟨⟨y, Finset.mem_univ _⟩, hy, rfl⟩⟩
        rw [← card_neighborFinset_eq_degree,
          ← Finset.card_image_of_injective _ Subtype.val_injective, hbij,
          card_neighborFinset_eq_degree, hreg2 x.1]
      exact hne3 Finset.univ hBreg (by simpa using h3)
    have heq : (Finset.univ.filter fun u ↦ H.degree u = 2) = Finset.univ :=
      Finset.filter_true_of_mem fun u _ ↦ hreg2 u
    rw [heq, Finset.card_univ]
    obtain ⟨k, hk⟩ := hodd
    exact ⟨⟨k, hk⟩, by omega⟩
  · right
    have h1_ne3 := hne3 B₁ hreg1; have h2_ne3 := hne3 B₂ hreg2
    obtain ⟨k₁, hk₁⟩ := hodd1; obtain ⟨k₂, hk₂⟩ := hodd2
    let Q₁ : Finset W := B₁.erase c₁
    let Q₂ : Finset W := B₂.erase c₂
    have hQ1 : Q₁ ⊆ Finset.univ.filter fun u ↦ H.degree u = 2 := fun u hu ↦ by
      have hm := Finset.mem_erase.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hd1 u hm.2 hm.1).2⟩
    have hQ2 : Q₂ ⊆ Finset.univ.filter fun u ↦ H.degree u = 2 := fun u hu ↦ by
      have hm := Finset.mem_erase.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hd2 u hm.2 hm.1).2⟩
    have hdQ : Disjoint Q₁ Q₂ := Finset.disjoint_left.mpr fun u h1 h2 ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
    have hc1 : 4 ≤ Q₁.card := by rw [Finset.card_erase_of_mem hc₁]; omega
    have hc2 : 4 ≤ Q₂.card := by rw [Finset.card_erase_of_mem hc₂]; omega
    have hle := Finset.card_le_card (Finset.union_subset hQ1 hQ2)
    rw [Finset.card_union_of_disjoint hdQ] at hle; omega

/-! ### 3. Triangle-Free Side Swappability -/

/-- Gluing list colorings on each connected component of a graph gives a global list coloring. -/
theorem hasListColoring_of_forall_component {H : SimpleGraph W}
    {L : W → Finset ℕ}
    (hcomp : ∀ v : W,
      (H.induce {u : W | H.Reachable v u}).HasListColoring (fun x ↦ L x.1)) :
    H.HasListColoring L := by
  classical
  let rep : H.ConnectedComponent → W := fun K ↦ K.nonempty_supp.some
  have hrep_mk : ∀ K : H.ConnectedComponent, H.connectedComponentMk (rep K) = K :=
    fun K ↦ K.nonempty_supp.some_mem
  have hmem_rep : ∀ u : W, H.Reachable (rep (H.connectedComponentMk u)) u := fun u ↦
    ConnectedComponent.exact (hrep_mk (H.connectedComponentMk u))
  let col : ∀ v : W, (H.induce {u : W | H.Reachable v u}).Coloring ℕ :=
    fun v ↦ (hcomp v).choose
  have hcol_L : ∀ (v : W) (x : {u : W | H.Reachable v u}), col v x ∈ L x.1 :=
    fun v ↦ (hcomp v).choose_spec
  refine ⟨Coloring.mk
    (fun u ↦ col (rep (H.connectedComponentMk u)) ⟨u, hmem_rep u⟩) ?_, ?_⟩
  · intro u v huv
    have hmk : H.connectedComponentMk u = H.connectedComponentMk v :=
      ConnectedComponent.sound (Adj.reachable huv)
    have hval := (col (rep (H.connectedComponentMk u))).valid
      (show (H.induce {w : W | H.Reachable (rep (H.connectedComponentMk u)) w}).Adj
        ⟨u, hmem_rep u⟩ ⟨v, (hmem_rep u).trans (Adj.reachable huv)⟩ from huv)
    have hcol_eq : ∀ {K₁ K₂ : H.ConnectedComponent} (_ : K₁ = K₂) (x : W)
        (h₁ : H.Reachable (rep K₁) x) (h₂ : H.Reachable (rep K₂) x),
        col (rep K₁) ⟨x, h₁⟩ = col (rep K₂) ⟨x, h₂⟩ := by
      rintro K _ rfl x _ _; rfl
    have hcol_v := hcol_eq hmk v ((hmem_rep u).trans (Adj.reachable huv)) (hmem_rep v)
    exact hcol_v ▸ hval
  · intro u; exact hcol_L _ _

/-- **Triangle-free side Kempe swappability**: in a finite connected bridgeless `3`-regular graph,
if `x` has three pairwise non-adjacent neighbors `y₁, y₂, y₃` such that deleting any pair
`{y_i, y_j}` leaves `G` connected and every Gallai-tree component of `G - {x, y₁, y₂, y₃}` is
triangle-free, then `G` is `{0, 1, 2}`-list swappable. -/
theorem isListSwappable_const_three_of_triangleFree_star [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 3)
    (hbr : ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Reachable u v)
    {x y₁ y₂ y₃ : V}
    (hxy₁ : G.Adj x y₁) (hxy₂ : G.Adj x y₂) (hxy₃ : G.Adj x y₃)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃)
    (hn12 : ¬ G.Adj y₁ y₂) (hn13 : ¬ G.Adj y₁ y₃) (hn23 : ¬ G.Adj y₂ y₃)
    (hc12 : (G.induce ({y₁, y₂}ᶜ : Set V)).Connected)
    (hc13 : (G.induce ({y₁, y₃}ᶜ : Set V)).Connected)
    (hc23 : (G.induce ({y₂, y₃}ᶜ : Set V)).Connected)
    (htf : ∀ C : Set V, (G.induce C).Connected → C ⊆ ({x, y₁, y₂, y₃}ᶜ : Set V) →
      (∀ u ∈ C, ∀ v, G.Adj u v → v ∈ C ∨ v ∈ ({x, y₁, y₂, y₃} : Set V)) →
      (G.induce C).IsGallaiTree →
      ∀ a b c : V, a ∈ C → b ∈ C → c ∈ C → G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    G.IsListSwappable (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := by
  classical
  have hNx : G.neighborFinset x = {y₁, y₂, y₃} := by
    have hsub : ({y₁, y₂, y₃} : Finset V) ⊆ G.neighborFinset x := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact (mem_neighborFinset G _ _).mpr (by assumption)
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [card_neighborFinset_eq_degree, hreg x,
      Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  let Xset : Set V := {x, y₁, y₂, y₃}
  let H := G.induce (Xsetᶜ : Set V)
  let L' : (Xsetᶜ : Set V) → Finset ℕ := fun u ↦
    if G.Adj u.1 y₁ ∨ G.Adj u.1 y₂ ∨ G.Adj u.1 y₃ then {1, 2} else {0, 1, 2}
  have hH_col : H.HasListColoring L' := by
    refine hasListColoring_of_forall_component fun v₀ ↦ ?_
    let K : Set (Xsetᶜ : Set V) := {u | H.Reachable v₀ u}
    let C : Set V := Subtype.val '' K
    let HC := H.induce K
    let LC : K → Finset ℕ := fun u ↦ L' u.1
    have hHC_conn : HC.Connected := by
      have : Nonempty K := ⟨⟨v₀, Reachable.refl _⟩⟩
      exact Connected.mk fun a b ↦ by
        have hto : ∀ u : K, HC.Reachable ⟨v₀, Reachable.refl _⟩ u := fun u ↦ by
          obtain ⟨p⟩ := u.2
          exact ⟨p.induce K fun t ht ↦ ⟨p.takeUntil t ht⟩⟩
        exact (hto a).symm.trans (hto b)
    have hC_sub : C ⊆ Xsetᶜ := fun z ⟨u, _, hu⟩ ↦ hu ▸ u.2
    have hC_closed : ∀ u ∈ C, ∀ w, G.Adj u w → w ∈ C ∨ w ∈ Xset := by
      rintro u ⟨u', hu', rfl⟩ w huw
      by_cases hwX : w ∈ Xset
      · exact Or.inr hwX
      · exact Or.inl ⟨⟨w, hwX⟩,
          hu'.trans (Adj.reachable (show H.Adj u' ⟨w, hwX⟩ from huw)), rfl⟩
    have hC_iso : G.induce C ≃g HC :=
      { toFun := fun z ↦ ⟨⟨z.1, hC_sub z.2⟩, by
          obtain ⟨u, hu, huEq⟩ := z.2
          have : (⟨z.1, hC_sub z.2⟩ : (Xsetᶜ : Set V)) = u := Subtype.ext huEq.symm
          exact this ▸ hu⟩
        invFun := fun u ↦ ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hdeg_split : ∀ u : K,
        HC.degree u +
          ((G.neighborFinset u.1.1).filter (· ∈ ({y₁, y₂, y₃} : Finset V))).card = 3 := by
      intro u
      have hnx : x ∉ G.neighborFinset u.1.1 := fun hm ↦ by
        have hu1 := (mem_neighborFinset G x u.1.1).mpr ((mem_neighborFinset G u.1.1 x).mp hm).symm
        rw [hNx] at hu1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
        exact u.1.2 (by rcases hu1 with h | h | h <;> simp [Xset, h])
      let inC : Finset V := (HC.neighborFinset u).image (fun w ↦ w.1.1)
      let inY : Finset V := (G.neighborFinset u.1.1).filter (· ∈ ({y₁, y₂, y₃} : Finset V))
      have hunion : inC ∪ inY = G.neighborFinset u.1.1 := by
        ext w; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          mem_neighborFinset, inC, inY]
        constructor
        · rintro (⟨z, hz, rfl⟩ | ⟨hw, _⟩)
          · exact hz
          · exact hw
        · intro hw
          rcases hC_closed u.1.1 ⟨u.1, u.2, rfl⟩ w hw with ⟨w', hw', rfl⟩ | hwX
          · exact Or.inl ⟨⟨w', hw'⟩, hw, rfl⟩
          · right; refine ⟨hw, ?_⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Xset] at hwX
            rcases hwX with rfl | rfl | rfl | rfl
            · exact (hnx ((mem_neighborFinset G _ _).mpr hw)).elim
            · simp
            · simp
            · simp
      have hdisj : Disjoint inC inY := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp h1
        have hY := (Finset.mem_filter.mp h2).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hY
        exact z.1.2 (by rcases hY with h | h | h <;> simp [Xset, h])
      have hcard_inC : inC.card = HC.degree u := by
        rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (Subtype.ext h)),
          card_neighborFinset_eq_degree]
      rw [← hcard_inC, ← Finset.card_union_of_disjoint hdisj, hunion,
        card_neighborFinset_eq_degree, hreg u.1.1]
    have hsup : HC.IsSupervalent LC := isSupervalent_iff.mpr fun u ↦ by
      have hsp := hdeg_split u
      dsimp only [LC, L']
      by_cases hadj : G.Adj u.1.1 y₁ ∨ G.Adj u.1.1 y₂ ∨ G.Adj u.1.1 y₃
      · simp only [hadj, ↓reduceIte]
        have hpos :
            1 ≤ ((G.neighborFinset u.1.1).filter (· ∈ ({y₁, y₂, y₃} : Finset V))).card := by
          refine Finset.card_pos.mpr ?_
          rcases hadj with h | h | h
          · exact ⟨y₁, Finset.mem_filter.mpr ⟨(mem_neighborFinset G _ _).mpr h, by simp⟩⟩
          · exact ⟨y₂, Finset.mem_filter.mpr ⟨(mem_neighborFinset G _ _).mpr h, by simp⟩⟩
          · exact ⟨y₃, Finset.mem_filter.mpr ⟨(mem_neighborFinset G _ _).mpr h, by simp⟩⟩
        have hc2 : ({1, 2} : Finset ℕ).card = 2 := by decide
        omega
      · simp only [hadj, ↓reduceIte]
        have hc3 : ({0, 1, 2} : Finset ℕ).card = 3 := by decide
        omega
    by_contra hncol
    obtain ⟨hcard_eq, hHC_gt, _⟩ :=
      (not_hasListColoring_iff_of_isSupervalent hHC_conn hsup).mp hncol
    have hdeg_ge : ∀ u : K, 2 ≤ HC.degree u := fun u ↦ by
      rw [← hcard_eq u]; dsimp only [LC, L']
      split_ifs <;> decide
    have hdeg_le : ∀ u : K, HC.degree u ≤ 3 := fun u ↦ by
      have := hdeg_split u; omega
    have hdeg2_iff : ∀ u : K,
        HC.degree u = 2 ↔
          ((G.neighborFinset u.1.1).filter (· ∈ ({y₁, y₂, y₃} : Finset V))).card = 1 :=
      fun u ↦ by have := hdeg_split u; omega
    let CF : Finset V := (Finset.univ : Finset K).image (fun u ↦ u.1.1)
    have hCF_ne : CF.Nonempty :=
      ⟨v₀.1, Finset.mem_image.mpr ⟨⟨v₀, Reachable.refl _⟩, Finset.mem_univ _, rfl⟩⟩
    have hx_notCF : x ∉ CF := fun hm ↦ by
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hm
      exact u.1.2 (hu ▸ Set.mem_insert x _)
    have hCF_cut :
        (cutEdges G CF).card = (Finset.univ.filter fun u : K ↦ HC.degree u = 2).card := by
      have hcard_eq_sum : (cutEdges G CF).card =
          ∑ u : K,
            ((G.neighborFinset u.1.1).filter (· ∈ ({y₁, y₂, y₃} : Finset V))).card := by
        have hbi : cutEdges G CF = (Finset.univ : Finset K).biUnion fun u ↦
            ((G.neighborFinset u.1.1).filter (· ∈ ({y₁, y₂, y₃} : Finset V))).image
              (fun y ↦ (u.1.1, y)) := by
          ext ⟨a, b⟩
          simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
            Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, mem_neighborFinset,
            Prod.mk.injEq]
          constructor
          · rintro ⟨⟨haCF, hbCF⟩, hab⟩
            obtain ⟨ua, _, rfl⟩ := Finset.mem_image.mp haCF
            refine ⟨ua, b, ⟨hab, ?_⟩, rfl, rfl⟩
            rcases hC_closed ua.1.1 ⟨ua.1, ua.2, rfl⟩ b hab with ⟨w', hw', rfl⟩ | hbX
            · exact (hbCF (Finset.mem_image.mpr ⟨⟨w', hw'⟩, Finset.mem_univ _, rfl⟩)).elim
            · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Xset] at hbX
              rcases hbX with h | h | h | h
              · have hu1 := (mem_neighborFinset G x ua.1.1).mpr (h ▸ hab).symm
                rw [hNx] at hu1
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
                exact (ua.1.2 (by rcases hu1 with h' | h' | h' <;> simp [Xset, h'])).elim
              · simp [h]
              · simp [h]
              · simp [h]
          · rintro ⟨ua, y, ⟨hay, hyY⟩, rfl, rfl⟩
            refine ⟨⟨Finset.mem_image.mpr ⟨ua, Finset.mem_univ _, rfl⟩, ?_⟩, hay⟩
            intro hm; obtain ⟨ub, _, hub⟩ := Finset.mem_image.mp hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hyY
            exact ub.1.2 (by rw [hub]; rcases hyY with h | h | h <;> simp [Xset, h])
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun u _ ↦ Finset.card_image_of_injective _
            (fun _ _ h ↦ (Prod.mk.inj h).2)
        · intro u₁ _ u₂ _ hne
          refine Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ ?_
          obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
          exact hne (Subtype.ext (Subtype.ext ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)))
      rw [hcard_eq_sum]
      calc ∑ u : K,
            ((G.neighborFinset u.1.1).filter (· ∈ ({y₁, y₂, y₃} : Finset V))).card
          = ∑ u : K, if HC.degree u = 2 then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            have hsp := hdeg_split u; have hge := hdeg_ge u; have hle := hdeg_le u
            split_ifs with h2 <;> omega
        _ = (Finset.univ.filter fun u : K ↦ HC.degree u = 2).card := by simp
    have hq_ge2 : 2 ≤ (Finset.univ.filter fun u : K ↦ HC.degree u = 2).card := by
      rw [← hCF_cut]
      exact two_le_card_cutEdges_of_bridgeless hconn hbr hCF_ne
        ⟨x, Finset.mem_compl.mpr hx_notCF⟩
    have hex2 : ∃ u : K, HC.degree u = 2 := by
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega :
        0 < (Finset.univ.filter fun u : K ↦ HC.degree u = 2).card)
      exact ⟨u, (Finset.mem_filter.mp hu).2⟩
    have hC_gt : (G.induce C).IsGallaiTree := (hC_iso.isGallaiTree_iff).mpr hHC_gt
    have hC_conn : (G.induce C).Connected := (isGallaiTree_iff.mp hC_gt).1
    have hHC_tf : ∀ a b c : K, HC.Adj a b → HC.Adj b c → ¬ HC.Adj a c :=
      fun a b c hab hbc hac ↦
        htf C hC_conn hC_sub hC_closed hC_gt a.1.1 b.1.1 c.1.1
          ⟨a.1, a.2, rfl⟩ ⟨b.1, b.2, rfl⟩ ⟨c.1, c.2, rfl⟩ hab hbc hac
    have hq_ge := gallaiTree_deg2_triangleFree_ge hHC_gt hdeg_ge hdeg_le hex2 hHC_tf
    -- Count total edges leaving {x, y₁, y₂, y₃} into {x, y₁, y₂, y₃}ᶜ: exactly 6!
    let Xfin : Finset V := {x, y₁, y₂, y₃}
    have hcut_X : (cutEdges G Xfin).card = 6 := by
      have hbi : cutEdges G Xfin =
          (((G.neighborFinset y₁).erase x).image (fun z ↦ (y₁, z))) ∪
          ((((G.neighborFinset y₂).erase x).image (fun z ↦ (y₂, z))) ∪
           (((G.neighborFinset y₃).erase x).image (fun z ↦ (y₃, z)))) := by
        ext ⟨a, b⟩
        simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
          Finset.mem_union, Finset.mem_image, Finset.mem_erase, mem_neighborFinset,
          Prod.mk.injEq, Xfin, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨haX, hbX⟩, hab⟩
          push Not at hbX
          rcases haX with h | h | h | h
          · have hb := (mem_neighborFinset G x b).mpr (h ▸ hab); rw [hNx] at hb
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb; tauto
          · exact Or.inl ⟨b, ⟨hbX.1, h ▸ hab⟩, h.symm, rfl⟩
          · exact Or.inr (Or.inl ⟨b, ⟨hbX.1, h ▸ hab⟩, h.symm, rfl⟩)
          · exact Or.inr (Or.inr ⟨b, ⟨hbX.1, h ▸ hab⟩, h.symm, rfl⟩)
        · rintro (⟨z, ⟨hzx, hyz⟩, rfl, rfl⟩ | ⟨z, ⟨hzx, hyz⟩, rfl, rfl⟩ |
                  ⟨z, ⟨hzx, hyz⟩, rfl, rfl⟩)
          · refine ⟨⟨Or.inr (Or.inl rfl), ?_⟩, hyz⟩
            rintro (rfl | rfl | rfl | rfl)
            exacts [hzx rfl, hyz.ne rfl, hn12 hyz, hn13 hyz]
          · refine ⟨⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩, hyz⟩
            rintro (rfl | rfl | rfl | rfl)
            exacts [hzx rfl, hn12 hyz.symm, hyz.ne rfl, hn23 hyz]
          · refine ⟨⟨Or.inr (Or.inr (Or.inr rfl)), ?_⟩, hyz⟩
            rintro (rfl | rfl | rfl | rfl)
            exacts [hzx rfl, hn13 hyz.symm, hn23 hyz.symm, hyz.ne rfl]
      have hd1 : Disjoint (((G.neighborFinset y₁).erase x).image (fun z ↦ (y₁, z)))
          ((((G.neighborFinset y₂).erase x).image (fun z ↦ (y₂, z))) ∪
           (((G.neighborFinset y₃).erase x).image (fun z ↦ (y₃, z)))) :=
        Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
          obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
          rcases Finset.mem_union.mp h2 with h2 | h2
          · obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
            exact h12 ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
          · obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
            exact h13 ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
      have hd2 : Disjoint (((G.neighborFinset y₂).erase x).image (fun z ↦ (y₂, z)))
          (((G.neighborFinset y₃).erase x).image (fun z ↦ (y₃, z))) :=
        Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
          obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
          exact h23 ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
      rw [hbi, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hxy₁.symm),
        Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hxy₂.symm),
        Finset.card_erase_of_mem ((mem_neighborFinset G _ _).mpr hxy₃.symm),
        card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree, hreg y₁, hreg y₂, hreg y₃]
    -- Every edge in cutEdges G CF reversed lies in cutEdges G Xfin
    have hCF_in_X : (cutEdges G CF).image (fun p ↦ (p.2, p.1)) ⊆ cutEdges G Xfin := by
      intro ⟨a, b⟩ hab
      obtain ⟨⟨b', a'⟩, hmem, hEq⟩ := Finset.mem_image.mp hab
      cases (Prod.mk.inj hEq).1; cases (Prod.mk.inj hEq).2
      simp only [cutEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hmem ⊢
      obtain ⟨⟨hbCF, haCF⟩, hba⟩ := hmem
      obtain ⟨ub, _, rfl⟩ := Finset.mem_image.mp hbCF
      have haX : a' ∈ Xfin := by
        rcases hC_closed ub.1.1 ⟨ub.1, ub.2, rfl⟩ a' hba with ⟨w', hw', rfl⟩ | haX
        · exact (haCF (Finset.mem_image.mpr ⟨⟨w', hw'⟩, Finset.mem_univ _, rfl⟩)).elim
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Xset] at haX
          simp [Xfin, haX]
      have hbX : ub.1.1 ∉ Xfin := fun h ↦ by
        simp only [Xfin, Finset.mem_insert, Finset.mem_singleton] at h
        exact ub.1.2 (by rcases h with h | h | h | h <;> simp [Xset, h])
      exact ⟨⟨haX, hbX⟩, hba.symm⟩
    have hq_le6 : (Finset.univ.filter fun u : K ↦ HC.degree u = 2).card ≤ 6 := by
      rw [← hCF_cut, ← Finset.card_image_of_injective (cutEdges G CF)
        (fun a b h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1), ← hcut_X]
      exact Finset.card_le_card hCF_in_X
    have hq_eq5 : (Finset.univ.filter fun u : K ↦ HC.degree u = 2).card = 5 := by
      rcases hq_ge with ⟨⟨k, hk⟩, h5⟩ | h8 <;> omega
    -- A = CF ∪ Xfin has exactly 6 - 5 = 1 crossing edge to Aᶜ, contradicting bridgelessness!
    have hcut_A : cutEdges G (CF ∪ Xfin) =
        cutEdges G Xfin \ (cutEdges G CF).image (fun p ↦ (p.2, p.1)) := by
      ext ⟨a, b⟩
      simp only [cutEdges, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
        Finset.mem_compl, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨haU, hbU⟩, hab⟩
        push Not at hbU
        have haX : a ∈ Xfin := by
          rcases haU with haCF | haX
          · obtain ⟨ua, _, rfl⟩ := Finset.mem_image.mp haCF
            rcases hC_closed ua.1.1 ⟨ua.1, ua.2, rfl⟩ b hab with ⟨w', hw', rfl⟩ | hbX
            · exact (hbU.1 (Finset.mem_image.mpr ⟨⟨w', hw'⟩, Finset.mem_univ _, rfl⟩)).elim
            · exfalso; apply hbU.2
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Xset] at hbX
              simp [Xfin, hbX]
          · exact haX
        refine ⟨⟨⟨haX, hbU.2⟩, hab⟩, ?_⟩
        rintro ⟨⟨b', a'⟩, ⟨⟨hb'CF, _⟩, _⟩, rfl, rfl⟩
        exact hbU.1 hb'CF
      · rintro ⟨⟨⟨haX, hbX⟩, hab⟩, hnot⟩
        have hbCF : b ∉ CF := fun hbCF ↦ hnot ⟨(b, a), ⟨⟨hbCF, fun haCF ↦ by
          obtain ⟨ua, _, rfl⟩ := Finset.mem_image.mp haCF
          simp only [Xfin, Finset.mem_insert, Finset.mem_singleton] at haX
          exact ua.1.2 (by
            rcases haX with h | h | h | h <;> simp [Xset, h])⟩, hab.symm⟩, rfl, rfl⟩
        exact ⟨⟨Or.inr haX, fun h ↦ h.elim hbCF hbX⟩, hab⟩
    have hcard_cutA : (cutEdges G (CF ∪ Xfin)).card = 1 := by
      rw [hcut_A, Finset.card_sdiff_of_subset hCF_in_X, hcut_X,
        Finset.card_image_of_injective _
          (fun a b h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1),
        hCF_cut, hq_eq5]
    obtain ⟨⟨a₀, b₀⟩, hab₀⟩ :=
      Finset.card_pos.mp (by omega : 0 < (cutEdges G (CF ∪ Xfin)).card)
    have hb₀_compl : b₀ ∈ (CF ∪ Xfin)ᶜ :=
      (Finset.mem_product.mp (Finset.mem_filter.mp hab₀).1).2
    have hge2 : 2 ≤ (cutEdges G (CF ∪ Xfin)).card :=
      two_le_card_cutEdges_of_bridgeless hconn hbr
        ⟨x, Finset.mem_union_right _ (by simp [Xfin])⟩ ⟨b₀, hb₀_compl⟩
    omega
  -- Construct canonical coloring c* with c*(y₁) = c*(y₂) = c*(y₃) = 0, c*(x) = 1
  obtain ⟨cH, hcH⟩ := hH_col
  let cStar : G.Coloring ℕ := Coloring.mk
    (fun v ↦ if hv : v ∈ Xset then (if v = x then 1 else 0) else cH ⟨v, hv⟩)
    (fun {u v} huv ↦ by
      by_cases hu : u ∈ Xset <;> by_cases hv : v ∈ Xset
      · simp only [hu, hv, ↓reduceDIte]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Xset] at hu hv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        all_goals
          first
          | exact (huv.ne rfl).elim
          | exact (hn12 huv).elim
          | exact (hn12 huv.symm).elim
          | exact (hn13 huv).elim
          | exact (hn13 huv.symm).elim
          | exact (hn23 huv).elim
          | exact (hn23 huv.symm).elim
          | simp [hxy₁.ne', hxy₂.ne', hxy₃.ne']
      · simp only [hu, hv, ↓reduceDIte]
        have hu_ne_x : u ≠ x := fun hux ↦ by
          have hm := (mem_neighborFinset G x v).mpr (hux ▸ huv); rw [hNx] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hv (by rcases hm with h | h | h <;> simp [Xset, h])
        simp only [hu_ne_x, ↓reduceIte]
        have hv_adj : G.Adj v y₁ ∨ G.Adj v y₂ ∨ G.Adj v y₃ := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Xset] at hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact (hu_ne_x rfl).elim
          · exact Or.inl huv.symm
          · exact Or.inr (Or.inl huv.symm)
          · exact Or.inr (Or.inr huv.symm)
        have hm := hcH ⟨v, hv⟩; dsimp only [L'] at hm; simp only [hv_adj, ↓reduceIte] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        omega
      · simp only [hu, hv, ↓reduceDIte]
        have hv_ne_x : v ≠ x := fun hvx ↦ by
          have hm := (mem_neighborFinset G x u).mpr (hvx ▸ huv).symm; rw [hNx] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hu (by rcases hm with h | h | h <;> simp [Xset, h])
        simp only [hv_ne_x, ↓reduceIte]
        have hu_adj : G.Adj u y₁ ∨ G.Adj u y₂ ∨ G.Adj u y₃ := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Xset] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact (hv_ne_x rfl).elim
          · exact Or.inl huv
          · exact Or.inr (Or.inl huv)
          · exact Or.inr (Or.inr huv)
        have hm := hcH ⟨u, hu⟩; dsimp only [L'] at hm; simp only [hu_adj, ↓reduceIte] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        omega
      · simp only [hu, hv, ↓reduceDIte]
        exact cH.valid (show H.Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv))
  have hcStarL : cStar.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) := fun v ↦ by
    change (if hv : v ∈ Xset then if v = x then 1 else 0 else cH ⟨v, hv⟩) ∈
      ({0, 1, 2} : Finset ℕ)
    by_cases hv : v ∈ Xset
    · simp only [hv, ↓reduceDIte]; split_ifs <;> decide
    · simp only [hv, ↓reduceDIte]
      have hm := hcH ⟨v, hv⟩; dsimp only [L'] at hm
      split_ifs at hm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; omega
      · exact hm
  have hcStar_y1 : cStar y₁ = 0 := by
    change (if hv : y₁ ∈ Xset then if y₁ = x then 1 else 0 else cH ⟨y₁, hv⟩) = 0
    have hy1X : y₁ ∈ Xset := by simp [Xset]
    simp only [hy1X, ↓reduceDIte, hxy₁.ne', ↓reduceIte]
  have hcStar_y2 : cStar y₂ = 0 := by
    change (if hv : y₂ ∈ Xset then if y₂ = x then 1 else 0 else cH ⟨y₂, hv⟩) = 0
    have hy2X : y₂ ∈ Xset := by simp [Xset]
    simp only [hy2X, ↓reduceDIte, hxy₂.ne', ↓reduceIte]
  have hcStar_y3 : cStar y₃ = 0 := by
    change (if hv : y₃ ∈ Xset then if y₃ = x then 1 else 0 else cH ⟨y₃, hv⟩) = 0
    have hy3X : y₃ ∈ Xset := by simp [Xset]
    simp only [hy3X, ↓reduceDIte, hxy₃.ne', ↓reduceIte]
  -- Every coloring c is Kempe-equivalent to cStar!
  have hall_eq : ∀ c : G.Coloring ℕ, c.RespectsList (fun _ ↦ ({0, 1, 2} : Finset ℕ)) →
      G.ListKempeEquiv (fun _ ↦ ({0, 1, 2} : Finset ℕ)) c cStar := fun c hc ↦ by
    have hcx := hc x; have hcy1 := hc y₁; have hcy2 := hc y₂; have hcy3 := hc y₃
    have hne1 := c.valid hxy₁; have hne2 := c.valid hxy₂; have hne3 := c.valid hxy₃
    have hpair : c y₁ = c y₂ ∨ c y₁ = c y₃ ∨ c y₂ = c y₃ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcx hcy1 hcy2 hcy3; omega
    rcases hpair with h | h | h
    · exact listMixes_eq_of_common_neighbor_const_three h12 hc12 hxy₁ hxy₂ hn12
        (fun z ↦ (hreg z).le) c ⟨hc, h⟩ cStar ⟨hcStarL, hcStar_y1.trans hcStar_y2.symm⟩
    · exact listMixes_eq_of_common_neighbor_const_three h13 hc13 hxy₁ hxy₃ hn13
        (fun z ↦ (hreg z).le) c ⟨hc, h⟩ cStar ⟨hcStarL, hcStar_y1.trans hcStar_y3.symm⟩
    · exact listMixes_eq_of_common_neighbor_const_three h23 hc23 hxy₂ hxy₃ hn23
        (fun z ↦ (hreg z).le) c ⟨hc, h⟩ cStar ⟨hcStarL, hcStar_y2.trans hcStar_y3.symm⟩
  exact isListSwappable_iff.mpr
    ⟨⟨cStar, hcStarL⟩,
      fun c₁ c₂ hc₁ hc₂ ↦ (hall_eq c₁ hc₁).trans (hall_eq c₂ hc₂).symm⟩

end PaperLib.SimpleGraph.Kempe

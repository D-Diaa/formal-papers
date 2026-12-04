/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.BoundedExpansion.Treedepth
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Finset.Powerset

/-!
# Centered and $p$-Centered Vertex Colorings

This module develops centered and $p$-centered vertex colorings, the strict-threshold tree-depth
chromatic number $\chi_p(G)$, and low tree-depth / low tree-width graph-class colorings on
`SimpleGraph` under standard Lean axioms:

1. **Centered and $p$-centered colorings (`PaperLib.BoundedExpansion.IsCenteredColoring`,
   `PaperLib.BoundedExpansion.IsPCenteredColoring`,
   `PaperLib.BoundedExpansion.HasPCenteredColoring`,
   `PaperLib.BoundedExpansion.treedepthChromatic`)**: equivalence between induced and general
   connected-subgraph formulations, subgraph color-count lower bounds, and low tree-depth bounds on
   fewer than `p` color classes.
2. **Low tree-depth and low tree-width class colorings
   (`PaperLib.BoundedExpansion.HasLowTreewidthColoring`,
   `PaperLib.BoundedExpansion.HasLowTreedepthColoring`,
   `PaperLib.BoundedExpansion.HasBoundedTreedepthChromatic`,
   `PaperLib.BoundedExpansion.HasBoundedPCenteredColoring`)**: equivalence between low tree-depth
   colorings and bounded $\chi_p$, product-coloring composition across graph classes, and concrete
   separation on `SimpleGraph.cycleGraph 4`.

## Main declarations

- `PaperLib.BoundedExpansion.IsCenteredColoring`, `PaperLib.BoundedExpansion.IsPCenteredColoring`,
  `PaperLib.BoundedExpansion.HasPCenteredColoring`,
  `PaperLib.BoundedExpansion.treedepthChromatic`,
  `PaperLib.BoundedExpansion.isPCenteredColoring_iff_forall_subgraph`,
  `PaperLib.BoundedExpansion.IsPCenteredColoring.treedepth_le_ncard_image_of_iso`,
  `PaperLib.BoundedExpansion.IsPCenteredColoring.treedepth_induce_le_of_lt`,
  `PaperLib.BoundedExpansion.treedepthChromatic_le_of_hasPCenteredColoring`
- `PaperLib.BoundedExpansion.HasLowTreewidthColoring`,
  `PaperLib.BoundedExpansion.HasLowTreedepthColoring`,
  `PaperLib.BoundedExpansion.HasBoundedTreedepthChromatic`,
  `PaperLib.BoundedExpansion.HasBoundedPCenteredColoring`,
  `PaperLib.BoundedExpansion.hasLowTreedepthColoring_iff_hasBoundedTreedepthChromatic`,
  `PaperLib.BoundedExpansion.exists_hasPCenteredColoring_of_induce_single`,
  `PaperLib.BoundedExpansion.exists_hasPCenteredColoring_of_induce_class`,
  `PaperLib.BoundedExpansion.treedepth_cycleGraph_four`,
  `PaperLib.BoundedExpansion.isPCenteredColoring_cycleGraph_four_two`,
  `PaperLib.BoundedExpansion.not_isPCenteredColoring_cycleGraph_four_three`

## References

- J. Nešetřil and P. Ossona de Mendez, *Tree-depth, subgraph coloring and homomorphism bounds*,
  European J. Combin. **27** (2006), no. 6, 1022–1041, `doi:10.1016/j.ejc.2005.01.010`.
- J. Nešetřil and P. Ossona de Mendez, *Grad and classes with bounded expansion II. Algorithmic
  aspects*, European J. Combin. **29** (2008), no. 3, 777–791, `doi:10.1016/j.ejc.2006.07.014`.
- X. Zhu, *Colouring graphs with bounded generalized colouring number*, Discrete Math. **309**
  (2009), no. 18, 5562–5568, `doi:10.1016/j.disc.2008.03.024`.
- J. Nešetřil and P. Ossona de Mendez, *Sparsity: Graphs, Structures, and Algorithms*, Springer,
  2012, `doi:10.1007/978-3-642-27875-4`.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998, `doi:10.1007/978-1-4612-0619-4`.
-/

public section

open Finset Function

namespace PaperLib.BoundedExpansion

open _root_.SimpleGraph

section CenteredColorings

variable {V W α : Type*}

private lemma connected_iff_of_iso {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    (e : G₁ ≃g G₂) : G₁.Connected ↔ G₂.Connected :=
  ⟨fun h ↦ h.map e.toHom e.surjective, fun h ↦ h.map e.symm.toHom e.symm.surjective⟩

/-- A vertex coloring `c : V → α` of `G` is *centered* if in every nonempty connected induced
subgraph `G.induce S`, some color appears on a unique vertex of `S`. -/
@[expose]
def IsCenteredColoring (G : SimpleGraph V) (c : V → α) : Prop :=
  ∀ S : Set V, (G.induce S).Connected → ∃ a : α, (S ∩ c ⁻¹' {a}).ncard = 1

/-- Definitional unfolding of `PaperLib.BoundedExpansion.IsCenteredColoring`. -/
lemma isCenteredColoring_def (G : SimpleGraph V) (c : V → α) :
    IsCenteredColoring G c =
      ∀ S : Set V, (G.induce S).Connected → ∃ a : α, (S ∩ c ⁻¹' {a}).ncard = 1 := rfl

/-- Every coloring of a graph on an empty vertex type is centered. -/
@[simp]
theorem isCenteredColoring_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (c : V → α) :
    IsCenteredColoring G c := fun _ hconn ↦
  (IsEmpty.false (Set.nonempty_coe_sort.mp hconn.nonempty).some).elim

/-- A vertex coloring `c : V → α` of `G` is *$p$-centered* if for every nonempty connected induced
subgraph `G.induce S`, either some color appears on a unique vertex of `S`, or at least `p` colors
appear on `S` (measured in `ℕ∞` via `Set.encard`). -/
@[expose]
def IsPCenteredColoring (G : SimpleGraph V) (p : ℕ) (c : V → α) : Prop :=
  ∀ S : Set V, (G.induce S).Connected →
    (∃ a : α, (S ∩ c ⁻¹' {a}).ncard = 1) ∨ (p : ℕ∞) ≤ (c '' S).encard

/-- Definitional unfolding of `PaperLib.BoundedExpansion.IsPCenteredColoring`. -/
lemma isPCenteredColoring_def (G : SimpleGraph V) (p : ℕ) (c : V → α) :
    IsPCenteredColoring G p c =
      ∀ S : Set V, (G.induce S).Connected →
        (∃ a : α, (S ∩ c ⁻¹' {a}).ncard = 1) ∨ (p : ℕ∞) ≤ (c '' S).encard := rfl

/-- Logical characterization of `PaperLib.BoundedExpansion.IsPCenteredColoring`. -/
@[grind =]
theorem isPCenteredColoring_iff {G : SimpleGraph V} {p : ℕ} {c : V → α} :
    IsPCenteredColoring G p c ↔
      ∀ S : Set V, (G.induce S).Connected →
        (∃ a : α, (S ∩ c ⁻¹' {a}).ncard = 1) ∨ (p : ℕ∞) ≤ (c '' S).encard := .rfl

/-- Every vertex coloring of a graph is `0`-centered. -/
@[simp]
theorem isPCenteredColoring_zero (G : SimpleGraph V) (c : V → α) :
    IsPCenteredColoring G 0 c :=
  fun _ _ ↦ .inr zero_le

/-- `G` admits a $p$-centered coloring using `N` colors (`Fin N`). -/
@[expose]
def HasPCenteredColoring (G : SimpleGraph V) (p N : ℕ) : Prop :=
  ∃ c : V → Fin N, IsPCenteredColoring G p c

/-- Definitional unfolding of `PaperLib.BoundedExpansion.HasPCenteredColoring`. -/
lemma hasPCenteredColoring_def (G : SimpleGraph V) (p N : ℕ) :
    HasPCenteredColoring G p N = ∃ c : V → Fin N, IsPCenteredColoring G p c := rfl

/-- Every centered coloring is $p$-centered for every `p : ℕ`. -/
theorem IsCenteredColoring.isPCenteredColoring {G : SimpleGraph V} {c : V → α}
    (hc : IsCenteredColoring G c) (p : ℕ) : IsPCenteredColoring G p c :=
  fun S hS ↦ .inl (hc S hS)

/-- `IsPCenteredColoring` is antitone in the threshold `p`. -/
theorem IsPCenteredColoring.anti_threshold {G : SimpleGraph V} {p q : ℕ} {c : V → α}
    (hpq : p ≤ q) (hc : IsPCenteredColoring G q c) : IsPCenteredColoring G p c :=
  fun S hS ↦ (hc S hS).imp id ((Nat.cast_le.mpr hpq).trans ·)

/-- `IsPCenteredColoring` is preserved on spanning subgraphs `H ≤ G`. -/
theorem IsPCenteredColoring.anti_graph {H G : SimpleGraph V} {p : ℕ} {c : V → α}
    (hle : H ≤ G) (hc : IsPCenteredColoring G p c) : IsPCenteredColoring H p c := by
  intro S hconn
  have hconnG : (G.induce S).Connected := by
    have : Nonempty S := hconn.nonempty
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨w⟩ := hconn.preconnected x y
    let g : H.induce S →g G.induce S := ⟨id, fun hab ↦ hle hab⟩
    exact ⟨w.map g⟩
  exact hc S hconnG

/-- `IsPCenteredColoring` pulls back along injective graph homomorphisms. -/
theorem IsPCenteredColoring.comp_injective_hom {H : SimpleGraph W} {G : SimpleGraph V}
    {p : ℕ} {c : V → α} (hc : IsPCenteredColoring G p c) (f : H →g G)
    (hinj : Function.Injective f) : IsPCenteredColoring H p (c ∘ f) := by
  intro S hconn
  let S' : Set V := f '' S
  have hSne : S.Nonempty := Set.nonempty_coe_sort.mp hconn.nonempty
  have hconn' : (G.induce S').Connected := by
    have : Nonempty S' := (hSne.image f).to_subtype
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨u, huS, hfu⟩ := x.2
    obtain ⟨v, hvS, hfv⟩ := y.2
    obtain ⟨w⟩ := hconn.preconnected ⟨u, huS⟩ ⟨v, hvS⟩
    let g : H.induce S →g G.induce S' :=
      ⟨fun z ↦ ⟨f z.1, ⟨z.1, z.2, rfl⟩⟩, fun hab ↦ f.map_rel hab⟩
    have hx_eq : g ⟨u, huS⟩ = x := Subtype.ext hfu
    have hy_eq : g ⟨v, hvS⟩ = y := Subtype.ext hfv
    exact hx_eq ▸ hy_eq ▸ ⟨w.map g⟩
  rcases hc S' hconn' with ⟨a, ha⟩ | hp
  · left
    refine ⟨a, ?_⟩
    have himg : f '' (S ∩ (c ∘ f) ⁻¹' {a}) = S' ∩ c ⁻¹' {a} := by
      ext v
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
        Set.mem_singleton_iff, S']
      refine ⟨by rintro ⟨u, ⟨hu, hc_eq⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, hc_eq⟩, ?_⟩
      rintro ⟨⟨u, hu, rfl⟩, hc_eq⟩
      exact ⟨u, ⟨hu, hc_eq⟩, rfl⟩
    rw [← Set.ncard_image_of_injective _ hinj, himg]
    exact ha
  · right
    rw [Set.image_comp]
    exact hp

/-- Equivalence between the induced-subgraph and general connected-subgraph formulations of
`PaperLib.BoundedExpansion.IsPCenteredColoring`. -/
theorem isPCenteredColoring_iff_forall_subgraph (G : SimpleGraph V) (p : ℕ) (c : V → α) :
    IsPCenteredColoring G p c ↔
      ∀ (H : SimpleGraph V) (S : Set V), H ≤ G → (H.induce S).Connected →
        (∃ a : α, (S ∩ c ⁻¹' {a}).ncard = 1) ∨ (p : ℕ∞) ≤ (c '' S).encard :=
  ⟨fun hc _ S hle hconn ↦ (hc.anti_graph hle) S hconn,
    fun hall S hconn ↦ hall G S le_rfl hconn⟩


private lemma treedepth_le_ncard_image_univ_aux :
    ∀ (n : ℕ) {X : Type*} [Finite X] (M : SimpleGraph X) {q : ℕ} (g : X → α),
      Nat.card X = n → IsPCenteredColoring M q g → M.treedepth ≤ q →
      M.treedepth ≤ (g '' Set.univ).ncard := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X _ M q g hcard hMg hMq
    classical
    by_cases hne : Nonempty X
    · have : Nonempty X := hne
      by_cases hconn : M.Connected
      · by_cases h1 : Nat.card X = 1
        · rw [treedepth_eq_one_of_natCard_eq_one h1]
          exact (Set.ncard_pos).mpr (Set.Nonempty.image g Set.univ_nonempty)
        · have hgt1 : 1 < Nat.card X := by
            have hpos : 0 < Nat.card X := Nat.card_pos
            omega
          have hconn_univ : (M.induce Set.univ).Connected :=
            (connected_iff_of_iso M.induceUnivIso).mpr hconn
          rcases hMg Set.univ hconn_univ with ⟨a, ha⟩ | hge
          · obtain ⟨x₀, hx₀_mem, hx₀_uniq⟩ :
                ∃ x₀ : X, g x₀ = a ∧ ∀ y : X, g y = a → y = x₀ := by
              obtain ⟨x₀, hx₀⟩ := Set.ncard_eq_one.mp ha
              have hmem₀ : x₀ ∈ (Set.univ : Set X) ∩ g ⁻¹' {a} := hx₀ ▸ Set.mem_singleton x₀
              refine ⟨x₀, hmem₀.2, fun y hy ↦ ?_⟩
              have hymem : y ∈ (Set.univ : Set X) ∩ g ⁻¹' {a} := ⟨Set.mem_univ y, hy⟩
              rwa [hx₀, Set.mem_singleton_iff] at hymem
            let U : Set X := ({x₀}ᶜ : Set X)
            have hU_card : Nat.card U < n := by
              let instFT1 : Fintype X := Fintype.ofFinite _
              rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, ← hcard]
              omega
            have hMU_g : IsPCenteredColoring (M.induce U) q (g ∘ Subtype.val) :=
              hMg.comp_injective_hom ⟨Subtype.val, fun h ↦ h⟩ Subtype.val_injective
            have hMU_td_le : (M.induce U).treedepth ≤ q :=
              (M.treedepth_induce_le U).trans hMq
            have hih := ih (Nat.card U) hU_card (M.induce U) (g ∘ Subtype.val) rfl hMU_g hMU_td_le
            have hdel : M.treedepth ≤ (M.induce U).treedepth + 1 :=
              M.treedepth_le_induce_compl_singleton_add_one x₀
            have ha_notMem : a ∉ ((g ∘ Subtype.val) '' (Set.univ : Set U)) := by
              rintro ⟨⟨y, hy⟩, -, hgy⟩
              exact hy (hx₀_uniq y hgy)
            have hsub : insert a ((g ∘ Subtype.val) '' (Set.univ : Set U)) ⊆ g '' Set.univ := by
              intro b hb
              rcases Set.mem_insert_iff.mp hb with rfl | ⟨y, -, rfl⟩
              · exact ⟨x₀, Set.mem_univ x₀, hx₀_mem⟩
              · exact ⟨y.1, Set.mem_univ y.1, rfl⟩
            have hfin_img : ((g ∘ Subtype.val) '' (Set.univ : Set U)).Finite :=
              Set.toFinite _
            have hfin_univ : (g '' (Set.univ : Set X)).Finite := Set.toFinite _
            have hncard : ((g ∘ Subtype.val) '' (Set.univ : Set U)).ncard + 1 ≤
                (g '' (Set.univ : Set X)).ncard := by
              rw [← Set.ncard_insert_of_notMem ha_notMem hfin_img]
              exact Set.ncard_le_ncard hsub hfin_univ
            omega
          · have hfin_univ : (g '' (Set.univ : Set X)).Finite := Set.toFinite _
            rw [← hfin_univ.cast_ncard_eq, Nat.cast_le] at hge
            exact hMq.trans hge
      · cases nonempty_fintype M.ConnectedComponent
        obtain ⟨cc, -, hcc_max⟩ :=
          exists_max_image (Finset.univ : Finset M.ConnectedComponent)
            (fun cc ↦ (M.induce cc.supp).treedepth) Finset.univ_nonempty
        have htd_eq : M.treedepth = (M.induce cc.supp).treedepth := by
          rw [M.treedepth_eq_sSup_connectedComponent]
          apply le_antisymm
          · exact csSup_le (Set.Nonempty.image _ ⟨cc, Set.mem_univ cc⟩)
              (by rintro _ ⟨d, -, rfl⟩; exact hcc_max d (Finset.mem_univ d))
          · exact le_csSup
              ⟨M.treedepth, by rintro _ ⟨d, -, rfl⟩; exact M.treedepth_induce_le d.supp⟩
              ⟨cc, Set.mem_univ cc, rfl⟩
        have hnot_univ : cc.supp ≠ Set.univ := by
          intro huniv
          apply hconn
          have hconn_cc : (M.induce cc.supp).Connected := cc.connected_toSimpleGraph
          rw [huniv] at hconn_cc
          exact (connected_iff_of_iso M.induceUnivIso).mp hconn_cc
        have hlt_card : Nat.card cc.supp < n := by
          rw [Nat.card_coe_set_eq, ← hcard, ← Set.ncard_univ]
          exact Set.ncard_lt_ncard (lt_top_iff_ne_top.mpr hnot_univ) (Set.toFinite _)
        have hMcc_g : IsPCenteredColoring (M.induce cc.supp) q (g ∘ Subtype.val) :=
          hMg.comp_injective_hom ⟨Subtype.val, fun h ↦ h⟩ Subtype.val_injective
        have hih := ih (Nat.card cc.supp) hlt_card (M.induce cc.supp) (g ∘ Subtype.val) rfl
          hMcc_g (htd_eq ▸ hMq)
        have hsub : ((g ∘ Subtype.val) '' (Set.univ : Set cc.supp)) ⊆ g '' Set.univ := by
          rintro _ ⟨u, -, rfl⟩
          exact ⟨u.1, Set.mem_univ u.1, rfl⟩
        rw [htd_eq]
        exact hih.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
    · have : IsEmpty X := not_nonempty_iff.mp hne
      rw [treedepth_of_isEmpty]
      exact Nat.zero_le _

/-- Local tree-depth color lower bound: if `c` is a $q$-centered coloring of `G`, `G₀` is a finite
graph with `G₀.treedepth ≤ q`, and `H ≤ G` has an induced subgraph `H.induce S` isomorphic to `G₀`,
then `(c '' S).ncard ≥ G₀.treedepth`. -/
theorem IsPCenteredColoring.treedepth_le_ncard_image_of_iso [Finite W]
    {G : SimpleGraph V} {G₀ : SimpleGraph W} {q : ℕ} {c : V → α}
    (hc : IsPCenteredColoring G q c) (hq : G₀.treedepth ≤ q)
    {H : SimpleGraph V} (hle : H ≤ G) {S : Set V} (e : H.induce S ≃g G₀) :
    G₀.treedepth ≤ (c '' S).ncard := by
  have hcH : IsPCenteredColoring H q c := hc.anti_graph hle
  have hcS : IsPCenteredColoring (H.induce S) q (c ∘ Subtype.val) :=
    hcH.comp_injective_hom ⟨Subtype.val, fun h ↦ h⟩ Subtype.val_injective
  have hc₀ : IsPCenteredColoring G₀ q (c ∘ Subtype.val ∘ e.symm) :=
    hcS.comp_injective_hom e.symm.toHom e.symm.injective
  have himg_eq : ((c ∘ Subtype.val ∘ e.symm) '' Set.univ) = c '' S := by
    ext a
    simp only [Set.mem_image, Set.mem_univ, true_and, Function.comp_apply]
    refine ⟨by rintro ⟨w, rfl⟩; exact ⟨(e.symm w).1, (e.symm w).2, rfl⟩, ?_⟩
    rintro ⟨v, hvS, rfl⟩
    exact ⟨e ⟨v, hvS⟩, by simp⟩
  rw [← himg_eq]
  exact treedepth_le_ncard_image_univ_aux (Nat.card W) G₀ (c ∘ Subtype.val ∘ e.symm) rfl hc₀ hq

/-- In any $p$-centered coloring `c : V → α` of a finite graph `G`, any set `I : Finset α` of
strictly fewer than `p` colors induces a subgraph of tree-depth at most `I.card`. -/
theorem IsPCenteredColoring.treedepth_induce_le_of_lt [Finite V] {G : SimpleGraph V} {p : ℕ}
    {c : V → α} (hc : IsPCenteredColoring G p c) {I : Finset α} (hI : I.card < p) :
    (G.induce (c ⁻¹' (I : Set α))).treedepth ≤ I.card := by
  by_contra! hgt
  have hk_le : I.card + 1 ≤ (G.induce (c ⁻¹' (I : Set α))).treedepth := hgt
  obtain ⟨U, hU_td⟩ := exists_induce_treedepth_eq hk_le
  let S : Set V := Subtype.val '' U
  have heq : G.induce S ≃g (G.induce (c ⁻¹' (I : Set α))).induce U :=
    { toEquiv :=
        { toFun := fun x ↦
            let hxI : x.1 ∈ c ⁻¹' (I : Set α) := by
              rcases x.2 with ⟨u, _, hux⟩; rw [← hux]; exact u.2
            ⟨⟨x.1, hxI⟩, by
              rcases x.2 with ⟨u, hu, hux⟩
              have heq_u : (⟨x.1, hxI⟩ : c ⁻¹' (I : Set α)) = u := Subtype.ext hux.symm
              rwa [heq_u]⟩
          invFun := fun y ↦ ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  have hp_le : I.card + 1 ≤ p := by omega
  have htd_S : (G.induce S).treedepth = I.card + 1 := heq.treedepth_eq.trans hU_td
  have hcol := hc.treedepth_le_ncard_image_of_iso (htd_S.trans_le hp_le) le_rfl
    Iso.refl
  have hsub : c '' S ⊆ (I : Set α) := by
    rintro _ ⟨_, ⟨u, _, rfl⟩, rfl⟩
    exact u.2
  have hle_I : (c '' S).ncard ≤ I.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub I.finite_toSet
  omega

/-- The strict-threshold tree-depth chromatic number $\chi_p(G)$ of a finite graph `G`: the minimum
number `N` of colors for which `G` admits a vertex coloring `c : V → Fin N` such that every subset
of `i < p` colors induces a subgraph of tree-depth at most `i`. -/
@[expose]
noncomputable def treedepthChromatic [Finite V] (G : SimpleGraph V) (p : ℕ) : ℕ :=
  @Nat.find (fun N ↦ ∃ c : V → Fin N,
      ∀ I : Finset (Fin N), I.card < p →
        (G.induce (c ⁻¹' (I : Set (Fin N)))).treedepth ≤ I.card)
    (Classical.decPred _) (by
      let instFT : Fintype V := Fintype.ofFinite _
      let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
      refine ⟨Fintype.card V, e, fun I _ ↦ ?_⟩
      refine (G.induce (e ⁻¹' (I : Set (Fin (Fintype.card V))))).treedepth_le_natCard.trans ?_
      rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ e.injective]
      exact (Set.ncard_le_ncard (Set.image_preimage_subset _ _) I.finite_toSet).trans
        (by rw [Set.ncard_coe_finset]))

/-- Every finite graph `G` admits an optimal coloring achieving `treedepthChromatic G p`. -/
theorem exists_coloring_treedepthChromatic [Finite V] (G : SimpleGraph V) (p : ℕ) :
    ∃ c : V → Fin (treedepthChromatic G p),
      ∀ I : Finset (Fin (treedepthChromatic G p)), I.card < p →
        (G.induce (c ⁻¹' (I : Set (Fin (treedepthChromatic G p))))).treedepth ≤ I.card := by
  unfold treedepthChromatic
  exact @Nat.find_spec
    (fun N ↦ ∃ c : V → Fin N,
      ∀ I : Finset (Fin N), I.card < p → (G.induce (c ⁻¹' (I : Set (Fin N)))).treedepth ≤ I.card)
    (Classical.decPred _) _

/-- Characterization of `PaperLib.BoundedExpansion.treedepthChromatic` as an infimum in `ℕ`. -/
lemma treedepthChromatic_def [Finite V] (G : SimpleGraph V) (p : ℕ) :
    treedepthChromatic G p =
      sInf {N : ℕ | ∃ c : V → Fin N,
        ∀ I : Finset (Fin N), I.card < p →
          (G.induce (c ⁻¹' (I : Set (Fin N)))).treedepth ≤ I.card} := by
  let S : Set ℕ := {N : ℕ | ∃ c : V → Fin N,
    ∀ I : Finset (Fin N), I.card < p → (G.induce (c ⁻¹' (I : Set (Fin N)))).treedepth ≤ I.card}
  have hmem : sInf S ∈ S :=
    Nat.sInf_mem ⟨treedepthChromatic G p, exists_coloring_treedepthChromatic G p⟩
  refine le_antisymm ?_ (Nat.sInf_le (exists_coloring_treedepthChromatic G p))
  unfold treedepthChromatic
  exact @Nat.find_min' _ (Classical.decPred _) _ _ hmem

/-- On any finite graph `G`, `treedepthChromatic G p ≤ Nat.card V`. -/
theorem treedepthChromatic_le_natCard [Finite V] (G : SimpleGraph V) (p : ℕ) :
    treedepthChromatic G p ≤ Nat.card V := by
  classical
  let instFT2 : Fintype V := Fintype.ofFinite _
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [treedepthChromatic_def, Nat.card_eq_fintype_card]
  refine Nat.sInf_le ⟨e, fun I _ ↦ ?_⟩
  refine (G.induce (e ⁻¹' (I : Set (Fin (Fintype.card V))))).treedepth_le_natCard.trans ?_
  rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ e.injective]
  exact (Set.ncard_le_ncard (Set.image_preimage_subset _ _) I.finite_toSet).trans
    (by rw [Set.ncard_coe_finset])

/-- Any $p$-centered coloring of `G` with `N` colors bounds `treedepthChromatic G p ≤ N`. -/
theorem treedepthChromatic_le_of_hasPCenteredColoring [Finite V] {G : SimpleGraph V} {p N : ℕ}
    (h : HasPCenteredColoring G p N) : treedepthChromatic G p ≤ N := by
  obtain ⟨c, hc⟩ := h
  rw [treedepthChromatic_def]
  exact Nat.sInf_le ⟨c, fun I hI ↦ hc.treedepth_induce_le_of_lt hI⟩

private lemma treedepthChromatic_le_of_iso [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ≃g H) (p : ℕ) :
    treedepthChromatic G p ≤ treedepthChromatic H p := by
  obtain ⟨c, hc⟩ := exists_coloring_treedepthChromatic H p
  rw [treedepthChromatic_def]
  refine Nat.sInf_le ⟨c ∘ f, fun I hI ↦ ?_⟩
  have hiso : G.induce ((c ∘ f) ⁻¹' (I : Set _)) ≃g H.induce (c ⁻¹' (I : Set _)) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨f x.1, x.2⟩
          invFun := fun y ↦ ⟨f.symm y.1, by
            change c (f (f.symm y.1)) ∈ (I : Set _)
            rw [f.apply_symm_apply]; exact y.2⟩
          left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.1) }
      map_rel_iff' := fun {_ _} ↦ f.map_rel_iff }
  exact hiso.treedepth_eq.le.trans (hc I hI)

/-- `PaperLib.BoundedExpansion.treedepthChromatic` is invariant under graph isomorphism. -/
theorem Iso.treedepthChromatic_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (p : ℕ) : treedepthChromatic G p = treedepthChromatic H p :=
  le_antisymm (treedepthChromatic_le_of_iso e p) (treedepthChromatic_le_of_iso e.symm p)

end CenteredColorings

section GraphClassColorings

/-- A class `𝒞` of finite simple graphs has *low tree-width colorings* if for every `p ≥ 1` there
exists `N : ℕ` such that every `G ∈ 𝒞` admits a `Fin N`-coloring in which every subset `I` of at
most `p` colors induces a subgraph of tree-width at most `I.card - 1`. -/
@[expose]
def HasLowTreewidthColoring (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∃ N : ℕ, ∀ G ∈ 𝒞, ∃ c : Fin G.fst → Fin N,
    ∀ I : Finset (Fin N), I.card ≤ p →
      (G.snd.induce (c ⁻¹' (I : Set (Fin N)))).treewidth ≤ I.card - 1

/-- Definitional unfolding of `PaperLib.BoundedExpansion.HasLowTreewidthColoring`. -/
lemma hasLowTreewidthColoring_def (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    HasLowTreewidthColoring 𝒞 =
      ∀ p : ℕ, 1 ≤ p → ∃ N : ℕ, ∀ G ∈ 𝒞, ∃ c : Fin G.fst → Fin N,
        ∀ I : Finset (Fin N), I.card ≤ p →
          (G.snd.induce (c ⁻¹' (I : Set (Fin N)))).treewidth ≤ I.card - 1 := rfl

/-- A class `𝒞` of finite simple graphs has *low tree-depth colorings* if for every `p ≥ 1` there
exists `N : ℕ` such that every `G ∈ 𝒞` admits a `Fin N`-coloring in which every subset `I` of at
most `p` colors induces a subgraph of tree-depth at most `I.card`. -/
@[expose]
def HasLowTreedepthColoring (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) : Prop :=
  ∀ p : ℕ, 1 ≤ p → ∃ N : ℕ, ∀ G ∈ 𝒞, ∃ c : Fin G.fst → Fin N,
    ∀ I : Finset (Fin N), I.card ≤ p →
      (G.snd.induce (c ⁻¹' (I : Set (Fin N)))).treedepth ≤ I.card

/-- Definitional unfolding of `PaperLib.BoundedExpansion.HasLowTreedepthColoring`. -/
lemma hasLowTreedepthColoring_def (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    HasLowTreedepthColoring 𝒞 =
      ∀ p : ℕ, 1 ≤ p → ∃ N : ℕ, ∀ G ∈ 𝒞, ∃ c : Fin G.fst → Fin N,
        ∀ I : Finset (Fin N), I.card ≤ p →
          (G.snd.induce (c ⁻¹' (I : Set (Fin N)))).treedepth ≤ I.card := rfl

/-- A class `𝒞` of finite simple graphs has *bounded $\chi_p$* if for every `p : ℕ` the set of
values `{treedepthChromatic G.snd p | G ∈ 𝒞}` is bounded above. -/
@[expose]
def HasBoundedTreedepthChromatic (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) : Prop :=
  ∀ p : ℕ, ∃ M : ℕ, ∀ G ∈ 𝒞, treedepthChromatic G.snd p ≤ M

/-- Definitional unfolding of `PaperLib.BoundedExpansion.HasBoundedTreedepthChromatic`. -/
lemma hasBoundedTreedepthChromatic_def (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    HasBoundedTreedepthChromatic 𝒞 =
      ∀ p : ℕ, ∃ M : ℕ, ∀ G ∈ 𝒞, treedepthChromatic G.snd p ≤ M := rfl

/-- A class `𝒞` of finite simple graphs has *bounded $p$-centered colorings* if for every `p : ℕ`
there exists `X : ℕ` such that every `G ∈ 𝒞` admits a $p$-centered coloring with at most `X`
colors. -/
@[expose]
def HasBoundedPCenteredColoring (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) : Prop :=
  ∀ p : ℕ, ∃ X : ℕ, ∀ G ∈ 𝒞, HasPCenteredColoring G.snd p X

/-- Definitional unfolding of `PaperLib.BoundedExpansion.HasBoundedPCenteredColoring`. -/
lemma hasBoundedPCenteredColoring_def (𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    HasBoundedPCenteredColoring 𝒞 =
      ∀ p : ℕ, ∃ X : ℕ, ∀ G ∈ 𝒞, HasPCenteredColoring G.snd p X := rfl

/-- Every class with low tree-depth colorings has low tree-width colorings. -/
theorem HasLowTreedepthColoring.hasLowTreewidthColoring
    {𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))} (h : HasLowTreedepthColoring 𝒞) :
    HasLowTreewidthColoring 𝒞 := by
  intro p hp
  obtain ⟨N, hN⟩ := h p hp
  refine ⟨N, fun G hG ↦ ?_⟩
  obtain ⟨c, hc⟩ := hN G hG
  refine ⟨c, fun I hI ↦ ?_⟩
  exact (G.2.induce (c ⁻¹' (I : Set (Fin N)))).treewidth_le_treedepth_sub_one.trans
    (Nat.sub_le_sub_right (hc I hI) 1)

/-- Low tree-depth colorings and bounded `treedepthChromatic` are equivalent on any class `𝒞`. -/
theorem hasLowTreedepthColoring_iff_hasBoundedTreedepthChromatic
    {𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))} :
    HasLowTreedepthColoring 𝒞 ↔ HasBoundedTreedepthChromatic 𝒞 := by
  refine ⟨fun h p ↦ ?_, fun h p _ ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h (max p 1) (le_max_right p 1)
    refine ⟨N, fun G hG ↦ ?_⟩
    obtain ⟨c, hc⟩ := hN G hG
    rw [treedepthChromatic_def]
    exact Nat.sInf_le ⟨c, fun I hI ↦ hc I (by omega)⟩
  · obtain ⟨M, hM⟩ := h (p + 1)
    refine ⟨max M 1, fun G hG ↦ ?_⟩
    by_cases hG0 : G.1 = 0
    · let c0 : Fin G.1 → Fin (max M 1) := fun x ↦ Fin.elim0 (hG0 ▸ x)
      refine ⟨c0, fun I _ ↦ ?_⟩
      have hE : IsEmpty (Fin G.1) := hG0 ▸ inferInstance
      have hES : IsEmpty (c0 ⁻¹' (I : Set (Fin (max M 1)))) := ⟨fun x ↦ hE.false x.1⟩
      rw [@treedepth_of_isEmpty _ hES]
      exact Nat.zero_le _
    · obtain ⟨c, hc⟩ := exists_coloring_treedepthChromatic G.2 (p + 1)
      have hle : treedepthChromatic G.2 (p + 1) ≤ max M 1 :=
        (hM G hG).trans (le_max_left M 1)
      let emb : Fin (treedepthChromatic G.2 (p + 1)) ↪ Fin (max M 1) := Fin.castLEEmb hle
      refine ⟨emb ∘ c, fun I hI ↦ ?_⟩
      classical
      let J : Finset (Fin (treedepthChromatic G.2 (p + 1))) :=
        Finset.univ.filter fun j ↦ emb j ∈ I
      have hJ_card : J.card ≤ I.card := by
        have himg : J.image emb ⊆ I := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          exact (Finset.mem_filter.mp hj).2
        rw [← Finset.card_image_of_injective J emb.injective]
        exact Finset.card_le_card himg
      have hpre : (emb ∘ c) ⁻¹' (I : Set (Fin (max M 1))) = c ⁻¹' (J : Set _) := by
        ext v
        simp [J, Function.comp_apply]
      rw [hpre]
      exact (hc J (by omega)).trans hJ_card

/-- Bounded $p$-centered colorings imply bounded `treedepthChromatic`. -/
theorem HasBoundedPCenteredColoring.hasBoundedTreedepthChromatic
    {𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))} (h : HasBoundedPCenteredColoring 𝒞) :
    HasBoundedTreedepthChromatic 𝒞 := by
  intro p
  obtain ⟨X, hX⟩ := h p
  exact ⟨X, fun G hG ↦ treedepthChromatic_le_of_hasPCenteredColoring (hX G hG)⟩

/-- Product-coloring composition lemma: if `G` has a `C`-coloring in which every subset of at most
`p` color classes induces a graph admitting a $p$-centered `N`-coloring, then `G` admits a
$p$-centered coloring with a uniform bound depending only on `(C, N)`. -/
theorem exists_hasPCenteredColoring_of_induce_single {V : Type*} [Finite V]
    (G : SimpleGraph V) (p C N : ℕ) (cbar : V → Fin C)
    (hind : ∀ P : Finset (Fin C), P.card ≤ p →
      HasPCenteredColoring (G.induce (cbar ⁻¹' (P : Set (Fin C)))) p N) :
    HasPCenteredColoring G p (max C 1 * (max N 1) ^ (2 ^ C)) := by
  classical
  by_cases hE : IsEmpty V
  · refine ⟨fun v ↦ (hE.false v).elim, fun S hconn ↦ ?_⟩
    exact (hE.false (Set.nonempty_coe_sort.mp hconn.nonempty).some).elim
  · have : Nonempty V := not_isEmpty_iff.mp hE
    let N' := max N 1
    let C' := max C 1
    have hN'_pos : 0 < N' := by positivity
    let dflt : Fin N' := ⟨0, hN'_pos⟩
    let embC : Fin C ↪ Fin C' := Fin.castLEEmb (le_max_left C 1)
    let embN : Fin N ↪ Fin N' := Fin.castLEEmb (le_max_left N 1)
    have hchoose : ∀ P : Finset (Fin C),
        ∃ cP : V → Fin N', P.card ≤ p →
          IsPCenteredColoring (G.induce (cbar ⁻¹' (P : Set (Fin C)))) p
            (fun u ↦ cP u.1) := by
      intro P
      by_cases hP : P.card ≤ p
      · obtain ⟨gP, hgP⟩ := hind P hP
        let cP : V → Fin N' := fun v ↦
          if hv : cbar v ∈ P then embN (gP ⟨v, hv⟩) else dflt
        refine ⟨cP, fun _ U hUconn ↦ ?_⟩
        rcases hgP U hUconn with ⟨a, ha⟩ | hge
        · left
          refine ⟨embN a, ?_⟩
          have hset : (U ∩ (fun u : cbar ⁻¹' (P : Set (Fin C)) ↦ cP u.1) ⁻¹' {embN a}) =
              U ∩ gP ⁻¹' {a} := by
            ext u
            have huP : cbar u.1 ∈ P := u.2
            simp [cP, huP, embN.injective.eq_iff]
          rwa [hset]
        · right
          have himg : ((fun u : cbar ⁻¹' (P : Set (Fin C)) ↦ cP u.1) '' U) =
              embN '' (gP '' U) := by
            ext b
            simp only [Set.mem_image]
            refine ⟨?_, ?_⟩
            · rintro ⟨u, huU, rfl⟩
              have huP : cbar u.1 ∈ P := u.2
              exact ⟨gP u, ⟨u, huU, rfl⟩, by simp [cP, huP]⟩
            · rintro ⟨a, ⟨u, huU, rfl⟩, rfl⟩
              have huP : cbar u.1 ∈ P := u.2
              exact ⟨u, huU, by simp [cP, huP]⟩
          rw [himg, embN.injective.encard_image]
          exact hge
      · exact ⟨fun _ ↦ dflt, fun h ↦ (hP h).elim⟩
    choose cP hcP using hchoose
    let α := Fin C' × (Finset (Fin C) → Fin N')
    let c_prod : V → α := fun v ↦ (embC (cbar v), fun P ↦ cP P v)
    have hc_prod : IsPCenteredColoring G p c_prod := by
      intro S hSconn
      let instFT4 : Fintype V := Fintype.ofFinite _
      let P₀ : Finset (Fin C) := (S.toFinite.toFinset).image cbar
      by_cases hP₀ : P₀.card ≤ p
      · have hS_sub : S ⊆ cbar ⁻¹' (P₀ : Set (Fin C)) := by
          intro v hv
          exact Finset.mem_coe.mpr
            (Finset.mem_image.mpr ⟨v, (Set.Finite.mem_toFinset _).mpr hv, rfl⟩)
        let U : Set (cbar ⁻¹' (P₀ : Set (Fin C))) := {u | u.1 ∈ S}
        have heq_ind : G.induce S ≃g (G.induce (cbar ⁻¹' (P₀ : Set (Fin C)))).induce U :=
          { toEquiv :=
              { toFun := fun x ↦ ⟨⟨x.1, hS_sub x.2⟩, x.2⟩
                invFun := fun y ↦ ⟨y.1.1, y.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            map_rel_iff' := Iff.rfl }
        have hUconn : ((G.induce (cbar ⁻¹' (P₀ : Set (Fin C)))).induce U).Connected :=
          (connected_iff_of_iso heq_ind).mp hSconn
        rcases hcP P₀ hP₀ U hUconn with ⟨a, ha⟩ | hge
        · left
          obtain ⟨u₀, hu₀⟩ := Set.ncard_eq_one.mp ha
          have hu₀_in : u₀ ∈ U ∩ (fun u : cbar ⁻¹' (P₀ : Set (Fin C)) ↦ cP P₀ u.1) ⁻¹' {a} := by
            rw [hu₀]; exact Set.mem_singleton u₀
          obtain ⟨hu₀U, hu₀_eq⟩ := hu₀_in
          refine ⟨c_prod u₀.1, ?_⟩
          rw [Set.ncard_eq_one]
          refine ⟨u₀.1, Set.ext fun v ↦ ?_⟩
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
          refine ⟨fun ⟨hvS, hv_eq⟩ ↦ ?_, fun hv_eq ↦ ?_⟩
          · have hcP_eq : cP P₀ v = a := by
              have hfun := congrFun (congrArg Prod.snd hv_eq) P₀
              exact hfun.trans hu₀_eq
            have hv_mem : (⟨v, hS_sub hvS⟩ : cbar ⁻¹' (P₀ : Set (Fin C))) ∈
                U ∩ (fun u : cbar ⁻¹' (P₀ : Set (Fin C)) ↦ cP P₀ u.1) ⁻¹' {a} :=
              ⟨hvS, hcP_eq⟩
            rw [hu₀, Set.mem_singleton_iff] at hv_mem
            exact congrArg Subtype.val hv_mem
          · subst hv_eq
            exact ⟨hu₀U, rfl⟩
        · right
          have hproj : ((fun z : α ↦ z.2 P₀) '' (c_prod '' S)) =
              (fun u : cbar ⁻¹' (P₀ : Set (Fin C)) ↦ cP P₀ u.1) '' U := by
            ext b
            simp only [Set.mem_image]
            refine ⟨?_, ?_⟩
            · rintro ⟨_, ⟨v, hvS, rfl⟩, rfl⟩
              exact ⟨⟨v, hS_sub hvS⟩, hvS, rfl⟩
            · rintro ⟨u, huU, rfl⟩
              exact ⟨c_prod u.1, ⟨u.1, huU, rfl⟩, rfl⟩
          have hle_img : ((fun z : α ↦ z.2 P₀) '' (c_prod '' S)).encard ≤ (c_prod '' S).encard :=
            Set.encard_image_le _ _
          rw [hproj] at hle_img
          exact hge.trans hle_img
      · right
        have hp1 : (p : ℕ∞) ≤ (P₀.card : ℕ∞) := Nat.cast_le.mpr (by omega)
        have hproj : (Prod.fst '' (c_prod '' S)) = embC '' (P₀ : Set (Fin C)) := by
          ext b
          simp only [Set.mem_image, Finset.mem_coe, P₀, Finset.mem_image,
            Set.Finite.mem_toFinset, c_prod]
          refine ⟨?_, ?_⟩
          · rintro ⟨_, ⟨v, hvS, rfl⟩, rfl⟩
            exact ⟨cbar v, ⟨v, hvS, rfl⟩, rfl⟩
          · rintro ⟨a, ⟨v, hvS, rfl⟩, rfl⟩
            exact ⟨(embC (cbar v), fun P ↦ cP P v), ⟨v, hvS, rfl⟩, rfl⟩
        have hle_img : (Prod.fst '' (c_prod '' S)).encard ≤ (c_prod '' S).encard :=
          Set.encard_image_le _ _
        rw [hproj, embC.injective.encard_image, Set.encard_coe_eq_coe_finsetCard] at hle_img
        exact hp1.trans hle_img
    have hcard_α : Fintype.card α = C' * N' ^ (2 ^ C) := by
      simp [α, Fintype.card_prod, Fintype.card_fin]
    let eα : α ≃ Fin (C' * N' ^ (2 ^ C)) := (Fintype.equivFin α).trans (finCongr hcard_α)
    refine ⟨eα ∘ c_prod, ?_⟩
    intro S hSconn
    rcases hc_prod S hSconn with ⟨a, ha⟩ | hge
    · left
      refine ⟨eα a, ?_⟩
      have hset : S ∩ (eα ∘ c_prod) ⁻¹' {eα a} = S ∩ c_prod ⁻¹' {a} := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Function.comp_apply, eα.injective.eq_iff]
      rwa [hset]
    · right
      rw [Set.image_comp, eα.injective.encard_image]
      exact hge

/-- Class-level product-coloring lemma: if for each `p ≥ 1` there exist a class `𝒞_p`, `N_p`, and
`C_p` such that members of `𝒞_p` admit $p$-centered `N_p`-colorings and every `G ∈ 𝒞` admits a
`C_p`-coloring whose `≤ p`-color induced subgraphs are isomorphic to members of `𝒞_p`, then `𝒞` has
bounded $p$-centered colorings. -/
theorem exists_hasPCenteredColoring_of_induce_class
    {𝒞 : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (h : ∀ p : ℕ, 1 ≤ p → ∃ (𝒞_p : Set (Σ n : ℕ, SimpleGraph (Fin n))) (N_p C_p : ℕ),
      (∀ H ∈ 𝒞_p, HasPCenteredColoring H.snd p N_p) ∧
      (∀ G ∈ 𝒞, ∃ cbar : Fin G.fst → Fin C_p,
        ∀ P : Finset (Fin C_p), P.card ≤ p →
          ∃ H ∈ 𝒞_p, Nonempty (G.snd.induce (cbar ⁻¹' (P : Set (Fin C_p))) ≃g H.snd))) :
    HasBoundedPCenteredColoring 𝒞 := by
  intro p
  by_cases hp0 : p = 0
  · subst hp0
    exact ⟨1, fun G _ ↦ ⟨fun _ ↦ 0, isPCenteredColoring_zero _ _⟩⟩
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
    obtain ⟨𝒞_p, N_p, C_p, hN_p, hC_p⟩ := h p hp1
    refine ⟨max C_p 1 * (max N_p 1) ^ (2 ^ C_p), fun G hG ↦ ?_⟩
    obtain ⟨cbar, hcbar⟩ := hC_p G hG
    refine exists_hasPCenteredColoring_of_induce_single G.2 p C_p N_p cbar fun P hP ↦ ?_
    obtain ⟨H, hH_mem, ⟨e⟩⟩ := hcbar P hP
    obtain ⟨cH, hcH⟩ := hN_p H hH_mem
    exact ⟨cH ∘ e, hcH.comp_injective_hom e.toHom e.injective⟩

end GraphClassColorings

section Separation

/-- The $4$-cycle `cycleGraph 4` has tree-depth `3`. -/
theorem treedepth_cycleGraph_four : (cycleGraph 4).treedepth = 3 := by
  refine le_antisymm ?_ ?_
  · have hdel := (cycleGraph 4).treedepth_le_induce_compl_singleton_add_one (0 : Fin 4)
    let S₁ : Set (Fin 4) := ({(0 : Fin 4)}ᶜ : Set (Fin 4))
    have hdel₂ := ((cycleGraph 4).induce S₁).treedepth_le_induce_compl_singleton_add_one
      ⟨(2 : Fin 4), by decide⟩
    let S₂ : Set S₁ := ({⟨(2 : Fin 4), by decide⟩}ᶜ : Set S₁)
    have hbot : ((cycleGraph 4).induce S₁).induce S₂ = ⊥ := by
      ext ⟨⟨x, hx₁⟩, hx₂⟩ ⟨⟨y, hy₁⟩, hy₂⟩
      simp only [induce_adj, bot_adj, iff_false]
      intro hadj
      have hx_ne0 : x ≠ 0 := hx₁
      have hy_ne0 : y ≠ 0 := hy₁
      have hx_ne2 : x ≠ 2 := fun h ↦ hx₂ (Subtype.ext h)
      have hy_ne2 : y ≠ 2 := fun h ↦ hy₂ (Subtype.ext h)
      fin_cases x <;> fin_cases y <;>
        first
        | exact absurd rfl hx_ne0
        | exact absurd rfl hy_ne0
        | exact absurd rfl hx_ne2
        | exact absurd rfl hy_ne2
        | exact absurd hadj (by decide)
    have : Nonempty S₂ := ⟨⟨⟨1, by decide⟩, by decide⟩⟩
    have htd₂ : (((cycleGraph 4).induce S₁).induce S₂).treedepth = 1 :=
      treedepth_eq_one_iff_eq_bot.mpr hbot
    change ((cycleGraph 4).induce S₁).treedepth ≤
      (((cycleGraph 4).induce S₁).induce S₂).treedepth + 1 at hdel₂
    change (cycleGraph 4).treedepth ≤ ((cycleGraph 4).induce S₁).treedepth + 1 at hdel
    omega
  · have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
    rw [hconn.treedepth_eq_one_add_sInf (by simp)]
    have hge2 : 2 ≤ sInf ((fun v : Fin 4 ↦
        ((cycleGraph 4).induce ({v}ᶜ : Set (Fin 4))).treedepth) '' Set.univ) := by
      refine le_csInf (Set.Nonempty.image _ Set.univ_nonempty) ?_
      rintro _ ⟨v, -, rfl⟩
      dsimp only
      have : Nonempty ({v}ᶜ : Set (Fin 4)) := by
        fin_cases v
        · exact ⟨⟨1, by decide⟩⟩
        · exact ⟨⟨2, by decide⟩⟩
        · exact ⟨⟨0, by decide⟩⟩
        · exact ⟨⟨0, by decide⟩⟩
      have hpos := ((cycleGraph 4).induce ({v}ᶜ : Set (Fin 4))).one_le_treedepth
      have hne_one : ((cycleGraph 4).induce ({v}ᶜ : Set (Fin 4))).treedepth ≠ 1 := by
        intro h1
        have hbot := treedepth_eq_one_iff_eq_bot.mp h1
        fin_cases v <;> dsimp at hbot
        · have he : ((cycleGraph 4).induce ({(0 : Fin 4)}ᶜ : Set (Fin 4))).Adj
              ⟨1, by decide⟩ ⟨2, by decide⟩ := by decide
          rw [hbot] at he; exact he
        · have he : ((cycleGraph 4).induce ({(1 : Fin 4)}ᶜ : Set (Fin 4))).Adj
              ⟨2, by decide⟩ ⟨3, by decide⟩ := by decide
          rw [hbot] at he; exact he
        · have he : ((cycleGraph 4).induce ({(2 : Fin 4)}ᶜ : Set (Fin 4))).Adj
              ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
          rw [hbot] at he; exact he
        · have he : ((cycleGraph 4).induce ({(3 : Fin 4)}ᶜ : Set (Fin 4))).Adj
              ⟨0, by decide⟩ ⟨1, by decide⟩ := by decide
          rw [hbot] at he; exact he
      omega
    omega

/-- The alternating `Fin 2`-coloring `i ↦ i % 2` on `cycleGraph 4` is `2`-centered. -/
theorem isPCenteredColoring_cycleGraph_four_two :
    IsPCenteredColoring (cycleGraph 4) 2
      (fun i : Fin 4 ↦ (⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)) := by
  let c : Fin 4 → Fin 2 := fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩
  intro S hconn
  have hSne : S.Nonempty := Set.nonempty_coe_sort.mp hconn.nonempty
  by_cases hcard1 : S.ncard ≤ 1
  · left
    obtain ⟨v, hvS⟩ := hSne
    have hS_eq : S = {v} := by
      have hpos : 0 < S.ncard := (Set.ncard_pos).mpr ⟨v, hvS⟩
      have h1 : S.ncard = 1 := by omega
      obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h1
      have hvx : v = x := by rwa [hx, Set.mem_singleton_iff] at hvS
      exact hvx ▸ hx
    refine ⟨c v, ?_⟩
    have hinter : S ∩ c ⁻¹' {c v} = {v} := by
      rw [hS_eq]
      ext u; simp [eq_comm]
    rw [hinter, Set.ncard_singleton]
  · right
    obtain ⟨u, huS⟩ := hSne
    have hex_ne : ∃ w ∈ S, w ≠ u := by
      by_contra! hall
      have hsub : S ⊆ {u} := fun w hw ↦ hall w hw
      have hle1 := Set.ncard_le_ncard hsub (Set.finite_singleton u)
      rw [Set.ncard_singleton] at hle1
      omega
    obtain ⟨w, hwS, hwu⟩ := hex_ne
    obtain ⟨p⟩ := hconn.preconnected ⟨u, huS⟩ ⟨w, hwS⟩
    cases p with
    | nil => exact (hwu rfl).elim
    | @cons _ b _ hadj _ =>
      rcases b with ⟨b', hb'⟩
      have hadjC : (cycleGraph 4).Adj u b' := hadj
      have hne_col : c u ≠ c b' := by
        dsimp only [c]
        fin_cases u <;> fin_cases b' <;> first | exact absurd hadjC (by decide) | decide
      have hsub2 : ({c u, c b'} : Set (Fin 2)) ⊆ c '' S := by
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz'
        · exact ⟨u, huS, rfl⟩
        · rw [Set.mem_singleton_iff] at hz'
          exact ⟨b', hb', hz'.symm⟩
      calc (2 : ℕ∞) = ({c u, c b'} : Set (Fin 2)).encard := (Set.encard_pair hne_col).symm
        _ ≤ (c '' S).encard := Set.encard_le_encard hsub2

/-- The alternating `Fin 2`-coloring `i ↦ i % 2` on `cycleGraph 4` is not `3`-centered. -/
theorem not_isPCenteredColoring_cycleGraph_four_three :
    ¬ IsPCenteredColoring (cycleGraph 4) 3
      (fun i : Fin 4 ↦ (⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2)) := by
  let c : Fin 4 → Fin 2 := fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩
  intro hc3
  have hconn4 : ((cycleGraph 4).induce (Set.univ : Set (Fin 4))).Connected :=
    (connected_iff_of_iso (cycleGraph 4).induceUnivIso).mpr
      (connected_cycleGraph_add_one (n := 3))
  rcases hc3 Set.univ hconn4 with ⟨a, ha⟩ | hge3
  · fin_cases a <;> dsimp at ha
    · have hset : (Set.univ : Set (Fin 4)) ∩ c ⁻¹' {0} = {(0 : Fin 4), (2 : Fin 4)} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_preimage,
          Set.mem_singleton_iff, Set.mem_insert_iff, c]
        fin_cases x <;> decide
      rw [hset, Set.ncard_pair (by decide)] at ha
      omega
    · have hset : (Set.univ : Set (Fin 4)) ∩ c ⁻¹' {1} = {(1 : Fin 4), (3 : Fin 4)} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_preimage,
          Set.mem_singleton_iff, Set.mem_insert_iff, c]
        fin_cases x <;> decide
      rw [hset, Set.ncard_pair (by decide)] at ha
      omega
  · have hle2 : (c '' (Set.univ : Set (Fin 4))).encard ≤ 2 := by
      calc (c '' (Set.univ : Set (Fin 4))).encard
          ≤ (Set.univ : Set (Fin 2)).encard := Set.encard_le_encard (Set.subset_univ _)
        _ = 2 := by simp
    have hlt : (3 : ℕ∞) ≤ 2 := hge3.trans hle2
    exact absurd hlt (by decide)

end Separation

end PaperLib.BoundedExpansion

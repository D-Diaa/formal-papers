module

public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicSimplexCounting

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Induced Subpart Regularity Inheritance and Coordinate-Tagged Complex Lifts

Regularity inheritance tools for passing from a `t`-partite host `k`-complex `(J, P)` of part size
`m` to:

1. **Induced subpart complexes (`subpartComplex`)**: given pairwise-disjoint subparts
   `Q : Fin M → Finset V` with `Q u ⊆ P (π u)` and `#(Q u) = n ≥ α₀ * m`, `subpartComplex J Q`
   inherits both lower-level `(δ_target, d j, 1)`-regularity and top-level
   `(3 * δk / α₀ ^ k, dke, r)`-regularity along any `π`-injective part subset `S₀`, with top-level
   error loss `3 / α₀ ^ k` completely independent of the lower-level densities `d`.
2. **Coordinate-tagged lifts (`liftParts`, `liftComplex`)**: given an `M`-partite `k`-complex
   `(J, Q)` and a map `π : Fin M₂ → Fin M`, `liftComplex J Q π` on `V × Fin M₂` has pairwise
   disjoint parts `Q (π u) ×ˢ {u}` of unchanged size and preserves exact `(δ, d, r)`-regularity on
   every `π`-injective subset `S`, enabling 2-copy variance counting in `DoublePathCount` without
   shrinking or splitting parts.

## Main declarations

- `Combinatorics.subpartComplex`
- `Combinatorics.injective_of_mem_disjoint_parts`
- `Combinatorics.isPartiteComplex_subpartComplex`
- `Combinatorics.mem_canonicalPartiteCopies_subpartComplex`
- `Combinatorics.exists_deltaLow_subpartComplex_regular`
- `Combinatorics.liftParts`
- `Combinatorics.liftComplex`
- `Combinatorics.isPartiteComplex_liftComplex`
- `Combinatorics.mem_canonicalPartiteCopies_liftComplex`
- `Combinatorics.isPartitePolyadicRegular_liftComplex`
-/

@[expose] public section

open Finset

namespace Combinatorics

open TauCeti TauCeti.HypergraphComplex

/-! ### 1. Induced Subpart Complexes and Regularity Inheritance -/

section SubpartComplex

/-- The `M`-partite `k`-complex induced on subparts `Q : Fin M → Finset V` by intersecting every
level of `J : HypergraphComplex k V` with `completePartite k Q`. -/
def subpartComplex {k M : ℕ} {V : Type*} [DecidableEq V]
    (J : HypergraphComplex k V) (Q : Fin M → Finset V) : HypergraphComplex k V where
  faces j hj := J.faces j hj ∩ (completePartite k Q).faces j hj
  face_card j hj f hf := J.face_card j hj f (mem_inter.mp hf).1
  down_closed j hj f hf g hgf hgk :=
    mem_inter.mpr ⟨J.down_closed j hj f (mem_inter.mp hf).1 g hgf hgk,
      (completePartite k Q).down_closed j hj f (mem_inter.mp hf).2 g hgf hgk⟩
  empty_mem := mem_inter.mpr ⟨J.empty_mem, (completePartite k Q).empty_mem⟩

/-- Level-`j` face finset of `subpartComplex J Q`. -/
@[simp, grind =] lemma faces_subpartComplex {k M : ℕ} {V : Type*} [DecidableEq V]
    (J : HypergraphComplex k V) (Q : Fin M → Finset V) (j : ℕ) (hj : j ≤ k) :
    (subpartComplex J Q).faces j hj = J.faces j hj ∩ (completePartite k Q).faces j hj :=
  rfl

private lemma mem_faces_subpartComplex {k M : ℕ} {V : Type*} [DecidableEq V]
    {J : HypergraphComplex k V} {Q : Fin M → Finset V} {j : ℕ} {hj : j ≤ k} {f : Finset V} :
    f ∈ (subpartComplex J Q).faces j hj ↔
      f ∈ J.faces j hj ∧ f ∈ (univ.biUnion Q).powersetCard j ∧ ∀ u : Fin M, #(f ∩ Q u) ≤ 1 := by
  simp only [subpartComplex, mem_inter, mem_faces_completePartite]

private lemma partiteSupportedCliques_eq {k M : ℕ} {V : Type*} [DecidableEq V]
    (J : HypergraphComplex k V) (P : Fin M → Finset V) (S : Finset (Fin M)) (hS : #S ≤ k) :
    J.partiteSupportedCliques P S hS =
      partiteCliques P S (J.faces (#S - 1) ((Nat.sub_le #S 1).trans hS)) := by
  ext e
  rw [mem_partiteSupportedCliques, mem_partiteCliques]

/-- Any tuple `v : Fin M → V` selecting one vertex from each of a pairwise-disjoint family of parts
`Q` is globally injective. -/
theorem injective_of_mem_disjoint_parts {M : ℕ} {V : Type*} {Q : Fin M → Finset V}
    (hdisj : Pairwise fun u u' ↦ Disjoint (Q u) (Q u')) {v : Fin M → V}
    (hv : ∀ u : Fin M, v u ∈ Q u) : Function.Injective v := by
  intro u₁ u₂ hEq
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hne) (hv u₁) (hEq ▸ hv u₂)

/-- Whenever `J` is a `t`-partite complex on `P`, `Q` is pairwise disjoint, and `Q u ⊆ P (π u)` for
every `u`, `subpartComplex J Q` is an `M`-partite complex on `Q`. -/
theorem isPartiteComplex_subpartComplex {k t M : ℕ} {V : Type*} [DecidableEq V]
    {J : HypergraphComplex k V} {P : Fin t → Finset V} (hJ : J.IsPartiteComplex P)
    {π : Fin M → Fin t} {Q : Fin M → Finset V}
    (hQ_disj : Pairwise fun u u' ↦ Disjoint (Q u) (Q u'))
    (hQ_sub : ∀ u : Fin M, Q u ⊆ P (π u)) :
    (subpartComplex J Q).IsPartiteComplex Q := by
  have hcomp := isPartiteComplex_completePartite k hQ_disj
  refine isPartiteComplex_iff.mpr ⟨hQ_disj, fun j hj f hf ↦ ?_, fun h1 ↦ ?_⟩
  · exact (isPartiteComplex_iff.mp hcomp).2.1 j hj f (mem_inter.mp hf).2
  · change J.faces 1 h1 ∩ (completePartite k Q).faces 1 h1 = (univ.biUnion Q).powersetCard 1
    rw [(isPartiteComplex_iff.mp hJ).2.2 h1, (isPartiteComplex_iff.mp hcomp).2.2 h1]
    refine inter_eq_right.mpr (powersetCard_mono ?_)
    intro v hv
    rcases mem_biUnion.mp hv with ⟨u, _, hvu⟩
    exact mem_biUnion.mpr ⟨π u, mem_univ _, hQ_sub u hvu⟩

/-- Canonical partite copies of `F` in `subpartComplex J Q` over pairwise-disjoint parts `Q` are
precisely tuples `v ∈ ∏ u, Q u` sending every hyperedge of `F` into `J.faces k le_rfl`. -/
theorem mem_canonicalPartiteCopies_subpartComplex {k M : ℕ} {V : Type*} [DecidableEq V]
    {J : HypergraphComplex k V} {Q : Fin M → Finset V}
    (hQ_disj : Pairwise fun u u' ↦ Disjoint (Q u) (Q u'))
    {F : UniformHypergraph k (Fin M)} {v : Fin M → V} :
    v ∈ (subpartComplex J Q).canonicalPartiteCopies Q F ↔
      (∀ u : Fin M, v u ∈ Q u) ∧ ∀ e ∈ F.edges, e.image v ∈ J.faces k le_rfl := by
  rw [mem_canonicalPartiteCopies]
  refine and_congr_right fun hv ↦ forall₂_congr fun e he ↦ ?_
  have hv_inj : Function.Injective v := injective_of_mem_disjoint_parts hQ_disj hv
  rw [mem_faces_subpartComplex]
  refine and_iff_left ⟨mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩, fun u ↦ ?_⟩
  · rcases mem_image.mp hx with ⟨a, _, rfl⟩
    exact mem_biUnion.mpr ⟨a, mem_univ a, hv a⟩
  · rw [card_image_of_injective e hv_inj, F.edge_card e he]
  · have hsub : e.image v ∩ Q u ⊆ {v u} := by
      intro x hx
      rcases mem_inter.mp hx with ⟨hxim, hxQ⟩
      rcases mem_image.mp hxim with ⟨a, _, rfl⟩
      by_cases hau : a = u
      · subst hau
        exact mem_singleton_self _
      · exact (Finset.disjoint_left.mp (hQ_disj hau) (hv a) hxQ).elim
    exact (card_le_card hsub).trans (card_singleton _).le

private lemma inter_host_eq_inter_subpart {t M : ℕ} {V : Type*} [DecidableEq V]
    {P : Fin t → Finset V} (hP_disj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {π : Fin M → Fin t} {Q : Fin M → Finset V} (hQ_sub : ∀ u : Fin M, Q u ⊆ P (π u))
    {S : Finset (Fin M)} (hinj : Set.InjOn π (S : Set (Fin M)))
    {e : Finset V} (he : e ⊆ S.biUnion Q) {u : Fin M} (hu : u ∈ S) :
    e ∩ P (π u) = e ∩ Q u := by
  ext v
  simp only [mem_inter]
  refine ⟨fun ⟨hve, hvP⟩ ↦ ⟨hve, ?_⟩, fun ⟨hve, hvQ⟩ ↦ ⟨hve, hQ_sub u hvQ⟩⟩
  rcases mem_biUnion.mp (he hve) with ⟨u₂, hu₂S, hvQ₂⟩
  have hπeq : π u₂ = π u := by
    by_contra hne
    exact Finset.disjoint_left.mp (hP_disj hne) (hQ_sub u₂ hvQ₂) hvP
  have hueq : u₂ = u := hinj hu₂S hu hπeq
  rwa [← hueq]

private lemma partiteCliques_filter_biUnion_eq {M : ℕ} {V : Type*} [DecidableEq V]
    (Q : Fin M → Finset V) (S : Finset (Fin M)) (G : Finset (Finset V)) :
    partiteCliques Q S G = partiteCliques Q S (G.filter (· ⊆ S.biUnion Q)) := by
  refine Subset.antisymm (fun e he ↦ ?_) (PolyadicCounting.partiteCliques_mono (filter_subset _ _))
  rcases mem_partiteCliques.mp he with ⟨hep, h1, hsub⟩
  refine mem_partiteCliques.mpr ⟨hep, h1, fun f hf ↦ mem_filter.mpr ⟨hsub hf, ?_⟩⟩
  exact (mem_powersetCard.mp hf).1.trans (mem_powersetCard.mp hep).1

private lemma partiteCliques_subpart_eq_host {t M : ℕ} {V : Type*} [DecidableEq V]
    {P : Fin t → Finset V} (hP_disj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {π : Fin M → Fin t} {Q : Fin M → Finset V} (hQ_sub : ∀ u : Fin M, Q u ⊆ P (π u))
    {S : Finset (Fin M)} (hS2 : 2 ≤ #S) (hinj : Set.InjOn π (S : Set (Fin M)))
    {G' : Finset (Finset V)} (hG' : ∀ f ∈ G', f ⊆ S.biUnion Q) :
    partiteCliques Q S G' = partiteCliques P (S.image π) G' := by
  have hcardI : #(S.image π) = #S := card_image_of_injOn hinj
  ext e
  rw [mem_partiteCliques, mem_partiteCliques, hcardI]
  constructor
  · rintro ⟨hep, hcross, hsub⟩
    rcases mem_powersetCard.mp hep with ⟨heQ, hecard⟩
    refine ⟨mem_powersetCard.mpr ⟨fun v hv ↦ ?_, hecard⟩, fun i hi ↦ ?_, hsub⟩
    · rcases mem_biUnion.mp (heQ hv) with ⟨u, huS, hvQ⟩
      exact mem_biUnion.mpr ⟨π u, mem_image_of_mem π huS, hQ_sub u hvQ⟩
    · rcases mem_image.mp hi with ⟨u, huS, rfl⟩
      rw [inter_host_eq_inter_subpart hP_disj hQ_sub hinj heQ huS]
      exact hcross u huS
  · rintro ⟨hep, hcross, hsub⟩
    rcases mem_powersetCard.mp hep with ⟨_, hecard⟩
    have heQ : e ⊆ S.biUnion Q := by
      intro v hv
      have hne : (e.erase v).Nonempty := by
        rw [← card_pos, card_erase_of_mem hv, hecard]
        omega
      obtain ⟨w, hw⟩ := hne
      have hwe : w ∈ e := (mem_erase.mp hw).2
      have hvw : v ≠ w := (mem_erase.mp hw).1.symm
      have hf : e.erase w ∈ e.powersetCard (#S - 1) := by
        refine mem_powersetCard.mpr ⟨erase_subset w e, ?_⟩
        rw [card_erase_of_mem hwe, hecard]
      exact hG' (e.erase w) (hsub hf) (mem_erase.mpr ⟨hvw, hv⟩)
    refine ⟨mem_powersetCard.mpr ⟨heQ, hecard⟩, fun u huS ↦ ?_, hsub⟩
    rw [← inter_host_eq_inter_subpart hP_disj hQ_sub hinj heQ huS]
    exact hcross (π u) (mem_image_of_mem π huS)

private lemma mem_completePartite_of_mem_partiteCliques {k M : ℕ} {V : Type*} [DecidableEq V]
    {Q : Fin M → Finset V} (hQ_disj : Pairwise fun u u' ↦ Disjoint (Q u) (Q u'))
    {S : Finset (Fin M)} (hSk : #S ≤ k) {G : Finset (Finset V)} {e : Finset V}
    (he : e ∈ partiteCliques Q S G) :
    e ∈ (completePartite k Q).faces #S hSk := by
  rcases mem_partiteCliques.mp he with ⟨hep, hcross, _⟩
  rcases mem_powersetCard.mp hep with ⟨heS, hecard⟩
  refine (mem_faces_completePartite k Q #S hSk).mpr ⟨mem_powersetCard.mpr ⟨?_, hecard⟩, fun u ↦ ?_⟩
  · exact heS.trans (biUnion_subset_biUnion_of_subset_left Q (subset_univ S))
  · by_cases huS : u ∈ S
    · exact (hcross u huS).le
    · have hdisj : Disjoint e (Q u) := by
        refine Finset.disjoint_left.mpr fun v hve hvQu ↦ ?_
        rcases mem_biUnion.mp (heS hve) with ⟨u', hu'S, hvQu'⟩
        have hne : u' ≠ u := fun hEq ↦ huS (hEq ▸ hu'S)
        exact Finset.disjoint_left.mp (hQ_disj hne) hvQu' hvQu
      rw [disjoint_iff_inter_eq_empty.mp hdisj, card_empty]
      omega

private lemma isPartitePolyadicRegular_subpartComplex_of_cliques_ge {k t M : ℕ} {V : Type*}
    [DecidableEq V] {J : HypergraphComplex k V} {P : Fin t → Finset V}
    (hP_disj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {π : Fin M → Fin t} {Q : Fin M → Finset V}
    (hQ_disj : Pairwise fun u u' ↦ Disjoint (Q u) (Q u'))
    (hQ_sub : ∀ u : Fin M, Q u ⊆ P (π u))
    {S : Finset (Fin M)} (hS2 : 2 ≤ #S) (hSk : #S ≤ k) (hinj : Set.InjOn π (S : Set (Fin M)))
    (hIk : #(S.image π) ≤ k)
    {δ d α_S : ℝ} {r : ℕ} (hδ : 0 < δ) (hδα : δ ≤ α_S) (hα1 : α_S ≤ 1)
    (hK_ge : α_S * (#(J.partiteSupportedCliques P (S.image π) hIk) : ℝ) ≤
      (#((subpartComplex J Q).partiteSupportedCliques Q S hSk) : ℝ))
    (hreg : J.IsPartitePolyadicRegular P (S.image π) hIk δ d r) :
    (subpartComplex J Q).IsPartitePolyadicRegular Q S hSk (δ / α_S) d r := by
  have hα_pos : 0 < α_S := hδ.trans_le hδα
  have hcardI : #(S.image π) = #S := card_image_of_injOn hinj
  rw [isPartitePolyadicRegular_iff] at hreg ⊢
  intro Qtup hQtup hUpos hUge
  let Qtup' : Fin r → Finset (Finset V) := fun s ↦ (Qtup s).filter (· ⊆ S.biUnion Q)
  have hQtup'_sub : ∀ s, Qtup' s ⊆ J.faces (#(S.image π) - 1) ((Nat.sub_le _ 1).trans hIk) := by
    intro s f hf
    have hf_sub : f ∈ (subpartComplex J Q).faces (#S - 1) ((Nat.sub_le #S 1).trans hSk) :=
      hQtup s (mem_filter.mp hf).1
    have hfJ : f ∈ J.faces (#S - 1) ((Nat.sub_le #S 1).trans hSk) := (mem_inter.mp hf_sub).1
    rwa [PolyadicCounting.faces_eq_of_eq J (by omega : #(S.image π) - 1 = #S - 1)]
  have hcliques_eq : ∀ s : Fin r,
      partiteCliques Q S (Qtup s) = partiteCliques P (S.image π) (Qtup' s) := by
    intro s
    rw [partiteCliques_filter_biUnion_eq Q S (Qtup s)]
    exact partiteCliques_subpart_eq_host hP_disj hQ_sub hS2 hinj fun f hf ↦ (mem_filter.mp hf).2
  have hU_eq : (univ.biUnion fun s ↦ partiteCliques Q S (Qtup s)) =
      (univ.biUnion fun s ↦ partiteCliques P (S.image π) (Qtup' s)) :=
    biUnion_congr rfl fun s _ ↦ hcliques_eq s
  have hnum_eq : (subpartComplex J Q).faces #S hSk ∩
        (univ.biUnion fun s ↦ partiteCliques Q S (Qtup s)) =
      J.faces #(S.image π) hIk ∩
        (univ.biUnion fun s ↦ partiteCliques P (S.image π) (Qtup' s)) := by
    rw [← hU_eq, PolyadicCounting.faces_eq_of_eq J (hb := hSk) hcardI]
    ext e
    simp only [subpartComplex, mem_inter, mem_biUnion, mem_univ, true_and]
    refine ⟨fun ⟨⟨heJ, _⟩, hex⟩ ↦ ⟨heJ, hex⟩, fun ⟨heJ, ⟨s, hes⟩⟩ ↦ ⟨⟨heJ, ?_⟩, ⟨s, hes⟩⟩⟩
    exact mem_completePartite_of_mem_partiteCliques hQ_disj hSk hes
  rw [hnum_eq, hU_eq]
  have hUge' : δ * (#(J.partiteSupportedCliques P (S.image π) hIk) : ℝ) ≤
      (#(univ.biUnion fun s ↦ partiteCliques P (S.image π) (Qtup' s)) : ℝ) := by
    rw [← hU_eq]
    calc δ * (#(J.partiteSupportedCliques P (S.image π) hIk) : ℝ)
        = (δ / α_S) * (α_S * (#(J.partiteSupportedCliques P (S.image π) hIk) : ℝ)) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hα_pos.ne']
      _ ≤ (δ / α_S) * (#((subpartComplex J Q).partiteSupportedCliques Q S hSk) : ℝ) :=
          mul_le_mul_of_nonneg_left hK_ge (div_nonneg hδ.le hα_pos.le)
      _ ≤ (#(univ.biUnion fun s ↦ partiteCliques Q S (Qtup s)) : ℝ) := hUge
  have hb := hreg Qtup' hQtup'_sub (hU_eq ▸ hUpos) hUge'
  exact hb.trans ((le_div_iff₀ hα_pos).mpr (by nlinarith))

private lemma card_partiteSupportedCliques_two {k M : ℕ} {V : Type*} [DecidableEq V]
    {J : HypergraphComplex k V} {P : Fin M → Finset V} (hJ : J.IsPartiteComplex P)
    {S : Finset (Fin M)} (hS2 : #S = 2) (hSk : #S ≤ k) {n : ℕ}
    (hn : ∀ u ∈ S, #(P u) = n) :
    #(J.partiteSupportedCliques P S hSk) = n ^ 2 := by
  have hdisj : Pairwise fun u u' ↦ Disjoint (P u) (P u') := (isPartiteComplex_iff.mp hJ).1
  have hfaces1 : J.faces 1 (by omega) = (univ.biUnion P).powersetCard 1 :=
    (isPartiteComplex_iff.mp hJ).2.2 (by omega)
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hS2
  have haS : a ∈ ({a, b} : Finset (Fin M)) := mem_insert_self a {b}
  have hbS : b ∈ ({a, b} : Finset (Fin M)) := mem_insert_of_mem (mem_singleton_self b)
  have hdisj_ab : Disjoint (P a) (P b) := hdisj hab
  have hbij : #(P a ×ˢ P b) = #(J.partiteSupportedCliques P {a, b} hSk) := by
    refine card_bij (fun (p : V × V) _ ↦ ({p.1, p.2} : Finset V)) ?_ ?_ ?_
    · intro p hp
      rcases mem_product.mp hp with ⟨hpa, hpb⟩
      have hp_ne : p.1 ≠ p.2 := fun hEq ↦ Finset.disjoint_left.mp hdisj_ab hpa (hEq ▸ hpb)
      have hcard_p : #({p.1, p.2} : Finset V) = #{a, b} := by
        rw [card_pair hp_ne, card_pair hab]
      refine mem_partiteSupportedCliques.mpr ⟨mem_powersetCard.mpr ⟨fun v hv ↦ ?_, hcard_p⟩,
        fun u hu ↦ ?_, fun f hf ↦ ?_⟩
      · rcases mem_insert.mp hv with rfl | hv'
        · exact mem_biUnion.mpr ⟨a, haS, hpa⟩
        · rw [mem_singleton.mp hv']
          exact mem_biUnion.mpr ⟨b, hbS, hpb⟩
      · rcases mem_insert.mp hu with rfl | hu'
        · have hnot : p.2 ∉ P u := Finset.disjoint_left.mp hdisj_ab.symm hpb
          rw [insert_inter_of_mem hpa, singleton_inter_of_notMem hnot]
          exact card_singleton p.1
        · rw [mem_singleton.mp hu']
          have hnot : p.1 ∉ P b := Finset.disjoint_left.mp hdisj_ab hpa
          rw [insert_inter_of_notMem hnot, singleton_inter_of_mem hpb]
          exact card_singleton p.2
      · rw [PolyadicCounting.faces_eq_of_eq J (hb := by omega)
            (by rw [card_pair hab] : #{a, b} - 1 = 1), hfaces1]
        rcases mem_powersetCard.mp hf with ⟨hfsub, hfcard⟩
        rw [card_pair hab] at hfcard
        refine mem_powersetCard.mpr ⟨fun v hv ↦ ?_, hfcard⟩
        rcases mem_insert.mp (hfsub hv) with rfl | hv'
        · exact mem_biUnion.mpr ⟨a, mem_univ a, hpa⟩
        · rw [mem_singleton.mp hv']
          exact mem_biUnion.mpr ⟨b, mem_univ b, hpb⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hEq' : ({p₁.1, p₁.2} : Finset V) = {p₂.1, p₂.2} := hEq
      rcases mem_product.mp hp₁ with ⟨ha₁, hb₁⟩
      rcases mem_product.mp hp₂ with ⟨ha₂, hb₂⟩
      have h1 : p₁.1 = p₂.1 := by
        have hmem : p₁.1 ∈ ({p₂.1, p₂.2} : Finset V) := hEq' ▸ mem_insert_self p₁.1 {p₁.2}
        rcases mem_insert.mp hmem with h | h
        · exact h
        · exact (Finset.disjoint_left.mp hdisj_ab ha₁ (mem_singleton.mp h ▸ hb₂)).elim
      have h2 : p₁.2 = p₂.2 := by
        have hmem : p₁.2 ∈ ({p₂.1, p₂.2} : Finset V) :=
          hEq' ▸ mem_insert_of_mem (mem_singleton_self p₁.2)
        rcases mem_insert.mp hmem with h | h
        · exact (Finset.disjoint_left.mp hdisj_ab ha₂ (h ▸ hb₁)).elim
        · exact mem_singleton.mp h
      exact Prod.ext h1 h2
    · intro e he
      rcases mem_partiteSupportedCliques.mp he with ⟨hep, hcross, _⟩
      obtain ⟨x, hx⟩ := card_eq_one.mp (hcross a haS)
      obtain ⟨y, hy⟩ := card_eq_one.mp (hcross b hbS)
      have hxa : x ∈ e ∧ x ∈ P a := mem_inter.mp (hx ▸ mem_singleton_self x)
      have hyb : y ∈ e ∧ y ∈ P b := mem_inter.mp (hy ▸ mem_singleton_self y)
      have hxy : x ≠ y := fun hEq ↦ Finset.disjoint_left.mp hdisj_ab hxa.2 (hEq ▸ hyb.2)
      have hsub_e : ({x, y} : Finset V) ⊆ e :=
        insert_subset hxa.1 (singleton_subset_iff.mpr hyb.1)
      have heq_e : ({x, y} : Finset V) = e := by
        refine eq_of_subset_of_card_le hsub_e ?_
        rw [(mem_powersetCard.mp hep).2, card_pair hab, card_pair hxy]
      exact ⟨(x, y), mem_product.mpr ⟨hxa.2, hyb.2⟩, heq_e⟩
  rw [← hbij, card_product, hn a haS, hn b hbS, sq]

private def truncateRank {k r : ℕ} {V : Type*} (J : HypergraphComplex k V) (hr : r ≤ k) :
    HypergraphComplex r V where
  faces j hj := J.faces j (hj.trans hr)
  face_card j hj := J.face_card j (hj.trans hr)
  down_closed j hj s hs t hts htr :=
    J.down_closed j (hj.trans hr) s hs t hts (htr.trans hr)
  empty_mem := J.empty_mem

private lemma isPartitePolyadicRegular_reindex_eq {r M j : ℕ} {V : Type*} [DecidableEq V]
    {J : HypergraphComplex r V} {P : Fin M → Finset V}
    (hP_disj : Pairwise fun i i' ↦ Disjoint (P i) (P i'))
    {πS : Fin j → Fin M} (hinj_all : Function.Injective πS)
    {T : Finset (Fin j)} (hT2 : 2 ≤ #T) (hTr : #T ≤ r)
    {ε d : ℝ}
    (hreg : J.IsPartitePolyadicRegular P (T.image πS)
      ((card_image_of_injective T hinj_all).symm ▸ hTr) ε d 1) :
    (subpartComplex J (fun a ↦ P (πS a))).IsPartitePolyadicRegular (fun a ↦ P (πS a))
      T hTr ε d 1 := by
  set P_S : Fin j → Finset V := fun a ↦ P (πS a)
  have hPS_disj : Pairwise fun a b : Fin j ↦ Disjoint (P_S a) (P_S b) :=
    fun _ _ hne ↦ hP_disj fun h ↦ hne (hinj_all h)
  have hinj_T : Set.InjOn πS (T : Set (Fin j)) := hinj_all.injOn
  have hTimg_c : #(T.image πS) = #T := card_image_of_injective T hinj_all
  have hK_eq : (subpartComplex J P_S).partiteSupportedCliques P_S T hTr =
      J.partiteSupportedCliques P (T.image πS) (hTimg_c ▸ hTr) := by
    rw [partiteSupportedCliques_eq, partiteSupportedCliques_eq]
    rw [partiteCliques_filter_biUnion_eq P_S T _]
    rw [partiteCliques_subpart_eq_host hP_disj (fun _ ↦ Subset.rfl) hT2 hinj_T
      (fun _ hf ↦ (mem_filter.mp hf).2)]
    ext e
    rw [mem_partiteCliques, mem_partiteCliques]
    refine and_congr_right fun hep ↦ and_congr_right fun hcross ↦ ?_
    constructor
    · intro hsub f hf
      have hf1 := (mem_inter.mp (mem_filter.mp (hsub hf)).1).1
      rwa [PolyadicCounting.faces_eq_of_eq J (by omega : #(T.image πS) - 1 = #T - 1)]
    · intro hsub f hf
      have hsub_e : e ⊆ T.biUnion P_S := by
        intro v hv
        rcases mem_biUnion.mp ((mem_powersetCard.mp hep).1 hv) with ⟨i, hi, hvP⟩
        rcases mem_image.mp hi with ⟨a, haT, rfl⟩
        exact mem_biUnion.mpr ⟨a, haT, hvP⟩
      have hf_T : f ⊆ T.biUnion P_S := (mem_powersetCard.mp hf).1.trans hsub_e
      have hf_univ : f ⊆ (univ : Finset (Fin j)).biUnion P_S :=
        hf_T.trans (biUnion_subset_biUnion_of_subset_left P_S (subset_univ T))
      have hfJ : f ∈ J.faces (#T - 1) ((Nat.sub_le #T 1).trans hTr) := by
        have h := hsub hf
        rwa [PolyadicCounting.faces_eq_of_eq J (by omega : #T - 1 = #(T.image πS) - 1)]
      refine mem_filter.mpr ⟨mem_inter.mpr ⟨hfJ, ?_⟩, hf_T⟩
      refine (mem_faces_completePartite r P_S (#T - 1) ((Nat.sub_le #T 1).trans hTr)).mpr
        ⟨mem_powersetCard.mpr ⟨hf_univ, by rw [(mem_powersetCard.mp hf).2, hTimg_c]⟩, fun a ↦ ?_⟩
      by_cases haT : a ∈ T
      · calc #(f ∩ P_S a) ≤ #(e ∩ P (πS a)) :=
              card_le_card (inter_subset_inter (mem_powersetCard.mp hf).1 Subset.rfl)
          _ = 1 := hcross (πS a) (mem_image_of_mem πS haT)
      · have hdisj_f : Disjoint f (P_S a) := by
          refine Finset.disjoint_left.mpr fun v hvf hvPa ↦ ?_
          rcases mem_biUnion.mp (hf_T hvf) with ⟨b, hbT, hvPb⟩
          have hne : b ≠ a := fun hEq ↦ haT (hEq ▸ hbT)
          exact Finset.disjoint_left.mp (hPS_disj hne) hvPb hvPa
        rw [disjoint_iff_inter_eq_empty.mp hdisj_f, card_empty]
        omega
  rw [isPartitePolyadicRegular_iff] at hreg ⊢
  intro Qtup hQtup hUpos hUge
  let Qtup' : Fin 1 → Finset (Finset V) := fun s ↦ (Qtup s).filter (· ⊆ T.biUnion P_S)
  have hQtup'_sub : ∀ s, Qtup' s ⊆ J.faces (#(T.image πS) - 1)
      ((Nat.sub_le _ 1).trans (hTimg_c ▸ hTr)) := by
    intro s f hf
    have hf1 := (mem_inter.mp (hQtup s (mem_filter.mp hf).1)).1
    rwa [PolyadicCounting.faces_eq_of_eq J (by omega : #(T.image πS) - 1 = #T - 1)]
  have hU_eq : (univ.biUnion fun s ↦ partiteCliques P_S T (Qtup s)) =
      (univ.biUnion fun s ↦ partiteCliques P (T.image πS) (Qtup' s)) := by
    refine biUnion_congr rfl fun s _ ↦ ?_
    rw [partiteCliques_filter_biUnion_eq P_S T (Qtup s)]
    exact partiteCliques_subpart_eq_host hP_disj (fun _ ↦ Subset.rfl) hT2 hinj_T
      fun _ hf ↦ (mem_filter.mp hf).2
  have hnum_eq : (subpartComplex J P_S).faces #T hTr ∩
        (univ.biUnion fun s ↦ partiteCliques P_S T (Qtup s)) =
      J.faces #(T.image πS) (hTimg_c ▸ hTr) ∩
        (univ.biUnion fun s ↦ partiteCliques P (T.image πS) (Qtup' s)) := by
    rw [← hU_eq, PolyadicCounting.faces_eq_of_eq J (hb := hTr) hTimg_c]
    ext e
    simp only [subpartComplex, mem_inter, mem_biUnion, mem_univ, true_and]
    refine ⟨fun ⟨⟨heJ, _⟩, hex⟩ ↦ ⟨heJ, hex⟩, fun ⟨heJ, ⟨s, hes⟩⟩ ↦ ⟨⟨heJ, ?_⟩, ⟨s, hes⟩⟩⟩
    exact mem_completePartite_of_mem_partiteCliques hPS_disj hTr hes
  rw [hnum_eq, hU_eq]
  rw [hK_eq, hU_eq] at hUge
  exact hreg Qtup' hQtup'_sub (hU_eq ▸ hUpos) hUge

private lemma abs_card_partiteSupportedCliques_sub_le.{u} {k M j n : ℕ} {V : Type u}
    [DecidableEq V] (hj3 : 3 ≤ j) (hjk : j ≤ k) {J : HypergraphComplex k V}
    {P : Fin M → Finset V} (hJ : J.IsPartiteComplex P) (hn : ∀ u ∈ (univ : Finset (Fin M)), True)
    {S : Finset (Fin M)} (hSc : #S = j) (hSk : #S ≤ k) (hnS : ∀ u ∈ S, #(P u) = n)
    {ε : ℝ} {d : ℕ → ℝ}
    (hcount : ∀ {P_S : Fin j → Finset V} {J_S : HypergraphComplex (j - 1) V},
      J_S.IsPartiteComplex P_S →
      (∀ u (hu : u ∈ Icc 2 (j - 1)), ∀ T (hT : T ∈ (univ : Finset (Fin j)).powersetCard u),
        J_S.IsPartitePolyadicRegular P_S T ((mem_powersetCard.mp hT).2.le.trans (mem_Icc.mp hu).2)
          ε (d u) 1) →
      |(#(J_S.simplexCliques P_S) : ℝ) -
        (∏ a : Fin j, (#(P_S a) : ℝ)) * (∏ u ∈ Icc 2 (j - 1), (d u) ^ (j.choose u))| ≤
        (1 / 2) * ((∏ a : Fin j, (#(P_S a) : ℝ)) *
          (∏ u ∈ Icc 2 (j - 1), (d u) ^ (j.choose u))))
    (hreg : ∀ u ∈ Icc 2 (j - 1), ∀ U ⊆ S, #U = u → ∀ hUk : #U ≤ k,
      J.IsPartitePolyadicRegular P U hUk ε (d u) 1) :
    |(#(J.partiteSupportedCliques P S hSk) : ℝ) -
      (n : ℝ) ^ j * (∏ u ∈ Icc 2 (j - 1), (d u) ^ (j.choose u))| ≤
      (1 / 2) * ((n : ℝ) ^ j * (∏ u ∈ Icc 2 (j - 1), (d u) ^ (j.choose u))) := by
  classical
  let _ := hn
  let eS : Fin j ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc])).symm
  let πS : Fin j → Fin M := fun a ↦ (eS a).1
  let P_S : Fin j → Finset V := fun a ↦ P (πS a)
  have hP_disj : Pairwise fun i i' ↦ Disjoint (P i) (P i') := (isPartiteComplex_iff.mp hJ).1
  have hinj_πS : Function.Injective πS := fun _ _ hEq ↦ eS.injective (Subtype.ext hEq)
  have hPS_disj : Pairwise fun a b : Fin j ↦ Disjoint (P_S a) (P_S b) :=
    fun _ _ hne ↦ hP_disj fun h ↦ hne (hinj_πS h)
  have hJ_trunc : (truncateRank J (by omega : j - 1 ≤ k)).IsPartiteComplex P := by
    obtain ⟨hd, hf, h1⟩ := isPartiteComplex_iff.mp hJ
    exact isPartiteComplex_iff.mpr ⟨hd, fun u hu ↦ hf u (hu.trans (by omega)),
      fun h1' ↦ h1 (by omega)⟩
  let J_S : HypergraphComplex (j - 1) V :=
    subpartComplex (truncateRank J (by omega : j - 1 ≤ k)) P_S
  have hJS_part : J_S.IsPartiteComplex P_S :=
    isPartiteComplex_subpartComplex hJ_trunc hPS_disj (fun _ ↦ Subset.rfl)
  have himg_univ : (univ : Finset (Fin j)).image πS = S := by
    ext x
    simp only [mem_image, mem_univ, true_and, πS]
    exact ⟨fun ⟨a, hEq⟩ ↦ hEq ▸ (eS a).2, fun hx ↦ ⟨eS.symm ⟨x, hx⟩, by simp⟩⟩
  have hcliques_same : J_S.simplexCliques P_S = J.partiteSupportedCliques P S hSk := by
    have h1 : J_S.simplexCliques P_S = partiteCliques P_S univ (J_S.faces (j - 1) le_rfl) := by
      cases j with
      | zero => omega
      | succ m => exact simplexCliques_eq_partiteCliques_univ J_S P_S
    rw [h1, partiteCliques_filter_biUnion_eq P_S univ (J_S.faces (j - 1) le_rfl)]
    have hcard_univ : 2 ≤ #(univ : Finset (Fin j)) := by
      rw [card_univ, Fintype.card_fin]
      omega
    rw [partiteCliques_subpart_eq_host hP_disj (fun _ ↦ Subset.rfl) hcard_univ hinj_πS.injOn
      (fun _ hf ↦ (mem_filter.mp hf).2), himg_univ]
    ext e
    rw [mem_partiteCliques, mem_partiteSupportedCliques]
    refine and_congr_right fun hep ↦ and_congr_right fun hcross ↦ ?_
    constructor
    · intro hsub f hf
      have hf' := hsub hf
      have hfJ : f ∈ (truncateRank J (by omega : j - 1 ≤ k)).faces (j - 1) le_rfl :=
        (mem_inter.mp (mem_filter.mp hf').1).1
      change f ∈ J.faces (j - 1) _ at hfJ
      rwa [PolyadicCounting.faces_eq_of_eq J (by omega : #S - 1 = j - 1)]
    · intro hsub f hf
      have hf_card : #f = j - 1 := by rw [(mem_powersetCard.mp hf).2, hSc]
      have hf_subS : f ⊆ (univ : Finset (Fin j)).biUnion P_S := by
        have he_sub : e ⊆ S.biUnion P := (mem_powersetCard.mp hep).1
        rw [← himg_univ] at he_sub
        refine (mem_powersetCard.mp hf).1.trans (he_sub.trans ?_)
        intro v hv
        rcases mem_biUnion.mp hv with ⟨i, hi, hvP⟩
        rcases mem_image.mp hi with ⟨a, _, rfl⟩
        exact mem_biUnion.mpr ⟨a, mem_univ a, hvP⟩
      have hf_J : f ∈ J.faces (j - 1) (by omega) := by
        have h := hsub hf
        rwa [PolyadicCounting.faces_eq_of_eq J (by omega : j - 1 = #S - 1)]
      refine mem_filter.mpr ⟨mem_inter.mpr ⟨hf_J, ?_⟩, hf_subS⟩
      refine (mem_faces_completePartite (j - 1) P_S (j - 1) le_rfl).mpr
        ⟨mem_powersetCard.mpr ⟨hf_subS, hf_card⟩, fun a ↦ ?_⟩
      calc #(f ∩ P_S a) ≤ #(e ∩ P (πS a)) :=
            card_le_card (inter_subset_inter (mem_powersetCard.mp hf).1 Subset.rfl)
        _ = 1 := hcross (πS a) (eS a).2
  have hJS_reg : ∀ u (hu : u ∈ Icc 2 (j - 1)),
      ∀ T (hT : T ∈ (univ : Finset (Fin j)).powersetCard u),
      J_S.IsPartitePolyadicRegular P_S T
        ((mem_powersetCard.mp hT).2.le.trans (mem_Icc.mp hu).2) ε (d u) 1 := by
    intro u hu T hT
    have hTc : #T = u := (mem_powersetCard.mp hT).2
    have hu2 : 2 ≤ u := (mem_Icc.mp hu).1
    have huj : u ≤ j - 1 := (mem_Icc.mp hu).2
    have hTS : T.image πS ⊆ S := by
      rw [← himg_univ]
      exact image_subset_image (subset_univ T)
    have hTimg_c : #(T.image πS) = u := by rw [card_image_of_injective T hinj_πS, hTc]
    have hreg_u := hreg u hu (T.image πS) hTS hTimg_c (by omega)
    have hreg_trunc : (truncateRank J (by omega : j - 1 ≤ k)).IsPartitePolyadicRegular P
        (T.image πS) (by omega) ε (d u) 1 := by
      rw [isPartitePolyadicRegular_iff] at hreg_u ⊢
      intro Qtup hQtup hpos hge
      have hK_tr : (truncateRank J (by omega : j - 1 ≤ k)).partiteSupportedCliques P
          (T.image πS) (by omega) = J.partiteSupportedCliques P (T.image πS) (by omega) := by
        ext e
        simp [truncateRank]
      rw [hK_tr] at hge
      exact hreg_u Qtup hQtup hpos hge
    exact isPartitePolyadicRegular_reindex_eq hP_disj hinj_πS (by omega) (by omega) hreg_trunc
  have hprod_P : (∏ a : Fin j, (#(P_S a) : ℝ)) = (n : ℝ) ^ j := by
    have hcard_a : ∀ a : Fin j, (#(P_S a) : ℝ) = (n : ℝ) := fun a ↦ by
      exact_mod_cast hnS (πS a) (eS a).2
    rw [prod_congr rfl fun a _ ↦ hcard_a a, prod_const, card_univ, Fintype.card_fin]
  rw [← hcliques_same, ← hprod_P]
  exact hcount hJS_part hJS_reg

/-- **Subpart regularity inheritance**: for every `2 ≤ k`, subpart fraction `α₀ ∈ (0, 1]`, target
lower-level error `δ_target > 0`, and lower-level density vector `d : ℕ → ℝ` (`d u ∈ (0, 1]` for
`2 ≤ u ≤ k - 1`), there exists `δ_in ∈ (0, 1]` such that for any `t`-partite host `k`-complex
`(J, P)` of part size `m` and any pairwise-disjoint subparts `Q : Fin M → Finset V`
(`Q u ⊆ P (π u)`, `#(Q u) = n ≥ α₀ * m`, `1 ≤ n`), along every `π`-injective subset `S₀`:
1. `(δ_in, d j, 1)`-regularity on `S₀.image π` implies `(δ_target, d j, 1)`-regularity of
   `subpartComplex J Q` on `S₀` for all `2 ≤ j ≤ k - 1`;
2. when `#S₀ = k`, `(δk, dke, r)`-regularity on `S₀.image π` (`0 < δk ≤ (1/3) * α₀ ^ k`) implies
   `(3 * δk / α₀ ^ k, dke, r)`-regularity of `subpartComplex J Q` on `S₀`. -/
theorem exists_deltaLow_subpartComplex_regular.{u} {k : ℕ} (hk : 2 ≤ k)
    {α₀ δ_target : ℝ} (hα₀ : 0 < α₀) (hα1 : α₀ ≤ 1) (hδ_t : 0 < δ_target)
    (d : ℕ → ℝ) (hd : ∀ u ∈ Icc 2 (k - 1), 0 < d u ∧ d u ≤ 1) :
    ∃ δ_in : ℝ, 0 < δ_in ∧ δ_in ≤ 1 ∧
      ∀ {V : Type u} [DecidableEq V] {t M m n : ℕ}
        {J : HypergraphComplex k V} {P : Fin t → Finset V}
        {π : Fin M → Fin t} {Q : Fin M → Finset V},
        J.IsPartiteComplex P → (∀ i : Fin t, #(P i) = m) →
        Pairwise (fun u u' ↦ Disjoint (Q u) (Q u')) →
        (∀ u : Fin M, Q u ⊆ P (π u)) → (∀ u : Fin M, #(Q u) = n) →
        1 ≤ n → α₀ * (m : ℝ) ≤ (n : ℝ) →
        ∀ {S₀ : Finset (Fin M)} (hinj₀ : Set.InjOn π (S₀ : Set (Fin M))),
        (∀ j ∈ Icc 2 (k - 1), ∀ U ⊆ S₀.image π, #U = j →
          ∀ hUk : #U ≤ k, J.IsPartitePolyadicRegular P U hUk δ_in (d j) 1) →
        (∀ j ∈ Icc 2 (k - 1), ∀ S ⊆ S₀, #S = j →
          ∀ hSk : #S ≤ k, (subpartComplex J Q).IsPartitePolyadicRegular Q S hSk δ_target (d j) 1) ∧
        (∀ (hS₀ : #S₀ = k) {δk dke : ℝ} {r : ℕ},
          0 < δk → δk ≤ (1 / 3) * α₀ ^ k →
          J.IsPartitePolyadicRegular P (S₀.image π)
            (by rw [card_image_of_injOn hinj₀, hS₀]) δk dke r →
          (subpartComplex J Q).IsPartitePolyadicRegular Q S₀ hS₀.le (3 * δk / α₀ ^ k) dke r) := by
  classical
  let d₀ : ℝ :=
    if hk3 : 3 ≤ k then
      (Icc 2 (k - 1)).inf' ⟨2, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ d
    else 1
  have hd₀_pos : 0 < d₀ := by
    dsimp [d₀]
    split_ifs with hk3
    · exact (lt_inf'_iff _).mpr fun u hu ↦ (hd u hu).1
    · exact zero_lt_one
  have hd_ge_d₀ : ∀ u ∈ Icc 2 (k - 1), d₀ ≤ d u ∧ d u ≤ 1 := by
    intro u hu
    refine ⟨?_, (hd u hu).2⟩
    dsimp [d₀]
    split_ifs with hk3
    · exact inf'_le d hu
    · obtain ⟨hu2, huk⟩ := mem_Icc.mp hu
      omega
  have hex_cnt : ∀ j : ℕ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      (3 ≤ j → j ≤ k →
        ∀ {V : Type u} [DecidableEq V] {J_S : HypergraphComplex (j - 1) V}
          {P_S : Fin j → Finset V},
          J_S.IsPartiteComplex P_S →
          ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ →
          (∀ u (hu : u ∈ Icc 2 (j - 1)), ∀ T (hT : T ∈ (univ : Finset (Fin j)).powersetCard u),
            J_S.IsPartitePolyadicRegular P_S T
              ((mem_powersetCard.mp hT).2.le.trans (mem_Icc.mp hu).2) ε (d u) 1) →
          |(#(J_S.simplexCliques P_S) : ℝ) -
            (∏ a : Fin j, (#(P_S a) : ℝ)) * (∏ u ∈ Icc 2 (j - 1), (d u) ^ (j.choose u))| ≤
            (1 / 2) * ((∏ a : Fin j, (#(P_S a) : ℝ)) *
              (∏ u ∈ Icc 2 (j - 1), (d u) ^ (j.choose u)))) := by
    intro j
    by_cases hj : 3 ≤ j ∧ j ≤ k
    · obtain ⟨ε₀, hε₀_pos, hε₀_le1, hmain⟩ :=
        exists_eps_simplex_counting_uniform.{u} (k := j - 1) (ℓ := j) (by omega) (by omega)
          (by norm_num : (0 : ℝ) < 1 / 2) hd₀_pos
      refine ⟨ε₀, hε₀_pos, hε₀_le1, fun _ _ V _ J_S P_S hpart ε hε0 hε_le hreg ↦ ?_⟩
      exact hmain hpart hε0 hε_le
        (fun u hu ↦ hd_ge_d₀ u (mem_Icc.mpr
          ⟨(mem_Icc.mp hu).1, (mem_Icc.mp hu).2.trans (Nat.sub_le_sub_right hj.2 1)⟩))
        hreg
    · refine ⟨1, zero_lt_one, le_rfl, fun hj3 hjk ↦ (hj ⟨hj3, hjk⟩).elim⟩
  choose ε_cnt hε_cnt using hex_cnt
  let ε_min : ℝ :=
    if hk3 : 3 ≤ k then (Icc 3 k).inf' ⟨3, mem_Icc.mpr ⟨le_rfl, hk3⟩⟩ ε_cnt else 1
  have hε_min_pos : 0 < ε_min := by
    dsimp [ε_min]
    split_ifs with hk3
    · exact (lt_inf'_iff _).mpr fun j _ ↦ (hε_cnt j).1
    · exact zero_lt_one
  have hε_min_le1 : ε_min ≤ 1 := by
    dsimp [ε_min]
    split_ifs with hk3
    · exact (inf'_le ε_cnt (mem_Icc.mpr ⟨le_rfl, hk3⟩)).trans (hε_cnt 3).2.1
    · exact le_rfl
  let α_k : ℝ := (1 / 3) * α₀ ^ k
  have hαk_pos : 0 < α_k := by positivity
  have hαk_le1 : α_k ≤ 1 := by
    dsimp [α_k]
    have hpow1 : α₀ ^ k ≤ 1 := pow_le_one₀ hα₀.le hα1
    linarith
  let δ_in : ℝ := min (α_k * ε_min) (α_k * δ_target)
  have hδ_in_pos : 0 < δ_in := lt_min (by positivity) (by positivity)
  have hδ_in_le_αk : δ_in ≤ α_k := by
    calc δ_in ≤ α_k * ε_min := min_le_left _ _
      _ ≤ α_k * 1 := mul_le_mul_of_nonneg_left hε_min_le1 hαk_pos.le
      _ = α_k := mul_one _
  have hδ_in_le1 : δ_in ≤ 1 := hδ_in_le_αk.trans hαk_le1
  have hdiv_le_εmin : δ_in / α_k ≤ ε_min := by
    rw [div_le_iff₀ hαk_pos]
    calc δ_in ≤ α_k * ε_min := min_le_left _ _
      _ = ε_min * α_k := mul_comm _ _
  have hdiv_le_target : δ_in / α_k ≤ δ_target := by
    rw [div_le_iff₀ hαk_pos]
    calc δ_in ≤ α_k * δ_target := min_le_right _ _
      _ = δ_target * α_k := mul_comm _ _
  refine ⟨δ_in, hδ_in_pos, hδ_in_le1, ?_⟩
  intro V _ t M m n J P π Q hJ hm hQ_disj hQ_sub hn hn1 hαm S₀ hinj₀ hlow_P
  have hP_disj : Pairwise fun i i' ↦ Disjoint (P i) (P i') := (isPartiteComplex_iff.mp hJ).1
  have hJQ_part : (subpartComplex J Q).IsPartiteComplex Q :=
    isPartiteComplex_subpartComplex hJ hQ_disj hQ_sub
  have hcliques_ratio : ∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ S ⊆ S₀, #S = j →
      ∀ (hSk : #S ≤ k) (hIk : #(S.image π) ≤ k),
      α_k * (#(J.partiteSupportedCliques P (S.image π) hIk) : ℝ) ≤
        (#((subpartComplex J Q).partiteSupportedCliques Q S hSk) : ℝ) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj2 hjk S hSS₀ hSc hSk hIk
      have hinj_S : Set.InjOn π (S : Set (Fin M)) := hinj₀.mono hSS₀
      by_cases hj3 : 3 ≤ j
      · have hεmin_le_j : ε_min ≤ ε_cnt j := by
          have hk3 : 3 ≤ k := hj3.trans hjk
          dsimp [ε_min]
          simp only [hk3, ↓reduceDIte]
          exact inf'_le ε_cnt (mem_Icc.mpr ⟨hj3, hjk⟩)
        have hδin_le_cnt : δ_in ≤ ε_cnt j := by
          have h1 : δ_in ≤ δ_in / α_k :=
            (le_div_iff₀ hαk_pos).mpr (mul_le_of_le_one_right hδ_in_pos.le hαk_le1)
          exact h1.trans (hdiv_le_εmin.trans hεmin_le_j)
        have hdiv_le_cnt : δ_in / α_k ≤ ε_cnt j := hdiv_le_εmin.trans hεmin_le_j
        have hP_cnt := abs_card_partiteSupportedCliques_sub_le.{u} hj3 hjk hJ
          (fun _ _ ↦ trivial) (S := S.image π) (n := m)
          (by rw [card_image_of_injOn hinj_S, hSc]) hIk (fun i _ ↦ hm i)
          (ε := δ_in) (d := d)
          (fun hJS_p hJS_r ↦ (hε_cnt j).2.2 hj3 hjk hJS_p hδ_in_pos.le hδin_le_cnt hJS_r)
          (fun u hu U hU hUc hUk ↦
            hlow_P u (mem_Icc.mpr
              ⟨(mem_Icc.mp hu).1, (mem_Icc.mp hu).2.trans (Nat.sub_le_sub_right hjk 1)⟩)
              U (hU.trans (image_subset_image hSS₀)) hUc hUk)
        have hQ_low : ∀ u ∈ Icc 2 (j - 1), ∀ T ⊆ S, #T = u → ∀ hTk : #T ≤ k,
            (subpartComplex J Q).IsPartitePolyadicRegular Q T hTk (δ_in / α_k) (d u) 1 := by
          intro u hu T hTS hTc hTk
          have hu2 : 2 ≤ u := (mem_Icc.mp hu).1
          have huj : u ≤ j - 1 := (mem_Icc.mp hu).2
          have hinj_T : Set.InjOn π (T : Set (Fin M)) := hinj_S.mono hTS
          have hTimg_k : #(T.image π) ≤ k := by
            rw [card_image_of_injOn hinj_T]
            exact hTk
          have hrat_T := ih u (by omega) hu2 (by omega) T (hTS.trans hSS₀) hTc hTk hTimg_k
          refine isPartitePolyadicRegular_subpartComplex_of_cliques_ge hP_disj hQ_disj hQ_sub
            (by omega) hTk hinj_T hTimg_k hδ_in_pos hδ_in_le_αk hαk_le1 hrat_T ?_
          exact hlow_P u (mem_Icc.mpr ⟨hu2, by omega⟩) (T.image π)
            (image_subset_image (hTS.trans hSS₀))
            (by rw [card_image_of_injOn hinj_T, hTc]) hTimg_k
        have hQ_cnt := abs_card_partiteSupportedCliques_sub_le.{u} hj3 hjk hJQ_part
          (fun _ _ ↦ trivial) (S := S) (n := n) hSc hSk (fun u _ ↦ hn u)
          (ε := δ_in / α_k) (d := d)
          (fun hJS_p hJS_r ↦ (hε_cnt j).2.2 hj3 hjk hJS_p (by positivity) hdiv_le_cnt hJS_r)
          hQ_low
        set D_j : ℝ := ∏ u ∈ Icc 2 (j - 1), (d u) ^ (j.choose u)
        have hDj_nonneg : 0 ≤ D_j :=
          prod_nonneg fun u hu ↦ pow_nonneg (hd u (mem_Icc.mpr
            ⟨(mem_Icc.mp hu).1, (mem_Icc.mp hu).2.trans (Nat.sub_le_sub_right hjk 1)⟩)).1.le _
        have hKP_le : (#(J.partiteSupportedCliques P (S.image π) hIk) : ℝ) ≤
            (3 / 2) * ((m : ℝ) ^ j * D_j) := by
          linarith [(abs_le.mp hP_cnt).2]
        have hKQ_ge : (1 / 2) * ((n : ℝ) ^ j * D_j) ≤
            (#((subpartComplex J Q).partiteSupportedCliques Q S hSk) : ℝ) := by
          linarith [(abs_le.mp hQ_cnt).1]
        have hpow_αm : α₀ ^ j * (m : ℝ) ^ j ≤ (n : ℝ) ^ j := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hαm j
        have hpow_kj : α₀ ^ k ≤ α₀ ^ j := pow_le_pow_of_le_one hα₀.le hα1 hjk
        calc α_k * (#(J.partiteSupportedCliques P (S.image π) hIk) : ℝ)
            ≤ ((1 / 3) * α₀ ^ k) * ((3 / 2) * ((m : ℝ) ^ j * D_j)) :=
              mul_le_mul_of_nonneg_left hKP_le hαk_pos.le
          _ = (1 / 2) * (α₀ ^ k * (m : ℝ) ^ j * D_j) := by ring
          _ ≤ (1 / 2) * (α₀ ^ j * (m : ℝ) ^ j * D_j) := by
              have hmD : 0 ≤ (m : ℝ) ^ j * D_j := mul_nonneg (by positivity) hDj_nonneg
              nlinarith
          _ ≤ (1 / 2) * ((n : ℝ) ^ j * D_j) := by nlinarith
          _ ≤ (#((subpartComplex J Q).partiteSupportedCliques Q S hSk) : ℝ) := hKQ_ge
      · have hj_eq2 : j = 2 := by omega
        subst hj_eq2
        have hI2 : #(S.image π) = 2 := by rw [card_image_of_injOn hinj_S, hSc]
        rw [card_partiteSupportedCliques_two hJ hI2 hIk (fun i _ ↦ hm i),
          card_partiteSupportedCliques_two hJQ_part hSc hSk (fun u _ ↦ hn u),
          Nat.cast_pow, Nat.cast_pow]
        have hsq : α₀ ^ 2 * (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hαm 2
        have hpow_k2 : α₀ ^ k ≤ α₀ ^ 2 := pow_le_pow_of_le_one hα₀.le hα1 hjk
        dsimp [α_k]
        have hm2_nn : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
        calc ((1 / 3) * α₀ ^ k) * (m : ℝ) ^ 2
            ≤ (1 * α₀ ^ 2) * (m : ℝ) ^ 2 := by nlinarith
          _ = α₀ ^ 2 * (m : ℝ) ^ 2 := by ring
          _ ≤ (n : ℝ) ^ 2 := hsq
  refine ⟨fun j hj S hSS₀ hSc hSk ↦ ?_, fun hS₀ δk dke r hδk hδk_le htop_P ↦ ?_⟩
  · have hinj_S : Set.InjOn π (S : Set (Fin M)) := hinj₀.mono hSS₀
    have hj2 : 2 ≤ j := (mem_Icc.mp hj).1
    have hjk : j ≤ k := (mem_Icc.mp hj).2.trans (Nat.sub_le k 1)
    have hIk : #(S.image π) ≤ k := by
      rw [card_image_of_injOn hinj_S]
      exact hSk
    have hrat := hcliques_ratio j hj2 hjk S hSS₀ hSc hSk hIk
    have hreg_div := isPartitePolyadicRegular_subpartComplex_of_cliques_ge hP_disj hQ_disj hQ_sub
      (by omega) hSk hinj_S hIk hδ_in_pos hδ_in_le_αk hαk_le1 hrat
      (hlow_P j hj (S.image π) (image_subset_image hSS₀)
        (by rw [card_image_of_injOn hinj_S, hSc]) hIk)
    exact PolyadicCounting.isPartitePolyadicRegular_mono_delta hdiv_le_target hreg_div
  · have hIk : #(S₀.image π) ≤ k := by rw [card_image_of_injOn hinj₀, hS₀]
    have hrat := hcliques_ratio k hk le_rfl S₀ Subset.rfl hS₀ hS₀.le hIk
    have hreg_div := isPartitePolyadicRegular_subpartComplex_of_cliques_ge hP_disj hQ_disj hQ_sub
      (hS₀.symm ▸ hk) hS₀.le hinj₀ hIk hδk hδk_le hαk_le1 hrat htop_P
    have hrew : δk / α_k = 3 * δk / α₀ ^ k := by
      dsimp [α_k]
      have hpow_ne : α₀ ^ k ≠ 0 := pow_ne_zero k hα₀.ne'
      field_simp
    rwa [← hrew]

end SubpartComplex

/-! ### 2. Coordinate-Tagged Complex Lifts (`liftParts`, `liftComplex`) -/

section LiftComplex

/-- Coordinate-tagged parts `u ↦ Q (π u) ×ˢ {u}` in `V × Fin M₂`. -/
def liftParts {M M₂ : ℕ} {V : Type*} (Q : Fin M → Finset V) (π : Fin M₂ → Fin M) :
    Fin M₂ → Finset (V × Fin M₂) :=
  fun u ↦ Q (π u) ×ˢ {u}

private lemma pairwise_disjoint_liftParts {M M₂ : ℕ} {V : Type*}
    (Q : Fin M → Finset V) (π : Fin M₂ → Fin M) :
    Pairwise fun u u' : Fin M₂ ↦ Disjoint (liftParts Q π u) (liftParts Q π u') := by
  classical
  intro u u' hne
  refine Finset.disjoint_left.mpr fun p hpu hpu' ↦ hne ?_
  have h1 : p.2 = u := mem_singleton.mp (mem_product.mp hpu).2
  have h2 : p.2 = u' := mem_singleton.mp (mem_product.mp hpu').2
  exact h1.symm.trans h2

private lemma card_liftParts {M M₂ : ℕ} {V : Type*}
    (Q : Fin M → Finset V) (π : Fin M₂ → Fin M) (u : Fin M₂) :
    #(liftParts Q π u) = #(Q (π u)) := by
  simp [liftParts]

/-- Coordinate-tagged `M₂`-partite lift of `J : HypergraphComplex k V` along
`π : Fin M₂ → Fin M`. -/
def liftComplex {k M M₂ : ℕ} {V : Type*} [DecidableEq V]
    (J : HypergraphComplex k V) (Q : Fin M → Finset V) (π : Fin M₂ → Fin M) :
    HypergraphComplex k (V × Fin M₂) where
  faces j hj := ((completePartite k (liftParts Q π)).faces j hj).filter fun f ↦
    Set.InjOn Prod.fst (f : Set (V × Fin M₂)) ∧ f.image Prod.fst ∈ J.faces j hj
  face_card j hj f hf :=
    (completePartite k (liftParts Q π)).face_card j hj f (mem_filter.mp hf).1
  down_closed j hj f hf g hgf hgk := by
    rcases mem_filter.mp hf with ⟨hf_comp, hf_inj, hf_J⟩
    have hg_inj : Set.InjOn Prod.fst (g : Set (V × Fin M₂)) := hf_inj.mono hgf
    have hg_card : #(g.image Prod.fst) = #g := card_image_of_injOn hg_inj
    have hg_J : g.image Prod.fst ∈ J.faces #(g.image Prod.fst) (hg_card ▸ hgk) :=
      J.down_closed j hj (f.image Prod.fst) hf_J (g.image Prod.fst) (image_subset_image hgf)
        (hg_card ▸ hgk)
    refine mem_filter.mpr ⟨(completePartite k (liftParts Q π)).down_closed j hj f hf_comp g hgf hgk,
      hg_inj, ?_⟩
    rwa [PolyadicCounting.faces_eq_of_eq J hg_card] at hg_J
  empty_mem := by
    refine mem_filter.mpr ⟨(completePartite k (liftParts Q π)).empty_mem, ?_, ?_⟩
    · simp
    · simp

/-- Whenever `J` is an `M`-partite complex on `Q`, `liftComplex J Q π` is an `M₂`-partite complex on
`liftParts Q π` with `#(liftParts Q π u) = #(Q (π u))`. -/
theorem isPartiteComplex_liftComplex {k M M₂ : ℕ} {V : Type*} [DecidableEq V]
    {J : HypergraphComplex k V} {Q : Fin M → Finset V} (hJ : J.IsPartiteComplex Q)
    (π : Fin M₂ → Fin M) :
    (liftComplex J Q π).IsPartiteComplex (liftParts Q π) ∧
      ∀ u : Fin M₂, #(liftParts Q π u) = #(Q (π u)) := by
  have hdisj := pairwise_disjoint_liftParts Q π
  have hcomp := isPartiteComplex_completePartite k hdisj
  refine ⟨isPartiteComplex_iff.mpr ⟨hdisj, fun j hj f hf ↦ ?_, fun h1 ↦ ?_⟩,
    card_liftParts Q π⟩
  · exact (isPartiteComplex_iff.mp hcomp).2.1 j hj f (mem_filter.mp hf).1
  · change ((completePartite k (liftParts Q π)).faces 1 h1).filter _ = _
    rw [(isPartiteComplex_iff.mp hcomp).2.2 h1]
    refine filter_true_of_mem fun f hf ↦ ?_
    obtain ⟨p, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hf).2
    have hp_mem : p ∈ univ.biUnion (liftParts Q π) :=
      (mem_powersetCard.mp hf).1 (mem_singleton_self p)
    rcases mem_biUnion.mp hp_mem with ⟨u, _, hpu⟩
    have hp1 : p.1 ∈ Q (π u) := (mem_product.mp hpu).1
    refine ⟨by simp, ?_⟩
    rw [(isPartiteComplex_iff.mp hJ).2.2 h1, image_singleton]
    exact mem_powersetCard.mpr
      ⟨singleton_subset_iff.mpr (mem_biUnion.mpr ⟨π u, mem_univ _, hp1⟩), card_singleton _⟩

private lemma fst_injOn_biUnion_liftParts {M M₂ : ℕ} {V : Type*} [DecidableEq V]
    {Q : Fin M → Finset V} (hQ_disj : Pairwise fun i i' ↦ Disjoint (Q i) (Q i'))
    {π : Fin M₂ → Fin M} {S : Finset (Fin M₂)} (hinj : Set.InjOn π (S : Set (Fin M₂))) :
    Set.InjOn Prod.fst ((S.biUnion (liftParts Q π) : Finset (V × Fin M₂)) : Set (V × Fin M₂)) := by
  intro p₁ hp₁ p₂ hp₂ hfst
  rcases mem_biUnion.mp hp₁ with ⟨u₁, hu₁S, hp₁u⟩
  rcases mem_biUnion.mp hp₂ with ⟨u₂, hu₂S, hp₂u⟩
  have h1Q : p₁.1 ∈ Q (π u₁) := (mem_product.mp hp₁u).1
  have h2Q : p₂.1 ∈ Q (π u₂) := (mem_product.mp hp₂u).1
  have h1snd : p₁.2 = u₁ := mem_singleton.mp (mem_product.mp hp₁u).2
  have h2snd : p₂.2 = u₂ := mem_singleton.mp (mem_product.mp hp₂u).2
  have hπeq : π u₁ = π u₂ := by
    by_contra hne
    exact Finset.disjoint_left.mp (hQ_disj hne) h1Q (hfst ▸ h2Q)
  have hueq : u₁ = u₂ := hinj hu₁S hu₂S hπeq
  exact Prod.ext hfst (h1snd.trans (hueq.trans h2snd.symm))

/-- Canonical partite copies of `F` in `liftComplex J Q π` (when `π` is injective on every edge of
`F`) correspond strictly to tuples `w` with `(w u).1 ∈ Q (π u)`, `(w u).2 = u`, and
`e.image (fun u ↦ (w u).1) ∈ J.faces k le_rfl` for every `e ∈ F.edges`. -/
theorem mem_canonicalPartiteCopies_liftComplex {k M M₂ : ℕ} {V : Type*} [DecidableEq V]
    {J : HypergraphComplex k V} {Q : Fin M → Finset V}
    (hQ_disj : Pairwise fun i i' ↦ Disjoint (Q i) (Q i'))
    {π : Fin M₂ → Fin M} {F : UniformHypergraph k (Fin M₂)}
    (hF_inj : ∀ e ∈ F.edges, Set.InjOn π (e : Set (Fin M₂)))
    {w : Fin M₂ → V × Fin M₂} :
    w ∈ (liftComplex J Q π).canonicalPartiteCopies (liftParts Q π) F ↔
      (∀ u : Fin M₂, (w u).1 ∈ Q (π u) ∧ (w u).2 = u) ∧
        ∀ e ∈ F.edges, e.image (fun u ↦ (w u).1) ∈ J.faces k le_rfl := by
  rw [mem_canonicalPartiteCopies]
  have hw_iff : (∀ u : Fin M₂, w u ∈ liftParts Q π u) ↔
      ∀ u : Fin M₂, (w u).1 ∈ Q (π u) ∧ (w u).2 = u := by
    refine forall_congr' fun u ↦ ?_
    rw [liftParts, mem_product, mem_singleton]
  rw [hw_iff]
  refine and_congr_right fun hw ↦ forall₂_congr fun e he ↦ ?_
  have hdisj_lift := pairwise_disjoint_liftParts Q π
  have hw_mem : ∀ u : Fin M₂, w u ∈ liftParts Q π u := hw_iff.mpr hw
  have hw_inj : Function.Injective w := injective_of_mem_disjoint_parts hdisj_lift hw_mem
  have himg_comp : e.image w ∈ (completePartite k (liftParts Q π)).faces k le_rfl := by
    refine (mem_faces_completePartite k (liftParts Q π) k le_rfl).mpr
      ⟨mem_powersetCard.mpr ⟨fun p hp ↦ ?_, ?_⟩, fun u ↦ ?_⟩
    · rcases mem_image.mp hp with ⟨a, _, rfl⟩
      exact mem_biUnion.mpr ⟨a, mem_univ a, hw_mem a⟩
    · rw [card_image_of_injective e hw_inj, F.edge_card e he]
    · have hsub : e.image w ∩ liftParts Q π u ⊆ {w u} := by
        intro p hp
        rcases mem_inter.mp hp with ⟨hpim, hpL⟩
        rcases mem_image.mp hpim with ⟨a, _, rfl⟩
        by_cases hau : a = u
        · subst hau
          exact mem_singleton_self _
        · exact (Finset.disjoint_left.mp (hdisj_lift hau) (hw_mem a) hpL).elim
      exact (card_le_card hsub).trans (card_singleton _).le
  have himg_sub : e.image w ⊆ e.biUnion (liftParts Q π) := by
    intro p hp
    rcases mem_image.mp hp with ⟨a, hae, rfl⟩
    exact mem_biUnion.mpr ⟨a, hae, hw_mem a⟩
  have hfst_inj : Set.InjOn Prod.fst ((e.image w : Finset (V × Fin M₂)) : Set (V × Fin M₂)) :=
    (fst_injOn_biUnion_liftParts hQ_disj (hF_inj e he)).mono himg_sub
  change e.image w ∈ ((completePartite k (liftParts Q π)).faces k le_rfl).filter _ ↔ _
  rw [mem_filter, image_image]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨himg_comp, hfst_inj, h⟩⟩

/-- Exact `(δ, d, r)`-partite-polyadic-regularity preservation for `liftComplex J Q π` on any
`π`-injective subset `S` (`2 ≤ #S ≤ k`). -/
theorem isPartitePolyadicRegular_liftComplex {k M M₂ : ℕ} {V : Type*} [DecidableEq V]
    {J : HypergraphComplex k V} {Q : Fin M → Finset V} (hJ : J.IsPartiteComplex Q)
    (π : Fin M₂ → Fin M) {S : Finset (Fin M₂)} (hS2 : 2 ≤ #S) (hSk : #S ≤ k)
    (hinj : Set.InjOn π (S : Set (Fin M₂))) (hIk : #(S.image π) ≤ k)
    {δ d : ℝ} {r : ℕ} (hreg : J.IsPartitePolyadicRegular Q (S.image π) hIk δ d r) :
    (liftComplex J Q π).IsPartitePolyadicRegular (liftParts Q π) S hSk δ d r := by
  classical
  have hQ_disj : Pairwise fun i i' ↦ Disjoint (Q i) (Q i') := (isPartiteComplex_iff.mp hJ).1
  have hL_disj := pairwise_disjoint_liftParts Q π
  set U_S : Finset (V × Fin M₂) := S.biUnion (liftParts Q π)
  have hfst_US : Set.InjOn Prod.fst (U_S : Set (V × Fin M₂)) :=
    fst_injOn_biUnion_liftParts hQ_disj hinj
  have hcardI : #(S.image π) = #S := card_image_of_injOn hinj
  have hset_inj : ∀ {f₁ f₂ : Finset (V × Fin M₂)}, f₁ ⊆ U_S → f₂ ⊆ U_S →
      f₁.image Prod.fst = f₂.image Prod.fst → f₁ = f₂ := by
    intro f₁ f₂ h₁ h₂ hEq
    ext p
    constructor
    · intro hp₁
      have hp_im : p.1 ∈ f₂.image Prod.fst := hEq ▸ mem_image_of_mem Prod.fst hp₁
      rcases mem_image.mp hp_im with ⟨q, hq₂, hqp⟩
      have hpq : p = q := hfst_US (h₁ hp₁) (h₂ hq₂) hqp.symm
      exact hpq ▸ hq₂
    · intro hp₂
      have hp_im : p.1 ∈ f₁.image Prod.fst := hEq.symm ▸ mem_image_of_mem Prod.fst hp₂
      rcases mem_image.mp hp_im with ⟨q, hq₁, hqp⟩
      have hpq : p = q := hfst_US (h₂ hp₂) (h₁ hq₁) hqp.symm
      exact hpq ▸ hq₁
  have himg_cliques : ∀ {G' : Finset (Finset (V × Fin M₂))},
      (∀ f ∈ G', f ⊆ U_S) →
      (partiteCliques (liftParts Q π) S G').image (fun e ↦ e.image Prod.fst) =
        partiteCliques Q (S.image π) (G'.image fun f ↦ f.image Prod.fst) := by
    intro G' hG'
    ext E
    simp only [mem_image, mem_partiteCliques, hcardI]
    constructor
    · rintro ⟨e, ⟨hep, hcross, hsub⟩, rfl⟩
      rcases mem_powersetCard.mp hep with ⟨heUS, hecard⟩
      have he_inj : Set.InjOn Prod.fst (e : Set (V × Fin M₂)) := hfst_US.mono heUS
      refine ⟨mem_powersetCard.mpr ⟨fun v hv ↦ ?_, ?_⟩, fun i hi ↦ ?_, fun F hF ↦ ?_⟩
      · rcases mem_image.mp hv with ⟨p, hpe, rfl⟩
        rcases mem_biUnion.mp (heUS hpe) with ⟨u, huS, hpu⟩
        exact mem_biUnion.mpr ⟨π u, mem_image_of_mem π huS, (mem_product.mp hpu).1⟩
      · rw [card_image_of_injOn he_inj, hecard]
      · rcases hi with ⟨u, huS, rfl⟩
        have hinter : e.image Prod.fst ∩ Q (π u) = (e ∩ liftParts Q π u).image Prod.fst := by
          ext v
          simp only [mem_inter, mem_image]
          constructor
          · rintro ⟨⟨p, hpe, rfl⟩, hvQ⟩
            rcases mem_biUnion.mp (heUS hpe) with ⟨u', hu'S, hpu'⟩
            have hπeq : π u' = π u := by
              by_contra hne
              exact Finset.disjoint_left.mp (hQ_disj hne) (mem_product.mp hpu').1 hvQ
            have hueq : u' = u := hinj hu'S huS hπeq
            exact ⟨p, ⟨hpe, hueq ▸ hpu'⟩, rfl⟩
          · rintro ⟨p, ⟨hpe, hpu⟩, rfl⟩
            exact ⟨⟨p, hpe, rfl⟩, (mem_product.mp hpu).1⟩
        rw [hinter, card_image_of_injOn (he_inj.mono inter_subset_left), hcross u huS]
      · rcases mem_powersetCard.mp hF with ⟨hFE, hFcard⟩
        let f := e.filter fun p ↦ p.1 ∈ F
        have hf_img : f.image Prod.fst = F := by
          ext v
          simp only [f, mem_image, mem_filter]
          refine ⟨fun ⟨_, ⟨_, hv⟩, hEq⟩ ↦ hEq ▸ hv, fun hv ↦ ?_⟩
          rcases mem_image.mp (hFE hv) with ⟨p, hpe, rfl⟩
          exact ⟨p, ⟨hpe, hv⟩, rfl⟩
        have hf_card : #f = #S - 1 := by
          rw [← card_image_of_injOn (he_inj.mono (filter_subset _ _)), hf_img, hFcard]
        exact mem_image.mpr ⟨f, hsub (mem_powersetCard.mpr ⟨filter_subset _ _, hf_card⟩), hf_img⟩
    · rintro ⟨hEp, hcross, hsub⟩
      rcases mem_powersetCard.mp hEp with ⟨hES, hEcard⟩
      let e := U_S.filter fun p ↦ p.1 ∈ E
      have he_img : e.image Prod.fst = E := by
        ext v
        simp only [e, mem_image, mem_filter]
        refine ⟨fun ⟨_, ⟨_, hv⟩, hEq⟩ ↦ hEq ▸ hv, fun hv ↦ ?_⟩
        rcases mem_biUnion.mp (hES hv) with ⟨i, hiI, hvQ⟩
        rcases mem_image.mp hiI with ⟨u, huS, rfl⟩
        exact ⟨(v, u), ⟨mem_biUnion.mpr ⟨u, huS, mem_product.mpr ⟨hvQ, mem_singleton_self u⟩⟩, hv⟩,
          rfl⟩
      have he_card : #e = #S := by
        rw [← card_image_of_injOn (hfst_US.mono (filter_subset _ _)), he_img, hEcard]
      refine ⟨e, ⟨mem_powersetCard.mpr ⟨filter_subset _ _, he_card⟩, fun u huS ↦ ?_,
        fun f hf ↦ ?_⟩, he_img⟩
      · have hinter : (e ∩ liftParts Q π u).image Prod.fst = E ∩ Q (π u) := by
          ext v
          simp only [e, mem_image, mem_inter, mem_filter]
          constructor
          · rintro ⟨p, ⟨⟨_, hvE⟩, hpu⟩, rfl⟩
            exact ⟨hvE, (mem_product.mp hpu).1⟩
          · rintro ⟨hvE, hvQ⟩
            have hmemL : (v, u) ∈ liftParts Q π u :=
              mem_product.mpr ⟨hvQ, mem_singleton_self u⟩
            exact ⟨(v, u), ⟨⟨mem_biUnion.mpr ⟨u, huS, hmemL⟩, hvE⟩, hmemL⟩, rfl⟩
        rw [← card_image_of_injOn
          (hfst_US.mono (inter_subset_left.trans (filter_subset _ _))),
          hinter, hcross (π u) ⟨u, huS, rfl⟩]
      · rcases mem_powersetCard.mp hf with ⟨hfe, hfcard⟩
        have hfUS : f ⊆ U_S := hfe.trans (filter_subset _ _)
        have hfim_mem : f.image Prod.fst ∈ E.powersetCard (#S - 1) := by
          refine mem_powersetCard.mpr ⟨?_, ?_⟩
          · rw [← he_img]
            exact image_subset_image hfe
          · rw [card_image_of_injOn (hfst_US.mono hfUS), hfcard]
        rcases mem_image.mp (hsub hfim_mem) with ⟨f', hf'G, hf'eq⟩
        have hff' : f = f' := hset_inj hfUS (hG' f' hf'G) hf'eq.symm
        exact hff' ▸ hf'G
  have hK_card : #((liftComplex J Q π).partiteSupportedCliques (liftParts Q π) S hSk) =
      #(J.partiteSupportedCliques Q (S.image π) hIk) := by
    rw [partiteSupportedCliques_eq, partiteSupportedCliques_eq]
    rw [partiteCliques_filter_biUnion_eq (liftParts Q π) S _]
    set G_K := ((liftComplex J Q π).faces (#S - 1) ((Nat.sub_le #S 1).trans hSk)).filter
      (· ⊆ U_S)
    have hGK_sub : ∀ f ∈ G_K, f ⊆ U_S := fun _ hf ↦ (mem_filter.mp hf).2
    have hcard_im : #(partiteCliques (liftParts Q π) S G_K) =
        #((partiteCliques (liftParts Q π) S G_K).image fun e ↦ e.image Prod.fst) :=
      (card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦
        hset_inj (mem_powersetCard.mp (mem_partiteCliques.mp he₁).1).1
          (mem_powersetCard.mp (mem_partiteCliques.mp he₂).1).1 hEq).symm
    rw [hcard_im, himg_cliques hGK_sub]
    congr 1
    ext E
    rw [mem_partiteCliques, mem_partiteCliques]
    refine and_congr_right fun hEp ↦ and_congr_right fun hcross ↦ ?_
    constructor
    · intro hsub F hF
      rcases mem_image.mp (hsub hF) with ⟨f, hfGK, rfl⟩
      have hfJ := (mem_filter.mp (mem_filter.mp hfGK).1).2.2
      rwa [PolyadicCounting.faces_eq_of_eq J (by omega : #(S.image π) - 1 = #S - 1)]
    · intro hsub F hF
      rcases mem_powersetCard.mp hF with ⟨hFE, hFcard⟩
      have hES : E ⊆ (S.image π).biUnion Q := (mem_powersetCard.mp hEp).1
      let f := U_S.filter fun p ↦ p.1 ∈ F
      have hfUS : f ⊆ U_S := filter_subset _ _
      have hf_img : f.image Prod.fst = F := by
        ext v
        simp only [f, mem_image, mem_filter]
        refine ⟨fun ⟨_, ⟨_, hv⟩, hEq⟩ ↦ hEq ▸ hv, fun hv ↦ ?_⟩
        rcases mem_biUnion.mp (hES (hFE hv)) with ⟨i, hiI, hvQ⟩
        rcases mem_image.mp hiI with ⟨u, huS, rfl⟩
        exact ⟨(v, u), ⟨mem_biUnion.mpr ⟨u, huS, mem_product.mpr ⟨hvQ, mem_singleton_self u⟩⟩, hv⟩,
          rfl⟩
      have hf_card : #f = #S - 1 := by
        rw [← card_image_of_injOn (hfst_US.mono hfUS), hf_img, hFcard, hcardI]
      have hf_comp : f ∈ (completePartite k (liftParts Q π)).faces (#S - 1)
          ((Nat.sub_le #S 1).trans hSk) := by
        refine (mem_faces_completePartite k (liftParts Q π) (#S - 1) _).mpr
          ⟨mem_powersetCard.mpr
            ⟨hfUS.trans (biUnion_subset_biUnion_of_subset_left _ (subset_univ S)), hf_card⟩,
            fun u ↦ ?_⟩
        by_cases huS : u ∈ S
        · have hinter_le : #(f ∩ liftParts Q π u) ≤ #(E ∩ Q (π u)) := by
            rw [← card_image_of_injOn (hfst_US.mono (inter_subset_left.trans hfUS))]
            refine card_le_card fun v hv ↦ ?_
            rcases mem_image.mp hv with ⟨p, hp_inter, rfl⟩
            rcases mem_inter.mp hp_inter with ⟨hpf, hpu⟩
            exact mem_inter.mpr ⟨hFE (mem_filter.mp hpf).2, (mem_product.mp hpu).1⟩
          exact hinter_le.trans (hcross (π u) (mem_image_of_mem π huS)).le
        · have hdisj_f : Disjoint f (liftParts Q π u) := by
            refine Finset.disjoint_left.mpr fun p hpf hpu ↦ ?_
            rcases mem_biUnion.mp (hfUS hpf) with ⟨u', hu'S, hpu'⟩
            have hne : u' ≠ u := fun hEq ↦ huS (hEq ▸ hu'S)
            exact Finset.disjoint_left.mp (hL_disj hne) hpu' hpu
          rw [disjoint_iff_inter_eq_empty.mp hdisj_f, card_empty]
          omega
      have hf_J : f.image Prod.fst ∈ J.faces (#S - 1) ((Nat.sub_le #S 1).trans hSk) := by
        rw [hf_img]
        have h := hsub hF
        rwa [PolyadicCounting.faces_eq_of_eq J (by omega : #S - 1 = #(S.image π) - 1)]
      exact mem_image.mpr
        ⟨f, mem_filter.mpr ⟨mem_filter.mpr ⟨hf_comp, hfst_US.mono hfUS, hf_J⟩, hfUS⟩, hf_img⟩
  rw [isPartitePolyadicRegular_iff] at hreg ⊢
  intro Qtup hQtup hUpos hUge
  let Qtup_US : Fin r → Finset (Finset (V × Fin M₂)) :=
    fun s ↦ (Qtup s).filter (· ⊆ U_S)
  let Qtup_down : Fin r → Finset (Finset V) :=
    fun s ↦ (Qtup_US s).image fun f ↦ f.image Prod.fst
  have hQdown_sub : ∀ s, Qtup_down s ⊆ J.faces (#(S.image π) - 1)
      ((Nat.sub_le _ 1).trans hIk) := by
    intro s F hF
    rcases mem_image.mp hF with ⟨f, hf, rfl⟩
    have hfJ := (mem_filter.mp (hQtup s (mem_filter.mp hf).1)).2.2
    rwa [PolyadicCounting.faces_eq_of_eq J (by omega : #(S.image π) - 1 = #S - 1)]
  set U_lift := univ.biUnion fun s ↦ partiteCliques (liftParts Q π) S (Qtup s)
  set U_down := univ.biUnion fun s ↦ partiteCliques Q (S.image π) (Qtup_down s)
  have hU_sub_US : ∀ e ∈ U_lift, e ⊆ U_S := by
    intro e he
    rcases mem_biUnion.mp he with ⟨s, _, hes⟩
    exact (mem_powersetCard.mp (mem_partiteCliques.mp hes).1).1
  have hU_img : U_lift.image (fun e ↦ e.image Prod.fst) = U_down := by
    rw [biUnion_image]
    refine biUnion_congr rfl fun s _ ↦ ?_
    rw [partiteCliques_filter_biUnion_eq (liftParts Q π) S (Qtup s)]
    exact himg_cliques fun _ hf ↦ (mem_filter.mp hf).2
  have hU_card : #U_lift = #U_down := by
    rw [← hU_img]
    exact (card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦
      hset_inj (hU_sub_US e₁ he₁) (hU_sub_US e₂ he₂) hEq).symm
  have hnum_img : ((liftComplex J Q π).faces #S hSk ∩ U_lift).image
      (fun e ↦ e.image Prod.fst) = J.faces #(S.image π) hIk ∩ U_down := by
    rw [PolyadicCounting.faces_eq_of_eq J (hb := hSk) hcardI]
    ext E
    simp only [mem_image, mem_inter]
    constructor
    · rintro ⟨e, ⟨hef, heU⟩, rfl⟩
      exact ⟨(mem_filter.mp hef).2.2, hU_img ▸ mem_image_of_mem _ heU⟩
    · rintro ⟨hEJ, hEU⟩
      rw [← hU_img] at hEU
      rcases mem_image.mp hEU with ⟨e, heU, rfl⟩
      rcases mem_biUnion.mp heU with ⟨s, _, hes⟩
      have he_comp := mem_completePartite_of_mem_partiteCliques hL_disj hSk hes
      have he_inj : Set.InjOn Prod.fst (e : Set (V × Fin M₂)) :=
        hfst_US.mono (hU_sub_US e heU)
      exact ⟨e, ⟨mem_filter.mpr ⟨he_comp, he_inj, hEJ⟩, heU⟩, rfl⟩
  have hnum_card : #((liftComplex J Q π).faces #S hSk ∩ U_lift) =
      #(J.faces #(S.image π) hIk ∩ U_down) := by
    rw [← hnum_img]
    exact (card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦
      hset_inj (hU_sub_US e₁ (mem_inter.mp he₁).2)
        (hU_sub_US e₂ (mem_inter.mp he₂).2) hEq).symm
  change |(#((liftComplex J Q π).faces #S hSk ∩ U_lift) : ℝ) / (#U_lift : ℝ) - d| ≤ δ
  rw [hnum_card, hU_card]
  rw [hK_card, show #(univ.biUnion fun s ↦ partiteCliques (liftParts Q π) S (Qtup s)) = #U_down
    from hU_card] at hUge
  exact hreg Qtup_down hQdown_sub (hU_card ▸ hUpos) hUge

end LiftComplex

end Combinatorics

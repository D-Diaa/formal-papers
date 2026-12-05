module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Kopylov Disintegration and Extremal Clique Bounds in Long-Cycle-Free Graphs

This module proves Kopylov's `2`-connected disintegration theorem (1977), Luo's sharp clique
bound for long-cycle-free graphs (2018), and the mixed clique-plus-residual-edge bound.

## Main declarations

* `SimpleGraph.disintegrationCore` (`_def`, `mem_disintegrationCore_iff`,
  `subset_disintegrationCore`, `lt_card_filter_adj_of_mem_disintegrationCore`, `_anti`, `_mono`,
  `disintegrationCore_subset_erase_of_card_filter_le`,
  `eq_disintegrationCore_of_subset_of_forall_lt`): the `t`-disintegration core.
* `SimpleGraph.IsVertexConnected.exists_isCycle_min_le_length`: Kopylov's path-cycle lemma.
* `SimpleGraph.IsLongCycleFree.exists_card_disintegrationCore_le`: Kopylov disintegration.
* `SimpleGraph.IsLongCycleFree.card_cliqueFinset_mul_le`: Luo's `r`-clique bound.
* `SimpleGraph.IsLongCycleFree.card_cliqueFinset_add_sdiff_mul_le`: mixed clique/edge bound.
* `SimpleGraph.isLongCycleFree_of_card_lt`, `card_cliqueFinset_top_fin5_mul_eq`,
  `card_cliqueFinset_add_sdiff_bot_top_fin5_eq`, `not_isLongCycleFree_five_top_fin5`: witnesses.

## Source correspondence

`subsec:egt_long_cycle_cliques`, `def:egt_lcc_disintegration_core`,
`lem:egt_lcc_kopylov_path_cycle`, `thm:egt_lcc_kopylov_disintegration`,
`thm:egt_lcc_luo_clique_bound`, `thm:egt_lcc_mixed_clique_sdiff_bound`,
`rem:egt_lcc_fin5_sharpness`. -/

public section

open Finset

namespace SimpleGraph

/-! ### The `t`-disintegration core -/

section DisintegrationCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `t`-disintegration core of a finite simple graph `G`: the largest vertex finset whose
induced subgraph has minimum degree strictly greater than `t`. -/
def disintegrationCore (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : Finset V :=
  (Finset.univ.powerset.filter fun S : Finset V ↦ ∀ v ∈ S, t < #(S.filter (G.Adj v))).biUnion id

/-- Definitional expansion of `SimpleGraph.disintegrationCore`. -/
theorem disintegrationCore_def (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    G.disintegrationCore t = (Finset.univ.powerset.filter
      fun S : Finset V ↦ ∀ v ∈ S, t < #(S.filter (G.Adj v))).biUnion id := by rfl

@[simp, grind =]
theorem mem_disintegrationCore_iff {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {x : V} :
    x ∈ G.disintegrationCore t ↔ ∃ S : Finset V, x ∈ S ∧ ∀ v ∈ S, t < #(S.filter (G.Adj v)) := by
  simp only [disintegrationCore_def, mem_biUnion, mem_filter, mem_powerset, subset_univ, true_and,
    id_eq]; exact ⟨fun ⟨S, hS, hx⟩ ↦ ⟨S, hx, hS⟩, fun ⟨S, hx, hS⟩ ↦ ⟨S, hS, hx⟩⟩

/-- Any vertex finset of induced minimum degree `> t` lies in `G.disintegrationCore t`. -/
theorem subset_disintegrationCore {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} {S : Finset V}
    (hS : ∀ v ∈ S, t < #(S.filter (G.Adj v))) : S ⊆ G.disintegrationCore t :=
  fun _ hx ↦ mem_disintegrationCore_iff.mpr ⟨S, hx, hS⟩

/-- Every vertex in `G.disintegrationCore t` has `> t` neighbors in `G.disintegrationCore t`. -/
theorem lt_card_filter_adj_of_mem_disintegrationCore {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} {v : V} (hv : v ∈ G.disintegrationCore t) :
    t < #((G.disintegrationCore t).filter (G.Adj v)) := by
  obtain ⟨S, hvS, hS⟩ := mem_disintegrationCore_iff.mp hv
  exact (hS v hvS).trans_le (card_le_card (filter_subset_filter _ (subset_disintegrationCore hS)))

/-- Antitonicity of `SimpleGraph.disintegrationCore` in the degree threshold `t`. -/
theorem disintegrationCore_anti (G : SimpleGraph V) [DecidableRel G.Adj] {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) : G.disintegrationCore t₂ ⊆ G.disintegrationCore t₁ :=
  subset_disintegrationCore fun _ hv ↦
    ht.trans_lt (lt_card_filter_adj_of_mem_disintegrationCore hv)

/-- Monotonicity of `SimpleGraph.disintegrationCore` with respect to subgraph inclusion. -/
theorem disintegrationCore_mono {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : G ≤ H) (t : ℕ) : G.disintegrationCore t ⊆ H.disintegrationCore t :=
  subset_disintegrationCore fun _ hv ↦ (lt_card_filter_adj_of_mem_disintegrationCore hv).trans_le
    (card_le_card fun _ hw ↦ mem_filter.mpr ⟨(mem_filter.mp hw).1, hGH (mem_filter.mp hw).2⟩)

/-- Deleting `u ∈ S` of induced degree `≤ t` in `S` preserves containment of the `t`-core. -/
theorem disintegrationCore_subset_erase_of_card_filter_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} {S : Finset V} (hsub : G.disintegrationCore t ⊆ S) {u : V}
    (hu : #(S.filter (G.Adj u)) ≤ t) : G.disintegrationCore t ⊆ S.erase u := fun _ hx ↦
  mem_erase.mpr ⟨fun hxu ↦ (lt_card_filter_adj_of_mem_disintegrationCore (hxu ▸ hx)).not_ge
    ((card_le_card (filter_subset_filter _ hsub)).trans hu), hsub hx⟩

/-- A superset `S` of `G.disintegrationCore t` of induced minimum degree `> t` equals the core. -/
theorem eq_disintegrationCore_of_subset_of_forall_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} {S : Finset V} (hsub : G.disintegrationCore t ⊆ S)
    (hmin : ∀ v ∈ S, t < #(S.filter (G.Adj v))) : S = G.disintegrationCore t :=
  Subset.antisymm (subset_disintegrationCore hmin) hsub

end DisintegrationCore

/-! ### Kopylov's path-cycle lemma in `2`-vertex-connected graphs -/

section KopylovPathCycle

private lemma card_add_card_le_of_not_cross_diff {L d a₀ b₀ : ℕ} {A B : Finset ℕ}
    (hd : 1 ≤ d) (hA : A ⊆ Icc 1 (L - 1)) (hB : B ⊆ Icc 1 (L - 1))
    (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (hba : b₀ < a₀) (hmaxA : ∀ x ∈ A, x ≤ a₀)
    (hminB : ∀ y ∈ B, b₀ ≤ y) (hgap : ∀ x ∈ A, ∀ y ∈ B, y < x → d + 1 ≤ x - y) :
    #A + #B ≤ L + 1 - d := by
  have := hgap a₀ ha₀ b₀ hb₀ hba; have := (mem_Icc.mp (hA ha₀)).2
  have := (mem_Icc.mp (hB hb₀)).1; let φ : ℕ → ℕ := fun x ↦ if x ≤ b₀ then x else x - d
  have hφ_inj : Set.InjOn φ (A : Set ℕ) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    rw [mem_coe] at hx₁ hx₂; dsimp only [φ] at heq; split_ifs at heq with h₁ h₂ h₂
    · exact heq
    · have := hgap x₂ hx₂ b₀ hb₀ (Nat.lt_of_not_ge h₂); omega
    · have := hgap x₁ hx₁ b₀ hb₀ (Nat.lt_of_not_ge h₁); omega
    · have := hgap x₁ hx₁ b₀ hb₀ (Nat.lt_of_not_ge h₁)
      have := hgap x₂ hx₂ b₀ hb₀ (Nat.lt_of_not_ge h₂); omega
  have hφ_sub : A.image φ ⊆ Icc 1 (a₀ - d) := fun z hz ↦ by
    rcases mem_image.mp hz with ⟨x, hxA, rfl⟩
    have := (mem_Icc.mp (hA hxA)).1; have := hmaxA x hxA; dsimp only [φ]; split_ifs with hxb
    · exact mem_Icc.mpr ⟨by assumption, by omega⟩
    · have := hgap x hxA b₀ hb₀ (Nat.lt_of_not_ge hxb); exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hB_sub : B ⊆ Icc 1 (a₀ - d) ∪ Icc a₀ (L - 1) := fun y hyB ↦ by
    have hyI := mem_Icc.mp (hB hyB); by_cases hya : y < a₀
    · have := hgap a₀ ha₀ y hyB hya; exact mem_union_left _ (mem_Icc.mpr ⟨hyI.1, by omega⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨by omega, hyI.2⟩)
  have hunion : #(A.image φ ∪ B) ≤ L - d :=
    (card_le_card (union_subset (hφ_sub.trans subset_union_left) hB_sub)).trans
      ((card_union_le _ _).trans (by simp only [Nat.card_Icc]; omega))
  have hinter : (A.image φ) ∩ B ⊆ {b₀} := fun z hz ↦ by
    rw [mem_inter] at hz; rcases mem_image.mp hz.1 with ⟨x, hxA, rfl⟩
    have hzb := hminB _ hz.2; have hzB := hz.2; dsimp only [φ] at hzb hzB ⊢
    split_ifs at hzb hzB ⊢ with hxb
    · exact mem_singleton.mpr (by omega)
    · have := hgap x hxA b₀ hb₀ (Nat.lt_of_not_ge hxb)
      have := hgap x hxA (x - d) hzB (by omega); omega
  have := (card_le_card hinter).trans_eq (card_singleton b₀)
  have := card_image_of_injOn hφ_inj; have := card_union_add_card_inter (A.image φ) B; omega

private lemma exists_fan_isPath_to_end {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {I : Finset ℕ} (hI : I ⊆ Icc 1 p.length)
    (hmI : p.length ∈ I) (hadj : ∀ i ∈ I, G.Adj u (p.getVert i)) {s : ℕ} (hs : s < p.length) :
    ∃ q : G.Walk (p.getVert s) v,
      q.IsPath ∧ (∀ z ∈ q.support, z ∈ p.support) ∧ #I ≤ q.length := by
  by_cases hs0 : s = 0
  · subst hs0; refine ⟨p.copy p.getVert_zero.symm rfl, (Walk.isPath_copy _ _ _).mpr hp,
      fun _ hz ↦ by simpa using hz, ?_⟩
    rw [Walk.length_copy]; exact (card_le_card hI).trans (by simp [Nat.card_Icc])
  · let I_gt := I.filter (s < ·); have hne : I_gt.Nonempty := ⟨p.length, mem_filter.mpr ⟨hmI, hs⟩⟩
    let r := I_gt.min' hne; have hrm := min'_mem I_gt hne
    have hrI := (mem_filter.mp hrm).1; have hsr := (mem_filter.mp hrm).2
    have hrL := (mem_Icc.mp (hI hrI)).2
    have hq₁ : ∀ z ∈ (p.take s).reverse.support, ∃ j ≤ s, p.getVert j = z := fun _ hz ↦ by
      rw [Walk.support_reverse, List.mem_reverse, Walk.mem_support_iff_exists_getVert] at hz
      obtain ⟨j, rfl, hj⟩ := hz; rw [Walk.take_length, Nat.min_eq_left hs.le] at hj
      exact ⟨j, hj, by rw [Walk.take_getVert, Nat.min_eq_right hj]⟩
    have hq₂ : ∀ z ∈ (p.drop r).support, ∃ j, r ≤ j ∧ j ≤ p.length ∧ p.getVert j = z :=
      fun _ hz ↦ by
        obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hz
        rw [Walk.drop_length] at hj; exact ⟨r + j, by omega, by omega, by rw [Walk.drop_getVert]⟩
    refine ⟨(p.take s).reverse.append (Walk.cons (hadj r hrI) (p.drop r)),
      (Walk.isPath_append ..).mpr ⟨(hp.take s).reverse, by simpa using hp.drop r, fun z hz₁ hz₂ ↦
        by obtain ⟨j₁, hj₁, rfl⟩ := hq₁ z hz₁
           obtain ⟨j₂, hj₂, _, h⟩ := hq₂ _ (by simpa using hz₂)
           have := hp.getVert_injOn (by simp; omega) (by simp; omega) h; omega⟩,
      fun z hz ↦ ((Walk.mem_support_append_iff ..).mp hz).elim
        (fun hz₁ ↦ by obtain ⟨_, _, rfl⟩ := hq₁ z hz₁; exact p.getVert_mem_support _)
        (fun hz₂ ↦ (List.mem_cons.mp (Walk.support_cons .. ▸ hz₂)).elim
          (fun h ↦ by subst h; exact p.start_mem_support)
          fun hz₂' ↦ by obtain ⟨_, _, _, rfl⟩ := hq₂ z hz₂'; exact p.getVert_mem_support _), ?_⟩
    have hIsub : I ⊆ Icc 1 s ∪ Icc r p.length := fun i hi ↦
      if his : i ≤ s then mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp (hI hi)).1, his⟩)
      else mem_union_right _
        (mem_Icc.mpr ⟨min'_le I_gt i (mem_filter.mpr ⟨hi, by omega⟩), (mem_Icc.mp (hI hi)).2⟩)
    have hIc : #I ≤ s + 1 + (p.length - r) := (card_le_card hIsub).trans
      ((card_union_le _ _).trans (by simp only [Nat.card_Icc]; omega))
    simp only [Walk.length_append, Walk.length_reverse, Walk.take_length,
      Walk.length_cons, Walk.drop_length, Nat.min_eq_left hs.le]; omega

private lemma trim_isPath_between {V : Type*} {G : SimpleGraph V}
    {A B : Finset V} {a₀ b₀ : V} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (Q : G.Walk a₀ b₀)
    (hQ : Q.IsPath) :
    ∃ (a b : V) (R : G.Walk a b), R.IsPath ∧ a ∈ A ∧ b ∈ B ∧ (∀ z ∈ R.support, z ∈ Q.support) ∧
    (∀ z ∈ R.support, z ∈ A → z = a) ∧ (∀ z ∈ R.support, z ∈ B → z = b) := by
  classical
  obtain ⟨b, W₁, _, hW₁_eq, hbB, hW₁B, _⟩ :=
    Walk.exists_eq_append_of_exists_mem_support B Q ⟨b₀, Q.end_mem_support, hb₀⟩
  have hW₁ := (hW₁_eq ▸ hQ).of_append_left
  obtain ⟨a, R₀, _, hR₀_eq, haA, hR₀A, _⟩ := Walk.exists_eq_append_of_exists_mem_support A
    W₁.reverse ⟨a₀, by simp [W₁.start_mem_support], ha₀⟩
  have hRW : ∀ z ∈ R₀.reverse.support, z ∈ W₁.support := fun z hz ↦ by
    simpa using (hR₀_eq ▸ Walk.support_subset_support_append_left _ _ (by simpa using hz) :
      z ∈ W₁.reverse.support)
  exact ⟨a, b, R₀.reverse, (hR₀_eq ▸ hW₁.reverse).of_append_left.reverse, haA, hbB,
    fun z hz ↦ hW₁_eq ▸ Walk.support_subset_support_append_left _ _ (hRW z hz),
    fun z hz hzA ↦ by_contra fun hza ↦ hR₀A z (by simpa using hz) hza hzA,
    fun z hz hzB ↦ by_contra fun hzb ↦ hW₁B z (hRW z hz) hzb hzB⟩

private lemma reroute_disjoint_paths_start {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    {a₁ b₁ a₂ b₂ u w : V} (Q₁ : G.Walk a₁ b₁) (Q₂ : G.Walk a₂ b₂) (M : G.Walk u w)
    (hQ₁ : Q₁.IsPath) (hQ₂ : Q₂.IsPath) (hM : M.IsPath) (hdisj : Q₁.support.Disjoint Q₂.support)
    (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ B) (hu : u ∈ A) (hw : w ∈ B)
    (hQ₁A : ∀ z ∈ Q₁.support, z ∈ A → z = a₁) (hQ₁B : ∀ z ∈ Q₁.support, z ∈ B → z = b₁)
    (hQ₂A : ∀ z ∈ Q₂.support, z ∈ A → z = a₂) (hQ₂B : ∀ z ∈ Q₂.support, z ∈ B → z = b₂)
    (hMA : ∀ z ∈ M.support, z ∈ A → z = u) (hMB : ∀ z ∈ M.support, z ∈ B → z = w) :
    ∃ (b₁' a₂' b₂' : V) (P₁ : G.Walk u b₁') (P₂ : G.Walk a₂' b₂'),
      P₁.IsPath ∧ P₂.IsPath ∧ P₁.support.Disjoint P₂.support ∧ b₁' ∈ B ∧ a₂' ∈ A ∧ b₂' ∈ B ∧
      ((¬ (M.support.Disjoint Q₁.support ∧ M.support.Disjoint Q₂.support)) →
        (b₁' = b₁ ∧ b₂' = b₂) ∨ (b₁' = b₂ ∧ b₂' = b₁)) ∧
      (∀ z ∈ P₁.support, z ∈ A → z = u) ∧ (∀ z ∈ P₁.support, z ∈ B → z = b₁') ∧
      (∀ z ∈ P₂.support, z ∈ A → z = a₂') ∧ (∀ z ∈ P₂.support, z ∈ B → z = b₂') := by
  classical
  by_cases hu1 : u = a₁
  · subst hu1; exact ⟨b₁, a₂, b₂, Q₁, Q₂, hQ₁, hQ₂, hdisj, hb₁, ha₂, hb₂,
      fun _ ↦ Or.inl ⟨rfl, rfl⟩, hQ₁A, hQ₁B, hQ₂A, hQ₂B⟩
  by_cases hu2 : u = a₂
  · subst hu2; exact ⟨b₂, a₁, b₁, Q₂, Q₁, hQ₂, hQ₁, hdisj.symm, hb₂, ha₁, hb₁,
      fun _ ↦ Or.inr ⟨rfl, rfl⟩, hQ₂A, hQ₂B, hQ₁A, hQ₁B⟩
  let F := Q₁.support.toFinset ∪ Q₂.support.toFinset; by_cases hhit : ∃ y ∈ M.support, y ∈ F
  · obtain ⟨z, B₁, M₂, hM_eq, hzF, hB₁F, _⟩ :=
      Walk.exists_eq_append_of_exists_mem_support F M hhit
    have hM_app := (Walk.isPath_append ..).mp (hM_eq ▸ hM)
    have hB₁_sub : ∀ y ∈ B₁.support, y ∈ M.support :=
      fun _ hy ↦ hM_eq ▸ Walk.support_subset_support_append_left _ _ hy
    have hz_not_A : z ∉ A := fun hzA ↦ by
      have hzu := hMA z (hB₁_sub z B₁.end_mem_support) hzA; subst hzu
      exact (mem_union.mp hzF).elim (fun h ↦ hu1 (hQ₁A z (List.mem_toFinset.mp h) hzA))
        (fun h ↦ hu2 (hQ₂A z (List.mem_toFinset.mp h) hzA))
    have hB₁_no_B : ∀ y ∈ B₁.support, y ≠ z → y ∉ B := fun y hy hyz hyB ↦ by
      have hyw := hMB y (hB₁_sub y hy) hyB; subst hyw
      cases M₂ with | nil => exact hyz rfl | cons _ M₂' => exact hM_app.2.2 hy M₂'.end_mem_support
    have splice : ∀ {x₁ y₁ x₂ y₂ : V} (R₁ : G.Walk x₁ y₁) (R₂ : G.Walk x₂ y₂),
        R₁.IsPath → R₁.support.Disjoint R₂.support → (∀ y ∈ R₁.support, y ∈ A → y = x₁) →
        (∀ y ∈ R₁.support, y ∈ B → y = y₁) → (∀ y ∈ R₁.support, y ∈ F) →
        (∀ y ∈ R₂.support, y ∈ F) → z ∈ R₁.support →
        ∃ P₁ : G.Walk u y₁, P₁.IsPath ∧ P₁.support.Disjoint R₂.support ∧
          (∀ y ∈ P₁.support, y ∈ A → y = u) ∧ (∀ y ∈ P₁.support, y ∈ B → y = y₁) := by
      intro x₁ y₁ x₂ y₂ R₁ R₂ hR₁ hRdisj hR₁A hR₁B hR₁F hR₂F hzR₁
      let D := R₁.dropUntil z hzR₁; have hD := hR₁.dropUntil hzR₁
      have hD_sub : ∀ y ∈ D.support, y ∈ R₁.support := Walk.support_dropUntil_subset_support _ _
      refine ⟨B₁.append D, (Walk.isPath_append ..).mpr ⟨hM_app.1, hD.tail, fun y hy₁ hy₂ ↦
        hB₁F y hy₁ (fun heq ↦ hD.start_notMem_tail_support (by simpa [D, heq] using hy₂))
          (hR₁F y (hD_sub y (List.mem_of_mem_tail hy₂)))⟩,
        fun y hyP hyR₂ ↦ (Walk.mem_support_append_iff ..).mp hyP |>.elim
          (fun hyB₁ ↦ if hyz : y = z then hRdisj (hyz ▸ hzR₁) hyR₂
            else hB₁F y hyB₁ hyz (hR₂F y hyR₂)) (fun hyD ↦ hRdisj (hD_sub y hyD) hyR₂),
        fun y hyP hyA ↦ (Walk.mem_support_append_iff ..).mp hyP |>.elim
          (fun hyB₁ ↦ hMA y (hB₁_sub y hyB₁) hyA) fun hyD ↦ absurd hyA <| by
            have happ := (Walk.isPath_append ..).mp (Walk.take_spec R₁ hzR₁ ▸ hR₁)
            rcases eq_or_ne y z with rfl | hyz; · exact hz_not_A
            exact fun _ ↦ happ.2.2 (Walk.start_mem_support _) (by
              simpa [hR₁A y (hD_sub y hyD) hyA] using
                (List.mem_cons.mp (by simpa [D] using hyD)).resolve_left hyz),
        fun y hyP hyB ↦ (Walk.mem_support_append_iff ..).mp hyP |>.elim
          (fun hyB₁ ↦ if hyz : y = z then hyz ▸ hR₁B z hzR₁ (hyz ▸ hyB)
            else (hB₁_no_B y hyB₁ hyz hyB).elim) (fun hyD ↦ hR₁B y (hD_sub y hyD) hyB)⟩
    have hF1 : ∀ y ∈ Q₁.support, y ∈ F := fun _ hy ↦ mem_union_left _ (List.mem_toFinset.mpr hy)
    have hF2 : ∀ y ∈ Q₂.support, y ∈ F := fun _ hy ↦ mem_union_right _ (List.mem_toFinset.mpr hy)
    rcases mem_union.mp hzF with hz1 | hz2
    · obtain ⟨P₁, hP₁, hP₁d, hP₁A, hP₁B⟩ :=
        splice Q₁ Q₂ hQ₁ hdisj hQ₁A hQ₁B hF1 hF2 (List.mem_toFinset.mp hz1)
      exact ⟨b₁, a₂, b₂, P₁, Q₂, hP₁, hQ₂, hP₁d, hb₁, ha₂, hb₂,
        fun _ ↦ Or.inl ⟨rfl, rfl⟩, hP₁A, hP₁B, hQ₂A, hQ₂B⟩
    · obtain ⟨P₁, hP₁, hP₁d, hP₁A, hP₁B⟩ :=
        splice Q₂ Q₁ hQ₂ hdisj.symm hQ₂A hQ₂B hF2 hF1 (List.mem_toFinset.mp hz2)
      exact ⟨b₂, a₁, b₁, P₁, Q₁, hP₁, hQ₁, hP₁d, hb₂, ha₁, hb₁,
        fun _ ↦ Or.inr ⟨rfl, rfl⟩, hP₁A, hP₁B, hQ₁A, hQ₁B⟩
  · push Not at hhit
    have hM₁ : M.support.Disjoint Q₁.support :=
      fun y hyM hyQ₁ ↦ hhit y hyM (mem_union_left _ (List.mem_toFinset.mpr hyQ₁))
    have hM₂ : M.support.Disjoint Q₂.support :=
      fun y hyM hyQ₂ ↦ hhit y hyM (mem_union_right _ (List.mem_toFinset.mpr hyQ₂))
    exact ⟨w, a₁, b₁, M, Q₁, hM, hQ₁, hM₁, hw, ha₁, hb₁, fun h ↦ (h ⟨hM₁, hM₂⟩).elim,
      hMA, hMB, hQ₁A, hQ₁B⟩

private lemma glue_four_segments_cycle {V : Type*} {G : SimpleGraph V} {A B : Finset V}
    (hAB : Disjoint A B) {a' u b₁ b₂ : V} (FA : G.Walk a' u) (R₁ : G.Walk u b₁)
    (FB : G.Walk b₁ b₂) (R₂ : G.Walk a' b₂) (hFA : FA.IsPath) (hR₁ : R₁.IsPath)
    (hFB : FB.IsPath) (hR₂ : R₂.IsPath) (hFA_supp : ∀ z ∈ FA.support, z ∈ A)
    (hFB_supp : ∀ z ∈ FB.support, z ∈ B) (hau : a' ≠ u) (ha'A : a' ∈ A) (huA : u ∈ A)
    (hb₁B : b₁ ∈ B) (hb₂B : b₂ ∈ B) (hR₁2_disj : R₁.support.Disjoint R₂.support)
    (hR₁A : ∀ z ∈ R₁.support, z ∈ A → z = u) (hR₁B : ∀ z ∈ R₁.support, z ∈ B → z = b₁)
    (hR₂A : ∀ z ∈ R₂.support, z ∈ A → z = a') (hR₂B : ∀ z ∈ R₂.support, z ∈ B → z = b₂) :
    ((FA.append (R₁.append FB)).append R₂.reverse).IsCycle ∧
      FA.length + FB.length + 2 ≤ ((FA.append (R₁.append FB)).append R₂.reverse).length := by
  have : 1 ≤ R₁.length := by
    cases R₁ with | nil => exact (Finset.disjoint_left.mp hAB huA hb₁B).elim | cons _ _ => simp
  have : 1 ≤ R₂.length := by
    cases R₂ with | nil => exact (Finset.disjoint_left.mp hAB ha'A hb₂B).elim | cons _ _ => simp
  have hR₁_FB : (R₁.append FB).IsPath := (Walk.isPath_append ..).mpr ⟨hR₁, hFB.tail,
    fun z hz₁ hz₂ ↦ hFB.start_notMem_tail_support
      (hR₁B z hz₁ (hFB_supp z (List.mem_of_mem_tail hz₂)) ▸ hz₂)⟩
  have hTop : (FA.append (R₁.append FB)).IsPath := (Walk.isPath_append ..).mpr ⟨hFA, hR₁_FB.tail,
    fun z hzA hz₂ ↦ ((Walk.mem_support_append_iff ..).mp (List.mem_of_mem_tail hz₂)).elim
      (fun hzR₁ ↦ hR₁_FB.start_notMem_tail_support (hR₁A z hzR₁ (hFA_supp z hzA) ▸ hz₂))
      (fun hzFB ↦ Finset.disjoint_left.mp hAB (hFA_supp z hzA) (hFB_supp z hzFB))⟩
  have hInt : (FA.append (R₁.append FB)).InternallyDisjoint R₂ := by
    rw [Walk.internallyDisjoint_def]; intro z hz₁ hz₂
    rcases (Walk.mem_support_append_iff ..).mp hz₁ with hzFA | hzRest
    · exact Or.inl (hR₂A z hz₂ (hFA_supp z hzFA))
    · rcases (Walk.mem_support_append_iff ..).mp hzRest with hzR₁ | hzFB
      · exact (hR₁2_disj hzR₁ hz₂).elim
      · exact Or.inr (hR₂B z hz₂ (hFB_supp z hzFB))
  exact ⟨hInt.isCycle_append_reverse hTop hR₂ (fun heq ↦ hau.symm
      (hR₂A u (heq ▸ (Walk.mem_support_append_iff ..).mpr (Or.inl FA.end_mem_support)) huA)),
    by simp only [Walk.length_append, Walk.length_reverse]; omega⟩

private lemma exists_isCycle_of_lt_max_min {V : Type*} {G : SimpleGraph V} {x y : V}
    {p : G.Walk x y} (hp : p.IsPath) (hxy : x ≠ y) {I J : Finset ℕ}
    (hI_sub : I ⊆ Icc 1 (p.length - 1)) (hJ_sub : J ⊆ Icc 1 (p.length - 1))
    (hadjI : ∀ i ∈ I, G.Adj x (p.getVert i)) (hadjJ : ∀ j ∈ J, G.Adj y (p.getVert j))
    {i_max j_min : ℕ} (hi_max_mem : i_max ∈ I) (hj_min_mem : j_min ∈ J)
    (hmaxI : ∀ i ∈ I, i ≤ i_max) (hminJ : ∀ j ∈ J, j_min ≤ j)
    (_himax2 : 2 ≤ i_max) (_ : j_min + 2 ≤ p.length) (hlt : j_min < i_max) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ min (p.length + 1) (#I + #J) ≤ c.length := by
  by_contra hno; push Not at hno; let L := p.length; let m := min (L + 1) (#I + #J)
  have := (mem_Icc.mp (hI_sub hi_max_mem)).2
  have := card_pos.mpr ⟨_, hi_max_mem⟩; have := card_pos.mpr ⟨_, hj_min_mem⟩
  let d := L + 2 - m; have hd1 : 1 ≤ d := by have : m ≤ L + 1 := min_le_left _ _; omega
  have hgap : ∀ i ∈ I, ∀ j ∈ J, j < i → d + 1 ≤ i - j := fun i hi j hj hji ↦ by
    have := mem_Icc.mp (hI_sub hi); have := mem_Icc.mp (hJ_sub hj)
    have hdisjP : (p.take j).support.Disjoint (p.drop i).support := fun _ hz₁ hz₂ ↦ by
      obtain ⟨r₁, rfl, hr₁⟩ := Walk.mem_support_iff_exists_getVert.mp hz₁
      obtain ⟨r₂, heq, hr₂⟩ := Walk.mem_support_iff_exists_getVert.mp hz₂
      rw [Walk.take_length, Nat.min_eq_left (by omega)] at hr₁; rw [Walk.drop_length] at hr₂
      rw [Walk.take_getVert, Nat.min_eq_right hr₁, Walk.drop_getVert] at heq
      have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
    have hne_e : s(x, p.getVert i) ≠ s(y, p.getVert j) := fun heq ↦
      (Sym2.eq_iff.mp heq).elim (fun h ↦ hxy h.1) fun h ↦ by
        have : 0 = j := hp.getVert_injOn (by simp) (by simp; omega) (by simpa using h.1); omega
    let c :=
      Walk.cons (hadjI i hi) ((p.drop i).append (Walk.cons (hadjJ j hj) (p.take j).reverse))
    have hcl := hno x c ((hp.take j).isCycle_cons_append_cons_reverse (hp.drop i) hdisjP
      (hadjI i hi) (hadjJ j hj) hne_e)
    simp only [c, Walk.length_cons, Walk.length_append, Walk.length_reverse, Walk.take_length,
      Walk.drop_length, Nat.min_eq_left (by omega : j ≤ p.length)] at hcl; omega
  have := card_add_card_le_of_not_cross_diff hd1 hI_sub hJ_sub hi_max_mem hj_min_mem hlt hmaxI
    hminJ hgap
  have : m ≤ L + 1 := min_le_left _ _; omega

private lemma prefix_suffix_mem_eq {V : Type*} {G : SimpleGraph V} {x y uStar wStar : V}
    {p : G.Walk x y} (hp : p.IsPath) {pA : G.Walk x uStar} {pB : G.Walk y wStar}
    {i j : ℕ} (hpA_len : pA.length = i) (hpB_len : pB.length = p.length - j)
    (hpA_vert : ∀ r ≤ i, pA.getVert r = p.getVert r)
    (hpB_vert : ∀ r ≤ p.length - j, pB.getVert r = p.getVert (p.length - r))
    (hij : i ≤ j) (hjL : j ≤ p.length) {z : V} (hzA : z ∈ pA.support) (hzB : z ∈ pB.support) :
    i = j ∧ z = uStar := by
  obtain ⟨r₁, rfl, hr₁⟩ := Walk.mem_support_iff_exists_getVert.mp hzA
  obtain ⟨r₂, heq_r, hr₂⟩ := Walk.mem_support_iff_exists_getVert.mp hzB
  rw [hpA_len] at hr₁; rw [hpB_len] at hr₂; rw [hpA_vert r₁ hr₁, hpB_vert r₂ hr₂] at heq_r
  have := hp.getVert_injOn (show r₁ ≤ p.length by omega) (Nat.sub_le _ _) heq_r.symm
  refine ⟨by omega, ?_⟩
  rw [hpA_vert r₁ hr₁, show r₁ = pA.length by omega, ← hpA_vert pA.length (by omega),
    Walk.getVert_length]

private lemma exists_isCycle_of_eq_max_min {V : Type*} {G : SimpleGraph V} {x y uStar wStar : V}
    {p : G.Walk x y} (hp : p.IsPath) (hconn : G.Connected) (hcut : ¬ G.IsCutVertex uStar)
    (huw : wStar = uStar) {pA : G.Walk x uStar} {pB : G.Walk y wStar} (hpA : pA.IsPath)
    (hpB : pB.IsPath) {i_max j_min : ℕ} (hj2 : j_min + 2 ≤ p.length) (heq : i_max = j_min)
    (hu_eq : uStar = p.getVert i_max) (hpA_len : pA.length = i_max)
    (hpB_len : pB.length = p.length - j_min) (hpA_vert : ∀ r ≤ i_max, pA.getVert r = p.getVert r)
    (hpB_vert : ∀ r ≤ p.length - j_min, pB.getVert r = p.getVert (p.length - r))
    {I JB : Finset ℕ} (hIA_sub : I ⊆ Icc 1 pA.length) (himax_IA : pA.length ∈ I)
    (hadj_IA : ∀ i ∈ I, G.Adj x (pA.getVert i)) (hJB_sub : JB ⊆ Icc 1 pB.length)
    (hJB_end : pB.length ∈ JB) (hadj_JB : ∀ r ∈ JB, G.Adj y (pB.getVert r)) (himax2 : 2 ≤ i_max) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ #I + #JB ≤ c.length := by
  classical
  have hxu : x ≠ uStar := fun h ↦ absurd (hp.getVert_injOn (by simp) (by simp; omega)
    (p.getVert_zero.trans (h.trans hu_eq))) (by omega)
  have hyu : y ≠ uStar := fun h ↦ absurd (hp.getVert_injOn (by simp) (by simp; omega)
    (p.getVert_length.trans (h.trans hu_eq))) (by omega)
  obtain ⟨Q₀, hQ₀p, hQ₀nou⟩ := exists_isPath_notMem_support_iff.mpr
    ((hconn.preconnected x y).exists_walk_notMem_support_of_not_isCutVertex hcut hxu hyu)
  obtain ⟨a, b, Q, hQ, haA', hbB', hQ_sub, hQA', hQB'⟩ := trim_isPath_between
    (mem_erase.mpr ⟨hxu, List.mem_toFinset.mpr pA.start_mem_support⟩)
    (mem_erase.mpr ⟨hyu, List.mem_toFinset.mpr pB.start_mem_support⟩) Q₀ hQ₀p
  have huQ : uStar ∉ Q.support := fun hm ↦ hQ₀nou (hQ_sub uStar hm)
  obtain ⟨s, rfl, hs_le⟩ := Walk.mem_support_iff_exists_getVert.mp
    (List.mem_toFinset.mp (mem_erase.mp haA').2)
  obtain ⟨t, rfl, ht_le⟩ := Walk.mem_support_iff_exists_getVert.mp
    (List.mem_toFinset.mp (mem_erase.mp hbB').2)
  obtain ⟨FA, hFA, hFA_s, hFA_l⟩ := exists_fan_isPath_to_end hpA hIA_sub himax_IA hadj_IA
    (lt_of_le_of_ne hs_le fun h ↦ (mem_erase.mp haA').1 (by rw [h, Walk.getVert_length]))
  obtain ⟨FB, hFB, hFB_s, hFB_l⟩ := exists_fan_isPath_to_end hpB hJB_sub hJB_end hadj_JB
    (lt_of_le_of_ne ht_le fun h ↦ (mem_erase.mp hbB').1 (by rw [h, Walk.getVert_length, huw]))
  let FB' : G.Walk uStar (pB.getVert t) := FB.reverse.copy huw rfl
  have hFB' : FB'.IsPath := (Walk.isPath_copy _ _ _).mpr hFB.reverse
  have hFAB : (FA.append FB').IsPath := (Walk.isPath_append ..).mpr ⟨hFA, hFB'.tail,
    fun z hz₁ hz₂ ↦ hFB'.start_notMem_tail_support ((prefix_suffix_mem_eq hp hpA_len hpB_len
      hpA_vert hpB_vert heq.le (by omega) (hFA_s z hz₁)
      (hFB_s z (by simpa [FB'] using List.mem_of_mem_tail hz₂))).2 ▸ hz₂)⟩
  have hInt : (FA.append FB').InternallyDisjoint Q := by
    rw [Walk.internallyDisjoint_def]; intro z hz₁ hz₂
    have hzu : z ≠ uStar := fun h ↦ huQ (h ▸ hz₂)
    exact ((Walk.mem_support_append_iff ..).mp hz₁).elim
      (fun hzFA ↦ Or.inl (hQA' z hz₂ (mem_erase.mpr ⟨hzu, List.mem_toFinset.mpr (hFA_s z hzFA)⟩)))
      (fun hzFB ↦ Or.inr (hQB' z hz₂ (mem_erase.mpr ⟨hzu,
        List.mem_toFinset.mpr (hFB_s z (by simpa [FB'] using hzFB))⟩)))
  refine ⟨pA.getVert s, (FA.append FB').append Q.reverse, hInt.isCycle_append_reverse hFAB hQ
    (fun h ↦ huQ (h ▸ (Walk.mem_support_append_iff ..).mpr (Or.inl FA.end_mem_support))), ?_⟩
  simp only [FB', Walk.length_append, Walk.length_copy, Walk.length_reverse]; omega

private lemma exists_isCycle_of_lt_min_max {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn2 : G.IsVertexConnected 2) {x y uStar wStar : V} {p : G.Walk x y} (hp : p.IsPath)
    {pA : G.Walk x uStar} {pB : G.Walk y wStar} (hpA : pA.IsPath) (hpB : pB.IsPath)
    {i_max j_min : ℕ} (himax2 : 2 ≤ i_max) (hjmin2 : j_min + 2 ≤ p.length)
    (hlt_ij : i_max < j_min) (hu_eq : uStar = p.getVert i_max) (hw_eq : wStar = p.getVert j_min)
    (hpA_len : pA.length = i_max) (hpB_len : pB.length = p.length - j_min)
    (hpA_vert : ∀ r ≤ i_max, pA.getVert r = p.getVert r)
    (hpB_vert : ∀ r ≤ p.length - j_min, pB.getVert r = p.getVert (p.length - r))
    {I JB : Finset ℕ} (hIA_sub : I ⊆ Icc 1 pA.length) (himax_IA : pA.length ∈ I)
    (hadj_IA : ∀ i ∈ I, G.Adj x (pA.getVert i)) (hJB_sub : JB ⊆ Icc 1 pB.length)
    (hJB_end : pB.length ∈ JB) (hadj_JB : ∀ r ∈ JB, G.Adj y (pB.getVert r)) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ #I + #JB ≤ c.length := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let A := pA.support.toFinset; let B := pB.support.toFinset
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun _ hzA hzB ↦ by
    have := (prefix_suffix_mem_eq hp hpA_len hpB_len hpA_vert hpB_vert hlt_ij.le (by omega)
      (List.mem_toFinset.mp hzA) (List.mem_toFinset.mp hzB)).1; omega
  have hcardA : 3 ≤ #A := by
    rw [List.toFinset_card_of_nodup hpA.support_nodup, Walk.length_support, hpA_len]; omega
  have hcardB : 3 ≤ #B := by
    rw [List.toFinset_card_of_nodup hpB.support_nodup, Walk.length_support, hpB_len]; omega
  obtain ⟨aF, bF, PF, haF, hbF, hPF_path, _, hPF_disj⟩ :=
    (forall_exists_walk_iff_exists_paths A B 2).mp fun X hX ↦ by
      have ex_diff : ∀ S : Finset V, 3 ≤ #S → ∃ a ∈ S, a ∉ X := fun S hS ↦ by
        have := card_sdiff_add_card_inter S X
        have := card_le_card (inter_subset_right (s₁ := S) (s₂ := X))
        obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < #(S \ X)); exact ⟨a, mem_sdiff.mp ha⟩
      obtain ⟨a, haA, haX⟩ := ex_diff A hcardA; obtain ⟨b, hbB, hbX⟩ := ex_diff B hcardB
      obtain ⟨q, hq⟩ := isVertexReachable_iff_exists_walk.mp (hconn2.isVertexReachable a b)
        (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hX) haX hbX
      exact ⟨a, haA, b, hbB, q, hq⟩
  obtain ⟨a₁, b₁, Q₁, hQ₁, ha₁, hb₁, hQ₁_sub, hQ₁A, hQ₁B⟩ :=
    trim_isPath_between (haF 0) (hbF 0) (PF 0) (hPF_path 0)
  obtain ⟨a₂, b₂, Q₂, hQ₂, ha₂, hb₂, hQ₂_sub, hQ₂A, hQ₂B⟩ :=
    trim_isPath_between (haF 1) (hbF 1) (PF 1) (hPF_path 1)
  let M : G.Walk uStar wStar := ((p.drop i_max).take (j_min - i_max)).copy hu_eq.symm (by
    simp [Walk.drop_getVert, show i_max + (j_min - i_max) = j_min by omega, hw_eq])
  have hM : M.IsPath := (Walk.isPath_copy _ _ _).mpr ((hp.drop i_max).take _)
  have hM_mem : ∀ z ∈ M.support, ∃ r, i_max ≤ r ∧ r ≤ j_min ∧ p.getVert r = z := fun _ hz ↦ by
    obtain ⟨r, rfl, hr⟩ := Walk.mem_support_iff_exists_getVert.mp (by simpa [M] using hz)
    rw [Walk.take_length, Walk.drop_length, Nat.min_eq_left (by omega)] at hr
    exact ⟨i_max + r, by omega, by omega,
      by rw [Walk.take_getVert, Nat.min_eq_right hr, Walk.drop_getVert]⟩
  have huA : uStar ∈ A := List.mem_toFinset.mpr pA.end_mem_support
  have hwB : wStar ∈ B := List.mem_toFinset.mpr pB.end_mem_support
  have hMA : ∀ z ∈ M.support, z ∈ A → z = uStar := fun z hzM hzA ↦ by
    obtain ⟨r₁, hr₁, hr₁', rfl⟩ := hM_mem z hzM
    obtain ⟨r₂, heq_r, hr₂⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hzA)
    rw [hpA_len] at hr₂; rw [hpA_vert r₂ hr₂] at heq_r
    have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) heq_r.symm
    rw [hu_eq]; congr 1; omega
  have hMB : ∀ z ∈ M.support, z ∈ B → z = wStar := fun z hzM hzB ↦ by
    obtain ⟨r₁, hr₁', hr₁, rfl⟩ := hM_mem z hzM
    obtain ⟨r₂, heq_r, hr₂⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hzB)
    rw [hpB_len] at hr₂; rw [hpB_vert r₂ hr₂] at heq_r
    have := hp.getVert_injOn (by dsimp; omega) (Nat.sub_le _ _) heq_r.symm
    rw [hw_eq]; congr 1; omega
  obtain ⟨b₁', a₂', b₂', P₁, P₂, hP₁, hP₂, hP₁₂, hb₁', ha₂', hb₂', _, hP₁A, hP₁B, hP₂A, hP₂B⟩ :=
    reroute_disjoint_paths_start Q₁ Q₂ M hQ₁ hQ₂ hM (fun z hz₁ hz₂ ↦
      hPF_disj (by decide : (0 : Fin 2) ≠ 1) (hQ₁_sub z hz₁) (hQ₂_sub z hz₂))
      ha₁ hb₁ ha₂ hb₂ huA hwB hQ₁A hQ₁B hQ₂A hQ₂B hMA hMB
  obtain ⟨_, b₂'', _, S₁, S₂, hS₁, hS₂, hS₁₂, _, hb₂'', _, hS_ends, hS₁B, hS₁A, hS₂B, hS₂A⟩ :=
    reroute_disjoint_paths_start P₁.reverse P₂.reverse M.reverse hP₁.reverse hP₂.reverse
      hM.reverse (fun _ hz₁ hz₂ ↦ hP₁₂ (by simpa using hz₁) (by simpa using hz₂))
      hb₁' huA hb₂' ha₂' hwB huA (fun z hz ↦ hP₁B z (by simpa using hz))
      (fun z hz ↦ hP₁A z (by simpa using hz)) (fun z hz ↦ hP₂B z (by simpa using hz))
      (fun z hz ↦ hP₂A z (by simpa using hz)) (fun z hz ↦ hMB z (by simpa using hz))
      (fun z hz ↦ hMA z (by simpa using hz))
  have hnot_disj : ¬ (M.reverse.support.Disjoint P₁.reverse.support ∧
      M.reverse.support.Disjoint P₂.reverse.support) :=
    fun h ↦ h.1 (by simp : uStar ∈ M.reverse.support) (by simp : uStar ∈ P₁.reverse.support)
  have hau₂ : a₂' ≠ uStar := fun h ↦ hP₁₂ P₁.start_mem_support (h ▸ P₂.start_mem_support)
  have hbw₂ : b₂'' ≠ wStar := fun h ↦ hS₁₂ S₁.start_mem_support (h ▸ S₂.start_mem_support)
  obtain ⟨s, hs_eq, hs_le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp ha₂')
  obtain ⟨t, ht_eq, ht_le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hb₂'')
  obtain ⟨FA₀, hFA₀, hFA₀s, hFA₀l⟩ := exists_fan_isPath_to_end hpA hIA_sub himax_IA hadj_IA
    (lt_of_le_of_ne hs_le fun h ↦ hau₂ (by rw [← hs_eq, h, Walk.getVert_length]))
  obtain ⟨FB₀, hFB₀, hFB₀s, hFB₀l⟩ := exists_fan_isPath_to_end hpB hJB_sub hJB_end hadj_JB
    (lt_of_le_of_ne ht_le fun h ↦ hbw₂ (by rw [← ht_eq, h, Walk.getVert_length]))
  let FA : G.Walk a₂' uStar := FA₀.copy hs_eq rfl
  let FB : G.Walk wStar b₂'' := (FB₀.copy ht_eq rfl).reverse
  have hFA_A : ∀ z ∈ FA.support, z ∈ A :=
    fun z hz ↦ List.mem_toFinset.mpr (hFA₀s z (by simpa [FA] using hz))
  have hFB_B : ∀ z ∈ FB.support, z ∈ B :=
    fun z hz ↦ List.mem_toFinset.mpr (hFB₀s z (by simpa [FB] using hz))
  have hFAlen : FA.length = FA₀.length := Walk.length_copy ..
  have hFBlen : FB.length = FB₀.length := by simp [FB]
  rcases hS_ends hnot_disj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hc, hcl⟩ := glue_four_segments_cycle hAB FA S₁.reverse FB S₂.reverse
      ((Walk.isPath_copy _ _ _).mpr hFA₀) hS₁.reverse ((Walk.isPath_copy _ _ _).mpr hFB₀).reverse
      hS₂.reverse hFA_A hFB_B hau₂ ha₂' huA hwB hb₂''
      (fun _ hz₁ hz₂ ↦ hS₁₂ (by simpa using hz₁) (by simpa using hz₂))
      (fun z hz ↦ hS₁A z (by simpa using hz)) (fun z hz ↦ hS₁B z (by simpa using hz))
      (fun z hz ↦ hS₂A z (by simpa using hz)) (fun z hz ↦ hS₂B z (by simpa using hz))
    exact ⟨_, _, hc, by omega⟩
  · obtain ⟨hc, hcl⟩ := glue_four_segments_cycle hAB FA S₂.reverse FB.reverse S₁.reverse
      ((Walk.isPath_copy _ _ _).mpr hFA₀) hS₂.reverse
      ((Walk.isPath_copy _ _ _).mpr hFB₀).reverse.reverse hS₁.reverse
      hFA_A (fun z hz ↦ hFB_B z (by simpa using hz)) hau₂ ha₂' huA hb₂'' hwB
      (fun _ hz₁ hz₂ ↦ hS₁₂ (by simpa using hz₂) (by simpa using hz₁))
      (fun z hz ↦ hS₂A z (by simpa using hz)) (fun z hz ↦ hS₂B z (by simpa using hz))
      (fun z hz ↦ hS₁A z (by simpa using hz)) (fun z hz ↦ hS₁B z (by simpa using hz))
    simp only [Walk.length_reverse] at hcl; exact ⟨_, _, hc, by omega⟩

private lemma exists_isCycle_of_le_max_min {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn2 : G.IsVertexConnected 2) {x y : V} {p : G.Walk x y} (hp : p.IsPath) {I J : Finset ℕ}
    (hI_sub : I ⊆ Icc 1 (p.length - 1)) (hJ_sub : J ⊆ Icc 1 (p.length - 1))
    (hadjI : ∀ i ∈ I, G.Adj x (p.getVert i)) (hadjJ : ∀ j ∈ J, G.Adj y (p.getVert j))
    {i_max j_min : ℕ} (hi_max_mem : i_max ∈ I) (hj_min_mem : j_min ∈ J)
    (hmaxI : ∀ i ∈ I, i ≤ i_max) (hminJ : ∀ j ∈ J, j_min ≤ j) (himax2 : 2 ≤ i_max)
    (hjmin2 : j_min + 2 ≤ p.length) (hle : i_max ≤ j_min) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ #I + #J ≤ c.length := by
  have h2conn := isVertexConnected_two_iff.mp hconn2; let L := p.length
  let uStar := p.getVert i_max; let wStar := p.getVert j_min
  let pA : G.Walk x uStar := p.take i_max; let pB : G.Walk y wStar := (p.drop j_min).reverse
  have hpA_len : pA.length = i_max := by simp [pA, Nat.min_eq_left (by omega : i_max ≤ p.length)]
  have hpB_len : pB.length = L - j_min := by simp [pB, L]
  have hpA_vert : ∀ r ≤ i_max, pA.getVert r = p.getVert r := fun r hr ↦ by
    simp [pA, Walk.take_getVert, Nat.min_eq_right hr]
  have hpB_vert : ∀ r ≤ L - j_min, pB.getVert r = p.getVert (L - r) := fun r hr ↦ by
    dsimp only [pB]
    rw [Walk.getVert_reverse, Walk.drop_length, Walk.drop_getVert]; congr 1; omega
  have hIA_sub : I ⊆ Icc 1 pA.length := by
    rw [hpA_len]; exact fun i hi ↦ mem_Icc.mpr ⟨(mem_Icc.mp (hI_sub hi)).1, hmaxI i hi⟩
  have hadj_IA : ∀ i ∈ I, G.Adj x (pA.getVert i) := fun i hi ↦
    hpA_vert i (hmaxI i hi) ▸ hadjI i hi
  let JB : Finset ℕ := J.image (L - ·)
  have hJB_card : #JB = #J := card_image_of_injOn fun j₁ hj₁ j₂ hj₂ _ ↦ by
    have := (mem_Icc.mp (hJ_sub (mem_coe.mp hj₁))).2
    have := (mem_Icc.mp (hJ_sub (mem_coe.mp hj₂))).2; omega
  have hJB_sub : JB ⊆ Icc 1 pB.length := by
    rw [hpB_len]; intro r hr; rcases mem_image.mp hr with ⟨j, hj, rfl⟩
    have := (mem_Icc.mp (hJ_sub hj)).2; have := hminJ j hj; exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hadj_JB : ∀ r ∈ JB, G.Adj y (pB.getVert r) := by
    intro r hr; rcases mem_image.mp hr with ⟨j, hj, rfl⟩
    have := (mem_Icc.mp (hJ_sub hj)).2; have := hminJ j hj
    rw [hpB_vert (L - j) (by omega), show L - (L - j) = j by omega]; exact hadjJ j hj
  rw [← hJB_card]; rcases eq_or_lt_of_le hle with heq | hlt_ij
  · exact exists_isCycle_of_eq_max_min hp h2conn.2.1 (h2conn.2.2 uStar)
      (by dsimp only [uStar, wStar]; rw [heq]) (hp.take i_max) (hp.drop j_min).reverse
      hjmin2 heq rfl hpA_len hpB_len hpA_vert hpB_vert hIA_sub (hpA_len.symm ▸ hi_max_mem) hadj_IA
      hJB_sub (hpB_len ▸ mem_image.mpr ⟨j_min, hj_min_mem, rfl⟩) hadj_JB himax2
  · exact exists_isCycle_of_lt_min_max hconn2 hp (hp.take i_max) (hp.drop j_min).reverse
      himax2 hjmin2 hlt_ij rfl rfl hpA_len hpB_len hpA_vert hpB_vert hIA_sub
      (hpA_len.symm ▸ hi_max_mem) hadj_IA hJB_sub
      (hpB_len ▸ mem_image.mpr ⟨j_min, hj_min_mem, rfl⟩) hadj_JB

/-- **Kopylov's path-cycle lemma**: in a finite `2`-vertex-connected simple graph `G`, for every
path `p : G.Walk x y` (`x ≠ y`), `G` contains a cycle of length at least `min (p.length + 1)
(#(p.support.toFinset.filter (G.Adj x)) + #(p.support.toFinset.filter (G.Adj y)))`. -/
theorem IsVertexConnected.exists_isCycle_min_le_length {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn2 : G.IsVertexConnected 2)
    {x y : V} {p : G.Walk x y} (hp : p.IsPath) (hxy : x ≠ y) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ min (p.length + 1)
      (#(p.support.toFinset.filter (G.Adj x)) + #(p.support.toFinset.filter (G.Adj y))) ≤
      c.length := by
  have hcardV : 2 < Nat.card V := by have := hconn2.add_one_le_natCard (n := 2); omega
  have hex_any_cycle : ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ 3 ≤ c.length := by
    obtain ⟨P, hPinj, hPpath, hPdisj⟩ :=
      (isVertexConnected_iff_forall_exists_paths hcardV).mp hconn2 x y hxy
    have hc := (hPdisj (by decide)).isCycle_append_reverse (hPpath 0) (hPpath 1)
      (fun h ↦ absurd (hPinj h) (by decide))
    exact ⟨x, _, hc, hc.three_le_length⟩
  by_cases hadj_xy : G.Adj x y
  · by_cases hL2 : 2 ≤ p.length
    · let c := Walk.cons hadj_xy.symm p
      exact ⟨y, c, Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨by simpa [c] using hp, by simp only [c, Walk.length_cons]; omega⟩,
        (min_le_left _ _).trans (by simp [c])⟩
    · obtain ⟨u, c, hc, _⟩ := hex_any_cycle; exact ⟨u, c, hc, (min_le_left _ _).trans (by omega)⟩
  have hL2 : 2 ≤ p.length := by
    cases p with
    | nil => exact (hxy rfl).elim
    | cons h₁ q => cases q with | nil => exact (hadj_xy h₁).elim | cons _ _ => simp
  let L := p.length; let I := (Icc 1 (L - 1)).filter fun i ↦ G.Adj x (p.getVert i)
  let J := (Icc 1 (L - 1)).filter fun j ↦ G.Adj y (p.getVert j)
  have h1I : 1 ∈ I := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, by
    cases p with | nil => exact (hxy rfl).elim | cons h₁ _ => simpa using h₁⟩
  have hLJ : L - 1 ∈ J := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, by
    have hadj_pen := p.adj_getVert_succ (i := L - 1) (by omega : L - 1 < p.length)
    rw [show L - 1 + 1 = p.length by omega, Walk.getVert_length] at hadj_pen; exact hadj_pen.symm⟩
  have hcard_nb : ∀ z : V, (z = x ∨ z = y) → #(p.support.toFinset.filter (G.Adj z)) =
      #((Icc 1 (L - 1)).filter fun i ↦ G.Adj z (p.getVert i)) := fun z hz ↦ by
    refine (card_bij (fun i _ ↦ p.getVert i)
      (fun i hi ↦ mem_filter.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support i),
        (mem_filter.mp hi).2⟩)
      (fun i₁ hi₁ i₂ hi₂ heq ↦ hp.getVert_injOn
        ((mem_Icc.mp (mem_filter.mp hi₁).1).2.trans (Nat.sub_le _ _))
        ((mem_Icc.mp (mem_filter.mp hi₂).1).2.trans (Nat.sub_le _ _)) heq) fun w hw ↦ ?_).symm
    rw [mem_filter, List.mem_toFinset, Walk.mem_support_iff_exists_getVert] at hw
    obtain ⟨⟨i, rfl, hiL⟩, hadj_w⟩ := hw
    have hi0 : i ≠ 0 := fun h0 ↦ hz.elim (fun hzx ↦ hadj_w.ne (by simp [h0, hzx]))
      (fun hzy ↦ hadj_xy (by simpa [h0, hzy] using hadj_w.symm))
    have hiL_ne : i ≠ L := fun hL ↦ hz.elim
      (fun hzx ↦ hadj_xy (by simpa [L, hL, hzx] using hadj_w))
      (fun hzy ↦ hadj_w.ne (by simp [L, hL, hzy]))
    exact ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hadj_w⟩, rfl⟩
  rw [hcard_nb x (Or.inl rfl), hcard_nb y (Or.inr rfl)]
  change ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ min (p.length + 1) (#I + #J) ≤ c.length
  let i_max := I.max' ⟨1, h1I⟩; let J_min := J.min' ⟨L - 1, hLJ⟩
  have hi_max_mem := max'_mem I ⟨1, h1I⟩; have hj_min_mem := min'_mem J ⟨L - 1, hLJ⟩
  have hI_le_imax : #I ≤ i_max := (card_le_card (t := Icc 1 i_max) (fun i hi ↦ mem_Icc.mpr
    ⟨(mem_Icc.mp (mem_filter.mp hi).1).1, le_max' I i hi⟩)).trans (by simp [Nat.card_Icc])
  have hJ_le_jmin : #J ≤ L - J_min := by
    have := (mem_Icc.mp (mem_filter.mp hj_min_mem).1).2
    exact (card_le_card (t := Icc J_min (L - 1)) (fun j hj ↦ mem_Icc.mpr
      ⟨min'_le J j hj, (mem_Icc.mp (mem_filter.mp hj).1).2⟩)).trans
        (by simp only [Nat.card_Icc]; omega)
  have hI_pos : 1 ≤ #I := card_pos.mpr ⟨1, h1I⟩; have hJ_pos : 1 ≤ #J := card_pos.mpr ⟨L - 1, hLJ⟩
  by_cases hI2 : 2 ≤ #I
  · by_cases hJ2 : 2 ≤ #J
    · by_cases hlt : J_min < i_max
      · exact exists_isCycle_of_lt_max_min hp hxy (filter_subset _ _) (filter_subset _ _)
          (fun _ hi ↦ (mem_filter.mp hi).2) (fun _ hj ↦ (mem_filter.mp hj).2) hi_max_mem
          hj_min_mem (fun i hi ↦ le_max' I i hi) (fun j hj ↦ min'_le J j hj)
          (hI2.trans hI_le_imax) (by omega) hlt
      · obtain ⟨u, c, hc, hlen⟩ := exists_isCycle_of_le_max_min hconn2 hp (filter_subset _ _)
          (filter_subset _ _) (fun _ hi ↦ (mem_filter.mp hi).2) (fun _ hj ↦ (mem_filter.mp hj).2)
          hi_max_mem hj_min_mem (fun i hi ↦ le_max' I i hi) (fun j hj ↦ min'_le J j hj)
          (hI2.trans hI_le_imax) (by omega) (Nat.le_of_not_lt hlt)
        exact ⟨u, c, hc, (min_le_right _ _).trans hlen⟩
    · have hiL : i_max ≤ p.length :=
        (mem_Icc.mp (mem_filter.mp hi_max_mem).1).2.trans (Nat.sub_le _ _)
      let c := Walk.cons (mem_filter.mp hi_max_mem).2.symm (p.take i_max)
      refine ⟨_, c, Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨by simpa [c] using hp.take i_max, ?_⟩, (min_le_right _ _).trans ?_⟩ <;>
        [simp only [c, Walk.length_cons, Walk.take_length];
          simp only [c, Walk.length_cons, Walk.take_length, Nat.min_eq_left hiL]] <;> omega
  · by_cases hJ2 : 2 ≤ #J
    · let c := Walk.cons (mem_filter.mp hj_min_mem).2 (p.drop J_min)
      have hjL : J_min ≤ p.length := by have := (mem_Icc.mp (mem_filter.mp hj_min_mem).1).2; omega
      refine ⟨y, c, Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨by simpa [c] using hp.drop J_min, ?_⟩, (min_le_right _ _).trans ?_⟩ <;>
        simp only [c, Walk.length_cons, Walk.drop_length] <;> omega
    · obtain ⟨u, c, hc, _⟩ := hex_any_cycle; exact ⟨u, c, hc, (min_le_right _ _).trans (by omega)⟩

end KopylovPathCycle

/-! ### Kopylov's `2`-connected disintegration theorem -/

section KopylovDisintegration

private lemma exists_le_isLongCycleFree_maximal {V : Type*} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hG : G.IsLongCycleFree k) : ∃ H : SimpleGraph V, G ≤ H ∧ H.IsLongCycleFree k ∧
      ∀ ⦃x y : V⦄, x ≠ y → ¬ H.Adj x y → ¬ (H ⊔ fromEdgeSet {s(x, y)}).IsLongCycleFree k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices ∀ m G₀, Fintype.card (Sym2 V) - G₀.edgeSet.ncard = m → G₀.IsLongCycleFree k →
      ∃ H : SimpleGraph V, G₀ ≤ H ∧ H.IsLongCycleFree k ∧
        ∀ ⦃x y : V⦄, x ≠ y → ¬ H.Adj x y → ¬ (H ⊔ fromEdgeSet {s(x, y)}).IsLongCycleFree k from
    this _ G rfl hG
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G₀ hm hG₀
    by_cases hex : ∃ x y, x ≠ y ∧ ¬ G₀.Adj x y ∧ (G₀ ⊔ fromEdgeSet {s(x, y)}).IsLongCycleFree k
    · obtain ⟨x, y, hxy, hnot, hG₁⟩ := hex; let G₁ := G₀ ⊔ fromEdgeSet {s(x, y)}
      have hlt : G₀.edgeSet.ncard < G₁.edgeSet.ncard := Set.ncard_lt_ncard
        ⟨edgeSet_mono le_sup_left, fun h ↦ hnot
          (G₀.mem_edgeSet.mp (h (G₁.mem_edgeSet.mpr (Or.inr ⟨Set.mem_singleton _, hxy⟩))))⟩
      have hle : G₁.edgeSet.ncard ≤ Fintype.card (Sym2 V) := by
        simpa [Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ G₁.edgeSet)
      obtain ⟨H, hG₁H, hHfree, hHmax⟩ := ih _ (by omega) G₁ rfl hG₁
      exact ⟨H, le_sup_left.trans hG₁H, hHfree, hHmax⟩
    · push Not at hex; exact ⟨G₀, le_rfl, hG₀, fun x y hxy hnot ↦ hex x y hxy hnot⟩

private lemma exists_isPath_of_not_isLongCycleFree_sup_edge {V : Type*}
    {H : SimpleGraph V} {k : ℕ} (hH : H.IsLongCycleFree k) {x y : V} (hxy : x ≠ y)
    (hnot : ¬ (H ⊔ fromEdgeSet {s(x, y)}).IsLongCycleFree k) :
    ∃ p : H.Walk x y, p.IsPath ∧ k - 1 ≤ p.length := by
  classical
  rw [isLongCycleFree_def] at hnot; push Not at hnot; obtain ⟨u, c, hc, hclen⟩ := hnot
  let H' := H ⊔ fromEdgeSet {s(x, y)}
  have hH_edges : ∀ {u v : V} (d : H'.Walk u v), s(x, y) ∉ d.edges →
      ∀ e ∈ d.edges, e ∈ H.edgeSet := fun d hd e he ↦ Sym2.ind (fun a b he ↦ by
    have hsub := H'.mem_edgeSet.mp (d.edges_subset_edgeSet he)
    rw [sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff] at hsub
    exact hsub.elim H.mem_edgeSet.mpr fun ⟨hs, _⟩ ↦ absurd (hs ▸ he) hd) e he
  have hedge_mem : s(x, y) ∈ c.edges := by_contra fun hnm ↦ by
    have := hH (c.transfer H (hH_edges c hnm)) (hc.transfer (hH_edges c hnm))
    rw [Walk.length_transfer] at this; omega
  have hx_supp := c.fst_mem_support_of_mem_edges hedge_mem
  let c₁ := c.rotate x hx_supp; have hc₁ := hc.rotate hx_supp
  have hedge_c₁ : s(x, y) ∈ c₁.edges := (c.rotate_edges x hx_supp).mem_iff.mpr hedge_mem
  have hcons : ∃ (d : H'.Walk x x) (hadj : H'.Adj x y) (q : H'.Walk y x),
      d.IsCycle ∧ d.length = c.length ∧ d = Walk.cons hadj q := by
    cases hc₁_eq : c₁ with
    | nil => rw [hc₁_eq, Walk.edges_nil] at hedge_c₁; exact (List.not_mem_nil hedge_c₁).elim
    | @cons _ z _ hadj₁ q₁ =>
      by_cases hzy : z = y
      · subst hzy; exact ⟨c₁, hadj₁, q₁, hc₁, Walk.length_rotate .., hc₁_eq⟩
      · have hne : s(x, y) ≠ s(x, z) := fun heq ↦
          (Sym2.eq_iff.mp heq).elim (fun h ↦ hzy h.2.symm) fun h ↦ hxy h.2.symm
        have hm_rev : s(x, y) ∈ q₁.reverse.edges := by
          rw [Walk.edges_reverse, List.mem_reverse]; exact (List.mem_cons.mp
            (hc₁_eq ▸ hedge_c₁ : s(x, y) ∈ (Walk.cons hadj₁ q₁).edges)).resolve_left hne
        have hq₁ := ((Walk.cons_isCycle_iff q₁ hadj₁).mp (hc₁_eq ▸ hc₁)).1
        cases hqr : q₁.reverse with
        | nil => simp [hqr] at hm_rev
        | @cons _ w _ hadj_w r =>
          have hxr := ((Walk.cons_isPath_iff hadj_w r).mp (hqr ▸ hq₁.reverse)).2
          have heq_xw : s(x, y) = s(x, w) := (List.mem_cons.mp
            (hqr ▸ hm_rev : s(x, y) ∈ (Walk.cons hadj_w r).edges)).resolve_right
              fun hm ↦ hxr (r.fst_mem_support_of_mem_edges hm)
          obtain rfl : w = y :=
            (Sym2.eq_iff.mp heq_xw).elim (fun h ↦ h.2.symm) fun h ↦ (hxy h.2.symm).elim
          exact ⟨c₁.reverse, hadj_w, r.append (Walk.cons hadj₁.symm .nil), hc₁.reverse,
            by rw [Walk.length_reverse, Walk.length_rotate],
            by simp [hc₁_eq, Walk.reverse_cons, hqr, Walk.cons_append]⟩
  obtain ⟨d, hadj, q, hd, hdlen, hd_eq⟩ := hcons
  have hnd := hd_eq ▸ hd.edges_nodup; rw [Walk.edges_cons, List.nodup_cons] at hnd
  have hqH := hH_edges q hnd.1; refine ⟨(q.transfer H hqH).reverse,
    (((Walk.cons_isCycle_iff q hadj).mp (hd_eq ▸ hd)).1.transfer hqH).reverse, ?_⟩
  have : q.length + 1 = c.length := by simpa [hd_eq] using hdlen
  simp only [Walk.length_reverse, Walk.length_transfer]; omega

private lemma two_le_degree_of_isVertexConnected_two {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (hconn2 : H.IsVertexConnected 2) (v : V) :
    2 ≤ H.degree v := by
  have : Nontrivial V := (isVertexConnected_one.mp (hconn2.anti (by decide))).2
  exact_mod_cast (isEdgeConnected_iff_le_edgeConnectivity.mp hconn2.isEdgeConnected).trans
    (edgeConnectivity_le_degree v)

private lemma card_clique_le_of_isLongCycleFree {V : Type*} {H : SimpleGraph V} {k : ℕ}
    (hk3 : 3 ≤ k) (hH : H.IsLongCycleFree k) {K : Finset V} (hK : H.IsClique (K : Set V)) :
    #K ≤ k - 1 := by
  classical
  by_contra hlt; obtain ⟨T, hTK, hTcard⟩ := exists_subset_card_eq (by omega : k ≤ #K)
  have hpos : 1 ≤ #(H.cliqueFinsetOn K k) := card_pos.mpr ⟨T, (H.mem_cliqueFinsetOn_iff).mpr
    ⟨hTK, hK.subset (Finset.coe_subset.mpr hTK), hTcard⟩⟩
  have h0 := hH.card_cliqueFinsetOn_le hk3 (by omega : 1 ≤ k) K
  rw [Nat.choose_eq_zero_of_lt (by omega : k - 2 < k - 1), mul_zero] at h0; omega

private lemma not_exists_nonadj_between_of_maximal {V : Type*} [Finite V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {k dX dY : ℕ} (hk3 : 3 ≤ k)
    (hconn2 : H.IsVertexConnected 2) (hH : H.IsLongCycleFree k)
    (hmaxH : ∀ ⦃x y : V⦄, x ≠ y → ¬ H.Adj x y → ¬ (H ⊔ fromEdgeSet {s(x, y)}).IsLongCycleFree k)
    {X Y : Finset V} (hdXY : k ≤ dX + dY)
    (hdegX : ∀ x ∈ X, dX ≤ #(X.filter (H.Adj x))) (hdegY : ∀ y ∈ Y, dY ≤ #(Y.filter (H.Adj y)))
    {x₀ y₀ : V} (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∈ Y) (hxy₀ : x₀ ≠ y₀) (hnadj₀ : ¬ H.Adj x₀ y₀) :
    False := by
  classical
  have : Fintype V := Fintype.ofFinite V; let P_pred : ℕ → Prop := fun l ↦
    ∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧ ¬ H.Adj x y ∧ ∃ p : H.Walk x y, p.IsPath ∧ p.length = l
  obtain ⟨p₀, hp₀, _⟩ := exists_isPath_of_not_isLongCycleFree_sup_edge hH hxy₀ (hmaxH hxy₀ hnadj₀)
  have hP0 : P_pred p₀.length := ⟨x₀, hx₀, y₀, hy₀, hxy₀, hnadj₀, p₀, hp₀, rfl⟩
  have hP_le : ∀ l, P_pred l → l ≤ Fintype.card V := fun l ⟨_, _, _, _, _, _, p, hp, _⟩ ↦ by
    have hc : p.support.toFinset.card ≤ Fintype.card V := card_le_univ _
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hc; omega
  obtain ⟨x, hxX, y, hyY, hxy, hnadj, p, hp, hplen⟩ :=
    Nat.findGreatest_spec (P := P_pred) (m := p₀.length) (hP_le p₀.length hP0) hP0
  have hmax : ∀ x' ∈ X, ∀ y' ∈ Y, x' ≠ y' → ¬ H.Adj x' y' →
      ∀ q : H.Walk x' y', q.IsPath → q.length ≤ p.length := fun x' hx' y' hy' hxy' hn' q hq ↦
    hplen ▸ Nat.le_findGreatest (hP_le q.length ⟨x', hx', y', hy', hxy', hn', q, hq, rfl⟩)
      ⟨x', hx', y', hy', hxy', hn', q, hq, rfl⟩
  obtain ⟨pl, hpl, hpl_len⟩ :=
    exists_isPath_of_not_isLongCycleFree_sup_edge hH hxy (hmaxH hxy hnadj)
  have hplen_ge := hpl_len.trans (hmax x hxX y hyY hxy hnadj pl hpl)
  have hno_ext : ∀ {a b z : V} (q : H.Walk a b), q.IsPath → k - 1 ≤ q.length →
      z ∉ q.support → H.Adj a z → ¬ H.Adj z b := fun q hq hql hzn haz hzb ↦ by
    let p₁ := Walk.cons haz.symm q
    have hc : (Walk.cons hzb.symm p₁).IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by dsimp [p₁]; exact hq.cons hzn, by simp only [Walk.length_cons, p₁]; omega⟩
    have hlt := hH _ hc; simp only [Walk.length_cons, p₁] at hlt; omega
  have hsubX : X.filter (H.Adj x) ⊆ p.support.toFinset.filter (H.Adj x) := fun w hw ↦ by
    rw [mem_filter] at hw ⊢; refine ⟨List.mem_toFinset.mpr ?_, hw.2⟩; by_contra hwn
    have := hmax w hw.1 y hyY (fun h ↦ hwn (h ▸ p.end_mem_support))
      (hno_ext p hp hplen_ge hwn hw.2) (Walk.cons hw.2.symm p) (hp.cons hwn)
    rw [Walk.length_cons] at this; omega
  have hsubY : Y.filter (H.Adj y) ⊆ p.support.toFinset.filter (H.Adj y) := fun z hz ↦ by
    rw [mem_filter] at hz ⊢; refine ⟨List.mem_toFinset.mpr ?_, hz.2⟩; by_contra hzn
    have hzn' : z ∉ p.reverse.support := by simpa using hzn
    have hnxz : ¬ H.Adj x z := fun hadj ↦
      hno_ext p.reverse hp.reverse (by simpa using hplen_ge) hzn' hz.2 hadj.symm
    have := hmax x hxX z hz.1 (fun h ↦ hzn (h ▸ p.start_mem_support)) hnxz
      (Walk.cons hz.2.symm p.reverse).reverse (hp.reverse.cons hzn').reverse
    simp only [Walk.length_reverse, Walk.length_cons] at this; omega
  have := (hdegX x hxX).trans (card_le_card hsubX)
  have := (hdegY y hyY).trans (card_le_card hsubY)
  obtain ⟨_, c, hc, _⟩ := hconn2.exists_isCycle_min_le_length hp hxy; have := hH c hc; omega

/-- **Kopylov's `2`-connected disintegration theorem (1977)**: if `G` is a finite
`2`-vertex-connected simple graph on `Fintype.card V ≥ k ≥ 5` vertices containing no cycle of
length at least `k`, then there exists `t` with `2 ≤ t ≤ (k - 1) / 2` such that the
`t`-disintegration core `G.disintegrationCore t` has cardinality at most `k - t`. -/
theorem IsLongCycleFree.exists_card_disintegrationCore_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 5 ≤ k) (hn : k ≤ Fintype.card V)
    (hconn2 : G.IsVertexConnected 2) (hG : G.IsLongCycleFree k) :
    ∃ t : ℕ, 2 ≤ t ∧ t ≤ (k - 1) / 2 ∧ #(G.disintegrationCore t) ≤ k - t := by
  classical
  obtain ⟨H, hGH, hHfree, hHmax⟩ := exists_le_isLongCycleFree_maximal G hG
  have hHconn2 := hconn2.mono hGH; by_contra hno; push Not at hno; let a := (k - 1) / 2
  have hcoreH : ∀ t, 2 ≤ t → t ≤ a → k - t + 1 ≤ #(H.disintegrationCore t) := fun t ht2 hta ↦
    (Nat.succ_le_of_lt (hno t ht2 hta)).trans (card_le_card (disintegrationCore_mono hGH t))
  let Ca := H.disintegrationCore a; have hCa_card := hcoreH a (by omega) le_rfl
  have hCa_deg : ∀ v ∈ Ca, a + 1 ≤ #(Ca.filter (H.Adj v)) :=
    fun _ hv ↦ Nat.succ_le_of_lt (lt_card_filter_adj_of_mem_disintegrationCore hv)
  by_cases hCa_cliq : H.IsClique (Ca : Set V)
  · let cliqs := Finset.univ.powerset.filter fun K : Finset V ↦ Ca ⊆ K ∧ H.IsClique (K : Set V)
    obtain ⟨K, hK_mem, hK_max⟩ := exists_max_image cliqs Finset.card
      ⟨Ca, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), Subset.rfl, hCa_cliq⟩⟩
    obtain ⟨_, hCaK, hK_cliq⟩ := mem_filter.mp hK_mem
    have hK_ge : k - a + 1 ≤ #K := hCa_card.trans (card_le_card hCaK)
    have hK_le := card_clique_le_of_isLongCycleFree (by omega) hHfree hK_cliq
    let b := k - #K; let Cb := if b = 1 then Finset.univ else H.disintegrationCore b
    have hCb_card : #K + 1 ≤ #Cb := by
      dsimp only [Cb]; split_ifs with hb
      · rw [card_univ]; omega
      · have := hcoreH b (by omega) (by omega); omega
    have hCb_deg : ∀ y ∈ Cb, b + 1 ≤ #(Cb.filter (H.Adj y)) := fun y hy ↦ by
      dsimp only [Cb] at hy ⊢; split_ifs at hy ⊢ with hb
      · rw [hb]; convert two_le_degree_of_isVertexConnected_two hHconn2 y
        rw [← card_neighborFinset_eq_degree]; congr 1; ext z; simp
      · exact Nat.succ_le_of_lt (lt_card_filter_adj_of_mem_disintegrationCore hy)
    obtain ⟨y₀, hy₀s⟩ := card_pos.mp (by
      have := card_sdiff_add_card_inter Cb K
      have := card_le_card (inter_subset_right (s₁ := Cb) (s₂ := K)); omega : 0 < #(Cb \ K))
    obtain ⟨hy₀Cb, hy₀_notK⟩ := mem_sdiff.mp hy₀s
    obtain ⟨x₀, hx₀K, hnadj₀⟩ : ∃ x₀ ∈ K, ¬ H.Adj x₀ y₀ := by
      by_contra hall; push Not at hall
      have hle := hK_max (insert y₀ K) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
        hCaK.trans (subset_insert y₀ K), fun u hu v hv huv ↦ by
          rcases mem_insert.mp (mem_coe.mp hu) with rfl | huK <;>
            rcases mem_insert.mp (mem_coe.mp hv) with rfl | hvK <;>
            [exact (huv rfl).elim; exact (hall v hvK).symm;
             exact hall u huK; exact hK_cliq huK hvK huv]⟩)
      rw [card_insert_of_notMem hy₀_notK] at hle; omega
    have hK_deg : ∀ x ∈ K, #K - 1 ≤ #(K.filter (H.Adj x)) := fun x hxK ↦
      card_erase_of_mem hxK ▸ card_le_card fun _ hw ↦ mem_filter.mpr
        ⟨(mem_erase.mp hw).2, hK_cliq hxK (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm⟩
    exact not_exists_nonadj_between_of_maximal (by omega) hHconn2 hHfree hHmax
      (dX := #K - 1) (dY := b + 1) (by omega) hK_deg hCb_deg hx₀K hy₀Cb
      (fun h ↦ hy₀_notK (h ▸ hx₀K)) hnadj₀
  · simp only [IsClique, Set.Pairwise, mem_coe, not_forall] at hCa_cliq
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, hnadj₀⟩ := hCa_cliq
    exact not_exists_nonadj_between_of_maximal (by omega) hHconn2 hHfree hHmax
      (dX := a + 1) (dY := a + 1) (by omega) hCa_deg hCa_deg hx₀ hy₀ hxy₀ hnadj₀

private lemma not_isVertexConnected_two_of_isLongCycleFree_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn2 : G.IsVertexConnected 2) (hG : G.IsLongCycleFree 3) : False := by
  classical
  have : Nontrivial V := (isVertexConnected_one.mp (hconn2.anti (by decide))).2
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  obtain ⟨p⟩ := (hconn2.connected (by decide)).preconnected x y
  obtain ⟨_, c, hc, _⟩ := hconn2.exists_isCycle_min_le_length p.toPath.2 hxy
  have := hc.three_le_length; have := hG c hc; omega

private lemma not_isVertexConnected_two_of_isLongCycleFree_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hn4 : 4 ≤ Fintype.card V) (hconn2 : G.IsVertexConnected 2)
    (hG : G.IsLongCycleFree 4) : False := by
  classical
  obtain ⟨H, hGH, hHfree, hHmax⟩ := exists_le_isLongCycleFree_maximal G hG
  have hHconn2 := hconn2.mono hGH
  have hdeg : ∀ v ∈ (Finset.univ : Finset V), 2 ≤ #(Finset.univ.filter (H.Adj v)) := fun v _ ↦ by
    convert two_le_degree_of_isVertexConnected_two hHconn2 v
    rw [← card_neighborFinset_eq_degree]; congr 1; ext z; simp
  have hcliq : H.IsClique ((Finset.univ : Finset V) : Set V) := fun x _ y _ hxy ↦
    by_contra fun hn ↦ not_exists_nonadj_between_of_maximal (by omega) hHconn2 hHfree hHmax
      (dX := 2) (dY := 2) (by omega) hdeg hdeg (mem_univ x) (mem_univ y) hxy hn
  have := card_clique_le_of_isLongCycleFree (by omega) hHfree hcliq; rw [card_univ] at this; omega

end KopylovDisintegration

/-! ### Luo's clique bound and the mixed clique-plus-residual-edge bound -/

section LuoAndMixedBounds

private lemma choose_one_le_choose_of_add_one_le {j M : ℕ} (hj1 : 1 ≤ j) (hjM : j + 1 ≤ M) :
    M.choose 1 ≤ M.choose j := by
  induction M, hjM using Nat.le_induction with
  | base => simp | succ M _ ih =>
    have h2 := Nat.choose_succ_succ M (j - 1)
    simp only [Nat.succ_eq_add_one, show j - 1 + 1 = j by omega] at h2
    have := Nat.choose_pos (show j - 1 ≤ M by omega); simp [Nat.choose_one_right] at *; omega

private lemma choose_two_le_choose_of_add_two_le {r M : ℕ} (hr : 3 ≤ r) (hM : r + 2 ≤ M) :
    M.choose 2 ≤ M.choose r := by
  induction M, hM using Nat.le_induction with
  | base => rw [show r + 2 = 2 + r by omega]; exact (Nat.choose_symm_add (a := 2) (b := r)).le
  | succ M _ ih =>
    have h1 := Nat.choose_succ_succ M 1; have h2 := Nat.choose_succ_succ M (r - 1)
    simp only [Nat.succ_eq_add_one, Nat.choose_one_right, show r - 1 + 1 = r by omega] at h1 h2
    have h3 := choose_one_le_choose_of_add_one_le (j := r - 1) (M := M) (by omega) (by omega)
    rw [Nat.choose_one_right] at h3; change (M + 1).choose (1 + 1) ≤ (M + 1).choose r
    rw [h1, h2]; exact Nat.add_le_add h3 ih

private lemma choose_sub_add_le_choose {r M d : ℕ} (hr : 3 ≤ r) (hM : r + 1 ≤ M)
    (hd1 : 1 ≤ d) (hdM : d ≤ M) : (M - d).choose (r - 1) + d ≤ M.choose (r - 1) := by
  induction M, hM using Nat.le_induction generalizing d with
  | base =>
    have := choose_one_le_choose_of_add_one_le (j := r - 1) (M := r + 1) (by omega) (by omega)
    rw [Nat.choose_one_right] at this
    rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | hd3
    · have h := Nat.choose_symm_add (a := 1) (b := r - 1)
      rw [show 1 + (r - 1) = r by omega, Nat.choose_one_right, show r + 1 - 1 = r by omega] at *
      omega
    · rw [show r + 1 - 2 = r - 1 by omega, Nat.choose_self]; omega
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; omega
  | succ M _ ih =>
    by_cases ht : d = M + 1
    · rw [ht, Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega), zero_add]
      simpa [Nat.choose_one_right] using
        choose_one_le_choose_of_add_one_le (j := r - 1) (M := M + 1) (by omega) (by omega)
    · have hp1 := Nat.choose_succ_succ (M - d) (r - 2); have hp2 := Nat.choose_succ_succ M (r - 2)
      simp only [Nat.succ_eq_add_one, show M - d + 1 = M + 1 - d by omega,
        show r - 2 + 1 = r - 1 by omega] at hp1 hp2
      have := ih hd1 (by omega); have := Nat.choose_le_choose (r - 2) (by omega : M - d ≤ M)
      omega

private lemma choose_add_le_max_choose {r t d₁ d₀ : ℕ} (hr : 3 ≤ r) (hd : d₁ + d₀ ≤ t) :
    d₁.choose (r - 1) + d₀ ≤ max (t.choose (r - 1)) t := by
  by_cases hd0 : d₀ = 0
  · rw [hd0, add_zero]; exact (Nat.choose_le_choose (r - 1) (by omega)).trans (le_max_left _ _)
  · by_cases hlt : d₁ < r - 1
    · rw [Nat.choose_eq_zero_of_lt hlt, zero_add]
      exact (by omega : d₀ ≤ t).trans (le_max_right _ _)
    · by_cases htr : t = r
      · rw [show d₁ = r - 1 by omega, Nat.choose_self]
        exact (by omega : 1 + d₀ ≤ t).trans (le_max_right _ _)
      · have hs :=
          choose_sub_add_le_choose hr (M := t) (d := t - d₁) (by omega) (by omega) (by omega)
        rw [show t - (t - d₁) = d₁ by omega] at hs
        exact (by omega : _ ≤ t.choose (r - 1)).trans (le_max_left _ _)

private lemma max_choose_step {r M d : ℕ} (hr : 3 ≤ r) (hM : r ≤ M) (hd1 : 1 ≤ d) (hdM : d ≤ M) :
    max (M.choose r) (M.choose 2) + ((M - d).choose (r - 1) + d) ≤
      max ((M + 1).choose r) ((M + 1).choose 2) := by
  have hp2 := Nat.choose_succ_succ M 1
  simp only [Nat.succ_eq_add_one, Nat.choose_one_right] at hp2; by_cases hMr1 : M ≤ r + 1
  · have hle2 : M.choose r ≤ M.choose 2 := by
      rcases eq_or_lt_of_le hM with rfl | _
      · rw [Nat.choose_self]; exact Nat.choose_pos (by omega)
      · obtain rfl : M = r + 1 := by omega
        have h := Nat.choose_symm_add (a := 1) (b := r); rw [add_comm] at h; rw [← h]
        exact choose_one_le_choose_of_add_one_le (by omega) (by omega)
    have hstep : (M - d).choose (r - 1) + d ≤ M := by
      rcases (by omega : M - d < r - 1 ∨ M - d = r - 1 ∨ M - d = r) with h1 | h2 | h3
      · rw [Nat.choose_eq_zero_of_lt h1]; omega
      · rw [h2, Nat.choose_self]; omega
      · have h := Nat.choose_symm_add (a := 1) (b := r - 1)
        rw [show 1 + (r - 1) = r by omega, Nat.choose_one_right] at h; rw [h3, ← h]; omega
    rw [max_eq_right hle2]
    exact (by omega : M.choose 2 + _ ≤ M + M.choose 2).trans (hp2 ▸ le_max_right _ _)
  · have h2r := choose_two_le_choose_of_add_two_le hr (by omega : r + 2 ≤ M)
    have hsub := choose_sub_add_le_choose hr (by omega) hd1 hdM
    have hp_r := Nat.choose_succ_succ M (r - 1)
    simp only [Nat.succ_eq_add_one, show r - 1 + 1 = r by omega] at hp_r; rw [max_eq_left h2r]
    exact (by omega : M.choose r + _ ≤ M.choose (r - 1) + M.choose r).trans
      (hp_r ▸ le_max_left _ _)

private lemma mul_choose_le_mul_choose {r n m : ℕ} (hr : 2 ≤ r) (hn1 : 1 ≤ n) (hnm : n ≤ m) :
    (m - 1) * n.choose r ≤ (n - 1) * m.choose r := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl | succ m hnm ih =>
    by_cases hnr : n < r; · simp [Nat.choose_eq_zero_of_lt hnr]
    have hp := Nat.choose_succ_succ m (r - 1)
    simp only [Nat.succ_eq_add_one, show r - 1 + 1 = r by omega] at hp
    have hid := Nat.add_one_mul_choose_eq (n - 1) (r - 1)
    rw [show n - 1 + 1 = n by omega, show r - 1 + 1 = r by omega] at hid
    have hstep : n.choose r ≤ (n - 1) * m.choose (r - 1) := by
      have h2 : 2 * n.choose r ≤ 2 * ((n - 1) * m.choose (r - 1)) := by
        have := Nat.mul_le_mul_left (n.choose r) hr
        have := Nat.mul_le_mul (show n ≤ 2 * (n - 1) by omega)
          (Nat.choose_le_choose (r - 1) (by omega : n - 1 ≤ m))
        nlinarith
      omega
    have := show (m + 1 - 1) * n.choose r = (m - 1) * n.choose r + n.choose r by
      rw [show m + 1 - 1 = (m - 1) + 1 by omega]; ring
    rw [hp, mul_add]; omega

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]

private lemma mul_choose_two_le_mul_choose {r n k : ℕ} (hr : 3 ≤ r) (hrk : r + 3 ≤ k)
    (hn1 : 1 ≤ n) (hnk : n ≤ k - 1) : (k - 2) * n.choose 2 ≤ (n - 1) * (k - 1).choose r := by
  have h2n := two_mul_choose_two n; have h2k := two_mul_choose_two (k - 1)
  rw [show k - 1 - 1 = k - 2 by omega] at h2k
  have hle_r := choose_two_le_choose_of_add_two_le hr (show r + 2 ≤ k - 1 by omega)
  have h1 := Nat.mul_le_mul_left (n - 1) (Nat.mul_le_mul_right (k - 2) hnk)
  have h2 := Nat.mul_le_mul_left (n - 1) (Nat.mul_le_mul_left 2 hle_r); nlinarith

private lemma mul_choose_pred_le_two_mul_sub_one {r t : ℕ} (hr : 3 ≤ r) (ht : r - 1 ≤ t) :
    r * t.choose (r - 1) ≤ (2 * t - 1).choose (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base =>
    change 3 * t.choose 2 ≤ (2 * t - 1).choose 2
    have h1 := two_mul_choose_two t; have h2 := two_mul_choose_two (2 * t - 1)
    rw [show 2 * t - 1 - 1 = 2 * t - 2 by omega] at h2
    have : 2 * (3 * t.choose 2) ≤ 2 * (2 * t - 1).choose 2 := by
      zify [show 1 ≤ t by omega, show 1 ≤ 2 * t by omega, show 2 ≤ 2 * t by omega] at h1 h2 ⊢
      nlinarith
    omega
  | succ r hr3 ih =>
    have hc1 := Nat.choose_succ_right_eq t (r - 1)
    have hc2 := Nat.choose_succ_right_eq (2 * t - 1) (r - 1)
    rw [show r - 1 + 1 = r by omega, show t - (r - 1) = t + 1 - r by omega] at hc1
    rw [show r - 1 + 1 = r by omega, show 2 * t - 1 - (r - 1) = 2 * t - r by omega] at hc2
    have hrt : r ≤ t := by omega
    have hpoly : (r + 1) * (t + 1 - r) ≤ r * (2 * t - r) := by
      zify [show r ≤ t + 1 by omega, show r ≤ 2 * t by omega]; nlinarith
    have hmul : r * ((r + 1) * t.choose r) ≤ r * (2 * t - 1).choose r := by
      have h1 := Nat.mul_le_mul_right (t.choose (r - 1)) hpoly
      have h2 := Nat.mul_le_mul_left (2 * t - r) (ih (by omega)); nlinarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma mul_choose_pred_le_choose {r k t : ℕ} (hr : 2 ≤ r) (hk : 5 ≤ k) (ht2 : 2 ≤ t)
    (htk : t ≤ (k - 1) / 2) : (k - 2) * t.choose (r - 1) ≤ (k - 1).choose r := by
  by_cases hr2 : r = 2
  · subst hr2; rw [Nat.choose_one_right]
    have h2k := two_mul_choose_two (k - 1); rw [show k - 1 - 1 = k - 2 by omega] at h2k
    have hmul : 2 * ((k - 2) * t) ≤ 2 * (k - 1).choose 2 := by
      rw [h2k, mul_left_comm, mul_comm (k - 2) (2 * t)]
      exact Nat.mul_le_mul_right _ (by nlinarith [show 2 * t ≤ k - 1 by omega])
    omega
  · by_cases htr : t < r - 1
    · simp [Nat.choose_eq_zero_of_lt htr]
    · have h1 := (mul_choose_pred_le_two_mul_sub_one (r := r) (t := t) (by omega)
        (by omega)).trans (Nat.choose_le_choose (r - 1) (by omega : 2 * t - 1 ≤ k - 2))
      have hid := Nat.add_one_mul_choose_eq (k - 2) (r - 1)
      rw [show k - 2 + 1 = k - 1 by omega, show r - 1 + 1 = r by omega] at hid
      exact Nat.le_of_mul_le_mul_left (calc r * ((k - 2) * t.choose (r - 1))
          = (k - 2) * (r * t.choose (r - 1)) := by ring
        _ ≤ (k - 1) * (k - 2).choose (r - 1) := Nat.mul_le_mul (by omega) h1
        _ = r * (k - 1).choose r := by rw [hid, mul_comm]) (by omega)

private lemma mul_max_le_of_le {a b c d : ℕ} (h1 : a * b ≤ d) (h2 : a * c ≤ d) :
    a * max b c ≤ d := by
  rcases le_total b c with h | h <;> [rwa [max_eq_right h]; rwa [max_eq_left h]]

private lemma mul_max_choose_pred_le_choose {r k t : ℕ} (hr : 3 ≤ r) (hrk : r + 3 ≤ k)
    (ht2 : 2 ≤ t) (htk : t ≤ (k - 1) / 2) :
    (k - 2) * max (t.choose (r - 1)) t ≤ (k - 1).choose r :=
  mul_max_le_of_le (mul_choose_pred_le_choose (by omega) (by omega) ht2 htk) (by
    have h2k := two_mul_choose_two (k - 1); rw [show k - 1 - 1 = k - 2 by omega] at h2k
    have h2r := choose_two_le_choose_of_add_two_le hr (show r + 2 ≤ k - 1 by omega)
    have hle2 : 2 * ((k - 2) * t) ≤ 2 * (k - 1).choose 2 := by
      rw [h2k, mul_left_comm, mul_comm (k - 2) (2 * t)]
      exact Nat.mul_le_mul_right _ (by nlinarith [show 2 * t ≤ k - 1 by omega])
    have := hle2.trans (Nat.mul_le_mul_left 2 h2r); omega)

private lemma peel_step_mul_le {k n t a b B c : ℕ} (htk : t + 1 ≤ k) (hnk : k ≤ n)
    (ha : (k - 2) * a ≤ (k - t - 1) * B) (hb : (k - 2) * b ≤ B) (hf : c ≤ a + (n - (k - t)) * b) :
    (k - 2) * c ≤ (n - 1) * B := by
  have h1 := Nat.mul_le_mul_left (k - 2) hf
  rw [mul_add, mul_left_comm (k - 2) (n - (k - t)) b] at h1
  have h2 := Nat.mul_le_mul_left (n - (k - t)) hb
  have h3 : (k - t - 1) * B + (n - (k - t)) * B = (n - 1) * B := by
    rw [← add_mul, show (k - t - 1) + (n - (k - t)) = n - 1 by omega]
  nlinarith

private lemma card_cliqueFinsetOn_le_erase_add_choose {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {u : V} {s : ℕ} :
    #(G.cliqueFinsetOn S s) ≤
      #(G.cliqueFinsetOn (S.erase u) s) + (#(S.filter (G.Adj u))).choose (s - 1) := by
  rw [← Finset.card_filter_add_card_filter_not (s := G.cliqueFinsetOn S s) (p := (u ∈ ·)),
    add_comm]
  refine Nat.add_le_add (card_le_card fun t ht ↦ ?_) ?_
  · simp only [mem_filter, mem_cliqueFinsetOn_iff] at ht ⊢
    exact ⟨subset_erase.mpr ⟨ht.1.1, ht.2⟩, ht.1.2⟩
  · rw [← card_powersetCard (s - 1) (S.filter (G.Adj u))]
    refine card_le_card_of_injOn (fun t ↦ t.erase u) (fun t ht ↦ ?_) fun t₁ ht₁ t₂ ht₂ heq ↦ ?_
    · simp only [mem_coe, mem_filter, mem_cliqueFinsetOn_iff] at ht
      rw [mem_coe, mem_powersetCard]
      exact ⟨fun w hw ↦ mem_filter.mpr ⟨ht.1.1 (mem_erase.mp hw).2,
        ht.1.2.isClique ht.2 (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm⟩,
        by rw [card_erase_of_mem ht.2, ht.1.2.card_eq]⟩
    · simp only [mem_coe, mem_filter] at ht₁ ht₂; dsimp only at heq
      rw [← insert_erase ht₁.2, ← insert_erase ht₂.2, heq]

private def sdiffEdgesOn {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ G₁ : SimpleGraph V) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (S : Finset V) :
    Finset (Sym2 V) := (G₀.edgeFinset \ G₁.edgeFinset).filter fun e ↦ ∀ x ∈ e, x ∈ S

private lemma card_sdiff_induce_eq_sdiffEdgesOn {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ G₁ : SimpleGraph V) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (S : Finset V) :
    #((G₀.induce (S : Set V)).edgeFinset \ (G₁.induce (S : Set V)).edgeFinset) =
      #(sdiffEdgesOn G₀ G₁ S) := by
  refine card_bij (fun e _ ↦ e.map Subtype.val) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_)
  · rw [mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he; rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_edgeFinset.mpr he.1, by simpa [mem_edgeFinset] using
      he.2⟩, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩
  · rw [sdiffEdgesOn, mem_filter, mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he
    rcases e with ⟨a, b⟩
    exact ⟨s(⟨a, he.2 a (Sym2.mem_mk_left a b)⟩, ⟨b, he.2 b (Sym2.mem_mk_right a b)⟩),
      mem_sdiff.mpr ⟨mem_edgeFinset.mpr he.1.1, by simpa [mem_edgeFinset] using he.1.2⟩, rfl⟩

private lemma card_sdiffEdgesOn_le_erase_add {V : Type*} [Fintype V] [DecidableEq V]
    (G₀ G₁ : SimpleGraph V) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] {S : Finset V} {u : V} :
    #(sdiffEdgesOn G₀ G₁ S) ≤ #(sdiffEdgesOn G₀ G₁ (S.erase u)) +
      #((S.erase u).filter fun w ↦ G₀.Adj u w ∧ ¬ G₁.Adj u w) := by
  rw [← Finset.card_filter_add_card_filter_not (s := sdiffEdgesOn G₀ G₁ S) (p := (u ∈ ·)),
    add_comm]
  refine Nat.add_le_add (card_le_card fun e he ↦ ?_) ?_
  · rw [mem_filter, sdiffEdgesOn, mem_filter] at he
    exact mem_filter.mpr ⟨he.1.1, fun x hx ↦ mem_erase.mpr ⟨fun h ↦ he.2 (h ▸ hx), he.1.2 x hx⟩⟩
  · refine (card_le_card (t := ((S.erase u).filter
      fun w ↦ G₀.Adj u w ∧ ¬ G₁.Adj u w).image fun w ↦ s(u, w)) fun e he ↦ ?_).trans card_image_le
    rw [mem_filter, sdiffEdgesOn, mem_filter, mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he
    rcases e with ⟨a, b⟩; rcases Sym2.mem_iff.mp he.2 with rfl | rfl
    · exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_erase.mpr
        ⟨he.1.1.1.ne.symm, he.1.2 b (Sym2.mem_mk_right u b)⟩, he.1.1.1, he.1.1.2⟩, rfl⟩
    · exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_erase.mpr
        ⟨he.1.1.1.ne, he.1.2 a (Sym2.mem_mk_left a u)⟩, he.1.1.1.symm, fun h ↦ he.1.1.2 h.symm⟩,
        Sym2.eq_swap⟩

private lemma card_cliqueFinsetOn_add_sdiffEdgesOn_top_le {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 3 ≤ r) (G₁ : SimpleGraph V) [DecidableRel G₁.Adj] (S : Finset V) :
    #(G₁.cliqueFinsetOn S r) + #(sdiffEdgesOn ⊤ G₁ S) ≤ max ((#S).choose r) ((#S).choose 2) := by
  induction hM : #S using Nat.strongRecOn generalizing S with
  | ind M ih =>
    by_cases hcliq : G₁.IsClique (S : Set V)
    · have hsdiff : sdiffEdgesOn ⊤ G₁ S = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        rcases e with ⟨a, b⟩
        rw [sdiffEdgesOn, mem_filter, mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he
        exact he.1.2 (hcliq (he.2 a (Sym2.mem_mk_left a b)) (he.2 b (Sym2.mem_mk_right a b))
          he.1.1)
      rw [hsdiff, card_empty, add_zero]
      exact (G₁.card_cliqueFinsetOn_le S r).trans (hM ▸ le_max_left _ _)
    · simp only [IsClique, Set.Pairwise, mem_coe, not_forall] at hcliq
      obtain ⟨u, huS, v, hvS, huv, hnadj⟩ := hcliq
      have hSe_card : #(S.erase u) = M - 1 := by rw [card_erase_of_mem huS, hM]
      have hM2 : 2 ≤ M := hM ▸ (card_pair huv).symm.le.trans (card_le_card fun z hz ↦ by
        rcases mem_insert.mp hz with rfl | hz' <;> [exact huS; exact mem_singleton.mp hz' ▸ hvS])
      let N₁ := (S.erase u).filter (G₁.Adj u); let N₀ := (S.erase u).filter fun w ↦ ¬ G₁.Adj u w
      have hd1 : 1 ≤ #N₀ :=
        card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_erase.mpr ⟨huv.symm, hvS⟩, hnadj⟩⟩
      have hpart : #N₁ + #N₀ = M - 1 := by simpa [N₁, N₀, hSe_card] using
        Finset.card_filter_add_card_filter_not (s := S.erase u) (G₁.Adj u)
      have hstep1 := card_cliqueFinsetOn_le_erase_add_choose G₁ (S := S) (u := u) (s := r)
      have hstep2 := card_sdiffEdgesOn_le_erase_add ⊤ G₁ (S := S) (u := u)
      rw [show S.filter (G₁.Adj u) = N₁ by ext w; simp only [N₁, mem_filter, mem_erase]; exact
        ⟨fun ⟨hw, ha⟩ ↦ ⟨⟨ha.ne.symm, hw⟩, ha⟩, fun ⟨⟨_, hw⟩, ha⟩ ↦ ⟨hw, ha⟩⟩] at hstep1
      rw [show ((S.erase u).filter fun w ↦ (⊤ : SimpleGraph V).Adj u w ∧ ¬ G₁.Adj u w) = N₀ by
        ext w; simp only [N₀, mem_filter, mem_erase, top_adj]
        exact ⟨fun ⟨hw, _, hn⟩ ↦ ⟨hw, hn⟩, fun ⟨hw, hn⟩ ↦ ⟨hw, hw.1.symm, hn⟩⟩] at hstep2
      have hih := ih (M - 1) (by omega) (S.erase u) hSe_card; by_cases hMr : M ≤ r
      · have hM1_r : (M - 1).choose r ≤ (M - 1).choose 2 := by
          rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
        have hp2 := Nat.choose_succ_succ (M - 1) 1
        simp only [Nat.succ_eq_add_one, Nat.choose_one_right, show M - 1 + 1 = M by omega] at hp2
        rw [Nat.choose_eq_zero_of_lt (by omega : #N₁ < r - 1)] at hstep1; rw [max_eq_right hM1_r]
          at hih; exact (by omega : _ ≤ (M - 1) + (M - 1).choose 2).trans (hp2 ▸ le_max_right _ _)
      · have hmstep := max_choose_step hr (M := M - 1) (d := #N₀) (by omega) hd1 (by omega)
        rw [show M - 1 + 1 = M by omega, show M - 1 - #N₀ = #N₁ by omega] at hmstep; omega

private lemma peel_bound_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t m : ℕ} (f : Finset V → ℕ) (B c : ℕ)
    (hbase : ∀ S, #S = m → G.disintegrationCore t ⊆ S → f S ≤ B)
    (hstep : ∀ S, ∀ u ∈ S, #(S.filter (G.Adj u)) ≤ t → f S ≤ f (S.erase u) + c)
    {S : Finset V} (hcore : G.disintegrationCore t ⊆ S) (hm : #(G.disintegrationCore t) ≤ m)
    (hmS : m ≤ #S) : f S ≤ B + (#S - m) * c := by
  induction hs : #S - m generalizing S with
  | zero => simpa [show #S = m by omega] using hbase S (by omega) hcore
  | succ s ih =>
    have hex : ∃ u ∈ S, #(S.filter (G.Adj u)) ≤ t := by
      by_contra hall; push Not at hall
      have := (card_le_card (subset_disintegrationCore hall)).trans hm; omega
    obtain ⟨u, huS, hdeg⟩ := hex
    have hih := ih (S := S.erase u) (disintegrationCore_subset_erase_of_card_filter_le hcore hdeg)
      (by rw [card_erase_of_mem huS]; omega) (by rw [card_erase_of_mem huS]; omega)
    calc f S ≤ f (S.erase u) + c := hstep S u huS hdeg
      _ ≤ (B + s * c) + c := Nat.add_le_add_right hih c
      _ = B + (s + 1) * c := by ring

private lemma peel_cliqueFinsetOn_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t m r : ℕ} {S : Finset V}
    (hcore : G.disintegrationCore t ⊆ S) (hm : #(G.disintegrationCore t) ≤ m) (hmS : m ≤ #S) :
    #(G.cliqueFinsetOn S r) ≤ m.choose r + (#S - m) * t.choose (r - 1) :=
  peel_bound_aux (G := G) (fun S ↦ #(G.cliqueFinsetOn S r)) (m.choose r) (t.choose (r - 1))
    (fun S hS _ ↦ by rw [← hS]; exact G.card_cliqueFinsetOn_le S r)
    (fun S u _ hdeg ↦ (card_cliqueFinsetOn_le_erase_add_choose G).trans
      (Nat.add_le_add_left (Nat.choose_le_choose _ hdeg) _)) hcore hm hmS

private lemma peel_mixed_le {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ G₁ : SimpleGraph V} [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (hle : G₁ ≤ G₀)
    {t m r : ℕ} (hr : 3 ≤ r) {S : Finset V}
    (hcore : G₀.disintegrationCore t ⊆ S) (hm : #(G₀.disintegrationCore t) ≤ m) (hmS : m ≤ #S) :
    #(G₁.cliqueFinsetOn S r) + #(sdiffEdgesOn G₀ G₁ S) ≤
      max (m.choose r) (m.choose 2) + (#S - m) * max (t.choose (r - 1)) t := by
  refine peel_bound_aux (G := G₀) (fun S ↦ #(G₁.cliqueFinsetOn S r) + #(sdiffEdgesOn G₀ G₁ S))
    (max (m.choose r) (m.choose 2)) (max (t.choose (r - 1)) t) (fun S hS _ ↦ ?_)
    (fun S u _ hdeg ↦ ?_) hcore hm hmS
  · have hsub : sdiffEdgesOn G₀ G₁ S ⊆ sdiffEdgesOn ⊤ G₁ S := fun e he ↦ by
      rcases e with ⟨a, b⟩
      rw [sdiffEdgesOn, mem_filter, mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he ⊢
      exact ⟨⟨by simp [he.1.1.ne], he.1.2⟩, he.2⟩
    simpa [hS] using (Nat.add_le_add_left (card_le_card hsub) _).trans
      (card_cliqueFinsetOn_add_sdiffEdgesOn_top_le hr G₁ S)
  · let N₁ := S.filter (G₁.Adj u); let N₀ := (S.erase u).filter fun w ↦ G₀.Adj u w ∧ ¬ G₁.Adj u w
    have hdisj : Disjoint N₁ N₀ :=
      Finset.disjoint_left.mpr fun _ hw₁ hw₀ ↦ (mem_filter.mp hw₀).2.2 (mem_filter.mp hw₁).2
    have hunion : N₁ ∪ N₀ ⊆ S.filter (G₀.Adj u) := fun _ hw ↦ (mem_union.mp hw).elim
      (fun h₁ ↦ mem_filter.mpr ⟨(mem_filter.mp h₁).1, hle (mem_filter.mp h₁).2⟩)
      (fun h₀ ↦ mem_filter.mpr ⟨(mem_erase.mp (mem_filter.mp h₀).1).2, (mem_filter.mp h₀).2.1⟩)
    have hdel : (#N₁).choose (r - 1) + #N₀ ≤ max (t.choose (r - 1)) t :=
      choose_add_le_max_choose hr
        (by rw [← card_union_of_disjoint hdisj]; exact (card_le_card hunion).trans hdeg)
    exact ((Nat.add_le_add (card_cliqueFinsetOn_le_erase_add_choose G₁)
      (card_sdiffEdgesOn_le_erase_add G₀ G₁)).trans_eq (by ring)).trans
        (Nat.add_le_add_left hdel _)

private lemma exists_cover_of_not_isVertexConnected_two {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ : SimpleGraph V} (hn3 : 3 ≤ Fintype.card V) (hnot : ¬ G₀.IsVertexConnected 2) :
    ∃ V₁ V₂ : Finset V, V₁ ∪ V₂ = Finset.univ ∧ 1 ≤ #V₁ ∧ 1 ≤ #V₂ ∧
      #V₁ < Fintype.card V ∧ #V₂ < Fintype.card V ∧ (#V₁ - 1) + (#V₂ - 1) ≤ Fintype.card V - 1 ∧
      ∀ a, a ∉ V₂ → ∀ b, b ∉ V₁ → ¬ G₀.Adj a b := by
  classical
  have h3card : (3 : ℕ∞) ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hn3
  rw [isVertexConnected_two_iff] at hnot; by_cases hconn : G₀.Connected
  · obtain ⟨v, hv⟩ : ∃ v, G₀.IsCutVertex v := by
      by_contra h; push Not at h; exact hnot ⟨h3card, hconn, h⟩
    obtain ⟨x, y, hxv, hyv, _, hwalk⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
    let V₁ := insert v (Finset.univ.filter fun z ↦ ∃ p : G₀.Walk x z, v ∉ p.support)
    let V₂ := insert v (Finset.univ \ V₁)
    have hcov : V₁ ∪ V₂ = Finset.univ := eq_univ_iff_forall.mpr fun z ↦
      if hz : z ∈ V₁ then mem_union_left _ hz
      else mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ z, hz⟩))
    have hint : V₁ ∩ V₂ = {v} := by
      ext z; simp only [V₂, mem_inter, mem_insert, mem_sdiff, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ h₂.resolve_right (· h₁), fun h ↦ ⟨h ▸ mem_insert_self v _, Or.inl h⟩⟩
    have hx₁ : x ∈ V₁ := mem_insert_of_mem (mem_filter.mpr ⟨mem_univ x,
      ⟨.nil, fun hm ↦ hxv (Walk.mem_support_nil_iff.mp hm).symm⟩⟩)
    have hy₂ : y ∈ V₂ := mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ y, fun hy₁ ↦
      (mem_insert.mp hy₁).elim (fun h ↦ hyv h)
        fun hf ↦ (mem_filter.mp hf).2.elim fun p hp ↦ hp (hwalk p)⟩)
    have hV₁2 : 2 ≤ #V₁ := (card_pair hxv).symm.le.trans (card_le_card fun z hz ↦
      (mem_insert.mp hz).elim (· ▸ hx₁) fun h ↦ mem_singleton.mp h ▸ mem_insert_self v _)
    have hV₂2 : 2 ≤ #V₂ := (card_pair hyv).symm.le.trans (card_le_card fun z hz ↦
      (mem_insert.mp hz).elim (· ▸ hy₂) fun h ↦ mem_singleton.mp h ▸ mem_insert_self v _)
    have hsum := card_union_add_card_inter V₁ V₂
    rw [hcov, hint, card_univ, card_singleton] at hsum
    refine ⟨V₁, V₂, hcov, by omega, by omega, by omega, by omega, by omega,
      fun a ha₂ b hb₁ hadj ↦ hb₁ ?_⟩
    have hav : a ≠ v := fun h ↦ ha₂ (h ▸ mem_insert_self v _)
    have ha₁ : a ∈ V₁ := by_contra fun h ↦ ha₂ (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_univ a, h⟩))
    obtain ⟨p, hp⟩ := (mem_filter.mp ((mem_insert.mp ha₁).resolve_left hav)).2
    have hbv : b ≠ v := fun h ↦ hb₁ (h ▸ mem_insert_self v _)
    refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ b, p.append (Walk.cons hadj .nil),
      fun hm ↦ ((Walk.mem_support_append_iff ..).mp hm).elim (fun h₁ ↦ hp h₁) fun h₂ ↦ ?_⟩)
    rcases List.mem_cons.mp (Walk.support_cons .. ▸ h₂) with h | h' <;>
      [exact hav h.symm; exact hbv (Walk.mem_support_nil_iff.mp h').symm]
  · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have : Nonempty V := ⟨v⟩
    let V₁ := Finset.univ.filter (G₀.Reachable v); let V₂ := Finset.univ \ V₁
    have hcov : V₁ ∪ V₂ = Finset.univ := union_sdiff_of_subset (subset_univ _)
    have hV₂_ne : V₂.Nonempty := by_contra fun hE ↦ by
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hE
      exact hconn ⟨fun x y ↦ (mem_filter.mp (hE (mem_univ x))).2.symm.trans
        (mem_filter.mp (hE (mem_univ y))).2⟩
    have hsum := card_union_add_card_inter V₁ V₂; have hinter : V₁ ∩ V₂ = ∅ := by ext z; simp [V₂]
    rw [hcov, hinter, card_univ, card_empty] at hsum
    have hV₁1 : 1 ≤ #V₁ := card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, Reachable.refl v⟩⟩
    have hV₂1 : 1 ≤ #V₂ := card_pos.mpr hV₂_ne
    exact ⟨V₁, V₂, hcov, hV₁1, hV₂1, by omega, by omega, by omega, fun a ha₂ b hb₁ hadj ↦
      hb₁ (mem_filter.mpr ⟨mem_univ b, (mem_filter.mp (by_contra fun h ↦
        ha₂ (mem_sdiff.mpr ⟨mem_univ a, h⟩))).2.trans hadj.reachable⟩)⟩

private lemma card_cliqueFinset_le_add_of_cover {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ G₁ : SimpleGraph V} [DecidableRel G₁.Adj] (hle : G₁ ≤ G₀) {r : ℕ} {V₁ V₂ : Finset V}
    (hcov : V₁ ∪ V₂ = Finset.univ) (hnocross : ∀ a, a ∉ V₂ → ∀ b, b ∉ V₁ → ¬ G₀.Adj a b) :
    #(G₁.cliqueFinset r) ≤ #(G₁.cliqueFinsetOn V₁ r) + #(G₁.cliqueFinsetOn V₂ r) := by
  refine (card_le_card (t := G₁.cliqueFinsetOn V₁ r ∪ G₁.cliqueFinsetOn V₂ r) fun K hK ↦ ?_).trans
    (card_union_le _ _); rw [mem_cliqueFinset_iff] at hK; by_cases hsub1 : K ⊆ V₁
  · exact mem_union_left _ ((G₁.mem_cliqueFinsetOn_iff).mpr ⟨hsub1, hK⟩)
  · refine mem_union_right _ ((G₁.mem_cliqueFinsetOn_iff).mpr ⟨fun a haK ↦ ?_, hK⟩)
    by_contra ha₂; obtain ⟨b, hbK, hb₁⟩ := not_subset.mp hsub1
    have hab : a ≠ b := fun h ↦ hb₁ (h ▸ (mem_union.mp (hcov ▸ mem_univ a)).resolve_right ha₂)
    exact hnocross a ha₂ b hb₁ (hle (hK.isClique haK hbK hab))

private lemma card_sdiff_le_add_of_cover {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ G₁ : SimpleGraph V} [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] {V₁ V₂ : Finset V}
    (hcov : V₁ ∪ V₂ = Finset.univ) (hnocross : ∀ a, a ∉ V₂ → ∀ b, b ∉ V₁ → ¬ G₀.Adj a b) :
    #(G₀.edgeFinset \ G₁.edgeFinset) ≤ #(sdiffEdgesOn G₀ G₁ V₁) + #(sdiffEdgesOn G₀ G₁ V₂) := by
  refine (card_le_card (t := sdiffEdgesOn G₀ G₁ V₁ ∪ sdiffEdgesOn G₀ G₁ V₂) fun e he ↦ ?_).trans
    (card_union_le _ _); rcases e with ⟨a, b⟩
  have hadj : G₀.Adj a b := mem_edgeFinset.mp (mem_sdiff.mp he).1
  by_cases hsub1 : ∀ x ∈ s(a, b), x ∈ V₁
  · exact mem_union_left _ (mem_filter.mpr ⟨he, hsub1⟩)
  · refine mem_union_right _ (mem_filter.mpr ⟨he, fun x hx ↦ by_contra fun hx₂ ↦ ?_⟩)
    push Not at hsub1; obtain ⟨y, hy, hy₁⟩ := hsub1
    have hxy : x ≠ y := fun h ↦ hy₁ (h ▸ (mem_union.mp (hcov ▸ mem_univ x)).resolve_right hx₂)
    rcases Sym2.mem_iff.mp hx with hx' | hx' <;> rcases Sym2.mem_iff.mp hy with hy' | hy' <;>
      first | exact hxy (hx'.trans hy'.symm) | exact hnocross a (hx' ▸ hx₂) b (hy' ▸ hy₁) hadj |
        exact hnocross b (hx' ▸ hx₂) a (hy' ▸ hy₁) hadj.symm

private lemma strong_ind_bound_aux {k B : ℕ} (hk3 : 3 ≤ k)
    (P : ∀ (W : Type _) [Fintype W] [DecidableEq W] (H₀ H₁ : SimpleGraph W)
      [DecidableRel H₀.Adj] [DecidableRel H₁.Adj], Prop)
    (hP_ind : ∀ (W : Type _) [Fintype W] [DecidableEq W] (H₀ H₁ : SimpleGraph W)
      [DecidableRel H₀.Adj] [DecidableRel H₁.Adj] (S : Finset W),
      P W H₀ H₁ → P S (H₀.induce S) (H₁.induce S))
    (f : ∀ (W : Type _) [Fintype W] [DecidableEq W] (H₀ H₁ : SimpleGraph W)
      [DecidableRel H₀.Adj] [DecidableRel H₁.Adj], ℕ)
    (hbase : ∀ (W : Type _) [Fintype W] [DecidableEq W] (H₀ H₁ : SimpleGraph W)
      [DecidableRel H₀.Adj] [DecidableRel H₁.Adj], 1 ≤ Fintype.card W → Fintype.card W ≤ k - 1 →
      H₀.IsLongCycleFree k → P W H₀ H₁ → (k - 2) * f W H₀ H₁ ≤ (Fintype.card W - 1) * B)
    (h2conn : ∀ (W : Type _) [Fintype W] [DecidableEq W] (H₀ H₁ : SimpleGraph W)
      [DecidableRel H₀.Adj] [DecidableRel H₁.Adj], k ≤ Fintype.card W → H₀.IsLongCycleFree k →
      P W H₀ H₁ → H₀.IsVertexConnected 2 → (k - 2) * f W H₀ H₁ ≤ (Fintype.card W - 1) * B)
    (hsplit : ∀ (W : Type _) [Fintype W] [DecidableEq W] (H₀ H₁ : SimpleGraph W)
      [DecidableRel H₀.Adj] [DecidableRel H₁.Adj] {V₁ V₂ : Finset W}, V₁ ∪ V₂ = Finset.univ →
      (∀ a, a ∉ V₂ → ∀ b, b ∉ V₁ → ¬ H₀.Adj a b) → P W H₀ H₁ →
      f W H₀ H₁ ≤ f V₁ (H₀.induce V₁) (H₁.induce V₁) + f V₂ (H₀.induce V₂) (H₁.induce V₂))
    {V : Type*} [Fintype V] [DecidableEq V] (G₀ G₁ : SimpleGraph V)
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] (hn : 1 ≤ Fintype.card V)
    (hG₀ : G₀.IsLongCycleFree k) (hP : P V G₀ G₁) :
    (k - 2) * f V G₀ G₁ ≤ (Fintype.card V - 1) * B := by
  suffices aux : ∀ n : ℕ, ∀ (W : Type _) [Fintype W] [DecidableEq W]
      (H₀ H₁ : SimpleGraph W) [DecidableRel H₀.Adj] [DecidableRel H₁.Adj], Fintype.card W = n →
      1 ≤ n → H₀.IsLongCycleFree k → P W H₀ H₁ → (k - 2) * f W H₀ H₁ ≤ (n - 1) * B from
    aux (Fintype.card V) V G₀ G₁ rfl hn hG₀ hP
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ H₀ H₁ _ _ hW hn1 hH₀ hPW; by_cases hnk : n ≤ k - 1
    · simpa [hW] using hbase W H₀ H₁ (hW ▸ hn1) (hW ▸ hnk) hH₀ hPW
    by_cases hc2 : H₀.IsVertexConnected 2
    · simpa [hW] using h2conn W H₀ H₁ (by omega) hH₀ hPW hc2
    obtain ⟨V₁, V₂, hcov, hV₁1, hV₂1, _, _, hsum_le, hnocross⟩ :=
      exists_cover_of_not_isVertexConnected_two (G₀ := H₀) (by omega) hc2
    have hsub := Nat.mul_le_mul_left (k - 2) (hsplit W H₀ H₁ hcov hnocross hPW)
    have h1 := ih (#V₁) (by omega) V₁ (H₀.induce V₁) (H₁.induce V₁)
      (Fintype.card_coe V₁) hV₁1 (hH₀.induce _) (hP_ind W H₀ H₁ V₁ hPW)
    have h2 := ih (#V₂) (by omega) V₂ (H₀.induce V₂) (H₁.induce V₂)
      (Fintype.card_coe V₂) hV₂1 (hH₀.induce _) (hP_ind W H₀ H₁ V₂ hPW)
    exact (by linarith : (k - 2) * f W H₀ H₁ ≤ ((#V₁ - 1) + (#V₂ - 1)) * B).trans
      (Nat.mul_le_mul_right _ (hW ▸ hsum_le))

/-- **Luo's clique bound (2018)**: in any finite simple graph `G` on `Fintype.card V ≥ 1` vertices
containing no cycle of length at least `k` (`k ≥ 3`), for every `r ≥ 2`,
`(k - 2) * #(G.cliqueFinset r) ≤ (Fintype.card V - 1) * (k - 1).choose r`. -/
theorem IsLongCycleFree.card_cliqueFinset_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k)
    (hn : 1 ≤ Fintype.card V) (hG : G.IsLongCycleFree k) :
    (k - 2) * #(G.cliqueFinset r) ≤ (Fintype.card V - 1) * (k - 1).choose r := by
  refine strong_ind_bound_aux hk (fun _ _ _ H₀ H₁ _ _ ↦ H₀ = H₁)
    (fun _ _ _ _ _ _ _ S h ↦ congrArg (·.induce S) h)
    (fun W _ _ _ H₁ _ _ ↦ #(H₁.cliqueFinset r)) ?_ ?_ ?_ G G hn hG rfl
  · intro W _ _ _ H₁ _ _ hn1 hnk _ _
    have hle : #(H₁.cliqueFinset r) ≤ (Fintype.card W).choose r := by
      rw [← H₁.card_cliqueFinsetOn_univ r, ← card_univ]; exact H₁.card_cliqueFinsetOn_le _ r
    exact (Nat.mul_le_mul_left _ hle).trans (mul_choose_le_mul_choose hr hn1 hnk)
  · intro W _ _ H₀ H₁ _ _ hnW hH₀ hEq hc2; subst hEq; by_cases hk5 : 5 ≤ k
    · obtain ⟨t, ht2, htk, hcore⟩ := hH₀.exists_card_disintegrationCore_le hk5 hnW hc2
      have hpeel := peel_cliqueFinsetOn_le (G := H₀) (t := t) (m := k - t) (r := r)
        (S := Finset.univ) (subset_univ _) hcore (by rw [card_univ]; omega)
      rw [H₀.card_cliqueFinsetOn_univ r, card_univ] at hpeel
      have hm1 := mul_choose_le_mul_choose hr (n := k - t) (m := k - 1) (by omega) (by omega)
      rw [show k - 1 - 1 = k - 2 by omega] at hm1
      exact peel_step_mul_le (by omega) hnW hm1 (mul_choose_pred_le_choose hr hk5 ht2 htk) hpeel
    · rcases (by omega : k = 3 ∨ k = 4) with rfl | rfl
      · exact (not_isVertexConnected_two_of_isLongCycleFree_three hc2 hH₀).elim
      · exact (not_isVertexConnected_two_of_isLongCycleFree_four (by omega) hc2 hH₀).elim
  · intro W _ _ H₀ _ _ _ V₁ V₂ hcov hnocross hEq; subst hEq
    rw [H₀.card_cliqueFinset_induce_eq_card_cliqueFinsetOn V₁ r,
      H₀.card_cliqueFinset_induce_eq_card_cliqueFinsetOn V₂ r]
    exact card_cliqueFinset_le_add_of_cover (r := r) le_rfl hcov hnocross

/-- **Mixed clique-plus-residual-edge bound**: if `G₀` is a finite simple graph on
`Fintype.card V ≥ 1` vertices containing no cycle of length at least `k`, and `G₁ ≤ G₀` is a
spanning subgraph, then for every `r ≥ 3` with `k ≥ r + 3`,
`(k - 2) * (#(G₁.cliqueFinset r) + #(G₀.edgeFinset \ G₁.edgeFinset)) ≤
  (Fintype.card V - 1) * (k - 1).choose r`. -/
theorem IsLongCycleFree.card_cliqueFinset_add_sdiff_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ G₁ : SimpleGraph V} [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    {r k : ℕ} (hr : 3 ≤ r) (hrk : r + 3 ≤ k) (hn : 1 ≤ Fintype.card V)
    (hG₀ : G₀.IsLongCycleFree k) (hle : G₁ ≤ G₀) :
    (k - 2) * (#(G₁.cliqueFinset r) + #(G₀.edgeFinset \ G₁.edgeFinset)) ≤
      (Fintype.card V - 1) * (k - 1).choose r := by
  refine strong_ind_bound_aux (by omega) (fun _ _ _ H₀ H₁ _ _ ↦ H₁ ≤ H₀)
    (fun _ _ _ _ _ _ _ _ h _ _ h' ↦ h h')
    (fun W _ _ H₀ H₁ _ _ ↦ #(H₁.cliqueFinset r) + #(H₀.edgeFinset \ H₁.edgeFinset))
    ?_ ?_ ?_ G₀ G₁ hn hG₀ hle
  · intro W _ _ H₀ H₁ _ _ hn1 hnk _ _
    have hsub : H₀.edgeFinset \ H₁.edgeFinset ⊆ sdiffEdgesOn ⊤ H₁ Finset.univ := fun e he ↦ by
      rcases e with ⟨a, b⟩; rw [mem_sdiff, mem_edgeFinset, mem_edgeFinset] at he
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_edgeFinset.mpr he.1.ne,
        by simpa [mem_edgeFinset] using he.2⟩, fun _ _ ↦ mem_univ _⟩
    have hbase : #(H₁.cliqueFinset r) + #(H₀.edgeFinset \ H₁.edgeFinset) ≤
        max ((Fintype.card W).choose r) ((Fintype.card W).choose 2) := by
      rw [← H₁.card_cliqueFinsetOn_univ r]
      exact (Nat.add_le_add_left (card_le_card hsub) _).trans
        (by simpa [card_univ] using card_cliqueFinsetOn_add_sdiffEdgesOn_top_le hr H₁ Finset.univ)
    have hm_r := mul_choose_le_mul_choose (by omega : 2 ≤ r) hn1 hnk
    rw [show k - 1 - 1 = k - 2 by omega] at hm_r; exact (Nat.mul_le_mul_left _ hbase).trans
      (mul_max_le_of_le hm_r (mul_choose_two_le_mul_choose hr hrk hn1 hnk))
  · intro W _ _ H₀ H₁ _ _ hnW hH₀ hleH hc2
    obtain ⟨t, ht2, htk, hcore⟩ := hH₀.exists_card_disintegrationCore_le (by omega) hnW hc2
    have hpeel := peel_mixed_le hleH hr (t := t) (m := k - t)
      (S := Finset.univ) (subset_univ _) hcore (by rw [card_univ]; omega)
    rw [H₁.card_cliqueFinsetOn_univ r, show sdiffEdgesOn H₀ H₁ Finset.univ =
      H₀.edgeFinset \ H₁.edgeFinset by ext e; simp [sdiffEdgesOn], card_univ] at hpeel
    have hm_r := mul_choose_le_mul_choose (by omega : 2 ≤ r) (n := k - t) (m := k - 1)
      (by omega) (by omega)
    rw [show k - 1 - 1 = k - 2 by omega] at hm_r; exact peel_step_mul_le (by omega) hnW
      (mul_max_le_of_le hm_r (mul_choose_two_le_mul_choose hr hrk (by omega) (by omega)))
      (mul_max_choose_pred_le_choose hr hrk ht2 htk) hpeel
  · intro W _ _ H₀ H₁ _ _ V₁ V₂ hcov hnocross hleH
    rw [H₁.card_cliqueFinset_induce_eq_card_cliqueFinsetOn V₁ r,
      card_sdiff_induce_eq_sdiffEdgesOn H₀ H₁ V₁,
      H₁.card_cliqueFinset_induce_eq_card_cliqueFinsetOn V₂ r,
      card_sdiff_induce_eq_sdiffEdgesOn H₀ H₁ V₂]
    have h1 := card_cliqueFinset_le_add_of_cover (r := r) hleH hcov hnocross
    have h2 := card_sdiff_le_add_of_cover (G₁ := H₁) hcov hnocross; omega

end LuoAndMixedBounds

/-! ### Non-vacuity and sharpness witnesses on `Fin 5` -/

section SharpnessWitnesses

/-- Any simple graph on fewer than `k` vertices is `k`-long-cycle-free. -/
theorem isLongCycleFree_of_card_lt {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V < k) : G.IsLongCycleFree k := by
  classical
  intro u c hc; have hle : c.support.tail.toFinset.card ≤ Fintype.card V := card_le_univ _
  rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support,
    Nat.add_sub_cancel] at hle; omega

/-- Sharpness of Luo's clique bound on `(⊤ : SimpleGraph (Fin 5))` at `r = 3, k = 6`. -/
theorem card_cliqueFinset_top_fin5_mul_eq : (⊤ : SimpleGraph (Fin 5)).IsLongCycleFree 6 ∧
    (6 - 2) * #((⊤ : SimpleGraph (Fin 5)).cliqueFinset 3) =
      (Fintype.card (Fin 5) - 1) * (6 - 1).choose 3 :=
  ⟨isLongCycleFree_of_card_lt _ (by decide), by decide⟩

/-- Sharpness of the mixed bound on `G₀ = ⊤`, `G₁ = ⊥` over `Fin 5` at `r = 3, k = 6`. -/
theorem card_cliqueFinset_add_sdiff_bot_top_fin5_eq :
    (6 - 2) * (#((⊥ : SimpleGraph (Fin 5)).cliqueFinset 3) +
      #((⊤ : SimpleGraph (Fin 5)).edgeFinset \ (⊥ : SimpleGraph (Fin 5)).edgeFinset)) =
        (Fintype.card (Fin 5) - 1) * (6 - 1).choose 3 := by
  simp only [edgeFinset_bot, sdiff_empty]; decide

/-- Threshold sharpness on `(⊤ : SimpleGraph (Fin 5))`: it is not `5`-long-cycle-free. -/
theorem not_isLongCycleFree_five_top_fin5 : ¬ (⊤ : SimpleGraph (Fin 5)).IsLongCycleFree 5 := by
  intro h; have := h.card_cliqueFinset_mul_le (r := 3) (by decide) (by decide) (by decide)
  revert this; decide

end SharpnessWitnesses

end SimpleGraph

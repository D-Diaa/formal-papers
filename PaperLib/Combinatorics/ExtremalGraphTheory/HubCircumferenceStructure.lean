module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# Hub-Complement Structure of 2-Connected Graphs of Bounded Circumference

This module establishes, under standard Lean axioms, structural cycle-obstruction theorems for
a $2$-vertex-connected $C_{\ge k}$-free graph $G$ containing a $t$-vertex hub $A$
($t = \lfloor (k - 1) / 2 \rfloor \ge 2$) with a large common neighborhood
$Y \subseteq V \setminus A$.

## Main declarations

* `SimpleGraph.isIndepSet_compl_of_hub_of_isLongCycleFree_odd`: for odd circumference
  $k = 2t + 1$, every edge of $G$ meets $A$ (so $V \setminus A$ is independent).
* `SimpleGraph.exists_hub_path_of_component`: every connected component $D$ of $G - A$ with
  $|D| \ge 2$ admits a simple path of length at least $3$ between two distinct vertices of $A$
  whose internal vertices lie in $D$.
* `SimpleGraph.not_fully_joined_pair_and_hub_path_even`: for even circumference $k = 2t + 2$,
  a fully-joined $K_2$ outside $A$ cannot coexist with a disjoint simple path of length at least
  $3$ between two distinct vertices of $A$.
* `SimpleGraph.card_eq_two_or_star_indep_of_component_even`: for even circumference $k = 2t + 2$,
  every connected component $D$ of $G - A$ with $|D| \ge 2$ either has $|D| = 2$ or has a
  vertex $c_1 \in D$ and $a_1 \in A$ such that $D \setminus \{c_1\}$ is an independent set whose
  only possible neighbor in $A$ is $a_1$.
-/

public section

namespace SimpleGraph

private lemma exists_alternating_path {V : Type*} {G : SimpleGraph V} :
    ∀ (L Z : List V) (u v : V),
      L.Nodup → Z.Nodup → L.Disjoint Z →
      u ≠ v → u ∉ L → v ∉ L → u ∉ Z → v ∉ Z →
      Z.length = L.length + 1 →
      (∀ z ∈ Z, G.Adj u z ∧ G.Adj v z ∧ ∀ a ∈ L, G.Adj a z) →
      ∃ p : G.Walk u v, p.IsPath ∧ p.length = 2 * (L.length + 1) ∧
        ∀ x ∈ p.support, x = u ∨ x = v ∨ x ∈ L ∨ x ∈ Z := by
  intro L
  induction L with
  | nil =>
    intro Z u v _ _ _ huv _ _ huZ hvZ hlen hadj
    cases Z with
    | nil => simp at hlen
    | cons z Z' =>
      cases Z' with
      | cons _ _ => simp at hlen
      | nil =>
        have hz := hadj z (List.mem_cons_self ..)
        have hzu : u ≠ z := fun h ↦ huZ (h ▸ List.mem_cons_self ..)
        have hzv : z ≠ v := fun h ↦ hvZ (h ▸ List.mem_cons_self ..)
        refine ⟨Walk.cons hz.1 (Walk.cons hz.2.1.symm Walk.nil), ?_, rfl, ?_⟩
        · refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil ?_) ?_
          · simp [hzv]
          · simp [hzu, huv]
        · intro x hx
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr (List.mem_cons_self ..)))
          · exact Or.inr (Or.inl rfl)
  | cons a L' ih =>
    intro Z u v hLnd hZnd hLZ huv huL hvL huZ hvZ hlen hadj
    cases Z with
    | nil => simp at hlen
    | cons z Z' =>
      rw [List.nodup_cons] at hLnd hZnd
      have ha_notZ' : a ∉ Z' := fun h ↦ hLZ (List.mem_cons_self ..) (List.mem_cons_of_mem z h)
      have ha_nez : a ≠ z := fun h ↦ hLZ (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
      have hLZ' : L'.Disjoint Z' := fun x hxL hxZ ↦
        hLZ (List.mem_cons_of_mem a hxL) (List.mem_cons_of_mem z hxZ)
      have hav : a ≠ v := fun h ↦ hvL (h ▸ List.mem_cons_self ..)
      have hau : u ≠ a := fun h ↦ huL (h ▸ List.mem_cons_self ..)
      have hzu : u ≠ z := fun h ↦ huZ (h ▸ List.mem_cons_self ..)
      have hadj' : ∀ z' ∈ Z', G.Adj a z' ∧ G.Adj v z' ∧ ∀ b ∈ L', G.Adj b z' := by
        intro z' hz'
        have hz := hadj z' (List.mem_cons_of_mem z hz')
        exact ⟨hz.2.2 a (List.mem_cons_self ..), hz.2.1,
          fun b hb ↦ hz.2.2 b (List.mem_cons_of_mem a hb)⟩
      obtain ⟨p', hp', hplen', hpsup'⟩ :=
        ih Z' a v hLnd.2 hZnd.2 hLZ' hav hLnd.1
          (fun h ↦ hvL (List.mem_cons_of_mem a h)) ha_notZ'
          (fun h ↦ hvZ (List.mem_cons_of_mem z h)) (by simpa using hlen) hadj'
      have hz0 := hadj z (List.mem_cons_self ..)
      have hz_not_p' : z ∉ p'.support := by
        intro hmem
        rcases hpsup' z hmem with rfl | rfl | hL' | hZ'
        · exact ha_nez rfl
        · exact hvZ (List.mem_cons_self ..)
        · exact hLZ (List.mem_cons_of_mem a hL') (List.mem_cons_self ..)
        · exact hZnd.1 hZ'
      have hu_not_p' : u ∉ p'.support := by
        intro hmem
        rcases hpsup' u hmem with rfl | rfl | hL' | hZ'
        · exact hau rfl
        · exact huv rfl
        · exact huL (List.mem_cons_of_mem a hL')
        · exact huZ (List.mem_cons_of_mem z hZ')
      refine ⟨Walk.cons hz0.1 (Walk.cons (hz0.2.2 a (List.mem_cons_self ..)).symm p'), ?_, ?_, ?_⟩
      · refine Walk.IsPath.cons (Walk.IsPath.cons hp' hz_not_p') ?_
        simp only [Walk.support_cons, List.mem_cons, not_or]
        exact ⟨hzu, hu_not_p'⟩
      · simp only [Walk.length_cons, hplen', List.length_cons]; omega
      · intro x hx
        simp only [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr (List.mem_cons_self ..)))
        · rcases hpsup' x hx with rfl | rfl | hL' | hZ'
          · exact Or.inr (Or.inr (Or.inl (List.mem_cons_self ..)))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem a hL')))
          · exact Or.inr (Or.inr (Or.inr (List.mem_cons_of_mem z hZ')))

private lemma exists_cycle_of_hub_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A Y : Finset V} {t : ℕ} (ht : 2 ≤ t) (hA : A.card = t) (hAY : Disjoint A Y)
    (hjoin : ∀ y ∈ Y, ∀ a ∈ A, G.Adj y a)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hne : a₁ ≠ a₂)
    {p : G.Walk a₁ a₂} (hp : p.IsPath)
    (hint : ∀ x ∈ p.support, x ∈ A → x = a₁ ∨ x = a₂)
    (hYrem : t - 1 ≤ (Y \ p.support.toFinset).card) :
    ∃ c : G.Walk a₁ a₁, c.IsCycle ∧ c.length = p.length + 2 * (t - 1) := by
  let Arem := (A.erase a₁).erase a₂
  have hArem_card : Arem.card = t - 2 := by
    have ha₂' : a₂ ∈ A.erase a₁ := Finset.mem_erase.mpr ⟨hne.symm, ha₂⟩
    rw [Finset.card_erase_of_mem ha₂', Finset.card_erase_of_mem ha₁, hA]; omega
  obtain ⟨Ysub, hYsub, hYsub_card⟩ := Finset.exists_subset_card_eq hYrem
  let L := Arem.toList
  let Z := Ysub.toList
  have hL_len : L.length = t - 2 := by rw [Finset.length_toList, hArem_card]
  have hZ_len : Z.length = L.length + 1 := by
    rw [Finset.length_toList, hYsub_card, hL_len]; omega
  have hLZ : L.Disjoint Z := by
    intro x hxL hxZ
    rw [Finset.mem_toList] at hxL hxZ
    exact Finset.disjoint_left.mp hAY
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxL))
      (Finset.mem_sdiff.mp (hYsub hxZ)).1
  have ha₂_notL : a₂ ∉ L := by simp [L, Arem]
  have ha₁_notL : a₁ ∉ L := by simp [L, Arem]
  have ha₂_notZ : a₂ ∉ Z := fun h ↦
    Finset.disjoint_left.mp hAY ha₂ (Finset.mem_sdiff.mp (hYsub (Finset.mem_toList.mp h))).1
  have ha₁_notZ : a₁ ∉ Z := fun h ↦
    Finset.disjoint_left.mp hAY ha₁ (Finset.mem_sdiff.mp (hYsub (Finset.mem_toList.mp h))).1
  have hadj : ∀ z ∈ Z, G.Adj a₂ z ∧ G.Adj a₁ z ∧ ∀ a ∈ L, G.Adj a z := by
    intro z hz
    have hzY : z ∈ Y := (Finset.mem_sdiff.mp (hYsub (Finset.mem_toList.mp hz))).1
    refine ⟨(hjoin z hzY a₂ ha₂).symm, (hjoin z hzY a₁ ha₁).symm, fun a ha ↦ ?_⟩
    have haA : a ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.mp ha))
    exact (hjoin z hzY a haA).symm
  obtain ⟨q, hq, hqlen, hqsup⟩ :=
    exists_alternating_path L Z a₂ a₁ (Finset.nodup_toList _) (Finset.nodup_toList _) hLZ
      hne.symm ha₂_notL ha₁_notL ha₂_notZ ha₁_notZ hZ_len hadj
  have hid : p.InternallyDisjoint q.reverse := by
    rw [Walk.internallyDisjoint_def]
    intro x hxp hxq
    rw [Walk.support_reverse, List.mem_reverse] at hxq
    rcases hqsup x hxq with rfl | rfl | hxL | hxZ
    · exact Or.inr rfl
    · exact Or.inl rfl
    · have hxA : x ∈ A :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.mp hxL))
      rcases hint x hxp hxA with rfl | rfl
      · exact absurd hxL ha₁_notL
      · exact absurd hxL ha₂_notL
    · exact absurd (List.mem_toFinset.mpr hxp)
        (Finset.mem_sdiff.mp (hYsub (Finset.mem_toList.mp hxZ))).2
  have hpq_ne : p ≠ q.reverse := by
    intro hEq
    have hq_len_ge : 2 ≤ q.length := by rw [hqlen]; omega
    have hmid : q.getVert 1 ∈ q.support := Walk.getVert_mem_support q 1
    have hmid_ne2 : q.getVert 1 ≠ a₂ := by
      intro heq
      have h0 : q.getVert 0 = a₂ := Walk.getVert_zero q
      have hadj1 : G.Adj (q.getVert 0) (q.getVert 1) := q.adj_getVert_succ (by omega)
      rw [h0, heq] at hadj1; exact G.loopless.irrefl _ hadj1
    have hmid_ne1 : q.getVert 1 ≠ a₁ := by
      intro heq
      have h1 : q.support[1]'(by rw [Walk.length_support]; omega) = q.getVert 1 :=
        (Walk.getVert_eq_support_getElem q (by omega)).symm
      have h2 : q.support[q.length]'(by rw [Walk.length_support]; omega) = a₁ := by
        rw [← Walk.getVert_eq_support_getElem q le_rfl, Walk.getVert_length]
      have hEqIdx : (1 : ℕ) = q.length :=
        (List.Nodup.getElem_inj_iff hq.support_nodup).mp (by rw [h1, h2, heq])
      omega
    have hmem_p : q.getVert 1 ∈ p.support := by
      rw [hEq, Walk.support_reverse, List.mem_reverse]; exact hmid
    have hmem_qr : q.getVert 1 ∈ q.reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse]; exact hmid
    rcases (Walk.internallyDisjoint_def.mp hid) _ hmem_p hmem_qr with h | h
    · exact hmid_ne1 h
    · exact hmid_ne2 h
  have hcyc : (p.append q.reverse.reverse).IsCycle :=
    hid.isCycle_append_reverse hp hq.reverse hpq_ne
  rw [Walk.reverse_reverse] at hcyc
  refine ⟨p.append q, hcyc, ?_⟩
  rw [Walk.length_append, hqlen, hL_len]; omega

private lemma exists_two_disjoint_paths_between {V : Type*} [Finite V]
    {G : SimpleGraph V} (h2 : G.IsVertexConnected 2) (S A : Finset V)
    (hS : 2 ≤ S.card) (hA : 2 ≤ A.card) :
    ∃ (s a : Fin 2 → V) (P : ∀ i, G.Walk (s i) (a i)),
      (∀ i, s i ∈ S) ∧ (∀ i, a i ∈ A) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ s i → v ≠ a i → v ∉ S ∧ v ∉ A) ∧
      (P 0).support.Disjoint (P 1).support := by
  classical
  have hm := (forall_exists_walk_iff_exists_paths (G := G) S A 2).mp
  have hcond : ∀ X : Finset V, X.card < 2 →
      ∃ s ∈ S, ∃ a ∈ A, ∃ p : G.Walk s a, ∀ v ∈ p.support, v ∉ X := by
    intro X hX
    have hSX_pos : 0 < (S \ X).card := by have := Finset.le_card_sdiff X S; omega
    have hAX_pos : 0 < (A \ X).card := by have := Finset.le_card_sdiff X A; omega
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hSX_pos
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hAX_pos
    rw [Finset.mem_sdiff] at hs ha
    have hXenc : (X : Set V).encard < 2 := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hX
    obtain ⟨w⟩ := (isVertexConnected_iff.mp h2).2 hXenc ⟨s, hs.2⟩ ⟨a, ha.2⟩
    refine ⟨s, hs.1, a, ha.1, w.map (Embedding.induce (X : Set V)ᶜ).toHom, ?_⟩
    have hmem : ∀ {u₁ u₂ : ((X : Set V)ᶜ : Set V)} (q : (G.induce (X : Set V)ᶜ).Walk u₁ u₂) (v : V),
        v ∈ (q.map (Embedding.induce (X : Set V)ᶜ).toHom).support → v ∉ X := by
      intro u₁ u₂ q
      induction q with
      | nil =>
        rename_i u; intro v hv
        simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hv
        rw [hv]; exact u.2
      | @cons u _ _ _ _ ih =>
        intro v hv
        simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact u.2
        · exact ih v hv
    exact hmem w
  obtain ⟨s, a, P, hs, ha, hP, hint, hdisj⟩ := hm hcond
  exact ⟨s, a, P, hs, ha, hP, hint, hdisj (by decide : (0 : Fin 2) ≠ 1)⟩

private lemma isPath_append_of_disjoint {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x ∈ p.support, x ∈ q.support → x = v) :
    (p.append q).IsPath := by
  induction p with
  | nil => simpa using hq
  | @cons a b c hadj p' ih =>
    rw [Walk.cons_append]
    have hp' := hp.of_cons
    have ha_notp' : a ∉ p'.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    refine Walk.IsPath.cons (ih hp' hq fun x hxp hxq ↦
      hinter x (List.mem_cons_of_mem a hxp) hxq) ?_
    intro hmem
    rw [Walk.mem_support_append_iff] at hmem
    rcases hmem with h1 | h2
    · exact ha_notp' h1
    · have hav : a = c := hinter a (by simp) h2
      exact ha_notp' (hav ▸ Walk.end_mem_support p')

private lemma isPath_three {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).IsPath := by
  have hab := G.ne_of_adj h1
  have hbc := G.ne_of_adj h2
  have hcd := G.ne_of_adj h3
  refine Walk.IsPath.cons (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil ?_) ?_) ?_
  · simp [hcd]
  · simp [hbc, hbd]
  · simp [hab, hac, had]

private lemma exists_prefix_hitting {V : Type*} {G : SimpleGraph V}
    {s t : V} (p : G.Walk s t) (T : Finset V) (ht : t ∈ T) :
    ∃ (w : V) (q : G.Walk s w), q.IsPath ∧ w ∈ T ∧
      (∀ x ∈ q.support, x ∈ p.support) ∧
      ∀ x ∈ q.support, x ∈ T → x = w := by
  classical
  induction p with
  | nil =>
    rename_i u
    exact ⟨u, Walk.nil, Walk.IsPath.nil, ht, fun _ h ↦ h, fun x hx _ ↦ by simpa using hx⟩
  | @cons a b c hadj p' ih =>
    by_cases haT : a ∈ T
    · exact ⟨a, Walk.nil, Walk.IsPath.nil, haT, fun x hx ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hx; rw [hx]; simp,
        fun x hx _ ↦ by simpa using hx⟩
    · obtain ⟨w, q', hq', hwT, hq'sub, hq'T⟩ := ih ht
      by_cases haq' : a ∈ q'.support
      · let q := q'.dropUntil a haq'
        refine ⟨w, q, hq'.dropUntil haq', hwT,
          fun x hx ↦ List.mem_cons_of_mem a
            (hq'sub x (Walk.support_dropUntil_subset_support q' haq' hx)),
          fun x hx hxT ↦ hq'T x (Walk.support_dropUntil_subset_support q' haq' hx) hxT⟩
      · refine ⟨w, Walk.cons hadj q', Walk.IsPath.cons hq' haq', hwT, fun x hx ↦ ?_,
          fun x hx hxT ↦ ?_⟩
        · simp only [Walk.support_cons, List.mem_cons] at hx ⊢
          rcases hx with rfl | hx
          · exact Or.inl rfl
          · exact Or.inr (hq'sub x hx)
        · simp only [Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact absurd hxT haT
          · exact hq'T x hx hxT

/-- In a $2$-vertex-connected $C_{\ge 2t + 1}$-free graph $G$ ($t \ge 2$) that is $P_D$-free,
if a $t$-element hub $A$ has at least $D + t + 2$ common neighbors outside $A$, then every edge
of $G$ meets $A$ (i.e., $V \setminus A$ is an independent set). -/
theorem isIndepSet_compl_of_hub_of_isLongCycleFree_odd {V : Type*} [Finite V]
    {G : SimpleGraph V} {t D : ℕ} (ht : 2 ≤ t)
    (h2 : G.IsVertexConnected 2) (hcyc : G.IsLongCycleFree (2 * t + 1))
    (hpf : G.IsPathGraphFree D) {A Y : Finset V} (hA : A.card = t) (hAY : Disjoint A Y)
    (hY : D + t + 2 ≤ Y.card) (hjoin : ∀ y ∈ Y, ∀ a ∈ A, G.Adj y a) :
    ∀ u v : V, G.Adj u v → u ∈ A ∨ v ∈ A := by
  classical
  intro u v huv
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨huA, hvA⟩
  have hne : u ≠ v := G.ne_of_adj huv
  let S : Finset V := {u, v}
  obtain ⟨s, a, P, hs, ha, hP, hint, hdisj⟩ :=
    exists_two_disjoint_paths_between h2 S A (by rw [Finset.card_pair hne]) (by omega)
  have hs01 : s 0 ≠ s 1 := fun hEq ↦ hdisj (hEq ▸ Walk.start_mem_support (P 0))
    (Walk.start_mem_support (P 1))
  have ha01 : a 0 ≠ a 1 := fun hEq ↦ hdisj (hEq ▸ Walk.end_mem_support (P 0))
    (Walk.end_mem_support (P 1))
  have hs_notA : ∀ i, s i ∉ A := fun i ↦ by
    have hi := hs i; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h <;> rw [h] <;> assumption
  have hs_adj : G.Adj (s 0) (s 1) := by
    have h0 := hs 0; have h1 := hs 1
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hs01
    · rw [h0, h1]; exact huv
    · rw [h0, h1]; exact huv.symm
    · exact absurd (h0.trans h1.symm) hs01
  have hP_pos : ∀ i, 1 ≤ (P i).length := fun i ↦ by
    have haux : ∀ {x y : V} (q : G.Walk x y), x ≠ y → 1 ≤ q.length := fun q hne ↦ by
      cases q with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    exact haux (P i) fun h ↦ hs_notA i (h ▸ ha i)
  let q1 : G.Walk (s 0) (a 1) := Walk.cons hs_adj (P 1)
  have hq1_path : q1.IsPath := Walk.IsPath.cons (hP 1) fun hmem ↦
    hdisj (Walk.start_mem_support (P 0)) hmem
  let p : G.Walk (a 0) (a 1) := (P 0).reverse.append q1
  have hp_path : p.IsPath := isPath_append_of_disjoint (hP 0).reverse hq1_path fun x hx0 hx1 ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hx0
    simp only [q1, Walk.support_cons, List.mem_cons] at hx1
    rcases hx1 with rfl | hx1
    · rfl
    · exact absurd hx1 (hdisj hx0)
  have hp_int : ∀ x ∈ p.support, x ∈ A → x = a 0 ∨ x = a 1 := by
    intro x hxp hxA
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hxp
    rcases hxp with hx0 | hx1
    · by_cases hxa : x = a 0
      · exact Or.inl hxa
      · by_cases hxs : x = s 0
        · exact absurd (hxs ▸ hxA) (hs_notA 0)
        · exact absurd hxA (hint 0 x hx0 hxs hxa).2
    · simp only [q1, Walk.support_cons, List.mem_cons] at hx1
      rcases hx1 with rfl | hx1
      · exact absurd hxA (hs_notA 0)
      · by_cases hxa : x = a 1
        · exact Or.inr hxa
        · by_cases hxs : x = s 1
          · exact absurd (hxs ▸ hxA) (hs_notA 1)
          · exact absurd hxA (hint 1 x hx1 hxs hxa).2
  have hp_len : 3 ≤ p.length := by
    have h0 := hP_pos 0; have h1 := hP_pos 1
    rw [Walk.length_append, Walk.length_reverse]; simp only [q1, Walk.length_cons]; omega
  have hp_sup_le : p.support.toFinset.card ≤ D := by
    have hlt := hpf p hp_path
    have h1 := List.toFinset_card_le p.support
    rw [Walk.length_support] at h1; omega
  have hYrem : t - 1 ≤ (Y \ p.support.toFinset).card := by
    have := Finset.le_card_sdiff p.support.toFinset Y; omega
  obtain ⟨c, hc, hclen⟩ :=
    exists_cycle_of_hub_path ht hA hAY hjoin (ha 0) (ha 1) ha01 hp_path hp_int hYrem
  have := hcyc c hc; omega

/-- Every connected component $D$ of $G - A$ with $|D| \ge 2$ in a $2$-vertex-connected graph
with $|A| \ge 2$ admits a simple path of length at least $3$ between distinct vertices of $A$
whose internal vertices lie in $D$. -/
theorem exists_hub_path_of_component {V : Type*} [Finite V] {G : SimpleGraph V}
    {A D : Finset V} (h2 : G.IsVertexConnected 2) (hA : 2 ≤ A.card) (hDA : Disjoint D A)
    (hD2 : 2 ≤ D.card)
    (hDconn : ∀ u ∈ D, ∀ v ∈ D, ∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, x ∈ D)
    (hDclosed : ∀ u ∈ D, ∀ v : V, G.Adj u v → v ∈ A ∨ v ∈ D) :
    ∃ (u v a₁ a₂ : V) (p : G.Walk a₁ a₂),
      u ∈ D ∧ v ∈ D ∧ u ≠ v ∧ a₁ ∈ A ∧ a₂ ∈ A ∧ a₁ ≠ a₂ ∧ G.Adj u a₁ ∧ G.Adj v a₂ ∧
      p.IsPath ∧ 3 ≤ p.length ∧ ∀ x ∈ p.support, x ≠ a₁ → x ≠ a₂ → x ∈ D := by
  obtain ⟨s, a, P, hs, ha, hP, hint, hdisj⟩ := exists_two_disjoint_paths_between h2 D A hD2 hA
  have hs01 : s 0 ≠ s 1 := fun h ↦ hdisj (h ▸ Walk.start_mem_support (P 0))
    (Walk.start_mem_support (P 1))
  have ha01 : a 0 ≠ a 1 := fun h ↦ hdisj (h ▸ Walk.end_mem_support (P 0))
    (Walk.end_mem_support (P 1))
  have hadj_aux : ∀ {x y : V} (q : G.Walk x y), q.IsPath → x ∈ D → y ∈ A →
      (∀ z ∈ q.support, z ≠ x → z ≠ y → z ∉ D ∧ z ∉ A) → G.Adj x y := by
    intro x y q hq hxD hyA hqint
    cases q with
    | nil => exact absurd hyA (Finset.disjoint_left.mp hDA hxD)
    | @cons _ w _ hadj q' =>
      cases q' with
      | nil => exact hadj
      | @cons _ _ _ _ q'' =>
        exfalso
        have hnd := hq.support_nodup
        rw [Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons] at hnd
        have hw_ne_x : w ≠ x := fun h ↦ hnd.1 (h ▸ List.mem_cons_self ..)
        have hw_ne_y : w ≠ y := fun h ↦ hnd.2.1 (h ▸ Walk.end_mem_support q'')
        have hw_out := hqint w (by simp) hw_ne_x hw_ne_y
        rcases hDclosed x hxD w hadj with h | h
        · exact hw_out.2 h
        · exact hw_out.1 h
  have hadj_sa : ∀ i : Fin 2, G.Adj (s i) (a i) := fun i ↦
    hadj_aux (P i) (hP i) (hs i) (ha i) (hint i)
  obtain ⟨pD, hpD, hpD_mem⟩ := hDconn (s 0) (hs 0) (s 1) (hs 1)
  have hpD_pos : 1 ≤ pD.length := by
    have haux : ∀ {x y : V} (q : G.Walk x y), x ≠ y → 1 ≤ q.length := fun q hne ↦ by
      cases q with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    exact haux pD hs01
  have ha₁_notD : a 1 ∉ D := fun h ↦ Finset.disjoint_left.mp hDA h (ha 1)
  have ha₀_notD : a 0 ∉ D := fun h ↦ Finset.disjoint_left.mp hDA h (ha 0)
  let q1 : G.Walk (s 0) (a 1) := pD.append (Walk.cons (hadj_sa 1) Walk.nil)
  have hq1 : q1.IsPath := isPath_append_of_disjoint hpD
    (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj (hadj_sa 1)]))
    fun x hxp hxq ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hxq
      rcases hxq with rfl | rfl
      · rfl
      · exact absurd (hpD_mem _ hxp) ha₁_notD
  let p : G.Walk (a 0) (a 1) := Walk.cons (hadj_sa 0).symm q1
  have hp : p.IsPath := Walk.IsPath.cons hq1 fun hmem ↦ by
    rw [Walk.mem_support_append_iff] at hmem
    rcases hmem with h1 | h2
    · exact ha₀_notD (hpD_mem _ h1)
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h2
      rcases h2 with h | h
      · exact ha₀_notD (h ▸ hs 1)
      · exact ha01 h
  refine ⟨s 0, s 1, a 0, a 1, p, hs 0, hs 1, hs01, ha 0, ha 1, ha01, hadj_sa 0, hadj_sa 1,
    hp, ?_, ?_⟩
  · simp only [p, q1, Walk.length_cons, Walk.length_append, Walk.length_nil]; omega
  · intro x hxp hx0 hx1
    simp only [p, q1, Walk.support_cons, List.mem_cons] at hxp
    rcases hxp with rfl | hxp
    · exact absurd rfl hx0
    · rw [Walk.mem_support_append_iff] at hxp
      rcases hxp with h1 | h2
      · exact hpD_mem x h1
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · exact hs 1
        · exact absurd rfl hx1

/-- For even circumference $k = 2t + 2$ ($t \ge 2$), a fully-joined $K_2$ outside a $t$-hub $A$
with at least $D + t + 3$ common neighbors outside $A$ cannot coexist with a vertex-disjoint
simple path of length at least $3$ between two distinct vertices of $A$. -/
theorem not_fully_joined_pair_and_hub_path_even {V : Type*} {G : SimpleGraph V}
    {A Y : Finset V} {t D : ℕ} (ht : 2 ≤ t) (hA : A.card = t) (hAY : Disjoint A Y)
    (hY : D + t + 3 ≤ Y.card) (hjoin : ∀ y ∈ Y, ∀ a ∈ A, G.Adj y a)
    (hpf : G.IsPathGraphFree D) (hcyc : G.IsLongCycleFree (2 * t + 2))
    {d₁ d₂ : V} (hd₁A : d₁ ∉ A) (hd₂A : d₂ ∉ A) (hd₁₂ : G.Adj d₁ d₂)
    (hd₁join : ∀ a ∈ A, G.Adj d₁ a) (hd₂join : ∀ a ∈ A, G.Adj d₂ a)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₁₂ : a₁ ≠ a₂)
    {p : G.Walk a₁ a₂} (hp : p.IsPath) (hplen : 3 ≤ p.length)
    (hpint : ∀ x ∈ p.support, x ∈ A → x = a₁ ∨ x = a₂)
    (hd₁p : d₁ ∉ p.support) (hd₂p : d₂ ∉ p.support) : False := by
  classical
  by_cases ht2 : t = 2
  · let q : G.Walk a₂ a₁ :=
      Walk.cons (hd₁join a₂ ha₂).symm (Walk.cons hd₁₂ (Walk.cons (hd₂join a₁ ha₁) Walk.nil))
    have hq : q.IsPath := isPath_three (hd₁join a₂ ha₂).symm hd₁₂ (hd₂join a₁ ha₁)
      (fun h ↦ hd₂A (h ▸ ha₂)) ha₁₂.symm (fun h ↦ hd₁A (h ▸ ha₁))
    have hid : p.InternallyDisjoint q.reverse := by
      rw [Walk.internallyDisjoint_def]
      intro x hxp hxq
      rw [Walk.support_reverse, List.mem_reverse] at hxq
      simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hxq
      rcases hxq with rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd hxp hd₁p
      · exact absurd hxp hd₂p
      · exact Or.inl rfl
    have hpq_ne : p ≠ q.reverse := fun hEq ↦
      hd₁p (hEq ▸ Walk.support_reverse q ▸ List.mem_reverse.mpr (by simp [q]))
    have hc : (p.append q).IsCycle := by
      simpa using hid.isCycle_append_reverse hp hq.reverse hpq_ne
    have := hcyc (p.append q) hc
    rw [Walk.length_append] at this
    simp only [q, Walk.length_cons, Walk.length_nil] at this
    omega
  · have ha₂' : a₂ ∈ A.erase a₁ := Finset.mem_erase.mpr ⟨ha₁₂.symm, ha₂⟩
    have hA2_pos : 0 < ((A.erase a₁).erase a₂).card := by
      rw [Finset.card_erase_of_mem ha₂', Finset.card_erase_of_mem ha₁, hA]; omega
    obtain ⟨a₃, ha₃mem⟩ := Finset.card_pos.mp hA2_pos
    have ha₃₂ : a₃ ≠ a₂ := (Finset.mem_erase.mp ha₃mem).1
    have ha₃₁ : a₃ ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha₃mem)).1
    have ha₃ : a₃ ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₃mem)
    have ha₃p : a₃ ∉ p.support := fun h ↦ by
      rcases hpint a₃ h ha₃ with rfl | rfl <;> contradiction
    let q0 : G.Walk a₂ a₃ :=
      Walk.cons (hd₁join a₂ ha₂).symm (Walk.cons hd₁₂ (Walk.cons (hd₂join a₃ ha₃) Walk.nil))
    have hq0 : q0.IsPath := isPath_three (hd₁join a₂ ha₂).symm hd₁₂ (hd₂join a₃ ha₃)
      (fun h ↦ hd₂A (h ▸ ha₂)) ha₃₂.symm (fun h ↦ hd₁A (h ▸ ha₃))
    let p' : G.Walk a₁ a₃ := p.append q0
    have hp' : p'.IsPath := isPath_append_of_disjoint hp hq0 fun x hxp hxq ↦ by
      simp only [q0, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hxq
      rcases hxq with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hxp hd₁p
      · exact absurd hxp hd₂p
      · exact absurd hxp ha₃p
    let Arem := ((A.erase a₁).erase a₂).erase a₃
    have hArem_card : Arem.card = t - 3 := by
      rw [Finset.card_erase_of_mem ha₃mem, Finset.card_erase_of_mem ha₂',
        Finset.card_erase_of_mem ha₁, hA]; omega
    have hp'_sup_le : p'.support.toFinset.card ≤ D + 3 := by
      have hlt := hpf p hp
      have hsub : p'.support.toFinset ⊆ p.support.toFinset ∪ {d₁, d₂, a₃} := by
        intro x hx
        rw [List.mem_toFinset, Walk.mem_support_append_iff] at hx
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases hx with hxp | hxq
        · exact Or.inl hxp
        · simp only [q0, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hxq
          rcases hxq with rfl | rfl | rfl | rfl
          · exact Or.inl (Walk.end_mem_support p)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
      have h1 := List.toFinset_card_le p.support
      rw [Walk.length_support] at h1
      have h2 : ({d₁, d₂, a₃} : Finset V).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (by simp)))
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    have hYrem : t - 2 ≤ (Y \ p'.support.toFinset).card := by
      have := Finset.le_card_sdiff p'.support.toFinset Y; omega
    obtain ⟨Ysub, hYsub, hYsub_card⟩ := Finset.exists_subset_card_eq hYrem
    let L := Arem.toList
    let Z := Ysub.toList
    have hL_len : L.length = t - 3 := by rw [Finset.length_toList, hArem_card]
    have hZ_len : Z.length = L.length + 1 := by
      rw [Finset.length_toList, hYsub_card, hL_len]; omega
    have hLZ : L.Disjoint Z := by
      intro x hxL hxZ
      rw [Finset.mem_toList] at hxL hxZ
      exact Finset.disjoint_left.mp hAY
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxL)))
        (Finset.mem_sdiff.mp (hYsub hxZ)).1
    have ha₃_notZ : a₃ ∉ Z := fun h ↦
      Finset.disjoint_left.mp hAY ha₃ (Finset.mem_sdiff.mp (hYsub (Finset.mem_toList.mp h))).1
    have ha₁_notZ : a₁ ∉ Z := fun h ↦
      Finset.disjoint_left.mp hAY ha₁ (Finset.mem_sdiff.mp (hYsub (Finset.mem_toList.mp h))).1
    have hadj : ∀ z ∈ Z, G.Adj a₃ z ∧ G.Adj a₁ z ∧ ∀ a ∈ L, G.Adj a z := by
      intro z hz
      have hzY : z ∈ Y := (Finset.mem_sdiff.mp (hYsub (Finset.mem_toList.mp hz))).1
      refine ⟨(hjoin z hzY a₃ ha₃).symm, (hjoin z hzY a₁ ha₁).symm, fun a ha ↦ ?_⟩
      exact (hjoin z hzY a (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_toList.mp ha))))).symm
    obtain ⟨q, hq, hqlen, hqsup⟩ :=
      exists_alternating_path L Z a₃ a₁ (Finset.nodup_toList _) (Finset.nodup_toList _) hLZ
        ha₃₁ (by simp [L, Arem]) (by simp [L, Arem]) ha₃_notZ ha₁_notZ hZ_len hadj
    have hid : p'.InternallyDisjoint q.reverse := by
      rw [Walk.internallyDisjoint_def]
      intro x hxp' hxq
      rw [Walk.support_reverse, List.mem_reverse] at hxq
      rcases hqsup x hxq with rfl | rfl | hxL | hxZ
      · exact Or.inr rfl
      · exact Or.inl rfl
      · have hxA : x ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
          (Finset.mem_of_mem_erase (Finset.mem_toList.mp hxL)))
        rw [Walk.mem_support_append_iff] at hxp'
        rcases hxp' with hxp | hxq0
        · rcases hpint x hxp hxA with rfl | rfl
          · exact absurd hxL (by simp [L, Arem])
          · exact absurd hxL (by simp [L, Arem])
        · simp only [q0, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hxq0
          rcases hxq0 with rfl | rfl | rfl | rfl
          · exact absurd hxL (by simp [L, Arem])
          · exact absurd hxA hd₁A
          · exact absurd hxA hd₂A
          · exact absurd hxL (by simp [L, Arem])
      · exact absurd (List.mem_toFinset.mpr hxp')
          (Finset.mem_sdiff.mp (hYsub (Finset.mem_toList.mp hxZ))).2
    have hd₁_in_p' : d₁ ∈ p'.support := by
      rw [Walk.mem_support_append_iff]; exact Or.inr (by simp [q0])
    have hd₁_not_q : d₁ ∉ q.reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse]
      intro hmem
      rcases hqsup d₁ hmem with rfl | rfl | hxL | hxZ
      · exact hd₁A ha₃
      · exact hd₁A ha₁
      · exact hd₁A (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
          (Finset.mem_of_mem_erase (Finset.mem_toList.mp hxL))))
      · exact (Finset.mem_sdiff.mp (hYsub (Finset.mem_toList.mp hxZ))).2
          (List.mem_toFinset.mpr hd₁_in_p')
    have hpq_ne : p' ≠ q.reverse := fun hEq ↦ hd₁_not_q (hEq ▸ hd₁_in_p')
    have hc : (p'.append q).IsCycle := by
      simpa using hid.isCycle_append_reverse hp' hq.reverse hpq_ne
    have := hcyc (p'.append q) hc
    rw [Walk.length_append, Walk.length_append, hqlen, hL_len] at this
    simp only [q0, Walk.length_cons, Walk.length_nil] at this
    omega

/-- Component dichotomy for even circumference $k = 2t + 2$: any connected component $D$ of
$G - A$ with $|D| \ge 2$ either has $|D| = 2$, or admits $a_1 \in A$ and $c_1 \in D$ such that
$D \setminus \{c_1\}$ is an independent set whose only possible neighbor in $A$ is $a_1$. -/
theorem card_eq_two_or_star_indep_of_component_even {V : Type*} [Finite V]
    {G : SimpleGraph V} {A Y D : Finset V} {t Dlen : ℕ} (ht : 2 ≤ t)
    (h2 : G.IsVertexConnected 2) (hcyc : G.IsLongCycleFree (2 * t + 2))
    (hpf : G.IsPathGraphFree Dlen) (hA : A.card = t) (hAY : Disjoint A Y)
    (hY : Dlen + t + 3 ≤ Y.card) (hjoin : ∀ y ∈ Y, ∀ a ∈ A, G.Adj y a)
    (hDA : Disjoint D A) (hD2 : 2 ≤ D.card)
    (hDconn : ∀ u ∈ D, ∀ v ∈ D, ∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ p.support, x ∈ D)
    (hDclosed : ∀ u ∈ D, ∀ v : V, G.Adj u v → v ∈ A ∨ v ∈ D) :
    D.card = 2 ∨ ∃ a₁ ∈ A, ∃ c₁ ∈ D,
      (∀ x ∈ D, x ≠ c₁ → ∀ a ∈ A, G.Adj x a → a = a₁) ∧
      (∀ u ∈ D, u ≠ c₁ → ∀ v ∈ D, v ≠ c₁ → ¬ G.Adj u v) := by
  classical
  have hno4 : ∀ {a₁ a₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (_ : a₁ ≠ a₂) (p : G.Walk a₁ a₂),
      p.IsPath → (∀ x ∈ p.support, x ∈ A → x = a₁ ∨ x = a₂) → 4 ≤ p.length → False := by
    intro a₁ a₂ ha₁ ha₂ hne p hp hint hlen
    have hsup : p.support.toFinset.card ≤ Dlen := by
      have hlt := hpf p hp
      have h1 := List.toFinset_card_le p.support
      rw [Walk.length_support] at h1; omega
    have hYrem : t - 1 ≤ (Y \ p.support.toFinset).card := by
      have := Finset.le_card_sdiff p.support.toFinset Y; omega
    obtain ⟨cyc, hcyc', hclen⟩ := exists_cycle_of_hub_path ht hA hAY hjoin ha₁ ha₂ hne hp hint hYrem
    have := hcyc cyc hcyc'; omega
  by_cases hstar : ∃ a₁ ∈ A, ∃ c₁ ∈ D, ∀ x ∈ D.erase c₁, ∀ a ∈ A, G.Adj x a → a = a₁
  · right
    obtain ⟨a₁, ha₁A, c₁, hc₁D, hstar⟩ := hstar
    refine ⟨a₁, ha₁A, c₁, hc₁D, fun x hx hxc ↦ hstar x (Finset.mem_erase.mpr ⟨hxc, hx⟩), ?_⟩
    have hc₁_a₂ : ∃ a₂ ∈ A, a₂ ≠ a₁ ∧ G.Adj c₁ a₂ := by
      obtain ⟨x₁, x₂, b₁, b₂, _, hx₁D, hx₂D, _, hb₁A, hb₂A, hb₁₂, hx₁b₁, hx₂b₂, _, _, _⟩ :=
        exists_hub_path_of_component h2 (by omega) hDA hD2 hDconn hDclosed
      by_cases hb₁ : b₁ = a₁
      · have hb₂_ne : b₂ ≠ a₁ := hb₁ ▸ hb₁₂.symm
        have hx₂_eq : x₂ = c₁ := by
          by_contra hne
          exact hb₂_ne (hstar x₂ (Finset.mem_erase.mpr ⟨hne, hx₂D⟩) b₂ hb₂A hx₂b₂)
        exact ⟨b₂, hb₂A, hb₂_ne, hx₂_eq ▸ hx₂b₂⟩
      · have hx₁_eq : x₁ = c₁ := by
          by_contra hne
          exact hb₁ (hstar x₁ (Finset.mem_erase.mpr ⟨hne, hx₁D⟩) b₁ hb₁A hx₁b₁)
        exact ⟨b₁, hb₁A, hb₁, hx₁_eq ▸ hx₁b₁⟩
    obtain ⟨a₂, ha₂A, ha₂₁, hc₁a₂⟩ := hc₁_a₂
    intro u huD huc v hvD hvc huv
    have hu : u ∈ D.erase c₁ := Finset.mem_erase.mpr ⟨huc, huD⟩
    have hv : v ∈ D.erase c₁ := Finset.mem_erase.mpr ⟨hvc, hvD⟩
    have hne_uv : u ≠ v := G.ne_of_adj huv
    have hne_ac : a₁ ≠ c₁ := fun h ↦ Finset.disjoint_left.mp hDA hc₁D (h ▸ ha₁A)
    let S1 : Finset V := {u, v}
    let S2 : Finset V := {a₁, c₁}
    obtain ⟨s, b, P, hs, hb, hP, hint, hdisj⟩ :=
      exists_two_disjoint_paths_between h2 S1 S2 (by rw [Finset.card_pair hne_uv])
        (by rw [Finset.card_pair hne_ac])
    have hs01 : s 0 ≠ s 1 := fun h ↦ hdisj (h ▸ Walk.start_mem_support (P 0))
      (Walk.start_mem_support (P 1))
    have hb01 : b 0 ≠ b 1 := fun h ↦ hdisj (h ▸ Walk.end_mem_support (P 0))
      (Walk.end_mem_support (P 1))
    have hs_mem : ∀ i, s i ∈ D.erase c₁ := fun i ↦ by
      have h := hs i; simp only [S1, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h <;> rw [h] <;> assumption
    have hs_adj : G.Adj (s 0) (s 1) := by
      have h0 := hs 0; have h1 := hs 1
      simp only [S1, Finset.mem_insert, Finset.mem_singleton] at h0 h1
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
      · exact absurd (h0.trans h1.symm) hs01
      · rw [h0, h1]; exact huv
      · rw [h0, h1]; exact huv.symm
      · exact absurd (h0.trans h1.symm) hs01
    have hP_inD : ∀ i, ∀ y ∈ (P i).support, y ≠ b i → y ∈ D.erase c₁ := fun i ↦ by
      have haux : ∀ {x₁ x₂ : V} (q : G.Walk x₁ x₂), q.IsPath → x₁ ∈ D.erase c₁ →
          (∀ z ∈ q.support, z ≠ x₁ → z ≠ x₂ → z ≠ a₁ ∧ z ≠ c₁) →
          ∀ y ∈ q.support, y ≠ x₂ → y ∈ D.erase c₁ := by
        intro x₁ x₂ q
        induction q with
        | nil =>
          intro _ _ _ y hy hne
          simp only [Walk.support_nil, List.mem_singleton] at hy
          exact absurd hy hne
        | @cons x w t hadj q' ih =>
          intro hq hx1 havoid y hy hne
          simp only [Walk.support_cons, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hx1
          · by_cases hwt : w = t
            · subst hwt
              cases q' with
              | nil =>
                simp only [Walk.support_nil, List.mem_singleton] at hy
                exact absurd hy hne
              | cons _ _ =>
                exfalso
                have hnd := hq.of_cons.support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 (Walk.end_mem_support _)
            · have hwx : w ≠ x := (G.ne_of_adj hadj).symm
              have hw_av := havoid w (by simp) hwx hwt
              have hw_inD : w ∈ D.erase c₁ := Finset.mem_erase.mpr ⟨hw_av.2, by
                rcases hDclosed x (Finset.mem_of_mem_erase hx1) w hadj with hwA | hwD
                · exact absurd (hstar x hx1 w hwA hadj) hw_av.1
                · exact hwD⟩
              refine ih hq.of_cons hw_inD ?_ y hy hne
              intro z hz hzw hzt
              by_cases hzx : z = x
              · subst hzx
                exact ⟨fun h ↦ Finset.disjoint_left.mp hDA
                    (Finset.mem_of_mem_erase hx1) (h ▸ ha₁A),
                  (Finset.mem_erase.mp hx1).1⟩
              · exact havoid z (List.mem_cons_of_mem x hz) hzx hzt
      exact haux (P i) (hP i) (hs_mem i) fun z hz hzs hzb ↦ by
        have h := (hint i z hz hzs hzb).2
        simp only [S2, Finset.mem_insert, Finset.mem_singleton, not_or] at h
        exact h
    have hP_pos : ∀ i, 1 ≤ (P i).length := fun i ↦ by
      have haux : ∀ {x y : V} (q : G.Walk x y), x ≠ y → 1 ≤ q.length := fun q hne ↦ by
        cases q with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      refine haux (P i) fun hEq ↦ ?_
      have hsi := hs_mem i; have hbi := hb i
      rw [← hEq] at hbi
      simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hbi
      rcases hbi with h | h
      · exact Finset.disjoint_left.mp hDA (Finset.mem_of_mem_erase hsi) (h ▸ ha₁A)
      · exact (Finset.mem_erase.mp hsi).1 h
    have hmk : ∀ (i₀ i₁ : Fin 2), i₀ ≠ i₁ → b i₀ = a₁ → b i₁ = c₁ → False := by
      intro i₀ i₁ hi01 hb0 hb1
      have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun ⟨v, hv⟩ ↦ by
        rcases v with _ | _ | _
        · exact Or.inl rfl
        · exact Or.inr rfl
        · omega
      have hdisj' : (P i₀).support.Disjoint (P i₁).support := by
        rcases hfin2 i₀ with rfl | rfl <;> rcases hfin2 i₁ with rfl | rfl
        · exact absurd rfl hi01
        · exact hdisj
        · exact hdisj.symm
        · exact absurd rfl hi01
      have hs_adj' : G.Adj (s i₀) (s i₁) := by
        rcases hfin2 i₀ with rfl | rfl <;> rcases hfin2 i₁ with rfl | rfl
        · exact absurd rfl hi01
        · exact hs_adj
        · exact hs_adj.symm
        · exact absurd rfl hi01
      let hP0_eq : G.Walk (s i₀) a₁ := hb0 ▸ P i₀
      let hP1_eq : G.Walk (s i₁) c₁ := hb1 ▸ P i₁
      have hP0_path : hP0_eq.IsPath := by subst hb0; exact hP i₀
      have hP1_path : hP1_eq.IsPath := by subst hb1; exact hP i₁
      let p1 : G.Walk (s i₁) a₂ := hP1_eq.append (Walk.cons hc₁a₂ Walk.nil)
      have hp1_path : p1.IsPath := isPath_append_of_disjoint hP1_path
        (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hc₁a₂]))
        fun z hz1 hz2 ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz2
          rcases hz2 with rfl | rfl
          · rfl
          · exfalso
            have hz1' : z ∈ (P i₁).support := by subst hb1; exact hz1
            have hne_b : z ≠ b i₁ := by
              rw [hb1]; exact fun h ↦ Finset.disjoint_left.mp hDA hc₁D (h ▸ ha₂A)
            exact Finset.disjoint_left.mp hDA
              (Finset.mem_of_mem_erase (hP_inD i₁ z hz1' hne_b)) ha₂A
      let p2 : G.Walk (s i₀) a₂ := Walk.cons hs_adj' p1
      have hp2_path : p2.IsPath := Walk.IsPath.cons hp1_path fun hmem ↦ by
        rw [Walk.mem_support_append_iff] at hmem
        rcases hmem with h1 | h2
        · have h1' : s i₀ ∈ (P i₁).support := by subst hb1; exact h1
          exact hdisj' (Walk.start_mem_support (P i₀)) h1'
        · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at h2
          rcases h2 with h | h
          · exact (Finset.mem_erase.mp (hs_mem i₀)).1 h
          · exact Finset.disjoint_left.mp hDA
              (Finset.mem_of_mem_erase (hs_mem i₀)) (h ▸ ha₂A)
      let pbig : G.Walk a₁ a₂ := hP0_eq.reverse.append p2
      have hpbig : pbig.IsPath := isPath_append_of_disjoint hP0_path.reverse hp2_path
        fun z hz0 hz2 ↦ by
          rw [Walk.support_reverse, List.mem_reverse] at hz0
          have hz0' : z ∈ (P i₀).support := by subst hb0; exact hz0
          simp only [p2, Walk.support_cons, List.mem_cons] at hz2
          rcases hz2 with rfl | hz2
          · rfl
          · rw [Walk.mem_support_append_iff] at hz2
            rcases hz2 with h1 | h2
            · have h1' : z ∈ (P i₁).support := by subst hb1; exact h1
              exact absurd h1' (hdisj' hz0')
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at h2
              rcases h2 with h | h
              · rw [h] at hz0'
                exact absurd (hb1 ▸ Walk.end_mem_support (P i₁)) (hdisj' hz0')
              · rw [h] at hz0'
                have hne0 : a₂ ≠ b i₀ := by rw [hb0]; exact ha₂₁
                exact absurd ha₂A (Finset.disjoint_left.mp hDA
                  (Finset.mem_of_mem_erase (hP_inD i₀ a₂ hz0' hne0)))
      refine hno4 ha₁A ha₂A ha₂₁.symm pbig hpbig (fun z hz hzA ↦ ?_) ?_
      · rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
        rcases hz with hz0 | hz2
        · by_cases hza₁ : z = a₁
          · exact Or.inl hza₁
          · exfalso
            have hz0' : z ∈ (P i₀).support := by subst hb0; exact hz0
            exact Finset.disjoint_left.mp hDA
              (Finset.mem_of_mem_erase (hP_inD i₀ z hz0' (hb0.symm ▸ hza₁))) hzA
        · simp only [p2, Walk.support_cons, List.mem_cons] at hz2
          rcases hz2 with rfl | hz2
          · exact absurd hzA (Finset.disjoint_left.mp hDA
              (Finset.mem_of_mem_erase (hs_mem i₀)))
          · rw [Walk.mem_support_append_iff] at hz2
            rcases hz2 with h1 | h2
            · exfalso
              have h1' : z ∈ (P i₁).support := by subst hb1; exact h1
              have hne1 : z ≠ b i₁ := by
                rw [hb1]; exact fun h ↦ Finset.disjoint_left.mp hDA hc₁D (h ▸ hzA)
              exact Finset.disjoint_left.mp hDA
                (Finset.mem_of_mem_erase (hP_inD i₁ z h1' hne1)) hzA
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl
              · exact absurd hzA (Finset.disjoint_left.mp hDA hc₁D)
              · exact Or.inr rfl
      · have hlen0 : hP0_eq.length = (P i₀).length := by subst hb0; rfl
        have hlen1 : hP1_eq.length = (P i₁).length := by subst hb1; rfl
        have hp0p := hP_pos i₀; have hp1p := hP_pos i₁
        simp only [pbig, p2, p1, Walk.length_append, Walk.length_reverse,
          Walk.length_cons, Walk.length_nil]
        omega
    have h0 := hb 0; have h1 := hb 1
    simp only [S2, Finset.mem_insert, Finset.mem_singleton] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hb01
    · exact hmk 0 1 (by decide) h0 h1
    · exact hmk 1 0 (by decide) h1 h0
    · exact absurd (h0.trans h1.symm) hb01
  · left
    -- Star condition fails; show `D.card = 2`.
    have hYout : ∃ y₀ ∈ Y, y₀ ∉ D := by
      by_contra hall
      push Not at hall
      have hYD : 3 ≤ (Y ∩ D).card := by
        have hEq : Y ∩ D = Y := Finset.inter_eq_left.mpr hall
        rw [hEq]; omega
      obtain ⟨S3, hS3sub, hS3card⟩ := Finset.exists_subset_card_eq hYD
      obtain ⟨y₁, y₂, y₃, h12, h13, h23, hS3eq⟩ := Finset.card_eq_three.mp hS3card
      have hy1 : y₁ ∈ Y ∧ y₁ ∈ D := Finset.mem_inter.mp (hS3sub (by rw [hS3eq]; simp))
      have hy2 : y₂ ∈ Y ∧ y₂ ∈ D := Finset.mem_inter.mp (hS3sub (by rw [hS3eq]; simp))
      have hy3 : y₃ ∈ Y ∧ y₃ ∈ D := Finset.mem_inter.mp (hS3sub (by rw [hS3eq]; simp))
      obtain ⟨S2, hS2sub, hS2card⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ A.card)
      obtain ⟨a₁, a₂, ha12, hS2eq⟩ := Finset.card_eq_two.mp hS2card
      have ha1 : a₁ ∈ A := hS2sub (by rw [hS2eq]; simp)
      have ha2 : a₂ ∈ A := hS2sub (by rw [hS2eq]; simp)
      have hadjY : ∀ x y : V, x ∈ Y → x ∈ D → y ∈ Y → y ∈ D → x ≠ y → G.Adj x y := by
        intro x y hxY hxD hyY hyD hxy
        obtain ⟨p, hp, hpD⟩ := hDconn x hxD y hyD
        by_cases hlen : p.length ≤ 1
        · cases p with
          | nil => exact absurd rfl hxy
          | @cons _ w _ hadj p' =>
            cases p' with
            | nil => exact hadj
            | cons _ _ => simp at hlen
        · exfalso
          let q : G.Walk a₁ a₂ :=
            Walk.cons (hjoin x hxY a₁ ha1).symm (p.append (Walk.cons (hjoin y hyY a₂ ha2) Walk.nil))
          have hq : q.IsPath := Walk.IsPath.cons
            (isPath_append_of_disjoint hp
              (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj (hjoin y hyY a₂ ha2)]))
              fun z hzp hzq ↦ by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hzq
                rcases hzq with rfl | rfl
                · rfl
                · exact absurd ha2 (Finset.disjoint_left.mp hDA (hpD z hzp)))
            fun hmem ↦ by
              rw [Walk.mem_support_append_iff] at hmem
              rcases hmem with h1 | h2
              · exact Finset.disjoint_left.mp hDA (hpD a₁ h1) ha1
              · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at h2
                rcases h2 with h | h
                · exact Finset.disjoint_left.mp hDA hyD (h ▸ ha1)
                · exact ha12 h
          refine hno4 ha1 ha2 ha12 q hq (fun z hz hzA ↦ ?_) ?_
          · simp only [q, Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact Or.inl rfl
            · rw [Walk.mem_support_append_iff] at hz
              rcases hz with h1 | h2
              · exact absurd hzA (Finset.disjoint_left.mp hDA (hpD z h1))
              · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl
                · exact absurd hzA (Finset.disjoint_left.mp hDA hyD)
                · exact Or.inr rfl
          · simp only [q, Walk.length_cons, Walk.length_append, Walk.length_nil]; omega
      have h12adj := hadjY y₁ y₂ hy1.1 hy1.2 hy2.1 hy2.2 h12
      have h23adj := hadjY y₂ y₃ hy2.1 hy2.2 hy3.1 hy3.2 h23
      have hnotA : ∀ y ∈ D, y ∉ A := fun y hy ↦ Finset.disjoint_left.mp hDA hy
      let q : G.Walk a₁ a₂ := Walk.cons (hjoin y₁ hy1.1 a₁ ha1).symm
        (Walk.cons h12adj (Walk.cons h23adj (Walk.cons (hjoin y₃ hy3.1 a₂ ha2) Walk.nil)))
      have hq3 : (Walk.cons h12adj (Walk.cons h23adj (Walk.cons (hjoin y₃ hy3.1 a₂ ha2)
          Walk.nil))).IsPath :=
        isPath_three h12adj h23adj (hjoin y₃ hy3.1 a₂ ha2) h13
          (fun h ↦ hnotA y₁ hy1.2 (h ▸ ha2)) (fun h ↦ hnotA y₂ hy2.2 (h ▸ ha2))
      have hq : q.IsPath := Walk.IsPath.cons hq3 fun hmem ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h
        · exact hnotA y₁ hy1.2 (h ▸ ha1)
        · exact hnotA y₂ hy2.2 (h ▸ ha1)
        · exact hnotA y₃ hy3.2 (h ▸ ha1)
        · exact ha12 h
      refine hno4 ha1 ha2 ha12 q hq (fun z hz hzA ↦ ?_) (by simp [q])
      simp only [q, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz
      rcases hz with rfl | h | h | h | rfl
      · exact Or.inl rfl
      · exact absurd (h ▸ hzA) (hnotA y₁ hy1.2)
      · exact absurd (h ▸ hzA) (hnotA y₂ hy2.2)
      · exact absurd (h ▸ hzA) (hnotA y₃ hy3.2)
      · exact Or.inr rfl
    obtain ⟨y₀, hy₀Y, hy₀D⟩ := hYout
    obtain ⟨u, c₁, b₁, a₂, _, huD, hc₁D, huc₁, hb₁A, ha₂A, hb₁a₂, hub₁, hc₁a₂, _, _, _⟩ :=
      exists_hub_path_of_component h2 (by omega) hDA hD2 hDconn hDclosed
    have huc₁_adj : G.Adj u c₁ := by
      obtain ⟨pD, hpD, hpD_mem⟩ := hDconn u huD c₁ hc₁D
      by_cases hlen : pD.length ≤ 1
      · cases pD with
        | nil => exact absurd rfl huc₁
        | @cons _ w _ hadj p' =>
          cases p' with
          | nil => exact hadj
          | cons _ _ => simp at hlen
      · exfalso
        let q : G.Walk b₁ a₂ := Walk.cons hub₁.symm (pD.append (Walk.cons hc₁a₂ Walk.nil))
        have hq : q.IsPath := Walk.IsPath.cons
          (isPath_append_of_disjoint hpD
            (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hc₁a₂]))
            fun z hzp hzq ↦ by
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hzq
              rcases hzq with rfl | rfl
              · rfl
              · exact absurd ha₂A (Finset.disjoint_left.mp hDA (hpD_mem z hzp)))
          fun hmem ↦ by
            rw [Walk.mem_support_append_iff] at hmem
            rcases hmem with h1 | h2
            · exact Finset.disjoint_left.mp hDA (hpD_mem b₁ h1) hb₁A
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at h2
              rcases h2 with h | h
              · exact Finset.disjoint_left.mp hDA hc₁D (h ▸ hb₁A)
              · exact hb₁a₂ h
        refine hno4 hb₁A ha₂A hb₁a₂ q hq (fun z hz hzA ↦ ?_) ?_
        · simp only [q, Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact Or.inl rfl
          · rw [Walk.mem_support_append_iff] at hz
            rcases hz with h1 | h2
            · exact absurd hzA (Finset.disjoint_left.mp hDA (hpD_mem z h1))
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl
              · exact absurd hzA (Finset.disjoint_left.mp hDA hc₁D)
              · exact Or.inr rfl
        · simp only [q, Walk.length_cons, Walk.length_append, Walk.length_nil]; omega
    have hstep : ∀ {u₀ c₀ b₀ a₀ x : V},
        u₀ ∈ D → c₀ ∈ D → u₀ ≠ c₀ → b₀ ∈ A → a₀ ∈ A → b₀ ≠ a₀ →
        G.Adj u₀ b₀ → G.Adj c₀ a₀ → G.Adj u₀ c₀ →
        x ∈ D → x ≠ u₀ → x ≠ c₀ → G.Adj x u₀ → False := by
      intro u₀ c₀ b₀ a₀ x hu₀D hc₀D hu₀c₀ hb₀A ha₀A hb₀a₀ hu₀b₀ hc₀a₀ hu₀c₀adj hxD hxu₀ hxc₀ hxu₀adj
      have henc : ({u₀} : Set V).encard < 2 := by rw [Set.encard_singleton]; norm_num
      have hy₀_ne_u₀ : y₀ ≠ u₀ := fun h ↦ hy₀D (h ▸ hu₀D)
      obtain ⟨w0⟩ := (isVertexConnected_iff.mp h2).2 henc ⟨x, hxu₀⟩ ⟨y₀, hy₀_ne_u₀⟩
      let p0 : G.Walk x y₀ := w0.map (Embedding.induce ({u₀} : Set V)ᶜ).toHom
      have hp0_neu₀ : ∀ z ∈ p0.support, z ≠ u₀ := by
        have hmem : ∀ {s₁ s₂ : (({u₀} : Set V)ᶜ : Set V)}
            (q : (G.induce ({u₀} : Set V)ᶜ).Walk s₁ s₂) (z : V),
            z ∈ (q.map (Embedding.induce ({u₀} : Set V)ᶜ).toHom).support → z ≠ u₀ := by
          intro s₁ s₂ q
          induction q with
          | nil =>
            rename_i s; intro z hz
            simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hz
            rw [hz]; exact s.2
          | @cons s _ _ _ _ ih =>
            intro z hz
            simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact s.2
            · exact ih z hz
        exact hmem w0
      have hp0_hits_A : ∃ z ∈ p0.support, z ∈ A := by
        by_contra hnoA
        push Not at hnoA
        have hallD : ∀ {s₁ s₂ : V} (q : G.Walk s₁ s₂), s₁ ∈ D →
            (∀ z ∈ q.support, z ∉ A) → s₂ ∈ D := by
          intro s₁ s₂ q
          induction q with
          | nil => intro hs _; exact hs
          | @cons s w _ hadj _ ih =>
            intro hs hnotA
            rcases hDclosed s hs w hadj with hwA | hwD
            · exact absurd hwA (hnotA w (by simp))
            · exact ih hwD fun z hz ↦ hnotA z (List.mem_cons_of_mem s hz)
        exact hy₀D (hallD p0 hxD hnoA)
      obtain ⟨a_hit, ha_hit_p0, ha_hit_A⟩ := hp0_hits_A
      let T1 : Finset V := insert c₀ A
      obtain ⟨wend, q, hq, hwendT1, hq_sub, hq_first⟩ :=
        exists_prefix_hitting (p0.takeUntil a_hit ha_hit_p0) T1
          (Finset.mem_insert_of_mem ha_hit_A)
      have hq_neu₀ : ∀ z ∈ q.support, z ≠ u₀ := fun z hz ↦
        hp0_neu₀ z (Walk.support_takeUntil_subset_support _ _ (hq_sub z hz))
      have hq_pos : 1 ≤ q.length := by
        cases q with
        | nil =>
          exfalso
          rcases Finset.mem_insert.mp hwendT1 with h | h
          · exact hxc₀ h
          · exact Finset.disjoint_left.mp hDA hxD h
        | cons _ _ => simp
      have hwend_eq_a₀ : wend = a₀ := by
        rcases Finset.mem_insert.mp hwendT1 with rfl | hwendA
        · exfalso
          let pbig : G.Walk b₀ a₀ := Walk.cons hu₀b₀.symm (Walk.cons hxu₀adj.symm
            (q.append (Walk.cons hc₀a₀ Walk.nil)))
          have hpbig : pbig.IsPath := by
            have h1 : (q.append (Walk.cons hc₀a₀ Walk.nil)).IsPath :=
              isPath_append_of_disjoint hq
                (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hc₀a₀]))
                fun z hzq hza ↦ by
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at hza
                  rcases hza with rfl | h
                  · rfl
                  · rw [h] at hzq
                    exact absurd (hq_first a₀ hzq (Finset.mem_insert_of_mem ha₀A))
                      (fun h ↦ Finset.disjoint_left.mp hDA hc₀D (h ▸ ha₀A))
            have h2' : (Walk.cons hxu₀adj.symm (q.append (Walk.cons hc₀a₀ Walk.nil))).IsPath :=
              Walk.IsPath.cons h1 fun hmem ↦ by
                rw [Walk.mem_support_append_iff] at hmem
                rcases hmem with hq' | ha'
                · exact hq_neu₀ u₀ hq' rfl
                · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at ha'
                  rcases ha' with h | h
                  · exact hu₀c₀ h
                  · exact Finset.disjoint_left.mp hDA hu₀D (h ▸ ha₀A)
            exact Walk.IsPath.cons h2' fun hmem ↦ by
              simp only [Walk.support_cons, List.mem_cons] at hmem
              rcases hmem with h | hmem
              · exact Finset.disjoint_left.mp hDA hu₀D (h ▸ hb₀A)
              · rw [Walk.mem_support_append_iff] at hmem
                rcases hmem with hq' | ha'
                · exact Finset.disjoint_left.mp hDA hc₀D
                    ((hq_first b₀ hq' (Finset.mem_insert_of_mem hb₀A)) ▸ hb₀A)
                · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false] at ha'
                  rcases ha' with h | h
                  · exact Finset.disjoint_left.mp hDA hc₀D (h ▸ hb₀A)
                  · exact hb₀a₀ h
          refine hno4 hb₀A ha₀A hb₀a₀ pbig hpbig (fun z hz hzA ↦ ?_) ?_
          · simp only [pbig, Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | rfl | hz
            · exact Or.inl rfl
            · exact absurd hzA (Finset.disjoint_left.mp hDA hu₀D)
            · rw [Walk.mem_support_append_iff] at hz
              rcases hz with hq' | ha'
              · exact absurd hzA (Finset.disjoint_left.mp hDA
                  ((hq_first z hq' (Finset.mem_insert_of_mem hzA)) ▸ hc₀D))
              · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at ha'
                rcases ha' with rfl | rfl
                · exact absurd hzA (Finset.disjoint_left.mp hDA hc₀D)
                · exact Or.inr rfl
          · simp only [pbig, Walk.length_cons, Walk.length_append, Walk.length_nil]; omega
        · by_contra hne
          let pbig : G.Walk wend a₀ := q.reverse.append
            (Walk.cons hxu₀adj (Walk.cons hu₀c₀adj (Walk.cons hc₀a₀ Walk.nil)))
          have htail : (Walk.cons hxu₀adj (Walk.cons hu₀c₀adj
              (Walk.cons hc₀a₀ Walk.nil))).IsPath :=
            isPath_three hxu₀adj hu₀c₀adj hc₀a₀ hxc₀
              (fun h ↦ Finset.disjoint_left.mp hDA hxD (h ▸ ha₀A))
              (fun h ↦ Finset.disjoint_left.mp hDA hu₀D (h ▸ ha₀A))
          have hpbig : pbig.IsPath := isPath_append_of_disjoint hq.reverse htail fun z hzq hzt ↦ by
            rw [Walk.support_reverse, List.mem_reverse] at hzq
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hzt
            rcases hzt with rfl | h | h | h
            · rfl
            · rw [h] at hzq; exact absurd rfl (hq_neu₀ u₀ hzq)
            · rw [h] at hzq
              exact absurd (hq_first c₀ hzq (Finset.mem_insert_self c₀ A))
                (fun h ↦ Finset.disjoint_left.mp hDA hc₀D (h ▸ hwendA))
            · rw [h] at hzq
              exact absurd (hq_first a₀ hzq (Finset.mem_insert_of_mem ha₀A)) (Ne.symm hne)
          refine hno4 hwendA ha₀A hne pbig hpbig (fun z hz hzA ↦ ?_) ?_
          · rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
            rcases hz with hzq | hzt
            · exact Or.inl (hq_first z hzq (Finset.mem_insert_of_mem hzA))
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hzt
              rcases hzt with rfl | rfl | rfl | rfl
              · exact absurd hzA (Finset.disjoint_left.mp hDA hxD)
              · exact absurd hzA (Finset.disjoint_left.mp hDA hu₀D)
              · exact absurd hzA (Finset.disjoint_left.mp hDA hc₀D)
              · exact Or.inr rfl
          · simp only [pbig, Walk.length_append, Walk.length_reverse, Walk.length_cons,
              Walk.length_nil]; omega
      subst wend
      have hnotstar_u₀ : ∃ z ∈ D.erase u₀, ∃ b₂ ∈ A, G.Adj z b₂ ∧ b₂ ≠ a₀ := by
        by_contra hall
        push Not at hall
        exact hstar ⟨a₀, ha₀A, u₀, hu₀D, hall⟩
      obtain ⟨z, hz_mem, b₂, hb₂A, hzb₂, hb₂a₀⟩ := hnotstar_u₀
      have hzu₀ : z ≠ u₀ := (Finset.mem_erase.mp hz_mem).1
      have hzD : z ∈ D := Finset.mem_of_mem_erase hz_mem
      obtain ⟨r0, _, hr0D⟩ := hDconn z hzD u₀ hu₀D
      let T2 : Finset V := (q.support.toFinset.erase a₀) ∪ {u₀, c₀}
      obtain ⟨w2, r, hr, hw2T2, hr_sub, hr_first⟩ :=
        exists_prefix_hitting r0 T2 (Finset.mem_union_right _ (by simp))
      have hrD : ∀ y ∈ r.support, y ∈ D := fun y hy ↦ hr0D y (hr_sub y hy)
      have hr_notA : ∀ y ∈ r.support, y ∉ A := fun y hy ↦ Finset.disjoint_left.mp hDA (hrD y hy)
      rcases Finset.mem_union.mp hw2T2 with hw2q | hw2uc
      · have hw2_nea₀ : w2 ≠ a₀ := (Finset.mem_erase.mp hw2q).1
        have hw2_memq : w2 ∈ q.support := List.mem_toFinset.mp (Finset.mem_of_mem_erase hw2q)
        let q1 : G.Walk x w2 := q.takeUntil w2 hw2_memq
        have hq1 : q1.IsPath := hq.takeUntil hw2_memq
        have hq1_sub : ∀ y ∈ q1.support, y ∈ q.support :=
          Walk.support_takeUntil_subset_support q hw2_memq
        have hq1_nea₀ : ∀ y ∈ q1.support, y ≠ a₀ := fun y hy hEq ↦ by
          have hnd := hq.support_nodup
          have hspec := Walk.take_spec q hw2_memq
          have ha₀_in_tail : a₀ ∈ (q.dropUntil w2 hw2_memq).support.tail := by
            cases hd : q.dropUntil w2 hw2_memq with
            | nil => exact absurd rfl hw2_nea₀
            | cons _ p' => exact Walk.end_mem_support p'
          rw [← hspec, Walk.support_append, List.nodup_append] at hnd
          dsimp only [q1] at hy
          exact hnd.2.2 a₀ (hEq ▸ hy) a₀ ha₀_in_tail rfl
        let rq : G.Walk z x := r.append q1.reverse
        have hrq : rq.IsPath := isPath_append_of_disjoint hr hq1.reverse fun y hyr hyq ↦ by
          rw [Walk.support_reverse, List.mem_reverse] at hyq
          exact hr_first y hyr (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨hq1_nea₀ y hyq, List.mem_toFinset.mpr (hq1_sub y hyq)⟩))
        let tail : G.Walk x a₀ := Walk.cons hxu₀adj (Walk.cons hu₀c₀adj (Walk.cons hc₀a₀ Walk.nil))
        have htail : tail.IsPath := isPath_three hxu₀adj hu₀c₀adj hc₀a₀ hxc₀
          (fun h ↦ Finset.disjoint_left.mp hDA hxD (h ▸ ha₀A))
          (fun h ↦ Finset.disjoint_left.mp hDA hu₀D (h ▸ ha₀A))
        have hrq_tail : (rq.append tail).IsPath :=
          isPath_append_of_disjoint hrq htail fun y hy1 hy2 ↦ by
            simp only [tail, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hy2
            rcases hy2 with rfl | h | h | h
            · rfl
            · rw [h, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy1
              rcases hy1 with hyr | hyq
              · exact absurd (hr_first u₀ hyr (Finset.mem_union_right _ (by simp)))
                  (fun h' ↦ hq_neu₀ u₀ (h' ▸ hw2_memq) rfl)
              · exact absurd rfl (hq_neu₀ u₀ (hq1_sub u₀ hyq))
            · rw [h, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy1
              rcases hy1 with hyr | hyq
              · exact absurd (hr_first c₀ hyr (Finset.mem_union_right _ (by simp)))
                  (fun h' ↦ hw2_nea₀
                    (h' ▸ hq_first c₀ (h' ▸ hw2_memq) (Finset.mem_insert_self c₀ A)))
              · exact absurd (hq_first c₀ (hq1_sub c₀ hyq) (Finset.mem_insert_self c₀ A))
                  (fun h' ↦ hq1_nea₀ c₀ hyq h')
            · rw [h, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy1
              rcases hy1 with hyr | hyq
              · exact absurd ha₀A (hr_notA a₀ hyr)
              · exact absurd rfl (hq1_nea₀ a₀ hyq)
        let pbig : G.Walk b₂ a₀ := Walk.cons hzb₂.symm (rq.append tail)
        have hpbig : pbig.IsPath := Walk.IsPath.cons hrq_tail fun hmem ↦ by
          rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff,
            Walk.support_reverse, List.mem_reverse] at hmem
          rcases hmem with (hyr | hyq) | hyt
          · exact hr_notA b₂ hyr hb₂A
          · exact hq1_nea₀ b₂ hyq (hq_first b₂ (hq1_sub b₂ hyq) (Finset.mem_insert_of_mem hb₂A))
          · simp only [tail, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hyt
            rcases hyt with h | h | h | h
            · exact Finset.disjoint_left.mp hDA hxD (h ▸ hb₂A)
            · exact Finset.disjoint_left.mp hDA hu₀D (h ▸ hb₂A)
            · exact Finset.disjoint_left.mp hDA hc₀D (h ▸ hb₂A)
            · exact hb₂a₀ h
        refine hno4 hb₂A ha₀A hb₂a₀ pbig hpbig (fun y hy hyA ↦ ?_) ?_
        · simp only [pbig, Walk.support_cons, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact Or.inl rfl
          · rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff,
              Walk.support_reverse, List.mem_reverse] at hy
            rcases hy with (hyr | hyq) | hyt
            · exact absurd hyA (hr_notA y hyr)
            · exact absurd (hq_first y (hq1_sub y hyq) (Finset.mem_insert_of_mem hyA))
                (hq1_nea₀ y hyq)
            · simp only [tail, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hyt
              rcases hyt with rfl | rfl | rfl | rfl
              · exact absurd hyA (Finset.disjoint_left.mp hDA hxD)
              · exact absurd hyA (Finset.disjoint_left.mp hDA hu₀D)
              · exact absurd hyA (Finset.disjoint_left.mp hDA hc₀D)
              · exact Or.inr rfl
        · simp only [pbig, rq, tail, Walk.length_cons, Walk.length_append, Walk.length_reverse,
            Walk.length_nil]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw2uc
        rcases hw2uc with hw2 | hw2
        · subst w2
          have hr_pos : 1 ≤ r.length := by
            cases r with
            | nil => exact absurd rfl hzu₀
            | cons _ _ => simp
          let tail : G.Walk u₀ a₀ := Walk.cons hu₀c₀adj (Walk.cons hc₀a₀ Walk.nil)
          have htail : tail.IsPath := Walk.IsPath.cons
            (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hc₀a₀]))
            (by
              have hu₀a₀ : u₀ ≠ a₀ := fun h ↦ Finset.disjoint_left.mp hDA hu₀D (h ▸ ha₀A)
              simp [hu₀c₀, hu₀a₀])
          have hrt : (r.append tail).IsPath := isPath_append_of_disjoint hr htail fun y hyr hyt ↦ by
            simp only [tail, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hyt
            rcases hyt with rfl | h | h
            · rfl
            · rw [h] at hyr
              exact absurd (hr_first c₀ hyr (Finset.mem_union_right _ (by simp))) hu₀c₀.symm
            · rw [h] at hyr
              exact absurd ha₀A (hr_notA a₀ hyr)
          let pbig : G.Walk b₂ a₀ := Walk.cons hzb₂.symm (r.append tail)
          have hpbig : pbig.IsPath := Walk.IsPath.cons hrt fun hmem ↦ by
            rw [Walk.mem_support_append_iff] at hmem
            rcases hmem with hyr | hyt
            · exact hr_notA b₂ hyr hb₂A
            · simp only [tail, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hyt
              rcases hyt with h | h | h
              · exact Finset.disjoint_left.mp hDA hu₀D (h ▸ hb₂A)
              · exact Finset.disjoint_left.mp hDA hc₀D (h ▸ hb₂A)
              · exact hb₂a₀ h
          refine hno4 hb₂A ha₀A hb₂a₀ pbig hpbig (fun y hy hyA ↦ ?_) ?_
          · simp only [pbig, Walk.support_cons, List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact Or.inl rfl
            · rw [Walk.mem_support_append_iff] at hy
              rcases hy with hyr | hyt
              · exact absurd hyA (hr_notA y hyr)
              · simp only [tail, Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hyt
                rcases hyt with rfl | rfl | rfl
                · exact absurd hyA (Finset.disjoint_left.mp hDA hu₀D)
                · exact absurd hyA (Finset.disjoint_left.mp hDA hc₀D)
                · exact Or.inr rfl
          · simp only [pbig, tail, Walk.length_cons, Walk.length_append, Walk.length_nil]; omega
        · subst w2
          let tail : G.Walk c₀ a₀ := Walk.cons hu₀c₀adj.symm (Walk.cons hxu₀adj.symm q)
          have htail : tail.IsPath := Walk.IsPath.cons
            (Walk.IsPath.cons hq (fun h ↦ hq_neu₀ u₀ h rfl))
            (fun hmem ↦ by
              simp only [Walk.support_cons, List.mem_cons] at hmem
              rcases hmem with h | hq'
              · exact hu₀c₀.symm h
              · exact Finset.disjoint_left.mp hDA hc₀D
                  ((hq_first c₀ hq' (Finset.mem_insert_self c₀ A)) ▸ ha₀A))
          have hrt : (r.append tail).IsPath := isPath_append_of_disjoint hr htail fun y hyr hyt ↦ by
            simp only [tail, Walk.support_cons, List.mem_cons] at hyt
            rcases hyt with rfl | h | hyq
            · rfl
            · rw [h] at hyr
              exact absurd (hr_first u₀ hyr (Finset.mem_union_right _ (by simp))) hu₀c₀
            · by_cases hya₀ : y = a₀
              · exact absurd (hya₀ ▸ ha₀A) (hr_notA y hyr)
              · exact absurd (hr_first y hyr (Finset.mem_union_left _
                  (Finset.mem_erase.mpr ⟨hya₀, List.mem_toFinset.mpr hyq⟩)))
                  (fun h ↦ Finset.disjoint_left.mp hDA hc₀D
                    ((hq_first c₀ (h ▸ hyq) (Finset.mem_insert_self c₀ A)) ▸ ha₀A))
          let pbig : G.Walk b₂ a₀ := Walk.cons hzb₂.symm (r.append tail)
          have hpbig : pbig.IsPath := Walk.IsPath.cons hrt fun hmem ↦ by
            rw [Walk.mem_support_append_iff] at hmem
            rcases hmem with hyr | hyt
            · exact hr_notA b₂ hyr hb₂A
            · simp only [tail, Walk.support_cons, List.mem_cons] at hyt
              rcases hyt with h | h | hyq
              · exact Finset.disjoint_left.mp hDA hc₀D (h ▸ hb₂A)
              · exact Finset.disjoint_left.mp hDA hu₀D (h ▸ hb₂A)
              · exact hb₂a₀ (hq_first b₂ hyq (Finset.mem_insert_of_mem hb₂A))
          refine hno4 hb₂A ha₀A hb₂a₀ pbig hpbig (fun y hy hyA ↦ ?_) ?_
          · simp only [pbig, Walk.support_cons, List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact Or.inl rfl
            · rw [Walk.mem_support_append_iff] at hy
              rcases hy with hyr | hyt
              · exact absurd hyA (hr_notA y hyr)
              · simp only [tail, Walk.support_cons, List.mem_cons] at hyt
                rcases hyt with rfl | rfl | hyq
                · exact absurd hyA (Finset.disjoint_left.mp hDA hc₀D)
                · exact absurd hyA (Finset.disjoint_left.mp hDA hu₀D)
                · exact Or.inr (hq_first y hyq (Finset.mem_insert_of_mem hyA))
          · simp only [pbig, tail, Walk.length_cons, Walk.length_append]; omega
    by_contra hne2
    have hgt2 : 0 < ((D.erase u).erase c₁).card := by
      have hc₁' : c₁ ∈ D.erase u := Finset.mem_erase.mpr ⟨huc₁.symm, hc₁D⟩
      rw [Finset.card_erase_of_mem hc₁', Finset.card_erase_of_mem huD]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hgt2
    have hwc₁ : w ≠ c₁ := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
    have hwD : w ∈ D := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
    obtain ⟨p0, _, hp0D⟩ := hDconn w hwD u huD
    obtain ⟨wend, q, _, hwend, hq_sub, hq_first⟩ :=
      exists_prefix_hitting p0 {u, c₁} (by simp)
    have hq_pos : 1 ≤ q.length := by
      cases q with
      | nil =>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwend
        rcases hwend with rfl | rfl <;> contradiction
      | cons _ _ => simp
    let x := q.getVert (q.length - 1)
    have hx_mem : x ∈ q.support := Walk.getVert_mem_support q (q.length - 1)
    have hxD : x ∈ D := hp0D x (hq_sub x hx_mem)
    have hxw_adj : G.Adj x wend := by
      have hstep' := q.adj_getVert_succ (show q.length - 1 < q.length by omega)
      have hEq : q.length - 1 + 1 = q.length := by omega
      rw [hEq, Walk.getVert_length] at hstep'
      exact hstep'
    have hx_ne_wend : x ≠ wend := G.ne_of_adj hxw_adj
    have hx_not_uc : x ∉ ({u, c₁} : Finset V) := fun h ↦ hx_ne_wend (hq_first x hx_mem h)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx_not_uc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwend
    rcases hwend with rfl | rfl
    · exact hstep huD hc₁D huc₁ hb₁A ha₂A hb₁a₂ hub₁ hc₁a₂ huc₁_adj hxD hx_not_uc.1 hx_not_uc.2
        hxw_adj
    · exact hstep hc₁D huD huc₁.symm ha₂A hb₁A hb₁a₂.symm hc₁a₂ hub₁ huc₁_adj.symm hxD hx_not_uc.2
        hx_not_uc.1 hxw_adj

end SimpleGraph

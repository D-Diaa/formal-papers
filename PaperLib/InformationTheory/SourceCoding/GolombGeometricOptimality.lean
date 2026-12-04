/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.SourceCoding.UniversalPrefixCodes

import PaperLib.InformationTheory.SourceCoding.Core.KraftShannon
import PaperLib.InformationTheory.SourceCoding.HuffmanPrefixCodes

/-!
# Gallager–van Voorhis Geometric Optimality of Golomb–Rice Codes

Proves the Gallager–van Voorhis (1975) theorem that for a geometric source `Geom(p)` (`0 < p < 1`)
and Golomb parameter `m ≥ 1` satisfying `p ^ m + p ^ (m + 1) ≤ 1 ≤ p ^ (m - 1) + p ^ m`, the
Golomb prefix code `golombEncode m` minimizes expected codeword length over all uniquely decodable
and prefix-free binary codes on `ℕ`, together with the unified Golomb–Rice bijection, complete
Kraft partition, expected-length formulas, and optimality theorem
`PaperLib.InformationTheory.SourceCoding.golombRice_geometricSource_prefixBijection`.

## Main results

* `PaperLib.InformationTheory.SourceCoding.golombEncode_geometric_optimalUniquelyDecodable`:
  Gallager–van Voorhis optimality over all uniquely decodable binary codes on `ℕ`.
* `PaperLib.InformationTheory.SourceCoding.golombEncode_geometric_optimalPrefixCode`:
  specialization to prefix-free binary codes.
* `PaperLib.InformationTheory.SourceCoding.golombRice_geometricSource_prefixBijection`:
  unified Golomb–Rice prefix bijection, complete Kraft partition, Rice and general-`m` geometric
  expected length, Gallager–van Voorhis optimality, and concrete optimal witnesses.

## References

* S. W. Golomb, *Run-length encodings* (1966), IEEE Transactions on Information Theory 12(3),
  399–401.
* R. G. Gallager and D. C. van Voorhis, *Optimal source codes for geometrically distributed integer
  alphabets* (1975), IEEE Transactions on Information Theory 21(2), 228–230.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), Wiley-Interscience,
  Hoboken, NJ, Chapter 5 (Data Compression), doi:10.1002/047174882x, ISBN 978-0-471-24195-9.

## Tags

Golomb code, Rice code, Gallager–van Voorhis theorem, geometric source, Huffman coding,
uniquely decodable code, prefix-free code
-/

public section

open Filter Topology
open scoped BigOperators
open _root_.InformationTheory (IsPrefixFreeCode IsUniquelyDecodableCode expectedCodeLength_def)

namespace PaperLib.InformationTheory.SourceCoding

section GolombGeometricOptimality

private lemma binaryTree_nodup_branch {α : Type*} {ch : Fin 2 → DaryTree 2 α}
    (hnd : (DaryTree.node ch).leaves.Nodup) :
    (∀ d, (ch d).leaves.Nodup) ∧ List.Disjoint (ch 0).leaves (ch 1).leaves := by
  rw [DaryTree.leaves_node, List.nodup_flatMap] at hnd
  refine ⟨fun d ↦ hnd.1 d (List.mem_finRange d), ?_⟩
  simpa using List.pairwise_iff_getElem.mp hnd.2 0 1 (by simp) (by simp) (by omega)

private lemma binaryTree_branch_not_mem {α : Type*} {ch : Fin 2 → DaryTree 2 α}
    (hnd : (DaryTree.node ch).leaves.Nodup) {d₀ d : Fin 2} (hne : d ≠ d₀) {a : α}
    (ha : a ∈ (ch d₀).leaves) : a ∉ (ch d).leaves := by
  have hdisj := (binaryTree_nodup_branch hnd).2
  fin_cases d₀ <;> fin_cases d
  · exact absurd rfl hne
  · exact hdisj ha
  · exact fun hm ↦ hdisj hm ha
  · exact absurd rfl hne

private lemma binaryTree_leaves_length_pos {α : Type*} (t : DaryTree 2 α) :
    1 ≤ t.leaves.length := by
  induction t with | leaf _ => simp | node ch ih =>
    simp only [DaryTree.leaves_node, List.length_flatMap, List.finRange_succ, List.finRange_zero,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    linarith [ih 0, ih 1]

private lemma binaryTree_depth_lt_length {α : Type*} [DecidableEq α] {t : DaryTree 2 α}
    (hnd : t.leaves.Nodup) {a : α} (ha : a ∈ t.leaves) : t.depth a < t.leaves.length := by
  induction t with | leaf _ => simp | node ch ih =>
    obtain ⟨d, hd⟩ := (DaryTree.leaves_node_mem_iff ch a).mp ha
    have hlen : (DaryTree.node ch).leaves.length = (ch 0).leaves.length + (ch 1).leaves.length := by
      simp [DaryTree.leaves_node, List.finRange_succ]
    rw [DaryTree.depth_node_of_mem hnd hd, hlen]
    fin_cases d
    · dsimp only [Fin.zero_eta] at hd ⊢
      linarith [ih 0 ((binaryTree_nodup_branch hnd).1 0) hd, binaryTree_leaves_length_pos (ch 1)]
    · dsimp only [Fin.mk_one] at hd ⊢
      linarith [ih 1 ((binaryTree_nodup_branch hnd).1 1) hd, binaryTree_leaves_length_pos (ch 0)]

private lemma binaryTree_kraft_eq_one {α : Type*} [DecidableEq α] {t : DaryTree 2 α}
    (hnd : t.leaves.Nodup) : ∑ a ∈ t.leaves.toFinset, (1 / 2 : ℝ) ^ t.depth a = 1 := by
  induction t with | leaf _ => simp | node ch ih =>
    obtain ⟨hndb, hdisj⟩ := binaryTree_nodup_branch hnd
    have hunion : (DaryTree.node ch).leaves.toFinset =
        (ch 0).leaves.toFinset ∪ (ch 1).leaves.toFinset := by ext a; simp [Fin.exists_fin_two]
    have hfd : Disjoint (ch 0).leaves.toFinset (ch 1).leaves.toFinset :=
      Finset.disjoint_left.mpr fun a h0 h1 ↦ hdisj (List.mem_toFinset.mp h0)
        (List.mem_toFinset.mp h1)
    have hsum : ∀ d : Fin 2, ∑ a ∈ (ch d).leaves.toFinset,
        (1 / 2 : ℝ) ^ (DaryTree.node ch).depth a = (1 / 2 : ℝ) := fun d ↦ by
      have hc : ∀ a ∈ (ch d).leaves.toFinset, (1 / 2 : ℝ) ^ (DaryTree.node ch).depth a =
          (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (ch d).depth a := fun a ha ↦ by
        rw [DaryTree.depth_node_of_mem hnd (List.mem_toFinset.mp ha), pow_succ']
      rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, ih d (hndb d), mul_one]
    rw [hunion, Finset.sum_union hfd, hsum 0, hsum 1]; norm_num

private lemma collapseSiblingGroup_of_not_mem {α : Type*} {t : DaryTree 2 α} {A : Finset α}
    (a₀ : α) (ha₀ : a₀ ∈ A) (hnot : ∀ a ∈ A, a ∉ t.leaves) : t.collapseSiblingGroup A a₀ = t := by
  induction t with | leaf _ => rfl | node ch ih =>
    have hne : ¬ ((∀ d : Fin 2, ∃ a, ch d = .leaf a) ∧
        ∀ a, a ∈ A ↔ ∃ d, ch d = .leaf a) := fun ⟨_, hA⟩ ↦ by
      obtain ⟨d, hd⟩ := (hA a₀).mp ha₀
      exact hnot a₀ ha₀ ((DaryTree.leaves_node_mem_iff ch a₀).mpr ⟨d, by simp [hd]⟩)
    rw [DaryTree.collapseSiblingGroup_node_ne_top hne]; congr 1; funext d
    exact ih d fun a ha hm ↦ hnot a ha ((DaryTree.leaves_node_mem_iff ch a).mpr ⟨d, hm⟩)

private lemma collapseSiblingPair_depth {α : Type*} [DecidableEq α] {u : DaryTree 2 α}
    (hnd : u.leaves.Nodup) {a₁ a₂ : α} (hsib : u.AreSiblingGroup {a₁, a₂}) :
    let u' := u.collapseSiblingGroup {a₁, a₂} a₁
    u'.depth a₁ + 1 = u.depth a₁ ∧
      ∀ x ∈ u.leaves, x ≠ a₁ → x ≠ a₂ → u'.depth x = u.depth x := by
  classical
  induction u with | leaf _ => exact hsib.elim | node ch ih =>
    by_cases htop : (∀ d : Fin 2, ∃ a, ch d = .leaf a) ∧
        (∀ a, a ∈ ({a₁, a₂} : Finset α) ↔ ∃ d, ch d = .leaf a)
    · rw [DaryTree.collapseSiblingGroup_node_top htop.1 htop.2]
      obtain ⟨d₁, hd₁⟩ := (htop.2 a₁).mp (by simp)
      refine ⟨by rw [DaryTree.depth_leaf, DaryTree.depth_node_of_mem hnd (d := d₁) (by simp [hd₁]),
        hd₁, DaryTree.depth_leaf], fun x hx hx1 hx2 ↦ ?_⟩
      obtain ⟨d, hd⟩ := (DaryTree.leaves_node_mem_iff ch x).mp hx
      obtain ⟨y, hy⟩ := htop.1 d
      have hym : x ∈ ({a₁, a₂} : Finset α) := (htop.2 x).mpr ⟨d, by
        rw [hy, DaryTree.leaves_leaf, List.mem_singleton] at hd; exact hd ▸ hy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hym
      rcases hym with rfl | rfl <;> contradiction
    · obtain ⟨hndb, _⟩ := binaryTree_nodup_branch hnd
      obtain ⟨d₀, hd₀⟩ := hsib.elim (fun h ↦ absurd h htop) id
      have hu' := DaryTree.collapseSiblingGroup_node_ne_top (A := {a₁, a₂}) (a₀ := a₁) htop
      have hnd' : (DaryTree.node fun d ↦ (ch d).collapseSiblingGroup {a₁, a₂} a₁).leaves.Nodup :=
        hu' ▸ (DaryTree.collapseSiblingGroup_spec (fun _ ↦ 0) ⟨hnd, fun _ ↦ List.mem_toFinset.symm⟩
          (Finset.mem_insert_self a₁ {a₂}) hsib).1.1
      have hspec₀ := (DaryTree.collapseSiblingGroup_spec (fun _ ↦ 0)
        ⟨hndb d₀, fun _ ↦ List.mem_toFinset.symm⟩ (Finset.mem_insert_self a₁ {a₂}) hd₀).1.2
      have ha₁_in : a₁ ∈ ((ch d₀).collapseSiblingGroup {a₁, a₂} a₁).leaves :=
        (hspec₀ a₁).mpr (Finset.mem_insert_self _ _)
      have hnot : ∀ d ≠ d₀, ∀ a ∈ ({a₁, a₂} : Finset α), a ∉ (ch d).leaves := fun d hne a ha ↦
        binaryTree_branch_not_mem hnd hne (DaryTree.areSiblingGroup_mem_leaves hd₀ a ha)
      have hfix : ∀ d ≠ d₀, (ch d).collapseSiblingGroup {a₁, a₂} a₁ = ch d := fun d hne ↦
        collapseSiblingGroup_of_not_mem a₁ (Finset.mem_insert_self a₁ {a₂}) (hnot d hne)
      obtain ⟨ih1, ih2⟩ := ih d₀ (hndb d₀) hd₀
      rw [hu']
      refine ⟨?_, fun x hx hx1 hx2 ↦ ?_⟩
      · rw [DaryTree.depth_node_of_mem hnd' ha₁_in,
          DaryTree.depth_node_of_mem hnd (DaryTree.areSiblingGroup_mem_leaves hd₀ a₁ (by simp)),
          ih1]
      · obtain ⟨d, hxd⟩ := (DaryTree.leaves_node_mem_iff ch x).mp hx
        by_cases hdd : d = d₀
        · subst hdd
          have hx_in : x ∈ ((ch d).collapseSiblingGroup {a₁, a₂} a₁).leaves :=
            (hspec₀ x).mpr (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
              ⟨List.mem_toFinset.mpr hxd, by simp [hx1, hx2]⟩))
          rw [DaryTree.depth_node_of_mem hnd' hx_in, DaryTree.depth_node_of_mem hnd hxd,
            ih2 x hxd hx1 hx2]
        · rw [DaryTree.depth_node_of_mem hnd' (by rw [hfix d hdd]; exact hxd),
            DaryTree.depth_node_of_mem hnd hxd, hfix d hdd]

private def binaryComb {α : Type*} : α → List α → DaryTree 2 α
  | a, [] => .leaf a
  | a, b :: bs => .node ![.leaf a, binaryComb b bs]

private lemma binaryComb_leaves {α : Type*} (a : α) (bs : List α) :
    (binaryComb a bs).leaves = a :: bs := by
  induction bs generalizing a with | nil => rfl | cons b bs ih =>
    simp [binaryComb, DaryTree.leaves_node, List.finRange_succ, ih b]

private lemma binaryComb_depth_le {α : Type*} [DecidableEq α] (a : α) (bs : List α)
    (hnd : (a :: bs).Nodup) (x : α) : (binaryComb a bs).depth x ≤ bs.length := by
  induction bs generalizing a with | nil => simp [binaryComb] | cons b bs ih =>
    have hnd_node : (binaryComb a (b :: bs)).leaves.Nodup := by rw [binaryComb_leaves]; exact hnd
    by_cases hxa : x = a
    · subst hxa; simp only [binaryComb] at hnd_node ⊢
      rw [DaryTree.depth_node_of_mem hnd_node (d := 0) (by simp)]; simp
    · by_cases hxb : x ∈ b :: bs
      · simp only [binaryComb] at hnd_node ⊢
        rw [DaryTree.depth_node_of_mem hnd_node (d := 1) (by simp [binaryComb_leaves, hxb])]
        have := ih b (List.nodup_cons.mp hnd).2
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, List.length_cons]; omega
      · have hx_not : x ∉ (binaryComb a (b :: bs)).leaves := by
          rw [binaryComb_leaves]; simp [hxa, hxb]
        rw [DaryTree.depth_def, DaryTree.codeword_def,
          Option.not_isSome_iff_eq_none.mp (mt (DaryTree.findCodeword_isSome_iff _ x).mp hx_not)]
        simp

private lemma expandLeaf_of_not_mem' {α : Type*} [DecidableEq α] {t : DaryTree 2 α} {a : α}
    (sub : DaryTree 2 α) (ha : a ∉ t.leaves) : t.expandLeaf a sub = t := by
  induction t with | leaf x => simp [show x ≠ a from fun h ↦ ha (by simp [h])] | node ch ih =>
    rw [DaryTree.expandLeaf_node]; congr 1; funext d
    exact ih d fun hm ↦ ha ((DaryTree.leaves_node_mem_iff ch a).mpr ⟨d, hm⟩)

private lemma expandLeaf_general_spec {α : Type*} [DecidableEq α] {t : DaryTree 2 α} {S : Finset α}
    (ht : t.UniqueLeavesOn S) {a : α} (ha : a ∈ S) {sub : DaryTree 2 α}
    (hsub_nd : sub.leaves.Nodup) (hsub_disj : ∀ x ∈ sub.leaves, x = a ∨ x ∉ S) :
    (t.expandLeaf a sub).UniqueLeavesOn ((S.erase a) ∪ sub.leaves.toFinset) ∧
      (∀ x ∈ sub.leaves, (t.expandLeaf a sub).depth x = t.depth a + sub.depth x) ∧
      (∀ x ∈ S, x ≠ a → (t.expandLeaf a sub).depth x = t.depth x) := by
  have hmem (u : DaryTree 2 α) (x : α) :
      x ∈ (u.expandLeaf a sub).leaves ↔
        (x ∈ u.leaves ∧ x ≠ a) ∨ (a ∈ u.leaves ∧ x ∈ sub.leaves) := by
    induction u with
    | leaf y =>
      by_cases hy : y = a
      · subst hy; simp
      · simp only [DaryTree.expandLeaf_leaf, hy, ↓reduceIte, DaryTree.leaves_leaf,
          List.mem_singleton, show a ≠ y from Ne.symm hy, false_and, or_false]
        exact ⟨fun h ↦ ⟨h, h.symm ▸ hy⟩, And.left⟩
    | node ch ih =>
      simp only [DaryTree.expandLeaf_node, DaryTree.leaves_node_mem_iff, ih]
      exact ⟨fun ⟨d, hd⟩ ↦ hd.imp (fun ⟨h1, h2⟩ ↦ ⟨⟨d, h1⟩, h2⟩) fun ⟨h1, h2⟩ ↦ ⟨⟨d, h1⟩, h2⟩,
        fun h ↦ h.elim (fun ⟨⟨d, h1⟩, h2⟩ ↦ ⟨d, .inl ⟨h1, h2⟩⟩)
          fun ⟨⟨d, h1⟩, h2⟩ ↦ ⟨d, .inr ⟨h1, h2⟩⟩⟩
  have hrec : ∀ (u : DaryTree 2 α), u.leaves.Nodup → a ∈ u.leaves →
      (∀ x ∈ sub.leaves, x = a ∨ x ∉ u.leaves) → (u.expandLeaf a sub).leaves.Nodup ∧
        (∀ x ∈ sub.leaves, (u.expandLeaf a sub).depth x = u.depth a + sub.depth x) ∧
        (∀ x ∈ u.leaves, x ≠ a → (u.expandLeaf a sub).depth x = u.depth x) := by
    intro u; induction u with
    | leaf y =>
      intro _ hau _
      simp only [DaryTree.leaves_leaf, List.mem_singleton] at hau; subst hau
      simp [hsub_nd]
    | node ch ih =>
      intro hnd hau hdisj
      obtain ⟨hndb, hdisj_b⟩ := binaryTree_nodup_branch hnd
      obtain ⟨d₀, had₀⟩ := (DaryTree.leaves_node_mem_iff ch a).mp hau
      have hna : ∀ d ≠ d₀, a ∉ (ch d).leaves := fun d hne ↦
        binaryTree_branch_not_mem hnd hne had₀
      obtain ⟨hnd₀, hsub₀, hother₀⟩ := ih d₀ (hndb d₀) had₀ fun x hx ↦
        (hdisj x hx).imp id fun h hm ↦ h ((DaryTree.leaves_node_mem_iff ch x).mpr ⟨d₀, hm⟩)
      have hnd_exp : ((DaryTree.node ch).expandLeaf a sub).leaves.Nodup := by
        rw [DaryTree.expandLeaf_node, DaryTree.leaves_node, List.nodup_flatMap]
        refine ⟨fun d _ ↦ if h : d = d₀ then h ▸ hnd₀
          else by rw [expandLeaf_of_not_mem' sub (hna d h)]; exact hndb d,
          List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_⟩
        simp only [List.length_finRange] at hi hj
        have hi0 : i = 0 := by omega
        have hj1 : j = 1 := by omega
        subst hi0 hj1
        simp only [List.getElem_finRange, Fin.cast_mk, List.disjoint_left]
        intro x hx1 hx2; rw [hmem] at hx1 hx2
        rcases hx1 with ⟨h1, hxa1⟩ | ⟨ha1, hxsub1⟩ <;> rcases hx2 with ⟨h2, hxa2⟩ | ⟨ha2, hxsub2⟩
        · exact hdisj_b h1 h2
        · exact (hdisj x hxsub2).elim hxa1 fun h ↦ h ((DaryTree.leaves_node_mem_iff ch x).mpr ⟨0,
            h1⟩)
        · exact (hdisj x hxsub1).elim hxa2 fun h ↦ h ((DaryTree.leaves_node_mem_iff ch x).mpr ⟨1,
            h2⟩)
        · exact hdisj_b ha1 ha2
      refine ⟨hnd_exp, fun x hxsub ↦ ?_, fun x hx hxa ↦ ?_⟩
      · rw [DaryTree.expandLeaf_node, DaryTree.depth_node_of_mem hnd_exp
          ((hmem _ x).mpr (.inr ⟨had₀, hxsub⟩)), DaryTree.depth_node_of_mem hnd had₀, hsub₀ x hxsub]
        omega
      · obtain ⟨d, hxd⟩ := (DaryTree.leaves_node_mem_iff ch x).mp hx
        rw [DaryTree.expandLeaf_node, DaryTree.depth_node_of_mem hnd_exp
          ((hmem _ x).mpr (.inl ⟨hxd, hxa⟩)), DaryTree.depth_node_of_mem hnd hxd]
        by_cases hdd : d = d₀
        · subst hdd; rw [hother₀ x hxd hxa]
        · rw [expandLeaf_of_not_mem' sub (hna d hdd)]
  obtain ⟨hnd', hdsub, hdoth⟩ := hrec t ht.1 ((ht.2 a).mpr ha)
    (fun x hx ↦ (hsub_disj x hx).imp id fun h hm ↦ h ((ht.2 x).mp hm))
  refine ⟨⟨hnd', fun x ↦ ?_⟩, hdsub, fun x hx hxa ↦ hdoth x ((ht.2 x).mpr hx) hxa⟩
  rw [hmem, ht.2 x, ht.2 a, Finset.mem_union, Finset.mem_erase, List.mem_toFinset]
  exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩) (fun ⟨_, h2⟩ ↦ .inr h2),
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩) (fun h2 ↦ .inr ⟨ha, h2⟩)⟩

private noncomputable def geomFinPMF {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    PMF (Fin N) :=
  PMF.ofFintype (fun i : Fin N ↦ ENNReal.ofReal ((1 - p) * p ^ i.val / (1 - p ^ N))) (by
    have hden : 0 < 1 - p ^ N := sub_pos.mpr (pow_lt_one₀ hp0.le hp1 (by omega))
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity]
    have hsum : ∑ i : Fin N, (1 - p) * p ^ i.val / (1 - p ^ N) = 1 := by
      rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun r ↦ p ^ r)]
      have hg := geom_sum_mul_neg p N
      rw [show (1 - p) * ∑ x ∈ Finset.range N, p ^ x = 1 - p ^ N by linarith, div_self hden.ne']
    rw [hsum, ENNReal.ofReal_one])

private lemma geomFinPMF_toReal {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (i : Fin N) : (geomFinPMF hN hp0 hp1 i).toReal = (1 - p) * p ^ i.val / (1 - p ^ N) := by
  have hden : 0 < 1 - p ^ N := sub_pos.mpr (pow_lt_one₀ hp0.le hp1 (by omega))
  rw [geomFinPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]

private lemma daryPadCount_two_eq_zero (N : ℕ) :
    daryPadCount 2 (Fintype.card (Fin N)) = 0 := by
  rw [Fintype.card_fin, daryPadCount_def]; omega

private def binaryPadFwd (N : ℕ) :
    Fin N ⊕ Fin (daryPadCount 2 (Fintype.card (Fin N))) → ℕ :=
  Sum.elim Fin.val fun i ↦ Fin.elim0 (Fin.cast (daryPadCount_two_eq_zero N) i)

private lemma binaryPadFwd_injective (N : ℕ) : Function.Injective (binaryPadFwd N) := by
  have hpad0 := daryPadCount_two_eq_zero N
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (Fin.ext h)
  · exact Fin.elim0 (Fin.cast hpad0 b)
  · exact Fin.elim0 (Fin.cast hpad0 a)
  · exact Fin.elim0 (Fin.cast hpad0 a)

private noncomputable def binaryHuffmanRangeTree (N : ℕ) (p : PMF (Fin N)) : DaryTree 2 ℕ :=
  (daryHuffmanTree 2 le_rfl p).map (binaryPadFwd N)

private lemma binaryHuffmanRangeTree_uniqueLeavesOn (N : ℕ) (p : PMF (Fin N)) :
    (binaryHuffmanRangeTree N p).UniqueLeavesOn (Finset.range N) := by
  have hpad0 := daryPadCount_two_eq_zero N
  have htpad := daryHuffmanTree_spec 2 le_rfl p
  refine ⟨by rw [binaryHuffmanRangeTree, DaryTree.map_leaves]
             exact htpad.1.1.map (binaryPadFwd_injective N), fun n ↦ ?_⟩
  rw [binaryHuffmanRangeTree, DaryTree.map_leaves, List.mem_map]
  refine ⟨?_, fun hn ↦ ⟨.inl ⟨n, Finset.mem_range.mp hn⟩,
    (htpad.1.2 _).mpr (Finset.mem_univ _), rfl⟩⟩
  rintro ⟨x | i, _, rfl⟩
  · exact Finset.mem_range.mpr x.isLt
  · exact Fin.elim0 (Fin.cast hpad0 i)

private lemma binaryHuffmanRangeTree_depth (N : ℕ) (p : PMF (Fin N)) (i : Fin N) :
    (binaryHuffmanRangeTree N p).depth i.val = (daryHuffmanCode 2 le_rfl p i).length := by
  have htpad := daryHuffmanTree_spec 2 le_rfl p
  rw [daryHuffmanCode_def, DaryTree.depth_def, binaryHuffmanRangeTree]
  exact DaryTree.map_depth_of_injOn htpad.1.1 (fun _ _ _ _ h ↦ binaryPadFwd_injective N h)
    ((htpad.1.2 (.inl i)).mpr (Finset.mem_univ _))

private lemma binaryHuffmanRangeTree_wpl_le {N : ℕ} (hN : 1 ≤ N) (p : PMF (Fin N))
    (w : ℕ → ℝ) (hw : ∀ i : Fin N, w i.val = (p i).toReal) {u : DaryTree 2 ℕ}
    (hu : u.UniqueLeavesOn (Finset.range N)) :
    (binaryHuffmanRangeTree N p).weightedPathLength w ≤ u.weightedPathLength w := by
  have hpad0 := daryPadCount_two_eq_zero N
  have htpad := daryHuffmanTree_spec 2 le_rfl p
  let bwd : ℕ → Fin N ⊕ Fin (daryPadCount 2 (Fintype.card (Fin N))) :=
    fun n ↦ if h : n < N then .inl ⟨n, h⟩ else .inl ⟨0, hN⟩
  have hbwd_inj : Set.InjOn bwd {n | n ∈ u.leaves} := fun x hx y hy hxy ↦ by
    have hx' : x < N := Finset.mem_range.mp ((hu.2 x).mp hx)
    have hy' : y < N := Finset.mem_range.mp ((hu.2 y).mp hy)
    simp only [bwd, hx', hy', ↓reduceDIte, Sum.inl.injEq, Fin.ext_iff] at hxy
    exact hxy
  have hub_u : (u.map bwd).UniqueLeavesOn Finset.univ := by
    refine ⟨by rw [DaryTree.map_leaves]; exact hu.1.map_on hbwd_inj,
      fun z ↦ ⟨fun _ ↦ Finset.mem_univ z, fun _ ↦ ?_⟩⟩
    rw [DaryTree.map_leaves, List.mem_map]
    rcases z with r | i
    · exact ⟨r.val, (hu.2 r.val).mpr (Finset.mem_range.mpr r.isLt), by simp [bwd, r.isLt]⟩
    · exact Fin.elim0 (Fin.cast hpad0 i)
  have hw_opt : (binaryHuffmanRangeTree N p).weightedPathLength w =
      (daryHuffmanTree 2 le_rfl p).weightedPathLength (daryPadWeight p) := by
    rw [binaryHuffmanRangeTree, DaryTree.map_weightedPathLength,
      DaryTree.weightedPathLength_eq_sum_mul_depth _ htpad.1.1,
      DaryTree.weightedPathLength_eq_sum_mul_depth _ htpad.1.1]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rcases z with r | i
    · simp [binaryPadFwd, hw r]
    · exact Fin.elim0 (Fin.cast hpad0 i)
  have hw_u : (u.map bwd).weightedPathLength (daryPadWeight p) = u.weightedPathLength w := by
    rw [DaryTree.map_weightedPathLength, DaryTree.weightedPathLength_eq_sum_mul_depth _ hu.1,
      DaryTree.weightedPathLength_eq_sum_mul_depth _ hu.1]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnN : n < N := Finset.mem_range.mp ((hu.2 n).mp (List.mem_toFinset.mp hn))
    simp [bwd, hnN, hw ⟨n, hnN⟩]
  rw [hw_opt, ← hw_u]
  exact htpad.2 (u.map bwd) hub_u

private noncomputable def gvWeight (m : ℕ) (p : ℝ) (L n : ℕ) : ℝ :=
  if n < L then (1 - p) * p ^ n else (1 - p) * p ^ n / (1 - p ^ m)

private def golombTruncDepth (m L n : ℕ) : ℕ :=
  if n < L then (golombEncode m n).length else (golombEncode m n).length - 1

private lemma gv_base_zero_depth_balanced (m : ℕ) (hm2 : 2 ≤ m) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hlo : 1 ≤ p ^ (m - 1) + p ^ m) {t_opt : DaryTree 2 ℕ}
    (ht_opt_u : t_opt.UniqueLeavesOn (Finset.range m))
    (ht_opt_le : ∀ u : DaryTree 2 ℕ, u.UniqueLeavesOn (Finset.range m) →
      t_opt.weightedPathLength (gvWeight m p 0) ≤ u.weightedPathLength (gvWeight m p 0))
    {a₁ a₂ : ℕ} (hne12 : a₁ ≠ a₂) (ha₁m : a₁ < m) (ha₂m : a₂ < m)
    (hAsib : t_opt.AreDeepestSiblingGroup {a₁, a₂}) :
    ∀ v ∈ Finset.range m, t_opt.maxDepth - 1 ≤ t_opt.depth v := by
  have hpm1 : 0 < 1 - p ^ m := sub_pos.mpr (pow_lt_one₀ hp0.le hp1 (by omega))
  have hw_anti : ∀ {a b : ℕ}, a ≤ b → gvWeight m p 0 b ≤ gvWeight m p 0 a := fun {a b} hab ↦ by
    simp only [gvWeight, Nat.not_lt_zero, ↓reduceIte]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0.le hp1.le hab) (by linarith)) hpm1.le
  have hw_pos : ∀ r : ℕ, 0 < gvWeight m p 0 r := fun r ↦ by
    simp only [gvWeight, Nat.not_lt_zero, ↓reduceIte]; positivity
  intro v hv
  by_contra hlt
  have hdv_le : t_opt.depth v + 2 ≤ t_opt.maxDepth := by omega
  have hv_ne1 : v ≠ a₁ := fun h ↦ by
    have := hAsib.2 a₁ (by simp); rw [← h] at this; omega
  have hv_ne2 : v ≠ a₂ := fun h ↦ by
    have := hAsib.2 a₂ (by simp); rw [← h] at this; omega
  -- Step 1: Collapse the deepest sibling pair `{a₁, a₂}` into `a₁`.
  let t₁ := t_opt.collapseSiblingGroup {a₁, a₂} a₁
  obtain ⟨ht₁u, ht₁wpl⟩ := DaryTree.collapseSiblingGroup_spec (gvWeight m p 0) ht_opt_u
    (Finset.mem_insert_self a₁ {a₂}) hAsib.1
  obtain ⟨hd_a1, hd_v⟩ := collapseSiblingPair_depth ht_opt_u.1 hAsib.1
  have hdv_eq : t₁.depth v = t_opt.depth v :=
    hd_v v ((ht_opt_u.2 v).mpr hv) hv_ne1 hv_ne2
  have hda1_eq : t₁.depth a₁ + 1 = t_opt.maxDepth := by
    rw [hd_a1, hAsib.2 a₁ (by simp)]
  have hva₁ : v ∈ insert a₁ (Finset.range m \ {a₁, a₂}) :=
    Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hv, by simp [hv_ne1, hv_ne2]⟩)
  -- Step 2: Re-attach `a₂` as a sibling of `v` via leaf expansion to form `t'`.
  let f : Fin 2 → ℕ := ![v, a₂]
  have hf_inj : Function.Injective f := by
    intro i j hij; fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hv_ne2
    · exact absurd hij.symm hv_ne2
    · rfl
  have hf_im : Finset.univ.image f = {v, a₂} := by ext z; simp [f, Fin.exists_fin_two, eq_comm]
  have hf_disj : ∀ d : Fin 2, f d = v ∨ f d ∉ insert a₁ (Finset.range m \ {a₁, a₂}) := by
    intro d; fin_cases d
    · exact .inl rfl
    · exact .inr (by simp [f, hne12.symm])
  let t' := t₁.expandLeaf v (.node fun d ↦ .leaf (f d))
  have ht'u : t'.UniqueLeavesOn (Finset.range m) := by
    have h1 := DaryTree.uniqueLeavesOn_expandLeaf ht₁u hva₁ hf_inj hf_disj
    rw [hf_im] at h1
    have heq : (insert a₁ (Finset.range m \ {a₁, a₂})).erase v ∪ {v, a₂} = Finset.range m := by
      ext z; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_sdiff,
        Finset.mem_singleton]
      refine ⟨?_, fun hz ↦ ?_⟩
      · rintro (⟨_, rfl | ⟨hz, _⟩⟩ | (rfl | rfl)) <;>
          first | exact Finset.mem_range.mpr ha₁m | exact hz | exact hv |
            exact Finset.mem_range.mpr ha₂m
      · by_cases hzv : z = v
        · exact .inr (.inl hzv)
        · by_cases hza2 : z = a₂
          · exact .inr (.inr hza2)
          · by_cases hza1 : z = a₁
            · exact .inl ⟨hzv, .inl hza1⟩
            · exact .inl ⟨hzv, .inr ⟨hz, by simp [hza1, hza2]⟩⟩
    exact heq ▸ h1
  -- Step 3: Compare weighted path lengths using `1 ≤ p ^ (m - 1) + p ^ m`.
  have hexp := (DaryTree.expandLeaf_sum_wpl (gvWeight m p 0) v f hf_inj ht₁u.1
    ((ht₁u.2 v).mpr hva₁)).2
  rw [hf_im] at hexp
  let w₁ : ℕ → ℝ :=
    fun x ↦ if x = a₁ then ∑ z ∈ {a₁, a₂}, gvWeight m p 0 z else gvWeight m p 0 x
  let w₂ : ℕ → ℝ := fun x ↦ if x = v then ∑ z ∈ {v, a₂}, gvWeight m p 0 z else gvWeight m p 0 x
  have hwdiff : t₁.weightedPathLength w₂ - t₁.weightedPathLength w₁ =
      gvWeight m p 0 a₂ * ((t₁.depth v : ℝ) - (t₁.depth a₁ : ℝ)) := by
    have ht₁S : t₁.leaves.toFinset = insert a₁ (Finset.range m \ {a₁, a₂}) := by
      ext z; rw [List.mem_toFinset, ht₁u.2 z]
    rw [DaryTree.weightedPathLength_eq_sum_mul_depth w₂ ht₁u.1,
      DaryTree.weightedPathLength_eq_sum_mul_depth w₁ ht₁u.1, ht₁S,
      ← Finset.sum_sub_distrib]
    have ha₁_mem : a₁ ∈ (insert a₁ (Finset.range m \ {a₁, a₂})).erase v :=
      Finset.mem_erase.mpr ⟨hv_ne1.symm, Finset.mem_insert_self _ _⟩
    rw [← Finset.add_sum_erase _ _ hva₁, ← Finset.add_sum_erase _ _ ha₁_mem]
    have hzero : ∑ x ∈ ((insert a₁ (Finset.range m \ {a₁, a₂})).erase v).erase a₁,
        (w₂ x * (t₁.depth x : ℝ) - w₁ x * (t₁.depth x : ℝ)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hxa1 := (Finset.mem_erase.mp hx).1
        have hxv := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [w₁, w₂, hxa1, hxv]
    rw [hzero, add_zero]
    have hsum1 : ∑ z ∈ ({a₁, a₂} : Finset ℕ), gvWeight m p 0 z =
        gvWeight m p 0 a₁ + gvWeight m p 0 a₂ := Finset.sum_pair hne12
    have hsum2 : ∑ z ∈ ({v, a₂} : Finset ℕ), gvWeight m p 0 z =
        gvWeight m p 0 v + gvWeight m p 0 a₂ := Finset.sum_pair hv_ne2
    simp only [w₁, w₂, hsum1, hsum2, ↓reduceIte, hv_ne1, hv_ne1.symm]
    ring
  have hpair_ge : gvWeight m p 0 (m - 2) + gvWeight m p 0 (m - 1) ≤
      gvWeight m p 0 a₁ + gvWeight m p 0 a₂ := by
    rcases lt_or_gt_of_ne hne12 with hlt12 | hlt21
    · linarith [hw_anti (by omega : a₁ ≤ m - 2), hw_anti (by omega : a₂ ≤ m - 1)]
    · linarith [hw_anti (by omega : a₂ ≤ m - 2), hw_anti (by omega : a₁ ≤ m - 1)]
  have hstrict : gvWeight m p 0 0 < gvWeight m p 0 (m - 2) + gvWeight m p 0 (m - 1) := by
    simp only [gvWeight, Nat.not_lt_zero, ↓reduceIte, ← add_div]
    refine div_lt_div_of_pos_right ?_ hpm1
    rw [pow_zero, ← mul_add]
    have hp_lt1 : p ^ (m - 1) < p ^ (m - 2) := by
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hp0 _) hp1
    have hp_lt2 : p ^ m < p ^ (m - 1) := by
      rw [show m = (m - 1) + 1 by omega, pow_succ]
      exact mul_lt_of_lt_one_right (pow_pos hp0 _) hp1
    exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have hgap : (1 : ℝ) ≤ (t₁.depth a₁ : ℝ) - (t₁.depth v : ℝ) := by
    have hnat : t₁.depth v + 1 ≤ t₁.depth a₁ := by omega
    have hcast : (t₁.depth v : ℝ) + 1 ≤ (t₁.depth a₁ : ℝ) := by exact_mod_cast hnat
    linarith
  have hdiff_neg : t'.weightedPathLength (gvWeight m p 0) -
      t_opt.weightedPathLength (gvWeight m p 0) < 0 := by
    have : t'.weightedPathLength (gvWeight m p 0) - t_opt.weightedPathLength (gvWeight m p 0) =
        gvWeight m p 0 v - gvWeight m p 0 a₁ -
          gvWeight m p 0 a₂ * ((t₁.depth a₁ : ℝ) - (t₁.depth v : ℝ)) := by
      rw [hexp, ht₁wpl]
      have h12 : ∑ z ∈ ({a₁, a₂} : Finset ℕ), gvWeight m p 0 z =
          gvWeight m p 0 a₁ + gvWeight m p 0 a₂ := Finset.sum_pair hne12
      have h22 : ∑ z ∈ ({v, a₂} : Finset ℕ), gvWeight m p 0 z =
          gvWeight m p 0 v + gvWeight m p 0 a₂ := Finset.sum_pair hv_ne2
      have hwd : t₁.weightedPathLength w₂ - t₁.weightedPathLength w₁ =
          gvWeight m p 0 a₂ * ((t₁.depth v : ℝ) - (t₁.depth a₁ : ℝ)) := hwdiff
      dsimp only [w₁, w₂] at hwd
      linarith
    nlinarith [hw_anti (Nat.zero_le v), hw_pos a₂]
  linarith [ht_opt_le t' ht'u]

private lemma gv_base_zero_twoLevel_kraft (m : ℕ) (hm2 : 2 ≤ m) {t_opt : DaryTree 2 ℕ}
    (ht_opt_u : t_opt.UniqueLeavesOn (Finset.range m)) (hmax1 : 1 ≤ t_opt.maxDepth)
    (hbal : ∀ v ∈ Finset.range m, t_opt.maxDepth - 1 ≤ t_opt.depth v)
    {U V : Finset ℕ}
    (hU : U = (Finset.range m).filter fun r ↦ t_opt.depth r = t_opt.maxDepth - 1)
    (hV : V = (Finset.range m).filter fun r ↦ t_opt.depth r = t_opt.maxDepth)
    (hV2 : 2 ≤ V.card) :
    Finset.range m = U ∪ V ∧ Disjoint U V ∧ U.card + V.card = m ∧
      ((t_opt.maxDepth = Nat.log 2 m ∧ U.card = 0 ∧ m = 2 ^ Nat.log 2 m) ∨
        (t_opt.maxDepth = Nat.log 2 m + 1 ∧ U.card = 2 ^ (Nat.log 2 m + 1) - m)) := by
  set M := t_opt.maxDepth
  have ht_opt_S : t_opt.leaves.toFinset = Finset.range m := by
    ext r; rw [List.mem_toFinset, ht_opt_u.2 r]
  have hUV_part : Finset.range m = U ∪ V := by
    ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, hU, hV]
    refine ⟨fun hr ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have h1 := hbal r (Finset.mem_range.mpr hr)
    have h2 := DaryTree.depth_le_maxDepth t_opt ht_opt_u.1 r; omega
  have hUV_disj : Disjoint U V := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    simp only [Finset.mem_filter, hU, hV] at h1 h2; omega
  have hm_card : U.card + V.card = m := by
    rw [← Finset.card_union_of_disjoint hUV_disj, ← hUV_part, Finset.card_range]
  have hkraft := binaryTree_kraft_eq_one ht_opt_u.1
  rw [ht_opt_S, hUV_part, Finset.sum_union hUV_disj] at hkraft
  have hUsum : ∑ r ∈ U, (1 / 2 : ℝ) ^ t_opt.depth r = (U.card : ℝ) * (1 / 2 : ℝ) ^ (M - 1) := by
    calc ∑ r ∈ U, (1 / 2 : ℝ) ^ t_opt.depth r
        = ∑ _ ∈ U, (1 / 2 : ℝ) ^ (M - 1) := Finset.sum_congr rfl fun r hr ↦ by
            have hr' := hr; rw [hU] at hr'; rw [(Finset.mem_filter.mp hr').2]
      _ = (U.card : ℝ) * (1 / 2 : ℝ) ^ (M - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hVsum : ∑ r ∈ V, (1 / 2 : ℝ) ^ t_opt.depth r = (V.card : ℝ) * (1 / 2 : ℝ) ^ M := by
    calc ∑ r ∈ V, (1 / 2 : ℝ) ^ t_opt.depth r
        = ∑ _ ∈ V, (1 / 2 : ℝ) ^ M := Finset.sum_congr rfl fun r hr ↦ by
            have hr' := hr; rw [hV] at hr'; rw [(Finset.mem_filter.mp hr').2]
      _ = (V.card : ℝ) * (1 / 2 : ℝ) ^ M := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hUsum, hVsum] at hkraft
  have hpowM : (U.card : ℝ) * 2 + (V.card : ℝ) = (2 : ℝ) ^ M := by
    have hm1 : (1 / 2 : ℝ) ^ (M - 1) = 2 * (1 / 2 : ℝ) ^ M := by
      conv_rhs => rw [show M = (M - 1) + 1 by omega, pow_succ]
      ring
    rw [hm1] at hkraft
    have h2ne : (2 : ℝ) ^ M ≠ 0 := by positivity
    calc (U.card : ℝ) * 2 + (V.card : ℝ)
        = ((U.card : ℝ) * (2 * (1 / 2 : ℝ) ^ M) +
          (V.card : ℝ) * (1 / 2 : ℝ) ^ M) * (2 : ℝ) ^ M := by
          rw [one_div, inv_pow, add_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ h2ne, mul_one,
            mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
      _ = (2 : ℝ) ^ M := by rw [hkraft, one_mul]
  have hpowM_nat : m + U.card = 2 ^ M := by
    have hmc : (U.card : ℝ) + (V.card : ℝ) = (m : ℝ) := by exact_mod_cast hm_card
    exact_mod_cast (by linarith : (m : ℝ) + (U.card : ℝ) = (2 : ℝ) ^ M)
  have hm_le : m ≤ 2 ^ M := by omega
  have hm_gt : 2 ^ M < 2 * m := by omega
  set b := Nat.log 2 m
  have hb_lo : 2 ^ b ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hb_hi : m < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by omega) m
  refine ⟨hUV_part, hUV_disj, hm_card, ?_⟩
  by_cases hpow : m = 2 ^ b
  · have hMb : M = b := by
      have h1 : 2 ^ M < 2 ^ (b + 1) := by rw [Nat.pow_succ]; rw [hpow] at hm_gt; omega
      have h2 : 2 ^ b ≤ 2 ^ M := hpow ▸ hm_le
      exact le_antisymm
        (Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h1))
        ((Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2)
    have hU0 : U.card = 0 := by rw [hMb, ← hpow] at hpowM_nat; omega
    exact .inl ⟨hMb, hU0, hpow⟩
  · have hMb1 : M = b + 1 := by
      have h1 : 2 ^ b < 2 ^ M := lt_of_lt_of_le (lt_of_le_of_ne hb_lo (Ne.symm hpow)) hm_le
      have h2 : 2 ^ M < 2 ^ (b + 2) := by
        calc 2 ^ M < 2 * m := hm_gt
          _ < 2 * 2 ^ (b + 1) := by omega
          _ = 2 ^ (b + 2) := by rw [Nat.pow_succ]; ring
      have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h1
      have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2
      omega
    exact .inr ⟨hMb1, by rw [hMb1] at hpowM_nat; omega⟩

private lemma gv_sum_rearrangement_le {w : ℕ → ℝ} (hw_anti : ∀ {a b : ℕ}, a ≤ b → w b ≤ w a)
    {c_num m : ℕ} {V : Finset ℕ} (hV_sub : V ⊆ Finset.range m)
    (hV_eq : V.card = m - c_num) :
    ∑ r ∈ Finset.Ico c_num m, w r ≤ ∑ r ∈ V, w r := by
  let I := Finset.Ico c_num m
  have hI_card : I.card = V.card := by simp [I, hV_eq]
  have hdiff_card : (I \ V).card = (V \ I).card := by
    have := Finset.card_sdiff_add_card_inter I V
    have := Finset.card_sdiff_add_card_inter V I
    rw [Finset.inter_comm] at this; omega
  have h1 : ∑ r ∈ I \ V, w r ≤ ((I \ V).card : ℝ) * w c_num := by
    calc ∑ r ∈ I \ V, w r ≤ ∑ _ ∈ I \ V, w c_num :=
          Finset.sum_le_sum fun r hr ↦ hw_anti (Finset.mem_Ico.mp (Finset.mem_sdiff.mp hr).1).1
      _ = ((I \ V).card : ℝ) * w c_num := by simp
  have h2 : ((V \ I).card : ℝ) * w c_num ≤ ∑ r ∈ V \ I, w r := by
    calc ((V \ I).card : ℝ) * w c_num = ∑ _ ∈ V \ I, w c_num := by simp
      _ ≤ ∑ r ∈ V \ I, w r := Finset.sum_le_sum fun r hr ↦ by
          have hrV := Finset.mem_range.mp (hV_sub (Finset.mem_sdiff.mp hr).1)
          have hrnI := (Finset.mem_sdiff.mp hr).2
          simp only [I, Finset.mem_Ico, not_and] at hrnI
          exact hw_anti (by omega)
  have hsI := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := I) (s₂ := V)) (f := w)
  have hsV := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := V) (s₂ := I)) (f := w)
  rw [Finset.sdiff_inter_self_left] at hsI hsV
  rw [Finset.inter_comm V I] at hsV
  have hdc : ((I \ V).card : ℝ) = ((V \ I).card : ℝ) := by exact_mod_cast hdiff_card
  rw [hdc] at h1
  linarith [hsI, hsV, h1, h2]

private lemma gv_base_zero (m : ℕ) (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hlo : 1 ≤ p ^ (m - 1) + p ^ m) {t : DaryTree 2 ℕ}
    (ht : t.UniqueLeavesOn (Finset.range m)) :
    ∑ r ∈ Finset.range m, gvWeight m p 0 r * (golombTruncDepth m 0 r : ℝ) ≤
      t.weightedPathLength (gvWeight m p 0) := by
  by_cases hm1 : m = 1
  · subst hm1
    have hd0 : golombTruncDepth 1 0 0 = 0 := by simp [golombTruncDepth, golombEncode_length_eq]
    rw [Finset.range_one, Finset.sum_singleton, hd0, Nat.cast_zero, mul_zero,
      DaryTree.weightedPathLength_eq_sum_mul_depth _ ht.1]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (by
      have _h1p : 0 < 1 - p := by linarith
      simp only [gvWeight, pow_one]; split_ifs <;> positivity) (Nat.cast_nonneg _)
  · have hm2 : 2 ≤ m := by omega
    have hpm1 : 0 < 1 - p ^ m := sub_pos.mpr (pow_lt_one₀ hp0.le hp1 (by omega))
    have hw_anti : ∀ {a b : ℕ}, a ≤ b → gvWeight m p 0 b ≤ gvWeight m p 0 a := fun {a b} hab ↦ by
      simp only [gvWeight, Nat.not_lt_zero, ↓reduceIte]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0.le hp1.le hab) (by linarith)) hpm1.le
    -- Step 1: Build optimal binary Huffman tree `t_opt` on `Finset.range m` for `gvWeight m p 0`.
    let p0 := geomFinPMF hm hp0 hp1
    have hw_p0 : ∀ r : Fin m, gvWeight m p 0 r.val = (p0 r).toReal := fun r ↦ by
      rw [geomFinPMF_toReal hm hp0 hp1]; simp [gvWeight]
    let t_opt := binaryHuffmanRangeTree m p0
    have ht_opt_u : t_opt.UniqueLeavesOn (Finset.range m) :=
      binaryHuffmanRangeTree_uniqueLeavesOn m p0
    have ht_opt_le : ∀ u : DaryTree 2 ℕ, u.UniqueLeavesOn (Finset.range m) →
        t_opt.weightedPathLength (gvWeight m p 0) ≤ u.weightedPathLength (gvWeight m p 0) :=
      fun u hu ↦ binaryHuffmanRangeTree_wpl_le hm p0 (gvWeight m p 0) hw_p0 hu
    have ht_opt_S : t_opt.leaves.toFinset = Finset.range m := by
      ext r; rw [List.mem_toFinset, ht_opt_u.2 r]
    have hmax1 : 1 ≤ t_opt.maxDepth := by
      cases hc : t_opt with
      | leaf a =>
        have : ({a} : Finset ℕ) = Finset.range m := by rw [← ht_opt_S, hc]; simp
        have := congrArg Finset.card this; simp at this; omega
      | node ch =>
        rw [DaryTree.maxDepth_node]
        have := Finset.le_sup (f := fun d : Fin 2 ↦ (ch d).maxDepth + 1) (Finset.mem_univ 0)
        omega
    -- Step 2: Show `t_opt` has depth spread at most `1` using `1 ≤ p ^ (m - 1) + p ^ m`.
    obtain ⟨A, hAcard, hAsib⟩ := DaryTree.exists_deepest_siblingGroup (by omega) ht_opt_u.1 hmax1
    obtain ⟨a₁, a₂, hne12, rfl⟩ := Finset.card_eq_two.mp hAcard
    have ha₁m : a₁ < m := Finset.mem_range.mp ((ht_opt_u.2 a₁).mp
      (DaryTree.areSiblingGroup_mem_leaves hAsib.1 a₁ (by simp)))
    have ha₂m : a₂ < m := Finset.mem_range.mp ((ht_opt_u.2 a₂).mp
      (DaryTree.areSiblingGroup_mem_leaves hAsib.1 a₂ (by simp)))
    have hbal := gv_base_zero_depth_balanced m hm2 hp0 hp1 hlo ht_opt_u ht_opt_le hne12
      ha₁m ha₂m hAsib
    -- Step 3: Apply Kraft equality on the two-level depth partition `U ∪ V = Finset.range m`.
    let U := (Finset.range m).filter fun r ↦ t_opt.depth r = t_opt.maxDepth - 1
    let V := (Finset.range m).filter fun r ↦ t_opt.depth r = t_opt.maxDepth
    have hV2 : 2 ≤ V.card := by
      have ha₁V : a₁ ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha₁m, hAsib.2 a₁ (by simp)⟩
      have ha₂V : a₂ ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha₂m, hAsib.2 a₂ (by simp)⟩
      exact Finset.one_lt_card.mpr ⟨a₁, ha₁V, a₂, ha₂V, hne12⟩
    obtain ⟨hUV_part, hUV_disj, hm_card, hcases⟩ :=
      gv_base_zero_twoLevel_kraft m hm2 ht_opt_u hmax1 hbal (U := U) (V := V) rfl rfl hV2
    -- Step 4: Compare `golombTruncDepth m 0` to `t_opt` by rearrangement and conclude `≤ t`.
    set b := Nat.log 2 m
    set c_num := 2 ^ (b + 1) - m
    have hb_lo : 2 ^ b ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hb_hi : m < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by omega) m
    have hc_le : c_num ≤ m := by dsimp only [c_num]; rw [Nat.pow_succ] at hb_hi ⊢; omega
    have htd : ∀ r < m, golombTruncDepth m 0 r = if r < c_num then b else b + 1 := fun r hr ↦ by
      simp only [golombTruncDepth, Nat.not_lt_zero, ↓reduceIte, golombEncode_length_eq hm,
        Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, zero_add]; split_ifs <;> omega
    have hopt_le : ∑ r ∈ Finset.range m, gvWeight m p 0 r * (golombTruncDepth m 0 r : ℝ) ≤
        t_opt.weightedPathLength (gvWeight m p 0) := by
      rw [DaryTree.weightedPathLength_eq_sum_mul_depth _ ht_opt_u.1, ht_opt_S]
      rcases hcases with ⟨hMb, hU0, hpow⟩ | ⟨hMb1, hU_eq⟩
      · rw [Finset.card_eq_zero.mp hU0, Finset.empty_union] at hUV_part
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrV : r ∈ V := by rw [← hUV_part]; exact hr
        have hc : c_num = m := by dsimp only [c_num]; rw [hpow, Nat.pow_succ]; omega
        rw [htd r (Finset.mem_range.mp hr),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hc ▸ Finset.mem_range.mp hr) h),
          (Finset.mem_filter.mp hrV).2, hMb]
      · have hV_eq : V.card = m - c_num := by omega
        have hI_le_V := gv_sum_rearrangement_le hw_anti (Finset.filter_subset _ _) hV_eq
        have hLHS : ∑ r ∈ Finset.range m, gvWeight m p 0 r * (golombTruncDepth m 0 r : ℝ) =
            (b : ℝ) * (∑ r ∈ Finset.range m, gvWeight m p 0 r) +
              ∑ r ∈ Finset.Ico c_num m, gvWeight m p 0 r := by
          rw [← Finset.sum_range_add_sum_Ico _ hc_le, ← Finset.sum_range_add_sum_Ico _ hc_le,
            mul_add, Finset.mul_sum, Finset.mul_sum]
          have ha : ∑ r ∈ Finset.range c_num, gvWeight m p 0 r * (golombTruncDepth m 0 r : ℝ) =
              ∑ r ∈ Finset.range c_num, (b : ℝ) * gvWeight m p 0 r :=
            Finset.sum_congr rfl fun r hr ↦ by
              rw [htd r (by have := Finset.mem_range.mp hr; omega),
                ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hr) h), mul_comm]
          have hb : ∑ r ∈ Finset.Ico c_num m, gvWeight m p 0 r * (golombTruncDepth m 0 r : ℝ) =
              ∑ r ∈ Finset.Ico c_num m, ((b : ℝ) * gvWeight m p 0 r + gvWeight m p 0 r) :=
            Finset.sum_congr rfl fun r hr ↦ by
              rw [htd r (Finset.mem_Ico.mp hr).2,
                ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (Finset.mem_Ico.mp hr).1)),
                Nat.cast_add, Nat.cast_one]; ring
          rw [ha, hb, Finset.sum_add_distrib]; ring
        have hRHS : ∑ r ∈ Finset.range m, gvWeight m p 0 r * (t_opt.depth r : ℝ) =
            (b : ℝ) * (∑ r ∈ Finset.range m, gvWeight m p 0 r) + ∑ r ∈ V, gvWeight m p 0 r := by
          rw [hUV_part, Finset.sum_union hUV_disj, Finset.sum_union hUV_disj, mul_add,
            Finset.mul_sum, Finset.mul_sum]
          have ha : ∑ r ∈ U, gvWeight m p 0 r * (t_opt.depth r : ℝ) =
              ∑ r ∈ U, (b : ℝ) * gvWeight m p 0 r :=
            Finset.sum_congr rfl fun r hr ↦ by
              rw [(Finset.mem_filter.mp hr).2, hMb1, Nat.add_sub_cancel, mul_comm]
          have hb : ∑ r ∈ V, gvWeight m p 0 r * (t_opt.depth r : ℝ) =
              ∑ r ∈ V, ((b : ℝ) * gvWeight m p 0 r + gvWeight m p 0 r) :=
            Finset.sum_congr rfl fun r hr ↦ by
              rw [(Finset.mem_filter.mp hr).2, hMb1, Nat.cast_add, Nat.cast_one]; ring
          rw [ha, hb, Finset.sum_add_distrib]; ring
        linarith
    exact hopt_le.trans (ht_opt_le t ht)

private lemma gvWeight_succ_min_pair (m : ℕ) (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hup : p ^ m + p ^ (m + 1) ≤ 1) (hlo : 1 ≤ p ^ (m - 1) + p ^ m) (L : ℕ) :
    ∀ a ∈ ({L, L + m} : Finset ℕ), ∀ x ∈ Finset.range (L + 1 + m),
      x ∉ ({L, L + m} : Finset ℕ) → gvWeight m p (L + 1) a ≤ gvWeight m p (L + 1) x := by
  have hpm1 : 0 < 1 - p ^ m := sub_pos.mpr (pow_lt_one₀ hp0.le hp1 (by omega))
  intro a ha x hxS hxA
  have hx : x < L + 1 + m := Finset.mem_range.mp hxS
  have hneL : x ≠ L := fun h ↦ hxA (by simp [h])
  have hneLm : x ≠ L + m := fun h ↦ hxA (by simp [h])
  rcases Finset.mem_insert.mp ha with haL | ha'
  · rw [haL]
    have hwL : gvWeight m p (L + 1) L = (1 - p) * p ^ L := by simp [gvWeight]
    rw [hwL]
    by_cases hxlt : x < L
    · rw [gvWeight, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0.le hp1.le (by omega))
        (by linarith)
    · have hx_tail : L + 1 ≤ x ∧ x ≤ L + m - 1 := by omega
      rw [gvWeight, ite_eq_right_iff.mpr (fun h ↦ by omega), le_div_iff₀ hpm1, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have hpow : p ^ L * (1 - p ^ m) ≤ p ^ L * p ^ (m - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hp0.le L)
      have hpow2 : p ^ L * p ^ (m - 1) ≤ p ^ x := by
        rw [← pow_add]; exact pow_le_pow_of_le_one hp0.le hp1.le (by omega)
      exact hpow.trans hpow2
  · rw [Finset.mem_singleton.mp ha']
    have hwLm : gvWeight m p (L + 1) (L + m) = (1 - p) * p ^ (L + m) / (1 - p ^ m) := by
      simp [gvWeight, show ¬ L + m < L + 1 by omega]
    rw [hwLm]
    by_cases hxlt : x < L + 1
    · rw [gvWeight, ite_eq_left_iff.mpr (fun h ↦ absurd hxlt h), div_le_iff₀ hpm1, mul_assoc]
      have hxL : x ≤ L - 1 := by omega
      have hL1 : 1 ≤ L := by omega
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have hpow : p ^ (L + m) ≤ p ^ (L - 1) * (1 - p ^ m) := by
        have h1 : p ^ (L + m) = p ^ (L - 1) * p ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [h1]; exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hp0.le _)
      have hpow2 : p ^ (L - 1) * (1 - p ^ m) ≤ p ^ x * (1 - p ^ m) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp0.le hp1.le hxL) hpm1.le
      exact hpow.trans hpow2
    · rw [gvWeight, ite_eq_right_iff.mpr (fun h ↦ absurd h hxlt)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0.le hp1.le (by omega))
          (by linarith)) hpm1.le

private lemma gvWeight_merge (m : ℕ) (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (L : ℕ) :
    gvWeight m p (L + 1) L + gvWeight m p (L + 1) (L + m) = gvWeight m p L L := by
  have hpm1 : 0 < 1 - p ^ m := sub_pos.mpr (pow_lt_one₀ hp0.le hp1 (by omega))
  simp only [gvWeight, Nat.lt_irrefl, ↓reduceIte, show L < L + 1 by omega,
    show ¬ L + m < L + 1 by omega]
  field_simp [hpm1.ne']; rw [pow_add]; ring

private lemma gv_truncDepth_step_sum (m : ℕ) (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (L : ℕ) :
    ∑ n ∈ Finset.range (L + m), gvWeight m p L n * (golombTruncDepth m L n : ℝ) +
        gvWeight m p L L =
      ∑ n ∈ Finset.range (L + 1 + m),
        gvWeight m p (L + 1) n * (golombTruncDepth m (L + 1) n : ℝ) := by
  have hmerge := gvWeight_merge m hm hp0 hp1 L
  have hL_len : (golombEncode m (L + m)).length = (golombEncode m L).length + 1 := by
    simp only [golombEncode_def, List.length_append, List.length_replicate, List.length_singleton,
      Nat.add_div_right _ hm, Nat.add_mod_right]; omega
  have hL_pos : 1 ≤ (golombEncode m L).length := by
    rw [golombEncode_length_eq hm]
    exact Nat.le_add_right_of_le (Nat.le_add_left_of_le (Nat.le_add_left 1 _))
  have hSplit1 :=
    Finset.sum_range_add_sum_Ico (fun n ↦ gvWeight m p L n * (golombTruncDepth m L n : ℝ))
      (by omega : L ≤ L + m)
  have hSplit2 := Finset.sum_range_add_sum_Ico
    (fun n ↦ gvWeight m p (L + 1) n * (golombTruncDepth m (L + 1) n : ℝ))
    (by omega : L ≤ L + 1 + m)
  have hIco1 : ∑ n ∈ Finset.Ico L (L + m), gvWeight m p L n * (golombTruncDepth m L n : ℝ) =
      gvWeight m p L L * (golombTruncDepth m L L : ℝ) +
      ∑ n ∈ Finset.Ico (L + 1) (L + m), gvWeight m p L n * (golombTruncDepth m L n : ℝ) :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega : L < L + m) _
  have hIco2 : ∑ n ∈ Finset.Ico L (L + 1 + m),
        gvWeight m p (L + 1) n * (golombTruncDepth m (L + 1) n : ℝ) =
      gvWeight m p (L + 1) L * (golombTruncDepth m (L + 1) L : ℝ) +
      (∑ n ∈ Finset.Ico (L + 1) (L + m),
        gvWeight m p (L + 1) n * (golombTruncDepth m (L + 1) n : ℝ) +
        gvWeight m p (L + 1) (L + m) * (golombTruncDepth m (L + 1) (L + m) : ℝ)) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : L < L + 1 + m),
      show L + 1 + m = (L + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega : L + 1 ≤ L + m)]
  have hlow : ∑ n ∈ Finset.range L, gvWeight m p L n * (golombTruncDepth m L n : ℝ) =
      ∑ n ∈ Finset.range L, gvWeight m p (L + 1) n * (golombTruncDepth m (L + 1) n : ℝ) :=
    Finset.sum_congr rfl fun n hn ↦ by
      have hnl := Finset.mem_range.mp hn
      simp [gvWeight, golombTruncDepth, hnl, show n < L + 1 by omega]
  have hmid : ∑ n ∈ Finset.Ico (L + 1) (L + m),
        gvWeight m p L n * (golombTruncDepth m L n : ℝ) =
      ∑ n ∈ Finset.Ico (L + 1) (L + m),
        gvWeight m p (L + 1) n * (golombTruncDepth m (L + 1) n : ℝ) :=
    Finset.sum_congr rfl fun n hn ↦ by
      have hnl := (Finset.mem_Ico.mp hn).1
      simp [gvWeight, golombTruncDepth, show ¬ n < L by omega, show ¬ n < L + 1 by omega]
  have htop : gvWeight m p L L * (golombTruncDepth m L L : ℝ) + gvWeight m p L L =
      gvWeight m p (L + 1) L * (golombTruncDepth m (L + 1) L : ℝ) +
        gvWeight m p (L + 1) (L + m) * (golombTruncDepth m (L + 1) (L + m) : ℝ) := by
    have h1 : golombTruncDepth m (L + 1) L = (golombEncode m L).length := by
      simp [golombTruncDepth]
    have h2 : golombTruncDepth m (L + 1) (L + m) = (golombEncode m L).length := by
      simp only [golombTruncDepth, show ¬ L + m < L + 1 by omega, ↓reduceIte, hL_len]; omega
    have h3 : (golombTruncDepth m L L : ℝ) + 1 = ((golombEncode m L).length : ℝ) := by
      simp only [golombTruncDepth, Nat.lt_irrefl, ↓reduceIte]
      exact_mod_cast Nat.sub_add_cancel hL_pos
    rw [h1, h2, ← add_mul, hmerge, ← h3]; ring
  linarith

private lemma gv_step_opt (m : ℕ) (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hup : p ^ m + p ^ (m + 1) ≤ 1) (hlo : 1 ≤ p ^ (m - 1) + p ^ m) :
    ∀ (L : ℕ) (t : DaryTree 2 ℕ), t.UniqueLeavesOn (Finset.range (L + m)) →
      ∑ n ∈ Finset.range (L + m), gvWeight m p L n * (golombTruncDepth m L n : ℝ) ≤
        t.weightedPathLength (gvWeight m p L) := by
  intro L; induction L with
  | zero => intro t ht; simpa using gv_base_zero m hm hp0 hp1 hlo (by simpa using ht)
  | succ L ih =>
    intro t ht
    set S := Finset.range (L + 1 + m)
    set A : Finset ℕ := {L, L + m}
    have hAS : A ⊆ S := by
      intro x hx; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hAcard : A.card = 2 := Finset.card_pair (by omega)
    -- Step 1: Exchange `{L, L + m}` to a deepest sibling pair and collapse into `L`.
    have hAmin := gvWeight_succ_min_pair m hm hp0 hp1 hup hlo L
    obtain ⟨t₁, ht₁u, ht₁sib, ht₁wpl⟩ := DaryTree.daryTree_exchange_le le_rfl
      (gvWeight m p (L + 1)) ht hAS hAcard hAmin
    obtain ⟨ht₁'u, ht₁'wpl⟩ := DaryTree.collapseSiblingGroup_spec (gvWeight m p (L + 1)) ht₁u
      (Finset.mem_insert_self L {L + m}) ht₁sib.1
    set t₁' := t₁.collapseSiblingGroup A L
    -- Step 2: Match collapsed tree weights to `gvWeight m p L` and apply the induction hypothesis.
    have hS' : insert L (S \ A) = Finset.range (L + m) := by
      ext z; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_range, S, A,
        Finset.mem_singleton]; omega
    have hmerge := gvWeight_merge m hm hp0 hp1 L
    let w' : ℕ → ℝ :=
      fun x ↦ if x = L then ∑ z ∈ A, gvWeight m p (L + 1) z else gvWeight m p (L + 1) x
    have hw'_eq : ∀ x ∈ Finset.range (L + m), w' x = gvWeight m p L x := fun x hx ↦ by
      have hxm := Finset.mem_range.mp hx
      by_cases hxL : x = L
      · rw [hxL]; simp only [w', ↓reduceIte]
        exact (Finset.sum_pair (by omega : L ≠ L + m)).trans hmerge
      · simp only [w', hxL, ↓reduceIte, gvWeight]
        by_cases hlt : x < L
        · simp [hlt, show x < L + 1 by omega]
        · simp [hlt, show ¬ x < L + 1 by omega]
    have ht₁'_wpl : t₁'.weightedPathLength w' = t₁'.weightedPathLength (gvWeight m p L) := by
      rw [DaryTree.weightedPathLength_eq_sum_mul_depth _ ht₁'u.1,
        DaryTree.weightedPathLength_eq_sum_mul_depth _ ht₁'u.1]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [hw'_eq x (hS' ▸ (ht₁'u.2 x).mp (List.mem_toFinset.mp hx))]
    -- Step 3: Shift the truncated Golomb depth sum from `L` to `L + 1` by `gvWeight m p L L`.
    have hih := ih t₁' (hS' ▸ ht₁'u)
    have hsum_step := gv_truncDepth_step_sum m hm hp0 hp1 L
    have hsumA : ∑ z ∈ A, gvWeight m p (L + 1) z = gvWeight m p L L := by
      rw [Finset.sum_pair (by omega : L ≠ L + m), hmerge]
    linarith [ht₁'wpl, ht₁'_wpl, hih, ht₁wpl, hsum_step, hsumA]

private lemma gv_trunc_bound (m : ℕ) (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hup : p ^ m + p ^ (m + 1) ≤ 1) (hlo : 1 ≤ p ^ (m - 1) + p ^ m) (c' : ℕ → List Bool)
    (hc' : IsUniquelyDecodableCode c')
    (hsum : Summable fun n : ℕ ↦ (1 - p) * p ^ n * ((c' n).length : ℝ)) (k : ℕ) :
    ∑ n ∈ Finset.range (k + 1), (1 - p) * p ^ n * ((golombEncode m n).length : ℝ) ≤
      (∑' n : ℕ, (1 - p) * p ^ n * ((c' n).length : ℝ)) +
        (1 - p) * (m : ℝ) * p ^ k + (((k + 1 + m : ℕ) : ℝ)) * p ^ (k + 1) := by
  set L := k + 1
  have hL1 : 1 ≤ L := Nat.succ_pos k
  let pL := geomFinPMF hL1 hp0 hp1
  -- Step 1: Restrict `c'` to `Fin L` and dominate by a binary Huffman tree `tL`.
  let e : Bool ≃ Fin 2 := _root_.finTwoEquiv.symm
  let c'L : Fin L → List (Fin 2) := fun i ↦ (c' i.val).map e
  have hc'L : IsUniquelyDecodableCode c'L := by
    refine ⟨fun i j hij ↦ Fin.ext (hc'.injective ((List.map_injective_iff.mpr e.injective) hij)),
      fun L₁ L₂ hL₁ hL₂ hflat ↦ ?_⟩
    have hmem : ∀ Ls : List (List (Fin 2)), (∀ w ∈ Ls, w ∈ Set.range c'L) →
        ∀ w ∈ Ls.map (List.map e.symm), w ∈ Set.range c' := by
      intro Ls hLs w hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      obtain ⟨i, rfl⟩ := hLs u hu
      exact ⟨i.val, by simp [c'L, List.map_map]⟩
    have hmeq := hc'.isUniquelyDecodable_range (L₁.map (List.map e.symm))
      (L₂.map (List.map e.symm)) (hmem L₁ hL₁) (hmem L₂ hL₂)
      (by rw [← List.map_flatten, ← List.map_flatten, hflat])
    have hinv : ∀ Ls : List (List (Fin 2)),
        (Ls.map (List.map e.symm)).map (List.map e) = Ls := fun Ls ↦ by
      simp [List.map_map, Function.comp_def]
    simpa [hinv] using congrArg (List.map (List.map e)) hmeq
  have hc'_le := daryHuffmanCode_optimalUniquelyDecodable 2 le_rfl pL c'L hc'L
  have hdenL : 0 < 1 - p ^ L := sub_pos.mpr (pow_lt_one₀ hp0.le hp1 (by omega))
  have hhuf_le : ∑ i : Fin L, (1 - p) * p ^ i.val * ((daryHuffmanCode 2 le_rfl pL i).length : ℝ) ≤
      ∑ i : Fin L, (1 - p) * p ^ i.val * ((c' i.val).length : ℝ) := by
    have hm_le := mul_le_mul_of_nonneg_left hc'_le hdenL.le
    have hpL_val : ∀ i : Fin L, (pL i).toReal = (1 - p) * p ^ i.val / (1 - p ^ L) :=
      geomFinPMF_toReal hL1 hp0 hp1
    simp only [expectedCodeLength_def, Finset.mul_sum, hpL_val] at hm_le
    convert hm_le using 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · field_simp [hdenL.ne']
    · simp only [c'L, List.length_map]; field_simp [hdenL.ne']
  let tL := binaryHuffmanRangeTree L pL
  have htL_u : tL.UniqueLeavesOn (Finset.range L) := binaryHuffmanRangeTree_uniqueLeavesOn L pL
  have htL_depth : ∀ i : Fin L, tL.depth i.val = (daryHuffmanCode 2 le_rfl pL i).length :=
    binaryHuffmanRangeTree_depth L pL
  -- Step 2: Expand leaf `k` of `tL` by a binary comb carrying `{k} ∪ [L, L + m)`.
  let tail : List ℕ := List.ofFn fun r : Fin m ↦ L + r.val
  let sub := binaryComb k tail
  have hsub_nd : (k :: tail).Nodup := by
    rw [List.nodup_cons]; refine ⟨fun hk ↦ ?_, ?_⟩
    · obtain ⟨r, hr⟩ := List.mem_ofFn.mp hk; omega
    · exact List.nodup_ofFn.mpr fun r₁ r₂ h ↦ Fin.ext (by omega)
  have hsub_disj : ∀ x ∈ sub.leaves, x = k ∨ x ∉ Finset.range L := fun x hx ↦ by
    rw [binaryComb_leaves, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact .inl rfl
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx; exact .inr (by simp [L]; omega)
  have hsub_mem : sub.leaves.toFinset = insert k (Finset.Ico L (L + m)) := by
    ext x; simp only [List.mem_toFinset, sub, tail, binaryComb_leaves, List.mem_cons,
      List.mem_ofFn, Finset.mem_insert, Finset.mem_Ico]
    exact ⟨fun h ↦ h.elim .inl fun ⟨r, hr⟩ ↦ .inr ⟨by omega, by omega⟩,
      fun h ↦ h.elim .inl fun ⟨_h1, _h2⟩ ↦ .inr ⟨⟨x - L, by omega⟩, by simp; omega⟩⟩
  let tL' := tL.expandLeaf k sub
  obtain ⟨htL'u, hd_sub, hd_oth⟩ :=
    expandLeaf_general_spec htL_u (Finset.mem_range.mpr (by omega))
    (by rw [binaryComb_leaves]; exact hsub_nd) hsub_disj
  have hSL' : (Finset.range L).erase k ∪ sub.leaves.toFinset = Finset.range (L + m) := by
    rw [hsub_mem]; ext z; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_range,
      Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hSL'] at htL'u
  -- Step 3: Bound `tL'.weightedPathLength (gvWeight m p L)` over `[0, L)` and `[L, L + m)`.
  have hgv := gv_step_opt m hm hp0 hp1 hup hlo L tL' htL'u
  have hdrop : ∑ n ∈ Finset.range L, (1 - p) * p ^ n * ((golombEncode m n).length : ℝ) ≤
      ∑ n ∈ Finset.range (L + m), gvWeight m p L n * (golombTruncDepth m L n : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : L ≤ L + m)]
    have hlhs : ∑ n ∈ Finset.range L, (1 - p) * p ^ n * ((golombEncode m n).length : ℝ) =
        ∑ n ∈ Finset.range L, gvWeight m p L n * (golombTruncDepth m L n : ℝ) :=
      Finset.sum_congr rfl fun n hn ↦ by
        have := Finset.mem_range.mp hn; simp [gvWeight, golombTruncDepth, this]
    have hrhs : 0 ≤ ∑ n ∈ Finset.Ico L (L + m), gvWeight m p L n * (golombTruncDepth m L n : ℝ) :=
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (by
        simp only [gvWeight]; have := sub_pos.mpr (pow_lt_one₀ hp0.le hp1 (by omega : m ≠ 0))
        split_ifs <;> positivity) (Nat.cast_nonneg _)
    linarith [hlhs, hrhs]
  have hwpl_bound : tL'.weightedPathLength (gvWeight m p L) ≤
      (∑ i : Fin L, (1 - p) * p ^ i.val * ((daryHuffmanCode 2 le_rfl pL i).length : ℝ)) +
        (1 - p) * (m : ℝ) * p ^ k + ((L + m : ℕ) : ℝ) * p ^ L := by
    have htL_S : tL.leaves.toFinset = Finset.range L := by
      ext n; rw [List.mem_toFinset, htL_u.2 n]
    have htL_lt : tL.depth k < L := by
      have hk_in : k ∈ tL.leaves := (htL_u.2 k).mpr (Finset.mem_range.mpr (by omega))
      have hlen : tL.leaves.length = L := by
        rw [← List.toFinset_card_of_nodup htL_u.1, htL_S, Finset.card_range]
      exact hlen ▸ binaryTree_depth_lt_length htL_u.1 hk_in
    have htL'S : tL'.leaves.toFinset = Finset.range (L + m) := by
      ext z; rw [List.mem_toFinset, htL'u.2 z]
    rw [DaryTree.weightedPathLength_eq_sum_mul_depth _ htL'u.1, htL'S,
      ← Finset.sum_range_add_sum_Ico _ (by omega : L ≤ L + m)]
    have hsub_le : ∀ x ∈ sub.leaves, tL'.depth x ≤ L + m := fun x hx ↦ by
      rw [hd_sub x hx]
      have hbd : sub.depth x ≤ tail.length := binaryComb_depth_le k tail hsub_nd x
      have hlen : tail.length = m := List.length_ofFn
      omega
    have hk_le : tL'.depth k ≤ tL.depth k + m := by
      rw [hd_sub k (by rw [binaryComb_leaves]; exact List.mem_cons_self)]
      have hbd : sub.depth k ≤ tail.length := binaryComb_depth_le k tail hsub_nd k
      have hlen : tail.length = m := List.length_ofFn
      omega
    have hhead : ∑ n ∈ Finset.range L, gvWeight m p L n * (tL'.depth n : ℝ) ≤
        (∑ i : Fin L, (1 - p) * p ^ i.val * ((daryHuffmanCode 2 le_rfl pL i).length : ℝ)) +
          (1 - p) * (m : ℝ) * p ^ k := by
      have hsplitL : ∀ f : ℕ → ℝ, ∑ n ∈ Finset.range L, f n =
          (∑ n ∈ Finset.range k, f n) + f k := fun f ↦ Finset.sum_range_succ f k
      have hfin_eq : ∑ i : Fin L,
            (1 - p) * p ^ i.val * ((daryHuffmanCode 2 le_rfl pL i).length : ℝ) =
          ∑ n ∈ Finset.range L, (1 - p) * p ^ n *
            ((if h : n < L then (daryHuffmanCode 2 le_rfl pL ⟨n, h⟩).length else 0 : ℕ) : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
      rw [hfin_eq, hsplitL, hsplitL]
      have h1 : ∑ n ∈ Finset.range k, gvWeight m p L n * (tL'.depth n : ℝ) =
          ∑ n ∈ Finset.range k, (1 - p) * p ^ n *
            ((if h : n < L then (daryHuffmanCode 2 le_rfl pL ⟨n, h⟩).length else 0 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun n hn ↦ by
          have hnk := Finset.mem_range.mp hn
          have hnL : n < L := by omega
          have hd : tL'.depth n = tL.depth n := hd_oth n (Finset.mem_range.mpr hnL) (by omega)
          simp only [gvWeight, hnL, ↓reduceIte, ↓reduceDIte, hd, htL_depth ⟨n, hnL⟩]
      have h2 : gvWeight m p L k * (tL'.depth k : ℝ) ≤
          (1 - p) * p ^ k * ((daryHuffmanCode 2 le_rfl pL ⟨k, by omega⟩).length : ℝ) +
            (1 - p) * (m : ℝ) * p ^ k := by
        simp only [gvWeight, show k < L by omega, ↓reduceIte, ← htL_depth ⟨k, by omega⟩]
        have hcast : (tL'.depth k : ℝ) ≤ (tL.depth k : ℝ) + (m : ℝ) := by exact_mod_cast hk_le
        nlinarith [mul_nonneg (show 0 ≤ 1 - p by linarith) (pow_nonneg hp0.le k)]
      simp only [show k < L by omega, ↓reduceDIte] at h1 ⊢
      linarith [h1, h2]
    have htail : ∑ n ∈ Finset.Ico L (L + m), gvWeight m p L n * (tL'.depth n : ℝ) ≤
        ((L + m : ℕ) : ℝ) * p ^ L := by
      have hpm1 : 0 < 1 - p ^ m := sub_pos.mpr (pow_lt_one₀ hp0.le hp1 (by omega))
      have hterm : ∑ n ∈ Finset.Ico L (L + m), gvWeight m p L n * (tL'.depth n : ℝ) ≤
          ∑ n ∈ Finset.Ico L (L + m), gvWeight m p L n * ((L + m : ℕ) : ℝ) :=
        Finset.sum_le_sum fun n hn ↦ by
          have hnI := Finset.mem_Ico.mp hn
          refine mul_le_mul_of_nonneg_left ?_
            (by simp only [gvWeight, show ¬ n < L by omega, ↓reduceIte]; positivity)
          have hmem_sub : n ∈ sub.leaves := by
            rw [binaryComb_leaves]
            exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨⟨n - L, by omega⟩, by simp; omega⟩)
          exact_mod_cast hsub_le n hmem_sub
      have hsum_w : ∑ n ∈ Finset.Ico L (L + m), gvWeight m p L n = p ^ L := by
        have hcongr : ∑ n ∈ Finset.Ico L (L + m), gvWeight m p L n =
            ∑ r ∈ Finset.range m, (1 - p) * p ^ (L + r) / (1 - p ^ m) := by
          rw [show Finset.Ico L (L + m) = Finset.Ico (0 + L) (m + L) by congr 1 <;> omega,
            ← Finset.sum_Ico_add (fun n ↦ gvWeight m p L n) 0 m L, Nat.Ico_zero_eq_range]
          exact Finset.sum_congr rfl fun r _ ↦ by
            simp only [gvWeight, show ¬ L + r < L by omega, ↓reduceIte]
        rw [hcongr, ← Finset.sum_div, ← Finset.mul_sum]
        simp_rw [pow_add, ← Finset.mul_sum]
        have hg := geom_sum_mul_neg p m
        rw [show (1 - p) * (p ^ L * ∑ x ∈ Finset.range m, p ^ x) =
          p ^ L * (1 - p ^ m) by linear_combination p ^ L * hg,
          mul_div_cancel_right₀ _ hpm1.ne']
      rw [← Finset.sum_mul, hsum_w, mul_comm] at hterm; exact hterm
    linarith [hhead, htail]
  -- Step 4: Chain the finite optimality inequality with the partial sum of `c'`.
  have hsum_part : ∑ i : Fin L, (1 - p) * p ^ i.val * ((c' i.val).length : ℝ) ≤
      ∑' n : ℕ, (1 - p) * p ^ n * ((c' n).length : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ (1 - p) * p ^ n * ((c' n).length : ℝ))]
    exact hsum.sum_le_tsum (Finset.range L) fun n _ ↦
      mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hp0.le n)) (Nat.cast_nonneg _)
  linarith [hdrop, hgv, hwpl_bound, hhuf_le, hsum_part]

/-- **Gallager–van Voorhis (1975) Geometric-Law Optimality**: for `0 < p < 1` and `m ≥ 1`
satisfying `p ^ m + p ^ (m + 1) ≤ 1 ≤ p ^ (m - 1) + p ^ m`, `golombEncode m` minimizes expected
codeword length over all uniquely decodable binary codes `c' : ℕ → List Bool`. -/
theorem golombEncode_geometric_optimalUniquelyDecodable (m : ℕ) (hm : 1 ≤ m) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hup : p ^ m + p ^ (m + 1) ≤ 1)
    (hlo : 1 ≤ p ^ (m - 1) + p ^ m) (c' : ℕ → List Bool)
    (hc' : IsUniquelyDecodableCode c')
    (hsum : Summable fun n : ℕ ↦ (1 - p) * p ^ n * ((c' n).length : ℝ)) :
    ∑' n : ℕ, (1 - p) * p ^ n * ((golombEncode m n).length : ℝ) ≤
      ∑' n : ℕ, (1 - p) * p ^ n * ((c' n).length : ℝ) := by
  set S_g := ∑' n : ℕ, (1 - p) * p ^ n * ((golombEncode m n).length : ℝ)
  set S_c := ∑' n : ℕ, (1 - p) * p ^ n * ((c' n).length : ℝ)
  -- Step 1: Partial sums for `golombEncode m` converge to `S_g`.
  have hLHS : Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.range (k + 1),
        (1 - p) * p ^ n * ((golombEncode m n).length : ℝ)) atTop (𝓝 S_g) :=
    (golombEncode_geometric_summable m hm hp0.le hp1).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
  -- Step 2: Truncation error terms tend to `0`, so the upper envelope converges to `S_c`.
  have hp_pow : Tendsto (fun k : ℕ ↦ p ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hp0.le hp1
  have hkp_sum : Summable (fun k : ℕ ↦ (k : ℝ) * p ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_of_nonneg hp0.le]; exact hp1)).summable
  have hkp_pow : Tendsto (fun k : ℕ ↦ (k : ℝ) * p ^ k) atTop (𝓝 0) :=
    hkp_sum.tendsto_atTop_zero
  have h1 : Tendsto (fun k : ℕ ↦ (1 - p) * (m : ℝ) * p ^ k) atTop (𝓝 0) := by
    have h := hp_pow.const_mul ((1 - p) * (m : ℝ))
    rwa [mul_zero] at h
  have h2 : Tendsto (fun k : ℕ ↦ (((k + 1 + m : ℕ) : ℝ)) * p ^ (k + 1)) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ (((k + 1 + m : ℕ) : ℝ)) * p ^ (k + 1)) =
        fun k : ℕ ↦ p * ((k : ℝ) * p ^ k) + (1 + (m : ℝ)) * p * p ^ k := by
      funext k; push_cast; rw [pow_succ]; ring
    rw [heq]
    have h := (hkp_pow.const_mul p).add (hp_pow.const_mul ((1 + (m : ℝ)) * p))
    rwa [mul_zero, mul_zero, add_zero] at h
  have hRHS : Tendsto (fun k : ℕ ↦
        S_c + (1 - p) * (m : ℝ) * p ^ k + (((k + 1 + m : ℕ) : ℝ)) * p ^ (k + 1))
      atTop (𝓝 S_c) := by
    have h := (tendsto_const_nhds (x := S_c).add h1).add h2
    rwa [add_zero, add_zero] at h
  -- Step 3: Pass to the limit in the finite truncation bound `gv_trunc_bound`.
  exact le_of_tendsto_of_tendsto' hLHS hRHS
    (gv_trunc_bound m hm hp0 hp1 hup hlo c' hc' hsum)

/-- **Gallager–van Voorhis Optimality over Prefix-Free Codes**. -/
theorem golombEncode_geometric_optimalPrefixCode (m : ℕ) (hm : 1 ≤ m) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hup : p ^ m + p ^ (m + 1) ≤ 1) (hlo : 1 ≤ p ^ (m - 1) + p ^ m)
    (c' : ℕ → List Bool) (hc' : IsPrefixFreeCode c')
    (hsum : Summable fun n : ℕ ↦ (1 - p) * p ^ n * ((c' n).length : ℝ)) :
    ∑' n : ℕ, (1 - p) * p ^ n * ((golombEncode m n).length : ℝ) ≤
      ∑' n : ℕ, (1 - p) * p ^ n * ((c' n).length : ℝ) :=
  golombEncode_geometric_optimalUniquelyDecodable m hm hp0 hp1 hup hlo c'
    hc'.isUniquelyDecodableCode hsum

/-- **Golomb–Rice Prefix Bijection, Expected Length, and Gallager–van Voorhis Optimality**:
prefix-freeness and stream-decoding bijection for all `m ≥ 1`, complete Kraft partition `= 1`,
Rice and general-`m` Golomb geometric expected lengths, Gallager–van Voorhis geometric-law
optimality over all uniquely decodable and prefix-free codes, and optimal witnesses. -/
theorem golombRice_geometricSource_prefixBijection :
    (∀ m : ℕ, 1 ≤ m →
      IsPrefixFreeCode (golombEncode m) ∧
      (∀ (n : ℕ) (rest : List Bool), golombDecode m (golombEncode m n ++ rest) = some (n, rest)) ∧
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (golombEncode m n).length = 1) ∧
    (∀ (k n : ℕ), (golombEncode (2 ^ k) n).length = n / 2 ^ k + 1 + k) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ p : ℝ, 0 ≤ p → p < 1 →
      ∑' n : ℕ, (1 - p) * p ^ n * ((golombEncode m n).length : ℝ) =
        ((Nat.log 2 m + 1 : ℕ) : ℝ) + p ^ (2 ^ (Nat.log 2 m + 1) - m) / (1 - p ^ m)) ∧
    (∀ (k : ℕ) (p : ℝ), 0 ≤ p → p < 1 →
      ∑' n : ℕ, (1 - p) * p ^ n * ((golombEncode (2 ^ k) n).length : ℝ) =
        (k + 1 : ℝ) + p ^ (2 ^ k) / (1 - p ^ (2 ^ k))) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ p : ℝ, 0 < p → p < 1 → p ^ m + p ^ (m + 1) ≤ 1 →
      1 ≤ p ^ (m - 1) + p ^ m → ∀ c' : ℕ → List Bool,
      IsUniquelyDecodableCode c' →
      Summable (fun n : ℕ ↦ (1 - p) * p ^ n * ((c' n).length : ℝ)) →
      ∑' n : ℕ, (1 - p) * p ^ n * ((golombEncode m n).length : ℝ) ≤
        ∑' n : ℕ, (1 - p) * p ^ n * ((c' n).length : ℝ)) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ p : ℝ, 0 < p → p < 1 → p ^ m + p ^ (m + 1) ≤ 1 →
      1 ≤ p ^ (m - 1) + p ^ m → ∀ c' : ℕ → List Bool,
      IsPrefixFreeCode c' →
      Summable (fun n : ℕ ↦ (1 - p) * p ^ n * ((c' n).length : ℝ)) →
      ∑' n : ℕ, (1 - p) * p ^ n * ((golombEncode m n).length : ℝ) ≤
        ∑' n : ℕ, (1 - p) * p ^ n * ((c' n).length : ℝ)) ∧
    ((golombEncode 3 0).length = 2 ∧ (golombEncode 3 1).length = 3 ∧
      golombDecode 3 (golombEncode 3 7 ++ [true, false]) = some (7, [true, false]) ∧
      (∑' n : ℕ, (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ n * ((golombEncode 1 n).length : ℝ) = 2 ∧
        ∀ c' : ℕ → List Bool, IsUniquelyDecodableCode c' →
          Summable (fun n : ℕ ↦ (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ n * ((c' n).length : ℝ)) →
          (2 : ℝ) ≤ ∑' n : ℕ,
            (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ n * ((c' n).length : ℝ)) ∧
      (∑' n : ℕ, (1 - (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ n * ((golombEncode 2 n).length : ℝ) =
          23 / 7 ∧
        ∀ c' : ℕ → List Bool, IsUniquelyDecodableCode c' →
          Summable (fun n : ℕ ↦ (1 - (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ n * ((c' n).length : ℝ)) →
          (23 / 7 : ℝ) ≤ ∑' n : ℕ,
            (1 - (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ n * ((c' n).length : ℝ))) := by
  refine ⟨fun m hm ↦ ⟨isPrefixFreeCode_golombEncode hm, golombDecode_append hm,
      golombEncode_kraft_tsum hm⟩,
    riceEncode_length, fun m hm p hp0 hp1 ↦ golombEncode_geometric_expectedLength m hm hp0 hp1,
    fun k p hp0 hp1 ↦ riceEncode_geometric_expectedLength k hp0 hp1,
    fun m hm p hp0 hp1 hup hlo c' hc' hs ↦
      golombEncode_geometric_optimalUniquelyDecodable m hm hp0 hp1 hup hlo c' hc' hs,
    fun m hm p hp0 hp1 hup hlo c' hc' hs ↦
      golombEncode_geometric_optimalPrefixCode m hm hp0 hp1 hup hlo c' hc' hs, ?_⟩
  have hclog3 : Nat.clog 2 3 = 2 := by decide
  have hlog2 : Nat.log 2 2 = 1 := by decide
  have hw1 : ∑' n : ℕ, (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ n * ((golombEncode 1 n).length : ℝ) =
      2 := by
    rw [golombEncode_geometric_expectedLength 1 le_rfl (by norm_num) (by norm_num)]; norm_num
  have hw2 : ∑' n : ℕ, (1 - (3 / 4 : ℝ)) * (3 / 4 : ℝ) ^ n * ((golombEncode 2 n).length : ℝ) =
      23 / 7 := by
    rw [golombEncode_geometric_expectedLength 2 (by omega) (by norm_num) (by norm_num), hlog2]
    norm_num
  refine ⟨by simp [golombEncode_def, golombTruncBin_length, hclog3],
    by simp [golombEncode_def, golombTruncBin_length, hclog3],
    golombDecode_append (by omega) 7 [true, false],
    ⟨hw1, fun c' hc' hs ↦ hw1.symm.trans_le (golombEncode_geometric_optimalUniquelyDecodable
      1 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c' hc' hs)⟩,
    ⟨hw2, fun c' hc' hs ↦ hw2.symm.trans_le (golombEncode_geometric_optimalUniquelyDecodable
      2 (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num) c' hc' hs)⟩⟩

end GolombGeometricOptimality

end PaperLib.InformationTheory.SourceCoding

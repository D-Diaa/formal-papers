/-
Copyright (c) 2026 Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finset.Card
public import PaperLib.InformationTheory.Cryptography.ObliviousRAM.PathORAM.Core

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Path ORAM (Stefanov et al., CCS '13 / JACM '18)

Rooted-subtree enumeration (`card_rootSubtree_le_four_pow`), coupon-collector moment-generating
function bound (`infORAM_subtree_mgf_le`), exponential stash-overflow tail bound
(`pathORAM_stash_overflow_bound`: `Pr[stash.length > R] ≤ 5 * (2 / 3 : ℝ) ^ R` for `N ≤ 2 ^ L`
and `Z ≥ 6`), and concrete `L = 2, Z = 6, N = 4` non-vacuity witness (`pathORAM_witness_L2_Z6_N4`).
The tree model, protocol, invariant preservation, correctness, obliviousness, and deterministic
post-processing coupling live in `PathORAM.Core` and are re-exported here via `public import`.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousRAM

open scoped BigOperators ENNReal
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply tsum_map_mul tsum_bind_mul
  mul_toOuterMeasure_le_tsum toOuterMeasure_toReal_biUnion_finset_le toOuterMeasure_ne_top)

/-! ### Section 4: Counting Rooted Subtrees & Coupon-Collector MGF Bound -/

private lemma eq_child_of_pos {L : ℕ} {u : PathNode L} (hu : 0 < u.1.val)
    (hpL : (parentNode u).1.val < L := by rw [parentNode_fst_val]; omega) :
    u = leftChild (parentNode u) hpL ∨ u = rightChild (parentNode u) hpL := by
  have hfstL : (leftChild (parentNode u) hpL).1 = u.1 :=
    Fin.ext (by dsimp [leftChild]; rw [parentNode_fst_val]; omega)
  rcases Nat.even_or_odd u.2.val with ⟨_, _⟩ | ⟨_, _⟩
  · left; exact Sigma.ext hfstL.symm ((Fin.heq_ext_iff (congrArg (fun x : Fin (L + 1) =>
      2 ^ x.val) hfstL.symm)).mpr (by dsimp [leftChild]; rw [parentNode_snd_val]; omega))
  · right; exact Sigma.ext hfstL.symm ((Fin.heq_ext_iff (congrArg (fun x : Fin (L + 1) =>
      2 ^ x.val) hfstL.symm)).mpr (by dsimp [rightChild]; rw [parentNode_snd_val]; omega))
private lemma subNodes_split {L : ℕ} {S : Finset (PathNode L)} {v : PathNode L} (hv : v ∈ S)
    (h : v.1.val < L) :
    S.filter (isAncestor v · = true) = insert v (S.filter (isAncestor (leftChild v h) · = true) ∪
        S.filter (isAncestor (rightChild v h) · = true)) ∧
      v ∉ S.filter (isAncestor (leftChild v h) · = true) ∪
        S.filter (isAncestor (rightChild v h) · = true) ∧
      Disjoint (S.filter (isAncestor (leftChild v h) · = true))
        (S.filter (isAncestor (rightChild v h) · = true)) := by
  have hne : ∀ c : PathNode L, c.1.val = v.1.val + 1 → isAncestor c v = false := fun c hc =>
    Bool.eq_false_iff.mpr fun ha => by rw [isAncestor, decide_eq_true_eq] at ha; omega
  refine ⟨Finset.ext fun x => ?_, ?_, Finset.disjoint_left.mpr fun x hxl hxr => by
      simp only [Finset.mem_filter] at hxl hxr
      exact isAncestor_leftChild_disjoint_rightChild v h x ⟨hxl.2, hxr.2⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun ⟨hxS, hvx⟩ => (isAncestor_iff_cases.mp hvx).elim (fun e => Or.inl e.symm)
      (fun ⟨_, d⟩ => d.elim (fun l => Or.inr (Or.inl ⟨hxS, l⟩))
        (fun r => Or.inr (Or.inr ⟨hxS, r⟩))), by
      rintro (rfl | ⟨hxS, l⟩ | ⟨hxS, r⟩); · exact ⟨hv, isAncestor_refl _⟩
      · exact ⟨hxS, isAncestor_trans (isAncestor_leftChild v h) l⟩
      · exact ⟨hxS, isAncestor_trans (isAncestor_rightChild v h) r⟩⟩
  · simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and]
    exact ⟨fun _ ha => absurd ha (by simp [hne (leftChild v h) rfl]),
      fun _ ha => absurd ha (by simp [hne (rightChild v h) rfl])⟩
private def subtreeDFS {L : ℕ} (S : Finset (PathNode L)) (v : PathNode L) : List Bool :=
  if _ : v ∈ S then
    if h : v.1.val < L then
      true :: (subtreeDFS S (leftChild v h) ++ subtreeDFS S (rightChild v h))
    else [true, false, false]
  else [false]
termination_by L - v.1.val
decreasing_by all_goals simp only [leftChild, rightChild]; omega
private lemma subtreeDFS_pos_lt {L : ℕ} {S : Finset (PathNode L)} {v : PathNode L}
    (hv : v ∈ S) (h : v.1.val < L) :
    subtreeDFS S v = true :: (subtreeDFS S (leftChild v h) ++ subtreeDFS S (rightChild v h)) := by
  conv_lhs => rw [subtreeDFS]; simp [hv, h]
private lemma subtreeDFS_pos_ge {L : ℕ} {S : Finset (PathNode L)} {v : PathNode L}
    (hv : v ∈ S) (h : ¬ v.1.val < L) : subtreeDFS S v = [true, false, false] := by
  conv_lhs => rw [subtreeDFS]; simp [hv, h]
private lemma subtreeDFS_neg {L : ℕ} {S : Finset (PathNode L)} {v : PathNode L} (hv : v ∉ S) :
    subtreeDFS S v = [false] := by conv_lhs => rw [subtreeDFS]; simp [hv]
private lemma subNodes_leaf {L : ℕ} {S : Finset (PathNode L)} {v : PathNode L} (hv : v ∈ S)
    (hnot : ¬ v.1.val < L) : S.filter (isAncestor v · = true) = {v} := Finset.ext fun x => by
  simp only [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨_, hvx⟩ => ?_, by rintro rfl; exact ⟨hv, isAncestor_refl _⟩⟩
  have hvx' := hvx; rw [isAncestor, decide_eq_true_eq] at hvx'
  exact (isAncestor_eq_of_fst_eq hvx (by have := Nat.lt_succ_iff.mp x.1.isLt; omega)).symm
private lemma subNodes_empty {L : ℕ} {S : Finset (PathNode L)}
    (hcl : ∀ {a b}, isAncestor a b = true → b ∈ S → a ∈ S) {v : PathNode L} (hv : v ∉ S) :
    S.filter (isAncestor v · = true) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
  simp only [Finset.mem_filter] at hx; exact hv (hcl hx.2 hx.1)
private lemma subtreeDFS_length {L : ℕ} {S : Finset (PathNode L)}
    (hcl : ∀ {a b}, isAncestor a b = true → b ∈ S → a ∈ S) (v : PathNode L) :
    (subtreeDFS S v).length = 2 * (S.filter (isAncestor v · = true)).card + 1 := by
  by_cases hv : v ∈ S
  · by_cases h : v.1.val < L
    · obtain ⟨hs, hnotin, hdisj⟩ := subNodes_split hv h
      have ihL := subtreeDFS_length hcl (leftChild v h)
      have ihR := subtreeDFS_length hcl (rightChild v h)
      rw [subtreeDFS_pos_lt hv h, hs, Finset.card_insert_of_notMem hnotin,
        Finset.card_union_of_disjoint hdisj]
      simp only [List.length_cons, List.length_append, ihL, ihR]; omega
    · rw [subtreeDFS_pos_ge hv h, subNodes_leaf hv h]; simp
  · rw [subtreeDFS_neg hv, subNodes_empty hcl hv]; simp
termination_by L - v.1.val
decreasing_by all_goals simp only [leftChild, rightChild]; omega
private lemma subtreeDFS_prefix {L : ℕ} {S₁ S₂ : Finset (PathNode L)}
    (hc₁ : ∀ {a b}, isAncestor a b = true → b ∈ S₁ → a ∈ S₁)
    (hc₂ : ∀ {a b}, isAncestor a b = true → b ∈ S₂ → a ∈ S₂)
    (v : PathNode L) {r₁ r₂ : List Bool}
    (heq : subtreeDFS S₁ v ++ r₁ = subtreeDFS S₂ v ++ r₂) :
    S₁.filter (isAncestor v · = true) = S₂.filter (isAncestor v · = true) ∧ r₁ = r₂ := by
  by_cases hv₁ : v ∈ S₁ <;> by_cases hv₂ : v ∈ S₂
  · by_cases hL : v.1.val < L
    · rw [subtreeDFS_pos_lt hv₁ hL, subtreeDFS_pos_lt hv₂ hL] at heq
      simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and] at heq
      obtain ⟨hL', hrL⟩ := subtreeDFS_prefix hc₁ hc₂ (leftChild v hL) heq
      obtain ⟨hR', hrR⟩ := subtreeDFS_prefix hc₁ hc₂ (rightChild v hL) hrL
      exact ⟨by rw [(subNodes_split hv₁ hL).1, (subNodes_split hv₂ hL).1, hL', hR'], hrR⟩
    · rw [subtreeDFS_pos_ge hv₁ hL, subtreeDFS_pos_ge hv₂ hL] at heq
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
      exact ⟨by rw [subNodes_leaf hv₁ hL, subNodes_leaf hv₂ hL], heq⟩
  · rw [subtreeDFS_neg hv₂] at heq; by_cases hL : v.1.val < L <;>
      [rw [subtreeDFS_pos_lt hv₁ hL] at heq; rw [subtreeDFS_pos_ge hv₁ hL] at heq] <;> cases heq
  · rw [subtreeDFS_neg hv₁] at heq; by_cases hL : v.1.val < L <;>
      [rw [subtreeDFS_pos_lt hv₂ hL] at heq; rw [subtreeDFS_pos_ge hv₂ hL] at heq] <;> cases heq
  · rw [subtreeDFS_neg hv₁, subtreeDFS_neg hv₂] at heq
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
    exact ⟨by rw [subNodes_empty hc₁ hv₁, subNodes_empty hc₂ hv₂], heq⟩
termination_by L - v.1.val
decreasing_by all_goals simp only [leftChild, rightChild]; omega

/-- At most `4 ^ k` rooted subtrees of depth `L` have size `k`. -/
theorem card_rootSubtree_le_four_pow (L k : ℕ) :
    (Finset.univ.filter fun T : RootSubtree L => T.card = k).card ≤ 4 ^ k := by
  have hsub : ∀ T : RootSubtree L, T.nodes.filter (isAncestor (rootNode L) · = true) = T.nodes :=
    fun T => Finset.ext fun x => by simp [isAncestor_rootNode]
  have hlen : ∀ T : RootSubtree L, (subtreeDFS T.nodes (rootNode L)).length = 2 * T.card + 1 :=
    fun T => by rw [subtreeDFS_length (fun h => T.mem_of_isAncestor h), hsub, RootSubtree.card]
  let enc : {T : RootSubtree L // T.card = k} → Fin (2 * k) → Bool := fun s i =>
    (subtreeDFS s.1.nodes (rootNode L)).get ⟨i.val + 1, by rw [hlen, s.2]; omega⟩
  have henc : Function.Injective enc := by
    intro ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ hEq
    have hhead : ∀ T : RootSubtree L,
        (subtreeDFS T.nodes (rootNode L)).get ⟨0, by rw [hlen]; omega⟩ = true := fun T => by
      by_cases hL : (rootNode L).1.val < L <;>
        [simp [subtreeDFS_pos_lt T.root_mem hL]; simp [subtreeDFS_pos_ge T.root_mem hL]]
    have hL₁ : (subtreeDFS T₁.nodes (rootNode L)).length = 2 * k + 1 := by rw [hlen, hT₁]
    have hL₂ : (subtreeDFS T₂.nodes (rootNode L)).length = 2 * k + 1 := by rw [hlen, hT₂]
    have hlist : subtreeDFS T₁.nodes (rootNode L) = subtreeDFS T₂.nodes (rootNode L) :=
      List.ext_get (hL₁.trans hL₂.symm) fun i _ _ => by
        rcases Nat.eq_zero_or_pos i with rfl | hip; · exact (hhead T₁).trans (hhead T₂).symm
        convert congrFun hEq ⟨i - 1, by omega⟩ using 2 <;>
          exact Fin.ext (Nat.sub_add_cancel hip).symm
    have hp := (subtreeDFS_prefix (fun h => T₁.mem_of_isAncestor h)
      (fun h => T₂.mem_of_isAncestor h) (rootNode L) (r₁ := []) (r₂ := []) (by simpa using hlist)).1
    rw [hsub, hsub] at hp; exact Subtype.ext (by cases T₁; cases T₂; simp_all)
  calc (Finset.univ.filter fun T : RootSubtree L => T.card = k).card
      = Fintype.card {T : RootSubtree L // T.card = k} := (Fintype.card_subtype _).symm
    _ ≤ Fintype.card (Fin (2 * k) → Bool) := Fintype.card_le_of_injective enc henc
    _ = 4 ^ k := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul]; norm_num

/-- Total number of blocks stored inside the nodes of rooted subtree `T`. -/
@[expose] def subtreeLoad {L N : ℕ} {Val : Type*} (T : RootSubtree L)
    (st : PathORAMState L N Val) : ℕ := ∑ v ∈ T.nodes, (st.tree v).length
private def subtreeLeaves {L : ℕ} (T : RootSubtree L) : Finset (Fin (2 ^ L)) :=
  Finset.univ.filter fun y => leafNode L y ∈ T.nodes
private def outerBoundary {L : ℕ} (T : RootSubtree L) : Finset (PathNode L) :=
  Finset.univ.filter fun w => w ∉ T.nodes ∧ 0 < w.1.val ∧ parentNode w ∈ T.nodes
private lemma outerBoundary_card_le {L : ℕ} (T : RootSubtree L) :
    (subtreeLeaves T).card + (outerBoundary T).card ≤ T.card + 1 := by
  let C := T.nodes.erase (rootNode L) ∪ outerBoundary T
  let I := T.nodes.filter (·.1.val < L)
  have hdisjC : Disjoint (T.nodes.erase (rootNode L)) (outerBoundary T) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      simp only [outerBoundary, Finset.mem_filter, Finset.mem_erase] at h1 h2; exact h2.2.1 h1.2
  have hCsub : C ⊆ I.biUnion fun v =>
      if h : v.1.val < L then {leftChild v h, rightChild v h} else ∅ := fun u hu => by
    have hu_prop : 0 < u.1.val ∧ parentNode u ∈ T.nodes := by
      rcases Finset.mem_union.mp hu with h1 | h2
      · obtain ⟨hne, huT⟩ := Finset.mem_erase.mp h1
        refine ⟨by_contra fun h0 => ?_, T.closed_parent u huT⟩
        rcases u with ⟨⟨ℓ, hℓ⟩, ⟨j, hj⟩⟩; dsimp only at h0
        have hℓ0 : ℓ = 0 := by omega
        subst hℓ0; have hj0 : j = 0 := by have : j < 2 ^ 0 := hj; omega
        exact hne (Sigma.ext rfl (heq_of_eq (Fin.ext hj0)))
      · simp only [outerBoundary, Finset.mem_filter] at h2; exact ⟨h2.2.2.1, h2.2.2.2⟩
    have hpL : (parentNode u).1.val < L := by
      rw [parentNode_fst_val]; have := Nat.lt_succ_iff.mp u.1.isLt; omega
    refine Finset.mem_biUnion.mpr ⟨parentNode u, Finset.mem_filter.mpr ⟨hu_prop.2, hpL⟩, ?_⟩
    simpa [hpL] using eq_child_of_pos hu_prop.1 hpL
  have hC_le : C.card ≤ 2 * I.card := by
    have h1 := ((Finset.card_le_card hCsub).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun v _ => by
        split_ifs; · exact Finset.card_le_two
        · simp)
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h1
  have hdisjIT : Disjoint I ((subtreeLeaves T).image (leafNode L)) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 => by
      simp only [I, Finset.mem_filter, Finset.mem_image] at hv1 hv2
      obtain ⟨_, _, rfl⟩ := hv2; simp [leafNode] at hv1
  have hsubT : I ∪ (subtreeLeaves T).image (leafNode L) ⊆ T.nodes :=
    Finset.union_subset (Finset.filter_subset _ _) fun _ hv => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hy).2
  have hI_le : I.card + (subtreeLeaves T).card ≤ T.card := by
    have := Finset.card_le_card hsubT
    rwa [Finset.card_union_of_disjoint hdisjIT, Finset.card_image_of_injective _ fun _ _ h => by
      simpa [leafNode] using h] at this
  have hC_eq : C.card = T.card - 1 + (outerBoundary T).card := by
    rw [Finset.card_union_of_disjoint hdisjC, Finset.card_erase_of_mem T.root_mem, RootSubtree.card]
  have hpos : 1 ≤ T.card := Finset.card_pos.mpr T.nonempty; omega
private lemma exists_outerBoundary_of_notMem {L : ℕ} (T : RootSubtree L) {y : Fin (2 ^ L)}
    (hy : y ∉ subtreeLeaves T) : ∃ w ∈ outerBoundary T, onPath y w = true := by
  have hEq : pNode y ⟨L, Nat.lt_succ_self L⟩ = leafNode L y :=
    Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [leafNode, leafAncestor])))
  have hnotL : pNode y ⟨L, Nat.lt_succ_self L⟩ ∉ T.nodes := fun hm =>
    hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq ▸ hm⟩)
  suffices h : ∀ (d : ℕ) (ℓ : Fin (L + 1)), ℓ.val = d → pNode y ℓ ∉ T.nodes →
      ∃ w ∈ outerBoundary T, onPath y w = true from h L ⟨L, Nat.lt_succ_self L⟩ rfl hnotL
  intro d; induction d with
  | zero =>
    intro ⟨ℓv, hℓ⟩ h0 hm; exfalso; apply hm; dsimp only at h0; subst h0
    have hj : (leafAncestor L y ⟨0, hℓ⟩).val = 0 :=
      Nat.lt_one_iff.mp (by simpa using (leafAncestor L y ⟨0, hℓ⟩).isLt)
    exact (Sigma.ext rfl (heq_of_eq (Fin.ext hj)) : pNode y ⟨0, hℓ⟩ = rootNode L) ▸ T.root_mem
  | succ d ih =>
    intro ℓ hℓ hm; let p := pNode y ⟨ℓ.val - 1, by omega⟩
    have hpar : parentNode (pNode y ℓ) = p := by
      refine Sigma.ext (Fin.ext (by rw [parentNode_fst_val]))
        ((Fin.heq_ext_iff (by rw [parentNode_fst_val])).mpr ?_)
      simp only [parentNode_snd_val, leafAncestor, Nat.div_div_eq_div_mul, ← pow_succ]
      congr 2; dsimp only; have := Nat.lt_succ_iff.mp ℓ.isLt; omega
    by_cases hpT : p ∈ T.nodes
    · exact ⟨pNode y ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, by simp [hℓ], by rwa [hpar]⟩,
        by simp [onPath]⟩
    · exact ih ⟨ℓ.val - 1, by omega⟩ (by dsimp only; omega) hpT
private lemma outerBoundary_antichain {L : ℕ} {T : RootSubtree L} {y : Fin (2 ^ L)}
    {w₁ w₂ : PathNode L} (h1 : w₁ ∈ outerBoundary T) (h2 : w₂ ∈ outerBoundary T)
    (hy1 : onPath y w₁ = true) (hy2 : onPath y w₂ = true) : w₁ = w₂ := by
  simp only [outerBoundary, Finset.mem_filter] at h1 h2
  rcases lt_trichotomy w₁.1.val w₂.1.val with hlt | heq | hgt
  · exact absurd (T.mem_of_isAncestor (isAncestor_of_onPath_of_le hy1
      (onPath_of_isAncestor (isAncestor_parent w₂) hy2)
      (by rw [parentNode_fst_val]; omega)) h2.2.2.2) h1.2.1
  · exact isAncestor_eq_of_fst_eq (isAncestor_of_onPath_of_le hy1 hy2 (le_of_eq heq)) heq
  · exact absurd (T.mem_of_isAncestor (isAncestor_of_onPath_of_le hy2
      (onPath_of_isAncestor (isAncestor_parent w₁) hy1)
      (by rw [parentNode_fst_val]; omega)) h1.2.2.2) h2.2.1
private lemma card_leaves_onPath {L : ℕ} (w : PathNode L) :
    (Finset.univ.filter fun y : Fin (2 ^ L) => onPath y w = true).card = 2 ^ (L - w.1.val) := by
  have hpow : 2 ^ w.1.val * 2 ^ (L - w.1.val) = 2 ^ L := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp w.1.isLt)]
  rw [← Fintype.card_fin (2 ^ (L - w.1.val)), ← Finset.card_univ]
  symm; refine Finset.card_bij (fun (r : Fin (2 ^ (L - w.1.val))) _ =>
      ⟨w.2.val * 2 ^ (L - w.1.val) + r.val, by
        have h1 : (w.2.val + 1) * 2 ^ (L - w.1.val) ≤ 2 ^ L :=
          hpow ▸ Nat.mul_le_mul_right _ w.2.isLt
        nlinarith [r.isLt]⟩) ?_ ?_ ?_
  · intro r _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, onPath, leafAncestor,
      decide_eq_true_eq, Fin.ext_iff]
    rw [Nat.mul_comm w.2.val, Nat.mul_add_div (pow_pos (by decide) _),
      Nat.div_eq_of_lt r.isLt, add_zero]
  · intro r₁ _ r₂ _ h; exact Fin.ext (by simp only [Fin.mk.injEq] at h; omega)
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and, onPath, leafAncestor,
      decide_eq_true_eq, Fin.ext_iff] at hy
    refine ⟨⟨y.val % 2 ^ (L - w.1.val), Nat.mod_lt _ (pow_pos (by decide) _)⟩, Finset.mem_univ _,
      Fin.ext ?_⟩
    have hdm := Nat.div_add_mod y.val (2 ^ (L - w.1.val))
    dsimp only; rw [← hy, mul_comm] at hdm; exact hdm
private lemma infORAM_step_ancestor {L N : ℕ} {Val : Type*} [Inhabited Val] {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : ORAMInvariant none mem st) (hst : st.stash = [])
    (addr : Fin N) (op : Option Val) (newLeaf : Fin (2 ^ L)) {a : Fin N} {u₀ u' : PathNode L}
    (hb0 : inBucket st a u₀)
    (hb' : inBucket (oramStep none st addr op newLeaf).2 a u') :
    let st' := (oramStep none st addr op newLeaf).2
    (addr ≠ a → st'.posMap a = st.posMap a ∧ isAncestor u₀ u' = true ∧
      ∀ w, onPath (st.posMap addr) w = true → onPath (st.posMap a) w = true →
        isAncestor w u' = true) ∧
    (addr = a → st'.posMap a = newLeaf ∧
      ∀ w, onPath (st.posMap addr) w = true → onPath newLeaf w = true →
        isAncestor w u' = true) := by
  have hiS := oramStep_invariant_preserved hinv addr op newLeaf
  set oldLeaf := st.posMap addr; set pm' := Function.update st.posMap addr newLeaf
  set st' := (oramStep none st addr op newLeaf).2
  have hon' : onPath (pm' a) u' = true := by
    obtain ⟨p', hp', hpa⟩ := hb'; simpa [st', oramStep, pm', hpa] using (hiS.2.1.2.2.2 u' p' hp').1
  have hdeep : ∀ w, onPath oldLeaf w = true → onPath (pm' a) w = true →
      onPath oldLeaf u' = true → isAncestor w u' = true := fun w hw1 hw2 hu' => by
    obtain ⟨p', hp', rfl⟩ := hb'
    dsimp only [st', oramStep] at hp'; rw [eq_leafAncestor_of_onPath hu'] at hp'
    have hle := (evictPath_spec (Val := Val) none oldLeaf pm' _ _
        fun _ => by simp [onPath, oldLeaf]).deep
      rfl p' u'.1 (List.mem_finRange _) hp' w.1 (List.mem_finRange _)
      (by rwa [← eq_leafAncestor_of_onPath hw1])
    exact isAncestor_of_onPath_of_le hw2 hon' hle
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hpm : pm' a = st.posMap a := Function.update_of_ne (Ne.symm hne) _ _
    have hpm' : st'.posMap a = st.posMap a := hpm
    have hu0' : isAncestor u₀ u' = true := by
      by_cases hu' : onPath oldLeaf u' = true
      · obtain ⟨p', hp', rfl⟩ := hb'
        rcases oramStep_src none st addr op newLeaf (Or.inr ⟨u', hu', hp'⟩) with
          ⟨_, hs, _⟩ | ⟨u1, hu1, hb1⟩
        · rw [hst] at hs; cases hs
        · rw [oramInv_bucket_eq hinv hb1 hb0] at hu1
          refine hdeep u₀ hu1 (by
            rw [hpm]; obtain ⟨p0, hp0, hpa0⟩ := hb0
            simpa [hpa0] using (hinv.2.2.2 _ _ hp0).1) hu'
      · have hout := oramStep_out none st addr op newLeaf (Bool.eq_false_iff.mpr hu')
        obtain ⟨p', hp', hpa⟩ := hb'; rw [hout] at hp'
        rw [oramInv_bucket_eq hinv ⟨p', hp', hpa⟩ hb0]; exact isAncestor_refl _
    refine ⟨hpm', hu0', fun w hw1 hw2 => ?_⟩
    by_cases hu' : onPath oldLeaf u' = true
    · exact hdeep w hw1 (by rwa [hpm]) hu'
    · have hout := oramStep_out none st addr op newLeaf (Bool.eq_false_iff.mpr hu')
      obtain ⟨p', hp', hpa⟩ := hb'; rw [hout] at hp'
      rw [oramInv_bucket_eq hinv ⟨p', hp', hpa⟩ hb0] at hu' ⊢
      have hu0_on : onPath (st.posMap a) u₀ = true := by
        obtain ⟨p0, hp0, rfl⟩ := hb0; exact (hinv.2.2.2 _ _ hp0).1
      refine isAncestor_of_onPath_of_le hw2 hu0_on ?_; by_contra hgt
      exact hu' (onPath_of_isAncestor (isAncestor_of_onPath_of_le hu0_on hw2 (by omega)) hw1)
  · subst heq; refine ⟨Function.update_self _ _ _, fun w hw1 hw2 => ?_⟩
    have hu' : onPath oldLeaf u' = true := by
      by_contra hnf; have hnf' := Bool.eq_false_iff.mpr hnf
      obtain ⟨p', hp', hpa⟩ := hb'; rw [oramStep_out none st addr op newLeaf hnf'] at hp'
      have h0 : onPath oldLeaf u' = true := by simpa [hpa, oldLeaf] using (hinv.2.2.2 _ _ hp').1
      exact hnf h0
    exact hdeep w hw1 (by simpa [pm'] using hw2) hu'
private def lastAccess? {N : ℕ} : ∀ {q : ℕ}, (Fin q → Fin N) → Fin N → Option (Fin q)
  | 0, _, _ => none
  | _ + 1, addrs, a => match lastAccess? (fun i => addrs i.succ) a with
    | some j => some j.succ | none => if addrs 0 = a then some 0 else none
private lemma lastAccess?_none_ne {N : ℕ} : ∀ {q : ℕ} {addrs : Fin q → Fin N} {a : Fin N},
    lastAccess? addrs a = none → ∀ j : Fin q, addrs j ≠ a
  | 0, _, _, _, j => Fin.elim0 j
  | _ + 1, addrs, a, hn, j => by
    dsimp only [lastAccess?] at hn
    cases h : lastAccess? (fun i => addrs i.succ) a with
    | some _ => simp [h] at hn
    | none =>
      by_cases h0 : addrs 0 = a
      · simp [h, h0] at hn
      · exact Fin.cases h0 (fun j' => lastAccess?_none_ne h j') j
private lemma lastAccess?_inj {N : ℕ} : ∀ {q : ℕ} {addrs : Fin q → Fin N} {a : Fin N} {i : Fin q},
    lastAccess? addrs a = some i → addrs i = a
  | 0, _, _, _, h => by simp [lastAccess?] at h
  | _ + 1, addrs, a, i, h => by
    dsimp only [lastAccess?] at h
    cases h' : lastAccess? (fun j => addrs j.succ) a with
    | some j =>
      simp only [h', Option.some.injEq] at h; subst h
      exact lastAccess?_inj (addrs := fun j => addrs j.succ) h'
    | none =>
      by_cases h0 : addrs 0 = a
      · simp only [h', h0, ↓reduceIte, Option.some.injEq] at h; subst h; exact h0
      · simp [h', h0] at h
private lemma infORAM_run_none_prop {L N q : ℕ} {Val : Type*} [Inhabited Val] :
    ∀ (mem₀ : Fin N → Val) (st₀ : PathORAMState L N Val), ORAMInvariant none mem₀ st₀ →
      st₀.stash = [] → ∀ (ops : Fin q → Fin N × Option Val) (fresh : Fin q → Fin (2 ^ L))
      {a : Fin N}, lastAccess? (fun i => (ops i).1) a = none →
      let res := oramRun none st₀ ops fresh
      res.2.2.posMap a = st₀.posMap a ∧
      (∀ u₀ u, inBucket st₀ a u₀ → inBucket res.2.2 a u → isAncestor u₀ u = true) ∧
      (∀ k w u, onPath (res.1 k) w = true → onPath (res.2.2.posMap a) w = true →
        inBucket res.2.2 a u → isAncestor w u = true) := by
  induction q with
  | zero =>
    intro mem₀ st₀ hinv₀ _ ops fresh a _
    exact ⟨rfl, fun u₀ u h0 hu => by rw [oramInv_bucket_eq hinv₀ h0 hu]; exact isAncestor_refl _,
      fun k => Fin.elim0 k⟩
  | succ q ih =>
    intro mem₀ st₀ hinv₀ hst₀ ops fresh a hn
    have hna : (ops 0).1 ≠ a ∧ lastAccess? (fun i => (ops i.succ).1) a = none :=
      ⟨lastAccess?_none_ne hn 0, by
        dsimp only [lastAccess?] at hn
        cases h : lastAccess? (fun i => (ops i.succ).1) a with
        | some _ => simp [h] at hn
        | none => rfl⟩
    set st₁ := (oramStep none st₀ (ops 0).1 (ops 0).2 (fresh 0)).2
    have hs₀ := oramStep_invariant_preserved hinv₀ (ops 0).1 (ops 0).2 (fresh 0)
    have hst₁ : st₁.stash = [] := hs₀.2.2 rfl
    have ih' := ih _ st₁ hs₀.2.1 hst₁ (fun i => ops i.succ) (fun i => fresh i.succ) hna.2
    obtain ⟨_, hp, _⟩ | ⟨u₁, hbu₁⟩ := oramInv_exists_loc hs₀.2.1 a
    · rw [hst₁] at hp; cases hp
    refine ⟨ih'.1.trans (Function.update_of_ne hna.1.symm _ _), fun u₀ u hbu₀ hbu => ?_,
      fun k w u hwk hwa hbu => ?_⟩
    · have hs := (infORAM_step_ancestor hinv₀ hst₀ (ops 0).1 (ops 0).2 (fresh 0) hbu₀ hbu₁).1 hna.1
      exact isAncestor_trans hs.2.1 (ih'.2.1 u₁ u hbu₁ hbu)
    · refine Fin.cases (fun h0 => ?_) (fun k' hk => ih'.2.2 k' w u hk hwa hbu) k hwk
      obtain ⟨_, hp, _⟩ | ⟨u₀, hbu₀⟩ := oramInv_exists_loc hinv₀ a
      · rw [hst₀] at hp; cases hp
      have hs := (infORAM_step_ancestor hinv₀ hst₀ (ops 0).1 (ops 0).2 (fresh 0) hbu₀ hbu₁).1 hna.1
      have hwa0 : onPath (st₀.posMap a) w = true := by
        have hpm : (oramRun none st₀ ops fresh).2.2.posMap a = st₀.posMap a := by
          dsimp only [oramRun]; rw [ih'.1]; dsimp only [st₁, oramStep]
          exact Function.update_of_ne hna.1.symm _ _
        rwa [hpm] at hwa
      exact isAncestor_trans (hs.2.2 w h0 hwa0) (ih'.2.1 u₁ u hbu₁ hbu)
private lemma infORAM_run_some_prop {L N q : ℕ} {Val : Type*} [Inhabited Val] :
    ∀ (mem₀ : Fin N → Val) (st₀ : PathORAMState L N Val), ORAMInvariant none mem₀ st₀ →
      st₀.stash = [] → ∀ (ops : Fin q → Fin N × Option Val) (fresh : Fin q → Fin (2 ^ L))
      {a : Fin N} {i₀ : Fin q}, lastAccess? (fun i => (ops i).1) a = some i₀ →
      let res := oramRun none st₀ ops fresh
      ∀ j, i₀ ≤ j → ∀ w u, inBucket res.2.2 a u → onPath (res.1 j) w = true →
        onPath (res.2.2.posMap a) w = true → isAncestor w u = true := by
  induction q with
  | zero => intro _ _ _ _ _ _ _ i₀; exact Fin.elim0 i₀
  | succ q ih =>
    intro mem₀ st₀ hinv₀ hst₀ ops fresh a i₀ hi₀
    set st₁ := (oramStep none st₀ (ops 0).1 (ops 0).2 (fresh 0)).2
    have hs₀ := oramStep_invariant_preserved hinv₀ (ops 0).1 (ops 0).2 (fresh 0)
    have hst₁ : st₁.stash = [] := hs₀.2.2 rfl
    dsimp only [lastAccess?] at hi₀
    cases h' : lastAccess? (fun i => (ops i.succ).1) a with
    | some j₀ =>
      simp only [h', Option.some.injEq] at hi₀; subst hi₀
      have ih' := ih _ st₁ hs₀.2.1 hst₁ (fun i => ops i.succ) (fun i => fresh i.succ) h'
      dsimp only; intro j hj
      exact Fin.cases (fun h => False.elim ((Fin.lt_def.mpr (Fin.succ_pos j₀)).not_ge h))
        (fun k hk w u hbu hwj hwa => ih' k (Fin.succ_le_succ_iff.mp hk) w u hbu hwj hwa) j hj
    | none =>
      by_cases h0 : (ops 0).1 = a
      · simp only [h', h0, ↓reduceIte, Option.some.injEq] at hi₀; subst hi₀
        have hn := infORAM_run_none_prop _ st₁ hs₀.2.1 hst₁ (fun i => ops i.succ)
          (fun i => fresh i.succ) h'
        dsimp only; intro j _ w u hbu hwj hwa
        refine Fin.cases (fun hw0 => ?_) (fun k hwk => hn.2.2 k w u hwk hwa hbu) j hwj
        obtain ⟨_, hp, _⟩ | ⟨u₀, hbu₀⟩ := oramInv_exists_loc hinv₀ a
        · rw [hst₀] at hp; cases hp
        obtain ⟨_, hp, _⟩ | ⟨u₁, hbu₁⟩ := oramInv_exists_loc hs₀.2.1 a
        · rw [hst₁] at hp; cases hp
        have hs := (infORAM_step_ancestor hinv₀ hst₀ (ops 0).1 (ops 0).2 (fresh 0) hbu₀ hbu₁).2 h0
        have hpm : (oramRun none st₀ ops fresh).2.2.posMap a = fresh 0 := by
          dsimp only [oramRun]; rw [hn.1]; dsimp only [st₁, oramStep]; rw [h0, Function.update_self]
        rw [hpm] at hwa
        exact isAncestor_trans (hs.2 w hw0 hwa) (hn.2.1 u₁ u hbu₁ hbu)
      · simp [h', h0] at hi₀
private def loadInd {L N q : ℕ} (T : RootSubtree L) (addrs : Fin q → Fin N)
    (ps : Fin q → Fin (2 ^ L)) (pm : Fin N → Fin (2 ^ L)) (a : Fin N) : ℕ :=
  if pm a ∈ subtreeLeaves T ∨ (∃ i₀, lastAccess? addrs a = some i₀ ∧ ∃ w ∈ outerBoundary T,
      onPath (pm a) w = true ∧ ∀ j, i₀ ≤ j → onPath (ps j) w = false) then 1 else 0
private lemma infRun_stash_nil {L N : ℕ} {Val : Type*} [Inhabited Val] :
    ∀ {q : ℕ} {mem₀ : Fin N → Val} {st₀ : PathORAMState L N Val}, ORAMInvariant none mem₀ st₀ →
      st₀.stash = [] → ∀ (ops : Fin q → Fin N × Option Val) (fresh : Fin q → Fin (2 ^ L)),
      (oramRun none st₀ ops fresh).2.2.stash = []
  | 0, _, _, _, hst, _, _ => hst
  | _ + 1, _, _, hinv, _, ops, fresh => (oramRun_correct hinv ops fresh).2.2 (Nat.succ_pos _) rfl
private lemma subtreeLoad_le_sum_loadInd {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (T : RootSubtree L) (mem₀ : Fin N → Val) (pm₀ : Fin N → Fin (2 ^ L))
    (ops : Fin q → Fin N × Option Val) (fresh : Fin q → Fin (2 ^ L)) :
    let res := oramRun none (initInfState pm₀ mem₀) ops fresh
    subtreeLoad T res.2.2 ≤ ∑ a : Fin N, loadInd T (fun i => (ops i).1) res.1 res.2.2.posMap a := by
  set st₀ := initInfState pm₀ mem₀
  set res := oramRun none st₀ ops fresh
  have hinv₀ : ORAMInvariant none mem₀ st₀ := initInfState_invariant pm₀ mem₀
  have hrun := oramRun_correct hinv₀ ops fresh
  have hst : res.2.2.stash = [] := infRun_stash_nil hinv₀ rfl ops fresh
  have hleaf₀ : ∀ a u, inBucket st₀ a u → u = leafNode L (st₀.posMap a) := fun a u hu => by
    have htr : (st₀.tree (leafNode L (st₀.posMap a))).countP (·.1 == a) = 1 := by
      simp only [st₀, initInfState, leafNode, ↓reduceDIte, Fin.eta]
      rw [countP_filterMap_leaf pm₀ mem₀ (pm₀ a) a (List.finRange N) (List.nodup_finRange N)]
      simp [List.mem_finRange]
    obtain ⟨p, hp, hpa⟩ := (countP_pos_iff_exists _ _).mp (by rw [htr]; omega : 0 < _)
    exact oramInv_bucket_eq hinv₀ hu ⟨p, hp, by simpa using hpa⟩
  dsimp only [subtreeLoad]; simp_rw [length_eq_sum_countP]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  obtain ⟨_, hp, _⟩ | ⟨u, hbu⟩ := oramInv_exists_loc hrun.2.1 a
  · rw [hst] at hp; cases hp
  by_cases huT : u ∈ T.nodes
  · have hle1 : (∑ v ∈ T.nodes, (res.2.2.tree v).countP (·.1 == a)) ≤ 1 := by
      have hu1 := Finset.sum_le_univ_sum_of_nonneg (f := fun v : PathNode L =>
        (res.2.2.tree v).countP (·.1 == a)) (fun _ => Nat.zero_le _) (s := T.nodes)
      have ha1 : (∑ v : PathNode L, (res.2.2.tree v).countP (·.1 == a)) ≤ 1 := by
        have h := hrun.2.1.2.1 a; dsimp only [res] at *; omega
      omega
    suffices h1 : loadInd T (fun i => (ops i).1) res.1 res.2.2.posMap a = 1 by omega
    dsimp only [loadInd]; refine ite_eq_left_iff.mpr fun hnot => False.elim ?_
    have hnl : res.2.2.posMap a ∉ subtreeLeaves T := fun hm => hnot (Or.inl hm)
    obtain ⟨w, hwO, hwy⟩ := exists_outerBoundary_of_notMem T hnl
    cases hl : lastAccess? (fun i => (ops i).1) a with
    | none =>
      have hn := infORAM_run_none_prop mem₀ st₀ hinv₀ rfl ops fresh hl
      obtain ⟨_, hp, _⟩ | ⟨u₀, hbu₀⟩ := oramInv_exists_loc hinv₀ a
      · have : st₀.stash = [] := rfl; rw [this] at hp; cases hp
      have heq := isAncestor_leaf_eq (by rw [hleaf₀ a u₀ hbu₀]; simp [leafNode])
        (hn.2.1 u₀ u hbu₀ hbu)
      rw [hleaf₀ a u₀ hbu₀, ← hn.1] at heq; subst heq
      exact hnl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huT⟩)
    | some i₀ =>
      have hne : ¬ ∀ j, i₀ ≤ j → onPath (res.1 j) w = false := fun hall =>
        hnot (Or.inr ⟨i₀, hl, w, hwO, hwy, hall⟩)
      push Not at hne; obtain ⟨j, hj, hwt⟩ := hne
      have hwT : w ∈ T.nodes := T.mem_of_isAncestor (infORAM_run_some_prop mem₀ st₀ hinv₀ rfl
        ops fresh hl j hj w u hbu (Bool.eq_true_of_not_eq_false hwt) hwy) huT
      simp only [outerBoundary, Finset.mem_filter] at hwO; exact hwO.2.1 hwT
  · have hz : (∑ v ∈ T.nodes, (res.2.2.tree v).countP (·.1 == a)) = 0 :=
      Finset.sum_eq_zero fun v hv => by
        by_contra hnz
        obtain ⟨p, hp, hpa⟩ := (countP_pos_iff_exists _ _).mp (Nat.pos_of_ne_zero hnz)
        exact huT (oramInv_bucket_eq hrun.2.1 hbu ⟨p, hp, by simpa using hpa⟩ ▸ hv)
    rw [hz]; exact Nat.zero_le _
private lemma F_le_one {L : ℕ} (S : Finset (PathNode L)) (p : PathNode L → ℝ)
    (hp : ∀ w, 0 ≤ p w) {α : ℝ} (hα : 0 ≤ α) :
    (1 - α) * (∑ w₀ ∈ S, p w₀ * ∏ w ∈ S.erase w₀, (1 + α * p w)) +
      (1 - ∑ w₀ ∈ S, p w₀) * ∏ w ∈ S, (1 + α * p w) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert z S hz ih =>
    set P := ∏ w ∈ S, (1 + α * p w)
    set A := ∑ w₀ ∈ S, p w₀ * ∏ w ∈ S.erase w₀, (1 + α * p w)
    set B := ∑ w₀ ∈ S, p w₀
    have hP1 : 1 ≤ P := by
      clear hz ih; dsimp only [P]; induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ihS =>
        rw [Finset.prod_insert ha]
        exact one_le_mul_of_one_le_of_one_le (by linarith [hp a, mul_nonneg hα (hp a)]) ihS
    have hA_ins : ∑ w₀ ∈ insert z S, p w₀ * ∏ w ∈ (insert z S).erase w₀, (1 + α * p w) =
        p z * P + (1 + α * p z) * A := by
      rw [Finset.sum_insert hz, Finset.erase_insert hz, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun w₀ hw₀ => ?_
      rw [Finset.erase_insert_of_ne (fun (h : z = w₀) => hz (h ▸ hw₀)),
        Finset.prod_insert fun hm => hz (Finset.mem_of_mem_erase hm)]; ring
    rw [Finset.prod_insert hz, hA_ins, Finset.sum_insert hz, show
      (1 - α) * (p z * P + (1 + α * p z) * A) + (1 - (p z + B)) * ((1 + α * p z) * P) =
      (1 + α * p z) * ((1 - α) * A + (1 - B) * P) - α * p z * (1 + p z) * P by ring]
    have h1 : 0 ≤ 1 + α * p z := by linarith [hp z, mul_nonneg hα (hp z)]
    have h2 : (1 + α * p z) * ((1 - α) * A + (1 - B) * P) ≤ 1 + α * p z := by nlinarith [ih]
    have h3 : α * p z ≤ α * p z * (1 + p z) * P := by
      have hmul : 1 ≤ (1 + p z) * P := by nlinarith [hp z]
      nlinarith [mul_nonneg hα (hp z)]
    linarith
private def suffixAvoidCount {L q : ℕ} (w : PathNode L) (ps : Fin q → Fin (2 ^ L)) : ℕ :=
  (Finset.univ.filter fun i : Fin q => ∀ j : Fin q, i ≤ j → onPath (ps j) w = false).card
private def snocEquiv (α : Type*) (q : ℕ) : (Fin (q + 1) → α) ≃ (Fin q → α) × α where
  toFun ps := (Fin.init ps, ps (Fin.last q)); invFun p := Fin.snoc (α := fun _ => α) p.1 p.2
  left_inv := Fin.snoc_init_self
  right_inv p := Prod.ext (funext fun i => by simp [Fin.init, Fin.snoc]) (by simp [Fin.snoc])
private lemma suffixAvoidCount_snoc {L q : ℕ} (w : PathNode L) (ps : Fin q → Fin (2 ^ L))
    (y : Fin (2 ^ L)) :
    suffixAvoidCount w (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps y) =
      if onPath y w then 0 else suffixAvoidCount w ps + 1 := by
  dsimp only [suffixAvoidCount]; by_cases hy : onPath y w = true
  · simp only [hy, ↓reduceIte]; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have := hi (Fin.last q) (Fin.le_last i); rw [Fin.snoc_last, hy] at this; cases this
  · have hyf : onPath y w = false := Bool.eq_false_iff.mpr hy
    simp only [hy, Bool.false_eq_true, ↓reduceIte, Finset.card_filter, Fin.sum_univ_castSucc]
    have hlast : (if ∀ j, Fin.last q ≤ j →
        onPath (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps y j) w = false then 1 else 0) = 1 :=
      ite_eq_left_iff.mpr fun hc => False.elim <| hc fun j hj => by
        have heq : j = Fin.last q := le_antisymm (Fin.le_last j) hj; subst heq; simpa using hyf
    rw [hlast]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_; congr 1; apply propext
    exact ⟨fun h j hj => by simpa using h j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hj),
      fun h j hj => Fin.lastCases (fun _ => by simpa using hyf) (fun j' hj' => by
        simpa using h j' (Fin.castSucc_le_castSucc_iff.mp hj')) j hj⟩
private lemma avg_prod_suffixAvoidCount_le {L : ℕ} (T : RootSubtree L) {S : Finset (PathNode L)}
    (hS : S ⊆ outerBoundary T) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∀ q : ℕ, ((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps : Fin q → Fin (2 ^ L),
        ∏ w ∈ S, (1 + α * (2 ^ w.1.val : ℝ)⁻¹) ^ suffixAvoidCount w ps ≤
      (1 - α) ^ (-(S.card : ℤ))
  | 0 => by
    simp only [pow_zero, inv_one, one_mul]
    rw [Finset.sum_eq_single Fin.elim0 (fun x _ hx => absurd (Subsingleton.elim x Fin.elim0) hx)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.prod_eq_one fun w _ => by simp [suffixAvoidCount], ← zpow_zero (1 - α)]
    exact zpow_le_zpow_right_of_le_one₀ (by linarith) (by linarith) (by omega)
  | q + 1 => by
    let p : PathNode L → ℝ := fun w => (2 ^ w.1.val : ℝ)⁻¹
    let g : (Fin q → Fin (2 ^ L)) → Finset (PathNode L) → ℝ := fun ps R =>
      ∏ w ∈ R, (1 + α * p w) ^ suffixAvoidCount w ps
    have hp_nn : ∀ w, 0 ≤ p w := fun w => inv_nonneg.mpr (by positivity)
    have hP_nn : ∀ R : Finset (PathNode L), 0 ≤ ∏ w ∈ R, (1 + α * p w) := fun R =>
      Finset.prod_nonneg fun w _ => add_nonneg zero_le_one (mul_nonneg hα0 (hp_nn w))
    let A : PathNode L → Finset (Fin (2 ^ L)) :=
      fun w => Finset.univ.filter fun y => onPath y w = true
    let B : Finset (Fin (2 ^ L)) := Finset.univ.filter fun y => ∀ w ∈ S, onPath y w = false
    have hdisjA : (S : Set (PathNode L)).PairwiseDisjoint A := fun w₁ hw₁ w₂ hw₂ hne =>
      Finset.disjoint_left.mpr fun y hy1 hy2 =>
        hne (outerBoundary_antichain (hS hw₁) (hS hw₂)
          (Finset.mem_filter.mp hy1).2 (Finset.mem_filter.mp hy2).2)
    have hdisjAB : Disjoint (S.biUnion A) B := Finset.disjoint_left.mpr fun y hy1 hy2 => by
      obtain ⟨w, hwS, hyw⟩ := Finset.mem_biUnion.mp hy1
      simp only [A, Finset.mem_filter] at hyw
      rw [(Finset.mem_filter.mp hy2).2 w hwS] at hyw; exact Bool.false_ne_true hyw.2
    have huniv : Finset.univ = S.biUnion A ∪ B := Finset.ext fun y => by
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, A, B, Finset.mem_filter,
        true_and, true_iff]
      by_cases h : ∃ w ∈ S, onPath y w = true
      · exact Or.inl h
      · push Not at h; exact Or.inr fun w hw => Bool.eq_false_iff.mpr (h w hw)
    have hA_card : ∀ w ∈ S, ((A w).card : ℝ) * (2 ^ L : ℝ)⁻¹ = p w := fun w _ => by
      dsimp only [p]; rw [card_leaves_onPath w]; push_cast
      have hpow : (2 : ℝ) ^ w.1.val * (2 : ℝ) ^ (L - w.1.val) = (2 : ℝ) ^ L := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp w.1.isLt)]
      rw [← hpow, mul_inv, mul_comm ((2 : ℝ) ^ w.1.val)⁻¹, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    have hsum_A : ∀ w₀ ∈ S, ∑ y ∈ A w₀, ∑ ps', ∏ w ∈ S, (1 + α * p w) ^
          suffixAvoidCount w (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps' y) =
        ((A w₀).card : ℝ) * (∏ w ∈ S.erase w₀, (1 + α * p w)) * ∑ ps', g ps' (S.erase w₀) :=
      fun w₀ hw₀ => by
        have hinner : ∀ y ∈ A w₀, ∀ ps', (∏ w ∈ S, (1 + α * p w) ^
              suffixAvoidCount w (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps' y)) =
            (∏ w ∈ S.erase w₀, (1 + α * p w)) * g ps' (S.erase w₀) := fun y hy ps' => by
          have hy0 : onPath y w₀ = true := (Finset.mem_filter.mp hy).2
          rw [← Finset.mul_prod_erase _ _ hw₀, suffixAvoidCount_snoc, hy0]
          simp only [↓reduceIte, pow_zero, one_mul, g, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w hw => ?_
          have hyf : onPath y w = false := Bool.eq_false_iff.mpr fun hc =>
            (Finset.mem_erase.mp hw).1
              (outerBoundary_antichain (hS (Finset.mem_of_mem_erase hw)) (hS hw₀) hc hy0)
          simp only [suffixAvoidCount_snoc, hyf, Bool.false_eq_true, ↓reduceIte, pow_succ']
        rw [Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun ps' _ => hinner y hy ps',
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
    have hsum_B : ∑ y ∈ B, ∑ ps' : Fin q → Fin (2 ^ L), ∏ w ∈ S, (1 + α * p w) ^
          suffixAvoidCount w (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps' y) =
        (B.card : ℝ) * (∏ w ∈ S, (1 + α * p w)) * ∑ ps', g ps' S := by
      have hinner : ∀ y ∈ B, ∀ (ps' : Fin q → Fin (2 ^ L)), (∏ w ∈ S, (1 + α * p w) ^
            suffixAvoidCount w (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps' y)) =
          (∏ w ∈ S, (1 + α * p w)) * g ps' S := fun y hy ps' => by
        dsimp only [g]; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun w hw => ?_
        simp only [suffixAvoidCount_snoc, (Finset.mem_filter.mp hy).2 w hw,
          Bool.false_eq_true, ↓reduceIte, pow_succ']
      rw [Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun ps' _ => hinner y hy ps',
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
    have hB_card : (B.card : ℝ) * (2 ^ L : ℝ)⁻¹ = 1 - ∑ w₀ ∈ S, p w₀ := by
      have hcnt : (S.biUnion A).card + B.card = 2 ^ L := by
        rw [← Finset.card_union_of_disjoint hdisjAB, ← huniv]; simp
      rw [Finset.card_biUnion hdisjA] at hcnt
      have hreal : (B.card : ℝ) = (2 ^ L : ℝ) - ∑ w₀ ∈ S, ((A w₀).card : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) hcnt; push_cast at this; linarith
      rw [hreal, sub_mul, Finset.sum_mul, Finset.sum_congr rfl fun w hw => hA_card w hw]
      simp [show (2 ^ L : ℝ) ≠ 0 by positivity]
    have hih_er : ∀ w₀ ∈ S, ((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps', g ps' (S.erase w₀) ≤
        (1 - α) * (1 - α) ^ (-(S.card : ℤ)) := fun w₀ hw₀ => by
      have hle := avg_prod_suffixAvoidCount_le T (S := S.erase w₀)
        ((Finset.erase_subset _ _).trans hS) hα0 hα1 q
      have hcard : -((S.erase w₀).card : ℤ) = 1 + (-(S.card : ℤ)) := by
        rw [Finset.card_erase_of_mem hw₀]; have := Finset.card_pos.mpr ⟨w₀, hw₀⟩; omega
      rw [hcard, zpow_add₀ (by linarith : (1 - α) ≠ 0), zpow_one] at hle; simpa [g, p] using hle
    have hih_S : ((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps', g ps' S ≤ (1 - α) ^ (-(S.card : ℤ)) :=
      avg_prod_suffixAvoidCount_le T hS hα0 hα1 q
    rw [← Equiv.sum_comp (snocEquiv (Fin (2 ^ L)) q).symm, Fintype.sum_prod_type, Finset.sum_comm]
    change ((2 ^ L : ℝ) ^ (q + 1))⁻¹ * ∑ y : Fin (2 ^ L), ∑ ps' : Fin q → Fin (2 ^ L),
      ∏ w ∈ S, (1 + α * p w) ^ suffixAvoidCount w (Fin.snoc (α := fun _ => Fin (2 ^ L)) ps' y) ≤ _
    rw [huniv, Finset.sum_union hdisjAB, Finset.sum_biUnion hdisjA,
      Finset.sum_congr rfl fun w₀ hw₀ => hsum_A w₀ hw₀, hsum_B, pow_succ, mul_inv]
    have hterm1 : (2 ^ L : ℝ)⁻¹ * ∑ w₀ ∈ S, ((A w₀).card : ℝ) *
          (∏ w ∈ S.erase w₀, (1 + α * p w)) * (((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps', g ps' (S.erase w₀)) ≤
        (1 - α) ^ (-(S.card : ℤ)) *
          ((1 - α) * ∑ w₀ ∈ S, p w₀ * ∏ w ∈ S.erase w₀, (1 + α * p w)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun w₀ hw₀ => ?_
      have h1 : (2 ^ L : ℝ)⁻¹ * (((A w₀).card : ℝ) * (∏ w ∈ S.erase w₀, (1 + α * p w)) *
            (((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps', g ps' (S.erase w₀))) ≤
          (2 ^ L : ℝ)⁻¹ * (((A w₀).card : ℝ) * (∏ w ∈ S.erase w₀, (1 + α * p w)) *
            ((1 - α) * (1 - α) ^ (-(S.card : ℤ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hih_er w₀ hw₀)
          (mul_nonneg (Nat.cast_nonneg _) (hP_nn _))) (by positivity)
      calc _ ≤ (2 ^ L : ℝ)⁻¹ * (((A w₀).card : ℝ) * (∏ w ∈ S.erase w₀, (1 + α * p w)) *
            ((1 - α) * (1 - α) ^ (-(S.card : ℤ)))) := h1
        _ = ((A w₀).card : ℝ) * (2 ^ L : ℝ)⁻¹ * (∏ w ∈ S.erase w₀, (1 + α * p w)) *
            ((1 - α) * (1 - α) ^ (-(S.card : ℤ))) := by ring
        _ = _ := by rw [hA_card w₀ hw₀]; ring
    have hterm2 : (2 ^ L : ℝ)⁻¹ * ((B.card : ℝ) * (∏ w ∈ S, (1 + α * p w)) *
          (((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps', g ps' S)) ≤
        (1 - α) ^ (-(S.card : ℤ)) * ((1 - ∑ w₀ ∈ S, p w₀) * ∏ w ∈ S, (1 + α * p w)) := by
      have h1 : (2 ^ L : ℝ)⁻¹ * ((B.card : ℝ) * (∏ w ∈ S, (1 + α * p w)) *
            (((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps', g ps' S)) ≤
          (2 ^ L : ℝ)⁻¹ * ((B.card : ℝ) * (∏ w ∈ S, (1 + α * p w)) *
            (1 - α) ^ (-(S.card : ℤ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hih_S
          (mul_nonneg (Nat.cast_nonneg _) (hP_nn _))) (by positivity)
      calc _ ≤ (2 ^ L : ℝ)⁻¹ * ((B.card : ℝ) * (∏ w ∈ S, (1 + α * p w)) *
            (1 - α) ^ (-(S.card : ℤ))) := h1
        _ = (B.card : ℝ) * (2 ^ L : ℝ)⁻¹ * (∏ w ∈ S, (1 + α * p w)) *
            (1 - α) ^ (-(S.card : ℤ)) := by ring
        _ = _ := by rw [hB_card]; ring
    calc ((2 ^ L : ℝ) ^ q)⁻¹ * (2 ^ L : ℝ)⁻¹ *
          ((∑ w₀ ∈ S, ((A w₀).card : ℝ) * (∏ w ∈ S.erase w₀, (1 + α * p w)) *
              ∑ ps', g ps' (S.erase w₀)) +
            (B.card : ℝ) * (∏ w ∈ S, (1 + α * p w)) * ∑ ps', g ps' S)
        = (2 ^ L : ℝ)⁻¹ * ∑ w₀ ∈ S, ((A w₀).card : ℝ) * (∏ w ∈ S.erase w₀, (1 + α * p w)) *
            (((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps', g ps' (S.erase w₀)) +
          (2 ^ L : ℝ)⁻¹ * ((B.card : ℝ) * (∏ w ∈ S, (1 + α * p w)) *
            (((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps', g ps' S)) := by
          rw [mul_add, Finset.mul_sum]; congr 1
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          · ring
      _ ≤ (1 - α) ^ (-(S.card : ℤ)) *
            ((1 - α) * ∑ w₀ ∈ S, p w₀ * ∏ w ∈ S.erase w₀, (1 + α * p w) +
              (1 - ∑ w₀ ∈ S, p w₀) * ∏ w ∈ S, (1 + α * p w)) := by linarith
      _ ≤ (1 - α) ^ (-(S.card : ℤ)) * 1 := mul_le_mul_of_nonneg_left (F_le_one S p hp_nn hα0)
            (zpow_nonneg (by linarith) _)
      _ = _ := mul_one _
private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
private lemma prod_one_add_le {ι : Type*} (W : Finset ι) {α x : ℝ}
    (hα : 0 ≤ α) (hx : 0 ≤ x) (y : ι → ℝ) (hy : ∀ w, 0 ≤ y w) :
    1 + α * (x + ∑ w ∈ W, y w) ≤ (1 + α * x) * ∏ w ∈ W, (1 + α * y w) := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | insert z W hz ih =>
    rw [Finset.sum_insert hz, Finset.prod_insert hz]
    have h1 : 1 ≤ (1 + α * x) * ∏ w ∈ W, (1 + α * y w) := le_trans
      (by linarith [mul_nonneg hα (add_nonneg hx (Finset.sum_nonneg (s := W) fun w _ => hy w))]) ih
    nlinarith [mul_nonneg hα (hy z)]
private lemma infORAM_mgf_ne_top {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (mem₀ : Fin N → Val) (ops : Fin q → Fin N × Option Val) (T : RootSubtree L) (lam : ℝ) :
    (∑' st, (((uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
      (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
        (oramRun none (initInfState pm₀ mem₀) ops fresh).2.2) st) *
      ENNReal.ofReal (Real.exp (lam * (subtreeLoad T st : ℝ)))) ≠ ⊤ := by
  rw [tsum_bind_mul]; simp_rw [tsum_map_mul, tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      ENNReal.ofReal_ne_top)

private lemma infORAM_mgf_cond_le {L N q : ℕ} (hN : N ≤ 2 ^ L) (T : RootSubtree L)
    (addrs : Fin q → Fin N) (ps : Fin q → Fin (2 ^ L)) {lam : ℝ} (hlam0 : 0 ≤ lam) :
    let α := Real.exp lam - 1
    ((2 ^ L : ℝ) ^ N)⁻¹ * ∑ pm : Fin N → Fin (2 ^ L),
        ∏ a : Fin N, Real.exp (lam * (loadInd T addrs ps pm a : ℝ)) ≤
      Real.exp (α * (subtreeLeaves T).card) *
        ∏ w ∈ outerBoundary T, (1 + α * (2 ^ w.1.val : ℝ)⁻¹) ^ suffixAvoidCount w ps := by
  intro α; have hα0 : 0 ≤ α := sub_nonneg.mpr (Real.one_le_exp hlam0)
  let W : Fin N → Finset (PathNode L) := fun a =>
    match lastAccess? addrs a with
    | some i₀ => (outerBoundary T).filter fun w => ∀ j, i₀ ≤ j → onPath (ps j) w = false
    | none => ∅
  have hexp_ind : ∀ (a : Fin N) (y : Fin (2 ^ L)), Real.exp (lam * (if y ∈ subtreeLeaves T ∨
        (∃ i₀, lastAccess? addrs a = some i₀ ∧ ∃ w ∈ outerBoundary T,
          onPath y w = true ∧ ∀ j, i₀ ≤ j → onPath (ps j) w = false) then (1 : ℝ) else 0)) =
      1 + α * (if y ∈ subtreeLeaves T ∨ (∃ w ∈ W a, onPath y w = true) then 1 else 0) := by
    intro a y
    have heqv : (∃ i₀, lastAccess? addrs a = some i₀ ∧ ∃ w ∈ outerBoundary T,
        onPath y w = true ∧ ∀ j, i₀ ≤ j → onPath (ps j) w = false) ↔
        ∃ w ∈ W a, onPath y w = true := by
      cases h : lastAccess? addrs a with
      | none => simp [W, h]
      | some i₀ =>
        simp only [W, h, Finset.mem_filter, Option.some.injEq, exists_eq_left']
        exact ⟨fun ⟨w, hw, hy, ha⟩ => ⟨w, ⟨hw, ha⟩, hy⟩, fun ⟨w, ⟨hw, ha⟩, hy⟩ => ⟨w, hw, hy, ha⟩⟩
    simp_rw [heqv]; split_ifs <;> simp [α]
  have hprod_sum : ∑ pm : Fin N → Fin (2 ^ L),
        ∏ a : Fin N, Real.exp (lam * (loadInd T addrs ps pm a : ℝ)) =
      ∏ a : Fin N, ∑ y : Fin (2 ^ L), (1 + α *
        (if y ∈ subtreeLeaves T ∨ (∃ w ∈ W a, onPath y w = true) then (1 : ℝ) else 0)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun pm _ => Finset.prod_congr rfl fun a _ => ?_
    simpa [loadInd] using hexp_ind a (pm a)
  have hfactor : ∀ a : Fin N, ((2 ^ L : ℝ)⁻¹ * ∑ y : Fin (2 ^ L), (1 + α *
        (if y ∈ subtreeLeaves T ∨ (∃ w ∈ W a, onPath y w = true) then (1 : ℝ) else 0))) ≤
      (1 + α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹) *
        ∏ w ∈ W a, (1 + α * (2 ^ w.1.val : ℝ)⁻¹) := fun a => by
    have hsub_ind : ∑ y : Fin (2 ^ L), (if y ∈ subtreeLeaves T ∨
          (∃ w ∈ W a, onPath y w = true) then (1 : ℝ) else 0) ≤
        (subtreeLeaves T).card + ∑ w ∈ W a, (2 ^ (L - w.1.val) : ℝ) := by
      have hpt : ∀ y : Fin (2 ^ L), (if y ∈ subtreeLeaves T ∨
            (∃ w ∈ W a, onPath y w = true) then (1 : ℝ) else 0) ≤
          (if y ∈ subtreeLeaves T then (1 : ℝ) else 0) +
            ∑ w ∈ W a, (if onPath y w = true then (1 : ℝ) else 0) := fun y => by
        by_cases hL : y ∈ subtreeLeaves T
        · simp [hL]
        · by_cases hW : ∃ w ∈ W a, onPath y w = true
          · obtain ⟨w₀, hw₀, hy₀⟩ := hW
            have h1 : (1 : ℝ) ≤ ∑ w ∈ W a, if onPath y w = true then 1 else 0 := by
              simpa [hy₀] using Finset.single_le_sum
                (f := fun w => if onPath y w = true then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hw₀
            have hW' : ∃ w ∈ W a, onPath y w = true := ⟨w₀, hw₀, hy₀⟩
            simpa [hL, hW'] using h1
          · simp [hL, hW]
      refine (Finset.sum_le_sum fun y _ => hpt y).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp only [Finset.sum_boole, card_leaves_onPath, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      push_cast; rfl
    have h2L : (∑ y : Fin (2 ^ L), (1 : ℝ)) = 2 ^ L := by simp
    calc (2 ^ L : ℝ)⁻¹ * ∑ y : Fin (2 ^ L), (1 + α *
          (if y ∈ subtreeLeaves T ∨ (∃ w ∈ W a, onPath y w = true) then (1 : ℝ) else 0))
        = 1 + α * ((2 ^ L : ℝ)⁻¹ * ∑ y : Fin (2 ^ L),
            (if y ∈ subtreeLeaves T ∨ (∃ w ∈ W a, onPath y w = true) then (1 : ℝ) else 0)) := by
          rw [Finset.sum_add_distrib, h2L, ← Finset.mul_sum, mul_add]
          field_simp [show (2 ^ L : ℝ) ≠ 0 by positivity]
      _ ≤ 1 + α * (((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹ +
            ∑ w ∈ W a, (2 ^ w.1.val : ℝ)⁻¹) := by
          gcongr; refine (mul_le_mul_of_nonneg_left hsub_ind (by positivity)).trans ?_
          rw [mul_add, Finset.mul_sum]; refine add_le_add (le_of_eq (by ring))
            (Finset.sum_le_sum fun w _ => le_of_eq ?_)
          have hpow : (2 ^ w.1.val : ℝ) * (2 ^ (L - w.1.val) : ℝ) = (2 ^ L : ℝ) := by
            norm_cast; rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp w.1.isLt)]
          have h20 : (2 ^ L : ℝ) ≠ 0 := by positivity
          have hw0 : (2 ^ w.1.val : ℝ) ≠ 0 := by positivity
          field_simp; linarith [hpow]
      _ ≤ (1 + α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹) *
            ∏ w ∈ W a, (1 + α * (2 ^ w.1.val : ℝ)⁻¹) := by
          simpa [mul_assoc] using prod_one_add_le (W a) hα0 (by positivity)
            (fun w => (2 ^ w.1.val : ℝ)⁻¹) (fun _ => by positivity)
  have hprod_avg : ((2 ^ L : ℝ) ^ N)⁻¹ * ∑ pm,
        ∏ a, Real.exp (lam * (loadInd T addrs ps pm a : ℝ)) ≤
      (1 + α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹) ^ N *
        ∏ a : Fin N, ∏ w ∈ W a, (1 + α * (2 ^ w.1.val : ℝ)⁻¹) := by
    have hinv : ((2 ^ L : ℝ) ^ N)⁻¹ = ∏ _ : Fin N, (2 ^ L : ℝ)⁻¹ := by simp
    rw [hprod_sum, hinv, ← Finset.prod_mul_distrib]
    calc ∏ a : Fin N, (2 ^ L : ℝ)⁻¹ * ∑ y : Fin (2 ^ L),
          (1 + α * (if y ∈ subtreeLeaves T ∨ (∃ w ∈ W a, onPath y w = true) then (1 : ℝ) else 0))
        ≤ ∏ a : Fin N, ((1 + α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹) *
            ∏ w ∈ W a, (1 + α * (2 ^ w.1.val : ℝ)⁻¹)) :=
          prod_le_prod_real Finset.univ _ _ (fun _ _ => by positivity) fun a _ => hfactor a
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hleaf_le : (1 + α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹) ^ N ≤
      Real.exp (α * (subtreeLeaves T).card) := by
    have hadd := Real.add_one_le_exp (α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹)
    have h1 : (1 + α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹) ^ N ≤
        (Real.exp (α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹)) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith [hadd]) N
    rw [← Real.exp_nat_mul] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hN' : (N : ℝ) ≤ (2 ^ L : ℝ) := by exact_mod_cast hN
    have h2pos : (0 : ℝ) < 2 ^ L := by positivity
    calc (N : ℝ) * (α * ((subtreeLeaves T).card : ℝ) * (2 ^ L : ℝ)⁻¹)
        = α * (subtreeLeaves T).card * ((N : ℝ) / (2 ^ L : ℝ)) := by ring
      _ ≤ α * (subtreeLeaves T).card * 1 := by gcongr; exact (div_le_one h2pos).mpr hN'
      _ = α * (subtreeLeaves T).card := mul_one _
  have hW_swap : ∏ a : Fin N, ∏ w ∈ W a, (1 + α * (2 ^ w.1.val : ℝ)⁻¹) ≤
      ∏ w ∈ outerBoundary T, (1 + α * (2 ^ w.1.val : ℝ)⁻¹) ^ suffixAvoidCount w ps := by
    have hsubW : ∀ a, W a ⊆ outerBoundary T := fun a => by
      cases h : lastAccess? addrs a with
      | none => simp [W, h]
      | some _ => simp only [W, h]; exact Finset.filter_subset _ _
    have hrewrite : ∀ a, ∏ w ∈ W a, (1 + α * (2 ^ w.1.val : ℝ)⁻¹) =
        ∏ w ∈ outerBoundary T, if w ∈ W a then 1 + α * (2 ^ w.1.val : ℝ)⁻¹ else 1 := fun a => by
      rw [← Finset.prod_filter]; congr 1; ext w
      simp only [Finset.mem_filter]; exact ⟨fun hw => ⟨hsubW a hw, hw⟩, fun h => h.2⟩
    simp_rw [hrewrite]; rw [Finset.prod_comm]
    refine prod_le_prod_real (outerBoundary T) _ _
      (fun _ _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> positivity) fun w _ => ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    refine pow_le_pow_right₀
      (by linarith [show (0 : ℝ) ≤ α * (2 ^ w.1.val : ℝ)⁻¹ by positivity]) ?_
    dsimp only [suffixAvoidCount]
    have hinj : ∀ a ∈ Finset.univ.filter (fun a => w ∈ W a),
        ∃ i₀, lastAccess? addrs a = some i₀ ∧ ∀ j, i₀ ≤ j → onPath (ps j) w = false := by
      intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      cases hl : lastAccess? addrs a with
      | none => simp [W, hl] at ha
      | some i₀ => simp only [W, hl, Finset.mem_filter] at ha; exact ⟨i₀, rfl, ha.2⟩
    by_cases hq : q = 0
    · subst hq; simp [W, lastAccess?]
    · have : NeZero q := ⟨hq⟩
      refine Finset.card_le_card_of_injOn (fun a => (lastAccess? addrs a).getD 0) ?_ ?_
      · intro a ha; obtain ⟨i₀, hl, hall⟩ := hinj a ha; dsimp only
        rw [hl, Option.getD_some]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩
      · intro a₁ ha₁ a₂ ha₂ heq; dsimp only at heq
        obtain ⟨i₁, hl₁, _⟩ := hinj a₁ ha₁; obtain ⟨i₂, hl₂, _⟩ := hinj a₂ ha₂
        rw [hl₁, hl₂, Option.getD_some, Option.getD_some] at heq
        rw [← lastAccess?_inj hl₁, ← lastAccess?_inj hl₂, heq]
  exact hprod_avg.trans (mul_le_mul hleaf_le hW_swap (by positivity) (by positivity))

/-- **Coupon-Collector MGF Bound**: under uniform initial `posMap` and uniform fresh leaves,
the moment-generating function of `subtreeLoad T` in infinite-bucket Path ORAM at parameter
`0 ≤ lam < log 2` is bounded by `(2 - exp lam) ^ (-(T.card + 1 : ℤ))`. -/
theorem infORAM_subtree_mgf_le {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (hN : N ≤ 2 ^ L) (mem₀ : Fin N → Val) (ops : Fin q → Fin N × Option Val)
    (T : RootSubtree L) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam2 : lam < Real.log 2) :
    ((∑' st, (((uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
        (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
          (oramRun none (initInfState pm₀ mem₀) ops fresh).2.2) st) *
        ENNReal.ofReal (Real.exp (lam * (subtreeLoad T st : ℝ)))).toReal) ≤
      (2 - Real.exp lam) ^ (-(T.card + 1 : ℤ)) := by
  have hcard_pm : (Fintype.card (Fin N → Fin (2 ^ L)) : ℝ) = (2 ^ L : ℝ) ^ N := by
    simp [Fintype.card_fin]
  have hcard_fr : (Fintype.card (Fin q → Fin (2 ^ L)) : ℝ) = (2 ^ L : ℝ) ^ q := by
    simp [Fintype.card_fin]
  have htsum : (∑' st, (((uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
        (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
          (oramRun none (initInfState pm₀ mem₀) ops fresh).2.2) st) *
        ENNReal.ofReal (Real.exp (lam * (subtreeLoad T st : ℝ)))).toReal =
      (((2 ^ L : ℝ) ^ N)⁻¹ * ((2 ^ L : ℝ) ^ q)⁻¹) * ∑ pm₀ : Fin N → Fin (2 ^ L),
        ∑ fresh : Fin q → Fin (2 ^ L), Real.exp (lam * (subtreeLoad T
          (oramRun none (initInfState pm₀ mem₀) ops fresh).2.2 : ℝ)) := by
    rw [tsum_bind_mul]; simp_rw [tsum_map_mul, tsum_fintype]
    have hsum_nn : ∀ pm₀, (∑ fresh : Fin q → Fin (2 ^ L),
        uniformOfFintype (Fin q → Fin (2 ^ L)) fresh * ENNReal.ofReal (Real.exp (lam *
          (subtreeLoad T (oramRun none (initInfState pm₀ mem₀) ops fresh).2.2 : ℝ)))).toReal =
        ∑ fresh : Fin q → Fin (2 ^ L), ((2 ^ L : ℝ) ^ q)⁻¹ * Real.exp (lam *
          (subtreeLoad T (oramRun none (initInfState pm₀ mem₀) ops fresh).2.2 : ℝ)) :=
      fun pm₀ => by
        rw [ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          ENNReal.ofReal_ne_top]
        refine Finset.sum_congr rfl fun fresh _ => ?_
        rw [uniformOfFintype_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          hcard_fr, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    rw [ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        ENNReal.ofReal_ne_top)]
    simp_rw [ENNReal.toReal_mul, hsum_nn]
    simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_pm,
      ← Finset.mul_sum, mul_assoc]
  set α := Real.exp lam - 1
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Real.one_le_exp hlam0)
  have hα1 : α < 1 := by
    have : Real.exp lam < 2 := by
      simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr hlam2
    linarith
  have hstep1 : ∑ pm₀ : Fin N → Fin (2 ^ L), ∑ fresh : Fin q → Fin (2 ^ L),
        Real.exp (lam * (subtreeLoad T (oramRun none (initInfState pm₀ mem₀) ops fresh).2.2 : ℝ)) ≤
      ∑ pm₀ : Fin N → Fin (2 ^ L), ∑ fresh : Fin q → Fin (2 ^ L),
        ∏ a : Fin N, Real.exp (lam * (loadInd T (fun i => (ops i).1)
          (posMapTrace (fun i => (ops i).1) pm₀ fresh).1
          (posMapTrace (fun i => (ops i).1) pm₀ fresh).2 a : ℝ)) := by
    refine Finset.sum_le_sum fun pm₀ _ => Finset.sum_le_sum fun fresh _ => ?_
    have htr := oramRun_posMap_eq_posMapTrace none (initInfState pm₀ mem₀) ops fresh
    dsimp only [initInfState] at htr
    rw [← congrArg Prod.fst htr, ← congrArg Prod.snd htr, ← Real.exp_sum, ← Finset.mul_sum]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by exact_mod_cast subtreeLoad_le_sum_loadInd T mem₀ pm₀ ops fresh) hlam0)
  have hlaw : (((2 ^ L : ℝ) ^ N)⁻¹ * ((2 ^ L : ℝ) ^ q)⁻¹) *
        ∑ pm₀ : Fin N → Fin (2 ^ L), ∑ fresh : Fin q → Fin (2 ^ L),
          ∏ a : Fin N, Real.exp (lam * (loadInd T (fun i => (ops i).1)
            (posMapTrace (fun i => (ops i).1) pm₀ fresh).1
            (posMapTrace (fun i => (ops i).1) pm₀ fresh).2 a : ℝ)) =
      ((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps : Fin q → Fin (2 ^ L),
        ((2 ^ L : ℝ) ^ N)⁻¹ * ∑ pm : Fin N → Fin (2 ^ L),
          ∏ a : Fin N, Real.exp (lam * (loadInd T (fun i => (ops i).1) ps pm a : ℝ)) := by
    let score : (Fin q → Fin (2 ^ L)) × (Fin N → Fin (2 ^ L)) → ℝ := fun r =>
      ∏ a : Fin N, Real.exp (lam * (loadInd T (fun i => (ops i).1) r.1 r.2 a : ℝ))
    have hpm := congrArg (fun p => (∑ r, (p r).toReal * score r))
      (posMapTrace_pmf_eq (L := L) (fun i => (ops i).1))
    simp only [Cslib.Probability.PMF.sum_bind_mul, Cslib.Probability.PMF.sum_map_mul,
      uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_pm, hcard_fr,
      ← Finset.mul_sum] at hpm
    simpa [score, Finset.mul_sum, mul_assoc] using hpm
  have hexp_le : Real.exp (α * (subtreeLeaves T).card) ≤
      (1 - α) ^ (-((subtreeLeaves T).card : ℤ)) := by
    have h1 := Real.add_one_le_exp (-α)
    have h2 : Real.exp α ≤ (1 - α)⁻¹ := by
      rw [← inv_inv (Real.exp α), ← Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith)
    calc Real.exp (α * (subtreeLeaves T).card) = (Real.exp α) ^ (subtreeLeaves T).card := by
          rw [mul_comm, Real.exp_nat_mul]
      _ ≤ ((1 - α)⁻¹) ^ (subtreeLeaves T).card := pow_le_pow_left₀ (by positivity) h2 _
      _ = (1 - α) ^ (-((subtreeLeaves T).card : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
  calc _ ≤ ((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps : Fin q → Fin (2 ^ L),
          ((2 ^ L : ℝ) ^ N)⁻¹ * ∑ pm : Fin N → Fin (2 ^ L),
            ∏ a : Fin N, Real.exp (lam * (loadInd T (fun i => (ops i).1) ps pm a : ℝ)) := by
        rw [htsum, ← hlaw]; exact mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ ≤ ((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps, Real.exp (α * (subtreeLeaves T).card) *
          ∏ w ∈ outerBoundary T, (1 + α * (2 ^ w.1.val : ℝ)⁻¹) ^ suffixAvoidCount w ps :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ps _ =>
          infORAM_mgf_cond_le hN T (fun i => (ops i).1) ps hlam0) (by positivity)
    _ = Real.exp (α * (subtreeLeaves T).card) * (((2 ^ L : ℝ) ^ q)⁻¹ * ∑ ps,
          ∏ w ∈ outerBoundary T, (1 + α * (2 ^ w.1.val : ℝ)⁻¹) ^ suffixAvoidCount w ps) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (1 - α) ^ (-((subtreeLeaves T).card : ℤ)) *
          (1 - α) ^ (-((outerBoundary T).card : ℤ)) :=
        mul_le_mul hexp_le (avg_prod_suffixAvoidCount_le T Finset.Subset.rfl hα0 hα1 q)
          (by positivity) (zpow_nonneg (by linarith) _)
    _ = (1 - α) ^ (-(((subtreeLeaves T).card + (outerBoundary T).card : ℕ) : ℤ)) := by
        rw [← zpow_add₀ (by linarith : (1 - α) ≠ 0)]; congr 1; omega
    _ ≤ (1 - α) ^ (-(T.card + 1 : ℤ)) := zpow_le_zpow_right_of_le_one₀ (by linarith) (by linarith)
        (by have := outerBoundary_card_le T; omega)
    _ = (2 - Real.exp lam) ^ (-(T.card + 1 : ℤ)) := by
        rw [show (1 - α : ℝ) = 2 - Real.exp lam by dsimp only [α]; ring]

/-! ### Section 5: Path ORAM Exponential Stash Overflow Bound (Theorem 1) -/

/-- Distribution of the `Z`-Path ORAM state after running `ops` from a uniform initial `posMap`
and uniform fresh leaves (`initPathORAMState Z pm₀ mem₀`). -/
@[expose] noncomputable def pathORAMRunDist {L N q : ℕ} {Val : Type*} [Inhabited Val] (Z : ℕ)
    (mem₀ : Fin N → Val) (ops : Fin q → Fin N × Option Val) : PMF (PathORAMState L N Val) :=
  (uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
    (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
      (oramRun (some Z) (initPathORAMState Z pm₀ mem₀) ops fresh).2.2

/-- **Path ORAM Stash-Overflow Bound (Stefanov+ Theorem 1)**: for `N ≤ 2 ^ L` and bucket
capacity `Z ≥ 6`, after any sequence of `q` operations from a uniform initial position map,
`Pr[stash.length > R] ≤ 5 * (2 / 3 : ℝ) ^ R`. -/
theorem pathORAM_stash_overflow_bound {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    (hN : N ≤ 2 ^ L) (hZ : 6 ≤ Z) (mem₀ : Fin N → Val)
    (ops : Fin q → Fin N × Option Val) (R : ℕ) :
    ((pathORAMRunDist (L := L) Z mem₀ ops).toOuterMeasure {st | st.stash.length > R}).toReal ≤
      5 * (2 / 3 : ℝ) ^ R := by
  let infDist : PMF (PathORAMState L N Val) :=
    (uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
      (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
        (oramRun none (initInfState pm₀ mem₀) ops fresh).2.2
  have hind : ∀ (p : PMF (PathORAMState L N Val)) (S : Set (PathORAMState L N Val)),
      p.toOuterMeasure S = ∑' st, p st * Set.indicator S (fun _ => (1 : ℝ≥0∞)) st := fun p S => by
    rw [PMF.toOuterMeasure_apply]; exact tsum_congr fun st => by by_cases h : st ∈ S <;> simp [h]
  have hev : (pathORAMRunDist (L := L) Z mem₀ ops).toOuterMeasure {st | st.stash.length > R} =
      infDist.toOuterMeasure {st | overflow Z (fun v => (st.tree v).length) > R} := by
    rw [hind, hind]; dsimp only [pathORAMRunDist, infDist]; rw [tsum_bind_mul, tsum_bind_mul]
    refine tsum_congr fun pm₀ => congrArg _ ?_; rw [tsum_map_mul, tsum_map_mul]
    refine tsum_congr fun fresh => ?_; congr 1
    have heq := (pathORAM_eq_postProcess_infORAM (Z := Z) pm₀ mem₀ ops fresh).2.2.2.2
    by_cases h : overflow Z (fun v =>
        ((oramRun none (initInfState pm₀ mem₀) ops fresh).2.2.tree v).length) > R
    · simp [heq, h]
    · simp [heq, h]
  let lam : ℝ := Real.log (3 / 2)
  have hlam0 : 0 ≤ lam := Real.log_nonneg (by norm_num)
  have hlam2 : lam < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hexp_lam : Real.exp lam = 3 / 2 := Real.exp_log (by norm_num)
  have hsub_union : {st : PathORAMState L N Val | overflow Z (fun v => (st.tree v).length) > R} ⊆
      ⋃ T ∈ (Finset.univ : Finset (RootSubtree L)),
        {st | subtreeLoad T st > Z * T.card + R} := fun st hst =>
    Set.mem_iUnion₂.mpr ⟨_, Finset.mem_univ _, (postProcess_stash_gt_iff_exists_rootSubtree Z
      (fun v => (st.tree v).length) R).mp hst |>.choose_spec⟩
  have hT_bound : ∀ T : RootSubtree L,
      (infDist.toOuterMeasure {st | subtreeLoad T st > Z * T.card + R}).toReal ≤
        2 * (2 / 3 : ℝ) ^ R * ((2 : ℝ) ^ T.card * (2 / 3 : ℝ) ^ (Z * T.card)) := fun T => by
    let thr : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam * ((Z * T.card + R + 1 : ℕ) : ℝ)))
    have hsub_thr : {st : PathORAMState L N Val | subtreeLoad T st > Z * T.card + R} ⊆
        {st | thr ≤ ENNReal.ofReal (Real.exp (lam * (subtreeLoad T st : ℝ)))} := fun st hst => by
      change subtreeLoad T st > Z * T.card + R at hst
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hlam0))
      exact_mod_cast (by omega : Z * T.card + R + 1 ≤ subtreeLoad T st)
    have hm : thr * infDist.toOuterMeasure {st | subtreeLoad T st > Z * T.card + R} ≤
        ∑' st, infDist st * ENNReal.ofReal (Real.exp (lam * (subtreeLoad T st : ℝ))) :=
      (show thr * infDist.toOuterMeasure _ ≤ thr * infDist.toOuterMeasure _ by gcongr).trans
        (mul_toOuterMeasure_le_tsum infDist
          (fun st => ENNReal.ofReal (Real.exp (lam * (subtreeLoad T st : ℝ)))) thr)
    have hts := infORAM_subtree_mgf_le hN mem₀ ops T hlam0 hlam2
    rw [show (2 : ℝ) - Real.exp lam = 1 / 2 by linarith, one_div, inv_zpow, zpow_neg, inv_inv,
      show ((T.card : ℤ) + 1) = ↑(T.card + 1) from rfl, zpow_natCast] at hts
    have hm_real : (3 / 2 : ℝ) ^ (Z * T.card + R + 1) * (infDist.toOuterMeasure
        {st | subtreeLoad T st > Z * T.card + R}).toReal ≤ (2 : ℝ) ^ (T.card + 1) := by
      rw [show (3 / 2 : ℝ) ^ (Z * T.card + R + 1) = thr.toReal from by
        rw [ENNReal.toReal_ofReal (Real.exp_nonneg _),
          show lam * ((Z * T.card + R + 1 : ℕ) : ℝ) =
            ((Z * T.card + R + 1 : ℕ) : ℝ) * lam by ring,
          Real.exp_nat_mul, hexp_lam], ← ENNReal.toReal_mul]
      exact (ENNReal.toReal_mono (infORAM_mgf_ne_top mem₀ ops T lam) hm).trans hts
    have hle_div :=
      (le_div_iff₀' (by positivity : (0 : ℝ) < (3 / 2) ^ (Z * T.card + R + 1))).mpr hm_real
    have hden : (3 / 2 : ℝ) ^ (Z * T.card + R) * 1 ≤ (3 / 2 : ℝ) ^ (Z * T.card + R + 1) := by
      rw [pow_succ]; gcongr; norm_num
    calc _ ≤ (2 : ℝ) ^ (T.card + 1) / ((3 / 2 : ℝ) ^ (Z * T.card + R) * 1) :=
          hle_div.trans (by gcongr)
      _ = 2 * (2 / 3 : ℝ) ^ R * ((2 : ℝ) ^ T.card * (2 / 3 : ℝ) ^ (Z * T.card)) := by
          rw [mul_one, pow_add, pow_one, pow_add, div_eq_mul_inv, mul_inv, ← inv_pow, ← inv_pow,
            show ((3 / 2 : ℝ)⁻¹) = 2 / 3 by norm_num]; ring
  let M := Fintype.card (PathNode L)
  have hmaps : ∀ T ∈ (Finset.univ : Finset (RootSubtree L)), T.card ∈ Finset.Icc 1 M :=
    fun T _ => Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr T.nonempty, Finset.card_le_univ T.nodes⟩
  have hbase : (8 : ℝ) * (2 / 3 : ℝ) ^ Z ≤ 5 / 7 := by
    have hZle : (2 / 3 : ℝ) ^ Z ≤ (2 / 3 : ℝ) ^ 6 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hZ
    linarith [hZle, show (8 : ℝ) * (2 / 3 : ℝ) ^ 6 = 512 / 729 by norm_num]
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (5 / 7 : ℝ) ^ k = (5 / 2) * (1 - (5 / 7 : ℝ) ^ m) :=
    fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ih, pow_succ]; ring
  have hbound : (∑ T : RootSubtree L,
        (infDist.toOuterMeasure {st | subtreeLoad T st > Z * T.card + R}).toReal) ≤
      5 * (2 / 3 : ℝ) ^ R := by
    calc _ ≤ ∑ T : RootSubtree L,
          2 * (2 / 3 : ℝ) ^ R * ((2 : ℝ) ^ T.card * (2 / 3 : ℝ) ^ (Z * T.card)) :=
          Finset.sum_le_sum fun T _ => hT_bound T
      _ = ∑ k ∈ Finset.Icc 1 M, ∑ T ∈ Finset.univ.filter (fun T : RootSubtree L => T.card = k),
            2 * (2 / 3 : ℝ) ^ R * ((2 : ℝ) ^ T.card * (2 / 3 : ℝ) ^ (Z * T.card)) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 M, 2 * (2 / 3 : ℝ) ^ R * (5 / 7 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hcongr : ∑ T ∈ Finset.univ.filter (fun T : RootSubtree L => T.card = k),
                2 * (2 / 3 : ℝ) ^ R * ((2 : ℝ) ^ T.card * (2 / 3 : ℝ) ^ (Z * T.card)) =
              ((Finset.univ.filter (fun T : RootSubtree L => T.card = k)).card : ℝ) *
                (2 * (2 / 3 : ℝ) ^ R * ((2 : ℝ) ^ k * (2 / 3 : ℝ) ^ (Z * k))) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_filter.mp hT).2]
          have hcard4 : ((Finset.univ.filter fun T : RootSubtree L => T.card = k).card : ℝ) ≤
              (4 : ℝ) ^ k := by exact_mod_cast card_rootSubtree_le_four_pow L k
          rw [hcongr]
          calc _ ≤ (4 : ℝ) ^ k * (2 * (2 / 3 : ℝ) ^ R * ((2 : ℝ) ^ k * (2 / 3 : ℝ) ^ (Z * k))) :=
                mul_le_mul_of_nonneg_right hcard4 (by positivity)
            _ = 2 * (2 / 3 : ℝ) ^ R * ((8 * (2 / 3 : ℝ) ^ Z) ^ k) := by
                rw [pow_mul, ← mul_pow,
                  show (4 : ℝ) ^ k * (2 * (2 / 3 : ℝ) ^ R * (2 * (2 / 3 : ℝ) ^ Z) ^ k) =
                    2 * (2 / 3 : ℝ) ^ R * ((4 : ℝ) ^ k * (2 * (2 / 3 : ℝ) ^ Z) ^ k) by ring,
                  ← mul_pow, ← mul_assoc]; norm_num
            _ ≤ 2 * (2 / 3 : ℝ) ^ R * (5 / 7 : ℝ) ^ k := by gcongr
      _ = 2 * (2 / 3 : ℝ) ^ R * ((5 / 2) * (1 - (5 / 7 : ℝ) ^ M)) := by
          rw [← Finset.mul_sum, hgeom M]
      _ ≤ 5 * (2 / 3 : ℝ) ^ R := by
          have h1 : (5 / 2 : ℝ) * (1 - (5 / 7 : ℝ) ^ M) ≤ 5 / 2 := by
            nlinarith [show (0 : ℝ) ≤ (5 / 7 : ℝ) ^ M by positivity]
          nlinarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) ^ R by positivity]
  rw [congrArg ENNReal.toReal hev]
  exact ((ENNReal.toReal_mono (toOuterMeasure_ne_top infDist _)
    (infDist.toOuterMeasure.mono hsub_union)).trans
      (toOuterMeasure_toReal_biUnion_finset_le _ _ _)).trans hbound

/-! ### Section 6: Concrete Non-Vacuity Witness (`L = 2, Z = 6, N = 4`) -/

/-- Concrete 3-step witness on `L = 2, Z = 6, N = 4` verifying correctness, obliviousness, and a
non-trivial stash-overflow bound (`5 * (2 / 3 : ℝ) ^ 4 < 1`). -/
theorem pathORAM_witness_L2_Z6_N4 :
    (oramRun (some 6) (initPathORAMState (L := 2) 6 (fun a : Fin 4 => a) (fun a : Fin 4 => a.val))
      ![⟨0, some 42⟩, ⟨0, none⟩, ⟨1, some 99⟩] ![2, 1, 3]).2.1 = ![0, 42, 1] ∧
    ((uniformOfFintype (Fin 4 → Fin (2 ^ 2))).bind fun pm =>
      (uniformOfFintype (Fin 3 → Fin (2 ^ 2))).map fun fr =>
        (oramRun (some 6) (initPathORAMState 6 pm (fun a : Fin 4 => a.val))
          ![⟨0, some 42⟩, ⟨0, none⟩, ⟨1, some 99⟩] fr).1) =
      uniformOfFintype (Fin 3 → Fin (2 ^ 2)) ∧
    ((pathORAMRunDist (L := 2) (N := 4) 6 (fun a : Fin 4 => a.val)
      ![⟨0, some 42⟩, ⟨0, none⟩, ⟨1, some 99⟩]).toOuterMeasure {st | st.stash.length > 4}).toReal <
      1 := by
  refine ⟨?_, pathORAM_accessPattern_oblivious (L := 2)
      (fun pm => (initPathORAMState 6 pm (fun a : Fin 4 => a.val)).tree)
      (fun pm => (initPathORAMState 6 pm (fun a : Fin 4 => a.val)).stash)
      ![⟨0, some 42⟩, ⟨0, none⟩, ⟨1, some 99⟩], ?_⟩
  · rw [(pathORAM_eq_postProcess_infORAM (L := 2) (Z := 6) (fun a : Fin 4 => (a : Fin (2 ^ 2)))
        (fun a : Fin 4 => a.val) ![⟨0, some 42⟩, ⟨0, none⟩, ⟨1, some 99⟩] ![2, 1, 3]).2.1,
      (oramRun_correct (initInfState_invariant (L := 2) (fun a : Fin 4 => (a : Fin (2 ^ 2)))
        (fun a : Fin 4 => a.val)) ![⟨0, some 42⟩, ⟨0, none⟩, ⟨1, some 99⟩] ![2, 1, 3]).1]; decide
  · exact (pathORAM_stash_overflow_bound (L := 2) (N := 4) (Z := 6) (by norm_num) (by norm_num)
      (fun a : Fin 4 => a.val) ![⟨0, some 42⟩, ⟨0, none⟩, ⟨1, some 99⟩] 4).trans_lt (by norm_num)
end PaperLib.InformationTheory.Cryptography.ObliviousRAM

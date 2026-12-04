module

public import PaperLib.Computability.Complexity.PolyDelay.ConflictFreeStep

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialHierarchy

/-!
# Polynomial-Delay and Polynomial-Space Enumeration of Maximal Conflict-Free Subsets

This module formalizes the soundness, state-space bound, and completeness of the polynomial-delay
and polynomial-space enumeration algorithm of Johnson, Yannakakis, and Papadimitriou (1988) for
the family `naiveFamily D.2` of all maximal conflict-free vertex subsets (naive extensions) of a
finite directed graph `D : Digraph.FinDigraph`, building on
`PaperLib.Computability.Complexity.PolyDelay.ConflictFreeStep` strictly under standard Lean axioms
(`0` `sorry`/`axiom`/`native_decide`):

1. **JYP parent–child tree completeness and successor soundness**:
   `PaperLib.Digraph.nextNaiveBits_sound`.
2. **Polynomial-delay, polynomial-space, and output-polynomial time enumeration**:
   `PaperLib.Digraph.enumStateAt_naiveEnumStep_length`,
   `PaperLib.Digraph.hasPolyDelayPolySpaceEnum_naiveFamilyBits`,
   `PaperLib.Digraph.hasPolyDelayPolySpaceEnum_naiveFamily`,
   `PaperLib.Digraph.hasOutputPolyTimeEnum_naiveFamilyBits`,
   `PaperLib.Digraph.hasOutputPolyTimeEnum_naiveFamily`, and the concrete non-vacuity witness
   `PaperLib.Digraph.exists_finDigraph_naiveFamily_nonempty_and_distinct`.

## Main declarations

- `PaperLib.Digraph.nextNaiveBits_sound`, `PaperLib.Digraph.enumStateAt_naiveEnumStep_length`.
- `PaperLib.Digraph.hasPolyDelayPolySpaceEnum_naiveFamilyBits`,
  `PaperLib.Digraph.hasPolyDelayPolySpaceEnum_naiveFamily`,
  `PaperLib.Digraph.hasOutputPolyTimeEnum_naiveFamilyBits`,
  `PaperLib.Digraph.hasOutputPolyTimeEnum_naiveFamily`.
- `PaperLib.Digraph.exists_finDigraph_naiveFamily_nonempty_and_distinct`.
-/

public section

namespace PaperLib.Digraph

open _root_.Digraph _root_.Computability PaperLib.Computability

private lemma mem_decodeFinSetBool_nat {n u : ℕ} {w : List Bool} (hu : u < n) :
    (⟨u, hu⟩ : Fin n) ∈ decodeFinSetBool n w ↔ w.getD u false = true :=
  mem_decodeFinSetBool_iff

private lemma length_iterUnary_extendFromStep (D : FinDigraph) (base : List Bool) (k : ℕ) :
    (iterUnary extendFromStep (fun _ ↦ []) (D, base) k).length = k := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih => simp [iterUnary_succ, extendFromStep_def, ih]

/-! ### 1. Prefix Extension and JYP Parent–Child Tree Structure -/

private lemma extendFromBits_eq_of_isNaive {D : FinDigraph} {w : List Bool}
    (hw : IsNaiveBits D w) : extendFromBits D w = w := by
  have heq : decodeFinSetBool D.1 (extendFromBits D w) = decodeFinSetBool D.1 w :=
    ((maximal_subset_iff.mp hw.2).2
      (isConflictFree_decodeFinSetBool_extendFromBits hw.2.isConflictFree)
      (subset_decodeFinSetBool_extendFromBits D w)).symm
  rw [← encodeFinSetBool_decodeFinSetBool_of_length (length_extendFromBits D w), heq,
    encodeFinSetBool_decodeFinSetBool_of_length hw.1]

private def prefBase (w : List Bool) (n k : ℕ) : List Bool :=
  w.take k ++ List.replicate (n - k) false

private lemma length_prefBase {w : List Bool} {n k : ℕ} (hw : w.length = n) :
    (prefBase w n k).length = n := by simp [prefBase, hw]; omega

private lemma getD_prefBase_of_lt {w : List Bool} {n k j : ℕ} (hw : w.length = n) (hk : k ≤ n)
    (hj : j < k) : (prefBase w n k).getD j false = w.getD j false := by
  have hlt : j < (w.take k).length := by simp [hw]; omega
  simp [prefBase, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
    List.getElem?_take_of_lt hj]

private lemma getD_prefBase_of_ge {w : List Bool} {n k j : ℕ} (hw : w.length = n)
    (hj : k ≤ j) : (prefBase w n k).getD j false = false := by
  have hge : (w.take k).length ≤ j := by simp [hw]; omega
  simp [prefBase, List.getD_eq_getElem?_getD, List.getElem?_append_right hge]

private lemma subset_decodeFinSetBool_prefBase {n : ℕ} {w : List Bool} {k : ℕ}
    (hw : w.length = n) (hk : k ≤ n) :
    decodeFinSetBool n (prefBase w n k) ⊆ decodeFinSetBool n w := by
  intro u hu; rw [mem_decodeFinSetBool_iff] at hu ⊢
  by_cases hlt : u.1 < k
  · rwa [getD_prefBase_of_lt hw hk hlt] at hu
  · rw [getD_prefBase_of_ge hw (Nat.not_lt.mp hlt)] at hu; exact absurd hu Bool.false_ne_true

private lemma subset_prefBase_mono {n : ℕ} {w : List Bool} {k₁ k₂ : ℕ}
    (hw : w.length = n) (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ n) :
    decodeFinSetBool n (prefBase w n k₁) ⊆ decodeFinSetBool n (prefBase w n k₂) := by
  intro u hu; rw [mem_decodeFinSetBool_iff] at hu ⊢
  by_cases hlt : u.1 < k₁
  · rw [getD_prefBase_of_lt hw (hk₁.trans hk₂) hlt] at hu
    rw [getD_prefBase_of_lt hw hk₂ (lt_of_lt_of_le hlt hk₁), hu]
  · rw [getD_prefBase_of_ge hw (Nat.not_lt.mp hlt)] at hu; exact absurd hu Bool.false_ne_true

private lemma prefBase_succ_of_getD_eq_false {w : List Bool} {n k : ℕ}
    (hw : w.length = n) (hk : k < n) (hf : w.getD k false = false) :
    prefBase w n (k + 1) = prefBase w n k := by
  refine List.ext_getElem ((length_prefBase hw).trans (length_prefBase hw).symm) fun i hi₁ hi₂ ↦ ?_
  have h1 := getD_prefBase_of_lt hw (Nat.succ_le_of_lt hk) (j := i)
  have h2 := getD_prefBase_of_ge hw (k := k + 1) (j := i)
  have h3 := getD_prefBase_of_lt hw (Nat.le_of_lt hk) (j := i)
  have h4 := getD_prefBase_of_ge hw (k := k) (j := i)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁,
    List.getElem?_eq_getElem hi₂, Option.getD_some] at h1 h2 h3 h4
  rcases lt_trichotomy i k with hik | rfl | hki
  · rw [h1 (Nat.lt_succ_of_lt hik), h3 hik]
  · rw [h1 (Nat.lt_succ_self i), h4 (le_refl i)]; exact hf
  · rw [h2 (Nat.succ_le_of_lt hki), h4 (Nat.le_of_lt hki)]

private lemma isNaiveBits_prefixExtendBits {D : FinDigraph} {w : List Bool} {k : ℕ}
    (hw : IsNaiveBits D w) (hk : k ≤ D.1) : IsNaiveBits D (prefixExtendBits D w k) := by
  refine ⟨length_extendFromBits D _, isNaive_decodeFinSetBool_extendFromBits ?_⟩
  have hsub := subset_decodeFinSetBool_prefBase hw.1 hk
  exact isConflictFree_iff_forall.mpr fun u hu v hv ↦
    hw.2.isConflictFree.not_adj (hsub hu) (hsub hv)

private lemma prefixExtendBits_zero (D : FinDigraph) (w : List Bool) :
    prefixExtendBits D w 0 = firstNaiveBits D := by simp [prefixExtendBits_def, firstNaiveBits_def]

private lemma prefixExtendBits_self {D : FinDigraph} {w : List Bool} (hw : IsNaiveBits D w) :
    prefixExtendBits D w D.1 = w := by
  have hpb : prefBase w D.1 D.1 = w := by simp [prefBase, hw.1]
  change extendFromBits D (prefBase w D.1 D.1) = w; rw [hpb, extendFromBits_eq_of_isNaive hw]

private lemma not_adj_of_isNaive_getD {D : FinDigraph} {w : List Bool} (hw : IsNaiveBits D w)
    {u v : ℕ} (hu : u < D.1) (hv : v < D.1)
    (hwu : w.getD u false = true) (hwv : w.getD v false = true) :
    finDigraphAdjBool D u v = false :=
  (finDigraphAdjBool_eq_false_iff ⟨u, hu⟩ ⟨v, hv⟩).mpr fun hadj ↦
    hw.2.isConflictFree.not_adj ((mem_decodeFinSetBool_nat hu).mpr hwu)
      ((mem_decodeFinSetBool_nat hv).mpr hwv) hadj

private lemma eq_of_isNaive_of_subset_extendFromBits {D : FinDigraph} {p B₁ B₂ : List Bool}
    (hp : IsNaiveBits D p) (hp_ext : p = extendFromBits D B₁)
    (h12 : decodeFinSetBool D.1 B₁ ⊆ decodeFinSetBool D.1 B₂)
    (h2p : decodeFinSetBool D.1 B₂ ⊆ decodeFinSetBool D.1 p) : p = extendFromBits D B₂ := by
  let w := extendFromBits D B₂; suffices hbits : ∀ j < D.1, p.getD j false = w.getD j false by
    refine List.ext_getElem (hp.1.trans (length_extendFromBits D B₂).symm) fun j hj₁ hj₂ ↦ ?_
    have hj : j < D.1 := by simpa [hp.1] using hj₁
    have h1 : p[j] = p.getD j false := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁]
    have h2 : (extendFromBits D B₂)[j] = w.getD j false := by
      simp [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₂]
    rw [h1, h2]; exact hbits j hj
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj; have hpj : p.getD j false =
        if B₁.getD j false then true else canAddVertexWithBase D p B₁ j := by
      have h := getD_extendFromBits (D := D) (base := B₁) hj; rwa [← hp_ext] at h
    have hwj : w.getD j false = if B₂.getD j false then true else canAddVertexWithBase D w B₂ j :=
      getD_extendFromBits (D := D) (base := B₂) hj
    by_cases hb2 : B₂.getD j false = true
    · have hp_true : p.getD j false = true :=
        (mem_decodeFinSetBool_nat hj).mp (h2p ((mem_decodeFinSetBool_nat hj).mpr hb2))
      rw [hp_true, hwj, hb2]; rfl
    · have hb2f : B₂.getD j false = false := Bool.eq_false_iff.mpr hb2
      have hb1f : B₁.getD j false = false := Bool.eq_false_iff.mpr fun hb1 ↦
        hb2 ((mem_decodeFinSetBool_nat hj).mp (h12 ((mem_decodeFinSetBool_nat hj).mpr hb1)))
      rw [hpj, hwj, hb1f, hb2f]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hcan : canAddVertexWithBase D w B₂ j = true
      · rw [hcan]; rw [canAddVertexWithBase_eq_true_iff] at hcan ⊢
        refine ⟨hcan.1, fun i hij hpi ↦ hcan.2.1 i hij (by rwa [← ih i hij (Nat.lt_trans hij hj)]),
          fun m hm hm1 ↦ hcan.2.2 m hm
            ((mem_decodeFinSetBool_nat hm).mp (h12 ((mem_decodeFinSetBool_nat hm).mpr hm1)))⟩
      · have hcanf : canAddVertexWithBase D w B₂ j = false := Bool.eq_false_iff.mpr hcan
        rw [hcanf]; refine Bool.eq_false_iff.mpr fun hcanp ↦ ?_
        have hpt : p.getD j false = true := by rw [hpj, hb1f]; simp [hcanp]
        rw [canAddVertexWithBase_eq_false_iff] at hcanf
        rcases hcanf with hdiag | ⟨i, hij, hwi, hiadj⟩ | ⟨m, hm, hm2, hmadj⟩
        · exact absurd (not_adj_of_isNaive_getD hp hj hj hpt hpt) (by simp [hdiag])
        · have hijD := Nat.lt_trans hij hj
          have hpi : p.getD i false = true := by rw [ih i hij hijD]; exact hwi
          rcases hiadj with h1 | h2
          · exact absurd (not_adj_of_isNaive_getD hp hijD hj hpi hpt) (by simp [h1])
          · exact absurd (not_adj_of_isNaive_getD hp hj hijD hpt hpi) (by simp [h2])
        · have hpm : p.getD m false = true :=
            (mem_decodeFinSetBool_nat hm).mp (h2p ((mem_decodeFinSetBool_nat hm).mpr hm2))
          rcases hmadj with h1 | h2
          · exact absurd (not_adj_of_isNaive_getD hp hm hj hpm hpt) (by simp [h1])
          · exact absurd (not_adj_of_isNaive_getD hp hj hm hpt hpm) (by simp [h2])


private lemma bitsToNatMSB_lt_two_pow : ∀ w : List Bool, bitsToNatMSB w < 2 ^ w.length
  | [] => by simp [bitsToNatMSB_nil]
  | b :: bs => by
    have ih := bitsToNatMSB_lt_two_pow bs; cases b <;> simp [bitsToNatMSB_cons, pow_succ'] <;> omega

private lemma bitsToNatMSB_injective_of_length_eq : ∀ {w₁ w₂ : List Bool} {n : ℕ},
      w₁.length = n → w₂.length = n → bitsToNatMSB w₁ = bitsToNatMSB w₂ → w₁ = w₂
  | [], [], _, _, _, _ => rfl
  | b₁ :: bs₁, b₂ :: bs₂, n + 1, h₁, h₂, heq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h₁ h₂
    have hb₁ := bitsToNatMSB_lt_two_pow bs₁; have hb₂ := bitsToNatMSB_lt_two_pow bs₂
    rw [h₁] at hb₁; rw [h₂] at hb₂; simp only [bitsToNatMSB_cons, h₁, h₂] at heq
    cases b₁ <;> cases b₂ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, one_mul] at heq
    · exact congrArg (false :: ·) (bitsToNatMSB_injective_of_length_eq h₁ h₂ (by omega))
    · omega
    · omega
    · exact congrArg (true :: ·) (bitsToNatMSB_injective_of_length_eq h₁ h₂ (by omega))

private lemma parentScan_spec (D : FinDigraph) (w : List Bool) (m : ℕ) :
    ((∀ k < m, prefixExtendBits D w k = prefixExtendBits D w (k + 1)) ∧
      iterUnary parentScanStep (fun _ ↦ []) (D, w) m = []) ∨ (∃ v < m,
      prefixExtendBits D w v ≠ prefixExtendBits D w (v + 1) ∧
      (∀ k, v < k → k < m → prefixExtendBits D w k = prefixExtendBits D w (k + 1)) ∧
      iterUnary parentScanStep (fun _ ↦ []) (D, w) m =
        true :: (List.replicate v false ++ prefixExtendBits D w v)) := by
  induction m with
  | zero => exact .inl ⟨fun _ hk ↦ by omega, by simp [iterUnary_zero]⟩
  | succ m ih =>
    rw [iterUnary_succ]; simp only [parentScanStep_def]
    by_cases heq : prefixExtendBits D w m = prefixExtendBits D w (m + 1)
    · simp only [heq, decide_true, ↓reduceIte]
      rcases ih with ⟨hall, hacc⟩ | ⟨v, hvm, hne, hall, hacc⟩
      · refine .inl ⟨fun k hk ↦ ?_, hacc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hall k hlt
        · exact heq
      · refine .inr ⟨v, Nat.lt_succ_of_lt hvm, hne, fun k hvk hkm ↦ ?_, hacc⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
        · exact hall k hvk hlt
        · exact heq
    · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact .inr ⟨m, Nat.lt_succ_self m, heq, fun _ h1 h2 ↦ by omega, rfl⟩

private lemma parentOf_firstNaiveBits (D : FinDigraph) :
    parentOf D (firstNaiveBits D) = none := by
  rcases parentScan_spec D (firstNaiveBits D) D.1 with ⟨_, hraw0⟩ | ⟨v', hv', hne', _, _⟩
  · simp [parentOf_def, parentIsSome_def, parentRaw_def, hraw0]
  · exfalso
    have hn0 : IsNaiveBits D (firstNaiveBits D) :=
      ⟨length_firstNaiveBits D, isNaive_decodeFinSetBool_firstNaiveBits D⟩
    have h0 := eq_of_isNaive_of_subset_extendFromBits hn0 rfl
      (by intro u hu; simp [List.getD_eq_getElem?_getD, u.2] at hu)
      (subset_decodeFinSetBool_prefBase (length_firstNaiveBits D) (Nat.le_of_lt hv'))
    have h1 := eq_of_isNaive_of_subset_extendFromBits hn0 rfl
      (by intro u hu; simp [List.getD_eq_getElem?_getD, u.2] at hu)
      (subset_decodeFinSetBool_prefBase (length_firstNaiveBits D) (Nat.succ_le_of_lt hv'))
    exact hne' (h0.symm.trans h1)

private lemma parentOf_eq_none_iff {D : FinDigraph} {w : List Bool} (hw : IsNaiveBits D w) :
    parentOf D w = none ↔ w = firstNaiveBits D := by
  rcases parentScan_spec D w D.1 with ⟨hall, hraw⟩ | ⟨v, _, _, _, hraw⟩
  · have hnone : parentOf D w = none := by
      simp [parentOf_def, parentIsSome_def, parentRaw_def, hraw]
    have ht : ∀ k ≤ D.1, prefixExtendBits D w k = firstNaiveBits D := by
      intro k hk; induction k with
      | zero => exact prefixExtendBits_zero D w
      | succ k ih => rw [← hall k hk, ih (Nat.le_of_lt hk)]
    have hw0 : w = firstNaiveBits D := by rw [← prefixExtendBits_self hw, ht D.1 (le_refl _)]
    exact ⟨fun _ ↦ hw0, fun _ ↦ hnone⟩
  · have hlen : (parentRaw D w).length = D.1 + v + 1 := by
      change (iterUnary parentScanStep (fun _ ↦ []) (D, w) D.1).length = _; rw [hraw]
      simp only [List.length_cons, List.length_append, List.length_replicate,
        prefixExtendBits_def, length_extendFromBits]; omega
    have hne_none : parentOf D w ≠ none := by simp [parentOf_def, parentIsSome_def, hlen]
    refine ⟨fun h ↦ absurd h hne_none, fun h ↦ ?_⟩
    subst h; exact absurd (parentOf_firstNaiveBits D) hne_none

private lemma parentOf_eq_some {D : FinDigraph} {w p : List Bool} {v : ℕ}
    (hw : IsNaiveBits D w) (hpar : parentOf D w = some (p, v)) :
    v < D.1 ∧ IsNaiveBits D p ∧ childCandidateBits D p v = w ∧
    (∀ pp vp, parentOf D p = some (pp, vp) → vp < v) ∧
    finDigraphAdjBool D v v = false ∧ p.getD v false = false := by
  rcases parentScan_spec D w D.1 with ⟨_, hraw⟩ | ⟨v₀, hv₀, hne, hall, hraw⟩
  · simp [parentOf_def, parentIsSome_def, parentRaw_def, hraw] at hpar
  · have hlen : (parentRaw D w).length = D.1 + v₀ + 1 := by
      change (iterUnary parentScanStep (fun _ ↦ []) (D, w) D.1).length = _; rw [hraw]
      simp only [List.length_cons, List.length_append, List.length_replicate,
        prefixExtendBits_def, length_extendFromBits]; omega
    have hsome : parentIsSome D w = true := by simp [parentIsSome_def, hlen]
    have hidx : parentIdx D w = v₀ := by simp [parentIdx_def, hlen]
    have hbits : parentBits D w = prefixExtendBits D w v₀ := by
      have hp_len : (prefixExtendBits D w v₀).length = D.1 := length_extendFromBits D _
      change (((iterUnary parentScanStep (fun _ ↦ []) (D, w) D.1).reverse).take D.1).reverse = _
      rw [hraw, List.reverse_cons, List.reverse_append, List.append_assoc,
        List.take_left' (by simp [hp_len]), List.reverse_reverse]
    simp only [parentOf_def, hsome, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, hbits,
      hidx] at hpar
    rcases hpar with ⟨rfl, rfl⟩
    have hp_naive : IsNaiveBits D (prefixExtendBits D w v₀) :=
      isNaiveBits_prefixExtendBits hw (Nat.le_of_lt hv₀)
    have ht_succ : ∀ d, v₀ + 1 + d ≤ D.1 →
        prefixExtendBits D w (v₀ + 1 + d) = prefixExtendBits D w (v₀ + 1) := by
      intro d hd; induction d with
      | zero => rfl
      | succ d ih => rw [← Nat.add_assoc, ← hall (v₀ + 1 + d) (by omega) (by omega), ih (by omega)]
    have hw_succ : prefixExtendBits D w (v₀ + 1) = w := by
      have h := ht_succ (D.1 - (v₀ + 1)) (by omega)
      rw [show v₀ + 1 + (D.1 - (v₀ + 1)) = D.1 by omega, prefixExtendBits_self hw] at h
      exact h.symm
    have hwv : w.getD v₀ false = true := by
      by_contra hnf; apply hne
      change extendFromBits D (prefBase w D.1 v₀) = extendFromBits D (prefBase w D.1 (v₀ + 1))
      rw [prefBase_succ_of_getD_eq_false hw.1 hv₀ (Bool.eq_false_iff.mpr hnf)]
    have hpref_in_p : ∀ {u : ℕ}, u < D.1 →
        (prefBase w D.1 v₀).getD u false = true → (prefixExtendBits D w v₀).getD u false = true :=
      fun hu hbu ↦ (mem_decodeFinSetBool_nat hu).mp
        (subset_decodeFinSetBool_extendFromBits D _ ((mem_decodeFinSetBool_nat hu).mpr hbu))
    have hpv : (prefixExtendBits D w v₀).getD v₀ false = false := by
      by_contra hnt
      have hpvt : (prefixExtendBits D w v₀).getD v₀ false = true := (Bool.not_eq_false _).mp hnt
      have hsub_v1 : decodeFinSetBool D.1 (prefBase w D.1 (v₀ + 1)) ⊆
          decodeFinSetBool D.1 (prefixExtendBits D w v₀) := by
        intro u hu; rw [mem_decodeFinSetBool_iff] at hu ⊢
        by_cases huv : u.1 = v₀
        · rwa [huv]
        · have hlt : u.1 < v₀ := by
            by_contra hge
            rw [getD_prefBase_of_ge hw.1 (by omega)] at hu; exact Bool.false_ne_true hu
          rw [getD_prefBase_of_lt hw.1 (Nat.succ_le_of_lt hv₀) (Nat.lt_succ_of_lt hlt)] at hu
          exact hpref_in_p u.2 (by rw [getD_prefBase_of_lt hw.1 (Nat.le_of_lt hv₀) hlt]; exact hu)
      have heq_pw : prefixExtendBits D w v₀ = prefixExtendBits D w (v₀ + 1) :=
        eq_of_isNaive_of_subset_extendFromBits hp_naive rfl
          (subset_prefBase_mono hw.1 (Nat.le_succ v₀) (Nat.succ_le_of_lt hv₀)) hsub_v1
      exact hne heq_pw
    have hdiag : finDigraphAdjBool D v₀ v₀ = false := not_adj_of_isNaive_getD hw hv₀ hv₀ hwv hwv
    have hcb : childBaseBits D (prefixExtendBits D w v₀) v₀ = prefBase w D.1 (v₀ + 1) := by
      refine List.ext_getElem
        ((length_childBaseBits D _ v₀).trans (length_prefBase hw.1).symm) fun j hj₁ hj₂ ↦ ?_
      have hj : j < D.1 := by simpa [length_childBaseBits] using hj₁
      have hg1 : (childBaseBits D (prefixExtendBits D w v₀) v₀).getD j false =
          (decide (j = v₀) || (decide (j < v₀) && (prefixExtendBits D w v₀).getD j false &&
            !(finDigraphAdjBool D v₀ j) && !(finDigraphAdjBool D j v₀))) := by
        simp [childBaseBits_def, List.getD_eq_getElem?_getD, hj]
      have hg2 : (prefBase w D.1 (v₀ + 1)).getD j false =
          (childBaseBits D (prefixExtendBits D w v₀) v₀).getD j false := by
        rw [hg1]
        rcases lt_trichotomy j v₀ with hjv | rfl | hvj
        · rw [getD_prefBase_of_lt hw.1 (Nat.succ_le_of_lt hv₀) (Nat.lt_succ_of_lt hjv)]
          simp only [decide_eq_false (Nat.ne_of_lt hjv), Bool.false_or, decide_eq_true hjv,
            Bool.true_and]
          by_cases hwj : w.getD j false = true
          · have hpj := hpref_in_p hj
              (by rw [getD_prefBase_of_lt hw.1 (Nat.le_of_lt hv₀) hjv]; exact hwj)
            rw [hwj, hpj, not_adj_of_isNaive_getD hw hv₀ hj hwv hwj,
              not_adj_of_isNaive_getD hw hj hv₀ hwj hwv]; rfl
          · have hwjf : w.getD j false = false := Bool.eq_false_iff.mpr hwj; rw [hwjf]; symm
            by_cases hpj : (prefixExtendBits D w v₀).getD j false = true
            · by_contra hnt
              have hnt' : finDigraphAdjBool D v₀ j = false ∧ finDigraphAdjBool D j v₀ = false := by
                have ht : ((prefixExtendBits D w v₀).getD j false &&
                    !(finDigraphAdjBool D v₀ j) && !(finDigraphAdjBool D j v₀)) = true :=
                  Bool.eq_true_of_not_eq_false hnt
                simp only [hpj, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at ht
                exact ht
              have hcan_w : canAddVertexWithBase D (extendFromBits D (prefBase w D.1 (v₀ + 1)))
                  (prefBase w D.1 (v₀ + 1)) j = true := by
                change canAddVertexWithBase D (prefixExtendBits D w (v₀ + 1))
                  (prefBase w D.1 (v₀ + 1)) j = true
                rw [hw_succ, canAddVertexWithBase_eq_true_iff]
                refine ⟨not_adj_of_isNaive_getD hp_naive hj hj hpj hpj, ?_, ?_⟩
                · intro i hij hwi; have hijD := Nat.lt_trans hij hj; have hpi := hpref_in_p hijD
                    (by rw [getD_prefBase_of_lt hw.1 (Nat.le_of_lt hv₀) (Nat.lt_trans hij hjv)]
                        exact hwi)
                  exact ⟨not_adj_of_isNaive_getD hp_naive hijD hj hpi hpj,
                    not_adj_of_isNaive_getD hp_naive hj hijD hpj hpi⟩
                · intro m hm hbm
                  rcases lt_trichotomy m v₀ with hmv | rfl | hvm
                  · rw [getD_prefBase_of_lt hw.1 (Nat.succ_le_of_lt hv₀) (Nat.lt_succ_of_lt hmv)]
                      at hbm
                    have hpm := hpref_in_p hm
                      (by rw [getD_prefBase_of_lt hw.1 (Nat.le_of_lt hv₀) hmv]; exact hbm)
                    exact ⟨not_adj_of_isNaive_getD hp_naive hm hj hpm hpj,
                      not_adj_of_isNaive_getD hp_naive hj hm hpj hpm⟩
                  · exact hnt'
                  · rw [getD_prefBase_of_ge hw.1 (by omega)] at hbm
                    exact absurd hbm Bool.false_ne_true
              have hwj_true : w.getD j false = true := by
                rw [← hw_succ]
                change (extendFromBits D (prefBase w D.1 (v₀ + 1))).getD j false = true
                rw [getD_extendFromBits hj,
                  getD_prefBase_of_lt hw.1 (Nat.succ_le_of_lt hv₀) (Nat.lt_succ_of_lt hjv), hwjf]
                simp only [Bool.false_eq_true, ↓reduceIte]; exact hcan_w
              exact Bool.false_ne_true (hwjf.symm.trans hwj_true)
            · rw [Bool.eq_false_iff.mpr hpj]; simp
        · rw [getD_prefBase_of_lt hw.1 (Nat.succ_le_of_lt hv₀) (Nat.lt_succ_self j), hwv]; simp
        · rw [getD_prefBase_of_ge hw.1 (Nat.succ_le_of_lt hvj)]
          simp [Nat.ne_of_gt hvj, Nat.not_lt.mpr (Nat.le_of_lt hvj)]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁,
        List.getElem?_eq_getElem hj₂] using hg2.symm
    have hcand : childCandidateBits D (prefixExtendBits D w v₀) v₀ = w := by
      rw [childCandidateBits_def, hcb]; exact hw_succ
    have hanc : ∀ pp vp, parentOf D (prefixExtendBits D w v₀) = some (pp, vp) → vp < v₀ := by
      intro pp vp hpp; by_contra hge; have hv_le : v₀ ≤ vp := Nat.not_lt.mp hge
      rcases parentScan_spec D (prefixExtendBits D w v₀) D.1 with ⟨_, hr⟩ | ⟨vp', hvp', hne', _, hr⟩
      · simp [parentOf_def, parentIsSome_def, parentRaw_def, hr] at hpp
      · have hl : (parentRaw D (prefixExtendBits D w v₀)).length = D.1 + vp' + 1 := by
          change (iterUnary parentScanStep (fun _ ↦ []) _ D.1).length = _; rw [hr]
          simp only [List.length_cons, List.length_append, List.length_replicate,
            prefixExtendBits_def, length_extendFromBits]; omega
        have hs : parentIsSome D (prefixExtendBits D w v₀) = true := by simp [parentIsSome_def, hl]
        have hi : parentIdx D (prefixExtendBits D w v₀) = vp' := by simp [parentIdx_def, hl]
        simp only [parentOf_def, hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, hi] at hpp
        rcases hpp with ⟨_, rfl⟩
        have hsub_vp : ∀ k, v₀ ≤ k → k ≤ D.1 →
            decodeFinSetBool D.1 (List.take v₀ w ++ List.replicate (D.1 - v₀) false) ⊆
              decodeFinSetBool D.1
                (List.take k (prefixExtendBits D w v₀) ++ List.replicate (D.1 - k) false) := by
          intro k hvk hkD u hu; change u ∈ decodeFinSetBool D.1 (prefBase w D.1 v₀) at hu
          change u ∈ decodeFinSetBool D.1 (prefBase (prefixExtendBits D w v₀) D.1 k)
          rw [mem_decodeFinSetBool_iff] at hu ⊢
          have huv : u.1 < v₀ := by
            by_contra hge
            rw [getD_prefBase_of_ge hw.1 (Nat.not_lt.mp hge)] at hu
            exact absurd hu Bool.false_ne_true
          rw [getD_prefBase_of_lt hp_naive.1 hkD (lt_of_lt_of_le huv hvk)]
          exact hpref_in_p u.2 hu
        have heq1 : prefixExtendBits D w v₀ = prefixExtendBits D (prefixExtendBits D w v₀) vp' :=
          eq_of_isNaive_of_subset_extendFromBits hp_naive rfl
            (hsub_vp vp' hv_le (Nat.le_of_lt hvp'))
            (subset_decodeFinSetBool_prefBase hp_naive.1 (Nat.le_of_lt hvp'))
        have heq2 : prefixExtendBits D w v₀ =
            prefixExtendBits D (prefixExtendBits D w v₀) (vp' + 1) :=
          eq_of_isNaive_of_subset_extendFromBits hp_naive rfl
            (hsub_vp (vp' + 1) (Nat.le_succ_of_le hv_le) (Nat.succ_le_of_lt hvp'))
            (subset_decodeFinSetBool_prefBase hp_naive.1 (Nat.succ_le_of_lt hvp'))
        exact hne' (heq1.symm.trans heq2)
    exact ⟨hv₀, hp_naive, hcand, hanc, hdiag, hpv⟩

private noncomputable def jypDepth (D : FinDigraph) (w : List Bool) : ℕ :=
  match parentOf D w with | none => 0 | some (_, v) => v + 1

private lemma jypDepth_le {D : FinDigraph} {w : List Bool} (hw : IsNaiveBits D w) :
    jypDepth D w ≤ D.1 := by
  cases hp : parentOf D w with
  | none => simp [jypDepth, hp]
  | some q => obtain ⟨hv, _, _, _, _, _⟩ := parentOf_eq_some hw hp; simp [jypDepth, hp]; omega

private lemma jypDepth_lt_of_parentOf {D : FinDigraph} {w p : List Bool} {v : ℕ}
    (hw : IsNaiveBits D w) (hp : parentOf D w = some (p, v)) : jypDepth D p < jypDepth D w := by
  obtain ⟨_, _, _, hanc, _, _⟩ := parentOf_eq_some hw hp; simp only [jypDepth, hp]
  cases hpp : parentOf D p with | none => simp | some q => have := hanc q.1 q.2 hpp; simp; omega

private lemma isNaiveBits_childCandidateBits {D : FinDigraph} {w : List Bool} {v : ℕ}
    (hw : IsNaiveBits D w) (hv : v < D.1) (hdiag : finDigraphAdjBool D v v = false) :
    IsNaiveBits D (childCandidateBits D w v) := by
  refine ⟨length_extendFromBits D _, isNaive_decodeFinSetBool_extendFromBits ?_⟩
  rw [isConflictFree_iff_forall]; intro a ha b hb hadj; rw [mem_decodeFinSetBool_iff] at ha hb
  have hga : (childBaseBits D w v).getD a.1 false =
      (decide (a.1 = v) || (decide (a.1 < v) && w.getD a.1 false &&
        !(finDigraphAdjBool D v a.1) && !(finDigraphAdjBool D a.1 v))) := by
    simp [childBaseBits_def, List.getD_eq_getElem?_getD, a.2]
  have hgb : (childBaseBits D w v).getD b.1 false =
      (decide (b.1 = v) || (decide (b.1 < v) && w.getD b.1 false &&
        !(finDigraphAdjBool D v b.1) && !(finDigraphAdjBool D b.1 v))) := by
    simp [childBaseBits_def, List.getD_eq_getElem?_getD, b.2]
  rw [hga] at ha; rw [hgb] at hb
  by_cases hav : a.1 = v <;> by_cases hbv : b.1 = v
  · obtain rfl : a = ⟨v, hv⟩ := Fin.ext hav; obtain rfl : b = ⟨v, hv⟩ := Fin.ext hbv
    exact (finDigraphAdjBool_eq_false_iff ⟨v, hv⟩ ⟨v, hv⟩).mp hdiag hadj
  · obtain rfl : a = ⟨v, hv⟩ := Fin.ext hav
    simp only [decide_eq_false hbv, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hb
    exact (finDigraphAdjBool_eq_false_iff ⟨v, hv⟩ b).mp hb.1.2 hadj
  · obtain rfl : b = ⟨v, hv⟩ := Fin.ext hbv
    simp only [decide_eq_false hav, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at ha
    exact (finDigraphAdjBool_eq_false_iff a ⟨v, hv⟩).mp ha.2 hadj
  · simp only [decide_eq_false hav, Bool.false_or, Bool.and_eq_true] at ha
    simp only [decide_eq_false hbv, Bool.false_or, Bool.and_eq_true] at hb
    exact hw.2.isConflictFree.not_adj ((mem_decodeFinSetBool_iff (u := a)).mpr ha.1.1.2)
      ((mem_decodeFinSetBool_iff (u := b)).mpr hb.1.1.2) hadj

private lemma firstChildScan_spec (D : FinDigraph) (w : List Bool) (lower m : ℕ) :
    ((∀ k < m, lower ≤ k → isValidChild D w k = false) ∧
      iterUnary firstChildScanStep (fun _ ↦ []) ((D, w), lower) m = []) ∨
    (∃ v < m, lower ≤ v ∧ isValidChild D w v = true ∧
      (∀ k < v, lower ≤ k → isValidChild D w k = false) ∧
      iterUnary firstChildScanStep (fun _ ↦ []) ((D, w), lower) m =
        true :: List.replicate v false) := by
  induction m with
  | zero => exact .inl ⟨fun _ hk ↦ by omega, by simp [iterUnary_zero]⟩
  | succ m ih =>
    rw [iterUnary_succ]; simp only [firstChildScanStep_def]
    rcases ih with ⟨hall, hacc⟩ | ⟨v, hvm, hlv, hval, hall, hacc⟩
    · rw [hacc]; simp only [List.headD_nil, Bool.false_eq_true, ↓reduceIte]
      by_cases hc : lower ≤ m ∧ isValidChild D w m = true
      · simp only [hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte]
        exact .inr ⟨m, Nat.lt_succ_self m, hc.1, hc.2, hall, rfl⟩
      · have hcond : (decide (lower ≤ m) && isValidChild D w m) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases hlm : lower ≤ m
          · exact .inr (Bool.eq_false_iff.mpr fun hv ↦ hc ⟨hlm, hv⟩)
          · exact .inl hlm
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        refine .inl ⟨fun k hk hlk ↦ ?_, trivial⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hall k hlt hlk
        · exact Bool.eq_false_iff.mpr fun hv ↦ hc ⟨hlk, hv⟩
    · rw [hacc]; simp only [List.headD_cons, ↓reduceIte]
      exact .inr ⟨v, Nat.lt_succ_of_lt hvm, hlv, hval, hall, rfl⟩

private lemma firstValidChildAfter_eq_none_iff {D : FinDigraph} {w : List Bool} {lower : ℕ} :
    firstValidChildAfter D w lower = none ↔ ∀ v < D.1, lower ≤ v → isValidChild D w v = false := by
  rcases firstChildScan_spec D w lower D.1 with ⟨hall, hraw⟩ | ⟨v, hv, hlv, hval, _, hraw⟩
  · simpa [firstValidChildAfter_def, firstChildIsSome_def, firstChildRaw_def, hraw] using hall
  · have hsome : firstChildIsSome D w lower = true := by
      simp [firstChildIsSome_def, firstChildRaw_def, hraw]
    simp only [firstValidChildAfter_def, hsome, ↓reduceIte, reduceCtorEq, false_iff, not_forall]
    exact ⟨v, hv, hlv, by simp [hval]⟩

private lemma firstValidChildAfter_eq_some_iff {D : FinDigraph} {w : List Bool} {lower v : ℕ} :
    firstValidChildAfter D w lower = some v ↔ v < D.1 ∧ lower ≤ v ∧ isValidChild D w v = true ∧
      ∀ k < v, lower ≤ k → isValidChild D w k = false := by
  rcases firstChildScan_spec D w lower D.1 with ⟨hall, hraw⟩ | ⟨v₀, hv₀, hlv₀, hval₀, hall₀, hraw⟩
  · simp only [firstValidChildAfter_def, firstChildIsSome_def, firstChildRaw_def, hraw,
      List.headD_nil, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨hv, hlv, hval, _⟩; exact absurd (hall v hv hlv) (by simp [hval])
  · have hsome : firstChildIsSome D w lower = true := by
      simp [firstChildIsSome_def, firstChildRaw_def, hraw]
    have hidx : firstChildIdx D w lower = v₀ := by simp [firstChildIdx_def, firstChildRaw_def, hraw]
    simp only [firstValidChildAfter_def, hsome, ↓reduceIte, hidx, Option.some.injEq]
    refine ⟨fun h ↦ h ▸ ⟨hv₀, hlv₀, hval₀, hall₀⟩, fun ⟨_, hlv, hval, hall⟩ ↦ ?_⟩
    rcases lt_trichotomy v v₀ with hlt | rfl | hgt
    · exact absurd (hall₀ v hlt hlv) (by simp [hval])
    · rfl
    · exact absurd (hall v₀ hgt hlv₀) (by simp [hval₀])

private inductive AncestorEdge (D : FinDigraph) : List Bool → List Bool → ℕ → Prop
  | immediate {cur par idx} : parentOf D cur = some (par, idx) → AncestorEdge D cur par idx
  | step {cur mid idx₀ par idx} :
      parentOf D cur = some (mid, idx₀) → AncestorEdge D mid par idx → AncestorEdge D cur par idx

private lemma ancestorEdge_isNaive {D : FinDigraph} {cur par : List Bool} {idx : ℕ}
    (hcur : IsNaiveBits D cur) (hanc : AncestorEdge D cur par idx) :
    IsNaiveBits D par ∧ idx < D.1 := by
  induction hanc with
  | immediate hpar => obtain ⟨hv, hp, _, _, _, _⟩ := parentOf_eq_some hcur hpar; exact ⟨hp, hv⟩
  | step hmid _ ih => obtain ⟨_, hm, _, _, _, _⟩ := parentOf_eq_some hcur hmid; exact ih hm

private lemma iterUnary_climbStep_const (D : FinDigraph) (cur : List Bool)
    (f : FinDigraph × List Bool → List Bool)
    (hfix : climbStep (((D, cur), 0), f (D, cur)) = f (D, cur)) (k : ℕ) :
    iterUnary climbStep f (D, cur) k = f (D, cur) := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih => rw [iterUnary_succ, ih]; exact hfix

private lemma iterUnary_climbStep_init (D : FinDigraph) (cur : List Bool) (k : ℕ) :
    iterUnary climbStep (fun q ↦ false :: q.2) (D, cur) k =
      iterUnary climbStep (fun _ ↦ false :: cur) (D, cur) k := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih => rw [iterUnary_succ, iterUnary_succ, ih]

private lemma iterUnary_climbStep_shift (D : FinDigraph) (cur st : List Bool) (k : ℕ) :
    iterUnary climbStep (fun _ ↦ st) (D, cur) (k + 1) =
      iterUnary climbStep (fun _ ↦ climbStep (((D, cur), 0), st)) (D, cur) k := by
  induction k with
  | zero => simp [iterUnary_zero, iterUnary_succ]
  | succ k ih => rw [iterUnary_succ, ih]; simp [iterUnary_succ, climbStep_def]

private lemma climb_spec (D : FinDigraph) (bound steps : ℕ) (hbs : bound ≤ steps) :
    ∀ cur : List Bool, IsNaiveBits D cur →
      (∀ pp vp, parentOf D cur = some (pp, vp) → vp < bound) →
      (∃ par idx v₁, AncestorEdge D cur par idx ∧ firstValidChildAfter D par (idx + 1) = some v₁ ∧
          iterUnary climbStep (fun q ↦ false :: q.2) (D, cur) steps =
            true :: childCandidateBits D par v₁) ∨
      ((∀ par idx, AncestorEdge D cur par idx → firstValidChildAfter D par (idx + 1) = none) ∧
        (iterUnary climbStep (fun q ↦ false :: q.2) (D, cur) steps).headD false = false) := by
  induction bound generalizing steps with
  | zero =>
    intro cur _ hbd
    have hnone : parentOf D cur = none := by
      cases hp : parentOf D cur with
      | none => rfl
      | some q => exact absurd (hbd q.1 q.2 hp) (Nat.not_lt_zero _)
    have hps : parentIsSome D cur = false := by
      by_contra hnt; simp [parentOf_def, (Bool.not_eq_false _).mp hnt] at hnone
    have hfix : climbStep (((D, cur), 0), false :: cur) = false :: cur := by
      simp only [climbStep_def]; simp [hps]
    refine .inr ⟨fun par idx hanc ↦ ?_,
      by rw [iterUnary_climbStep_const D cur (fun q ↦ false :: q.2) hfix]; rfl⟩
    cases hanc with
    | immediate hpar => rw [hnone] at hpar; cases hpar
    | step hm _ => rw [hnone] at hm; cases hm
  | succ b ih =>
    intro cur hcur hbd; obtain ⟨steps', rfl⟩ := Nat.exists_eq_add_of_le hbs
    rw [Nat.add_right_comm b 1 steps', iterUnary_climbStep_init, iterUnary_climbStep_shift]
    simp only [climbStep_def]
    simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
    cases hp : parentOf D cur with
    | none =>
      have hps : parentIsSome D cur = false := by
        by_contra hnt; simp [parentOf_def, (Bool.not_eq_false _).mp hnt] at hp
      simp only [hps, Bool.false_eq_true, ↓reduceIte]
      have hfix : climbStep (((D, cur), 0), false :: cur) = false :: cur := by
        simp only [climbStep_def]; simp [hps]
      refine .inr ⟨fun par idx hanc ↦ ?_,
        by rw [iterUnary_climbStep_const D cur (fun _ ↦ false :: cur) hfix]; rfl⟩
      cases hanc with
      | immediate hpar => rw [hp] at hpar; cases hpar
      | step hm _ => rw [hp] at hm; cases hm
    | some q =>
      rcases q with ⟨mid, idx₀⟩
      have hps : parentIsSome D cur = true := by
        by_contra hnf; simp [parentOf_def, Bool.eq_false_iff.mpr hnf] at hp
      have hp_eq := hp
      simp only [parentOf_def, hps, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp_eq
      rcases hp_eq with ⟨hmid_eq, hidx_eq⟩
      simp only [hps, ↓reduceIte, hmid_eq, hidx_eq]
      obtain ⟨_, hmid_naive, _, hmid_anc, _, _⟩ := parentOf_eq_some hcur hp
      have hidx_lt : idx₀ < b + 1 := hbd mid idx₀ hp
      by_cases hfc : firstChildIsSome D mid (idx₀ + 1) = true
      · simp only [hfc, ↓reduceIte]
        have hfix : climbStep (((D, cur), 0),
            true :: childCandidateBits D mid (firstChildIdx D mid (idx₀ + 1))) =
            true :: childCandidateBits D mid (firstChildIdx D mid (idx₀ + 1)) := by
          simp only [climbStep_def]; simp
        rw [iterUnary_climbStep_const D cur _ hfix]
        refine .inl ⟨mid, idx₀, firstChildIdx D mid (idx₀ + 1), .immediate hp, ?_, rfl⟩
        simp [firstValidChildAfter_def, hfc]
      · have hfcf : firstChildIsSome D mid (idx₀ + 1) = false := Bool.eq_false_iff.mpr hfc
        simp only [hfcf, Bool.false_eq_true, ↓reduceIte]
        have hfc_none : firstValidChildAfter D mid (idx₀ + 1) = none := by
          simp [firstValidChildAfter_def, hfcf]
        have hindep : ∀ k st, iterUnary climbStep (fun _ ↦ st) (D, cur) k =
              iterUnary climbStep (fun _ ↦ st) (D, mid) k := by
          intro k st; induction k with
          | zero => simp [iterUnary_zero]
          | succ k ihk => rw [iterUnary_succ, iterUnary_succ, ihk]; rfl
        rw [hindep, ← iterUnary_climbStep_init]
        rcases ih (steps := b + steps') (by omega) mid hmid_naive
          (fun pp vp hpp ↦ Nat.lt_of_lt_of_le (hmid_anc pp vp hpp) (Nat.le_of_lt_succ hidx_lt)) with
          ⟨par, idx, v₁, hanc_mid, hfc₁, hres⟩ | ⟨hall_mid, hres⟩
        · exact .inl ⟨par, idx, v₁, .step hp hanc_mid, hfc₁, hres⟩
        · refine .inr ⟨fun par idx hanc ↦ ?_, hres⟩
          cases hanc with
          | immediate hpar => rw [hp] at hpar; cases hpar; exact hfc_none
          | step hmid' hanc' => rw [hp] at hmid'; cases hmid'; exact hall_mid par idx hanc'

/-- Every successor produced by `nextNaiveBits D w` from a naive extension `w` has length `D.1` and
decodes to a naive extension of `D`. -/
theorem nextNaiveBits_sound {D : FinDigraph} {w w' : List Bool}
    (hw : IsNaiveBits D w) (hnext : nextNaiveBits D w = some w') : IsNaiveBits D w' := by
  simp only [nextNaiveBits_def] at hnext
  by_cases hfc : firstChildIsSome D w 0 = true
  · simp only [hfc, ↓reduceIte, Option.some.injEq] at hnext; subst w'
    have hv : firstValidChildAfter D w 0 = some (firstChildIdx D w 0) := by
      simp [firstValidChildAfter_def, hfc]
    obtain ⟨hv_lt, _, hval, _⟩ := firstValidChildAfter_eq_some_iff.mp hv
    simp only [isValidChild_def, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hval
    exact isNaiveBits_childCandidateBits hw hv_lt hval.1.1.2
  · have hfcf : firstChildIsSome D w 0 = false := Bool.eq_false_iff.mpr hfc
    simp only [hfcf, Bool.false_eq_true, ↓reduceIte] at hnext
    split_ifs at hnext with hcl
    · obtain rfl := Option.some.inj hnext
      rcases climb_spec D D.1 D.1 (le_refl _) w hw
        (fun pp vp hpp ↦ (parentOf_eq_some hw hpp).1) with
        ⟨par, idx, v₁, hanc, hfc₁, hres⟩ | ⟨_, hres⟩
      · obtain ⟨hpar_naive, _⟩ := ancestorEdge_isNaive hw hanc
        obtain ⟨hv_lt, _, hval, _⟩ := firstValidChildAfter_eq_some_iff.mp hfc₁
        simp only [isValidChild_def, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hval
        have htail : (climbRaw D w).tail = childCandidateBits D par v₁ := by
          change (iterUnary climbStep (fun q ↦ false :: q.2) (D, w) D.1).tail = _; rw [hres]; rfl
        rw [htail]; exact isNaiveBits_childCandidateBits hpar_naive hv_lt hval.1.1.2
      · change (iterUnary climbStep (fun q ↦ false :: q.2) (D, w) D.1).headD false = true at hcl
        rw [hcl] at hres; cases hres

/-! ### 4. Preorder Completeness, State-Space Bound, and Main Enumeration Theorems -/

private noncomputable def tailValidChildren (D : FinDigraph) (w : List Bool) (m : ℕ) : List ℕ :=
  (List.range D.1).filter fun k ↦ decide (m ≤ k) && isValidChild D w k

private lemma mem_tailValidChildren_iff {D : FinDigraph} {w : List Bool} {m v : ℕ} :
    v ∈ tailValidChildren D w m ↔ v < D.1 ∧ m ≤ v ∧ isValidChild D w v = true := by
  simp only [tailValidChildren, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]

private lemma tailValidChildren_pairwise_lt (D : FinDigraph) (w : List Bool) (m : ℕ) :
    (tailValidChildren D w m).Pairwise (· < ·) :=
  List.Pairwise.filter _ (List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simpa using h)

private lemma tailValidChildren_eq_nil_iff {D : FinDigraph} {w : List Bool} {m : ℕ} :
    tailValidChildren D w m = [] ↔ firstValidChildAfter D w m = none := by
  rw [firstValidChildAfter_eq_none_iff, List.eq_nil_iff_forall_not_mem]
  simp only [mem_tailValidChildren_iff]
  exact ⟨fun h v hv hmv ↦ Bool.eq_false_iff.mpr fun hval ↦ h v ⟨hv, hmv, hval⟩,
    fun h v ⟨hv, hmv, hval⟩ ↦ Bool.false_ne_true ((h v hv hmv).symm.trans hval)⟩

private lemma tailValidChildren_cons_props {D : FinDigraph} {w : List Bool} {m v : ℕ}
    {vs : List ℕ} (hcons : tailValidChildren D w m = v :: vs) :
    firstValidChildAfter D w m = some v ∧ vs = tailValidChildren D w (v + 1) := by
  obtain ⟨hv, hmv, hval⟩ := mem_tailValidChildren_iff.mp (hcons ▸ List.mem_cons_self)
  have hpw := tailValidChildren_pairwise_lt D w m; rw [hcons, List.pairwise_cons] at hpw
  refine ⟨firstValidChildAfter_eq_some_iff.mpr ⟨hv, hmv, hval, fun k hkv hmk ↦ ?_⟩, ?_⟩
  · refine Bool.eq_false_iff.mpr fun hkval ↦ ?_
    rcases List.mem_cons.mp (hcons ▸ mem_tailValidChildren_iff.mpr
      ⟨Nat.lt_trans hkv hv, hmk, hkval⟩) with rfl | hk_vs
    · omega
    · exact absurd (hpw.1 k hk_vs) (by omega)
  · refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ absurd h1 (Nat.not_lt_of_gt h2))
      hpw.2 (tailValidChildren_pairwise_lt D w (v + 1)) ((List.perm_ext_iff_of_nodup hpw.2.nodup
        (tailValidChildren_pairwise_lt D w (v + 1)).nodup).mpr fun k ↦ ?_)
    refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
    · obtain ⟨h1, _, h3⟩ := mem_tailValidChildren_iff.mp (hcons ▸ List.mem_cons.mpr (.inr hk))
      exact mem_tailValidChildren_iff.mpr ⟨h1, hpw.1 k hk, h3⟩
    · obtain ⟨h1, h2, h3⟩ := mem_tailValidChildren_iff.mp hk
      rcases List.mem_cons.mp (hcons ▸ mem_tailValidChildren_iff.mpr ⟨h1, by omega, h3⟩) with
        rfl | hk_vs
      · omega
      · exact hk_vs

private lemma tailValidChildren_eq_cons_iff {D : FinDigraph} {w : List Bool} {m v : ℕ}
    {vs : List ℕ} : tailValidChildren D w m = v :: vs ↔
      firstValidChildAfter D w m = some v ∧ vs = tailValidChildren D w (v + 1) := by
  refine ⟨tailValidChildren_cons_props, fun ⟨hfc, hvs⟩ ↦ ?_⟩
  have hne : tailValidChildren D w m ≠ [] := fun hnil ↦ by
    rw [tailValidChildren_eq_nil_iff.mp hnil] at hfc; cases hfc
  obtain ⟨v₀, vs₀, hcons⟩ := List.exists_cons_of_ne_nil hne
  have hback := tailValidChildren_cons_props hcons
  rw [hfc] at hback; obtain ⟨rfl⟩ := Option.some.inj hback.1; rw [hcons, hback.2, hvs]

private lemma isValidChild_child_props {D : FinDigraph} {w : List Bool} {v : ℕ}
    (hw : IsNaiveBits D w) (hval : isValidChild D w v = true) :
    v < D.1 ∧ IsNaiveBits D (childCandidateBits D w v) ∧
    parentOf D (childCandidateBits D w v) = some (w, v) ∧
    D.1 - jypDepth D (childCandidateBits D w v) < D.1 - jypDepth D w := by
  simp only [isValidChild_def, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hval
  have hc := isNaiveBits_childCandidateBits hw hval.1.1.1 hval.1.1.2
  have hlt := jypDepth_lt_of_parentOf hc hval.2; have hle := jypDepth_le hc
  exact ⟨hval.1.1.1, hc, hval.2, by omega⟩

private def AncestorEdgeBelow (D : FinDigraph) (top cur par : List Bool) (idx : ℕ) : Prop :=
  AncestorEdge D cur par idx ∧ (par = top ∨ ∃ v, AncestorEdge D par top v)

private lemma ancestorEdge_depth_lt {D : FinDigraph} {cur par : List Bool} {idx : ℕ}
    (hcur : IsNaiveBits D cur) (ha : AncestorEdge D cur par idx) :
    IsNaiveBits D par ∧ jypDepth D par < jypDepth D cur := by
  induction ha with
  | immediate hp =>
    obtain ⟨_, hp_n, _, _, _, _⟩ := parentOf_eq_some hcur hp
    exact ⟨hp_n, jypDepth_lt_of_parentOf hcur hp⟩
  | step hm _ ih =>
    obtain ⟨_, hm_n, _, _, _, _⟩ := parentOf_eq_some hcur hm
    exact ⟨(ih hm_n).1, (ih hm_n).2.trans (jypDepth_lt_of_parentOf hcur hm)⟩

private lemma ancestorEdge_trans {D : FinDigraph} {a b c : List Bool} {i₁ i₂ : ℕ}
    (h1 : AncestorEdge D a b i₁) (h2 : AncestorEdge D b c i₂) : AncestorEdge D a c i₂ := by
  induction h1 with | immediate hp => exact .step hp h2 | step hm _ ih => exact .step hm (ih h2)

private lemma ancestorEdgeBelow_depth_lt {D : FinDigraph} {top cur par : List Bool} {idx : ℕ}
    (hcur : IsNaiveBits D cur) (ha : AncestorEdgeBelow D top cur par idx) :
    jypDepth D top < jypDepth D cur := by
  obtain ⟨hp_n, hlt⟩ := ancestorEdge_depth_lt hcur ha.1
  rcases ha.2 with rfl | ⟨_, ha'⟩
  · exact hlt
  · exact (ancestorEdge_depth_lt hp_n ha').2.trans hlt

private lemma ancestorEdgeBelow_of_child {D : FinDigraph} {w c z par : List Bool} {v idx : ℕ}
    (hwc : parentOf D c = some (w, v)) (hz : AncestorEdgeBelow D c z par idx) :
    AncestorEdgeBelow D w z par idx := by
  rcases hz with ⟨h1, rfl | ⟨v', h2⟩⟩
  · exact ⟨h1, .inr ⟨v, .immediate hwc⟩⟩
  · exact ⟨h1, .inr ⟨v, ancestorEdge_trans h2 (.immediate hwc)⟩⟩

private lemma ancestorEdgeBelow_top_of_child {D : FinDigraph} {w c u : List Bool} {v : ℕ}
    (hwc : parentOf D c = some (w, v)) (hu : u = c ∨ ∃ v', AncestorEdgeBelow D c u c v') :
    AncestorEdgeBelow D w u w v := by
  rcases hu with rfl | ⟨_, ⟨h1, _⟩⟩
  · exact ⟨.immediate hwc, .inl rfl⟩
  · exact ⟨ancestorEdge_trans h1 (.immediate hwc), .inl rfl⟩

private lemma topBranch_unique {D : FinDigraph} {w u : List Bool} (hu : IsNaiveBits D u)
    {v₁ v₂ : ℕ} (h1 : AncestorEdge D u w v₁) (h2 : AncestorEdge D u w v₂) : v₁ = v₂ := by
  induction h1 generalizing v₂ with
  | immediate hp1 =>
    cases h2 with
    | immediate hp2 => rw [hp1] at hp2; exact (Prod.mk.inj (Option.some.inj hp2)).2
    | step hm2 ha2 =>
      rw [hp1] at hm2; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hm2)
      have h1' := (ancestorEdge_depth_lt hu (.immediate hp1)).1
      have h2' := (ancestorEdge_depth_lt h1' ha2).2; omega
  | step hm1 ha1 ih =>
    cases h2 with
    | immediate hp2 =>
      have hp2' := hp2; rw [hm1] at hp2; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hp2)
      have h1' := (ancestorEdge_depth_lt hu (.immediate hp2')).1
      have h2' := (ancestorEdge_depth_lt h1' ha1).2; omega
    | step hm2 ha2 =>
      rw [hm1] at hm2; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hm2)
      exact ih (ancestorEdge_depth_lt hu (.immediate hm1)).1 ha2

private lemma ancestorEdge_to_below {D : FinDigraph} {top cur par : List Bool} {idx : ℕ}
    (hcur : IsNaiveBits D cur) (hreach : ∃ v, AncestorEdge D cur top v)
    (hdep : jypDepth D top ≤ jypDepth D par)
    (hanc : AncestorEdge D cur par idx) : AncestorEdgeBelow D top cur par idx := by
  induction hanc generalizing top with
  | immediate hp =>
    rcases hreach with ⟨v, ha⟩
    cases ha with
    | immediate hp' =>
      rw [hp] at hp'; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hp')
      exact ⟨.immediate hp, .inl rfl⟩
    | step hm' ha' =>
      rw [hp] at hm'; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hm')
      exact ⟨.immediate hp, .inr ⟨v, ha'⟩⟩
  | step hm ha ih =>
    obtain ⟨hm_n, _⟩ := ancestorEdge_depth_lt hcur (.immediate hm)
    rcases hreach with ⟨v, ha_top⟩
    cases ha_top with
    | immediate hp' =>
      rw [hm] at hp'; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hp')
      have := (ancestorEdge_depth_lt hm_n ha).2; omega
    | step hm' ha' =>
      rw [hm] at hm'; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hm')
      exact ⟨.step hm ha, (ih hm_n ⟨v, ha'⟩ hdep).2⟩

private lemma ancestorEdgeBelow_of_child_ancestor {D : FinDigraph} {w c z par : List Bool}
    {v v₂ v₃ idx : ℕ} (hw : IsNaiveBits D w) (hpc : parentOf D c = some (w, v))
    (ha_zc : AncestorEdge D z c v₂) (ha_zp : AncestorEdge D z par idx)
    (ha_pw : AncestorEdge D par w v₃) : AncestorEdgeBelow D c z par idx := by
  induction ha_zc generalizing par with
  | immediate hp_zc =>
    cases ha_zp with
    | immediate hp_zp =>
      have hp_zp' := hp_zp
      rw [hp_zc] at hp_zp; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hp_zp)
      exact ⟨.immediate hp_zp', .inl rfl⟩
    | step hm_zp ha_cp =>
      rw [hp_zc] at hm_zp; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hm_zp)
      cases ha_cp with
      | immediate hp_cw =>
        rw [hpc] at hp_cw; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hp_cw)
        have := (ancestorEdge_depth_lt hw ha_pw).2; omega
      | step hm_cw ha_wp =>
        rw [hpc] at hm_cw; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hm_cw)
        have h1 := ancestorEdge_depth_lt hw ha_wp; have h2 := ancestorEdge_depth_lt h1.1 ha_pw
        omega
  | step hm_zc ha_mc ih =>
    cases ha_zp with
    | immediate hp_zp =>
      have hp_zp' := hp_zp
      rw [hm_zc] at hp_zp; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hp_zp)
      exact ⟨.immediate hp_zp', .inr ⟨_, ha_mc⟩⟩
    | step hm_zp ha_mp =>
      have hm_zp' := hm_zp
      rw [hm_zc] at hm_zp; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hm_zp)
      exact ⟨.step hm_zp' ha_mp, (ih hpc ha_mp ha_pw).2⟩

private lemma climb_to_ancestor_with_next_child {D : FinDigraph} {w c z : List Bool} {v v₁ : ℕ}
    (hwc : parentOf D c = some (w, v)) (hfc₁ : firstValidChildAfter D w (v + 1) = some v₁)
    (hz_anc : ∀ par idx, AncestorEdgeBelow D c z par idx →
      firstValidChildAfter D par (idx + 1) = none) :
    ∀ (steps : ℕ) (z' : List Bool), IsNaiveBits D z' → (z' = c ∨ ∃ v₂, AncestorEdge D z' c v₂) →
      (∀ par idx, AncestorEdgeBelow D c z' par idx →
        firstValidChildAfter D par (idx + 1) = none) → jypDepth D z' - jypDepth D w ≤ steps →
      iterUnary climbStep (fun q ↦ false :: q.2) (D, z') steps =
        true :: childCandidateBits D w v₁ := by
  intro steps; induction steps with
  | zero =>
    intro z' hz' hreach _ hle
    have hlt : jypDepth D w < jypDepth D z' := by
      rcases hreach with rfl | ⟨_, ha⟩
      · exact jypDepth_lt_of_parentOf hz' hwc
      · exact (jypDepth_lt_of_parentOf (ancestorEdge_depth_lt hz' ha).1 hwc).trans
          (ancestorEdge_depth_lt hz' ha).2
    omega
  | succ steps ih =>
    intro z' hz' hreach hz'_anc hle; rw [iterUnary_climbStep_init, iterUnary_climbStep_shift]
    simp only [climbStep_def]
    simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
    rcases hreach with rfl | ⟨v₂, ha⟩
    · have hps : parentIsSome D z' = true := by
        by_contra hnf; simp [parentOf_def, Bool.eq_false_iff.mpr hnf] at hwc
      have hp_eq := hwc
      simp only [parentOf_def, hps, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp_eq
      rcases hp_eq with ⟨hw_eq, hv_eq⟩
      have hfc_bool : firstChildIsSome D w (v + 1) = true := by
        cases h : firstChildIsSome D w (v + 1) <;> simp_all [firstValidChildAfter_def]
      have hidx_eq : firstChildIdx D w (v + 1) = v₁ := by
        simp only [firstValidChildAfter_def, hfc_bool, ↓reduceIte, Option.some.injEq] at hfc₁
        exact hfc₁
      simp only [hps, ↓reduceIte, hw_eq, hv_eq, hfc_bool, hidx_eq]
      have hfix : climbStep (((D, z'), 0), true :: childCandidateBits D w v₁) =
          true :: childCandidateBits D w v₁ := by simp only [climbStep_def]; simp
      exact iterUnary_climbStep_const D z' _ hfix steps
    · have hpar_z' : ∃ mid idx₀, parentOf D z' = some (mid, idx₀) ∧
          (mid = c ∨ ∃ v₃, AncestorEdge D mid c v₃) := by
        cases ha with
        | immediate hp => exact ⟨c, v₂, hp, .inl rfl⟩
        | step hm ha' => exact ⟨_, _, hm, .inr ⟨v₂, ha'⟩⟩
      rcases hpar_z' with ⟨mid, idx₀, hpm, hmid_reach⟩
      have hps : parentIsSome D z' = true := by
        by_contra hnf; simp [parentOf_def, Bool.eq_false_iff.mpr hnf] at hpm
      have hp_eq := hpm
      simp only [parentOf_def, hps, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp_eq
      rcases hp_eq with ⟨hmid_eq, hidx_eq⟩
      have hmid_below : AncestorEdgeBelow D c z' mid idx₀ := by
        rcases hmid_reach with rfl | ⟨v₃, ha₃⟩
        · exact ⟨.immediate hpm, .inl rfl⟩
        · exact ⟨.immediate hpm, .inr ⟨v₃, ha₃⟩⟩
      have hfc_none := hz'_anc mid idx₀ hmid_below
      have hfcf : firstChildIsSome D mid (idx₀ + 1) = false := by
        cases h : firstChildIsSome D mid (idx₀ + 1) <;> simp_all [firstValidChildAfter_def]
      simp only [hps, ↓reduceIte, hmid_eq, hidx_eq, hfcf, Bool.false_eq_true]
      have hindep : ∀ k st, iterUnary climbStep (fun _ ↦ st) (D, z') k =
            iterUnary climbStep (fun _ ↦ st) (D, mid) k := by
        intro k st; induction k with
        | zero => simp [iterUnary_zero]
        | succ k ihk => rw [iterUnary_succ, iterUnary_succ, ihk]; rfl
      rw [hindep, ← iterUnary_climbStep_init]
      obtain ⟨_, hmid_naive, _, _, _, _⟩ := parentOf_eq_some hz' hpm
      have hd_lt := jypDepth_lt_of_parentOf hz' hpm
      refine ih mid hmid_naive hmid_reach (fun par idx ha_mid ↦ ?_) (by omega)
      exact hz'_anc par idx ⟨.step hpm ha_mid.1, ha_mid.2⟩

private noncomputable def subtreePreorderAux (D : FinDigraph) : ℕ → List Bool → List (List Bool)
  | 0, w => [w]
  | fuel + 1, w => w :: ((tailValidChildren D w 0).flatMap fun v ↦
      subtreePreorderAux D fuel (childCandidateBits D w v))

private theorem subtreePreorderAux_spec (D : FinDigraph) :
    ∀ (fuel : ℕ) (w : List Bool), D.1 - jypDepth D w ≤ fuel → IsNaiveBits D w →
      ∃ rest : List (List Bool), subtreePreorderAux D fuel w = w :: rest ∧ (w :: rest).Nodup ∧
        List.IsChain (fun a b ↦ nextNaiveBits D a = some b) (w :: rest) ∧
        (∀ u ∈ w :: rest, IsNaiveBits D u ∧ jypDepth D w ≤ jypDepth D u ∧
          (u = w ∨ ∃ v, AncestorEdgeBelow D w u w v)) ∧
        (let z := (w :: rest).getLast (List.cons_ne_nil w rest)
         firstValidChildAfter D z 0 = none ∧ ∀ par idx, AncestorEdgeBelow D w z par idx →
           firstValidChildAfter D par (idx + 1) = none) := by
  intro fuel; induction fuel with
  | zero =>
    intro w hle hw; have hd_le := jypDepth_le hw
    have hfc0 : firstValidChildAfter D w 0 = none := by
      rw [firstValidChildAfter_eq_none_iff]
      intro v _ _; refine Bool.eq_false_iff.mpr fun hval ↦ ?_
      obtain ⟨_, _, _, hlt⟩ := isValidChild_child_props hw hval; omega
    refine ⟨[], rfl, List.nodup_singleton w, List.isChain_singleton w, fun u hu ↦ ?_,
      hfc0, fun par idx ha ↦ ?_⟩
    · obtain rfl := List.mem_singleton.mp hu; exact ⟨hw, le_refl _, .inl rfl⟩
    · have hlt := ancestorEdgeBelow_depth_lt hw ha; omega
  | succ fuel ih =>
    intro w hle hw; have hflat : ∀ (k : ℕ) (vs : List ℕ), vs = tailValidChildren D w k →
        (vs.flatMap fun v ↦ subtreePreorderAux D fuel (childCandidateBits D w v)).Nodup ∧
        List.IsChain (fun a b ↦ nextNaiveBits D a = some b)
          (vs.flatMap fun v ↦ subtreePreorderAux D fuel (childCandidateBits D w v)) ∧
        (∀ u ∈ vs.flatMap fun v ↦ subtreePreorderAux D fuel (childCandidateBits D w v),
          IsNaiveBits D u ∧ jypDepth D w < jypDepth D u ∧
          ∃ v, k ≤ v ∧ AncestorEdgeBelow D w u w v) ∧ (vs = [] →
          (vs.flatMap fun v ↦ subtreePreorderAux D fuel (childCandidateBits D w v)) = [] ∧
          firstValidChildAfter D w k = none) ∧ (∀ v vs', vs = v :: vs' → ∃ lrest,
          (vs.flatMap fun v ↦ subtreePreorderAux D fuel (childCandidateBits D w v)) =
            childCandidateBits D w v :: lrest ∧ firstValidChildAfter D w k = some v ∧
          let z := (childCandidateBits D w v :: lrest).getLast (List.cons_ne_nil _ lrest)
          firstValidChildAfter D z 0 = none ∧ ∀ par idx, AncestorEdgeBelow D w z par idx →
            firstValidChildAfter D par (idx + 1) = none) := by
      intro k vs; induction vs generalizing k with
      | nil =>
        intro hvs
        refine ⟨List.nodup_nil, List.IsChain.nil, fun _ h ↦ by simp at h,
          ⟨fun _ ↦ ⟨rfl, tailValidChildren_eq_nil_iff.mp hvs.symm⟩, fun _ _ h ↦ nomatch h⟩⟩
      | cons v vs' ihvs =>
        intro hvs; obtain ⟨hfc, hvs'⟩ := tailValidChildren_eq_cons_iff.mp hvs.symm
        obtain ⟨_, hmv, hval, _⟩ := firstValidChildAfter_eq_some_iff.mp hfc
        obtain ⟨_, hc_naive, hpar_c, hmeas_lt⟩ := isValidChild_child_props hw hval
        have hdepth_c := jypDepth_lt_of_parentOf hc_naive hpar_c
        obtain ⟨crest, hc_eq, hc_nodup, hc_chain, hc_mem, hz_fc, hz_anc⟩ :=
          ih (childCandidateBits D w v) (by omega) hc_naive
        rcases ihvs (k := v + 1) hvs' with ⟨t_nodup, t_chain, t_mem, t_nil, t_cons⟩
        have h_nodup : ((childCandidateBits D w v :: crest) ++
            vs'.flatMap fun v ↦ subtreePreorderAux D fuel (childCandidateBits D w v)).Nodup := by
          rw [List.nodup_append]
          refine ⟨hc_nodup, t_nodup, fun u hu₁ u' hu₂ hne ↦ ?_⟩
          subst hne
          rcases hc_mem u hu₁ with ⟨hu_n, _, hu_anc₁⟩
          have hu₂' : u ∈ vs'.flatMap
              (fun v ↦ subtreePreorderAux D fuel (childCandidateBits D w v)) := hu₂
          rcases t_mem u hu₂' with ⟨_, _, v₂, hv₂_ge, hu_anc₂⟩
          have ha₁ := ancestorEdgeBelow_top_of_child hpar_c hu_anc₁
          have rfl_v := topBranch_unique hu_n ha₁.1 hu_anc₂.1; omega
        simp only [List.flatMap_cons, hc_eq]
        refine ⟨h_nodup, ?_, ?_, And.intro (fun h ↦ nomatch h) fun v₀ vs₀ hcons ↦ ?_⟩
        · rw [List.isChain_append]
          refine ⟨hc_chain, t_chain, fun x hx y hy ↦ ?_⟩
          obtain ⟨rfl⟩ := Option.some.inj hx
          cases vs' with
          | nil => obtain ⟨hnil, _⟩ := t_nil rfl; rw [hnil] at hy; cases hy
          | cons v₁ vs₁ =>
            obtain ⟨lrest', hl_eq, hfc₁, _, _⟩ := t_cons v₁ vs₁ rfl
            rw [hl_eq, List.head?_cons] at hy; obtain ⟨rfl⟩ := Option.some.inj hy
            let z := (childCandidateBits D w v :: crest).getLast (List.cons_ne_nil _ crest)
            have hz_in : z ∈ childCandidateBits D w v :: crest := List.getLast_mem _
            have hz_naive : IsNaiveBits D z := (hc_mem z hz_in).1
            have hz_fc0 : firstChildIsSome D z 0 = false := by
              dsimp only [z] at hz_fc ⊢
              cases h : firstChildIsSome D ((childCandidateBits D w v :: crest).getLast _) 0
              · rfl
              · simp [firstValidChildAfter_def, h] at hz_fc
            have hz_reach_c : z = childCandidateBits D w v ∨
                ∃ v₂, AncestorEdge D z (childCandidateBits D w v) v₂ := by
              rcases (hc_mem z hz_in).2.2 with hzc | ⟨v₂, ha₂⟩
              · exact .inl hzc
              · exact .inr ⟨v₂, ha₂.1⟩
            have hd_z := jypDepth_le hz_naive
            have hcl := climb_to_ancestor_with_next_child hpar_c hfc₁ hz_anc D.1 z hz_naive
              hz_reach_c hz_anc (by omega)
            rw [nextNaiveBits_def, hz_fc0]; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
            change (if (iterUnary climbStep (fun q ↦ false :: q.2) (D, z) D.1).headD false = true
              then some (iterUnary climbStep (fun q ↦ false :: q.2) (D, z) D.1).tail
              else none) = _
            rw [hcl]; rfl
        · intro u hu
          rcases List.mem_append.mp hu with hu₁ | hu₂
          · rcases hc_mem u hu₁ with ⟨hu_n, hu_d, hu_anc⟩
            exact ⟨hu_n, Nat.lt_of_lt_of_le hdepth_c hu_d, v, hmv,
              ancestorEdgeBelow_top_of_child hpar_c hu_anc⟩
          · obtain ⟨hu_n, hu_d, v₁, hv₁_ge, hu_anc₂⟩ := t_mem u (by simpa using hu₂)
            exact ⟨hu_n, hu_d, v₁, by omega, hu_anc₂⟩
        · rcases List.cons.inj hcons with ⟨rfl, rfl⟩
          cases vs' with
          | nil =>
            obtain ⟨hnil, hfc_nil⟩ := t_nil rfl
            refine ⟨crest, by simp [hnil], hfc, hz_fc, fun par idx ha ↦ ?_⟩
            let z := (childCandidateBits D w v :: crest).getLast (List.cons_ne_nil _ crest)
            have hz_in : z ∈ childCandidateBits D w v :: crest := List.getLast_mem _
            have hz_naive : IsNaiveBits D z := (hc_mem z hz_in).1
            have ha' : AncestorEdgeBelow D w z par idx := by simpa [z, hnil] using ha
            rcases ha'.2 with rfl | ⟨_, ha_below⟩
            · have ha_wv := ancestorEdgeBelow_top_of_child hpar_c (hc_mem z hz_in).2.2
              rw [topBranch_unique hz_naive ha'.1 ha_wv.1]; exact hfc_nil
            · rcases (hc_mem z hz_in).2.2 with hzc | ⟨v₂, ha₂⟩
              · rw [hzc] at ha'
                cases ha'.1 with
                | immediate hp =>
                  rw [hpar_c] at hp; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hp)
                  have := (ancestorEdge_depth_lt hw ha_below).2; omega
                | step hm ha_up =>
                  rw [hpar_c] at hm; obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hm)
                  have := (ancestorEdge_depth_lt hw ha_up).2
                  have := (ancestorEdge_depth_lt (ancestorEdge_depth_lt hw ha_up).1 ha_below).2
                  omega
              · exact hz_anc par idx
                  (ancestorEdgeBelow_of_child_ancestor hw hpar_c ha₂.1 ha'.1 ha_below)
          | cons v₁ vs₁ =>
            obtain ⟨lrest', hl_eq, _, hz'_fc, hz'_anc⟩ := t_cons v₁ vs₁ rfl
            have hne_r : (childCandidateBits D w v₁ :: lrest') ≠ [] := List.cons_ne_nil _ _
            have hne_both : (childCandidateBits D w v :: crest) ++
                (childCandidateBits D w v₁ :: lrest') ≠ [] := List.cons_ne_nil _ _
            have hgl : (childCandidateBits D w v :: (crest ++
                (childCandidateBits D w v₁ :: lrest'))).getLast (List.cons_ne_nil _ _) =
                (childCandidateBits D w v₁ :: lrest').getLast hne_r := by
              simpa only [List.cons_append] using List.getLast_append_of_ne_nil hne_both hne_r
            refine ⟨crest ++ (childCandidateBits D w v₁ :: lrest'),
              by rw [hl_eq, List.cons_append], hfc, by rw [hgl]; exact hz'_fc,
              fun par idx ha ↦ by rw [hgl] at ha; exact hz'_anc par idx ha⟩
    rcases hflat 0 (tailValidChildren D w 0) rfl with ⟨fnodup, fchain, fmem, fnil, fcons⟩
    generalize hvs0 : tailValidChildren D w 0 = vs0 at fnodup fchain fmem fnil fcons
    refine ⟨vs0.flatMap fun v ↦ subtreePreorderAux D fuel (childCandidateBits D w v),
      by simp [subtreePreorderAux, hvs0],
      List.nodup_cons.mpr ⟨fun hw_in ↦ Nat.lt_irrefl _ (fmem w hw_in).2.1, fnodup⟩, ?_, ?_, ?_⟩
    · cases vs0 with
      | nil => obtain ⟨hnil, _⟩ := fnil rfl; rw [hnil]; exact List.isChain_singleton _
      | cons v vs' =>
        obtain ⟨lrest, hl_eq, hfc0, _, _⟩ := fcons v vs' rfl
        rw [hl_eq] at fchain ⊢; rw [List.isChain_cons_cons]
        refine ⟨?_, fchain⟩
        have hfc_bool : firstChildIsSome D w 0 = true := by
          cases h : firstChildIsSome D w 0
          · simp [firstValidChildAfter_def, h] at hfc0
          · rfl
        have hidx0 : firstChildIdx D w 0 = v := by
          simp only [firstValidChildAfter_def, hfc_bool, ↓reduceIte, Option.some.injEq] at hfc0
          exact hfc0
        simp [nextNaiveBits_def, hfc_bool, hidx0]
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨hw, le_refl _, .inl rfl⟩
      · rcases fmem u hu' with ⟨hu_n, hu_d, v, _, hu_anc⟩
        exact ⟨hu_n, Nat.le_of_lt hu_d, .inr ⟨v, hu_anc⟩⟩
    · cases vs0 with
      | nil =>
        obtain ⟨hnil, hfc0⟩ := fnil rfl; simp only [hnil, List.getLast_singleton]
        refine ⟨hfc0, fun par idx ha ↦ ?_⟩
        have hlt := ancestorEdgeBelow_depth_lt hw ha; omega
      | cons v vs' =>
        obtain ⟨lrest, hl_eq, _, hz_fc, hz_anc⟩ := fcons v vs' rfl
        have hne_r : (childCandidateBits D w v :: lrest) ≠ [] := List.cons_ne_nil _ _
        have hgl : (w :: (childCandidateBits D w v :: lrest)).getLast (List.cons_ne_nil _ _) =
            (childCandidateBits D w v :: lrest).getLast hne_r := List.getLast_cons hne_r
        simp only [hl_eq, hgl]; exact ⟨hz_fc, hz_anc⟩

private lemma childCandidateBits_mem_subtreePreorderAux {D : FinDigraph} {p : List Bool} {v : ℕ}
    (hval : isValidChild D p v = true) :
    ∀ (fuel : ℕ) (top : List Bool), D.1 - jypDepth D top ≤ fuel → IsNaiveBits D top →
      p ∈ subtreePreorderAux D fuel top →
      childCandidateBits D p v ∈ subtreePreorderAux D fuel top := by
  intro fuel; induction fuel with
  | zero =>
    intro top hle htop hp_top; have hd_le := jypDepth_le htop
    have hp_eq : p = top := List.mem_singleton.mp hp_top; subst hp_eq
    obtain ⟨_, _, _, hlt⟩ := isValidChild_child_props htop hval; omega
  | succ fuel ih =>
    intro top hle htop hp_top
    obtain ⟨rt, htop_eq, _, _, hmem, _⟩ := subtreePreorderAux_spec D (fuel + 1) top hle htop
    have hp : IsNaiveBits D p := (hmem p (htop_eq ▸ hp_top)).1
    have hprops := isValidChild_child_props hp hval; have hv_mem : v ∈ tailValidChildren D p 0 :=
      mem_tailValidChildren_iff.mpr ⟨hprops.1, Nat.zero_le _, hval⟩
    simp only [subtreePreorderAux, List.mem_cons, List.mem_flatMap] at hp_top ⊢
    rcases hp_top with rfl | ⟨v', hv', hp_sub⟩
    · refine .inr ⟨v, hv_mem, ?_⟩
      obtain ⟨r', hr', _, _, _, _⟩ := subtreePreorderAux_spec D fuel _ (by omega) hprops.2.1
      rw [hr']; exact List.mem_cons_self
    · have hprops' := isValidChild_child_props htop (mem_tailValidChildren_iff.mp hv').2.2
      exact .inr ⟨v', hv', ih _ (by omega) hprops'.2.1 hp_sub⟩

private theorem mem_subtreePreorderAux_root {D : FinDigraph} {u : List Bool}
    (hu : IsNaiveBits D u) : u ∈ subtreePreorderAux D (2 ^ D.1) (firstNaiveBits D) := by
  obtain ⟨m, hm⟩ : ∃ m, jypDepth D u = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing u with
  | ind m ih =>
    subst m; have hn0 : IsNaiveBits D (firstNaiveBits D) :=
      ⟨length_firstNaiveBits D, isNaive_decodeFinSetBool_firstNaiveBits D⟩
    have hd0 : jypDepth D (firstNaiveBits D) = 0 := by simp [jypDepth, parentOf_firstNaiveBits]
    have hd_pow : D.1 ≤ 2 ^ D.1 := Nat.le_of_lt Nat.lt_two_pow_self
    cases hp : parentOf D u with
    | none =>
      rw [(parentOf_eq_none_iff hu).mp hp]; obtain ⟨rest, hroot, _, _, _, _⟩ :=
        subtreePreorderAux_spec D (2 ^ D.1) (firstNaiveBits D) (by omega) hn0
      rw [hroot]; exact List.mem_cons_self
    | some q =>
      rcases q with ⟨p, v⟩
      obtain ⟨hv, hp_naive, hcand, _, hdiag, hpv⟩ := parentOf_eq_some hu hp
      have hlt := jypDepth_lt_of_parentOf hu hp
      have hval : isValidChild D p v = true := by
        simp only [isValidChild_def, hv, decide_true, hdiag, Bool.not_false, Bool.and_self,
          hcand, hp, hpv]
      rw [← hcand]; exact childCandidateBits_mem_subtreePreorderAux hval _ _ (by omega) hn0
        (ih _ hlt hp_naive rfl)

private lemma length_subtreePreorderAux_root_le (D : FinDigraph) :
    (subtreePreorderAux D (2 ^ D.1) (firstNaiveBits D)).length ≤ 2 ^ D.1 := by
  have hn0 : IsNaiveBits D (firstNaiveBits D) :=
    ⟨length_firstNaiveBits D, isNaive_decodeFinSetBool_firstNaiveBits D⟩
  have hd0 : jypDepth D (firstNaiveBits D) = 0 := by simp [jypDepth, parentOf_firstNaiveBits]
  have hd_pow : D.1 ≤ 2 ^ D.1 := Nat.le_of_lt Nat.lt_two_pow_self
  obtain ⟨rest, hroot, hnodup, _, hmem, _⟩ :=
    subtreePreorderAux_spec D (2 ^ D.1) (firstNaiveBits D) (by omega) hn0
  rw [hroot]
  let f : List Bool → Fin (2 ^ D.1) := fun u ↦
    if h : u.length = D.1 then ⟨bitsToNatMSB u, h ▸ bitsToNatMSB_lt_two_pow u⟩
    else ⟨0, Nat.two_pow_pos D.1⟩
  have hinj : Set.InjOn f {u | u ∈ firstNaiveBits D :: rest} := by
    intro u₁ hu₁ u₂ hu₂ heq; have hl₁ : u₁.length = D.1 := (hmem u₁ hu₁).1.1
    have hl₂ : u₂.length = D.1 := (hmem u₂ hu₂).1.1
    simp only [f, hl₁, hl₂, ↓reduceDIte, Fin.mk.injEq] at heq
    exact bitsToNatMSB_injective_of_length_eq hl₁ hl₂ heq
  calc (firstNaiveBits D :: rest).length = ((firstNaiveBits D :: rest).map f).length := by simp
    _ ≤ Fintype.card (Fin (2 ^ D.1)) := (hnodup.map_on hinj).length_le_card
    _ = 2 ^ D.1 := Fintype.card_fin _

private noncomputable def stepState (D : FinDigraph) :
    Option (List Bool) → ℕ → Option (Option (List Bool))
  | st, 0 => some st
  | st, k + 1 => (stepState D st k).bind fun s ↦ (naiveEnumStep (D, s)).map fun p ↦ some p.2

private lemma stepState_none_eq (D : FinDigraph) (k : ℕ) :
    stepState D none k = enumStateAt naiveEnumStep D k := by
  induction k with | zero => rfl | succ k ih => simp [stepState, enumStateAt_succ, ih]

private lemma stepState_shift (D : FinDigraph) (st : Option (List Bool)) {y s' : List Bool}
    (hstep : naiveEnumStep (D, st) = some (y, s')) (j : ℕ) :
    stepState D st (j + 1) = stepState D (some s') j := by
  induction j with
  | zero => simp [stepState, hstep]
  | succ j ih => change (stepState D st (j + 1)).bind _ = (stepState D (some s') j).bind _; rw [ih]

private lemma enumRunAux_of_chain (D : FinDigraph) : ∀ (us : List (List Bool)) (u : List Bool),
      List.IsChain (fun a b ↦ nextNaiveBits D a = some b) (u :: us) →
      nextNaiveBits D ((u :: us).getLast (List.cons_ne_nil u us)) = none → ∀ k, us.length ≤ k →
        enumRunAux naiveEnumStep D (k + 1) (some u) = us ∧
        stepState D (some u) (us.length + 1) = none ∧
        ∀ j ≤ us.length, ∃ s ∈ u :: us, stepState D (some u) j = some (some s)
  | [], u, _, hlast, k, _ => by
    simp only [List.getLast_singleton] at hlast
    have hnone : naiveEnumStep (D, some u) = none := by simp [naiveEnumStep_some, hlast]
    refine ⟨by simp [enumRunAux_succ, hnone], by simp [stepState, hnone], fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; exact ⟨u, List.mem_cons_self, rfl⟩
  | v :: vs, u, hchain, hlast, k, hk => by
    rw [List.isChain_cons_cons] at hchain
    have hstep : naiveEnumStep (D, some u) = some (v, v) := by
      simp [naiveEnumStep_some, hchain.1]
    have hlast' : nextNaiveBits D ((v :: vs).getLast (List.cons_ne_nil v vs)) = none := by
      simpa [List.getLast_cons (List.cons_ne_nil v vs)] using hlast
    simp only [List.length_cons] at hk; obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨hrun, hst_none, hst_mem⟩ := enumRunAux_of_chain D vs v hchain.2 hlast' k' (by omega)
    refine ⟨by rw [enumRunAux_succ, hstep]; dsimp only; rw [hrun], ?_, fun j hj ↦ ?_⟩
    · simp only [List.length_cons, Nat.add_assoc]
      rw [stepState_shift D (some u) hstep (vs.length + 1)]; exact hst_none
    · cases j with
      | zero => exact ⟨u, List.mem_cons_self, rfl⟩
      | succ j' =>
        rw [stepState_shift D (some u) hstep j']
        obtain ⟨s, hs_in, hs_eq⟩ := hst_mem j' (by simp at hj; omega)
        exact ⟨s, List.mem_cons.mpr (.inr hs_in), hs_eq⟩

private lemma root_preorder_execution (D : FinDigraph) :
    let L := subtreePreorderAux D (2 ^ D.1) (firstNaiveBits D)
    enumRunAux naiveEnumStep D (2 ^ D.1 + 2) none = L ∧
    enumStateAt naiveEnumStep D (2 ^ D.1 + 2 + 1) = none ∧ L.Nodup ∧
    {w : List Bool | w ∈ L} = {w : List Bool | IsNaiveBits D w} ∧
    ∀ k s, enumStateAt naiveEnumStep D k = some (some s) → s ∈ L := by
  have hn0 : IsNaiveBits D (firstNaiveBits D) :=
    ⟨length_firstNaiveBits D, isNaive_decodeFinSetBool_firstNaiveBits D⟩
  have hd0 : jypDepth D (firstNaiveBits D) = 0 := by simp [jypDepth, parentOf_firstNaiveBits]
  have hd_pow : D.1 ≤ 2 ^ D.1 := Nat.le_of_lt Nat.lt_two_pow_self
  obtain ⟨rest, hroot, hnodup, hchain, hmem, hz_fc, hz_anc⟩ :=
    subtreePreorderAux_spec D (2 ^ D.1) (firstNaiveBits D) (by omega) hn0
  have hlen_le := length_subtreePreorderAux_root_le D; rw [hroot] at hlen_le
  have hrest_lt : rest.length < 2 ^ D.1 := by simp only [List.length_cons] at hlen_le; omega
  let z := (firstNaiveBits D :: rest).getLast (List.cons_ne_nil _ rest)
  have hz_in : z ∈ firstNaiveBits D :: rest := List.getLast_mem _
  have hz_naive : IsNaiveBits D z := (hmem z hz_in).1
  have hz_last : nextNaiveBits D z = none := by
    change firstValidChildAfter D z 0 = none at hz_fc
    have hz_fc0 : firstChildIsSome D z 0 = false := by
      cases h : firstChildIsSome D z 0 <;> simp_all [firstValidChildAfter_def]
    rw [nextNaiveBits_def, hz_fc0]; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
    rcases climb_spec D D.1 D.1 (le_refl _) z hz_naive
      (fun pp vp hpp ↦ (parentOf_eq_some hz_naive hpp).1) with
      ⟨par, idx, v₁, hanc_z, hfc_z, _⟩ | ⟨_, hres⟩
    · exfalso
      rcases (hmem z hz_in).2.2 with hz0 | ⟨v, ha⟩
      · rw [hz0] at hanc_z
        cases hanc_z with
        | immediate hp => rw [parentOf_firstNaiveBits] at hp; cases hp
        | step hm _ => rw [parentOf_firstNaiveBits] at hm; cases hm
      · exact absurd (hz_anc par idx
            (ancestorEdge_to_below hz_naive ⟨v, ha.1⟩ (by rw [hd0]; exact Nat.zero_le _) hanc_z))
          (by simp [hfc_z])
    · change (if (iterUnary climbStep (fun q ↦ false :: q.2) (D, z) D.1).headD false = true
        then some (iterUnary climbStep (fun q ↦ false :: q.2) (D, z) D.1).tail else none) = none
      rw [hres]; rfl
  obtain ⟨hrun, hst_none, hst_mem⟩ :=
    enumRunAux_of_chain D rest (firstNaiveBits D) hchain hz_last (2 ^ D.1) (by omega)
  have hrun0 : enumRunAux naiveEnumStep D (2 ^ D.1 + 2) none = firstNaiveBits D :: rest := by
    rw [enumRunAux_succ, naiveEnumStep_none]; dsimp only; rw [hrun]
  have hnone0 : enumStateAt naiveEnumStep D (rest.length + 2) = none := by
    rw [← stepState_none_eq, stepState_shift D none (naiveEnumStep_none D) (rest.length + 1)]
    exact hst_none
  have hnone_fuel : enumStateAt naiveEnumStep D (2 ^ D.1 + 2 + 1) = none :=
    enumStateAt_of_le_of_eq_none hnone0 (by omega)
  refine ⟨by rw [hroot]; exact hrun0, hnone_fuel, by rw [hroot]; exact hnodup, ?_, fun k s hks ↦ ?_⟩
  · ext u; simp only [Set.mem_ofPred_eq, hroot]
    refine ⟨fun hu ↦ (hmem u hu).1, fun hu ↦ ?_⟩
    have hm := mem_subtreePreorderAux_root hu; rwa [hroot] at hm
  · rw [hroot]
    cases k with
    | zero => simp [enumStateAt_zero] at hks
    | succ j =>
      by_cases hj : j ≤ rest.length
      · rw [← stepState_none_eq, stepState_shift D none (naiveEnumStep_none D) j] at hks
        obtain ⟨s', hs'_in, hs'_eq⟩ := hst_mem j hj
        rw [hs'_eq] at hks; obtain rfl := Option.some.inj (Option.some.inj hks).symm; exact hs'_in
      · exfalso
        have hnone_k :=
          enumStateAt_of_le_of_eq_none (k := rest.length + 2) (k' := j + 1) hnone0 (by omega)
        rw [hnone_k] at hks; cases hks

/-- Every live binary memory state `s` reached by `naiveEnumStep` on `D : FinDigraph` has exact
length `D.1`. -/
theorem enumStateAt_naiveEnumStep_length (D : FinDigraph) (k : ℕ) (s : List Bool)
    (hs : enumStateAt naiveEnumStep D k = some (some s)) : s.length = D.1 := by
  obtain ⟨_, _, _, hset, hlive⟩ := root_preorder_execution D
  have hmem : s ∈ {w : List Bool | w ∈ subtreePreorderAux D (2 ^ D.1) (firstNaiveBits D)} :=
    hlive k s hs
  rw [hset] at hmem; exact hmem.1

/-- Johnson–Yannakakis–Papadimitriou (1988) polynomial-delay and polynomial-space enumeration of the
characteristic bit-strings of all maximal conflict-free vertex subsets (naive extensions) of a
finite directed graph `D : FinDigraph`, with state-length polynomial `Polynomial.X`. -/
theorem hasPolyDelayPolySpaceEnum_naiveFamilyBits :
    HasPolyDelayPolySpaceEnum encodeFinDigraph (id : List Bool → List Bool) (fun D : FinDigraph ↦
        {w : List Bool |
          w.length = D.1 ∧ PaperLib.Digraph.IsNaive D.2 (decodeFinSetBool D.1 w)}) := by
  refine ⟨Polynomial.X, naiveEnumStep, computableInPolyTime_naiveEnumStep, fun D k s hs ↦ ?_, ?_⟩
  · have hlen := enumStateAt_naiveEnumStep_length D k s hs
    simp only [Polynomial.eval_X, length_encodeFinDigraph]; rw [hlen]; exact Nat.le_mul_self D.1
  · intro D; obtain ⟨hrun, hnone, hnodup, hset, _⟩ := root_preorder_execution D
    exact ⟨2 ^ D.1 + 2, hnone, by rw [hrun]; exact hnodup, by rw [hrun]; exact hset⟩

/-- Polynomial-delay and polynomial-space enumeration of sized characteristic bit-string pairs
`(D.1, w)` encoding all maximal conflict-free vertex subsets (naive extensions) of `D : FinDigraph`.
-/
theorem hasPolyDelayPolySpaceEnum_naiveFamily : HasPolyDelayPolySpaceEnum encodeFinDigraph
      (encodeProdList unaryUnit (id : List Bool → List Bool)) (fun D : FinDigraph ↦
        {p : ℕ × List Bool |
          p.1 = D.1 ∧ p.2.length = D.1 ∧
            PaperLib.Digraph.IsNaive D.2 (decodeFinSetBool D.1 p.2)}) := by
  refine hasPolyDelayPolySpaceEnum_naiveFamilyBits.of_polyTime_bijOn
    (computableInPolyTime_id encodeFinDigraph)
    (((computableInPolyTime_fst encodeFinDigraph (id : List Bool → List Bool)).comp
      computableInPolyTime_numVertices_finDigraph).prodMk
      (computableInPolyTime_snd encodeFinDigraph (id : List Bool → List Bool))) fun D ↦ ?_
  refine ⟨?_, fun _ _ _ _ heq ↦ (Prod.mk.inj heq).2, ?_⟩
  · rintro w ⟨hl, hn⟩; exact ⟨rfl, hl, hn⟩
  · rintro ⟨n, w⟩ ⟨rfl, hl, hn⟩; exact ⟨w, ⟨hl, hn⟩, rfl⟩

/-- Corollary: the characteristic bit-strings of all maximal conflict-free vertex subsets of
`D : FinDigraph` admit output-polynomial time enumeration. -/
theorem hasOutputPolyTimeEnum_naiveFamilyBits :
    HasOutputPolyTimeEnum encodeFinDigraph (id : List Bool → List Bool) (fun D : FinDigraph ↦
        {w : List Bool |
          w.length = D.1 ∧ PaperLib.Digraph.IsNaive D.2 (decodeFinSetBool D.1 w)}) :=
  hasPolyDelayPolySpaceEnum_naiveFamilyBits.hasOutputPolyTimeEnum

/-- Corollary: the sized characteristic bit-string pairs `(D.1, w)` of all maximal conflict-free
vertex subsets of `D : FinDigraph` admit output-polynomial time enumeration. -/
theorem hasOutputPolyTimeEnum_naiveFamily : HasOutputPolyTimeEnum encodeFinDigraph
      (encodeProdList unaryUnit (id : List Bool → List Bool)) (fun D : FinDigraph ↦
        {p : ℕ × List Bool |
          p.1 = D.1 ∧ p.2.length = D.1 ∧
            PaperLib.Digraph.IsNaive D.2 (decodeFinSetBool D.1 p.2)}) :=
  hasPolyDelayPolySpaceEnum_naiveFamily.hasOutputPolyTimeEnum

/-! ### 5. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness on a `3`-vertex directed path `0 → 1 → 2`: the naive family contains at
least two distinct maximal conflict-free subsets `{0, 2}` and `{1}` with distinct length-`3`
characteristic bit-strings `[true, false, true]` and `[false, true, false]`. -/
theorem exists_finDigraph_naiveFamily_nonempty_and_distinct :
    ∃ (D : FinDigraph) (w₁ w₂ : List Bool), w₁ ≠ w₂ ∧
      w₁.length = D.1 ∧ PaperLib.Digraph.IsNaive D.2 (decodeFinSetBool D.1 w₁) ∧
      w₂.length = D.1 ∧ PaperLib.Digraph.IsNaive D.2 (decodeFinSetBool D.1 w₂) := by
  let D : FinDigraph := ⟨3, ⟨fun u v ↦ (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 2)⟩⟩
  refine ⟨D, [true, false, true], [false, true, false], by decide, rfl, ?_, rfl, ?_⟩
  · rw [isNaive_iff_forall_notMem_selfAttackSet_or_incident]
    refine ⟨isConflictFree_iff_forall.mpr fun u hu v hv hadj ↦ ?_, fun z hz ↦ ?_⟩
    · fin_cases u <;> fin_cases v <;> simp [D, mem_decodeFinSetBool_iff] at hu hv hadj
    · fin_cases z
      · simp [D, mem_decodeFinSetBool_iff] at hz
      · exact .inr ⟨0, by simp [D, mem_decodeFinSetBool_iff],
          mem_incidentNeighborSet_iff.mpr (.inr (by simp [D]))⟩
      · simp [D, mem_decodeFinSetBool_iff] at hz
  · rw [isNaive_iff_forall_notMem_selfAttackSet_or_incident]
    refine ⟨isConflictFree_iff_forall.mpr fun u hu v hv hadj ↦ ?_, fun z hz ↦ ?_⟩
    · fin_cases u <;> fin_cases v <;> simp [D, mem_decodeFinSetBool_iff] at hu hv hadj
    · fin_cases z
      · exact .inr ⟨1, by simp [D, mem_decodeFinSetBool_iff],
          mem_incidentNeighborSet_iff.mpr (.inl (by simp [D]))⟩
      · simp [D, mem_decodeFinSetBool_iff] at hz
      · exact .inr ⟨1, by simp [D, mem_decodeFinSetBool_iff],
          mem_incidentNeighborSet_iff.mpr (.inr (by simp [D]))⟩

end PaperLib.Digraph

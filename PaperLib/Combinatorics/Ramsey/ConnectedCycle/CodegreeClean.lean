module

public import PaperLib.Combinatorics.Ramsey.ConnectedMatching
public import Mathlib.Algebra.Order.Floor.Ring

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Codegree Cleaning, Threshold Extraction, and Subpart Allocation

Reusable combinatorial helpers for converting connected fractional matchings in reduced uniform
hypergraphs into monochromatic tight cycles:

1. **Top-down codegree cleaning (`exists_isCodegreeDense_of_sdiff_le`)**: for every `2 ≤ k` and
   `0 < ε`, there exist `ξ > 0` and `t₀ ≥ k` such that every `k`-uniform hypergraph on `Fin t`
   (`t ≥ t₀`) missing at most `ξ * t.choose k` hyperedges contains a subhypergraph satisfying
   `IsCodegreeDense (1 - ε) ε`.
2. **Threshold extraction from `connMatchLimitOne` and `connMatchLimitTwo`**:
   `exists_hasSingleCompFracMatching_of_lt_connMatchLimitOne` and
   `exists_hasTwoCompFracMatching_of_lt_connMatchLimitTwo`.
3. **Disjoint subpart allocation and Frobenius coin decomposition**:
   `exists_pairwiseDisjoint_subsets_of_sum_le`,
   `exists_disjoint_subparts_of_isFracMatching`, and `exists_nat_add_mul_succ_eq`.

## Main declarations

- `Combinatorics.exists_isCodegreeDense_of_sdiff_le`
- `Combinatorics.exists_hasSingleCompFracMatching_of_lt_connMatchLimitOne`
- `Combinatorics.exists_hasTwoCompFracMatching_of_lt_connMatchLimitTwo`
- `Combinatorics.exists_pairwiseDisjoint_subsets_of_sum_le`
- `Combinatorics.exists_disjoint_subparts_of_isFracMatching`
- `Combinatorics.exists_nat_add_mul_succ_eq`
-/

@[expose] public section

open Finset

namespace Combinatorics

open TauCeti TauCeti.UniformHypergraph

/-! ### 1. Top-Down Codegree Cleaning -/

section CodegreeCleaning

private noncomputable def badFromTop {k t : ℕ} (R₀ : UniformHypergraph k (Fin t)) (η : ℝ) :
    ℕ → Finset (Finset (Fin t))
  | 0 => (univ : Finset (Fin t)).powersetCard k \ R₀.edges
  | r + 1 =>
    ((univ : Finset (Fin t)).powersetCard (k - (r + 1))).filter fun S ↦
      η * (t : ℝ) < (#((univ \ S).filter fun v ↦ insert v S ∈ badFromTop R₀ η r) : ℝ)

private lemma mem_badFromTop_zero {k t : ℕ} {R₀ : UniformHypergraph k (Fin t)} {η : ℝ}
    {e : Finset (Fin t)} :
    e ∈ badFromTop R₀ η 0 ↔ e ∈ (univ : Finset (Fin t)).powersetCard k \ R₀.edges :=
  Iff.rfl

private lemma mem_badFromTop_succ {k t r : ℕ} {R₀ : UniformHypergraph k (Fin t)} {η : ℝ}
    {S : Finset (Fin t)} :
    S ∈ badFromTop R₀ η (r + 1) ↔
      S ∈ (univ : Finset (Fin t)).powersetCard (k - (r + 1)) ∧
        η * (t : ℝ) < (#((univ \ S).filter fun v ↦ insert v S ∈ badFromTop R₀ η r) : ℝ) := by
  change S ∈ ((univ : Finset (Fin t)).powersetCard (k - (r + 1))).filter
    (fun S ↦ η * (t : ℝ) < (#((univ \ S).filter fun v ↦ insert v S ∈ badFromTop R₀ η r) : ℝ)) ↔ _
  exact mem_filter

private lemma badFromTop_subset_powersetCard {k t : ℕ} (R₀ : UniformHypergraph k (Fin t)) (η : ℝ) :
    ∀ r : ℕ, badFromTop R₀ η r ⊆ (univ : Finset (Fin t)).powersetCard (k - r)
  | 0 => sdiff_subset
  | _ + 1 => filter_subset _ _

private lemma mul_choose_succ_le {t j : ℕ} :
    (j + 1) * t.choose (j + 1) ≤ t * t.choose j := by
  have h1 : t.choose (j + 1) * (j + 1) = t.choose j * (t - j) := by
    rcases le_or_gt (j + 1) t with hjt | hgt
    · have h := Nat.add_one_mul_choose_eq t j
      have hsub : (t + 1).choose (j + 1) = t.choose j + t.choose (j + 1) :=
        Nat.choose_succ_succ t j
      have htj : t - j + j = t := Nat.sub_add_cancel (by omega)
      nlinarith
    · rw [Nat.choose_eq_zero_of_lt hgt, Nat.sub_eq_zero_of_le (by omega), mul_zero, zero_mul]
  nlinarith [Nat.sub_le t j]

private lemma card_badFromTop_le {k t : ℕ} {R₀ : UniformHypergraph k (Fin t)} {η ξ : ℝ}
    (hη : 0 < η) (hξ : 0 ≤ ξ) (ht : 1 ≤ t)
    (h0 : (#(badFromTop R₀ η 0) : ℝ) ≤ ξ * (t.choose k : ℝ)) :
    ∀ r : ℕ, r ≤ k →
      (#(badFromTop R₀ η r) : ℝ) ≤ (ξ / η ^ r) * (t.choose (k - r) : ℝ)
  | 0, _ => by simpa using h0
  | r + 1, hr1 => by
    have hr : r ≤ k := by omega
    have ih := card_badFromTop_le hη hξ ht h0 r hr
    set j : ℕ := k - (r + 1)
    have hkr : k - r = j + 1 := by omega
    let P := (badFromTop R₀ η (r + 1)).sigma fun S ↦
      (univ \ S).filter fun v ↦ insert v S ∈ badFromTop R₀ η r
    let Q := (badFromTop R₀ η r).sigma fun U ↦ U
    have hinj : ∀ p₁ ∈ P, ∀ p₂ ∈ P,
        (⟨insert p₁.2 p₁.1, p₁.2⟩ : Σ _ : Finset (Fin t), Fin t) =
          ⟨insert p₂.2 p₂.1, p₂.2⟩ → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ hEq
      have hv : p₁.2 = p₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      have hU : insert p₁.2 p₁.1 = insert p₂.2 p₂.1 := (Sigma.mk.inj_iff.mp hEq).1
      rcases mem_sigma.mp hp₁ with ⟨_, hv₁⟩
      rcases mem_sigma.mp hp₂ with ⟨_, hv₂⟩
      have hnot₁ : p₁.2 ∉ p₁.1 := (mem_sdiff.mp (mem_filter.mp hv₁).1).2
      have hnot₂ : p₂.2 ∉ p₂.1 := (mem_sdiff.mp (mem_filter.mp hv₂).1).2
      have hS : p₁.1 = p₂.1 := by
        have her : (insert p₁.2 p₁.1).erase p₁.2 = (insert p₂.2 p₂.1).erase p₂.2 := by
          rw [hU, hv]
        rwa [erase_insert hnot₁, erase_insert hnot₂] at her
      exact Sigma.ext hS (heq_of_eq hv)
    have hmaps : ∀ p ∈ P,
        (⟨insert p.2 p.1, p.2⟩ : Σ _ : Finset (Fin t), Fin t) ∈ Q := by
      intro p hp
      rcases mem_sigma.mp hp with ⟨_, hvp⟩
      exact mem_sigma.mpr ⟨(mem_filter.mp hvp).2, mem_insert_self p.2 p.1⟩
    have hP_le_Q : #P ≤ #Q :=
      card_le_card_of_injOn (fun p ↦ ⟨insert p.2 p.1, p.2⟩) hmaps hinj
    have hQ_eq : #Q = (j + 1) * #(badFromTop R₀ η r) := by
      rw [card_sigma]
      have hcardU : ∀ U ∈ badFromTop R₀ η r, #U = j + 1 := fun U hU ↦ by
        have hmem := badFromTop_subset_powersetCard R₀ η r hU
        rw [hkr] at hmem
        exact (mem_powersetCard.mp hmem).2
      rw [sum_congr rfl hcardU, sum_const, smul_eq_mul, mul_comm]
    have hP_ge : (#(badFromTop R₀ η (r + 1)) : ℝ) * (η * (t : ℝ)) ≤ (#P : ℝ) := by
      have hsum : ∑ _S ∈ badFromTop R₀ η (r + 1), η * (t : ℝ) ≤
          ∑ S ∈ badFromTop R₀ η (r + 1),
            (#((univ \ S).filter fun v ↦ insert v S ∈ badFromTop R₀ η r) : ℝ) :=
        sum_le_sum fun S hS ↦ (mem_badFromTop_succ.mp hS).2.le
      rw [sum_const, nsmul_eq_mul] at hsum
      rw [card_sigma, Nat.cast_sum]
      exact hsum
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hηt_pos : 0 < η * (t : ℝ) := mul_pos hη ht_pos
    have hcomb_nat : (j + 1 : ℝ) * (t.choose (j + 1) : ℝ) ≤ (t : ℝ) * (t.choose j : ℝ) := by
      exact_mod_cast mul_choose_succ_le
    have hstep1 : (#(badFromTop R₀ η (r + 1)) : ℝ) * (η * (t : ℝ)) ≤
        (j + 1 : ℝ) * (#(badFromTop R₀ η r) : ℝ) := by
      have hPQ : (#P : ℝ) ≤ (#Q : ℝ) := Nat.cast_le.mpr hP_le_Q
      have hQr : (#Q : ℝ) = (j + 1 : ℝ) * (#(badFromTop R₀ η r) : ℝ) := by exact_mod_cast hQ_eq
      linarith
    have hstep2 : (j + 1 : ℝ) * (#(badFromTop R₀ η r) : ℝ) ≤
        (ξ / η ^ r) * ((t : ℝ) * (t.choose j : ℝ)) := by
      rw [hkr] at ih
      calc (j + 1 : ℝ) * (#(badFromTop R₀ η r) : ℝ)
          ≤ (j + 1 : ℝ) * ((ξ / η ^ r) * (t.choose (j + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (ξ / η ^ r) * ((j + 1 : ℝ) * (t.choose (j + 1) : ℝ)) := by ring
        _ ≤ (ξ / η ^ r) * ((t : ℝ) * (t.choose j : ℝ)) :=
            mul_le_mul_of_nonneg_left hcomb_nat (div_nonneg hξ (pow_nonneg hη.le r))
    have hmul : (#(badFromTop R₀ η (r + 1)) : ℝ) * (η * (t : ℝ)) ≤
        ((ξ / η ^ (r + 1)) * (t.choose j : ℝ)) * (η * (t : ℝ)) := by
      have hrew : (ξ / η ^ r) * ((t : ℝ) * (t.choose j : ℝ)) =
          ((ξ / η ^ (r + 1)) * (t.choose j : ℝ)) * (η * (t : ℝ)) := by
        rw [pow_succ]
        have hη_ne : η ≠ 0 := hη.ne'
        field_simp
      linarith
    exact le_of_mul_le_mul_right hmul hηt_pos

private def IsGoodCleanSet {k t : ℕ} (R₀ : UniformHypergraph k (Fin t)) (η : ℝ)
    (X : Finset (Fin t)) : Prop :=
  ∀ A ⊆ X, A ∉ badFromTop R₀ η (k - #A)

private noncomputable def goodCleanStep {k t : ℕ} (R₀ : UniformHypergraph k (Fin t)) (η : ℝ)
    (S : Finset (Fin t)) (L : List (Fin t)) : Finset (List (Fin t)) :=
  (@Finset.filter _ (fun v ↦ IsGoodCleanSet R₀ η (insert v (S ∪ L.toFinset)))
    (Classical.decPred _) (univ \ (S ∪ L.toFinset))).image (fun v ↦ v :: L)

private noncomputable def goodCleanLists {k t : ℕ} (R₀ : UniformHypergraph k (Fin t)) (η : ℝ)
    (S : Finset (Fin t)) : ℕ → Finset (List (Fin t))
  | 0 => {[]}
  | m + 1 => (goodCleanLists R₀ η S m).biUnion (goodCleanStep R₀ η S)

private lemma mem_goodCleanLists_props {k t : ℕ} {R₀ : UniformHypergraph k (Fin t)} {η : ℝ}
    {S : Finset (Fin t)} (hS : IsGoodCleanSet R₀ η S) :
    ∀ {m : ℕ} {L : List (Fin t)}, L ∈ goodCleanLists R₀ η S m →
      L.length = m ∧ L.Nodup ∧ Disjoint S L.toFinset ∧ IsGoodCleanSet R₀ η (S ∪ L.toFinset)
  | 0, L, hL => by
    have hEq : L = [] := mem_singleton.mp hL
    subst hEq
    exact ⟨rfl, List.nodup_nil, by simp, by simpa using hS⟩
  | m + 1, L, hL => by
    unfold goodCleanLists goodCleanStep at hL
    rcases mem_biUnion.mp hL with ⟨L', hL', hvL⟩
    rcases mem_image.mp hvL with ⟨v, hv, rfl⟩
    obtain ⟨hlen, hnodup, hdisj, _⟩ := mem_goodCleanLists_props hS hL'
    have hmem_f : v ∈ univ \ (S ∪ L'.toFinset) ∧
        IsGoodCleanSet R₀ η (insert v (S ∪ L'.toFinset)) := by
      exact @Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.mp hv
    have hnot : v ∉ S ∪ L'.toFinset := (mem_sdiff.mp hmem_f.1).2
    have hgood : IsGoodCleanSet R₀ η (insert v (S ∪ L'.toFinset)) := hmem_f.2
    have hvS : v ∉ S := fun h ↦ hnot (mem_union_left _ h)
    have hvL' : v ∉ L' := fun h ↦ hnot (mem_union_right _ (List.mem_toFinset.mpr h))
    refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hvL', hnodup⟩, ?_, ?_⟩
    · rw [List.toFinset_cons]
      exact disjoint_insert_right.mpr ⟨hvS, hdisj⟩
    · rw [List.toFinset_cons, union_insert]
      exact hgood

private lemma card_good_extensions_ge {k t : ℕ} {R₀ : UniformHypergraph k (Fin t)} {η : ℝ}
    (hη : 0 ≤ η) {X : Finset (Fin t)} (hXk : #X < k) (hgood : IsGoodCleanSet R₀ η X) :
    ((t : ℝ) - (k : ℝ) - (2 ^ k : ℝ) * η * (t : ℝ)) ≤
      (#(@Finset.filter _ (fun v ↦ IsGoodCleanSet R₀ η (insert v X))
        (Classical.decPred _) (univ \ X)) : ℝ) := by
  classical
  let G := (univ \ X).filter fun v ↦ IsGoodCleanSet R₀ η (insert v X)
  let B := X.powerset.biUnion fun A ↦
    (univ \ A).filter fun v ↦ insert v A ∈ badFromTop R₀ η (k - (#A + 1))
  have huniv_sub : (univ : Finset (Fin t)) ⊆ G ∪ (X ∪ B) := by
    intro v _
    by_cases hvX : v ∈ X
    · exact mem_union_right _ (mem_union_left _ hvX)
    · by_cases hvG : IsGoodCleanSet R₀ η (insert v X)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvX⟩, hvG⟩)
      · refine mem_union_right _ (mem_union_right _ ?_)
        unfold IsGoodCleanSet at hvG
        push Not at hvG
        rcases hvG with ⟨C, hCsub, hCbad⟩
        by_cases hvC : v ∈ C
        · let A := C.erase v
          have hAX : A ⊆ X := by
            intro x hx
            rcases mem_insert.mp (hCsub (erase_subset v C hx)) with rfl | hxX
            · exact ((mem_erase.mp hx).1 rfl).elim
            · exact hxX
          have hvA : v ∉ A := notMem_erase v C
          have hins : insert v A = C := insert_erase hvC
          have hcardC : #C = #A + 1 := by
            rw [← hins, card_insert_of_notMem hvA]
          refine mem_biUnion.mpr ⟨A, mem_powerset.mpr hAX, mem_filter.mpr ⟨?_, ?_⟩⟩
          · exact mem_sdiff.mpr ⟨mem_univ v, hvA⟩
          · rw [hins, ← hcardC]
            exact hCbad
        · have hCX : C ⊆ X := by
            intro x hx
            rcases mem_insert.mp (hCsub hx) with rfl | hxX
            · exact (hvC hx).elim
            · exact hxX
          exact (hgood C hCX hCbad).elim
  have hB_le : (#B : ℝ) ≤ (2 ^ k : ℝ) * η * (t : ℝ) := by
    have h1 : (#B : ℝ) ≤ ∑ A ∈ X.powerset,
        (#((univ \ A).filter fun v ↦ insert v A ∈ badFromTop R₀ η (k - (#A + 1))) : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hterm : ∀ A ∈ X.powerset,
        (#((univ \ A).filter fun v ↦ insert v A ∈ badFromTop R₀ η (k - (#A + 1))) : ℝ) ≤
          η * (t : ℝ) := by
      intro A hA
      have hAX : A ⊆ X := mem_powerset.mp hA
      have hAk : #A < k := (card_le_card hAX).trans_lt hXk
      set r := k - (#A + 1)
      have hkr : k - #A = r + 1 := by omega
      have hnotbad : A ∉ badFromTop R₀ η (r + 1) := by
        rw [← hkr]
        exact hgood A hAX
      have hApow : A ∈ (univ : Finset (Fin t)).powersetCard (k - (r + 1)) := by
        refine mem_powersetCard.mpr ⟨subset_univ A, ?_⟩
        omega
      by_contra hgt
      push Not at hgt
      exact hnotbad (mem_badFromTop_succ.mpr ⟨hApow, hgt⟩)
    have hpow_le : (#X.powerset : ℝ) ≤ (2 ^ k : ℝ) := by
      rw [card_powerset]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hXk.le
    calc (#B : ℝ)
        ≤ ∑ _A ∈ X.powerset, η * (t : ℝ) := h1.trans (sum_le_sum hterm)
      _ = (#X.powerset : ℝ) * (η * (t : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ k : ℝ) * (η * (t : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_le (mul_nonneg hη (Nat.cast_nonneg t))
      _ = (2 ^ k : ℝ) * η * (t : ℝ) := by ring
  have ht_le : t ≤ #G + (#X + #B) :=
    calc t = #(univ : Finset (Fin t)) := by simp
      _ ≤ #(G ∪ (X ∪ B)) := card_le_card huniv_sub
      _ ≤ #G + #(X ∪ B) := card_union_le G (X ∪ B)
      _ ≤ #G + (#X + #B) := Nat.add_le_add_left (card_union_le X B) #G
  have ht_r : (t : ℝ) ≤ (#G : ℝ) + ((#X : ℝ) + (#B : ℝ)) := by exact_mod_cast ht_le
  have hX_r : (#X : ℝ) ≤ (k : ℝ) := by exact_mod_cast hXk.le
  linarith

private lemma card_goodCleanLists_ge {k t : ℕ} {R₀ : UniformHypergraph k (Fin t)} {η c : ℝ}
    (hη : 0 ≤ η) (hc0 : 0 ≤ c)
    (hc : c ≤ (t : ℝ) - (k : ℝ) - (2 ^ k : ℝ) * η * (t : ℝ))
    {S : Finset (Fin t)} (hgood : IsGoodCleanSet R₀ η S) :
    ∀ m : ℕ, #S + m ≤ k → c ^ m ≤ (#(goodCleanLists R₀ η S m) : ℝ)
  | 0, _ => by
    unfold goodCleanLists
    simp
  | m + 1, hm => by
    have ih := card_goodCleanLists_ge hη hc0 hc hgood m (by omega)
    let fiber := goodCleanStep R₀ η S
    have hdisj : (goodCleanLists R₀ η S m : Set (List (Fin t))).PairwiseDisjoint fiber := by
      intro L₁ _ L₂ _ hne
      refine disjoint_left.mpr fun M hM₁ hM₂ ↦ hne ?_
      rcases mem_image.mp hM₁ with ⟨v₁, _, hEq₁⟩
      rcases mem_image.mp hM₂ with ⟨v₂, _, hEq₂⟩
      exact List.cons.inj (hEq₁.trans hEq₂.symm) |>.2
    have hcard_eq : #(goodCleanLists R₀ η S (m + 1)) =
        ∑ L ∈ goodCleanLists R₀ η S m, #(fiber L) :=
      card_biUnion hdisj
    have hfiber_ge : ∀ L ∈ goodCleanLists R₀ η S m, c ≤ (#(fiber L) : ℝ) := by
      intro L hL
      obtain ⟨hlen, hnodup, hdisjSL, hgoodSL⟩ := mem_goodCleanLists_props hgood hL
      have hcardSL : #(S ∪ L.toFinset) < k := by
        rw [card_union_of_disjoint hdisjSL, List.card_toFinset, hnodup.dedup, hlen]
        omega
      have hinj : Function.Injective (fun v : Fin t ↦ v :: L) :=
        fun _ _ h ↦ (List.cons.inj h).1
      have hcard_im : #(fiber L) =
          #(@Finset.filter _ (fun v ↦ IsGoodCleanSet R₀ η (insert v (S ∪ L.toFinset)))
            (Classical.decPred _) (univ \ (S ∪ L.toFinset))) :=
        card_image_of_injective _ hinj
      rw [hcard_im]
      exact hc.trans (card_good_extensions_ge hη hcardSL hgoodSL)
    rw [pow_succ, hcard_eq, Nat.cast_sum]
    calc c ^ m * c
        ≤ (#(goodCleanLists R₀ η S m) : ℝ) * c := mul_le_mul_of_nonneg_right ih hc0
      _ = ∑ _L ∈ goodCleanLists R₀ η S m, c := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ L ∈ goodCleanLists R₀ η S m, (#(fiber L) : ℝ) := sum_le_sum hfiber_ge

private lemma card_nodup_lists_subset_le {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (W : Finset α) (F : Finset (List α)),
      #W = m → (∀ L ∈ F, L.length = m ∧ L.Nodup ∧ L.toFinset ⊆ W) → #F ≤ m.factorial
  | 0, _, F, _, hF => by
    have hsub : F ⊆ {[]} := by
      intro L hL
      exact mem_singleton.mpr (List.eq_nil_of_length_eq_zero (hF L hL).1)
    exact (card_le_card hsub).trans (by simp)
  | m + 1, W, F, hW, hF => by
    let part : α → Finset (List α) := fun a ↦ F.filter fun L ↦ L.head? = some a
    have hFsub : F ⊆ W.biUnion part := by
      intro L hL
      obtain ⟨hlen, _, hsubW⟩ := hF L hL
      cases L with
      | nil => simp at hlen
      | cons a L' =>
        have haW : a ∈ W := hsubW (List.mem_toFinset.mpr List.mem_cons_self)
        exact mem_biUnion.mpr ⟨a, haW, mem_filter.mpr ⟨hL, rfl⟩⟩
    have hpart_le : ∀ a ∈ W, #(part a) ≤ m.factorial := by
      intro a haW
      let F' := (part a).image List.tail
      have hinj : ∀ L₁ ∈ part a, ∀ L₂ ∈ part a, L₁.tail = L₂.tail → L₁ = L₂ := by
        intro L₁ h₁ L₂ h₂ hEq
        cases L₁ with
        | nil =>
          have hhead := (mem_filter.mp h₁).2
          simp at hhead
        | cons x₁ t₁ =>
          cases L₂ with
          | nil =>
            have hhead := (mem_filter.mp h₂).2
            simp at hhead
          | cons x₂ t₂ =>
            have hx₁ : x₁ = a := Option.some.inj (mem_filter.mp h₁).2
            have hx₂ : x₂ = a := Option.some.inj (mem_filter.mp h₂).2
            have ht : t₁ = t₂ := hEq
            rw [hx₁, hx₂, ht]
      have hcard_eq : #(part a) = #F' :=
        (card_image_of_injOn hinj).symm
      have hW' : #(W.erase a) = m := by
        rw [card_erase_of_mem haW, hW]
        omega
      have hF'_props : ∀ t ∈ F', t.length = m ∧ t.Nodup ∧ t.toFinset ⊆ W.erase a := by
        intro t ht
        rcases mem_image.mp ht with ⟨L, hLa, rfl⟩
        obtain ⟨hlen, hnodup, hsubW⟩ := hF L (mem_filter.mp hLa).1
        cases L with
        | nil => simp at hlen
        | cons x t' =>
          have hxa : x = a := Option.some.inj (mem_filter.mp hLa).2
          subst hxa
          obtain ⟨hxnot, hnodupt⟩ := List.nodup_cons.mp hnodup
          refine ⟨by simpa using hlen, hnodupt, fun y hy ↦ ?_⟩
          have hy_ne : y ≠ x := fun hEq ↦ hxnot (hEq ▸ List.mem_toFinset.mp hy)
          exact mem_erase.mpr ⟨hy_ne, hsubW (List.mem_toFinset.mpr (List.mem_cons_of_mem x
            (List.mem_toFinset.mp hy)))⟩
      rw [hcard_eq]
      exact card_nodup_lists_subset_le m (W.erase a) F' hW' hF'_props
    calc #F ≤ #(W.biUnion part) := card_le_card hFsub
      _ ≤ ∑ a ∈ W, #(part a) := card_biUnion_le
      _ ≤ ∑ _a ∈ W, m.factorial := sum_le_sum hpart_le
      _ = #W * m.factorial := by rw [sum_const, smul_eq_mul]
      _ = (m + 1).factorial := by rw [hW, Nat.factorial_succ]

private lemma bernoulli_pow_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * x ≤ (1 - x) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := bernoulli_pow_ge hx0 hx1 m
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)
    rw [pow_succ]
    push_cast
    have hsq : 0 ≤ (m : ℝ) * x ^ 2 := by positivity
    nlinarith

private lemma factorial_mul_choose_le_pow (t m : ℕ) :
    m.factorial * t.choose m ≤ t ^ m := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow t m

/-- **Top-down codegree cleaning**: for every uniformity `2 ≤ k` and error tolerance `0 < ε`,
there exist `ξ > 0` and `t₀ ≥ k` such that for every `t ≥ t₀` and every `k`-uniform hypergraph
`R₀` on `Fin t` missing at most `ξ * t.choose k` hyperedges of `complete k (Fin t)`, there exists a
subhypergraph `R` (`R.edges ⊆ R₀.edges`) satisfying `R.IsCodegreeDense (1 - ε) ε`. -/
theorem exists_isCodegreeDense_of_sdiff_le {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ξ : ℝ) (t₀ : ℕ), 0 < ξ ∧ k ≤ t₀ ∧
      ∀ (t : ℕ), t₀ ≤ t → ∀ (R₀ : UniformHypergraph k (Fin t)),
        (#((univ : Finset (Fin t)).powersetCard k \ R₀.edges) : ℝ) ≤ ξ * (t.choose k : ℝ) →
        ∃ R : UniformHypergraph k (Fin t),
          R.edges ⊆ R₀.edges ∧ R.IsCodegreeDense (1 - ε) ε := by
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le_one : ε' ≤ 1 := min_le_right ε 1
  have hε'_le_ε : ε' ≤ ε := min_le_left ε 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let η : ℝ := ε' / ((2 * (k : ℝ)) * (2 ^ k : ℝ))
  have hη_pos : 0 < η := by positivity
  have hη_le_one : η ≤ 1 := by
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdenom : 1 ≤ (2 * (k : ℝ)) * (2 ^ k : ℝ) := by
      have h1 : (1 : ℝ) ≤ 2 * (k : ℝ) := by linarith
      have h2 : (1 : ℝ) ≤ (2 ^ k : ℝ) := one_le_pow₀ (by norm_num)
      nlinarith
    exact (div_le_one (by positivity)).mpr (hε'_le_one.trans hdenom)
  let ξ : ℝ := (ε' / ((2 ^ k : ℝ) + 1)) * η ^ k
  have hξ_pos : 0 < ξ := by positivity
  let t₀ : ℕ := max k (⌈(2 * (k : ℝ) ^ 2) / ε'⌉₊ + 1)
  refine ⟨ξ, t₀, hξ_pos, le_max_left _ _, fun t ht R₀ hmissing ↦ ?_⟩
  classical
  have hkt : k ≤ t := (le_max_left k _).trans ht
  have ht1 : 1 ≤ t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hξ_div : ξ / η ^ k = ε' / ((2 ^ k : ℝ) + 1) := by
    dsimp [ξ]
    exact mul_div_cancel_right₀ _ (pow_ne_zero k hη_pos.ne')
  have hbad_k_empty : badFromTop R₀ η k = ∅ := by
    have hle := card_badFromTop_le hη_pos hξ_pos.le ht1 hmissing k le_rfl
    rw [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, hξ_div] at hle
    have hlt1 : ε' / ((2 ^ k : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      have h2k : (1 : ℝ) ≤ (2 ^ k : ℝ) := one_le_pow₀ (by norm_num)
      linarith
    have hcard_lt : (#(badFromTop R₀ η k) : ℝ) < 1 := hle.trans_lt hlt1
    have hcard_lt_nat : #(badFromTop R₀ η k) < 1 := by exact_mod_cast hcard_lt
    exact card_eq_zero.mp (by omega)
  let R : UniformHypergraph k (Fin t) :=
    { edges := R₀.edges.filter (IsGoodCleanSet R₀ η)
      edge_card := fun e he ↦ R₀.edge_card e (mem_filter.mp he).1 }
  have hR_sub : R.edges ⊆ R₀.edges := filter_subset _ _
  suffices hdense' : R.IsCodegreeDense (1 - ε') ε' by
    exact ⟨R, hR_sub, hdense'.mono (by linarith) hε'_le_ε⟩
  rw [isCodegreeDense_iff]
  intro i hi1 hik
  rw [Fintype.card_fin]
  have hgood_codeg : ∀ S : Finset (Fin t), #S = i → IsGoodCleanSet R₀ η S →
      (1 - ε') * (t.choose (k - i) : ℝ) ≤ (R.codegree S : ℝ) := by
    intro S hScard hSgood
    have h2kη : (2 ^ k : ℝ) * η = ε' / (2 * (k : ℝ)) := by
      dsimp [η]
      have h2k_ne : (2 ^ k : ℝ) ≠ 0 := by positivity
      field_simp
    have hkt_div : (k : ℝ) / (t : ℝ) ≤ ε' / (2 * (k : ℝ)) := by
      have ht_ge : (2 * (k : ℝ) ^ 2) / ε' ≤ (t : ℝ) := by
        have hnat : ⌈(2 * (k : ℝ) ^ 2) / ε'⌉₊ ≤ t :=
          (Nat.le_succ _).trans ((le_max_right k _).trans ht)
        exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
      rw [div_le_div_iff₀ ht_pos (by positivity)]
      have h1 := (div_le_iff₀ hε'_pos).mp ht_ge
      nlinarith
    let c : ℝ := (1 - ε' / (k : ℝ)) * (t : ℝ)
    have hεk_le_one : ε' / (k : ℝ) ≤ 1 :=
      (div_le_one hk_pos).mpr (hε'_le_one.trans (by exact_mod_cast (by omega : 1 ≤ k)))
    have hc0 : 0 ≤ c := mul_nonneg (sub_nonneg.mpr hεk_le_one) ht_pos.le
    have hc_le : c ≤ (t : ℝ) - (k : ℝ) - (2 ^ k : ℝ) * η * (t : ℝ) := by
      rw [h2kη]
      have hkt_mul : (k : ℝ) ≤ (ε' / (2 * (k : ℝ))) * (t : ℝ) := (div_le_iff₀ ht_pos).mp hkt_div
      have hsplit : c =
          (t : ℝ) - (ε' / (2 * (k : ℝ))) * (t : ℝ) - (ε' / (2 * (k : ℝ))) * (t : ℝ) := by
        dsimp [c]
        ring
      linarith
    have hlists_ge : c ^ (k - i) ≤ (#(goodCleanLists R₀ η S (k - i)) : ℝ) :=
      card_goodCleanLists_ge hη_pos.le hc0 hc_le hSgood (k - i) (by omega)
    let extEdges := R.edges.filter (S ⊆ ·)
    let mapEdge : List (Fin t) → Finset (Fin t) := fun L ↦ S ∪ L.toFinset
    have hmaps : ∀ L ∈ goodCleanLists R₀ η S (k - i), mapEdge L ∈ extEdges := by
      intro L hL
      obtain ⟨hlen, hnodup, hdisjSL, hgoodE⟩ := mem_goodCleanLists_props hSgood hL
      have hcardE : #(mapEdge L) = k := by
        dsimp [mapEdge]
        rw [card_union_of_disjoint hdisjSL, List.card_toFinset, hnodup.dedup, hlen, hScard]
        omega
      have he_mem_R₀ : mapEdge L ∈ R₀.edges := by
        have hnot0 : mapEdge L ∉ badFromTop R₀ η 0 := by
          have h := hgoodE (mapEdge L) Subset.rfl
          rwa [hcardE, Nat.sub_self] at h
        have hpow : mapEdge L ∈ (univ : Finset (Fin t)).powersetCard k :=
          mem_powersetCard.mpr ⟨subset_univ _, hcardE⟩
        by_contra hnotR₀
        exact hnot0 (mem_sdiff.mpr ⟨hpow, hnotR₀⟩)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨he_mem_R₀, hgoodE⟩, subset_union_left⟩
    have hlists_le : #(goodCleanLists R₀ η S (k - i)) ≤ (k - i).factorial * #extEdges := by
      have hsub : goodCleanLists R₀ η S (k - i) ⊆
          extEdges.biUnion fun e ↦
            (goodCleanLists R₀ η S (k - i)).filter fun L ↦ mapEdge L = e := by
        intro L hL
        exact mem_biUnion.mpr ⟨mapEdge L, hmaps L hL, mem_filter.mpr ⟨hL, rfl⟩⟩
      have hfib : ∀ e ∈ extEdges,
          #((goodCleanLists R₀ η S (k - i)).filter fun L ↦ mapEdge L = e) ≤
            (k - i).factorial := by
        intro e he
        have he_card : #e = k := R.edge_card e (mem_filter.mp he).1
        have hSe : S ⊆ e := (mem_filter.mp he).2
        have hW_card : #(e \ S) = k - i := by
          rw [card_sdiff_of_subset hSe, he_card, hScard]
        refine card_nodup_lists_subset_le (k - i) (e \ S) _ hW_card fun L hLf ↦ ?_
        obtain ⟨hlen, hnodup, hdisjSL, _⟩ :=
          mem_goodCleanLists_props hSgood (mem_filter.mp hLf).1
        have hEq : S ∪ L.toFinset = e := (mem_filter.mp hLf).2
        refine ⟨hlen, hnodup, ?_⟩
        rw [← hEq, union_sdiff_cancel_left hdisjSL]
      calc #(goodCleanLists R₀ η S (k - i))
          ≤ #(extEdges.biUnion fun e ↦
              (goodCleanLists R₀ η S (k - i)).filter fun L ↦ mapEdge L = e) :=
            card_le_card hsub
        _ ≤ ∑ e ∈ extEdges,
              #((goodCleanLists R₀ η S (k - i)).filter fun L ↦ mapEdge L = e) :=
            card_biUnion_le
        _ ≤ ∑ _e ∈ extEdges, (k - i).factorial := sum_le_sum hfib
        _ = #extEdges * (k - i).factorial := by rw [sum_const, smul_eq_mul]
        _ = (k - i).factorial * #extEdges := mul_comm _ _
    have hbern : 1 - ε' ≤ (1 - ε' / (k : ℝ)) ^ (k - i) := by
      have hb := bernoulli_pow_ge (by positivity) hεk_le_one (k - i)
      have hki : ((k - i : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k i
      have hmul : ((k - i : ℕ) : ℝ) * (ε' / (k : ℝ)) ≤ ε' := by
        calc ((k - i : ℕ) : ℝ) * (ε' / (k : ℝ))
            ≤ (k : ℝ) * (ε' / (k : ℝ)) := mul_le_mul_of_nonneg_right hki (by positivity)
          _ = ε' := mul_div_cancel₀ ε' hk_pos.ne'
      linarith
    have hfac_pos : (0 : ℝ) < ((k - i).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac_choose : ((k - i).factorial : ℝ) * (t.choose (k - i) : ℝ) ≤ (t : ℝ) ^ (k - i) := by
      exact_mod_cast factorial_mul_choose_le_pow t (k - i)
    have hcodeg_eq : R.codegree S = #extEdges := UniformHypergraph.codegree_def R S
    rw [hcodeg_eq]
    refine le_of_mul_le_mul_left ?_ hfac_pos
    calc ((k - i).factorial : ℝ) * ((1 - ε') * (t.choose (k - i) : ℝ))
        = (1 - ε') * (((k - i).factorial : ℝ) * (t.choose (k - i) : ℝ)) := by ring
      _ ≤ (1 - ε') * (t : ℝ) ^ (k - i) :=
          mul_le_mul_of_nonneg_left hfac_choose (sub_nonneg.mpr hε'_le_one)
      _ ≤ (1 - ε' / (k : ℝ)) ^ (k - i) * (t : ℝ) ^ (k - i) :=
          mul_le_mul_of_nonneg_right hbern (by positivity)
      _ = c ^ (k - i) := by
          dsimp [c]
          rw [mul_pow]
      _ ≤ (#(goodCleanLists R₀ η S (k - i)) : ℝ) := hlists_ge
      _ ≤ ((k - i).factorial : ℝ) * (#extEdges : ℝ) := by exact_mod_cast hlists_le
  refine ⟨fun S hScard ↦ ?_, ?_⟩
  · by_cases hSgood : IsGoodCleanSet R₀ η S
    · exact Or.inr (hgood_codeg S hScard hSgood)
    · refine Or.inl ?_
      rw [UniformHypergraph.codegree_def, card_eq_zero, filter_eq_empty_iff]
      intro e he hSe
      have he_good : IsGoodCleanSet R₀ η e := (mem_filter.mp he).2
      exact hSgood fun A hAS ↦ he_good A (hAS.trans hSe)
  · let badI := ((univ : Finset (Fin t)).powersetCard i).filter fun S ↦
      ¬ ((1 - ε') * (t.choose (k - i) : ℝ) ≤ (R.codegree S : ℝ))
    let cover := (Icc 1 i).biUnion fun j ↦
      (badFromTop R₀ η (k - j)).biUnion fun A ↦
        ((univ \ A).powersetCard (i - j)).image (fun W ↦ A ∪ W)
    have hsub_cov : badI ⊆ cover := by
      intro S hS
      obtain ⟨hSpow, hSnot⟩ := mem_filter.mp hS
      have hScard : #S = i := (mem_powersetCard.mp hSpow).2
      have hnotGood : ¬ IsGoodCleanSet R₀ η S :=
        fun hg ↦ hSnot (hgood_codeg S hScard hg)
      unfold IsGoodCleanSet at hnotGood
      push Not at hnotGood
      rcases hnotGood with ⟨A, hAS, hAbad⟩
      have hA_ne : A.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty.mp hemp, card_empty, Nat.sub_zero, hbad_k_empty] at hAbad
        exact notMem_empty _ hAbad
      have hj1 : 1 ≤ #A := card_pos.mpr hA_ne
      have hji : #A ≤ i := (card_le_card hAS).trans_eq hScard
      refine mem_biUnion.mpr ⟨#A, mem_Icc.mpr ⟨hj1, hji⟩, ?_⟩
      refine mem_biUnion.mpr ⟨A, hAbad, ?_⟩
      refine mem_image.mpr ⟨S \ A, ?_, union_sdiff_of_subset hAS⟩
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ S) Subset.rfl, ?_⟩
      rw [card_sdiff_of_subset hAS, hScard]
    have hcov_le : (#cover : ℝ) ≤ ε' * (t.choose i : ℝ) := by
      have h1 : #cover ≤ ∑ j ∈ Icc 1 i,
          ∑ A ∈ badFromTop R₀ η (k - j), #(((univ \ A).powersetCard (i - j)).image (A ∪ ·)) := by
        refine card_biUnion_le.trans (sum_le_sum fun j _ ↦ card_biUnion_le)
      have hinner : ∀ j ∈ Icc 1 i,
          (∑ A ∈ badFromTop R₀ η (k - j),
            #(((univ \ A).powersetCard (i - j)).image (A ∪ ·)) : ℝ) ≤
            (ε' / ((2 ^ k : ℝ) + 1)) * ((t.choose i : ℝ) * (i.choose j : ℝ)) := by
        intro j hj
        obtain ⟨hj1, hji⟩ := mem_Icc.mp hj
        have hA_term : ∀ A ∈ badFromTop R₀ η (k - j),
            #(((univ \ A).powersetCard (i - j)).image (A ∪ ·)) ≤ (t - j).choose (i - j) := by
          intro A hA
          have hcardA : #A = j := by
            have hmem := badFromTop_subset_powersetCard R₀ η (k - j) hA
            have hEq := (mem_powersetCard.mp hmem).2
            omega
          calc #(((univ \ A).powersetCard (i - j)).image (A ∪ ·))
              ≤ #((univ \ A).powersetCard (i - j)) := card_image_le
            _ = (t - j).choose (i - j) := by
                rw [card_powersetCard, card_sdiff_of_subset (subset_univ A), card_univ,
                  Fintype.card_fin, hcardA]
        have hsum_nat : ∑ A ∈ badFromTop R₀ η (k - j),
            #(((univ \ A).powersetCard (i - j)).image (A ∪ ·)) ≤
            #(badFromTop R₀ η (k - j)) * (t - j).choose (i - j) :=
          (sum_le_sum hA_term).trans_eq (by rw [sum_const, smul_eq_mul])
        have hbad_j := card_badFromTop_le hη_pos hξ_pos.le ht1 hmissing (k - j) (by omega)
        have hkj : k - (k - j) = j := by omega
        rw [hkj] at hbad_j
        have hpow_ge : η ^ k ≤ η ^ (k - j) :=
          pow_le_pow_of_le_one hη_pos.le hη_le_one (by omega)
        have hdiv_le : ξ / η ^ (k - j) ≤ ε' / ((2 ^ k : ℝ) + 1) := by
          rw [← hξ_div]
          exact div_le_div_of_nonneg_left hξ_pos.le (pow_pos hη_pos k) hpow_ge
        have hchoose_id : t.choose j * (t - j).choose (i - j) = t.choose i * i.choose j :=
          (Nat.choose_mul hji).symm
        have hchoose_r : (t.choose j : ℝ) * ((t - j).choose (i - j) : ℝ) =
            (t.choose i : ℝ) * (i.choose j : ℝ) := by exact_mod_cast hchoose_id
        calc (∑ A ∈ badFromTop R₀ η (k - j),
              #(((univ \ A).powersetCard (i - j)).image (A ∪ ·)) : ℝ)
            ≤ (#(badFromTop R₀ η (k - j)) : ℝ) * ((t - j).choose (i - j) : ℝ) := by
              exact_mod_cast hsum_nat
          _ ≤ ((ξ / η ^ (k - j)) * (t.choose j : ℝ)) * ((t - j).choose (i - j) : ℝ) :=
              mul_le_mul_of_nonneg_right hbad_j (Nat.cast_nonneg _)
          _ = (ξ / η ^ (k - j)) * ((t.choose j : ℝ) * ((t - j).choose (i - j) : ℝ)) := by ring
          _ = (ξ / η ^ (k - j)) * ((t.choose i : ℝ) * (i.choose j : ℝ)) := by rw [hchoose_r]
          _ ≤ (ε' / ((2 ^ k : ℝ) + 1)) * ((t.choose i : ℝ) * (i.choose j : ℝ)) :=
              mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      have hsum_choose : ∑ j ∈ Icc 1 i, (i.choose j : ℝ) ≤ (2 ^ k : ℝ) := by
        have hsub_range : Icc 1 i ⊆ range (i + 1) := fun j hj ↦
          mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)
        calc ∑ j ∈ Icc 1 i, (i.choose j : ℝ)
            ≤ ∑ j ∈ range (i + 1), (i.choose j : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hsub_range (fun _ _ _ ↦ Nat.cast_nonneg _)
          _ = (2 ^ i : ℝ) := by exact_mod_cast Nat.sum_range_choose i
          _ ≤ (2 ^ k : ℝ) := by
              exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : i ≤ k)
      have h1_r : (#cover : ℝ) ≤ ∑ j ∈ Icc 1 i,
          (∑ A ∈ badFromTop R₀ η (k - j),
            #(((univ \ A).powersetCard (i - j)).image (A ∪ ·)) : ℝ) := by
        exact_mod_cast h1
      have hfrac_le : (ε' / ((2 ^ k : ℝ) + 1)) * (2 ^ k : ℝ) ≤ ε' := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      calc (#cover : ℝ)
          ≤ ∑ j ∈ Icc 1 i, (ε' / ((2 ^ k : ℝ) + 1)) * ((t.choose i : ℝ) * (i.choose j : ℝ)) :=
            h1_r.trans (sum_le_sum hinner)
        _ = (ε' / ((2 ^ k : ℝ) + 1)) * (t.choose i : ℝ) * ∑ j ∈ Icc 1 i, (i.choose j : ℝ) := by
            rw [← mul_sum, ← mul_sum]
            ring
        _ ≤ (ε' / ((2 ^ k : ℝ) + 1)) * (t.choose i : ℝ) * (2 ^ k : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_choose (by positivity)
        _ = ((ε' / ((2 ^ k : ℝ) + 1)) * (2 ^ k : ℝ)) * (t.choose i : ℝ) := by ring
        _ ≤ ε' * (t.choose i : ℝ) :=
            mul_le_mul_of_nonneg_right hfrac_le (Nat.cast_nonneg _)
    exact (Nat.cast_le.mpr (card_le_card hsub_cov)).trans hcov_le

end CodegreeCleaning

/-! ### 2. Threshold Extraction from `connMatchLimitOne` and `connMatchLimitTwo` -/

section ThresholdExtract

/-- Converse eventual extraction for `connMatchLimitOne`: if `1 ≤ k` and
`c < connMatchLimitOne k β`, then for all sufficiently small `ε > 0` and all sufficiently large
`t`, every `(1 - ε, ε)`-codegree dense `k`-graph on `Fin t` and every two-colouring admits a
single-component `(β, c * t)`-fractional matching. -/
theorem exists_hasSingleCompFracMatching_of_lt_connMatchLimitOne {k : ℕ} (hk : 1 ≤ k) {β c : ℝ}
    (hlt : c < connMatchLimitOne k β) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
        ∀ (H : UniformHypergraph k (Fin t)), H.IsCodegreeDense (1 - ε) ε →
          ∀ col : Finset (Fin t) → Bool, H.HasSingleCompFracMatching col β (c * (t : ℝ)) := by
  have hinner_nonneg : ∀ ε : ℝ, 0 < ε →
      0 ≤ Filter.liminf (fun n : ℕ ↦ connMatchThresholdOne k β ε n / (n : ℝ)) Filter.atTop := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := isCodegreeDense_complete_of_large.{0} (k := max 2 k) (by omega) hε hε.le
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        0 ≤ connMatchThresholdOne k β ε n / (n : ℝ) ∧
        connMatchThresholdOne k β ε n / (n : ℝ) ≤ 1 / (k : ℝ) := by
      have hev_dense : ∃ m₀ : ℕ, ∀ n : ℕ, m₀ ≤ n →
          (complete k (Fin n)).IsCodegreeDense (1 - ε) ε := by
        by_cases hk2 : 2 ≤ k
        · obtain ⟨m₀, hm₀⟩ := isCodegreeDense_complete_of_large.{0} hk2 hε hε.le
          exact ⟨m₀, fun n hn ↦ hm₀ (Fin n) (by simpa using hn)⟩
        · have hk1 : k = 1 := by omega
          subst hk1
          refine ⟨0, fun n _ ↦ isCodegreeDense_iff.mpr fun i hi1 hik ↦ ?_⟩
          omega
      obtain ⟨m₀, hm₀⟩ := hev_dense
      refine Filter.eventually_atTop.mpr ⟨max 1 m₀, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := (le_max_left 1 m₀).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      obtain ⟨h0, _, htop⟩ := connMatchThreshold_bounds_of_isCodegreeDense (β := β) hk
        ⟨complete k (Fin n), hm₀ n ((le_max_right 1 m₀).trans hn)⟩
      refine ⟨div_nonneg h0 hn_pos.le, ?_⟩
      have hdiv := div_le_div_of_nonneg_right (htop.trans (le_rfl)) hn_pos.le
      have hsimp : ((n : ℝ) / (k : ℝ)) / (n : ℝ) = 1 / (k : ℝ) := by
        rw [div_div, mul_comm, ← div_div, div_self hn_pos.ne']
      have h12 := (connMatchThreshold_bounds_of_isCodegreeDense (β := β) hk
        ⟨complete k (Fin n), hm₀ n ((le_max_right 1 m₀).trans hn)⟩).2.1
      exact (div_le_div_of_nonneg_right h12 hn_pos.le).trans (hsimp ▸ hdiv)
    have hcob : Filter.atTop.IsBoundedUnder (· ≤ ·)
        (fun n : ℕ ↦ connMatchThresholdOne k β ε n / (n : ℝ)) :=
      ⟨1 / (k : ℝ), Filter.eventually_map.mpr (hev.mono fun _ h ↦ h.2)⟩
    exact Filter.le_liminf_of_le hcob.isCoboundedUnder_ge (hev.mono fun _ h ↦ h.1)
  have houter_bdd : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).IsBoundedUnder (· ≥ ·)
      (fun ε : ℝ ↦
        Filter.liminf (fun n : ℕ ↦ connMatchThresholdOne k β ε n / (n : ℝ)) Filter.atTop) :=
    ⟨0, Filter.eventually_map.mpr (Filter.eventually_of_mem self_mem_nhdsWithin hinner_nonneg)⟩
  rw [connMatchLimitOne_def] at hlt
  have hev_outer := Filter.eventually_lt_of_lt_liminf hlt houter_bdd
  rcases Metric.mem_nhdsWithin_iff.mp hev_outer with ⟨ε₀, hε₀_pos, hball⟩
  refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_lt ↦ ?_⟩
  have hε_mem : ε ∈ Metric.ball (0 : ℝ) ε₀ ∩ Set.Ioi 0 := by
    refine ⟨?_, hε_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact hε_lt
  have hlt_in : c < Filter.liminf
      (fun n : ℕ ↦ connMatchThresholdOne k β ε n / (n : ℝ)) Filter.atTop := hball hε_mem
  have hev_dense : ∃ m₀ : ℕ, ∀ n : ℕ, m₀ ≤ n →
      (complete k (Fin n)).IsCodegreeDense (1 - ε) ε := by
    by_cases hk2 : 2 ≤ k
    · obtain ⟨m₀, hm₀⟩ := isCodegreeDense_complete_of_large.{0} hk2 hε_pos hε_pos.le
      exact ⟨m₀, fun n hn ↦ hm₀ (Fin n) (by simpa using hn)⟩
    · have hk1 : k = 1 := by omega
      subst hk1
      refine ⟨0, fun n _ ↦ isCodegreeDense_iff.mpr fun i hi1 hik ↦ ?_⟩
      omega
  obtain ⟨m₀, hm₀⟩ := hev_dense
  have hinner_bdd : Filter.atTop.IsBoundedUnder (· ≥ ·)
      (fun n : ℕ ↦ connMatchThresholdOne k β ε n / (n : ℝ)) := by
    refine ⟨0, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨max 1 m₀, fun n hn ↦ ?_⟩)⟩
    have hn1 : 1 ≤ n := (le_max_left 1 m₀).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    exact div_nonneg (connMatchThreshold_bounds_of_isCodegreeDense (β := β) hk
      ⟨complete k (Fin n), hm₀ n ((le_max_right 1 m₀).trans hn)⟩).1 hn_pos.le
  have hev_n := Filter.eventually_lt_of_lt_liminf hlt_in hinner_bdd
  rcases Filter.eventually_atTop.mp hev_n with ⟨n₁, hn₁⟩
  refine ⟨max 1 (max m₀ n₁), le_max_left 1 _, fun t ht H hHd col ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left 1 _).trans ht
  have ht_n₁ : n₁ ≤ t := ((le_max_right m₀ n₁).trans (le_max_right 1 _)).trans ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hct_lt : c * (t : ℝ) < connMatchThresholdOne k β ε t :=
    (lt_div_iff₀ ht_pos).mp (hn₁ t ht_n₁)
  rw [connMatchThresholdOne_def] at hct_lt
  let S := {μ : ℝ | ∀ (H' : UniformHypergraph k (Fin t)), H'.IsCodegreeDense (1 - ε) ε →
    ∀ col' : Finset (Fin t) → Bool, H'.HasSingleCompFracMatching col' β μ}
  have hS_ne : S.Nonempty := ⟨0, fun H' _ col' ↦ hasSingleCompFracMatching_zero H' col' β le_rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(t : ℝ) / (k : ℝ), fun μ hμ ↦ ?_⟩
    have hmul := (hμ H hHd (fun _ ↦ false)).mul_le_card
    rw [Fintype.card_fin] at hmul
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact (le_div_iff₀ hk_pos).mpr (by linarith)
  obtain ⟨μ, hμS, hμ_gt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hct_lt
  exact (hμS H hHd col).mono le_rfl hμ_gt.le

/-- Converse eventual extraction for `connMatchLimitTwo`: if `1 ≤ k` and
`c < connMatchLimitTwo k β`, then for all sufficiently small `ε > 0` and all sufficiently large
`t`, every `(1 - ε, ε)`-codegree dense `k`-graph on `Fin t` and every two-colouring admits a
two-component `(β, c * t)`-fractional matching. -/
theorem exists_hasTwoCompFracMatching_of_lt_connMatchLimitTwo {k : ℕ} (hk : 1 ≤ k) {β c : ℝ}
    (hlt : c < connMatchLimitTwo k β) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
        ∀ (H : UniformHypergraph k (Fin t)), H.IsCodegreeDense (1 - ε) ε →
          ∀ col : Finset (Fin t) → Bool, H.HasTwoCompFracMatching col β (c * (t : ℝ)) := by
  have hinner_nonneg : ∀ ε : ℝ, 0 < ε →
      0 ≤ Filter.liminf (fun n : ℕ ↦ connMatchThresholdTwo k β ε n / (n : ℝ)) Filter.atTop := by
    intro ε hε
    have hev_dense : ∃ m₀ : ℕ, ∀ n : ℕ, m₀ ≤ n →
        (complete k (Fin n)).IsCodegreeDense (1 - ε) ε := by
      by_cases hk2 : 2 ≤ k
      · obtain ⟨m₀, hm₀⟩ := isCodegreeDense_complete_of_large.{0} hk2 hε hε.le
        exact ⟨m₀, fun n hn ↦ hm₀ (Fin n) (by simpa using hn)⟩
      · have hk1 : k = 1 := by omega
        subst hk1
        refine ⟨0, fun n _ ↦ isCodegreeDense_iff.mpr fun i hi1 hik ↦ ?_⟩
        omega
    obtain ⟨m₀, hm₀⟩ := hev_dense
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        0 ≤ connMatchThresholdTwo k β ε n / (n : ℝ) ∧
        connMatchThresholdTwo k β ε n / (n : ℝ) ≤ 1 / (k : ℝ) := by
      refine Filter.eventually_atTop.mpr ⟨max 1 m₀, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := (le_max_left 1 m₀).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      obtain ⟨h0, h12, htop⟩ := connMatchThreshold_bounds_of_isCodegreeDense (β := β) hk
        ⟨complete k (Fin n), hm₀ n ((le_max_right 1 m₀).trans hn)⟩
      refine ⟨div_nonneg (h0.trans h12) hn_pos.le, ?_⟩
      have hdiv := div_le_div_of_nonneg_right htop hn_pos.le
      have hsimp : ((n : ℝ) / (k : ℝ)) / (n : ℝ) = 1 / (k : ℝ) := by
        rw [div_div, mul_comm, ← div_div, div_self hn_pos.ne']
      exact hsimp ▸ hdiv
    have hcob : Filter.atTop.IsBoundedUnder (· ≤ ·)
        (fun n : ℕ ↦ connMatchThresholdTwo k β ε n / (n : ℝ)) :=
      ⟨1 / (k : ℝ), Filter.eventually_map.mpr (hev.mono fun _ h ↦ h.2)⟩
    exact Filter.le_liminf_of_le hcob.isCoboundedUnder_ge (hev.mono fun _ h ↦ h.1)
  have houter_bdd : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).IsBoundedUnder (· ≥ ·)
      (fun ε : ℝ ↦
        Filter.liminf (fun n : ℕ ↦ connMatchThresholdTwo k β ε n / (n : ℝ)) Filter.atTop) :=
    ⟨0, Filter.eventually_map.mpr (Filter.eventually_of_mem self_mem_nhdsWithin hinner_nonneg)⟩
  rw [connMatchLimitTwo_def] at hlt
  have hev_outer := Filter.eventually_lt_of_lt_liminf hlt houter_bdd
  rcases Metric.mem_nhdsWithin_iff.mp hev_outer with ⟨ε₀, hε₀_pos, hball⟩
  refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_lt ↦ ?_⟩
  have hε_mem : ε ∈ Metric.ball (0 : ℝ) ε₀ ∩ Set.Ioi 0 := by
    refine ⟨?_, hε_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact hε_lt
  have hlt_in : c < Filter.liminf
      (fun n : ℕ ↦ connMatchThresholdTwo k β ε n / (n : ℝ)) Filter.atTop := hball hε_mem
  have hev_dense : ∃ m₀ : ℕ, ∀ n : ℕ, m₀ ≤ n →
      (complete k (Fin n)).IsCodegreeDense (1 - ε) ε := by
    by_cases hk2 : 2 ≤ k
    · obtain ⟨m₀, hm₀⟩ := isCodegreeDense_complete_of_large.{0} hk2 hε_pos hε_pos.le
      exact ⟨m₀, fun n hn ↦ hm₀ (Fin n) (by simpa using hn)⟩
    · have hk1 : k = 1 := by omega
      subst hk1
      refine ⟨0, fun n _ ↦ isCodegreeDense_iff.mpr fun i hi1 hik ↦ ?_⟩
      omega
  obtain ⟨m₀, hm₀⟩ := hev_dense
  have hinner_bdd : Filter.atTop.IsBoundedUnder (· ≥ ·)
      (fun n : ℕ ↦ connMatchThresholdTwo k β ε n / (n : ℝ)) := by
    refine ⟨0, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨max 1 m₀, fun n hn ↦ ?_⟩)⟩
    have hn1 : 1 ≤ n := (le_max_left 1 m₀).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    obtain ⟨h0, h12, _⟩ := connMatchThreshold_bounds_of_isCodegreeDense (β := β) hk
      ⟨complete k (Fin n), hm₀ n ((le_max_right 1 m₀).trans hn)⟩
    exact div_nonneg (h0.trans h12) hn_pos.le
  have hev_n := Filter.eventually_lt_of_lt_liminf hlt_in hinner_bdd
  rcases Filter.eventually_atTop.mp hev_n with ⟨n₁, hn₁⟩
  refine ⟨max 1 (max m₀ n₁), le_max_left 1 _, fun t ht H hHd col ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left 1 _).trans ht
  have ht_n₁ : n₁ ≤ t := ((le_max_right m₀ n₁).trans (le_max_right 1 _)).trans ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hct_lt : c * (t : ℝ) < connMatchThresholdTwo k β ε t :=
    (lt_div_iff₀ ht_pos).mp (hn₁ t ht_n₁)
  rw [connMatchThresholdTwo_def] at hct_lt
  let S := {μ : ℝ | ∀ (H' : UniformHypergraph k (Fin t)), H'.IsCodegreeDense (1 - ε) ε →
    ∀ col' : Finset (Fin t) → Bool, H'.HasTwoCompFracMatching col' β μ}
  have hS_ne : S.Nonempty := ⟨0, fun H' _ col' ↦ hasTwoCompFracMatching_zero H' col' β le_rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(t : ℝ) / (k : ℝ), fun μ hμ ↦ ?_⟩
    have hmul := (hμ H hHd (fun _ ↦ false)).mul_le_card
    rw [Fintype.card_fin] at hmul
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact (le_div_iff₀ hk_pos).mpr (by linarith)
  obtain ⟨μ, hμS, hμ_gt⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hct_lt
  exact (hμS H hHd col).mono le_rfl hμ_gt.le

end ThresholdExtract

/-! ### 3. Disjoint Subpart Allocation and Frobenius Coin Decomposition -/

section SubpartAndFrobenius

/-- Whenever `∑ x ∈ I, sz x ≤ #A`, there exists a pairwise-disjoint family `f : ι → Finset V` of
subsets of `A` with `#(f x) = sz x` for every `x ∈ I` and `f x = ∅` outside `I`. -/
theorem exists_pairwiseDisjoint_subsets_of_sum_le {ι V : Type*}
    (I : Finset ι) (sz : ι → ℕ) (A : Finset V) (hsum : ∑ x ∈ I, sz x ≤ #A) :
    ∃ f : ι → Finset V,
      (∀ x ∈ I, f x ⊆ A ∧ #(f x) = sz x) ∧
      (∀ x, x ∉ I → f x = ∅) ∧
      (I : Set ι).PairwiseDisjoint f := by
  classical
  induction I using Finset.induction_on generalizing A with
  | empty =>
    exact ⟨fun _ ↦ ∅, fun _ h ↦ (notMem_empty _ h).elim, fun _ _ ↦ rfl, by simp⟩
  | @insert a J ha ih =>
    rw [sum_insert ha] at hsum
    have hsz_a : sz a ≤ #A := by omega
    obtain ⟨B, hBA, hBcard⟩ := exists_subset_card_eq hsz_a
    have hsumJ : ∑ x ∈ J, sz x ≤ #(A \ B) := by
      rw [card_sdiff_of_subset hBA, hBcard]
      omega
    obtain ⟨g, hg_mem, hg_out, hg_disj⟩ := ih (A \ B) hsumJ
    let f : ι → Finset V := fun x ↦ if x = a then B else g x
    refine ⟨f, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxJ
      · simp [f, hBA, hBcard]
      · have hne : x ≠ a := fun hEq ↦ ha (hEq ▸ hxJ)
        simp only [f, hne, ↓reduceIte]
        exact ⟨(hg_mem x hxJ).1.trans sdiff_subset, (hg_mem x hxJ).2⟩
    · intro x hx
      have hxa : x ≠ a := fun hEq ↦ hx (hEq ▸ mem_insert_self a J)
      have hxJ : x ∉ J := fun hJ ↦ hx (mem_insert_of_mem hJ)
      simp [f, hxa, hg_out x hxJ]
    · rw [coe_insert]
      refine Set.PairwiseDisjoint.insert ?_ ?_
      · intro x hx y hy hne
        have hxa : x ≠ a := fun hEq ↦ ha (hEq ▸ hx)
        have hya : y ≠ a := fun hEq ↦ ha (hEq ▸ hy)
        change Disjoint (if x = a then B else g x) (if y = a then B else g y)
        rw [ite_eq_right hxa, ite_eq_right hya]
        exact hg_disj hx hy hne
      · intro x hx _
        have hxa : x ≠ a := fun hEq ↦ ha (hEq ▸ hx)
        simp only [f, ↓reduceIte, hxa]
        exact Disjoint.mono_right (hg_mem x hx).1 disjoint_sdiff_self_right

/-- Given a fractional matching `φ` on a reduced hypergraph `R` on `Fin t` and clusters
`M_part : Fin t → Finset V` of cardinality at least `m`, there exist subparts
`subP : Finset (Fin t) → Fin t → Finset V` such that for each `i : Fin t`, the family
`e ↦ subP e i` (`e ∈ R.edges.filter (i ∈ ·)`) consists of pairwise-disjoint subsets of `M_part i`
with exact cardinality `⌊φ e * (m : ℝ)⌋₊`. -/
theorem exists_disjoint_subparts_of_isFracMatching {k t m : ℕ} {V : Type*}
    {R : UniformHypergraph k (Fin t)} {φ : Finset (Fin t) → ℝ} (hφ : R.IsFracMatching φ)
    (M_part : Fin t → Finset V) (hcard : ∀ i : Fin t, m ≤ #(M_part i)) :
    ∃ subP : Finset (Fin t) → Fin t → Finset V,
      (∀ e ∈ R.edges, ∀ i ∈ e,
        subP e i ⊆ M_part i ∧ #(subP e i) = ⌊φ e * (m : ℝ)⌋₊) ∧
      (∀ i : Fin t, ((R.edges.filter (i ∈ ·) : Finset (Finset (Fin t))) :
        Set (Finset (Fin t))).PairwiseDisjoint (fun e ↦ subP e i)) := by
  classical
  have hex : ∀ i : Fin t, ∃ f : Finset (Fin t) → Finset V,
      (∀ e ∈ R.edges.filter (i ∈ ·), f e ⊆ M_part i ∧ #(f e) = ⌊φ e * (m : ℝ)⌋₊) ∧
      (∀ e, e ∉ R.edges.filter (i ∈ ·) → f e = ∅) ∧
      ((R.edges.filter (i ∈ ·) : Finset (Finset (Fin t))) :
        Set (Finset (Fin t))).PairwiseDisjoint f := by
    intro i
    apply exists_pairwiseDisjoint_subsets_of_sum_le
    have hsum_r : ((∑ e ∈ R.edges.filter (i ∈ ·), ⌊φ e * (m : ℝ)⌋₊ : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [Nat.cast_sum]
      calc ∑ e ∈ R.edges.filter (i ∈ ·), (⌊φ e * (m : ℝ)⌋₊ : ℝ)
          ≤ ∑ e ∈ R.edges.filter (i ∈ ·), φ e * (m : ℝ) :=
            sum_le_sum fun e _ ↦ Nat.floor_le (mul_nonneg ((isFracMatching_iff.mp hφ).1 e)
              (Nat.cast_nonneg m))
        _ = (∑ e ∈ R.edges.filter (i ∈ ·), φ e) * (m : ℝ) := (sum_mul _ _ _).symm
        _ ≤ 1 * (m : ℝ) :=
            mul_le_mul_of_nonneg_right ((isFracMatching_iff.mp hφ).2.2 i) (Nat.cast_nonneg m)
        _ = (m : ℝ) := one_mul _
    have hsum_nat : ∑ e ∈ R.edges.filter (i ∈ ·), ⌊φ e * (m : ℝ)⌋₊ ≤ m := by
      exact_mod_cast hsum_r
    exact hsum_nat.trans (hcard i)
  choose f hf using hex
  refine ⟨fun e i ↦ f i e, fun e he i hi ↦ (hf i).1 e (mem_filter.mpr ⟨he, hi⟩),
    fun i ↦ (hf i).2.2⟩

/-- **Frobenius coin decomposition for consecutive integers `d` and `d + 1`**: for every `1 ≤ d`
and every `M ≥ d * d`, there exist `a, b : ℕ` with `a * d + b * (d + 1) = M`. -/
theorem exists_nat_add_mul_succ_eq {d M : ℕ} (hd : 1 ≤ d) (hM : d * d ≤ M) :
    ∃ a b : ℕ, a * d + b * (d + 1) = M := by
  let b : ℕ := M % d
  let q : ℕ := M / d
  have hb_lt : b < d := Nat.mod_lt M hd
  have hq_ge : d ≤ q := (Nat.le_div_iff_mul_le hd).mpr hM
  have hbq : b ≤ q := hb_lt.le.trans hq_ge
  refine ⟨q - b, b, ?_⟩
  have hdiv : d * q + b = M := Nat.div_add_mod M d
  rw [mul_comm d q] at hdiv
  rw [Nat.sub_mul, mul_add, mul_one]
  have hbd : b * d ≤ q * d := Nat.mul_le_mul_right d hbq
  omega

end SubpartAndFrobenius

end Combinatorics

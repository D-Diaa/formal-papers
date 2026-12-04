module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Almost-Spanning Paths in Balanced Dense Regular Pairs

In Szemerédi's regularity method, a balanced `ε`-regular pair `(A, B)` of sufficient density
contains a path covering almost all vertices of `A ∪ B` with both endpoints in `A` (Haxell 1997).
This module formalizes the greedy path-extension proof of
this embedding lemma for finite balanced regular pairs, both under the non-strict `≤ ε` regularity
convention and under Mathlib's strict `SimpleGraph.IsUniform`, together with finite positive and
sharpness witnesses demonstrating the necessity of the balanced-size condition `#A = #B` and the
minimum-size threshold relative to `1 / ε`.

## Main declarations

- `SimpleGraph.exists_isPath_almost_spanning_of_edgeDensity_le`: every balanced pair `(A, B)` with
  `#A = #B`, `0 < ε < 1 / 4`, `2 * √ε + ε ≤ d ≤ G.edgeDensity A B`, `1 ≤ ε * #A`, and
  `1 / 2 ≤ (√ε - 2 * ε) * #A` that is `ε`-regular (`≤ ε`) contains a path `p : G.Walk u v` with
  `u, v ∈ A`, `V(p) ⊆ A ∪ B`, and at most `2 * √ε * #A` vertices of `A ∪ B` uncovered.
- `SimpleGraph.IsUniform.exists_isPath_almost_spanning`: specialization to Mathlib's
  `SimpleGraph.IsUniform`.
- `SimpleGraph.exists_isPath_almost_spanning_witness_k20_20`: positive witness on $K_{20,20}$ at
  `ε = 1 / 16`.
- `SimpleGraph.not_exists_isPath_almost_spanning_k100_1`: sharpness witness on $K_{100,1}$ showing
  the balancedness hypothesis `#A = #B` cannot be omitted.
- `SimpleGraph.not_exists_isPath_almost_spanning_k4_4`: sharpness witness on $K_{4,4}$ at
  `ε = 1 / 100` showing the minimum-size threshold cannot be omitted.
-/

@[expose] public section

open Finset

namespace SimpleGraph

section PathEmbedding

variable {V : Type*}

private lemma card_interedges_eq_sum_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    #(G.interedges A B) = ∑ a ∈ A, #(B.filter (G.Adj a)) := by
  classical
  have heq : G.interedges A B = A.biUnion (fun a ↦ ({a} : Finset V) ×ˢ B.filter (G.Adj a)) := by
    ext ⟨u, v⟩
    simp only [mem_interedges_iff, mem_biUnion, mem_product, mem_singleton, mem_filter]
    constructor
    · rintro ⟨hu, hv, huv⟩
      exact ⟨u, hu, rfl, hv, huv⟩
    · rintro ⟨a, ha, rfl, hv, huv⟩
      exact ⟨ha, hv, huv⟩
  rw [heq, card_biUnion]
  · refine sum_congr rfl fun a _ ↦ ?_
    rw [card_product, card_singleton, one_mul]
  · intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h₁ h₂
    simp only [mem_product, mem_singleton] at h₁ h₂
    exact hne (h₁.1.symm.trans h₂.1)

private lemma exists_mem_le_sum_filter_of_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hA : A.Nonempty) {c : ℝ}
    (hc : c * (#A : ℝ) ≤ #(G.interedges A B)) :
    ∃ a ∈ A, c ≤ #(B.filter (G.Adj a)) := by
  classical
  by_contra! hlt
  have hsum : (#(G.interedges A B) : ℝ) < c * (#A : ℝ) := by
    rw [card_interedges_eq_sum_filter, Nat.cast_sum]
    calc (∑ a ∈ A, (#(B.filter (G.Adj a)) : ℝ))
        < ∑ _a ∈ A, c := Finset.sum_lt_sum_of_nonempty hA (fun a ha ↦ hlt a ha)
      _ = c * (#A : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
  linarith

variable [DecidableEq V]

private lemma exists_path_prefix_of_edgeDensity (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B) (hcard : #A = #B)
    {ε d : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4) (hd : 2 * Real.sqrt ε + ε ≤ d)
    (hA_eps : 1 ≤ ε * #A) (hA_gap : 1 / 2 ≤ (Real.sqrt ε - 2 * ε) * #A)
    (hreg : ∀ ⦃A' B' : Finset V⦄, A' ⊆ A → B' ⊆ B → ε * #A ≤ #A' → ε * #B ≤ #B' →
      |(G.edgeDensity A' B' : ℝ) - G.edgeDensity A B| ≤ ε)
    (hdens : d ≤ G.edgeDensity A B) :
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (1 - Real.sqrt ε) * #A + 1 / 2 + 1 →
      ∃ (a₁ ak : V) (p : G.Walk a₁ ak), p.IsPath ∧ a₁ ∈ A ∧ ak ∈ A ∧
        (∀ x ∈ p.support, x ∈ A ∨ x ∈ B) ∧
        #(A ∩ p.support.toFinset) = k ∧ #(B ∩ p.support.toFinset) = k - 1 ∧
        ε * (#A : ℝ) ≤ #((B \ p.support.toFinset).filter (G.Adj ak)) := by
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε₀
  have hA_pos : 0 < #A := by
    by_contra! h0
    have h0' : #A = 0 := by omega
    rw [h0', Nat.cast_zero, mul_zero] at hA_eps
    linarith
  have hAne : A.Nonempty := Finset.card_pos.mp hA_pos
  have hε_lt_sqrt : 2 * ε < Real.sqrt ε := by
    have h4 : 4 * ε ^ 2 < ε := by nlinarith
    have hsq : (2 * ε) ^ 2 < (Real.sqrt ε) ^ 2 := by
      rw [Real.sq_sqrt hε₀.le]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hsqrt_pos.le hsq
  intro k hk₁ hk_ub
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk₁ with hbase | hk_gt
    · have hk0 : k = 0 := by omega
      subst hk0
      have hinter_ge : ε * (#A : ℝ) * (#A : ℝ) ≤ #(G.interedges A B) := by
        have hmul := G.card_mul_card_mul_edgeDensity_real A B
        have hAB : (#A : ℝ) * #B = (#A : ℝ) * #A := by rw [hcard]
        rw [hAB] at hmul
        have hge : ε ≤ G.edgeDensity A B := by linarith
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) #A) (Nat.cast_nonneg (α := ℝ) #A)]
      obtain ⟨a₁, ha₁, hdeg₁⟩ := exists_mem_le_sum_filter_of_le G hAne
        (by linarith : (ε * (#A : ℝ)) * (#A : ℝ) ≤ #(G.interedges A B))
      refine ⟨a₁, a₁, Walk.nil, Walk.IsPath.nil, ha₁, ha₁, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Walk.support_nil, List.mem_singleton] at hx
        exact Or.inl (hx ▸ ha₁)
      · have hinter : A ∩ ({a₁} : Finset V) = {a₁} :=
          Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr ha₁)
        simp [hinter]
      · have ha₁B : a₁ ∉ B := Finset.disjoint_left.mp hdisj ha₁
        have hinter : B ∩ ({a₁} : Finset V) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          obtain ⟨hxB, hxa⟩ := Finset.mem_inter.mp hx
          rw [Finset.mem_singleton] at hxa
          exact ha₁B (hxa ▸ hxB)
        simp [hinter]
      · have ha₁B : a₁ ∉ B := Finset.disjoint_left.mp hdisj ha₁
        have hsdiff : B \ (Walk.nil : G.Walk a₁ a₁).support.toFinset = B := by
          simp only [Walk.support_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
          exact (Finset.sdiff_singleton_eq_erase a₁ B).trans (Finset.erase_eq_of_notMem ha₁B)
        rw [hsdiff]
        exact hdeg₁
    · have hk1 : 1 ≤ k := by omega
      have hk_prev_ub : (k : ℝ) ≤ (1 - Real.sqrt ε) * #A + 1 / 2 + 1 := by
        have : (k : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_succ k
        linarith
      obtain ⟨a₁, ak, p, hp, ha₁, hak, hsupp, hcardA, hcardB, hBk⟩ := ih hk1 hk_prev_ub
      have hk_le_bound : (k : ℝ) ≤ (1 - Real.sqrt ε) * #A + 1 / 2 := by
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        linarith
      let Vp : Finset V := p.support.toFinset
      let Bk : Finset V := (B \ Vp).filter (G.Adj ak)
      let NB : Finset V := Bk.biUnion (fun b ↦ A.filter (G.Adj b))
      have hBk_sub : Bk ⊆ B := (Finset.filter_subset _ _).trans Finset.sdiff_subset
      have hBk_eps : ε * (#A : ℝ) ≤ #Bk := hBk
      have hBk_epsB : ε * (#B : ℝ) ≤ #Bk := hcard ▸ hBk_eps
      have hNB_miss : (#(A \ NB) : ℝ) < ε * #A := by
        by_contra! hmiss
        have hinter0 : G.interedges (A \ NB) Bk = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          rintro ⟨a, b⟩ hab
          obtain ⟨ha, hb, hadj⟩ := G.mem_interedges_iff.mp hab
          have haNB : a ∈ NB := Finset.mem_biUnion.mpr
            ⟨b, hb, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, hadj.symm⟩⟩
          exact (Finset.mem_sdiff.mp ha).2 haNB
        have hdens0 : (G.edgeDensity (A \ NB) Bk : ℝ) = 0 := by
          simp [edgeDensity_def, hinter0]
        have hreg0 := hreg (Finset.sdiff_subset) hBk_sub hmiss hBk_epsB
        rw [hdens0, zero_sub, abs_neg, abs_of_nonneg (mod_cast G.edgeDensity_nonneg A B)] at hreg0
        linarith
      have hNB_sub : NB ⊆ A := Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
      have hNB_gt : (1 - ε) * #A < #NB := by
        have hsum : #(A \ NB) + #NB = #A := Finset.card_sdiff_add_card_eq_card hNB_sub
        have hsumR : (#(A \ NB) : ℝ) + #NB = #A := by exact_mod_cast hsum
        linarith
      let A' : Finset V := NB \ Vp
      have hA'_sub : A' ⊆ A := Finset.sdiff_subset.trans hNB_sub
      have hNB_cov : NB ⊆ A' ∪ (A ∩ Vp) := by
        intro x hx
        by_cases hxp : x ∈ Vp
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hNB_sub hx, hxp⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxp⟩)
      have hA'_ge : (#NB : ℝ) - k ≤ #A' := by
        have hle : #NB ≤ #A' + #(A ∩ Vp) :=
          (Finset.card_le_card hNB_cov).trans (Finset.card_union_le _ _)
        rw [hcardA] at hle
        have hleR : (#NB : ℝ) ≤ #A' + k := by exact_mod_cast hle
        linarith
      have hA'_eps : ε * (#A : ℝ) ≤ #A' := by
        linarith
      have hA'ne : A'.Nonempty := by
        rw [← Finset.card_pos]
        exact Nat.cast_pos.mp (by linarith : (0 : ℝ) < #A')
      let B' : Finset V := B \ Vp
      have hB'_sub : B' ⊆ B := Finset.sdiff_subset
      have hB'_card : (#B' : ℝ) = #A - (k - 1 : ℝ) := by
        have hsub : B ∩ Vp ⊆ B := Finset.inter_subset_left
        have hsum : #(B \ (B ∩ Vp)) + #(B ∩ Vp) = #B := Finset.card_sdiff_add_card_eq_card hsub
        have hsdiff : B \ Vp = B \ (B ∩ Vp) := by
          ext x
          simp [Finset.mem_sdiff]
        rw [← hsdiff, hcardB, ← hcard] at hsum
        have hsumR : (#B' : ℝ) + ((k - 1 : ℕ) : ℝ) = #A := by exact_mod_cast hsum
        have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
        linarith
      have hB'_ge : Real.sqrt ε * #A + 1 / 2 ≤ #B' := by linarith
      have hB'_eps : ε * (#B : ℝ) ≤ #B' := by
        rw [← hcard]
        nlinarith [hε_lt_sqrt, hA_pos]
      have hreg' := hreg hA'_sub hB'_sub hA'_eps hB'_eps
      have hdens' : 2 * Real.sqrt ε ≤ G.edgeDensity A' B' := by
        have h1 : (G.edgeDensity A B : ℝ) - ε ≤ G.edgeDensity A' B' := by
          have := (abs_sub_le_iff.mp hreg').2
          linarith
        linarith
      have hinter'_ge : (2 * Real.sqrt ε * #B') * (#A' : ℝ) ≤ #(G.interedges A' B') := by
        have hmul := G.card_mul_card_mul_edgeDensity_real A' B'
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) #A') (Nat.cast_nonneg (α := ℝ) #B')]
      obtain ⟨a', ha', hdeg_a'⟩ := exists_mem_le_sum_filter_of_le G hA'ne hinter'_ge
      have ha'_NB : a' ∈ NB := (Finset.mem_sdiff.mp ha').1
      have ha'_not_Vp : a' ∉ Vp := (Finset.mem_sdiff.mp ha').2
      have ha'_A : a' ∈ A := hA'_sub ha'
      obtain ⟨bk, hbk, hbk_adj'⟩ := Finset.mem_biUnion.mp ha'_NB
      have hbk_adj_a' : G.Adj bk a' := (Finset.mem_filter.mp hbk_adj').2
      have hbk_sdiff : bk ∈ B \ Vp := (Finset.mem_filter.mp hbk).1
      have hbk_B : bk ∈ B := (Finset.mem_sdiff.mp hbk_sdiff).1
      have hbk_not_Vp : bk ∉ Vp := (Finset.mem_sdiff.mp hbk_sdiff).2
      have hbk_adj_ak : G.Adj ak bk := (Finset.mem_filter.mp hbk).2
      have hbk_not_supp : bk ∉ p.support := fun hmem ↦
        hbk_not_Vp (List.mem_toFinset.mpr hmem)
      have ha'_not_supp : a' ∉ p.support := fun hmem ↦
        ha'_not_Vp (List.mem_toFinset.mpr hmem)
      have ha'_ne_bk : a' ≠ bk := fun heq ↦
        Finset.disjoint_left.mp hdisj ha'_A (heq ▸ hbk_B)
      let p₁ := p.concat hbk_adj_ak
      have hp₁ : p₁.IsPath := hp.concat hbk_not_supp hbk_adj_ak
      have ha'_not_supp₁ : a' ∉ p₁.support := by
        simp only [p₁, Walk.support_concat, List.mem_append, List.mem_singleton]
        rintro (h | rfl)
        · exact ha'_not_supp h
        · exact ha'_ne_bk rfl
      let p₂ := p₁.concat hbk_adj_a'
      have hp₂ : p₂.IsPath := hp₁.concat ha'_not_supp₁ hbk_adj_a'
      have hVp₂ : p₂.support.toFinset = insert a' (insert bk Vp) := by
        ext x
        simp only [p₂, p₁, Walk.support_concat, List.mem_toFinset, List.mem_append,
          List.mem_singleton, Finset.mem_insert, Vp]
        tauto
      refine ⟨a₁, a', p₂, hp₂, ha₁, ha'_A, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hx' : x ∈ p₂.support.toFinset := List.mem_toFinset.mpr hx
        rw [hVp₂, Finset.mem_insert, Finset.mem_insert] at hx'
        rcases hx' with rfl | rfl | hxp
        · exact Or.inl ha'_A
        · exact Or.inr hbk_B
        · exact hsupp x (List.mem_toFinset.mp hxp)
      · have hbk_not_A : bk ∉ A := Finset.disjoint_right.mp hdisj hbk_B
        have ha'_not_in : a' ∉ A ∩ Vp := fun h ↦ ha'_not_Vp (Finset.mem_inter.mp h).2
        have hinter : A ∩ p₂.support.toFinset = insert a' (A ∩ Vp) := by
          ext x
          simp only [hVp₂, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxA, rfl | rfl | hxVp⟩
            · exact Or.inl rfl
            · exact absurd hxA hbk_not_A
            · exact Or.inr ⟨hxA, hxVp⟩
          · rintro (rfl | ⟨hxA, hxVp⟩)
            · exact ⟨ha'_A, Or.inl rfl⟩
            · exact ⟨hxA, Or.inr (Or.inr hxVp)⟩
        rw [hinter, Finset.card_insert_of_notMem ha'_not_in, hcardA]
      · have ha'_not_B : a' ∉ B := Finset.disjoint_left.mp hdisj ha'_A
        have hbk_not_in : bk ∉ B ∩ Vp := fun h ↦ hbk_not_Vp (Finset.mem_inter.mp h).2
        have hinter : B ∩ p₂.support.toFinset = insert bk (B ∩ Vp) := by
          ext x
          simp only [hVp₂, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hxB, rfl | rfl | hxVp⟩
            · exact absurd hxB ha'_not_B
            · exact Or.inl rfl
            · exact Or.inr ⟨hxB, hxVp⟩
          · rintro (rfl | ⟨hxB, hxVp⟩)
            · exact ⟨hbk_B, Or.inr (Or.inl rfl)⟩
            · exact ⟨hxB, Or.inr (Or.inr hxVp)⟩
        rw [hinter, Finset.card_insert_of_notMem hbk_not_in, hcardB]
        omega
      · have hsdiff : B \ p₂.support.toFinset = (B \ Vp).erase bk := by
          ext x
          have ha'_not_B : a' ∉ B := Finset.disjoint_left.mp hdisj ha'_A
          simp only [hVp₂, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
          constructor
          · rintro ⟨hxB, hne_a', hne_bk, hxVp⟩
            exact ⟨hne_bk, hxB, hxVp⟩
          · rintro ⟨hne_bk, hxB, hxVp⟩
            exact ⟨hxB, fun h ↦ ha'_not_B (h ▸ hxB), hne_bk, hxVp⟩
        have hfilt : (B \ p₂.support.toFinset).filter (G.Adj a') =
            (B'.filter (G.Adj a')).erase bk := by
          rw [hsdiff, Finset.filter_erase]
        rw [hfilt]
        have hcard_er : (#(B'.filter (G.Adj a')) : ℝ) - 1 ≤ #((B'.filter (G.Adj a')).erase bk) := by
          have h1 := Finset.pred_card_le_card_erase (s := B'.filter (G.Adj a')) (a := bk)
          have h2 : (#(B'.filter (G.Adj a')) : ℝ) - 1 ≤
              ((#(B'.filter (G.Adj a')) - 1 : ℕ) : ℝ) := by
            rcases Nat.eq_zero_or_pos #(B'.filter (G.Adj a')) with h0 | hpos
            · simp [h0]
            · rw [Nat.cast_sub hpos, Nat.cast_one]
          exact h2.trans (Nat.cast_le.mpr h1)
        have hlower : 2 * ε * #A + Real.sqrt ε ≤ 2 * Real.sqrt ε * #B' := by
          have h1 : 2 * Real.sqrt ε * (Real.sqrt ε * #A + 1 / 2) = 2 * ε * #A + Real.sqrt ε := by
            calc 2 * Real.sqrt ε * (Real.sqrt ε * #A + 1 / 2)
                = 2 * (Real.sqrt ε * Real.sqrt ε) * #A + Real.sqrt ε := by ring
              _ = 2 * ε * #A + Real.sqrt ε := by rw [Real.mul_self_sqrt hε₀.le]
          linarith [mul_le_mul_of_nonneg_left hB'_ge (by positivity : 0 ≤ 2 * Real.sqrt ε)]
        linarith

/-- **Almost-spanning path in a balanced dense regular pair (non-strict `≤ ε` regularity).**
If `(A, B)` are disjoint balanced vertex sets (`#A = #B`) satisfying `0 < ε < 1 / 4`,
`2 * √ε + ε ≤ d ≤ G.edgeDensity A B`, `1 ≤ ε * #A`, and `1 / 2 ≤ (√ε - 2 * ε) * #A`, and
`(A, B)` is `ε`-regular (`≤ ε`), then `G` contains a path `p : G.Walk u v` with `u, v ∈ A`,
`V(p) ⊆ A ∪ B`, and `#(A ∪ B) - p.support.length ≤ 2 * √ε * #A`. -/
theorem exists_isPath_almost_spanning_of_edgeDensity_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B) (hcard : #A = #B)
    {ε d : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4) (hd : 2 * Real.sqrt ε + ε ≤ d)
    (hA_eps : 1 ≤ ε * #A) (hA_gap : 1 / 2 ≤ (Real.sqrt ε - 2 * ε) * #A)
    (hreg : ∀ ⦃A' B' : Finset V⦄, A' ⊆ A → B' ⊆ B → ε * #A ≤ #A' → ε * #B ≤ #B' →
      |(G.edgeDensity A' B' : ℝ) - G.edgeDensity A B| ≤ ε)
    (hdens : d ≤ G.edgeDensity A B) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ u ∈ A ∧ v ∈ A ∧
      (∀ x ∈ p.support, x ∈ A ∨ x ∈ B) ∧
      ((A ∪ B).card : ℝ) - (p.support.length : ℝ) ≤ 2 * Real.sqrt ε * #A := by
  let x : ℝ := (1 - Real.sqrt ε) * #A + 1 / 2
  let k : ℕ := Nat.ceil x
  have hsqrt_lt : Real.sqrt ε < 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_lt_sqrt hε₀.le (by norm_num; linarith)
  have hA_pos : 0 < #A := by
    by_contra! h0
    have h0' : #A = 0 := by omega
    rw [h0', Nat.cast_zero, mul_zero] at hA_eps
    linarith
  have hx_pos : 0 < x := by
    have : 0 < 1 - Real.sqrt ε := by linarith
    positivity
  have hk₁ : 1 ≤ k := Nat.ceil_pos.mpr hx_pos
  have hk_ub : (k : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_pos.le).le
  obtain ⟨u, v, p, hp, hu, hv, hsupp, hcardA, hcardB, -⟩ :=
    exists_path_prefix_of_edgeDensity G hdisj hcard hε₀ hε₁ hd hA_eps hA_gap hreg hdens k hk₁ hk_ub
  refine ⟨u, v, p, hp, hu, hv, hsupp, ?_⟩
  have hVp_sub : p.support.toFinset ⊆ A ∪ B := by
    intro w hw
    rcases hsupp w (List.mem_toFinset.mp hw) with hwA | hwB
    · exact Finset.mem_union_left _ hwA
    · exact Finset.mem_union_right _ hwB
  have hVp_eq : p.support.toFinset = (A ∩ p.support.toFinset) ∪ (B ∩ p.support.toFinset) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_inter]
    refine ⟨fun hw ↦ ?_, fun h ↦ h.elim And.right And.right⟩
    rcases hsupp w (List.mem_toFinset.mp hw) with hwA | hwB
    · exact Or.inl ⟨hwA, hw⟩
    · exact Or.inr ⟨hwB, hw⟩
  have hVp_disj : Disjoint (A ∩ p.support.toFinset) (B ∩ p.support.toFinset) :=
    hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
  have hVp_card : p.support.toFinset.card = k + (k - 1) := by
    rw [hVp_eq, Finset.card_union_of_disjoint hVp_disj, hcardA, hcardB]
  have hlen : p.support.length = p.support.toFinset.card :=
    (List.toFinset_card_of_nodup hp.support_nodup).symm
  have hunion : (A ∪ B).card = 2 * #A := by
    rw [Finset.card_union_of_disjoint hdisj, ← hcard, two_mul]
  have hx_le : (1 - Real.sqrt ε) * #A + 1 / 2 ≤ k := Nat.le_ceil x
  have hlenR : (p.support.length : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [hlen, hVp_card]
    have h1 : k + (k - 1) = 2 * k - 1 := by omega
    rw [h1, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hunion, hlenR]
  push_cast
  linarith

/-- **Almost-spanning path in a balanced dense uniform pair (`SimpleGraph.IsUniform`).**
Specialization of `SimpleGraph.exists_isPath_almost_spanning_of_edgeDensity_le` to Mathlib's
strict `< ε` uniformity predicate `SimpleGraph.IsUniform`. -/
theorem IsUniform.exists_isPath_almost_spanning (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B) (hcard : #A = #B)
    {ε d : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 4) (hd : 2 * Real.sqrt ε + ε ≤ d)
    (hA_eps : 1 ≤ ε * #A) (hA_gap : 1 / 2 ≤ (Real.sqrt ε - 2 * ε) * #A)
    (hunif : G.IsUniform ε A B) (hdens : d ≤ G.edgeDensity A B) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ u ∈ A ∧ v ∈ A ∧
      (∀ x ∈ p.support, x ∈ A ∨ x ∈ B) ∧
      ((A ∪ B).card : ℝ) - (p.support.length : ℝ) ≤ 2 * Real.sqrt ε * #A :=
  exists_isPath_almost_spanning_of_edgeDensity_le G hdisj hcard hε₀ hε₁ hd hA_eps hA_gap
    (fun {A' B'} hA' hB' hs ht ↦ (hunif hA' hB' (by linarith) (by linarith)).le) hdens

end PathEmbedding

section Witnesses

/-- **Positive witness on $K_{20,20}$**: for `ε = 1 / 16` and `d = 9 / 16`, the two halves of
`Fin 40` satisfy all hypotheses of `exists_isPath_almost_spanning_of_edgeDensity_le` in the
complete graph `⊤ : SimpleGraph (Fin 40)` and admit a path covering at least `30` vertices. -/
theorem exists_isPath_almost_spanning_witness_k20_20 :
    let A : Finset (Fin 40) := Finset.univ.filter (fun x ↦ x.val < 20)
    let B : Finset (Fin 40) := Finset.univ.filter (fun x ↦ 20 ≤ x.val)
    ∃ (u v : Fin 40) (p : (⊤ : SimpleGraph (Fin 40)).Walk u v),
      p.IsPath ∧ u ∈ A ∧ v ∈ A ∧ (∀ x ∈ p.support, x ∈ A ∨ x ∈ B) ∧
      ((A ∪ B).card : ℝ) - (p.support.length : ℝ) ≤ 2 * Real.sqrt (1 / 16) * #A := by
  intro A B
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    omega
  have hcardA : #A = 20 := by decide
  have hcardB : #B = 20 := by decide
  have hsqrt16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdens : (9 / 16 : ℝ) ≤ ((⊤ : SimpleGraph (Fin 40)).edgeDensity A B : ℝ) := by
    have hinter : (⊤ : SimpleGraph (Fin 40)).interedges A B = A ×ˢ B := by
      ext ⟨u, v⟩
      simp only [mem_interedges_iff, mem_product, top_adj]
      refine ⟨fun ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, hv, fun h ↦ ?_⟩⟩
      exact Finset.disjoint_left.mp hdisj hu (h ▸ hv)
    rw [edgeDensity_def, hinter, Finset.card_product, hcardA, hcardB]
    norm_num
  have hreg : ∀ ⦃A' B' : Finset (Fin 40)⦄, A' ⊆ A → B' ⊆ B →
      (1 / 16 : ℝ) * #A ≤ #A' → (1 / 16 : ℝ) * #B ≤ #B' →
      |(((⊤ : SimpleGraph (Fin 40)).edgeDensity A' B' : ℚ) : ℝ) -
        ((⊤ : SimpleGraph (Fin 40)).edgeDensity A B : ℝ)| ≤ 1 / 16 := by
    intro A' B' hA' hB' hs ht
    have hdisj' : Disjoint A' B' := hdisj.mono hA' hB'
    have hinter : (⊤ : SimpleGraph (Fin 40)).interedges A B = A ×ˢ B := by
      ext ⟨u, v⟩
      simp only [mem_interedges_iff, mem_product, top_adj]
      exact ⟨fun ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩,
        fun ⟨hu, hv⟩ ↦ ⟨hu, hv, fun h ↦ Finset.disjoint_left.mp hdisj hu (h ▸ hv)⟩⟩
    have hinter' : (⊤ : SimpleGraph (Fin 40)).interedges A' B' = A' ×ˢ B' := by
      ext ⟨u, v⟩
      simp only [mem_interedges_iff, mem_product, top_adj]
      exact ⟨fun ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩,
        fun ⟨hu, hv⟩ ↦ ⟨hu, hv, fun h ↦ Finset.disjoint_left.mp hdisj' hu (h ▸ hv)⟩⟩
    have hA'pos : 0 < (#A' : ℚ) := by
      have hpos : (0 : ℝ) < #A' := by
        linarith [show (0 : ℝ) < (1 / 16 : ℝ) * #A by rw [hcardA]; norm_num]
      exact_mod_cast hpos
    have hB'pos : 0 < (#B' : ℚ) := by
      have hpos : (0 : ℝ) < #B' := by
        linarith [show (0 : ℝ) < (1 / 16 : ℝ) * #B by rw [hcardB]; norm_num]
      exact_mod_cast hpos
    have hd1 : ((⊤ : SimpleGraph (Fin 40)).edgeDensity A B : ℝ) = 1 := by
      rw [edgeDensity_def, hinter, Finset.card_product, hcardA, hcardB]
      norm_num
    have hd2q : (⊤ : SimpleGraph (Fin 40)).edgeDensity A' B' = 1 := by
      rw [edgeDensity_def, hinter', Finset.card_product]
      push_cast
      exact div_self (mul_pos hA'pos hB'pos).ne'
    have hd2 : ((⊤ : SimpleGraph (Fin 40)).edgeDensity A' B' : ℝ) = 1 := by
      rw [hd2q, Rat.cast_one]
    rw [hd1, hd2, sub_self, abs_zero]
    norm_num
  refine exists_isPath_almost_spanning_of_edgeDensity_le (⊤ : SimpleGraph (Fin 40)) hdisj
    (hcardA.trans hcardB.symm) (by norm_num) (by norm_num) (by rw [hsqrt16]; norm_num)
    (by rw [hcardA]; norm_num) (by rw [hcardA, hsqrt16]; norm_num) hreg hdens

/-- **Sharpness witness for `#A = #B`**: in $K_{100,1}$ (`A` of size `100`, `B` of size `1`),
`(A, B)` is `ε`-regular of density `1` for `ε = 1 / 16` and `d = 9 / 16`, yet every path covers
at most `3` vertices and leaves at least `98 > 50 = 2 √ε |A|` vertices uncovered. -/
theorem not_exists_isPath_almost_spanning_k100_1 :
    let G := completeBipartiteGraph (Fin 100) (Fin 1)
    let A : Finset (Fin 100 ⊕ Fin 1) := Finset.univ.image Sum.inl
    let B : Finset (Fin 100 ⊕ Fin 1) := Finset.univ.image Sum.inr
    Disjoint A B ∧
    (∀ [DecidableRel G.Adj],
      (∀ ⦃A' B' : Finset (Fin 100 ⊕ Fin 1)⦄, A' ⊆ A → B' ⊆ B → (1 / 16 : ℝ) * #A ≤ #A' →
        (1 / 16 : ℝ) * #B ≤ #B' →
        |(G.edgeDensity A' B' : ℝ) - G.edgeDensity A B| ≤ 1 / 16) ∧
      (9 / 16 : ℝ) ≤ G.edgeDensity A B) ∧
    ¬∃ (u v : Fin 100 ⊕ Fin 1) (p : G.Walk u v), p.IsPath ∧ u ∈ A ∧ v ∈ A ∧
      (∀ x ∈ p.support, x ∈ A ∨ x ∈ B) ∧
      ((A ∪ B).card : ℝ) - (p.support.length : ℝ) ≤ 2 * Real.sqrt (1 / 16) * #A := by
  intro G A B
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨b, _, h⟩ := Finset.mem_image.mp hxB
    cases h
  have hcardA : #A = 100 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hcardB : #B = 1 := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  refine ⟨hdisj, fun [_] ↦ ?_, ?_⟩
  · have hinter : G.interedges A B = A ×ˢ B := by
      ext ⟨u, v⟩
      simp only [mem_interedges_iff, mem_product]
      constructor
      · rintro ⟨hu, hv, _⟩
        exact ⟨hu, hv⟩
      · rintro ⟨hu, hv⟩
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨hu, hv, Or.inl ⟨rfl, rfl⟩⟩
    have hdens1 : (G.edgeDensity A B : ℝ) = 1 := by
      rw [edgeDensity_def, hinter, Finset.card_product, hcardA, hcardB]
      norm_num
    refine ⟨?_, by rw [hdens1]; norm_num⟩
    intro A' B' hA' hB' hs ht
    have hinter' : G.interedges A' B' = A' ×ˢ B' := by
      ext ⟨u, v⟩
      simp only [mem_interedges_iff, mem_product]
      constructor
      · rintro ⟨hu, hv, _⟩
        exact ⟨hu, hv⟩
      · rintro ⟨hu, hv⟩
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hA' hu)
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (hB' hv)
        exact ⟨hu, hv, Or.inl ⟨rfl, rfl⟩⟩
    have hA'pos : 0 < (#A' : ℚ) := by
      have hpos : (0 : ℝ) < #A' := by
        linarith [show (0 : ℝ) < (1 / 16 : ℝ) * #A by rw [hcardA]; norm_num]
      exact_mod_cast hpos
    have hB'pos : 0 < (#B' : ℚ) := by
      have hpos : (0 : ℝ) < #B' := by
        linarith [show (0 : ℝ) < (1 / 16 : ℝ) * #B by rw [hcardB]; norm_num]
      exact_mod_cast hpos
    have hdens2q : G.edgeDensity A' B' = 1 := by
      rw [edgeDensity_def, hinter', Finset.card_product]
      push_cast
      exact div_self (mul_pos hA'pos hB'pos).ne'
    have hdens2 : (G.edgeDensity A' B' : ℝ) = 1 := by
      rw [hdens2q, Rat.cast_one]
    rw [hdens1, hdens2, sub_self, abs_zero]
    norm_num
  · rintro ⟨u, v, p, hp, hu, -, -, hcov⟩
    have hp_le3 : p.support.length ≤ 3 := by
      cases p with
      | nil => simp
      | @cons _ w₁ _ h₁ p₁ =>
        cases p₁ with
        | nil => simp
        | @cons _ w₂ _ h₂ p₂ =>
          cases p₂ with
          | nil => simp
          | @cons _ w₃ _ h₃ p₃ =>
            exfalso
            obtain ⟨a0, _, rfl⟩ := Finset.mem_image.mp hu
            cases w₁ with
            | inl _ => simp [G] at h₁
            | inr b1 =>
              cases w₂ with
              | inr _ => simp [G] at h₂
              | inl a2 =>
                cases w₃ with
                | inl _ => simp [G] at h₃
                | inr b3 =>
                  have hnd := hp.support_nodup
                  simp only [Walk.support_cons, List.nodup_cons] at hnd
                  have hb13 : b1 = b3 := Subsingleton.elim b1 b3
                  subst hb13
                  exact hnd.2.1 (List.mem_cons_of_mem _ p₃.start_mem_support)
    have hsqrt16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hunion : (A ∪ B).card = 101 := by
      rw [Finset.card_union_of_disjoint hdisj, hcardA, hcardB]
    rw [hunion, hcardA, hsqrt16] at hcov
    have hp_le3R : (p.support.length : ℝ) ≤ 3 := by exact_mod_cast hp_le3
    linarith

/-- **Sharpness witness for the small-part threshold**: in $K_{4,4}$ at `ε = 1 / 100` and
`d = 2 * √ε + ε`, `(A, B)` is balanced (`#A = #B = 4`), `ε`-regular, and of density `1 ≥ d`, yet
any path with both endpoints in `A` covers at most `7` of the `8` vertices, leaving at least
`1 > 2 * √ε * #A = 4 / 5` uncovered. -/
theorem not_exists_isPath_almost_spanning_k4_4 :
    let G := completeBipartiteGraph (Fin 4) (Fin 4)
    let A : Finset (Fin 4 ⊕ Fin 4) := Finset.univ.image Sum.inl
    let B : Finset (Fin 4 ⊕ Fin 4) := Finset.univ.image Sum.inr
    Disjoint A B ∧ #A = #B ∧
    (∀ [DecidableRel G.Adj],
      (∀ ⦃A' B' : Finset (Fin 4 ⊕ Fin 4)⦄, A' ⊆ A → B' ⊆ B → (1 / 100 : ℝ) * #A ≤ #A' →
        (1 / 100 : ℝ) * #B ≤ #B' →
        |(G.edgeDensity A' B' : ℝ) - G.edgeDensity A B| ≤ 1 / 100) ∧
      (2 * Real.sqrt (1 / 100) + 1 / 100 : ℝ) ≤ G.edgeDensity A B) ∧
    ¬∃ (u v : Fin 4 ⊕ Fin 4) (p : G.Walk u v), p.IsPath ∧ u ∈ A ∧ v ∈ A ∧
      (∀ x ∈ p.support, x ∈ A ∨ x ∈ B) ∧
      ((A ∪ B).card : ℝ) - (p.support.length : ℝ) ≤ 2 * Real.sqrt (1 / 100) * #A := by
  intro G A B
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨b, _, h⟩ := Finset.mem_image.mp hxB
    cases h
  have hcardA : #A = 4 := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hcardB : #B = 4 := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hsqrt : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hdisj, hcardA.trans hcardB.symm, fun [_] ↦ ?_, ?_⟩
  · have hinter : G.interedges A B = A ×ˢ B := by
      ext ⟨u, v⟩
      simp only [mem_interedges_iff, mem_product]
      constructor
      · rintro ⟨hu, hv, _⟩
        exact ⟨hu, hv⟩
      · rintro ⟨hu, hv⟩
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨hu, hv, Or.inl ⟨rfl, rfl⟩⟩
    have hdens1 : (G.edgeDensity A B : ℝ) = 1 := by
      rw [edgeDensity_def, hinter, Finset.card_product, hcardA, hcardB]
      norm_num
    refine ⟨?_, by rw [hdens1, hsqrt]; norm_num⟩
    intro A' B' hA' hB' hs ht
    have hinter' : G.interedges A' B' = A' ×ˢ B' := by
      ext ⟨u, v⟩
      simp only [mem_interedges_iff, mem_product]
      constructor
      · rintro ⟨hu, hv, _⟩
        exact ⟨hu, hv⟩
      · rintro ⟨hu, hv⟩
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hA' hu)
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (hB' hv)
        exact ⟨hu, hv, Or.inl ⟨rfl, rfl⟩⟩
    have hA'pos : 0 < (#A' : ℚ) := by
      have hpos : (0 : ℝ) < #A' := by
        linarith [show (0 : ℝ) < (1 / 100 : ℝ) * #A by rw [hcardA]; norm_num]
      exact_mod_cast hpos
    have hB'pos : 0 < (#B' : ℚ) := by
      have hpos : (0 : ℝ) < #B' := by
        linarith [show (0 : ℝ) < (1 / 100 : ℝ) * #B by rw [hcardB]; norm_num]
      exact_mod_cast hpos
    have hdens2q : G.edgeDensity A' B' = 1 := by
      rw [edgeDensity_def, hinter', Finset.card_product]
      push_cast
      exact div_self (mul_pos hA'pos hB'pos).ne'
    have hdens2 : (G.edgeDensity A' B' : ℝ) = 1 := by
      rw [hdens2q, Rat.cast_one]
    rw [hdens1, hdens2, sub_self, abs_zero]
    norm_num
  · rintro ⟨u, v, p, hp, hu, hv, -, hcov⟩
    have hparity : ∀ {x y : Fin 4 ⊕ Fin 4} (q : G.Walk x y),
        x ∈ A → y ∈ A → Even q.length := by
      intro x y q hx hy
      have hA_inl : ∀ z ∈ A, ∃ a, z = Sum.inl a := fun z hz ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
        exact ⟨a, rfl⟩
      obtain ⟨ax, rfl⟩ := hA_inl x hx
      obtain ⟨ay, rfl⟩ := hA_inl y hy
      have hbip : ∀ {u w : Fin 4 ⊕ Fin 4} (r : G.Walk u w),
          ((∃ a, u = Sum.inl a) ↔ (∃ a, w = Sum.inl a)) ↔ Even r.length := by
        intro u w r
        induction r with
        | nil => simp
        | @cons u' v' w' hadj r' ih =>
          rw [Walk.length_cons, Nat.even_add_one]
          have hswap : (∃ a, u' = Sum.inl a) ↔ ¬(∃ a, v' = Sum.inl a) := by
            cases u' <;> cases v' <;> simp [G] at hadj ⊢
          tauto
      exact (hbip q).mp (by simp)
    have heven : Even p.length := hparity p hu hv
    have hlen_le : p.support.length ≤ 8 := by
      rw [← List.toFinset_card_of_nodup hp.support_nodup]
      exact (Finset.card_le_univ _).trans_eq (by decide)
    have hsupp_len : p.support.length = p.length + 1 := p.length_support
    have hp_le7 : p.support.length ≤ 7 := by
      rcases heven with ⟨m, hm⟩
      omega
    have hunion : (A ∪ B).card = 8 := by
      rw [Finset.card_union_of_disjoint hdisj, hcardA, hcardB]
    rw [hunion, hcardA, hsqrt] at hcov
    have hp_le7R : (p.support.length : ℝ) ≤ 7 := by exact_mod_cast hp_le7
    linarith

end Witnesses

end SimpleGraph

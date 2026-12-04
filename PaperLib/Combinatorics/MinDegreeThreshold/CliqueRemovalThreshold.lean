module

public import PaperLib.Combinatorics.MinDegreeThreshold.BehrendCliqueRemoval
public import PaperLib.Combinatorics.MinDegreeThreshold.Removal

import Mathlib.Data.Fintype.Perm

/-!
# Fox–Wigderson Clique Removal Threshold Theorem

This module completes the proof of the Fox–Wigderson clique removal threshold theorem determining
the exact polynomial-removal, linear-removal, and popular-edge minimum-degree thresholds of every
complete graph $K_r$ (`⊤ : SimpleGraph (Fin r)`) for $r \ge 3$:
\[
  \delta_{\mathrm{poly\text{-}rem}}(K_r)
    = \delta_{\mathrm{lin\text{-}rem}}(K_r)
    = \delta_{\mathrm{pop\text{-}edge}}(K_r)
    = \frac{2r - 5}{2r - 3}.
\]

1. **Popular-edge upper bound** (`SimpleGraph.popularEdgeThreshold_top_fin_le`): for
   $\gamma > (2r - 5) / (2r - 3)$, an $(r - 2)$-step weighted greedy vertex-replacement argument
   assigns weight $1$ to $3$ residual clique vertices in $T_0 = \varphi(V(K_r))$ and weight $2$ to
   the remaining $r - 3$ active clique vertices, producing $\Omega(n^{r - 2})$ copies of $K_r$ each
   sharing an edge with $E(\varphi)$.
2. **Behrend-type lower bound** (`BehrendCliqueRemoval`):
   supplies `(2r - 5) / (2r - 3) ≤ δ_{poly-rem}(K_r)` for all `r ≥ 3`.

## Main declarations

* `SimpleGraph.isPopularEdgeAdmissible_top_fin_of_gt`,
  `SimpleGraph.popularEdgeThreshold_top_fin_le`: upper bound
  $\delta_{\mathrm{pop\text{-}edge}}(K_r) \le (2r - 5) / (2r - 3)$ for $r \ge 3$.
* `SimpleGraph.polyRemovalThreshold_top_fin_eq`, `SimpleGraph.linRemovalThreshold_top_fin_eq`,
  `SimpleGraph.popularEdgeThreshold_top_fin_eq`: **Fox–Wigderson clique removal threshold theorem**.
* `SimpleGraph.polyRemovalThreshold_top_fin_three`: specialization
  $\delta_{\mathrm{poly\text{-}rem}}(K_3) = 1 / 3$.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### Part 1: Weighted Greedy Clique-Replacement Upper Bound on Popular-Edge Threshold -/

section UpperBound

/-- Weighted degree step: in a simple graph `G` on `Fin n` with
`minDegree ≥ ((2r - 5)/(2r - 3) + ε) * n`, given vertices `u₀, u₁, u₂` and a finset `B` of size
`r - 3` (`3 ≤ r`), at least `((2r - 3) / 2) * ε * n` vertices `z : Fin n` are adjacent in `G` to
every vertex of `B` and to at least two of `u₀, u₁, u₂`. -/
private lemma card_good_vertices_ge {r n : ℕ} (hr : 3 ≤ r) {ε : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ((2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) + ε) * (n : ℝ) ≤ (G.minDegree : ℝ))
    {u₀ u₁ u₂ : Fin n} {B : Finset (Fin n)} (hcardB : #B = r - 3) :
    let Good : Finset (Fin n) := Finset.univ.filter fun z ↦
      (∀ b ∈ B, G.Adj b z) ∧
        2 ≤ (if G.Adj u₀ z then 1 else 0) + (if G.Adj u₁ z then 1 else 0) +
          (if G.Adj u₂ z then 1 else 0)
    ((2 * (r : ℝ) - 3) / 2) * ε * (n : ℝ) ≤ (#Good : ℝ) := by
  intro Good
  let w : Fin n → ℕ := fun z ↦
    (if G.Adj u₀ z then 1 else 0) + (if G.Adj u₁ z then 1 else 0) +
      (if G.Adj u₂ z then 1 else 0) + 2 * #(B.filter fun b ↦ G.Adj b z)
  have hw_good : ∀ z ∈ Good, w z ≤ 2 * r - 3 := fun z _ ↦ by
    have hB_le : #(B.filter fun b ↦ G.Adj b z) ≤ r - 3 :=
      (Finset.card_filter_le B _).trans_eq hcardB
    have h0 : (if G.Adj u₀ z then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h1 : (if G.Adj u₁ z then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h2 : (if G.Adj u₂ z then 1 else 0) ≤ 1 := by split_ifs <;> omega
    dsimp only [w]; omega
  have hw_bad : ∀ z ∈ Finset.univ \ Good, w z ≤ 2 * r - 5 := by
    intro z hz
    rw [Finset.mem_sdiff, Finset.mem_filter] at hz
    have hnot : ¬ ((∀ b ∈ B, G.Adj b z) ∧
        2 ≤ (if G.Adj u₀ z then 1 else 0) + (if G.Adj u₁ z then 1 else 0) +
          (if G.Adj u₂ z then 1 else 0)) := fun h ↦ hz.2 ⟨Finset.mem_univ z, h⟩
    by_cases hB_all : ∀ b ∈ B, G.Adj b z
    · have hA_lt : (if G.Adj u₀ z then 1 else 0) + (if G.Adj u₁ z then 1 else 0) +
          (if G.Adj u₂ z then 1 else 0) < 2 := by
        by_contra hge; exact hnot ⟨hB_all, by omega⟩
      have hB_le : #(B.filter fun b ↦ G.Adj b z) ≤ r - 3 :=
        (Finset.card_filter_le B _).trans_eq hcardB
      dsimp only [w]; omega
    · push Not at hB_all
      obtain ⟨b₀, hb₀, hnb₀⟩ := hB_all
      have hsub : B.filter (fun b ↦ G.Adj b z) ⊆ B.erase b₀ := fun b hb ↦ by
        rw [Finset.mem_filter] at hb
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hnb₀ (heq ▸ hb.2), hb.1⟩
      have hB_lt : #(B.filter fun b ↦ G.Adj b z) + 1 ≤ r - 3 := by
        have h1 := Finset.card_le_card hsub
        have hpos : 1 ≤ r - 3 := by
          have hb_pos : 0 < #B := Finset.card_pos.mpr ⟨b₀, hb₀⟩; omega
        rw [Finset.card_erase_of_mem hb₀, hcardB] at h1; omega
      have h0 : (if G.Adj u₀ z then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have h1 : (if G.Adj u₁ z then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have h2 : (if G.Adj u₂ z then 1 else 0) ≤ 1 := by split_ifs <;> omega
      dsimp only [w]; omega
  have hsum_upper : ∑ z : Fin n, w z ≤ (2 * r - 5) * n + 2 * #Good := by
    have hsplit : ∑ z : Fin n, w z = ∑ z ∈ Good, w z + ∑ z ∈ Finset.univ \ Good, w z := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ Good)]
    have h1 : ∑ z ∈ Good, w z ≤ #Good * (2 * r - 3) := by
      simpa using Finset.sum_le_card_nsmul Good w (2 * r - 3) hw_good
    have h2 : ∑ z ∈ Finset.univ \ Good, w z ≤ #(Finset.univ \ Good) * (2 * r - 5) := by
      simpa using Finset.sum_le_card_nsmul (Finset.univ \ Good) w (2 * r - 5) hw_bad
    have hcard_sdiff : #(Finset.univ \ Good) = n - #Good := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Good), Finset.card_univ, Fintype.card_fin]
    have hGood_le : #Good ≤ n := by simpa using Finset.card_le_univ Good
    rw [hsplit]; rw [hcard_sdiff] at h2
    have h2r3 : 3 ≤ 2 * r := by omega
    have h2r5 : 5 ≤ 2 * r := by omega
    zify [h2r3, h2r5, hGood_le] at h1 h2 ⊢; linarith
  have hsum_eq : ∑ z : Fin n, w z =
      G.degree u₀ + G.degree u₁ + G.degree u₂ + 2 * ∑ b ∈ B, G.degree b := by
    have hdeg_eq : ∀ x : Fin n, (∑ z : Fin n, if G.Adj x z then 1 else 0) = G.degree x := fun x ↦ by
      rw [Finset.sum_boole, Nat.cast_id, ← G.card_neighborFinset_eq_degree]
      congr 1; ext z; simp [G.mem_neighborFinset]
    have hB_sum : ∀ z : Fin n,
        2 * #(B.filter fun b ↦ G.Adj b z) = 2 * ∑ b ∈ B, if G.Adj b z then 1 else 0 := fun z ↦ by
      rw [Finset.sum_boole, Nat.cast_id]
    simp_rw [w, Finset.sum_add_distrib, hdeg_eq, hB_sum, ← Finset.mul_sum]
    rw [Finset.sum_comm]; simp_rw [hdeg_eq]
  have hsum_lower : (2 * r - 3) * G.minDegree ≤ ∑ z : Fin n, w z := by
    have hd0 := G.minDegree_le_degree u₀
    have hd1 := G.minDegree_le_degree u₁
    have hd2 := G.minDegree_le_degree u₂
    have hdB : (r - 3) * G.minDegree ≤ ∑ b ∈ B, G.degree b := by
      have hle := Finset.card_nsmul_le_sum B (fun b ↦ G.degree b) G.minDegree
        fun b _ ↦ G.minDegree_le_degree b
      rwa [hcardB, smul_eq_mul] at hle
    have h2r3 : 3 ≤ 2 * r := by omega
    rw [hsum_eq]; zify [hr, h2r3] at hdB ⊢; linarith
  have hcomb : (2 * (r : ℝ) - 3) * (G.minDegree : ℝ) ≤
      (2 * (r : ℝ) - 5) * (n : ℝ) + 2 * (#Good : ℝ) := by
    have hR : (((2 * r - 3) * G.minDegree : ℕ) : ℝ) ≤
        (((2 * r - 5) * n + 2 * #Good : ℕ) : ℝ) := Nat.cast_le.mpr (hsum_lower.trans hsum_upper)
    push_cast [Nat.cast_sub (by omega : 3 ≤ 2 * r), Nat.cast_sub (by omega : 5 ≤ 2 * r)] at hR
    linarith
  have h2r3_pos : (0 : ℝ) < 2 * (r : ℝ) - 3 := by
    have : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr; linarith
  have hdeg_mul :
      (2 * (r : ℝ) - 5) * (n : ℝ) + (2 * (r : ℝ) - 3) * ε * (n : ℝ) ≤
        (2 * (r : ℝ) - 3) * (G.minDegree : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hdeg h2r3_pos.le
    have h2 : (2 * (r : ℝ) - 3) * (((2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) + ε) * (n : ℝ)) =
        (2 * (r : ℝ) - 5) * (n : ℝ) + (2 * (r : ℝ) - 3) * ε * (n : ℝ) := by
      rw [← mul_assoc, mul_add, mul_div_cancel₀ _ h2r3_pos.ne']; ring
    linarith
  linarith

/-- Single-step vertex-extension count: given a valid `k`-tuple `y` (`k + 1 ≤ r - 2`), at least
`((2r - 3) / 4) * ε * n` vertices `z ∉ T₀ ∪ Y` extend `y` into an `r`-clique with `r - (k + 1)`
vertices from `T₀`. -/
private lemma exists_good_extension_step {r n k : ℕ} (hr : 3 ≤ r) (hk : k + 1 ≤ r - 2) {ε : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ((2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) + ε) * (n : ℝ) ≤ (G.minDegree : ℝ))
    {T₀ : Finset (Fin n)} (hT₀ : G.IsNClique r T₀)
    (hn_large : (r : ℝ) ≤ ((2 * (r : ℝ) - 3) / 4) * ε * (n : ℝ))
    {y : Fin k → Fin n} (hy_inj : Function.Injective y) (hy_notT₀ : ∀ i, y i ∉ T₀)
    {U : Finset (Fin n)} (hU_sub : U ⊆ T₀) (hU_card : #U = r - k)
    (hcliq : G.IsNClique r (Finset.univ.image y ∪ U)) :
    ((2 * (r : ℝ) - 3) / 4) * ε * (n : ℝ) ≤
      (#(Finset.univ.filter fun z ↦ z ∉ T₀ ∧ z ∉ Finset.univ.image y ∧
        ∃ U' ⊆ T₀, #U' = r - (k + 1) ∧
          G.IsNClique r (insert z (Finset.univ.image y ∪ U'))) : ℝ) := by
  have h3U : 3 ≤ #U := by omega
  obtain ⟨A, hAU, hA_card⟩ := Finset.exists_subset_card_eq h3U
  obtain ⟨u₀, u₁, u₂, _, _, _, hA_eq⟩ := Finset.card_eq_three.mp hA_card
  let Y : Finset (Fin n) := Finset.univ.image y
  have hY_card : #Y = k := by
    rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
  have hdisj_YU : Disjoint Y U := by
    rw [Finset.disjoint_left]
    intro v hvY hvU
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvY
    exact hy_notT₀ i (hU_sub hvU)
  let B : Finset (Fin n) := Y ∪ (U \ A)
  have hB_card : #B = r - 3 := by
    have hdisj_YUA : Disjoint Y (U \ A) := hdisj_YU.mono_right Finset.sdiff_subset
    rw [Finset.card_union_of_disjoint hdisj_YUA, hY_card,
      Finset.card_sdiff_of_subset hAU, hU_card, hA_card]
    omega
  let Good : Finset (Fin n) := Finset.univ.filter fun z ↦
    (∀ b ∈ B, G.Adj b z) ∧
      2 ≤ (if G.Adj u₀ z then 1 else 0) + (if G.Adj u₁ z then 1 else 0) +
        (if G.Adj u₂ z then 1 else 0)
  have hGood_ge : ((2 * (r : ℝ) - 3) / 2) * ε * (n : ℝ) ≤ (#Good : ℝ) :=
    card_good_vertices_ge hr G hdeg hB_card
  have hsub_ext : Good \ T₀ ⊆ Finset.univ.filter fun z ↦ z ∉ T₀ ∧ z ∉ Y ∧
      ∃ U' ⊆ T₀, #U' = r - (k + 1) ∧ G.IsNClique r (insert z (Y ∪ U')) := by
    intro z hz
    rw [Finset.mem_sdiff, Finset.mem_filter] at hz
    obtain ⟨⟨_, hzB, hzA⟩, hz_notT₀⟩ := hz
    have hz_notY : z ∉ Y := fun hzY ↦
      G.loopless.irrefl z (hzB z (Finset.mem_union_left _ hzY))
    have hex_drop : ∃ u_drop ∈ A, ∀ u ∈ A.erase u_drop, G.Adj u z := by
      have hmem_rest : ∀ {x a b : Fin n}, A = {u₀, u₁, u₂} →
          ({u₀, u₁, u₂} : Finset (Fin n)) = {x, a, b} → G.Adj a z → G.Adj b z →
            x ∈ A ∧ ∀ u ∈ A.erase x, G.Adj u z := by
        intro x a b hA hset ha hb
        refine ⟨hA ▸ hset ▸ Finset.mem_insert_self x _, fun u hu ↦ ?_⟩
        have hu_in : u ∈ ({x, a, b} : Finset (Fin n)) :=
          hset ▸ hA ▸ Finset.mem_of_mem_erase hu
        rcases Finset.mem_insert.mp hu_in with rfl | hu'
        · exact (Finset.ne_of_mem_erase hu rfl).elim
        · rcases Finset.mem_insert.mp hu' with rfl | hu''
          · exact ha
          · exact Finset.mem_singleton.mp hu'' ▸ hb
      by_cases h0 : G.Adj u₀ z
      · by_cases h1 : G.Adj u₁ z
        · exact ⟨u₂, hmem_rest hA_eq (by ext; simp [or_comm, or_left_comm]) h0 h1⟩
        · have h2 : G.Adj u₂ z := by by_contra h2; simp [h0, h1, h2] at hzA
          exact ⟨u₁, hmem_rest hA_eq (by ext; simp [or_left_comm]) h0 h2⟩
      · have h1 : G.Adj u₁ z := by
          by_contra h1; by_cases h2 : G.Adj u₂ z <;> simp [h0, h1, h2] at hzA
        have h2 : G.Adj u₂ z := by by_contra h2; simp [h0, h1, h2] at hzA
        exact ⟨u₀, hmem_rest hA_eq rfl h1 h2⟩
    obtain ⟨u_drop, hu_dropA, hadj_rem⟩ := hex_drop
    let U' : Finset (Fin n) := U.erase u_drop
    have hU'_sub : U' ⊆ T₀ := (Finset.erase_subset u_drop U).trans hU_sub
    have hU'_card : #U' = r - (k + 1) := by
      rw [Finset.card_erase_of_mem (hAU hu_dropA), hU_card]; omega
    have hYU'_cliq : G.IsNClique (r - 1) (Y ∪ U') := by
      refine ⟨hcliq.1.subset (Finset.union_subset_union Finset.Subset.rfl
        (Finset.erase_subset u_drop U)), ?_⟩
      rw [Finset.card_union_of_disjoint (hdisj_YU.mono_right (Finset.erase_subset _ _)),
        hY_card, hU'_card]; omega
    have hz_adj_all : ∀ w ∈ Y ∪ U', G.Adj z w := fun w hw ↦ by
      rcases Finset.mem_union.mp hw with hwY | hwU'
      · exact (hzB w (Finset.mem_union_left _ hwY)).symm
      · by_cases hwA : w ∈ A
        · exact (hadj_rem w (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hwU', hwA⟩)).symm
        · exact (hzB w (Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hwU', hwA⟩))).symm
    have hins : G.IsNClique (r - 1 + 1) (insert z (Y ∪ U')) := hYU'_cliq.insert hz_adj_all
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hins
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_notT₀, hz_notY, U', hU'_sub, hU'_card, hins⟩
  have hcard_sdiff : (#Good : ℝ) - (r : ℝ) ≤ (#(Good \ T₀) : ℝ) := by
    have hle_inter : #(Good ∩ T₀) ≤ r :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq hT₀.2
    have hsdiff_nat : #Good - #(Good ∩ T₀) = #(Good \ T₀) := by
      have := Finset.card_sdiff_add_card_inter Good T₀; omega
    have hle_good : #(Good ∩ T₀) ≤ #Good := Finset.card_le_card Finset.inter_subset_left
    have hR1 : (#Good : ℝ) - (#(Good ∩ T₀) : ℝ) = (#(Good \ T₀) : ℝ) := by
      rw [← Nat.cast_sub hle_good, hsdiff_nat]
    have hR2 : (#(Good ∩ T₀) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hle_inter
    linarith
  have hcard_ext : (#(Good \ T₀) : ℝ) ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hsub_ext)
  linarith

/-- Iterative `(r - 2)`-tuple clique-replacement step: for `0 ≤ t ≤ r - 2`, there are at least
`(((2r - 3) / 4) * ε * n) ^ t` injective `t`-tuples `y : Fin t → Fin n` in `Finset.univ \ T₀`
whose image together with an `(r - t)`-subset of `T₀` forms an `r`-clique in `G`, whenever `n` is
large enough that `(r : ℝ) ≤ ((2r - 3) / 4) * ε * n`. -/
private lemma card_valid_tuples_ge {r n : ℕ} (hr : 3 ≤ r) {ε : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ((2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) + ε) * (n : ℝ) ≤ (G.minDegree : ℝ))
    {T₀ : Finset (Fin n)} (hT₀ : G.IsNClique r T₀)
    (hn_large : (r : ℝ) ≤ ((2 * (r : ℝ) - 3) / 4) * ε * (n : ℝ)) :
    ∀ t : ℕ, t ≤ r - 2 →
      (((2 * (r : ℝ) - 3) / 4) * ε * (n : ℝ)) ^ t ≤
        (#((Finset.univ : Finset (Fin t → Fin n)).filter fun y ↦
          Function.Injective y ∧ (∀ i, y i ∉ T₀) ∧
            ∃ U ⊆ T₀, #U = r - t ∧ G.IsNClique r (Finset.univ.image y ∪ U)) : ℝ) := by
  intro t ht
  induction t with
  | zero =>
    rw [pow_zero]
    have hmem : (Fin.elim0 : Fin 0 → Fin n) ∈
        (Finset.univ : Finset (Fin 0 → Fin n)).filter (fun y ↦
          Function.Injective y ∧ (∀ i, y i ∉ T₀) ∧
            ∃ U ⊆ T₀, #U = r - 0 ∧ G.IsNClique r (Finset.univ.image y ∪ U)) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, T₀,
        Finset.Subset.rfl, by simp [hT₀.2], ?_⟩
      simpa using hT₀
    exact_mod_cast Finset.card_pos.mpr ⟨Fin.elim0, hmem⟩
  | succ k ih =>
    let Val_k : Finset (Fin k → Fin n) :=
      (Finset.univ : Finset (Fin k → Fin n)).filter fun y ↦
        Function.Injective y ∧ (∀ i, y i ∉ T₀) ∧
          ∃ U ⊆ T₀, #U = r - k ∧ G.IsNClique r (Finset.univ.image y ∪ U)
    let Val_succ : Finset (Fin (k + 1) → Fin n) :=
      (Finset.univ : Finset (Fin (k + 1) → Fin n)).filter fun y ↦
        Function.Injective y ∧ (∀ i, y i ∉ T₀) ∧
          ∃ U ⊆ T₀, #U = r - (k + 1) ∧ G.IsNClique r (Finset.univ.image y ∪ U)
    let Ext : (Fin k → Fin n) → Finset (Fin n) := fun y ↦
      Finset.univ.filter fun z ↦ z ∉ T₀ ∧ z ∉ Finset.univ.image y ∧
        ∃ U' ⊆ T₀, #U' = r - (k + 1) ∧
          G.IsNClique r (insert z (Finset.univ.image y ∪ U'))
    have hExt_ge : ∀ y ∈ Val_k, ((2 * (r : ℝ) - 3) / 4) * ε * (n : ℝ) ≤ (#(Ext y) : ℝ) := by
      intro y hy
      obtain ⟨_, hy_inj, hy_notT₀, U, hU_sub, hU_card, hcliq⟩ := Finset.mem_filter.mp hy
      exact exists_good_extension_step hr ht G hdeg hT₀ hn_large hy_inj hy_notT₀
        hU_sub hU_card hcliq
    have hsigma_le : #(Val_k.sigma Ext) ≤ #Val_succ := by
      refine Finset.card_le_card_of_injOn (fun p ↦ Fin.snoc p.1 p.2) ?_ ?_
      · rintro ⟨y, z⟩ hp
        rw [Finset.mem_coe, Finset.mem_sigma] at hp
        obtain ⟨hy, hz⟩ := hp
        rw [Finset.mem_filter] at hy hz
        obtain ⟨_, hy_inj, hy_notT₀, _⟩ := hy
        obtain ⟨_, hz_notT₀, hz_notY, U', hU'_sub, hU'_card, hcliq'⟩ := hz
        rw [Finset.mem_coe, Finset.mem_filter]
        have hsnoc_inj : Function.Injective (Fin.snoc y z) := fun i j hij ↦ by
          induction i using Fin.lastCases <;> induction j using Fin.lastCases
          · rfl
          · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact (hz_notY (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hij.symm⟩)).elim
          · rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
            exact (hz_notY (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hij⟩)).elim
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
            exact congrArg Fin.castSucc (hy_inj hij)
        have hsnoc_notT₀ : ∀ i : Fin (k + 1),
            Fin.snoc (α := fun _ ↦ Fin n) y z i ∉ T₀ := fun i ↦ by
          induction i using Fin.lastCases with
          | last => simpa using hz_notT₀
          | cast i₀ => simpa using hy_notT₀ i₀
        have himg_eq : Finset.univ.image (Fin.snoc (α := fun _ ↦ Fin n) y z) =
            insert z (Finset.univ.image y) := by
          ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
          refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
          · induction i using Fin.lastCases with
            | last =>
                rw [Fin.snoc_last (α := fun _ ↦ Fin n) z y] at hi; exact Or.inl hi.symm
            | cast i₀ =>
                rw [Fin.snoc_castSucc (α := fun _ ↦ Fin n) z y i₀] at hi; exact Or.inr ⟨i₀, hi⟩
          · rintro (rfl | ⟨i₀, rfl⟩)
            · exact ⟨Fin.last k, Fin.snoc_last (α := fun _ ↦ Fin n) v y⟩
            · exact ⟨i₀.castSucc, Fin.snoc_castSucc (α := fun _ ↦ Fin n) z y i₀⟩
        exact ⟨Finset.mem_univ _, hsnoc_inj, hsnoc_notT₀, U', hU'_sub, hU'_card,
          by rwa [himg_eq, Finset.insert_union]⟩
      · rintro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ heq
        have hz_eq : z₁ = z₂ := by simpa using congrFun heq (Fin.last k)
        subst hz_eq; congr 1; funext i; simpa using congrFun heq i.castSucc
    have hih := ih (Nat.le_of_succ_le ht)
    have hc_nn : 0 ≤ ((2 * (r : ℝ) - 3) / 4) * ε * (n : ℝ) :=
      (Nat.cast_nonneg r).trans hn_large
    calc (((2 * (r : ℝ) - 3) / 4) * ε * (n : ℝ)) ^ (k + 1)
        = (((2 * (r : ℝ) - 3) / 4) * ε * (n : ℝ)) ^ k *
            (((2 * (r : ℝ) - 3) / 4) * ε * (n : ℝ)) := pow_succ _ k
      _ ≤ (#Val_k : ℝ) * (((2 * (r : ℝ) - 3) / 4) * ε * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hih hc_nn
      _ ≤ ∑ y ∈ Val_k, (#(Ext y) : ℝ) := by
          rw [← nsmul_eq_mul]; exact Finset.card_nsmul_le_sum Val_k _ _ hExt_ge
      _ = (#(Val_k.sigma Ext) : ℝ) := by rw [Finset.card_sigma, Nat.cast_sum]
      _ ≤ (#Val_succ : ℝ) := Nat.cast_le.mpr hsigma_le

/-- Given an `r`-clique `C` in `G` (`#C = r`), `C` canonically determines an unlabelled subgraph
copy of `K_r` in `G` whose vertex set is `↑C` and whose edge set consists of all unordered pairs of
distinct vertices in `C`. -/
private noncomputable def cliqueSubgraph {V : Type*} {G : SimpleGraph V} {r : ℕ}
    {C : Finset V} (hC : G.IsNClique r C) : G.Subgraph where
  verts := (C : Set V)
  Adj u v := u ∈ C ∧ v ∈ C ∧ u ≠ v
  adj_sub h := hC.1 h.1 h.2.1 h.2.2
  edge_vert h := h.1
  symm := ⟨fun _ _ ⟨hu, hv, hne⟩ ↦ ⟨hv, hu, hne.symm⟩⟩

private lemma verts_cliqueSubgraph {V : Type*} {G : SimpleGraph V} {r : ℕ}
    {C : Finset V} (hC : G.IsNClique r C) :
    (cliqueSubgraph hC).verts = (C : Set V) :=
  rfl

private noncomputable def cliqueSubgraphIso {V : Type*} {G : SimpleGraph V} {r : ℕ}
    {C : Finset V} (hC : G.IsNClique r C) :
    (cliqueSubgraph hC).coe ≃g (⊤ : SimpleGraph (Fin r)) := by
  classical
  let eqV : (cliqueSubgraph hC).verts ≃ C := Equiv.refl _
  refine
    { toEquiv := eqV.trans (Fintype.equivOfCardEq
        (by rw [Fintype.card_coe, hC.2, Fintype.card_fin]))
      map_rel_iff' := ?_ }
  intro u v
  simp only [top_adj, ne_eq, Equiv.apply_eq_iff_eq, Subtype.ext_iff, Subgraph.coe_adj]
  change u.1 ≠ v.1 ↔ u.1 ∈ C ∧ v.1 ∈ C ∧ u.1 ≠ v.1
  exact ⟨fun hne ↦ ⟨u.2, v.2, hne⟩, fun h ↦ h.2.2⟩

private lemma mem_edgeSet_cliqueSubgraph {V : Type*} {G : SimpleGraph V} {r : ℕ}
    {C : Finset V} (hC : G.IsNClique r C) {u v : V} :
    s(u, v) ∈ (cliqueSubgraph hC).edgeSet ↔ u ∈ C ∧ v ∈ C ∧ u ≠ v :=
  Iff.rfl

/-- At most `t!` injective `t`-tuples share any given `t`-element image finset. -/
private lemma card_tuples_le_factorial_card_images {t n : ℕ}
    {Val : Finset (Fin t → Fin n)} (hinj : ∀ y ∈ Val, Function.Injective y) :
    #Val ≤ t.factorial * #(Val.image fun y ↦ Finset.univ.image y) := by
  classical
  let Imgs := Val.image fun y ↦ Finset.univ.image y
  have hfib : ∀ Y ∈ Imgs, #(Val.filter fun y ↦ Finset.univ.image y = Y) ≤ t.factorial := by
    intro Y hY
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hY
    have hcardY : #(Finset.univ.image y₀) = t := by
      rw [Finset.card_image_of_injective _ (hinj y₀ hy₀), Finset.card_univ, Fintype.card_fin]
    let eqY : Fin t ≃ Finset.univ.image y₀ :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hcardY])
    let toPerm :
        {y : Fin t → Fin n // y ∈ Val.filter fun y ↦ Finset.univ.image y = Finset.univ.image y₀} →
          Equiv.Perm (Fin t) := fun y ↦
      Equiv.ofBijective (fun i ↦ eqY.symm ⟨y.1 i, by
        have hmem : y.1 i ∈ Finset.univ.image y.1 := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rwa [(Finset.mem_filter.mp y.2).2] at hmem⟩)
        (Finite.injective_iff_bijective.mp fun i j hij ↦
          (hinj y.1 (Finset.mem_filter.mp y.2).1) (Subtype.ext_iff.mp (eqY.symm.injective hij)))
    have htoPerm_inj : Function.Injective toPerm := fun y₁ y₂ heq ↦ by
      apply Subtype.ext; funext i
      simpa [toPerm] using congrArg (fun x : Fin t ↦ (eqY x).1) (Equiv.congr_fun heq i)
    have hcard_le := Fintype.card_le_of_injective toPerm htoPerm_inj
    rwa [Fintype.card_coe, Fintype.card_perm, Fintype.card_fin] at hcard_le
  rw [Finset.card_eq_sum_card_image (fun y : Fin t → Fin n ↦ Finset.univ.image y) Val]
  exact (Finset.sum_le_sum hfib).trans_eq (by rw [Finset.sum_const, smul_eq_mul, mul_comm])

/-- Pigeonhole assignment of each extended `(r - 2)`-vertex set `Y` disjoint from `T₀ = φ(K_r)` to
an `r`-clique copy containing an edge of `φ`. -/
private lemma card_images_le_sum_copyCountContainingEdge {r n : ℕ}
    {G : SimpleGraph (Fin n)} (φ : (⊤ : SimpleGraph (Fin r)).Copy G)
    (Val : Finset (Fin (r - 2) → Fin n))
    (hVal : ∀ y ∈ Val, (∀ i, y i ∉ Finset.univ.map φ.toEmbedding) ∧
      ∃ U ⊆ Finset.univ.map φ.toEmbedding,
        #U = 2 ∧ G.IsNClique r (Finset.univ.image y ∪ U)) :
    #(Val.image fun y ↦ Finset.univ.image y) ≤
      ∑ e ∈ (⊤ : SimpleGraph (Fin r)).edgeFinset.image (Sym2.map φ),
        copyCountContainingEdge (⊤ : SimpleGraph (Fin r)) G e := by
  classical
  let T₀ : Finset (Fin n) := Finset.univ.map φ.toEmbedding
  let Ef : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin r)).edgeFinset.image (Sym2.map φ)
  let Imgs : Finset (Finset (Fin n)) := Val.image fun y ↦ Finset.univ.image y
  have hex_choice : ∀ Y ∈ Imgs,
      ∃ (e : Sym2 (Fin n)) (C : Finset (Fin n)) (hC : G.IsNClique r C),
        e ∈ Ef ∧ e ∈ (cliqueSubgraph hC).edgeSet ∧ C \ T₀ = Y := by
    intro Y hY
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨hy_notT₀, U, hU_sub, hU_card, hcliq⟩ := hVal y hy
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hU_card
    have haT₀ : a ∈ T₀ := hU_sub (by simp)
    have hbT₀ : b ∈ T₀ := hU_sub (by simp)
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_map.mp haT₀
    obtain ⟨j₀, _, rfl⟩ := Finset.mem_map.mp hbT₀
    have hij₀ : i₀ ≠ j₀ := fun h ↦ hab (congrArg φ.toEmbedding h)
    refine ⟨s(φ i₀, φ j₀), _, hcliq,
      Finset.mem_image.mpr ⟨s(i₀, j₀), by simp [hij₀], rfl⟩,
      (mem_edgeSet_cliqueSubgraph hcliq).mpr
        ⟨Finset.mem_union_right _ (Finset.mem_insert_self _ _),
         Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
         hab⟩, ?_⟩
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨Or.inl ⟨i, hi⟩, hi ▸ hy_notT₀ i⟩⟩
    rintro ⟨(hv | hv), hnotT₀⟩
    · exact hv
    · rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact (hnotT₀ haT₀).elim
      · exact (hnotT₀ (Finset.mem_singleton.mp hv' ▸ hbT₀)).elim
  choose e_of C_of hC_of he_mem he_edge hsdiff_eq using fun Y : Imgs ↦ hex_choice Y.1 Y.2
  let CopiesAt : Sym2 (Fin n) → Type := fun e ↦
    {S : G.Subgraph // Nonempty (S.coe ≃g (⊤ : SimpleGraph (Fin r))) ∧ e ∈ S.edgeSet}
  let f_inj : Imgs → Σ e : Ef, CopiesAt e.1 := fun Y ↦
    ⟨⟨e_of Y, he_mem Y⟩, ⟨cliqueSubgraph (hC_of Y), ⟨cliqueSubgraphIso (hC_of Y)⟩, he_edge Y⟩⟩
  have hf_inj : Function.Injective f_inj := fun Y₁ Y₂ heq ↦ by
    have hS_eq : cliqueSubgraph (hC_of Y₁) = cliqueSubgraph (hC_of Y₂) :=
      congrArg (fun p : Σ e : Ef, CopiesAt e.1 ↦ p.2.1) heq
    have hverts_eq : (C_of Y₁ : Set (Fin n)) = (C_of Y₂ : Set (Fin n)) := by
      simpa only [verts_cliqueSubgraph] using congrArg Subgraph.verts hS_eq
    have hC_eq : C_of Y₁ = C_of Y₂ := Finset.coe_inj.mp hverts_eq
    exact Subtype.ext (by rw [← hsdiff_eq Y₁, ← hsdiff_eq Y₂, hC_eq])
  have hcard_le := Fintype.card_le_of_injective f_inj hf_inj
  rw [Fintype.card_coe, Fintype.card_sigma] at hcard_le
  refine hcard_le.trans_eq (by
    rw [← Finset.sum_coe_sort Ef]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [copyCountContainingEdge_def, Nat.card_eq_fintype_card])

/-- Every `γ > (2r - 5) / (2r - 3)` is popular-edge admissible for `K_r` (`⊤ : SimpleGraph (Fin r)`)
for all `r ≥ 3`. -/
theorem isPopularEdgeAdmissible_top_fin_of_gt {r : ℕ} (hr : 3 ≤ r) {γ : ℝ}
    (hγ : (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) < γ) :
    (⊤ : SimpleGraph (Fin r)).IsPopularEdgeAdmissible γ := by
  classical
  have h2r3_pos : (0 : ℝ) < 2 * (r : ℝ) - 3 := by
    have hrR : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr; linarith
  have h2r5_nn : (0 : ℝ) ≤ 2 * (r : ℝ) - 5 := by
    have hrR : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr; linarith
  have hγ_nn : 0 ≤ γ := (div_nonneg h2r5_nn h2r3_pos.le).trans hγ.le
  let ε : ℝ := γ - (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3)
  have hε : 0 < ε := sub_pos.mpr hγ
  have hγ_eq : (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) + ε = γ := add_sub_cancel _ _
  let c : ℝ := ((2 * (r : ℝ) - 3) / 4) * ε
  have hc_pos : 0 < c := by positivity
  let E_card : ℕ := ((⊤ : SimpleGraph (Fin r)).edgeFinset).card
  have hE_pos : 0 < E_card := Finset.card_pos.mpr
    ⟨s((⟨0, by omega⟩ : Fin r), ⟨1, by omega⟩), by simp⟩
  let N₀ : ℕ := ⌈(r : ℝ) / c⌉₊ + 1
  have hN₀_pos : 0 < N₀ := Nat.succ_pos _
  let β₁ : ℝ := c ^ (r - 2) / (((r - 2).factorial : ℝ) * (E_card : ℝ))
  let β₂ : ℝ := 1 / ((N₀ : ℝ) ^ (r - 2))
  let β : ℝ := min β₁ β₂
  have hfac_pos : (0 : ℝ) < ((r - 2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hE_posR : (0 : ℝ) < (E_card : ℝ) := Nat.cast_pos.mpr hE_pos
  have hβ₁_pos : 0 < β₁ := div_pos (pow_pos hc_pos _) (mul_pos hfac_pos hE_posR)
  have hβ₂_pos : 0 < β₂ := by positivity
  refine ⟨hγ_nn, β, lt_min hβ₁_pos hβ₂_pos, fun n G _ hdeg φ ↦ ?_⟩
  simp only [Fintype.card_fin]
  rcases lt_or_ge n N₀ with hn_small | hn_large_nat
  · let u₀ : Fin r := ⟨0, by omega⟩
    let u₁ : Fin r := ⟨1, by omega⟩
    let e₀ : Sym2 (Fin n) := s(φ u₀, φ u₁)
    have he₀_mem : e₀ ∈ copyEdgeSet φ := ⟨s(u₀, u₁), by simp [u₀, u₁], rfl⟩
    have h1_le : 1 ≤ copyCountContainingEdge (⊤ : SimpleGraph (Fin r)) G e₀ := by
      have : Nonempty {S : G.Subgraph //
          Nonempty (S.coe ≃g (⊤ : SimpleGraph (Fin r))) ∧ e₀ ∈ S.edgeSet} :=
        ⟨⟨φ.toSubgraph, ⟨φ.isoToSubgraph.symm⟩, edgeSet_toSubgraph_eq_copyEdgeSet φ ▸ he₀_mem⟩⟩
      exact Nat.card_pos
    refine ⟨e₀, he₀_mem, ?_⟩
    have hn_le : (n : ℝ) ^ (r - 2) ≤ (N₀ : ℝ) ^ (r - 2) :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) (Nat.cast_le.mpr hn_small.le) (r - 2)
    have hβ_le : β * (n : ℝ) ^ (r - 2) ≤ 1 :=
      (mul_le_mul (min_le_right _ _) hn_le (by positivity) hβ₂_pos.le).trans_eq
        (one_div_mul_cancel (pow_pos (Nat.cast_pos.mpr hN₀_pos) _).ne')
    exact hβ_le.trans (by exact_mod_cast h1_le)
  · have hn_large : (r : ℝ) ≤ c * (n : ℝ) := by
      have hceil : (r : ℝ) / c ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_of_succ_le hn_large_nat))
      linarith [(div_le_iff₀ hc_pos).mp hceil]
    let T₀ : Finset (Fin n) := Finset.univ.map φ.toEmbedding
    have hT₀ : G.IsNClique r T₀ := by simpa [T₀, Fintype.card_fin] using isNClique_map_copy_top φ
    have hdeg' : ((2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) + ε) * (n : ℝ) ≤ (G.minDegree : ℝ) := by
      rwa [hγ_eq]
    have htuples := card_valid_tuples_ge hr G hdeg' hT₀ hn_large (r - 2) le_rfl
    let Val : Finset (Fin (r - 2) → Fin n) :=
      (Finset.univ : Finset (Fin (r - 2) → Fin n)).filter fun y ↦
        Function.Injective y ∧ (∀ i, y i ∉ T₀) ∧
          ∃ U ⊆ T₀, #U = r - (r - 2) ∧ G.IsNClique r (Finset.univ.image y ∪ U)
    change (c * (n : ℝ)) ^ (r - 2) ≤ (#Val : ℝ) at htuples
    have hVal_le_Imgs : #Val ≤ (r - 2).factorial * #(Val.image fun y ↦ Finset.univ.image y) :=
      card_tuples_le_factorial_card_images fun y hy ↦ (Finset.mem_filter.mp hy).2.1
    let Ef : Finset (Sym2 (Fin n)) := (⊤ : SimpleGraph (Fin r)).edgeFinset.image (Sym2.map φ)
    have hEf_card : #Ef = E_card :=
      Finset.card_image_of_injective _ (Sym2.map.injective φ.injective)
    have hEf_coe : (Ef : Set (Sym2 (Fin n))) = copyEdgeSet φ := by rw [copyEdgeSet_def]; simp [Ef]
    have hImgs_le_sum : #(Val.image fun y ↦ Finset.univ.image y) ≤
        ∑ e ∈ Ef, copyCountContainingEdge (⊤ : SimpleGraph (Fin r)) G e :=
      card_images_le_sum_copyCountContainingEdge φ Val fun y hy ↦ by
        obtain ⟨_, _, hy_notT₀, U, hU_sub, hU_card, hcliq⟩ := Finset.mem_filter.mp hy
        exact ⟨hy_notT₀, U, hU_sub, by omega, hcliq⟩
    by_contra hnot_exists
    push Not at hnot_exists
    have hsum_lt : (∑ e ∈ Ef, (copyCountContainingEdge (⊤ : SimpleGraph (Fin r)) G e : ℝ)) <
        (E_card : ℝ) * (β * (n : ℝ) ^ (r - 2)) := by
      have hne_Ef : Ef.Nonempty := Finset.card_pos.mp (hEf_card ▸ hE_pos)
      calc ∑ e ∈ Ef, (copyCountContainingEdge (⊤ : SimpleGraph (Fin r)) G e : ℝ)
          < ∑ _ ∈ Ef, β * (n : ℝ) ^ (r - 2) :=
            Finset.sum_lt_sum_of_nonempty hne_Ef fun e he ↦
              hnot_exists e (hEf_coe ▸ Finset.mem_coe.mpr he)
        _ = (E_card : ℝ) * (β * (n : ℝ) ^ (r - 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hEf_card]
    have hVal_bound : (#Val : ℝ) ≤ ((r - 2).factorial : ℝ) *
        ∑ e ∈ Ef, (copyCountContainingEdge (⊤ : SimpleGraph (Fin r)) G e : ℝ) := by
      have h_nat : #Val ≤ (r - 2).factorial *
          ∑ e ∈ Ef, copyCountContainingEdge (⊤ : SimpleGraph (Fin r)) G e :=
        hVal_le_Imgs.trans (Nat.mul_le_mul_left _ hImgs_le_sum)
      have h_real : (#Val : ℝ) ≤
          (((r - 2).factorial *
            ∑ e ∈ Ef, copyCountContainingEdge (⊤ : SimpleGraph (Fin r)) G e : ℕ) : ℝ) :=
        Nat.cast_le.mpr h_nat
      simpa only [Nat.cast_mul, Nat.cast_sum] using h_real
    have hupper : ((r - 2).factorial : ℝ) * ((E_card : ℝ) * (β * (n : ℝ) ^ (r - 2))) ≤
        (c * (n : ℝ)) ^ (r - 2) := by
      calc ((r - 2).factorial : ℝ) * ((E_card : ℝ) * (β * (n : ℝ) ^ (r - 2)))
          ≤ ((r - 2).factorial : ℝ) * ((E_card : ℝ) * (β₁ * (n : ℝ) ^ (r - 2))) := by
            gcongr; exact min_le_left _ _
        _ = (c * (n : ℝ)) ^ (r - 2) := by
            rw [mul_pow]; dsimp only [β₁]; field_simp [hfac_pos.ne', hE_posR.ne']
    exact lt_irrefl _ (htuples.trans_lt
      ((hVal_bound.trans_lt (mul_lt_mul_of_pos_left hsum_lt hfac_pos)).trans_le hupper))

/-- Upper bound $\delta_{\mathrm{pop\text{-}edge}}(K_r) \le (2r - 5) / (2r - 3)$ for all
$r \ge 3$. -/
theorem popularEdgeThreshold_top_fin_le {r : ℕ} (hr : 3 ≤ r) :
    (⊤ : SimpleGraph (Fin r)).popularEdgeThreshold ≤ (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  exact csInf_le (⊤ : SimpleGraph (Fin r)).bddBelow_isPopularEdgeAdmissible
    (isPopularEdgeAdmissible_top_fin_of_gt hr (lt_add_of_pos_right _ hη))

end UpperBound

/-! ### Part 2: Fox–Wigderson Clique Removal Threshold Theorem -/

section MainTheorem

private lemma top_fin_threshold_chain {r : ℕ} (hr : 3 ≤ r) :
    (⊤ : SimpleGraph (Fin r)).polyRemovalThreshold ≤
        (⊤ : SimpleGraph (Fin r)).linRemovalThreshold ∧
      (⊤ : SimpleGraph (Fin r)).linRemovalThreshold ≤
        (⊤ : SimpleGraph (Fin r)).popularEdgeThreshold := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  exact ⟨(⊤ : SimpleGraph (Fin r)).polyRemovalThreshold_le_linRemovalThreshold,
    linRemovalThreshold_le_popularEdgeThreshold ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩⟩

/-- **Fox–Wigderson clique removal threshold theorem (polynomial removal)**:
for every $r \ge 3$, $\delta_{\mathrm{poly\text{-}rem}}(K_r) = (2r - 5) / (2r - 3)$. -/
theorem polyRemovalThreshold_top_fin_eq {r : ℕ} (hr : 3 ≤ r) :
    (⊤ : SimpleGraph (Fin r)).polyRemovalThreshold = (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) := by
  obtain ⟨h1, h2⟩ := top_fin_threshold_chain hr
  exact le_antisymm ((h1.trans h2).trans (popularEdgeThreshold_top_fin_le hr))
    (le_polyRemovalThreshold_top_fin hr)

/-- **Fox–Wigderson clique removal threshold theorem (linear removal)**:
for every $r \ge 3$, $\delta_{\mathrm{lin\text{-}rem}}(K_r) = (2r - 5) / (2r - 3)$. -/
theorem linRemovalThreshold_top_fin_eq {r : ℕ} (hr : 3 ≤ r) :
    (⊤ : SimpleGraph (Fin r)).linRemovalThreshold = (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) := by
  obtain ⟨h1, h2⟩ := top_fin_threshold_chain hr
  exact le_antisymm (h2.trans (popularEdgeThreshold_top_fin_le hr))
    ((le_polyRemovalThreshold_top_fin hr).trans h1)

/-- **Fox–Wigderson clique removal threshold theorem (popular-edge threshold)**:
for every $r \ge 3$, $\delta_{\mathrm{pop\text{-}edge}}(K_r) = (2r - 5) / (2r - 3)$. -/
theorem popularEdgeThreshold_top_fin_eq {r : ℕ} (hr : 3 ≤ r) :
    (⊤ : SimpleGraph (Fin r)).popularEdgeThreshold = (2 * (r : ℝ) - 5) / (2 * (r : ℝ) - 3) := by
  obtain ⟨h1, h2⟩ := top_fin_threshold_chain hr
  exact le_antisymm (popularEdgeThreshold_top_fin_le hr)
    (((le_polyRemovalThreshold_top_fin hr).trans h1).trans h2)

/-- Specialization at $r = 3$: $\delta_{\mathrm{poly\text{-}rem}}(K_3) = 1 / 3$. -/
theorem polyRemovalThreshold_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).polyRemovalThreshold = 1 / 3 := by
  rw [polyRemovalThreshold_top_fin_eq (le_refl 3)]; norm_num

end MainTheorem

end SimpleGraph

module

public import PaperLib.Combinatorics.Regularity.TwoColorEquipartition
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Regularity.Partition.Equitabilise
import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Two-Color Degree Form of Szemerédi's Regularity Lemma

This module proves the two-color degree form of Szemerédi's regularity lemma refining a prescribed
partition `W` of a finite graph `G = G₁ ⊔ G₂` (Komlós–Simonovits 1996; Kühn–Osthus 2009).

Starting from a two-color uniform equipartition `P` below a seed equipartition almost refining `W`
(`SimpleGraph.exists_twoColor_isUniform_equipartition_le`), we discard clusters failing to refine
`W` or belonging to too many non-uniform pairs, trim high-loss vertices and equalize cluster sizes,
and delete intra-cluster, non-uniform, and sparse color edges.

Both the general two-color degree bound `(G.degree v : ℝ) - (2 * d + ε) * |V| ≤ H.degree v`
(valid for arbitrary `G = G₁ ⊔ G₂` and any `d > 0`) and the sharp complete-graph specialization
`(G.degree v : ℝ) - (d + ε) * |V| ≤ H.degree v` when `G = ⊤` and `0 < d ≤ 1 / 2` are proved,
together with a concrete uniformity witness on `SimpleGraph (Fin 4)`.

## Main declarations

- `SimpleGraph.szemeredi_regularity_twoColor_degreeForm`: general two-color degree form refining a
  prescribed partition `W` with per-vertex degree loss at most `(2 * d + ε) * |V|`.
- `SimpleGraph.szemeredi_regularity_twoColor_degreeForm_top`: complete-graph specialization
  (`G = ⊤`, `0 < d ≤ 1 / 2`) with sharper per-vertex degree loss at most `(d + ε) * |V|`.
- `SimpleGraph.card_highDeg_witness_fin4`: concrete uniformity and density witness on
  `SimpleGraph (Fin 4)`.
-/

@[expose] public section

open Finset Finpartition Fintype SzemerediRegularity

namespace SimpleGraph

section DegreeFormHelpers

variable {V : Type*}

private lemma card_highDeg_lt_of_isUniform (G : SimpleGraph V) [DecidableRel G.Adj]
    {B C : Finset V} {ε' d : ℝ} (hε₀ : 0 < ε') (hε₁ : ε' ≤ 1) (hB : B.Nonempty) (hC : C.Nonempty)
    (hunif : G.IsUniform ε' B C) (hdens : (G.edgeDensity B C : ℝ) < d) :
    (#{v ∈ B | (d + ε') * #C ≤ #(C.filter (G.Adj v))} : ℝ) < ε' * #B := by
  classical
  by_contra! hge
  let S := B.filter (fun v ↦ (d + ε') * #C ≤ #(C.filter (G.Adj v)))
  have hS_sub : S ⊆ B := Finset.filter_subset _ _
  have hS_card : (#B : ℝ) * ε' ≤ #S := by linarith
  have hC_card : (#C : ℝ) * ε' ≤ #C := mul_le_of_le_one_right (Nat.cast_nonneg _) hε₁
  have hreg := hunif hS_sub Subset.rfl hS_card hC_card
  have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.2 hB.card_pos
  have hS_pos : (0 : ℝ) < #S := by nlinarith
  have hC_pos : (0 : ℝ) < #C := Nat.cast_pos.2 hC.card_pos
  have hinter : (d + ε') * (#S : ℝ) * #C ≤ #(G.interedges S C) := by
    have heq : G.interedges S C = S.biUnion (fun v ↦ ({v} : Finset V) ×ˢ C.filter (G.Adj v)) := by
      ext ⟨u, w⟩
      simp only [mem_interedges_iff, mem_biUnion, mem_product, mem_singleton, mem_filter]
      constructor
      · rintro ⟨hu, hw, huw⟩
        exact ⟨u, hu, rfl, hw, huw⟩
      · rintro ⟨a, ha, h1, hw, haw⟩
        subst h1
        exact ⟨ha, hw, haw⟩
    have hdisj :
        (S : Set V).PairwiseDisjoint (fun v ↦ ({v} : Finset V) ×ˢ C.filter (G.Adj v)) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [mem_product, mem_singleton] at h1 h2
      exact hab (h1.1.symm.trans h2.1)
    have hcard_eq : ∑ v ∈ S, #(C.filter (G.Adj v)) = #(G.interedges S C) := by
      rw [heq, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.card_product, Finset.card_singleton, one_mul]
    have hsum : ∑ _v ∈ S, (d + ε') * #C ≤ ∑ v ∈ S, (#(C.filter (G.Adj v)) : ℝ) :=
      Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.1 hv).2
    rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, hcard_eq] at hsum
    linarith
  have hdens_ge : d + ε' ≤ G.edgeDensity S C := by
    have hmul := G.card_mul_card_mul_edgeDensity_real S C
    nlinarith [mul_pos hS_pos hC_pos]
  linarith [(abs_sub_lt_iff.1 hreg).1]

private lemma isUniform_of_subset_large (G : SimpleGraph V) [DecidableRel G.Adj]
    {B C V_B V_C : Finset V} {ε ε' : ℝ} (hε' : 2 * ε' ≤ ε) (hε'_half : ε' ≤ 1 / 2)
    (hVB : V_B ⊆ B) (hVC : V_C ⊆ C) (hBsz : (#B : ℝ) ≤ 2 * #V_B)
    (hCsz : (#C : ℝ) ≤ 2 * #V_C) (hunif : G.IsUniform ε' B C) :
    G.IsUniform ε V_B V_C := by
  intro A' hA' C' hC' hs ht
  have hε'_eps : ε' ≤ ε / 2 := by linarith
  have hA'_sz : (#B : ℝ) * ε' ≤ #A' := by
    calc (#B : ℝ) * ε' ≤ (2 * #V_B) * (ε / 2) :=
          mul_le_mul hBsz hε'_eps (hunif.pos.le) (by positivity)
      _ = #V_B * ε := by ring
      _ ≤ #A' := hs
  have hC'_sz : (#C : ℝ) * ε' ≤ #C' := by
    calc (#C : ℝ) * ε' ≤ (2 * #V_C) * (ε / 2) :=
          mul_le_mul hCsz hε'_eps (hunif.pos.le) (by positivity)
      _ = #V_C * ε := by ring
      _ ≤ #C' := ht
  have hVB_sz : (#B : ℝ) * ε' ≤ #V_B := by nlinarith [Nat.cast_nonneg (α := ℝ) #V_B]
  have hVC_sz : (#C : ℝ) * ε' ≤ #V_C := by nlinarith [Nat.cast_nonneg (α := ℝ) #V_C]
  have h1 := hunif (hA'.trans hVB) (hC'.trans hVC) hA'_sz hC'_sz
  have h2 := hunif hVB hVC hVB_sz hVC_sz
  calc |(G.edgeDensity A' C' : ℝ) - G.edgeDensity V_B V_C|
      ≤ |(G.edgeDensity A' C' : ℝ) - G.edgeDensity B C| +
          |(G.edgeDensity B C : ℝ) - G.edgeDensity V_B V_C| :=
        abs_sub_le (G.edgeDensity A' C' : ℝ) (G.edgeDensity B C) (G.edgeDensity V_B V_C)
    _ = |(G.edgeDensity A' C' : ℝ) - G.edgeDensity B C| +
          |(G.edgeDensity V_B V_C : ℝ) - G.edgeDensity B C| := by
        rw [abs_sub_comm (G.edgeDensity B C : ℝ)]
    _ < ε' + ε' := add_lt_add h1 h2
    _ ≤ ε := by linarith

private lemma isUniform_empty_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    {B C : Finset V} {ε : ℝ} (hε : 0 < ε) (h0 : ∀ u ∈ B, ∀ v ∈ C, ¬G.Adj u v) :
    G.IsUniform ε B C ∧ G.edgeDensity B C = 0 := by
  have hinter_all : ∀ {A' C' : Finset V}, A' ⊆ B → C' ⊆ C → G.interedges A' C' = ∅ := by
    intro A' C' hA' hC'
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨u, v⟩ huv
    obtain ⟨hu, hv, hadj⟩ := G.mem_interedges_iff.1 huv
    exact h0 u (hA' hu) v (hC' hv) hadj
  refine ⟨fun A' hA' C' hC' _ _ ↦ ?_, ?_⟩
  · simp [edgeDensity_def, hinter_all hA' hC', hinter_all Subset.rfl Subset.rfl, hε]
  · simp [edgeDensity_def, hinter_all Subset.rfl Subset.rfl]

private lemma twoColor_top_edgeDensity_sum (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (hcov : G₁ ⊔ G₂ = ⊤) (hdisj : Disjoint G₁ G₂)
    {A B : Finset V} (hdisjAB : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty) :
    (G₁.edgeDensity A B : ℝ) + (G₂.edgeDensity A B : ℝ) = 1 := by
  classical
  have hU : G₁.interedges A B ∪ G₂.interedges A B = A ×ˢ B := by
    ext ⟨u, w⟩
    simp only [mem_union, mem_interedges_iff, mem_product]
    constructor
    · rintro (⟨hu, hw, _⟩ | ⟨hu, hw, _⟩) <;> exact ⟨hu, hw⟩
    · rintro ⟨hu, hw⟩
      have hne : u ≠ w := fun h ↦ Finset.disjoint_left.1 hdisjAB hu (h ▸ hw)
      have htop : (G₁ ⊔ G₂).Adj u w := by rw [hcov]; exact hne
      rcases htop with h1 | h2
      · exact Or.inl ⟨hu, hw, h1⟩
      · exact Or.inr ⟨hu, hw, h2⟩
  have hI : Disjoint (G₁.interedges A B) (G₂.interedges A B) := by
    rw [Finset.disjoint_left]
    rintro ⟨u, w⟩ h1 h2
    exact hdisj.le_bot ⟨(G₁.mem_interedges_iff.1 h1).2.2, (G₂.mem_interedges_iff.1 h2).2.2⟩
  have hcast : (#(G₁.interedges A B) : ℝ) + #(G₂.interedges A B) = #A * #B := by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hI, hU, Finset.card_product])
  rw [← G₁.card_mul_card_mul_edgeDensity_real A B,
    ← G₂.card_mul_card_mul_edgeDensity_real A B] at hcast
  have hpos : (0 : ℝ) < #A * #B := by
    have := hA.card_pos; have := hB.card_pos; positivity
  nlinarith

end DegreeFormHelpers

section DegreeFormMain

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_badV_le_of_good (G₁ G₂ : SimpleGraph V) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] {P : Finpartition (univ : Finset V)} (hPeq : P.IsEquipartition)
    {Good : Finset (Finset V)} (hGP : Good ⊆ P.parts)
    {ε' d : ℝ} (hε₀ : 0 < ε') (hε₁ : ε' ≤ 1) (B : Finset V) (hBG : B ∈ Good) :
    let badDegPairs := fun (C : Finset V) (v : V) ↦
      ((G₁.edgeDensity B C : ℝ) < d + ε' ∧ (d + 2 * ε') * #C ≤ #(C.filter (G₁.Adj v))) ∨
      ((G₂.edgeDensity B C : ℝ) < d + ε' ∧ (d + 2 * ε') * #C ≤ #(C.filter (G₂.Adj v)))
    let badPartnerSet := fun (v : V) ↦
      Good.filter (fun C ↦ C ≠ B ∧ G₁.IsUniform ε' B C ∧ G₂.IsUniform ε' B C ∧ badDegPairs C v)
    let BadV := B.filter (fun v ↦ Real.sqrt (2 * ε') * #P.parts < (#(badPartnerSet v) : ℝ))
    #(BadV) ≤ ⌊Real.sqrt (2 * ε') * (Fintype.card V / #P.parts + 1)⌋₊ := by
  classical
  intro badDegPairs badPartnerSet BadV
  have hBP : B ∈ P.parts := hGP hBG
  have hBne : B.Nonempty := P.nonempty_of_mem_parts hBP
  have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.2 hBne.card_pos
  let GF := Good.filter (fun C ↦ C ≠ B ∧ G₁.IsUniform ε' B C ∧ G₂.IsUniform ε' B C)
  have hC_bound : ∀ C ∈ GF, (#(B.filter (fun v ↦ badDegPairs C v)) : ℝ) ≤ 2 * ε' * #B := by
    intro C hC
    obtain ⟨hCG, -, hu1, hu2⟩ := Finset.mem_filter.1 hC
    have hCne : C.Nonempty := P.nonempty_of_mem_parts (hGP hCG)
    let S1 := B.filter
      (fun v ↦ (G₁.edgeDensity B C : ℝ) < d + ε' ∧ (d + 2 * ε') * #C ≤ #(C.filter (G₁.Adj v)))
    let S2 := B.filter
      (fun v ↦ (G₂.edgeDensity B C : ℝ) < d + ε' ∧ (d + 2 * ε') * #C ≤ #(C.filter (G₂.Adj v)))
    have hsub : B.filter (fun v ↦ badDegPairs C v) ⊆ S1 ∪ S2 := by
      intro v hv
      obtain ⟨hvB, hbd⟩ := Finset.mem_filter.1 hv
      rcases hbd with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hvB, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hvB, h2⟩)
    have hS1 : (#S1 : ℝ) ≤ ε' * #B := by
      by_cases hd1 : (G₁.edgeDensity B C : ℝ) < d + ε'
      · have hS1eq : S1 = B.filter (fun v ↦ ((d + ε') + ε') * #C ≤ #(C.filter (G₁.Adj v))) := by
          ext v; simp [S1, hd1, add_assoc, two_mul]
        rw [hS1eq]
        exact (card_highDeg_lt_of_isUniform G₁ hε₀ hε₁ hBne hCne hu1 hd1).le
      · have hS10 : S1 = ∅ := by ext v; simp [S1, hd1]
        rw [hS10, Finset.card_empty, Nat.cast_zero]; positivity
    have hS2 : (#S2 : ℝ) ≤ ε' * #B := by
      by_cases hd2 : (G₂.edgeDensity B C : ℝ) < d + ε'
      · have hS2eq : S2 = B.filter (fun v ↦ ((d + ε') + ε') * #C ≤ #(C.filter (G₂.Adj v))) := by
          ext v; simp [S2, hd2, add_assoc, two_mul]
        rw [hS2eq]
        exact (card_highDeg_lt_of_isUniform G₂ hε₀ hε₁ hBne hCne hu2 hd2).le
      · have hS20 : S2 = ∅ := by ext v; simp [S2, hd2]
        rw [hS20, Finset.card_empty, Nat.cast_zero]; positivity
    calc (#(B.filter (fun v ↦ badDegPairs C v)) : ℝ)
        ≤ (#(S1 ∪ S2) : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ #S1 + #S2 := by exact_mod_cast Finset.card_union_le S1 S2
      _ ≤ ε' * #B + ε' * #B := add_le_add hS1 hS2
      _ = 2 * ε' * #B := by ring
  have hswap : ∑ v ∈ B, #(badPartnerSet v) = ∑ C ∈ GF, #(B.filter (fun v ↦ badDegPairs C v)) := by
    simp only [badPartnerSet, GF, Finset.card_filter]
    have h_split : ∀ v : V,
        (∑ C ∈ Good, if C ≠ B ∧ G₁.IsUniform ε' B C ∧ G₂.IsUniform ε' B C ∧
          badDegPairs C v then 1 else 0) =
        ∑ C ∈ GF, if badDegPairs C v then 1 else 0 := by
      intro v
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      split_ifs <;> first | rfl | (exfalso; tauto)
    simp_rw [h_split]
    exact Finset.sum_comm
  have hGF_le : (#GF : ℝ) ≤ #P.parts :=
    Nat.cast_le.2 ((Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_le_card hGP))
  have hsum_le : ∑ v ∈ B, (#(badPartnerSet v) : ℝ) ≤ 2 * ε' * #P.parts * #B := by
    rw [← Nat.cast_sum, hswap, Nat.cast_sum]
    calc ∑ C ∈ GF, (#(B.filter (fun v ↦ badDegPairs C v)) : ℝ)
        ≤ ∑ _C ∈ GF, (2 * ε' * #B) := Finset.sum_le_sum hC_bound
      _ = (#GF : ℝ) * (2 * ε' * #B) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (#P.parts : ℝ) * (2 * ε' * #B) := by gcongr
      _ = 2 * ε' * #P.parts * #B := by ring
  have hBadV_mul : (#BadV : ℝ) * (Real.sqrt (2 * ε') * #P.parts) ≤ 2 * ε' * #P.parts * #B := by
    calc (#BadV : ℝ) * (Real.sqrt (2 * ε') * #P.parts)
        = ∑ _v ∈ BadV, Real.sqrt (2 * ε') * #P.parts := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ BadV, (#(badPartnerSet v) : ℝ) :=
          Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.1 hv).2.le
      _ ≤ ∑ v ∈ B, (#(badPartnerSet v) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ ≤ 2 * ε' * #P.parts * #B := hsum_le
  have hk_pos : (0 : ℝ) < #P.parts := Nat.cast_pos.2 (Finset.card_pos.2 ⟨B, hBP⟩)
  have hsqrt_pos : 0 < Real.sqrt (2 * ε') := Real.sqrt_pos.2 (by positivity)
  have hBadV_le_real : (#BadV : ℝ) ≤ Real.sqrt (2 * ε') * #B := by
    have hmul : (#BadV : ℝ) * (Real.sqrt (2 * ε') * #P.parts) ≤
        (Real.sqrt (2 * ε') * #B) * (Real.sqrt (2 * ε') * #P.parts) := by
      calc (#BadV : ℝ) * (Real.sqrt (2 * ε') * #P.parts)
          ≤ 2 * ε' * #P.parts * #B := hBadV_mul
        _ = (Real.sqrt (2 * ε') * Real.sqrt (2 * ε')) * #P.parts * #B := by
            rw [Real.mul_self_sqrt (by positivity)]
        _ = (Real.sqrt (2 * ε') * #B) * (Real.sqrt (2 * ε') * #P.parts) := by ring
    exact le_of_mul_le_mul_right hmul (mul_pos hsqrt_pos hk_pos)
  have hB_le : (#B : ℝ) ≤ (Fintype.card V : ℝ) / #P.parts + 1 := by
    have hnat : #B ≤ Fintype.card V / #P.parts + 1 := by
      simpa [Finset.card_univ] using hPeq.card_part_le_average_add_one hBP
    have hcast : (#B : ℝ) ≤ ((Fintype.card V / #P.parts : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    exact hcast.trans (add_le_add (Nat.cast_div_le (α := ℝ)) le_rfl)
  exact Nat.le_floor (hBadV_le_real.trans (mul_le_mul_of_nonneg_left hB_le (by positivity)))

private lemma degree_loss_bound_of_good (G G₁ G₂ H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel H.Adj]
    (hcov : G₁ ⊔ G₂ = G) (hdisj : Disjoint G₁ G₂) (hH_le : H ≤ G)
    {P : Finpartition (univ : Finset V)} {Good : Finset (Finset V)} (hGP : Good ⊆ P.parts)
    (V_part : Finset V → Finset V) (V₀ : Finset V) {q' : ℕ} {ε ε' ε₀ d : ℝ}
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ ε) (hd : 0 < d) (hε'_pos : 0 < ε')
    (hε'_half : ε' ≤ 1 / 2) (hε'_le : 4 * ε' ≤ ε₀ / 64)
    (hsqrt_le : Real.sqrt (2 * ε') ≤ ε₀ / 64) (hq'_pos : 1 ≤ q')
    (hV_sub_P : ∀ B ∈ Good, V_part B ⊆ B) (hV_card : ∀ B ∈ Good, #(V_part B) = q')
    (hV_half : ∀ B ∈ Good, (#B : ℝ) ≤ 2 * #(V_part B))
    (hV₀_cov : univ \ V₀ = Good.biUnion V_part)
    (hV₀_le : (#V₀ : ℝ) ≤ (ε₀ / 16) * Fintype.card V)
    (hq'_le : (q' : ℝ) ≤ (ε₀ / 64) * Fintype.card V)
    (hq'_k_le : (q' : ℝ) * #P.parts ≤ Fintype.card V)
    (hGood_nu : ∀ B ∈ Good,
      (#(Good.filter (fun C ↦ C ≠ B ∧ (¬G₁.IsUniform ε' B C ∨ ¬G₂.IsUniform ε' B C))) : ℝ) ≤
        (ε₀ / 8) * #P.parts)
    (hGood_badV : ∀ B ∈ Good, ∀ v ∈ V_part B,
      (#(Good.filter (fun C ↦ C ≠ B ∧ G₁.IsUniform ε' B C ∧ G₂.IsUniform ε' B C ∧
        (((G₁.edgeDensity B C : ℝ) < d + ε' ∧ (d + 2 * ε') * #C ≤ #(C.filter (G₁.Adj v))) ∨
         ((G₂.edgeDensity B C : ℝ) < d + ε' ∧ (d + 2 * ε') * #C ≤ #(C.filter (G₂.Adj v)))))) : ℝ) ≤
        Real.sqrt (2 * ε') * #P.parts)
    (hH_miss : ∀ B ∈ Good, ∀ C ∈ Good, B ≠ C → G₁.IsUniform ε' B C → G₂.IsUniform ε' B C →
      ∀ u ∈ V_part B, ∀ w ∈ V_part C, G.Adj u w → ¬H.Adj u w →
        (G₁.Adj u w ∧ (G₁.edgeDensity (V_part B) (V_part C) : ℝ) < d) ∨
        (G₂.Adj u w ∧ (G₂.edgeDensity (V_part B) (V_part C) : ℝ) < d))
    (isTop : Bool) (hisTop : isTop = true → G = ⊤ ∧ d ≤ 1 / 2)
    {v : V} (hv₀ : v ∉ V₀) :
    (G.degree v : ℝ) - (if isTop then d + ε else 2 * d + ε) * Fintype.card V ≤ H.degree v := by
  classical
  obtain ⟨B, hBG, hvB⟩ := Finset.mem_biUnion.1
    (hV₀_cov ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hv₀⟩)
  let badDegPairs := fun (C : Finset V) ↦
    ((G₁.edgeDensity B C : ℝ) < d + ε' ∧ (d + 2 * ε') * #C ≤ #(C.filter (G₁.Adj v))) ∨
    ((G₂.edgeDensity B C : ℝ) < d + ε' ∧ (d + 2 * ε') * #C ≤ #(C.filter (G₂.Adj v)))
  let BadNU := Good.filter (fun C ↦ C ≠ B ∧ (¬G₁.IsUniform ε' B C ∨ ¬G₂.IsUniform ε' B C))
  let BadVP := Good.filter
    (fun C ↦ C ≠ B ∧ G₁.IsUniform ε' B C ∧ G₂.IsUniform ε' B C ∧ badDegPairs C)
  let Clean := Good.filter
    (fun C ↦ C ≠ B ∧ G₁.IsUniform ε' B C ∧ G₂.IsUniform ε' B C ∧ ¬badDegPairs C)
  let CleanMiss := fun (C : Finset V) ↦ (V_part C).filter (fun w ↦ G.Adj v w ∧ ¬H.Adj v w)
  let Miss := univ.filter (fun w ↦ G.Adj v w ∧ ¬H.Adj v w)
  have hdeg_diff : (G.degree v : ℝ) - H.degree v ≤ #Miss := by
    have hsub : G.neighborFinset v ⊆ H.neighborFinset v ∪ Miss := fun w hw ↦ by
      rw [mem_neighborFinset] at hw
      by_cases hHvw : H.Adj v w
      · exact Finset.mem_union_left _ ((H.mem_neighborFinset v w).2 hHvw)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ w, hw, hHvw⟩)
    have hcard : G.degree v ≤ H.degree v + #Miss := by
      rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    linarith [show (G.degree v : ℝ) ≤ H.degree v + #Miss from by exact_mod_cast hcard]
  have hMiss_sub : Miss ⊆
      V₀ ∪ V_part B ∪ BadNU.biUnion V_part ∪ BadVP.biUnion V_part ∪ Clean.biUnion CleanMiss := by
    intro w hw
    obtain ⟨-, hGvw, hHvw⟩ := Finset.mem_filter.1 hw
    by_cases hw₀ : w ∈ V₀
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hw₀)))
    · obtain ⟨C, hCG, hwC⟩ := Finset.mem_biUnion.1
        (hV₀_cov ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ w, hw₀⟩)
      by_cases hCB : C = B
      · subst hCB
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ hwC)))
      · by_cases hnu : ¬G₁.IsUniform ε' B C ∨ ¬G₂.IsUniform ε' B C
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨C, Finset.mem_filter.2 ⟨hCG, hCB, hnu⟩, hwC⟩)))
        · push Not at hnu
          by_cases hbd : badDegPairs C
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
              ⟨C, Finset.mem_filter.2 ⟨hCG, hCB, hnu.1, hnu.2, hbd⟩, hwC⟩))
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.2
              ⟨C, Finset.mem_filter.2 ⟨hCG, hCB, hnu.1, hnu.2, hbd⟩,
                Finset.mem_filter.2 ⟨hwC, hGvw, hHvw⟩⟩)
  have hBadNU_card : (#(BadNU.biUnion V_part) : ℝ) ≤ (ε₀ / 8) * Fintype.card V := by
    have h1 : (#(BadNU.biUnion V_part) : ℝ) ≤ ∑ C ∈ BadNU, (#(V_part C) : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum : ∑ C ∈ BadNU, (#(V_part C) : ℝ) = (#BadNU : ℝ) * q' := by
      have hcongr : ∀ C ∈ BadNU, (#(V_part C) : ℝ) = q' :=
        fun C hC ↦ congrArg Nat.cast (hV_card C (Finset.mem_filter.1 hC).1)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hnu := hGood_nu B hBG
    calc (#(BadNU.biUnion V_part) : ℝ) ≤ (#BadNU : ℝ) * q' := h1.trans_eq hsum
      _ ≤ ((ε₀ / 8) * #P.parts) * q' := by gcongr
      _ = (ε₀ / 8) * ((q' : ℝ) * #P.parts) := by ring
      _ ≤ (ε₀ / 8) * Fintype.card V := by gcongr
  have hBadVP_card : (#(BadVP.biUnion V_part) : ℝ) ≤ (ε₀ / 64) * Fintype.card V := by
    have h1 : (#(BadVP.biUnion V_part) : ℝ) ≤ ∑ C ∈ BadVP, (#(V_part C) : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum : ∑ C ∈ BadVP, (#(V_part C) : ℝ) = (#BadVP : ℝ) * q' := by
      have hcongr : ∀ C ∈ BadVP, (#(V_part C) : ℝ) = q' :=
        fun C hC ↦ congrArg Nat.cast (hV_card C (Finset.mem_filter.1 hC).1)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hbv := hGood_badV B hBG v hvB
    calc (#(BadVP.biUnion V_part) : ℝ) ≤ (#BadVP : ℝ) * q' := h1.trans_eq hsum
      _ ≤ (Real.sqrt (2 * ε') * #P.parts) * q' := by gcongr
      _ ≤ ((ε₀ / 64) * #P.parts) * q' := by gcongr
      _ = (ε₀ / 64) * ((q' : ℝ) * #P.parts) := by ring
      _ ≤ (ε₀ / 64) * Fintype.card V := by gcongr
  have hClean_pt : ∀ C ∈ Clean,
      (#(CleanMiss C) : ℝ) ≤ (if isTop then d + 2 * ε' else 2 * d + 4 * ε') * #C := by
    intro C hC
    obtain ⟨hCG, hCB, hu1, hu2, hnbad⟩ := Finset.mem_filter.1 hC
    have hdiff_dens : ∀ (Gc : SimpleGraph V) [DecidableRel Gc.Adj],
        Gc.IsUniform ε' B C → (Gc.edgeDensity (V_part B) (V_part C) : ℝ) < d →
        (Gc.edgeDensity B C : ℝ) < d + ε' := fun Gc _ huc hdens ↦ by
      have hB_sz : (#B : ℝ) * ε' ≤ #(V_part B) := by nlinarith [hV_half B hBG]
      have hC_sz : (#C : ℝ) * ε' ≤ #(V_part C) := by nlinarith [hV_half C hCG]
      linarith [(abs_sub_lt_iff.1 (huc (hV_sub_P B hBG) (hV_sub_P C hCG) hB_sz hC_sz)).2]
    have h1_bd : (G₁.edgeDensity (V_part B) (V_part C) : ℝ) < d →
        (#(C.filter (G₁.Adj v)) : ℝ) ≤ (d + 2 * ε') * #C := fun hd1 ↦ by
      by_contra! hgt; exact hnbad (Or.inl ⟨hdiff_dens G₁ hu1 hd1, hgt.le⟩)
    have h2_bd : (G₂.edgeDensity (V_part B) (V_part C) : ℝ) < d →
        (#(C.filter (G₂.Adj v)) : ℝ) ≤ (d + 2 * ε') * #C := fun hd2 ↦ by
      by_contra! hgt; exact hnbad (Or.inr ⟨hdiff_dens G₂ hu2 hd2, hgt.le⟩)
    cases htop : isTop
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let T1 := if (G₁.edgeDensity (V_part B) (V_part C) : ℝ) < d then C.filter (G₁.Adj v) else ∅
      let T2 := if (G₂.edgeDensity (V_part B) (V_part C) : ℝ) < d then C.filter (G₂.Adj v) else ∅
      have hsub : CleanMiss C ⊆ T1 ∪ T2 := fun w hw ↦ by
        obtain ⟨hwC, hGvw, hHvw⟩ := Finset.mem_filter.1 hw
        rcases hH_miss B hBG C hCG hCB.symm hu1 hu2 v hvB w hwC hGvw hHvw with
          ⟨h1, hd1⟩ | ⟨h2, hd2⟩
        · exact Finset.mem_union_left _ (by
            simpa [T1, hd1] using Finset.mem_filter.2 ⟨hV_sub_P C hCG hwC, h1⟩)
        · exact Finset.mem_union_right _ (by
            simpa [T2, hd2] using Finset.mem_filter.2 ⟨hV_sub_P C hCG hwC, h2⟩)
      have hT1 : (#T1 : ℝ) ≤ (d + 2 * ε') * #C := by
        by_cases hd1 : (G₁.edgeDensity (V_part B) (V_part C) : ℝ) < d
        · simp only [T1, hd1, ↓reduceIte]; exact h1_bd hd1
        · simp only [T1, hd1, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
      have hT2 : (#T2 : ℝ) ≤ (d + 2 * ε') * #C := by
        by_cases hd2 : (G₂.edgeDensity (V_part B) (V_part C) : ℝ) < d
        · simp only [T2, hd2, ↓reduceIte]; exact h2_bd hd2
        · simp only [T2, hd2, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
      have hcm : (#(CleanMiss C) : ℝ) ≤ #T1 + #T2 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le T1 T2)
      linarith
    · simp only [↓reduceIte]
      obtain ⟨rfl, hd_half⟩ := hisTop htop
      have hsum_dens := twoColor_top_edgeDensity_sum G₁ G₂ hcov hdisj
        ((P.disjoint (hGP hBG) (hGP hCG) hCB.symm).mono (hV_sub_P B hBG) (hV_sub_P C hCG))
        (Finset.card_pos.1 (by rw [hV_card B hBG]; omega))
        (Finset.card_pos.1 (by rw [hV_card C hCG]; omega))
      by_cases hd1 : (G₁.edgeDensity (V_part B) (V_part C) : ℝ) < d
      · have hsub : CleanMiss C ⊆ C.filter (G₁.Adj v) := fun w hw ↦ by
          obtain ⟨hwC, hGvw, hHvw⟩ := Finset.mem_filter.1 hw
          rcases hH_miss B hBG C hCG hCB.symm hu1 hu2 v hvB w hwC hGvw hHvw with
            ⟨h1, -⟩ | ⟨-, hd2⟩
          · exact Finset.mem_filter.2 ⟨hV_sub_P C hCG hwC, h1⟩
          · exact False.elim (by linarith)
        exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (h1_bd hd1)
      · by_cases hd2 : (G₂.edgeDensity (V_part B) (V_part C) : ℝ) < d
        · have hsub : CleanMiss C ⊆ C.filter (G₂.Adj v) := fun w hw ↦ by
            obtain ⟨hwC, hGvw, hHvw⟩ := Finset.mem_filter.1 hw
            rcases hH_miss B hBG C hCG hCB.symm hu1 hu2 v hvB w hwC hGvw hHvw with
              ⟨-, h1⟩ | ⟨h2, -⟩
            · exact False.elim (hd1 h1)
            · exact Finset.mem_filter.2 ⟨hV_sub_P C hCG hwC, h2⟩
          exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (h2_bd hd2)
        · have h0 : CleanMiss C = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun w hw ↦ by
            obtain ⟨hwC, hGvw, hHvw⟩ := Finset.mem_filter.1 hw
            rcases hH_miss B hBG C hCG hCB.symm hu1 hu2 v hvB w hwC hGvw hHvw with
              ⟨-, h1⟩ | ⟨-, h2⟩ <;> [exact hd1 h1; exact hd2 h2]
          rw [h0, Finset.card_empty, Nat.cast_zero]; positivity
  have hClean_sum : (#(Clean.biUnion CleanMiss) : ℝ) ≤
      (if isTop then d + 2 * ε' else 2 * d + 4 * ε') * Fintype.card V := by
    have hsum_parts : ∑ C ∈ Clean, (#C : ℝ) ≤ Fintype.card V := by
      have hnat : ∑ C ∈ Clean, #C ≤ ∑ C ∈ P.parts, #C :=
        Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans hGP)
      rw [P.sum_card_parts, Finset.card_univ] at hnat
      exact_mod_cast hnat
    calc (#(Clean.biUnion CleanMiss) : ℝ)
        ≤ ∑ C ∈ Clean, (#(CleanMiss C) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ C ∈ Clean, (if isTop then d + 2 * ε' else 2 * d + 4 * ε') * #C :=
          Finset.sum_le_sum hClean_pt
      _ = (if isTop then d + 2 * ε' else 2 * d + 4 * ε') * ∑ C ∈ Clean, (#C : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (if isTop then d + 2 * ε' else 2 * d + 4 * ε') * Fintype.card V := by gcongr
  have hMiss_card : (#Miss : ℝ) ≤
      #V₀ + #(V_part B) + #(BadNU.biUnion V_part) + #(BadVP.biUnion V_part) +
        #(Clean.biUnion CleanMiss) := by
    exact_mod_cast (Finset.card_le_card hMiss_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            (Finset.card_union_le _ _) _)) _)) _))
  have hVB_card : (#(V_part B) : ℝ) ≤ (ε₀ / 64) * Fintype.card V := by
    rw [hV_card B hBG]; exact hq'_le
  have hcoeff : (if isTop then d + 2 * ε' else 2 * d + 4 * ε') +
      (ε₀ / 16 + ε₀ / 64 + ε₀ / 8 + ε₀ / 64) ≤ if isTop then d + ε else 2 * d + ε := by
    cases isTop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hMiss_tot : (#Miss : ℝ) ≤ (if isTop then d + ε else 2 * d + ε) * Fintype.card V := by
    calc (#Miss : ℝ)
        ≤ (ε₀ / 16 + ε₀ / 64 + ε₀ / 8 + ε₀ / 64 +
            (if isTop then d + 2 * ε' else 2 * d + 4 * ε')) * Fintype.card V := by linarith
      _ ≤ (if isTop then d + ε else 2 * d + ε) * Fintype.card V := by gcongr; linarith
  linarith

private lemma twoColor_badW_parts_le {P P₁ : Finpartition (univ : Finset V)}
    (hPP₁ : P ≤ P₁) (hPeq : P.IsEquipartition) (W : Finpartition (univ : Finset V))
    {t₀ ℓ : ℕ} (ht₀_pos : 0 < t₀) (hW : #W.parts ≤ ℓ)
    (hP₁err : #{x | ¬P₁.part x ⊆ W.part x} ≤ #W.parts * (#(univ : Finset V) / t₀))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (ht₀_ℓ : 64 * ℓ * ⌈1 / ε₀⌉₊ ≤ t₀)
    (hnk_ge : 2048 ≤ Fintype.card V / #P.parts) :
    let BadW := P.parts.filter (fun B ↦ ∀ A ∈ W.parts, ¬B ⊆ A)
    (#(BadW.biUnion id) : ℝ) ≤ (ε₀ / 64) * Fintype.card V ∧
      (#BadW : ℝ) ≤ (ε₀ / 32) * #P.parts := by
  classical
  intro BadW
  have hk_pos : 0 < #P.parts := by
    by_contra h0
    have hk0 : #P.parts = 0 := by omega
    rw [hk0, Nat.div_zero] at hnk_ge; omega
  have hBadW_sub : BadW.biUnion id ⊆ univ.filter (fun x ↦ ¬P₁.part x ⊆ W.part x) := by
    intro x hx
    obtain ⟨B, hBW, hxB⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨hBP, hnoW⟩ := Finset.mem_filter.1 hBW
    refine Finset.mem_filter.2 ⟨Finset.mem_univ x, fun hsub ↦ ?_⟩
    exact hnoW (W.part x) (W.part_mem.2 (Finset.mem_univ x))
      (P.part_eq_of_mem hBP hxB ▸ (Finpartition.part_mono hPP₁ x).trans hsub)
  have hBadW_verts : (#(BadW.biUnion id) : ℝ) ≤ (ε₀ / 64) * Fintype.card V := by
    have hle1 : (#(BadW.biUnion id) : ℝ) ≤ (#W.parts : ℝ) * ((Fintype.card V / t₀ : ℕ) : ℝ) := by
      exact_mod_cast
        (by simpa [Finset.card_univ] using (Finset.card_le_card hBadW_sub).trans hP₁err)
    have hle2 : (#(BadW.biUnion id) : ℝ) ≤ (ℓ : ℝ) * (Fintype.card V / t₀) :=
      hle1.trans (mul_le_mul (Nat.cast_le.2 hW) (Nat.cast_div_le (α := ℝ))
        (by positivity) (by positivity))
    have h1 : (64 * ℓ : ℝ) * (1 / ε₀) ≤ t₀ := by
      have h1' : (64 * ℓ : ℝ) * ⌈1 / ε₀⌉₊ ≤ t₀ := by exact_mod_cast ht₀_ℓ
      exact (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)).trans h1'
    have ht₀_posR : (0 : ℝ) < t₀ := Nat.cast_pos.2 ht₀_pos
    have hℓ_t₀ : (ℓ : ℝ) / t₀ ≤ ε₀ / 64 := by
      rw [div_le_div_iff₀ ht₀_posR (by norm_num)]
      have hmul : 64 * (ℓ : ℝ) = ε₀ * ((64 * ℓ : ℝ) * (1 / ε₀)) := by field_simp
      linarith [mul_le_mul_of_nonneg_left h1 hε₀.le]
    calc (#(BadW.biUnion id) : ℝ) ≤ (ℓ : ℝ) * (Fintype.card V / t₀) := hle2
      _ = ((ℓ : ℝ) / t₀) * Fintype.card V := by ring
      _ ≤ (ε₀ / 64) * Fintype.card V := by gcongr
  have hsum : ∑ B ∈ BadW, #B = #(BadW.biUnion id) :=
    (Finset.card_biUnion (P.disjoint.subset (Finset.filter_subset _ _))).symm
  have hlow : #BadW * (Fintype.card V / #P.parts) ≤ #(BadW.biUnion id) := by
    rw [← hsum]
    calc #BadW * (Fintype.card V / #P.parts)
        = ∑ _B ∈ BadW, (Fintype.card V / #P.parts) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ B ∈ BadW, #B := Finset.sum_le_sum fun B hB ↦ by
          simpa [Finset.card_univ] using hPeq.average_le_card_part (Finset.mem_filter.1 hB).1
  have hdiv_ge : (Fintype.card V : ℝ) / (2 * #P.parts) ≤ (Fintype.card V / #P.parts : ℕ) := by
    have hkR : (0 : ℝ) < #P.parts := Nat.cast_pos.2 hk_pos
    have hnat : Fintype.card V < (Fintype.card V / #P.parts + 1) * #P.parts := by
      have hlt := Nat.lt_div_mul_add hk_pos (a := Fintype.card V)
      linarith [show (Fintype.card V / #P.parts + 1) * #P.parts =
        Fintype.card V / #P.parts * #P.parts + #P.parts from by ring]
    have hR : (Fintype.card V : ℝ) / #P.parts < (Fintype.card V / #P.parts : ℕ) + 1 :=
      (div_lt_iff₀ hkR).2 (by exact_mod_cast hnat)
    have hge : (2048 : ℝ) ≤ (Fintype.card V / #P.parts : ℕ) := by exact_mod_cast hnk_ge
    have hhalf : (Fintype.card V : ℝ) / (2 * #P.parts) = (Fintype.card V : ℝ) / #P.parts / 2 := by
      ring
    linarith
  have hVpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (by
    have : 2048 * #P.parts ≤ Fintype.card V :=
      (Nat.mul_le_mul_right _ hnk_ge).trans (Nat.div_mul_le_self _ _)
    omega)
  have hcomb : (#BadW : ℝ) * ((Fintype.card V : ℝ) / (2 * #P.parts)) ≤ (ε₀ / 64) * Fintype.card V :=
    (mul_le_mul_of_nonneg_left hdiv_ge (Nat.cast_nonneg _)).trans
      ((by exact_mod_cast hlow : (#BadW : ℝ) * (Fintype.card V / #P.parts : ℕ) ≤
        #(BadW.biUnion id)).trans hBadW_verts)
  have hkR : (0 : ℝ) < #P.parts := Nat.cast_pos.2 hk_pos
  have hmul : (#BadW : ℝ) * Fintype.card V ≤ ((ε₀ / 32) * #P.parts) * Fintype.card V := by
    have h1 := mul_le_mul_of_nonneg_right hcomb (by positivity : (0 : ℝ) ≤ 2 * #P.parts)
    calc (#BadW : ℝ) * Fintype.card V
        = (#BadW : ℝ) * ((Fintype.card V : ℝ) / (2 * #P.parts)) * (2 * #P.parts) := by field_simp
      _ ≤ (ε₀ / 64) * Fintype.card V * (2 * #P.parts) := h1
      _ = ((ε₀ / 32) * #P.parts) * Fintype.card V := by ring
  exact ⟨hBadW_verts, le_of_mul_le_mul_right hmul hVpos⟩

private lemma twoColor_badNU_parts_le (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {P : Finpartition (univ : Finset V)}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hk_pos : 0 < #P.parts)
    (hPG₁ : P.IsUniform G₁ (ε₀ ^ 2 / 16384)) (hPG₂ : P.IsUniform G₂ (ε₀ ^ 2 / 16384)) :
    let ε' := ε₀ ^ 2 / 16384
    let BadNU := P.parts.filter (fun B ↦ (ε₀ / 8) * #P.parts <
      (#(P.parts.filter (fun C ↦ C ≠ B ∧ (¬G₁.IsUniform ε' B C ∨ ¬G₂.IsUniform ε' B C))) : ℝ))
    (#BadNU : ℝ) ≤ (ε₀ / 1024) * #P.parts := by
  classical
  intro ε' BadNU
  let NU := P.parts.offDiag.filter
    (fun uv ↦ ¬G₁.IsUniform ε' uv.1 uv.2 ∨ ¬G₂.IsUniform ε' uv.1 uv.2)
  have hNU_sub : NU ⊆ P.nonUniforms G₁ ε' ∪ P.nonUniforms G₂ ε' := by
    rintro ⟨B, C⟩ hBC
    obtain ⟨hBC_off, hnu⟩ := Finset.mem_filter.1 hBC
    obtain ⟨hBP, hCP, hne⟩ := Finset.mem_offDiag.1 hBC_off
    rcases hnu with h1 | h2
    · exact Finset.mem_union_left _
        (by simp only [Finpartition.mk_mem_nonUniforms]; exact ⟨hBP, hCP, hne, h1⟩)
    · exact Finset.mem_union_right _
        (by simp only [Finpartition.mk_mem_nonUniforms]; exact ⟨hBP, hCP, hne, h2⟩)
  have hPG₁' : (#(P.nonUniforms G₁ ε') : ℝ) ≤ (#P.parts * (#P.parts - 1) : ℕ) * ε' := by
    unfold Finpartition.IsUniform at hPG₁; exact hPG₁
  have hPG₂' : (#(P.nonUniforms G₂ ε') : ℝ) ≤ (#P.parts * (#P.parts - 1) : ℕ) * ε' := by
    unfold Finpartition.IsUniform at hPG₂; exact hPG₂
  have hNU_card : (#NU : ℝ) ≤ 2 * ε' * (#P.parts : ℝ) ^ 2 := by
    have h1 : (#NU : ℝ) ≤ #(P.nonUniforms G₁ ε') + #(P.nonUniforms G₂ ε') := by
      exact_mod_cast (Finset.card_le_card hNU_sub).trans (Finset.card_union_le _ _)
    have hkk : ((#P.parts * (#P.parts - 1) : ℕ) : ℝ) ≤ (#P.parts : ℝ) ^ 2 := by
      exact_mod_cast (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    have hε'0 : 0 ≤ ε' := by dsimp [ε']; positivity
    nlinarith
  let edgeOf : Finset V → Finset V ↪ Finset V × Finset V :=
    fun B ↦ ⟨fun C ↦ (B, C), fun _ _ h ↦ (Prod.ext_iff.1 h).2⟩
  have hbi_sub : BadNU.biUnion (fun B ↦ (P.parts.filter
      (fun C ↦ C ≠ B ∧ (¬G₁.IsUniform ε' B C ∨ ¬G₂.IsUniform ε' B C))).map (edgeOf B)) ⊆ NU := by
    rintro ⟨B, C⟩ hBC
    obtain ⟨B', hB', hC⟩ := Finset.mem_biUnion.1 hBC
    obtain ⟨C', hC', heq⟩ := Finset.mem_map.1 hC
    obtain ⟨hB'', hC''⟩ := Prod.ext_iff.1 heq
    subst hB'' hC''
    obtain ⟨hC'P, hCB, hnu⟩ := Finset.mem_filter.1 hC'
    exact Finset.mem_filter.2
      ⟨Finset.mem_offDiag.2 ⟨(Finset.mem_filter.1 hB').1, hC'P, hCB.symm⟩, hnu⟩
  have hdisj_bi : (BadNU : Set (Finset V)).PairwiseDisjoint (fun B ↦ (P.parts.filter
      (fun C ↦ C ≠ B ∧ (¬G₁.IsUniform ε' B C ∨ ¬G₂.IsUniform ε' B C))).map (edgeOf B)) := by
    intro B₁ _ B₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    obtain ⟨C₁, -, he1⟩ := Finset.mem_map.1 h1
    obtain ⟨C₂, -, he2⟩ := Finset.mem_map.1 h2
    exact hne (Prod.ext_iff.1 (he1.trans he2.symm)).1
  have hsum_deg : ∑ B ∈ BadNU, (#(P.parts.filter
      (fun C ↦ C ≠ B ∧ (¬G₁.IsUniform ε' B C ∨ ¬G₂.IsUniform ε' B C))) : ℝ) ≤ #NU := by
    have hnat : ∑ B ∈ BadNU, #(P.parts.filter
        (fun C ↦ C ≠ B ∧ (¬G₁.IsUniform ε' B C ∨ ¬G₂.IsUniform ε' B C))) ≤ #NU := by
      calc ∑ B ∈ BadNU, #(P.parts.filter
            (fun C ↦ C ≠ B ∧ (¬G₁.IsUniform ε' B C ∨ ¬G₂.IsUniform ε' B C)))
          = ∑ B ∈ BadNU, #((P.parts.filter
              (fun C ↦ C ≠ B ∧ (¬G₁.IsUniform ε' B C ∨ ¬G₂.IsUniform ε' B C))).map
              (edgeOf B)) := Finset.sum_congr rfl fun B _ ↦ (Finset.card_map _).symm
        _ = #(BadNU.biUnion _) := (Finset.card_biUnion hdisj_bi).symm
        _ ≤ #NU := Finset.card_le_card hbi_sub
    exact_mod_cast hnat
  have hlow : (#BadNU : ℝ) * ((ε₀ / 8) * #P.parts) ≤ #NU := by
    calc (#BadNU : ℝ) * ((ε₀ / 8) * #P.parts)
        = ∑ _B ∈ BadNU, (ε₀ / 8) * #P.parts := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ B ∈ BadNU, (#(P.parts.filter
            (fun C ↦ C ≠ B ∧ (¬G₁.IsUniform ε' B C ∨ ¬G₂.IsUniform ε' B C))) : ℝ) :=
          Finset.sum_le_sum fun B hB ↦ (Finset.mem_filter.1 hB).2.le
      _ ≤ #NU := hsum_deg
  have hkR : (0 : ℝ) < #P.parts := Nat.cast_pos.2 hk_pos
  have hbound : (#BadNU : ℝ) * ((ε₀ / 8) * #P.parts) ≤
      ((ε₀ / 1024) * #P.parts) * ((ε₀ / 8) * #P.parts) := by
    calc (#BadNU : ℝ) * ((ε₀ / 8) * #P.parts) ≤ #NU := hlow
      _ ≤ 2 * ε' * (#P.parts : ℝ) ^ 2 := hNU_card
      _ = ((ε₀ / 1024) * #P.parts) * ((ε₀ / 8) * #P.parts) := by dsimp [ε']; ring
  exact le_of_mul_le_mul_right hbound (mul_pos (by positivity) hkR)

private lemma twoColor_V0_card_le {P : Finpartition (univ : Finset V)} (hPeq : P.IsEquipartition)
    {BadW BadNU Good : Finset (Finset V)} (hGP : Good ⊆ P.parts)
    (hdisj_W : Disjoint Good (BadW ∪ BadNU)) (hunif_P : Good ∪ (BadW ∪ BadNU) = P.parts)
    (hBadW_sub : BadW ⊆ P.parts) (hBadNU_sub : BadNU ⊆ P.parts)
    (V_part : Finset V → Finset V) (q' trim : ℕ) {ε₀ : ℝ}
    (hε₀_pos : 0 < ε₀) (hε₀_half : ε₀ ≤ 1 / 2)
    (hk_pos : 0 < #P.parts) (hk_V : (#P.parts : ℝ) ≤ (ε₀ / 2048) * Fintype.card V)
    (hBadW_verts : (#(BadW.biUnion id) : ℝ) ≤ (ε₀ / 64) * Fintype.card V)
    (hBadNU_parts : (#BadNU : ℝ) ≤ (ε₀ / 1024) * #P.parts)
    (htrim_bd : (trim : ℝ) ≤ (ε₀ / 64) * ((Fintype.card V : ℝ) / #P.parts + 1))
    (hq'_cast : (q' : ℝ) = (Fintype.card V / #P.parts : ℕ) - trim)
    (hV_sub_P : ∀ B ∈ Good, V_part B ⊆ B) (hV_card : ∀ B ∈ Good, #(V_part B) = q') :
    (#(univ \ Good.biUnion V_part) : ℝ) ≤ (ε₀ / 16) * Fintype.card V := by
  classical
  let k := #P.parts
  let V₀ := univ \ Good.biUnion V_part
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk_pos
  have hk_le_V : (k : ℝ) ≤ Fintype.card V := by
    have hk_V' : (k : ℝ) ≤ (ε₀ / 2048) * Fintype.card V := hk_V
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have hB_ub : ∀ B ∈ BadNU, (#B : ℝ) ≤ (Fintype.card V : ℝ) / k + 1 := fun B hB ↦ by
    have hnat : (#B : ℝ) ≤ (Fintype.card V / k : ℕ) + 1 := by
      exact_mod_cast (by
        simpa [Finset.card_univ] using hPeq.card_part_le_average_add_one (hBadNU_sub hB))
    exact hnat.trans (add_le_add (Nat.cast_div_le (α := ℝ)) le_rfl)
  have hBadNU_verts : (#(BadNU.biUnion id) : ℝ) ≤ (ε₀ / 512) * Fintype.card V := by
    calc (#(BadNU.biUnion id) : ℝ) ≤ ∑ B ∈ BadNU, (#B : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _B ∈ BadNU, ((Fintype.card V : ℝ) / k + 1) := Finset.sum_le_sum hB_ub
      _ = (#BadNU : ℝ) * ((Fintype.card V : ℝ) / k + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((ε₀ / 1024) * k) * ((Fintype.card V : ℝ) / k + 1) := by gcongr
      _ = (ε₀ / 1024) * (Fintype.card V + k) := by field_simp
      _ ≤ (ε₀ / 1024) * (Fintype.card V + Fintype.card V) := by gcongr
      _ = (ε₀ / 512) * Fintype.card V := by ring
  have hTrim_verts : ∑ B ∈ Good, ((#B - q' : ℕ) : ℝ) ≤
      (ε₀ / 2048 + ε₀ / 64 + ε₀ / 64) * Fintype.card V := by
    have hpt : ∀ B ∈ Good,
        ((#B - q' : ℕ) : ℝ) ≤ 1 + (ε₀ / 64) * ((Fintype.card V : ℝ) / k + 1) := by
      intro B hBG
      have hB_le : (#B : ℝ) ≤ (Fintype.card V / k : ℕ) + 1 := by
        exact_mod_cast (by
          simpa [Finset.card_univ] using hPeq.card_part_le_average_add_one (hGP hBG))
      rw [Nat.cast_sub (hV_card B hBG ▸ Finset.card_le_card (hV_sub_P B hBG))]
      linarith
    have hGood_k : (#Good : ℝ) ≤ k := by exact_mod_cast Finset.card_le_card hGP
    calc ∑ B ∈ Good, ((#B - q' : ℕ) : ℝ)
        ≤ ∑ _B ∈ Good, (1 + (ε₀ / 64) * ((Fintype.card V : ℝ) / k + 1)) := Finset.sum_le_sum hpt
      _ = (#Good : ℝ) * (1 + (ε₀ / 64) * ((Fintype.card V : ℝ) / k + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * (1 + (ε₀ / 64) * ((Fintype.card V : ℝ) / k + 1)) := by gcongr
      _ = k + (ε₀ / 64) * (Fintype.card V + k) := by field_simp
      _ ≤ (ε₀ / 2048 + ε₀ / 64 + ε₀ / 64) * Fintype.card V := by nlinarith
  have hdisj_G : (Good : Set (Finset V)).PairwiseDisjoint V_part := fun B₁ h1 B₂ h2 hne ↦
    (P.disjoint (hGP h1) (hGP h2) hne).mono (hV_sub_P B₁ h1) (hV_sub_P B₂ h2)
  have hGood_sum : #(Good.biUnion V_part) = ∑ B ∈ Good, q' := by
    rw [Finset.card_biUnion hdisj_G]
    exact Finset.sum_congr rfl fun B hB ↦ hV_card B hB
  have hV₀_eq : (#V₀ : ℝ) = Fintype.card V - ∑ B ∈ Good, (q' : ℝ) := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Good.biUnion V_part))
    rw [Finset.card_univ, hGood_sum] at hadd
    have haddR : (#V₀ : ℝ) + ∑ B ∈ Good, (q' : ℝ) = Fintype.card V := by exact_mod_cast hadd
    linarith
  have hP_sum : ∑ B ∈ Good, #B + ∑ B ∈ BadW ∪ BadNU, #B = Fintype.card V := by
    rw [← Finset.sum_union hdisj_W, hunif_P, P.sum_card_parts, Finset.card_univ]
  have hBad_verts : ∑ B ∈ BadW ∪ BadNU, (#B : ℝ) ≤ #(BadW.biUnion id) + #(BadNU.biUnion id) := by
    have h1 : ∑ B ∈ BadW ∪ BadNU, #B ≤ ∑ B ∈ BadW, #B + ∑ B ∈ BadNU, #B := by
      have := Finset.sum_union_inter (s₁ := BadW) (s₂ := BadNU) (f := Finset.card)
      omega
    have h2 : ∑ B ∈ BadW, #B = #(BadW.biUnion id) :=
      (Finset.card_biUnion (P.disjoint.subset hBadW_sub)).symm
    have h3 : ∑ B ∈ BadNU, #B = #(BadNU.biUnion id) :=
      (Finset.card_biUnion (P.disjoint.subset hBadNU_sub)).symm
    rw [h2, h3] at h1
    exact_mod_cast h1
  have hGood_diff : ∑ B ∈ Good, ((#B - q' : ℕ) : ℝ) =
      ∑ B ∈ Good, (#B : ℝ) - ∑ B ∈ Good, (q' : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun B hB ↦
      Nat.cast_sub (hV_card B hB ▸ Finset.card_le_card (hV_sub_P B hB))
  have hP_sumR : ∑ B ∈ Good, (#B : ℝ) + ∑ B ∈ BadW ∪ BadNU, (#B : ℝ) = Fintype.card V := by
    exact_mod_cast hP_sum
  linarith [show (0 : ℝ) ≤ ε₀ * Fintype.card V from by positivity]

private lemma exists_twoColor_uniform_refinement (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (W : Finpartition (univ : Finset V))
    {ε : ℝ} {m₀ ℓ : ℕ} (hε : 0 < ε) (hn : twoColorDegBound ε m₀ ℓ ≤ Fintype.card V) :
    let ε₀ : ℝ := min ε (1 / 2)
    let ε' : ℝ := twoColorDegEps ε
    let t₀ : ℕ := twoColorStartSize ε m₀ ℓ
    let K : ℕ := stepBound^[⌊16 / ε' ^ 5⌋₊ + 1] t₀
    ∃ (P₁ P : Finpartition (univ : Finset V)),
      P ≤ P₁ ∧ P.IsEquipartition ∧ #P₁.parts = t₀ ∧
      #{x | ¬P₁.part x ⊆ W.part x} ≤ #W.parts * (#(univ : Finset V) / t₀) ∧
      P.IsUniform G₁ ε' ∧ P.IsUniform G₂ ε' ∧
      t₀ ≤ #P.parts ∧ #P.parts ≤ K ∧ 0 < #P.parts ∧
      2048 * #P.parts * ⌈1 / ε₀⌉₊ ≤ Fintype.card V ∧
      2048 ≤ Fintype.card V / #P.parts := by
  intro ε₀ ε' t₀ K
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_half : ε₀ ≤ 1 / 2 := min_le_right _ _
  have hε'_pos : 0 < ε' := twoColorDegEps_pos hε
  have hε'eq : ε' = ε₀ ^ 2 / 16384 := twoColorDegEps_def ε
  have hε'_le_1 : ε' ≤ 1 := by nlinarith
  have ht₀_7 : 7 ≤ t₀ := seven_le_twoColorStartSize ε m₀ ℓ
  have ht₀_eps : 32 / ε' ^ 5 ≤ (t₀ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_trans (Nat.le_succ _) (le_max_right _ _))))
  have hK_ge_t₀ : t₀ ≤ K := Function.id_le_iterate_of_id_le le_stepBound _ _
  have hK_16 : K * 16 ^ K ≤ Fintype.card V :=
    le_trans (by rw [twoColorDegBound_def]; exact le_max_left _ _) hn
  have hK_224 : ⌈224 / ε' ^ 5⌉₊ * K ≤ Fintype.card V :=
    le_trans (by rw [twoColorDegBound_def]; exact (le_max_left _ _).trans (le_max_right _ _)) hn
  have hK_2048 : 2048 * K * ⌈1 / ε₀⌉₊ ≤ Fintype.card V :=
    le_trans (by rw [twoColorDegBound_def]; exact (le_max_right _ _).trans (le_max_right _ _)) hn
  have ht₀_le_n : t₀ ≤ #(univ : Finset V) := by
    rw [Finset.card_univ]
    exact hK_ge_t₀.trans ((Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)).trans hK_16)
  obtain ⟨P₁, hP₁eq, hP₁card, hP₁err⟩ :=
    W.exists_equipartition_card_eq_card_filter_not_part_subset_le (by omega : t₀ ≠ 0) ht₀_le_n
  have hVn : 7 * (K : ℝ) / Fintype.card V ≤ ε' ^ 5 / 32 := by
    have hposV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 (lt_of_lt_of_le (by omega) ht₀_le_n)
    have hmul : (224 * K : ℝ) / ε' ^ 5 ≤ Fintype.card V := by
      have h1 : (224 : ℝ) / ε' ^ 5 * K ≤ (⌈224 / ε' ^ 5⌉₊ : ℝ) * K :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
      have h2 : (⌈224 / ε' ^ 5⌉₊ : ℝ) * K ≤ Fintype.card V := by exact_mod_cast hK_224
      have h3 : (224 * K : ℝ) / ε' ^ 5 = 224 / ε' ^ 5 * K := by ring
      linarith
    have hmul' := (div_le_iff₀ (pow_pos hε'_pos 5)).1 hmul
    rw [div_le_div_iff₀ hposV (by norm_num)]
    linarith
  obtain ⟨P, hPP₁, hPeq, hPG₁, hPG₂, hPk_le⟩ :=
    exists_twoColor_isUniform_equipartition_le G₁ G₂ hP₁eq hε'_pos hε'_le_1
      (by omega : 7 ≤ #P₁.parts) (by rw [hP₁card]; exact ht₀_eps)
      (by rw [hP₁card]; exact hK_16) (by rw [hP₁card]; exact hVn)
  have hk_ge_t₀ : t₀ ≤ #P.parts := hP₁card ▸ Finpartition.card_mono hPP₁
  have hk_le_K : #P.parts ≤ K := by simpa [K, hP₁card] using hPk_le
  have hk_pos : 0 < #P.parts := lt_of_lt_of_le (by omega) hk_ge_t₀
  have hnk_2048 : 2048 * #P.parts * ⌈1 / ε₀⌉₊ ≤ Fintype.card V :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk_le_K)).trans hK_2048
  have hnk_ge : 2048 ≤ Fintype.card V / #P.parts := by
    rw [Nat.le_div_iff_mul_le hk_pos]
    calc 2048 * #P.parts ≤ 2048 * #P.parts * ⌈1 / ε₀⌉₊ :=
          Nat.le_mul_of_pos_right _ (Nat.ceil_pos.2 (div_pos one_pos hε₀_pos))
      _ ≤ Fintype.card V := hnk_2048
  exact ⟨P₁, P, hPP₁, hPeq, hP₁card, hP₁err, hPG₁, hPG₂, hk_ge_t₀, hk_le_K, hk_pos,
    hnk_2048, hnk_ge⟩

private lemma exists_good_equipartition_clusters (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (W : Finpartition (univ : Finset V))
    {ε d : ℝ} {m₀ ℓ : ℕ} (hε : 0 < ε) (hℓ : 1 ≤ ℓ)
    (hW : #W.parts ≤ ℓ) (hn : twoColorDegBound ε m₀ ℓ ≤ Fintype.card V) :
    ∃ (P : Finpartition (univ : Finset V)) (Good : Finset (Finset V))
      (V_part : Finset V → Finset V) (V₀ : Finset V) (q' : ℕ),
      P.IsEquipartition ∧ Good ⊆ P.parts ∧
      m₀ ≤ #Good ∧ #Good ≤ twoColorDegBound ε m₀ ℓ ∧
      (∀ B ∈ Good, ∃ A ∈ W.parts, B ⊆ A) ∧
      1 ≤ q' ∧ q' ≤ Nat.ceil (ε * Fintype.card V) ∧
      (q' : ℝ) ≤ (min ε (1 / 2) / 64) * Fintype.card V ∧
      (q' : ℝ) * #P.parts ≤ Fintype.card V ∧
      (∀ B ∈ Good, V_part B ⊆ B) ∧ (∀ B ∈ Good, #(V_part B) = q') ∧
      (∀ B ∈ Good, (#B : ℝ) ≤ 2 * #(V_part B)) ∧
      univ \ V₀ = Good.biUnion V_part ∧
      (#V₀ : ℝ) ≤ (min ε (1 / 2) / 16) * Fintype.card V ∧
      (#V₀ : ℝ) ≤ ε * Fintype.card V ∧
      (∀ B ∈ Good,
        (#(Good.filter (fun C ↦ C ≠ B ∧
          (¬G₁.IsUniform (twoColorDegEps ε) B C ∨ ¬G₂.IsUniform (twoColorDegEps ε) B C))) : ℝ) ≤
          (min ε (1 / 2) / 8) * #P.parts) ∧
      (∀ B ∈ Good, ∀ v ∈ V_part B,
        (#(Good.filter (fun C ↦ C ≠ B ∧
          G₁.IsUniform (twoColorDegEps ε) B C ∧ G₂.IsUniform (twoColorDegEps ε) B C ∧
          (((G₁.edgeDensity B C : ℝ) < d + twoColorDegEps ε ∧
              (d + 2 * twoColorDegEps ε) * #C ≤ #(C.filter (G₁.Adj v))) ∨
           ((G₂.edgeDensity B C : ℝ) < d + twoColorDegEps ε ∧
              (d + 2 * twoColorDegEps ε) * #C ≤ #(C.filter (G₂.Adj v)))))) : ℝ) ≤
          Real.sqrt (2 * twoColorDegEps ε) * #P.parts) := by
  classical
  let ε₀ : ℝ := min ε (1 / 2)
  let ε' : ℝ := twoColorDegEps ε
  let t₀ : ℕ := twoColorStartSize ε m₀ ℓ
  let K : ℕ := stepBound^[⌊16 / ε' ^ 5⌋₊ + 1] t₀
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_half : ε₀ ≤ 1 / 2 := min_le_right _ _
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hε'_pos : 0 < ε' := twoColorDegEps_pos hε
  have hε'eq : ε' = ε₀ ^ 2 / 16384 := twoColorDegEps_def ε
  have hε'_le_1 : ε' ≤ 1 := by nlinarith
  have hsqrt_le : Real.sqrt (2 * ε') ≤ ε₀ / 64 := by
    calc Real.sqrt (2 * ε') ≤ Real.sqrt ((ε₀ / 64) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = ε₀ / 64 := Real.sqrt_sq (by positivity)
  have ht₀_7 : 7 ≤ t₀ := seven_le_twoColorStartSize ε m₀ ℓ
  have ht₀_m₀ : 2 * m₀ ≤ t₀ := (le_max_left _ _).trans (le_max_left _ _)
  have ht₀_ℓ : 64 * ℓ * ⌈1 / ε₀⌉₊ ≤ t₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨P₁, P, hPP₁, hPeq, hP₁card, hP₁err, hPG₁, hPG₂, hk_ge_t₀, hk_le_K, hk_pos,
    hnk_2048, hnk_ge⟩ := exists_twoColor_uniform_refinement G₁ G₂ W hε hn
  obtain ⟨hBadW_verts, hBadW_parts⟩ :=
    twoColor_badW_parts_le hPP₁ hPeq W (by omega) hW hP₁err hε₀_pos ht₀_ℓ hnk_ge
  let BadW := P.parts.filter (fun B ↦ ∀ A ∈ W.parts, ¬B ⊆ A)
  let BadNU := P.parts.filter (fun B ↦ (ε₀ / 8) * #P.parts < (#(P.parts.filter
    (fun C ↦ C ≠ B ∧ (¬G₁.IsUniform ε' B C ∨ ¬G₂.IsUniform ε' B C))) : ℝ))
  have hBadNU_parts : (#BadNU : ℝ) ≤ (ε₀ / 1024) * #P.parts :=
    twoColor_badNU_parts_le G₁ G₂ hε₀_pos hk_pos (hε'eq ▸ hPG₁) (hε'eq ▸ hPG₂)
  let Good := P.parts \ (BadW ∪ BadNU)
  have hP_un : Good ∪ (BadW ∪ BadNU) = P.parts := by
    ext B
    by_cases hB : B ∈ P.parts <;> simp [Good, BadW, BadNU, hB]
  have hGood_card_real : (#P.parts : ℝ) / 2 ≤ #Good := by
    have hcard := (Finset.card_le_card hP_un.ge).trans (Finset.card_union_le _ _)
    have hcard' := Finset.card_union_le BadW BadNU
    have hcardR : (#P.parts : ℝ) ≤ #Good + #BadW + #BadNU := by
      exact_mod_cast (by omega : #P.parts ≤ #Good + #BadW + #BadNU)
    nlinarith
  have hm₀_Good : m₀ ≤ #Good := by
    have hm₀R : 2 * (m₀ : ℝ) ≤ t₀ := by exact_mod_cast ht₀_m₀
    have ht₀R : (t₀ : ℝ) ≤ #P.parts := Nat.cast_le.2 hk_ge_t₀
    exact_mod_cast (by linarith : (m₀ : ℝ) ≤ #Good)
  have hGood_le_bound : #Good ≤ twoColorDegBound ε m₀ ℓ := by
    have hK_le : K ≤ twoColorDegBound ε m₀ ℓ := by
      rw [twoColorDegBound_def]
      exact (Nat.le_mul_of_pos_right K (pow_pos (by norm_num) _)).trans (le_max_left _ _)
    exact (Finset.card_le_card Finset.sdiff_subset).trans (hk_le_K.trans hK_le)
  let badDeg := fun (B C : Finset V) (v : V) ↦
    ((G₁.edgeDensity B C : ℝ) < d + ε' ∧ (d + 2 * ε') * #C ≤ #(C.filter (G₁.Adj v))) ∨
    ((G₂.edgeDensity B C : ℝ) < d + ε' ∧ (d + 2 * ε') * #C ≤ #(C.filter (G₂.Adj v)))
  let badPartner := fun (B : Finset V) (v : V) ↦
    Good.filter (fun C ↦ C ≠ B ∧ G₁.IsUniform ε' B C ∧ G₂.IsUniform ε' B C ∧ badDeg B C v)
  let BadV := fun (B : Finset V) ↦
    B.filter (fun v ↦ Real.sqrt (2 * ε') * #P.parts < (#(badPartner B v) : ℝ))
  let trim := ⌊Real.sqrt (2 * ε') * (Fintype.card V / #P.parts + 1)⌋₊
  let q' := Fintype.card V / #P.parts - trim
  have hk_div : (2048 : ℝ) ≤ (Fintype.card V / #P.parts : ℕ) := by exact_mod_cast hnk_ge
  have htrim_bd : (trim : ℝ) ≤ (ε₀ / 64) * ((Fintype.card V : ℝ) / #P.parts + 1) :=
    (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hsqrt_le (by positivity))
  have htrim_lt : (trim : ℝ) < (1 / 64 : ℝ) * (Fintype.card V / #P.parts : ℕ) := by
    have hmod : (Fintype.card V : ℝ) / #P.parts ≤ (Fintype.card V / #P.parts : ℕ) + 1 := by
      have hkR : (0 : ℝ) < #P.parts := Nat.cast_pos.2 hk_pos
      have hmul_eq : (Fintype.card V / #P.parts + 1) * #P.parts =
          Fintype.card V / #P.parts * #P.parts + #P.parts := by ring
      have hnat : Fintype.card V < (Fintype.card V / #P.parts + 1) * #P.parts := by
        linarith [Nat.lt_div_mul_add hk_pos (a := Fintype.card V), hmul_eq]
      exact ((div_lt_iff₀ hkR).2 (by exact_mod_cast hnat)).le
    have hle2 : (trim : ℝ) ≤ (ε₀ / 64) * ((Fintype.card V / #P.parts : ℕ) + 2) :=
      htrim_bd.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    nlinarith
  have htrim_lt_nat : trim < Fintype.card V / #P.parts :=
    (Nat.cast_lt (α := ℝ)).1 (by linarith [htrim_lt, hk_div])
  have htrim_le : trim ≤ Fintype.card V / #P.parts := htrim_lt_nat.le
  have hq'_pos : 1 ≤ q' := by omega
  have hq'_part : ∀ B ∈ Good, q' ≤ #(B \ BadV B) := fun B hBG ↦ by
    have hB_ge : Fintype.card V / #P.parts ≤ #B := by
      simpa [Finset.card_univ] using hPeq.average_le_card_part (Finset.sdiff_subset hBG)
    have hBadV_le : #(BadV B) ≤ trim :=
      card_badV_le_of_good G₁ G₂ hPeq Finset.sdiff_subset hε'_pos hε'_le_1 B hBG
    have hcard_eq : #(B \ BadV B) + #(BadV B) = #B :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  have hex_Vp : ∃ V_part : Finset V → Finset V,
      (∀ B ∈ Good, V_part B ⊆ B \ BadV B) ∧ (∀ B ∈ Good, #(V_part B) = q') := by
    refine ⟨fun B ↦ if hB : B ∈ Good then (Finset.exists_subset_card_eq (hq'_part B hB)).choose
      else ∅, ?_, ?_⟩
    · intro B hB; dsimp only; split_ifs
      exact (Finset.exists_subset_card_eq (hq'_part B hB)).choose_spec.1
    · intro B hB; dsimp only; split_ifs
      exact (Finset.exists_subset_card_eq (hq'_part B hB)).choose_spec.2
  obtain ⟨V_part, hV_sub_BV, hV_card⟩ := hex_Vp
  have hV_sub_P : ∀ B ∈ Good, V_part B ⊆ B :=
    fun B hB ↦ (hV_sub_BV B hB).trans Finset.sdiff_subset
  have hq'_cast : (q' : ℝ) = (Fintype.card V / #P.parts : ℕ) - trim := Nat.cast_sub htrim_le
  have hV_half : ∀ B ∈ Good, (#B : ℝ) ≤ 2 * #(V_part B) := fun B hBG ↦ by
    have hB_le : (#B : ℝ) ≤ (Fintype.card V / #P.parts : ℕ) + 1 := by
      exact_mod_cast (by
        simpa [Finset.card_univ] using hPeq.card_part_le_average_add_one (Finset.sdiff_subset hBG))
    rw [hV_card B hBG]; linarith
  let V₀ : Finset V := univ \ Good.biUnion V_part
  have hV₀_cov : univ \ V₀ = Good.biUnion V_part := by
    ext x; simp only [V₀, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  have hk_V : (#P.parts : ℝ) ≤ (ε₀ / 2048) * Fintype.card V := by
    have h2 : (2048 : ℝ) * #P.parts * (1 / ε₀) ≤ Fintype.card V :=
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)).trans
        (by exact_mod_cast hnk_2048)
    have h3 : (2048 : ℝ) * (#P.parts / ε₀) ≤ Fintype.card V := by
      have heq : (2048 : ℝ) * (#P.parts / ε₀) = 2048 * #P.parts * (1 / ε₀) := by ring
      linarith
    calc (#P.parts : ℝ) = (ε₀ / 2048) * (2048 * (#P.parts / ε₀)) := by field_simp
      _ ≤ (ε₀ / 2048) * Fintype.card V := by gcongr
  have hq'_le : (q' : ℝ) ≤ (ε₀ / 64) * Fintype.card V := by
    have hk_low : 64 / ε₀ ≤ #P.parts := by
      have h1 : 64 / ε₀ ≤ (64 * ℓ : ℝ) * ⌈1 / ε₀⌉₊ := by
        have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
        calc 64 / ε₀ = 64 * (1 / ε₀) := by ring
          _ ≤ (64 * ℓ : ℝ) * ⌈1 / ε₀⌉₊ :=
              mul_le_mul (by linarith) (Nat.le_ceil (1 / ε₀)) (by positivity) (by positivity)
      have h2 : (64 * ℓ : ℝ) * ⌈1 / ε₀⌉₊ ≤ t₀ := by exact_mod_cast ht₀_ℓ
      have h3 : (t₀ : ℝ) ≤ #P.parts := Nat.cast_le.2 hk_ge_t₀
      linarith
    have hkR : (0 : ℝ) < #P.parts := Nat.cast_pos.2 hk_pos
    have hVk : (Fintype.card V : ℝ) / #P.parts ≤ (ε₀ / 64) * Fintype.card V := by
      rw [div_le_iff₀ hkR]
      calc (Fintype.card V : ℝ) = (ε₀ / 64) * Fintype.card V * (64 / ε₀) := by field_simp
        _ ≤ (ε₀ / 64) * Fintype.card V * #P.parts := by gcongr
    exact ((Nat.cast_le.2 (Nat.sub_le _ _)).trans (Nat.cast_div_le (α := ℝ))).trans hVk
  have hq'_ceil : q' ≤ Nat.ceil (ε * Fintype.card V) := by
    exact_mod_cast (hq'_le.trans (mul_le_mul_of_nonneg_right (by linarith)
      (Nat.cast_nonneg _))).trans (Nat.le_ceil _)
  have hV₀_le : (#V₀ : ℝ) ≤ (ε₀ / 16) * Fintype.card V :=
    twoColor_V0_card_le hPeq Finset.sdiff_subset Finset.sdiff_disjoint hP_un
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) V_part q' trim
      hε₀_pos hε₀_half hk_pos hk_V hBadW_verts hBadNU_parts htrim_bd hq'_cast
      hV_sub_P hV_card
  refine ⟨P, Good, V_part, V₀, q', hPeq, Finset.sdiff_subset, hm₀_Good, hGood_le_bound,
    ?_, hq'_pos, hq'_ceil, hq'_le, ?_, hV_sub_P, hV_card, hV_half, hV₀_cov, hV₀_le,
    hV₀_le.trans (by have : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _; nlinarith), ?_, ?_⟩
  · intro B hBG
    have hnot : B ∉ BadW := fun hmem ↦ (Finset.mem_sdiff.1 hBG).2 (Finset.mem_union_left _ hmem)
    simp only [BadW, Finset.mem_filter, not_and, not_forall, not_not] at hnot
    obtain ⟨A, hA, hBA⟩ := hnot (Finset.sdiff_subset hBG)
    exact ⟨A, hA, hBA⟩
  · exact_mod_cast (Nat.mul_le_mul_right #P.parts (Nat.sub_le _ _)).trans
      (Nat.div_mul_le_self _ _)
  · intro B hBG
    have hnot : B ∉ BadNU := fun hmem ↦ (Finset.mem_sdiff.1 hBG).2 (Finset.mem_union_right _ hmem)
    simp only [BadNU, Finset.mem_filter, not_and, not_lt] at hnot
    have hsub := Finset.filter_subset_filter
      (fun C ↦ C ≠ B ∧ (¬G₁.IsUniform ε' B C ∨ ¬G₂.IsUniform ε' B C))
      (Finset.sdiff_subset : Good ⊆ P.parts)
    exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (hnot (Finset.sdiff_subset hBG))
  · intro B hBG v hvB
    have hnot : v ∉ BadV B := (Finset.mem_sdiff.1 (hV_sub_BV B hBG hvB)).2
    simp only [BadV, Finset.mem_filter, not_and, not_lt] at hnot
    exact hnot (hV_sub_P B hBG hvB)

private lemma twoColor_degreeForm_core (G G₁ G₂ : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcov : G₁ ⊔ G₂ = G) (hdisj : Disjoint G₁ G₂) (W : Finpartition (univ : Finset V))
    {ε d : ℝ} {m₀ ℓ : ℕ} (hε : 0 < ε) (hd : 0 < d) (hℓ : 1 ≤ ℓ)
    (hW : #W.parts ≤ ℓ) (hn : twoColorDegBound ε m₀ ℓ ≤ Fintype.card V)
    (isTop : Bool) (hisTop : isTop = true → G = ⊤ ∧ d ≤ 1 / 2) :
    ∃ (V₀ : Finset V) (P' : Finpartition (univ \ V₀)) (q : ℕ) (H : SimpleGraph V),
      ∀ [DecidableRel H.Adj],
        m₀ ≤ #P'.parts ∧ #P'.parts ≤ twoColorDegBound ε m₀ ℓ ∧
        (∀ B ∈ P'.parts, ∃ A ∈ W.parts, B ⊆ A) ∧
        (#V₀ : ℝ) ≤ ε * Fintype.card V ∧
        1 ≤ q ∧ q ≤ Nat.ceil (ε * Fintype.card V) ∧ (∀ B ∈ P'.parts, #B = q) ∧
        H ≤ G ∧ (∀ u v, H.Adj u v → u ∉ V₀ ∧ v ∉ V₀) ∧
        (∀ B ∈ P'.parts, ∀ u ∈ B, ∀ v ∈ B, ¬H.Adj u v) ∧
        (∀ B ∈ P'.parts, ∀ C ∈ P'.parts,
          (H ⊓ G₁).IsUniform ε B C ∧ (H ⊓ G₂).IsUniform ε B C ∧
          (((H ⊓ G₁).edgeDensity B C : ℝ) = 0 ∨
            d ≤ ((H ⊓ G₁).edgeDensity B C : ℝ)) ∧
          (((H ⊓ G₂).edgeDensity B C : ℝ) = 0 ∨
            d ≤ ((H ⊓ G₂).edgeDensity B C : ℝ))) ∧
        ∀ v, v ∉ V₀ →
          (G.degree v : ℝ) - (if isTop then d + ε else 2 * d + ε) * Fintype.card V ≤
            H.degree v := by
  classical
  obtain ⟨P, Good, V_part, V₀, q', hPeq, hGP, hm₀_G, hG_bound, hG_W, hq'_pos, hq'_ceil,
    hq'_le, hq'_k_le, hV_sub_P, hV_card, hV_half, hV₀_cov, hV₀_le, hV₀_eps, hGood_nu,
    hGood_badV⟩ :=
    exists_good_equipartition_clusters G₁ G₂ W hε hℓ hW hn (d := d)
  let ε₀ : ℝ := min ε (1 / 2)
  let ε' : ℝ := twoColorDegEps ε
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hε'_pos : 0 < ε' := twoColorDegEps_pos hε
  have hε'eq : ε' = ε₀ ^ 2 / 16384 := twoColorDegEps_def ε
  have hε₀_half : ε₀ ≤ 1 / 2 := min_le_right _ _
  have hε'_half : ε' ≤ 1 / 2 := by nlinarith
  have hε'_scale : 4 * ε' ≤ ε₀ / 64 := by nlinarith
  have hsqrt_le : Real.sqrt (2 * ε') ≤ ε₀ / 64 := by
    calc Real.sqrt (2 * ε') ≤ Real.sqrt ((ε₀ / 64) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = ε₀ / 64 := Real.sqrt_sq (by positivity)
  have hV_inj : (Good : Set (Finset V)).InjOn V_part := fun B₁ hB₁ B₂ hB₂ heq ↦ by
    by_contra hne
    have hd := (P.disjoint (hGP hB₁) (hGP hB₂) hne).mono (hV_sub_P B₁ hB₁) (hV_sub_P B₂ hB₂)
    rw [heq, Finset.disjoint_self_iff_empty] at hd
    have hcard := hV_card B₂ hB₂
    rw [hd, Finset.card_empty] at hcard; omega
  let P' : Finpartition (univ \ V₀) :=
    { parts := Good.image V_part
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        rintro X hX Y hY hne
        obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.1 hX
        obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.1 hY
        exact (P.disjoint (hGP hB₁) (hGP hB₂) (fun h ↦ hne (congrArg V_part h))).mono
          (hV_sub_P B₁ hB₁) (hV_sub_P B₂ hB₂)
      sup_parts := by
        ext x; rw [Finset.mem_sup, hV₀_cov, Finset.mem_biUnion]
        exact ⟨fun ⟨X, hX, hx⟩ ↦ let ⟨B, hB, hE⟩ := Finset.mem_image.1 hX; ⟨B, hB, hE ▸ hx⟩,
          fun ⟨B, hB, hx⟩ ↦ ⟨V_part B, Finset.mem_image_of_mem _ hB, hx⟩⟩
      bot_notMem := by
        rw [Finset.bot_eq_empty, Finset.mem_image]
        rintro ⟨B, hB, h0⟩
        have hc := hV_card B hB; rw [h0, Finset.card_empty] at hc; omega }
  have hP'_card : #P'.parts = #Good := Finset.card_image_of_injOn hV_inj
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ ∃ B ∈ Good, ∃ C ∈ Good, B ≠ C ∧ u ∈ V_part B ∧ v ∈ V_part C ∧
        G₁.IsUniform ε' B C ∧ G₂.IsUniform ε' B C ∧
        ((G₁.Adj u v ∧ d ≤ (G₁.edgeDensity (V_part B) (V_part C) : ℝ)) ∨
         (G₂.Adj u v ∧ d ≤ (G₂.edgeDensity (V_part B) (V_part C) : ℝ)))
      symm := ⟨by
        rintro u v ⟨B, hB, C, hC, hBC, hu, hv, hu1, hu2, hcase⟩
        refine ⟨C, hC, B, hB, hBC.symm, hv, hu, hu1.symm, hu2.symm, ?_⟩
        rw [G₁.edgeDensity_comm (V_part C) (V_part B), G₂.edgeDensity_comm (V_part C) (V_part B)]
        rcases hcase with ⟨h1, hd1⟩ | ⟨h2, hd2⟩
        · exact Or.inl ⟨h1.symm, hd1⟩
        · exact Or.inr ⟨h2.symm, hd2⟩⟩
      loopless := ⟨by
        rintro u ⟨B, hB, C, hC, hBC, huB, huC, -⟩
        exact Finset.disjoint_left.1 (P.disjoint (hGP hB) (hGP hC) hBC)
          (hV_sub_P B hB huB) (hV_sub_P C hC huC)⟩ }
  have hH_le : H ≤ G := by
    rintro u v ⟨B, -, C, -, -, -, -, -, -, hc⟩
    exact hcov ▸ hc.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hH_miss : ∀ B ∈ Good, ∀ C ∈ Good, B ≠ C → G₁.IsUniform ε' B C → G₂.IsUniform ε' B C →
      ∀ u ∈ V_part B, ∀ w ∈ V_part C, G.Adj u w → ¬H.Adj u w →
        (G₁.Adj u w ∧ (G₁.edgeDensity (V_part B) (V_part C) : ℝ) < d) ∨
        (G₂.Adj u w ∧ (G₂.edgeDensity (V_part B) (V_part C) : ℝ) < d) := by
    intro B hB C hC hBC hu1 hu2 u hu w hw hG hnot
    rcases (hcov ▸ hG) with h1 | h2
    · exact Or.inl ⟨h1, by_contra fun hge ↦ hnot
        ⟨B, hB, C, hC, hBC, hu, hw, hu1, hu2, Or.inl ⟨h1, not_lt.1 hge⟩⟩⟩
    · exact Or.inr ⟨h2, by_contra fun hge ↦ hnot
        ⟨B, hB, C, hC, hBC, hu, hw, hu1, hu2, Or.inr ⟨h2, not_lt.1 hge⟩⟩⟩
  refine ⟨V₀, P', q', H, ?_⟩
  intro _
  refine ⟨hP'_card ▸ hm₀_G, hP'_card ▸ hG_bound, ?_, hV₀_eps, hq'_pos, hq'_ceil, ?_, hH_le,
    ?_, ?_, ?_, ?_⟩
  · intro X hX; obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨A, hAW, hBA⟩ := hG_W B hB; exact ⟨A, hAW, (hV_sub_P B hB).trans hBA⟩
  · intro X hX; obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX; exact hV_card B hB
  · rintro u v ⟨B, hB, C, hC, -, hu, hv, -⟩
    have hV₀_eq : ∀ {x} {D}, D ∈ Good → x ∈ V_part D → x ∉ V₀ := fun hD hx ↦
      (Finset.mem_sdiff.1 (hV₀_cov ▸ Finset.mem_biUnion.2 ⟨_, hD, hx⟩)).2
    exact ⟨hV₀_eq hB hu, hV₀_eq hC hv⟩
  · intro X hX u hu v hv hadj
    obtain ⟨B, hB, C, hC, hBC, huB, hvC, -⟩ := hadj
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hX
    have hDB : D = B := by_contra fun hne ↦ Finset.disjoint_left.1
      (P.disjoint (hGP hD) (hGP hB) hne) (hV_sub_P D hD hu) (hV_sub_P B hB huB)
    have hDC : D = C := by_contra fun hne ↦ Finset.disjoint_left.1
      (P.disjoint (hGP hD) (hGP hC) hne) (hV_sub_P D hD hv) (hV_sub_P C hC hvC)
    exact hBC (hDB.symm.trans hDC)
  · intro X hX Y hY
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hY
    have hcolor : ∀ (Gc : SimpleGraph V) [DecidableRel Gc.Adj],
        (B ≠ C → G₁.IsUniform ε' B C → G₂.IsUniform ε' B C →
          d ≤ (Gc.edgeDensity (V_part B) (V_part C) : ℝ) → Gc.IsUniform ε' B C) →
        (∀ u v, Gc.Adj u v → (H.Adj u v ↔
          ∃ B₀ ∈ Good, ∃ C₀ ∈ Good, B₀ ≠ C₀ ∧ u ∈ V_part B₀ ∧ v ∈ V_part C₀ ∧
            G₁.IsUniform ε' B₀ C₀ ∧ G₂.IsUniform ε' B₀ C₀ ∧
            d ≤ (Gc.edgeDensity (V_part B₀) (V_part C₀) : ℝ))) →
        (H ⊓ Gc).IsUniform ε (V_part B) (V_part C) ∧
        (((H ⊓ Gc).edgeDensity (V_part B) (V_part C) : ℝ) = 0 ∨
          d ≤ ((H ⊓ Gc).edgeDensity (V_part B) (V_part C) : ℝ)) := by
      intro Gc _ huc_ok hH_eq
      have hiff : ∀ u ∈ V_part B, ∀ w ∈ V_part C, (H ⊓ Gc).Adj u w ↔ Gc.Adj u w ∧
          B ≠ C ∧ G₁.IsUniform ε' B C ∧ G₂.IsUniform ε' B C ∧
          d ≤ (Gc.edgeDensity (V_part B) (V_part C) : ℝ) := fun u hu w hw ↦ by
        constructor
        · rintro ⟨hHuw, hGcuw⟩
          obtain ⟨B₀, hB₀, C₀, hC₀, hBC₀, hu₀, hw₀, hu1, hu2, hd₀⟩ := (hH_eq u w hGcuw).1 hHuw
          have hBB₀ : B = B₀ := by_contra fun hne ↦ Finset.disjoint_left.1
            (P.disjoint (hGP hB) (hGP hB₀) hne) (hV_sub_P B hB hu) (hV_sub_P B₀ hB₀ hu₀)
          have hCC₀ : C = C₀ := by_contra fun hne ↦ Finset.disjoint_left.1
            (P.disjoint (hGP hC) (hGP hC₀) hne) (hV_sub_P C hC hw) (hV_sub_P C₀ hC₀ hw₀)
          subst hBB₀ hCC₀; exact ⟨hGcuw, hBC₀, hu1, hu2, hd₀⟩
        · rintro ⟨hGcuw, hBC, hu1, hu2, hdc⟩
          exact ⟨(hH_eq u w hGcuw).2 ⟨B, hB, C, hC, hBC, hu, hw, hu1, hu2, hdc⟩, hGcuw⟩
      by_cases hcond : B ≠ C ∧ G₁.IsUniform ε' B C ∧ G₂.IsUniform ε' B C ∧
          d ≤ (Gc.edgeDensity (V_part B) (V_part C) : ℝ)
      · have heq_inter : ∀ {A' C' : Finset V}, A' ⊆ V_part B → C' ⊆ V_part C →
            (H ⊓ Gc).interedges A' C' = Gc.interedges A' C' := fun hA' hC' ↦ by
          ext ⟨u, w⟩; simp only [mem_interedges_iff]
          exact ⟨fun ⟨hu, hw, hadj⟩ ↦ ⟨hu, hw, ((hiff u (hA' hu) w (hC' hw)).1 hadj).1⟩,
            fun ⟨hu, hw, hadj⟩ ↦ ⟨hu, hw, (hiff u (hA' hu) w (hC' hw)).2 ⟨hadj, hcond⟩⟩⟩
        have heq_dens : ∀ {A' C' : Finset V}, A' ⊆ V_part B → C' ⊆ V_part C →
            ((H ⊓ Gc).edgeDensity A' C' : ℝ) = Gc.edgeDensity A' C' := fun hA' hC' ↦ by
          simp [edgeDensity_def, heq_inter hA' hC']
        have hunif := isUniform_of_subset_large Gc (by linarith : 2 * ε' ≤ ε) hε'_half
          (hV_sub_P B hB) (hV_sub_P C hC) (hV_half B hB) (hV_half C hC)
          (huc_ok hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2)
        refine ⟨fun A' hA' C' hC' hs ht ↦ ?_, Or.inr ?_⟩
        · rw [heq_dens hA' hC', heq_dens Subset.rfl Subset.rfl]; exact hunif hA' hC' hs ht
        · rw [heq_dens Subset.rfl Subset.rfl]; exact hcond.2.2.2
      · obtain ⟨hu0, hd0⟩ := isUniform_empty_edges (H ⊓ Gc) hε
          fun u hu w hw hadj ↦ hcond ((hiff u hu w hw).1 hadj).2
        exact ⟨hu0, Or.inl (by simp [hd0])⟩
    have h1 := hcolor G₁ (fun _ hu1 _ _ ↦ hu1) fun u v h1 ↦ ⟨
      fun ⟨B₀, hB₀, C₀, hC₀, hBC₀, hu₀, hv₀, hu1, hu2, hc⟩ ↦ hc.elim
        (fun h ↦ ⟨B₀, hB₀, C₀, hC₀, hBC₀, hu₀, hv₀, hu1, hu2, h.2⟩)
        (fun h ↦ False.elim (hdisj.le_bot ⟨h1, h.1⟩)),
      fun ⟨B₀, hB₀, C₀, hC₀, hBC₀, hu₀, hv₀, hu1, hu2, hd1⟩ ↦
        ⟨B₀, hB₀, C₀, hC₀, hBC₀, hu₀, hv₀, hu1, hu2, Or.inl ⟨h1, hd1⟩⟩⟩
    have h2 := hcolor G₂ (fun _ _ hu2 _ ↦ hu2) fun u v h2 ↦ ⟨
      fun ⟨B₀, hB₀, C₀, hC₀, hBC₀, hu₀, hv₀, hu1, hu2, hc⟩ ↦ hc.elim
        (fun h ↦ False.elim (hdisj.le_bot ⟨h.1, h2⟩))
        (fun h ↦ ⟨B₀, hB₀, C₀, hC₀, hBC₀, hu₀, hv₀, hu1, hu2, h.2⟩),
      fun ⟨B₀, hB₀, C₀, hC₀, hBC₀, hu₀, hv₀, hu1, hu2, hd2⟩ ↦
        ⟨B₀, hB₀, C₀, hC₀, hBC₀, hu₀, hv₀, hu1, hu2, Or.inr ⟨h2, hd2⟩⟩⟩
    exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  · intro v hv₀
    exact degree_loss_bound_of_good G G₁ G₂ H hcov hdisj hH_le hGP V_part V₀ hε₀_pos hε₀_le hd
      hε'_pos hε'_half hε'_scale hsqrt_le hq'_pos hV_sub_P hV_card hV_half hV₀_cov hV₀_le hq'_le
      hq'_k_le hGood_nu hGood_badV hH_miss isTop hisTop hv₀

/-- **Two-color degree form of Szemerédi's regularity lemma.** Given an edge-disjoint
two-coloring `G = G₁ ⊔ G₂` of a finite graph on at least `twoColorDegBound ε m₀ ℓ` vertices and
a partition `W` into at most `ℓ` parts, there exist an exceptional set `V₀`, an equitable partition
`P'` of `univ \ V₀` into between `m₀` and `twoColorDegBound ε m₀ ℓ` clusters of equal size
`q ≤ ⌈ε * |V|⌉₊` refining `W`, and a spanning subgraph `H ≤ G` with no edges meeting `V₀` or
internal to any cluster, such that every pair of clusters is `ε`-uniform of density `0` or `≥ d` in
both `H ⊓ G₁` and `H ⊓ G₂`, and `deg_H(v) ≥ deg_G(v) - (2 * d + ε) * |V|` for `v ∉ V₀`. -/
theorem szemeredi_regularity_twoColor_degreeForm (G G₁ G₂ : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcov : G₁ ⊔ G₂ = G) (hdisj : Disjoint G₁ G₂) (W : Finpartition (univ : Finset V))
    {ε d : ℝ} {m₀ ℓ : ℕ} (hε : 0 < ε) (hd : 0 < d) (hℓ : 1 ≤ ℓ)
    (hW : #W.parts ≤ ℓ) (hn : twoColorDegBound ε m₀ ℓ ≤ Fintype.card V) :
    ∃ (V₀ : Finset V) (P' : Finpartition (univ \ V₀)) (q : ℕ) (H : SimpleGraph V),
      ∀ [DecidableRel H.Adj],
        m₀ ≤ #P'.parts ∧ #P'.parts ≤ twoColorDegBound ε m₀ ℓ ∧
        (∀ B ∈ P'.parts, ∃ A ∈ W.parts, B ⊆ A) ∧
        (#V₀ : ℝ) ≤ ε * Fintype.card V ∧
        1 ≤ q ∧ q ≤ Nat.ceil (ε * Fintype.card V) ∧ (∀ B ∈ P'.parts, #B = q) ∧
        H ≤ G ∧ (∀ u v, H.Adj u v → u ∉ V₀ ∧ v ∉ V₀) ∧
        (∀ B ∈ P'.parts, ∀ u ∈ B, ∀ v ∈ B, ¬H.Adj u v) ∧
        (∀ B ∈ P'.parts, ∀ C ∈ P'.parts,
          (H ⊓ G₁).IsUniform ε B C ∧ (H ⊓ G₂).IsUniform ε B C ∧
          (((H ⊓ G₁).edgeDensity B C : ℝ) = 0 ∨ d ≤ ((H ⊓ G₁).edgeDensity B C : ℝ)) ∧
          (((H ⊓ G₂).edgeDensity B C : ℝ) = 0 ∨ d ≤ ((H ⊓ G₂).edgeDensity B C : ℝ))) ∧
        ∀ v, v ∉ V₀ → (G.degree v : ℝ) - (2 * d + ε) * Fintype.card V ≤ H.degree v := by
  simpa using twoColor_degreeForm_core G G₁ G₂ hcov hdisj W hε hd hℓ hW hn false
    (fun h ↦ Bool.noConfusion h)

/-- **Complete-graph specialization of the two-color degree form.** When the host graph is the
complete graph `⊤` and `0 < d ≤ 1 / 2`, at most one color can drop below density `d` on any uniform
pair of clusters, sharpening the per-vertex degree-loss bound to `(d + ε) * |V|`. -/
theorem szemeredi_regularity_twoColor_degreeForm_top (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcov : G₁ ⊔ G₂ = ⊤) (hdisj : Disjoint G₁ G₂) (W : Finpartition (univ : Finset V))
    {ε d : ℝ} {m₀ ℓ : ℕ} (hε : 0 < ε) (hd : 0 < d) (hd_half : d ≤ 1 / 2)
    (hℓ : 1 ≤ ℓ) (hW : #W.parts ≤ ℓ)
    (hn : twoColorDegBound ε m₀ ℓ ≤ Fintype.card V) :
    ∃ (V₀ : Finset V) (P' : Finpartition (univ \ V₀)) (q : ℕ) (H : SimpleGraph V),
      ∀ [DecidableRel H.Adj],
        m₀ ≤ #P'.parts ∧ #P'.parts ≤ twoColorDegBound ε m₀ ℓ ∧
        (∀ B ∈ P'.parts, ∃ A ∈ W.parts, B ⊆ A) ∧
        (#V₀ : ℝ) ≤ ε * Fintype.card V ∧
        1 ≤ q ∧ q ≤ Nat.ceil (ε * Fintype.card V) ∧ (∀ B ∈ P'.parts, #B = q) ∧
        (∀ u v, H.Adj u v → u ∉ V₀ ∧ v ∉ V₀) ∧
        (∀ B ∈ P'.parts, ∀ u ∈ B, ∀ v ∈ B, ¬H.Adj u v) ∧
        (∀ B ∈ P'.parts, ∀ C ∈ P'.parts,
          (H ⊓ G₁).IsUniform ε B C ∧ (H ⊓ G₂).IsUniform ε B C ∧
          (((H ⊓ G₁).edgeDensity B C : ℝ) = 0 ∨ d ≤ ((H ⊓ G₁).edgeDensity B C : ℝ)) ∧
          (((H ⊓ G₂).edgeDensity B C : ℝ) = 0 ∨ d ≤ ((H ⊓ G₂).edgeDensity B C : ℝ))) ∧
        ∀ v, v ∉ V₀ →
          ((⊤ : SimpleGraph V).degree v : ℝ) - (d + ε) * Fintype.card V ≤ H.degree v := by
  obtain ⟨V₀, P', q, H, hH⟩ :=
    twoColor_degreeForm_core ⊤ G₁ G₂ hcov hdisj W hε hd hℓ hW hn true
      (fun _ ↦ ⟨rfl, hd_half⟩)
  refine ⟨V₀, P', q, H, ?_⟩
  intro _
  obtain ⟨hm, hM, hW', hV₀, hq1, hq2, hqB, _, hnoV₀, hnoin, hunif, hdeg⟩ := hH
  exact ⟨hm, hM, hW', hV₀, hq1, hq2, hqB, hnoV₀, hnoin, hunif, hdeg⟩

end DegreeFormMain

section Witnesses

/-- Concrete uniformity witness on `SimpleGraph (Fin 4)`: in the complete graph `K_4`, the disjoint
pair `{0, 1}` and `{2, 3}` is `(1 / 4)`-uniform of edge density `1`. -/
theorem card_highDeg_witness_fin4 :
    (⊤ : SimpleGraph (Fin 4)).IsUniform (1 / 4 : ℝ) {0, 1} {2, 3} ∧
      (⊤ : SimpleGraph (Fin 4)).edgeDensity {0, 1} {2, 3} = 1 := by
  have h2_left : (#({0, 1} : Finset (Fin 4)) : ℝ) = 2 := by
    norm_num [show #({0, 1} : Finset (Fin 4)) = 2 by decide]
  have h2_right : (#({2, 3} : Finset (Fin 4)) : ℝ) = 2 := by
    norm_num [show #({2, 3} : Finset (Fin 4)) = 2 by decide]
  have hinter0 : (⊤ : SimpleGraph (Fin 4)).interedges ({0, 1} : Finset (Fin 4))
      ({2, 3} : Finset (Fin 4)) = ({0, 1} : Finset (Fin 4)) ×ˢ ({2, 3} : Finset (Fin 4)) := by
    ext ⟨u, v⟩
    simp only [mem_interedges_iff, top_adj, mem_product]
    fin_cases u <;> fin_cases v <;> decide
  have hd_top : ((⊤ : SimpleGraph (Fin 4)).edgeDensity {0, 1} {2, 3} : ℝ) = 1 := by
    have hm := (⊤ : SimpleGraph (Fin 4)).card_mul_card_mul_edgeDensity_real
      ({0, 1} : Finset (Fin 4)) ({2, 3} : Finset (Fin 4))
    rw [hinter0, Finset.card_product] at hm
    push_cast at hm
    rw [h2_left, h2_right] at hm
    linarith
  refine ⟨fun A' hA' C' hC' hs ht ↦ ?_, by exact_mod_cast hd_top⟩
  have hAne : A'.Nonempty := by
    rw [← Finset.card_pos]; exact (Nat.cast_pos (α := ℝ)).1 (by linarith [hs, h2_left])
  have hCne : C'.Nonempty := by
    rw [← Finset.card_pos]; exact (Nat.cast_pos (α := ℝ)).1 (by linarith [ht, h2_right])
  have hinter : (⊤ : SimpleGraph (Fin 4)).interedges A' C' = A' ×ˢ C' := by
    ext ⟨u, v⟩
    simp only [mem_interedges_iff, top_adj, mem_product]
    refine ⟨fun ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, hv, ?_⟩⟩
    have hu' : u ∈ ({0, 1} : Finset (Fin 4)) := hA' hu
    have hv' : v ∈ ({2, 3} : Finset (Fin 4)) := hC' hv
    fin_cases hu' <;> fin_cases hv' <;> decide
  have hd1 : ((⊤ : SimpleGraph (Fin 4)).edgeDensity A' C' : ℝ) = 1 := by
    have hm := (⊤ : SimpleGraph (Fin 4)).card_mul_card_mul_edgeDensity_real A' C'
    rw [hinter, Finset.card_product] at hm
    push_cast at hm
    have hpos : (0 : ℝ) < (#A' : ℝ) * #C' := by
      have := hAne.card_pos; have := hCne.card_pos; positivity
    exact mul_left_cancel₀ hpos.ne' (hm.trans (mul_one _).symm)
  rw [hd1, hd_top, sub_self, abs_zero]
  norm_num

end Witnesses

end SimpleGraph

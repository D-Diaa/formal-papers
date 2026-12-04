/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Positivity
import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal

/-!
# Blakley–Roy Inequality and the Erdős–Simonovits $\{C_4, C_5\}$-Free Bound

Develops the Blakley–Roy three-walk inequality, Reiman's $C_4$-free degree-square bound, the
Erdős–Simonovits (1982) extremal edge bound for $\{C_4, C_5\}$-free finite simple graphs, and
finite separation examples for $C_4$- and $C_5$-freeness.

## Main results

* `SimpleGraph.blakley_roy_three_walk`: Blakley–Roy three-walk inequality
  `8 * |E(G)|^3 ≤ |V|^2 * ∑ u, ∑ v ∈ N(u), d(u) * d(v)`.
* `SimpleGraph.sum_degree_sq_le_of_free_cycleGraph_four`: Reiman's $C_4$-free
  degree-square bound `∑ v, d(v)^2 ≤ |V|^2 + 2 * |E(G)|`.
* `SimpleGraph.sum_degree_union_neighbors_le_of_free_cycleGraph_four_five`:
  edge-neighborhood degree sum estimate for $\{C_4, C_5\}$-free graphs.
* `SimpleGraph.two_mul_sum_degree_mul_degree_le_of_free_cycleGraph_four_five`:
  weighted degree-product bound for $\{C_4, C_5\}$-free graphs.
* `SimpleGraph.card_edgeFinset_le_of_free_cycleGraph_four_five`: Erdős–Simonovits
  upper bound `|E(G)| ≤ (1 / (2 * √2)) * |V|^(3/2) + 3 * |V|`.
* `SimpleGraph.eventually_card_edgeFinset_le_of_free_cycleGraph_four_five`: asymptotic
  form `|E(G)| ≤ (1 / (2 * √2) + ε) * n^(3/2)` for large `n`.
* Separation witnesses:
  `SimpleGraph.free_cycleGraph_five_completeBipartiteGraph_two_three`,
  `SimpleGraph.not_free_cycleGraph_four_completeBipartiteGraph_two_three`,
  `SimpleGraph.free_cycleGraph_four_cycleGraph_five`,
  `SimpleGraph.not_free_cycleGraph_five_cycleGraph_five`,
  `SimpleGraph.free_cycleGraph_four_pathGraph_four`,
  `SimpleGraph.free_cycleGraph_five_pathGraph_four`.

## References

* G. R. Blakley and P. Roy, *A Hölder type inequality for symmetric matrices with nonnegative
  entries*, Proc. Amer. Math. Soc. **16** (1965), 1244–1245.
* I. Reiman, *Über ein Problem von K. Zarankiewicz*, Acta Math. Acad. Sci. Hungar. **9** (1958),
  269–273.
* P. Erdős and M. Simonovits, *Compactness results in extremal graph theory*, Combinatorica
  **2** (1982), no. 3, 275–288.

## Tags

extremal graph theory, Turán number, cycle-free graph, Blakley-Roy inequality, Erdős-Simonovits
-/

public section

open Filter Finset

namespace SimpleGraph

/-! ### 1. Blakley–Roy Three-Walk Inequality -/

section BlakleyRoy

private lemma sum_adj_prod_eq {V R : Type*} [Fintype V] [AddCommMonoid R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → V → R) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), h p.1 p.2 =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, h u v := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_filter]; congr 1; ext v; simp [mem_neighborFinset]

private lemma sum_adj_prod_swap_eq {V R : Type*} [Fintype V] [AddCommMonoid R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : V → V → R) :
    ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), h p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), h p.2 p.1 :=
  Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun _ hp ↦ by simpa [adj_comm] using hp)
    (fun _ _ _ _ heq ↦ Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1)
    (fun q hq ↦ ⟨(q.2, q.1), by simpa [adj_comm] using hq, rfl⟩) (fun _ _ ↦ rfl)

/-- **Blakley–Roy 3-walk inequality**: for every finite simple graph `G` on vertex type `V`,
`8 * |E(G)|^3 ≤ |V|^2 * ∑ u, ∑ v ∈ N(u), d(u) * d(v)`. -/
theorem blakley_roy_three_walk {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    8 * (#G.edgeFinset : ℝ) ^ 3 ≤
      (Fintype.card V : ℝ) ^ 2 *
        ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u : ℝ) * (G.degree v : ℝ) := by
  rcases Nat.eq_zero_or_pos #G.edgeFinset with he0 | hepos
  · simp only [he0, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    positivity
  let E : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
  have hE_card : #E = 2 * #G.edgeFinset := G.two_mul_card_edgeFinset.symm
  have hE_pos : (0 : ℝ) < (#E : ℝ) := by exact_mod_cast (by omega : 0 < #E)
  let d₁ : V × V → ℝ := fun p ↦ (G.degree p.1 : ℝ)
  let d₂ : V × V → ℝ := fun p ↦ (G.degree p.2 : ℝ)
  let f : V × V → ℝ := fun p ↦ Real.sqrt (d₁ p * d₂ p)
  have hdeg_pos : ∀ p ∈ E, 0 < d₁ p ∧ 0 < d₂ p := fun p hp ↦ by
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    dsimp only [d₁, d₂]; rw [← G.card_neighborFinset_eq_degree]
    exact ⟨Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p.2, (G.mem_neighborFinset p.1 p.2).mpr hp⟩),
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p.1, (G.mem_neighborFinset p.2 p.1).mpr hp.symm⟩)⟩
  have hf_pos : ∀ p ∈ E, 0 < f p := fun p hp ↦
    Real.sqrt_pos.mpr (mul_pos (hdeg_pos p hp).1 (hdeg_pos p hp).2)
  -- Step 1: Cauchy–Schwarz on `√f` and `1 / √f` over directed edges `E`.
  have hcs1 : (#E : ℝ) ^ 2 ≤ (∑ p ∈ E, f p) * (∑ p ∈ E, (f p)⁻¹) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq E (fun p ↦ √(f p)) (fun p ↦ (√(f p))⁻¹)
    rw [show ∑ p ∈ E, √(f p) * (√(f p))⁻¹ = (#E : ℝ) from (Finset.sum_congr rfl fun p hp ↦
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hf_pos p hp)).ne').trans (by simp),
      show ∑ p ∈ E, √(f p) ^ 2 = ∑ p ∈ E, f p from
        Finset.sum_congr rfl fun p hp ↦ Real.sq_sqrt (hf_pos p hp).le,
      show ∑ p ∈ E, ((√(f p))⁻¹) ^ 2 = ∑ p ∈ E, (f p)⁻¹ from
        Finset.sum_congr rfl fun p hp ↦ by rw [inv_pow, Real.sq_sqrt (hf_pos p hp).le]] at h
    exact h
  -- Step 2: Cauchy–Schwarz on `1` and `f` over `E`.
  have hcs2 : (∑ p ∈ E, f p) ^ 2 ≤ (#E : ℝ) * ∑ p ∈ E, d₁ p * d₂ p := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ ↦ (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rwa [Finset.sum_congr rfl fun p hp ↦
      Real.sq_sqrt (mul_nonneg (hdeg_pos p hp).1.le (hdeg_pos p hp).2.le)] at h
  -- Step 3: Bound `∑ p ∈ E, d₁ p⁻¹` and `∑ p ∈ E, d₂ p⁻¹` by `|V|` and apply Cauchy–Schwarz.
  have hsum_inv1 : ∑ p ∈ E, (d₁ p)⁻¹ ≤ (Fintype.card V : ℝ) := by
    change ∑ p ∈ E, (G.degree p.1 : ℝ)⁻¹ ≤ (Fintype.card V : ℝ)
    rw [sum_adj_prod_eq G (fun u _ ↦ (G.degree u : ℝ)⁻¹)]
    have hle : ∑ u : V, ∑ _v ∈ G.neighborFinset u, (G.degree u : ℝ)⁻¹ ≤ ∑ _u : V, (1 : ℝ) :=
      Finset.sum_le_sum fun u _ ↦ by
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
        by_cases hu : G.degree u = 0
        · simp [hu]
        · rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hu)]
    simpa using hle
  have hsum_inv2 : ∑ p ∈ E, (d₂ p)⁻¹ ≤ (Fintype.card V : ℝ) := by
    change ∑ p ∈ E, (G.degree p.2 : ℝ)⁻¹ ≤ (Fintype.card V : ℝ)
    rw [← sum_adj_prod_swap_eq G (fun u _ ↦ (G.degree u : ℝ)⁻¹)]; exact hsum_inv1
  have hcs3 : (∑ p ∈ E, (f p)⁻¹) ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq E (fun p ↦ (√(d₁ p))⁻¹) (fun p ↦ (√(d₂ p))⁻¹)
    rw [show ∑ p ∈ E, (√(d₁ p))⁻¹ * (√(d₂ p))⁻¹ = ∑ p ∈ E, (f p)⁻¹ from
        Finset.sum_congr rfl fun p hp ↦ by rw [← mul_inv, ← Real.sqrt_mul (hdeg_pos p hp).1.le],
      show ∑ p ∈ E, ((√(d₁ p))⁻¹) ^ 2 = ∑ p ∈ E, (d₁ p)⁻¹ from
        Finset.sum_congr rfl fun p hp ↦ by rw [inv_pow, Real.sq_sqrt (hdeg_pos p hp).1.le],
      show ∑ p ∈ E, ((√(d₂ p))⁻¹) ^ 2 = ∑ p ∈ E, (d₂ p)⁻¹ from
        Finset.sum_congr rfl fun p hp ↦ by rw [inv_pow, Real.sq_sqrt (hdeg_pos p hp).2.le]] at h
    exact h.trans ((sq (Fintype.card V : ℝ)).symm ▸ mul_le_mul hsum_inv1 hsum_inv2
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (Nat.cast_nonneg _))
  -- Step 4: Combine the three bounds and divide by `|E| = 2 * |E(G)| > 0`.
  have hpow3 : (#E : ℝ) ^ 3 ≤ (Fintype.card V : ℝ) ^ 2 * ∑ p ∈ E, d₁ p * d₂ p :=
    le_of_mul_le_mul_left (calc (#E : ℝ) * (#E : ℝ) ^ 3 = ((#E : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ p ∈ E, f p) * (∑ p ∈ E, (f p)⁻¹)) ^ 2 := pow_le_pow_left₀ (by positivity) hcs1 2
      _ = (∑ p ∈ E, f p) ^ 2 * (∑ p ∈ E, (f p)⁻¹) ^ 2 := by ring
      _ ≤ ((#E : ℝ) * ∑ p ∈ E, d₁ p * d₂ p) * (Fintype.card V : ℝ) ^ 2 :=
          mul_le_mul hcs2 hcs3 (by positivity) (by positivity)
      _ = (#E : ℝ) * ((Fintype.card V : ℝ) ^ 2 * ∑ p ∈ E, d₁ p * d₂ p) := by ring) hE_pos
  rw [show (#E : ℝ) = 2 * (#G.edgeFinset : ℝ) from by exact_mod_cast hE_card,
    sum_adj_prod_eq G (fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ))] at hpow3
  linarith [show (2 * (#G.edgeFinset : ℝ)) ^ 3 = 8 * (#G.edgeFinset : ℝ) ^ 3 by ring]

end BlakleyRoy

/-! ### 2. Reiman $C_4$-Free Degree-Square Bound and Edge-Neighborhood Estimate -/

section ReimanAndNeighborhood

/-- **Reiman's $C_4$-free degree-square bound**: for every finite $C_4$-free simple graph `G`,
`∑ v, G.degree v ^ 2 ≤ |V|^2 + 2 * |E(G)|`. -/
theorem sum_degree_sq_le_of_free_cycleGraph_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h4 : (cycleGraph 4).Free G) :
    ∑ v : V, G.degree v ^ 2 ≤ Fintype.card V ^ 2 + 2 * #G.edgeFinset := by
  classical
  have hcn := free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp h4
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V)
      (fun v ↦ (G.neighborFinset v).offDiag) := fun v₁ _ v₂ _ hne ↦ by
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_offDiag, mem_neighborFinset]
    rintro ⟨x, y⟩ ⟨hx1, hx2, hxy⟩ ⟨hy1, hy2, _⟩
    exact hne (Finset.card_le_one.mp (hcn hxy) _
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v₁).mpr hx1.symm,
        (G.mem_neighborFinset y v₁).mpr hx2.symm⟩) _
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x v₂).mpr hy1.symm,
        (G.mem_neighborFinset y v₂).mpr hy2.symm⟩))
  have hoff_le : ∑ v : V, (G.degree v * G.degree v - G.degree v) ≤ Fintype.card V ^ 2 :=
    calc ∑ v : V, (G.degree v * G.degree v - G.degree v)
        = ((Finset.univ : Finset V).biUnion (fun v ↦ (G.neighborFinset v).offDiag)).card := by
            rw [Finset.card_biUnion hdisj]
            exact Finset.sum_congr rfl fun v _ ↦ by
              rw [Finset.offDiag_card, G.card_neighborFinset_eq_degree]
      _ ≤ ((Finset.univ : Finset V).offDiag).card := Finset.card_le_card fun ⟨_, _⟩ hxy ↦ by
            simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_univ, true_and] at hxy ⊢
            exact hxy.choose_spec.2.2
      _ ≤ Fintype.card V ^ 2 := by
            rw [Finset.offDiag_card, Finset.card_univ]; exact (Nat.sub_le _ _).trans_eq (sq _).symm
  have hsq_eq : ∑ v : V, G.degree v ^ 2 =
      ∑ v : V, (G.degree v * G.degree v - G.degree v) + ∑ v : V, G.degree v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by have hle := Nat.le_mul_self (G.degree v); rw [sq]; omega
  rw [hsq_eq, G.sum_degrees_eq_twice_card_edges]
  exact Nat.add_le_add_right hoff_le (2 * #G.edgeFinset)

private lemma card_inter_union_neighbors_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h4 : (cycleGraph 4).Free G)
    {u v s : V} (huv : G.Adj u v) (hs : s ∈ G.neighborFinset u \ {v}) :
    (G.neighborFinset s ∩ (G.neighborFinset u ∪ G.neighborFinset v ∪ {u, v})).card ≤ 2 := by
  have hsub : G.neighborFinset s ∩ (G.neighborFinset u ∪ G.neighborFinset v ∪ {u, v}) ⊆
      insert u (G.neighborFinset s ∩ G.neighborFinset u) := by
    intro w hw
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hw ⊢
    rcases hw with ⟨hsw, (hwu | hwv) | rfl | rfl⟩
    · exact Or.inr ⟨hsw, hwu⟩
    · by_cases hwu : w = u
      · exact Or.inl hwu
      · exfalso
        simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hs
        have hcn := free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp h4 (Ne.symm hwu)
        exact hs.2 (Finset.card_le_one.mp hcn _
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u s).mpr hs.1,
            (G.mem_neighborFinset w s).mpr hsw.symm⟩) _
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv,
            (G.mem_neighborFinset w v).mpr hwv.symm⟩))
    · exact Or.inl rfl
    · exact Or.inr ⟨hsw, huv⟩
  have hcn := free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp h4
    (G.ne_of_adj ((G.mem_neighborFinset u s).mp (Finset.mem_sdiff.mp hs).1)).symm
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))

private lemma false_of_cross_adj_c5 {V : Type*} {G : SimpleGraph V}
    (h5 : (cycleGraph 5).Free G) {u v w s₁ s₂ : V} (huv : G.Adj u v)
    (hwu : w ≠ u) (hwv : w ≠ v) (hwu_not : ¬ G.Adj u w) (hwv_not : ¬ G.Adj v w)
    (hs1v : s₁ ≠ v) (hs2u : s₂ ≠ u) (hne : s₁ ≠ s₂)
    (hs1u : G.Adj u s₁) (hs1w : G.Adj w s₁) (hs2w : G.Adj w s₂) (hs2v : G.Adj v s₂) : False := by
  let f : Fin 5 → V
    | 0 => u | 1 => s₁ | 2 => w | 3 => s₂ | 4 => v
  have h1 : u ≠ s₁ := G.ne_of_adj hs1u
  have h2 : s₁ ≠ w := fun h ↦ hwu_not (h ▸ hs1u)
  have h3 : w ≠ s₂ := fun h ↦ hwv_not (h.symm ▸ hs2v)
  have h4' : s₂ ≠ v := G.ne_of_adj hs2v.symm
  have h5' : u ≠ v := G.ne_of_adj huv
  have hinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f, hwu.symm, hs2u.symm]
  refine h5 ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [f] <;>
    first | exact absurd hij (by decide) | exact hs1u | exact hs1u.symm | exact hs1w |
      exact hs1w.symm | exact hs2w | exact hs2w.symm | exact hs2v | exact hs2v.symm |
      exact huv | exact huv.symm

private lemma card_neighbor_inter_union_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h4 : (cycleGraph 4).Free G)
    (h5 : (cycleGraph 5).Free G) {u v w : V} (huv : G.Adj u v)
    (hw : w ∉ G.neighborFinset u ∪ G.neighborFinset v ∪ {u, v}) :
    (G.neighborFinset w ∩ ((G.neighborFinset u ∪ G.neighborFinset v) \ {u, v})).card ≤ 1 := by
  rw [Finset.card_le_one]; intro s₁ hs₁ s₂ hs₂; by_contra hne
  simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, not_or] at hs₁ hs₂ hw
  have hsame : ∀ {x : V}, x ≠ w → G.Adj x s₁ → G.Adj x s₂ → False := fun {x} hxw h1 h2 ↦
    hne (Finset.card_le_one.mp (free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp h4 hxw) _
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x s₁).mpr h1,
        (G.mem_neighborFinset w s₁).mpr hs₁.1⟩) _
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x s₂).mpr h2,
        (G.mem_neighborFinset w s₂).mpr hs₂.1⟩))
  rcases hs₁.2.1 with hs1u | hs1v <;> rcases hs₂.2.1 with hs2u | hs2v
  · exact hsame (Ne.symm hw.2.1) hs1u hs2u
  · exact false_of_cross_adj_c5 h5 huv hw.2.1 hw.2.2 hw.1.1 hw.1.2 hs₁.2.2.2 hs₂.2.2.1 hne
      hs1u hs₁.1 hs₂.1 hs2v
  · exact false_of_cross_adj_c5 h5 huv hw.2.1 hw.2.2 hw.1.1 hw.1.2 hs₂.2.2.2 hs₁.2.2.1
      (Ne.symm hne) hs2u hs₂.1 hs₁.1 hs1v
  · exact hsame (Ne.symm hw.2.2) hs1v hs2v

/-- **$\{C_4, C_5\}$-free edge-neighborhood sum bound**: for every edge `u ~ v` of a finite
$\{C_4, C_5\}$-free simple graph `G`,
`∑ s ∈ (G.neighborFinset u ∪ G.neighborFinset v) \ {u, v}, G.degree s ≤ |V| + 4 * (d(u) + d(v))`.
-/
theorem sum_degree_union_neighbors_le_of_free_cycleGraph_four_five {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (h4 : (cycleGraph 4).Free G)
    (h5 : (cycleGraph 5).Free G) {u v : V} (huv : G.Adj u v) :
    ∑ s ∈ (G.neighborFinset u ∪ G.neighborFinset v) \ {u, v}, G.degree s ≤
      Fintype.card V + 4 * (G.degree u + G.degree v) := by
  let S : Finset V := (G.neighborFinset u ∪ G.neighborFinset v) \ {u, v}
  let B : Finset V := G.neighborFinset u ∪ G.neighborFinset v ∪ {u, v}
  let T : Finset V := Finset.univ \ B
  -- Step 1: Every `s ∈ S` has at most `2` neighbors in `B`.
  have hdeg_split : ∀ s ∈ S, G.degree s ≤ 2 + (G.neighborFinset s ∩ T).card := fun s hs ↦ by
    have hsplit : G.neighborFinset s = (G.neighborFinset s ∩ B) ∪ (G.neighborFinset s ∩ T) := by
      ext w; simp only [Finset.mem_union, Finset.mem_inter, T, Finset.mem_sdiff, Finset.mem_univ,
        true_and]; tauto
    have hcard : G.degree s ≤ (G.neighborFinset s ∩ B).card + (G.neighborFinset s ∩ T).card := by
      conv_lhs => rw [← G.card_neighborFinset_eq_degree, hsplit]
      exact Finset.card_union_le (G.neighborFinset s ∩ B) (G.neighborFinset s ∩ T)
    have hB_le : (G.neighborFinset s ∩ B).card ≤ 2 := by
      simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or,
        Finset.mem_union] at hs
      rcases hs.1 with hsu | hsv
      · exact card_inter_union_neighbors_le_two h4 huv
          (Finset.mem_sdiff.mpr ⟨hsu, Finset.notMem_singleton.mpr hs.2.2⟩)
      · rw [show B = G.neighborFinset v ∪ G.neighborFinset u ∪ {v, u} from by
            ext x; simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto]
        exact card_inter_union_neighbors_le_two h4 huv.symm
          (Finset.mem_sdiff.mpr ⟨hsv, Finset.notMem_singleton.mpr hs.2.1⟩)
    omega
  -- Step 2: Double-count edges between `S` and `T` using `{C₄, C₅}`-freeness.
  have hT_sum : ∑ s ∈ S, (G.neighborFinset s ∩ T).card ≤ Fintype.card V := by
    have hcard_i : ∀ (A : Finset V) (a : V),
        (G.neighborFinset a ∩ A).card = ∑ b ∈ A, if G.Adj a b then 1 else 0 := fun A a ↦ by
      rw [← Finset.card_filter]; congr 1; ext b; simp [mem_neighborFinset, and_comm]
    rw [show ∑ s ∈ S, (G.neighborFinset s ∩ T).card = ∑ w ∈ T, (G.neighborFinset w ∩ S).card by
      simp_rw [hcard_i T, hcard_i S]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun s _ ↦ by simp [G.adj_comm]]
    refine (Finset.sum_le_sum fun w hw ↦
      card_neighbor_inter_union_le_one h4 h5 huv (Finset.mem_sdiff.mp hw).2).trans ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]; exact Finset.card_le_univ T
  -- Step 3: Combine with `|S| ≤ d(u) + d(v)`.
  have hS_card : S.card ≤ G.degree u + G.degree v :=
    (Finset.card_le_card Finset.sdiff_subset).trans ((Finset.card_union_le _ _).trans_eq (by
      rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree]))
  calc ∑ s ∈ S, G.degree s
      ≤ ∑ s ∈ S, (2 + (G.neighborFinset s ∩ T).card) := Finset.sum_le_sum hdeg_split
    _ = 2 * S.card + ∑ s ∈ S, (G.neighborFinset s ∩ T).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ Fintype.card V + 4 * (G.degree u + G.degree v) := by omega

end ReimanAndNeighborhood

/-! ### 3. Erdős–Simonovits (1982) `{C_4, C_5}`-Free Turán Theorem -/

section ErdosSimonovitsC4C5

private lemma sum_neighbor_sum_sdiff_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ u : V, ∑ v ∈ G.neighborFinset u, ∑ s ∈ G.neighborFinset u \ {v}, G.degree s) +
        ∑ v : V, G.degree v ^ 2 =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree u * G.degree v := by
  have hswap : ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v = ∑ v : V, G.degree v ^ 2 := by
    rw [← sum_adj_prod_eq G (fun _ v ↦ G.degree v),
      sum_adj_prod_swap_eq G (fun _ v ↦ G.degree v), sum_adj_prod_eq G (fun u _ ↦ G.degree u)]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, sq]
  rw [← hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  have h1 : ∑ v ∈ G.neighborFinset u,
      ((∑ s ∈ G.neighborFinset u \ {v}, G.degree s) + G.degree v) =
      ∑ _v ∈ G.neighborFinset u, ∑ s ∈ G.neighborFinset u, G.degree s :=
    Finset.sum_congr rfl fun v hv ↦ by
      rw [Finset.sdiff_singleton_eq_erase, add_comm]
      exact Finset.add_sum_erase (G.neighborFinset u) (fun x ↦ G.degree x) hv
  rw [h1, Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, Finset.mul_sum]

private lemma sum_adj_inter_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : V → V → V → ℕ) :
    ∑ a : V, ∑ b ∈ G.neighborFinset a, ∑ c ∈ G.neighborFinset a ∩ G.neighborFinset b, h a b c =
      ∑ a : V, ∑ b : V, ∑ c : V,
        if G.Adj a b ∧ G.Adj a c ∧ G.Adj b c then h a b c else 0 := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [show ∑ b ∈ G.neighborFinset a, ∑ c ∈ G.neighborFinset a ∩ G.neighborFinset b, h a b c =
      ∑ b : V, if G.Adj a b then ∑ c ∈ G.neighborFinset a ∩ G.neighborFinset b, h a b c else 0 by
    rw [← Finset.sum_filter]; congr 1; ext b; simp [mem_neighborFinset]]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [show ∑ c ∈ G.neighborFinset a ∩ G.neighborFinset b, h a b c =
      ∑ c : V, if G.Adj a c ∧ G.Adj b c then h a b c else 0 by
    rw [← Finset.sum_filter]; congr 1; ext c; simp [mem_neighborFinset]]
  by_cases hab : G.Adj a b <;> simp [hab]

private lemma sum_neighbor_inter_le_sum_degree_sq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h4 : (cycleGraph 4).Free G) :
    ∑ u : V, ∑ v ∈ G.neighborFinset u, ∑ s ∈ G.neighborFinset u ∩ G.neighborFinset v, G.degree s ≤
      ∑ v : V, G.degree v ^ 2 := by
  have hcn := free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp h4
  have htriple :
      ∑ u : V, ∑ v ∈ G.neighborFinset u, ∑ s ∈ G.neighborFinset u ∩ G.neighborFinset v, G.degree s =
        ∑ s : V, ∑ u ∈ G.neighborFinset s,
          ∑ _v ∈ G.neighborFinset s ∩ G.neighborFinset u, G.degree s := by
    rw [sum_adj_inter_eq G (fun _ _ s ↦ G.degree s), sum_adj_inter_eq G (fun s _ _ ↦ G.degree s)]
    conv_lhs => rhs; intro u; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [G.adj_comm u s, G.adj_comm v s, and_comm, and_assoc]
  rw [htriple]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  calc ∑ u ∈ G.neighborFinset s, ∑ _v ∈ G.neighborFinset s ∩ G.neighborFinset u, G.degree s
      = ∑ u ∈ G.neighborFinset s, (G.neighborFinset s ∩ G.neighborFinset u).card * G.degree s :=
          Finset.sum_congr rfl fun u _ ↦ by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ _u ∈ G.neighborFinset s, G.degree s := Finset.sum_le_sum fun u hu ↦
          (Nat.mul_le_mul_right _ (hcn (G.ne_of_adj ((G.mem_neighborFinset s u).mp hu)))).trans_eq
            (one_mul _)
    _ = G.degree s ^ 2 := by rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, sq]

/-- **Erdős–Simonovits weighted degree-product bound** for $\{C_4, C_5\}$-free graphs:
`2 * ∑ u, ∑ v ∈ N(u), d(u) * d(v) ≤ 2 * |E(G)| * |V| + 11 * (|V|^2 + 2 * |E(G)|)`. -/
theorem two_mul_sum_degree_mul_degree_le_of_free_cycleGraph_four_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h4 : (cycleGraph 4).Free G)
    (h5 : (cycleGraph 5).Free G) :
    2 * (∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree u * G.degree v) ≤
      2 * #G.edgeFinset * Fintype.card V + 11 * (Fintype.card V ^ 2 + 2 * #G.edgeFinset) := by
  classical
  let D : ℕ := ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree u * G.degree v
  let Q : ℕ := ∑ v : V, G.degree v ^ 2
  -- Step 1: Decompose `2 * D - 2 * Q` via union and intersection of `N(u) \ {v}` and `N(v) \ {u}`.
  have h1 := sum_neighbor_sum_sdiff_self G
  have h2 : ∑ u : V, ∑ v ∈ G.neighborFinset u, ∑ s ∈ G.neighborFinset v \ {u}, G.degree s =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, ∑ s ∈ G.neighborFinset u \ {v}, G.degree s := by
    rw [← sum_adj_prod_eq G (fun u v ↦ ∑ s ∈ G.neighborFinset v \ {u}, G.degree s),
      sum_adj_prod_swap_eq G (fun u v ↦ ∑ s ∈ G.neighborFinset v \ {u}, G.degree s),
      sum_adj_prod_eq G (fun u v ↦ ∑ s ∈ G.neighborFinset u \ {v}, G.degree s)]
  have hunion_inter :
      ∑ u : V, ∑ v ∈ G.neighborFinset u,
          (∑ s ∈ G.neighborFinset u \ {v}, G.degree s +
            ∑ s ∈ G.neighborFinset v \ {u}, G.degree s) =
        ∑ u : V, ∑ v ∈ G.neighborFinset u,
          (∑ s ∈ (G.neighborFinset u ∪ G.neighborFinset v) \ {u, v}, G.degree s +
            ∑ s ∈ G.neighborFinset u ∩ G.neighborFinset v, G.degree s) := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hU : (G.neighborFinset u \ {v}) ∪ (G.neighborFinset v \ {u}) =
        (G.neighborFinset u ∪ G.neighborFinset v) \ {u, v} := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, mem_neighborFinset]
      by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp_all
    have hI : (G.neighborFinset u \ {v}) ∩ (G.neighborFinset v \ {u}) =
        G.neighborFinset u ∩ G.neighborFinset v := by
      ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton,
        mem_neighborFinset]
      by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp_all
    rw [← hU, ← hI]; exact (Finset.sum_union_inter).symm
  -- Step 2: Bound the union sum using the edge-neighborhood degree sum estimate.
  have hpartA :
      ∑ u : V, ∑ v ∈ G.neighborFinset u,
          ∑ s ∈ (G.neighborFinset u ∪ G.neighborFinset v) \ {u, v}, G.degree s ≤
        2 * #G.edgeFinset * Fintype.card V + 8 * Q := by
    have hstep := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ Finset.sum_le_sum fun v hv ↦
      sum_degree_union_neighbors_le_of_free_cycleGraph_four_five h4 h5
        ((G.mem_neighborFinset u v).mp hv)
    have hdeg1 : ∑ u : V, ∑ _v ∈ G.neighborFinset u, G.degree u = Q :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, sq]
    have hdeg2 : ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v = Q := by
      rw [← sum_adj_prod_eq G (fun _ v ↦ G.degree v),
        sum_adj_prod_swap_eq G (fun _ v ↦ G.degree v), sum_adj_prod_eq G (fun u _ ↦ G.degree u)]
      exact hdeg1
    have hcard_sum : ∑ u : V, ∑ _v ∈ G.neighborFinset u, Fintype.card V =
        2 * #G.edgeFinset * Fintype.card V := by
      simp_rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul]
      rw [← Finset.sum_mul, G.sum_degrees_eq_twice_card_edges]
    refine hstep.trans_eq ?_
    simp only [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
    rw [hdeg1, hdeg2, hcard_sum]; ring
  -- Step 3: Combine with the intersection bound (`≤ Q`) and Reiman's bound on `Q`.
  have h2D : 2 * D ≤ 2 * #G.edgeFinset * Fintype.card V + 11 * Q := by
    have heq : 2 * D = (∑ u : V, ∑ v ∈ G.neighborFinset u, (∑ s ∈ G.neighborFinset u \ {v},
        G.degree s + ∑ s ∈ G.neighborFinset v \ {u}, G.degree s)) + 2 * Q := by
      simp_rw [Finset.sum_add_distrib]; dsimp only [D, Q]; linarith [h1, h2]
    rw [heq, hunion_inter]; simp_rw [Finset.sum_add_distrib]; change _ + _ + 2 * Q ≤ _
    exact (Nat.add_le_add_right (Nat.add_le_add hpartA (sum_neighbor_inter_le_sum_degree_sq h4))
      (2 * Q)).trans_eq (by ring)
  exact h2D.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 11
    (sum_degree_sq_le_of_free_cycleGraph_four h4)) _)

/-- **Erdős–Simonovits (1982) $\{C_4, C_5\}$-free Turán bound**: for every finite
$\{C_4, C_5\}$-free simple graph `G`,
`|E(G)| ≤ (1 / (2 * √2)) * |V|^(3/2) + 3 * |V|`. -/
theorem card_edgeFinset_le_of_free_cycleGraph_four_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h4 : (cycleGraph 4).Free G)
    (h5 : (cycleGraph 5).Free G) :
    (#G.edgeFinset : ℝ) ≤ (1 / (2 * Real.sqrt 2)) * (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2) +
      3 * (Fintype.card V : ℝ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn0 | hn_pos
  · have he0 : #G.edgeFinset = 0 := by
      have hle := G.card_edgeFinset_le_card_choose_two
      rw [hn0, Nat.choose_zero_succ] at hle; exact Nat.eq_zero_of_le_zero hle
    rw [he0, hn0]; simp
  -- Step 1: Combine Blakley–Roy with the weighted degree-product bound into a cubic inequality.
  have hbr := blakley_roy_three_walk G
  have hdeg_r :
      2 * (∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u : ℝ) * (G.degree v : ℝ)) ≤
        2 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ) +
          11 * ((Fintype.card V : ℝ) ^ 2 + 2 * (#G.edgeFinset : ℝ)) := by
    exact_mod_cast two_mul_sum_degree_mul_degree_le_of_free_cycleGraph_four_five h4 h5
  set e : ℝ := (#G.edgeFinset : ℝ)
  set n : ℝ := (Fintype.card V : ℝ)
  set r : ℝ := Real.sqrt n
  have hn_r_pos : 0 < n := Nat.cast_pos.mpr hn_pos
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hn_r_pos
  have hr2 : r ^ 2 = n := Real.sq_sqrt hn_r_pos.le
  have hcubic_r : 16 * e ^ 3 ≤ 2 * e * r ^ 6 + 11 * r ^ 8 + 22 * e * r ^ 4 := by
    have h2 := mul_le_mul_of_nonneg_left hdeg_r (by positivity : 0 ≤ n ^ 2)
    have hcubic : 16 * e ^ 3 ≤ n ^ 2 * (2 * e * n + 11 * (n ^ 2 + 2 * e)) := by linarith
    rw [← hr2] at hcubic; linarith
  -- Step 2: Expand around `c * r^3` where `c = 1 / (2 * √2)` and refute `e > c * r^3 + 3 * r^2`.
  have hr3 : n ^ ((3 : ℝ) / 2) = r ^ 3 := by
    rw [show r = n ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow n,
      ← Real.rpow_natCast (n ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul hn_r_pos.le]; norm_num
  rw [hr3]
  set c : ℝ := 1 / (2 * Real.sqrt 2)
  have hc_pos : 0 < c := by positivity
  have hc2 : 16 * c ^ 2 = 2 := by
    dsimp only [c]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hc3 : 16 * c ^ 3 = 2 * c := by nlinarith [hc2]
  by_contra! hgt
  set y : ℝ := e - c * r ^ 3
  have hy : 3 * r ^ 2 < y := by dsimp only [y]; linarith
  have hdiff :
      16 * e ^ 3 - 2 * e * r ^ 6 - 11 * r ^ 8 - 22 * e * r ^ 4 =
        (4 * r ^ 6 * y - 11 * r ^ 8) + (48 * c * r ^ 3 * y ^ 2 - 22 * c * r ^ 7) +
          (16 * y ^ 3 - 22 * r ^ 4 * y) := by
    rw [show e = c * r ^ 3 + y by dsimp only [y]; ring]
    linear_combination r ^ 9 * hc3 + 3 * r ^ 6 * y * hc2
  have ht1 : 0 < 4 * r ^ 6 * y - 11 * r ^ 8 := by nlinarith [hy, pow_pos hr_pos 6]
  have hy2 : 9 * r ^ 4 < y ^ 2 := by nlinarith [hy, pow_pos hr_pos 2]
  have ht2 : 0 < 48 * c * r ^ 3 * y ^ 2 - 22 * c * r ^ 7 := by
    nlinarith [hy2, mul_pos hc_pos (pow_pos hr_pos 3)]
  have ht3 : 0 < 16 * y ^ 3 - 22 * r ^ 4 * y :=
    (mul_pos (by nlinarith [hy, pow_pos hr_pos 2] : 0 < y)
      (by nlinarith [hy2, pow_pos hr_pos 2] : 0 < 16 * y ^ 2 - 22 * r ^ 4)).trans_eq (by ring)
  linarith

/-- **Asymptotic Erdős–Simonovits (1982) $\{C_4, C_5\}$-free bound**: for every `ε > 0` and all
sufficiently large `n`, every $\{C_4, C_5\}$-free graph `G` on `Fin n` satisfies
`|E(G)| ≤ (1 / (2 * √2) + ε) * n^(3/2)`. -/
theorem eventually_card_edgeFinset_le_of_free_cycleGraph_four_five {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (cycleGraph 4).Free G → (cycleGraph 5).Free G →
        (#G.edgeFinset : ℝ) ≤ (1 / (2 * Real.sqrt 2) + ε) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hsqrt.eventually_ge_atTop (3 / ε)] with n hn hsq
  intro G _ h4 h5
  have hbound := card_edgeFinset_le_of_free_cycleGraph_four_five h4 h5
  rw [Fintype.card_fin] at hbound
  have hrpow : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add (Nat.cast_pos.mpr hn), Real.rpow_one]
  have h3 : 3 ≤ ε * Real.sqrt (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hsq hε.le; rwa [mul_div_cancel₀ _ hε.ne'] at hmul
  nlinarith [hrpow, h3, Nat.cast_nonneg (α := ℝ) n]

end ErdosSimonovitsC4C5

/-! ### 4. Separation and Consistency Witnesses -/

section Witnesses

/-- Witness: `K_{2, 3}` (`completeBipartiteGraph (Fin 2) (Fin 3)`) is `C_5`-free. -/
theorem free_cycleGraph_five_completeBipartiteGraph_two_three :
    (cycleGraph 5).Free (completeBipartiteGraph (Fin 2) (Fin 3)) := by
  rintro ⟨f⟩
  have hflip : ∀ {a b : Fin 5}, (cycleGraph 5).Adj a b → (f a).isLeft ≠ (f b).isLeft := by
    intro a b hab; have hadj := f.toHom.map_adj hab
    cases ha : f a <;> cases hb : f b <;> simp_all [completeBipartiteGraph_adj]
  have hstep : ∀ i : Fin 5, (f i).isLeft ≠ (f (i + 1)).isLeft := fun i ↦
    hflip (by fin_cases i <;> decide)
  have h0 := hstep 0
  have h1 := hstep 1
  have h2 := hstep 2
  have h3 := hstep 3
  have h4 := hstep 4
  cases c0 : (f 0).isLeft <;> cases c1 : (f 1).isLeft <;> cases c2 : (f 2).isLeft <;>
    cases c3 : (f 3).isLeft <;> cases c4 : (f 4).isLeft <;> simp_all

/-- Witness: `K_{2, 3}` (`completeBipartiteGraph (Fin 2) (Fin 3)`) is not `C_4`-free. -/
theorem not_free_cycleGraph_four_completeBipartiteGraph_two_three :
    ¬ (cycleGraph 4).Free (completeBipartiteGraph (Fin 2) (Fin 3)) := by
  intro hfree
  let g : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 3 := Sum.map id (Fin.castLE (by omega))
  have hcopy : Copy (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 2) (Fin 3)) :=
    ⟨{ toFun := g
       map_rel' := by rintro (a | a) (b | b) hab <;> simp_all [g, completeBipartiteGraph_adj] },
      Sum.map_injective.mpr ⟨Function.injective_id, Fin.castLE_injective _⟩⟩
  exact hfree ⟨hcopy.comp cycleGraphFourIsoCompleteBipartiteTwoTwo.toCopy⟩

/-- Witness: `C_5` (`cycleGraph 5`) is `C_4`-free. -/
theorem free_cycleGraph_four_cycleGraph_five : (cycleGraph 4).Free (cycleGraph 5) := by
  rw [free_cycleGraph_four_iff_card_commonNeighbors_le_one]; decide

/-- Witness: `C_5` (`cycleGraph 5`) is not `C_5`-free. -/
theorem not_free_cycleGraph_five_cycleGraph_five : ¬ (cycleGraph 5).Free (cycleGraph 5) :=
  fun h ↦ h (.refl _)

/-- Witness: `P_4` (`pathGraph 4`) is `C_4`-free. -/
theorem free_cycleGraph_four_pathGraph_four : (cycleGraph 4).Free (pathGraph 4) := by
  rw [free_cycleGraph_four_iff_card_commonNeighbors_le_one]; decide

/-- Witness: `P_4` (`pathGraph 4`) is `C_5`-free. -/
theorem free_cycleGraph_five_pathGraph_four : (cycleGraph 5).Free (pathGraph 4) := by
  rintro ⟨f⟩
  have hcard := Fintype.card_le_of_injective f f.injective
  simp at hcard

end Witnesses

end SimpleGraph

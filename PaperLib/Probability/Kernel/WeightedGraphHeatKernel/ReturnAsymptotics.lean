/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import PaperLib.Meta.Megatheorem
import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.ReturnConverse
public import PaperLib.GroupTheory.Amenable.Growth
public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.Pillars

/-!
# On-Diagonal Return Probability Asymptotics and Word-Ball Growth on Cayley Graphs

This module connects discrete-time lazy Cayley random-walk return probabilities
`markovKernelPow (cayleyWeight S) N 1 1` to combinatorial word-ball growth
`Group.wordGrowth` and polynomial volume growth `HasVolumeGrowth (cayleyWeight S) d`:

* **Word-ball bridge under standard Lean axioms**: exact identification of closed metric balls
  `closedBall (cayleyWeight S) 1 N` with `Group.wordBall hs_fin.toFinset N`, exact formula
  `volumeBall (cayleyWeight S) 1 N = (1 + |S|) * wordGrowth hs_fin.toFinset N`, and equivalence
  between `HasVolumeGrowth (cayleyWeight S) d` and two-sided $N^d$ bounds on `wordGrowth`.
* **Hebisch–Saloff-Coste return-decay consequence (`@[megatheorem_corollary]`)**:
  `hasPolynomialReturnDecay_cayleyWeight_of_hasVolumeGrowth`, deriving two-sided $N^{-d/2}$ bounds
  on `markovKernelPow (cayleyWeight S) N 1 1` from `HasVolumeGrowth (cayleyWeight S) d` via
  `hebischSaloffCoste_cayleyWeight_satisfiesHKAlphaBeta`.
* **Converse return-to-volume theorem (proved directly under standard Lean axioms)** and
  equivalence (in `PaperLib.ProbabilityTheory.WeightedGraphWalk`):
  `pittetSaloffCoste_hasVolumeGrowth_of_hasPolynomialReturnDecay` (Alexopoulos 1997;
  Coulhon–Grigor'yan 1997; Pittet–Saloff-Coste 2000; Woess 2000), proved unconditionally via
  Coulhon–Saloff-Coste isoperimetry, discrete coarea, and discrete Nash dyadic iteration, together
  with the full equivalences `hasPolynomialReturnDecay_cayleyWeight_iff_hasVolumeGrowth` and
  `hasPolynomialReturnDecay_cayleyWeight_iff_wordGrowth`.
* **Base case and sharpness witnesses under standard Lean axioms**: exact linear word growth and
  `V(1)` on `(Multiplicative ℤ, {ofAdd 1, ofAdd (-1)})`, disconnectedness when
  `Subgroup.closure S ≠ ⊤`, and failure of `HasVolumeGrowth` on finite groups.

## Main declarations

* `PaperLib.ProbabilityTheory.WeightedGraphWalk.HasPolynomialReturnDecay`: predicate asserting
  $c_1 N^{-d/2} \le P_\mu^N(x, x) \le c_2 N^{-d/2}$ for all $N \ge 1$.
* `PaperLib.ProbabilityTheory.WeightedGraphWalk.graphDist_cayleyWeight_le_iff_mem_wordBall`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.volumeBall_cayleyWeight_nat_eq`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasVolumeGrowth_cayleyWeight_iff_wordGrowth`.
* Return-probability and volume-growth equivalence (in
  `PaperLib.ProbabilityTheory.WeightedGraphWalk`):
  `hasPolynomialReturnDecay_cayleyWeight_of_hasVolumeGrowth`,
  `pittetSaloffCoste_hasVolumeGrowth_of_hasPolynomialReturnDecay`,
  `hasPolynomialReturnDecay_cayleyWeight_iff_hasVolumeGrowth`,
  `hasPolynomialReturnDecay_cayleyWeight_iff_wordGrowth`.
* `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasVolumeGrowth_cayleyWeight_int`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.not_connected_cayleyWeight_evenInt`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.not_hasVolumeGrowth_of_finite`.

## References

* G. Alexopoulos, *Convolution powers on discrete groups of polynomial volume growth*, Canad. Math.
  Soc. Conf. Proc. **21** (1997), 31–57.
* E. A. Carlen, S. Kusuoka, and D. W. Stroock, *Upper bounds for symmetric Markov transition
  functions*, Ann. Inst. H. Poincaré Probab. Statist. **23** (1987), no. 2, suppl., 245–287.
* T. Coulhon and A. Grigor'yan, *On-diagonal lower bounds for heat kernels on non-compact manifolds
  and Markov chains*, Duke Math. J. **89** (1997), no. 1, 133–199,
  `doi:10.1215/S0012-7094-97-08908-0`.
* T. Coulhon and L. Saloff-Coste, *Isopérimétrie pour les groupes et les variétés*, Rev. Mat.
  Iberoamericana **9** (1993), no. 2, 293–314, `doi:10.4171/RMI/138`.
* W. Hebisch and L. Saloff-Coste, *Gaussian estimates for Markov chains and random walks on
  groups*, Ann. Probab. **21** (1993), no. 2, 673–709, `doi:10.1214/aop/1176989263`.
* C. Pittet and L. Saloff-Coste, *On the stability of the behavior of random walks on groups*,
  J. Geom. Anal. **10** (2000), no. 4, 713–737, `doi:10.1007/BF02921994`.
* W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge Tracts in Math. **138**,
  Cambridge Univ. Press, Cambridge, 2000, `doi:10.1017/CBO9780511470967`.

## Tags

weighted graph, random walk, Cayley graph, return probability, polynomial volume growth,
word growth
-/

public section

open Real

namespace PaperLib.ProbabilityTheory.WeightedGraphWalk

/-! ### Section 1: Polynomial Return-Probability Decay and Word-Ball Bridge -/

section ReturnDecayDefs

variable {V : Type*}

/-- Two-sided polynomial decay $P_\mu^N(x, x) \asymp N^{-d/2}$ of the $N$-step return probability
at $x \in V$ for all $N \ge 1$. -/
@[expose] def HasPolynomialReturnDecay (μ : V → V → ℝ) (x : V) (d : ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ N : ℕ, 1 ≤ N →
    c₁ * (N : ℝ) ^ (-d / 2) ≤ markovKernelPow μ N x x ∧
      markovKernelPow μ N x x ≤ c₂ * (N : ℝ) ^ (-d / 2)

lemma hasPolynomialReturnDecay_def (μ : V → V → ℝ) (x : V) (d : ℝ) :
    HasPolynomialReturnDecay μ x d =
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ N : ℕ, 1 ≤ N →
        c₁ * (N : ℝ) ^ (-d / 2) ≤ markovKernelPow μ N x x ∧
          markovKernelPow μ N x x ≤ c₂ * (N : ℝ) ^ (-d / 2)) := rfl

lemma hasPolynomialReturnDecay_iff (μ : V → V → ℝ) (x : V) (d : ℝ) :
    HasPolynomialReturnDecay μ x d ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ N : ℕ, 1 ≤ N →
        c₁ * (N : ℝ) ^ (-d / 2) ≤ markovKernelPow μ N x x ∧
          markovKernelPow μ N x x ≤ c₂ * (N : ℝ) ^ (-d / 2) := Iff.rfl

end ReturnDecayDefs

section WordBallBridge

variable {G : Type*} [Group G]

private lemma mem_symmUnitFinset_of_mem_toFinset [DecidableEq G] {S : Set G}
    (hs_fin : S.Finite) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S) {g : G} :
    g ∈ Group.symmUnitFinset hs_fin.toFinset ↔ g = 1 ∨ g ∈ S := by
  rw [Group.mem_symmUnitFinset_iff, hs_fin.mem_toFinset, hs_fin.mem_toFinset]
  constructor
  · rintro (h | h | rfl)
    · exact Or.inr h
    · exact Or.inr (by simpa using hs_symm _ h)
    · exact Or.inl rfl
  · rintro (rfl | h)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl h

private lemma mem_wordBall_of_walk [DecidableEq G] {S : Set G} (hs_fin : S.Finite)
    (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∀ {a b : G} (p : (graphAdj (cayleyWeight S)).Walk a b),
      a⁻¹ * b ∈ Group.wordBall hs_fin.toFinset p.length
  | a, _, .nil => by
    rw [SimpleGraph.Walk.length_nil, inv_mul_cancel, Group.wordBall_zero]
    exact Finset.mem_singleton_self 1
  | a, b, .cons (v := c) hadj q => by
    rw [SimpleGraph.Walk.length_cons]
    have hac : a⁻¹ * c ∈ Group.symmUnitFinset hs_fin.toFinset :=
      (mem_symmUnitFinset_of_mem_toFinset hs_fin hs_symm).mpr
        (Or.inr ((graphAdj_cayleyWeight_adj_iff h1 hs_symm a c).mp hadj))
    have hcb : c⁻¹ * b ∈ Group.wordBall hs_fin.toFinset q.length :=
      mem_wordBall_of_walk hs_fin h1 hs_symm q
    have hmul : a⁻¹ * b = (a⁻¹ * c) * (c⁻¹ * b) := by group
    rw [hmul, Nat.add_comm q.length 1, Group.wordBall_add, Group.wordBall_one]
    exact Finset.mul_mem_mul hac hcb

private lemma exists_walk_of_mem_wordBall [DecidableEq G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∀ (N : ℕ) {a b : G}, a⁻¹ * b ∈ Group.wordBall hs_fin.toFinset N →
      ∃ p : (graphAdj (cayleyWeight S)).Walk a b, p.length ≤ N
  | 0, a, b, hg => by
    rw [Group.wordBall_zero, Finset.mem_singleton] at hg
    have hab : a = b := eq_of_inv_mul_eq_one hg
    subst hab
    exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
  | N + 1, a, b, hg => by
    rw [Group.wordBall_add, Group.wordBall_one] at hg
    rcases Finset.mem_mul.mp hg with ⟨u, hu, s, hs, hus⟩
    rcases (mem_symmUnitFinset_of_mem_toFinset hs_fin hs_symm).mp hs with rfl | hsS
    · rw [mul_one] at hus
      obtain ⟨p, hp⟩ := exists_walk_of_mem_wordBall hs_fin h1 hs_symm N (hus ▸ hu)
      exact ⟨p, hp.trans (Nat.le_succ N)⟩
    · let c := a * u
      have hac : a⁻¹ * c = u := inv_mul_cancel_left a u
      have hcb : c⁻¹ * b = s := by
        have hb : b = a * (u * s) := by rw [hus, mul_inv_cancel_left]
        rw [hb]; dsimp [c]; simp [mul_assoc]
      obtain ⟨p, hp⟩ := exists_walk_of_mem_wordBall hs_fin h1 hs_symm N (hac ▸ hu)
      have hadj : (graphAdj (cayleyWeight S)).Adj c b :=
        (graphAdj_cayleyWeight_adj_iff h1 hs_symm c b).mpr (hcb ▸ hsS)
      exact ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩

/-- On a connected lazy Cayley graph `(G, cayleyWeight S)`, the combinatorial graph ball of
integer radius `N` around `1` coincides with `Group.wordBall hs_fin.toFinset N`. -/
theorem graphDist_cayleyWeight_le_iff_mem_wordBall [Infinite G] [DecidableEq G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) (N : ℕ) (g : G) :
    graphDist (cayleyWeight S) 1 g ≤ N ↔ g ∈ Group.wordBall hs_fin.toFinset N := by
  constructor
  · intro hle
    have hconn := (isStandardWeightedGraph_cayleyWeight hs_fin h1 hs_symm hgen).connected
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 1 g
    rw [← graphDist_def] at hp
    have hmem := mem_wordBall_of_walk hs_fin h1 hs_symm p
    rw [inv_one, one_mul, hp] at hmem
    exact Group.wordBall_mono hle hmem
  · intro hg
    obtain ⟨p, hp⟩ := exists_walk_of_mem_wordBall (a := (1 : G)) (b := g)
      hs_fin h1 hs_symm N (by simpa using hg)
    rw [graphDist_def]
    exact (SimpleGraph.dist_le p).trans hp

/-- Closed metric ball of integer radius `N` at `1` equals `Group.wordBall hs_fin.toFinset N`. -/
theorem closedBall_cayleyWeight_nat_eq_wordBall [Infinite G] [DecidableEq G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) (N : ℕ) :
    closedBall (cayleyWeight S) 1 (N : ℝ) = (Group.wordBall hs_fin.toFinset N : Set G) := by
  ext g
  rw [mem_closedBall_iff, Nat.cast_le, Finset.mem_coe,
    graphDist_cayleyWeight_le_iff_mem_wordBall hs_fin h1 hs_symm hgen]

/-- Exact relation between `volumeBall (cayleyWeight S) 1 N` and `Group.wordGrowth`. -/
theorem volumeBall_cayleyWeight_nat_eq [Infinite G] {S : Set G} (hs_fin : S.Finite)
    (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hgen : Subgroup.closure S = ⊤)
    (N : ℕ) :
    volumeBall (cayleyWeight S) 1 (N : ℝ) =
      (1 + (hs_fin.toFinset.card : ℝ)) * (Group.wordGrowth hs_fin.toFinset N : ℝ) := by
  classical
  have hfin := (isStandardWeightedGraph_cayleyWeight hs_fin h1 hs_symm hgen).finite_closedBall
    1 (N : ℝ)
  rw [volumeBall_eq_sum_finset hfin]
  have hset : hfin.toFinset = Group.wordBall hs_fin.toFinset N := by
    ext g
    rw [Set.Finite.mem_toFinset, closedBall_cayleyWeight_nat_eq_wordBall hs_fin h1 hs_symm hgen]
    rfl
  rw [hset, Finset.sum_congr rfl fun g _ ↦ vertexWeight_cayleyWeight hs_fin h1 g,
    Finset.sum_const, nsmul_eq_mul, Group.card_wordBall, mul_comm]

/-- Equivalence between polynomial volume growth `HasVolumeGrowth (cayleyWeight S) d` and
two-sided `N ^ d` bounds on `Group.wordGrowth hs_fin.toFinset N`. -/
theorem hasVolumeGrowth_cayleyWeight_iff_wordGrowth [Infinite G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) {d : ℝ} (hd : 0 < d) :
    HasVolumeGrowth (cayleyWeight S) d ↔
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ N : ℕ, 1 ≤ N →
        C₁ * (N : ℝ) ^ d ≤ (Group.wordGrowth hs_fin.toFinset N : ℝ) ∧
          (Group.wordGrowth hs_fin.toFinset N : ℝ) ≤ C₂ * (N : ℝ) ^ d := by
  have hcard_pos : 0 < (1 + (hs_fin.toFinset.card : ℝ)) := by positivity
  constructor
  · rintro ⟨_, C₁, C₂, hC₁, hC₂, hbd⟩
    refine ⟨C₁ / (1 + (hs_fin.toFinset.card : ℝ)),
      C₂ / (1 + (hs_fin.toFinset.card : ℝ)), div_pos hC₁ hcard_pos, div_pos hC₂ hcard_pos,
      fun N hN ↦ ?_⟩
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hv := hbd 1 (N : ℝ) hN1
    rw [volumeBall_cayleyWeight_nat_eq hs_fin h1 hs_symm hgen] at hv
    constructor
    · rw [div_mul_eq_mul_div, div_le_iff₀' hcard_pos]; exact hv.1
    · rw [div_mul_eq_mul_div, le_div_iff₀' hcard_pos]; exact hv.2
  · rintro ⟨C₁, C₂, hC₁, hC₂, hbd⟩
    refine ⟨hd, C₁ * (1 + (hs_fin.toFinset.card : ℝ)) * (1 / 2 : ℝ) ^ d,
      C₂ * (1 + (hs_fin.toFinset.card : ℝ)) * (2 : ℝ) ^ d, by positivity, by positivity,
      fun x r hr ↦ ?_⟩
    have hstd := isStandardWeightedGraph_cayleyWeight hs_fin h1 hs_symm hgen
    have hfin_r : (closedBall (cayleyWeight S) 1 r).Finite := hstd.finite_closedBall 1 r
    have hfin_ceil : (closedBall (cayleyWeight S) 1 ((Nat.floor r + 1 : ℕ) : ℝ)).Finite :=
      hstd.finite_closedBall 1 _
    have hfloor_ge1 : 1 ≤ Nat.floor r := Nat.le_floor (by simpa using hr)
    have hr_lt : r < (Nat.floor r + 1 : ℕ) := by
      push_cast; exact Nat.lt_floor_add_one r
    have hfloor_le : (Nat.floor r : ℝ) ≤ r := Nat.floor_le (by linarith)
    have hr_half : r / 2 ≤ (Nat.floor r : ℝ) := by
      have h1 : (Nat.floor r : ℝ) + 1 > r := by exact_mod_cast hr_lt
      have h2 : (1 : ℝ) ≤ Nat.floor r := by exact_mod_cast hfloor_ge1
      linarith
    have hceil_le : ((Nat.floor r + 1 : ℕ) : ℝ) ≤ 2 * r := by
      push_cast; linarith
    have hlow_nat := (hbd (Nat.floor r) hfloor_ge1).1
    have hhigh_nat := (hbd (Nat.floor r + 1) (by omega)).2
    rw [volumeBall_cayleyWeight_eq_one]
    have hmono1 : volumeBall (cayleyWeight S) 1 (Nat.floor r : ℝ) ≤
        volumeBall (cayleyWeight S) 1 r :=
      volumeBall_mono hstd.isWeightedGraph.nonneg hfloor_le hfin_r
    have hmono2 : volumeBall (cayleyWeight S) 1 r ≤
        volumeBall (cayleyWeight S) 1 ((Nat.floor r + 1 : ℕ) : ℝ) :=
      volumeBall_mono hstd.isWeightedGraph.nonneg hr_lt.le hfin_ceil
    rw [volumeBall_cayleyWeight_nat_eq hs_fin h1 hs_symm hgen] at hmono1 hmono2
    constructor
    · calc C₁ * (1 + (hs_fin.toFinset.card : ℝ)) * (1 / 2 : ℝ) ^ d * r ^ d
          = (1 + (hs_fin.toFinset.card : ℝ)) * (C₁ * ((1 / 2 : ℝ) ^ d * r ^ d)) := by ring
        _ = (1 + (hs_fin.toFinset.card : ℝ)) * (C₁ * (r / 2) ^ d) := by
            rw [← Real.mul_rpow (by norm_num) (by linarith), show (1 / 2 : ℝ) * r = r / 2 by ring]
        _ ≤ (1 + (hs_fin.toFinset.card : ℝ)) * (C₁ * (Nat.floor r : ℝ) ^ d) := by
            gcongr
        _ ≤ (1 + (hs_fin.toFinset.card : ℝ)) *
              (Group.wordGrowth hs_fin.toFinset (Nat.floor r) : ℝ) := by
            gcongr
        _ ≤ volumeBall (cayleyWeight S) 1 r := hmono1
    · calc volumeBall (cayleyWeight S) 1 r
          ≤ (1 + (hs_fin.toFinset.card : ℝ)) *
              (Group.wordGrowth hs_fin.toFinset (Nat.floor r + 1) : ℝ) := hmono2
        _ ≤ (1 + (hs_fin.toFinset.card : ℝ)) *
              (C₂ * ((Nat.floor r + 1 : ℕ) : ℝ) ^ d) := by
            gcongr
        _ ≤ (1 + (hs_fin.toFinset.card : ℝ)) * (C₂ * (2 * r) ^ d) := by
            gcongr
        _ = C₂ * (1 + (hs_fin.toFinset.card : ℝ)) * (2 : ℝ) ^ d * r ^ d := by
            rw [Real.mul_rpow (by norm_num) (by linarith)]; ring

end WordBallBridge

/-! ### Section 2: Return-Probability Asymptotics and Volume-Growth Equivalence -/

section ReturnAsymptoticsEquiv

/-- **Hebisch–Saloff-Coste return-probability decay**: polynomial volume growth `V(d)` on an
infinite lazy Cayley graph `(G, cayleyWeight S)` implies `P^N(1, 1) ≍ N^(-d/2)` for all
`N ≥ 1`. -/
@[megatheorem_corollary]
theorem hasPolynomialReturnDecay_cayleyWeight_of_hasVolumeGrowth {G : Type*} [Group G]
    [Infinite G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) {d : ℝ} (hvg : HasVolumeGrowth (cayleyWeight S) d) :
    HasPolynomialReturnDecay (cayleyWeight S) 1 d := by
  have hhkab := hebischSaloffCoste_cayleyWeight_satisfiesHKAlphaBeta hs_fin h1 hs_symm hgen hvg
  rcases hhkab.1 with ⟨_, c₁, c₂, c₃, c₄, hc₁, _, hc₃, _, hhk⟩
  rcases hvg with ⟨_, C₁, C₂, hC₁, hC₂, hvol⟩
  have hvw : vertexWeight (cayleyWeight S) 1 = 1 + (hs_fin.toFinset.card : ℝ) :=
    vertexWeight_cayleyWeight hs_fin h1 1
  have hvw_pos : 0 < vertexWeight (cayleyWeight S) 1 := by rw [hvw]; positivity
  refine ⟨c₁ * vertexWeight (cayleyWeight S) 1 / C₂, c₃ * vertexWeight (cayleyWeight S) 1 / C₁,
    by positivity, by positivity, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by positivity
  have hdist : graphDist (cayleyWeight S) 1 1 ≤ N := by simp
  have hpair := hhk 1 1 N hdist
  rw [subGaussianFactor_self (by norm_num) _ _ 1 N,
    subGaussianFactor_self (by norm_num) _ _ 1 N, mul_one, mul_one] at hpair
  have hsqrt1 : 1 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hvb := hvol 1 ((N : ℝ) ^ (1 / 2 : ℝ)) hsqrt1
  have hrpow_eq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ d = (N : ℝ) ^ (d / 2) := by
    rw [← Real.rpow_mul hN_pos.le]; ring_nf
  rw [hrpow_eq] at hvb
  have hvb_pos : 0 < volumeBall (cayleyWeight S) 1 ((N : ℝ) ^ (1 / 2 : ℝ)) :=
    lt_of_lt_of_le (mul_pos hC₁ (Real.rpow_pos_of_pos hN_pos _)) hvb.1
  have hmk_eq : markovKernelPow (cayleyWeight S) N 1 1 =
      heatKernel (cayleyWeight S) 1 1 N * vertexWeight (cayleyWeight S) 1 := by
    rw [heatKernel_def, div_mul_cancel₀ _ hvw_pos.ne']
  have hrpow_neg : (N : ℝ) ^ (-d / 2) = ((N : ℝ) ^ (d / 2))⁻¹ := by
    rw [show (-d / 2 : ℝ) = -(d / 2) by ring, Real.rpow_neg hN_pos.le]
  rw [hmk_eq, hrpow_neg]
  constructor
  · calc c₁ * vertexWeight (cayleyWeight S) 1 / C₂ * ((N : ℝ) ^ (d / 2))⁻¹
        = c₁ / (C₂ * (N : ℝ) ^ (d / 2)) * vertexWeight (cayleyWeight S) 1 := by ring
      _ ≤ c₁ / volumeBall (cayleyWeight S) 1 ((N : ℝ) ^ (1 / 2 : ℝ)) *
            vertexWeight (cayleyWeight S) 1 := by
          gcongr; exact hvb.2
      _ ≤ heatKernel (cayleyWeight S) 1 1 N * vertexWeight (cayleyWeight S) 1 := by
          gcongr; exact hpair.1
  · calc heatKernel (cayleyWeight S) 1 1 N * vertexWeight (cayleyWeight S) 1
        ≤ c₃ / volumeBall (cayleyWeight S) 1 ((N : ℝ) ^ (1 / 2 : ℝ)) *
            vertexWeight (cayleyWeight S) 1 := by
          gcongr; exact hpair.2
      _ ≤ c₃ / (C₁ * (N : ℝ) ^ (d / 2)) * vertexWeight (cayleyWeight S) 1 := by
          gcongr; exact hvb.1
      _ = c₃ * vertexWeight (cayleyWeight S) 1 / C₁ * ((N : ℝ) ^ (d / 2))⁻¹ := by ring

private lemma card_toFinset_pos_of_infinite {G : Type*} [Group G] [Infinite G] {S : Set G}
    (hs_fin : S.Finite) (hgen : Subgroup.closure S = ⊤) : 0 < hs_fin.toFinset.card := by
  by_contra h0
  have hemp : S = ∅ := by
    ext s
    simp [← hs_fin.mem_toFinset, Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)]
  have hbot : (⊤ : Subgroup G) = ⊥ := by rw [← hgen, hemp, Subgroup.closure_empty]
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  exact hx (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top x))

private lemma finite_support_markovOp_iterate {G : Type*} [Group G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S) :
    ∀ (n : ℕ) {f : G → ℝ}, {x : G | f x ≠ 0}.Finite →
      {x : G | (markovOp (cayleyWeight S))^[n] f x ≠ 0}.Finite
  | 0, _, hf => hf
  | n + 1, f, hf => by
    rw [Function.iterate_succ_apply']
    exact finite_support_markovOp_cayleyWeight hs_fin h1 hs_symm
      (finite_support_markovOp_iterate hs_fin h1 hs_symm n hf)

private lemma markovOp_iterate_eq {G : Type*} [Group G] [Infinite G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) :
    ∀ (n : ℕ) {f : G → ℝ}, {x : G | f x ≠ 0}.Finite → ∀ x : G,
      (markovOp (cayleyWeight S))^[n] f x =
        ∑' y : G, markovKernelPow (cayleyWeight S) n x y * f y
  | 0, f, _, x => by
    classical
    simp only [Function.iterate_zero_apply, markovKernelPow_zero]
    rw [tsum_eq_single x]
    · simp
    · intro y hy; simp [Ne.symm hy]
  | n + 1, f, hf, x => by
    classical
    have hstd := isStandardWeightedGraph_cayleyWeight hs_fin h1 hs_symm hgen
    let T := Group.symmUnitFinset hs_fin.toFinset
    have hmem : ∀ z : G, z ∉ T.image (x * ·) → markovKernel (cayleyWeight S) x z = 0 := by
      intro z hz
      have hnot : ¬ (x = z ∨ z⁻¹ * x ∈ S) := by
        rintro (rfl | h)
        · exact hz (Finset.mem_image.mpr ⟨1, Group.one_mem_symmUnitFinset _, mul_one x⟩)
        · refine hz (Finset.mem_image.mpr ⟨x⁻¹ * z, ?_, mul_inv_cancel_left x z⟩)
          rw [mem_symmUnitFinset_of_mem_toFinset hs_fin hs_symm]
          exact Or.inr (by simpa [mul_inv_rev] using hs_symm _ h)
      have hcw : cayleyWeight S x z = 0 := by rw [cayleyWeight_def]; simp only [hnot, ↓reduceIte]
      rw [markovKernel_def, hcw, zero_div]
    rw [Function.iterate_succ_apply', markovOp_def,
      tsum_eq_sum (s := T.image (x * ·)) (fun z hz ↦ by simp [hmem z hz])]
    have hinner : ∀ z : G, (markovOp (cayleyWeight S))^[n] f z =
        ∑ y ∈ hf.toFinset, markovKernelPow (cayleyWeight S) n z y * f y := fun z ↦ by
      rw [markovOp_iterate_eq hs_fin h1 hs_symm hgen n hf z]
      exact tsum_eq_sum fun y hy ↦ by
        have hfy : f y = 0 := by by_contra hne; exact hy (hf.mem_toFinset.mpr hne)
        simp [hfy]
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [tsum_eq_sum (s := hf.toFinset)]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [markovKernelPow_succ_left hstd.isWeightedGraph hstd.hasControlledWeights n x y,
        tsum_eq_sum (s := T.image (x * ·)) (fun z hz ↦ by simp [hmem z hz]), Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    · intro y hy
      have hfy : f y = 0 := by by_contra hne; exact hy (hf.mem_toFinset.mpr hne)
      simp [hfy]

private lemma cayleyL2Sq_markovOp_iterate_le {G : Type*} [Group G] [Infinite G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) (n : ℕ) {f : G → ℝ} (hf : {x : G | f x ≠ 0}.Finite) :
    cayleyL2Sq ((markovOp (cayleyWeight S))^[n] f) ≤
      markovKernelPow (cayleyWeight S) (2 * n) 1 1 * (cayleyL1Norm f) ^ 2 := by
  classical
  have hstd := isStandardWeightedGraph_cayleyWeight hs_fin h1 hs_symm hgen
  let F := hf.toFinset
  have hsup_fin : ∀ y : G, {x : G | markovKernelPow (cayleyWeight S) n y x ≠ 0}.Finite :=
    fun y ↦ finite_support_markovKernelPow hstd.isWeightedGraph hstd.hasControlledWeights n y
  let A : Finset G := F.biUnion fun y ↦ (hsup_fin y).toFinset
  have hP_zero : ∀ y ∈ F, ∀ x ∉ A, markovKernelPow (cayleyWeight S) n y x = 0 := by
    intro y hy x hx
    by_contra hne
    exact hx (Finset.mem_biUnion.mpr ⟨y, hy, (hsup_fin y).mem_toFinset.mpr hne⟩)
  have hPn_eq : ∀ x : G, (markovOp (cayleyWeight S))^[n] f x =
      ∑ y ∈ F, markovKernelPow (cayleyWeight S) n x y * f y := fun x ↦ by
    rw [markovOp_iterate_eq hs_fin h1 hs_symm hgen n hf x]
    exact tsum_eq_sum fun y hy ↦ by
      have hfy : f y = 0 := by by_contra hne; exact hy (hf.mem_toFinset.mpr hne)
      simp [hfy]
  have hPn_zero : ∀ x ∉ A, (markovOp (cayleyWeight S))^[n] f x = 0 := fun x hx ↦ by
    rw [hPn_eq x]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    rw [markovKernelPow_cayleyWeight_symm hs_fin h1 hs_symm hgen n x y, hP_zero y hy x hx, zero_mul]
  have hP2n_eq : ∀ y ∈ F, ∀ z ∈ F,
      ∑ x ∈ A, markovKernelPow (cayleyWeight S) n x y * markovKernelPow (cayleyWeight S) n x z =
        markovKernelPow (cayleyWeight S) (2 * n) y z := fun y hy z _ ↦ by
    rw [show 2 * n = n + n by omega,
      markovKernelPow_add hstd.isWeightedGraph hstd.hasControlledWeights n n y z,
      tsum_eq_sum (s := A)]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [markovKernelPow_cayleyWeight_symm hs_fin h1 hs_symm hgen n x y]
    · intro x hx
      rw [hP_zero y hy x hx, zero_mul]
  have hP2n_le : ∀ y ∈ F, ∀ z ∈ F,
      markovKernelPow (cayleyWeight S) (2 * n) y z ≤
        markovKernelPow (cayleyWeight S) (2 * n) 1 1 := fun y hy z hz ↦ by
    rw [← hP2n_eq y hy z hz]
    have hdiag : ∀ w ∈ F,
        ∑ x ∈ A, markovKernelPow (cayleyWeight S) n x w ^ 2 =
          markovKernelPow (cayleyWeight S) (2 * n) 1 1 := fun w hw ↦ by
      have hdiag1 := hP2n_eq w hw w hw
      simp_rw [← sq] at hdiag1
      rw [hdiag1, markovKernelPow_cayleyWeight_self hs_fin h1 (2 * n) w]
    calc ∑ x ∈ A, markovKernelPow (cayleyWeight S) n x y * markovKernelPow (cayleyWeight S) n x z
        ≤ ∑ x ∈ A, ((markovKernelPow (cayleyWeight S) n x y ^ 2 +
            markovKernelPow (cayleyWeight S) n x z ^ 2) / 2) :=
          Finset.sum_le_sum fun x _ ↦ by
            nlinarith [sq_nonneg (markovKernelPow (cayleyWeight S) n x y -
              markovKernelPow (cayleyWeight S) n x z)]
      _ = ((∑ x ∈ A, markovKernelPow (cayleyWeight S) n x y ^ 2) +
            (∑ x ∈ A, markovKernelPow (cayleyWeight S) n x z ^ 2)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = markovKernelPow (cayleyWeight S) (2 * n) 1 1 := by
          rw [hdiag y hy, hdiag z hz]; ring
  have hl1_eq : cayleyL1Norm f = ∑ y ∈ F, |f y| := by
    rw [cayleyL1Norm_def]
    exact tsum_eq_sum fun y hy ↦ by
      have hfy : f y = 0 := by by_contra hne; exact hy (hf.mem_toFinset.mpr hne)
      simp [hfy]
  have hl2_exp : cayleyL2Sq ((markovOp (cayleyWeight S))^[n] f) =
      ∑ y ∈ F, ∑ z ∈ F, f y * f z * markovKernelPow (cayleyWeight S) (2 * n) y z := by
    rw [cayleyL2Sq_eq_sum_of_subset hPn_zero]
    have hsq : ∀ x ∈ A, ((markovOp (cayleyWeight S))^[n] f x) ^ 2 =
        ∑ y ∈ F, ∑ z ∈ F,
          (f y * f z) * (markovKernelPow (cayleyWeight S) n x y *
            markovKernelPow (cayleyWeight S) n x z) := fun x _ ↦ by
      rw [hPn_eq x, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [← Finset.mul_sum, hP2n_eq y hy z hz]
  rw [hl2_exp, hl1_eq]
  calc ∑ y ∈ F, ∑ z ∈ F, f y * f z * markovKernelPow (cayleyWeight S) (2 * n) y z
      ≤ ∑ y ∈ F, ∑ z ∈ F, |f y| * |f z| * markovKernelPow (cayleyWeight S) (2 * n) 1 1 := by
        refine Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun z hz ↦ ?_
        have hPnn : 0 ≤ markovKernelPow (cayleyWeight S) (2 * n) y z :=
          markovKernelPow_nonneg hstd.isWeightedGraph (2 * n) y z
        calc f y * f z * markovKernelPow (cayleyWeight S) (2 * n) y z
            ≤ |f y * f z| * markovKernelPow (cayleyWeight S) (2 * n) y z :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hPnn
          _ = |f y| * |f z| * markovKernelPow (cayleyWeight S) (2 * n) y z := by rw [abs_mul]
          _ ≤ |f y| * |f z| * markovKernelPow (cayleyWeight S) (2 * n) 1 1 :=
              mul_le_mul_of_nonneg_left (hP2n_le y hy z hz)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = markovKernelPow (cayleyWeight S) (2 * n) 1 1 * (∑ y ∈ F, |f y|) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ by ring

private lemma markovOp_selfAdj {G : Type*} [Group G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {f g : G → ℝ} (hf : {x : G | f x ≠ 0}.Finite) (hg : {x : G | g x ≠ 0}.Finite) :
    ∑' x : G, f x * markovOp (cayleyWeight S) g x =
      ∑' x : G, markovOp (cayleyWeight S) f x * g x := by
  classical
  let T := Group.symmUnitFinset hs_fin.toFinset
  let U : Finset G := hf.toFinset ∪ hg.toFinset
  let A : Finset G := U.biUnion fun y ↦ T.image (fun t ↦ y * t⁻¹)
  have hf_zero : ∀ x ∉ A, f x = 0 := fun x hx ↦ by
    by_contra hne
    exact hx (Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_left _ (hf.mem_toFinset.mpr hne),
      Finset.mem_image.mpr ⟨1, Group.one_mem_symmUnitFinset _, by simp⟩⟩)
  have hg_zero : ∀ x ∉ A, g x = 0 := fun x hx ↦ by
    by_contra hne
    exact hx (Finset.mem_biUnion.mpr ⟨x, Finset.mem_union_right _ (hg.mem_toFinset.mpr hne),
      Finset.mem_image.mpr ⟨1, Group.one_mem_symmUnitFinset _, by simp⟩⟩)
  have hT_inv : ∀ t : G, t ∈ T ↔ t⁻¹ ∈ T := fun t ↦ by
    simp only [T, mem_symmUnitFinset_of_mem_toFinset hs_fin hs_symm]
    constructor
    · rintro (rfl | h)
      · exact Or.inl inv_one
      · exact Or.inr (hs_symm t h)
    · rintro (h | h)
      · exact Or.inl (inv_eq_one.mp h)
      · exact Or.inr (by simpa using hs_symm t⁻¹ h)
  rw [tsum_eq_sum (s := A) (fun x hx ↦ by simp [hf_zero x hx]),
    tsum_eq_sum (s := A) (fun x hx ↦ by simp [hg_zero x hx])]
  simp_rw [markovOp_cayleyWeight_eq_avg hs_fin h1 hs_symm]
  have hL : ∑ x ∈ A, f x * ((T.card : ℝ)⁻¹ * ∑ t ∈ T, g (x * t)) =
      (T.card : ℝ)⁻¹ * ∑ t ∈ T, ∑' x : G, f x * g (x * t) := by
    have h1' : ∑ x ∈ A, f x * ((T.card : ℝ)⁻¹ * ∑ t ∈ T, g (x * t)) =
        (T.card : ℝ)⁻¹ * ∑ t ∈ T, ∑ x ∈ A, f x * g (x * t) := by
      calc ∑ x ∈ A, f x * ((T.card : ℝ)⁻¹ * ∑ t ∈ T, g (x * t))
          = ∑ x ∈ A, ∑ t ∈ T, (T.card : ℝ)⁻¹ * (f x * g (x * t)) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ ↦ by ring
        _ = ∑ t ∈ T, ∑ x ∈ A, (T.card : ℝ)⁻¹ * (f x * g (x * t)) := Finset.sum_comm
        _ = (T.card : ℝ)⁻¹ * ∑ t ∈ T, ∑ x ∈ A, f x * g (x * t) := by
            simp_rw [← Finset.mul_sum]
    rw [h1']
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact (tsum_eq_sum fun x hx ↦ by simp [hf_zero x hx]).symm
  have hR : ∑ x ∈ A, ((T.card : ℝ)⁻¹ * ∑ t ∈ T, f (x * t)) * g x =
      (T.card : ℝ)⁻¹ * ∑ t ∈ T, ∑' y : G, f (y * t) * g y := by
    have h1' : ∑ x ∈ A, ((T.card : ℝ)⁻¹ * ∑ t ∈ T, f (x * t)) * g x =
        (T.card : ℝ)⁻¹ * ∑ t ∈ T, ∑ x ∈ A, f (x * t) * g x := by
      calc ∑ x ∈ A, ((T.card : ℝ)⁻¹ * ∑ t ∈ T, f (x * t)) * g x
          = ∑ x ∈ A, ∑ t ∈ T, (T.card : ℝ)⁻¹ * (f (x * t) * g x) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun t _ ↦ by ring
        _ = ∑ t ∈ T, ∑ x ∈ A, (T.card : ℝ)⁻¹ * (f (x * t) * g x) := Finset.sum_comm
        _ = (T.card : ℝ)⁻¹ * ∑ t ∈ T, ∑ x ∈ A, f (x * t) * g x := by
            simp_rw [← Finset.mul_sum]
    rw [h1']
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact (tsum_eq_sum fun x hx ↦ by simp [hg_zero x hx]).symm
  rw [hL, hR]
  congr 1
  refine Finset.sum_equiv (Equiv.inv G) (fun t ↦ hT_inv t) fun t _ ↦ ?_
  rw [← (Equiv.mulRight t⁻¹).tsum_eq (fun x ↦ f x * g (x * t))]
  refine tsum_congr fun y ↦ ?_
  simp only [Equiv.coe_mulRight, Equiv.inv_apply, inv_mul_cancel_right]

private lemma cayleyL2Sq_markovOp_drop_anti {G : Type*} [Group G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {g : G → ℝ} (hg : {x : G | g x ≠ 0}.Finite) :
    cayleyL2Sq (markovOp (cayleyWeight S) g) -
        cayleyL2Sq (markovOp (cayleyWeight S) (markovOp (cayleyWeight S) g)) ≤
      cayleyL2Sq g - cayleyL2Sq (markovOp (cayleyWeight S) g) := by
  classical
  let Pg := markovOp (cayleyWeight S) g
  let P2g := markovOp (cayleyWeight S) Pg
  have hPg : {x : G | Pg x ≠ 0}.Finite := finite_support_markovOp_cayleyWeight hs_fin h1 hs_symm hg
  have hP2g : {x : G | P2g x ≠ 0}.Finite :=
    finite_support_markovOp_cayleyWeight hs_fin h1 hs_symm hPg
  let A : Finset G := hg.toFinset ∪ hPg.toFinset ∪ hP2g.toFinset
  have hg0 : ∀ x ∉ A, g x = 0 := fun x hx ↦ by
    by_contra hne
    exact hx (Finset.mem_union_left _ (Finset.mem_union_left _ (hg.mem_toFinset.mpr hne)))
  have hP2g0 : ∀ x ∉ A, P2g x = 0 := fun x hx ↦ by
    by_contra hne; exact hx (Finset.mem_union_right _ (hP2g.mem_toFinset.mpr hne))
  have hinner : ∑ x ∈ A, g x * P2g x = cayleyL2Sq Pg := by
    have h1' : ∑ x ∈ A, g x * P2g x = ∑' x : G, g x * P2g x :=
      (tsum_eq_sum fun x hx ↦ by simp [hg0 x hx]).symm
    rw [h1', markovOp_selfAdj hs_fin h1 hs_symm hg hPg, cayleyL2Sq_def]
    exact tsum_congr fun x ↦ (sq (Pg x)).symm
  have hnonneg : 0 ≤ ∑ x ∈ A, (g x - P2g x) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ x ∈ A, (g x - P2g x) ^ 2 = cayleyL2Sq g - 2 * cayleyL2Sq Pg + cayleyL2Sq P2g := by
    have hpt : ∀ x : G, (g x - P2g x) ^ 2 = g x ^ 2 - 2 * (g x * P2g x) + P2g x ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← cayleyL2Sq_eq_sum_of_subset hg0, ← cayleyL2Sq_eq_sum_of_subset hP2g0, hinner]
  linarith

private lemma cayleyL2Sq_sub_markovOp_iterate_le {G : Type*} [Group G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (n : ℕ) {f : G → ℝ} (hf : {x : G | f x ≠ 0}.Finite) :
    cayleyL2Sq f - cayleyL2Sq ((markovOp (cayleyWeight S))^[n] f) ≤
      (n : ℝ) * (cayleyL2Sq f - cayleyL2Sq (markovOp (cayleyWeight S) f)) := by
  have hstep : ∀ k : ℕ,
      cayleyL2Sq ((markovOp (cayleyWeight S))^[k] f) -
          cayleyL2Sq ((markovOp (cayleyWeight S))^[k + 1] f) ≤
        cayleyL2Sq f - cayleyL2Sq (markovOp (cayleyWeight S) f) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (cayleyL2Sq_markovOp_drop_anti hs_fin h1 hs_symm
        (finite_support_markovOp_iterate hs_fin h1 hs_symm k hf)).trans ih
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := hstep n
    push_cast
    linarith

private lemma cayleyL2Sq_le_cayleyL1Norm_sq {G : Type*} {f : G → ℝ}
    (hf : {x : G | f x ≠ 0}.Finite) :
    cayleyL2Sq f ≤ (cayleyL1Norm f) ^ 2 := by
  classical
  let F := hf.toFinset
  have hf0 : ∀ x ∉ F, f x = 0 := fun x hx ↦ by
    by_contra hne; exact hx (hf.mem_toFinset.mpr hne)
  rw [cayleyL2Sq_eq_sum_of_subset hf0, cayleyL1Norm_def,
    tsum_eq_sum (s := F) (fun x hx ↦ by simp [hf0 x hx])]
  calc ∑ x ∈ F, f x ^ 2
      = ∑ x ∈ F, |f x| * |f x| := Finset.sum_congr rfl fun x _ ↦ by rw [← sq, sq_abs]
    _ ≤ ∑ x ∈ F, |f x| * ∑ y ∈ F, |f y| :=
        Finset.sum_le_sum fun x hx ↦
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun y ↦ |f y|) (fun _ _ ↦ abs_nonneg _) hx) (abs_nonneg _)
    _ = (∑ x ∈ F, |f x|) ^ 2 := by rw [← Finset.sum_mul, sq]

private lemma discrete_nash_of_return_upper {G : Type*} [Group G] [Infinite G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) {d c₂ : ℝ} (hd : 0 < d) (hc₂ : 0 < c₂)
    (hup : ∀ N : ℕ, 1 ≤ N → markovKernelPow (cayleyWeight S) N 1 1 ≤ c₂ * (N : ℝ) ^ (-d / 2)) :
    ∃ C_N : ℝ, 0 < C_N ∧ ∀ f : G → ℝ, {x : G | f x ≠ 0}.Finite → 0 < cayleyL2Sq f →
      (cayleyL2Sq f) ^ (1 + 2 / d) ≤
        C_N * cayleyDirichlet hs_fin.toFinset f * (cayleyL1Norm f) ^ (4 / d) := by
  let c₂' : ℝ := c₂ * (2 : ℝ) ^ (-d / 2)
  have hc₂' : 0 < c₂' := by positivity
  let C₀ : ℝ := max c₂' (1 / 2)
  have hC₀_ge_half : (1 / 2 : ℝ) ≤ C₀ := le_max_right _ _
  have hC₀_ge_c2 : c₂' ≤ C₀ := le_max_left _ _
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) hC₀_ge_half
  refine ⟨8 * (2 * C₀) ^ (2 / d), by positivity, fun f hf hl2_pos ↦ ?_⟩
  have hl2_le_l1 : cayleyL2Sq f ≤ (cayleyL1Norm f) ^ 2 := cayleyL2Sq_le_cayleyL1Norm_sq hf
  have hl1_nn : 0 ≤ cayleyL1Norm f := by
    rw [cayleyL1Norm_def]; exact tsum_nonneg fun _ ↦ abs_nonneg _
  have hratio_ge1 : (1 : ℝ) ≤ 2 * C₀ * (cayleyL1Norm f) ^ 2 / cayleyL2Sq f := by
    rw [one_le_div hl2_pos]
    nlinarith
  let t : ℝ := (2 * C₀ * (cayleyL1Norm f) ^ 2 / cayleyL2Sq f) ^ (2 / d)
  have ht_ge1 : 1 ≤ t := Real.one_le_rpow hratio_ge1 (by positivity)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  let n : ℕ := Nat.ceil t
  have hn_ge_t : t ≤ (n : ℝ) := Nat.le_ceil t
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le ht_pos hn_ge_t
    exact_mod_cast this
  have hn_le_2t : (n : ℝ) ≤ 2 * t := by
    have := Nat.ceil_lt_add_one ht_pos.le
    linarith
  have hP2n_le : markovKernelPow (cayleyWeight S) (2 * n) 1 1 ≤ c₂' * (n : ℝ) ^ (-d / 2) := by
    have h2n : 1 ≤ 2 * n := by omega
    have h := hup (2 * n) h2n
    have hrpow : ((2 * n : ℕ) : ℝ) ^ (-d / 2) = (2 : ℝ) ^ (-d / 2) * (n : ℝ) ^ (-d / 2) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    rw [hrpow] at h
    dsimp only [c₂']
    linarith
  have hPn_le : cayleyL2Sq ((markovOp (cayleyWeight S))^[n] f) ≤ cayleyL2Sq f / 2 := by
    have hpow_anti : (n : ℝ) ^ (-d / 2) ≤ t ^ (-d / 2) := by
      rw [show (-d / 2 : ℝ) = -(d / 2) by ring, Real.rpow_neg (Nat.cast_nonneg n),
        Real.rpow_neg ht_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _)
        (Real.rpow_le_rpow ht_pos.le hn_ge_t (by positivity))
    have ht_pow : t ^ (-d / 2) = cayleyL2Sq f / (2 * C₀ * (cayleyL1Norm f) ^ 2) := by
      dsimp only [t]
      rw [← Real.rpow_mul (by positivity),
        show (2 / d) * (-d / 2) = (-1 : ℝ) by field_simp [hd.ne'],
        Real.rpow_neg_one, inv_div]
    calc cayleyL2Sq ((markovOp (cayleyWeight S))^[n] f)
        ≤ markovKernelPow (cayleyWeight S) (2 * n) 1 1 * (cayleyL1Norm f) ^ 2 :=
          cayleyL2Sq_markovOp_iterate_le hs_fin h1 hs_symm hgen n hf
      _ ≤ (c₂' * (n : ℝ) ^ (-d / 2)) * (cayleyL1Norm f) ^ 2 :=
          mul_le_mul_of_nonneg_right hP2n_le (sq_nonneg _)
      _ ≤ (C₀ * t ^ (-d / 2)) * (cayleyL1Norm f) ^ 2 := by
          have h1' : c₂' * (n : ℝ) ^ (-d / 2) ≤ C₀ * t ^ (-d / 2) :=
            mul_le_mul hC₀_ge_c2 hpow_anti (Real.rpow_nonneg (Nat.cast_nonneg n) _) hC₀_pos.le
          exact mul_le_mul_of_nonneg_right h1' (sq_nonneg _)
      _ = cayleyL2Sq f / 2 := by
          rw [ht_pow]
          have hl1_ne : cayleyL1Norm f ≠ 0 := by
            intro h; have : cayleyL2Sq f ≤ 0 := by simpa [h] using hl2_le_l1
            linarith
          field_simp [hC₀_pos.ne', hl1_ne]
  have hdir_nn : 0 ≤ cayleyDirichlet hs_fin.toFinset f := by
    rw [cayleyDirichlet_def]
    exact tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdrop_le : cayleyL2Sq f - cayleyL2Sq (markovOp (cayleyWeight S) f) ≤
      2 * cayleyDirichlet hs_fin.toFinset f := by
    have h := cayleyL2Sq_sub_markovOp_le_cayleyDirichlet hs_fin h1 hs_symm hf
    have hfrac : 2 / (1 + (hs_fin.toFinset.card : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) hs_fin.toFinset.card]
    exact h.trans (mul_le_mul_of_nonneg_right hfrac hdir_nn)
  have hl2_le_8t : cayleyL2Sq f ≤ 8 * t * cayleyDirichlet hs_fin.toFinset f := by
    have h1' := cayleyL2Sq_sub_markovOp_iterate_le hs_fin h1 hs_symm n hf
    have h2' : (n : ℝ) * (cayleyL2Sq f - cayleyL2Sq (markovOp (cayleyWeight S) f)) ≤
        (2 * t) * (2 * cayleyDirichlet hs_fin.toFinset f) := by
      have hdrop_nn : 0 ≤ cayleyL2Sq f - cayleyL2Sq (markovOp (cayleyWeight S) f) := by
        have := cayleyDirichlet_le_cayleyL2Sq_sub_markovOp hs_fin h1 hs_symm hf
        exact le_trans (mul_nonneg (by positivity) hdir_nn) this
      exact mul_le_mul hn_le_2t hdrop_le hdrop_nn (by positivity)
    linarith
  have ht_exp : t = (2 * C₀) ^ (2 / d) * (cayleyL1Norm f) ^ (4 / d) / (cayleyL2Sq f) ^ (2 / d) := by
    dsimp only [t]
    rw [Real.div_rpow (by positivity) hl2_pos.le,
      Real.mul_rpow (by positivity) (sq_nonneg _),
      show ((cayleyL1Norm f) ^ 2) ^ (2 / d) = (cayleyL1Norm f) ^ (4 / d) by
        rw [← Real.rpow_natCast (cayleyL1Norm f) 2, ← Real.rpow_mul hl1_nn]
        congr 1; norm_num; ring]
  have hmul := mul_le_mul_of_nonneg_right hl2_le_8t (Real.rpow_pos_of_pos hl2_pos (2 / d)).le
  rw [show cayleyL2Sq f * (cayleyL2Sq f) ^ (2 / d) = (cayleyL2Sq f) ^ (1 + 2 / d) by
    rw [Real.rpow_add hl2_pos, Real.rpow_one]] at hmul
  refine hmul.trans_eq ?_
  rw [ht_exp]
  field_simp [(Real.rpow_pos_of_pos hl2_pos (2 / d)).ne']

private lemma wordGrowth_lower_of_returnUpper {G : Type*} [Group G] [Infinite G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) {d c₂ : ℝ} (hd : 0 < d) (hc₂ : 0 < c₂)
    (hup : ∀ N : ℕ, 1 ≤ N → markovKernelPow (cayleyWeight S) N 1 1 ≤ c₂ * (N : ℝ) ^ (-d / 2)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ N : ℕ, 1 ≤ N →
      C₁ * (N : ℝ) ^ d ≤ (Group.wordGrowth hs_fin.toFinset N : ℝ) := by
  classical
  obtain ⟨C_N, hCN_pos, hNash⟩ := discrete_nash_of_return_upper hs_fin h1 hs_symm hgen hd hc₂ hup
  let S_f := hs_fin.toFinset
  have hDpos : (0 : ℝ) < (S_f.card : ℝ) := by
    exact_mod_cast card_toFinset_pos_of_infinite hs_fin hgen
  let b : ℕ → ℝ := fun k ↦ (Group.wordGrowth S_f (2 ^ k) : ℝ) / ((2 ^ k : ℕ) : ℝ) ^ d
  have hb_pos : ∀ k : ℕ, 0 < b k := fun k ↦ by
    dsimp only [b]
    have hV : (0 : ℝ) < (Group.wordGrowth S_f (2 ^ k) : ℝ) := by
      exact_mod_cast Group.wordGrowth_pos S_f (2 ^ k)
    have h2 : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    exact div_pos hV (Real.rpow_pos_of_pos h2 d)
  let K : ℝ := max 1 (C_N * (S_f.card : ℝ) * (2 : ℝ) ^ (d + 4 + 4 / d))
  have hK_ge1 : 1 ≤ K := le_max_left _ _
  have hK_ge_rhs : C_N * (S_f.card : ℝ) * (2 : ℝ) ^ (d + 4 + 4 / d) ≤ K := le_max_right _ _
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  have hstep_b : ∀ k : ℕ, b k ^ (1 + 2 / d) ≤ K * b (k + 1) ^ (1 + 4 / d) := fun k ↦ by
    let R' : ℕ := 2 ^ k
    let R : ℕ := 2 ^ (k + 1)
    have hR_eq : R = 2 * R' := by dsimp only [R, R']; ring
    have hR'_pos : (0 : ℝ) < (R' : ℝ) := by positivity
    have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    let f : G → ℝ := fun x ↦ ∑ j ∈ Finset.range R, if x ∈ Group.wordBall S_f j then 1 else 0
    have hf_nn : ∀ x : G, 0 ≤ f x := fun x ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hf_out : ∀ x ∉ Group.wordBall S_f R, f x = 0 := fun x hx ↦
      Finset.sum_eq_zero fun j hj ↦ by
        have hnot : x ∉ Group.wordBall S_f j := fun hmem ↦
          hx (Group.wordBall_mono (Nat.le_of_lt (Finset.mem_range.mp hj)) hmem)
        simp [hnot]
    have hf_fin : {x : G | f x ≠ 0}.Finite :=
      (Group.wordBall S_f R).finite_toSet.subset fun x hx ↦ by
        by_contra hnot; exact hx (hf_out x hnot)
    have hl2_lb : (R' : ℝ) ^ 2 * (Group.wordGrowth S_f R' : ℝ) ≤ cayleyL2Sq f := by
      rw [cayleyL2Sq_eq_sum_of_subset hf_out]
      have hsub : Group.wordBall S_f R' ⊆ Group.wordBall S_f R :=
        Group.wordBall_mono (by omega)
      have hpt : ∀ x ∈ Group.wordBall S_f R', (R' : ℝ) ≤ f x := fun x hx ↦ by
        have hIco_sub : Finset.Ico R' R ⊆ Finset.range R := fun j hj ↦
          Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
        calc (R' : ℝ)
            = ((R - R' : ℕ) : ℝ) := by congr 1; omega
          _ = ∑ _j ∈ Finset.Ico R' R, (1 : ℝ) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          _ = ∑ j ∈ Finset.Ico R' R, (if x ∈ Group.wordBall S_f j then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun j hj ↦ by
                have hmem : x ∈ Group.wordBall S_f j :=
                  Group.wordBall_mono (Finset.mem_Ico.mp hj).1 hx
                simp only [hmem, ↓reduceIte]
          _ ≤ f x := Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun _ _ _ ↦ by
              split_ifs <;> norm_num
      calc (R' : ℝ) ^ 2 * (Group.wordGrowth S_f R' : ℝ)
          = ∑ _x ∈ Group.wordBall S_f R', (R' : ℝ) ^ 2 := by
            rw [Finset.sum_const, Group.card_wordBall, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ Group.wordBall S_f R', f x ^ 2 :=
            Finset.sum_le_sum fun x hx ↦ pow_le_pow_left₀ hR'_pos.le (hpt x hx) 2
        _ ≤ ∑ x ∈ Group.wordBall S_f R, f x ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hl2_pos : 0 < cayleyL2Sq f := by
      have hVpos : (0 : ℝ) < (Group.wordGrowth S_f R' : ℝ) := by
        exact_mod_cast Group.wordGrowth_pos S_f R'
      exact lt_of_lt_of_le (by positivity) hl2_lb
    have hl1_ub : cayleyL1Norm f ≤ (R : ℝ) * (Group.wordGrowth S_f R : ℝ) := by
      rw [cayleyL1Norm_def,
        tsum_eq_sum (s := Group.wordBall S_f R) (fun x hx ↦ by simp [hf_out x hx])]
      have hpt : ∀ x : G, |f x| ≤ (R : ℝ) := fun x ↦ by
        rw [abs_of_nonneg (hf_nn x)]
        calc f x
            ≤ ∑ _j ∈ Finset.range R, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
          _ = (R : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      calc ∑ x ∈ Group.wordBall S_f R, |f x|
          ≤ ∑ _x ∈ Group.wordBall S_f R, (R : ℝ) := Finset.sum_le_sum fun x _ ↦ hpt x
        _ = (R : ℝ) * (Group.wordGrowth S_f R : ℝ) := by
            rw [Finset.sum_const, Group.card_wordBall, nsmul_eq_mul, mul_comm]
    have hstep_ball : ∀ (j : ℕ) (x s : G), s ∈ S_f →
        x ∈ Group.wordBall S_f j → x * s ∈ Group.wordBall S_f (j + 1) := by
      intro j x s hs hx
      rw [Group.wordBall_add, Group.wordBall_one]
      exact Finset.mem_mul.mpr ⟨x, hx, s, Group.subset_symmUnitFinset S_f hs, rfl⟩
    have hdir_ub : cayleyDirichlet S_f f ≤ (S_f.card : ℝ) * (Group.wordGrowth S_f R : ℝ) := by
      have hlip : ∀ (x s : G), s ∈ S_f → f x - f (x * s) ≤ 1 := fun x s hs ↦ by
        have hR1 : R = (R - 1) + 1 := by
          have : 0 < R := by positivity
          omega
        have hsplit : f x = (∑ j ∈ Finset.range (R - 1),
              if x ∈ Group.wordBall S_f j then (1 : ℝ) else 0) +
            (if x ∈ Group.wordBall S_f (R - 1) then 1 else 0) := by
          dsimp only [f]
          conv_lhs => rw [hR1]
          rw [Finset.sum_range_succ]
        have hshift : ∑ j ∈ Finset.range (R - 1),
              (if x ∈ Group.wordBall S_f j then (1 : ℝ) else 0) ≤ f (x * s) := by
          calc ∑ j ∈ Finset.range (R - 1),
                (if x ∈ Group.wordBall S_f j then (1 : ℝ) else 0)
              ≤ ∑ j ∈ Finset.range (R - 1),
                  (if x * s ∈ Group.wordBall S_f (j + 1) then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun j _ ↦ by
                  by_cases hx : x ∈ Group.wordBall S_f j
                  · have hxs := hstep_ball j x s hs hx
                    simp only [hx, hxs, ↓reduceIte, le_refl]
                  · simp only [hx, ↓reduceIte]; split_ifs <;> norm_num
            _ ≤ (∑ j ∈ Finset.range (R - 1),
                  (if x * s ∈ Group.wordBall S_f (j + 1) then (1 : ℝ) else 0)) +
                (if x * s ∈ Group.wordBall S_f 0 then (1 : ℝ) else 0) := by
                have : (0 : ℝ) ≤ if x * s ∈ Group.wordBall S_f 0 then 1 else 0 := by
                  split_ifs <;> norm_num
                linarith
            _ = f (x * s) := by
                dsimp only [f]
                conv_rhs => rw [hR1]
                rw [Finset.sum_range_succ']
        have hlast : (if x ∈ Group.wordBall S_f (R - 1) then (1 : ℝ) else 0) ≤ 1 := by
          split_ifs <;> norm_num
        linarith
      have hzero_out : ∀ x ∉ Group.wordBall S_f R, ∀ s ∈ S_f, (f x - f (x * s)) ^ 2 = 0 := by
        intro x hx s hs
        have hfx : f x = 0 := hf_out x hx
        have hfxs : f (x * s) = 0 := Finset.sum_eq_zero fun j hj ↦ by
          have hnot : x * s ∉ Group.wordBall S_f j := fun hmem ↦ by
            have hsinv : s⁻¹ ∈ S_f :=
              hs_fin.mem_toFinset.mpr (hs_symm s (hs_fin.mem_toFinset.mp hs))
            have hx_in : x ∈ Group.wordBall S_f (j + 1) := by
              simpa [mul_assoc] using hstep_ball j (x * s) s⁻¹ hsinv hmem
            exact hx (Group.wordBall_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) hx_in)
          simp [hnot]
        simp [hfx, hfxs]
      rw [cayleyDirichlet_def,
        tsum_eq_sum (s := Group.wordBall S_f R) (fun x hx ↦ Finset.sum_eq_zero (hzero_out x hx))]
      calc ∑ x ∈ Group.wordBall S_f R, ∑ s ∈ S_f, (f x - f (x * s)) ^ 2
          ≤ ∑ _x ∈ Group.wordBall S_f R, ∑ _s ∈ S_f, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
            have h1' : f x - f (x * s) ≤ 1 := hlip x s hs
            have hsinv : s⁻¹ ∈ S_f :=
              hs_fin.mem_toFinset.mpr (hs_symm s (hs_fin.mem_toFinset.mp hs))
            have h2' : f (x * s) - f x ≤ 1 := by simpa [mul_assoc] using hlip (x * s) s⁻¹ hsinv
            nlinarith
        _ = (S_f.card : ℝ) * (Group.wordGrowth S_f R : ℝ) := by
            simp only [Finset.sum_const, Group.card_wordBall, nsmul_eq_mul, mul_one]; ring
    have hnash := hNash f hf_fin hl2_pos
    have hV_R'_eq : (Group.wordGrowth S_f R' : ℝ) = b k * (R' : ℝ) ^ d := by
      dsimp only [b, R']
      exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR'_pos d).ne').symm
    have hV_R_eq : (Group.wordGrowth S_f R : ℝ) = b (k + 1) * (R : ℝ) ^ d := by
      dsimp only [b, R]
      exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR_pos d).ne').symm
    have hE_lhs : ((R' : ℝ) ^ 2 * (Group.wordGrowth S_f R' : ℝ)) ^ (1 + 2 / d) =
        b k ^ (1 + 2 / d) * (R' : ℝ) ^ (d + 4 + 4 / d) := by
      rw [hV_R'_eq, show (R' : ℝ) ^ 2 * (b k * (R' : ℝ) ^ d) = b k * (R' : ℝ) ^ (d + 2) by
        rw [Real.rpow_add hR'_pos, show (R' : ℝ) ^ (2 : ℝ) = (R' : ℝ) ^ (2 : ℕ) by
          exact_mod_cast Real.rpow_natCast (R' : ℝ) 2]; ring]
      rw [Real.mul_rpow (hb_pos k).le (Real.rpow_nonneg hR'_pos.le _),
        ← Real.rpow_mul hR'_pos.le]
      congr 2
      field_simp [hd.ne']
      ring
    have hE_rhs : C_N * ((S_f.card : ℝ) * (Group.wordGrowth S_f R : ℝ)) *
        ((R : ℝ) * (Group.wordGrowth S_f R : ℝ)) ^ (4 / d) =
        C_N * (S_f.card : ℝ) * (2 : ℝ) ^ (d + 4 + 4 / d) *
          b (k + 1) ^ (1 + 4 / d) * (R' : ℝ) ^ (d + 4 + 4 / d) := by
      rw [hV_R_eq,
        show (R : ℝ) * (b (k + 1) * (R : ℝ) ^ d) = b (k + 1) * (R : ℝ) ^ (d + 1) by
          rw [Real.rpow_add hR_pos, Real.rpow_one]; ring,
        Real.mul_rpow (hb_pos (k + 1)).le (Real.rpow_nonneg hR_pos.le _),
        ← Real.rpow_mul hR_pos.le]
      have hR_split : (R : ℝ) ^ (d + 4 + 4 / d) =
          (2 : ℝ) ^ (d + 4 + 4 / d) * (R' : ℝ) ^ (d + 4 + 4 / d) := by
        rw [show (R : ℝ) = 2 * (R' : ℝ) by exact_mod_cast hR_eq,
          Real.mul_rpow (by norm_num) hR'_pos.le]
      have hb_pow : b (k + 1) * b (k + 1) ^ (4 / d) = b (k + 1) ^ (1 + 4 / d) := by
        rw [Real.rpow_add (hb_pos (k + 1)), Real.rpow_one]
      have hR_pow : (R : ℝ) ^ d * (R : ℝ) ^ ((d + 1) * (4 / d)) =
          (R : ℝ) ^ (d + 4 + 4 / d) := by
        rw [← Real.rpow_add hR_pos]
        congr 1
        field_simp [hd.ne']
        ring
      calc C_N * ((S_f.card : ℝ) * (b (k + 1) * (R : ℝ) ^ d)) *
              (b (k + 1) ^ (4 / d) * (R : ℝ) ^ ((d + 1) * (4 / d)))
          = C_N * (S_f.card : ℝ) * (b (k + 1) * b (k + 1) ^ (4 / d)) *
              ((R : ℝ) ^ d * (R : ℝ) ^ ((d + 1) * (4 / d))) := by ring
        _ = C_N * (S_f.card : ℝ) * b (k + 1) ^ (1 + 4 / d) * (R : ℝ) ^ (d + 4 + 4 / d) := by
            rw [hb_pow, hR_pow]
        _ = C_N * (S_f.card : ℝ) * (2 : ℝ) ^ (d + 4 + 4 / d) *
              b (k + 1) ^ (1 + 4 / d) * (R' : ℝ) ^ (d + 4 + 4 / d) := by
            rw [hR_split]; ring
    have hcomb : b k ^ (1 + 2 / d) * (R' : ℝ) ^ (d + 4 + 4 / d) ≤
        K * b (k + 1) ^ (1 + 4 / d) * (R' : ℝ) ^ (d + 4 + 4 / d) := by
      have hl1_nn : 0 ≤ cayleyL1Norm f := by
        rw [cayleyL1Norm_def]; exact tsum_nonneg fun _ ↦ abs_nonneg _
      calc b k ^ (1 + 2 / d) * (R' : ℝ) ^ (d + 4 + 4 / d)
          = ((R' : ℝ) ^ 2 * (Group.wordGrowth S_f R' : ℝ)) ^ (1 + 2 / d) := hE_lhs.symm
        _ ≤ (cayleyL2Sq f) ^ (1 + 2 / d) :=
            Real.rpow_le_rpow (by positivity) hl2_lb (by positivity)
        _ ≤ C_N * cayleyDirichlet S_f f * (cayleyL1Norm f) ^ (4 / d) := hnash
        _ ≤ C_N * ((S_f.card : ℝ) * (Group.wordGrowth S_f R : ℝ)) *
              ((R : ℝ) * (Group.wordGrowth S_f R : ℝ)) ^ (4 / d) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hdir_ub hCN_pos.le)
              (Real.rpow_le_rpow hl1_nn hl1_ub (by positivity))
              (Real.rpow_nonneg hl1_nn _)
              (mul_nonneg hCN_pos.le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        _ = C_N * (S_f.card : ℝ) * (2 : ℝ) ^ (d + 4 + 4 / d) *
              b (k + 1) ^ (1 + 4 / d) * (R' : ℝ) ^ (d + 4 + 4 / d) := hE_rhs
        _ ≤ K * b (k + 1) ^ (1 + 4 / d) * (R' : ℝ) ^ (d + 4 + 4 / d) := by
            have hb_nn : 0 ≤ b (k + 1) ^ (1 + 4 / d) := Real.rpow_nonneg (hb_pos (k + 1)).le _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK_ge_rhs hb_nn)
              (Real.rpow_nonneg hR'_pos.le _)
    exact le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hR'_pos _)
  let M : ℝ := K ^ (-d / 2)
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hK_pos _
  have hM_le1 : M ≤ 1 := by
    dsimp only [M]
    rw [show (-d / 2 : ℝ) = -(d / 2) by ring, Real.rpow_neg hK_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hK_ge1 (by positivity))
  have hb_ge_M : ∀ k : ℕ, M ≤ b k := fun k ↦ by
    induction k with
    | zero =>
      have hV1 : (1 : ℝ) ≤ (Group.wordGrowth S_f 1 : ℝ) := by
        exact_mod_cast Group.wordGrowth_pos S_f 1
      have hb0 : b 0 = (Group.wordGrowth S_f 1 : ℝ) := by
        simp [b]
      linarith
    | succ k ih =>
      have hM_id : M ^ (1 + 2 / d) = K * M ^ (1 + 4 / d) := by
        dsimp only [M]
        calc (K ^ (-d / 2)) ^ (1 + 2 / d)
            = K ^ ((-d / 2) * (1 + 2 / d)) := by rw [← Real.rpow_mul hK_pos.le]
          _ = K ^ (1 + (-d / 2) * (1 + 4 / d)) := by
              congr 1; field_simp [hd.ne']; ring
          _ = K * K ^ ((-d / 2) * (1 + 4 / d)) := by
              rw [Real.rpow_add hK_pos, Real.rpow_one]
          _ = K * (K ^ (-d / 2)) ^ (1 + 4 / d) := by rw [← Real.rpow_mul hK_pos.le]
      have hpow_le : K * M ^ (1 + 4 / d) ≤ K * b (k + 1) ^ (1 + 4 / d) := by
        calc K * M ^ (1 + 4 / d)
            = M ^ (1 + 2 / d) := hM_id.symm
          _ ≤ b k ^ (1 + 2 / d) := Real.rpow_le_rpow hM_pos.le ih (by positivity)
          _ ≤ K * b (k + 1) ^ (1 + 4 / d) := hstep_b k
      have hcancel : M ^ (1 + 4 / d) ≤ b (k + 1) ^ (1 + 4 / d) :=
        le_of_mul_le_mul_left hpow_le hK_pos
      exact (Real.rpow_le_rpow_iff hM_pos.le (hb_pos (k + 1)).le (by positivity)).mp hcancel
  refine ⟨M * (2 : ℝ) ^ (-d), by positivity, fun N hN ↦ ?_⟩
  let k : ℕ := Nat.log 2 N
  have hk_le : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_lt : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hN_le_2 : (N : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
    have : N ≤ 2 * 2 ^ k := by rw [pow_succ'] at hN_lt; omega
    exact_mod_cast this
  have hNd_le : (N : ℝ) ^ d ≤ (2 : ℝ) ^ d * ((2 ^ k : ℕ) : ℝ) ^ d := by
    calc (N : ℝ) ^ d
        ≤ (2 * ((2 ^ k : ℕ) : ℝ)) ^ d := Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_2 hd.le
      _ = (2 : ℝ) ^ d * ((2 ^ k : ℕ) : ℝ) ^ d :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hVk_ge : M * ((2 ^ k : ℕ) : ℝ) ^ d ≤ (Group.wordGrowth S_f (2 ^ k) : ℝ) := by
    have := hb_ge_M k
    dsimp only [b] at this
    rwa [le_div_iff₀ (Real.rpow_pos_of_pos h2k_pos d)] at this
  have hV_mono : (Group.wordGrowth S_f (2 ^ k) : ℝ) ≤ (Group.wordGrowth S_f N : ℝ) := by
    exact_mod_cast Group.wordGrowth_mono hk_le
  calc M * (2 : ℝ) ^ (-d) * (N : ℝ) ^ d
      ≤ M * (2 : ℝ) ^ (-d) * ((2 : ℝ) ^ d * ((2 ^ k : ℕ) : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left hNd_le (by positivity)
    _ = M * (((2 : ℝ) ^ (-d) * (2 : ℝ) ^ d) * ((2 ^ k : ℕ) : ℝ) ^ d) := by ring
    _ = M * ((2 ^ k : ℕ) : ℝ) ^ d := by
        rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ (Group.wordGrowth S_f (2 ^ k) : ℝ) := hVk_ge
    _ ≤ (Group.wordGrowth S_f N : ℝ) := hV_mono

/-- **On-diagonal return-probability converse** (C. Pittet and L. Saloff-Coste, *On the stability
of the behavior of random walks on groups*, J. Geom. Anal. **10** (2000), no. 4, 713–737,
`doi:10.1007/BF02921994`; T. Coulhon and A. Grigor'yan, *On-diagonal lower bounds for heat kernels
on non-compact manifolds and Markov chains*, Duke Math. J. **89** (1997), no. 1, 133–199,
`doi:10.1215/S0012-7094-97-08908-0`; see also G. Alexopoulos, *Canad. Math. Soc. Conf. Proc.*
**21** (1997), 31–57, and W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge Tracts
in Math. **138**, Cambridge Univ. Press, 2000, Theorem 14.12 and Corollary 14.19,
`doi:10.1017/CBO9780511470967`): on an infinite finitely generated group `(G, cayleyWeight S)`
with finite symmetric generating set `S ∌ 1`, two-sided return-probability bounds
`P^N(1, 1) ≍ N^(-d/2)` (`d > 0`) imply polynomial volume growth
`HasVolumeGrowth (cayleyWeight S) d`. Proved directly under standard Lean axioms by combining the
Coulhon–Saloff-Coste universal isoperimetric inequality, discrete coarea, and discrete Nash
dyadic iteration. -/
theorem pittetSaloffCoste_hasVolumeGrowth_of_hasPolynomialReturnDecay
    {G : Type*} [Group G] [Infinite G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) {d : ℝ} (hd : 0 < d)
    (hret : HasPolynomialReturnDecay (cayleyWeight S) 1 d) :
    HasVolumeGrowth (cayleyWeight S) d := by
  rw [hasVolumeGrowth_cayleyWeight_iff_wordGrowth hs_fin h1 hs_symm hgen hd]
  rcases hret with ⟨c₁, c₂, hc₁, hc₂, hbd⟩
  obtain ⟨C₁, hC₁, hlo⟩ :=
    wordGrowth_lower_of_returnUpper hs_fin h1 hs_symm hgen hd hc₂ (fun N hN ↦ (hbd N hN).2)
  obtain ⟨C₂, hC₂, hhi⟩ :=
    wordGrowth_upper_of_returnBounds hs_fin h1 hs_symm hgen hd hc₁ hc₂ hbd
  exact ⟨C₁, C₂, hC₁, hC₂, fun N hN ↦ ⟨hlo N hN, hhi N hN⟩⟩

/-- **Return-probability and volume-growth equivalence** on an infinite lazy Cayley graph
`(G, cayleyWeight S)`: for `d > 0`, `P^N(1, 1) ≍ N^(-d/2)` if and only if
`HasVolumeGrowth (cayleyWeight S) d`. -/
@[megatheorem_corollary]
theorem hasPolynomialReturnDecay_cayleyWeight_iff_hasVolumeGrowth {G : Type*} [Group G]
    [Infinite G] {S : Set G}
    (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) {d : ℝ} (hd : 0 < d) :
    HasPolynomialReturnDecay (cayleyWeight S) 1 d ↔ HasVolumeGrowth (cayleyWeight S) d :=
  ⟨pittetSaloffCoste_hasVolumeGrowth_of_hasPolynomialReturnDecay hs_fin h1 hs_symm hgen hd,
   hasPolynomialReturnDecay_cayleyWeight_of_hasVolumeGrowth hs_fin h1 hs_symm hgen⟩

/-- **Return-probability and word-ball growth equivalence** on an infinite lazy Cayley graph
`(G, cayleyWeight S)`: for `d > 0`, `P^N(1, 1) ≍ N^(-d/2)` if and only if
`Group.wordGrowth hs_fin.toFinset N ≍ N ^ d`. -/
@[megatheorem_corollary]
theorem hasPolynomialReturnDecay_cayleyWeight_iff_wordGrowth {G : Type*} [Group G] [Infinite G]
    {S : Set G} (hs_fin : S.Finite) (h1 : (1 : G) ∉ S) (hs_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure S = ⊤) {d : ℝ} (hd : 0 < d) :
    HasPolynomialReturnDecay (cayleyWeight S) 1 d ↔
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ N : ℕ, 1 ≤ N →
        C₁ * (N : ℝ) ^ d ≤ (Group.wordGrowth hs_fin.toFinset N : ℝ) ∧
          (Group.wordGrowth hs_fin.toFinset N : ℝ) ≤ C₂ * (N : ℝ) ^ d :=
  (hasPolynomialReturnDecay_cayleyWeight_iff_hasVolumeGrowth hs_fin h1 hs_symm hgen hd).trans
    (hasVolumeGrowth_cayleyWeight_iff_wordGrowth hs_fin h1 hs_symm hgen hd)

end ReturnAsymptoticsEquiv

/-! ### Section 3: Base Case and Sharpness Witnesses Under Standard Lean Axioms -/

section BaseAndSharpness

/-- Standard symmetric generating set `{1, -1}` of `Multiplicative ℤ`. -/
def intStdGenSet : Set (Multiplicative ℤ) :=
  {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}

lemma intStdGenSet_def :
    intStdGenSet = {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)} := by rfl

lemma intStdGenSet_finite : intStdGenSet.Finite :=
  (Set.finite_singleton _).insert _

lemma one_notMem_intStdGenSet : (1 : Multiplicative ℤ) ∉ intStdGenSet := by
  intro h
  rcases h with h1 | h1
  · exact absurd (congrArg Multiplicative.toAdd h1) (by decide)
  · exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

lemma intStdGenSet_symm : ∀ s ∈ intStdGenSet, s⁻¹ ∈ intStdGenSet := by
  intro s hs
  rcases hs with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma closure_intStdGenSet_eq_top : Subgroup.closure intStdGenSet = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure intStdGenSet :=
    Subgroup.subset_closure (Or.inl rfl)
  have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ x.toAdd ∈ Subgroup.closure intStdGenSet :=
    Subgroup.zpow_mem _ h1 x.toAdd
  have hx : (Multiplicative.ofAdd (1 : ℤ)) ^ x.toAdd = x := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_zpow]
  rwa [hx] at hpow

/-- On `(Multiplicative ℤ, intStdGenSet)`, the combinatorial graph distance from `1` to `x` equals
`|x.toAdd|`. -/
theorem graphDist_cayleyWeight_intStdGenSet (x : Multiplicative ℤ) :
    graphDist (cayleyWeight intStdGenSet) 1 x = x.toAdd.natAbs := by
  have hle : graphDist (cayleyWeight intStdGenSet) 1 x ≤ x.toAdd.natAbs := by
    rw [graphDist_cayleyWeight_le_iff_mem_wordBall intStdGenSet_finite
      one_notMem_intStdGenSet intStdGenSet_symm closure_intStdGenSet_eq_top]
    have hgen_le : ∀ n : ℕ, Multiplicative.ofAdd (n : ℤ) ∈
        Group.wordBall intStdGenSet_finite.toFinset n := fun n ↦ by
      induction n with
      | zero => simp [Group.wordBall_zero]
      | succ k ih =>
        rw [Group.wordBall_add, Group.wordBall_one]
        refine Finset.mem_mul.mpr ⟨_, ih, Multiplicative.ofAdd 1, ?_, ?_⟩
        · rw [Group.mem_symmUnitFinset_iff, intStdGenSet_finite.mem_toFinset]
          exact Or.inl (Or.inl rfl)
        · apply Multiplicative.toAdd.injective; simp [Nat.cast_succ]
    have hneg_le : ∀ n : ℕ, Multiplicative.ofAdd (-(n : ℤ)) ∈
        Group.wordBall intStdGenSet_finite.toFinset n := fun n ↦ by
      induction n with
      | zero => simp [Group.wordBall_zero]
      | succ k ih =>
        rw [Group.wordBall_add, Group.wordBall_one]
        refine Finset.mem_mul.mpr ⟨_, ih, Multiplicative.ofAdd (-1), ?_, ?_⟩
        · rw [Group.mem_symmUnitFinset_iff, intStdGenSet_finite.mem_toFinset]
          exact Or.inl (Or.inr rfl)
        · apply Multiplicative.toAdd.injective; simp [Nat.cast_succ]; omega
    let n := x.toAdd.natAbs
    rcases Int.natAbs_eq x.toAdd with h | h
    · have hx : x = Multiplicative.ofAdd (n : ℤ) := by
        apply Multiplicative.toAdd.injective; simpa [n] using h
      convert hgen_le n using 2
    · have hx : x = Multiplicative.ofAdd (-(n : ℤ)) := by
        apply Multiplicative.toAdd.injective; simpa [n] using h
      convert hneg_le n using 2
  have hge : x.toAdd.natAbs ≤ graphDist (cayleyWeight intStdGenSet) 1 x := by
    have hmem : x ∈ Group.wordBall intStdGenSet_finite.toFinset
        (graphDist (cayleyWeight intStdGenSet) 1 x) :=
      (graphDist_cayleyWeight_le_iff_mem_wordBall intStdGenSet_finite
        one_notMem_intStdGenSet intStdGenSet_symm closure_intStdGenSet_eq_top _ _).mp le_rfl
    have hbound : ∀ (n : ℕ) {y : Multiplicative ℤ},
        y ∈ Group.wordBall intStdGenSet_finite.toFinset n → y.toAdd.natAbs ≤ n := by
      intro n
      induction n with
      | zero =>
        intro y hy
        rw [Group.wordBall_zero, Finset.mem_singleton] at hy
        subst hy; simp
      | succ k ih =>
        intro y hy
        rw [Group.wordBall_add, Group.wordBall_one] at hy
        rcases Finset.mem_mul.mp hy with ⟨u, hu, s, hs, rfl⟩
        have huk := ih hu
        rcases (mem_symmUnitFinset_of_mem_toFinset intStdGenSet_finite
          intStdGenSet_symm).mp hs with rfl | hsS
        · simp only [mul_one]; omega
        · rcases hsS with rfl | rfl <;> simp only [toAdd_mul, toAdd_ofAdd] <;> omega
    exact hbound _ hmem
  omega

/-- Exact linear word growth `wordGrowth intStdGenSet_finite.toFinset N = 2 * N + 1` on
`Multiplicative ℤ`, proved under standard Lean axioms. -/
theorem wordGrowth_intStdGenSet (N : ℕ) :
    Group.wordGrowth intStdGenSet_finite.toFinset N = 2 * N + 1 := by
  have hball : Group.wordBall intStdGenSet_finite.toFinset N =
      (Finset.Icc (-(N : ℤ)) (N : ℤ)).image Multiplicative.ofAdd := by
    ext x
    rw [← graphDist_cayleyWeight_le_iff_mem_wordBall intStdGenSet_finite
      one_notMem_intStdGenSet intStdGenSet_symm closure_intStdGenSet_eq_top,
      graphDist_cayleyWeight_intStdGenSet, Finset.mem_image]
    constructor
    · intro hle
      refine ⟨x.toAdd, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩ <;> omega
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      simp only [toAdd_ofAdd]; omega
  rw [← Group.card_wordBall, hball,
    Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, Int.card_Icc]
  omega

/-- Base case: `Multiplicative ℤ` with `{ofAdd 1, ofAdd (-1)}` satisfies
`HasVolumeGrowth (cayleyWeight intStdGenSet) 1` under standard Lean axioms. -/
theorem hasVolumeGrowth_cayleyWeight_int :
    HasVolumeGrowth (cayleyWeight intStdGenSet) 1 := by
  rw [hasVolumeGrowth_cayleyWeight_iff_wordGrowth intStdGenSet_finite
    one_notMem_intStdGenSet intStdGenSet_symm closure_intStdGenSet_eq_top one_pos]
  refine ⟨1, 3, one_pos, by norm_num, fun N hN ↦ ?_⟩
  rw [wordGrowth_intStdGenSet]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  simp only [Real.rpow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  constructor <;> linarith

/-- Sharpness witness for `Subgroup.closure S = ⊤`: on `Multiplicative ℤ` with generating set
`{ofAdd 2, ofAdd (-2)}`, `cayleyWeight` fails to be connected
(`ofAdd 1` is unreachable from `1`). -/
theorem not_connected_cayleyWeight_evenInt :
    ¬ (graphAdj (cayleyWeight ({Multiplicative.ofAdd 2,
      Multiplicative.ofAdd (-2)} : Set (Multiplicative ℤ)))).Connected := by
  let S : Set (Multiplicative ℤ) := {Multiplicative.ofAdd 2, Multiplicative.ofAdd (-2)}
  have h1 : (1 : Multiplicative ℤ) ∉ S := by
    intro h
    rcases h with h2 | h2
    · exact absurd (congrArg Multiplicative.toAdd h2) (by decide)
    · exact absurd (congrArg Multiplicative.toAdd h2) (by decide)
  have hsym : ∀ s ∈ S, s⁻¹ ∈ S := by
    intro s hs; rcases hs with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have heven : ∀ {a b : Multiplicative ℤ},
      (graphAdj (cayleyWeight S)).Walk a b → Even (b.toAdd - a.toAdd) := by
    intro a b p
    induction p with
    | nil => simp
    | cons hadj _ ih =>
      rename_i x y z _
      have hstep := (graphAdj_cayleyWeight_adj_iff h1 hsym x y).mp hadj
      have hxy : Even (y.toAdd - x.toAdd) := by
        rcases hstep with h | h
        · have h2 : y.toAdd - x.toAdd = 2 := by
            have := congrArg Multiplicative.toAdd h; simp at this; omega
          rw [h2]; exact even_two
        · have h2 : y.toAdd - x.toAdd = -2 := by
            have := congrArg Multiplicative.toAdd h; simp at this; omega
          rw [h2]; exact ⟨-1, by omega⟩
      have hxz : z.toAdd - x.toAdd = (z.toAdd - y.toAdd) + (y.toAdd - x.toAdd) := by ring
      rw [hxz]
      exact ih.add hxy
  intro hconn
  obtain ⟨p⟩ := hconn 1 (Multiplicative.ofAdd 1)
  have hev := heven p
  simp at hev

/-- Sharpness witness for `[Infinite G]` and `0 < d`: no finite group `(G, cayleyWeight S)` can
satisfy `HasVolumeGrowth (cayleyWeight S) d` for any `d > 0`. -/
theorem not_hasVolumeGrowth_of_finite {G : Type*} [Group G] [Finite G]
    (S : Set G) {d : ℝ} (hd : 0 < d) :
    ¬ HasVolumeGrowth (cayleyWeight S) d := by
  classical
  let instFin : Fintype G := Fintype.ofFinite G
  rintro ⟨_, C₁, _, hC₁, _, hbd⟩
  have hnonneg : ∀ x y : G, 0 ≤ cayleyWeight S x y := fun x y ↦ by
    rw [cayleyWeight_def]; split_ifs <;> norm_num
  have hbound : ∀ r : ℝ, volumeBall (cayleyWeight S) 1 r ≤
      ∑ g : G, vertexWeight (cayleyWeight S) g := fun r ↦ by
    rw [volumeBall_def, tsum_eq_sum (s := Finset.univ) (fun g hg ↦ absurd (Finset.mem_univ g) hg)]
    refine Finset.sum_le_sum fun g _ ↦ ?_
    by_cases hg : g ∈ closedBall (cayleyWeight S) 1 r
    · rw [Set.indicator_of_mem hg]
    · rw [Set.indicator_of_notMem hg]
      exact vertexWeight_nonneg hnonneg g
  have hsum_nonneg : 0 ≤ ∑ g : G, vertexWeight (cayleyWeight S) g :=
    Finset.sum_nonneg fun g _ ↦ vertexWeight_nonneg hnonneg g
  obtain ⟨r, hr⟩ := exists_nat_gt (((∑ g : G, vertexWeight (cayleyWeight S) g + 1) / C₁) ^ (1 / d))
  have hr1 : 1 ≤ max (r : ℝ) 1 := le_max_right _ _
  have hle := (hbd 1 (max (r : ℝ) 1) hr1).1.trans (hbound (max (r : ℝ) 1))
  have hpow : ((∑ g : G, vertexWeight (cayleyWeight S) g + 1) / C₁) < (max (r : ℝ) 1) ^ d := by
    have hlt : ((∑ g : G, vertexWeight (cayleyWeight S) g + 1) / C₁) ^ (1 / d) <
        max (r : ℝ) 1 := lt_of_lt_of_le hr (le_max_left _ _)
    have h1 := Real.rpow_lt_rpow (by positivity) hlt hd
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hd.ne', Real.rpow_one] at h1
  have hmul : ∑ g : G, vertexWeight (cayleyWeight S) g + 1 < C₁ * (max (r : ℝ) 1) ^ d := by
    rwa [div_lt_iff₀' hC₁] at hpow
  linarith

end BaseAndSharpness

end PaperLib.ProbabilityTheory.WeightedGraphWalk

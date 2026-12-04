module

public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.BipartiteEntropy
public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.BipartiteLift

/-!
# The Kahn--Zhao Hard-Core and Independent-Set Bounds on Regular Graphs

This module combines Zhao's bipartite double-cover reduction with the Galvin--Tetali entropy bound
to establish the Kahn--Zhao theorem: for every $d$-regular finite simple graph $G$ ($d \ge 1$) on
$N = |V|$ vertices and every $\lambda \ge 0$,
$P(\lambda, G) \le (2(1 + \lambda)^d - 1)^{N / (2d)}$ and
$i(G) \le (2^{d+1} - 1)^{N / (2d)}$, with equality on disjoint unions of $K_{d,d}$.

## Main declarations

* `PaperLib.SimpleGraph.aeval_independencePolynomial_bipartite_pow_le`,
  `PaperLib.SimpleGraph.aeval_independencePolynomial_bipartite_le_rpow`: Kahn's bipartite hard-core
  bound.
* `PaperLib.SimpleGraph.aeval_independencePolynomial_pow_le`,
  `PaperLib.SimpleGraph.aeval_independencePolynomial_pow_le_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.aeval_independencePolynomial_le_rpow`,
  `PaperLib.SimpleGraph.aeval_independencePolynomial_le_rpow_completeBipartiteGraph`: Zhao's general
  hard-core bound on $d$-regular graphs.
* `PaperLib.SimpleGraph.merrifieldSimmonsIndex_pow_le`,
  `PaperLib.SimpleGraph.merrifieldSimmonsIndex_pow_le_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.merrifieldSimmonsIndex_le_rpow`,
  `PaperLib.SimpleGraph.merrifieldSimmonsIndex_le_rpow_completeBipartiteGraph`: the
  Alon--Kahn--Zhao bound $i(G) \le (2^{d+1} - 1)^{N / (2d)}$.
* `PaperLib.SimpleGraph.aeval_independencePolynomial_bot_boxProd_completeBipartiteGraph_eq_rpow`,
  `PaperLib.SimpleGraph.merrifieldSimmonsIndex_bot_boxProd_completeBipartiteGraph_eq_rpow`:
  sharpness on `(⊥ : SimpleGraph (Fin t)) □ K_{d,d}`.

## References

* J. Kahn, *An Entropy Approach to the Hard-Core Model on Bipartite Graphs*, Combinatorics,
  Probability and Computing (2001), `doi:10.1017/s0963548301004631`.
* D. Galvin and P. Tetali, *On weighted graph homomorphisms*, DIMACS Series in Discrete
  Mathematics and Theoretical Computer Science (2004), `doi:10.1090/dimacs/063/07`.
* Y. Zhao, *The Bipartite Swapping Trick on Graph Homomorphisms*, SIAM Journal on Discrete
  Mathematics (2011), `doi:10.1137/100800415`.
* Y. Zhao, *Extremal Regular Graphs: Independent Sets and Graph Homomorphisms*, American
  Mathematical Monthly (2017), `doi:10.4169/amer.math.monthly.124.9.827`.
* N. Alon, *Independent sets in regular graphs and sum-free subsets of finite groups*, Israel
  Journal of Mathematics (1991), `doi:10.1007/bf02772952`.
* L. Lovász, *Large Networks and Graph Limits*, American Mathematical Society (2012),
  `doi:10.1090/coll/060`.
-/

public section

open scoped BigOperators Polynomial

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section BipartiteHardCore

variable {V : Type*}

private lemma union_eq_univ_of_pos_degree {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d) {O E : Set V}
    (hbip : G.IsBipartiteWith O E) :
    O ∪ E = Set.univ := by
  classical
  ext v
  simp only [Set.mem_univ, iff_true]
  have hdeg : 0 < G.degree v := by rw [hreg v]; exact hd
  have hne : (G.neighborFinset v).Nonempty := Finset.card_pos.mp
    (by rwa [card_neighborFinset_eq_degree])
  obtain ⟨w, hw⟩ := hne
  rcases hbip.mem_of_adj ((mem_neighborFinset G v w).mp hw) with ⟨hv, _⟩ | ⟨hv, _⟩
  · exact Or.inl hv
  · exact Or.inr hv

/-- Power-cleared Galvin–Tetali bipartite hard-core bound valid unconditionally for **all** `d : ℕ`
(including `d = 0`):
`(Polynomial.aeval lam G.independencePolynomial) ^ (2 * d) ≤ (2 * (1 + lam) ^ d - 1) ^ |V|`. -/
theorem aeval_independencePolynomial_bipartite_pow_le [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hG : G.IsBipartite) {lam : ℝ} (hlam : 0 ≤ lam) :
    (Polynomial.aeval lam G.independencePolynomial) ^ (2 * d) ≤
      (2 * (1 + lam) ^ d - 1) ^ Fintype.card V := by
  by_cases hd : d = 0
  · subst hd; norm_num
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    obtain ⟨O, E, hbip⟩ := hG.exists_isBipartiteWith
    have hcov := union_eq_univ_of_pos_degree hd_pos hreg hbip
    rw [← biweightedIndepSum_same_eq_aeval_independencePolynomial G hbip.disjoint hcov lam,
      biweightedIndepSum_eq_biweightedHomPartition]
    have h := biweightedHomPartition_pow_le_completeBipartiteGraph hd_pos hreg hbip indepTargetRel
      (Λ₁ := fun b ↦ if b = true then lam else 1) (Λ₂ := fun b ↦ if b = true then lam else 1)
      (fun b ↦ by cases b <;> [exact zero_le_one; exact hlam])
      (fun b ↦ by cases b <;> [exact zero_le_one; exact hlam])
    rw [← biweightedIndepSum_eq_biweightedHomPartition,
      ← biweightedIndepSum_eq_biweightedHomPartition,
      biweightedIndepSum_completeBipartiteGraph] at h
    rw [← biweightedIndepSum_eq_biweightedHomPartition]
    have h2 : (1 + lam) ^ d + (1 + lam) ^ d - 1 = 2 * (1 + lam) ^ d - 1 := by ring
    rwa [h2] at h

/-- **Galvin–Tetali Bipartite Hard-Core Bound**: for every finite `d`-regular (`0 < d`) bipartite
graph `G` and every `0 ≤ lam`,
`(Polynomial.aeval lam G.independencePolynomial) ≤ (2 * (1 + lam) ^ d - 1) ^ (|V| / (2d))`. -/
theorem aeval_independencePolynomial_bipartite_le_rpow [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite]
    {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d) (hG : G.IsBipartite)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (Polynomial.aeval lam G.independencePolynomial) ≤
      (2 * (1 + lam) ^ d - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
  have hpow := aeval_independencePolynomial_bipartite_pow_le hreg hG hlam
  have hP_nn : 0 ≤ Polynomial.aeval lam G.independencePolynomial :=
    aeval_independencePolynomial_nonneg G hlam
  have hK_nn : 0 ≤ 2 * (1 + lam) ^ d - 1 := by
    rw [← aeval_independencePolynomial_completeBipartiteGraph]
    exact aeval_independencePolynomial_nonneg (completeBipartiteGraph (Fin d) (Fin d)) hlam
  have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (pow_nonneg hP_nn (2 * d)) hpow (inv_pos.mpr h2d_pos).le
  have hlhs : ((Polynomial.aeval lam G.independencePolynomial) ^ (2 * d)) ^ (2 * (d : ℝ))⁻¹ =
      Polynomial.aeval lam G.independencePolynomial := by
    rw [← Real.rpow_natCast _ (2 * d), ← Real.rpow_mul hP_nn]
    have hc : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
    rw [hc, mul_inv_cancel₀ h2d_pos.ne', Real.rpow_one]
  have hrhs : ((2 * (1 + lam) ^ d - 1) ^ Fintype.card V) ^ (2 * (d : ℝ))⁻¹ =
      (2 * (1 + lam) ^ d - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
    rw [← Real.rpow_natCast _ (Fintype.card V), ← Real.rpow_mul hK_nn, div_eq_mul_inv]
  rwa [hlhs, hrhs] at hrpow

end BipartiteHardCore

section ZhaoMainTheorem

variable {V : Type*}

private lemma isRegularOfDegree_congr_locallyFinite {G : SimpleGraph V}
    (inst₁ inst₂ : G.LocallyFinite) {d : ℕ}
    (h : @IsRegularOfDegree V G inst₁ d) : @IsRegularOfDegree V G inst₂ d := by
  intro v
  have h1 : @degree V G v (inst₁ v) = @Fintype.card (G.neighborSet v) (inst₁ v) :=
    (@card_neighborSet_eq_degree V G v (inst₁ v)).symm
  have h2 : @degree V G v (inst₂ v) = @Fintype.card (G.neighborSet v) (inst₂ v) :=
    (@card_neighborSet_eq_degree V G v (inst₂ v)).symm
  have hc : @Fintype.card (G.neighborSet v) (inst₂ v) =
      @Fintype.card (G.neighborSet v) (inst₁ v) :=
    @Fintype.card_congr _ _ (inst₂ v) (inst₁ v) (Equiv.refl _)
  rw [h2, hc, ← h1, h v]

/-- **Yufei Zhao's Main Theorem (Unconditional Power-Cleared Form)**: for every finite `d`-regular
graph `G` (for any `d : ℕ`, bipartite or non-bipartite) and every fugacity `0 ≤ lam`,
`(Polynomial.aeval lam G.independencePolynomial) ^ (2 * d) ≤ (2 * (1 + lam) ^ d - 1) ^ |V|`. -/
theorem aeval_independencePolynomial_pow_le [Fintype V] {G : SimpleGraph V}
    [invLF : G.LocallyFinite]
    {d : ℕ} (hG : G.IsRegularOfDegree d) {lam : ℝ} (hlam : 0 ≤ lam) :
    (Polynomial.aeval lam G.independencePolynomial) ^ (2 * d) ≤
      (2 * (1 + lam) ^ d - 1) ^ Fintype.card V := by
  classical
  have hG_cl : @IsRegularOfDegree V G inferInstance d :=
    isRegularOfDegree_congr_locallyFinite invLF inferInstance hG
  have hDC_reg : G.bipartiteDoubleCover.IsRegularOfDegree d :=
    IsRegularOfDegree.onBipartiteDoubleCover hG_cl
  have hDC_bip : G.bipartiteDoubleCover.IsBipartite := G.isBipartite_bipartiteDoubleCover
  have h1 : (Polynomial.aeval lam G.independencePolynomial) ^ 2 ≤
      Polynomial.aeval lam G.bipartiteDoubleCover.independencePolynomial :=
    sq_aeval_independencePolynomial_le_bipartiteDoubleCover G hlam
  have h2 : (Polynomial.aeval lam G.bipartiteDoubleCover.independencePolynomial) ^ (2 * d) ≤
      (2 * (1 + lam) ^ d - 1) ^ Fintype.card (V ⊕ V) :=
    aeval_independencePolynomial_bipartite_pow_le hDC_reg hDC_bip hlam
  rw [Fintype.card_sum, ← two_mul, mul_comm 2 (Fintype.card V)] at h2
  have hP_nn : 0 ≤ Polynomial.aeval lam G.independencePolynomial :=
    aeval_independencePolynomial_nonneg G hlam
  have hK_nn : 0 ≤ (2 * (1 + lam) ^ d - 1) ^ Fintype.card V := pow_nonneg (by
    rw [← aeval_independencePolynomial_completeBipartiteGraph]
    exact aeval_independencePolynomial_nonneg (completeBipartiteGraph (Fin d) (Fin d)) hlam) _
  have hsq : ((Polynomial.aeval lam G.independencePolynomial) ^ (2 * d)) ^ 2 ≤
      ((2 * (1 + lam) ^ d - 1) ^ Fintype.card V) ^ 2 := by
    calc ((Polynomial.aeval lam G.independencePolynomial) ^ (2 * d)) ^ 2
        = ((Polynomial.aeval lam G.independencePolynomial) ^ 2) ^ (2 * d) := by
            rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (Polynomial.aeval lam G.bipartiteDoubleCover.independencePolynomial) ^ (2 * d) :=
          pow_le_pow_left₀ (sq_nonneg _) h1 (2 * d)
      _ ≤ (2 * (1 + lam) ^ d - 1) ^ (Fintype.card V * 2) := h2
      _ = ((2 * (1 + lam) ^ d - 1) ^ Fintype.card V) ^ 2 := pow_mul _ _ 2
  nlinarith [pow_nonneg hP_nn (2 * d)]

/-- Power-cleared main theorem phrased directly against `completeBipartiteGraph (Fin d) (Fin d)`. -/
theorem aeval_independencePolynomial_pow_le_completeBipartiteGraph [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hG : G.IsRegularOfDegree d) {lam : ℝ} (hlam : 0 ≤ lam) :
    (Polynomial.aeval lam G.independencePolynomial) ^ (2 * d) ≤
      (Polynomial.aeval lam
        (completeBipartiteGraph (Fin d) (Fin d)).independencePolynomial) ^ Fintype.card V := by
  rw [aeval_independencePolynomial_completeBipartiteGraph]
  exact aeval_independencePolynomial_pow_le hG hlam

/-- **Yufei Zhao's Main Theorem**: for every finite `d`-regular (`0 < d`) graph `G` on
`N = Fintype.card V` vertices and every fugacity `0 ≤ lam`,
`(Polynomial.aeval lam G.independencePolynomial) ≤ (2 * (1 + lam) ^ d - 1) ^ (N / (2d))`. -/
theorem aeval_independencePolynomial_le_rpow [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hd : 0 < d) (hG : G.IsRegularOfDegree d) {lam : ℝ} (hlam : 0 ≤ lam) :
    (Polynomial.aeval lam G.independencePolynomial) ≤
      (2 * (1 + lam) ^ d - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
  have hpow := aeval_independencePolynomial_pow_le hG hlam
  have hP_nn : 0 ≤ Polynomial.aeval lam G.independencePolynomial :=
    aeval_independencePolynomial_nonneg G hlam
  have hK_nn : 0 ≤ 2 * (1 + lam) ^ d - 1 := by
    rw [← aeval_independencePolynomial_completeBipartiteGraph]
    exact aeval_independencePolynomial_nonneg (completeBipartiteGraph (Fin d) (Fin d)) hlam
  have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (pow_nonneg hP_nn (2 * d)) hpow (inv_pos.mpr h2d_pos).le
  have hlhs : ((Polynomial.aeval lam G.independencePolynomial) ^ (2 * d)) ^ (2 * (d : ℝ))⁻¹ =
      Polynomial.aeval lam G.independencePolynomial := by
    rw [← Real.rpow_natCast _ (2 * d), ← Real.rpow_mul hP_nn]
    have hc : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
    rw [hc, mul_inv_cancel₀ h2d_pos.ne', Real.rpow_one]
  have hrhs : ((2 * (1 + lam) ^ d - 1) ^ Fintype.card V) ^ (2 * (d : ℝ))⁻¹ =
      (2 * (1 + lam) ^ d - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
    rw [← Real.rpow_natCast _ (Fintype.card V), ← Real.rpow_mul hK_nn, div_eq_mul_inv]
  rwa [hlhs, hrhs] at hrpow

/-- **Yufei Zhao's Main Theorem** phrased directly in terms of $P(\lambda, K_{d,d})^{N / (2d)}$. -/
theorem aeval_independencePolynomial_le_rpow_completeBipartiteGraph [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hd : 0 < d) (hG : G.IsRegularOfDegree d)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (Polynomial.aeval lam G.independencePolynomial) ≤
      (Polynomial.aeval lam (completeBipartiteGraph (Fin d) (Fin d)).independencePolynomial) ^
        ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
  rw [aeval_independencePolynomial_completeBipartiteGraph]
  exact aeval_independencePolynomial_le_rpow hd hG hlam

/-- **Alon–Kahn Theorem (Unconditional Power-Cleared `ℕ` Form)**: for every finite `d`-regular
graph `G` (for all `d : ℕ`), `G.merrifieldSimmonsIndex ^ (2 * d) ≤ (2 ^ (d + 1) - 1) ^ |V|`. -/
theorem merrifieldSimmonsIndex_pow_le [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hG : G.IsRegularOfDegree d) :
    G.merrifieldSimmonsIndex ^ (2 * d) ≤ (2 ^ (d + 1) - 1) ^ Fintype.card V := by
  have h := aeval_independencePolynomial_pow_le_completeBipartiteGraph hG zero_le_one
  rw [aeval_one_independencePolynomial, aeval_one_independencePolynomial,
    merrifieldSimmonsIndex_completeBipartiteGraph] at h
  exact_mod_cast h

/-- Power-cleared Alon–Kahn bound phrased directly against `(completeBipartiteGraph (Fin d)
(Fin d)).merrifieldSimmonsIndex`. -/
theorem merrifieldSimmonsIndex_pow_le_completeBipartiteGraph [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hG : G.IsRegularOfDegree d) :
    G.merrifieldSimmonsIndex ^ (2 * d) ≤
      (completeBipartiteGraph (Fin d) (Fin d)).merrifieldSimmonsIndex ^ Fintype.card V := by
  rw [merrifieldSimmonsIndex_completeBipartiteGraph]
  exact merrifieldSimmonsIndex_pow_le hG

/-- **Alon–Kahn Theorem**: for every finite `d`-regular (`0 < d`) graph `G` on `N = Fintype.card V`
vertices, `(G.merrifieldSimmonsIndex : ℝ) ≤ ((2 : ℝ) ^ (d + 1) - 1) ^ (N / (2d))`. -/
theorem merrifieldSimmonsIndex_le_rpow [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hd : 0 < d) (hG : G.IsRegularOfDegree d) :
    (G.merrifieldSimmonsIndex : ℝ) ≤
      ((2 : ℝ) ^ (d + 1) - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
  have h := aeval_independencePolynomial_le_rpow hd hG zero_le_one
  rw [aeval_one_independencePolynomial] at h
  have h2 : (2 : ℝ) * (1 + 1) ^ d - 1 = (2 : ℝ) ^ (d + 1) - 1 := by
    rw [pow_succ']
    norm_num
  rwa [h2] at h

/-- **Alon–Kahn Theorem** phrased directly in terms of $i(K_{d,d})^{N / (2d)}$. -/
theorem merrifieldSimmonsIndex_le_rpow_completeBipartiteGraph [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hd : 0 < d) (hG : G.IsRegularOfDegree d) :
    (G.merrifieldSimmonsIndex : ℝ) ≤
      ((completeBipartiteGraph (Fin d) (Fin d)).merrifieldSimmonsIndex : ℝ) ^
        ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
  have h := aeval_independencePolynomial_le_rpow_completeBipartiteGraph hd hG zero_le_one
  simpa only [aeval_one_independencePolynomial] using h

end ZhaoMainTheorem

section SharpnessAndBoundaryCounterexample

/-- Sharpness of Yufei Zhao's main hard-core bound on a disjoint union of `t` copies of $K_{d,d}$
(`0 < d`, `0 ≤ lam`). -/
theorem aeval_independencePolynomial_bot_boxProd_completeBipartiteGraph_eq_rpow {d : ℕ} (hd : 0 < d)
    (t : ℕ) (lam : ℝ) :
    Polynomial.aeval lam
        ((⊥ : SimpleGraph (Fin t)) □
          completeBipartiteGraph (Fin d) (Fin d)).independencePolynomial =
      (2 * (1 + lam) ^ d - 1) ^
        ((Fintype.card (Fin t × (Fin d ⊕ Fin d)) : ℝ) / (2 * (d : ℝ))) := by
  rw [aeval_independencePolynomial_bot_boxProd, aeval_independencePolynomial_completeBipartiteGraph]
  have hcard : (Fintype.card (Fin t × (Fin d ⊕ Fin d)) : ℝ) / (2 * (d : ℝ)) = (t : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    push_cast
    field_simp [hd0]
    ring
  rw [hcard, Real.rpow_natCast]

/-- Sharpness of the Alon–Kahn bound on a disjoint union of `t` copies of $K_{d,d}$ (`0 < d`). -/
theorem merrifieldSimmonsIndex_bot_boxProd_completeBipartiteGraph_eq_rpow {d : ℕ} (hd : 0 < d)
    (t : ℕ) :
    (((⊥ : SimpleGraph (Fin t)) □
      completeBipartiteGraph (Fin d) (Fin d)).merrifieldSimmonsIndex : ℝ) =
      ((2 : ℝ) ^ (d + 1) - 1) ^
        ((Fintype.card (Fin t × (Fin d ⊕ Fin d)) : ℝ) / (2 * (d : ℝ))) := by
  have h := aeval_independencePolynomial_bot_boxProd_completeBipartiteGraph_eq_rpow hd t 1
  rw [aeval_one_independencePolynomial] at h
  have h2 : (2 : ℝ) * (1 + 1) ^ d - 1 = (2 : ℝ) ^ (d + 1) - 1 := by
    rw [pow_succ']
    norm_num
  rwa [h2] at h

end SharpnessAndBoundaryCounterexample

end PaperLib.SimpleGraph

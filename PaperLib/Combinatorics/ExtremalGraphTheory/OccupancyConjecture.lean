module

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.PartitionFunction
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Hard-Core Occupancy, Lambert $W$ Bounds, and the Triangle-Free Occupancy Conjecture

This module develops the canonical Layer 3 infrastructure for the hard-core model occupancy of a
finite simple graph and the triangle-free occupancy conjectures of Buys, van den Heuvel, and Kang
(`arXiv:2503.10002`, 2025):

1. **Hard-core occupancy (`SimpleGraph.hardCoreOccupancy`)**:
   Defined on `SimpleGraph.independencePolynomial` as
   $\frac{\lambda Z_G'(\lambda)}{Z_G(\lambda)}$, together with its equivalence to the
   independent-set sum $\frac{\sum_{I \in \mathcal{I}(G)} |I| \lambda^{|I|}}{Z_G(\lambda)}$,
   size-stratified formula, evaluations at $\lambda = 0$ and $\lambda = 1$, nonnegativity and
   upper bounds ($\le \alpha(G) \le |V|$), isomorphism invariance, disjoint-sum and
   disjoint-copy additivity, and closed forms on edgeless graphs $\bot$, complete graphs $\top$,
   and complete bipartite graphs $K_{d,d}$.
2. **Lambert $W$ occupancy lower-bound function (`SimpleGraph.occupancyLowerBound`)**:
   The continuous extension across $d = 2$ of $\frac{W(\lambda d) - W(2\lambda)}{d - 2}$, taking
   the limiting derivative value $\frac{W(2\lambda)}{2(1 + W(2\lambda))}$ at $d = 2$, together with
   positivity, continuity at $d = 2$ and on $[0, \infty)$, and the asymptotic equivalence
   $\sim \frac{\ln d}{d}$ as $d \to \infty$ for every $\lambda > 0$.
3. **Open conjecture predicates and conditional reduction**:
   - `SimpleGraph.SatisfiesTriangleFreeOccupancyBound`: graph-level predicate
     $G.\mathrm{CliqueFree}\ 3 \implies \mathrm{occupancyLowerBound}(\lambda, d(G))\,|V| \le
     \mathrm{hardCoreOccupancy}(G, \lambda)$.
   - `SimpleGraph.PreciseTriangleFreeOccupancyConjecture`: the precise $\lambda \in (0, 1]$
     conjecture of Buys--van den Heuvel--Kang.
   - `SimpleGraph.TriangleFreeOccupancyConjecture`: the asymptotic $\lambda = 1$ conjecture
     $\frac{Z_G'(1)}{Z_G(1)} \ge (1 + o(1)) \frac{\ln d}{d} |V|$ as $d \to \infty$, with
     universe-polymorphic `[Fintype V]` equivalences, Landau $1 + o(1)$ function equivalence, and
     the proof under standard Lean axioms that `PreciseTriangleFreeOccupancyConjecture` implies
     `TriangleFreeOccupancyConjecture`.
4. **Unconditional regimes and hypothesis-sharpness witnesses**:
   Proofs under standard Lean axioms that `SatisfiesTriangleFreeOccupancyBound` holds for empty
   graphs, all edgeless graphs $\bot$ across $\lambda \in [0, 1]$, the complete bipartite graph
   $K_{2,2}$ and the $4$-cycle $C_4$ across all $\lambda \ge 0$, and $K_2$ at $\lambda = 1$; paired
   with sharpness counterexamples $K_{19}$ at $\lambda = 1$ (showing `CliqueFree 3` is essential)
   and $\bot_{K_1}$ at $\lambda = 10$ (showing $\lambda \le 1$ cannot be dropped).

## Main declarations

- `SimpleGraph.hardCoreOccupancy`, `SimpleGraph.hardCoreOccupancy_def`,
  `SimpleGraph.hardCoreOccupancy_eq_eval_map_derivative`,
  `SimpleGraph.hardCoreOccupancy_eq_eval_derivative_map`,
  `SimpleGraph.X_mul_derivative_independencePolynomial`,
  `SimpleGraph.hardCoreOccupancy_eq_sum_div`,
  `SimpleGraph.hardCoreOccupancy_eq_sum_indepSetCount_div`,
  `SimpleGraph.hardCoreOccupancy_zero`, `SimpleGraph.hardCoreOccupancy_one`,
  `SimpleGraph.hardCoreOccupancy_one_eq_eval_derivative`,
  `SimpleGraph.hardCoreOccupancy_nonneg`, `SimpleGraph.hardCoreOccupancy_le_indepNum`,
  `SimpleGraph.hardCoreOccupancy_le_card`, `SimpleGraph.hardCoreOccupancy_isEmpty`,
  `SimpleGraph.Iso.hardCoreOccupancy_eq`, `SimpleGraph.hardCoreOccupancy_sum`,
  `SimpleGraph.hardCoreOccupancy_sum_of_nonneg`, `SimpleGraph.hardCoreOccupancy_bot_boxProd`,
  `SimpleGraph.independencePolynomial_bot`, `SimpleGraph.hardCoreOccupancy_bot`,
  `SimpleGraph.independencePolynomial_top`, `SimpleGraph.hardCoreOccupancy_top`,
  `SimpleGraph.hardCoreOccupancy_completeBipartiteGraph`.
- `SimpleGraph.occupancyLowerBound`, `SimpleGraph.occupancyLowerBound_def`,
  `SimpleGraph.occupancyLowerBound_two`, `SimpleGraph.occupancyLowerBound_zero`,
  `SimpleGraph.occupancyLowerBound_eq_of_ne`, `SimpleGraph.occupancyLowerBound_zero_left`,
  `SimpleGraph.occupancyLowerBound_pos`, `SimpleGraph.occupancyLowerBound_nonneg`,
  `SimpleGraph.tendsto_occupancyLowerBound_two`, `SimpleGraph.continuousOn_occupancyLowerBound`,
  `SimpleGraph.tendsto_occupancyLowerBound_div_log_div_atTop`,
  `SimpleGraph.tendsto_occupancyLowerBound_one_div_log_div_atTop`.
- `SimpleGraph.SatisfiesTriangleFreeOccupancyBound`,
  `SimpleGraph.satisfiesTriangleFreeOccupancyBound_def`,
  `SimpleGraph.satisfiesTriangleFreeOccupancyBound_iff`,
  `SimpleGraph.Iso.satisfiesTriangleFreeOccupancyBound_iff`,
  `SimpleGraph.satisfiesTriangleFreeOccupancyBound_bot_boxProd`,
  `SimpleGraph.PreciseTriangleFreeOccupancyConjecture`,
  `SimpleGraph.preciseTriangleFreeOccupancyConjecture_def`,
  `SimpleGraph.preciseTriangleFreeOccupancyConjecture_iff_forall_fintype`,
  `SimpleGraph.PreciseTriangleFreeOccupancyConjecture.satisfies`,
  `SimpleGraph.TriangleFreeOccupancyConjecture`,
  `SimpleGraph.triangleFreeOccupancyConjecture_def`,
  `SimpleGraph.triangleFreeOccupancyConjecture_iff_forall_fintype`,
  `SimpleGraph.TriangleFreeOccupancyConjecture.eventually_le`,
  `SimpleGraph.triangleFreeOccupancyConjecture_iff_exists_tendsto_zero`,
  `SimpleGraph.PreciseTriangleFreeOccupancyConjecture.triangleFreeOccupancyConjecture`.
- `SimpleGraph.satisfiesTriangleFreeOccupancyBound_isEmpty`,
  `SimpleGraph.satisfiesTriangleFreeOccupancyBound_bot`,
  `SimpleGraph.satisfiesTriangleFreeOccupancyBound_completeBipartiteGraph_two`,
  `SimpleGraph.satisfiesTriangleFreeOccupancyBound_cycleGraph_four`,
  `SimpleGraph.satisfiesTriangleFreeOccupancyBound_top_fin_two_one`,
  `SimpleGraph.hardCoreOccupancy_top_fin_nineteen_lt_occupancyLowerBound`,
  `SimpleGraph.not_satisfiesTriangleFreeOccupancyBound_bot_fin_one_ten`.
-/

@[expose] public section

open Filter
open scoped BigOperators Finset Topology

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Hard-Core Occupancy and Basic Identities -/

section HardCoreOccupancy

variable {V W : Type*}

/-- The **hard-core occupancy** (expected independent-set size) of a finite simple graph `G` at
fugacity `lam : ℝ`, defined from `G.independencePolynomial` as
$\lambda Z_G'(\lambda) / Z_G(\lambda)$. -/
noncomputable def hardCoreOccupancy [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  (lam * Polynomial.aeval lam G.independencePolynomial.derivative) /
    Polynomial.aeval lam G.independencePolynomial

/-- Definitional expansion of `SimpleGraph.hardCoreOccupancy`. -/
theorem hardCoreOccupancy_def [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    G.hardCoreOccupancy lam =
      (lam * Polynomial.aeval lam G.independencePolynomial.derivative) /
        Polynomial.aeval lam G.independencePolynomial :=
  rfl

/-- `G.hardCoreOccupancy lam` expressed using `Polynomial.map (Int.castRingHom ℝ)` on the
derivative of `G.independencePolynomial`. -/
theorem hardCoreOccupancy_eq_eval_map_derivative [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    G.hardCoreOccupancy lam =
      (lam * Polynomial.eval lam
        (Polynomial.map (Int.castRingHom ℝ) G.independencePolynomial.derivative)) /
        Polynomial.aeval lam G.independencePolynomial := by
  rw [hardCoreOccupancy_def, Polynomial.eval_map]; rfl

/-- `G.hardCoreOccupancy lam` expressed using the derivative of the real-cast polynomial
`Polynomial.map (Int.castRingHom ℝ) G.independencePolynomial`. -/
theorem hardCoreOccupancy_eq_eval_derivative_map [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    G.hardCoreOccupancy lam =
      (lam * Polynomial.eval lam
        (Polynomial.map (Int.castRingHom ℝ) G.independencePolynomial).derivative) /
        Polynomial.aeval lam G.independencePolynomial := by
  rw [hardCoreOccupancy_eq_eval_map_derivative, Polynomial.derivative_map]

/-- Polynomial identity `X * Z_G'(X) = ∑ I ∈ G.indepFinsets, C |I| * X ^ |I|`. -/
theorem X_mul_derivative_independencePolynomial [Fintype V] (G : SimpleGraph V) :
    Polynomial.X * G.independencePolynomial.derivative =
      ∑ I ∈ G.indepFinsets, Polynomial.C (I.card : ℤ) * Polynomial.X ^ I.card := by
  rw [independencePolynomial_def, Polynomial.derivative_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Polynomial.derivative_X_pow]
  rcases Nat.eq_zero_or_pos I.card with h0 | hpos
  · simp [h0]
  · rw [← mul_assoc, mul_comm Polynomial.X (Polynomial.C (I.card : ℤ)), mul_assoc,
      ← pow_succ', Nat.sub_add_cancel hpos]

/-- Subset-sum identity for `SimpleGraph.hardCoreOccupancy`:
`G.hardCoreOccupancy lam = (∑ I ∈ G.indepFinsets, |I| * lam ^ |I|) / Z_G(lam)`. -/
theorem hardCoreOccupancy_eq_sum_div [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    G.hardCoreOccupancy lam =
      (∑ I ∈ G.indepFinsets, (I.card : ℝ) * lam ^ I.card) /
        Polynomial.aeval lam G.independencePolynomial := by
  rw [hardCoreOccupancy_def]
  congr 1
  have h := congrArg (Polynomial.aeval lam) G.X_mul_derivative_independencePolynomial
  simpa [map_mul, map_sum, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] using h

/-- Size-stratified identity for `SimpleGraph.hardCoreOccupancy`:
`G.hardCoreOccupancy lam = (∑ k ≤ |V|, k * i_k(G) * lam ^ k) / Z_G(lam)`. -/
theorem hardCoreOccupancy_eq_sum_indepSetCount_div [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    G.hardCoreOccupancy lam =
      (∑ k ∈ Finset.range (Fintype.card V + 1),
          (k : ℝ) * (G.indepSetCount k : ℝ) * lam ^ k) /
        Polynomial.aeval lam G.independencePolynomial := by
  rw [hardCoreOccupancy_def]
  congr 1
  have hpoly : Polynomial.X * G.independencePolynomial.derivative =
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        Polynomial.C ((k : ℤ) * (G.indepSetCount k : ℤ)) * Polynomial.X ^ k := by
    rw [G.independencePolynomial_eq_sum_indepSetCount, Polynomial.derivative_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_C_mul_X_pow]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [Polynomial.C_mul]
      calc Polynomial.X *
            (Polynomial.C (G.indepSetCount k : ℤ) * Polynomial.C (k : ℤ) *
              Polynomial.X ^ (k - 1))
          = Polynomial.C (k : ℤ) * Polynomial.C (G.indepSetCount k : ℤ) *
              (Polynomial.X * Polynomial.X ^ (k - 1)) := by ring
        _ = Polynomial.C (k : ℤ) * Polynomial.C (G.indepSetCount k : ℤ) *
              Polynomial.X ^ k := by
            rw [← pow_succ', Nat.sub_add_cancel hk]
        _ = Polynomial.C ((k : ℤ) * (G.indepSetCount k : ℤ)) * Polynomial.X ^ k := by
            rw [Polynomial.C_mul]
  have h := congrArg (Polynomial.aeval lam) hpoly
  simpa [map_mul, map_sum, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, mul_assoc] using h

/-- At fugacity `0`, `G.hardCoreOccupancy 0 = 0`. -/
@[simp, grind =]
theorem hardCoreOccupancy_zero [Fintype V] (G : SimpleGraph V) :
    G.hardCoreOccupancy 0 = 0 := by
  simp [hardCoreOccupancy_def]

/-- At fugacity `1`, `G.hardCoreOccupancy 1` equals the average cardinality of an independent set
of `G`: `(∑ I ∈ G.indepFinsets, |I|) / i(G)`. -/
theorem hardCoreOccupancy_one [Fintype V] (G : SimpleGraph V) :
    G.hardCoreOccupancy 1 =
      (∑ I ∈ G.indepFinsets, (I.card : ℝ)) / (G.merrifieldSimmonsIndex : ℝ) := by
  rw [hardCoreOccupancy_eq_sum_div, aeval_one_independencePolynomial]
  simp

/-- At fugacity `1`, `G.hardCoreOccupancy 1 = Z_G'(1) / i(G)`. -/
theorem hardCoreOccupancy_one_eq_eval_derivative [Fintype V] (G : SimpleGraph V) :
    G.hardCoreOccupancy 1 =
      Polynomial.aeval (1 : ℝ) G.independencePolynomial.derivative /
        (G.merrifieldSimmonsIndex : ℝ) := by
  rw [hardCoreOccupancy_def, one_mul, aeval_one_independencePolynomial]

/-- For every nonnegative fugacity `0 ≤ lam`, `0 ≤ G.hardCoreOccupancy lam`. -/
theorem hardCoreOccupancy_nonneg [Fintype V] (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ G.hardCoreOccupancy lam := by
  rw [hardCoreOccupancy_eq_sum_div]
  refine div_nonneg (Finset.sum_nonneg fun I _ ↦ ?_) (aeval_independencePolynomial_nonneg G hlam)
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hlam _)

/-- For every nonnegative fugacity `0 ≤ lam`, `G.hardCoreOccupancy lam ≤ G.indepNum`. -/
theorem hardCoreOccupancy_le_indepNum [Fintype V] (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    G.hardCoreOccupancy lam ≤ (G.indepNum : ℝ) := by
  rw [hardCoreOccupancy_eq_sum_div,
    div_le_iff₀ (aeval_independencePolynomial_pos G hlam),
    aeval_independencePolynomial_eq_sum_indepFinsets G, Finset.mul_sum]
  refine Finset.sum_le_sum fun I hI ↦ ?_
  have hle : (I.card : ℝ) ≤ (G.indepNum : ℝ) :=
    Nat.cast_le.mpr (((G.mem_indepFinsets I).mp hI).card_le_indepNum)
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg hlam _)

/-- For every nonnegative fugacity `0 ≤ lam`, `G.hardCoreOccupancy lam ≤ Fintype.card V`. -/
theorem hardCoreOccupancy_le_card [Fintype V] (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    G.hardCoreOccupancy lam ≤ (Fintype.card V : ℝ) := by
  refine (G.hardCoreOccupancy_le_indepNum hlam).trans ?_
  have hnat : G.indepNum ≤ Fintype.card V := by
    rw [← cliqueNum_compl, ← Nat.card_eq_fintype_card]
    exact Gᶜ.cliqueNum_le_natCard
  exact Nat.cast_le.mpr hnat

/-- On an empty vertex type, `G.hardCoreOccupancy lam = 0` for all `lam`. -/
@[simp, grind =]
theorem hardCoreOccupancy_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (lam : ℝ) :
    G.hardCoreOccupancy lam = 0 := by
  simp [hardCoreOccupancy_def]

/-- Graph isomorphisms preserve `SimpleGraph.hardCoreOccupancy`. -/
theorem Iso.hardCoreOccupancy_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (lam : ℝ) :
    G.hardCoreOccupancy lam = H.hardCoreOccupancy lam := by
  rw [hardCoreOccupancy_def, hardCoreOccupancy_def, e.independencePolynomial_eq]

/-- Additivity of `SimpleGraph.hardCoreOccupancy` under disjoint union `G ⊕g H` whenever both
partition function evaluations are nonzero. -/
theorem hardCoreOccupancy_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    {lam : ℝ} (hG : Polynomial.aeval lam G.independencePolynomial ≠ 0)
    (hH : Polynomial.aeval lam H.independencePolynomial ≠ 0) :
    (G ⊕g H).hardCoreOccupancy lam = G.hardCoreOccupancy lam + H.hardCoreOccupancy lam := by
  rw [hardCoreOccupancy_def, hardCoreOccupancy_def, hardCoreOccupancy_def,
    independencePolynomial_sum, Polynomial.derivative_mul, map_mul, map_add, map_mul, map_mul]
  field_simp [hG, hH]

/-- Additivity of `SimpleGraph.hardCoreOccupancy` under disjoint union `G ⊕g H` for all
nonnegative fugacities `0 ≤ lam`. -/
theorem hardCoreOccupancy_sum_of_nonneg [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) {lam : ℝ} (hlam : 0 ≤ lam) :
    (G ⊕g H).hardCoreOccupancy lam = G.hardCoreOccupancy lam + H.hardCoreOccupancy lam :=
  hardCoreOccupancy_sum G H (aeval_independencePolynomial_pos G hlam).ne'
    (aeval_independencePolynomial_pos H hlam).ne'

/-- Scaling of `SimpleGraph.hardCoreOccupancy` under `t` disjoint copies
`(⊥ : SimpleGraph (Fin t)) □ G` for `0 ≤ lam`. -/
theorem hardCoreOccupancy_bot_boxProd [Fintype V] (t : ℕ) (G : SimpleGraph V) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ((⊥ : SimpleGraph (Fin t)) □ G).hardCoreOccupancy lam =
      (t : ℝ) * G.hardCoreOccupancy lam := by
  rw [hardCoreOccupancy_def, hardCoreOccupancy_def, independencePolynomial_bot_boxProd]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have hG : Polynomial.aeval lam G.independencePolynomial ≠ 0 :=
      (aeval_independencePolynomial_pos G hlam).ne'
    have hGt : (Polynomial.aeval lam G.independencePolynomial) ^ t ≠ 0 := pow_ne_zero t hG
    rw [Polynomial.derivative_pow, map_pow, map_mul, map_mul, map_natCast, map_pow]
    have hpow : (Polynomial.aeval lam G.independencePolynomial) ^ t =
        (Polynomial.aeval lam G.independencePolynomial) ^ (t - 1) *
          Polynomial.aeval lam G.independencePolynomial := by
      rw [← pow_succ, Nat.sub_add_cancel ht]
    rw [hpow] at hGt ⊢
    have h1 : (Polynomial.aeval lam G.independencePolynomial) ^ (t - 1) ≠ 0 :=
      left_ne_zero_of_mul hGt
    field_simp [hG, h1]
    simp only [map_natCast]
    ring

/-- Closed form `(1 + X) ^ |V|` for the independence polynomial of an edgeless graph `⊥`. -/
theorem independencePolynomial_bot (V : Type*) [Fintype V] :
    (⊥ : SimpleGraph V).independencePolynomial = (1 + Polynomial.X) ^ Fintype.card V := by
  classical
  rw [independencePolynomial_eq_sum_indepSetCount, add_comm 1 Polynomial.X,
    add_pow Polynomial.X (1 : Polynomial ℤ) (Fintype.card V)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcount : (⊥ : SimpleGraph V).indepSetCount k = (Fintype.card V).choose k := by
    rw [indepSetCount_eq_card_indepSetFinset, ← Finset.card_univ, ← Finset.card_powersetCard]
    congr 1
    ext I
    simp only [mem_indepSetFinset_iff, isNIndepSet_iff, Finset.mem_powersetCard, IsIndepSet,
      bot_adj]
    exact ⟨fun h ↦ ⟨Finset.subset_univ _, h.2⟩,
      fun h ↦ ⟨fun _ _ _ _ _ ↦ not_false, h.2⟩⟩
  rw [hcount, one_pow, mul_one, ← Polynomial.C_eq_natCast, mul_comm]

/-- Closed form `|V| * (lam / (1 + lam))` for the hard-core occupancy of an edgeless graph `⊥`
(valid for every `lam : ℝ`). -/
@[simp]
theorem hardCoreOccupancy_bot [Fintype V] (lam : ℝ) :
    (⊥ : SimpleGraph V).hardCoreOccupancy lam = (Fintype.card V : ℝ) * (lam / (1 + lam)) := by
  rw [hardCoreOccupancy_def, independencePolynomial_bot, Polynomial.derivative_pow,
    Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X, zero_add,
    mul_one]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · simp [hn]
  · simp only [map_mul, map_natCast, map_pow, map_add, map_one, Polynomial.aeval_X]
    by_cases h1 : 1 + lam = 0
    · rcases Nat.eq_or_lt_of_le hn with h1n | h1n
      · simp [← h1n, h1]
      · have hsub : Fintype.card V - 1 ≠ 0 := by omega
        simp [h1, zero_pow hsub, zero_pow hn.ne']
    · have hpow : (1 + lam) ^ Fintype.card V =
          (1 + lam) ^ (Fintype.card V - 1) * (1 + lam) := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      have hne : (1 + lam) ^ (Fintype.card V - 1) ≠ 0 := pow_ne_zero _ h1
      rw [hpow]
      field_simp [h1, hne]

/-- Closed form `1 + C |V| * X` for the independence polynomial of a complete graph `⊤`. -/
theorem independencePolynomial_top (V : Type*) [Fintype V] :
    (⊤ : SimpleGraph V).independencePolynomial =
      1 + Polynomial.C (Fintype.card V : ℤ) * Polynomial.X := by
  classical
  rw [independencePolynomial_def]
  have hsub : (⊤ : SimpleGraph V).indepFinsets =
      insert ∅ ((Finset.univ : Finset V).image fun v : V ↦ ({v} : Finset V)) := by
    ext I
    simp only [mem_indepFinsets, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hI
      by_cases h0 : I = ∅
      · exact Or.inl h0
      · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr h0
        refine Or.inr ⟨v, eq_comm.mp ?_⟩
        ext w
        simp only [Finset.mem_singleton]
        refine ⟨fun hw ↦ by_contra fun hne ↦ ?_, fun hw ↦ hw ▸ hv⟩
        exact hI (Finset.mem_coe.mpr hw) (Finset.mem_coe.mpr hv) hne hne
    · rintro (rfl | ⟨v, rfl⟩)
      · simp
      · simp [IsIndepSet]
  rw [hsub, Finset.sum_insert (by simp),
    Finset.sum_image (by intro _ _ _ _ h; exact Finset.singleton_injective h)]
  simp

/-- Closed form `|V| * lam / (1 + |V| * lam)` for the hard-core occupancy of a complete graph `⊤`.
-/
@[simp]
theorem hardCoreOccupancy_top [Fintype V] (lam : ℝ) :
    (⊤ : SimpleGraph V).hardCoreOccupancy lam =
      (Fintype.card V : ℝ) * lam / (1 + (Fintype.card V : ℝ) * lam) := by
  rw [hardCoreOccupancy_def, independencePolynomial_top, Polynomial.derivative_add,
    Polynomial.derivative_one, Polynomial.derivative_C_mul_X, zero_add]
  simp [mul_comm]

/-- Closed form for the hard-core occupancy of the complete bipartite graph $K_{d,d}$:
`(2 * d * lam * (1 + lam) ^ (d - 1)) / (2 * (1 + lam) ^ d - 1)`. -/
theorem hardCoreOccupancy_completeBipartiteGraph (d : ℕ) (lam : ℝ) :
    (completeBipartiteGraph (Fin d) (Fin d)).hardCoreOccupancy lam =
      (2 * (d : ℝ) * lam * (1 + lam) ^ (d - 1)) / (2 * (1 + lam) ^ d - 1) := by
  rw [hardCoreOccupancy_def, independencePolynomial_completeBipartiteGraph,
    Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero, Polynomial.derivative_mul,
    Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_pow,
    Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_X, zero_add,
    mul_one]
  simp only [map_sub, map_mul, map_ofNat, map_natCast, map_pow, map_add, map_one,
    Polynomial.aeval_X]
  ring

end HardCoreOccupancy

/-! ### 2. Lambert $W$ Occupancy Lower-Bound Function -/

section OccupancyBound

/-- The precise occupancy lower-bound function of Buys--van den Heuvel--Kang:
$(W(\lambda d) - W(2\lambda)) / (d - 2)$ for $d \ne 2$, continuously extended to
$W(2\lambda) / (2(1 + W(2\lambda)))$ at $d = 2$. -/
noncomputable def occupancyLowerBound (lam d : ℝ) : ℝ :=
  if d = 2 then
    Real.lambertW (2 * lam) / (2 * (1 + Real.lambertW (2 * lam)))
  else
    (Real.lambertW (lam * d) - Real.lambertW (2 * lam)) / (d - 2)

/-- Definitional expansion of `SimpleGraph.occupancyLowerBound`. -/
theorem occupancyLowerBound_def (lam d : ℝ) :
    occupancyLowerBound lam d =
      if d = 2 then
        Real.lambertW (2 * lam) / (2 * (1 + Real.lambertW (2 * lam)))
      else
        (Real.lambertW (lam * d) - Real.lambertW (2 * lam)) / (d - 2) :=
  rfl

/-- Value of `SimpleGraph.occupancyLowerBound` at `d = 2`. -/
@[simp, grind =]
theorem occupancyLowerBound_two (lam : ℝ) :
    occupancyLowerBound lam 2 = Real.lambertW (2 * lam) / (2 * (1 + Real.lambertW (2 * lam))) := by
  simp [occupancyLowerBound_def]

/-- Value of `SimpleGraph.occupancyLowerBound` at `d = 0`. -/
@[simp, grind =]
theorem occupancyLowerBound_zero (lam : ℝ) :
    occupancyLowerBound lam 0 = Real.lambertW (2 * lam) / 2 := by
  rw [occupancyLowerBound_def]
  split_ifs with h
  · norm_num at h
  · simp [neg_div, div_neg]

/-- Formula for `SimpleGraph.occupancyLowerBound` away from `d = 2`. -/
theorem occupancyLowerBound_eq_of_ne {lam d : ℝ} (hd : d ≠ 2) :
    occupancyLowerBound lam d = (Real.lambertW (lam * d) - Real.lambertW (2 * lam)) / (d - 2) := by
  simp [occupancyLowerBound_def, hd]

/-- Vanishing of `SimpleGraph.occupancyLowerBound` at `lam = 0`. -/
@[simp, grind =]
theorem occupancyLowerBound_zero_left (d : ℝ) : occupancyLowerBound 0 d = 0 := by
  rw [occupancyLowerBound_def]
  split_ifs <;> simp

private lemma neg_exp_neg_one_lt_zero : -Real.exp (-1) < 0 :=
  neg_lt_zero.mpr (Real.exp_pos (-1))

/-- Strict positivity of `SimpleGraph.occupancyLowerBound` for `0 < lam` and `0 ≤ d`. -/
theorem occupancyLowerBound_pos {lam d : ℝ} (hlam : 0 < lam) (hd : 0 ≤ d) :
    0 < occupancyLowerBound lam d := by
  rw [occupancyLowerBound_def]
  rcases lt_trichotomy d 2 with hlt | rfl | hgt
  · split_ifs with h2
    · exact absurd h2 hlt.ne
    · have hx1 : -Real.exp (-1) ≤ lam * d :=
        neg_exp_neg_one_lt_zero.le.trans (mul_nonneg hlam.le hd)
      have hx2 : -Real.exp (-1) ≤ 2 * lam :=
        neg_exp_neg_one_lt_zero.le.trans (by linarith)
      have hW : Real.lambertW (lam * d) < Real.lambertW (2 * lam) :=
        Real.lambertW_strictMonoOn hx1 hx2 (by nlinarith)
      exact div_pos_of_neg_of_neg (sub_neg.mpr hW) (sub_neg.mpr hlt)
  · split_ifs with h2
    · have hW : 0 < Real.lambertW (2 * lam) := Real.lambertW_pos (by linarith)
      positivity
    · exact absurd rfl h2
  · split_ifs with h2
    · exact absurd h2 hgt.ne'
    · have hx1 : -Real.exp (-1) ≤ 2 * lam :=
        neg_exp_neg_one_lt_zero.le.trans (by linarith)
      have hx2 : -Real.exp (-1) ≤ lam * d :=
        neg_exp_neg_one_lt_zero.le.trans (mul_nonneg hlam.le hd)
      have hW : Real.lambertW (2 * lam) < Real.lambertW (lam * d) :=
        Real.lambertW_strictMonoOn hx1 hx2 (by nlinarith)
      exact div_pos (sub_pos.mpr hW) (sub_pos.mpr hgt)

/-- Nonnegativity of `SimpleGraph.occupancyLowerBound` for `0 ≤ lam` and `0 ≤ d`. -/
theorem occupancyLowerBound_nonneg {lam d : ℝ} (hlam : 0 ≤ lam) (hd : 0 ≤ d) :
    0 ≤ occupancyLowerBound lam d := by
  rcases hlam.eq_or_lt with rfl | hpos
  · simp
  · exact (occupancyLowerBound_pos hpos hd).le

/-- Continuity of `d ↦ occupancyLowerBound lam d` at the removable singularity `d = 2` for every
`0 ≤ lam`. -/
theorem tendsto_occupancyLowerBound_two {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (occupancyLowerBound lam) (𝓝 2) (𝓝 (occupancyLowerBound lam 2)) := by
  rcases hlam.eq_or_lt with rfl | hpos
  · have hfn : occupancyLowerBound 0 = fun _ : ℝ ↦ 0 := funext occupancyLowerBound_zero_left
    rw [hfn]
    exact tendsto_const_nhds
  · have hx : -Real.exp (-1) < lam * 2 := neg_exp_neg_one_lt_zero.trans (by linarith)
    have hW : HasDerivAt Real.lambertW
        (Real.lambertW (lam * 2) / (lam * 2 * (1 + Real.lambertW (lam * 2)))) (lam * 2) :=
      Real.hasDerivAt_lambertW_of_ne_zero hx (by linarith)
    have hlin : HasDerivAt (fun d : ℝ ↦ lam * d) lam 2 := by
      simpa using (hasDerivAt_id (2 : ℝ)).const_mul lam
    have hcomp : HasDerivAt (fun d : ℝ ↦ Real.lambertW (lam * d))
        (occupancyLowerBound lam 2) 2 := by
      rw [occupancyLowerBound_two]
      refine (hW.comp 2 hlin).congr_deriv ?_
      have hden : 1 + Real.lambertW (2 * lam) ≠ 0 := by
        linarith [Real.lambertW_pos (by linarith : 0 < 2 * lam)]
      rw [mul_comm lam 2]
      field_simp [hpos.ne', hden]
    have hslope : Tendsto (slope (fun d : ℝ ↦ Real.lambertW (lam * d)) 2)
        (𝓝[≠] 2) (𝓝 (occupancyLowerBound lam 2)) :=
      hasDerivAt_iff_tendsto_slope.mp hcomp
    have hne : Tendsto (occupancyLowerBound lam) (𝓝[≠] 2) (𝓝 (occupancyLowerBound lam 2)) := by
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with d hd
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hd
      rw [slope_def_field, occupancyLowerBound_eq_of_ne hd, mul_comm 2 lam]
    rw [← nhdsWithin_univ, ← Set.compl_union_self ({(2 : ℝ)}), nhdsWithin_union,
      nhdsWithin_singleton]
    exact hne.sup (pure_le_nhds _)

/-- For every `0 ≤ lam`, `d ↦ occupancyLowerBound lam d` is continuous on `[0, ∞)`. -/
theorem continuousOn_occupancyLowerBound {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousOn (occupancyLowerBound lam) (Set.Ici 0) := by
  intro d hd
  by_cases hd2 : d = 2
  · subst hd2
    exact (show ContinuousAt (occupancyLowerBound lam) 2 from
      tendsto_occupancyLowerBound_two hlam).continuousWithinAt
  · have hlim : ContinuousAt (fun t : ℝ ↦
        (Real.lambertW (lam * t) - Real.lambertW (2 * lam)) / (t - 2)) d := by
      have hx : -Real.exp (-1) < lam * d :=
        neg_exp_neg_one_lt_zero.trans_le (mul_nonneg hlam hd)
      refine (((Real.continuousAt_lambertW hx).comp
        (continuous_const.mul continuous_id).continuousAt).sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hd2)
    have hcongr : ContinuousAt (occupancyLowerBound lam) d := by
      rw [ContinuousAt]
      have ht := hlim.tendsto
      rw [← occupancyLowerBound_eq_of_ne hd2] at ht
      refine ht.congr' ?_
      filter_upwards [isOpen_ne.mem_nhds hd2] with t ht'
      exact (occupancyLowerBound_eq_of_ne ht').symm
    exact hcongr.continuousWithinAt

/-- Asymptotic equivalence `occupancyLowerBound lam d ~ log d / d` as `d → ∞` for every `lam > 0`.
-/
theorem tendsto_occupancyLowerBound_div_log_div_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun d : ℝ ↦ occupancyLowerBound lam d / (Real.log d / d)) atTop (𝓝 1) := by
  have hW_div : Tendsto (fun d : ℝ ↦ Real.lambertW (lam * d) / Real.log (lam * d))
      atTop (𝓝 1) :=
    Real.tendsto_lambertW_div_log_atTop.comp (tendsto_id.const_mul_atTop hlam)
  have hlog_ratio : Tendsto (fun d : ℝ ↦ Real.log lam / Real.log d + 1) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := Real.log lam)).div_atTop
      Real.tendsto_log_atTop).add (tendsto_const_nhds (x := (1 : ℝ)))
  have hW2_div : Tendsto (fun d : ℝ ↦ Real.lambertW (2 * lam) / Real.log d) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := Real.lambertW (2 * lam))).div_atTop Real.tendsto_log_atTop
  have hdeg_ratio : Tendsto (fun d : ℝ ↦ (1 - 2 / d)⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun d : ℝ ↦ 1 - 2 / d) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
    simpa using h1.inv₀ one_ne_zero
  have hprod : Tendsto
      (fun d : ℝ ↦ ((Real.lambertW (lam * d) / Real.log (lam * d)) *
        (Real.log lam / Real.log d + 1) - Real.lambertW (2 * lam) / Real.log d) *
        (1 - 2 / d)⁻¹) atTop (𝓝 1) := by
    simpa using (((hW_div.mul hlog_ratio).sub hW2_div).mul hdeg_ratio)
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 2 (Real.exp 1 / lam))] with d hd
  have hd2 : 2 < d := lt_of_le_of_lt (le_max_left _ _) hd
  have hd0 : 0 < d := by linarith
  have hd1 : 1 < d := by linarith
  have hlamd : Real.exp 1 < lam * d := by
    have h1 := lt_of_le_of_lt (le_max_right _ _) hd
    exact (div_lt_iff₀' hlam).mp h1
  have hlogd_ne : Real.log d ≠ 0 := (Real.log_pos hd1).ne'
  have hloglamd_ne : Real.log (lam * d) ≠ 0 :=
    (Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hlamd)).ne'
  have hd_sub_2 : d - 2 ≠ 0 := sub_ne_zero.mpr hd2.ne'
  rw [Real.log_mul hlam.ne' hd0.ne'] at hloglamd_ne
  rw [occupancyLowerBound_eq_of_ne hd2.ne', Real.log_mul hlam.ne' hd0.ne', mul_comm 2 lam]
  field_simp [hd0.ne', hd_sub_2, hlogd_ne, hloglamd_ne]

/-- At `lam = 1`, `occupancyLowerBound 1 d / (Real.log d / d) → 1` as `d → ∞`. -/
theorem tendsto_occupancyLowerBound_one_div_log_div_atTop :
    Tendsto (fun d : ℝ ↦ occupancyLowerBound 1 d / (Real.log d / d)) atTop (𝓝 1) :=
  tendsto_occupancyLowerBound_div_log_div_atTop zero_lt_one

end OccupancyBound

/-! ### 3. Open Conjecture Predicates and Conditional Reductions -/

section Conjectures

universe u

private def isoMapEquiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.map e.toEmbedding :=
  ⟨e, fun {a b} ↦
    ⟨fun ⟨_, _, _, hadj, ha, hb⟩ ↦ by rw [← e.injective ha, ← e.injective hb]; exact hadj,
      fun hadj ↦ ⟨fun h ↦ G.ne_of_adj hadj (e.injective h), a, b, hadj, rfl, rfl⟩⟩⟩

private lemma cliqueFree_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} : G.CliqueFree k ↔ H.CliqueFree k := by
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · refine h (s.map e.symm.toEquiv.toEmbedding) ⟨fun a ha b hb hab ↦ ?_, by simpa using hs.2⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    exact e.symm.map_adj_iff.mpr (hs.1 ha' hb' fun hEq ↦ hab (congrArg e.symm hEq))
  · refine h (s.map e.toEquiv.toEmbedding) ⟨fun a ha b hb hab ↦ ?_, by simpa using hs.2⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    exact e.map_adj_iff.mpr (hs.1 ha' hb' fun hEq ↦ hab (congrArg e hEq))

/-- A finite simple graph `G` **satisfies the triangle-free occupancy bound** at fugacity `lam`
if `G.CliqueFree 3` implies
`occupancyLowerBound lam G.averageDegree * |V| ≤ G.hardCoreOccupancy lam`. -/
def SatisfiesTriangleFreeOccupancyBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ) : Prop :=
  G.CliqueFree 3 →
    occupancyLowerBound lam G.averageDegree * (Fintype.card V : ℝ) ≤ G.hardCoreOccupancy lam

/-- Definitional expansion of `SimpleGraph.SatisfiesTriangleFreeOccupancyBound`. -/
theorem satisfiesTriangleFreeOccupancyBound_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : ℝ) :
    G.SatisfiesTriangleFreeOccupancyBound lam =
      (G.CliqueFree 3 →
        occupancyLowerBound lam G.averageDegree * (Fintype.card V : ℝ) ≤
          G.hardCoreOccupancy lam) :=
  rfl

/-- Logical characterization of `SimpleGraph.SatisfiesTriangleFreeOccupancyBound`. -/
@[simp, grind =]
theorem satisfiesTriangleFreeOccupancyBound_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam : ℝ} :
    G.SatisfiesTriangleFreeOccupancyBound lam ↔
      (G.CliqueFree 3 →
        occupancyLowerBound lam G.averageDegree * (Fintype.card V : ℝ) ≤
          G.hardCoreOccupancy lam) :=
  Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.SatisfiesTriangleFreeOccupancyBound`. -/
theorem Iso.satisfiesTriangleFreeOccupancyBound_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (lam : ℝ) :
    G.SatisfiesTriangleFreeOccupancyBound lam ↔ H.SatisfiesTriangleFreeOccupancyBound lam := by
  have hcf : G.CliqueFree 3 ↔ H.CliqueFree 3 := cliqueFree_congr e
  have hd : G.averageDegree = H.averageDegree := e.averageDegree_eq
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hocc : G.hardCoreOccupancy lam = H.hardCoreOccupancy lam := e.hardCoreOccupancy_eq lam
  simp only [SatisfiesTriangleFreeOccupancyBound, hcf, hd, hcard, hocc]

private lemma cliqueFree_bot_boxProd_iff {ι V : Type*} (G : SimpleGraph V) {k : ℕ}
    (hk : 2 ≤ k) [Nonempty ι] :
    ((⊥ : SimpleGraph ι) □ G).CliqueFree k ↔ G.CliqueFree k := by
  classical
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    let f : V ↪ ι × V := ⟨fun v ↦ (i, v), fun _ _ heq ↦ congrArg Prod.snd heq⟩
    refine h (s.map f) ⟨fun a ha b hb hab ↦ ?_, by simpa using hs.2⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    exact bot_boxProd_adj.mpr ⟨rfl, hs.1 ha' hb' fun hEq ↦ hab (congrArg f hEq)⟩
  · have hpos : 0 < s.card := by rw [hs.2]; omega
    obtain ⟨⟨i₀, v₀⟩, hv₀⟩ := Finset.card_pos.mp hpos
    have hfst : ∀ x ∈ s, x.1 = i₀ := fun x hx ↦ by
      by_cases hxeq : x = (i₀, v₀)
      · rw [hxeq]
      · exact (bot_boxProd_adj.mp (hs.1 hx hv₀ hxeq)).1
    let emb : ι × V → V := Prod.snd
    refine h (s.image emb) ⟨fun a ha b hb hab ↦ ?_, ?_⟩
    · obtain ⟨⟨ia, a'⟩, ha', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨⟨ib, b'⟩, hb', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      have hne : (ia, a') ≠ (ib, b') := fun heq ↦ hab (congrArg Prod.snd heq)
      exact (bot_boxProd_adj.mp (hs.1 ha' hb' hne)).2
    · rw [← hs.2]
      refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
      exact Prod.ext ((hfst x hx).trans (hfst y hy).symm) hxy

private lemma averageDegree_bot_boxProd {V : Type*} [Fintype V] (t : ℕ) (ht : 0 < t)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel ((⊥ : SimpleGraph (Fin t)) □ G).Adj] :
    ((⊥ : SimpleGraph (Fin t)) □ G).averageDegree = G.averageDegree := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  cases isEmpty_or_nonempty V
  · simp
  · rw [averageDegree_eq_sum_degrees_div, averageDegree_eq_sum_degrees_div,
      Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    trans (∑ _i : Fin t, ∑ v : V, (G.degree v : ℝ)) / ((t : ℝ) * (Fintype.card V : ℝ))
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ congrArg Nat.cast ?_
      rw [degree, degree, neighborFinset, neighborFinset, Set.toFinset_card, Set.toFinset_card]
      let e : ↥(((⊥ : SimpleGraph (Fin t)) □ G).neighborSet (i, v)) ≃ ↥(G.neighborSet v) :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x.2, (bot_boxProd_adj.mp ((mem_neighborSet _ _ _).mp hx)).2⟩
          invFun := fun ⟨w, hw⟩ ↦
            ⟨(i, w), (mem_neighborSet _ _ _).mpr (bot_boxProd_adj.mpr ⟨rfl, hw⟩)⟩
          left_inv := fun ⟨⟨ix, vx⟩, hx⟩ ↦ Subtype.ext <| Prod.ext
            (bot_boxProd_adj.mp ((mem_neighborSet _ _ _).mp hx)).1 rfl
          right_inv := fun ⟨w, _⟩ ↦ rfl }
      convert Fintype.card_congr e
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
      rw [mul_div_mul_left _ _ ht_ne]

/-- Invariance of `SimpleGraph.SatisfiesTriangleFreeOccupancyBound` under taking `t ≥ 1` disjoint
copies `(⊥ : SimpleGraph (Fin t)) □ G` for `0 ≤ lam`. -/
theorem satisfiesTriangleFreeOccupancyBound_bot_boxProd {V : Type*} [Fintype V] {t : ℕ}
    (ht : 0 < t) (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel ((⊥ : SimpleGraph (Fin t)) □ G).Adj] {lam : ℝ} (hlam : 0 ≤ lam) :
    ((⊥ : SimpleGraph (Fin t)) □ G).SatisfiesTriangleFreeOccupancyBound lam ↔
      G.SatisfiesTriangleFreeOccupancyBound lam := by
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  rw [satisfiesTriangleFreeOccupancyBound_iff, satisfiesTriangleFreeOccupancyBound_iff,
    cliqueFree_bot_boxProd_iff G (by decide : 2 ≤ 3), averageDegree_bot_boxProd t ht G,
    hardCoreOccupancy_bot_boxProd t G hlam, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  refine imp_congr_right fun _ ↦ ?_
  rw [show occupancyLowerBound lam G.averageDegree * ((t : ℝ) * (Fintype.card V : ℝ)) =
      (t : ℝ) * (occupancyLowerBound lam G.averageDegree * (Fintype.card V : ℝ)) by ring]
  exact mul_le_mul_iff_right₀ ht_pos

/-- **Precise Triangle-Free Occupancy Conjecture** (P. Buys, J. van den Heuvel, and R. J. Kang,
*Triangle-free graphs with the fewest independent sets*, 2025, `arXiv:2503.10002`) (open):
for every fugacity $\lambda \in (0, 1]$ and every finite triangle-free graph $G = (V, E)$ of
average degree $d$,
$\frac{\lambda Z_G'(\lambda)}{Z_G(\lambda)} \ge \frac{W(\lambda d) - W(2\lambda)}{d - 2} |V|$
(continuously extended at $d = 2$ via `SimpleGraph.occupancyLowerBound`). -/
def PreciseTriangleFreeOccupancyConjecture : Prop :=
  ∀ (lam : ℝ), lam ∈ Set.Ioc (0 : ℝ) 1 →
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.SatisfiesTriangleFreeOccupancyBound lam

/-- Definitional expansion of `SimpleGraph.PreciseTriangleFreeOccupancyConjecture`. -/
theorem preciseTriangleFreeOccupancyConjecture_def :
    PreciseTriangleFreeOccupancyConjecture =
      (∀ (lam : ℝ), lam ∈ Set.Ioc (0 : ℝ) 1 →
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          G.SatisfiesTriangleFreeOccupancyBound lam) :=
  rfl

/-- `SimpleGraph.PreciseTriangleFreeOccupancyConjecture` holds if and only if every finite
triangle-free simple graph on an arbitrary `[Fintype V]` carrier satisfies
`SimpleGraph.SatisfiesTriangleFreeOccupancyBound lam` for all `lam ∈ Set.Ioc 0 1`. -/
theorem preciseTriangleFreeOccupancyConjecture_iff_forall_fintype :
    PreciseTriangleFreeOccupancyConjecture ↔
      ∀ (lam : ℝ), lam ∈ Set.Ioc (0 : ℝ) 1 →
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.SatisfiesTriangleFreeOccupancyBound lam :=
  ⟨fun h lam hlam V _ G _ ↦ by
      classical
      exact ((isoMapEquiv G (Fintype.equivFin V)).satisfiesTriangleFreeOccupancyBound_iff lam).mpr
        (h lam hlam (Fintype.card V) _),
    fun h lam hlam n G _ ↦ by
      classical
      exact ((isoMapEquiv G (Equiv.ulift.{u}.symm)).satisfiesTriangleFreeOccupancyBound_iff
        lam).mpr (h lam hlam _)⟩

/-- Universe-polymorphic elimination of `SimpleGraph.PreciseTriangleFreeOccupancyConjecture` to an
arbitrary `[Fintype V]` carrier. -/
theorem PreciseTriangleFreeOccupancyConjecture.satisfies
    (h : PreciseTriangleFreeOccupancyConjecture) {lam : ℝ} (hlam : lam ∈ Set.Ioc (0 : ℝ) 1)
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.SatisfiesTriangleFreeOccupancyBound lam :=
  (preciseTriangleFreeOccupancyConjecture_iff_forall_fintype.{u}.mp h) lam hlam G

/-- **Triangle-Free Occupancy Conjecture** (P. Buys, J. van den Heuvel, and R. J. Kang,
*Triangle-free graphs with the fewest independent sets*, 2025, `arXiv:2503.10002`) (open):
if $G = (V, E)$ is a triangle-free graph of average degree $d$, then
$\frac{Z_G'(1)}{Z_G(1)} \ge (1 + o(1)) \frac{\log d}{d} |V|$ as $d \to \infty$. -/
def TriangleFreeOccupancyConjecture : Prop :=
  ∀ ε > (0 : ℝ), ∃ d₀ : ℝ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.CliqueFree 3 → d₀ ≤ G.averageDegree →
        (1 - ε) * (Real.log G.averageDegree / G.averageDegree) * (n : ℝ) ≤
          G.hardCoreOccupancy 1

/-- Definitional expansion of `SimpleGraph.TriangleFreeOccupancyConjecture`. -/
theorem triangleFreeOccupancyConjecture_def :
    TriangleFreeOccupancyConjecture =
      (∀ ε > (0 : ℝ), ∃ d₀ : ℝ,
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          G.CliqueFree 3 → d₀ ≤ G.averageDegree →
            (1 - ε) * (Real.log G.averageDegree / G.averageDegree) * (n : ℝ) ≤
              G.hardCoreOccupancy 1) :=
  rfl

/-- `SimpleGraph.TriangleFreeOccupancyConjecture` holds if and only if the same asymptotic bound
holds over all finite simple graphs on arbitrary `[Fintype V]` carriers. -/
theorem triangleFreeOccupancyConjecture_iff_forall_fintype :
    TriangleFreeOccupancyConjecture ↔
      ∀ ε > (0 : ℝ), ∃ d₀ : ℝ,
        ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.CliqueFree 3 → d₀ ≤ G.averageDegree →
            (1 - ε) * (Real.log G.averageDegree / G.averageDegree) * (Fintype.card V : ℝ) ≤
              G.hardCoreOccupancy 1 := by
  constructor
  · intro h ε hε
    obtain ⟨d₀, hd₀⟩ := h ε hε
    refine ⟨d₀, fun {V} _ G _ hcf hd ↦ ?_⟩
    classical
    let iso := isoMapEquiv G (Fintype.equivFin V)
    have hcf' : (G.map (Fintype.equivFin V).toEmbedding).CliqueFree 3 :=
      (cliqueFree_congr iso).mp hcf
    have hd' : d₀ ≤ (G.map (Fintype.equivFin V).toEmbedding).averageDegree := by
      rwa [← iso.averageDegree_eq]
    have hbound := hd₀ (Fintype.card V) _ hcf' hd'
    simpa only [iso.hardCoreOccupancy_eq, iso.averageDegree_eq] using hbound
  · intro h ε hε
    obtain ⟨d₀, hd₀⟩ := h ε hε
    refine ⟨d₀, fun n G _ hcf hd ↦ ?_⟩
    classical
    let iso := isoMapEquiv G (Equiv.ulift.{u}.symm)
    have hcf' : (G.map (Equiv.ulift.{u}.symm).toEmbedding).CliqueFree 3 :=
      (cliqueFree_congr iso).mp hcf
    have hd' : d₀ ≤ (G.map (Equiv.ulift.{u}.symm).toEmbedding).averageDegree := by
      rwa [← iso.averageDegree_eq]
    have hbound := hd₀ _ hcf' hd'
    simpa only [iso.hardCoreOccupancy_eq, iso.averageDegree_eq, Fintype.card_ulift,
      Fintype.card_fin] using hbound

/-- Universe-polymorphic elimination of `SimpleGraph.TriangleFreeOccupancyConjecture` to an
arbitrary `[Fintype V]` carrier. -/
theorem TriangleFreeOccupancyConjecture.eventually_le
    (h : TriangleFreeOccupancyConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ d₀ : ℝ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.CliqueFree 3 → d₀ ≤ G.averageDegree →
        (1 - ε) * (Real.log G.averageDegree / G.averageDegree) * (Fintype.card V : ℝ) ≤
          G.hardCoreOccupancy 1 :=
  (triangleFreeOccupancyConjecture_iff_forall_fintype.{u}.mp h) ε hε

private lemma cliqueFree_three_completeBipartiteGraph (V W : Type*) :
    (completeBipartiteGraph V W).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card.mp (by rw [hs.2]; decide : 2 < #s)
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  · exact absurd (hs.1 ha hb hab) (by simp)
  · exact absurd (hs.1 ha hb hab) (by simp)
  · exact absurd (hs.1 ha hc hac) (by simp)
  · exact absurd (hs.1 hb hc hbc) (by simp)
  · exact absurd (hs.1 hb hc hbc) (by simp)
  · exact absurd (hs.1 ha hc hac) (by simp)
  · exact absurd (hs.1 ha hb hab) (by simp)
  · exact absurd (hs.1 ha hb hab) (by simp)

private lemma exists_cliqueFree_graph_ge_averageDegree (d : ℝ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.CliqueFree 3 ∧ d ≤ G.averageDegree ∧ 2 ≤ G.averageDegree := by
  classical
  let m : ℕ := max 2 ⌈d⌉₊
  have hm_pos : 0 < m := by omega
  let H := completeBipartiteGraph (Fin m) (Fin m)
  let e : (Fin m ⊕ Fin m) ≃ Fin (Fintype.card (Fin m ⊕ Fin m)) := Fintype.equivFin _
  let G : SimpleGraph (Fin (Fintype.card (Fin m ⊕ Fin m))) := H.map e.toEmbedding
  let iso : H ≃g G := isoMapEquiv H e
  have hcf : G.CliqueFree 3 :=
    (cliqueFree_congr iso).mp (cliqueFree_three_completeBipartiteGraph _ _)
  have : Nonempty (Fin m ⊕ Fin m) := ⟨Sum.inl ⟨0, hm_pos⟩⟩
  have havg : G.averageDegree = (m : ℝ) := by
    rw [← iso.averageDegree_eq, (isRegularOfDegree_completeBipartiteGraph m).averageDegree_eq]
  have hd_le : d ≤ (m : ℝ) := (Nat.le_ceil d).trans (Nat.cast_le.mpr (le_max_right 2 ⌈d⌉₊))
  have h2_le : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_left 2 ⌈d⌉₊)
  exact ⟨Fintype.card (Fin m ⊕ Fin m), G, inferInstance, hcf, havg ▸ hd_le, havg ▸ h2_le⟩

/-- **Asymptotic $1 + o(1)$ function equivalence**: `SimpleGraph.TriangleFreeOccupancyConjecture`
holds if and only if there exists a function $c(d) \to 0$ as $d \to \infty$ such that every
triangle-free finite simple graph with $d(G) \ge 2$ satisfies
$(1 + c(d(G))) \frac{\ln d(G)}{d(G)} |V| \le \frac{Z_G'(1)}{Z_G(1)}$. -/
theorem triangleFreeOccupancyConjecture_iff_exists_tendsto_zero :
    TriangleFreeOccupancyConjecture ↔
      ∃ c : ℝ → ℝ, Tendsto c atTop (𝓝 0) ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          G.CliqueFree 3 → 2 ≤ G.averageDegree →
            (1 + c G.averageDegree) * (Real.log G.averageDegree / G.averageDegree) * (n : ℝ) ≤
              G.hardCoreOccupancy 1 := by
  constructor
  · intro h
    let S : ℝ → Set ℝ := fun d ↦
      { r : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.CliqueFree 3 ∧ d ≤ G.averageDegree ∧ 2 ≤ G.averageDegree ∧
          r = min 1 (G.hardCoreOccupancy 1 /
            ((Real.log G.averageDegree / G.averageDegree) * (n : ℝ))) }
    let c : ℝ → ℝ := fun d ↦ sInf (S d) - 1
    have hS_ne : ∀ d : ℝ, (S d).Nonempty := fun d ↦ by
      obtain ⟨n, G, inst, hcf, hd, h2⟩ := exists_cliqueFree_graph_ge_averageDegree d
      exact ⟨_, n, G, inst, hcf, hd, h2, rfl⟩
    have hS_bdd : ∀ d : ℝ, BddBelow (S d) := fun d ↦ by
      refine ⟨0, ?_⟩
      rintro r ⟨n, G, inst, -, -, h2, rfl⟩
      have hlog : 0 ≤ Real.log G.averageDegree / G.averageDegree :=
        div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
      exact le_min zero_le_one (div_nonneg (G.hardCoreOccupancy_nonneg zero_le_one)
        (mul_nonneg hlog (Nat.cast_nonneg n)))
    refine ⟨c, ?_, ?_⟩
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨d₀, hd₀⟩ := h (ε / 2) (half_pos hε)
      refine ⟨max d₀ 2, fun d hd ↦ ?_⟩
      have hsInf_le : sInf (S d) ≤ 1 := by
        obtain ⟨r, hr⟩ := hS_ne d
        obtain ⟨n, G, inst, hcf, hdg, h2, rfl⟩ := hr
        exact (csInf_le (hS_bdd d) ⟨n, G, inst, hcf, hdg, h2, rfl⟩).trans (min_le_left _ _)
      have hle_sInf : 1 - ε / 2 ≤ sInf (S d) := by
        refine le_csInf (hS_ne d) ?_
        rintro r ⟨n, G, inst, hcf, hdg, h2, rfl⟩
        have hpos_den : 0 < (Real.log G.averageDegree / G.averageDegree) * (n : ℝ) := by
          have hn_ne : n ≠ 0 := by
            intro hn
            subst hn
            have h0 : G.averageDegree = 0 := G.averageDegree_eq_zero_of_isEmpty
            linarith
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne)
          have hlog_pos : 0 < Real.log G.averageDegree / G.averageDegree :=
            div_pos (Real.log_pos (by linarith)) (by linarith)
          exact mul_pos hlog_pos hn_pos
        have hbound := hd₀ n G hcf ((le_max_left d₀ 2).trans hd |>.trans hdg)
        have hdiv : 1 - ε / 2 ≤ G.hardCoreOccupancy 1 /
            ((Real.log G.averageDegree / G.averageDegree) * (n : ℝ)) := by
          rw [le_div_iff₀ hpos_den]
          linarith
        exact le_min (by linarith) hdiv
      rw [Real.dist_eq, sub_zero]
      dsimp [c]
      rw [abs_of_nonpos (sub_nonpos.mpr hsInf_le), neg_sub]
      linarith
    · intro n G _ hcf h2
      have hpos_den : 0 < (Real.log G.averageDegree / G.averageDegree) * (n : ℝ) := by
        have hn_ne : n ≠ 0 := by
          intro hn
          subst hn
          have h0 : G.averageDegree = 0 := G.averageDegree_eq_zero_of_isEmpty
          linarith
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne)
        have hlog_pos : 0 < Real.log G.averageDegree / G.averageDegree :=
          div_pos (Real.log_pos (by linarith)) (by linarith)
        exact mul_pos hlog_pos hn_pos
      have hmem : min 1 (G.hardCoreOccupancy 1 /
          ((Real.log G.averageDegree / G.averageDegree) * (n : ℝ))) ∈ S G.averageDegree :=
        ⟨n, G, _, hcf, le_rfl, h2, rfl⟩
      have hle : 1 + c G.averageDegree ≤ G.hardCoreOccupancy 1 /
          ((Real.log G.averageDegree / G.averageDegree) * (n : ℝ)) := by
        dsimp [c]
        have hinf := csInf_le (hS_bdd G.averageDegree) hmem
        linarith [min_le_right 1 (G.hardCoreOccupancy 1 /
          ((Real.log G.averageDegree / G.averageDegree) * (n : ℝ)))]
      rw [le_div_iff₀ hpos_den] at hle
      linarith
  · rintro ⟨c, hc, hbound⟩ ε hε
    obtain ⟨d₁, hd₁⟩ := Metric.tendsto_atTop.mp hc ε hε
    refine ⟨max d₁ 2, fun n G _ hcf hd ↦ ?_⟩
    have hd₁' : d₁ ≤ G.averageDegree := (le_max_left d₁ 2).trans hd
    have h2 : 2 ≤ G.averageDegree := (le_max_right d₁ 2).trans hd
    have hc_dist := hd₁ G.averageDegree hd₁'
    rw [Real.dist_eq, sub_zero, abs_lt] at hc_dist
    have hlog_nn : 0 ≤ Real.log G.averageDegree / G.averageDegree * (n : ℝ) :=
      mul_nonneg (div_nonneg (Real.log_nonneg (by linarith)) (by linarith)) (Nat.cast_nonneg n)
    have h1 : (1 - ε) * (Real.log G.averageDegree / G.averageDegree * (n : ℝ)) ≤
        (1 + c G.averageDegree) * (Real.log G.averageDegree / G.averageDegree * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hlog_nn
    have h2' := hbound n G hcf h2
    linarith

/-- **Conditional reduction**: `SimpleGraph.PreciseTriangleFreeOccupancyConjecture` implies
`SimpleGraph.TriangleFreeOccupancyConjecture`. -/
theorem PreciseTriangleFreeOccupancyConjecture.triangleFreeOccupancyConjecture
    (h : PreciseTriangleFreeOccupancyConjecture) :
    TriangleFreeOccupancyConjecture := by
  intro ε hε
  obtain ⟨d₁, hd₁⟩ := (Metric.tendsto_atTop.mp
    tendsto_occupancyLowerBound_one_div_log_div_atTop ε hε)
  refine ⟨max d₁ 2, fun n G _ hcf hd ↦ ?_⟩
  have h1 : d₁ ≤ G.averageDegree := (le_max_left d₁ 2).trans hd
  have h2 : 2 ≤ G.averageDegree := (le_max_right d₁ 2).trans hd
  have hdist := hd₁ G.averageDegree h1
  rw [Real.dist_eq, abs_lt] at hdist
  have hlog_pos : 0 < Real.log G.averageDegree / G.averageDegree :=
    div_pos (Real.log_pos (by linarith)) (by linarith)
  have hbound : (1 - ε) * (Real.log G.averageDegree / G.averageDegree) ≤
      occupancyLowerBound 1 G.averageDegree := by
    have hdiv : 1 - ε < occupancyLowerBound 1 G.averageDegree /
        (Real.log G.averageDegree / G.averageDegree) := by linarith
    exact (lt_div_iff₀ hlog_pos).mp hdiv |>.le
  have hmul := mul_le_mul_of_nonneg_right hbound (Nat.cast_nonneg n)
  have hconj := h 1 ⟨zero_lt_one, le_rfl⟩ n G hcf
  rw [Fintype.card_fin] at hconj
  exact hmul.trans hconj

end Conjectures

/-! ### 4. Unconditional Base Cases and Sharpness Witnesses -/

section UnconditionalAndWitnesses

/-- Every graph on an empty vertex type satisfies `SimpleGraph.SatisfiesTriangleFreeOccupancyBound`
at every fugacity `lam : ℝ`. -/
theorem satisfiesTriangleFreeOccupancyBound_isEmpty {V : Type*} [Fintype V] [IsEmpty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    G.SatisfiesTriangleFreeOccupancyBound lam := by
  intro _
  simp

private lemma log_one_add_le_two_mul_div_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.log (1 + x) ≤ 2 * x / (1 + x) := by
  have hx_pos : 0 < 1 + x := by linarith
  have hs_pos : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr hx_pos
  have hs_ge_one : 1 ≤ Real.sqrt (1 + x) := Real.one_le_sqrt.mpr (by linarith)
  have hs_ge_x : x ≤ Real.sqrt (1 + x) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hsq : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt hx_pos.le
  have hlog : Real.log (1 + x) ≤ 2 * (Real.sqrt (1 + x) - 1) := by
    calc Real.log (1 + x)
        = Real.log (Real.sqrt (1 + x) ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt (1 + x)) := by rw [Real.log_pow, Nat.cast_ofNat]
      _ ≤ 2 * (Real.sqrt (1 + x) - 1) := by linarith [Real.log_le_sub_one_of_pos hs_pos]
  have hmul : (Real.sqrt (1 + x) - 1) * (1 + x) ≤ x := by
    calc (Real.sqrt (1 + x) - 1) * (1 + x)
        ≤ (Real.sqrt (1 + x) - 1) * (Real.sqrt (1 + x) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hs_ge_one)
      _ = Real.sqrt (1 + x) ^ 2 - 1 := by ring
      _ = x := by rw [hsq]; ring
  have hdiv : Real.sqrt (1 + x) - 1 ≤ x / (1 + x) := (le_div_iff₀ hx_pos).mpr hmul
  calc Real.log (1 + x)
      ≤ 2 * (Real.sqrt (1 + x) - 1) := hlog
    _ ≤ 2 * (x / (1 + x)) := by linarith
    _ = 2 * x / (1 + x) := by ring

/-- Unconditional verification of `SimpleGraph.SatisfiesTriangleFreeOccupancyBound` for every
finite edgeless graph `⊥ : SimpleGraph V` and every fugacity `lam ∈ [0, 1]`. -/
theorem satisfiesTriangleFreeOccupancyBound_bot {V : Type*} [Fintype V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    (⊥ : SimpleGraph V).SatisfiesTriangleFreeOccupancyBound lam := by
  intro _
  have havg : (⊥ : SimpleGraph V).averageDegree = 0 := by simp [averageDegree_def]
  rw [havg, occupancyLowerBound_zero, hardCoreOccupancy_bot]
  rcases hlam.1.eq_or_lt with rfl | hpos
  · simp
  · have hlog : Real.log (1 + lam) ≤ 2 * lam / (1 + lam) :=
      log_one_add_le_two_mul_div_one_add hlam.1 hlam.2
    have hexp : 1 + lam ≤ Real.exp (2 * lam / (1 + lam)) := by
      have h := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (by linarith)] at h
    have hw_nn : 0 ≤ 2 * lam / (1 + lam) := by positivity
    have hmul : 2 * lam ≤ (2 * lam / (1 + lam)) * Real.exp (2 * lam / (1 + lam)) := by
      calc 2 * lam = (2 * lam / (1 + lam)) * (1 + lam) := by
              field_simp [(by linarith : 1 + lam ≠ 0)]
        _ ≤ (2 * lam / (1 + lam)) * Real.exp (2 * lam / (1 + lam)) :=
              mul_le_mul_of_nonneg_left hexp hw_nn
    have hW : Real.lambertW (2 * lam) ≤ 2 * lam / (1 + lam) :=
      (Real.lambertW_le_iff (neg_exp_neg_one_lt_zero.le.trans (by linarith))
        (by linarith)).mpr hmul
    have hdiv : Real.lambertW (2 * lam) / 2 ≤ lam / (1 + lam) := by
      linarith [show (2 * lam / (1 + lam)) / 2 = lam / (1 + lam) by ring]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

/-- Unconditional verification of `SimpleGraph.SatisfiesTriangleFreeOccupancyBound` for the
complete bipartite graph $K_{2,2}$ across every nonnegative fugacity `0 ≤ lam`. -/
theorem satisfiesTriangleFreeOccupancyBound_completeBipartiteGraph_two
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] {lam : ℝ} (hlam : 0 ≤ lam) :
    (completeBipartiteGraph (Fin 2) (Fin 2)).SatisfiesTriangleFreeOccupancyBound lam := by
  intro _
  have : Nonempty (Fin 2 ⊕ Fin 2) := ⟨Sum.inl 0⟩
  have havg : (completeBipartiteGraph (Fin 2) (Fin 2)).averageDegree = 2 := by
    simpa using (isRegularOfDegree_completeBipartiteGraph 2).averageDegree_eq
  rw [havg, occupancyLowerBound_two, hardCoreOccupancy_completeBipartiteGraph]
  have hcard : (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) = 4 := by simp
  rw [hcard]
  let w : ℝ := 2 * lam * (1 + lam) / (1 + 2 * lam)
  have hw_nn : 0 ≤ w := by positivity
  have h12_pos : 0 < 1 + 2 * lam := by linarith
  have hmul : 2 * lam ≤ w * Real.exp w := by
    have hexp : 1 + w ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
    have hdiff : w * (1 + w) - 2 * lam =
        2 * lam ^ 2 * (1 + 2 * lam + 2 * lam ^ 2) / (1 + 2 * lam) ^ 2 := by
      dsimp [w]
      field_simp [h12_pos.ne']
      ring
    have hdiff_nn : 0 ≤ w * (1 + w) - 2 * lam := by
      rw [hdiff]
      positivity
    calc 2 * lam ≤ w * (1 + w) := by linarith
      _ ≤ w * Real.exp w := mul_le_mul_of_nonneg_left hexp hw_nn
  have hW : Real.lambertW (2 * lam) ≤ w :=
    (Real.lambertW_le_iff (neg_exp_neg_one_lt_zero.le.trans (by linarith))
      (by linarith)).mpr hmul
  have hW_nn : 0 ≤ Real.lambertW (2 * lam) := Real.lambertW_nonneg (by linarith)
  have hdenW : 0 < 1 + Real.lambertW (2 * lam) := by linarith
  have hdenw : 0 < 1 + w := by linarith
  have hfrac : Real.lambertW (2 * lam) / (1 + Real.lambertW (2 * lam)) ≤ w / (1 + w) := by
    rw [div_le_div_iff₀ hdenW hdenw]
    nlinarith
  have hw_eq : w / (1 + w) = 2 * lam * (1 + lam) / (2 * (1 + lam) ^ 2 - 1) := by
    dsimp [w]
    have hden_pos : 0 < 2 * (1 + lam) ^ 2 - 1 := by nlinarith
    field_simp [h12_pos.ne', hden_pos.ne']
    ring
  rw [hw_eq] at hfrac
  have hleft : Real.lambertW (2 * lam) / (2 * (1 + Real.lambertW (2 * lam))) * 4 =
      2 * (Real.lambertW (2 * lam) / (1 + Real.lambertW (2 * lam))) := by
    field_simp [hdenW.ne']
    ring
  have hright : 2 * ((2 : ℕ) : ℝ) * lam * (1 + lam) ^ (2 - 1) / (2 * (1 + lam) ^ 2 - 1) =
      2 * (2 * lam * (1 + lam) / (2 * (1 + lam) ^ 2 - 1)) := by
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  rw [hleft, hright]
  linarith

private def cycleGraphFourIsoCompleteBipartite :
    cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toEquiv :=
    { toFun := ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]
      invFun := Sum.elim ![0, 2] ![1, 3]
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by rcases x with x | x <;> fin_cases x <;> rfl }
  map_rel_iff' := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Equiv.coe_fn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, completeBipartiteGraph_adj,
        Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr]; decide)

/-- Unconditional verification of `SimpleGraph.SatisfiesTriangleFreeOccupancyBound` for the
`4`-cycle `cycleGraph 4` across every nonnegative fugacity `0 ≤ lam`. -/
theorem satisfiesTriangleFreeOccupancyBound_cycleGraph_four {lam : ℝ} (hlam : 0 ≤ lam) :
    (cycleGraph 4).SatisfiesTriangleFreeOccupancyBound lam := by
  classical
  exact (cycleGraphFourIsoCompleteBipartite.satisfiesTriangleFreeOccupancyBound_iff lam).mpr
    (satisfiesTriangleFreeOccupancyBound_completeBipartiteGraph_two hlam)

/-- Unconditional verification of `SimpleGraph.SatisfiesTriangleFreeOccupancyBound` for the
complete graph $K_2$ at fugacity $\lambda = 1$. -/
theorem satisfiesTriangleFreeOccupancyBound_top_fin_two_one :
    (⊤ : SimpleGraph (Fin 2)).SatisfiesTriangleFreeOccupancyBound 1 := by
  intro _
  have havg : (⊤ : SimpleGraph (Fin 2)).averageDegree = 1 := by
    rw [averageDegree_top, Fintype.card_fin]
    norm_num
  rw [havg, occupancyLowerBound_eq_of_ne (by norm_num), hardCoreOccupancy_top, Fintype.card_fin]
  have hW2 : Real.lambertW 2 ≤ 86 / 100 := by
    have hexp : ∑ k ∈ Finset.range 4, (86 / 100 : ℝ) ^ k / (k.factorial : ℝ) ≤
        Real.exp (86 / 100) :=
      Real.sum_le_exp_of_nonneg (by norm_num) 4
    have hsum : ∑ k ∈ Finset.range 4, (86 / 100 : ℝ) ^ k / (k.factorial : ℝ) =
        1 + (86 / 100 : ℝ) + (86 / 100 : ℝ) ^ 2 / 2 + (86 / 100 : ℝ) ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at hexp
    refine (Real.lambertW_le_iff (neg_exp_neg_one_lt_zero.le.trans (by norm_num))
      (by norm_num)).mpr ?_
    nlinarith
  have hW1 : (53 / 100 : ℝ) ≤ Real.lambertW 1 := by
    have hexp_neg : (147 / 200 : ℝ) ≤ Real.exp (-(53 / 200)) := by
      linarith [Real.add_one_le_exp (-(53 / 200 : ℝ))]
    have hexp_pos : Real.exp (53 / 200) ≤ 200 / 147 := by
      rw [Real.exp_neg] at hexp_neg
      have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 147 / 200) hexp_neg
      simpa using h1
    have hexp_double : Real.exp (53 / 100) ≤ (200 / 147) ^ 2 := by
      have hsq : Real.exp (53 / 100) = Real.exp (53 / 200) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hsq]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_pos 2
    refine (Real.le_lambertW_iff (neg_exp_neg_one_lt_zero.le.trans (by norm_num))
      (by norm_num)).mpr ?_
    nlinarith
  norm_num at *
  linarith

/-- **Sharpness of `CliqueFree 3`**: on the complete graph $K_{19}$ at fugacity $\lambda = 1$,
`hardCoreOccupancy = 19 / 20` is strictly smaller than
`occupancyLowerBound 1 averageDegree * 19`. -/
theorem hardCoreOccupancy_top_fin_nineteen_lt_occupancyLowerBound :
    (⊤ : SimpleGraph (Fin 19)).hardCoreOccupancy 1 <
      occupancyLowerBound 1 (⊤ : SimpleGraph (Fin 19)).averageDegree *
        (Fintype.card (Fin 19) : ℝ) := by
  have havg : (⊤ : SimpleGraph (Fin 19)).averageDegree = 18 := by
    rw [averageDegree_top, Fintype.card_fin]
    norm_num
  rw [havg, occupancyLowerBound_eq_of_ne (by norm_num), hardCoreOccupancy_top, Fintype.card_fin]
  have hW2_lt : Real.lambertW 2 < 1 := by
    rw [← Real.lambertW_exp_one]
    exact Real.lambertW_strictMonoOn (neg_exp_neg_one_lt_zero.le.trans (by norm_num))
      (neg_exp_neg_one_lt_zero.le.trans (Real.exp_pos 1).le)
      (by linarith [Real.exp_one_gt_d9])
  have hW18_ge : 2 ≤ Real.lambertW 18 := by
    have hexp2 : Real.exp 2 < 9 := by
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hsq]
      have hlt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 : ℝ)]
    exact (Real.le_lambertW_iff (neg_exp_neg_one_lt_zero.le.trans (by norm_num))
      (by norm_num)).mpr (by linarith)
  norm_num at *
  linarith

/-- **Sharpness of $\lambda \le 1$**: at fugacity $\lambda = 10$, the single-vertex triangle-free
graph `(⊥ : SimpleGraph (Fin 1))` fails `SimpleGraph.SatisfiesTriangleFreeOccupancyBound 10`. -/
theorem not_satisfiesTriangleFreeOccupancyBound_bot_fin_one_ten :
    ¬ (⊥ : SimpleGraph (Fin 1)).SatisfiesTriangleFreeOccupancyBound 10 := by
  intro h
  have hcf : (⊥ : SimpleGraph (Fin 1)).CliqueFree 3 := by
    intro s hs
    have hle : s.card ≤ 1 := (Finset.card_le_univ s).trans_eq (Fintype.card_fin 1)
    have hcard := hs.2
    omega
  have hbound := h hcf
  have havg : (⊥ : SimpleGraph (Fin 1)).averageDegree = 0 := by simp [averageDegree_def]
  rw [havg, occupancyLowerBound_zero, hardCoreOccupancy_bot, Fintype.card_fin] at hbound
  have hW20_ge : 2 ≤ Real.lambertW 20 := by
    have hexp2 : Real.exp 2 < 9 := by
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hsq]
      have hlt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 : ℝ)]
    exact (Real.le_lambertW_iff (neg_exp_neg_one_lt_zero.le.trans (by norm_num))
      (by norm_num)).mpr (by linarith)
  norm_num at hbound
  linarith

end UnconditionalAndWitnesses

end SimpleGraph

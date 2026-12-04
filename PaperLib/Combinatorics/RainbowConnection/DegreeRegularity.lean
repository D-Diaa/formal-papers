module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.SimpleGraph.Density
public import TauCeti.Combinatorics.SimpleGraph.Regularity.Uniform

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular Pairs, Szemerédi Equipartitions, and Komlós–Simonovits Degree-Form Regularity

This module develops the non-strict `ε`-regular pair API (`|d(A', B') - d(A, B)| ≤ ε`),
derives the indexed equipartition formulation of Szemerédi's Regularity Lemma, and proves a
general two-parameter Komlós–Simonovits degree-form Regularity Lemma together with its canonical
single-parameter specialization:

1. **Non-strict `ε`-regular pairs (`SimpleGraph.IsRegularPair`)**: symmetry, parameter
   monotonicity, bridge from Mathlib's strict `SimpleGraph.IsUniform`, empty-interedge regularity,
   rectangle discrepancy `|#(G.interedges A' B') - d(A, B) #A' #B'| ≤ ε #A #B`, and hereditary
   regularity on large subclusters `V_a ⊆ U_a, V_b ⊆ U_b`.
2. **Indexed Szemerédi Regularity Lemma (`SimpleGraph.exists_regular_equipartition`)**: for every
   `ε > 0` and `K ≥ 1`, sufficiently large finite graphs admit an equipartition
   `P : Fin k → Finset V` (`K ≤ k ≤ N`) with at most `ε * k.choose 2` irregular unordered pairs.
3. **Two-parameter and canonical Komlós–Simonovits Degree-Form Regularity Lemma
   (`SimpleGraph.exists_two_param_degree_regular_partition`,
   `SimpleGraph.exists_degree_form_regular_partition`)**: produces an exceptional set `V₀`
   (`#V₀ ≤ μ * n`), equal-sized independent parts `P 1, ..., P k` (`#(P i) = ℓ`), and a spanning
   subgraph `G' ≤ G` in which all pairs `(P i, P j)` are `μ`-regular with density `0` or `≥ d₀` and
   every vertex `v ∈ V` satisfies `(G.degree v : ℝ) - γ * n < G'.degree v`.

## Main declarations

- `SimpleGraph.IsRegularPair`, `SimpleGraph.IsRegularPair.symm`, `SimpleGraph.IsRegularPair.mono`,
  `SimpleGraph.IsUniform.isRegularPair`, `SimpleGraph.isRegularPair_of_interedges_empty`,
  `SimpleGraph.IsRegularPair.abs_card_interedges_sub_le`,
  `SimpleGraph.IsRegularPair.subcluster_isRegularPair`,
  `SimpleGraph.IsUniform.subcluster_isRegularPair`,
  `SimpleGraph.card_interedges_eq_sum_neighborFinset_inter`.
- `SimpleGraph.exists_regular_equipartition`.
- `SimpleGraph.ksCleanedSubgraph`, `SimpleGraph.ks_clean_card_bounds`,
  `SimpleGraph.ks_cleaned_partition_spec`.
- `SimpleGraph.exists_two_param_degree_regular_partition`.
- `SimpleGraph.exists_degree_form_regular_partition`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

section RegularPair

variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A pair `(A, B)` of finite vertex sets is *`ε`-regular* in `G` if for all subsets `A' ⊆ A` and
`B' ⊆ B` with `ε * #A ≤ #A'` and `ε * #B ≤ #B'`, the edge densities satisfy
`|(G.edgeDensity A' B' : ℝ) - (G.edgeDensity A B : ℝ)| ≤ ε`. -/
def IsRegularPair (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (A B : Finset V) : Prop :=
  ∀ ⦃A' : Finset V⦄, A' ⊆ A → ∀ ⦃B' : Finset V⦄, B' ⊆ B →
    ε * (A.card : ℝ) ≤ (A'.card : ℝ) → ε * (B.card : ℝ) ≤ (B'.card : ℝ) →
    |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity A B : ℝ)| ≤ ε

/-- Definitional expansion of `SimpleGraph.IsRegularPair`. -/
lemma isRegularPair_def (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (A B : Finset V) :
    G.IsRegularPair ε A B =
      (∀ ⦃A' : Finset V⦄, A' ⊆ A → ∀ ⦃B' : Finset V⦄, B' ⊆ B →
        ε * (A.card : ℝ) ≤ (A'.card : ℝ) → ε * (B.card : ℝ) ≤ (B'.card : ℝ) →
        |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity A B : ℝ)| ≤ ε) := rfl

/-- Symmetry of `SimpleGraph.IsRegularPair`. -/
theorem IsRegularPair.symm {ε : ℝ} {A B : Finset V} (h : G.IsRegularPair ε A B) :
    G.IsRegularPair ε B A := by
  intro B' hB' A' hA' hB_card hA_card
  rw [G.edgeDensity_comm B' A', G.edgeDensity_comm B A]
  exact h hA' hB' hA_card hB_card

/-- Monotonicity of `SimpleGraph.IsRegularPair` in the regularity parameter. -/
theorem IsRegularPair.mono {ε ε' : ℝ} {A B : Finset V} (h : G.IsRegularPair ε A B)
    (hle : ε ≤ ε') : G.IsRegularPair ε' A B := by
  intro A' hA' B' hB' hA_card hB_card
  have hA0 : ε * (A.card : ℝ) ≤ (A'.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans hA_card
  have hB0 : ε * (B.card : ℝ) ≤ (B'.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans hB_card
  exact (h hA' hB' hA0 hB0).trans hle

/-- Every Mathlib `η`-uniform pair (`SimpleGraph.IsUniform G η A B`) is `ε`-regular for any
`η ≤ ε`. -/
theorem IsUniform.isRegularPair {η ε : ℝ} {A B : Finset V} (h : G.IsUniform η A B)
    (hle : η ≤ ε) : G.IsRegularPair ε A B := by
  refine IsRegularPair.mono (ε := η) (fun A' hA' B' hB' hAc hBc ↦ ?_) hle
  exact (h hA' hB' (by linarith) (by linarith)).le

/-- Any pair `(A, B)` with `G.interedges A B = ∅` has edge density `0` on all subpairs and is
`ε`-regular for every `0 ≤ ε`. -/
theorem isRegularPair_of_interedges_empty {ε : ℝ} {A B : Finset V}
    (hemp : G.interedges A B = ∅) (hε : 0 ≤ ε) :
    G.IsRegularPair ε A B ∧ G.edgeDensity A B = 0 := by
  have hd0 : G.edgeDensity A B = 0 := by
    rw [G.edgeDensity_def, hemp, Finset.card_empty, Nat.cast_zero, zero_div]
  refine ⟨fun A' hA' B' hB' _ _ ↦ ?_, hd0⟩
  have hemp' : G.interedges A' B' = ∅ :=
    Finset.subset_empty.mp ((G.interedges_mono hA' hB').trans hemp.le)
  have hd0' : G.edgeDensity A' B' = 0 := by
    rw [G.edgeDensity_def, hemp', Finset.card_empty, Nat.cast_zero, zero_div]
  simpa [hd0, hd0'] using hε

/-- The number of interedges between `S` and `B` equals the sum over `u ∈ S` of
`#(G.neighborFinset u ∩ B)`. -/
theorem card_interedges_eq_sum_neighborFinset_inter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S B : Finset V) :
    (G.interedges S B).card = ∑ u ∈ S, (G.neighborFinset u ∩ B).card := by
  have heq : G.interedges S B = S.biUnion fun u ↦
      (G.neighborFinset u ∩ B).map ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨u, v⟩
    simp only [G.mk_mem_interedges_iff, Finset.mem_biUnion, Finset.mem_map, Finset.mem_inter,
      G.mem_neighborFinset]
    constructor
    · rintro ⟨hu, hv, hadj⟩
      exact ⟨u, hu, v, ⟨hadj, hv⟩, rfl⟩
    · rintro ⟨u', hu', v', ⟨hadj, hv'⟩, heq_p⟩
      rcases Prod.mk.inj heq_p with ⟨rfl, rfl⟩
      exact ⟨hu', hv', hadj⟩
  rw [heq, Finset.card_biUnion]
  · simp
  · intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨_, _, heq_p⟩
    exact hne (Prod.mk.inj heq_p).1.symm

/-- **Rectangle discrepancy of an `ε`-regular pair**: for any `0 ≤ ε`, `G.IsRegularPair ε A B`,
and arbitrary subsets `A' ⊆ A`, `B' ⊆ B`, the interedge count stays within `ε * #A * #B` of
`G.edgeDensity A B * #A' * #B'`. -/
theorem IsRegularPair.abs_card_interedges_sub_le {ε : ℝ} {A B A' B' : Finset V}
    (hε : 0 ≤ ε) (h : G.IsRegularPair ε A B) (hA' : A' ⊆ A) (hB' : B' ⊆ B) :
    |((G.interedges A' B').card : ℝ) - (G.edgeDensity A B : ℝ) * A'.card * B'.card| ≤
      ε * A.card * B.card := by
  have hs : (A'.card : ℝ) ≤ A.card := Nat.cast_le.mpr (Finset.card_le_card hA')
  have ht : (B'.card : ℝ) ≤ B.card := Nat.cast_le.mpr (Finset.card_le_card hB')
  by_cases hbig : ε * A.card ≤ A'.card ∧ ε * B.card ≤ B'.card
  · have hcard : ((G.interedges A' B').card : ℝ) =
        (G.edgeDensity A' B' : ℝ) * (A'.card * B'.card) := by
      have h1 := G.card_mul_card_mul_edgeDensity_real A' B'
      linarith only [h1]
    rw [hcard, mul_assoc (G.edgeDensity A B : ℝ), ← sub_mul, abs_mul,
      abs_of_nonneg (a := (A'.card : ℝ) * B'.card) (by positivity), mul_assoc]
    exact mul_le_mul (h hA' hB' hbig.1 hbig.2)
      (mul_le_mul hs ht (by positivity) (by positivity)) (by positivity) hε
  · have hsmall : (A'.card : ℝ) * B'.card ≤ ε * A.card * B.card := by
      rcases not_and_or.mp hbig with hb | hb
      · have hlt : (A'.card : ℝ) < ε * A.card := not_le.mp hb
        exact mul_le_mul hlt.le ht (by positivity) (by positivity)
      · have hlt : (B'.card : ℝ) < ε * B.card := not_le.mp hb
        calc (A'.card : ℝ) * B'.card ≤ A.card * (ε * B.card) :=
              mul_le_mul hs hlt.le (by positivity) (by positivity)
          _ = ε * A.card * B.card := by ring
    have h0_inter : (0 : ℝ) ≤ (G.interedges A' B').card := Nat.cast_nonneg _
    have hle_inter : ((G.interedges A' B').card : ℝ) ≤ (A'.card : ℝ) * B'.card := by
      exact_mod_cast G.card_interedges_le_mul A' B'
    have hd_nn : (0 : ℝ) ≤ G.edgeDensity A B := by exact_mod_cast G.edgeDensity_nonneg A B
    have hd_le1 : (G.edgeDensity A B : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one A B
    have hprod_nn : (0 : ℝ) ≤ (G.edgeDensity A B : ℝ) * A'.card * B'.card := by positivity
    have hprod_le : (G.edgeDensity A B : ℝ) * A'.card * B'.card ≤ (A'.card : ℝ) * B'.card := by
      calc (G.edgeDensity A B : ℝ) * A'.card * B'.card
          = (G.edgeDensity A B : ℝ) * ((A'.card : ℝ) * B'.card) := by ring
        _ ≤ 1 * ((A'.card : ℝ) * B'.card) :=
            mul_le_mul_of_nonneg_right hd_le1 (by positivity)
        _ = (A'.card : ℝ) * B'.card := one_mul _
    rw [abs_le]
    constructor <;> linarith

/-- Subclusters `V_a ⊆ U_a` and `V_b ⊆ U_b` of at least half the parent sizes inherit
`μ`-regularity (`2 * η ≤ μ`) and density within `η` from an `η`-regular parent pair `(U_a, U_b)`. -/
theorem IsRegularPair.subcluster_isRegularPair {η μ : ℝ} {U_a U_b V_a V_b : Finset V}
    (hreg : G.IsRegularPair η U_a U_b) (hη_nn : 0 ≤ η) (hVa : V_a ⊆ U_a) (hVb : V_b ⊆ U_b)
    (hVa_half : (U_a.card : ℝ) ≤ 2 * V_a.card) (hVb_half : (U_b.card : ℝ) ≤ 2 * V_b.card)
    (hη_half : η ≤ 1 / 2) (hη_μ : 2 * η ≤ μ) :
    G.IsRegularPair μ V_a V_b ∧
      |(G.edgeDensity V_a V_b : ℝ) - (G.edgeDensity U_a U_b : ℝ)| ≤ η := by
  have hV_diff : |(G.edgeDensity V_a V_b : ℝ) - (G.edgeDensity U_a U_b : ℝ)| ≤ η :=
    hreg hVa hVb (by nlinarith only [hVa_half, hη_half, hη_nn])
      (by nlinarith only [hVb_half, hη_half, hη_nn])
  refine ⟨fun A' hA' B' hB' hAc hBc ↦ ?_, hV_diff⟩
  have hA_parent : η * (U_a.card : ℝ) ≤ A'.card := by
    nlinarith only [hVa_half, hη_μ, hAc, hη_nn]
  have hB_parent : η * (U_b.card : ℝ) ≤ B'.card := by
    nlinarith only [hVb_half, hη_μ, hBc, hη_nn]
  have hAB_diff : |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity U_a U_b : ℝ)| ≤ η :=
    hreg (hA'.trans hVa) (hB'.trans hVb) hA_parent hB_parent
  have htri : |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity V_a V_b : ℝ)| ≤
      |(G.edgeDensity A' B' : ℝ) - (G.edgeDensity U_a U_b : ℝ)| +
      |(G.edgeDensity V_a V_b : ℝ) - (G.edgeDensity U_a U_b : ℝ)| := by
    have := abs_add_le ((G.edgeDensity A' B' : ℝ) - (G.edgeDensity U_a U_b : ℝ))
      ((G.edgeDensity U_a U_b : ℝ) - (G.edgeDensity V_a V_b : ℝ))
    rwa [sub_add_sub_cancel, abs_sub_comm (G.edgeDensity U_a U_b : ℝ)] at this
  linarith only [htri, hAB_diff, hV_diff, hη_μ]

/-- Subclusters `V_a ⊆ U_a` and `V_b ⊆ U_b` of at least half the parent sizes inherit
`μ`-regularity (`2 * η ≤ μ`) and density within `η` from an `η`-uniform parent pair `(U_a, U_b)`. -/
theorem IsUniform.subcluster_isRegularPair {η μ : ℝ} {U_a U_b V_a V_b : Finset V}
    (hunif : G.IsUniform η U_a U_b) (hVa : V_a ⊆ U_a) (hVb : V_b ⊆ U_b)
    (hVa_half : (U_a.card : ℝ) ≤ 2 * V_a.card) (hVb_half : (U_b.card : ℝ) ≤ 2 * V_b.card)
    (hη_half : η ≤ 1 / 2) (hη_μ : 2 * η ≤ μ) :
    G.IsRegularPair μ V_a V_b ∧
      |(G.edgeDensity V_a V_b : ℝ) - (G.edgeDensity U_a U_b : ℝ)| ≤ η :=
  (hunif.isRegularPair le_rfl).subcluster_isRegularPair hunif.pos.le hVa hVb hVa_half hVb_half
    hη_half hη_μ

end RegularPair

/-! ### Indexed Szemerédi Regularity Lemma -/

section SzemerediIndexed

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc 2 * (k + 1).choose 2
        = 2 * (k + k.choose 2) := by rw [Nat.choose_succ_succ, Nat.choose_one_right]
      _ = 2 * k + 2 * k.choose 2 := Nat.mul_add 2 k _
      _ = 2 * k + k * (k - 1) := by rw [ih]
      _ = (k + 1) * k := by cases k with | zero => rfl | succ m => simp; ring

/-- **Indexed Szemerédi Regularity Lemma**: for every `ε > 0` and `K ≥ 1`, there exists `N ≥ K`
such that every finite graph `G` on `n ≥ N` vertices admits an equipartition
`P : Fin k → Finset V` (`K ≤ k ≤ N`) into nonempty pairwise disjoint parts covering `V` with part
sizes differing by at most `1`, such that the irregular unordered pairs `i < j` are covered by a
set `Irreg` of cardinality at most `ε * (k.choose 2)`. -/
theorem exists_regular_equipartition {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K) :
    ∃ N : ℕ, K ≤ N ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N ≤ Fintype.card V →
        ∃ (k : ℕ) (P : Fin k → Finset V) (Irreg : Finset (Fin k × Fin k)),
          K ≤ k ∧ k ≤ N ∧
          (∀ i : Fin k, (P i).Nonempty) ∧
          Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
          Finset.univ.biUnion P = Finset.univ ∧
          (∀ i j : Fin k, ((P i).card : ℤ) - ((P j).card : ℤ) ≤ 1) ∧
          (∀ i j : Fin k, i < j → ¬ G.IsRegularPair ε (P i) (P j) → (i, j) ∈ Irreg) ∧
          (Irreg.card : ℝ) ≤ ε * (k.choose 2 : ℝ) := by
  obtain ⟨N, h1_N, hK_N, hB_N⟩ :
      ∃ N : ℕ, 1 ≤ N ∧ K ≤ N ∧ SzemerediRegularity.bound ε K ≤ N :=
    ⟨max K (SzemerediRegularity.bound ε K), hK.trans (le_max_left _ _),
      le_max_left _ _, le_max_right _ _⟩
  refine ⟨N, le_trans (by omega : K ≤ K) hK_N, ?_⟩
  intro V _ _ G _ hN
  classical
  have _ := h1_N
  have hK_card : K ≤ Fintype.card V := hK_N.trans hN
  obtain ⟨Q, hQ_eq, hK_le, hle_bound, hQ_unif⟩ := szemeredi_regularity G hε hK_card
  let k : ℕ := Q.parts.card
  let eqv : Fin k ≃ Q.parts := Q.parts.equivFin.symm
  let P : Fin k → Finset V := fun i ↦ (eqv i).1
  let IrregLt := (Finset.univ : Finset (Fin k × Fin k)).filter fun p ↦
    p.1 < p.2 ∧ ¬ G.IsRegularPair ε (P p.1) (P p.2)
  refine ⟨k, P, IrregLt, hK_le, hle_bound.trans hB_N, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ Q.nonempty_of_mem_parts (eqv i).2
  · intro i j hij
    exact Q.disjoint (eqv i).2 (eqv j).2 fun h ↦ hij (eqv.injective (Subtype.ext h))
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨p, hp_mem, hxp⟩ := Q.exists_mem (Finset.mem_univ x)
    exact ⟨eqv.symm ⟨p, hp_mem⟩, by simpa [P] using hxp⟩
  · intro i j
    have hi := hQ_eq.card_part_le_average_add_one (eqv i).2
    have hj := hQ_eq.average_le_card_part (eqv j).2
    dsimp [P]
    omega
  · intro i j hlt hnot
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hnot⟩
  · have htwo_card : 2 * IrregLt.card ≤ (Q.nonUniforms G ε).card := by
      let mapL : (Fin k × Fin k) ↪ (Finset V × Finset V) :=
        ⟨fun p ↦ (P p.1, P p.2), fun p q h ↦
          Prod.ext (eqv.injective (Subtype.ext (Prod.mk.inj h).1))
            (eqv.injective (Subtype.ext (Prod.mk.inj h).2))⟩
      let mapR : (Fin k × Fin k) ↪ (Finset V × Finset V) :=
        ⟨fun p ↦ (P p.2, P p.1), fun p q h ↦
          Prod.ext (eqv.injective (Subtype.ext (Prod.mk.inj h).2))
            (eqv.injective (Subtype.ext (Prod.mk.inj h).1))⟩
      have hsubL : IrregLt.map mapL ⊆ Q.nonUniforms G ε := by
        intro uv huv
        rcases Finset.mem_map.mp huv with ⟨⟨i, j⟩, hij, rfl⟩
        rcases (Finset.mem_filter.mp hij).2 with ⟨hlt, hnot⟩
        rw [Finpartition.mk_mem_nonUniforms]
        refine ⟨(eqv i).2, (eqv j).2, fun h ↦ hlt.ne (eqv.injective (Subtype.ext h)), ?_⟩
        exact fun hun ↦ hnot (hun.isRegularPair le_rfl)
      have hsubR : IrregLt.map mapR ⊆ Q.nonUniforms G ε := by
        intro uv huv
        rcases Finset.mem_map.mp huv with ⟨⟨i, j⟩, hij, rfl⟩
        rcases (Finset.mem_filter.mp hij).2 with ⟨hlt, hnot⟩
        rw [Finpartition.mk_mem_nonUniforms]
        refine ⟨(eqv j).2, (eqv i).2, fun h ↦ hlt.ne' (eqv.injective (Subtype.ext h)), ?_⟩
        exact fun hun ↦ hnot (hun.symm.isRegularPair le_rfl)
      have hdisj : Disjoint (IrregLt.map mapL) (IrregLt.map mapR) := by
        rw [Finset.disjoint_left]
        intro uv hL hR
        rcases Finset.mem_map.mp hL with ⟨⟨i₁, j₁⟩, h₁, rfl⟩
        rcases Finset.mem_map.mp hR with ⟨⟨i₂, j₂⟩, h₂, heq⟩
        have hlt₁ := (Finset.mem_filter.mp h₁).2.1
        have hlt₂ := (Finset.mem_filter.mp h₂).2.1
        have hi : j₂ = i₁ := eqv.injective (Subtype.ext (Prod.mk.inj heq).1)
        have hj : i₂ = j₁ := eqv.injective (Subtype.ext (Prod.mk.inj heq).2)
        subst hi hj
        exact lt_asymm hlt₁ hlt₂
      have hunion_le := Finset.card_le_card (Finset.union_subset hsubL hsubR)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at hunion_le
      omega
    have hunif_real : ((Q.nonUniforms G ε).card : ℝ) ≤ (k * (k - 1) : ℕ) * ε := hQ_unif
    have hchoose : 2 * k.choose 2 = k * (k - 1) := two_mul_choose_two k
    have htwo_real : (2 : ℝ) * IrregLt.card ≤ 2 * (k.choose 2 : ℝ) * ε := by
      calc (2 : ℝ) * IrregLt.card = ((2 * IrregLt.card : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((Q.nonUniforms G ε).card : ℝ) := Nat.cast_le.mpr htwo_card
        _ ≤ ((k * (k - 1) : ℕ) : ℝ) * ε := hunif_real
        _ = ((2 * k.choose 2 : ℕ) : ℝ) * ε := by rw [hchoose]
        _ = 2 * (k.choose 2 : ℝ) * ε := by push_cast; ring
    linarith only [htwo_real]

end SzemerediIndexed

/-! ### Komlós–Simonovits Degree-Form Regularity Lemma -/

section KomlosSimonovits

private lemma card_high_deg_in_sparse_regular_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {η d₀ : ℝ} {A B : Finset V}
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty) (hη_pos : 0 < η) (hη_lt1 : η < 1)
    (hreg : G.IsRegularPair η A B) (hsparse : (G.edgeDensity A B : ℝ) ≤ d₀ + η) :
    ((A.filter fun u ↦ (d₀ + 2 * η) * B.card < ((G.neighborFinset u ∩ B).card : ℝ)).card : ℝ) <
      (A.card : ℝ) * η := by
  let S := A.filter fun u ↦ (d₀ + 2 * η) * B.card < ((G.neighborFinset u ∩ B).card : ℝ)
  change (S.card : ℝ) < (A.card : ℝ) * η
  by_contra hge
  have hS_ge : η * (A.card : ℝ) ≤ S.card := by linarith [not_lt.mp hge]
  have hA_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA_ne.card_pos
  have hB_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB_ne.card_pos
  have hS_pos : (0 : ℝ) < S.card := lt_of_lt_of_le (mul_pos hη_pos hA_pos) hS_ge
  have hB_ge : η * (B.card : ℝ) ≤ B.card := by nlinarith only [hB_pos, hη_lt1]
  have hdiff : |(G.edgeDensity S B : ℝ) - (G.edgeDensity A B : ℝ)| ≤ η :=
    hreg (Finset.filter_subset _ A) Finset.Subset.rfl hS_ge hB_ge
  have hsum_gt : (S.card : ℝ) * ((d₀ + 2 * η) * B.card) < ((G.interedges S B).card : ℝ) := by
    rw [G.card_interedges_eq_sum_neighborFinset_inter S B, Nat.cast_sum]
    have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hS_pos)
    calc (S.card : ℝ) * ((d₀ + 2 * η) * B.card)
        = ∑ _ ∈ S, (d₀ + 2 * η) * B.card := by simp
      _ < ∑ u ∈ S, ((G.neighborFinset u ∩ B).card : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hS_ne fun u hu ↦ (Finset.mem_filter.mp hu).2
  have hdens_eq : ((S.card : ℝ) * B.card) * (G.edgeDensity S B : ℝ) =
      ((G.interedges S B).card : ℝ) := G.card_mul_card_mul_edgeDensity_real S B
  have hSB_pos : 0 < (S.card : ℝ) * B.card := mul_pos hS_pos hB_pos
  have hdens_gt : d₀ + 2 * η < (G.edgeDensity S B : ℝ) := by
    nlinarith only [hsum_gt, hdens_eq, hSB_pos]
  have habs := (le_abs_self ((G.edgeDensity S B : ℝ) - (G.edgeDensity A B : ℝ))).trans hdiff
  linarith only [hdens_gt, habs, hsparse]

private lemma card_bad_clusters_le {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (IrregOf : Fin m → Finset (Fin m))
    (hIrreg_sum : (∑ a : Fin m, ((IrregOf a).card : ℝ)) ≤ ((m * (m - 1) : ℕ) : ℝ) * ρ ^ 2)
    (Bad : Finset (Fin m))
    (hBad_gt : ∀ a ∈ Bad, ρ * m < ((IrregOf a).card : ℝ)) :
    (Bad.card : ℝ) ≤ ρ * m := by
  by_cases hBad : Bad.Nonempty
  · have hm_pos : 0 < m := Fin.pos hBad.choose
    have hsum_gt : (Bad.card : ℝ) * (ρ * m) < ∑ a : Fin m, ((IrregOf a).card : ℝ) := by
      calc (Bad.card : ℝ) * (ρ * m) = ∑ _ ∈ Bad, ρ * m := by simp
        _ < ∑ a ∈ Bad, ((IrregOf a).card : ℝ) := Finset.sum_lt_sum_of_nonempty hBad hBad_gt
        _ ≤ ∑ a : Fin m, ((IrregOf a).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ Nat.cast_nonneg _
    have h3 : ((m * (m - 1) : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hnat : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
      calc ((m * (m - 1) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        _ = (m : ℝ) ^ 2 := by push_cast; ring
    have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    have hrm_pos : 0 < ρ * m := mul_pos hρ (Nat.cast_pos.mpr hm_pos)
    nlinarith only [hsum_gt, hIrreg_sum, h3, hρ2, hrm_pos]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hBad, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma card_sparse_heavy_verts_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (U : Fin m → Finset V)
    {ρ d₀ : ℝ} (hρ : 0 < ρ) (hη_lt1 : ρ ^ 2 < 1) (a : Fin m) (hUa_ne : (U a).Nonempty)
    (SparseOf : Finset (Fin m))
    (hSparse : ∀ b ∈ SparseOf, (U b).Nonempty ∧ G.IsRegularPair (ρ ^ 2) (U a) (U b) ∧
      (G.edgeDensity (U a) (U b) : ℝ) ≤ d₀ + ρ ^ 2)
    (Heavy : Finset V) (hHeavy_sub : Heavy ⊆ U a)
    (hHeavy_gt : ∀ u ∈ Heavy, ρ * m < ((SparseOf.filter fun b ↦
      (d₀ + 2 * ρ ^ 2) * (U b).card < ((G.neighborFinset u ∩ U b).card : ℝ)).card : ℝ)) :
    (Heavy.card : ℝ) ≤ ρ * (U a).card := by
  let High (b : Fin m) : Finset V :=
    (U a).filter fun u ↦ (d₀ + 2 * ρ ^ 2) * (U b).card < ((G.neighborFinset u ∩ U b).card : ℝ)
  by_cases hHeavy : Heavy.Nonempty
  · have hm_pos : 0 < m := by
      obtain ⟨u, hu⟩ := hHeavy
      have hpos : (0 : ℝ) < (SparseOf.filter fun b ↦
          (d₀ + 2 * ρ ^ 2) * (U b).card < ((G.neighborFinset u ∩ U b).card : ℝ)).card :=
        lt_of_le_of_lt (by positivity) (hHeavy_gt u hu)
      obtain ⟨b, _⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
      exact Fin.pos b
    let Pairs : Finset (V × Fin m) :=
      (U a).biUnion fun u ↦
        (SparseOf.filter fun b ↦ u ∈ High b).map
          ⟨fun b ↦ (u, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hPairs_eq : Pairs = SparseOf.biUnion fun b ↦
        (High b).map ⟨fun u ↦ (u, b), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext ⟨u, b⟩
      simp only [Pairs, High, Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨u', hu', b', ⟨hb', _, hdeg⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨b', hb', u', ⟨hu', hdeg⟩, rfl⟩
      · rintro ⟨b', hb', u', ⟨hu', hdeg⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨u', hu', b', ⟨hb', hu', hdeg⟩, rfl⟩
    have hL : (Heavy.card : ℝ) * (ρ * m) < (Pairs.card : ℝ) := by
      have hdisj_L : ((U a) : Set V).PairwiseDisjoint fun u ↦
          (SparseOf.filter fun b ↦ u ∈ High b).map
            ⟨fun b ↦ (u, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p h₁ h₂
        rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp h₂ with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
      have hle_sum : ∑ u ∈ Heavy, ((SparseOf.filter fun b ↦ u ∈ High b).card : ℝ) ≤
          (Pairs.card : ℝ) := by
        rw [Finset.card_biUnion hdisj_L, Nat.cast_sum]
        calc ∑ u ∈ Heavy, ((SparseOf.filter fun b ↦ u ∈ High b).card : ℝ)
            = ∑ u ∈ Heavy, (((SparseOf.filter fun b ↦ u ∈ High b).map
                ⟨fun b ↦ (u, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card : ℝ) := by simp
          _ ≤ ∑ u ∈ U a, (((SparseOf.filter fun b ↦ u ∈ High b).map _).card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hHeavy_sub fun _ _ _ ↦ Nat.cast_nonneg _
      calc (Heavy.card : ℝ) * (ρ * m)
          = ∑ _ ∈ Heavy, ρ * m := by simp
        _ < ∑ u ∈ Heavy, ((SparseOf.filter fun b ↦ u ∈ High b).card : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty hHeavy fun u hu ↦ ?_
            have hu_Ua : u ∈ U a := hHeavy_sub hu
            have heq_f : (SparseOf.filter fun b ↦ u ∈ High b) =
                (SparseOf.filter fun b ↦ (d₀ + 2 * ρ ^ 2) * (U b).card <
                  ((G.neighborFinset u ∩ U b).card : ℝ)) := by
              ext b; simp [High, hu_Ua]
            rw [heq_f]
            exact hHeavy_gt u hu
        _ ≤ (Pairs.card : ℝ) := hle_sum
    have hR : (Pairs.card : ℝ) ≤ (m : ℝ) * ((U a).card * ρ ^ 2) := by
      rw [hPairs_eq]
      calc ((SparseOf.biUnion fun b ↦
            (High b).map ⟨fun u ↦ (u, b), fun _ _ h ↦ (Prod.mk.inj h).1⟩).card : ℝ)
          ≤ ∑ b ∈ SparseOf, ((High b).card : ℝ) := by
            have h1 := Finset.card_biUnion_le (s := SparseOf) (t := fun b ↦
              (High b).map ⟨fun u ↦ (u, b), fun _ _ h ↦ (Prod.mk.inj h).1⟩)
            exact (Nat.cast_le.mpr h1).trans (by simp)
        _ ≤ ∑ _ ∈ SparseOf, (U a).card * ρ ^ 2 := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            rcases hSparse b hb with ⟨hUb_ne, hreg, hsp⟩
            exact (card_high_deg_in_sparse_regular_lt hUa_ne hUb_ne (sq_pos_of_pos hρ) hη_lt1
              hreg hsp).le
        _ = (SparseOf.card : ℝ) * ((U a).card * ρ ^ 2) := by simp
        _ ≤ (m : ℝ) * ((U a).card * ρ ^ 2) := by
            have hsc : SparseOf.card ≤ m :=
              (Finset.card_le_univ SparseOf).trans_eq (Fintype.card_fin m)
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsc) (by positivity)
    have hrm_pos : 0 < ρ * m := mul_pos hρ (Nat.cast_pos.mpr hm_pos)
    nlinarith only [hL, hR, hrm_pos]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hHeavy, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma ks_cleaned_degree_gt {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {m k q_avg : ℕ} {ρ d₀ γ : ℝ} (hρ_pos : 0 < ρ) (hρ_le20 : ρ ≤ 1 / 20)
    (hd₀ : 0 < d₀) (hγ : d₀ < γ) (hρ_gap : 20 * ρ ≤ γ - d₀)
    (hn_pos_nat : 0 < Fintype.card V)
    (hmq1_le : (m : ℝ) * ((q_avg + 1 : ℕ) : ℝ) ≤ (1 + ρ) * Fintype.card V)
    (hq1_small : ((q_avg + 1 : ℕ) : ℝ) ≤ ρ * Fintype.card V)
    {U : Fin m → Finset V} (hU_disj : Pairwise fun a b : Fin m ↦ Disjoint (U a) (U b))
    (hU_max : ∀ b : Fin m, (U b).card ≤ q_avg + 1)
    {V₀ : Finset V} {P : Fin k → Finset V}
    (hP_in_U : ∀ j : Fin k, ∃ b : Fin m, P j ⊆ U b)
    (hcov_P : V₀ ∪ Finset.univ.biUnion P = Finset.univ)
    (hV₀_deg : ∀ v ∈ V₀, G'.degree v = G.degree v)
    (hG'_le : G' ≤ G)
    (BadB : Fin k → V → Finset (Fin m))
    (hBadB_card : ∀ i : Fin k, ∀ u ∈ P i, ((BadB i u).card : ℝ) ≤ 1 + 2 * ρ * m)
    (hOutside_BadB : ∀ (i : Fin k), ∀ u ∈ P i, ∀ (b : Fin m), b ∉ BadB i u →
      (((G.neighborFinset u ∩ U b).card : ℝ) ≤ (d₀ + 2 * ρ ^ 2) * (U b).card) ∨
      (∀ w ∈ U b, G.Adj u w → G'.Adj u w)) :
    ∀ u : V, (G.degree u : ℝ) - γ * Fintype.card V < (G'.degree u : ℝ) := by
  classical
  intro u
  let n := Fintype.card V
  let η := ρ ^ 2
  have hη_pos : 0 < η := sq_pos_of_pos hρ_pos
  by_cases hu0 : u ∈ V₀
  · rw [hV₀_deg u hu0]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
    linarith only [mul_pos (hd₀.trans hγ) hn_pos]
  · have hu_all : u ∈ V₀ ∪ Finset.univ.biUnion P := hcov_P.symm ▸ Finset.mem_univ u
    have hu_bi : u ∈ Finset.univ.biUnion P := (Finset.mem_union.mp hu_all).resolve_left hu0
    rcases Finset.mem_biUnion.mp hu_bi with ⟨i, _, hui⟩
    let Lost : Finset V := G.neighborFinset u \ G'.neighborFinset u
    have hsub_deg : G'.neighborFinset u ⊆ G.neighborFinset u := fun w hw ↦
      (G.mem_neighborFinset u w).mpr (hG'_le ((G'.mem_neighborFinset u w).mp hw))
    have hdeg_diff : (G.degree u : ℝ) - G'.degree u = Lost.card := by
      have h1 : G.degree u = Lost.card + G'.degree u :=
        (Finset.card_sdiff_add_card_eq_card hsub_deg).symm
      have h1r : (G.degree u : ℝ) = Lost.card + G'.degree u := by exact_mod_cast h1
      linarith only [h1r]
    have hLost_split : Lost.card ≤ ∑ b : Fin m, (Lost ∩ U b).card := by
      have hLost_eq : Lost = Finset.univ.biUnion fun b ↦ Lost ∩ U b := by
        ext w
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
        refine ⟨fun hw ↦ ?_, fun ⟨_, hw, _⟩ ↦ hw⟩
        rcases Finset.mem_sdiff.mp hw with ⟨hwG, hwnG'⟩
        have hw_not_V₀ : w ∉ V₀ := fun hw₀ ↦ by
          have hsub_w : G'.neighborFinset w ⊆ G.neighborFinset w := fun z hz ↦
            (G.mem_neighborFinset w z).mpr (hG'_le ((G'.mem_neighborFinset w z).mp hz))
          have heq_w : G'.neighborFinset w = G.neighborFinset w :=
            Finset.eq_of_subset_of_card_le hsub_w (hV₀_deg w hw₀).ge
          have hu_nb : u ∈ G'.neighborFinset w :=
            heq_w.symm ▸ (G.mem_neighborFinset w u).mpr ((G.mem_neighborFinset u w).mp hwG).symm
          exact hwnG' ((G'.mem_neighborFinset u w).mpr ((G'.mem_neighborFinset w u).mp hu_nb).symm)
        have hw_bi : w ∈ Finset.univ.biUnion P :=
          (Finset.mem_union.mp (hcov_P.symm ▸ Finset.mem_univ w)).resolve_left hw_not_V₀
        rcases Finset.mem_biUnion.mp hw_bi with ⟨j, _, hwj⟩
        rcases hP_in_U j with ⟨b, hb⟩
        exact ⟨b, hw, hb hwj⟩
      conv_lhs => rw [hLost_eq]
      exact Finset.card_biUnion_le
    have hLost_Ub : ∀ b : Fin m, ((Lost ∩ U b).card : ℝ) ≤
        (if b ∈ BadB i u then ((q_avg + 1 : ℕ) : ℝ) else 0) + (d₀ + 2 * η) * (U b).card := by
      intro b
      by_cases hcond : b ∈ BadB i u
      · simp only [hcond, ↓reduceIte]
        have h1 : ((Lost ∩ U b).card : ℝ) ≤ ((q_avg + 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_right).trans (hU_max b))
        have hnn : 0 ≤ (d₀ + 2 * η) * (U b).card := by positivity
        linarith only [h1, hnn]
      · simp only [hcond, ↓reduceIte, zero_add]
        rcases hOutside_BadB i u hui b hcond with hdeg_le | hkeep
        · have hsub_nb : Lost ∩ U b ⊆ G.neighborFinset u ∩ U b := fun w hw ↦
            Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).1).1,
              (Finset.mem_inter.mp hw).2⟩
          exact (Nat.cast_le.mpr (Finset.card_le_card hsub_nb)).trans hdeg_le
        · have hemp_L : Lost ∩ U b = ∅ := by
            ext w; simp only [Finset.notMem_empty, iff_false]; intro hw
            rcases Finset.mem_inter.mp hw with ⟨hw_lost, hw_Ub⟩
            rcases Finset.mem_sdiff.mp hw_lost with ⟨hw_G, hw_not_G'⟩
            exact hw_not_G' ((G'.mem_neighborFinset u w).mpr
              (hkeep w hw_Ub ((G.mem_neighborFinset u w).mp hw_G)))
          rw [hemp_L, Finset.card_empty, Nat.cast_zero]
          positivity
    have hsum_U : ∑ b : Fin m, ((U b).card : ℝ) ≤ n := by
      rw [← Nat.cast_sum, ← Finset.card_biUnion fun b₁ _ b₂ _ hne ↦ hU_disj hne]
      exact Nat.cast_le.mpr (Finset.card_le_univ _)
    have hLost_le : (Lost.card : ℝ) ≤
        (1 + 2 * ρ * m) * ((q_avg + 1 : ℕ) : ℝ) + (d₀ + 2 * η) * n := by
      calc (Lost.card : ℝ)
          ≤ ∑ b : Fin m, ((Lost ∩ U b).card : ℝ) := by exact_mod_cast hLost_split
        _ ≤ ∑ b : Fin m,
              ((if b ∈ BadB i u then ((q_avg + 1 : ℕ) : ℝ) else 0) +
                (d₀ + 2 * η) * (U b).card) := Finset.sum_le_sum fun b _ ↦ hLost_Ub b
        _ = ((BadB i u).card : ℝ) * ((q_avg + 1 : ℕ) : ℝ) +
            (d₀ + 2 * η) * ∑ b : Fin m, ((U b).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        _ ≤ (1 + 2 * ρ * m) * ((q_avg + 1 : ℕ) : ℝ) + (d₀ + 2 * η) * n :=
            add_le_add
              (mul_le_mul_of_nonneg_right (hBadB_card i u hui) (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_left hsum_U (by positivity))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
    have hstrict : (1 + 2 * ρ * m) * ((q_avg + 1 : ℕ) : ℝ) + (d₀ + 2 * η) * n < γ * n := by
      dsimp [η]
      nlinarith only [hρ_pos, hρ_le20, hρ_gap, hmq1_le, hq1_small, hn_pos]
    linarith only [hdeg_diff, hLost_le, hstrict]

/-- Komlós–Simonovits cleaned subgraph retaining all edges incident to `V \ ⋃_i P i` and only edges
between active cluster pairs `(P i, P j)`. -/
def ksCleanedSubgraph {V : Type*} (G : SimpleGraph V)
    {k : ℕ} (P : Fin k → Finset V) (activePair : Fin k → Fin k → Prop)
    (hact_symm : ∀ {i j : Fin k}, activePair i j → activePair j i) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∀ i j : Fin k, u ∈ P i → v ∈ P j → activePair i j
  symm := ⟨fun _ _ ⟨hadj, hall⟩ ↦ ⟨hadj.symm, fun j i hv hu ↦ hact_symm (hall i j hu hv)⟩⟩
  loopless := ⟨fun u ⟨hadj, _⟩ ↦ G.loopless.irrefl u hadj⟩

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (P : Fin k → Finset V) (activePair : Fin k → Fin k → Prop)
    [DecidableRel activePair] (hact_symm : ∀ {i j : Fin k}, activePair i j → activePair j i) :
    DecidableRel (G.ksCleanedSubgraph P activePair hact_symm).Adj :=
  inferInstanceAs (DecidableRel fun u v ↦ G.Adj u v ∧ ∀ i j : Fin k, u ∈ P i → v ∈ P j → _)

/-- Adjacency in `G.ksCleanedSubgraph P activePair hact_symm`. -/
@[simp]
theorem ksCleanedSubgraph_adj {V : Type*} (G : SimpleGraph V)
    {k : ℕ} (P : Fin k → Finset V) (activePair : Fin k → Fin k → Prop)
    (hact_symm : ∀ {i j : Fin k}, activePair i j → activePair j i) {u v : V} :
    (G.ksCleanedSubgraph P activePair hact_symm).Adj u v ↔
      G.Adj u v ∧ ∀ i j : Fin k, u ∈ P i → v ∈ P j → activePair i j :=
  Iff.rfl

/-- Cardinality bounds for Komlós–Simonovits cluster selection and sparse-degree vertex removal
from any `(ρ ^ 2)`-regular cluster family `U : Fin m → Finset V`. -/
theorem ks_clean_card_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m q drop : ℕ} {ρ d₀ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le20 : ρ ≤ 1 / 20) (hq_big : 39 / ρ ^ 2 < (q : ℝ))
    (hdrop_ge : ρ * ((q + 1 : ℕ) : ℝ) ≤ (drop : ℝ))
    (hdrop_lt : (drop : ℝ) < ρ * ((q + 1 : ℕ) : ℝ) + 1)
    (U : Fin m → Finset V)
    (hU_min : ∀ a : Fin m, q ≤ (U a).card)
    (hU_max : ∀ a : Fin m, (U a).card ≤ q + 1)
    (IrregOf : Fin m → Finset (Fin m))
    (hIrreg_sum : (∑ a : Fin m, ((IrregOf a).card : ℝ)) ≤ ((m * (m - 1) : ℕ) : ℝ) * ρ ^ 2)
    (GoodSet : Finset (Fin m))
    (hGood : ∀ a : Fin m, a ∉ GoodSet → ρ * m < ((IrregOf a).card : ℝ))
    (SparseOf : Fin m → Finset (Fin m))
    (hSparse : ∀ a : Fin m, ∀ b ∈ SparseOf a,
      G.IsRegularPair (ρ ^ 2) (U a) (U b) ∧ (G.edgeDensity (U a) (U b) : ℝ) ≤ d₀ + ρ ^ 2)
    (HeavyIn : Fin m → Finset V)
    (hHeavy_sub : ∀ a : Fin m, HeavyIn a ⊆ U a)
    (hHeavy_gt : ∀ a : Fin m, ∀ u ∈ HeavyIn a, ρ * m < (((SparseOf a).filter fun b ↦
      (d₀ + 2 * ρ ^ 2) * (U b).card < ((G.neighborFinset u ∩ U b).card : ℝ)).card : ℝ)) :
    (1 - ρ) * m ≤ (GoodSet.card : ℝ) ∧
      1 ≤ q - drop ∧
      (1 - 2 * ρ) * q ≤ ((q - drop : ℕ) : ℝ) ∧
      (∀ a : Fin m, ((U a).card : ℝ) ≤ 2 * ((q - drop : ℕ) : ℝ)) ∧
      (∀ a : Fin m, q - drop ≤ (U a \ HeavyIn a).card) := by
  have hη_lt1 : ρ ^ 2 < 1 := by nlinarith only [hρ_pos, hρ_le20]
  have hBad_card : ((Finset.univ \ GoodSet).card : ℝ) ≤ ρ * m :=
    card_bad_clusters_le hρ_pos IrregOf hIrreg_sum (Finset.univ \ GoodSet)
      fun a ha ↦ hGood a (Finset.mem_sdiff.mp ha).2
  have hk_ge_real : (1 - ρ) * m ≤ (GoodSet.card : ℝ) := by
    have hsum : GoodSet.card + (Finset.univ \ GoodSet).card = m := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
    have hsum_r : (GoodSet.card : ℝ) + (Finset.univ \ GoodSet).card = m := by exact_mod_cast hsum
    linarith only [hsum_r, hBad_card]
  have hρ_q_gt : 39 / ρ < ρ * q := by
    have h1 : ρ * (39 / ρ ^ 2) < ρ * q := mul_lt_mul_of_pos_left hq_big hρ_pos
    have h2 : ρ * (39 / ρ ^ 2) = 39 / ρ := by field_simp [hρ_pos.ne']
    linarith only [h1, h2]
  have h39_rq : (39 : ℝ) < ρ * q := by
    have : (39 : ℝ) ≤ 39 / ρ := by rw [le_div_iff₀ hρ_pos]; linarith only [hρ_le20]
    linarith only [this, hρ_q_gt]
  have hdrop_le : (drop : ℝ) ≤ 2 * ρ * q := by
    have h1 : ρ * ((q + 1 : ℕ) : ℝ) = ρ * (q : ℝ) + ρ := by push_cast; ring
    linarith only [hdrop_lt, h1, h39_rq, hρ_le20]
  have hq_gt20 : (20 : ℝ) < q := by nlinarith only [h39_rq, hρ_le20, hρ_pos]
  have hlt_q : drop < q := by
    exact_mod_cast (by nlinarith only [hdrop_le, hρ_le20, hq_gt20] : (drop : ℝ) < q)
  have hℓ_r : ((q - drop : ℕ) : ℝ) = (q : ℝ) - drop := Nat.cast_sub hlt_q.le
  have hq_pos : 1 ≤ q := by exact_mod_cast (by linarith only [hq_gt20] : (1 : ℝ) ≤ q)
  have hU_ne : ∀ a : Fin m, (U a).Nonempty := fun a ↦
    Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hq_pos.trans (hU_min a)))
  refine ⟨hk_ge_real, by omega, by linarith only [hℓ_r, hdrop_le], fun a ↦ ?_, fun a ↦ ?_⟩
  · have hUa_le : ((U a).card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hU_max a
    nlinarith only [hUa_le, hℓ_r, hdrop_le, hρ_le20, hq_gt20]
  · have hHeavy_le : ((HeavyIn a).card : ℝ) ≤ ρ * (U a).card :=
      card_sparse_heavy_verts_le U hρ_pos hη_lt1 a (hU_ne a) (SparseOf a)
        (fun b hb ↦ ⟨hU_ne b, (hSparse a b hb).1, (hSparse a b hb).2⟩)
        (HeavyIn a) (hHeavy_sub a) (hHeavy_gt a)
    have hUa_max_r : ((U a).card : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hU_max a
    have hHeavy_drop : (HeavyIn a).card ≤ drop :=
      Nat.cast_le.mp
        ((hHeavy_le.trans (mul_le_mul_of_nonneg_left hUa_max_r hρ_pos.le)).trans hdrop_ge)
    rw [Finset.card_sdiff_of_subset (hHeavy_sub a)]
    exact tsub_le_tsub (hU_min a) hHeavy_drop

/-- Soundness of the Komlós–Simonovits cleaned partition `(V₀, P, ksCleanedSubgraph)` from any
equal-sized subcluster selection `P i ⊆ U (goodIdx i) \ HeavyIn (goodIdx i)`. -/
theorem ks_cleaned_partition_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {m k q ℓ : ℕ} {ρ d₀ γ μ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le20 : ρ ≤ 1 / 20) (hρ_μ : 20 * ρ ≤ μ)
    (hd₀ : 0 < d₀) (hγ : d₀ < γ) (hρ_gap : 20 * ρ ≤ γ - d₀)
    (hn_pos : 0 < Fintype.card V)
    (hmq_ge : (1 - ρ) * Fintype.card V ≤ (m : ℝ) * q)
    (hmq1_le : (m : ℝ) * ((q + 1 : ℕ) : ℝ) ≤ (1 + ρ) * Fintype.card V)
    (hq1_small : ((q + 1 : ℕ) : ℝ) ≤ ρ * Fintype.card V)
    (hk_ge : (1 - ρ) * m ≤ (k : ℝ))
    (hℓ_ge : (1 - 2 * ρ) * q ≤ (ℓ : ℝ))
    {U : Fin m → Finset V} (hU_disj : Pairwise fun a b : Fin m ↦ Disjoint (U a) (U b))
    (hU_max : ∀ a : Fin m, (U a).card ≤ q + 1)
    (hU_le_2ℓ : ∀ a : Fin m, ((U a).card : ℝ) ≤ 2 * ℓ)
    (IrregOf SparseOf : Fin m → Finset (Fin m))
    (HeavyIn : Fin m → Finset V)
    (goodIdx : Fin k ↪ Fin m)
    (hgood_irreg : ∀ i : Fin k, ((IrregOf (goodIdx i)).card : ℝ) ≤ ρ * m)
    (P : Fin k → Finset V)
    (hP_sub : ∀ i : Fin k, P i ⊆ U (goodIdx i) \ HeavyIn (goodIdx i))
    (hP_card : ∀ i : Fin k, (P i).card = ℓ)
    (hnot_heavy : ∀ i : Fin k, ∀ u ∈ P i,
      (((SparseOf (goodIdx i)).filter fun b ↦
        (d₀ + 2 * ρ ^ 2) * (U b).card < ((G.neighborFinset u ∩ U b).card : ℝ)).card : ℝ) ≤
        ρ * m)
    (activePair : Fin k → Fin k → Prop) [DecidableRel activePair]
    (hact_symm : ∀ {i j : Fin k}, activePair i j → activePair j i)
    (hact_imp : ∀ i j : Fin k, activePair i j →
      i ≠ j ∧ G.IsRegularPair (ρ ^ 2) (U (goodIdx i)) (U (goodIdx j)) ∧
        d₀ + ρ ^ 2 ≤ (G.edgeDensity (U (goodIdx i)) (U (goodIdx j)) : ℝ))
    (hor_cluster : ∀ (i : Fin k) (b : Fin m), b ≠ goodIdx i → b ∉ IrregOf (goodIdx i) →
      b ∈ SparseOf (goodIdx i) ∨ (∀ j : Fin k, goodIdx j = b → activePair i j)) :
    let V₀ : Finset V := Finset.univ \ Finset.univ.biUnion P
    let G' : SimpleGraph V := G.ksCleanedSubgraph P activePair hact_symm
    (V₀.card : ℝ) ≤ μ * Fintype.card V ∧
      (∀ i : Fin k, Disjoint V₀ (P i)) ∧
      Pairwise (fun i j : Fin k ↦ Disjoint (P i) (P j)) ∧
      V₀ ∪ Finset.univ.biUnion P = Finset.univ ∧
      G' ≤ G ∧
      (∀ v ∈ V₀, G'.degree v = G.degree v) ∧
      (∀ i : Fin k, ∀ u ∈ P i, ∀ v ∈ P i, ¬ G'.Adj u v) ∧
      (∀ i j : Fin k, G'.IsRegularPair μ (P i) (P j) ∧
        (G'.interedges (P i) (P j) = ∅ ∨ d₀ ≤ (G'.edgeDensity (P i) (P j) : ℝ))) ∧
      (∀ v : V, (G.degree v : ℝ) - γ * Fintype.card V < (G'.degree v : ℝ)) := by
  classical
  intro V₀ G'
  let n := Fintype.card V
  let η := ρ ^ 2
  have hη_nn : 0 ≤ η := sq_nonneg ρ
  have hη_half : η ≤ 1 / 2 := by dsimp [η]; nlinarith only [hρ_pos, hρ_le20]
  have hη_μ : 2 * η ≤ μ := by dsimp [η]; nlinarith only [hρ_pos, hρ_le20, hρ_μ]
  have hμ_nn : 0 ≤ μ := by linarith only [hρ_pos, hρ_μ]
  have hP_disj : Pairwise (fun i j : Fin k ↦ Disjoint (P i) (P j)) := fun i j hij ↦
    (hU_disj fun h ↦ hij (goodIdx.injective h)).mono
      ((hP_sub i).trans Finset.sdiff_subset) ((hP_sub j).trans Finset.sdiff_subset)
  have hV₀_card : (V₀.card : ℝ) ≤ μ * n := by
    have hbiU_card : (Finset.univ.biUnion P).card = k * ℓ := by
      rw [Finset.card_biUnion fun i _ j _ hij ↦ hP_disj hij]; simp [hP_card]
    have hk_le : k * ℓ ≤ n := by rw [← hbiU_card]; exact Finset.card_le_univ _
    have hV₀_r : (V₀.card : ℝ) = (n : ℝ) - (k : ℝ) * ℓ := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hbiU_card,
        Nat.cast_sub hk_le, Nat.cast_mul]
    have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hkl_ge : (1 - 4 * ρ) * n ≤ (k : ℝ) * ℓ := by
      have h14 : 1 - 4 * ρ ≤ (1 - ρ) * (1 - 2 * ρ) * (1 - ρ) := by
        have hsq : 0 ≤ ρ ^ 2 * (5 - 2 * ρ) :=
          mul_nonneg (sq_nonneg ρ) (by linarith only [hρ_le20])
        linarith only [show (1 - ρ) * (1 - 2 * ρ) * (1 - ρ) =
          1 - 4 * ρ + ρ ^ 2 * (5 - 2 * ρ) by ring, hsq]
      calc (1 - 4 * ρ) * n
          ≤ ((1 - ρ) * (1 - 2 * ρ)) * ((1 - ρ) * n) := by
            have := mul_le_mul_of_nonneg_right h14 hn_pos_r.le; linarith only [this]
        _ ≤ ((1 - ρ) * (1 - 2 * ρ)) * ((m : ℝ) * q) :=
            mul_le_mul_of_nonneg_left hmq_ge
              (mul_nonneg (by linarith only [hρ_le20]) (by linarith only [hρ_le20]))
        _ = ((1 - ρ) * m) * ((1 - 2 * ρ) * q) := by ring
        _ ≤ (k : ℝ) * ℓ := mul_le_mul hk_ge hℓ_ge
            (mul_nonneg (by linarith only [hρ_le20]) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hstep3 : 4 * ρ * n ≤ μ * n :=
      mul_le_mul_of_nonneg_right (by linarith only [hρ_pos, hρ_μ]) hn_pos_r.le
    linarith only [hV₀_r, hkl_ge, hstep3]
  have hV₀_deg : ∀ v ∈ V₀, G'.degree v = G.degree v := by
    intro v hv₀; simp only [SimpleGraph.degree]; congr 1; ext w
    simp only [G'.mem_neighborFinset, G.mem_neighborFinset]
    exact ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, fun i _ hvi _ ↦
      ((Finset.mem_sdiff.mp hv₀).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩)).elim⟩⟩
  refine ⟨hV₀_card, fun i ↦ Finset.disjoint_left.mpr fun x hx₀ hxi ↦
      (Finset.mem_sdiff.mp hx₀).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hxi⟩),
    hP_disj, Finset.sdiff_union_of_subset (Finset.subset_univ _),
    fun _ _ h ↦ h.1, hV₀_deg, fun i u hu v hv ⟨_, hall⟩ ↦ (hact_imp i i (hall i i hu hv)).1 rfl,
    fun i j ↦ ?_, ?_⟩
  · by_cases hact : activePair i j
    · have hinter_eq : G'.interedges (P i) (P j) = G.interedges (P i) (P j) := by
        ext ⟨u, v⟩
        simp only [G'.mk_mem_interedges_iff, G.mk_mem_interedges_iff]
        refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, fun ⟨hu, hv, hadj⟩ ↦ ⟨hu, hv, hadj, ?_⟩⟩
        intro i' j' hu' hv'
        have hi' : i' = i := by by_contra hne; exact Finset.disjoint_left.mp (hP_disj hne) hu' hu
        have hj' : j' = j := by by_contra hne; exact Finset.disjoint_left.mp (hP_disj hne) hv' hv
        rwa [hi', hj']
      have hdens_eq : ∀ A' ⊆ P i, ∀ B' ⊆ P j, G'.edgeDensity A' B' = G.edgeDensity A' B' := by
        intro A' hA' B' hB'
        have heq' : G'.interedges A' B' = G.interedges A' B' := by
          ext p
          have hp_sub2 := G.interedges_mono hA' hB'
          simp only [G'.mem_interedges_iff, G.mem_interedges_iff]
          refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩, fun h ↦ ⟨h.1, h.2.1, ?_⟩⟩
          have hpG : p ∈ G.interedges (P i) (P j) := hp_sub2 (G.mem_interedges_iff.mpr h)
          rw [← hinter_eq] at hpG; exact (G'.mem_interedges_iff.mp hpG).2.2
        simp only [SimpleGraph.edgeDensity_def, heq']
      rcases hact_imp i j hact with ⟨_, hreg_ab, hd_ge⟩
      obtain ⟨hregG, hdiff⟩ := hreg_ab.subcluster_isRegularPair hη_nn
        ((hP_sub i).trans Finset.sdiff_subset) ((hP_sub j).trans Finset.sdiff_subset)
        (by rw [hP_card i]; exact hU_le_2ℓ (goodIdx i))
        (by rw [hP_card j]; exact hU_le_2ℓ (goodIdx j)) hη_half hη_μ
      refine ⟨fun A' hA' B' hB' hAc hBc ↦ ?_, Or.inr ?_⟩
      · rw [hdens_eq A' hA' B' hB', hdens_eq (P i) Finset.Subset.rfl (P j) Finset.Subset.rfl]
        exact hregG hA' hB' hAc hBc
      · rw [hdens_eq (P i) Finset.Subset.rfl (P j) Finset.Subset.rfl]
        linarith only [neg_le_of_abs_le hdiff, hd_ge]
    · have hemp : G'.interedges (P i) (P j) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨u, v⟩ huv
        rcases G'.mk_mem_interedges_iff.mp huv with ⟨hu, hv, _, hall⟩
        exact hact (hall i j hu hv)
      exact ⟨(isRegularPair_of_interedges_empty hemp hμ_nn).1, Or.inl hemp⟩
  · let BadB (i : Fin k) (u : V) : Finset (Fin m) :=
      ({goodIdx i} ∪ IrregOf (goodIdx i)) ∪
        ((SparseOf (goodIdx i)).filter fun b ↦
          (d₀ + 2 * η) * (U b).card < ((G.neighborFinset u ∩ U b).card : ℝ))
    refine ks_cleaned_degree_gt hρ_pos hρ_le20 hd₀ hγ hρ_gap hn_pos hmq1_le hq1_small
      hU_disj hU_max (fun j ↦ ⟨goodIdx j, (hP_sub j).trans Finset.sdiff_subset⟩)
      (Finset.sdiff_union_of_subset (Finset.subset_univ _)) hV₀_deg (fun _ _ h ↦ h.1) BadB ?_ ?_
    · intro i u hui
      have hc2 := Finset.card_union_le ({goodIdx i} ∪ IrregOf (goodIdx i))
        ((SparseOf (goodIdx i)).filter fun b ↦
          (d₀ + 2 * η) * (U b).card < ((G.neighborFinset u ∩ U b).card : ℝ))
      have hc3 := Finset.card_union_le ({goodIdx i} : Finset (Fin m)) (IrregOf (goodIdx i))
      simp only [Finset.card_singleton] at hc3
      have hc_nat : (BadB i u).card ≤ 1 + (IrregOf (goodIdx i)).card +
          ((SparseOf (goodIdx i)).filter fun b ↦
            (d₀ + 2 * η) * (U b).card < ((G.neighborFinset u ∩ U b).card : ℝ)).card := by
        dsimp only [BadB]; omega
      have hc_r : ((BadB i u).card : ℝ) ≤ 1 + (IrregOf (goodIdx i)).card +
          (((SparseOf (goodIdx i)).filter fun b ↦
            (d₀ + 2 * η) * (U b).card < ((G.neighborFinset u ∩ U b).card : ℝ)).card : ℝ) := by
        exact_mod_cast hc_nat
      linarith only [hc_r, hgood_irreg i, hnot_heavy i u hui]
    · intro i u hui b hb_not
      simp only [BadB, Finset.mem_union, Finset.mem_singleton, not_or] at hb_not
      rcases hb_not with ⟨⟨hba, hnot_irreg⟩, hnot_high⟩
      rcases hor_cluster i b hba hnot_irreg with hb_sp | hb_act
      · refine Or.inl ?_
        by_contra hgt
        exact hnot_high (Finset.mem_filter.mpr ⟨hb_sp, not_le.mp hgt⟩)
      · refine Or.inr fun w hw_Ub hadj ↦ ⟨hadj, fun i' j' hui' hwj' ↦ ?_⟩
        have hi' : i' = i := by by_contra hne; exact Finset.disjoint_left.mp (hP_disj hne) hui' hui
        have hb_eq : goodIdx j' = b := by
          by_contra hne
          exact Finset.disjoint_left.mp (hU_disj hne)
            (((hP_sub j').trans Finset.sdiff_subset) hwj') hw_Ub
        exact hi' ▸ hb_act j' hb_eq

private lemma uniform_irregOf_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Q : Finpartition (Finset.univ : Finset V)}
    {ρ : ℝ} (hQ_unif : Q.IsUniform G (ρ ^ 2)) (eqvQ : Fin Q.parts.card ≃ Q.parts) :
    let m := Q.parts.card
    let U : Fin m → Finset V := fun a ↦ (eqvQ a).1
    let IrregOf (a : Fin m) :=
      (Finset.univ.erase a).filter fun b ↦ ¬ G.IsUniform (ρ ^ 2) (U a) (U b)
    (∑ a : Fin m, ((IrregOf a).card : ℝ)) ≤ ((m * (m - 1) : ℕ) : ℝ) * ρ ^ 2 := by
  classical
  intro m U IrregOf
  let Mapped := Finset.univ.biUnion fun a : Fin m ↦
    (IrregOf a).map ⟨fun b ↦ (U a, U b), fun _ _ h ↦
      eqvQ.injective (Subtype.ext (Prod.mk.inj h).2)⟩
  have hdisj_m : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fun a ↦
      (IrregOf a).map ⟨fun b ↦ (U a, U b), fun _ _ h ↦
        eqvQ.injective (Subtype.ext (Prod.mk.inj h).2)⟩ := by
    intro a₁ _ a₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro _ h₁ h₂
    rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h₂ with ⟨_, _, heq⟩
    exact hne (eqvQ.injective (Subtype.ext (Prod.mk.inj heq).1)).symm
  have hsub_m : Mapped ⊆ Q.nonUniforms G (ρ ^ 2) := by
    intro _ huv
    rcases Finset.mem_biUnion.mp huv with ⟨a, _, hb_map⟩
    rcases Finset.mem_map.mp hb_map with ⟨b, hb_mem, rfl⟩
    rw [Finpartition.mk_mem_nonUniforms]
    exact ⟨(eqvQ a).2, (eqvQ b).2,
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp hb_mem).1).1
        (eqvQ.injective (Subtype.ext h)).symm, (Finset.mem_filter.mp hb_mem).2⟩
  have h1 : ∑ a : Fin m, (IrregOf a).card = Mapped.card := by
    rw [Finset.card_biUnion hdisj_m]; simp
  rw [← Nat.cast_sum]
  exact (Nat.cast_le.mpr (h1 ▸ Finset.card_le_card hsub_m)).trans hQ_unif

/-- **Two-parameter Komlós–Simonovits Degree-Form Regularity Lemma**: for every regularity/remainder
budget `0 < μ`, density threshold `0 < d₀`, degree-loss budget `d₀ < γ`, and `1 ≤ K`, there exists
`N ≥ K` such that every finite graph `G` on `n > N` vertices admits an exceptional set `V₀`, equal
nonempty parts `P : Fin k → Finset V` (`K ≤ k ≤ N`, `#(P i) = ℓ`, `#V₀ ≤ μ * n`), and a subgraph
`G' ≤ G` in which each `P i` is independent, every `(P i, P j)` is `μ`-regular with density `0` or
`≥ d₀`, and every `v ∈ V` satisfies `(G.degree v : ℝ) - γ * n < G'.degree v`. -/
theorem exists_two_param_degree_regular_partition {μ d₀ γ : ℝ} (hμ : 0 < μ) (hd₀ : 0 < d₀)
    (hγ : d₀ < γ) {K : ℕ} (hK : 1 ≤ K) :
    ∃ N : ℕ, K ≤ N ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N < Fintype.card V →
        ∃ (k ℓ : ℕ) (V₀ : Finset V) (P : Fin k → Finset V) (G' : SimpleGraph V),
          ∃ (_ : DecidableRel G'.Adj),
          K ≤ k ∧ k ≤ N ∧ 1 ≤ ℓ ∧
          (V₀.card : ℝ) ≤ μ * Fintype.card V ∧
          (∀ i : Fin k, (P i).card = ℓ) ∧
          (∀ i : Fin k, Disjoint V₀ (P i)) ∧
          Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
          V₀ ∪ Finset.univ.biUnion P = Finset.univ ∧
          G' ≤ G ∧
          (∀ v ∈ V₀, G'.degree v = G.degree v) ∧
          (∀ i : Fin k, ∀ u ∈ P i, ∀ v ∈ P i, ¬ G'.Adj u v) ∧
          (∀ i j : Fin k, G'.IsRegularPair μ (P i) (P j) ∧
            (G'.interedges (P i) (P j) = ∅ ∨ d₀ ≤ (G'.edgeDensity (P i) (P j) : ℝ))) ∧
          (∀ v : V, (G.degree v : ℝ) - γ * Fintype.card V < (G'.degree v : ℝ)) := by
  let ρ : ℝ := min (1 / 20) (min (μ / 20) ((γ - d₀) / 20))
  have hρ_pos : 0 < ρ := by refine lt_min (by norm_num) (lt_min ?_ ?_) <;> linarith
  have hρ_le20 : ρ ≤ 1 / 20 := min_le_left _ _
  have hρ_μ : 20 * ρ ≤ μ := by
    have : ρ ≤ μ / 20 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hρ_gap : 20 * ρ ≤ γ - d₀ := by
    have : ρ ≤ (γ - d₀) / 20 := (min_le_right _ _).trans (min_le_right _ _); linarith
  let η : ℝ := ρ ^ 2
  have hη_pos : 0 < η := sq_pos_of_pos hρ_pos
  have hη_lt1 : η < 1 := by dsimp [η]; nlinarith only [hρ_pos, hρ_le20]
  have hη_half : η ≤ 1 / 2 := by dsimp [η]; nlinarith only [hρ_pos, hρ_le20]
  have hη_μ : 2 * η ≤ μ := by dsimp [η]; nlinarith only [hρ_pos, hρ_le20, hρ_μ]
  obtain ⟨C_ρ, hC_ρ⟩ := exists_nat_gt (20 / ρ)
  obtain ⟨L₀, h2K_L₀, hCρ_L₀⟩ : ∃ L₀ : ℕ, 2 * K ≤ L₀ ∧ C_ρ ≤ L₀ :=
    ⟨max (2 * K) C_ρ, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨M', hL₀_M', hB_M'⟩ :
      ∃ M' : ℕ, L₀ ≤ M' ∧ SzemerediRegularity.bound η L₀ ≤ M' :=
    ⟨max L₀ (SzemerediRegularity.bound η L₀), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C_M, hC_M⟩ := exists_nat_gt ((40 * (M' : ℝ)) / η)
  obtain ⟨N, hM'_N, hCM_N⟩ : ∃ N : ℕ, M' ≤ N ∧ C_M ≤ N :=
    ⟨max M' C_M, le_max_left _ _, le_max_right _ _⟩
  have hK_le_N : K ≤ N := by omega
  refine ⟨N, hK_le_N, ?_⟩
  intro V _ _ G _ hN_lt
  classical
  let n : ℕ := Fintype.card V
  have hL₀_le_n : L₀ ≤ n := by omega
  obtain ⟨Q, hQ_eq, hL₀_m, hm_bound, hQ_unif⟩ := szemeredi_regularity G hη_pos hL₀_le_n
  let m : ℕ := Q.parts.card
  have hm_le_M' : m ≤ M' := hm_bound.trans hB_M'
  have hm_pos : 0 < m := by omega
  let eqvQ : Fin m ≃ Q.parts := Q.parts.equivFin.symm
  let U : Fin m → Finset V := fun a ↦ (eqvQ a).1
  have hU_ne : ∀ a : Fin m, (U a).Nonempty := fun a ↦ Q.nonempty_of_mem_parts (eqvQ a).2
  let q_avg : ℕ := n / m
  have hn_gt_40 : (40 * (m : ℝ)) / η < n := by
    have h2 : (m : ℝ) ≤ M' := Nat.cast_le.mpr hm_le_M'
    have h3 : (40 * (m : ℝ)) / η ≤ (40 * (M' : ℝ)) / η :=
      div_le_div_of_nonneg_right (by linarith only [h2]) hη_pos.le
    have h4 : (C_M : ℝ) < n := Nat.cast_lt.mpr (by omega)
    linarith only [h3, hC_M, h4]
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hn_lt_mq1 : n < m * (q_avg + 1) := by
    calc n = m * q_avg + n % m := (Nat.div_add_mod n m).symm
      _ < m * q_avg + m := Nat.add_lt_add_left (Nat.mod_lt n hm_pos) _
      _ = m * (q_avg + 1) := by ring
  have hq_gt : 39 / η < q_avg := by
    have hn_le : (n : ℝ) < (m : ℝ) * ((q_avg : ℝ) + 1) := by exact_mod_cast hn_lt_mq1
    have h40 : 40 * (m : ℝ) < n * η := (div_lt_iff₀ hη_pos).mp hn_gt_40
    have hcancel : 40 < ((q_avg : ℝ) + 1) * η := by nlinarith only [hn_le, h40, hm_pos_r, hη_pos]
    have hη_le1 : η ≤ 1 := hη_lt1.le
    have h39 : 39 < (q_avg : ℝ) * η := by nlinarith only [hcancel, hη_le1]
    exact (div_lt_iff₀ hη_pos).mpr h39
  have hm_small : (m : ℝ) ≤ ρ * n := by
    have h40 : 40 * (m : ℝ) < n * η := (div_lt_iff₀ hη_pos).mp hn_gt_40
    have hη_def : η = ρ * ρ := by dsimp [η]; ring
    rw [hη_def] at h40; nlinarith only [h40, hρ_pos, hρ_le20, hm_pos_r]
  let IrregOf (a : Fin m) := (Finset.univ.erase a).filter fun b ↦ ¬ G.IsUniform η (U a) (U b)
  have hIrreg_sum : (∑ a : Fin m, ((IrregOf a).card : ℝ)) ≤ ((m * (m - 1) : ℕ) : ℝ) * ρ ^ 2 :=
    uniform_irregOf_sum_le hQ_unif eqvQ
  let GoodSet : Finset (Fin m) := Finset.univ.filter fun a ↦ ((IrregOf a).card : ℝ) ≤ ρ * m
  let drop : ℕ := Nat.ceil (ρ * ((q_avg + 1 : ℕ) : ℝ))
  let SparseOf (a : Fin m) : Finset (Fin m) :=
    (Finset.univ.erase a).filter fun b ↦
      G.IsUniform η (U a) (U b) ∧ (G.edgeDensity (U a) (U b) : ℝ) < d₀ + η
  let HeavyIn (a : Fin m) : Finset V :=
    (U a).filter fun u ↦ ρ * m < ((SparseOf a).filter fun b ↦
      (d₀ + 2 * η) * (U b).card < ((G.neighborFinset u ∩ U b).card : ℝ)).card
  obtain ⟨hk_ge_real, hℓ_pos, hℓ_ge, hU_le_2ℓ, hClean_ge⟩ :=
    ks_clean_card_bounds hρ_pos hρ_le20 hq_gt (Nat.le_ceil _) (Nat.ceil_lt_add_one (by positivity))
      U (fun a ↦ hQ_eq.average_le_card_part (eqvQ a).2)
      (fun a ↦ hQ_eq.card_part_le_average_add_one (eqvQ a).2) IrregOf hIrreg_sum GoodSet
      (fun a ha ↦ not_le.mp (by simpa [GoodSet] using ha)) SparseOf
      (fun a b hb ↦ ⟨(Finset.mem_filter.mp hb).2.1.isRegularPair le_rfl,
        (Finset.mem_filter.mp hb).2.2.le⟩)
      HeavyIn (fun _ ↦ Finset.filter_subset _ _) (fun _ _ hu ↦ (Finset.mem_filter.mp hu).2)
  let k : ℕ := GoodSet.card
  let ℓ : ℕ := q_avg - drop
  have hk_bounds : K ≤ k ∧ k ≤ N := by
    have hhalf : (m : ℝ) / 2 ≤ (1 - ρ) * m := by nlinarith only [hρ_le20, hm_pos_r]
    have h2K : (2 * K : ℝ) ≤ m := by exact_mod_cast h2K_L₀.trans hL₀_m
    have hkK : K ≤ k := by exact_mod_cast (by linarith only [hhalf, h2K, hk_ge_real] : (K : ℝ) ≤ k)
    have hk_le_m : k ≤ m := (Finset.card_le_univ GoodSet).trans_eq (Fintype.card_fin m)
    exact ⟨hkK, hk_le_m.trans (hm_le_M'.trans hM'_N)⟩
  let eGood : Fin k ≃ GoodSet := GoodSet.equivFin.symm
  let goodIdx : Fin k ↪ Fin m := eGood.toEmbedding.trans (Function.Embedding.subtype _)
  have hex_P : ∀ i : Fin k, ∃ S ⊆ U (goodIdx i) \ HeavyIn (goodIdx i), S.card = ℓ :=
    fun i ↦ Finset.exists_subset_card_eq (hClean_ge (goodIdx i))
  let P : Fin k → Finset V := fun i ↦ Classical.choose (hex_P i)
  have hP_sub : ∀ i : Fin k, P i ⊆ U (goodIdx i) \ HeavyIn (goodIdx i) :=
    fun i ↦ (Classical.choose_spec (hex_P i)).1
  have hP_card : ∀ i : Fin k, (P i).card = ℓ := fun i ↦ (Classical.choose_spec (hex_P i)).2
  have hU_disj : Pairwise (fun a b : Fin m ↦ Disjoint (U a) (U b)) := fun a b hab ↦
    Q.disjoint (eqvQ a).2 (eqvQ b).2 fun h ↦ hab (eqvQ.injective (Subtype.ext h))
  let activePair (i j : Fin k) : Prop :=
    i ≠ j ∧ G.IsUniform η (U (goodIdx i)) (U (goodIdx j)) ∧
      d₀ + η ≤ (G.edgeDensity (U (goodIdx i)) (U (goodIdx j)) : ℝ)
  have hact_symm : ∀ {i j : Fin k}, activePair i j → activePair j i := fun ⟨hne, hun, hd⟩ ↦
    ⟨hne.symm, hun.symm, by rwa [G.edgeDensity_comm]⟩
  have hmq_ge : (1 - ρ) * n ≤ (m : ℝ) * q_avg := by
    have hn_lt : (n : ℝ) < (m : ℝ) * ((q_avg : ℝ) + 1) := by exact_mod_cast hn_lt_mq1
    linarith only [hn_lt, hm_small]
  have hmq1_le : (m : ℝ) * ((q_avg + 1 : ℕ) : ℝ) ≤ (1 + ρ) * n := by
    have hmq_le : (m : ℝ) * q_avg ≤ n := by exact_mod_cast Nat.mul_div_le n m
    push_cast; linarith only [hmq_le, hm_small]
  have hq1_small : ((q_avg + 1 : ℕ) : ℝ) ≤ ρ * n := by
    have hrm : 20 < (m : ℝ) * ρ := (div_lt_iff₀ hρ_pos).mp
      (hC_ρ.trans_le (Nat.cast_le.mpr (hCρ_L₀.trans hL₀_m)))
    have hprod_q : 20 * ((q_avg + 1 : ℕ) : ℝ) < (1 + ρ) * (ρ * n) := by
      calc 20 * ((q_avg + 1 : ℕ) : ℝ)
          < ((m : ℝ) * ρ) * ((q_avg + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_right hrm (by positivity)
        _ = ((m : ℝ) * ((q_avg + 1 : ℕ) : ℝ)) * ρ := by ring
        _ ≤ ((1 + ρ) * n) * ρ := mul_le_mul_of_nonneg_right hmq1_le hρ_pos.le
        _ = (1 + ρ) * (ρ * n) := by ring
    have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    nlinarith only [hprod_q, hρ_le20, hρ_pos, hn_pos_r]
  obtain ⟨hV₀_card, hV₀_disj, hP_disj, hcov_P, hG'_le, hV₀_deg, hP_indep, hP_reg, hG'_deg⟩ :=
    ks_cleaned_partition_spec hρ_pos hρ_le20 hρ_μ hd₀ hγ hρ_gap (by omega) hmq_ge hmq1_le hq1_small
      hk_ge_real hℓ_ge hU_disj (fun a ↦ hQ_eq.card_part_le_average_add_one (eqvQ a).2) hU_le_2ℓ
      IrregOf SparseOf HeavyIn goodIdx (fun i ↦ (Finset.mem_filter.mp (eGood i).2).2) P hP_sub
      hP_card (fun i u hui ↦ by
        by_contra hgt
        exact (Finset.mem_sdiff.mp (hP_sub i hui)).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hP_sub i hui)).1, not_le.mp hgt⟩))
      activePair hact_symm
      (fun _ _ ⟨hne, hun, hd⟩ ↦ ⟨hne, hun.isRegularPair le_rfl, hd⟩)
      (fun i b hba hnot_irreg ↦ by
        have hun_ab : G.IsUniform η (U (goodIdx i)) (U b) := by
          by_contra hnu
          exact hnot_irreg (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩,
            hnu⟩)
        by_cases hsp : (G.edgeDensity (U (goodIdx i)) (U b) : ℝ) < d₀ + η
        · exact Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩, hun_ab, hsp⟩)
        · exact Or.inr fun j hj ↦ ⟨fun h ↦ hba (hj ▸ congrArg goodIdx h.symm),
            hj ▸ hun_ab, hj ▸ not_lt.mp hsp⟩)
  exact ⟨k, ℓ, Finset.univ \ Finset.univ.biUnion P, P,
    G.ksCleanedSubgraph P activePair hact_symm, inferInstance, hk_bounds.1, hk_bounds.2,
    hℓ_pos, hV₀_card, hP_card, hV₀_disj, hP_disj, hcov_P, hG'_le, hV₀_deg, hP_indep,
    hP_reg, hG'_deg⟩

/-- **Komlós–Simonovits Degree-Form Regularity Lemma**: for every `0 < ε` and `1 ≤ K`, there exists
`N ≥ K` such that every finite graph `G` on `n > N` vertices admits an exceptional set `V₀`
(`#V₀ ≤ ε ^ 5 * n`), equal nonempty parts `P : Fin k → Finset V` (`K ≤ k ≤ N`, `#(P i) = ℓ`), and
a subgraph `G' ≤ G` in which each `P i` is independent, every `(P i, P j)` is `(ε ^ 5)`-regular
with density `0` or `≥ ε / 4`, and every `v ∈ V` satisfies
`(G.degree v : ℝ) - (ε / 3) * n < G'.degree v`. -/
theorem exists_degree_form_regular_partition {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K) :
    ∃ N : ℕ, K ≤ N ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        N < Fintype.card V →
        ∃ (k ℓ : ℕ) (V₀ : Finset V) (P : Fin k → Finset V) (G' : SimpleGraph V),
          ∃ (_ : DecidableRel G'.Adj),
          K ≤ k ∧ k ≤ N ∧ 1 ≤ ℓ ∧
          (V₀.card : ℝ) ≤ ε ^ 5 * Fintype.card V ∧
          (∀ i : Fin k, (P i).card = ℓ) ∧
          (∀ i : Fin k, Disjoint V₀ (P i)) ∧
          Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
          V₀ ∪ Finset.univ.biUnion P = Finset.univ ∧
          G' ≤ G ∧
          (∀ v ∈ V₀, G'.degree v = G.degree v) ∧
          (∀ i : Fin k, ∀ u ∈ P i, ∀ v ∈ P i, ¬ G'.Adj u v) ∧
          (∀ i j : Fin k, G'.IsRegularPair (ε ^ 5) (P i) (P j) ∧
            (G'.interedges (P i) (P j) = ∅ ∨ ε / 4 ≤ (G'.edgeDensity (P i) (P j) : ℝ))) ∧
          (∀ v : V, (G.degree v : ℝ) - (ε / 3) * Fintype.card V < (G'.degree v : ℝ)) :=
  exists_two_param_degree_regular_partition (pow_pos hε 5) (by positivity) (by linarith) hK

end KomlosSimonovits

end SimpleGraph

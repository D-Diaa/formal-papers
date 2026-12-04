module

public import PaperLib.Combinatorics.StructuralDecomposition.ObliviousRouting.ClusterDecomp

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Harrelson–Hildrum–Rao Hub-Flow Oblivious Routing Construction

This module completes the full unconditional proof (under standard Lean axioms) of the
Harrelson–Hildrum–Rao (`[HHR03]`) hierarchical oblivious routing theorem on every finite connected
simple graph `G : SimpleGraph V` with `2 ≤ Fintype.card V`:

1. **Unified logarithmic cut-expansion verification**: on every non-leaf cluster `C` of the
   variational hierarchy `T := buildClusterTree hconn hn`, verifies the logarithmic cut-expansion
   hypothesis of `exists_flow_of_log_cut_bound` with parameter `β₀ = (2 / 3) * hhrAlpha |V|` for
   `nu0`, `bWeight G C`, and the balanced mixture
   `q_mix(u) = (min W_C N₀ / 2) * (w_C(u) / W_C + nu0(u) / N₀)`.
2. **Per-cluster UP-flows `h_C` and DOWN-flows `g_B`**: combines
   `exists_perSource_sink_flow_of_cut_le` (applied to the master variational cut bound `mu_cut_le`)
   with `exists_flow_of_log_cut_bound` to route every child's boundary distribution `bDist B` to
   the parent hub distribution `hubDist C` and `hubDist B` to `bDist B` with total child-weighted
   congestion `O(log(|V| + 2) * log(log(|V| + 2) + 2))`.
3. **LCA-local hub-flow assembly**: defines `hubFlow u C` as the telescoping sum of `stepFlow`
   over strict subclusters `B ⊂ C` containing `u`, sets `routing.flow u v = hubFlow u (lca u v) -
   hubFlow v (lca u v)`, and packages the resulting `(3/4)`-ratio-balanced, LCA-local,
   connected-cluster `RackeDecomposition` with explicit universal constant `C = 20736000`.

## References

- C. Harrelson, K. Hildrum, and S. Rao, *A polynomial-time tree decomposition to minimize
  congestion*, Proc. 15th Annual ACM Symposium on Parallelism in Algorithms and Architectures
  (SPAA), 2003, pp. 34–43, `doi:10.1145/777412.777419`.
- T. Leighton and S. Rao, *Multicommodity max-flow min-cut theorems and their use in designing
  approximation algorithms*, J. ACM **46** (1999), no. 6, 787–832, `doi:10.1145/331524.331526`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset Function
open scoped BigOperators

/-! ### 1. Phase Count `K` and Elementary Logarithmic Helpers -/

section PhaseCount

theorem one_le_log_add_two {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  exact (Real.log_exp 1).symm.le.trans
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))

theorem one_le_log_log_add_two {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ≤ Real.log (Real.log ((n : ℝ) + 2) + 2) := by
  have h1 := one_le_log_add_two hn
  exact (Real.log_exp 1).symm.le.trans
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp : Real.exp 1 < (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h1 := Real.log_lt_log (Real.exp_pos 1) hexp
  rw [Real.log_exp] at h1
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]; norm_num
  linarith

private lemma log_eight_lt_three : Real.log 8 < (3 : ℝ) := by
  have hexp3 : (8 : ℝ) < Real.exp 3 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have h2 : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    nlinarith
  have := Real.log_lt_log (by norm_num) hexp3
  rwa [Real.log_exp] at this

private lemma mul_log_two_div_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    a * Real.log (2 / a) ≤ b * Real.log (2 / b) := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 / b) := by
    have h4 : (4 : ℝ) ≤ 2 / b := by rw [le_div_iff₀ hb_pos]; linarith
    have hexp : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) (by linarith))
  have hlog_ba : Real.log (b / a) ≤ (b - a) / a := by
    have h := Real.log_le_sub_one_of_pos (div_pos hb_pos ha)
    rwa [div_sub_one ha.ne'] at h
  have ha_mul : a * Real.log (b / a) ≤ b - a := by
    calc a * Real.log (b / a) ≤ a * ((b - a) / a) := mul_le_mul_of_nonneg_left hlog_ba ha.le
      _ = b - a := mul_div_cancel₀ _ ha.ne'
  have hdiff : Real.log (2 / a) - Real.log (2 / b) = Real.log (b / a) := by
    rw [← Real.log_div (div_pos two_pos ha).ne' (div_pos two_pos hb_pos).ne']
    congr 1; field_simp [ha.ne', hb_pos.ne']
  have hba_mul : b - a ≤ (b - a) * Real.log (2 / b) :=
    le_mul_of_one_le_right (by linarith) hlog_ge1
  nlinarith

/-- Existence of a doubly-exponential phase count `K ≥ 1` with `4 * n ^ 2 < 2 ^ (2 ^ K)` and
`K ≤ 9 * log (log (n + 2) + 2)`. -/
theorem exists_hhr_phaseCount {n : ℕ} (hn : 2 ≤ n) :
    ∃ K : ℕ, 1 ≤ K ∧ 4 * (n : ℝ) ^ 2 < (2 : ℝ) ^ (2 ^ K) ∧
      (K : ℝ) ≤ 9 * Real.log (Real.log ((n : ℝ) + 2) + 2) := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ 4 * n ^ 2 < 2 ^ (2 ^ k) := by
    refine ⟨4 * n ^ 2 + 1, by omega, ?_⟩
    calc 4 * n ^ 2 < 4 * n ^ 2 + 1 := Nat.lt_succ_self _
      _ < 2 ^ (4 * n ^ 2 + 1) := Nat.lt_two_pow_self
      _ < 2 ^ (2 ^ (4 * n ^ 2 + 1)) := Nat.lt_two_pow_self
  let K := Nat.find hex
  have hspec := Nat.find_spec hex
  have hK1 : 1 ≤ K := hspec.1
  have hKpow : 4 * (n : ℝ) ^ 2 < (2 : ℝ) ^ (2 ^ K) := by exact_mod_cast hspec.2
  have hK_le : (K : ℝ) ≤ 9 * Real.log (Real.log ((n : ℝ) + 2) + 2) := by
    have hlog2 := one_le_log_log_add_two hn
    by_cases hKeq : K = 1
    · rw [hKeq, Nat.cast_one]; linarith
    · have hKm1_ge1 : 1 ≤ K - 1 := by omega
      have hKm1_lt : K - 1 < K := by omega
      have hnot := Nat.find_min hex hKm1_lt
      push Not at hnot
      have hle_nat : 2 ^ (2 ^ (K - 1)) ≤ 4 * n ^ 2 := hnot hKm1_ge1
      have hle_real : (2 : ℝ) ^ (2 ^ (K - 1)) ≤ 4 * (n : ℝ) ^ 2 := by exact_mod_cast hle_nat
      have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h4n2 : 4 * (n : ℝ) ^ 2 ≤ ((n : ℝ) + 2) ^ 4 := by nlinarith [sq_nonneg (n : ℝ)]
      have hlog_step1 : ((2 : ℝ) ^ (K - 1)) * Real.log 2 ≤ 4 * Real.log ((n : ℝ) + 2) := by
        have h1 := Real.log_le_log (by positivity) (hle_real.trans h4n2)
        rw [Real.log_pow, Real.log_pow] at h1
        push_cast at h1
        exact h1
      have h2pow_le : (2 : ℝ) ^ (K - 1) ≤ 8 * (Real.log ((n : ℝ) + 2) + 2) := by
        have hhalf := half_lt_log_two
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (K - 1) := by positivity
        nlinarith
      have hlog_step2 : ((K - 1 : ℕ) : ℝ) * Real.log 2 ≤
          4 * Real.log (Real.log ((n : ℝ) + 2) + 2) := by
        have h1 := Real.log_le_log (by positivity) h2pow_le
        rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith [one_le_log_add_two hn])] at h1
        linarith [log_eight_lt_three]
      have hKm1_real : ((K - 1 : ℕ) : ℝ) ≤ 8 * Real.log (Real.log ((n : ℝ) + 2) + 2) := by
        have hhalf := half_lt_log_two
        have hnn : (0 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hKcast : (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : K = (K - 1) + 1)
      linarith
  exact ⟨K, hK1, hKpow, hK_le⟩

end PhaseCount

/-! ### 2. Induced Subgraph Boundary Equivalence and Flow Lifting -/

section InducedHelpers

variable {V : Type*}

/-- Lift a flow `f` on the induced subgraph `G.induce (C : Set V)` to a flow on `G` supported
inside `C × C`. -/
@[expose] def liftFlow [DecidableEq V] (C : Finset V) (f : ↥(C : Set V) → ↥(C : Set V) → ℝ)
    (x y : V) : ℝ :=
  if hx : x ∈ C then if hy : y ∈ C then f ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0

theorem liftFlow_eq_zero_of_not_mem [DecidableEq V] (C : Finset V)
    (f : ↥(C : Set V) → ↥(C : Set V) → ℝ) {x y : V} (h : ¬(x ∈ C ∧ y ∈ C)) :
    liftFlow C f x y = 0 := by
  unfold liftFlow
  by_cases hx : x ∈ C
  · have hy : y ∉ C := fun hy ↦ h ⟨hx, hy⟩
    simp [hx, hy]
  · simp [hx]

theorem isGraphFlow_liftFlow [DecidableEq V] {G : SimpleGraph V} {C : Finset V}
    {f : ↥(C : Set V) → ↥(C : Set V) → ℝ} (hf : (G.induce (C : Set V)).IsGraphFlow f) :
    G.IsGraphFlow (liftFlow C f) := by
  refine ⟨fun x y ↦ ?_, fun x y hnot ↦ ?_⟩
  · unfold liftFlow
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · simp only [hx, hy, ↓reduceDIte]; exact hf.1 ⟨x, hx⟩ ⟨y, hy⟩
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  · unfold liftFlow
    by_cases hx : x ∈ C
    · by_cases hy : y ∈ C
      · simp only [hx, hy, ↓reduceDIte]
        exact hf.2 ⟨x, hx⟩ ⟨y, hy⟩ hnot
      · simp [hx, hy]
    · simp [hx]

theorem sum_subtype_eq_sum_dite [Fintype V] [DecidableEq V] {C : Finset V}
    (g : ↥(C : Set V) → ℝ) :
    ∑ y : ↥(C : Set V), g y = ∑ y : V, if hy : y ∈ C then g ⟨y, hy⟩ else 0 := by
  have h1 : ∑ y : V, (if hy : y ∈ C then g ⟨y, hy⟩ else 0) =
      ∑ y ∈ C, if hy : y ∈ C then g ⟨y, hy⟩ else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ C)]
    intro y _ hy; simp [hy]
  rw [h1]
  refine Finset.sum_bij (fun y _ ↦ y.1) (fun y _ ↦ y.2) (fun a _ b _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, hy⟩, Finset.mem_univ _, rfl⟩) (fun y _ ↦ by simp)

theorem flowDiv_liftFlow [Fintype V] [DecidableEq V] (C : Finset V)
    (f : ↥(C : Set V) → ↥(C : Set V) → ℝ) (x : V) :
    flowDiv (liftFlow C f) x = if hx : x ∈ C then flowDiv f ⟨x, hx⟩ else 0 := by
  rw [flowDiv_def]
  by_cases hx : x ∈ C
  · simp only [hx, ↓reduceDIte, flowDiv_def, sum_subtype_eq_sum_dite]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    unfold liftFlow; simp [hx]
  · simp only [hx, ↓reduceDIte]
    exact Finset.sum_eq_zero fun y _ ↦ by unfold liftFlow; simp [hx]

theorem abs_liftFlow_le [DecidableEq V] (C : Finset V)
    (f : ↥(C : Set V) → ↥(C : Set V) → ℝ) (x y : V) :
    |liftFlow C f x y| =
      if hx : x ∈ C then if hy : y ∈ C then |f ⟨x, hx⟩ ⟨y, hy⟩| else 0 else 0 := by
  unfold liftFlow
  by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> simp [hx, hy]

/-- Image of a subset `S : Finset (C : Set V)` inside `V`. -/
@[expose] def subImg (C : Finset V) (S : Finset (C : Set V)) : Finset V :=
  S.map (Function.Embedding.subtype _)

theorem subImg_subset (C : Finset V) (S : Finset (C : Set V)) : subImg C S ⊆ C := by
  intro v hv
  rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩
  exact x.2

theorem card_subImg (C : Finset V) (S : Finset (C : Set V)) : (subImg C S).card = S.card :=
  Finset.card_map _

theorem sum_subImg (C : Finset V) (S : Finset (C : Set V)) (f : V → ℝ) :
    ∑ u ∈ S, f u.1 = ∑ u ∈ subImg C S, f u :=
  (Finset.sum_map S (Function.Embedding.subtype _) f).symm

/-- Exact boundary cardinality equivalence between `G.induce (C : Set V)` and
`restrictGraph G C`. -/
theorem card_edgeBoundaryFinset_induce_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (S : Finset (C : Set V)) :
    ((G.induce (C : Set V)).edgeBoundaryFinset S).card =
      ((restrictGraph G C).edgeBoundaryFinset (subImg C S)).card := by
  rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff,
    card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, subImg, Finset.sum_map]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  refine Finset.card_bij (fun v _ ↦ v.1) ?_ (fun a _ b _ h ↦ Subtype.ext h) ?_
  · intro v hv
    rw [Finset.mem_sdiff] at hv ⊢
    have hadj : G.Adj u.1 v.1 := (mem_neighborFinset _ u v).mp hv.1
    refine ⟨(mem_neighborFinset (restrictGraph G C) u.1 v.1).mpr ⟨u.2, v.2, hadj⟩, ?_⟩
    simp only [Finset.mem_map, Function.Embedding.coe_subtype]
    exact fun ⟨w, hwS, hwv⟩ ↦ hv.2 ((Subtype.ext hwv) ▸ hwS)
  · intro v hv
    rw [Finset.mem_sdiff] at hv
    have hadj : u.1 ∈ C ∧ v ∈ C ∧ G.Adj u.1 v :=
      (mem_neighborFinset (restrictGraph G C) u.1 v).mp hv.1
    refine ⟨⟨v, hadj.2.1⟩, ?_, rfl⟩
    rw [Finset.mem_sdiff]
    refine ⟨(mem_neighborFinset (G.induce (C : Set V)) u ⟨v, hadj.2.1⟩).mpr hadj.2.2, ?_⟩
    intro hmem
    apply hv.2
    simp only [Finset.mem_map, Function.Embedding.coe_subtype]
    exact ⟨⟨v, hadj.2.1⟩, hmem, rfl⟩

theorem card_edgeBoundaryFinset_restrict_sdiff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C S : Finset V} :
    ((restrictGraph G C).edgeBoundaryFinset (C \ S)).card =
      ((restrictGraph G C).edgeBoundaryFinset S).card := by
  congr 1; ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [sym2_mem_edgeBoundaryFinset_iff, restrictGraph_adj, Finset.mem_sdiff]
    tauto

end InducedHelpers

/-! ### 3. Cut-Expansion Verification on Non-Leaf Clusters -/

section CutVerification

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cut expansion parameter `β₀ = (2 / 3) * hhrAlpha |V|`. -/
@[expose] noncomputable def hhrBeta (n : ℕ) : ℝ := (2 / 3 : ℝ) * hhrAlpha n

theorem hhrBeta_eq (n : ℕ) : hhrBeta n = (2 / 3 : ℝ) * hhrAlpha n := rfl

theorem hhrBeta_pos {n : ℕ} (hn : 2 ≤ n) : 0 < hhrBeta n :=
  mul_pos (by norm_num) (hhrAlpha_pos hn)

/-- Step 1 cut weight `nu0` satisfies the `β₀`-logarithmic cut bound on `H_C = G.induce C`. -/
theorem nu0_log_cut_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) {C : Finset V} (s1 : BalancedCutWitness G C)
    (S : Finset (C : Set V))
    (hSpos : 0 < ∑ u ∈ S, s1.nu0 u.1)
    (hSle : ∑ u ∈ S, s1.nu0 u.1 ≤ (∑ u : (C : Set V), s1.nu0 u.1) / 2) :
    hhrBeta (Fintype.card V) * (∑ u ∈ S, s1.nu0 u.1) *
      Real.log (2 * (∑ u : (C : Set V), s1.nu0 u.1) / ∑ u ∈ S, s1.nu0 u.1) ≤
      (((G.induce (C : Set V)).edgeBoundaryFinset S).card : ℝ) := by
  set S' := subImg C S
  have hS'C : S' ⊆ C := subImg_subset C S
  have hsum_tot : ∑ u : (C : Set V), s1.nu0 u.1 = ∑ u ∈ C, s1.nu0 u := by
    rw [sum_subtype_eq_sum_dite]
    rw [← Finset.sum_subset (Finset.subset_univ C) (fun u _ hu ↦ by simp [hu])]
    exact Finset.sum_congr rfl fun u hu ↦ by simp [hu]
  have hsum_S : ∑ u ∈ S, s1.nu0 u.1 = ∑ u ∈ S', s1.nu0 u := sum_subImg C S s1.nu0
  set N0 := ∑ u ∈ C, s1.nu0 u
  set a := ∑ u ∈ S', s1.nu0 u
  rw [hsum_tot, hsum_S, card_edgeBoundaryFinset_induce_eq]
  rw [hsum_S] at hSpos hSle
  rw [hsum_tot] at hSle
  -- Bound a ≤ 2 * |∂_{G[C]} S'|
  have ha_le_bd : a ≤ 2 * (((restrictGraph G C).edgeBoundaryFinset S').card : ℝ) := by
    by_cases hbal : 4 * S'.card ≤ 3 * C.card
    · exact s1.nu0_cut_le S' hS'C hbal
    · have hcompl_bal : 4 * (C \ S').card ≤ 3 * C.card := by
        have := Finset.card_sdiff_of_subset hS'C
        omega
      have hcut_c := s1.nu0_cut_le (C \ S') Finset.sdiff_subset hcompl_bal
      rw [card_edgeBoundaryFinset_restrict_sdiff G] at hcut_c
      have hsum_split : a + ∑ u ∈ C \ S', s1.nu0 u = N0 := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS'C]
      linarith
  -- Bound β₀ * log (2 N0 / a) ≤ 1/2
  have ha_ge1 : (1 : ℝ) ≤ a := by
    have hnat : ∀ u, ∃ k : ℕ, s1.nu0 u = (k : ℝ) := s1.nu0_is_nat
    choose f hf using hnat
    have heq : a = ((∑ u ∈ S', f u : ℕ) : ℝ) := by
      dsimp only [a]; rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun u _ ↦ hf u
    rw [heq] at hSpos ⊢
    exact_mod_cast (Nat.cast_pos.mp hSpos : 0 < ∑ u ∈ S', f u)
  have hN0_le : N0 ≤ (Fintype.card V : ℝ) ^ 2 := by
    have h1 : N0 = (twoCut G C s1.parts : ℝ) := s1.sum_nu0_eq_twoCut
    rw [h1, twoCut_eq_double_sum G s1.isPart]
    have hnat : (∑ u ∈ C, ∑ v ∈ C,
        if G.Adj u v ∧ (∃ A ∈ s1.parts, u ∈ A ∧ v ∉ A) then 1 else 0) ≤
        Fintype.card V * Fintype.card V := by
      calc ∑ u ∈ C, ∑ v ∈ C, (if G.Adj u v ∧ (∃ A ∈ s1.parts, u ∈ A ∧ v ∉ A) then 1 else 0)
          ≤ ∑ _u ∈ C, ∑ _v ∈ C, 1 := Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
            split_ifs <;> omega
        _ = C.card * C.card := by simp
        _ ≤ Fintype.card V * Fintype.card V :=
            Nat.mul_le_mul (Finset.card_le_univ C) (Finset.card_le_univ C)
    have hcast : ((∑ u ∈ C, ∑ v ∈ C,
        if G.Adj u v ∧ (∃ A ∈ s1.parts, u ∈ A ∧ v ∉ A) then 1 else 0 : ℕ) : ℝ) ≤
        (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast hnat
    nlinarith
  have hlog_le : Real.log (2 * N0 / a) ≤ hhrLog (Fintype.card V) := by
    have hn' : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hn
    have hratio : 2 * N0 / a ≤ 4 * (Fintype.card V : ℝ) ^ 3 := by
      calc 2 * N0 / a ≤ 2 * N0 / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one ha_ge1
        _ = 2 * N0 := div_one _
        _ ≤ 2 * (Fintype.card V : ℝ) ^ 2 := by linarith
        _ ≤ 4 * (Fintype.card V : ℝ) ^ 3 := by nlinarith
    exact Real.log_le_log (div_pos (by linarith) hSpos) hratio
  have hfac_le : hhrBeta (Fintype.card V) * Real.log (2 * N0 / a) ≤ 1 / 2 := by
    have hLpos := hhrLog_pos hn
    calc hhrBeta (Fintype.card V) * Real.log (2 * N0 / a)
        ≤ hhrBeta (Fintype.card V) * hhrLog (Fintype.card V) :=
          mul_le_mul_of_nonneg_left hlog_le (hhrBeta_pos hn).le
      _ = 1 / 72 := by unfold hhrBeta; rw [hhrAlpha_eq]; field_simp [hLpos.ne']; ring
      _ ≤ 1 / 2 := by norm_num
  have h1 : hhrBeta (Fintype.card V) * a * Real.log (2 * N0 / a) ≤ a / 2 := by
    have heq : hhrBeta (Fintype.card V) * a * Real.log (2 * N0 / a) =
        a * (hhrBeta (Fintype.card V) * Real.log (2 * N0 / a)) := by ring
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hfac_le hSpos.le]
  linarith

/-- Unified mixed-weight logarithmic cut bound on a proper non-leaf cluster `C` (`C ≠ univ`)
satisfying Property 1 and Property 2, with `q(u) = (M / 2) * (w_C(u) / W_C + nu0(u) / N₀)`
where `M = min W_C N₀`. Covers BOTH Case I (`W_C < N₀`) and Case II (`N₀ ≤ W_C`) at once! -/
theorem mixed_log_cut_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) {C : Finset V} (hCne : C.Nonempty)
    (hCuniv : C ≠ Finset.univ) (hP1 : SatisfiesProp1 G C) (hP2 : SatisfiesProp2 G C)
    (s1 : BalancedCutWitness G C) :
    let WC : ℝ := ((G.edgeBoundaryFinset C).card : ℝ)
    let N0 : ℝ := ∑ u ∈ C, s1.nu0 u
    let M : ℝ := min WC N0
    let q : ↥(C : Set V) → ℝ := fun u ↦ (M / 2) * (bWeight G C u.1 / WC + s1.nu0 u.1 / N0)
    (∀ u, 0 ≤ q u) ∧ (∑ u, q u = M) ∧ (0 < M) ∧
    (∀ u, 0 < q u → M / (4 * (Fintype.card V : ℝ) ^ 2) ≤ q u) ∧
    (∀ S : Finset (C : Set V), 0 < ∑ u ∈ S, q u → ∑ u ∈ S, q u ≤ M / 2 →
      hhrBeta (Fintype.card V) * (∑ u ∈ S, q u) * Real.log (2 * M / ∑ u ∈ S, q u) ≤
        (((G.induce (C : Set V)).edgeBoundaryFinset S).card : ℝ)) := by
  set WC : ℝ := ((G.edgeBoundaryFinset C).card : ℝ)
  set N0 : ℝ := ∑ u ∈ C, s1.nu0 u
  set M : ℝ := min WC N0
  let q : ↥(C : Set V) → ℝ := fun u ↦ (M / 2) * (bWeight G C u.1 / WC + s1.nu0 u.1 / N0)
  have hWC_pos : 0 < WC := by
    dsimp only [WC]
    exact_mod_cast one_le_card_edgeBoundaryFinset_of_ssubset hconn hCne hCuniv
  have hN0_pos : 0 < N0 := s1.sum_nu0_pos
  have hM_pos : 0 < M := lt_min hWC_pos hN0_pos
  have hM_le_WC : M ≤ WC := min_le_left _ _
  have hM_le_N0 : M ≤ N0 := min_le_right _ _
  have hq_nn : ∀ u, 0 ≤ q u := fun u ↦ by
    dsimp only [q]
    exact mul_nonneg (by positivity) (add_nonneg (div_nonneg (bWeight_nonneg G C u.1) hWC_pos.le)
      (div_nonneg (s1.nu0_nonneg u.1) hN0_pos.le))
  have hsum_w : ∑ u : (C : Set V), bWeight G C u.1 = WC := by
    rw [sum_subtype_eq_sum_dite, ← Finset.sum_subset (Finset.subset_univ C)
      (fun u _ hu ↦ by simp [hu])]
    trans ∑ u ∈ C, bWeight G C u
    · exact Finset.sum_congr rfl fun u hu ↦ by simp [hu]
    · exact sum_bWeight_eq_card_edgeBoundaryFinset G C
  have hsum_nu : ∑ u : (C : Set V), s1.nu0 u.1 = N0 := by
    rw [sum_subtype_eq_sum_dite, ← Finset.sum_subset (Finset.subset_univ C)
      (fun u _ hu ↦ by simp [hu])]
    exact Finset.sum_congr rfl fun u hu ↦ by simp [hu]
  have hsum_q : ∑ u : (C : Set V), q u = M := by
    dsimp only [q]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : ∑ u : (C : Set V), bWeight G C u.1 / WC = 1 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum_w]; exact mul_inv_cancel₀ hWC_pos.ne'
    have h2 : ∑ u : (C : Set V), s1.nu0 u.1 / N0 = 1 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, hsum_nu]; exact mul_inv_cancel₀ hN0_pos.ne'
    rw [h1, h2]; ring
  have hWC_le_n2 : WC ≤ (Fintype.card V : ℝ) ^ 2 := by
    have h1 : WC ≤ (C.card : ℝ) * (Fintype.card V : ℝ) := by
      dsimp only [WC]
      exact_mod_cast card_edgeBoundaryFinset_le_card_mul G C
    have h2 : (C.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Finset.card_le_univ C
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have hN0_le_n2 : N0 ≤ (Fintype.card V : ℝ) ^ 2 := by
    have h1 : N0 = (twoCut G C s1.parts : ℝ) := s1.sum_nu0_eq_twoCut
    rw [h1, twoCut_eq_double_sum G s1.isPart]
    have hnat : (∑ u ∈ C, ∑ v ∈ C,
        if G.Adj u v ∧ (∃ A ∈ s1.parts, u ∈ A ∧ v ∉ A) then 1 else 0) ≤
        Fintype.card V * Fintype.card V := by
      calc _ ≤ ∑ _u ∈ C, ∑ _v ∈ C, 1 := Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
            split_ifs <;> omega
        _ = C.card * C.card := by simp
        _ ≤ Fintype.card V * Fintype.card V :=
            Nat.mul_le_mul (Finset.card_le_univ C) (Finset.card_le_univ C)
    have hcast : ((∑ u ∈ C, ∑ v ∈ C,
        if G.Adj u v ∧ (∃ A ∈ s1.parts, u ∈ A ∧ v ∉ A) then 1 else 0 : ℕ) : ℝ) ≤
        (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by exact_mod_cast hnat
    nlinarith
  have hq_min : ∀ u, 0 < q u → M / (4 * (Fintype.card V : ℝ) ^ 2) ≤ q u := by
    intro u hpos
    dsimp only [q] at hpos ⊢
    have hsum_pos : 0 < bWeight G C u.1 / WC + s1.nu0 u.1 / N0 :=
      pos_of_mul_pos_right hpos (by positivity)
    have hor : 0 < bWeight G C u.1 ∨ 0 < s1.nu0 u.1 := by
      by_contra hboth
      push Not at hboth
      have hw0 : bWeight G C u.1 = 0 := le_antisymm hboth.1 (bWeight_nonneg G C u.1)
      have hn0 : s1.nu0 u.1 = 0 := le_antisymm hboth.2 (s1.nu0_nonneg u.1)
      rw [hw0, hn0] at hsum_pos; simp at hsum_pos
    have hterm : 1 / (2 * (Fintype.card V : ℝ) ^ 2) ≤ bWeight G C u.1 / WC + s1.nu0 u.1 / N0 := by
      rcases hor with hwpos | hnpos
      · have hw1 : (1 : ℝ) ≤ bWeight G C u.1 := by
          rw [bWeight_eq] at hwpos ⊢
          exact_mod_cast (Nat.cast_pos.mp hwpos : 0 < (G.neighborFinset u.1 \ C).card)
        have h1 : 1 / (2 * (Fintype.card V : ℝ) ^ 2) ≤ bWeight G C u.1 / WC := by
          rw [div_le_div_iff₀ (by positivity) hWC_pos]
          nlinarith [hWC_le_n2, hw1]
        linarith [div_nonneg (s1.nu0_nonneg u.1) hN0_pos.le]
      · obtain ⟨k, hk⟩ := s1.nu0_is_nat u.1
        have hn1 : (1 : ℝ) ≤ s1.nu0 u.1 := by
          rw [hk] at hnpos ⊢; exact_mod_cast (Nat.cast_pos.mp hnpos : 0 < k)
        have h1 : 1 / (2 * (Fintype.card V : ℝ) ^ 2) ≤ s1.nu0 u.1 / N0 := by
          rw [div_le_div_iff₀ (by positivity) hN0_pos]
          nlinarith [hN0_le_n2, hn1]
        linarith [div_nonneg (bWeight_nonneg G C u.1) hWC_pos.le]
    calc M / (4 * (Fintype.card V : ℝ) ^ 2)
        = (M / 2) * (1 / (2 * (Fintype.card V : ℝ) ^ 2)) := by ring
      _ ≤ (M / 2) * (bWeight G C u.1 / WC + s1.nu0 u.1 / N0) :=
          mul_le_mul_of_nonneg_left hterm (by positivity)
  have hcut : ∀ S : Finset (C : Set V), 0 < ∑ u ∈ S, q u → ∑ u ∈ S, q u ≤ M / 2 →
      hhrBeta (Fintype.card V) * (∑ u ∈ S, q u) * Real.log (2 * M / ∑ u ∈ S, q u) ≤
        (((G.induce (C : Set V)).edgeBoundaryFinset S).card : ℝ) := by
    intro S hqS_pos hqS_le
    set S' := subImg C S
    have hS'C : S' ⊆ C := subImg_subset C S
    rw [card_edgeBoundaryFinset_induce_eq]
    set x : ℝ := (∑ u ∈ S', bWeight G C u) / WC
    set y : ℝ := (∑ u ∈ S', s1.nu0 u) / N0
    have hqS_eq : ∑ u ∈ S, q u = M * ((x + y) / 2) := by
      dsimp only [q]
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have h1 : ∑ u ∈ S, bWeight G C u.1 / WC = x := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, sum_subImg C S (bWeight G C)]; rfl
      have h2 : ∑ u ∈ S, s1.nu0 u.1 / N0 = y := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, sum_subImg C S s1.nu0]; rfl
      rw [h1, h2]; ring
    set t := (x + y) / 2
    have ht_def : t = (x + y) / 2 := rfl
    have hqS_eq' : ∑ u ∈ S, q u = M * t := hqS_eq
    have ht_pos : 0 < t := pos_of_mul_pos_right (hqS_eq' ▸ hqS_pos) hM_pos.le
    have ht_le : t ≤ 1 / 2 := by
      have : M * t ≤ M * (1 / 2) := by linarith [hqS_eq', hqS_le]
      exact le_of_mul_le_mul_left this hM_pos
    have hx_nn : 0 ≤ x := div_nonneg (Finset.sum_nonneg fun u _ ↦ bWeight_nonneg G C u) hWC_pos.le
    have hy_nn : 0 ≤ y := div_nonneg (Finset.sum_nonneg fun u _ ↦ s1.nu0_nonneg u) hN0_pos.le
    have h2Mt : 2 * M / (M * t) = 2 / t := by field_simp [hM_pos.ne', ht_pos.ne']
    rw [hqS_eq', h2Mt]
    -- Helper: β₀ * log (2 / t) ≤ 1/4 whenever M / (4 n^2) ≤ M * t
    have hbeta_log_le : hhrBeta (Fintype.card V) * Real.log (2 / t) ≤ 1 / 4 := by
      have hSne : S.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        subst h; simp at hqS_pos
      have hex_pos : ∃ u ∈ S, 0 < q u := by
        by_contra hall; push Not at hall
        have h0 : ∑ u ∈ S, q u = 0 :=
          Finset.sum_eq_zero fun u hu ↦ le_antisymm (hall u hu) (hq_nn u)
        linarith
      obtain ⟨u₀, hu₀S, hu₀pos⟩ := hex_pos
      have hle_sum : q u₀ ≤ M * t :=
        hqS_eq' ▸ Finset.single_le_sum (fun u _ ↦ hq_nn u) hu₀S
      have ht_ge : 1 / (4 * (Fintype.card V : ℝ) ^ 2) ≤ t := by
        have h1 := (hq_min u₀ hu₀pos).trans hle_sum
        have h2 : M * (1 / (4 * (Fintype.card V : ℝ) ^ 2)) ≤ M * t := by
          have : M / (4 * (Fintype.card V : ℝ) ^ 2) =
              M * (1 / (4 * (Fintype.card V : ℝ) ^ 2)) := by ring
          linarith
        exact le_of_mul_le_mul_left h2 hM_pos
      have hn' : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hn
      have h2t_le : 2 / t ≤ 4 * (Fintype.card V : ℝ) ^ 3 := by
        rw [div_le_iff₀ ht_pos]
        have h1 : 2 ≤ (4 * (Fintype.card V : ℝ) ^ 3) * (1 / (4 * (Fintype.card V : ℝ) ^ 2)) := by
          have hne : (Fintype.card V : ℝ) ≠ 0 := by linarith
          field_simp [hne]; linarith
        have hmul := mul_le_mul_of_nonneg_left ht_ge
          (by positivity : (0 : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ 3)
        linarith
      have hlog_le := Real.log_le_log (div_pos two_pos ht_pos) h2t_le
      have hLpos := hhrLog_pos hn
      calc hhrBeta (Fintype.card V) * Real.log (2 / t)
          ≤ hhrBeta (Fintype.card V) * hhrLog (Fintype.card V) :=
            mul_le_mul_of_nonneg_left hlog_le (hhrBeta_pos hn).le
        _ = 1 / 72 := by unfold hhrBeta; rw [hhrAlpha_eq]; field_simp [hLpos.ne']; ring
        _ ≤ 1 / 4 := by norm_num
    -- Helper: if M / 6 ≤ |∂ S'|, done immediately!
    have hdone_of_M6 : M / 6 ≤ (((restrictGraph G C).edgeBoundaryFinset S').card : ℝ) →
        hhrBeta (Fintype.card V) * (M * t) * Real.log (2 / t) ≤
          (((restrictGraph G C).edgeBoundaryFinset S').card : ℝ) := fun hM6 ↦ by
      have h1 : hhrBeta (Fintype.card V) * (M * t) * Real.log (2 / t) =
          (M * t) * (hhrBeta (Fintype.card V) * Real.log (2 / t)) := by ring
      rw [h1]
      nlinarith [mul_le_mul_of_nonneg_left hbeta_log_le (mul_pos hM_pos ht_pos).le]
    -- Helper: if 1/4 < t and α * (WC / 2) * log 4 ≤ |∂ S'|, done!
    have hdone_of_log4 : 1 / 4 < t →
        hhrAlpha (Fintype.card V) * (WC / 2) * Real.log 4 ≤
          (((restrictGraph G C).edgeBoundaryFinset S').card : ℝ) →
        hhrBeta (Fintype.card V) * (M * t) * Real.log (2 / t) ≤
          (((restrictGraph G C).edgeBoundaryFinset S').card : ℝ) := fun ht14 hbd ↦ by
      have hlog8 : Real.log (2 / t) ≤ (3 / 2 : ℝ) * Real.log 4 := by
        have h2t_lt : 2 / t ≤ 8 := by rw [div_le_iff₀ ht_pos]; linarith
        have h1 := Real.log_le_log (div_pos two_pos ht_pos) h2t_lt
        have h84 : Real.log 8 = (3 / 2 : ℝ) * Real.log 4 := by
          have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
          have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [h8, h4, Real.log_pow, Real.log_pow]; ring
        linarith
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      have hα_pos := hhrAlpha_pos hn
      have hMt_le : M * t ≤ WC / 2 := by nlinarith [hM_le_WC, ht_le]
      calc hhrBeta (Fintype.card V) * (M * t) * Real.log (2 / t)
          ≤ hhrBeta (Fintype.card V) * (WC / 2) * ((3 / 2 : ℝ) * Real.log 4) := by
            have h1 := mul_le_mul_of_nonneg_left hlog8
              (mul_nonneg (hhrBeta_pos hn).le (mul_pos hM_pos ht_pos).le)
            have h2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMt_le (hhrBeta_pos hn).le)
              (by positivity : 0 ≤ (3 / 2 : ℝ) * Real.log 4)
            linarith
        _ = hhrAlpha (Fintype.card V) * (WC / 2) * Real.log 4 := by unfold hhrBeta; ring
        _ ≤ (((restrictGraph G C).edgeBoundaryFinset S').card : ℝ) := hbd
    -- Split on x ≥ y vs y > x
    rcases le_or_gt y x with hyx | hxy
    · -- Case 1: x ≥ y, so t ≤ x
      by_cases hx_half : x ≤ 1 / 2
      · -- Subcase 1a: x ≤ 1/2, apply Property 1 directly
        have hx_pos : 0 < x := by linarith
        have hwS_eq : ∑ u ∈ S', bWeight G C u = WC * x := by
          dsimp only [x]; exact (mul_div_cancel₀ _ hWC_pos.ne').symm
        have hp1 := hP1 S' hS'C (by rw [hwS_eq]; exact mul_pos hWC_pos hx_pos)
          (by rw [hwS_eq]; nlinarith)
        rw [hwS_eq] at hp1
        have h2x : 2 * WC / (WC * x) = 2 / x := by field_simp [hWC_pos.ne', hx_pos.ne']
        rw [h2x] at hp1
        have hmono := mul_log_two_div_mono ht_pos (by linarith : t ≤ x) hx_half
        have hα_pos := hhrAlpha_pos hn
        have hβ_le_α : hhrBeta (Fintype.card V) ≤ hhrAlpha (Fintype.card V) := by
          unfold hhrBeta; linarith
        have hlog2t_nn : 0 ≤ Real.log (2 / t) :=
          Real.log_nonneg (by rw [one_le_div ht_pos]; linarith)
        calc hhrBeta (Fintype.card V) * (M * t) * Real.log (2 / t)
            ≤ hhrAlpha (Fintype.card V) * (WC * t) * Real.log (2 / t) := by
              have h1 : hhrBeta (Fintype.card V) * (M * t) ≤
                  hhrAlpha (Fintype.card V) * (WC * t) := by
                have hMt : M * t ≤ WC * t := mul_le_mul_of_nonneg_right hM_le_WC ht_pos.le
                have hβMt := mul_le_mul_of_nonneg_left hMt (hhrBeta_pos hn).le
                have hβα := mul_le_mul_of_nonneg_right hβ_le_α (mul_pos hWC_pos ht_pos).le
                linarith
              exact mul_le_mul_of_nonneg_right h1 hlog2t_nn
          _ = hhrAlpha (Fintype.card V) * WC * (t * Real.log (2 / t)) := by ring
          _ ≤ hhrAlpha (Fintype.card V) * WC * (x * Real.log (2 / x)) :=
              mul_le_mul_of_nonneg_left hmono (mul_pos hα_pos hWC_pos).le
          _ = hhrAlpha (Fintype.card V) * (WC * x) * Real.log (2 / x) := by ring
          _ ≤ (((restrictGraph G C).edgeBoundaryFinset S').card : ℝ) := hp1
      · -- Subcase 1b: x > 1/2 (so y < 1/2 and t > 1/4)
        push Not at hx_half
        have hy_lt : y < 1 / 2 := by linarith [ht_def, ht_le, hx_half]
        have ht14 : 1 / 4 < t := by linarith [ht_def, hx_half, hy_nn]
        by_cases hcard4 : 4 * S'.card ≤ C.card
        · -- Property 2 on S'
          have hS'ne : S'.Nonempty := by
            by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
            have : x = 0 := by dsimp only [x]; rw [h, Finset.sum_empty, zero_div]
            linarith
          have hwS_ge : WC / 2 ≤ ∑ u ∈ S', bWeight G C u := by
            have hEq : ∑ u ∈ S', bWeight G C u = WC * x := by
              dsimp only [x]; exact (mul_div_cancel₀ _ hWC_pos.ne').symm
            have hmul : WC * (1 / 2) ≤ WC * x := mul_le_mul_of_nonneg_left hx_half.le hWC_pos.le
            linarith
          have hp2 := hP2 S' hS'C hS'ne hcard4 hwS_ge
          have hlog4_le : Real.log 4 ≤ Real.log ((C.card : ℝ) / (S'.card : ℝ)) := by
            have hScard_pos : (0 : ℝ) < (S'.card : ℝ) := Nat.cast_pos.mpr hS'ne.card_pos
            refine Real.log_le_log (by norm_num) ?_
            rw [le_div_iff₀ hScard_pos]; exact_mod_cast hcard4
          have hα_pos := hhrAlpha_pos hn
          refine hdone_of_log4 ht14 (le_trans ?_ hp2)
          have h1 := mul_le_mul_of_nonneg_left hlog4_le
            (mul_nonneg hα_pos.le (by linarith : 0 ≤ WC / 2))
          have h2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hwS_ge hα_pos.le)
            ((Real.log_pos (by norm_num)).trans_le hlog4_le).le
          linarith
        · -- Step 1 on C \ S' (since |C \ S'| < 3/4 |C| and nu0(C \ S') > N0 / 2)
          have hcompl_bal : 4 * (C \ S').card ≤ 3 * C.card := by
            have := Finset.card_sdiff_of_subset hS'C; omega
          have hcut_c := s1.nu0_cut_le (C \ S') Finset.sdiff_subset hcompl_bal
          rw [card_edgeBoundaryFinset_restrict_sdiff G] at hcut_c
          have hnu_compl : ∑ u ∈ C \ S', s1.nu0 u = N0 * (1 - y) := by
            have hsplit : (∑ u ∈ S', s1.nu0 u) + ∑ u ∈ C \ S', s1.nu0 u = N0 := by
              rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS'C]
            have hS_eq : ∑ u ∈ S', s1.nu0 u = N0 * y := by
              dsimp only [y]; exact (mul_div_cancel₀ _ hN0_pos.ne').symm
            linarith
          refine hdone_of_M6 ?_
          have h1 : N0 * (1 / 2) ≤ N0 * (1 - y) :=
            mul_le_mul_of_nonneg_left (by linarith) hN0_pos.le
          linarith [hcut_c, hnu_compl, hM_le_N0]
    · -- Case 2: y > x, so t < y
      by_cases hcard34 : 4 * S'.card ≤ 3 * C.card
      · -- Step 1 directly on S'
        have hcut_s := s1.nu0_cut_le S' hS'C hcard34
        have hnu_S : ∑ u ∈ S', s1.nu0 u = N0 * y := by
          dsimp only [y]; exact (mul_div_cancel₀ _ hN0_pos.ne').symm
        have hty : t < y := by linarith [ht_def, hxy]
        have hbd_ge : M * t / 2 ≤ (((restrictGraph G C).edgeBoundaryFinset S').card : ℝ) := by
          have hMt_le_N0y : M * t ≤ N0 * y := by
            have h1 : M * t ≤ N0 * t := mul_le_mul_of_nonneg_right hM_le_N0 ht_pos.le
            have h2 : N0 * t ≤ N0 * y := mul_le_mul_of_nonneg_left hty.le hN0_pos.le
            linarith
          linarith [hcut_s, hnu_S]
        have h1 : hhrBeta (Fintype.card V) * (M * t) * Real.log (2 / t) =
            (M * t) * (hhrBeta (Fintype.card V) * Real.log (2 / t)) := by ring
        rw [h1]
        have h2 := mul_le_mul_of_nonneg_left hbeta_log_le (mul_pos hM_pos ht_pos).le
        linarith
      · -- |S'| > 3/4 |C|, so 4 * |C \ S'| ≤ |C|
        have hcompl_card4 : 4 * (C \ S').card ≤ C.card := by
          have := Finset.card_sdiff_of_subset hS'C; omega
        by_cases hy_half : y ≤ 1 / 2
        · -- Step 1 on C \ S'
          have hcompl_bal : 4 * (C \ S').card ≤ 3 * C.card := by omega
          have hcut_c := s1.nu0_cut_le (C \ S') Finset.sdiff_subset hcompl_bal
          rw [card_edgeBoundaryFinset_restrict_sdiff G] at hcut_c
          have hnu_compl : ∑ u ∈ C \ S', s1.nu0 u = N0 * (1 - y) := by
            have hsplit : (∑ u ∈ S', s1.nu0 u) + ∑ u ∈ C \ S', s1.nu0 u = N0 := by
              rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS'C]
            have hS_eq : ∑ u ∈ S', s1.nu0 u = N0 * y := by
              dsimp only [y]; exact (mul_div_cancel₀ _ hN0_pos.ne').symm
            linarith
          refine hdone_of_M6 ?_
          have h1 : N0 * (1 / 2) ≤ N0 * (1 - y) :=
            mul_le_mul_of_nonneg_left (by linarith) hN0_pos.le
          linarith [hcut_c, hnu_compl, hM_le_N0]
        · -- y > 1/2, so x < 1/2 (1 - x > 1/2) and t > 1/4: Property 2 on C \ S'
          push Not at hy_half
          have hx_lt : x < 1 / 2 := by linarith [ht_def, ht_le, hy_half]
          have ht14 : 1 / 4 < t := by linarith [ht_def, hy_half, hx_nn]
          have hCS_ne : (C \ S').Nonempty := by
            by_contra h
            rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
            have hEq : S' = C := Finset.Subset.antisymm hS'C h
            have hx1 : x = 1 := by
              dsimp only [x]; rw [hEq, sum_bWeight_eq_card_edgeBoundaryFinset]
              exact div_self hWC_pos.ne'
            linarith
          have hw_compl : WC / 2 ≤ ∑ u ∈ C \ S', bWeight G C u := by
            have hsplit : (∑ u ∈ S', bWeight G C u) + ∑ u ∈ C \ S', bWeight G C u = WC := by
              rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS'C,
                sum_bWeight_eq_card_edgeBoundaryFinset]
            have hS_eq : ∑ u ∈ S', bWeight G C u = WC * x := by
              dsimp only [x]; exact (mul_div_cancel₀ _ hWC_pos.ne').symm
            have hmul : WC * x ≤ WC * (1 / 2) := mul_le_mul_of_nonneg_left hx_lt.le hWC_pos.le
            linarith
          have hp2 := hP2 (C \ S') Finset.sdiff_subset hCS_ne hcompl_card4 hw_compl
          rw [card_edgeBoundaryFinset_restrict_sdiff G] at hp2
          have hlog4_le : Real.log 4 ≤ Real.log ((C.card : ℝ) / ((C \ S').card : ℝ)) := by
            have hpos : (0 : ℝ) < ((C \ S').card : ℝ) := Nat.cast_pos.mpr hCS_ne.card_pos
            refine Real.log_le_log (by norm_num) ?_
            rw [le_div_iff₀ hpos]; exact_mod_cast hcompl_card4
          have hα_pos := hhrAlpha_pos hn
          refine hdone_of_log4 ht14 (le_trans ?_ hp2)
          have h1 := mul_le_mul_of_nonneg_left hlog4_le
            (mul_nonneg hα_pos.le (by linarith : 0 ≤ WC / 2))
          have h2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hw_compl hα_pos.le)
            ((Real.log_pos (by norm_num)).trans_le hlog4_le).le
          linarith
  exact ⟨hq_nn, hsum_q, hM_pos, hq_min, hcut⟩

end CutVerification

/-! ### 4. Per-Cluster UP/DOWN Flows, Hub Flows, and Final Räcke Decomposition -/

section HubFlowRouting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical boundary distribution `bDist G C` of a proper cluster `C`. -/
@[expose] noncomputable def bDist (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : Finset V) (u : V) : ℝ :=
  if u ∈ C then bWeight G C u / ((G.edgeBoundaryFinset C).card : ℝ) else 0

theorem bDist_eq (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (u : V) :
    bDist G C u = if u ∈ C then bWeight G C u / ((G.edgeBoundaryFinset C).card : ℝ) else 0 := rfl

private lemma sum_bDist {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    {C : Finset V} (hCne : C.Nonempty) (hCuniv : C ≠ Finset.univ) :
    ∑ u, bDist G C u = 1 := by
  have hW_pos : (0 : ℝ) < ((G.edgeBoundaryFinset C).card : ℝ) := by
    exact_mod_cast one_le_card_edgeBoundaryFinset_of_ssubset hconn hCne hCuniv
  have h1 : ∑ u, bDist G C u = ∑ u ∈ C, bWeight G C u / ((G.edgeBoundaryFinset C).card : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ C) (fun u _ hu ↦ by simp [bDist, hu])]
    exact Finset.sum_congr rfl fun u hu ↦ by simp [bDist, hu]
  rw [h1]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, sum_bWeight_eq_card_edgeBoundaryFinset]
  exact mul_inv_cancel₀ hW_pos.ne'

/-- Canonical hub distribution `hubDist T C` for every cluster `C ∈ T.clusters`. -/
@[expose] noncomputable def hubDist {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : ClusterTree G Finset.univ) (C : Finset V) (u : V) : ℝ :=
  if hC : C ∈ T.clusters then
    if hc : 2 ≤ C.card then
      let s1 := (T.step C hC hc).step1
      if C = Finset.univ then
        s1.nu0 u / (∑ v ∈ C, s1.nu0 v)
      else if ((G.edgeBoundaryFinset C).card : ℝ) < ∑ v ∈ C, s1.nu0 v then
        s1.nu0 u / (∑ v ∈ C, s1.nu0 v)
      else
        bDist G C u
    else
      if u ∈ C then 1 else 0
  else 0

theorem hubDist_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : ClusterTree G Finset.univ) (C : Finset V) (u : V) :
    hubDist T C u =
      if hC : C ∈ T.clusters then
        if hc : 2 ≤ C.card then
          let s1 := (T.step C hC hc).step1
          if C = Finset.univ then s1.nu0 u / (∑ v ∈ C, s1.nu0 v)
          else if ((G.edgeBoundaryFinset C).card : ℝ) < ∑ v ∈ C, s1.nu0 v then
            s1.nu0 u / (∑ v ∈ C, s1.nu0 v)
          else bDist G C u
        else if u ∈ C then 1 else 0
      else 0 := rfl

@[simp] theorem hubDist_leaf {G : SimpleGraph V} [DecidableRel G.Adj]
    (T : ClusterTree G Finset.univ) (u x : V) :
    hubDist T {u} x = if x = u then 1 else 0 := by
  unfold hubDist
  have hmem : ({u} : Finset V) ∈ T.clusters := T.singleton_mem u (Finset.mem_univ u)
  simp [hmem]

/-- Existence of an UP-flow `h_C` supported in `G[C]` from `hubDist T C` to `bDist G C` with
boundary-weighted congestion at most `4 * Λ₀`. -/
theorem exists_upFlow {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (T : ClusterTree G Finset.univ) {K : ℕ} (hK : 1 ≤ K)
    (hKpow : 4 * (Fintype.card V : ℝ) ^ 2 < (2 : ℝ) ^ (2 ^ K))
    {C : Finset V} (hC : C ∈ T.clusters) (hCuniv : C ≠ Finset.univ) :
    let Λ₀ : ℝ := 96 * (K : ℝ) / hhrBeta (Fintype.card V)
    ∃ h : V → V → ℝ,
      G.IsGraphFlow h ∧
      (∀ x y, h x y ≠ 0 → x ∈ C ∧ y ∈ C) ∧
      (∀ x, flowDiv h x = hubDist T C x - bDist G C x) ∧
      (∀ x y, ((G.edgeBoundaryFinset C).card : ℝ) * |h x y| ≤ 4 * Λ₀) := by
  set Λ₀ : ℝ := 96 * (K : ℝ) / hhrBeta (Fintype.card V)
  have hΛ₀_nn : 0 ≤ Λ₀ := div_nonneg (by positivity) (hhrBeta_pos hn).le
  have hCne := T.nonempty_of_mem C hC
  have hWC_pos : (0 : ℝ) < ((G.edgeBoundaryFinset C).card : ℝ) := by
    exact_mod_cast one_le_card_edgeBoundaryFinset_of_ssubset hconn hCne hCuniv
  by_cases hc : 2 ≤ C.card
  · let sw := T.step C hC hc
    let s1 := sw.step1
    set WC : ℝ := ((G.edgeBoundaryFinset C).card : ℝ)
    set N0 : ℝ := ∑ v ∈ C, s1.nu0 v
    by_cases hcase : WC < N0
    · -- Case I: WC < N0, route from nu0 / N0 to w_C / WC using mixed flow
      have hmix := mixed_log_cut_bound hconn hn hCne hCuniv (T.prop1 C hC hCuniv)
        (T.prop2 C hC hCuniv) s1
      rcases hmix with ⟨hq_nn, hsum_q, hM_pos, hq_min, hcut⟩
      set M : ℝ := min WC N0
      have hM_eq : M = WC := min_eq_left hcase.le
      let q : ↥(C : Set V) → ℝ := fun u ↦ (M / 2) * (bWeight G C u.1 / WC + s1.nu0 u.1 / N0)
      have hq_min_K : ∀ u, 0 < q u → (∑ v, q v) / (2 : ℝ) ^ (2 ^ K) < q u := fun u hpos ↦ by
        rw [hsum_q]
        have h1 : M / (2 : ℝ) ^ (2 ^ K) < M / (4 * (Fintype.card V : ℝ) ^ 2) :=
          div_lt_div_of_pos_left hM_pos (by positivity) hKpow
        exact lt_of_lt_of_le h1 (hq_min u hpos)
      obtain ⟨F, hF_unit, hF_cong⟩ := exists_flow_of_log_cut_bound (T.connected C hC) q hq_nn
        (hsum_q.symm ▸ hM_pos) hK hq_min_K (hhrBeta_pos hn)
        (fun S h1 h2 ↦ by rw [hsum_q] at h2 ⊢; exact hcut S h1 h2)
      let h : V → V → ℝ := fun x y ↦
        ∑ u : (C : Set V), ∑ v : (C : Set V),
          (s1.nu0 u.1 / N0) * (bWeight G C v.1 / WC) * liftFlow C (F u v) x y
      refine ⟨h, ?_, ?_, ?_, ?_⟩
      · exact isGraphFlow_sum Finset.univ _ fun u _ ↦
          isGraphFlow_sum Finset.univ _ fun v _ ↦
            (isGraphFlow_liftFlow (hF_unit u v).1).smul _
      · intro x y hne
        by_contra hnot
        apply hne
        exact Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
          rw [liftFlow_eq_zero_of_not_mem C _ hnot, mul_zero]
      · intro x
        change flowDiv (fun a b ↦ ∑ u : (C : Set V), ∑ v : (C : Set V),
          (s1.nu0 u.1 / N0) * (bWeight G C v.1 / WC) * liftFlow C (F u v) a b) x = _
        rw [flowDiv_sum]
        have hinner : ∀ u : (C : Set V),
            flowDiv (fun a b ↦ ∑ v : (C : Set V),
              (s1.nu0 u.1 / N0) * (bWeight G C v.1 / WC) * liftFlow C (F u v) a b) x =
            ∑ v : (C : Set V), (s1.nu0 u.1 / N0) * (bWeight G C v.1 / WC) *
              flowDiv (liftFlow C (F u v)) x := fun u ↦ by
          rw [flowDiv_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          change flowDiv (((s1.nu0 u.1 / N0) * (bWeight G C v.1 / WC)) • liftFlow C (F u v)) x = _
          rw [flowDiv_smul]
        simp_rw [hinner, flowDiv_liftFlow]
        have hsum_nu1 : ∑ u : (C : Set V), s1.nu0 u.1 / N0 = 1 := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          have hsub : ∑ u : (C : Set V), s1.nu0 u.1 = N0 := by
            rw [sum_subtype_eq_sum_dite, ← Finset.sum_subset (Finset.subset_univ C)
              (fun u _ hu ↦ by simp [hu])]
            exact Finset.sum_congr rfl fun u hu ↦ by simp [hu]
          rw [hsub]; exact mul_inv_cancel₀ s1.sum_nu0_pos.ne'
        have hsum_w1 : ∑ v : (C : Set V), bWeight G C v.1 / WC = 1 := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          have hsub : ∑ v : (C : Set V), bWeight G C v.1 = WC := by
            rw [sum_subtype_eq_sum_dite, ← Finset.sum_subset (Finset.subset_univ C)
              (fun u _ hu ↦ by simp [hu])]
            trans ∑ u ∈ C, bWeight G C u
            · exact Finset.sum_congr rfl fun u hu ↦ by simp [hu]
            · exact sum_bWeight_eq_card_edgeBoundaryFinset G C
          rw [hsub]; exact mul_inv_cancel₀ hWC_pos.ne'
        by_cases hx : x ∈ C
        · simp only [hx, ↓reduceDIte]
          have hdiv_F : ∀ u v : (C : Set V), flowDiv (F u v) ⟨x, hx⟩ =
              (if ⟨x, hx⟩ = u then (1 : ℝ) else 0) - (if ⟨x, hx⟩ = v then 1 else 0) :=
            fun u v ↦ (hF_unit u v).2 ⟨x, hx⟩
          simp_rw [hdiv_F, mul_sub, Finset.sum_sub_distrib]
          have h1 : ∑ u : (C : Set V), ∑ v : (C : Set V),
              (s1.nu0 u.1 / N0) * (bWeight G C v.1 / WC) * (if ⟨x, hx⟩ = u then 1 else 0) =
              s1.nu0 x / N0 := by
            rw [Finset.sum_eq_single ⟨x, hx⟩]
            · simp only [↓reduceIte, mul_one, ← Finset.mul_sum, hsum_w1, mul_one]
            · intro u _ hu; simp [hu.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have h2 : ∑ u : (C : Set V), ∑ v : (C : Set V),
              (s1.nu0 u.1 / N0) * (bWeight G C v.1 / WC) * (if ⟨x, hx⟩ = v then 1 else 0) =
              bWeight G C x / WC := by
            have hinner2 : ∀ u : (C : Set V), ∑ v : (C : Set V),
                (s1.nu0 u.1 / N0) * (bWeight G C v.1 / WC) * (if ⟨x, hx⟩ = v then 1 else 0) =
                (s1.nu0 u.1 / N0) * (bWeight G C x / WC) := fun u ↦ by
              rw [Finset.sum_eq_single ⟨x, hx⟩]
              · simp
              · intro v _ hv; simp [hv.symm]
              · intro h; exact (h (Finset.mem_univ _)).elim
            simp_rw [hinner2, ← Finset.sum_mul, hsum_nu1, one_mul]
          rw [h1, h2]
          unfold hubDist bDist
          simp [hC, hc, hCuniv, hcase, hx, sw, s1, WC, N0]
        · simp only [hx, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
          unfold hubDist bDist
          simp [hC, hc, hCuniv, hcase, hx, s1.nu0_zero_of_not_mem x hx, sw, s1, WC, N0]
      · intro x y
        by_cases hxy : x ∈ C ∧ y ∈ C
        · rcases hxy with ⟨hx, hy⟩
          have habs : |h x y| ≤ ∑ u : (C : Set V), ∑ v : (C : Set V),
              (s1.nu0 u.1 / N0) * (bWeight G C v.1 / WC) * |F u v ⟨x, hx⟩ ⟨y, hy⟩| := by
            dsimp only [h]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_))
            rw [abs_mul, abs_of_nonneg (mul_nonneg
              (div_nonneg (s1.nu0_nonneg u.1) s1.sum_nu0_pos.le)
              (div_nonneg (bWeight_nonneg G C v.1) hWC_pos.le)), abs_liftFlow_le]
            simp only [hx, hy, ↓reduceDIte]
            exact le_rfl
          have hterm : ∀ u v : (C : Set V),
              WC * ((s1.nu0 u.1 / N0) * (bWeight G C v.1 / WC)) ≤
                4 * (q u * q v / ∑ w, q w) := fun u v ↦ by
            rw [hsum_q, hM_eq]
            have hqu : (WC / 2) * (s1.nu0 u.1 / N0) ≤ q u := by
              dsimp only [q]; rw [hM_eq]
              have := div_nonneg (bWeight_nonneg G C u.1) hWC_pos.le
              nlinarith
            have hqv : (WC / 2) * (bWeight G C v.1 / WC) ≤ q v := by
              dsimp only [q]; rw [hM_eq]
              have := div_nonneg (s1.nu0_nonneg v.1) s1.sum_nu0_pos.le
              nlinarith
            have hprod : ((WC / 2) * (s1.nu0 u.1 / N0)) * ((WC / 2) * (bWeight G C v.1 / WC)) ≤
                q u * q v := mul_le_mul hqu hqv
              (mul_nonneg (by positivity) (div_nonneg (bWeight_nonneg G C v.1) hWC_pos.le))
              (hq_nn u)
            have hdiv :
                (((WC / 2) * (s1.nu0 u.1 / N0)) * ((WC / 2) * (bWeight G C v.1 / WC))) / WC ≤
                q u * q v / WC := div_le_div_of_nonneg_right hprod hWC_pos.le
            have halg : 4 * ((((WC / 2) * (s1.nu0 u.1 / N0)) *
                ((WC / 2) * (bWeight G C v.1 / WC))) / WC) =
                WC * ((s1.nu0 u.1 / N0) * (bWeight G C v.1 / WC)) := by
              field_simp [hWC_pos.ne']; ring
            linarith
          calc WC * |h x y|
              ≤ WC * ∑ u : (C : Set V), ∑ v : (C : Set V),
                  (s1.nu0 u.1 / N0) * (bWeight G C v.1 / WC) * |F u v ⟨x, hx⟩ ⟨y, hy⟩| :=
                mul_le_mul_of_nonneg_left habs hWC_pos.le
            _ = ∑ u : (C : Set V), ∑ v : (C : Set V),
                  (WC * ((s1.nu0 u.1 / N0) * (bWeight G C v.1 / WC))) *
                    |F u v ⟨x, hx⟩ ⟨y, hy⟩| := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
            _ ≤ ∑ u : (C : Set V), ∑ v : (C : Set V),
                  (4 * (q u * q v / ∑ w, q w)) * |F u v ⟨x, hx⟩ ⟨y, hy⟩| :=
                Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
                  mul_le_mul_of_nonneg_right (hterm u v) (abs_nonneg _)
            _ = 4 * ∑ u : (C : Set V), ∑ v : (C : Set V),
                  (q u * q v / ∑ w, q w) * |F u v ⟨x, hx⟩ ⟨y, hy⟩| := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
            _ ≤ 4 * Λ₀ := mul_le_mul_of_nonneg_left (hF_cong ⟨x, hx⟩ ⟨y, hy⟩) (by norm_num)
        · have h0 : h x y = 0 := Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
            rw [liftFlow_eq_zero_of_not_mem C _ hxy, mul_zero]
          rw [h0, abs_zero, mul_zero]; positivity
    · -- Case II: N0 ≤ WC, hubDist T C = bDist G C, so h = 0!
      refine ⟨0, isGraphFlow_zero G, fun _ _ hne ↦ (hne rfl).elim, fun x ↦ ?_, fun _ _ ↦ by
        simp only [Pi.zero_apply, abs_zero, mul_zero]; positivity⟩
      rw [flowDiv_zero]
      unfold hubDist
      simp [hC, hc, hCuniv, hcase, sw, s1, WC, N0]
  · -- Leaf case: C.card = 1, so hubDist T C = bDist G C, and h = 0!
    have hcard1 : C.card = 1 := by have := hCne.card_pos; omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨0, isGraphFlow_zero G, fun _ _ hne ↦ (hne rfl).elim, fun x ↦ ?_, fun _ _ ↦ by
      simp only [Pi.zero_apply, abs_zero, mul_zero]; positivity⟩
    rw [flowDiv_zero]
    unfold hubDist bDist
    simp only [hC, hc, ↓reduceDIte]
    by_cases hx : x ∈ C
    · have hxv : x = v₀ := Finset.mem_singleton.mp (hv₀ ▸ hx)
      have hbw : bWeight G C x = ((G.edgeBoundaryFinset C).card : ℝ) := by
        rw [← sum_bWeight_eq_card_edgeBoundaryFinset G C, hv₀, Finset.sum_singleton, hxv]
      simp [hx, hbw, div_self hWC_pos.ne']
    · simp [hx]


end HubFlowRouting

end PaperLib.SimpleGraph

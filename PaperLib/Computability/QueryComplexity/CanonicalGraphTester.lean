module

public import PaperLib.Computability.QueryComplexity.DenseGraphTesting

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error Amplification and Goldreich–Trevisan Canonicalization for Dense-Graph Testers

This module establishes majority-vote error amplification and the Goldreich–Trevisan (2003)
canonicalization theorem for `QueryComplexity.DenseGraphAlg` strictly under standard Lean axioms.

## Main definitions

- `PaperLib.QueryComplexity.DTree.seqCompose`, `PaperLib.QueryComplexity.DTree.seqFin`:
  sequential composition of deterministic query decision trees.
- `PaperLib.QueryComplexity.DenseGraphAlg.amplify`: `t`-fold majority-vote amplification.
- `PaperLib.QueryComplexity.indSubgraphProb`, `PaperLib.QueryComplexity.canonAcceptProb`:
  induced subgraph probabilities and canonical acceptance probabilities.
- `PaperLib.QueryComplexity.canonWeight`: lazy Goldreich–Trevisan simulation weight function.
- `PaperLib.QueryComplexity.denseGraphAlgOfSamplePred`: non-adaptive `s`-vertex sample tester.

## Main results

- `PaperLib.QueryComplexity.weighted_empirical_second_moment_le`: weighted second-moment bound for
  i.i.d. Boolean indicators.
- `PaperLib.QueryComplexity.DenseGraphAlg.acceptProb_amplify_ge_of_ge_two_thirds`,
  `PaperLib.QueryComplexity.DenseGraphAlg.acceptProb_amplify_le_of_le_one_third`: amplification
  completeness and soundness bounds.
- `PaperLib.QueryComplexity.avg_perm_acceptProb_eq_canonAcceptProb`,
  `PaperLib.QueryComplexity.exists_canonical_tester_of_isGraphTestable`: Goldreich–Trevisan
  canonicalization theorem.

## References

- O. Goldreich, S. Goldwasser, and D. Ron, *Property testing and its connection to learning and
  approximation*, J. ACM 45 (1998), no. 4, 653–750.
- O. Goldreich and L. Trevisan, *Three theorems regarding testing graph properties*, Random
  Structures Algorithms 23 (2003), no. 1, 23–57.
-/

public section

universe u v

open scoped Finset
open QueryComplexity

namespace PaperLib.QueryComplexity

/-! ### Part 1: Sequential Tree Composition and Error Amplification -/

section Amplification

/-- Sequential composition of a deterministic query decision tree `T` with continuation `f`. -/
def DTree.seqCompose {I A O₁ O₂ : Type*} :
    DTree I A O₁ → (O₁ → DTree I A O₂) → DTree I A O₂
  | .leaf o, f => f o
  | .node i k, f => .node i fun a ↦ DTree.seqCompose (k a) f

private lemma DTree.seqCompose_def {I A O₁ O₂ : Type*} (T : DTree I A O₁)
    (f : O₁ → DTree I A O₂) :
    DTree.seqCompose T f = match T with
      | .leaf o => f o
      | .node i k => .node i fun a ↦ DTree.seqCompose (k a) f := by cases T <;> rfl

@[simp, grind =]
lemma DTree.seqCompose_leaf {I A O₁ O₂ : Type*} (o : O₁) (f : O₁ → DTree I A O₂) :
    DTree.seqCompose (DTree.leaf o : DTree I A O₁) f = f o := by rw [DTree.seqCompose_def]

@[simp, grind =]
lemma DTree.seqCompose_node {I A O₁ O₂ : Type*} (i : I) (k : A → DTree I A O₁)
    (f : O₁ → DTree I A O₂) :
    DTree.seqCompose (DTree.node i k) f = .node i fun a ↦ DTree.seqCompose (k a) f := by
  rw [DTree.seqCompose_def]

@[simp, grind =]
lemma DTree.eval_seqCompose {I A O₁ O₂ : Type*} (T : DTree I A O₁) (f : O₁ → DTree I A O₂)
    (x : I → A) : (DTree.seqCompose T f).eval x = (f (T.eval x)).eval x := by
  induction T with
  | leaf o => simp
  | node i k ih => simp [ih (x i)]

lemma DTree.depth_seqCompose_le {I A O₁ O₂ : Type*} [Fintype A] (T : DTree I A O₁)
    (f : O₁ → DTree I A O₂) {d : ℕ} (hf : ∀ o, (f o).depth ≤ d) :
    (DTree.seqCompose T f).depth ≤ T.depth + d := by
  induction T with
  | leaf o => simp [hf o]
  | node i k ih =>
    rw [DTree.seqCompose_node, DTree.depth_node, DTree.depth_node]
    have hsup : Finset.univ.sup (fun a ↦ (DTree.seqCompose (k a) f).depth) ≤
        Finset.univ.sup (fun a ↦ (k a).depth) + d :=
      Finset.sup_le fun a _ ↦ (ih a).trans
        (Nat.add_le_add_right (Finset.le_sup (f := fun b ↦ (k b).depth) (Finset.mem_univ a)) d)
    omega

/-- Sequential composition of `t` trees `T : Fin t → DTree I A Bool` aggregated by `agg`. -/
def DTree.seqFin {I A O : Type*} :
    ∀ {t : ℕ}, (Fin t → DTree I A Bool) → ((Fin t → Bool) → O) → DTree I A O
  | 0, _, agg => .leaf (agg Fin.elim0)
  | _ + 1, T, agg =>
    DTree.seqCompose (T 0) fun b ↦
      DTree.seqFin (fun i ↦ T i.succ) fun rest ↦ agg (Fin.cons b rest)

@[simp, grind =]
lemma DTree.seqFin_zero {I A O : Type*} (T : Fin 0 → DTree I A Bool)
    (agg : (Fin 0 → Bool) → O) : DTree.seqFin T agg = .leaf (agg Fin.elim0) := by
  rw [DTree.seqFin]

@[simp, grind =]
lemma DTree.seqFin_succ {I A O : Type*} {t : ℕ} (T : Fin (t + 1) → DTree I A Bool)
    (agg : (Fin (t + 1) → Bool) → O) :
    DTree.seqFin T agg = DTree.seqCompose (T 0) fun b ↦
      DTree.seqFin (fun i ↦ T i.succ) fun rest ↦ agg (Fin.cons b rest) := by
  rw [DTree.seqFin]

@[simp, grind =]
lemma DTree.eval_seqFin {I A O : Type*} :
    ∀ {t : ℕ} (T : Fin t → DTree I A Bool) (agg : (Fin t → Bool) → O) (x : I → A),
      (DTree.seqFin T agg).eval x = agg fun i ↦ (T i).eval x
  | 0, _, agg, _ => by rw [DTree.seqFin_zero, DTree.eval_leaf]; congr 1; exact Subsingleton.elim _ _
  | _ + 1, T, agg, x => by
    rw [DTree.seqFin_succ, DTree.eval_seqCompose, DTree.eval_seqFin]
    congr 1; ext i; cases i using Fin.cases <;> rfl

lemma DTree.depth_seqFin_le {I A O : Type*} [Fintype A] :
    ∀ {t : ℕ} (T : Fin t → DTree I A Bool) (agg : (Fin t → Bool) → O),
      (DTree.seqFin T agg).depth ≤ ∑ i : Fin t, (T i).depth
  | 0, _, _ => by simp
  | _ + 1, T, _ => by
    rw [DTree.seqFin_succ, Fin.sum_univ_succ]
    exact DTree.depth_seqCompose_le (T 0) _ fun _ ↦ DTree.depth_seqFin_le _ _

/-- The `t`-fold product of a probability weight vector `p` over `Fin t → α` is a `IsProbVec`. -/
lemma isProbVec_prod {t : ℕ} {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbVec p) :
    IsProbVec fun s : Fin t → α ↦ ∏ i : Fin t, p (s i) := by
  refine ⟨fun s ↦ Finset.prod_nonneg fun i _ ↦ hp.nonneg (s i), ?_⟩
  have h := Fintype.prod_sum (fun (_ : Fin t) (a : α) ↦ p a)
  simp only [hp.sum_eq_one, Finset.prod_const_one] at h; exact h.symm

private def splitCoord {t : ℕ} (i : Fin t) (α : Type*) :
    (Fin t → α) ≃ α × ({j : Fin t // j ≠ i} → α) where
  toFun s := (s i, fun j ↦ s j.1)
  invFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  left_inv s := by ext j; by_cases h : j = i <;> simp [h]
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2])

private lemma prod_splitCoord {t : ℕ} (i : Fin t) {α : Type*} (p : α → ℝ)
    (a : α) (s' : {j : Fin t // j ≠ i} → α) :
    (∏ k : Fin t, p ((splitCoord i α).symm (a, s') k)) =
      p a * ∏ k : {j : Fin t // j ≠ i}, p (s' k) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have h0 : p ((splitCoord i α).symm (a, s') i) = p a := by simp [splitCoord]
  rw [h0]; congr 1
  refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
    fun j hj ↦ by simp [splitCoord, (Finset.mem_erase.mp hj).1]

private lemma sum_prod_ne_eq_one {t : ℕ} (i : Fin t) {α : Type*} [Fintype α]
    {p : α → ℝ} (hp : IsProbVec p) :
    ∑ s' : {j : Fin t // j ≠ i} → α, ∏ k : {j : Fin t // j ≠ i}, p (s' k) = 1 := by
  have h := Fintype.prod_sum (fun (_ : {j : Fin t // j ≠ i}) (a : α) ↦ p a)
  simp only [hp.sum_eq_one, Finset.prod_const_one] at h; exact h.symm

/-- **Weighted Empirical Second Moment**: for any `IsProbVec p` and `{0, 1}`-valued `f` with
mean `ρ = ∑ a, p a * f a`, the product-measure variance of `∑ i, f (s i)` is at most `t / 4`. -/
theorem weighted_empirical_second_moment_le {t : ℕ} {α : Type*} [Fintype α]
    {p : α → ℝ} (hp : IsProbVec p) (f : α → ℝ) (hf01 : ∀ a, f a = 0 ∨ f a = 1) :
    let ρ : ℝ := ∑ a : α, p a * f a
    ∑ s : Fin t → α, (∏ i : Fin t, p (s i)) *
        ((∑ i : Fin t, f (s i)) - (t : ℝ) * ρ) ^ 2 ≤ (t : ℝ) / 4 := by
  intro ρ
  let Z : α → ℝ := fun a ↦ f a - ρ
  have hZ_sum : ∑ a : α, p a * Z a = 0 := by
    simp only [Z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hp.sum_eq_one, one_mul]; dsimp only [ρ]; ring
  have hfsq : ∀ a : α, (f a) ^ 2 = f a := fun a ↦ by
    rcases hf01 a with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  have hZ_sq : ∑ a : α, p a * (Z a) ^ 2 ≤ 1 / 4 := by
    have hpt : ∀ a : α, p a * (Z a) ^ 2 =
        p a * f a - 2 * ρ * (p a * f a) + ρ ^ 2 * p a := fun a ↦ by
      dsimp only [Z]; rw [sub_sq, mul_add, mul_sub, ← mul_assoc, hfsq a]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hp.sum_eq_one, mul_one]
    change ρ - 2 * ρ * ρ + ρ ^ 2 ≤ 1 / 4
    nlinarith [sq_nonneg (ρ - 1 / 2)]
  have hdiff : ∀ s : Fin t → α, (∑ i : Fin t, f (s i)) - (t : ℝ) * ρ = ∑ i : Fin t, Z (s i) :=
    fun s ↦ by simp [Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsq_sum : ∀ s : Fin t → α,
      (∑ i : Fin t, Z (s i)) ^ 2 = ∑ i : Fin t, ∑ j : Fin t, Z (s i) * Z (s j) := fun s ↦ by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hdiff, hsq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∑ i : Fin t, ∑ s : Fin t → α, ∑ j : Fin t,
        (∏ k : Fin t, p (s k)) * (Z (s i) * Z (s j)) =
      ∑ i : Fin t, ∑ j : Fin t, ∑ s : Fin t → α,
        (∏ k : Fin t, p (s k)) * (Z (s i) * Z (s j)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  have hoff : ∀ {i j : Fin t}, i ≠ j →
      ∑ s : Fin t → α, (∏ k : Fin t, p (s k)) * (Z (s i) * Z (s j)) = 0 := by
    intro i j hij
    rw [← Equiv.sum_comp (splitCoord i α).symm]; simp only [Fintype.sum_prod_type]
    have hterm : ∀ (a : α) (s' : {k : Fin t // k ≠ i} → α),
        (∏ k : Fin t, p ((splitCoord i α).symm (a, s') k)) *
          (Z ((splitCoord i α).symm (a, s') i) * Z ((splitCoord i α).symm (a, s') j)) =
        (p a * Z a) * ((∏ k : {k : Fin t // k ≠ i}, p (s' k)) * Z (s' ⟨j, hij.symm⟩)) := by
      intro a s'; rw [prod_splitCoord i p a s']
      simp only [splitCoord, Equiv.coe_fn_symm_mk, dite_true, hij.symm, dite_false]; ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, hZ_sum, zero_mul]
  have hdiag : ∀ i : Fin t,
      ∑ s : Fin t → α, (∏ k : Fin t, p (s k)) * (Z (s i) * Z (s i)) ≤ 1 / 4 := by
    intro i
    rw [← Equiv.sum_comp (splitCoord i α).symm]; simp only [Fintype.sum_prod_type]
    have hterm : ∀ (a : α) (s' : {k : Fin t // k ≠ i} → α),
        (∏ k : Fin t, p ((splitCoord i α).symm (a, s') k)) *
          (Z ((splitCoord i α).symm (a, s') i) * Z ((splitCoord i α).symm (a, s') i)) =
        (p a * (Z a) ^ 2) * ∏ k : {k : Fin t // k ≠ i}, p (s' k) := by
      intro a s'; rw [prod_splitCoord i p a s']
      simp only [splitCoord, Equiv.coe_fn_symm_mk, dite_true]; ring
    simp_rw [hterm, ← Finset.mul_sum, sum_prod_ne_eq_one i hp, mul_one]; exact hZ_sq
  calc
    ∑ i : Fin t, ∑ j : Fin t, ∑ s : Fin t → α,
        (∏ k : Fin t, p (s k)) * (Z (s i) * Z (s j))
      = ∑ i : Fin t, ∑ s : Fin t → α, (∏ k : Fin t, p (s k)) * (Z (s i) * Z (s i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single i (fun j _ hji ↦ hoff hji.symm)
          fun hi ↦ (hi (Finset.mem_univ i)).elim
    _ ≤ ∑ _ : Fin t, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hdiag i
    _ = (t : ℝ) / 4 := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Majority-vote `t`-fold repetition of `A`, accepting iff `t ≤ 2 * #{i | out i = true}`. -/
noncomputable def DenseGraphAlg.amplify {V : Type u} (t : ℕ) (A : DenseGraphAlg V) :
    DenseGraphAlg V :=
  DenseGraphAlg.ofFintype
    (fun s : Fin t → Fin A.numSeeds ↦ ∏ i : Fin t, A.prob (s i))
    (isProbVec_prod A.isProbVec_prob)
    (fun s ↦ DTree.seqFin (fun i ↦ A.tree (s i)) fun out ↦
      decide (t ≤ 2 * #{i : Fin t | out i = true}))

/-- Amplifying by `t` independent repetitions multiplies query complexity by at most `t`. -/
lemma DenseGraphAlg.queryComplexity_amplify_le {V : Type u} (t : ℕ) (A : DenseGraphAlg V) :
    (DenseGraphAlg.amplify t A).queryComplexity ≤ t * A.queryComplexity := by
  unfold DenseGraphAlg.amplify
  refine DenseGraphAlg.queryComplexity_ofFintype_le (isProbVec_prod A.isProbVec_prob) fun s ↦ ?_
  refine (DTree.depth_seqFin_le _ _).trans ?_
  calc
    ∑ i : Fin t, (A.tree (s i)).depth ≤ ∑ _ : Fin t, A.queryComplexity :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [A.queryComplexity_def]
        exact Finset.le_sup (f := fun r ↦ (A.tree r).depth) (Finset.mem_univ (s i))
    _ = t * A.queryComplexity := by simp

private lemma acceptProb_eq_sum_ind {V : Type u} (A : DenseGraphAlg V) (G : SimpleGraph V) :
    A.acceptProb G = ∑ s : Fin A.numSeeds,
      A.prob s * (if (A.tree s).eval (adjOracle G) = true then 1 else 0) := by
  rw [A.acceptProb_def]
  exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp

private lemma amplify_event_prob_le {V : Type u} (A : DenseGraphAlg V) (G : SimpleGraph V)
    {t : ℕ} (ht : 0 < t) (b : Bool)
    (hgap : ∀ c : ℕ, decide (t ≤ 2 * c) = b →
      (t : ℝ) / 6 ≤ |(c : ℝ) - (t : ℝ) * A.acceptProb G|) :
    (∑ s : Fin t → Fin A.numSeeds,
      if (DTree.seqFin (fun i ↦ A.tree (s i)) fun out ↦
          decide (t ≤ 2 * #{i : Fin t | out i = true})).eval (adjOracle G) = b
        then ∏ i : Fin t, A.prob (s i) else 0) ≤ 9 / (t : ℝ) := by
  let S := Fin t → Fin A.numSeeds
  let pS : S → ℝ := fun s ↦ ∏ i : Fin t, A.prob (s i)
  have hpS : IsProbVec pS := isProbVec_prod A.isProbVec_prob
  let f : Fin A.numSeeds → ℝ := fun r ↦ if (A.tree r).eval (adjOracle G) = true then 1 else 0
  have hf01 : ∀ r, f r = 0 ∨ f r = 1 := fun r ↦ by
    dsimp only [f]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hvar := weighted_empirical_second_moment_le (t := t) A.isProbVec_prob f hf01
  dsimp only at hvar
  rw [← acceptProb_eq_sum_ind A G] at hvar
  have hpt : ∀ s : S,
      ((t : ℝ) / 6) ^ 2 * (if (DTree.seqFin (fun i ↦ A.tree (s i)) fun out ↦
          decide (t ≤ 2 * #{i : Fin t | out i = true})).eval (adjOracle G) = b
        then pS s else 0) ≤
      pS s * ((∑ i : Fin t, f (s i)) - (t : ℝ) * A.acceptProb G) ^ 2 := by
    intro s; rw [DTree.eval_seqFin]
    by_cases hb : decide (t ≤ 2 * #{i : Fin t | (A.tree (s i)).eval (adjOracle G) = true}) = b
    · rw [hb]; simp only [↓reduceIte]; rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hpS.nonneg s)
      have hsum : ∑ i : Fin t, f (s i) =
          (#{i : Fin t | (A.tree (s i)).eval (adjOracle G) = true} : ℝ) := by
        dsimp only [f]; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsq_eq : ((∑ i : Fin t, f (s i)) - (t : ℝ) * A.acceptProb G) ^ 2 =
          |(#{i : Fin t | (A.tree (s i)).eval (adjOracle G) = true} : ℝ) -
            (t : ℝ) * A.acceptProb G| ^ 2 := by
        rw [hsum, sq_abs]
      rw [hsq_eq]
      exact pow_le_pow_left₀ (by positivity) (hgap _ hb) 2
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      simpa using mul_nonneg (hpS.nonneg s) (sq_nonneg _)
  have hsum_le : ((t : ℝ) / 6) ^ 2 * (∑ s : S,
      if (DTree.seqFin (fun i ↦ A.tree (s i)) fun out ↦
          decide (t ≤ 2 * #{i : Fin t | out i = true})).eval (adjOracle G) = b
        then pS s else 0) ≤ (t : ℝ) / 4 := by
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun s _ ↦ hpt s).trans hvar
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have h36 : (t : ℝ) * ((∑ s : S,
      if (DTree.seqFin (fun i ↦ A.tree (s i)) fun out ↦
          decide (t ≤ 2 * #{i : Fin t | out i = true})).eval (adjOracle G) = b
        then pS s else 0) * (t : ℝ)) ≤ 9 * (t : ℝ) := by
    have hmul : (t : ℝ) * ((∑ s : S,
        if (DTree.seqFin (fun i ↦ A.tree (s i)) fun out ↦
            decide (t ≤ 2 * #{i : Fin t | out i = true})).eval (adjOracle G) = b
          then pS s else 0) * (t : ℝ)) =
        36 * (((t : ℝ) / 6) ^ 2 * (∑ s : S,
          if (DTree.seqFin (fun i ↦ A.tree (s i)) fun out ↦
              decide (t ≤ 2 * #{i : Fin t | out i = true})).eval (adjOracle G) = b
            then pS s else 0)) := by ring
    linarith
  exact (le_div_iff₀ htR).mpr ((mul_le_mul_iff_right₀ htR).mp (by linarith))

/-- **Amplification Completeness Bound**: for `0 < η`, `t ≥ 9 / η`, and `2 / 3 ≤ A.acceptProb G`,
`(DenseGraphAlg.amplify t A).acceptProb G ≥ 1 - η`. -/
theorem DenseGraphAlg.acceptProb_amplify_ge_of_ge_two_thirds {V : Type u}
    (A : DenseGraphAlg V) (G : SimpleGraph V) {η : ℝ} (hη : 0 < η)
    {t : ℕ} (ht : 9 / η ≤ (t : ℝ)) (hacc : 2 / 3 ≤ A.acceptProb G) :
    1 - η ≤ (DenseGraphAlg.amplify t A).acceptProb G := by
  have htR : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht
  have hrej : (DenseGraphAlg.amplify t A).rejectProb G ≤ 9 / (t : ℝ) := by
    unfold DenseGraphAlg.amplify; rw [DenseGraphAlg.rejectProb_ofFintype]
    refine amplify_event_prob_le A G (Nat.cast_pos.mp htR) false fun c hc ↦ ?_
    have hlt : (2 * (c : ℝ)) < t := by
      exact_mod_cast Nat.lt_of_not_le (decide_eq_false_iff_not.mp hc)
    have hmul : (2 / 3 : ℝ) * t ≤ (t : ℝ) * A.acceptProb G := by nlinarith
    rw [abs_of_nonpos (by linarith)]; linarith
  have h9 : 9 / (t : ℝ) ≤ η := (div_le_iff₀ htR).mpr (by nlinarith [(div_le_iff₀ hη).mp ht])
  linarith [(DenseGraphAlg.amplify t A).acceptProb_add_rejectProb G]

/-- **Amplification Soundness Bound**: for `0 < η`, `t ≥ 9 / η`, and `A.acceptProb G ≤ 1 / 3`,
`(DenseGraphAlg.amplify t A).acceptProb G ≤ η`. -/
theorem DenseGraphAlg.acceptProb_amplify_le_of_le_one_third {V : Type u}
    (A : DenseGraphAlg V) (G : SimpleGraph V) {η : ℝ} (hη : 0 < η)
    {t : ℕ} (ht : 9 / η ≤ (t : ℝ)) (hacc : A.acceptProb G ≤ 1 / 3) :
    (DenseGraphAlg.amplify t A).acceptProb G ≤ η := by
  have htR : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht
  have hacc' : (DenseGraphAlg.amplify t A).acceptProb G ≤ 9 / (t : ℝ) := by
    unfold DenseGraphAlg.amplify; rw [DenseGraphAlg.acceptProb_ofFintype]
    refine amplify_event_prob_le A G (Nat.cast_pos.mp htR) true fun c hc ↦ ?_
    have hge : (t : ℝ) ≤ 2 * c := by exact_mod_cast decide_eq_true_iff.mp hc
    have hmul : (t : ℝ) * A.acceptProb G ≤ (1 / 3 : ℝ) * t := by nlinarith
    rw [abs_of_nonneg (by linarith)]; linarith
  exact hacc'.trans ((div_le_iff₀ htR).mpr (by nlinarith [(div_le_iff₀ hη).mp ht]))

end Amplification

/-! ### Part 2: Induced Subgraph Probabilities and Canonical Weight Evaluation -/

section CanonicalProbabilities

/-- Probability that a uniform `σ : Fin m ↪ V` induces `F` in `G` (`0` when `|V| < m`). -/
noncomputable def indSubgraphProb {V : Type u} [Fintype V] (m : ℕ) (G : SimpleGraph V)
    (F : SimpleGraph (Fin m)) : ℝ := by
  classical
  exact (Fintype.card (Fin m ↪ V) : ℝ)⁻¹ * ∑ σ : Fin m ↪ V, if G.comap σ = F then 1 else 0

lemma indSubgraphProb_def {V : Type u} [Fintype V] (m : ℕ)
    [DecidableEq (SimpleGraph (Fin m))] (G : SimpleGraph V) (F : SimpleGraph (Fin m)) :
    indSubgraphProb m G F =
      (Fintype.card (Fin m ↪ V) : ℝ)⁻¹ * ∑ σ : Fin m ↪ V, if G.comap σ = F then 1 else 0 := by
  classical
  unfold indSubgraphProb
  congr 1
  refine Finset.sum_congr (congr_arg (@Finset.univ (Fin m ↪ V)) (Subsingleton.elim _ _))
    fun σ _ ↦ ?_
  congr 1

lemma indSubgraphProb_nonneg {V : Type u} [Fintype V] (m : ℕ) (G : SimpleGraph V)
    (F : SimpleGraph (Fin m)) : 0 ≤ indSubgraphProb m G F := by
  classical
  rw [indSubgraphProb_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)

lemma indSubgraphProb_le_one {V : Type u} [Fintype V] (m : ℕ) (G : SimpleGraph V)
    (F : SimpleGraph (Fin m)) : indSubgraphProb m G F ≤ 1 := by
  classical
  rw [indSubgraphProb_def]
  by_cases hne : Fintype.card (Fin m ↪ V) = 0
  · simp [hne]
  · have hpos : (0 : ℝ) < Fintype.card (Fin m ↪ V) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hsum : (∑ σ : Fin m ↪ V, if G.comap σ = F then (1 : ℝ) else 0) ≤
        Fintype.card (Fin m ↪ V) := by
      calc
        ∑ σ : Fin m ↪ V, (if G.comap σ = F then (1 : ℝ) else 0)
          ≤ ∑ _ : Fin m ↪ V, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = Fintype.card (Fin m ↪ V) := by simp
    rw [inv_mul_eq_div]; exact (div_le_one hpos).mpr hsum

lemma sum_indSubgraphProb {V : Type u} [Fintype V] {m : ℕ} [Fintype (SimpleGraph (Fin m))]
    (hm : m ≤ Fintype.card V) (G : SimpleGraph V) :
    ∑ F : SimpleGraph (Fin m), indSubgraphProb m G F = 1 := by
  classical
  simp_rw [indSubgraphProb_def]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ σ : Fin m ↪ V,
      ∑ F : SimpleGraph (Fin m), (if G.comap σ = F then (1 : ℝ) else 0) = 1 := fun σ ↦ by
    rw [Finset.sum_eq_single (G.comap σ)]
    · simp
    · intro F _ hne; simp [hne.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have : Nonempty (Fin m ↪ V) := Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hm)
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

lemma indSubgraphProb_comap_equiv {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    (m : ℕ) (e : V₁ ≃ V₂) (G : SimpleGraph V₂) (F : SimpleGraph (Fin m)) :
    indSubgraphProb m (G.comap e) F = indSubgraphProb m G F := by
  classical
  rw [indSubgraphProb_def, indSubgraphProb_def]
  let eqEmb : (Fin m ↪ V₁) ≃ (Fin m ↪ V₂) := Equiv.embeddingCongr (Equiv.refl (Fin m)) e
  rw [Fintype.card_congr eqEmb, ← Equiv.sum_comp eqEmb.symm]; congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hcomap : (G.comap e).comap (eqEmb.symm σ) = G.comap σ := by
    ext i j; simp [eqEmb, SimpleGraph.comap_adj]
  rw [hcomap]

/-- Acceptance probability of a canonical weight function `w : SimpleGraph (Fin m) → ℝ` on `G`. -/
noncomputable def canonAcceptProb {V : Type u} [Fintype V] {m : ℕ}
    (w : SimpleGraph (Fin m) → ℝ) (G : SimpleGraph V) : ℝ := by
  classical
  exact ∑ F : SimpleGraph (Fin m), w F * indSubgraphProb m G F

lemma canonAcceptProb_def {V : Type u} [Fintype V] {m : ℕ} [Fintype (SimpleGraph (Fin m))]
    (w : SimpleGraph (Fin m) → ℝ) (G : SimpleGraph V) :
    canonAcceptProb w G = ∑ F : SimpleGraph (Fin m), w F * indSubgraphProb m G F := by
  classical
  unfold canonAcceptProb
  exact Finset.sum_congr (congr_arg (@Finset.univ (SimpleGraph (Fin m))) (Subsingleton.elim _ _))
    fun _ _ ↦ rfl

lemma canonAcceptProb_nonneg {V : Type u} [Fintype V] {m : ℕ}
    {w : SimpleGraph (Fin m) → ℝ} (hw : ∀ F, 0 ≤ w F) (G : SimpleGraph V) :
    0 ≤ canonAcceptProb w G := by
  classical
  rw [canonAcceptProb_def]
  exact Finset.sum_nonneg fun F _ ↦ mul_nonneg (hw F) (indSubgraphProb_nonneg m G F)

lemma canonAcceptProb_le_one {V : Type u} [Fintype V] {m : ℕ}
    {w : SimpleGraph (Fin m) → ℝ} (hw : ∀ F, w F ≤ 1) (G : SimpleGraph V) :
    canonAcceptProb w G ≤ 1 := by
  classical
  rw [canonAcceptProb_def]
  by_cases hm : m ≤ Fintype.card V
  · calc
      ∑ F : SimpleGraph (Fin m), w F * indSubgraphProb m G F
        ≤ ∑ F : SimpleGraph (Fin m), 1 * indSubgraphProb m G F :=
          Finset.sum_le_sum fun F _ ↦ mul_le_mul_of_nonneg_right (hw F)
            (indSubgraphProb_nonneg m G F)
      _ = 1 := by simp [sum_indSubgraphProb hm G]
  · have : IsEmpty (Fin m ↪ V) := by
      rw [← not_nonempty_iff, Function.Embedding.nonempty_iff_card_le]; simpa using hm
    have hind0 : ∀ F : SimpleGraph (Fin m), indSubgraphProb m G F = 0 := fun F ↦ by
      rw [indSubgraphProb_def, Fintype.card_eq_zero]; simp
    simp [hind0]

lemma canonAcceptProb_comap_equiv {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {m : ℕ} (w : SimpleGraph (Fin m) → ℝ) (e : V₁ ≃ V₂) (G : SimpleGraph V₂) :
    canonAcceptProb w (G.comap e) = canonAcceptProb w G := by
  classical
  rw [canonAcceptProb_def, canonAcceptProb_def]
  exact Finset.sum_congr rfl fun F _ ↦ by rw [indSubgraphProb_comap_equiv]

lemma abs_canonAcceptProb_sub_le {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂]
    {m : ℕ} [Fintype (SimpleGraph (Fin m))] {w : SimpleGraph (Fin m) → ℝ}
    (hw : ∀ F, |w F| ≤ 1) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    |canonAcceptProb w G₁ - canonAcceptProb w G₂| ≤
      ∑ F : SimpleGraph (Fin m), |indSubgraphProb m G₁ F - indSubgraphProb m G₂ F| := by
  classical
  rw [canonAcceptProb_def, canonAcceptProb_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun F _ ↦ ?_)
  rw [← mul_sub, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hw F)

lemma canonAcceptProb_eq_avg_emb {V : Type u} [Fintype V] {m : ℕ}
    (w : SimpleGraph (Fin m) → ℝ) (G : SimpleGraph V) :
    canonAcceptProb w G = (Fintype.card (Fin m ↪ V) : ℝ)⁻¹ * ∑ σ : Fin m ↪ V, w (G.comap σ) := by
  classical
  rw [canonAcceptProb_def]
  have hsub : ∀ F : SimpleGraph (Fin m),
      w F * indSubgraphProb m G F = (Fintype.card (Fin m ↪ V) : ℝ)⁻¹ *
        ∑ σ : Fin m ↪ V, if G.comap σ = F then w F else 0 := fun F ↦ by
    rw [indSubgraphProb_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr (congr_arg (@Finset.univ (Fin m ↪ V)) (Subsingleton.elim _ _))
      fun σ _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hsub, ← Finset.mul_sum]; rw [Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_eq_single (G.comap σ)]
  · simp
  · intro F _ hne; simp [hne.symm]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

end CanonicalProbabilities

/-! ### Part 3: Goldreich–Trevisan (2003) Canonicalization -/

section Canonicalization

private def assignVert {V : Type u} [DecidableEq V] (m : ℕ) (hm : 0 < m)
    (L : List V) (u : V) : List V × Fin m :=
  if u ∈ L then
    (L, if hlt : L.idxOf u < m then ⟨L.idxOf u, hlt⟩ else ⟨0, hm⟩)
  else
    (L ++ [u], if hlt : L.length < m then ⟨L.length, hlt⟩ else ⟨0, hm⟩)

private noncomputable def simTree {V : Type u} [DecidableEq V] {q : ℕ}
    (F : SimpleGraph (Fin (2 * q + 1))) : DTree (V × V) Bool Bool → List V → Bool
  | .leaf b, _ => b
  | .node (u, v) k, L =>
    let p₁ := assignVert (2 * q + 1) (Nat.succ_pos _) L u
    let p₂ := assignVert (2 * q + 1) (Nat.succ_pos _) p₁.1 v
    simTree F (k (@decide (F.Adj p₁.2 p₂.2) (Classical.propDecidable _))) p₂.1

/-- Canonical weight function `SimpleGraph (Fin (2 * q + 1)) → ℝ` simulating `A` lazily on
vertex-relabeled adjacency queries. -/
noncomputable def canonWeight {V : Type u} (A : DenseGraphAlg V) (q : ℕ)
    (_hAq : A.queryComplexity ≤ q) (F : SimpleGraph (Fin (2 * q + 1))) : ℝ := by
  classical
  exact ∑ s : Fin A.numSeeds, if simTree F (A.tree s) [] = true then A.prob s else 0

lemma canonWeight_nonneg {V : Type u} (A : DenseGraphAlg V) (q : ℕ)
    (hAq : A.queryComplexity ≤ q) (F : SimpleGraph (Fin (2 * q + 1))) :
    0 ≤ canonWeight A q hAq F := by
  classical
  unfold canonWeight
  exact Finset.sum_nonneg fun s _ ↦ by split_ifs <;> [exact A.isProbVec_prob.nonneg s; exact le_rfl]

lemma canonWeight_le_one {V : Type u} (A : DenseGraphAlg V) (q : ℕ)
    (hAq : A.queryComplexity ≤ q) (F : SimpleGraph (Fin (2 * q + 1))) :
    canonWeight A q hAq F ≤ 1 := by
  classical
  unfold canonWeight
  calc
    ∑ s : Fin A.numSeeds, (if simTree F (A.tree s) [] = true then A.prob s else 0)
      ≤ ∑ s : Fin A.numSeeds, A.prob s :=
        Finset.sum_le_sum fun s _ ↦ by split_ifs <;> [exact le_rfl; exact A.isProbVec_prob.nonneg s]
    _ = 1 := A.isProbVec_prob.sum_eq_one

private def listEmb {V : Type u} (L : List V) (hL : L.Nodup) : Fin L.length ↪ V where
  toFun r := L[r.1]
  inj' a b hab := Fin.ext (hL.getElem_inj_iff.mp hab)

private lemma listEmb_apply {V : Type u} (L : List V) (hL : L.Nodup) (r : Fin L.length) :
    listEmb L hL r = L[r.1] := rfl

private def extendEmb {V : Type u} {k : ℕ} (e : Fin k ↪ V) {u : V}
    (hu : u ∉ Set.range e) : Fin (k + 1) ↪ V where
  toFun := Fin.snoc e u
  inj' a b hab := by
    induction a using Fin.lastCases with
    | last => induction b using Fin.lastCases with
      | last => rfl
      | cast b => exfalso; exact hu ⟨b, by simpa [Fin.snoc_last, Fin.snoc_castSucc] using hab.symm⟩
    | cast a => induction b using Fin.lastCases with
      | last => exfalso; exact hu ⟨a, by simpa [Fin.snoc_last, Fin.snoc_castSucc] using hab⟩
      | cast b => congr 1; exact e.injective (by simpa [Fin.snoc_castSucc] using hab)

private lemma extendEmb_castSucc {V : Type u} {k : ℕ} (e : Fin k ↪ V) {u : V}
    (hu : u ∉ Set.range e) (r : Fin k) : extendEmb e hu r.castSucc = e r := by
  change Fin.snoc (α := fun _ ↦ V) e u r.castSucc = e r; simp

private lemma extendEmb_last {V : Type u} {k : ℕ} (e : Fin k ↪ V) {u : V}
    (hu : u ∉ Set.range e) : extendEmb e hu (Fin.last k) = u := by
  change Fin.snoc (α := fun _ ↦ V) e u (Fin.last k) = u; simp

private lemma assignVert_spec {V : Type u} [DecidableEq V] {m : ℕ} (hm : 0 < m)
    {L : List V} (hL : L.Nodup) (hlen : L.length < m) (u : V) :
    let res := assignVert m hm L u
    res.1.Nodup ∧ res.1.length ≤ L.length + 1 ∧ res.2.1 < res.1.length ∧
      (∀ (hi : res.2.1 < res.1.length), res.1[res.2.1] = u) ∧
      (∀ (r : ℕ) (hr : r < L.length), res.1[r]'(lt_of_lt_of_le hr (by
        dsimp only [res, assignVert]; split_ifs <;> simp)) = L[r]) := by
  by_cases hu : u ∈ L
  · have hidx : L.idxOf u < L.length := List.idxOf_lt_length_iff.mpr hu
    have hltm : L.idxOf u < m := lt_trans hidx hlen
    dsimp only [assignVert]
    simp only [hu, ↓reduceIte, hltm, ↓reduceDIte]
    exact ⟨hL, Nat.le_succ _, hidx, fun _ ↦ List.getElem_idxOf hidx, fun _ _ ↦ trivial⟩
  · dsimp only [assignVert]
    simp only [hu, ↓reduceIte, hlen, ↓reduceDIte, List.length_append, List.length_singleton]
    have hnd : (L ++ [u]).Nodup := List.nodup_append.mpr
      ⟨hL, List.nodup_singleton u, fun a ha b hb ↦ by
        simp only [List.mem_singleton] at hb; subst hb; exact fun h ↦ hu (h ▸ ha)⟩
    exact ⟨hnd, le_rfl, Nat.lt_succ_self _, fun _ ↦ by simp, fun _ hr ↦ List.getElem_append_left hr⟩

private lemma card_filter_not_range_emb {V : Type u} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : k ≤ Fintype.card V) (e : Fin k ↪ V) :
    #(Finset.univ.filter fun v : V ↦ v ∉ Set.range e) = Fintype.card V - k := by
  have h1 : #(Finset.univ.filter fun v : V ↦ v ∈ Set.range e) = #(Finset.univ : Finset (Fin k)) :=
    Finset.card_bij (fun v hv ↦ Classical.choose (Finset.mem_filter.mp hv).2)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by
        rw [← Classical.choose_spec (Finset.mem_filter.mp ha).2,
          ← Classical.choose_spec (Finset.mem_filter.mp hb).2, h])
      fun r _ ↦ ⟨e r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, rfl⟩,
        e.injective (Classical.choose_spec (⟨r, rfl⟩ : ∃ s, e s = e r))⟩
  rw [Finset.card_fin] at h1
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (p := fun v ↦ v ∈ Set.range e)
  rw [h1, Finset.card_univ] at h2; omega

private noncomputable def permAgree {V : Type u} [Fintype V] [DecidableEq V] {k : ℕ}
    (e φ : Fin k ↪ V) : Finset (Equiv.Perm V) :=
  Finset.univ.filter fun π : Equiv.Perm V ↦ ∀ r : Fin k, π (e r) = φ r

private noncomputable def embAgree {V : Type u} [Fintype V] [DecidableEq V] {m k : ℕ}
    (hk : k ≤ m) (φ : Fin k ↪ V) : Finset (Fin m ↪ V) :=
  Finset.univ.filter fun σ : Fin m ↪ V ↦ ∀ r : Fin k, σ ⟨r.1, lt_of_lt_of_le r.2 hk⟩ = φ r

private lemma card_permAgree_aux {V : Type u} [Fintype V] [DecidableEq V] :
    ∀ (d k : ℕ), k + d = Fintype.card V → ∀ (e φ : Fin k ↪ V),
      #(permAgree e φ) = Nat.factorial d
  | 0, k, hk, e, φ => by
    have heq : k = Fintype.card V := by omega
    let ee := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr
      ⟨e.injective, by simp [heq]⟩)
    let eφ := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨φ.injective, by simp [heq]⟩)
    let π₀ : Equiv.Perm V := ee.symm.trans eφ
    have hset : permAgree e φ = {π₀} := by
      ext π; simp only [permAgree, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro h; ext v; obtain ⟨r, rfl⟩ := ee.surjective v
        exact (h r).trans (by simp [π₀, ee, eφ])
      · intro h r; subst h; simp [π₀, ee, eφ]
    rw [hset, Finset.card_singleton, Nat.factorial_zero]
  | d + 1, k, hk, e, φ => by
    let W := Finset.univ.filter fun v : V ↦ v ∉ Set.range φ
    have hcardW : #W = d + 1 := by rw [card_filter_not_range_emb (by omega) φ]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by
      rw [card_filter_not_range_emb (by omega) e]; omega :
      0 < #(Finset.univ.filter fun v ↦ v ∉ Set.range e))
    have hu_range : u ∉ Set.range e := (Finset.mem_filter.mp hu).2
    rw [Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm V ↦ π u) (t := W)]
    · have hfib : ∀ w ∈ W, #((permAgree e φ).filter fun π ↦ π u = w) = Nat.factorial d := by
        intro w hw
        have hw_range : w ∉ Set.range φ := (Finset.mem_filter.mp hw).2
        have heq : ((permAgree e φ).filter fun π ↦ π u = w) =
            permAgree (extendEmb e hu_range) (extendEmb φ hw_range) := by
          ext π; simp only [permAgree, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hπ, hpu⟩ r
            induction r using Fin.lastCases with
            | last => rw [extendEmb_last, extendEmb_last]; exact hpu
            | cast r => rw [extendEmb_castSucc, extendEmb_castSucc]; exact hπ r
          · intro hπ; refine ⟨fun r ↦ ?_, ?_⟩
            · have := hπ r.castSucc; rwa [extendEmb_castSucc, extendEmb_castSucc] at this
            · have := hπ (Fin.last k); rwa [extendEmb_last, extendEmb_last] at this
        rw [heq]; exact card_permAgree_aux d (k + 1) (by omega) _ _
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, hcardW, smul_eq_mul, Nat.factorial_succ]
    · intro π hπ; rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨r, hr⟩; exact hu_range ⟨r, π.injective ((Finset.mem_filter.mp hπ).2 r |>.trans hr)⟩

private lemma sum_filter_extend_step {V : Type u} [Fintype V] [DecidableEq V]
    {m k : ℕ} (hk : k < m) (e φ : Fin k ↪ V) (u : V) (hu : u ∉ Set.range e)
    (P : Equiv.Perm V → Prop) (Q : (Fin m ↪ V) → Prop) [DecidablePred P] [DecidablePred Q]
    (hstep : ∀ (w : V) (hw : w ∉ Set.range φ),
      #((permAgree (extendEmb e hu) (extendEmb φ hw)).filter P) =
        #((embAgree (Nat.succ_le_of_lt hk) (extendEmb φ hw)).filter Q) *
          Nat.factorial (Fintype.card V - m)) :
    #((permAgree e φ).filter P) =
      #((embAgree hk.le φ).filter Q) * Nat.factorial (Fintype.card V - m) := by
  let W := Finset.univ.filter fun w : V ↦ w ∉ Set.range φ
  have hL : #((permAgree e φ).filter P) =
      ∑ w ∈ W.attach,
        #((permAgree (extendEmb e hu) (extendEmb φ (Finset.mem_filter.mp w.2).2)).filter P) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm V ↦ π u) (t := W),
      ← Finset.sum_attach W]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_; congr 1; ext π
      simp only [permAgree, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hπ, hP⟩, hpu⟩; refine ⟨fun r ↦ ?_, hP⟩
        induction r using Fin.lastCases with
        | last => rw [extendEmb_last, extendEmb_last]; exact hpu
        | cast r => rw [extendEmb_castSucc, extendEmb_castSucc]; exact hπ r
      · rintro ⟨hπ, hP⟩; refine ⟨⟨fun r ↦ ?_, hP⟩, ?_⟩
        · have := hπ r.castSucc; rwa [extendEmb_castSucc, extendEmb_castSucc] at this
        · have := hπ (Fin.last k); rwa [extendEmb_last, extendEmb_last] at this
    · intro π hπ; rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨r, hr⟩
      exact hu ⟨r, π.injective ((Finset.mem_filter.mp (Finset.mem_filter.mp hπ).1).2 r |>.trans hr)⟩
  have hR : #((embAgree hk.le φ).filter Q) =
      ∑ w ∈ W.attach, #((embAgree (Nat.succ_le_of_lt hk)
        (extendEmb φ (Finset.mem_filter.mp w.2).2)).filter Q) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun σ : Fin m ↪ V ↦ σ ⟨k, hk⟩) (t := W),
      ← Finset.sum_attach W]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_; congr 1; ext σ
      simp only [embAgree, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hσ, hQ⟩, hsk⟩; refine ⟨fun r ↦ ?_, hQ⟩
        induction r using Fin.lastCases with
        | last => rw [extendEmb_last]; exact hsk
        | cast r => rw [extendEmb_castSucc]; exact hσ r
      · rintro ⟨hσ, hQ⟩; refine ⟨⟨fun r ↦ ?_, hQ⟩, ?_⟩
        · have := hσ r.castSucc; rwa [extendEmb_castSucc] at this
        · have := hσ (Fin.last k); rwa [extendEmb_last] at this
    · intro σ hσ; rw [Finset.mem_coe, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨r, hr⟩
      have hEq : (⟨r.1, lt_of_lt_of_le r.2 hk.le⟩ : Fin m) = ⟨k, hk⟩ :=
        σ.injective ((Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2 r |>.trans hr)
      exact Nat.ne_of_lt r.2 (Fin.mk.inj hEq)
  rw [hL, hR, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w _ ↦ hstep w.1 (Finset.mem_filter.mp w.2).2

private lemma card_permAgree_eq_card_embAgree_mul {V : Type u} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : m ≤ Fintype.card V) :
    ∀ (d k : ℕ) (hk : k + d = m) (e φ : Fin k ↪ V),
      #(permAgree e φ) = #(embAgree (by omega : k ≤ m) φ) * Nat.factorial (Fintype.card V - m)
  | 0, k, hk, e, φ => by
    subst hk
    have hcard_emb : #(embAgree (le_refl k) φ) = 1 := by
      have heq : embAgree (le_refl k) φ = {φ} := by
        ext σ; simp only [embAgree, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun h ↦ DFunLike.coe_injective (funext fun r ↦ by simpa using h r),
          fun h ↦ h ▸ fun _ ↦ rfl⟩
      rw [heq, Finset.card_singleton]
    rw [hcard_emb, one_mul]
    simpa [Nat.add_zero] using card_permAgree_aux (Fintype.card V - k) k (Nat.add_sub_of_le hm) e φ
  | d + 1, k, hk, e, φ => by
    have hklt : k < m := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by
      rw [card_filter_not_range_emb (by omega) e]; omega :
      0 < #(Finset.univ.filter fun v ↦ v ∉ Set.range e))
    have h1 := sum_filter_extend_step hklt e φ u (Finset.mem_filter.mp hu).2 (fun _ ↦ True)
      (fun _ ↦ True) fun w hw ↦ by
        simp only [Finset.filter_true]
        exact card_permAgree_eq_card_embAgree_mul hm d (k + 1) (by omega)
          (extendEmb e _) (extendEmb φ hw)
    simpa only [Finset.filter_true] using h1

private lemma step_assignVert {V : Type u} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm0 : 0 < m) (L : List V) (hL : L.Nodup) (hlen : L.length < m) (u : V)
    (P : Equiv.Perm V → Prop) (Q : (Fin m ↪ V) → Prop) [DecidablePred P] [DecidablePred Q] :
    let res := assignVert m hm0 L u
    ∀ (hL₁ : res.1.Nodup) (hlen₁ : res.1.length ≤ m),
      (∀ φ₁ : Fin res.1.length ↪ V,
        #((permAgree (listEmb res.1 hL₁) φ₁).filter P) =
          #((embAgree hlen₁ φ₁).filter Q) * Nat.factorial (Fintype.card V - m)) →
      ∀ φ : Fin L.length ↪ V,
        #((permAgree (listEmb L hL) φ).filter P) =
          #((embAgree hlen.le φ).filter Q) * Nat.factorial (Fintype.card V - m) := by
  intro res hL₁ hlen₁ hnext φ
  by_cases hu : u ∈ L
  · have hEq : res.1 = L := by simp [res, assignVert, hu]
    have hcast : ∀ (L' : List V) (hL' : L'.Nodup) (hlen' : L'.length ≤ m), L' = L →
        (∀ φ₁ : Fin L'.length ↪ V,
          #((permAgree (listEmb L' hL') φ₁).filter P) =
            #((embAgree hlen' φ₁).filter Q) * Nat.factorial (Fintype.card V - m)) →
        #((permAgree (listEmb L hL) φ).filter P) =
          #((embAgree hlen.le φ).filter Q) * Nat.factorial (Fintype.card V - m) := by
            rintro _ _ _ rfl h; exact h φ
    exact hcast res.1 hL₁ hlen₁ hEq hnext
  · have hu_range : u ∉ Set.range (listEmb L hL) := by
      rintro ⟨r, hr⟩; exact hu (hr ▸ List.getElem_mem r.2)
    have hEq : res.1 = L ++ [u] := by simp [res, assignVert, hu]
    refine sum_filter_extend_step hlen (listEmb L hL) φ u hu_range P Q fun w hw ↦ ?_
    have hlen_app : L.length + 1 = res.1.length := by
      rw [hEq, List.length_append, List.length_singleton]
    let iso : Fin res.1.length ≃ Fin (L.length + 1) := finCongr hlen_app.symm
    let φ₁ : Fin res.1.length ↪ V := iso.toEmbedding.trans (extendEmb φ hw)
    have hL_cast : ∀ (r : Fin res.1.length),
        (listEmb res.1 hL₁) r = extendEmb (listEmb L hL) hu_range (iso r) := by
      intro r
      have hr1 : (r : ℕ) < L.length + 1 := by rw [hlen_app]; exact r.2
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr1 with hlt | heq
      · have hcr : (⟨(r : ℕ), hlt⟩ : Fin L.length).castSucc = iso r := by ext; rfl
        rw [← hcr, extendEmb_castSucc, listEmb_apply, listEmb_apply]
        simp [hEq, List.getElem_append_left hlt]
      · have hcr : Fin.last L.length = iso r := by ext; simp [iso, heq]
        rw [← hcr, extendEmb_last, listEmb_apply]
        simp [hEq, heq]
    have hperm_eq : permAgree (extendEmb (listEmb L hL) hu_range) (extendEmb φ hw) =
        permAgree (listEmb res.1 hL₁) φ₁ := by
      ext π; simp only [permAgree, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hπ r; rw [hL_cast r]; exact hπ (iso r)
      · intro hπ r
        have hstep := hπ (iso.symm r)
        have hidx := hL_cast (iso.symm r)
        simp only [Equiv.apply_symm_apply] at hidx
        rw [← hidx]; exact hstep
    have hemb_eq : embAgree (Nat.succ_le_of_lt hlen) (extendEmb φ hw) = embAgree hlen₁ φ₁ := by
      ext σ; simp only [embAgree, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hσ r; exact hσ (iso r)
      · intro hσ r; simpa [φ₁, iso] using hσ (iso.symm r)
    rw [hperm_eq, hemb_eq]; exact hnext φ₁

private lemma simTree_perm_eq_emb_mul {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (q : ℕ) (hm : 2 * q + 1 ≤ Fintype.card V) :
    ∀ (T : DTree (V × V) Bool Bool) (L : List V) (hL : L.Nodup)
      (hlen : L.length + 2 * T.depth ≤ 2 * q) (φ : Fin L.length ↪ V),
      #((permAgree (listEmb L hL) φ).filter fun π : Equiv.Perm V ↦
          T.eval (adjOracle (G.comap π)) = true) =
        #((embAgree (by omega : L.length ≤ 2 * q + 1) φ).filter fun σ : Fin (2 * q + 1) ↪ V ↦
            simTree (q := q) (G.comap σ) T L = true) * Nat.factorial (Fintype.card V - (2 * q + 1))
  | .leaf b, L, hL, hlen, φ => by
    cases b <;> [simp [simTree];
      simpa [simTree] using card_permAgree_eq_card_embAgree_mul hm (2 * q + 1 - L.length) L.length
        (by omega) (listEmb L hL) φ]
  | .node (u, v) k, L, hL, hlen, φ => by
    have hdepth_eq : (DTree.node (u, v) k).depth = 1 + Finset.univ.sup (fun b ↦ (k b).depth) :=
      DTree.depth_node (u, v) k
    rw [hdepth_eq] at hlen
    have hlen_lt : L.length < 2 * q + 1 := by omega
    have hm0 : 0 < 2 * q + 1 := Nat.succ_pos _
    let p₁ := assignVert (2 * q + 1) hm0 L u
    have hp₁ := assignVert_spec hm0 hL hlen_lt u
    have hL₁ : p₁.1.Nodup := hp₁.1
    have hlen₁_le : p₁.1.length ≤ L.length + 1 := hp₁.2.1
    have hi₁ : p₁.2.1 < p₁.1.length := hp₁.2.2.1
    have hLi : ∀ hi : p₁.2.1 < p₁.1.length, p₁.1[p₁.2.1] = u := hp₁.2.2.2.1
    have hlen₁_lt : p₁.1.length < 2 * q + 1 := by omega
    let p₂ := assignVert (2 * q + 1) hm0 p₁.1 v
    have hp₂ := assignVert_spec hm0 hL₁ hlen₁_lt v
    have hL₂ : p₂.1.Nodup := hp₂.1
    have hlen₂_le : p₂.1.length ≤ p₁.1.length + 1 := hp₂.2.1
    have hj₂ : p₂.2.1 < p₂.1.length := hp₂.2.2.1
    have hLj : ∀ hj : p₂.2.1 < p₂.1.length, p₂.1[p₂.2.1] = v := hp₂.2.2.2.1
    have hpref₂ := hp₂.2.2.2.2
    have hlen₂ : p₂.1.length ≤ 2 * q + 1 := by omega
    have hlen_p₁₂ : p₁.1.length ≤ p₂.1.length := by
      dsimp only [p₂, assignVert]; split_ifs <;> simp
    have hi₂ : p₁.2.1 < p₂.1.length := lt_of_lt_of_le hi₁ hlen_p₁₂
    have hL₂i : p₂.1[p₁.2.1] = u := by rw [hpref₂ p₁.2.1 hi₁, hLi hi₁]
    have hL₂j : p₂.1[p₂.2.1] = v := hLj hj₂
    let P : Equiv.Perm V → Prop := fun π ↦ (DTree.node (u, v) k).eval (adjOracle (G.comap π)) = true
    let Q : (Fin (2 * q + 1) ↪ V) → Prop := fun σ ↦
      simTree (q := q) (G.comap σ) (.node (u, v) k) L = true
    refine step_assignVert hm0 L hL hlen_lt u P Q hL₁ hlen₁_lt.le (fun φ₁ ↦ ?_) φ
    refine step_assignVert hm0 p₁.1 hL₁ hlen₁_lt v P Q hL₂ hlen₂ (fun φ₂ ↦ ?_) φ₁
    let b₀ : Bool :=
      @decide (G.Adj (φ₂ ⟨p₁.2.1, hi₂⟩) (φ₂ ⟨p₂.2.1, hj₂⟩)) (Classical.propDecidable _)
    have hsub_depth : (k b₀).depth ≤ Finset.univ.sup (fun b ↦ (k b).depth) :=
      Finset.le_sup (f := fun b ↦ (k b).depth) (Finset.mem_univ b₀)
    have hP_eq : ((permAgree (listEmb p₂.1 hL₂) φ₂).filter P) =
        ((permAgree (listEmb p₂.1 hL₂) φ₂).filter fun π : Equiv.Perm V ↦
          (k b₀).eval (adjOracle (G.comap π)) = true) := by
      ext π; simp only [Finset.mem_filter, permAgree, Finset.mem_univ, true_and, P]
      refine and_congr_right fun hπ ↦ ?_
      have hpu : π u = φ₂ ⟨p₁.2.1, hi₂⟩ := by
        have h := hπ ⟨p₁.2.1, hi₂⟩
        rwa [listEmb_apply, hL₂i] at h
      have hpv : π v = φ₂ ⟨p₂.2.1, hj₂⟩ := by
        have h := hπ ⟨p₂.2.1, hj₂⟩
        rwa [listEmb_apply, hL₂j] at h
      have hadj : adjOracle (G.comap π) (u, v) = b₀ := by
        dsimp only [b₀]; by_cases had : G.Adj (π u) (π v)
        · have h1 := (adjOracle_apply_eq_true_iff (G.comap π) (u, v)).mpr had
          rw [hpu, hpv] at had
          rw [h1, (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr had]
        · have h1 := (adjOracle_apply_eq_false_iff (G.comap π) (u, v)).mpr had
          rw [hpu, hpv] at had
          rw [h1, (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr had]
      rw [DTree.eval_node, hadj]
    have hQ_eq : ((embAgree hlen₂ φ₂).filter Q) =
        ((embAgree hlen₂ φ₂).filter fun σ : Fin (2 * q + 1) ↪ V ↦
          simTree (q := q) (G.comap σ) (k b₀) p₂.1 = true) := by
      ext σ; simp only [Finset.mem_filter, embAgree, Finset.mem_univ, true_and, Q]
      refine and_congr_right fun hσ ↦ ?_
      have hsi : σ p₁.2 = φ₂ ⟨p₁.2.1, hi₂⟩ := by simpa using hσ ⟨p₁.2.1, hi₂⟩
      have hsj : σ p₂.2 = φ₂ ⟨p₂.2.1, hj₂⟩ := by simpa using hσ ⟨p₂.2.1, hj₂⟩
      have hadj : @decide ((G.comap σ).Adj p₁.2 p₂.2) (Classical.propDecidable _) = b₀ := by
        simp [b₀, SimpleGraph.comap_adj, hsi, hsj]
      simp only [simTree, p₁, p₂, hadj]
    rw [hP_eq, hQ_eq]
    exact simTree_perm_eq_emb_mul G q hm (k b₀) p₂.1 hL₂ (by omega) φ₂

/-- **Goldreich–Trevisan Permutation-to-Embedding Identity**: averaging `A.acceptProb (G.comap π)`
over `π : Equiv.Perm V` equals `canonAcceptProb (canonWeight A q hAq) G` when `2 * q + 1 ≤ |V|`. -/
theorem avg_perm_acceptProb_eq_canonAcceptProb {V : Type u} [Fintype V]
    [Fintype (Equiv.Perm V)] (A : DenseGraphAlg V) (q : ℕ) (hAq : A.queryComplexity ≤ q)
    (hm : 2 * q + 1 ≤ Fintype.card V) (G : SimpleGraph V) :
    (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * ∑ π : Equiv.Perm V, A.acceptProb (G.comap π) =
      canonAcceptProb (canonWeight A q hAq) G := by
  classical
  rw [canonAcceptProb_eq_avg_emb]
  have hL : (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm V, A.acceptProb (G.comap π) =
      ∑ s : Fin A.numSeeds, A.prob s * ((Fintype.card (Equiv.Perm V) : ℝ)⁻¹ *
        ∑ π : Equiv.Perm V, if (A.tree s).eval (adjOracle (G.comap π)) = true then 1 else 0) := by
    simp_rw [acceptProb_eq_sum_ind]; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum]; ring
  have hR : (Fintype.card (Fin (2 * q + 1) ↪ V) : ℝ)⁻¹ *
      ∑ σ : Fin (2 * q + 1) ↪ V, canonWeight A q hAq (G.comap σ) =
      ∑ s : Fin A.numSeeds, A.prob s * ((Fintype.card (Fin (2 * q + 1) ↪ V) : ℝ)⁻¹ *
        ∑ σ : Fin (2 * q + 1) ↪ V,
          if simTree (q := q) (G.comap σ) (A.tree s) [] = true then 1 else 0) := by
    have hcw : ∀ σ : Fin (2 * q + 1) ↪ V, canonWeight A q hAq (G.comap σ) = ∑ s : Fin A.numSeeds,
        A.prob s * if simTree (q := q) (G.comap σ) (A.tree s) [] = true then 1 else 0 := fun σ ↦ by
      unfold canonWeight; exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp
    simp_rw [hcw]; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum]; ring
  rw [hL, hR]; refine Finset.sum_congr rfl fun s _ ↦ ?_; congr 1
  have hdepth : (A.tree s).depth ≤ q :=
    le_trans (by
      rw [A.queryComplexity_def]
      exact Finset.le_sup (f := fun r ↦ (A.tree r).depth) (Finset.mem_univ s)) hAq
  have hperm_eq : permAgree (listEmb ([] : List V) List.nodup_nil)
      (listEmb ([] : List V) List.nodup_nil) = Finset.univ := by ext π; simp [permAgree]
  have hemb_eq : embAgree (Nat.zero_le (2 * q + 1)) (listEmb ([] : List V) List.nodup_nil) =
      Finset.univ := by ext σ; simp [embAgree]
  have hcnt := simTree_perm_eq_emb_mul G q hm (A.tree s) [] List.nodup_nil (by simp; omega)
    (listEmb [] List.nodup_nil)
  have hcard_rel := card_permAgree_eq_card_embAgree_mul hm (2 * q + 1) 0 (zero_add _)
    (listEmb [] List.nodup_nil) (listEmb [] List.nodup_nil)
  rw [hperm_eq, hemb_eq] at hcnt hcard_rel
  rw [Finset.card_univ, Finset.card_univ] at hcard_rel
  have hcnt' : #(Finset.univ.filter fun π : Equiv.Perm V ↦
        (A.tree s).eval (adjOracle (G.comap π)) = true) =
      #(Finset.univ.filter fun σ : Fin (2 * q + 1) ↪ V ↦
        simTree (q := q) (G.comap σ) (A.tree s) [] = true) *
        Nat.factorial (Fintype.card V - (2 * q + 1)) := by
    refine Eq.trans ?_ (hcnt.trans ?_)
    · congr 1
    · congr 2
  have hcard_rel' : Fintype.card (Equiv.Perm V) =
      Fintype.card (Fin (2 * q + 1) ↪ V) * Nat.factorial (Fintype.card V - (2 * q + 1)) :=
    (Fintype.card_congr (Equiv.refl _)).trans (hcard_rel.trans (by congr 1))
  have hsumP : (∑ π : Equiv.Perm V,
      if (A.tree s).eval (adjOracle (G.comap π)) = true then (1 : ℝ) else 0) =
      (#(Finset.univ.filter fun π : Equiv.Perm V ↦
        (A.tree s).eval (adjOracle (G.comap π)) = true) : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsumE : (∑ σ : Fin (2 * q + 1) ↪ V,
      if simTree (q := q) (G.comap σ) (A.tree s) [] = true then (1 : ℝ) else 0) =
      (#(Finset.univ.filter fun σ : Fin (2 * q + 1) ↪ V ↦
        simTree (q := q) (G.comap σ) (A.tree s) [] = true) : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsumP, hsumE]
  have hcntR : (#(Finset.univ.filter fun π : Equiv.Perm V ↦
        (A.tree s).eval (adjOracle (G.comap π)) = true) : ℝ) =
      (#(Finset.univ.filter fun σ : Fin (2 * q + 1) ↪ V ↦
        simTree (q := q) (G.comap σ) (A.tree s) [] = true) : ℝ) *
        (Nat.factorial (Fintype.card V - (2 * q + 1)) : ℝ) := by exact_mod_cast hcnt'
  have hcardR : (Fintype.card (Equiv.Perm V) : ℝ) =
      (Fintype.card (Fin (2 * q + 1) ↪ V) : ℝ) *
        (Nat.factorial (Fintype.card V - (2 * q + 1)) : ℝ) := by exact_mod_cast hcard_rel'
  have hfact_ne : (Nat.factorial (Fintype.card V - (2 * q + 1)) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have : Nonempty (Fin (2 * q + 1) ↪ V) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hm)
  have hemb_ne : (Fintype.card (Fin (2 * q + 1) ↪ V) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcntR, hcardR, mul_inv]; field_simp

private lemma isEpsFar_comap_perm {V : Type u} [Fintype V] {P : SimpleGraph V → Prop}
    {δ : ℝ} {G : SimpleGraph V} (hfar : SimpleGraph.IsEpsFar P δ G) (π : Equiv.Perm V) :
    SimpleGraph.IsEpsFar P δ (G.comap π) := by
  rw [SimpleGraph.isEpsFar_iff] at hfar ⊢
  intro G' hPG'
  have hmin : G.minEditEdges G' ≤ (G.comap π).minEditEdges G' := by
    obtain ⟨σ, hσ⟩ := SimpleGraph.exists_perm_labeledEditEdges_eq_minEditEdges (G.comap π) G'
    rw [← hσ, ← SimpleGraph.labeledEditEdges_comap_equiv π.symm]
    have hL : (G.comap π).comap π.symm = G := by ext a b; simp
    have hR : (G'.comap σ.symm).comap π.symm = G'.comap (π * σ).symm := by
      ext a b; simp [Equiv.Perm.mul_def]
    rw [hL, hR]; exact SimpleGraph.minEditEdges_le_labeledEditEdges_comap G G' (π * σ)
  have hdist : G.graphEditDist G' ≤ (G.comap π).graphEditDist G' := by
    rw [SimpleGraph.graphEditDist_def, SimpleGraph.graphEditDist_def]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmin) (sq_nonneg _)
  exact lt_of_lt_of_le (hfar G' hPG') hdist

/-- **Goldreich–Trevisan (2003) Canonical Tester Theorem**: every isomorphism-invariant
constant-query testable graph property admits, for any `δ > 0` and `η > 0`, a sample size `m ≥ 1`
and canonical weight functions `w : SimpleGraph (Fin m) → [0, 1]` on all graphs of order `≥ m`
accepting `P` with probability `≥ 1 - η` and `δ`-far graphs with probability `≤ η`. -/
theorem exists_canonical_tester_of_isGraphTestable
    {P : ∀ ⦃V : Type u⦄ [Fintype V], SimpleGraph V → Prop}
    (hP : SimpleGraph.IsGraphProperty P) (htest : IsGraphTestable P)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ (V : Type u) [Fintype V], m ≤ Fintype.card V →
      ∃ w : SimpleGraph (Fin m) → ℝ,
        (∀ F, 0 ≤ w F ∧ w F ≤ 1) ∧
        (∀ G : SimpleGraph V, P G → 1 - η ≤ canonAcceptProb w G) ∧
        (∀ G : SimpleGraph V, SimpleGraph.IsEpsFar (P (V := V)) δ G → canonAcceptProb w G ≤ η) := by
  classical
  obtain ⟨q₀, hq₀⟩ := isGraphTestable_iff.mp htest hδ
  let t : ℕ := Nat.ceil (9 / η) + 1
  refine ⟨2 * (t * q₀) + 1, by omega, fun V _ hm ↦ ?_⟩
  obtain ⟨A₀, hA₀q, hA₀t⟩ := hq₀ V; rw [isGraphTester_iff] at hA₀t
  let A := DenseGraphAlg.amplify t A₀
  have hAq : A.queryComplexity ≤ t * q₀ :=
    (DenseGraphAlg.queryComplexity_amplify_le t A₀).trans (Nat.mul_le_mul_left t hA₀q)
  have ht_ge : 9 / η ≤ (t : ℝ) := by
    have := Nat.le_ceil (9 / η)
    have : (t : ℝ) = (Nat.ceil (9 / η) : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  have hPiff := SimpleGraph.isGraphProperty_iff.mp hP
  have hcardP : (0 : ℝ) < Fintype.card (Equiv.Perm V) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨canonWeight A (t * q₀) hAq,
    fun F ↦ ⟨canonWeight_nonneg A (t * q₀) hAq F, canonWeight_le_one A (t * q₀) hAq F⟩,
    fun G hPG ↦ ?_, fun G hfar ↦ ?_⟩
  · rw [← avg_perm_acceptProb_eq_canonAcceptProb A (t * q₀) hAq hm G]
    have hpt : ∀ π : Equiv.Perm V, 1 - η ≤ A.acceptProb (G.comap π) := fun π ↦ by
      have hiso : Nonempty (G.comap π ≃g G) :=
        ⟨{ toEquiv := π, map_rel_iff' := by intro a b; simp [SimpleGraph.comap_adj] }⟩
      exact DenseGraphAlg.acceptProb_amplify_ge_of_ge_two_thirds A₀ (G.comap π) hη ht_ge
        (hA₀t.1 _ ((hPiff hiso).mpr hPG))
    calc
      1 - η = (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * ∑ _ : Equiv.Perm V, (1 - η) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcardP.ne', one_mul]
      _ ≤ (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * ∑ π : Equiv.Perm V, A.acceptProb (G.comap π) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ ↦ hpt π) (by positivity)
  · rw [← avg_perm_acceptProb_eq_canonAcceptProb A (t * q₀) hAq hm G]
    have hpt : ∀ π : Equiv.Perm V, A.acceptProb (G.comap π) ≤ η := fun π ↦
      DenseGraphAlg.acceptProb_amplify_le_of_le_one_third A₀ (G.comap π) hη ht_ge
        ((A₀.two_div_three_le_rejectProb_iff _).mp (hA₀t.2 _ (isEpsFar_comap_perm hfar π)))
    calc
      (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * ∑ π : Equiv.Perm V, A.acceptProb (G.comap π)
        ≤ (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * ∑ _ : Equiv.Perm V, η :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ ↦ hpt π) (by positivity)
      _ = η := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcardP.ne', one_mul]

end Canonicalization

/-! ### Part 4: Sample-Based Dense-Graph Algorithm Constructor -/

section SamplePred

private def queryListTree {I O : Type*} [DecidableEq I] :
    List I → ((I → Bool) → O) → DTree I Bool O
  | [], k => DTree.leaf (k fun _ ↦ false)
  | i :: L, k => DTree.node i fun b ↦ queryListTree L fun x ↦ k (Function.update x i b)

private lemma depth_queryListTree_le {I O : Type*} [DecidableEq I] (L : List I)
    (k : (I → Bool) → O) : (queryListTree L k).depth ≤ L.length := by
  induction L generalizing k with
  | nil => simp [queryListTree]
  | cons i L ih =>
    rw [queryListTree, DTree.depth_node, List.length_cons, Nat.add_comm L.length 1]
    exact Nat.add_le_add_left (Finset.sup_le fun _ _ ↦ ih _) 1

private lemma eval_queryListTree_of_eq_on {I O : Type*} [DecidableEq I] (L : List I)
    (k : (I → Bool) → O) (x : I → Bool)
    (hk : ∀ y : I → Bool, (∀ j ∈ L, y j = x j) → k y = k x) :
    (queryListTree L k).eval x = k x := by
  have hex : ∀ (L' : List I) (k' : (I → Bool) → O),
      ∃ y : I → Bool, (∀ j ∈ L', y j = x j) ∧ (queryListTree L' k').eval x = k' y := by
    intro L'; induction L' with
    | nil => intro k'; exact ⟨fun _ ↦ false, by simp, rfl⟩
    | cons i L' ih =>
      intro k'; obtain ⟨y, hy, he⟩ := ih (fun z ↦ k' (Function.update z i (x i)))
      refine ⟨Function.update y i (x i), fun j hj ↦ ?_, by simpa [queryListTree] using he⟩
      by_cases hji : j = i
      · subst hji; exact Function.update_self _ _ _
      · rcases List.mem_cons.mp hj with rfl | hjL
        · exact (hji rfl).elim
        · rw [Function.update_of_ne hji, hy j hjL]
  obtain ⟨y, hy, he⟩ := hex L k
  exact he.trans (hk y hy)

private def graphOfOracle {V : Type u} (x : V × V → Bool) : SimpleGraph V where
  Adj u v := u ≠ v ∧ x (u, v) = true ∧ x (v, u) = true
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩

private lemma graphOfOracle_adjOracle {V : Type u} (G : SimpleGraph V) :
    graphOfOracle (adjOracle G) = G := by
  ext u v; simp only [graphOfOracle, adjOracle_apply_eq_true_iff]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨G.ne_of_adj h, h, h.symm⟩⟩

/-- Sample-based `DenseGraphAlg` drawing a uniform `σ : Fin s ↪ V`, querying all pairs
`(σ i, σ j)`, and returning `pred (G.comap σ)`. -/
noncomputable def denseGraphAlgOfSamplePred {V : Type u} [Fintype V] (s : ℕ)
    (hs : s ≤ Fintype.card V) (pred : SimpleGraph (Fin s) → Bool) : DenseGraphAlg V := by
  classical
  have : Nonempty (Fin s ↪ V) := Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hs)
  exact DenseGraphAlg.ofFintype
    (fun _ : Fin s ↪ V ↦ (Fintype.card (Fin s ↪ V) : ℝ)⁻¹) isProbVec_unif
    (fun σ ↦ queryListTree
      ((Finset.univ : Finset (Fin s × Fin s)).toList.map fun p ↦ (σ p.1, σ p.2))
      fun x ↦ pred ((graphOfOracle x).comap σ))

lemma queryComplexity_denseGraphAlgOfSamplePred_le {V : Type u} [Fintype V] (s : ℕ)
    (hs : s ≤ Fintype.card V) (pred : SimpleGraph (Fin s) → Bool) :
    (denseGraphAlgOfSamplePred s hs pred).queryComplexity ≤ s ^ 2 := by
  classical
  have : Nonempty (Fin s ↪ V) := Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hs)
  unfold denseGraphAlgOfSamplePred
  refine DenseGraphAlg.queryComplexity_ofFintype_le isProbVec_unif fun σ ↦ ?_
  refine (depth_queryListTree_le _ _).trans ?_
  rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, sq]

lemma acceptProb_denseGraphAlgOfSamplePred {V : Type u} [Fintype V] (s : ℕ)
    (hs : s ≤ Fintype.card V) (pred : SimpleGraph (Fin s) → Bool) (G : SimpleGraph V) :
    (denseGraphAlgOfSamplePred s hs pred).acceptProb G =
      (Fintype.card (Fin s ↪ V) : ℝ)⁻¹ *
        ∑ σ : Fin s ↪ V, if pred (G.comap σ) = true then 1 else 0 := by
  classical
  have : Nonempty (Fin s ↪ V) := Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hs)
  unfold denseGraphAlgOfSamplePred; rw [DenseGraphAlg.acceptProb_ofFintype]
  have heval : ∀ σ : Fin s ↪ V,
      (queryListTree
        ((Finset.univ : Finset (Fin s × Fin s)).toList.map fun p ↦ (σ p.1, σ p.2))
        fun x ↦ pred ((graphOfOracle x).comap σ)).eval (adjOracle G) = pred (G.comap σ) := by
    intro σ
    have h1 := eval_queryListTree_of_eq_on
      ((Finset.univ : Finset (Fin s × Fin s)).toList.map fun p ↦ (σ p.1, σ p.2))
      (fun x ↦ pred ((graphOfOracle x).comap σ)) (adjOracle G) fun y hy ↦ by
        congr 1; ext i j; simp only [SimpleGraph.comap_adj, graphOfOracle]
        rw [hy _ (List.mem_map.mpr ⟨(i, j), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩),
          hy _ (List.mem_map.mpr ⟨(j, i), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)]
    rw [h1, graphOfOracle_adjOracle]
  simp_rw [heval]; rw [Finset.mul_sum]
  refine Finset.sum_congr (congr_arg (@Finset.univ _) (Subsingleton.elim _ _)) fun σ _ ↦ ?_
  split_ifs <;> simp

lemma acceptProb_denseGraphAlgOfSamplePred_eq_canon {V : Type u} [Fintype V] (s : ℕ)
    (hs : s ≤ Fintype.card V) (pred : SimpleGraph (Fin s) → Bool) (G : SimpleGraph V) :
    (denseGraphAlgOfSamplePred s hs pred).acceptProb G =
      canonAcceptProb (fun F ↦ if pred F = true then 1 else 0) G := by
  classical
  rw [acceptProb_denseGraphAlgOfSamplePred, canonAcceptProb_eq_avg_emb]

end SamplePred

end PaperLib.QueryComplexity

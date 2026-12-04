module

public import PaperLib.Optimization.GameTheory.CoreFoundations.NashCorrelatedPotential
public import PaperLib.Optimization.GameTheory.CooperativeCore
public import PaperLib.Optimization.GameTheory.ShapleyValue
public import PaperLib.Probability.MarkovGame.Basic

import PaperLib.Optimization.GameTheory.CooperativeGame
import PaperLib.Optimization.GameTheory.PotentialGame
import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.LinearProgramming.StrongDuality
import PaperLib.Probability.MarkovGame.CesaroLimit
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Correlated Equilibria, Bondareva–Shapley Core, and Shapley Stochastic Games

This module develops four pillars of finite game theory under standard Lean axioms, building
directly on the canonical carriers in `NashCorrelatedPotential`, `CooperativeCore`, `ShapleyValue`,
and `MarkovGame.Basic`:

1. **Hart–Schmeidler LP-Duality Correlated Equilibrium Existence & Exact Potential Games**:
   `IsCorrelatedEquilibrium` (transparent abbreviation of
   `Optimization.GameTheory.Equilibrium.IsCorrelatedEquilibrium`), Hart–Schmeidler's (1989)
   Brouwer-free existence via `Matrix.farkas_homogeneous` and `ProbabilityTheory.cesaroLimitMatrix`,
   and `exactPotentialGame_pureNash_and_finiteImprovementProperty`.
2. **Shapley Value Axioms, Bondareva–Shapley Core Theorem, and Convex TU Games**:
   `IsBalancedWeights`, `IsBalanced`, additive-only `shapleyValue_uniqueFourAxioms` on grounded
   games `CooperativeGame.IsGrounded` via `GameTheory.harsanyiDividend`,
   `bondarevaShapley_nonemptyCore_iff_balanced` via LP strong duality on `CooperativeGame.coreSet`,
   and `shapleyConvexGame_shapleyValue_mem_core`.
3. **Shapley's Discounted Two-Player Zero-Sum Markov Stochastic Games**:
   `DiscountedMarkovGame`, `stageMatrix`, `shapleyBellmanOp`, Blackwell contraction
   (`contractingWith_shapleyBellmanOp`), `shapleyMarkovGame_bellmanMinimax_uniqueValue`, and
   `shapleyMarkovGame_discountedPolicy_saddlePoint`.
4. **Non-Vacuity and Sharpness Witnesses**:
   Chicken correlated equilibrium vs. product/point-mass witnesses, coordination potential game,
   convex (`threePlayerConvexGame`) vs. balanced non-convex (`GameTheory.gloveGameFinThree`) vs.
   unbalanced (`CooperativeGame.majorityGame3`) TU games, and a two-state discounted Markov game
   with value `(3, 5)`.
-/

namespace Optimization.ShapleyArrowBandits

public section

open Optimization.GameTheory.Equilibrium
  (FiniteNormalFormGame IsPureNashEquilibrium IsMixedNashEquilibrium ExactPotentialGame)

/-! ### 1. Aumann correlated equilibria, Hart–Schmeidler LP duality, and potential games -/

section CorrelatedEquilibrium

/-- Canonical **Aumann correlated equilibrium** predicate imported from
`Optimization.GameTheory.Equilibrium.IsCorrelatedEquilibrium`. -/
abbrev IsCorrelatedEquilibrium {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (G : FiniteNormalFormGame ι A) (μ : Convexity.StdSimplex ℝ (∀ j, A j)) : Prop :=
  Optimization.GameTheory.Equilibrium.IsCorrelatedEquilibrium G μ

/-! #### Hart–Schmeidler (1989) Brouwer-free existence via LP duality and Markov chains -/

private noncomputable def lazySwitchMatrix {B : Type*} [Fintype B] [DecidableEq B]
    (y : B → B → ℝ) : Matrix B B ℝ :=
  let M : ℝ := 1 + ∑ b : B, ∑ c : B, y b c
  Matrix.of fun b c ↦ if b = c then 1 - (∑ d ∈ Finset.univ.erase b, y b d) / M else y b c / M

private lemma one_add_sum_sum_pos {B : Type*} [Fintype B] {y : B → B → ℝ}
    (hy : ∀ b c, 0 ≤ y b c) : 0 < 1 + ∑ b : B, ∑ c : B, y b c :=
  add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦ hy b c)

private lemma isStochasticMatrix_lazySwitchMatrix {B : Type*} [Fintype B] [DecidableEq B]
    {y : B → B → ℝ} (hy : ∀ b c, 0 ≤ y b c) :
    ProbabilityTheory.IsStochasticMatrix (lazySwitchMatrix y) := by
  set M : ℝ := 1 + ∑ b : B, ∑ c : B, y b c
  have hM : 0 < M := one_add_sum_sum_pos hy
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun b c ↦ ?_, fun b ↦ ?_⟩
  · dsimp only [lazySwitchMatrix, Matrix.of_apply]; split_ifs with hbc
    · have hrow : ∑ d ∈ Finset.univ.erase b, y b d ≤ ∑ b' : B, ∑ d : B, y b' d :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun d _ _ ↦ hy b d).trans (Finset.single_le_sum (f := fun b' ↦ ∑ d : B, y b' d)
            (fun b' _ ↦ Finset.sum_nonneg fun d _ ↦ hy b' d) (Finset.mem_univ b))
      exact sub_nonneg.mpr ((div_le_one hM).mpr (by dsimp only [M]; linarith))
    · exact div_nonneg (hy b c) hM.le
  · rw [← Finset.add_sum_erase Finset.univ (fun c ↦ lazySwitchMatrix y b c) (Finset.mem_univ b)]
    have hdiag : lazySwitchMatrix y b b = 1 - (∑ d ∈ Finset.univ.erase b, y b d) / M := by
      simp [lazySwitchMatrix, M]
    have hoff : ∑ c ∈ Finset.univ.erase b, lazySwitchMatrix y b c =
        (∑ c ∈ Finset.univ.erase b, y b c) / M := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun c hc ↦ by
        simp [lazySwitchMatrix, M, (Finset.ne_of_mem_erase hc).symm]
    rw [hdiag, hoff]; ring

private noncomputable def stationaryRowDist {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    (y : B → B → ℝ) (hy : ∀ b c, 0 ≤ y b c) : Convexity.StdSimplex ℝ B :=
  { weights := Finsupp.equivFunOnFinite.symm
      (fun b ↦ ProbabilityTheory.cesaroLimitMatrix (lazySwitchMatrix y) (Classical.arbitrary B) b)
    nonneg := fun b ↦ (ProbabilityTheory.isStochasticMatrix_cesaroLimitMatrix
      (isStochasticMatrix_lazySwitchMatrix hy)).nonneg (Classical.arbitrary B) b
    total := by
      classical
      rw [Finsupp.sum_fintype _ _ (by simp)]
      exact (ProbabilityTheory.isStochasticMatrix_cesaroLimitMatrix
        (isStochasticMatrix_lazySwitchMatrix hy)).row_sum (Classical.arbitrary B) }

private lemma stationaryRowDist_balance {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    (y : B → B → ℝ) (hy : ∀ b c, 0 ≤ y b c) (c : B) :
    ∑ b : B, (stationaryRowDist y hy).weights b * y b c =
      (stationaryRowDist y hy).weights c * ∑ d : B, y c d := by
  let Q := lazySwitchMatrix y; let P := ProbabilityTheory.cesaroLimitMatrix Q
  let b₀ : B := Classical.arbitrary B; let M : ℝ := 1 + ∑ b : B, ∑ d : B, y b d
  have hM : 0 < M := one_add_sum_sum_pos hy
  have hmul : P b₀ c * Q c c + ∑ b ∈ Finset.univ.erase c, P b₀ b * Q b c = P b₀ c := by
    have h0 := congrFun (congrFun (ProbabilityTheory.cesaroLimitMatrix_mul
      (isStochasticMatrix_lazySwitchMatrix hy)) b₀) c
    rwa [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)] at h0
  have hsum_off : ∑ b ∈ Finset.univ.erase c, P b₀ b * Q b c =
      (∑ b ∈ Finset.univ.erase c, P b₀ b * y b c) / M := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun b hb ↦ by
      simp [Q, lazySwitchMatrix, M, Finset.ne_of_mem_erase hb, mul_div_assoc]
  rw [show Q c c = 1 - (∑ d ∈ Finset.univ.erase c, y c d) / M by simp [Q, lazySwitchMatrix, M],
    hsum_off] at hmul
  have herase : ∑ b ∈ Finset.univ.erase c, P b₀ b * y b c =
      P b₀ c * ∑ d ∈ Finset.univ.erase c, y c d := by
    refine mul_right_cancel₀ (inv_ne_zero hM.ne') ?_
    simp only [← div_eq_mul_inv]; linarith [show P b₀ c * (1 - (∑ d ∈ Finset.univ.erase c, y c d)
      / M) = P b₀ c - (P b₀ c * ∑ d ∈ Finset.univ.erase c, y c d) / M by ring]
  change ∑ b : B, P b₀ b * y b c = P b₀ c * ∑ d : B, y c d
  rw [← Finset.add_sum_erase Finset.univ (fun b ↦ P b₀ b * y b c) (Finset.mem_univ c),
    ← Finset.add_sum_erase Finset.univ (fun d ↦ y c d) (Finset.mem_univ c), mul_add, herase]

private lemma sum_filter_productStdSimplex_update_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    (u : (∀ j, A j) → ℝ) (σ : ∀ j, Convexity.StdSimplex ℝ (A j)) (i : ι) (b c : A i) :
    (∑ a : (∀ j, A j) with a i = b,
        (_root_.GameTheory.productStdSimplex σ).weights a * u (Function.update a i c)) =
      (σ i).weights b * ∑ a' : (∀ j, A j) with a' i = c,
        (∏ j ∈ Finset.univ.erase i, (σ j).weights (a' j)) * u a' := by
  rw [Finset.mul_sum]
  refine Finset.sum_nbij (fun a ↦ Function.update a i c)
    (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self i c a⟩)
    (fun a₁ ha₁ a₂ ha₂ heq ↦ by
      ext j; by_cases hj : j = i
      · rw [hj, (Finset.mem_filter.mp ha₁).2, (Finset.mem_filter.mp ha₂).2]
      · simpa [hj] using congrFun heq j)
    (fun a' ha' ↦ ⟨Function.update a' i b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Function.update_self i b a'⟩,
      by simp [(Finset.mem_filter.mp ha').2]⟩)
    fun a ha ↦ ?_
  rw [_root_.GameTheory.weights_productStdSimplex_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    (Finset.mem_filter.mp ha).2, mul_assoc]
  congr 2; exact Finset.prod_congr rfl fun j hj ↦ by
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma productStdSimplex_stationary_vanish {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)] [∀ j, DecidableEq (A j)]
    (G : FiniteNormalFormGame ι A) {z : (Σ i : ι, A i × A i) → ℝ} (hz : ∀ k, 0 ≤ z k) :
    let σ : ∀ i, Convexity.StdSimplex ℝ (A i) :=
      fun i ↦ stationaryRowDist (fun b c ↦ z ⟨i, b, c⟩) (fun b c ↦ hz ⟨i, b, c⟩)
    ∑ a : (∀ j, A j), (_root_.GameTheory.productStdSimplex σ).weights a *
      ∑ k : (Σ i : ι, A i × A i), z k *
        (if a k.1 = k.2.1 then G.payoff k.1 (Function.update a k.1 k.2.2) - G.payoff k.1 a else 0)
      = 0 := by
  intro σ; set μ := _root_.GameTheory.productStdSimplex σ
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [Fintype.sum_prod_type]
  let E : A i → ℝ := fun c ↦ ∑ a' : (∀ j, A j) with a' i = c,
    (∏ j ∈ Finset.univ.erase i, (σ j).weights (a' j)) * G.payoff i a'
  have hterm (b c : A i) : ∑ a, μ.weights a * (z ⟨i, b, c⟩ * if a i = b then
      G.payoff i (Function.update a i c) - G.payoff i a else 0) =
      ((σ i).weights b * z ⟨i, b, c⟩) * E c - ((σ i).weights b * z ⟨i, b, c⟩) * E b := by
    have hfilt : (∑ a, μ.weights a * (z ⟨i, b, c⟩ * if a i = b then
        G.payoff i (Function.update a i c) - G.payoff i a else 0)) =
        z ⟨i, b, c⟩ * ∑ a with a i = b,
          (μ.weights a * G.payoff i (Function.update a i c) - μ.weights a * G.payoff i a) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> ring
    have hupd : (∑ a with a i = b, μ.weights a * G.payoff i a) =
        ∑ a with a i = b, μ.weights a * G.payoff i (Function.update a i b) :=
      Finset.sum_congr rfl fun a ha ↦ by rw [← (Finset.mem_filter.mp ha).2, Function.update_eq_self]
    rw [hfilt, Finset.sum_sub_distrib, sum_filter_productStdSimplex_update_eq (G.payoff i) σ i b c,
      hupd, sum_filter_productStdSimplex_update_eq (G.payoff i) σ i b b]
    dsimp only [E]; ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_mul,
    stationaryRowDist_balance (fun b c ↦ z ⟨i, b, c⟩) (fun b c ↦ hz ⟨i, b, c⟩) c,
    ← Finset.sum_mul]
  congr 1; exact Finset.mul_sum _ _ _

open scoped Matrix in
/-- **Hart–Schmeidler (1989) Correlated Equilibrium Existence Theorem via LP Duality (without
Brouwer)**: every finite normal-form game with nonempty action sets admits a correlated equilibrium
via `Matrix.farkas_homogeneous` and `ProbabilityTheory.cesaroLimitMatrix`. -/
theorem exists_isCorrelatedEquilibrium_via_farkas {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (G : FiniteNormalFormGame ι A) :
    ∃ μ : Convexity.StdSimplex ℝ (∀ j, A j), IsCorrelatedEquilibrium G μ := by
  classical
  let K := Σ i : ι, A i × A i
  let Δ : K → (∀ j, A j) → ℝ := fun k a ↦
    if a k.1 = k.2.1 then G.payoff k.1 (Function.update a k.1 k.2.2) - G.payoff k.1 a else 0
  let M : Matrix ((∀ j, A j) ⊕ K) (Unit ⊕ K) ℝ := Matrix.of fun r s ↦ match r, s with
    | Sum.inl _, Sum.inl () => 1 | Sum.inl a, Sum.inr k => Δ k a
    | Sum.inr _, Sum.inl () => 0 | Sum.inr k, Sum.inr k' => if k = k' then 1 else 0
  let rhs : Unit ⊕ K → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have hdual : ∀ x : Unit ⊕ K → ℝ, M *ᵥ x ≤ 0 → rhs ⬝ᵥ x ≤ 0 := by
    intro x hx; let α : ℝ := x (Sum.inl ()); let z : K → ℝ := fun k ↦ -x (Sum.inr k)
    have hz : ∀ k : K, 0 ≤ z k := fun k ↦ by
      have hk := hx (Sum.inr k)
      simp only [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
        Fintype.sum_unique, zero_mul, zero_add, ite_mul, one_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hk
      exact neg_nonneg.mpr hk
    let σ := fun i ↦ stationaryRowDist (fun b c ↦ z ⟨i, b, c⟩) (fun b c ↦ hz ⟨i, b, c⟩)
    let μ := _root_.GameTheory.productStdSimplex σ
    have ha_le (a : ∀ j, A j) : α ≤ ∑ k : K, z k * Δ k a := by
      have ha := hx (Sum.inl a)
      simp only [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply,
        Fintype.sum_unique, one_mul, Pi.zero_apply] at ha
      have hneg : ∑ k : K, Δ k a * x (Sum.inr k) = -∑ k : K, z k * Δ k a := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [z]; ring
      rw [hneg] at ha; linarith
    have hsum_le : α ≤ 0 := calc
      α = ∑ a, μ.weights a * α := by rw [← Finset.sum_mul, μ.total_of_fintype, one_mul]
      _ ≤ ∑ a, μ.weights a * ∑ k, z k * Δ k a :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (ha_le a) (μ.weights_nonneg a)
      _ = 0 := productStdSimplex_stationary_vanish G hz
    simpa [rhs, α, dotProduct, Fintype.sum_sum_type] using hsum_le
  obtain ⟨u, hu_nn, hu_eq⟩ := (Matrix.farkas_homogeneous M rhs).mpr hdual
  have hw_sum : ∑ a : (∀ j, A j), u (Sum.inl a) = 1 := by
    simpa [M, rhs, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type] using
      congrFun hu_eq (Sum.inl ())
  obtain ⟨μ, hμw⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨fun a ↦ hu_nn (Sum.inl a), hw_sum⟩
  refine ⟨μ, Optimization.GameTheory.Equilibrium.isCorrelatedEquilibrium_iff_pairwise.mpr
    fun i b c ↦ ?_⟩
  have hk := congrFun hu_eq (Sum.inr ⟨i, b, c⟩)
  simp only [M, rhs, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Sum.elim_inr] at hk
  have hdev_eq : (∑ a : (∀ j, A j), Δ ⟨i, b, c⟩ a * u (Sum.inl a)) = ∑ a : (∀ j, A j) with
      a i = b, μ.weights a * (G.payoff i (Function.update a i c) - G.payoff i a) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [Δ]; rw [← congrFun hμw a]; split_ifs <;> ring
  have hs_nn : 0 ≤ u (Sum.inr ⟨i, b, c⟩) := hu_nn _
  rw [hdev_eq] at hk; linarith

end CorrelatedEquilibrium

/-! #### Monderer–Shapley exact potential games -/

section PotentialGames

/-- **Monderer–Shapley Pure Nash & Finite Improvement Property Theorem**: every finite exact
potential game has a pure Nash equilibrium, no better-response cycles, and every improvement path
has length `< Fintype.card (∀ j, A j)`. -/
theorem exactPotentialGame_pureNash_and_finiteImprovementProperty
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)] (P : ExactPotentialGame ι A) :
    (∃ a : ∀ j, A j, IsPureNashEquilibrium P.game a) ∧
    (∀ a : ∀ j, A j,
      ¬ Relation.TransGen (_root_.GameTheory.BetterResponseStepOn (fun _ ↦ Set.univ) P.game.payoff)
        a a) ∧
    (∀ {m : ℕ} {path : Fin (m + 1) → ∀ j, A j},
      _root_.GameTheory.IsImprovementPathOn (fun _ ↦ Set.univ) P.game.payoff path →
        m < Fintype.card (∀ j, A j)) := by
  have hord : _root_.GameTheory.IsOrdinalPotentialOn (fun _ ↦ Set.univ) P.game.payoff P.potential :=
    (P.isExactPotential.isExactPotentialOn (fun _ ↦ Set.univ)).isOrdinalPotentialOn
  refine ⟨P.exists_isPureNashEquilibrium,
    fun a ↦ hord.not_transGen_betterResponseStepOn_self a, fun {m} {path} hpath ↦ ?_⟩
  have hfin : (Set.pi Set.univ fun j : ι ↦ (Set.univ : Set (A j))).Finite := Set.toFinite _
  have hlt := hord.improvementPath_length_lt hfin hpath
  have hcard : hfin.toFinset.card = Fintype.card (∀ j, A j) := by
    rw [show hfin.toFinset = Finset.univ by ext a; simp]; rfl
  omega

end PotentialGames

/-! ### 2. Shapley value axioms, Bondareva–Shapley core theorem, and convex TU games -/

section CooperativeShapleyAndCore

private def unanimityFinsetGame {ι : Type*} [DecidableEq ι] (T S : Finset ι) : ℝ :=
  if T ⊆ S then 1 else 0

private lemma val_eq_sum_harsanyiDividend_priv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Finset ι → ℝ) (hv : CooperativeGame.IsGrounded v) (S : Finset ι) :
    v S = ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ T.Nonempty),
      _root_.GameTheory.harsanyiDividend v T * unanimityFinsetGame T S := by
  have hv0 : v ∅ = 0 := CooperativeGame.isGrounded_iff.mp hv
  have hsum : ∑ T ∈ S.powerset, _root_.GameTheory.harsanyiDividend v T = v S := by
    classical
    simp_rw [_root_.GameTheory.harsanyiDividend_def]
    have hsub (T : Finset ι) (hT : T ∈ S.powerset) : S.powerset.filter (· ⊆ T) = T.powerset := by
      ext R; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨And.right, fun hRT ↦ ⟨hRT.trans (Finset.mem_powerset.mp hT), hRT⟩⟩
    have hpair : ∑ T ∈ S.powerset, ∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * v R =
        ∑ R ∈ S.powerset, v R * ∑ T ∈ S.powerset.filter (R ⊆ ·),
          (-1 : ℝ) ^ (T.card - R.card) := by
      rw [Finset.sum_congr rfl fun T hT ↦ by rw [← hsub T hT, Finset.sum_filter], Finset.sum_comm]
      exact Finset.sum_congr rfl fun R _ ↦ by
        rw [← Finset.sum_filter, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hinner : ∀ R ∈ S.powerset, ∑ T ∈ S.powerset.filter (R ⊆ ·), (-1 : ℝ) ^ (T.card - R.card) =
        if R = S then 1 else 0 := fun R hR ↦ by
      have hRS0 := Finset.mem_powerset.mp hR
      have hbij : ∑ T ∈ S.powerset.filter (R ⊆ ·), (-1 : ℝ) ^ (T.card - R.card) =
          ∑ U ∈ (S \ R).powerset, (-1 : ℝ) ^ U.card := by
        symm; refine Finset.sum_bij (fun U _ ↦ R ∪ U)
          (fun U hU ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.union_subset hRS0 ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset)),
            Finset.subset_union_left⟩)
          (fun U₁ hU₁ U₂ hU₂ heq ↦ by
            simpa [Finset.union_sdiff_cancel_left (Finset.disjoint_sdiff.mono_right
              (Finset.mem_powerset.mp hU₁)), Finset.union_sdiff_cancel_left
              (Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU₂))] using
              congrArg (· \ R) heq)
          (fun T hT ↦ ⟨T \ R, Finset.mem_powerset.mpr
            (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
              le_rfl),
            Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT).2⟩)
          fun U hU ↦ by rw [Finset.card_union_of_disjoint
            (Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hU)),
            Nat.add_sub_cancel_left]
      have hpow : ∑ U ∈ (S \ R).powerset, (-1 : ℝ) ^ U.card =
          if (S \ R).card = 0 then 1 else 0 := by
        rw [Finset.sum_powerset_apply_card]
        have h : ∑ i ∈ Finset.range ((S \ R).card + 1),
            (S \ R).card.choose i • (-1 : ℝ) ^ i = (-1 + 1 : ℝ) ^ (S \ R).card := by
          rw [add_pow]; exact Finset.sum_congr rfl fun i _ ↦ by
            rw [nsmul_eq_mul, one_pow, mul_one, mul_comm]
        rw [h, neg_add_cancel]; by_cases h0 : (S \ R).card = 0 <;> simp [h0]
      rw [hbij, hpow]
      by_cases hRS : R = S
      · subst hRS; simp
      · simp [show (S \ R).card ≠ 0 by
          rw [ne_eq, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
          exact fun hSR ↦ hRS (hRS0.antisymm hSR), hRS]
    rw [hpair, show ∑ R ∈ S.powerset, v R * ∑ T ∈ S.powerset.filter (R ⊆ ·),
        (-1 : ℝ) ^ (T.card - R.card) = ∑ R ∈ S.powerset, if R = S then v R else 0 from
      Finset.sum_congr rfl fun R hR ↦ by rw [hinner R hR]; split_ifs <;> ring]
    simp
  have hsub : (Finset.univ.filter (fun T : Finset ι ↦ T.Nonempty)).filter (· ⊆ S) =
      S.powerset.filter Finset.Nonempty := by
    ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset, and_comm]
  rw [show (∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ T.Nonempty),
        _root_.GameTheory.harsanyiDividend v T * unanimityFinsetGame T S) =
      ∑ T ∈ S.powerset.filter Finset.Nonempty, _root_.GameTheory.harsanyiDividend v T by
    rw [Finset.sum_congr rfl fun T _ ↦ show _root_.GameTheory.harsanyiDividend v T *
        unanimityFinsetGame T S =
        if T ⊆ S then _root_.GameTheory.harsanyiDividend v T else 0 by
      dsimp [unanimityFinsetGame]; split_ifs <;> ring, ← Finset.sum_filter, hsub]]
  rw [← hsum, ← Finset.sum_filter_add_sum_filter_not S.powerset Finset.Nonempty,
    show ∑ T ∈ S.powerset.filter (fun T ↦ ¬ T.Nonempty),
        _root_.GameTheory.harsanyiDividend v T = 0 from
      Finset.sum_eq_zero fun T hT ↦ by
        rw [Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hT).2,
          _root_.GameTheory.harsanyiDividend_empty, hv0],
    add_zero]

section ShapleyCoreFintype
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma apply_smul_unanimity_of_axioms
    (Φ : (Finset ι → ℝ) → (ι → ℝ))
    (heff : ∀ v : Finset ι → ℝ, CooperativeGame.IsGrounded v → ∑ i : ι, Φ v i = v Finset.univ)
    (hsym : ∀ (v : Finset ι → ℝ) (i j : ι), CooperativeGame.IsGrounded v →
      (∀ S : Finset ι, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) → Φ v i = Φ v j)
    (hnull : ∀ (v : Finset ι → ℝ) (i : ι), CooperativeGame.IsGrounded v →
      (∀ S : Finset ι, i ∉ S → v (insert i S) = v S) → Φ v i = 0)
    (c : ℝ) {T : Finset ι} (hT : T.Nonempty) (i : ι) :
    Φ (fun S ↦ c * unanimityFinsetGame T S) i = if i ∈ T then c / (T.card : ℝ) else 0 := by
  let g : Finset ι → ℝ := fun S ↦ c * unanimityFinsetGame T S
  have hg : CooperativeGame.IsGrounded g := by
    rw [CooperativeGame.isGrounded_iff]
    simp [g, unanimityFinsetGame, hT.ne_empty]
  have hout : ∀ j ∉ T, Φ g j = 0 := fun j hjT ↦ hnull g j hg fun S _ ↦ by
    have hiff : T ⊆ insert j S ↔ T ⊆ S :=
      ⟨fun h x hx ↦ (Finset.mem_insert.mp (h hx)).elim (fun e ↦ (hjT (e ▸ hx)).elim) id,
       fun h ↦ h.trans (Finset.subset_insert j S)⟩
    by_cases hTS : T ⊆ S <;> simp [g, unanimityFinsetGame, hTS, hiff]
  have hin_eq : ∀ j ∈ T, ∀ k ∈ T, Φ g j = Φ g k := fun j hjT k hkT ↦
    hsym g j k hg fun S hjS hkS ↦ by
      by_cases hjk : j = k
      · subst hjk; rfl
      · simp [g, unanimityFinsetGame,
          show ¬ T ⊆ insert j S from fun h ↦
            (Finset.mem_insert.mp (h hkT)).elim (hjk ·.symm) hkS,
          show ¬ T ⊆ insert k S from fun h ↦ (Finset.mem_insert.mp (h hjT)).elim hjk hjS]
  by_cases hiT : i ∈ T
  · have hsum_univ : ∑ j : ι, Φ g j = c := by
      simpa [g, unanimityFinsetGame, Finset.subset_univ T] using heff g hg
    have hsum_split : ∑ j : ι, Φ g j = (T.card : ℝ) * Φ g i := by
      rw [← Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ hout j hj,
        Finset.sum_congr rfl fun j hj ↦ hin_eq j hj i hiT, Finset.sum_const, nsmul_eq_mul]
    simp only [hiT, ↓reduceIte]; rw [eq_div_iff (Nat.cast_ne_zero.mpr hT.card_pos.ne')]; linarith
  · simp only [hiT, ↓reduceIte]; exact hout i hiT

private lemma grounded_axioms_eq_sum_harsanyiDividend
    (Φ : (Finset ι → ℝ) → (ι → ℝ))
    (heff : ∀ v : Finset ι → ℝ, CooperativeGame.IsGrounded v → ∑ i : ι, Φ v i = v Finset.univ)
    (hsym : ∀ (v : Finset ι → ℝ) (i j : ι), CooperativeGame.IsGrounded v →
      (∀ S : Finset ι, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) → Φ v i = Φ v j)
    (hnull : ∀ (v : Finset ι → ℝ) (i : ι), CooperativeGame.IsGrounded v →
      (∀ S : Finset ι, i ∉ S → v (insert i S) = v S) → Φ v i = 0)
    (hadd : ∀ u w : Finset ι → ℝ, CooperativeGame.IsGrounded u → CooperativeGame.IsGrounded w →
      Φ (u + w) = Φ u + Φ w)
    {v : Finset ι → ℝ} (hv : CooperativeGame.IsGrounded v) (i : ι) :
    Φ v i = ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ i ∈ T),
      _root_.GameTheory.harsanyiDividend v T / (T.card : ℝ) := by
  have hsum : ∀ (F : Finset (Finset ι)) (f : Finset ι → Finset ι → ℝ),
      (∀ T ∈ F, CooperativeGame.IsGrounded (f T)) →
      ∀ (w : Finset ι → ℝ), CooperativeGame.IsGrounded w → (∀ S, w S = ∑ T ∈ F, f T S) →
      Φ w = ∑ T ∈ F, Φ (f T) := fun F ↦ by
    induction F using Finset.induction_on with
    | empty =>
      intro f _ w _ hw; obtain rfl : w = 0 := funext fun S ↦ by simpa using hw S
      rw [Finset.sum_empty]; exact funext fun j ↦
        hnull 0 j CooperativeGame.isGrounded_zero fun _ _ ↦ rfl
    | insert A B hAB ih =>
      intro f hf w _ hw
      let wB : Finset ι → ℝ := fun S ↦ ∑ T ∈ B, f T S
      have hwB : CooperativeGame.IsGrounded wB := by
        rw [CooperativeGame.isGrounded_iff]
        exact Finset.sum_eq_zero fun T hT ↦ CooperativeGame.isGrounded_iff.mp
          (hf T (Finset.mem_insert_of_mem hT))
      have hA : CooperativeGame.IsGrounded (f A) := hf A (Finset.mem_insert_self A B)
      have hw_eq : w = f A + wB := funext fun S ↦ by rw [hw S, Finset.sum_insert hAB]; rfl
      rw [hw_eq, hadd (f A) wB hA hwB, ih f (fun T hT ↦ hf T (Finset.mem_insert_of_mem hT))
        wB hwB fun _ ↦ rfl, Finset.sum_insert hAB]
  let F : Finset (Finset ι) := Finset.univ.filter Finset.Nonempty
  let f : Finset ι → Finset ι → ℝ := fun T S ↦
    if T.Nonempty then _root_.GameTheory.harsanyiDividend v T * unanimityFinsetGame T S else 0
  have hf : ∀ T ∈ F, CooperativeGame.IsGrounded (f T) := fun T hT ↦ by
    have hne := (Finset.mem_filter.mp hT).2
    rw [CooperativeGame.isGrounded_iff]; simp [f, hne, unanimityFinsetGame, hne.ne_empty]
  have hΦv := congrFun (hsum F f hf v hv fun S ↦ by
    rw [val_eq_sum_harsanyiDividend_priv v hv S]
    exact Finset.sum_congr rfl fun T hT ↦ by simp [f, (Finset.mem_filter.mp hT).2]) i
  rw [Finset.sum_apply] at hΦv; rw [hΦv, Finset.sum_congr rfl fun T hT ↦ by
    have hne := (Finset.mem_filter.mp hT).2; simp only [f, hne, ↓reduceIte]
    exact apply_smul_unanimity_of_axioms Φ heff hsym hnull
      (_root_.GameTheory.harsanyiDividend v T) hne i,
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext T; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun hi ↦ ⟨⟨i, hi⟩, hi⟩⟩

/-- **Shapley's Axiomatic Characterization (1953)** on grounded TU games:
`CooperativeGame.shapleyValue` is the unique operator on grounded games satisfying Efficiency,
Symmetry, Null-Player, and Additivity (without assuming homogeneity). -/
theorem shapleyValue_uniqueFourAxioms :
    ((∀ v : Finset ι → ℝ, CooperativeGame.IsGrounded v →
        ∑ i : ι, CooperativeGame.shapleyValue v i = v Finset.univ) ∧
      (∀ (v : Finset ι → ℝ) (i j : ι),
        (∀ S : Finset ι, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) →
          CooperativeGame.shapleyValue v i = CooperativeGame.shapleyValue v j) ∧
      (∀ (v : Finset ι → ℝ) (i : ι),
        (∀ S : Finset ι, i ∉ S → v (insert i S) = v S) →
          CooperativeGame.shapleyValue v i = 0) ∧
      (∀ u w : Finset ι → ℝ,
        CooperativeGame.shapleyValue (u + w) =
          CooperativeGame.shapleyValue u + CooperativeGame.shapleyValue w)) ∧
    (∀ Φ : (Finset ι → ℝ) → (ι → ℝ),
      (∀ v : Finset ι → ℝ, CooperativeGame.IsGrounded v → ∑ i : ι, Φ v i = v Finset.univ) →
      (∀ (v : Finset ι → ℝ) (i j : ι), CooperativeGame.IsGrounded v →
        (∀ S : Finset ι, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) →
          Φ v i = Φ v j) →
      (∀ (v : Finset ι → ℝ) (i : ι), CooperativeGame.IsGrounded v →
        (∀ S : Finset ι, i ∉ S → v (insert i S) = v S) → Φ v i = 0) →
      (∀ u w : Finset ι → ℝ, CooperativeGame.IsGrounded u → CooperativeGame.IsGrounded w →
        Φ (u + w) = Φ u + Φ w) →
      ∀ v : Finset ι → ℝ, CooperativeGame.IsGrounded v →
        Φ v = CooperativeGame.shapleyValue v) := by
  have heff : ∀ v : Finset ι → ℝ, CooperativeGame.IsGrounded v →
      ∑ i : ι, CooperativeGame.shapleyValue v i = v Finset.univ := fun v hv ↦ by
    simpa [CooperativeGame.isGrounded_iff.mp hv] using CooperativeGame.sum_shapleyValue_eq v
  refine ⟨⟨heff, fun _ _ _ h ↦ CooperativeGame.shapleyValue_eq_of_symmetric h,
      fun _ _ h ↦ CooperativeGame.shapleyValue_eq_zero_of_nullPlayer h,
      CooperativeGame.shapleyValue_add⟩, ?_⟩
  intro Φ hΦ_eff hΦ_sym hΦ_null hΦ_add v hv; ext i
  rw [grounded_axioms_eq_sum_harsanyiDividend Φ hΦ_eff hΦ_sym hΦ_null hΦ_add hv i,
    grounded_axioms_eq_sum_harsanyiDividend CooperativeGame.shapleyValue heff
      (fun _ _ _ _ h ↦ CooperativeGame.shapleyValue_eq_of_symmetric h)
      (fun _ _ _ h ↦ CooperativeGame.shapleyValue_eq_zero_of_nullPlayer h)
      (fun u w _ _ ↦ CooperativeGame.shapleyValue_add u w) hv i]

/-- Existential-uniqueness formulation of Shapley's four-axiom theorem on grounded TU games. -/
theorem existsUnique_shapleyValue_fourAxioms :
    ∃! Φ : {v : Finset ι → ℝ // CooperativeGame.IsGrounded v} → (ι → ℝ),
      (∀ v, ∑ i : ι, Φ v i = v.1 Finset.univ) ∧
      (∀ v (i j : ι), (∀ S : Finset ι, i ∉ S → j ∉ S → v.1 (insert i S) = v.1 (insert j S)) →
        Φ v i = Φ v j) ∧
      (∀ v (i : ι), (∀ S : Finset ι, i ∉ S → v.1 (insert i S) = v.1 S) → Φ v i = 0) ∧
      (∀ u w : {v : Finset ι → ℝ // CooperativeGame.IsGrounded v},
        Φ ⟨u.1 + w.1, u.2.add w.2⟩ = Φ u + Φ w) := by
  refine ⟨fun v ↦ CooperativeGame.shapleyValue v.1, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ⟨v, hv⟩; exact shapleyValue_uniqueFourAxioms.1.1 v hv
  · intro ⟨v, _⟩ i j h; exact shapleyValue_uniqueFourAxioms.1.2.1 v i j h
  · intro ⟨v, _⟩ i h; exact shapleyValue_uniqueFourAxioms.1.2.2.1 v i h
  · intro ⟨u, _⟩ ⟨w, _⟩; exact CooperativeGame.shapleyValue_add u w
  · intro Φ ⟨h1, h2, h3, h4⟩
    classical
    funext ⟨v, hv⟩
    let Φ' : (Finset ι → ℝ) → (ι → ℝ) := fun w ↦
      if hw : CooperativeGame.IsGrounded w then Φ ⟨w, hw⟩ else 0
    have hΦ' (w : Finset ι → ℝ) (hw : CooperativeGame.IsGrounded w) : Φ' w = Φ ⟨w, hw⟩ := by
      dsimp only [Φ']; split_ifs; rfl
    have hΦ'_eq := shapleyValue_uniqueFourAxioms.2 Φ'
      (fun w hw ↦ by rw [hΦ' w hw]; exact h1 ⟨w, hw⟩)
      (fun w i j hw hsym ↦ by rw [hΦ' w hw]; exact h2 ⟨w, hw⟩ i j hsym)
      (fun w i hw hnull ↦ by rw [hΦ' w hw]; exact h3 ⟨w, hw⟩ i hnull)
      (fun u w hu hw ↦ by rw [hΦ' _ (hu.add hw), hΦ' u hu, hΦ' w hw]; exact h4 ⟨u, hu⟩ ⟨w, hw⟩)
      v hv
    rwa [hΦ' v hv] at hΦ'_eq

/-- Balanced coalition weight system: `δ S ≥ 0` and `∑ S with i ∈ S, δ S = 1` for each `i`. -/
def IsBalancedWeights (δ : Finset ι → ℝ) : Prop :=
  (∀ S : Finset ι, 0 ≤ δ S) ∧ ∀ i : ι, ∑ S : Finset ι with i ∈ S, δ S = 1

/-- Definitional equality for `IsBalancedWeights`. -/
theorem isBalancedWeights_def (δ : Finset ι → ℝ) :
    IsBalancedWeights δ =
      ((∀ S : Finset ι, 0 ≤ δ S) ∧ ∀ i : ι, ∑ S : Finset ι with i ∈ S, δ S = 1) := by rfl

/-- Logical characterization of `IsBalancedWeights`. -/
@[simp, grind =]
theorem isBalancedWeights_iff {δ : Finset ι → ℝ} :
    IsBalancedWeights δ ↔
      (∀ S : Finset ι, 0 ≤ δ S) ∧ ∀ i : ι, ∑ S : Finset ι with i ∈ S, δ S = 1 := by rfl

/-- Balancedness of a TU game: `∑ S, δ S * v S ≤ v Finset.univ` for all balanced weights `δ`. -/
def IsBalanced (v : Finset ι → ℝ) : Prop :=
  ∀ δ : Finset ι → ℝ, IsBalancedWeights δ → ∑ S : Finset ι, δ S * v S ≤ v Finset.univ

/-- Definitional equality for `IsBalanced`. -/
theorem isBalanced_def (v : Finset ι → ℝ) :
    IsBalanced v =
      (∀ δ : Finset ι → ℝ, IsBalancedWeights δ →
        ∑ S : Finset ι, δ S * v S ≤ v Finset.univ) := by rfl

/-- Logical characterization of `IsBalanced`. -/
@[simp, grind =]
theorem isBalanced_iff {v : Finset ι → ℝ} :
    IsBalanced v ↔
      ∀ δ : Finset ι → ℝ, IsBalancedWeights δ →
        ∑ S : Finset ι, δ S * v S ≤ v Finset.univ := by rfl

open scoped Matrix in
/-- **Bondareva–Shapley Theorem**: `(CooperativeGame.coreSet v).Nonempty ↔ IsBalanced v`
for every TU game `v : Finset ι → ℝ`. -/
theorem bondarevaShapley_nonemptyCore_iff_balanced (v : Finset ι → ℝ) :
    (CooperativeGame.coreSet v).Nonempty ↔ IsBalanced v := by
  let A : Matrix ι (Finset ι) ℝ := Matrix.of fun i S ↦ if i ∈ S then 1 else 0
  let b : ι → ℝ := fun _ ↦ 1; let c : Finset ι → ℝ := fun S ↦ -v S
  have hprimal (δ : Finset ι → ℝ) :
      LinearProgramming.IsPrimalFeasible A b δ ↔ IsBalancedWeights δ := by
    rw [LinearProgramming.isPrimalFeasible_iff, isBalancedWeights_iff, and_comm]
    refine and_congr Iff.rfl ⟨fun h i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
    · simpa [A, b, Matrix.mulVec, dotProduct, ← Finset.sum_filter] using congrFun h i
    · simpa [A, b, Matrix.mulVec, dotProduct, ← Finset.sum_filter] using h i
  have hdual (x : ι → ℝ) :
      LinearProgramming.IsDualFeasible A c (-x) ↔ ∀ S : Finset ι, v S ≤ ∑ i ∈ S, x i := by
    rw [LinearProgramming.isDualFeasible_iff]
    refine forall_congr' fun S ↦ ?_
    have hsum : (Aᵀ *ᵥ (-x)) S = -∑ i ∈ S, x i := by
      simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Pi.neg_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
      rw [show Finset.univ.filter (fun i : ι ↦ i ∈ S) = S by ext i; simp, Finset.sum_neg_distrib]
    rw [hsum, neg_le_neg_iff]
  have hcd (δ : Finset ι → ℝ) : c ⬝ᵥ δ = -∑ S, δ S * v S := by
    simp [c, dotProduct, mul_comm, Finset.sum_neg_distrib]
  constructor
  · rintro ⟨x, hx⟩ δ hδ; rw [CooperativeGame.mem_coreSet_iff_forall_finset] at hx
    have hwd := LinearProgramming.weak_duality ((hprimal δ).mpr hδ) ((hdual x).mpr hx.2)
    have hbx : b ⬝ᵥ (-x) = -v Finset.univ := by
      simp [b, dotProduct, Finset.sum_neg_distrib, hx.1]
    rw [hbx, hcd] at hwd; linarith
  · intro hbal
    have hfeas : ∃ δ, LinearProgramming.IsPrimalFeasible A b δ := by
      refine ⟨fun S ↦ if S = Finset.univ then 1 else 0,
        (hprimal _).mpr ⟨fun S ↦ by dsimp only; split_ifs <;> norm_num, fun i ↦ ?_⟩⟩
      rw [Finset.sum_eq_single Finset.univ]
      · simp
      · intro S _ hne; simp [hne]
      · intro hmem; exact (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ i⟩)).elim
    have hbound (δ) (hδ : LinearProgramming.IsPrimalFeasible A b δ) : -v Finset.univ ≤
        c ⬝ᵥ δ := by
      rw [hcd, neg_le_neg_iff]; exact hbal δ ((hprimal δ).mp hδ)
    obtain ⟨y, hy_dual, hy_le⟩ :=
      LinearProgramming.exists_isDualFeasible_le_dotProduct_of_forall_le hfeas hbound
    have hy_coal : ∀ S, v S ≤ ∑ i ∈ S, (-y) i := (hdual (-y)).mp (by simpa using hy_dual)
    have hsum_le : ∑ i, (-y) i ≤ v Finset.univ := by
      rw [show b ⬝ᵥ y = ∑ i, y i by simp [b, dotProduct]] at hy_le
      simpa [Finset.sum_neg_distrib] using neg_le_neg hy_le
    exact ⟨-y, CooperativeGame.mem_coreSet_iff_forall_finset.mpr
      ⟨le_antisymm hsum_le (hy_coal Finset.univ), hy_coal⟩⟩

/-- **Shapley–Ichiishi Core Theorem for Convex TU Games**: every marginal-worth vector and the
Shapley value of a grounded supermodular game `v` belong to `CooperativeGame.coreSet v`. -/
theorem shapleyConvexGame_shapleyValue_mem_core {v : Finset ι → ℝ}
    (hv : CooperativeGame.IsGrounded v) (hconv : CooperativeGame.IsSupermodularGame v) :
    (∀ σ : Fin (Fintype.card ι) ≃ ι,
      CooperativeGame.marginalVector v σ ∈ CooperativeGame.coreSet v) ∧
    CooperativeGame.shapleyValue v ∈ CooperativeGame.coreSet v := by
  have hmarg : ∀ σ, CooperativeGame.marginalVector v σ ∈ CooperativeGame.coreSet v := fun σ ↦
    CooperativeGame.marginalVector_mem_coreSet_of_isSupermodularGame hv hconv σ
  refine ⟨hmarg, CooperativeGame.mem_coreSet_iff_forall_finset.mpr
    ⟨shapleyValue_uniqueFourAxioms.1.1 v hv, fun S ↦ ?_⟩⟩
  simp_rw [CooperativeGame.shapleyValue_eq_avg_marginalVector, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hle : ∑ _σ : Fin (Fintype.card ι) ≃ ι, v S ≤
      ∑ σ : Fin (Fintype.card ι) ≃ ι, ∑ i ∈ S, CooperativeGame.marginalVector v σ i :=
    Finset.sum_le_sum fun σ _ ↦ (CooperativeGame.isInCore_iff.mpr (hmarg σ)).le_sum S
  have hcard : ∑ _σ : Fin (Fintype.card ι) ≃ ι, v S =
      ((Fintype.card ι).factorial : ℝ) * v S := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv (Fintype.equivFin ι).symm,
      Fintype.card_fin, nsmul_eq_mul]
  have hfac : (0 : ℝ) < ((Fintype.card ι).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hmul := mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hfac.le)
  rwa [hcard, ← mul_assoc, one_div_mul_cancel hfac.ne', one_mul] at hmul

/-- Every convex (supermodular) grounded TU game is balanced. -/
theorem isSupermodularGame_isBalanced {v : Finset ι → ℝ} (hv : CooperativeGame.IsGrounded v)
    (hconv : CooperativeGame.IsSupermodularGame v) : IsBalanced v :=
  (bondarevaShapley_nonemptyCore_iff_balanced v).mp
    ⟨CooperativeGame.shapleyValue v, (shapleyConvexGame_shapleyValue_mem_core hv hconv).2⟩

end ShapleyCoreFintype

end CooperativeShapleyAndCore

/-! ### 3. Shapley's discounted two-player zero-sum Markov stochastic games -/

section DiscountedMarkovGames

open scoped NNReal

/-- Finite discounted two-player zero-sum Markov stochastic game with `0 ≤ discount < 1`. -/
structure DiscountedMarkovGame (S A B : Type*) [Fintype S] where
  /-- Transition probability kernel `kernel s a b s'`. -/
  kernel : S → A → B → S → ℝ
  /-- Row-stochasticity of `(kernel s a b s')_{s, s'}` for all action pairs `(a, b)`. -/
  isKernel : ProbabilityTheory.IsMarkovGameKernel kernel
  /-- Stage payoff `payoff s a b` (player 0 minimizes, player 1 maximizes). -/
  payoff : S → A → B → ℝ
  /-- Discount factor `discount`. -/
  discount : ℝ
  /-- Nonnegativity of the discount factor. -/
  discount_nonneg : 0 ≤ discount
  /-- Strict upper bound `discount < 1`. -/
  discount_lt_one : discount < 1

section MarkovStage
variable {S A B : Type*} [Fintype S]

/-- Continuation stage payoff matrix `stageMatrix G v s`. -/
noncomputable def stageMatrix (G : DiscountedMarkovGame S A B) (v : S → ℝ) (s : S) (a : A)
    (b : B) : ℝ := G.payoff s a b + G.discount * ∑ s' : S, G.kernel s a b s' * v s'

/-- Definitional equality for `stageMatrix`. -/
theorem stageMatrix_def (G : DiscountedMarkovGame S A B) (v : S → ℝ) (s : S) :
    stageMatrix G v s =
      fun a b ↦ G.payoff s a b + G.discount * ∑ s' : S, G.kernel s a b s' * v s' := by rfl

/-- Entrywise evaluation formula for `stageMatrix`. -/
@[simp, grind =]
theorem stageMatrix_apply (G : DiscountedMarkovGame S A B) (v : S → ℝ) (s : S) (a : A)
    (b : B) :
    stageMatrix G v s a b = G.payoff s a b + G.discount * ∑ s' : S, G.kernel s a b s' * v s' := by
  rfl

private lemma stageMatrix_mono (G : DiscountedMarkovGame S A B) {v₁ v₂ : S → ℝ} (hv : v₁ ≤ v₂)
    (s : S) (a : A) (b : B) : stageMatrix G v₁ s a b ≤ stageMatrix G v₂ s a b := by
  simp only [stageMatrix_apply]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hv s') (G.isKernel.nonneg s a b s'))
    G.discount_nonneg) _

end MarkovStage

private lemma matrixBilinearPayoff_mono {A B : Type*} [Fintype A] [Fintype B]
    {M₁ M₂ : A → B → ℝ} (hM : ∀ a b, M₁ a b ≤ M₂ a b)
    (p : Convexity.StdSimplex ℝ A) (q : Convexity.StdSimplex ℝ B) :
    _root_.GameTheory.matrixBilinearPayoff M₁ p q ≤
      _root_.GameTheory.matrixBilinearPayoff M₂ p q := by
  simp only [_root_.GameTheory.matrixBilinearPayoff_apply]
  exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM a b) (p.weights_nonneg a)) (q.weights_nonneg b)

private lemma matrixBilinearPayoff_add_const {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℝ) (d : ℝ) (p : Convexity.StdSimplex ℝ A) (q : Convexity.StdSimplex ℝ B) :
    _root_.GameTheory.matrixBilinearPayoff (fun a b ↦ M a b + d) p q =
      _root_.GameTheory.matrixBilinearPayoff M p q + d := by
  simp only [_root_.GameTheory.matrixBilinearPayoff_apply, mul_add, add_mul,
    Finset.sum_add_distrib]
  congr 1
  have hinner : ∀ a : A, ∑ b : B, p.weights a * d * q.weights b = p.weights a * d := fun a ↦ by
    rw [← Finset.mul_sum, q.total_of_fintype, mul_one]
  simp_rw [hinner, ← Finset.sum_mul, p.total_of_fintype, one_mul]

section MarkovBellman
variable {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]

/-- **Shapley Bellman minimax operator** on state-value vectors `v : S → ℝ`. -/
noncomputable def shapleyBellmanOp (G : DiscountedMarkovGame S A B) (v : S → ℝ) (s : S) : ℝ :=
  _root_.GameTheory.minimaxValue Set.univ Set.univ
    (_root_.GameTheory.matrixBilinearPayoff (stageMatrix G v s))

/-- Definitional equality for `shapleyBellmanOp`. -/
theorem shapleyBellmanOp_def (G : DiscountedMarkovGame S A B) (v : S → ℝ) :
    shapleyBellmanOp G v = fun s ↦
      _root_.GameTheory.minimaxValue Set.univ Set.univ
        (_root_.GameTheory.matrixBilinearPayoff (stageMatrix G v s)) := by rfl

/-- Pointwise evaluation formula for `shapleyBellmanOp`. -/
@[simp, grind =]
theorem shapleyBellmanOp_apply (G : DiscountedMarkovGame S A B) (v : S → ℝ) (s : S) :
    shapleyBellmanOp G v s =
      _root_.GameTheory.minimaxValue Set.univ Set.univ
        (_root_.GameTheory.matrixBilinearPayoff (stageMatrix G v s)) := by rfl

variable [Nonempty A] [Nonempty B]

/-- Equality of minimax and maximin values for `shapleyBellmanOp G v s`. -/
theorem shapleyBellmanOp_eq_maximin (G : DiscountedMarkovGame S A B) (v : S → ℝ) (s : S) :
    shapleyBellmanOp G v s =
      _root_.GameTheory.maximinValue Set.univ Set.univ
        (_root_.GameTheory.matrixBilinearPayoff (stageMatrix G v s)) := by
  rw [shapleyBellmanOp_apply]; exact (_root_.GameTheory.vonNeumann_minimax (stageMatrix G v s)).symm

/-- **Monotonicity of `shapleyBellmanOp`**: `v₁ ≤ v₂` implies
`shapleyBellmanOp G v₁ ≤ shapleyBellmanOp G v₂`. -/
theorem shapleyBellmanOp_mono (G : DiscountedMarkovGame S A B) {v₁ v₂ : S → ℝ} (hv : v₁ ≤ v₂) :
    shapleyBellmanOp G v₁ ≤ shapleyBellmanOp G v₂ := by
  intro s
  obtain ⟨p₁, q₁, hs₁, -, hval₁⟩ :=
    _root_.GameTheory.exists_isSaddlePointOn_and_value_matrixBilinearPayoff (stageMatrix G v₁ s)
  obtain ⟨p₂, q₂, hs₂, -, hval₂⟩ :=
    _root_.GameTheory.exists_isSaddlePointOn_and_value_matrixBilinearPayoff (stageMatrix G v₂ s)
  rw [shapleyBellmanOp_apply, ← hval₁, shapleyBellmanOp_apply, ← hval₂]
  exact ((hs₁ p₂ (Set.mem_univ p₂) q₁ (Set.mem_univ q₁)).trans
    (matrixBilinearPayoff_mono (stageMatrix_mono G hv s) p₂ q₁)).trans
    (hs₂ p₂ (Set.mem_univ p₂) q₁ (Set.mem_univ q₁))

/-- **Constant-shift equivariance (discounting) of `shapleyBellmanOp`**. -/
theorem shapleyBellmanOp_add_const (G : DiscountedMarkovGame S A B) (v : S → ℝ) (c : ℝ) :
    shapleyBellmanOp G (v + fun _ ↦ c) = shapleyBellmanOp G v + fun _ ↦ G.discount * c := by
  ext s
  have hstage : stageMatrix G (v + fun _ ↦ c) s =
      fun a b ↦ stageMatrix G v s a b + G.discount * c := by
    ext a b; simp only [stageMatrix_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, G.isKernel.sum_eq_one s a b, one_mul]; ring
  obtain ⟨p, q, hs, -, hval⟩ :=
    _root_.GameTheory.exists_isSaddlePointOn_and_value_matrixBilinearPayoff (stageMatrix G v s)
  have hs_shift : IsSaddlePointOn Set.univ Set.univ
      (_root_.GameTheory.matrixBilinearPayoff (stageMatrix G (v + fun _ ↦ c) s)) p q :=
    fun p' _ q' _ ↦ by
      rw [hstage, matrixBilinearPayoff_add_const, matrixBilinearPayoff_add_const]
      exact add_le_add (hs p' (Set.mem_univ p') q' (Set.mem_univ q')) le_rfl
  have hval_shift :=
    (_root_.GameTheory.maximinValue_eq_matrixBilinearPayoff_of_isSaddlePointOn hs_shift).2
  rw [shapleyBellmanOp_apply, ← hval_shift, hstage, matrixBilinearPayoff_add_const,
    Pi.add_apply, shapleyBellmanOp_apply, ← hval]

/-- **Blackwell contraction theorem**: `shapleyBellmanOp G` is a `G.discount`-contraction. -/
theorem contractingWith_shapleyBellmanOp (G : DiscountedMarkovGame S A B) :
    ContractingWith ⟨G.discount, G.discount_nonneg⟩ (shapleyBellmanOp G) := by
  refine ⟨by exact_mod_cast G.discount_lt_one, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  refine (dist_pi_le_iff (mul_nonneg G.discount_nonneg dist_nonneg)).mpr fun s ↦ ?_
  have hbd : ∀ u, |v₁ u - v₂ u| ≤ dist v₁ v₂ := fun u ↦ by
    simpa only [Real.dist_eq] using dist_le_pi_dist v₁ v₂ u
  have hle1 : v₁ ≤ v₂ + fun _ ↦ dist v₁ v₂ := fun u ↦ by
    simp only [Pi.add_apply]; linarith [(abs_le.mp (hbd u)).2]
  have hle2 : v₂ ≤ v₁ + fun _ ↦ dist v₁ v₂ := fun u ↦ by
    simp only [Pi.add_apply]; linarith [(abs_le.mp (hbd u)).1]
  have hm1 := shapleyBellmanOp_mono G hle1 s
  have hm2 := shapleyBellmanOp_mono G hle2 s
  rw [shapleyBellmanOp_add_const, Pi.add_apply] at hm1 hm2
  rw [Real.dist_eq, abs_sub_le_iff]; exact ⟨by linarith, by linarith⟩

/-- **Shapley (1953) Discounted Markov Game Theorem**: existence and uniqueness of fixed-point
value `vStar`, geometric convergence of value iteration, and stationary stage saddle points. -/
theorem shapleyMarkovGame_bellmanMinimax_uniqueValue (G : DiscountedMarkovGame S A B) :
    ∃ vStar : S → ℝ,
      shapleyBellmanOp G vStar = vStar ∧
      (∀ v : S → ℝ, shapleyBellmanOp G v = v → v = vStar) ∧
      (∀ (v₀ : S → ℝ) (n : ℕ),
        ‖(shapleyBellmanOp G)^[n] v₀ - vStar‖ ≤
          G.discount ^ n / (1 - G.discount) * ‖shapleyBellmanOp G v₀ - v₀‖) ∧
      (∃ (σStar : S → Convexity.StdSimplex ℝ A) (τStar : S → Convexity.StdSimplex ℝ B),
        ∀ s : S,
          IsSaddlePointOn Set.univ Set.univ
            (_root_.GameTheory.matrixBilinearPayoff (stageMatrix G vStar s))
            (σStar s) (τStar s) ∧
          _root_.GameTheory.matrixBilinearPayoff (stageMatrix G vStar s) (σStar s) (τStar s) =
            vStar s) := by
  classical
  have hcw := contractingWith_shapleyBellmanOp G
  let vStar : S → ℝ := hcw.fixedPoint (shapleyBellmanOp G)
  have hfp : shapleyBellmanOp G vStar = vStar := hcw.fixedPoint_isFixedPt
  have hconv (v₀ : S → ℝ) (n : ℕ) : ‖(shapleyBellmanOp G)^[n] v₀ - vStar‖ ≤
      G.discount ^ n / (1 - G.discount) * ‖shapleyBellmanOp G v₀ - v₀‖ := by
    have hdist := hcw.apriori_dist_iterate_fixedPoint_le v₀ n
    rw [dist_eq_norm, dist_comm, dist_eq_norm] at hdist
    change _ ≤ ‖shapleyBellmanOp G v₀ - v₀‖ * G.discount ^ n / (1 - G.discount) at hdist
    exact hdist.trans_eq (by ring)
  have hsad (s : S) : ∃ p q, IsSaddlePointOn Set.univ Set.univ
      (_root_.GameTheory.matrixBilinearPayoff (stageMatrix G vStar s)) p q ∧
      _root_.GameTheory.matrixBilinearPayoff (stageMatrix G vStar s) p q = vStar s := by
    obtain ⟨p, q, hpq, -, hval⟩ :=
      _root_.GameTheory.exists_isSaddlePointOn_and_value_matrixBilinearPayoff
        (stageMatrix G vStar s)
    exact ⟨p, q, hpq, hval.trans (by simpa only [shapleyBellmanOp_apply] using congrFun hfp s)⟩
  choose σStar hσ using hsad; choose τStar hτ using hσ
  exact ⟨vStar, hfp, fun _ hv ↦ hcw.fixedPoint_unique hv, hconv, ⟨σStar, τStar, hτ⟩⟩

/-- Existential-uniqueness corollary for the fixed point of `shapleyBellmanOp G`. -/
theorem shapleyBellmanOp_existsUnique_fixedPoint (G : DiscountedMarkovGame S A B) :
    ∃! vStar : S → ℝ, shapleyBellmanOp G vStar = vStar := by
  obtain ⟨vStar, hfp, huniq, -, -⟩ := shapleyMarkovGame_bellmanMinimax_uniqueValue G
  exact ⟨vStar, hfp, huniq⟩

end MarkovBellman

/-- **Global Stationary Saddle-Point Optimality**: the unique fixed point `vStar` of
`shapleyBellmanOp G` is attained by global stationary stochastic saddle-point policies. -/
theorem shapleyMarkovGame_discountedPolicy_saddlePoint {S A B : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (G : DiscountedMarkovGame S A B) :
    ∃ (vStar : S → ℝ) (xStar : Matrix S A ℝ) (yStar : Matrix S B ℝ),
      shapleyBellmanOp G vStar = vStar ∧
      ProbabilityTheory.IsStochasticMatrix xStar ∧
      ProbabilityTheory.IsStochasticMatrix yStar ∧
      ProbabilityTheory.mgRegPolicyValue G.kernel G.payoff 0 0 G.discount 0 xStar yStar = vStar ∧
      (∀ s : S,
        IsSaddlePointOn
          {x : Matrix S A ℝ | ProbabilityTheory.IsStochasticMatrix x}
          {y : Matrix S B ℝ | ProbabilityTheory.IsStochasticMatrix y}
          (fun x y ↦ ProbabilityTheory.mgRegPolicyValue G.kernel G.payoff 0 0 G.discount 0 x y s)
          xStar yStar) ∧
      (∀ s : S,
        _root_.GameTheory.minimaxValue
            {x : Matrix S A ℝ | ProbabilityTheory.IsStochasticMatrix x}
            {y : Matrix S B ℝ | ProbabilityTheory.IsStochasticMatrix y}
            (fun x y ↦
              ProbabilityTheory.mgRegPolicyValue G.kernel G.payoff 0 0 G.discount 0 x y s) =
          vStar s ∧
        _root_.GameTheory.maximinValue
            {x : Matrix S A ℝ | ProbabilityTheory.IsStochasticMatrix x}
            {y : Matrix S B ℝ | ProbabilityTheory.IsStochasticMatrix y}
            (fun x y ↦
              ProbabilityTheory.mgRegPolicyValue G.kernel G.payoff 0 0 G.discount 0 x y s) =
          vStar s) := by
  let Φ : Matrix A B ℝ → ℝ := fun M ↦
    _root_.GameTheory.minimaxValue Set.univ Set.univ (_root_.GameTheory.matrixBilinearPayoff M)
  have hstage (M : Matrix A B ℝ) :
      ∃ p, ProbabilityTheory.IsProbDist p ∧ ∃ q, ProbabilityTheory.IsProbDist q ∧
      IsSaddlePointOn {p | ProbabilityTheory.IsProbDist p} {q | ProbabilityTheory.IsProbDist q}
        (fun p q ↦ (∑ a, ∑ b, p a * M a b * q b) + 0 * (0 : (A → ℝ) → ℝ) p -
          0 * (0 : (B → ℝ) → ℝ) q) p q ∧
      (∑ a, ∑ b, p a * M a b * q b) + 0 * (0 : (A → ℝ) → ℝ) p -
        0 * (0 : (B → ℝ) → ℝ) q = Φ M := by
    obtain ⟨σ, τ, hσ, -, hval⟩ :=
      _root_.GameTheory.exists_isSaddlePointOn_and_value_matrixBilinearPayoff (fun a b ↦ M a b)
    refine ⟨⇑σ.weights, ProbabilityTheory.isProbDist_weights σ,
      ⇑τ.weights, ProbabilityTheory.isProbDist_weights τ, fun p' hp' q' hq' ↦ ?_, ?_⟩
    · obtain ⟨σ', hσ'⟩ := ProbabilityTheory.isProbDist_iff_mem_stdSimplex.mp hp'
      obtain ⟨τ', hτ'⟩ := ProbabilityTheory.isProbDist_iff_mem_stdSimplex.mp hq'
      have hs := hσ σ' (Set.mem_univ σ') τ' (Set.mem_univ τ')
      simp only [_root_.GameTheory.matrixBilinearPayoff_apply] at hs
      dsimp only at hσ' hτ' ⊢
      simp only [Pi.zero_apply, mul_zero, add_zero, sub_zero, ← hσ', ← hτ']; exact hs
    · simpa [Φ, _root_.GameTheory.matrixBilinearPayoff_apply] using hval
  let vOpt := ProbabilityTheory.mgOptimalValue G.kernel G.payoff G.discount Φ
  obtain ⟨xStar, yStar, hxStar, hyStar, hval, hsad, hminmax⟩ :=
    ProbabilityTheory.exists_stationary_saddle_of_stage_saddle G.isKernel G.payoff
      ⟨0, by simp⟩ ⟨0, by simp⟩ G.discount_nonneg G.discount_lt_one 0 hstage
  have hbell_eq : shapleyBellmanOp G vOpt = vOpt := by
    have hopt := ProbabilityTheory.mgBellmanOp_mgOptimalValue G.isKernel G.payoff
      G.discount_nonneg G.discount_lt_one (ProbabilityTheory.abs_sub_le_norm_of_stage_saddle hstage)
    ext s; have hs := congrFun hopt s; rw [ProbabilityTheory.mgBellmanOp_apply] at hs
    rw [show ProbabilityTheory.mgQValue G.kernel G.payoff G.discount vOpt s =
      stageMatrix G vOpt s by ext a b; rfl] at hs
    simpa only [Φ, shapleyBellmanOp_apply] using hs
  exact ⟨vOpt, xStar, yStar, hbell_eq, hxStar, hyStar, hval, hsad, hminmax⟩

end DiscountedMarkovGames

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private def finTwoProdEquiv : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun a := (a 0, a 1)
  invFun p := ![p.1, p.2]
  left_inv a := by ext j; fin_cases j <;> rfl
  right_inv _ := rfl

private lemma sum_finTwo_fun (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ a : Fin 2 → Fin 2, f a = ∑ p : Fin 2 × Fin 2, f ![p.1, p.2] :=
  Fintype.sum_equiv finTwoProdEquiv _ _ fun a ↦ by
    have h : ![a 0, a 1] = a := by ext j; fin_cases j <;> rfl
    change f a = f ![a 0, a 1]; rw [h]

/-- Symmetric two-player Chicken (Hawk–Dove) game on `Fin 2 → Fin 2`. -/
def chickenGame : FiniteNormalFormGame (Fin 2) (fun _ ↦ Fin 2) where
  payoff i a :=
    if i = 0 then
      if a 0 = 0 then (if a 1 = 0 then 6 else 2) else (if a 1 = 0 then 7 else 0)
    else
      if a 1 = 0 then (if a 0 = 0 then 6 else 2) else (if a 0 = 0 then 7 else 0)

/-- Correlated distribution putting `1/3` on `(0,0)`, `(0,1)`, `(1,0)` and `0` on `(1,1)`. -/
noncomputable def chickenCorrelatedDist : Convexity.StdSimplex ℝ (Fin 2 → Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun a ↦ if a 0 = 1 ∧ a 1 = 1 then 0 else 1 / 3
  nonneg a := by simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; split_ifs <;> norm_num
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [sum_finTwo_fun, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two]; simp; norm_num

/-- `chickenCorrelatedDist` is an Aumann correlated equilibrium of `chickenGame`. -/
theorem isCorrelatedEquilibrium_chickenCorrelatedDist :
    IsCorrelatedEquilibrium chickenGame chickenCorrelatedDist := by
  dsimp only [IsCorrelatedEquilibrium]
  rw [Optimization.GameTheory.Equilibrium.isCorrelatedEquilibrium_iff_pairwise]; intro i b c
  rw [Finset.sum_filter, sum_finTwo_fun, Fintype.sum_prod_type]
  fin_cases i <;> fin_cases b <;> fin_cases c <;>
    simp [chickenGame, chickenCorrelatedDist, Fin.sum_univ_two] <;> norm_num

/-- `chickenCorrelatedDist` is not an independent product distribution. -/
theorem chickenCorrelatedDist_not_product :
    ¬ ∃ σ : Fin 2 → Convexity.StdSimplex ℝ (Fin 2),
      chickenCorrelatedDist = _root_.GameTheory.productStdSimplex σ := by
  rintro ⟨σ, hσ⟩
  have hwt (a₀ a₁ : Fin 2) :
      chickenCorrelatedDist.weights ![a₀, a₁] = (σ 0).weights a₀ * (σ 1).weights a₁ := by
    simpa [Fin.prod_univ_two] using DFunLike.congr_fun (congrArg Convexity.StdSimplex.weights hσ)
      ![a₀, a₁]
  have h11 := hwt 1 1; have h01 := hwt 0 1; have h10 := hwt 1 0
  simp only [chickenCorrelatedDist, Finsupp.equivFunOnFinite_symm_apply_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h11 h01 h10
  norm_num at h11 h01 h10
  rcases h11 with hz | hz <;> simp [hz] at h01 h10

/-- Point mass at `(1, 1)` in `chickenGame` is not a correlated equilibrium. -/
theorem not_isCorrelatedEquilibrium_chicken_one_one :
    ¬ IsCorrelatedEquilibrium chickenGame
      (Convexity.StdSimplex.single (fun _ : Fin 2 ↦ (1 : Fin 2))) := by
  dsimp only [IsCorrelatedEquilibrium]
  rw [Optimization.GameTheory.Equilibrium.isCorrelatedEquilibrium_iff_gameTheory,
    _root_.GameTheory.isCorrelatedEquilibrium_single_iff,
    ← Optimization.GameTheory.Equilibrium.isPureNashEquilibrium_iff_gameTheory,
    Optimization.GameTheory.Equilibrium.isPureNashEquilibrium_iff]
  push Not; refine ⟨0, 0, ?_⟩; simp [chickenGame]

/-- Symmetric two-player coordination game as an `ExactPotentialGame`. -/
def coordinationPotentialGame : ExactPotentialGame (Fin 2) (fun _ ↦ Fin 2) where
  game := ⟨fun _ a ↦ if a 0 = a 1 then 1 else 0⟩
  potential a := if a 0 = a 1 then 1 else 0
  isExactPotential := by
    rw [_root_.GameTheory.isExactPotential_iff]; intro _ i _; fin_cases i <;> rfl

/-- `![0, 0]` is a pure Nash equilibrium and `![0, 1] → ![0, 0]` is an improvement step. -/
theorem coordinationPotentialGame_witness :
    IsPureNashEquilibrium coordinationPotentialGame.game ![0, 0] ∧
      _root_.GameTheory.BetterResponseStepOn (fun _ ↦ Set.univ)
        coordinationPotentialGame.game.payoff ![0, 1] ![0, 0] := by
  refine ⟨?_, ?_⟩
  · rw [Optimization.GameTheory.Equilibrium.isPureNashEquilibrium_iff]
    intro i b; fin_cases i <;> fin_cases b <;> simp [coordinationPotentialGame]
  · rw [_root_.GameTheory.betterResponseStepOn_iff]
    refine ⟨by simp, 1, 0, trivial, ?_, by simp [coordinationPotentialGame]⟩
    ext j; fin_cases j <;> simp

/-- Symmetric three-player supermodular TU game (`0` on `≤ 1`, `1` on `2`, `3` on `{0, 1, 2}`). -/
def threePlayerConvexGame (S : Finset (Fin 3)) : ℝ :=
  if S.card ≤ 1 then 0 else if S.card = 2 then 1 else 3

/-- `threePlayerConvexGame` is grounded (`threePlayerConvexGame ∅ = 0`). -/
theorem isGrounded_threePlayerConvexGame : CooperativeGame.IsGrounded threePlayerConvexGame := by
  rw [CooperativeGame.isGrounded_iff]; simp [threePlayerConvexGame]

/-- `threePlayerConvexGame` is a convex (supermodular) cooperative game. -/
theorem isSupermodularGame_threePlayerConvexGame :
    CooperativeGame.IsSupermodularGame threePlayerConvexGame := by
  rw [CooperativeGame.isSupermodularGame_iff]; intro S T
  have hcard := (Finset.card_union_add_card_inter S T).symm
  have hU := Finset.card_le_univ (S ∪ T); simp only [Fintype.card_fin] at hU
  have hSU := Finset.card_le_card (Finset.subset_union_left (s₁ := S) (s₂ := T))
  have hTU := Finset.card_le_card (Finset.subset_union_right (s₁ := S) (s₂ := T))
  have hI1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := T))
  have hI2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := T))
  dsimp only [threePlayerConvexGame]
  exact_mod_cast show (if S.card ≤ 1 then 0 else if S.card = 2 then 1 else 3) +
      (if T.card ≤ 1 then 0 else if T.card = 2 then 1 else 3) ≤
    (if (S ∪ T).card ≤ 1 then 0 else if (S ∪ T).card = 2 then 1 else 3) +
      (if (S ∩ T).card ≤ 1 then 0 else if (S ∩ T).card = 2 then 1 else 3) by
    split_ifs <;> omega

/-- Explicit Shapley value `(1, 1, 1)` and core membership for `threePlayerConvexGame`. -/
theorem shapleyValue_threePlayerConvexGame :
    (∀ i : Fin 3, CooperativeGame.shapleyValue threePlayerConvexGame i = 1) ∧
    CooperativeGame.shapleyValue threePlayerConvexGame ∈
      CooperativeGame.coreSet threePlayerConvexGame := by
  have hsym (i j : Fin 3) :
      CooperativeGame.shapleyValue threePlayerConvexGame i =
        CooperativeGame.shapleyValue threePlayerConvexGame j :=
    CooperativeGame.shapleyValue_eq_of_symmetric fun S hi hj ↦ by
      simp only [threePlayerConvexGame, Finset.card_insert_of_notMem hi,
        Finset.card_insert_of_notMem hj]
  have heff := CooperativeGame.sum_shapleyValue_eq threePlayerConvexGame
  rw [Fin.sum_univ_three,
    show threePlayerConvexGame Finset.univ = 3 by simp [threePlayerConvexGame],
    show threePlayerConvexGame ∅ = 0 by simp [threePlayerConvexGame],
    sub_zero, hsym 1 0, hsym 2 0] at heff
  exact ⟨fun i ↦ by rw [hsym i 0]; linarith,
    (shapleyConvexGame_shapleyValue_mem_core isGrounded_threePlayerConvexGame
      isSupermodularGame_threePlayerConvexGame).2⟩

/-- `CooperativeGame.majorityGame3` is not balanced. -/
theorem not_isBalanced_majorityGame3 : ¬ IsBalanced CooperativeGame.majorityGame3 := by
  rw [← bondarevaShapley_nonemptyCore_iff_balanced, CooperativeGame.coreSet_majorityGame3_eq_empty]
  simp

/-- Strict three-way TU separation: convex (`threePlayerConvexGame`) vs. balanced non-convex
(`GameTheory.gloveGameFinThree`) vs. unbalanced (`CooperativeGame.majorityGame3`). -/
theorem cooperativeTU_threeWaySeparation :
    (CooperativeGame.IsSupermodularGame threePlayerConvexGame ∧
      CooperativeGame.shapleyValue threePlayerConvexGame ∈
        CooperativeGame.coreSet threePlayerConvexGame) ∧
    (∃ g : Finset (Fin 3) → ℝ,
      CooperativeGame.IsGrounded g ∧ IsBalanced g ∧
      ¬ CooperativeGame.IsSupermodularGame g ∧
      CooperativeGame.shapleyValue g ∉ CooperativeGame.coreSet g) ∧
    (¬ IsBalanced CooperativeGame.majorityGame3 ∧
      CooperativeGame.coreSet CooperativeGame.majorityGame3 = ∅) := by
  have hg_grd : CooperativeGame.IsGrounded _root_.GameTheory.gloveGameFinThree := by
    rw [CooperativeGame.isGrounded_iff]; simp
  have hg_core : (![1, 0, 0] : Fin 3 → ℝ) ∈
      CooperativeGame.coreSet _root_.GameTheory.gloveGameFinThree := by
    rw [CooperativeGame.mem_coreSet_iff_forall_finset]
    refine ⟨by simp [Fin.sum_univ_three], fun S ↦ ?_⟩
    by_cases h0 : (0 : Fin 3) ∈ S
    · have hsum : (1 : ℝ) ≤ ∑ i ∈ S, (![1, 0, 0] : Fin 3 → ℝ) i := by
        rw [← Finset.add_sum_erase S _ h0]
        have hnn : 0 ≤ ∑ i ∈ S.erase 0, (![1, 0, 0] : Fin 3 → ℝ) i :=
          Finset.sum_nonneg fun i _ ↦ by fin_cases i <;> norm_num
        change (1 : ℝ) ≤ (1 : ℝ) + _; linarith
      exact (show _root_.GameTheory.gloveGameFinThree S ≤ 1 by
        simp only [_root_.GameTheory.gloveGameFinThree_def]; split_ifs <;> norm_num).trans hsum
    · rw [show _root_.GameTheory.gloveGameFinThree S = 0 by simp [h0]]
      exact Finset.sum_nonneg fun i _ ↦ by fin_cases i <;> norm_num
  have hg_bal : IsBalanced _root_.GameTheory.gloveGameFinThree :=
    (bondarevaShapley_nonemptyCore_iff_balanced _).mp ⟨![1, 0, 0], hg_core⟩
  have hg_not_core : CooperativeGame.shapleyValue _root_.GameTheory.gloveGameFinThree ∉
      CooperativeGame.coreSet _root_.GameTheory.gloveGameFinThree := by
    have heq : ∀ i : Fin 3, CooperativeGame.shapleyValue _root_.GameTheory.gloveGameFinThree i =
        _root_.GameTheory.shapleyValue _root_.GameTheory.gloveGameFinThree i := fun i ↦ by
      rw [CooperativeGame.shapleyValue_def, _root_.GameTheory.shapleyValue_def]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [CooperativeGame.shapleyWeight_def, _root_.GameTheory.shapleyWeight_def, Nat.cast_mul]
    have hgw := _root_.GameTheory.shapleyValue_gloveGame_witness_fin_three
    intro hmem
    have hcoal := (CooperativeGame.mem_coreSet_iff_forall_finset.mp hmem).2 {0, 1}
    rw [show _root_.GameTheory.gloveGameFinThree {0, 1} = 1 by simp,
      Finset.sum_pair (by decide), heq 0, heq 1, hgw.1, hgw.2.1] at hcoal
    norm_num at hcoal
  refine ⟨⟨isSupermodularGame_threePlayerConvexGame, shapleyValue_threePlayerConvexGame.2⟩,
    ⟨_root_.GameTheory.gloveGameFinThree, hg_grd, hg_bal,
      fun hc ↦ hg_not_core (shapleyConvexGame_shapleyValue_mem_core hg_grd hc).2, hg_not_core⟩,
    ⟨not_isBalanced_majorityGame3, CooperativeGame.coreSet_majorityGame3_eq_empty⟩⟩

/-- Two-state discounted zero-sum Markov game on `Fin 2` with discount factor `1 / 2`. -/
noncomputable def twoStateMatchingMarkovGame : DiscountedMarkovGame (Fin 2) (Fin 2) (Fin 2) where
  kernel _ a b s' := if a = b then (if s' = 0 then 1 else 0) else (if s' = 1 then 1 else 0)
  isKernel := by
    rw [ProbabilityTheory.isMarkovGameKernel_iff]; intro a b
    refine ⟨fun s s' ↦ by split_ifs <;> norm_num, fun s ↦ ?_⟩
    rw [Fin.sum_univ_two]; by_cases hab : a = b <;> simp [hab]
  payoff s a b := if s = 0 then (if a = b then 0 else 2) else (if a = b then 4 else 2)
  discount := 1 / 2
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num

private lemma twoState_barycenter (s : Fin 2) (v : Fin 2 → ℝ)
    (p q : Convexity.StdSimplex ℝ (Fin 2)) :
    _root_.GameTheory.matrixBilinearPayoff (stageMatrix twoStateMatchingMarkovGame v s)
      Convexity.StdSimplex.barycenter q =
        (if s = 0 then 1 else 3) + (1 / 4 : ℝ) * (v 0 + v 1) ∧
    _root_.GameTheory.matrixBilinearPayoff (stageMatrix twoStateMatchingMarkovGame v s)
      p Convexity.StdSimplex.barycenter =
        (if s = 0 then 1 else 3) + (1 / 4 : ℝ) * (v 0 + v 1) := by
  have hq1 : q.weights 1 = 1 - q.weights 0 := by
    have h := q.total_of_fintype; rw [Fin.sum_univ_two] at h; linarith
  have hp1 : p.weights 1 = 1 - p.weights 0 := by
    have h := p.total_of_fintype; rw [Fin.sum_univ_two] at h; linarith
  constructor <;> fin_cases s <;> simp [_root_.GameTheory.matrixBilinearPayoff_apply,
    Fin.sum_univ_two, Convexity.StdSimplex.weights_barycenter_apply, stageMatrix_apply,
    twoStateMatchingMarkovGame, hq1, hp1] <;> ring

/-- Explicit Shapley value `![3, 5]`, mixed saddle points, and no pure stage saddle points. -/
theorem twoStateMatchingMarkovGame_explicitValue_and_saddle :
    shapleyBellmanOp twoStateMatchingMarkovGame ![3, 5] = ![3, 5] ∧
    (∀ v : Fin 2 → ℝ, shapleyBellmanOp twoStateMatchingMarkovGame v = v → v = ![3, 5]) ∧
    (∀ s : Fin 2, IsSaddlePointOn Set.univ Set.univ
      (_root_.GameTheory.matrixBilinearPayoff (stageMatrix twoStateMatchingMarkovGame ![3, 5] s))
      Convexity.StdSimplex.barycenter Convexity.StdSimplex.barycenter) ∧
    (∀ s : Fin 2, ¬ ∃ a b : Fin 2,
      IsSaddlePointOn Set.univ Set.univ
        (stageMatrix twoStateMatchingMarkovGame ![3, 5] s) a b) := by
  have hsad_bary (v : Fin 2 → ℝ) (s : Fin 2) :
      IsSaddlePointOn Set.univ Set.univ
        (_root_.GameTheory.matrixBilinearPayoff (stageMatrix twoStateMatchingMarkovGame v s))
        Convexity.StdSimplex.barycenter Convexity.StdSimplex.barycenter := fun p _ q _ ↦ by
    rw [(twoState_barycenter s v p q).1, (twoState_barycenter s v p q).2]
  have hfp : shapleyBellmanOp twoStateMatchingMarkovGame ![3, 5] = ![3, 5] := by
    ext s; have hval := (_root_.GameTheory.maximinValue_eq_matrixBilinearPayoff_of_isSaddlePointOn
      (hsad_bary ![3, 5] s)).2
    rw [shapleyBellmanOp_apply, ← hval, (twoState_barycenter s ![3, 5]
      Convexity.StdSimplex.barycenter Convexity.StdSimplex.barycenter).1]
    fin_cases s <;> norm_num
  refine ⟨hfp, fun v hv ↦ ?_, hsad_bary ![3, 5], fun s ⟨a, b, hab⟩ ↦ ?_⟩
  · obtain ⟨_, -, huniq, -, -⟩ :=
      shapleyMarkovGame_bellmanMinimax_uniqueValue twoStateMatchingMarkovGame
    exact (huniq v hv).trans (huniq ![3, 5] hfp).symm
  · have h0 := hab (1 - a) (Set.mem_univ _) b (Set.mem_univ _)
    have h1 := hab a (Set.mem_univ _) (1 - b) (Set.mem_univ _)
    fin_cases s <;> fin_cases a <;> fin_cases b <;>
      simp [stageMatrix_apply, twoStateMatchingMarkovGame] at h0 h1 <;> linarith

end Witnesses

end

end Optimization.ShapleyArrowBandits

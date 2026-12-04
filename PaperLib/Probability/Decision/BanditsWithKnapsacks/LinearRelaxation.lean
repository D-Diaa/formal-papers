module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.Monoid

/-!
# Linear Programming Relaxation for Bandits with Knapsacks under Time-Varying Demand

This module develops the deterministic linear-programming relaxation theory for finite-horizon
bandits with knapsacks (BwK) under exogenous time-varying demand volumes `q : Fin T → ℝ` over
canonical Mathlib carriers (`Fin T`, `Fintype`, `A → ℝ`, and `sSup`):

1. **Demand volume sums**: `totalDemand q = ∑ t, q t` and `prefixDemand q k = ∑ t < k, q t`,
   with positivity, interval bounds, and monotonicity lemmas.
2. **Static LP relaxation on the probability simplex**: Given expected per-unit rewards
   `r : A → ℝ`, expected per-unit consumptions `c : A → R → ℝ`, total demand `Q : ℝ`, and
   resource budgets `B : R → ℝ`, we define the feasible polytope `bwkLPFeasible c Q B` inside
   the probability simplex `{u : A → ℝ | (∀ a, 0 ≤ u a) ∧ ∑ a, u a = 1}`, the linear objective
   `bwkLPObj r Q`, and the optimal LP benchmark `bwkOptLP r c Q B`. We prove compactness of the
   feasible polytope (`isCompact_bwkLPFeasible`), existence of an optimal probability mixture
   (`exists_isMaxOn_bwkLPObj`), and basic upper and lower bounds (`bwkOptLP_nonneg`,
   `bwkOptLP_le_mul`).
3. **Time-indexed LP relaxation and equivalence**: We define the time-indexed linear program
   `bwkTimeLPFeasible`, `bwkTimeLPObj`, and `bwkOptTimeLP` over sequences of mixtures
   `x : Fin T → A → ℝ`, construct the demand-weighted mixture `demandMixture q x`, and prove the
   exact equivalence `bwkOptTimeLP_eq_bwkOptLP` between the time-indexed and static LP
   relaxations whenever the demand sequence is nonnegative with positive total demand.

## Main declarations

- `ProbabilityTheory.totalDemand`, `ProbabilityTheory.prefixDemand`: total and prefix demand
  volumes.
- `ProbabilityTheory.bwkLPFeasible`, `ProbabilityTheory.bwkLPObj`,
  `ProbabilityTheory.bwkOptLP`: static LP relaxation on the probability simplex.
- `ProbabilityTheory.isCompact_bwkLPFeasible`, `ProbabilityTheory.exists_isMaxOn_bwkLPObj`,
  `ProbabilityTheory.bwkOptLP_nonneg`, `ProbabilityTheory.bwkOptLP_le_mul`,
  `ProbabilityTheory.bwkOptLP_le_totalDemand`: compactness, attainment, and bounds for the
  static LP benchmark.
- `ProbabilityTheory.bwkTimeLPFeasible`, `ProbabilityTheory.bwkTimeLPObj`,
  `ProbabilityTheory.bwkOptTimeLP`, `ProbabilityTheory.demandMixture`,
  `ProbabilityTheory.bwkOptTimeLP_eq_bwkOptLP`: time-indexed LP relaxation and equivalence with
  the static LP relaxation.
- `ProbabilityTheory.exists_nontrivial_bwkOptLP_witness`: concrete three-action, single-resource
  non-vacuity witness with strictly positive non-trivial optimal LP value.
-/

public section

open scoped BigOperators

namespace ProbabilityTheory

/-! ### Demand Volume Sums -/

section DemandSums

/-- Total demand volume `Q = ∑ t, q t` over a finite horizon `T`. -/
def totalDemand {T : ℕ} (q : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, q t

/-- Definitional unfolding of `ProbabilityTheory.totalDemand`. -/
lemma totalDemand_def {T : ℕ} (q : Fin T → ℝ) :
    totalDemand q = ∑ t : Fin T, q t := by rfl

/-- Cumulative prefix demand volume `Q_k = ∑_{t < k} q_t`. -/
def prefixDemand {T : ℕ} (q : Fin T → ℝ) (k : ℕ) : ℝ :=
  ∑ t : Fin T, if (t : ℕ) < k then q t else 0

/-- Definitional unfolding of `ProbabilityTheory.prefixDemand`. -/
lemma prefixDemand_def {T : ℕ} (q : Fin T → ℝ) (k : ℕ) :
    prefixDemand q k = ∑ t : Fin T, if (t : ℕ) < k then q t else 0 := by rfl

@[simp]
lemma prefixDemand_zero {T : ℕ} (q : Fin T → ℝ) : prefixDemand q 0 = 0 := by
  simp [prefixDemand]

lemma prefixDemand_of_le {T : ℕ} (q : Fin T → ℝ) {k : ℕ} (hk : T ≤ k) :
    prefixDemand q k = totalDemand q := by
  rw [prefixDemand_def, totalDemand_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [lt_of_lt_of_le t.isLt hk]

@[simp]
lemma prefixDemand_self {T : ℕ} (q : Fin T → ℝ) :
    prefixDemand q T = totalDemand q :=
  prefixDemand_of_le q le_rfl

lemma prefixDemand_succ_of_lt {T : ℕ} (q : Fin T → ℝ) {k : ℕ} (hk : k < T) :
    prefixDemand q (k + 1) = prefixDemand q k + q ⟨k, hk⟩ := by
  rw [prefixDemand_def, prefixDemand_def]
  have hterm :
      (∑ t : Fin T, if (t : ℕ) < k + 1 then q t else 0) =
        ∑ t : Fin T, ((if (t : ℕ) < k then q t else 0) + if t = ⟨k, hk⟩ then q t else 0) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hlt : (t : ℕ) < k
    · have hne : t ≠ ⟨k, hk⟩ := fun h ↦ by simp [h] at hlt
      simp [hlt, Nat.lt_succ_of_lt hlt, hne]
    · by_cases heq : t = ⟨k, hk⟩
      · subst heq
        simp
      · have hnot : ¬ (t : ℕ) < k + 1 := by
          intro h
          have : (t : ℕ) = k := by omega
          exact heq (Fin.ext this)
        simp [hlt, heq, hnot]
  rw [hterm, Finset.sum_add_distrib]
  simp

lemma totalDemand_nonneg {T : ℕ} {q : Fin T → ℝ} (hq : ∀ t, 0 ≤ q t) :
    0 ≤ totalDemand q :=
  Finset.sum_nonneg fun t _ ↦ hq t

lemma totalDemand_pos {T : ℕ} [NeZero T] {q : Fin T → ℝ} (hq : ∀ t, 0 < q t) :
    0 < totalDemand q :=
  Finset.sum_pos (fun t _ ↦ hq t) Finset.univ_nonempty

lemma mul_le_totalDemand {T : ℕ} {q : Fin T → ℝ} {qMin : ℝ} (hq : ∀ t, qMin ≤ q t) :
    (T : ℝ) * qMin ≤ totalDemand q := by
  rw [totalDemand_def]
  calc
    (T : ℝ) * qMin = ∑ _t : Fin T, qMin := by simp
    _ ≤ ∑ t : Fin T, q t := Finset.sum_le_sum fun t _ ↦ hq t

lemma totalDemand_le_mul {T : ℕ} {q : Fin T → ℝ} {qMax : ℝ} (hq : ∀ t, q t ≤ qMax) :
    totalDemand q ≤ (T : ℝ) * qMax := by
  rw [totalDemand_def]
  calc
    ∑ t : Fin T, q t ≤ ∑ _t : Fin T, qMax := Finset.sum_le_sum fun t _ ↦ hq t
    _ = (T : ℝ) * qMax := by simp

lemma prefixDemand_nonneg {T : ℕ} {q : Fin T → ℝ} (hq : ∀ t, 0 ≤ q t) (k : ℕ) :
    0 ≤ prefixDemand q k := by
  rw [prefixDemand_def]
  exact Finset.sum_nonneg fun t _ ↦ by split_ifs <;> [exact hq t; exact le_rfl]

lemma prefixDemand_mono {T : ℕ} {q : Fin T → ℝ} (hq : ∀ t, 0 ≤ q t) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : prefixDemand q k₁ ≤ prefixDemand q k₂ := by
  rw [prefixDemand_def, prefixDemand_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h₁ hk) h₂
  · exact hq t
  · exact le_rfl

lemma prefixDemand_le_totalDemand {T : ℕ} {q : Fin T → ℝ} (hq : ∀ t, 0 ≤ q t) (k : ℕ) :
    prefixDemand q k ≤ totalDemand q := by
  rw [prefixDemand_def, totalDemand_def]
  exact Finset.sum_le_sum fun t _ ↦ by split_ifs <;> [exact le_rfl; exact hq t]

end DemandSums

/-! ### Static Linear Program Relaxation -/

section StaticLP

variable {A R : Type*} [Fintype A]

/-- Feasibility predicate for the static bandits-with-knapsacks LP relaxation on the probability
simplex over `A`: `u` is nonnegative, sums to `1`, and satisfies the resource budget constraints
`Q * ∑ a, c a i * u a ≤ B i` for every resource `i : R`. -/
def bwkLPFeasible (c : A → R → ℝ) (Q : ℝ) (B : R → ℝ) (u : A → ℝ) : Prop :=
  (∀ a : A, 0 ≤ u a) ∧ (∑ a : A, u a = 1) ∧ ∀ i : R, Q * (∑ a : A, c a i * u a) ≤ B i

/-- Definitional unfolding of `ProbabilityTheory.bwkLPFeasible`. -/
lemma bwkLPFeasible_def (c : A → R → ℝ) (Q : ℝ) (B : R → ℝ) (u : A → ℝ) :
    bwkLPFeasible c Q B u =
      ((∀ a : A, 0 ≤ u a) ∧ (∑ a : A, u a = 1) ∧ ∀ i : R, Q * (∑ a : A, c a i * u a) ≤ B i) :=
  by rfl

@[simp]
lemma bwkLPFeasible_iff {c : A → R → ℝ} {Q : ℝ} {B : R → ℝ} {u : A → ℝ} :
    bwkLPFeasible c Q B u ↔
      (∀ a : A, 0 ≤ u a) ∧ (∑ a : A, u a = 1) ∧ ∀ i : R, Q * (∑ a : A, c a i * u a) ≤ B i :=
  Iff.rfl

/-- Objective value `Q * ∑ a, r a * u a` of the static bandits-with-knapsacks LP relaxation. -/
def bwkLPObj (r : A → ℝ) (Q : ℝ) (u : A → ℝ) : ℝ :=
  Q * ∑ a : A, r a * u a

/-- Definitional unfolding of `ProbabilityTheory.bwkLPObj`. -/
lemma bwkLPObj_def (r : A → ℝ) (Q : ℝ) (u : A → ℝ) :
    bwkLPObj r Q u = Q * ∑ a : A, r a * u a := by rfl

/-- Optimal value `OPT_LP` of the static bandits-with-knapsacks linear relaxation. -/
noncomputable def bwkOptLP (r : A → ℝ) (c : A → R → ℝ) (Q : ℝ) (B : R → ℝ) : ℝ :=
  sSup (bwkLPObj r Q '' {u : A → ℝ | bwkLPFeasible c Q B u})

/-- Definitional unfolding of `ProbabilityTheory.bwkOptLP`. -/
lemma bwkOptLP_def (r : A → ℝ) (c : A → R → ℝ) (Q : ℝ) (B : R → ℝ) :
    bwkOptLP r c Q B = sSup (bwkLPObj r Q '' {u : A → ℝ | bwkLPFeasible c Q B u}) := by rfl

lemma bwkLPObj_single [DecidableEq A] (r : A → ℝ) (Q : ℝ) (a₀ : A) :
    bwkLPObj r Q (Pi.single a₀ 1) = Q * r a₀ := by
  rw [bwkLPObj_def]
  simp [Pi.single_apply]

lemma bwkLPFeasible_single_null [DecidableEq A] {c : A → R → ℝ} {Q : ℝ} {B : R → ℝ}
    {a₀ : A} (hc₀ : ∀ i : R, c a₀ i = 0) (hB : ∀ i : R, 0 ≤ B i) :
    bwkLPFeasible c Q B (Pi.single a₀ 1) := by
  refine ⟨fun a ↦ ?_, by simp, fun i ↦ ?_⟩
  · by_cases h : a = a₀
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_apply, hc₀ i, hB i]

lemma bwkLPObj_nonneg {r : A → ℝ} {Q : ℝ} {u : A → ℝ} (hr : ∀ a, 0 ≤ r a) (hQ : 0 ≤ Q)
    (hu : ∀ a, 0 ≤ u a) : 0 ≤ bwkLPObj r Q u := by
  rw [bwkLPObj_def]
  exact mul_nonneg hQ (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hr a) (hu a))

lemma bwkLPObj_le_mul {r : A → ℝ} {Q M : ℝ} {u : A → ℝ} (hr : ∀ a, r a ≤ M) (hQ : 0 ≤ Q)
    (hu₀ : ∀ a, 0 ≤ u a) (hu₁ : ∑ a : A, u a = 1) : bwkLPObj r Q u ≤ Q * M := by
  rw [bwkLPObj_def]
  refine mul_le_mul_of_nonneg_left ?_ hQ
  calc
    ∑ a : A, r a * u a ≤ ∑ a : A, M * u a :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hr a) (hu₀ a)
    _ = M * ∑ a : A, u a := by rw [← Finset.mul_sum]
    _ = M := by rw [hu₁, mul_one]

lemma continuous_bwkLPObj (r : A → ℝ) (Q : ℝ) : Continuous (bwkLPObj r Q) := by
  unfold bwkLPObj
  fun_prop

/-- The feasible polytope of the static BwK LP relaxation is compact in `A → ℝ`. -/
theorem isCompact_bwkLPFeasible (c : A → R → ℝ) (Q : ℝ) (B : R → ℝ) :
    IsCompact {u : A → ℝ | bwkLPFeasible c Q B u} := by
  have hbox : IsCompact (Set.univ.pi fun _ : A ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {u : A → ℝ | bwkLPFeasible c Q B u} ⊆ Set.univ.pi fun _ : A ↦ Set.Icc (0 : ℝ) 1 := by
    intro u hu a _
    refine ⟨hu.1 a, ?_⟩
    have hle : u a ≤ ∑ b : A, u b :=
      Finset.single_le_sum (fun b _ ↦ hu.1 b) (Finset.mem_univ a)
    linarith [hu.2.1]
  have hclosed : IsClosed {u : A → ℝ | bwkLPFeasible c Q B u} := by
    have hEq :
        {u : A → ℝ | bwkLPFeasible c Q B u} =
          ((⋂ a : A, {u : A → ℝ | 0 ≤ u a}) ∩ {u : A → ℝ | ∑ a : A, u a = 1}) ∩
            ⋂ i : R, {u : A → ℝ | Q * (∑ a : A, c a i * u a) ≤ B i} := by
      ext u
      simp [bwkLPFeasible, and_assoc]
    rw [hEq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)
    · exact isClosed_eq (by fun_prop) continuous_const
    · refine isClosed_iInter fun i ↦ ?_
      have hcont : Continuous (fun u : A → ℝ ↦ Q * ∑ a : A, c a i * u a) := by fun_prop
      exact isClosed_le hcont continuous_const
  exact hbox.of_isClosed_subset hclosed hsub

lemma bddAbove_bwkLPObj_image (r : A → ℝ) (c : A → R → ℝ) (Q : ℝ) (B : R → ℝ) :
    BddAbove (bwkLPObj r Q '' {u : A → ℝ | bwkLPFeasible c Q B u}) :=
  ((isCompact_bwkLPFeasible c Q B).image (continuous_bwkLPObj r Q)).bddAbove

lemma bwkLPObj_le_bwkOptLP {r : A → ℝ} {c : A → R → ℝ} {Q : ℝ} {B : R → ℝ} {u : A → ℝ}
    (hu : bwkLPFeasible c Q B u) : bwkLPObj r Q u ≤ bwkOptLP r c Q B :=
  le_csSup (bddAbove_bwkLPObj_image r c Q B) ⟨u, hu, rfl⟩

lemma bwkOptLP_le {r : A → ℝ} {c : A → R → ℝ} {Q M : ℝ} {B : R → ℝ}
    (hne : ∃ u : A → ℝ, bwkLPFeasible c Q B u)
    (hle : ∀ u : A → ℝ, bwkLPFeasible c Q B u → bwkLPObj r Q u ≤ M) :
    bwkOptLP r c Q B ≤ M := by
  rcases hne with ⟨u₀, hu₀⟩
  exact csSup_le ⟨bwkLPObj r Q u₀, ⟨u₀, hu₀, rfl⟩⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hle u hu)

/-- Compactness of the BwK LP feasible polytope yields an optimal probability mixture attaining
`bwkOptLP r c Q B`. -/
theorem exists_isMaxOn_bwkLPObj {r : A → ℝ} {c : A → R → ℝ} {Q : ℝ} {B : R → ℝ}
    (hne : ∃ u : A → ℝ, bwkLPFeasible c Q B u) :
    ∃ u : A → ℝ, bwkLPFeasible c Q B u ∧ bwkLPObj r Q u = bwkOptLP r c Q B := by
  rcases hne with ⟨u₀, hu₀⟩
  obtain ⟨u, hu, hmax⟩ :=
    (isCompact_bwkLPFeasible c Q B).exists_isMaxOn ⟨u₀, hu₀⟩
      (continuous_bwkLPObj r Q).continuousOn
  refine ⟨u, hu, le_antisymm (bwkLPObj_le_bwkOptLP hu) ?_⟩
  exact bwkOptLP_le ⟨u, hu⟩ fun v hv ↦ hmax hv

lemma bwkOptLP_nonneg {r : A → ℝ} {c : A → R → ℝ} {Q : ℝ} {B : R → ℝ}
    {a₀ : A} (hr₀ : 0 ≤ r a₀) (hc₀ : ∀ i : R, c a₀ i = 0) (hQ : 0 ≤ Q)
    (hB : ∀ i : R, 0 ≤ B i) : 0 ≤ bwkOptLP r c Q B := by
  classical
  have hfeas := bwkLPFeasible_single_null (Q := Q) hc₀ hB
  calc
    (0 : ℝ) ≤ Q * r a₀ := mul_nonneg hQ hr₀
    _ = bwkLPObj r Q (Pi.single a₀ 1) := (bwkLPObj_single r Q a₀).symm
    _ ≤ bwkOptLP r c Q B := bwkLPObj_le_bwkOptLP hfeas

lemma bwkOptLP_le_mul {r : A → ℝ} {c : A → R → ℝ} {Q M : ℝ} {B : R → ℝ}
    (hne : ∃ u : A → ℝ, bwkLPFeasible c Q B u) (hr : ∀ a, r a ≤ M) (hQ : 0 ≤ Q) :
    bwkOptLP r c Q B ≤ Q * M :=
  bwkOptLP_le hne fun _ hu ↦ bwkLPObj_le_mul hr hQ hu.1 hu.2.1

lemma bwkOptLP_le_totalDemand {r : A → ℝ} {c : A → R → ℝ} {Q : ℝ} {B : R → ℝ}
    (hne : ∃ u : A → ℝ, bwkLPFeasible c Q B u) (hr : ∀ a, r a ≤ 1) (hQ : 0 ≤ Q) :
    bwkOptLP r c Q B ≤ Q := by
  simpa using bwkOptLP_le_mul (M := 1) hne hr hQ

end StaticLP

/-! ### Time-Indexed LP Relaxation and Equivalence -/

section TimeIndexedLP

/-- Demand-weighted average action distribution `(∑ t, q t * x t a) / Q`. -/
noncomputable def demandMixture {A : Type*} {T : ℕ} (q : Fin T → ℝ) (x : Fin T → A → ℝ)
    (a : A) : ℝ :=
  (∑ t : Fin T, q t * x t a) / totalDemand q

/-- Definitional unfolding of `ProbabilityTheory.demandMixture`. -/
lemma demandMixture_def {A : Type*} {T : ℕ} (q : Fin T → ℝ) (x : Fin T → A → ℝ) (a : A) :
    demandMixture q x a = (∑ t : Fin T, q t * x t a) / totalDemand q := by rfl

variable {A R : Type*} [Fintype A]

/-- Feasibility predicate for the time-indexed bandits-with-knapsacks linear relaxation:
at each time step `t`, `x t` lies in the probability simplex over `A`, and the demand-weighted
expected total consumption of each resource `i` does not exceed `B i`. -/
def bwkTimeLPFeasible {T : ℕ} (c : A → R → ℝ) (q : Fin T → ℝ) (B : R → ℝ)
    (x : Fin T → A → ℝ) : Prop :=
  (∀ t : Fin T, (∀ a : A, 0 ≤ x t a) ∧ ∑ a : A, x t a = 1) ∧
    ∀ i : R, ∑ t : Fin T, q t * (∑ a : A, c a i * x t a) ≤ B i

/-- Definitional unfolding of `ProbabilityTheory.bwkTimeLPFeasible`. -/
lemma bwkTimeLPFeasible_def {T : ℕ} (c : A → R → ℝ) (q : Fin T → ℝ) (B : R → ℝ)
    (x : Fin T → A → ℝ) :
    bwkTimeLPFeasible c q B x =
      ((∀ t : Fin T, (∀ a : A, 0 ≤ x t a) ∧ ∑ a : A, x t a = 1) ∧
        ∀ i : R, ∑ t : Fin T, q t * (∑ a : A, c a i * x t a) ≤ B i) := by rfl

@[simp]
lemma bwkTimeLPFeasible_iff {T : ℕ} {c : A → R → ℝ} {q : Fin T → ℝ} {B : R → ℝ}
    {x : Fin T → A → ℝ} :
    bwkTimeLPFeasible c q B x ↔
      (∀ t : Fin T, (∀ a : A, 0 ≤ x t a) ∧ ∑ a : A, x t a = 1) ∧
        ∀ i : R, ∑ t : Fin T, q t * (∑ a : A, c a i * x t a) ≤ B i := Iff.rfl

/-- Objective value `∑ t, q t * ∑ a, r a * x t a` of the time-indexed BwK LP relaxation. -/
def bwkTimeLPObj {T : ℕ} (r : A → ℝ) (q : Fin T → ℝ) (x : Fin T → A → ℝ) : ℝ :=
  ∑ t : Fin T, q t * (∑ a : A, r a * x t a)

/-- Definitional unfolding of `ProbabilityTheory.bwkTimeLPObj`. -/
lemma bwkTimeLPObj_def {T : ℕ} (r : A → ℝ) (q : Fin T → ℝ) (x : Fin T → A → ℝ) :
    bwkTimeLPObj r q x = ∑ t : Fin T, q t * (∑ a : A, r a * x t a) := by rfl

/-- Optimal value `OPT'_LP` of the time-indexed bandits-with-knapsacks linear relaxation. -/
noncomputable def bwkOptTimeLP {T : ℕ} (r : A → ℝ) (c : A → R → ℝ) (q : Fin T → ℝ)
    (B : R → ℝ) : ℝ :=
  sSup (bwkTimeLPObj r q '' {x : Fin T → A → ℝ | bwkTimeLPFeasible c q B x})

/-- Definitional unfolding of `ProbabilityTheory.bwkOptTimeLP`. -/
lemma bwkOptTimeLP_def {T : ℕ} (r : A → ℝ) (c : A → R → ℝ) (q : Fin T → ℝ) (B : R → ℝ) :
    bwkOptTimeLP r c q B =
      sSup (bwkTimeLPObj r q '' {x : Fin T → A → ℝ | bwkTimeLPFeasible c q B x}) := by rfl

omit [Fintype A] in
lemma demandMixture_nonneg {T : ℕ} {q : Fin T → ℝ} {x : Fin T → A → ℝ}
    (hq : ∀ t, 0 ≤ q t) (hQ : 0 < totalDemand q) (hx : ∀ t a, 0 ≤ x t a) (a : A) :
    0 ≤ demandMixture q x a := by
  rw [demandMixture_def]
  exact div_nonneg (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hq t) (hx t a)) hQ.le

lemma sum_demandMixture {T : ℕ} {q : Fin T → ℝ} {x : Fin T → A → ℝ}
    (hQ : totalDemand q ≠ 0) (hx : ∀ t, ∑ a : A, x t a = 1) :
    ∑ a : A, demandMixture q x a = 1 := by
  simp_rw [demandMixture_def]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hsum : ∑ t : Fin T, ∑ a : A, q t * x t a = totalDemand q := by
    rw [totalDemand_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.mul_sum, hx t, mul_one]
  rw [hsum, div_self hQ]

/-- Demand-weighted linear functional identity for `demandMixture`. -/
private lemma totalDemand_mul_sum_demandMixture {T : ℕ} {q : Fin T → ℝ} (hQ : totalDemand q ≠ 0)
    (w : A → ℝ) (x : Fin T → A → ℝ) :
    totalDemand q * ∑ a : A, w a * demandMixture q x a =
      ∑ t : Fin T, q t * ∑ a : A, w a * x t a := by
  simp_rw [demandMixture_def, mul_div_assoc', ← Finset.sum_div, mul_div_cancel₀ _ hQ]
  calc
    ∑ a : A, w a * ∑ t : Fin T, q t * x t a
        = ∑ a : A, ∑ t : Fin T, w a * (q t * x t a) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ t : Fin T, ∑ a : A, q t * (w a * x t a) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ t : Fin T, q t * ∑ a : A, w a * x t a := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [← Finset.mul_sum]

/-- Averaging a time-indexed LP feasible schedule by the demand weights produces a feasible
solution to the static LP relaxation. -/
theorem demandMixture_bwkLPFeasible {T : ℕ} {c : A → R → ℝ} {q : Fin T → ℝ} {B : R → ℝ}
    {x : Fin T → A → ℝ} (hq : ∀ t, 0 ≤ q t) (hQ : 0 < totalDemand q)
    (hx : bwkTimeLPFeasible c q B x) :
    bwkLPFeasible c (totalDemand q) B (demandMixture q x) := by
  refine ⟨demandMixture_nonneg hq hQ fun t ↦ (hx.1 t).1,
    sum_demandMixture hQ.ne' fun t ↦ (hx.1 t).2, fun i ↦ ?_⟩
  rw [totalDemand_mul_sum_demandMixture hQ.ne' (fun a ↦ c a i) x]
  exact hx.2 i

/-- The demand-weighted mixture preserves the LP objective value identically. -/
theorem bwkLPObj_demandMixture {T : ℕ} {r : A → ℝ} {q : Fin T → ℝ} (hQ : totalDemand q ≠ 0)
    (x : Fin T → A → ℝ) :
    bwkLPObj r (totalDemand q) (demandMixture q x) = bwkTimeLPObj r q x := by
  rw [bwkLPObj_def, bwkTimeLPObj_def]
  exact totalDemand_mul_sum_demandMixture hQ r x

lemma bwkTimeLPFeasible_const {T : ℕ} {c : A → R → ℝ} {q : Fin T → ℝ} {B : R → ℝ} {u : A → ℝ}
    (hu : bwkLPFeasible c (totalDemand q) B u) :
    bwkTimeLPFeasible c q B (fun _ ↦ u) := by
  refine ⟨fun _ ↦ ⟨hu.1, hu.2.1⟩, fun i ↦ ?_⟩
  simpa [totalDemand_def, Finset.sum_mul] using hu.2.2 i

lemma bwkTimeLPObj_const {T : ℕ} (r : A → ℝ) (q : Fin T → ℝ) (u : A → ℝ) :
    bwkTimeLPObj r q (fun _ ↦ u) = bwkLPObj r (totalDemand q) u := by
  rw [bwkTimeLPObj_def, bwkLPObj_def, totalDemand_def, Finset.sum_mul]

lemma bwkTimeLPObj_le_bwkOptLP {T : ℕ} {r : A → ℝ} {c : A → R → ℝ} {q : Fin T → ℝ}
    {B : R → ℝ} {x : Fin T → A → ℝ} (hq : ∀ t, 0 ≤ q t) (hQ : 0 < totalDemand q)
    (hx : bwkTimeLPFeasible c q B x) :
    bwkTimeLPObj r q x ≤ bwkOptLP r c (totalDemand q) B := by
  rw [← bwkLPObj_demandMixture hQ.ne' x]
  exact bwkLPObj_le_bwkOptLP (demandMixture_bwkLPFeasible hq hQ hx)

/-- Exact equivalence between the time-indexed LP relaxation `OPT'_LP` and the static LP
relaxation `OPT_LP` whenever demands are nonnegative with positive total demand. -/
theorem bwkOptTimeLP_eq_bwkOptLP {T : ℕ} {r : A → ℝ} {c : A → R → ℝ} {q : Fin T → ℝ}
    {B : R → ℝ} (hq : ∀ t, 0 ≤ q t) (hQ : 0 < totalDemand q)
    (hne : ∃ u : A → ℝ, bwkLPFeasible c (totalDemand q) B u) :
    bwkOptTimeLP r c q B = bwkOptLP r c (totalDemand q) B := by
  rcases hne with ⟨u₀, hu₀⟩
  have hbddTime : BddAbove (bwkTimeLPObj r q '' {x | bwkTimeLPFeasible c q B x}) :=
    ⟨bwkOptLP r c (totalDemand q) B, by
      rintro _ ⟨x, hx, rfl⟩
      exact bwkTimeLPObj_le_bwkOptLP hq hQ hx⟩
  refine le_antisymm ?_ ?_
  · rw [bwkOptTimeLP_def]
    refine csSup_le
      ⟨bwkTimeLPObj r q (fun _ ↦ u₀), ⟨fun _ ↦ u₀, bwkTimeLPFeasible_const hu₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact bwkTimeLPObj_le_bwkOptLP hq hQ hx
  · refine bwkOptLP_le ⟨u₀, hu₀⟩ fun u hu ↦ ?_
    rw [← bwkTimeLPObj_const r q u, bwkOptTimeLP_def]
    exact le_csSup hbddTime ⟨fun _ ↦ u, bwkTimeLPFeasible_const hu, rfl⟩

end TimeIndexedLP

/-! ### Non-Vacuity Witness -/

section Witness

/-- Concrete three-action, single-resource, two-period non-vacuity witness showing that the
static and time-indexed LP benchmarks agree and take a strictly intermediate value
`0 < bwkOptLP < totalDemand q`. -/
theorem exists_nontrivial_bwkOptLP_witness :
    ∃ (r : Fin 3 → ℝ) (c : Fin 3 → Fin 1 → ℝ) (q : Fin 2 → ℝ) (B : Fin 1 → ℝ),
      (∀ a, r a ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ a i, c a i ∈ Set.Icc (0 : ℝ) 1) ∧
      r 0 = 0 ∧ (∀ i, c 0 i = 0) ∧
      (∀ t, 0 < q t) ∧ (∀ i, 0 < B i) ∧
      bwkOptTimeLP r c q B = bwkOptLP r c (totalDemand q) B ∧
      bwkOptLP r c (totalDemand q) B = 5 / 2 ∧
      0 < bwkOptLP r c (totalDemand q) B ∧
      bwkOptLP r c (totalDemand q) B < totalDemand q := by
  let r : Fin 3 → ℝ := ![0, 1, 3 / 4]
  let c : Fin 3 → Fin 1 → ℝ := fun a _ ↦ (![0, 1, 1 / 2] : Fin 3 → ℝ) a
  let q : Fin 2 → ℝ := ![1, 2]
  let B : Fin 1 → ℝ := ![2]
  have hQ : totalDemand q = 3 := by
    rw [totalDemand_def, Fin.sum_univ_two]
    norm_num [q]
  have hopt : bwkOptLP r c (totalDemand q) B = 5 / 2 := by
    rw [hQ]
    refine le_antisymm ?_ ?_
    · refine bwkOptLP_le ⟨Pi.single 0 1, bwkLPFeasible_single_null (fun i ↦ by fin_cases i; rfl)
        (fun i ↦ by fin_cases i; norm_num [B])⟩ fun u hu ↦ ?_
      have hnonneg := hu.1
      have hsum := hu.2.1
      have hbud := hu.2.2 0
      rw [Fin.sum_univ_three] at hsum hbud
      rw [bwkLPObj_def, Fin.sum_univ_three]
      simp only [r, c, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hbud ⊢
      have h0 : 0 ≤ u 0 := hnonneg 0
      have h1 : 0 ≤ u 1 := hnonneg 1
      have h2 : 0 ≤ u 2 := hnonneg 2
      linarith
    · let uStar : Fin 3 → ℝ := ![0, 1 / 3, 2 / 3]
      have huStar : bwkLPFeasible c 3 B uStar := by
        refine ⟨fun a ↦ by fin_cases a <;> norm_num [uStar], ?_, fun i ↦ ?_⟩
        · rw [Fin.sum_univ_three]; norm_num [uStar]
        · fin_cases i
          rw [Fin.sum_univ_three]
          norm_num [c, B, uStar]
      have hval : bwkLPObj r 3 uStar = 5 / 2 := by
        rw [bwkLPObj_def, Fin.sum_univ_three]
        norm_num [r, uStar]
      rw [← hval]
      exact bwkLPObj_le_bwkOptLP huStar
  have heq : bwkOptTimeLP r c q B = bwkOptLP r c (totalDemand q) B :=
    bwkOptTimeLP_eq_bwkOptLP
      (fun t ↦ by fin_cases t <;> norm_num [q])
      (by rw [hQ]; norm_num)
      ⟨Pi.single 0 1, bwkLPFeasible_single_null (fun i ↦ by fin_cases i; rfl)
        (fun i ↦ by fin_cases i; norm_num [B])⟩
  refine ⟨r, c, q, B, ?_, ?_, rfl, ?_, ?_, ?_, heq, hopt, ?_, ?_⟩
  · intro a; fin_cases a <;> norm_num [r]
  · intro a i; fin_cases a <;> fin_cases i <;> norm_num [c]
  · intro i; fin_cases i; rfl
  · intro t; fin_cases t <;> norm_num [q]
  · intro i; fin_cases i; norm_num [B]
  · rw [hopt]; norm_num
  · rw [hopt, hQ]; norm_num

end Witness

end ProbabilityTheory

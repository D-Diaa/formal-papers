/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.Queueing.MatrixGeometric
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import TauCeti.Probability.Kernel.Matrix.Basic

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Finite-Buffer Hypoexponential Queues and Geometric Blocking Decay

This module formalizes the finite-buffer single-server hypoexponential queue $M/\mathrm{Hypo}/1/B$
and establishes its exact stationary distribution and unconditional geometric blocking decay, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Finite-buffer generator and uniformization**: the finite state space
   `PaperLib.ProbabilityTheory.HypoQueueFinState`, canonical embedding
   `PaperLib.ProbabilityTheory.hypoFinToInfState`, continuous-time Markov generator
   `PaperLib.ProbabilityTheory.hypoFinGen`, uniformized row-stochastic transition matrix
   `PaperLib.ProbabilityTheory.hypoFinUnifMatrix`, Perron–Frobenius irreducibility, unique positive
   stationary law `PaperLib.ProbabilityTheory.hypoFinStationary`, and invariance for
   `Matrix.rowStochastic.toKernel`.
2. **Exact boundary-level proportionality**: under stability
   `ProbabilityTheory.IsHypoQueueUnderloaded`, `PaperLib.ProbabilityTheory.hypoFinStationary` is
   proportional to the boundary-modified infinite-buffer weight
   `PaperLib.ProbabilityTheory.hypoFinUnnormWeight`.
3. **Cooper's specialization, counterexample, and geometric blocking decay**: the blocking
   probability `PaperLib.ProbabilityTheory.hypoBlockingProb` satisfies Cooper's truncation formula
   when $J = 1$, strictly differs from the naive truncation ratio at $J = 2, B = 0, \lambda = 1/4,
   \mu = (1, 1)$, and decays geometrically at rate
   `PaperLib.ProbabilityTheory.hypoBlockingDecayRate` as $B \to \infty$.

## Main definitions

* `PaperLib.ProbabilityTheory.HypoQueueFinState`, `PaperLib.ProbabilityTheory.hypoFinToInfState`:
  finite state space $\mathcal{S}_B(J)$ and canonical embedding into $\mathcal{S}_\infty(J)$.
* `PaperLib.ProbabilityTheory.hypoFinUnifRate`, `PaperLib.ProbabilityTheory.hypoFinOffDiagRate`,
  `PaperLib.ProbabilityTheory.hypoFinGen`, `PaperLib.ProbabilityTheory.hypoFinUnifMatrix`,
  `PaperLib.ProbabilityTheory.hypoFinUnifStochastic`: generator $Q_B$ and uniformized Markov
  transition matrix $P_B$.
* `PaperLib.ProbabilityTheory.hypoFinStationary`,
  `PaperLib.ProbabilityTheory.hypoFinUnnormWeight`, `PaperLib.ProbabilityTheory.hypoFinNormSum`,
  `PaperLib.ProbabilityTheory.hypoFinNormConst`: stationary distribution $\eta_B$ and unnormalized
  boundary-modified proportionality weights.
* `PaperLib.ProbabilityTheory.hypoBlockingProb`,
  `PaperLib.ProbabilityTheory.hypoBlockingDecayRate`,
  `PaperLib.ProbabilityTheory.hypoBlockingDecayConst`: stationary blocking probability
  $\widetilde{\beta}_B(\lambda, \mu)$ and geometric decay parameters.

## Main results

* `PaperLib.ProbabilityTheory.hypoFinUnifMatrix_mem_rowStochastic`,
  `PaperLib.ProbabilityTheory.isIrreducible_hypoFinUnifMatrix`,
  `PaperLib.ProbabilityTheory.existsUnique_hypoFinStationary`,
  `PaperLib.ProbabilityTheory.invariant_toKernel_hypoFinStationary`: irreducibility, unique
  stationary distribution, and Markov-kernel invariance.
* `PaperLib.ProbabilityTheory.hypoFinUnnormWeight_vecMul_hypoFinGen`,
  `PaperLib.ProbabilityTheory.hypoFinStationary_eq_smul_hypoFinUnnormWeight`,
  `PaperLib.ProbabilityTheory.hypoFinStationary_none`,
  `PaperLib.ProbabilityTheory.hypoFinStationary_some_of_lt`,
  `PaperLib.ProbabilityTheory.hypoFinStationary_full`: exact boundary proportionality to the
  infinite-buffer matrix-geometric law.
* `PaperLib.ProbabilityTheory.hypoBlockingProb_fin_one`,
  `PaperLib.ProbabilityTheory.hypoBlockingProb_two_quarter_one_ne_truncationRatio`: Cooper's
  $J = 1$ truncation formula and the $J = 2, B = 0$ counterexample.
* `PaperLib.ProbabilityTheory.hypoBlockingProb_le_utilization_div_mul_vecL1Norm`,
  `PaperLib.ProbabilityTheory.exists_hypoBlockingProb_le_decayConst_mul_pow`,
  `PaperLib.ProbabilityTheory.exists_hypoBlockingProb_geometric_bound`,
  `PaperLib.ProbabilityTheory.tendsto_hypoBlockingProb_atTop_zero`: unconditional geometric decay
  of the blocking probability as $B \to \infty$.

## References

* S. Asmussen, *Applied Probability and Queues*, 2nd ed., Applications of Mathematics **51**,
  Springer-Verlag, New York (2003), Ch. III & Ch. XII.
* R. B. Cooper, *Introduction to Queueing Theory*, 2nd ed., North-Holland, New York (1981), Ch. 3.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Ch. 8, ISBN 978-0-521-54823-6.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Probability
  Theory and Stochastic Modelling **99**, Springer Nature Switzerland, Ch. 8, Ch. 10 & Ch. 19,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.
* G. Latouche and V. Ramaswami, *Introduction to Matrix Analytic Methods in Stochastic Modeling*,
  ASA-SIAM Series on Statistics and Applied Probability, SIAM, Philadelphia (1999), Ch. 6 & Ch. 8.
* [S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*][meyntweedie1993] (1993),
  1st ed., Springer London, Ch. 4 & Ch. 10, ISBN 978-1-4471-3269-1.
* M. F. Neuts, *Matrix-Geometric Solutions in Stochastic Models: An Algorithmic Approach*,
  Johns Hopkins University Press, Baltimore (1981), Ch. 1 & Ch. 3.
* J. R. Norris, *Markov Chains*, Cambridge Series in Statistical and Probabilistic Mathematics
  **2**, Cambridge University Press (1997), §§1.1, 1.7, and 2.8.
* [E. Seneta, *Non-negative Matrices and Markov Chains*][seneta2006], rev. 2nd ed., Springer
  Series in Statistics, Springer, New York (2006), Ch. 1.

## Tags

queueing theory, hypoexponential service, finite buffer, matrix-geometric, Markov generator,
Perron-Frobenius, blocking probability
-/

public section

open Filter Finset Matrix MeasureTheory
open _root_.ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

private def lastPhase (J : ℕ) [NeZero J] : Fin J :=
  ⟨J - 1, Nat.sub_lt (NeZero.pos J) zero_lt_one⟩

private lemma lastPhase_val_succ (J : ℕ) [NeZero J] : (lastPhase J).val + 1 = J :=
  Nat.sub_add_cancel (NeZero.pos J)

private lemma sum_prod_ite_eq_single {α β : Type*} [Fintype α] [Fintype β]
    {P : α → β → Prop} [∀ a b, Decidable (P a b)] (a₀ : α) (b₀ : β) (f : α → β → ℝ)
    (hp : P a₀ b₀) (huniq : ∀ a b, P a b → a = a₀ ∧ b = b₀) :
    (∑ a : α, ∑ b : β, if P a b then f a b else 0) = f a₀ b₀ := by
  rw [Fintype.sum_eq_single a₀ (fun a ha ↦ sum_eq_zero fun b _ ↦
      ite_eq_right fun h ↦ ha (huniq a b h).1),
    Fintype.sum_eq_single b₀ (fun b hb ↦ ite_eq_right fun h ↦ hb (huniq a₀ b h).2),
    ite_eq_left hp]

section FinStateEmbed

variable {B J : ℕ}

/-- Finite state space $\mathcal{S}_B(J)$ of the $M/\mathrm{Hypo}/1/B$ queue with $B$ waiting slots
(total capacity $B + 1$): `none` is empty, and `some (m, j)` is $m + 1$ customers at phase $j$. -/
abbrev HypoQueueFinState (B J : ℕ) : Type := Option (Fin (B + 1) × Fin J)

/-- Canonical inclusion $\iota : \mathcal{S}_B(J) \hookrightarrow \mathcal{S}_\infty(J)$ mapping
`none` to `none` and `some (m, j)` to `some (m.val, j)`. -/
def hypoFinToInfState : HypoQueueFinState B J → HypoQueueInfState J
  | none => none
  | some (m, j) => some (m.val, j)

/-- Definitional equation for `PaperLib.ProbabilityTheory.hypoFinToInfState`. -/
lemma hypoFinToInfState_def (x : HypoQueueFinState B J) :
    hypoFinToInfState x = match x with | none => none | some (m, j) => some (m.val, j) := by
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.hypoFinToInfState` at the empty state `none`. -/
@[simp, grind =] lemma hypoFinToInfState_none :
    hypoFinToInfState (B := B) (J := J) none = none := by
  rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.hypoFinToInfState` at a busy state `some (m, j)`. -/
@[simp, grind =] lemma hypoFinToInfState_some (m : Fin (B + 1)) (j : Fin J) :
    hypoFinToInfState (some (m, j)) = some (m.val, j) := by
  rfl

/-- The state-space inclusion `PaperLib.ProbabilityTheory.hypoFinToInfState` is injective. -/
theorem hypoFinToInfState_injective :
    Function.Injective (hypoFinToInfState (B := B) (J := J)) := by
  rintro (_ | ⟨n, j⟩) (_ | ⟨m, k⟩) h <;> simp_all [Fin.ext_iff]

/-- Injectivity equivalence for `PaperLib.ProbabilityTheory.hypoFinToInfState`. -/
@[simp, grind =] lemma hypoFinToInfState_inj {x y : HypoQueueFinState B J} :
    hypoFinToInfState x = hypoFinToInfState y ↔ x = y :=
  hypoFinToInfState_injective.eq_iff

/-- Strict uniformization rate $\gamma(\lambda, \mu) = \lambda + \sum_j \mu_j + 1$. -/
noncomputable def hypoFinUnifRate (lam : ℝ) (μ : Fin J → ℝ) : ℝ := lam + ∑ j : Fin J, μ j + 1

/-- Definitional evaluation of `PaperLib.ProbabilityTheory.hypoFinUnifRate`. -/
@[grind =] lemma hypoFinUnifRate_apply (lam : ℝ) (μ : Fin J → ℝ) :
    hypoFinUnifRate lam μ = lam + ∑ j : Fin J, μ j + 1 := by
  rfl

/-- Strict positivity of `PaperLib.ProbabilityTheory.hypoFinUnifRate` for
$\lambda, \mu_j \ge 0$. -/
lemma hypoFinUnifRate_pos {lam : ℝ} {μ : Fin J → ℝ} (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) :
    0 < hypoFinUnifRate lam μ := by
  rw [hypoFinUnifRate_apply]
  linarith [sum_nonneg fun j (_ : j ∈ univ) ↦ hμ j]

end FinStateEmbed

section FinGeneratorAndUniformization

variable {J : ℕ} [NeZero J]

/-- Off-diagonal transition rates of the finite-buffer $M/\mathrm{Hypo}/1/B$ queue, obtained by
restricting `ProbabilityTheory.hypoInfOffDiagRate` along
`PaperLib.ProbabilityTheory.hypoFinToInfState`. -/
def hypoFinOffDiagRate (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) (x y : HypoQueueFinState B J) : ℝ :=
  hypoInfOffDiagRate lam μ (hypoFinToInfState x) (hypoFinToInfState y)

/-- Definitional evaluation of `PaperLib.ProbabilityTheory.hypoFinOffDiagRate`. -/
@[grind =] lemma hypoFinOffDiagRate_apply (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ)
    (x y : HypoQueueFinState B J) : hypoFinOffDiagRate B lam μ x y =
      hypoInfOffDiagRate lam μ (hypoFinToInfState x) (hypoFinToInfState y) := by
  rfl

private lemma hypoFinOffDiagRate_self (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ)
    (x : HypoQueueFinState B J) : hypoFinOffDiagRate B lam μ x x = 0 :=
  hypoInfOffDiagRate_self lam μ (hypoFinToInfState x)

private lemma sum_erase_hypoFinOffDiagRate_eq_sum (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ)
    (x : HypoQueueFinState B J) : ∑ y ∈ univ.erase x, hypoFinOffDiagRate B lam μ x y =
      ∑ y : HypoQueueFinState B J, hypoFinOffDiagRate B lam μ x y := by
  rw [← add_sum_erase _ _ (mem_univ x), hypoFinOffDiagRate_self, zero_add]

/-- Continuous-time Markov generator matrix $Q_B$ of the finite-buffer $M/\mathrm{Hypo}/1/B$ queue,
with off-diagonal rates `PaperLib.ProbabilityTheory.hypoFinOffDiagRate` and diagonal
$-\sum_{y \ne x} Q_B(x, y)$. -/
noncomputable def hypoFinGen (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) :
    Matrix (HypoQueueFinState B J) (HypoQueueFinState B J) ℝ := Matrix.of fun x y ↦
    if x = y then -∑ z ∈ univ.erase x, hypoFinOffDiagRate B lam μ x z
    else hypoFinOffDiagRate B lam μ x y

/-- Definitional equation for `PaperLib.ProbabilityTheory.hypoFinGen`. -/
lemma hypoFinGen_def (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) : hypoFinGen B lam μ = Matrix.of fun x y ↦
      if x = y then -∑ z ∈ univ.erase x, hypoFinOffDiagRate B lam μ x z
      else hypoFinOffDiagRate B lam μ x y := by
  rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.hypoFinGen`. -/
lemma hypoFinGen_apply (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) (x y : HypoQueueFinState B J) :
    hypoFinGen B lam μ x y = if x = y then -∑ z ∈ univ.erase x, hypoFinOffDiagRate B lam μ x z
      else hypoFinOffDiagRate B lam μ x y := by
  rfl

/-- Diagonal entry $Q_B(x, x) = -\sum_{y \ne x} Q_B(x, y)$ of
`PaperLib.ProbabilityTheory.hypoFinGen`. -/
@[simp, grind =] lemma hypoFinGen_self (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ)
    (x : HypoQueueFinState B J) :
    hypoFinGen B lam μ x x = -∑ y ∈ univ.erase x, hypoFinOffDiagRate B lam μ x y := by
  simp only [hypoFinGen_apply, ↓reduceIte]

/-- Off-diagonal entry of `PaperLib.ProbabilityTheory.hypoFinGen` for distinct states $x \ne y$. -/
@[grind =] lemma hypoFinGen_of_ne (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ)
    {x y : HypoQueueFinState B J} (hxy : x ≠ y) :
    hypoFinGen B lam μ x y = hypoFinOffDiagRate B lam μ x y := by
  simp only [hypoFinGen_apply, hxy, ↓reduceIte]

/-- Off-diagonal entries of `PaperLib.ProbabilityTheory.hypoFinGen` are nonnegative for
$\lambda \ge 0$ and $\mu_j \ge 0$. -/
theorem hypoFinGen_nonneg_of_ne (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) {x y : HypoQueueFinState B J} (hxy : x ≠ y) :
    0 ≤ hypoFinGen B lam μ x y := by
  have hne : hypoFinToInfState x ≠ hypoFinToInfState y := hypoFinToInfState_injective.ne hxy
  rw [hypoFinGen_of_ne B lam μ hxy, hypoFinOffDiagRate_apply, ← hypoInfGen_of_ne lam μ hne]
  exact hypoInfGen_nonneg_of_ne hlam hμ hne

/-- Conservative row-sum identity $\sum_y Q_B(x, y) = 0$ for every $x \in \mathcal{S}_B(J)$. -/
@[grind =] theorem sum_hypoFinGen_row (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ)
    (x : HypoQueueFinState B J) : ∑ y : HypoQueueFinState B J, hypoFinGen B lam μ x y = 0 := by
  rw [← add_sum_erase _ _ (mem_univ x), hypoFinGen_self,
    sum_congr rfl fun y hy ↦ hypoFinGen_of_ne B lam μ (ne_of_mem_erase hy).symm, neg_add_cancel]

/-- Vector form $Q_B \mathbf{1} = 0$ of row-sum conservation for
`PaperLib.ProbabilityTheory.hypoFinGen`. -/
lemma hypoFinGen_mulVec_one (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) : hypoFinGen B lam μ *ᵥ 1 = 0 := by
  ext x
  simp only [mulVec, dotProduct, Pi.one_apply, mul_one, sum_hypoFinGen_row, Pi.zero_apply]

private lemma sum_erase_hypoFinOffDiagRate_none (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) :
    ∑ y ∈ univ.erase none, hypoFinOffDiagRate B lam μ none y = lam := by
  rw [sum_erase_hypoFinOffDiagRate_eq_sum, Fintype.sum_option, Fintype.sum_prod_type,
    hypoFinOffDiagRate_self, zero_add]
  simp [hypoFinOffDiagRate_apply, Fin.val_eq_zero_iff, ite_and]

private lemma sum_erase_hypoFinOffDiagRate_some (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ)
    (m : Fin (B + 1)) (j : Fin J) :
    ∑ y ∈ univ.erase (some (m, j)), hypoFinOffDiagRate B lam μ (some (m, j)) y =
      (if m.val = B then 0 else lam) + μ j := by
  rw [sum_erase_hypoFinOffDiagRate_eq_sum, Fintype.sum_option, Fintype.sum_prod_type]
  -- Step 1: Decompose busy-state outgoing rates into arrival, phase step, and completion.
  have hsplit : ∀ (r : Fin (B + 1)) (k : Fin J),
      hypoFinOffDiagRate B lam μ (some (m, j)) (some (r, k)) =
        (if r.val = m.val + 1 ∧ k = j then lam else 0) +
        (if r.val = m.val ∧ j.val + 1 = k.val then μ j else 0) +
        (if m.val = r.val + 1 ∧ j.val + 1 = J ∧ k = 0 then μ j else 0) := fun r k ↦ by
    rw [hypoFinOffDiagRate_apply, hypoFinToInfState_some, hypoFinToInfState_some,
      hypoInfOffDiagRate_some_some]
    split_ifs <;> first | omega | ring
  simp_rw [hsplit, sum_add_distrib]
  -- Step 2: Sum the arrival rate (zero at full buffer `m.val = B`).
  have harr : (∑ r : Fin (B + 1), ∑ k : Fin J,
      if r.val = m.val + 1 ∧ k = j then lam else 0) = if m.val = B then 0 else lam := by
    by_cases hmB : m.val = B
    · rw [ite_eq_left hmB]
      exact sum_eq_zero fun r _ ↦ sum_eq_zero fun _ _ ↦ ite_eq_right fun ⟨hr, _⟩ ↦ by omega
    · rw [ite_eq_right hmB]
      exact sum_prod_ite_eq_single ⟨m.val + 1, by omega⟩ j (fun _ _ ↦ lam) ⟨rfl, rfl⟩
        fun r k ⟨hr, hk⟩ ↦ ⟨Fin.ext hr, hk⟩
  -- Step 3: Sum the service transition rates (next phase, empty state, or level drop).
  have hsvc : hypoFinOffDiagRate B lam μ (some (m, j)) none +
      ((∑ r : Fin (B + 1), ∑ k : Fin J, if r.val = m.val ∧ j.val + 1 = k.val then μ j else 0) +
      (∑ r : Fin (B + 1), ∑ k : Fin J,
        if m.val = r.val + 1 ∧ j.val + 1 = J ∧ k = 0 then μ j else 0)) = μ j := by
    rw [hypoFinOffDiagRate_apply, hypoFinToInfState_some, hypoFinToInfState_none,
      hypoInfOffDiagRate_some_none]
    by_cases hj : j.val + 1 < J
    · have hjJ : j.val + 1 ≠ J := ne_of_lt hj
      simp only [hjJ, and_false, false_and, ↓reduceIte, sum_const_zero, zero_add, add_zero]
      exact sum_prod_ite_eq_single m ⟨j.val + 1, hj⟩ (fun _ _ ↦ μ j) ⟨rfl, rfl⟩
        fun r k ⟨hr, hk⟩ ↦ ⟨Fin.ext hr, Fin.ext hk.symm⟩
    · have hjJ : j.val + 1 = J := by omega
      rw [sum_eq_zero fun _ _ ↦ sum_eq_zero fun k _ ↦ ite_eq_right fun ⟨_, hk⟩ ↦ by omega,
        zero_add]
      by_cases hm0 : m.val = 0
      · simp [hm0, hjJ]
      · rw [ite_eq_right (fun ⟨h, _⟩ ↦ hm0 h), zero_add]
        exact sum_prod_ite_eq_single ⟨m.val - 1, by omega⟩ 0 (fun _ _ ↦ μ j)
          ⟨by dsimp only; omega, hjJ, rfl⟩
          fun r k ⟨hmr, _, hk0⟩ ↦ ⟨Fin.ext (by dsimp only; omega), hk0⟩
  linarith [harr, hsvc]

/-- Explicit diagonal entry $Q_B(\varnothing, \varnothing) = -\lambda$ at the empty state. -/
theorem hypoFinGen_none_none (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) :
    hypoFinGen B lam μ none none = -lam := by
  rw [hypoFinGen_self, sum_erase_hypoFinOffDiagRate_none]

/-- Explicit diagonal entry $Q_B((m, j), (m, j)) = -(\mathbf{1}_{m \ne B}\,\lambda) - \mu_j$:
arrivals are admitted at rate $\lambda$ for $m < B$ and blocked at the full boundary $m = B$. -/
theorem hypoFinGen_some_some (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) (m : Fin (B + 1)) (j : Fin J) :
    hypoFinGen B lam μ (some (m, j)) (some (m, j)) = -(if m.val = B then 0 else lam) - μ j := by
  rw [hypoFinGen_self, sum_erase_hypoFinOffDiagRate_some]
  ring

/-- Uniformized transition matrix $P_B = I + \gamma(\lambda, \mu)^{-1} Q_B$ of
$M/\mathrm{Hypo}/1/B$. -/
noncomputable def hypoFinUnifMatrix (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) :
    Matrix (HypoQueueFinState B J) (HypoQueueFinState B J) ℝ :=
  1 + (hypoFinUnifRate lam μ)⁻¹ • hypoFinGen B lam μ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.hypoFinUnifMatrix`. -/
lemma hypoFinUnifMatrix_def (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) :
    hypoFinUnifMatrix B lam μ = 1 + (hypoFinUnifRate lam μ)⁻¹ • hypoFinGen B lam μ := by
  rfl

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.hypoFinUnifMatrix`. -/
@[grind =] lemma hypoFinUnifMatrix_apply (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ)
    (x y : HypoQueueFinState B J) : hypoFinUnifMatrix B lam μ x y =
      (1 : Matrix (HypoQueueFinState B J) (HypoQueueFinState B J) ℝ) x y +
        (hypoFinUnifRate lam μ)⁻¹ * hypoFinGen B lam μ x y := by
  simp only [hypoFinUnifMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Every diagonal entry of `PaperLib.ProbabilityTheory.hypoFinUnifMatrix` is strictly positive for
$\lambda, \mu_j \ge 0$. -/
theorem hypoFinUnifMatrix_diag_pos (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) (x : HypoQueueFinState B J) :
    0 < hypoFinUnifMatrix B lam μ x x := by
  have hγ : 0 < hypoFinUnifRate lam μ := hypoFinUnifRate_pos hlam hμ
  have hout_lt : -hypoFinGen B lam μ x x < hypoFinUnifRate lam μ * 1 := by
    rw [mul_one, hypoFinUnifRate_apply]
    have hsum_nn : 0 ≤ ∑ i : Fin J, μ i := sum_nonneg fun i _ ↦ hμ i
    rcases x with _ | ⟨m, j⟩
    · rw [hypoFinGen_none_none]
      linarith
    · rw [hypoFinGen_some_some]
      have hj_le : μ j ≤ ∑ i : Fin J, μ i := single_le_sum (fun i _ ↦ hμ i) (mem_univ j)
      split_ifs <;> linarith
  rw [hypoFinUnifMatrix_apply, one_apply_eq]
  linarith [(inv_mul_lt_iff₀ hγ).mpr hout_lt]

/-- `PaperLib.ProbabilityTheory.hypoFinUnifMatrix` is row-stochastic whenever $\lambda \ge 0$ and
$\mu_j \ge 0$ for all $j$. -/
theorem hypoFinUnifMatrix_mem_rowStochastic (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) :
    hypoFinUnifMatrix B lam μ ∈ Matrix.rowStochastic ℝ (HypoQueueFinState B J) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun x y ↦ ?_, ?_⟩
  · by_cases hxy : x = y
    · subst hxy
      exact (hypoFinUnifMatrix_diag_pos B hlam hμ x).le
    · rw [hypoFinUnifMatrix_apply, one_apply_ne hxy, zero_add]
      exact mul_nonneg (inv_nonneg.mpr (hypoFinUnifRate_pos hlam hμ).le)
        (hypoFinGen_nonneg_of_ne B hlam hμ hxy)
  · rw [hypoFinUnifMatrix_def, add_mulVec, one_mulVec, smul_mulVec, hypoFinGen_mulVec_one,
      smul_zero, add_zero]

private lemma hypoFinUnifMatrix_hom_of_pos (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) {x y : HypoQueueFinState B J}
    (hxy : x ≠ y) (hr : 0 < hypoFinOffDiagRate B lam μ x y) :
    Nonempty (@Quiver.Hom _ (hypoFinUnifMatrix B lam μ).toQuiver x y) := by
  let _ : Quiver (HypoQueueFinState B J) := (hypoFinUnifMatrix B lam μ).toQuiver
  refine ⟨PLift.up ?_⟩
  rw [hypoFinUnifMatrix_apply, one_apply_ne hxy, zero_add, hypoFinGen_of_ne B lam μ hxy]
  exact mul_pos (inv_pos.mpr (hypoFinUnifRate_pos hlam hμ)) hr

private lemma nonempty_path_phase_le (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 < μ j) (m : Fin (B + 1)) :
    ∀ (d : ℕ) (i j : Fin J), j.val - i.val = d → i ≤ j →
      Nonempty (@Quiver.Path _ (hypoFinUnifMatrix B lam μ).toQuiver
        (some (m, i)) (some (m, j))) := by
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j ↦ (hμ j).le
  intro d
  let _ : Quiver (HypoQueueFinState B J) := (hypoFinUnifMatrix B lam μ).toQuiver
  induction d with
  | zero =>
    intro i j hd hij
    have hij_eq : i = j := Fin.ext (by have := Fin.le_def.mp hij; omega)
    exact ⟨hij_eq ▸ .nil⟩
  | succ d ih =>
    intro i j hd hij
    let is : Fin J := ⟨i.val + 1, by have := j.isLt; have := Fin.le_def.mp hij; omega⟩
    obtain ⟨p⟩ := ih is j (by dsimp only [is]; omega) (Fin.le_def.mpr (by dsimp only [is]; omega))
    obtain ⟨e⟩ := hypoFinUnifMatrix_hom_of_pos B hlam hμ_nn (x := some (m, i))
      (y := some (m, is)) (by simp [Fin.ext_iff, is]) (by
        simp only [hypoFinOffDiagRate_apply, hypoFinToInfState_some, hypoInfOffDiagRate_some_some,
          Nat.left_eq_add, one_ne_zero, false_and, ↓reduceIte, is, and_self]
        exact hμ i)
    exact ⟨(Quiver.Path.nil.cons e).comp p⟩

private lemma nonempty_path_none_to_zero (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 ≤ μ j) :
    ∀ (r : ℕ) (hr : r ≤ B), Nonempty (@Quiver.Path _ (hypoFinUnifMatrix B lam μ).toQuiver
      (none : HypoQueueFinState B J) (some (⟨r, Nat.lt_succ_of_le hr⟩, 0))) := by
  intro r
  let _ : Quiver (HypoQueueFinState B J) := (hypoFinUnifMatrix B lam μ).toQuiver
  induction r with
  | zero =>
    intro hr
    obtain ⟨e⟩ := hypoFinUnifMatrix_hom_of_pos B hlam.le hμ (x := (none : HypoQueueFinState B J))
      (y := some (⟨0, Nat.lt_succ_of_le hr⟩, 0)) (by simp) (by
        simp only [hypoFinOffDiagRate_apply, hypoFinToInfState_none, hypoFinToInfState_some,
          hypoInfOffDiagRate_none_some, and_self, ↓reduceIte]
        exact hlam)
    exact ⟨Quiver.Path.nil.cons e⟩
  | succ r ih =>
    intro hr
    obtain ⟨p⟩ := ih (Nat.le_of_succ_le hr)
    obtain ⟨e⟩ := hypoFinUnifMatrix_hom_of_pos B hlam.le hμ
      (x := some (⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩, 0))
      (y := some (⟨r + 1, Nat.lt_succ_of_le hr⟩, 0)) (by simp [Fin.ext_iff]) (by
        simp only [hypoFinOffDiagRate_apply, hypoFinToInfState_some, hypoInfOffDiagRate_some_some,
          and_self, ↓reduceIte]
        exact hlam)
    exact ⟨p.cons e⟩

private lemma nonempty_path_last_to_none (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 < μ j) :
    ∀ (r : ℕ) (hr : r ≤ B), Nonempty (@Quiver.Path _ (hypoFinUnifMatrix B lam μ).toQuiver
      (some ((⟨r, Nat.lt_succ_of_le hr⟩ : Fin (B + 1)), lastPhase J))
      (none : HypoQueueFinState B J)) := by
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j ↦ (hμ j).le
  have hjlast : (lastPhase J).val + 1 = J := lastPhase_val_succ J
  intro r
  let _ : Quiver (HypoQueueFinState B J) := (hypoFinUnifMatrix B lam μ).toQuiver
  induction r with
  | zero =>
    intro hr
    obtain ⟨e⟩ := hypoFinUnifMatrix_hom_of_pos B hlam hμ_nn
      (x := some (⟨0, Nat.lt_succ_of_le hr⟩, lastPhase J)) (y := none) (by simp) (by
        simp only [hypoFinOffDiagRate_apply, hypoFinToInfState_some, hypoFinToInfState_none,
          hypoInfOffDiagRate_some_none, hjlast, and_self, ↓reduceIte]
        exact hμ (lastPhase J))
    exact ⟨Quiver.Path.nil.cons e⟩
  | succ r ih =>
    intro hr
    let mr1 : Fin (B + 1) := ⟨r + 1, Nat.lt_succ_of_le hr⟩
    let mr : Fin (B + 1) := ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩
    obtain ⟨e1⟩ := hypoFinUnifMatrix_hom_of_pos B hlam hμ_nn
      (x := some (mr1, lastPhase J)) (y := some (mr, (0 : Fin J))) (fun hc ↦ by
        have hv := congr_arg (fun p : Fin (B + 1) × Fin J ↦ p.1.val) (Option.some.inj hc)
        dsimp only [mr1, mr] at hv
        omega) (by
          simp only [hypoFinOffDiagRate_apply, hypoFinToInfState_some, hypoInfOffDiagRate_some_some,
            mr1, mr, show r ≠ r + 1 + 1 by omega, show r ≠ r + 1 by omega, false_and, ↓reduceIte,
            hjlast, and_self]
          exact hμ (lastPhase J))
    obtain ⟨p_mid⟩ := nonempty_path_phase_le B hlam hμ mr _ 0 (lastPhase J) rfl (Fin.zero_le _)
    obtain ⟨p_end⟩ := ih (Nat.le_of_succ_le hr)
    exact ⟨((Quiver.Path.nil.cons e1).comp p_mid).comp p_end⟩

/-- `PaperLib.ProbabilityTheory.hypoFinUnifMatrix` is irreducible whenever $\lambda > 0$ and
$\mu_j > 0$ for all $j$. -/
theorem isIrreducible_hypoFinUnifMatrix (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) : (hypoFinUnifMatrix B lam μ).IsIrreducible := by
  let _ : Quiver (HypoQueueFinState B J) := (hypoFinUnifMatrix B lam μ).toQuiver
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j ↦ (hμ j).le
  -- Step 1: Connect every state to `none` by completing phases and stepping down levels.
  have hto : ∀ x : HypoQueueFinState B J, Nonempty (Quiver.Path x none) := by
    rintro (_ | ⟨m, j⟩)
    · exact ⟨.nil⟩
    · have hj_le : j ≤ lastPhase J := Fin.le_def.mpr (by dsimp only [lastPhase]; omega)
      obtain ⟨p1⟩ := nonempty_path_phase_le B hlam.le hμ m _ j (lastPhase J) rfl hj_le
      obtain ⟨p2⟩ := nonempty_path_last_to_none B hlam.le hμ m.val (Nat.le_of_lt_succ m.isLt)
      exact ⟨p1.comp p2⟩
  -- Step 2: Connect `none` to every state by Poisson arrivals and phase progressions.
  have hfrom : ∀ y : HypoQueueFinState B J, Nonempty (Quiver.Path none y) := by
    rintro (_ | ⟨m, j⟩)
    · exact ⟨.nil⟩
    · obtain ⟨p1⟩ := nonempty_path_none_to_zero B hlam hμ_nn m.val (Nat.le_of_lt_succ m.isLt)
      obtain ⟨p2⟩ := nonempty_path_phase_le B hlam.le hμ m _ 0 j rfl (Fin.zero_le j)
      exact ⟨p1.comp p2⟩
  -- Step 3: Conclude strong connectivity using the positive self-loop at `none`.
  refine ⟨(hypoFinUnifMatrix_mem_rowStochastic B hlam.le hμ_nn).1,
    Quiver.IsStronglyConnected.isSStronglyConnected_of_hom (fun x y ↦ ?_)
      (PLift.up (hypoFinUnifMatrix_diag_pos B hlam.le hμ_nn none))⟩
  obtain ⟨p1⟩ := hto x
  obtain ⟨p2⟩ := hfrom y
  exact ⟨p1.comp p2⟩

/-- `(PaperLib.ProbabilityTheory.hypoFinUnifMatrix B lam μ)ᵀ` is irreducible whenever $\lambda > 0$
and $\mu_j > 0$. -/
theorem isIrreducible_transpose_hypoFinUnifMatrix (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) : (hypoFinUnifMatrix B lam μ)ᵀ.IsIrreducible :=
  (isIrreducible_hypoFinUnifMatrix B hlam hμ).transpose

/-- Equivalence between discrete-time stationarity $\pi^\top P_B = \pi^\top$ and continuous-time
balance $\pi^\top Q_B = 0$ for $\lambda \ge 0$ and $\mu_j \ge 0$. -/
lemma vecMul_hypoFinUnifMatrix_eq_self_iff (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) (π : HypoQueueFinState B J → ℝ) :
    π ᵥ* hypoFinUnifMatrix B lam μ = π ↔ π ᵥ* hypoFinGen B lam μ = 0 := by
  have hγ : hypoFinUnifRate lam μ ≠ 0 := (hypoFinUnifRate_pos hlam hμ).ne'
  rw [hypoFinUnifMatrix_def, vecMul_add, vecMul_one, vecMul_smul, add_eq_left,
    smul_eq_zero_iff_right (inv_ne_zero hγ)]

private lemma exists_pos_stationary_hypoFinGen (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) :
    ∃ π₀ : HypoQueueFinState B J → ℝ, IsProbDist π₀ ∧ (∀ x, 0 < π₀ x) ∧
      π₀ ᵥ* hypoFinGen B lam μ = 0 ∧
      ∀ π : HypoQueueFinState B J → ℝ, π ᵥ* hypoFinGen B lam μ = 0 → ∃ c : ℝ, π = c • π₀ := by
  -- Step 1: Apply Perron–Frobenius to the irreducible transpose `(hypoFinUnifMatrix B lam μ)ᵀ`.
  set P := hypoFinUnifMatrix B lam μ
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j ↦ (hμ j).le
  have hP_stoch := hypoFinUnifMatrix_mem_rowStochastic B hlam.le hμ_nn
  have hPT := isIrreducible_transpose_hypoFinUnifMatrix B hlam hμ
  obtain ⟨r, _, v, hv, hPv⟩ := hPT.exists_mulVec_eq_smul
  have hv_sum_pos : 0 < v ⬝ᵥ (1 : HypoQueueFinState B J → ℝ) :=
    sum_pos (fun x _ ↦ by simp only [Pi.one_apply, mul_one]; exact hv x) univ_nonempty
  have hr1 : r * (v ⬝ᵥ 1) = v ⬝ᵥ 1 := by
    calc r * (v ⬝ᵥ 1) = (r • v) ⬝ᵥ 1 := (smul_dotProduct r v 1).symm
      _ = (v ᵥ* P) ⬝ᵥ 1 := by rw [← mulVec_transpose, hPv]
      _ = v ⬝ᵥ (P *ᵥ 1) := (dotProduct_mulVec v P 1).symm
      _ = v ⬝ᵥ 1 := by rw [hP_stoch.2]
  have hr_eq : r = 1 := mul_right_cancel₀ hv_sum_pos.ne' (hr1.trans (one_mul _).symm)
  -- Step 2: Normalize the Perron eigenvector `v` to a strictly positive probability law `π₀`.
  let s : ℝ := ∑ x : HypoQueueFinState B J, v x
  have hs_pos : 0 < s := sum_pos (fun x _ ↦ hv x) univ_nonempty
  let π₀ : HypoQueueFinState B J → ℝ := s⁻¹ • v
  have hπ₀_pos : ∀ x, 0 < π₀ x := fun x ↦ mul_pos (inv_pos.mpr hs_pos) (hv x)
  have hπ₀_prob : IsProbDist π₀ := isProbDist_iff.mpr ⟨fun x ↦ (hπ₀_pos x).le, by
    simp only [π₀, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hs_pos.ne'⟩
  have hPπ₀ : Pᵀ *ᵥ π₀ = (1 : ℝ) • π₀ := by
    dsimp only [π₀]
    rw [mulVec_smul, hPv, hr_eq, one_smul, one_smul]
  -- Step 3: Transfer stationarity to `Q_B` and deduce uniqueness up to scalars.
  have hπ₀_stat : π₀ ᵥ* hypoFinGen B lam μ = 0 := by
    rw [← vecMul_hypoFinUnifMatrix_eq_self_iff B hlam.le hμ_nn, ← mulVec_transpose]
    simpa only [one_smul] using hPπ₀
  refine ⟨π₀, hπ₀_prob, hπ₀_pos, hπ₀_stat, fun π hπ_stat ↦ ?_⟩
  refine hPT.exists_eq_smul_of_mulVec_eq_smul hπ₀_pos hPπ₀ ?_
  rw [mulVec_transpose, one_smul]
  exact (vecMul_hypoFinUnifMatrix_eq_self_iff B hlam.le hμ_nn π).mpr hπ_stat

/-- **Existence and Uniqueness of the Finite-Buffer Stationary Distribution**: whenever
$\lambda > 0$ and $\mu_j > 0$ for all $j$, there exists a unique probability distribution $\pi$ on
`PaperLib.ProbabilityTheory.HypoQueueFinState B J` satisfying $\pi^\top Q_B = 0$. -/
theorem existsUnique_hypoFinStationary (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) :
    ∃! π : HypoQueueFinState B J → ℝ, IsProbDist π ∧ π ᵥ* hypoFinGen B lam μ = 0 := by
  obtain ⟨π₀, hprob₀, _, hstat₀, hspan⟩ := exists_pos_stationary_hypoFinGen B hlam hμ
  refine ⟨π₀, ⟨hprob₀, hstat₀⟩, fun π ⟨hprob, hstat⟩ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hspan π hstat
  have hc : c = 1 := by
    have h1 := hprob.sum_eq_one
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hprob₀.sum_eq_one, mul_one] at h1
    exact h1
  rw [hc, one_smul]

/-- Stationary probability distribution $\eta_B$ of $M/\mathrm{Hypo}/1/B$, equal to the unique
stationary law when $\lambda, \mu_j > 0$ and to `Pi.single none 1` otherwise. -/
noncomputable def hypoFinStationary (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) :
    HypoQueueFinState B J → ℝ :=
  @dite _ (0 < lam ∧ ∀ j, 0 < μ j) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_hypoFinStationary B h.1 h.2).choose) (fun _ ↦ Pi.single none 1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.hypoFinStationary`. -/
lemma hypoFinStationary_def (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) :
    hypoFinStationary B lam μ = @dite _ (0 < lam ∧ ∀ j, 0 < μ j) (Classical.propDecidable _)
      (fun h ↦ (existsUnique_hypoFinStationary B h.1 h.2).choose)
      (fun _ ↦ Pi.single none 1) := by
  rfl

/-- `PaperLib.ProbabilityTheory.hypoFinStationary` is always a probability distribution on
`PaperLib.ProbabilityTheory.HypoQueueFinState B J`. -/
theorem isProbDist_hypoFinStationary (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) :
    IsProbDist (hypoFinStationary B lam μ) := by
  rw [hypoFinStationary_def]
  split_ifs with h
  · exact (existsUnique_hypoFinStationary B h.1 h.2).choose_spec.1.1
  · exact isProbDist_pi_single none

/-- Continuous-time global balance $\eta_B^\top Q_B = 0$ when $\lambda > 0$ and $\mu_j > 0$. -/
theorem hypoFinStationary_vecMul_hypoFinGen (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) : hypoFinStationary B lam μ ᵥ* hypoFinGen B lam μ = 0 := by
  have h : 0 < lam ∧ ∀ j, 0 < μ j := ⟨hlam, hμ⟩
  rw [hypoFinStationary_def, dite_eq_left h]
  exact (existsUnique_hypoFinStationary B h.1 h.2).choose_spec.1.2

/-- Discrete-time stationarity $\eta_B^\top P_B = \eta_B^\top$ when $\lambda, \mu_j > 0$. -/
theorem hypoFinStationary_vecMul_hypoFinUnifMatrix (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) :
    hypoFinStationary B lam μ ᵥ* hypoFinUnifMatrix B lam μ = hypoFinStationary B lam μ :=
  (vecMul_hypoFinUnifMatrix_eq_self_iff B hlam.le (fun j ↦ (hμ j).le) _).mpr
    (hypoFinStationary_vecMul_hypoFinGen B hlam hμ)

/-- Every probability distribution $\pi$ solving $\pi^\top Q_B = 0$ equals
`PaperLib.ProbabilityTheory.hypoFinStationary` when $\lambda > 0$ and $\mu_j > 0$. -/
theorem eq_hypoFinStationary_of_stationary (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) {π : HypoQueueFinState B J → ℝ}
    (hπ : IsProbDist π) (hstat : π ᵥ* hypoFinGen B lam μ = 0) :
    π = hypoFinStationary B lam μ := by
  have h : 0 < lam ∧ ∀ j, 0 < μ j := ⟨hlam, hμ⟩
  rw [hypoFinStationary_def, dite_eq_left h]
  exact (existsUnique_hypoFinStationary B h.1 h.2).choose_spec.2 π ⟨hπ, hstat⟩

/-- Strict statewise positivity $\eta_B(x) > 0$ whenever $\lambda > 0$ and $\mu_j > 0$. -/
theorem hypoFinStationary_pos (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) (x : HypoQueueFinState B J) :
    0 < hypoFinStationary B lam μ x := by
  obtain ⟨π₀, hprob₀, hpos₀, hstat₀, _⟩ := exists_pos_stationary_hypoFinGen B hlam hμ
  rw [← eq_hypoFinStationary_of_stationary B hlam hμ hprob₀ hstat₀]
  exact hpos₀ x

/-- Bundled `ℝ≥0`-valued row-stochastic uniformized matrix of $M/\mathrm{Hypo}/1/B$ for
$\lambda \ge 0$ and $\mu_j \ge 0$, suitable for `Matrix.rowStochastic.toKernel`. -/
noncomputable def hypoFinUnifStochastic (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) : Matrix.rowStochastic ℝ≥0 (HypoQueueFinState B J) :=
  ⟨Matrix.of fun x y ↦ Real.toNNReal (hypoFinUnifMatrix B lam μ x y), by
    have hstoch := hypoFinUnifMatrix_mem_rowStochastic B hlam hμ
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ NNReal.zero_le_coe, fun x ↦ ?_⟩
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, NNReal.coe_one, ← Matrix.sum_row_of_mem_rowStochastic hstoch x]
    exact sum_congr rfl fun y _ ↦ Real.coe_toNNReal _ (hstoch.1 x y)⟩

/-- Underlying `ℝ≥0` matrix of `PaperLib.ProbabilityTheory.hypoFinUnifStochastic`. -/
lemma hypoFinUnifStochastic_def (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) : (hypoFinUnifStochastic B hlam hμ).val =
      Matrix.of fun x y ↦ Real.toNNReal (hypoFinUnifMatrix B lam μ x y) := by
  rfl

/-- Entrywise `ℝ≥0` evaluation of `PaperLib.ProbabilityTheory.hypoFinUnifStochastic`. -/
@[grind =] lemma hypoFinUnifStochastic_coe_apply (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) (x y : HypoQueueFinState B J) :
    (hypoFinUnifStochastic B hlam hμ).val x y = Real.toNNReal (hypoFinUnifMatrix B lam μ x y) := by
  rfl

/-- Coercion of an entry of `PaperLib.ProbabilityTheory.hypoFinUnifStochastic` back to `ℝ` recovers
`PaperLib.ProbabilityTheory.hypoFinUnifMatrix`. -/
@[simp, grind =] lemma hypoFinUnifStochastic_toReal_apply (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 ≤ lam) (hμ : ∀ j, 0 ≤ μ j) (x y : HypoQueueFinState B J) :
    ((hypoFinUnifStochastic B hlam hμ).val x y : ℝ) = hypoFinUnifMatrix B lam μ x y :=
  Real.coe_toNNReal _ ((hypoFinUnifMatrix_mem_rowStochastic B hlam hμ).1 x y)

/-- **Markov-Kernel Stationarity Bridge**: when $\lambda > 0$ and $\mu_j > 0$, the measure induced
by `PaperLib.ProbabilityTheory.hypoFinStationary` via `ProbabilityTheory.IsProbDist.toPMF` is
invariant under `Matrix.rowStochastic.toKernel`. -/
theorem invariant_toKernel_hypoFinStationary (B : ℕ)
    [MeasurableSpace (HypoQueueFinState B J)] [MeasurableSingletonClass (HypoQueueFinState B J)]
    {lam : ℝ} {μ : Fin J → ℝ} (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) : (Matrix.rowStochastic.toKernel
      (hypoFinUnifStochastic B hlam.le fun j ↦ (hμ j).le)).Invariant
      (isProbDist_hypoFinStationary B lam μ).toPMF.toMeasure := by
  rw [Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul]
  ext y
  have hreal : ∀ x : HypoQueueFinState B J,
      (((isProbDist_hypoFinStationary B lam μ).toPMF x).toNNReal : ℝ) =
        hypoFinStationary B lam μ x := fun x ↦ by
    rw [ENNReal.coe_toNNReal_eq_toReal, (isProbDist_hypoFinStationary B lam μ).toReal_toPMF_apply]
  simp only [vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul, hreal,
    hypoFinUnifStochastic_toReal_apply]
  exact congr_fun (hypoFinStationary_vecMul_hypoFinUnifMatrix B hlam hμ) y

end FinGeneratorAndUniformization

section FinBoundaryProportionality

variable {J : ℕ} [NeZero J]

/-- Unnormalized finite-buffer stationary weight $w_B$ agreeing with
`ProbabilityTheory.hypoInfStationary` on levels $0, \dots, B$ and equal to
$\frac{\lambda}{\mu_j} \sum_{i \le j} \widetilde{\boldsymbol{\eta}}(B, i)$ at the full boundary
$m = B$. -/
noncomputable def hypoFinUnnormWeight (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) :
    HypoQueueFinState B J → ℝ
  | none => hypoInfStationary lam μ none
  | some (m, j) => if m.val < B then hypoInfStationary lam μ (some (m.val, j))
      else lam / μ j * ∑ i ∈ Iic j, hypoInfLevelVec lam μ B i

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.hypoFinUnnormWeight`. -/
lemma hypoFinUnnormWeight_def (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) (x : HypoQueueFinState B J) :
    hypoFinUnnormWeight B lam μ x = match x with
      | none => hypoInfStationary lam μ none
      | some (m, j) => if m.val < B then hypoInfStationary lam μ (some (m.val, j))
          else lam / μ j * ∑ i ∈ Iic j, hypoInfLevelVec lam μ B i := by
  rfl

/-- Unnormalized finite-buffer weight at the empty state `none`. -/
@[simp, grind =] lemma hypoFinUnnormWeight_none (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) :
    hypoFinUnnormWeight B lam μ none = hypoInfStationary lam μ none := by
  rfl

/-- Unnormalized finite-buffer weight at an occupied state `some (m, j)`. -/
@[simp, grind =] lemma hypoFinUnnormWeight_some (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ)
    (m : Fin (B + 1)) (j : Fin J) : hypoFinUnnormWeight B lam μ (some (m, j)) =
      if m.val < B then hypoInfStationary lam μ (some (m.val, j))
      else lam / μ j * ∑ i ∈ Iic j, hypoInfLevelVec lam μ B i := by
  rfl

/-- Normalizing partition sum $Z_B = \sum_{x \in \mathcal{S}_B(J)} w_B(x)$. -/
noncomputable def hypoFinNormSum (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) : ℝ :=
  ∑ x : HypoQueueFinState B J, hypoFinUnnormWeight B lam μ x

/-- Unfolding of `PaperLib.ProbabilityTheory.hypoFinNormSum` as the sum of unnormalized
weights. -/
@[grind =] lemma hypoFinNormSum_apply (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) :
    hypoFinNormSum B lam μ = ∑ x : HypoQueueFinState B J, hypoFinUnnormWeight B lam μ x := by
  rfl

/-- Proportionality constant $c_B = Z_B^{-1}$ relating $\eta_B$ and $w_B$. -/
noncomputable def hypoFinNormConst (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) : ℝ :=
  (hypoFinNormSum B lam μ)⁻¹

/-- Unfolding of `PaperLib.ProbabilityTheory.hypoFinNormConst` as `(hypoFinNormSum B lam μ)⁻¹`. -/
@[grind =] lemma hypoFinNormConst_apply (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) :
    hypoFinNormConst B lam μ = (hypoFinNormSum B lam μ)⁻¹ := by
  rfl

/-- Strict positivity $w_B(x) > 0$ under `ProbabilityTheory.IsHypoQueueUnderloaded`. -/
theorem hypoFinUnnormWeight_pos (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (x : HypoQueueFinState B J) :
    0 < hypoFinUnnormWeight B lam μ x := by
  rcases x with _ | ⟨m, j⟩
  · rw [hypoFinUnnormWeight_none, hypoInfStationary_none]
    exact h.one_sub_utilization_pos
  · rw [hypoFinUnnormWeight_some]
    split_ifs with hm
    · exact hypoInfStationary_pos h (some (m.val, j))
    · refine mul_pos (div_pos h.lam_pos (h.mu_pos j)) ?_
      rcases B with _ | k
      · have h00 : 0 < hypoInfLevelVec lam μ 0 0 := by
          rw [hypoInfLevelVec_zero, ite_eq_left rfl, hypoInfStationary_none]
          exact h.one_sub_utilization_pos
        exact lt_of_lt_of_le h00
          (single_le_sum (fun i _ ↦ hypoInfLevelVec_nonneg h 0 i) (mem_Iic.mpr (Fin.zero_le j)))
      · have hkj : 0 < hypoInfLevelVec lam μ (k + 1) j := by
          rw [hypoInfLevelVec_succ]
          exact hypoInfStationary_pos h (some (k, j))
        exact lt_of_lt_of_le hkj
          (single_le_sum (fun i _ ↦ hypoInfLevelVec_nonneg h (k + 1) i) (mem_Iic.mpr le_rfl))

/-- Lower bound $1 - \rho(\lambda, \mu) \le Z_B$ on `PaperLib.ProbabilityTheory.hypoFinNormSum`
under stability. -/
theorem one_sub_hypoQueueUtilization_le_hypoFinNormSum (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    1 - hypoQueueUtilization lam μ ≤ hypoFinNormSum B lam μ := by
  rw [hypoFinNormSum_apply, ← hypoInfStationary_none, ← hypoFinUnnormWeight_none B]
  exact single_le_sum (fun x _ ↦ (hypoFinUnnormWeight_pos B h x).le) (mem_univ none)

/-- Strict positivity $Z_B > 0$ of `PaperLib.ProbabilityTheory.hypoFinNormSum` under
`ProbabilityTheory.IsHypoQueueUnderloaded`. -/
theorem hypoFinNormSum_pos (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) : 0 < hypoFinNormSum B lam μ :=
  lt_of_lt_of_le h.one_sub_utilization_pos (one_sub_hypoQueueUtilization_le_hypoFinNormSum B h)

private lemma hypoFinUnnormWeight_full_last (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) :
    hypoFinUnnormWeight B lam μ (some (Fin.last B, lastPhase J)) =
      lam / μ (lastPhase J) * ∑ i : Fin J, hypoInfLevelVec lam μ B i := by
  rw [hypoFinUnnormWeight_some, Fin.val_last, ite_eq_right (Nat.lt_irrefl B)]
  congr 1
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [mem_Iic, mem_univ, iff_true, Fin.le_def]
  change i.val ≤ J - 1
  have := i.isLt
  omega

private lemma vecMul_hypoFinGen_eq_diag_add_sum (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ)
    (v : HypoQueueFinState B J → ℝ) (y : HypoQueueFinState B J) :
    (v ᵥ* hypoFinGen B lam μ) y = v y * hypoFinGen B lam μ y y +
      ∑ x : HypoQueueFinState B J, v x * hypoFinOffDiagRate B lam μ x y := by
  rw [vecMul, dotProduct, ← add_sum_erase _ _ (mem_univ y),
    ← add_sum_erase univ (fun x ↦ v x * hypoFinOffDiagRate B lam μ x y) (mem_univ y),
    hypoFinOffDiagRate_self, mul_zero, zero_add]
  exact congr_arg (v y * hypoFinGen B lam μ y y + ·)
    (sum_congr rfl fun x hx ↦ by rw [hypoFinGen_of_ne B lam μ (ne_of_mem_erase hx)])

private lemma vecMul_hypoFinGen_none (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ)
    (v : HypoQueueFinState B J → ℝ) : (v ᵥ* hypoFinGen B lam μ) none =
      μ (lastPhase J) * v (some (0, lastPhase J)) - lam * v none := by
  have hjlast : (lastPhase J).val + 1 = J := lastPhase_val_succ J
  rw [vecMul_hypoFinGen_eq_diag_add_sum, hypoFinGen_none_none, Fintype.sum_option,
    Fintype.sum_prod_type, hypoFinOffDiagRate_self, mul_zero, zero_add]
  simp only [hypoFinOffDiagRate_apply, hypoFinToInfState_some, hypoFinToInfState_none,
    hypoInfOffDiagRate_some_none, mul_ite, mul_zero]
  rw [sum_prod_ite_eq_single (0 : Fin (B + 1)) (lastPhase J)
    (fun r k ↦ v (some (r, k)) * μ k) ⟨rfl, hjlast⟩
    fun r k ⟨hr, hk⟩ ↦ ⟨Fin.ext hr, Fin.ext (by dsimp only [lastPhase]; omega)⟩]
  ring

private lemma vecMul_hypoFinGen_some (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ)
    (v : HypoQueueFinState B J → ℝ) (m : Fin (B + 1)) (j : Fin J) :
    (v ᵥ* hypoFinGen B lam μ) (some (m, j)) =
      (if hm0 : 0 < m.val then lam * v (some (⟨m.val - 1, by have := m.isLt; omega⟩, j))
        else if j = 0 then lam * v none else 0) +
      (if hj : 0 < j.val then μ ⟨j.val - 1, by omega⟩ * v (some (m, ⟨j.val - 1, by omega⟩))
        else 0) +
      (if hmB : m.val < B then if j = 0 then
        μ (lastPhase J) * v (some (⟨m.val + 1, Nat.succ_lt_succ hmB⟩, lastPhase J)) else 0
        else 0) -
      ((if m.val < B then lam else 0) + μ j) * v (some (m, j)) := by
  have hjlast : (lastPhase J).val + 1 = J := lastPhase_val_succ J
  have hmB_iff : (if m.val = B then (0 : ℝ) else lam) = if m.val < B then lam else 0 := by
    have := m.isLt
    split_ifs with h1 h2 <;> first | rfl | omega
  rw [vecMul_hypoFinGen_eq_diag_add_sum, hypoFinGen_some_some, hmB_iff, Fintype.sum_option,
    Fintype.sum_prod_type]
  -- Step 1: Decompose incoming transitions into arrival, phase progression, and upper completion.
  have hsplit : ∀ (r : Fin (B + 1)) (i : Fin J),
      v (some (r, i)) * hypoFinOffDiagRate B lam μ (some (r, i)) (some (m, j)) =
        (if m.val = r.val + 1 ∧ j = i then v (some (r, i)) * lam else 0) +
        (if m.val = r.val ∧ i.val + 1 = j.val then v (some (r, i)) * μ i else 0) +
        (if r.val = m.val + 1 ∧ i.val + 1 = J ∧ j = 0 then v (some (r, i)) * μ i else 0) :=
    fun r i ↦ by
      rw [hypoFinOffDiagRate_apply, hypoFinToInfState_some, hypoFinToInfState_some,
        hypoInfOffDiagRate_some_some]
      split_ifs <;> first | omega | ring
  simp_rw [hsplit, sum_add_distrib]
  -- Step 2: Evaluate the incoming arrival flux into `(m, j)`.
  have harr : v none * hypoFinOffDiagRate B lam μ none (some (m, j)) +
      (∑ r : Fin (B + 1), ∑ i : Fin J,
        if m.val = r.val + 1 ∧ j = i then v (some (r, i)) * lam else 0) =
      if hm0 : 0 < m.val then lam * v (some (⟨m.val - 1, by have := m.isLt; omega⟩, j))
      else if j = 0 then lam * v none else 0 := by
    rw [hypoFinOffDiagRate_apply, hypoFinToInfState_none, hypoFinToInfState_some,
      hypoInfOffDiagRate_none_some]
    by_cases hm0 : 0 < m.val
    · let mp : Fin (B + 1) := ⟨m.val - 1, by omega⟩
      rw [dite_eq_left hm0, ite_eq_right (fun ⟨h, _⟩ ↦ hm0.ne' h), mul_zero, zero_add,
        sum_prod_ite_eq_single mp j (fun r i ↦ v (some (r, i)) * lam)
          ⟨by dsimp [mp]; omega, rfl⟩ fun r i ⟨hr, hi⟩ ↦
            ⟨Fin.ext (by dsimp [mp]; omega), hi.symm⟩,
        mul_comm]
    · have hm_eq0 : m.val = 0 := by omega
      rw [dite_eq_right hm0]
      simp only [hm_eq0, Nat.zero_ne_add_one, false_and, ↓reduceIte, sum_const_zero, add_zero,
        true_and]
      split_ifs <;> ring
  -- Step 3: Evaluate the incoming phase-step flux into `(m, j)`.
  have hmid : (∑ r : Fin (B + 1), ∑ i : Fin J,
      if m.val = r.val ∧ i.val + 1 = j.val then v (some (r, i)) * μ i else 0) =
      if hj : 0 < j.val then μ ⟨j.val - 1, by omega⟩ * v (some (m, ⟨j.val - 1, by omega⟩))
      else 0 := by
    by_cases hj : 0 < j.val
    · rw [dite_eq_left hj, sum_prod_ite_eq_single m ⟨j.val - 1, by omega⟩
        (fun r i ↦ v (some (r, i)) * μ i) ⟨rfl, by dsimp only; omega⟩
        fun r i ⟨hr, hi⟩ ↦ ⟨Fin.ext hr.symm, Fin.ext (by dsimp only; omega)⟩, mul_comm]
    · rw [dite_eq_right hj]
      simp [show j.val = 0 by omega]
  -- Step 4: Evaluate the downward completion flux from `(m + 1, lastPhase J)`.
  have hup : (∑ r : Fin (B + 1), ∑ i : Fin J,
      if r.val = m.val + 1 ∧ i.val + 1 = J ∧ j = 0 then v (some (r, i)) * μ i else 0) =
      if hmB : m.val < B then if j = 0 then
        μ (lastPhase J) * v (some (⟨m.val + 1, Nat.succ_lt_succ hmB⟩, lastPhase J)) else 0
      else 0 := by
    by_cases hmB : m.val < B
    · rw [dite_eq_left hmB]
      by_cases hj0 : j = 0
      · subst hj0
        rw [ite_eq_left rfl, sum_prod_ite_eq_single ⟨m.val + 1, Nat.succ_lt_succ hmB⟩
          (lastPhase J) (fun r i ↦ v (some (r, i)) * μ i) ⟨rfl, hjlast, rfl⟩
          fun r i ⟨hr, hi, _⟩ ↦ ⟨Fin.ext hr, Fin.ext (by dsimp [lastPhase]; omega)⟩, mul_comm]
      · simp [hj0]
    · rw [dite_eq_right hmB]
      exact sum_eq_zero fun r _ ↦ sum_eq_zero fun _ _ ↦ ite_eq_right fun ⟨hrm, _, _⟩ ↦ by omega
  rw [← add_assoc (v none * _), ← add_assoc (v none * _), harr, hmid, hup]
  ring

/-- Unnormalized boundary-modified weight $w_B$ solves $w_B^\top Q_B = 0$ under
`ProbabilityTheory.IsHypoQueueUnderloaded`. -/
theorem hypoFinUnnormWeight_vecMul_hypoFinGen (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) : hypoFinUnnormWeight B lam μ ᵥ* hypoFinGen B lam μ = 0 := by
  have hbal := isHypoInfBalanced_iff_hypoInfBalanceResidual.mp
    (isHypoInfBalanced_hypoInfStationary h)
  ext y
  rw [Pi.zero_apply]
  rcases y with _ | ⟨m, j⟩
  -- Step 1: Global balance at the empty state `none`.
  · rw [vecMul_hypoFinGen_none]
    rcases B with _ | k
    · have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0, hypoFinUnnormWeight_full_last, hypoFinUnnormWeight_none]
      have hs0 : ∑ i : Fin J, hypoInfLevelVec lam μ 0 i = hypoInfStationary lam μ none := by
        simp only [hypoInfLevelVec_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      rw [hs0, ← mul_assoc, mul_div_cancel₀ _ (h.mu_pos (lastPhase J)).ne', sub_self]
    · have hlt : (0 : Fin (k + 2)).val < k + 1 := Nat.succ_pos k
      rw [hypoFinUnnormWeight_some, ite_eq_left hlt, Fin.val_zero, hypoFinUnnormWeight_none]
      have hflux0 := mu_last_mul_hypoInfStationary_last h.lam_pos h.mu_pos 0
      change μ (lastPhase J) * hypoInfStationary lam μ (some (0, lastPhase J)) =
        lam * ∑ i : Fin J, hypoInfLevelVec lam μ 0 i at hflux0
      rw [hflux0]
      simp only [hypoInfLevelVec_zero, sum_ite_eq', mem_univ, ↓reduceIte, sub_self]
  -- Step 2: Simplify the arrival inflow into occupied states `some (m, j)`.
  · rw [vecMul_hypoFinGen_some]
    have harr : (if hm0 : 0 < m.val then
        lam * hypoFinUnnormWeight B lam μ (some (⟨m.val - 1, by have := m.isLt; omega⟩, j))
        else if j = 0 then lam * hypoFinUnnormWeight B lam μ none else 0) =
        lam * hypoInfLevelVec lam μ m.val j := by
      by_cases hm0 : 0 < m.val
      · have hlt : m.val - 1 < B := by have := m.isLt; omega
        rw [dite_eq_left hm0, hypoFinUnnormWeight_some, ite_eq_left hlt, ← hypoInfLevelVec_succ,
          Nat.sub_add_cancel hm0]
      · have hm_eq0 : m.val = 0 := by omega
        rw [dite_eq_right hm0, hm_eq0, hypoFinUnnormWeight_none, hypoInfLevelVec_zero]
        split_ifs <;> ring
    rw [harr]
    -- Step 3: Verify balance in the interior (`m.val < B`) and on the full boundary (`m = last B`).
    by_cases hmB : m.val < B
    · rw [dite_eq_left hmB, ite_eq_left hmB, hypoFinUnnormWeight_some B lam μ m j, ite_eq_left hmB]
      have hwms : μ (lastPhase J) *
          hypoFinUnnormWeight B lam μ (some (⟨m.val + 1, Nat.succ_lt_succ hmB⟩, lastPhase J)) =
          μ (lastPhase J) * hypoInfStationary lam μ (some (m.val + 1, lastPhase J)) := by
        by_cases hms : m.val + 1 < B
        · rw [hypoFinUnnormWeight_some, ite_eq_left hms]
        · have hms_eq : (⟨m.val + 1, Nat.succ_lt_succ hmB⟩ : Fin (B + 1)) = Fin.last B :=
            Fin.ext (by dsimp only [Fin.val_last]; omega)
          have hm_eq : m.val + 1 = B := by omega
          rw [hms_eq, hypoFinUnnormWeight_full_last, ← mul_assoc,
            mul_div_cancel₀ _ (h.mu_pos (lastPhase J)).ne']
          have hfluxB := mu_last_mul_hypoInfStationary_last h.lam_pos h.mu_pos B
          change μ (lastPhase J) * hypoInfStationary lam μ (some (B, lastPhase J)) =
            lam * ∑ i : Fin J, hypoInfLevelVec lam μ B i at hfluxB
          rw [← hfluxB, hm_eq]
      have hbal_mj := hbal (some (m.val, j))
      by_cases hj : 0 < j.val
      · have hj0 : j ≠ 0 := fun hc ↦ by subst hc; simp at hj
        rw [dite_eq_left hj, ite_eq_right hj0,
          hypoFinUnnormWeight_some B lam μ m ⟨j.val - 1, by omega⟩, ite_eq_left hmB]
        rw [hypoInfBalanceResidual_some_of_pos lam μ _ m.val hj, ← hypoInfLevelVec_def] at hbal_mj
        linarith
      · obtain rfl : j = 0 := Fin.ext (Nat.eq_zero_of_not_pos hj)
        rw [dite_eq_right hj, ite_eq_left rfl, hwms]
        rw [hypoInfBalanceResidual_some_zero lam μ _ m.val, ← hypoInfLevelVec_def] at hbal_mj
        change lam * hypoInfLevelVec lam μ m.val 0 +
          μ (lastPhase J) * hypoInfStationary lam μ (some (m.val + 1, lastPhase J)) -
          (lam + μ 0) * hypoInfStationary lam μ (some (m.val, 0)) = 0 at hbal_mj
        linarith
    · obtain rfl : m = Fin.last B :=
        Fin.ext (by simp only [Fin.val_last]; have := m.isLt; omega)
      rw [Fin.val_last, dite_eq_right (Nat.lt_irrefl B), ite_eq_right (Nat.lt_irrefl B), zero_add,
        hypoFinUnnormWeight_some, Fin.val_last, ite_eq_right (Nat.lt_irrefl B), ← mul_assoc,
        mul_div_cancel₀ _ (h.mu_pos j).ne']
      by_cases hj : 0 < j.val
      · let jp : Fin J := ⟨j.val - 1, by omega⟩
        rw [dite_eq_left hj, hypoFinUnnormWeight_some, Fin.val_last, ite_eq_right (Nat.lt_irrefl B),
          ← mul_assoc, mul_div_cancel₀ _ (h.mu_pos jp).ne']
        have hIic : Iic j = insert j (Iic jp) := by
          ext i
          simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff, jp]
          omega
        have hnot : j ∉ Iic jp := by
          simp only [mem_Iic, Fin.le_def, jp]
          omega
        rw [hIic, sum_insert hnot]
        ring
      · obtain rfl : j = 0 := Fin.ext (Nat.eq_zero_of_not_pos hj)
        rw [dite_eq_right hj, show Iic (0 : Fin J) = {0} from Iic_bot, sum_singleton]
        ring

/-- **Exact Finite-Buffer Stationary Proportionality**: under
`ProbabilityTheory.IsHypoQueueUnderloaded`, the stationary distribution $\eta_B$ equals
$c_B \cdot w_B$. -/
theorem hypoFinStationary_eq_smul_hypoFinUnnormWeight (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    hypoFinStationary B lam μ = hypoFinNormConst B lam μ • hypoFinUnnormWeight B lam μ := by
  symm
  have hZ : 0 < hypoFinNormSum B lam μ := hypoFinNormSum_pos B h
  refine eq_hypoFinStationary_of_stationary B h.lam_pos h.mu_pos (isProbDist_iff.mpr ⟨?_, ?_⟩) ?_
  · intro x
    rw [Pi.smul_apply, smul_eq_mul, hypoFinNormConst_apply]
    exact mul_nonneg (inv_nonneg.mpr hZ.le) (hypoFinUnnormWeight_pos B h x).le
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hypoFinNormConst_apply,
      ← hypoFinNormSum_apply]
    exact inv_mul_cancel₀ hZ.ne'
  · rw [smul_vecMul, hypoFinUnnormWeight_vecMul_hypoFinGen B h, smul_zero]

/-- Empty-state proportionality $\eta_B(\varnothing) = c_B \widetilde{\eta}(\varnothing)$ under
`ProbabilityTheory.IsHypoQueueUnderloaded`. -/
theorem hypoFinStationary_none (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    hypoFinStationary B lam μ none = hypoFinNormConst B lam μ * hypoInfStationary lam μ none := by
  rw [hypoFinStationary_eq_smul_hypoFinUnnormWeight B h, Pi.smul_apply, smul_eq_mul,
    hypoFinUnnormWeight_none]

/-- Interior-level proportionality $\eta_B(m, j) = c_B \widetilde{\eta}(m, j)$ for $m < B$ under
`ProbabilityTheory.IsHypoQueueUnderloaded`. -/
theorem hypoFinStationary_some_of_lt {B : ℕ} {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) {m : Fin (B + 1)} (hm : m.val < B) (j : Fin J) :
    hypoFinStationary B lam μ (some (m, j)) =
      hypoFinNormConst B lam μ * hypoInfStationary lam μ (some (m.val, j)) := by
  rw [hypoFinStationary_eq_smul_hypoFinUnnormWeight B h, Pi.smul_apply, smul_eq_mul,
    hypoFinUnnormWeight_some, ite_eq_left hm]

/-- Full-boundary stationary formula
$\eta_B(B, j) = c_B \frac{\lambda}{\mu_j} \sum_{i \le j} \widetilde{\boldsymbol{\eta}}(B, i)$ at
`Fin.last B` under `ProbabilityTheory.IsHypoQueueUnderloaded`. -/
theorem hypoFinStationary_full (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) (j : Fin J) :
    hypoFinStationary B lam μ (some (Fin.last B, j)) =
      hypoFinNormConst B lam μ * (lam / μ j * ∑ i ∈ Iic j, hypoInfLevelVec lam μ B i) := by
  rw [hypoFinStationary_eq_smul_hypoFinUnnormWeight B h, Pi.smul_apply, smul_eq_mul,
    hypoFinUnnormWeight_some, Fin.val_last, ite_eq_right (Nat.lt_irrefl B)]

end FinBoundaryProportionality

section FinBlockingAndDecay

variable {J : ℕ} [NeZero J]

/-- Stationary blocking (loss) probability $\widetilde{\beta}_B(\lambda, \mu) = \sum_j \eta_B(B, j)$
that a Poisson arrival finds the $M/\mathrm{Hypo}/1/B$ system full (`Fin.last B`). -/
noncomputable def hypoBlockingProb (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) : ℝ :=
  ∑ j : Fin J, hypoFinStationary B lam μ (some (Fin.last B, j))

/-- Unfolding of `PaperLib.ProbabilityTheory.hypoBlockingProb` as the full-buffer stationary mass
sum. -/
@[grind =] lemma hypoBlockingProb_apply (B : ℕ) (lam : ℝ) (μ : Fin J → ℝ) :
    hypoBlockingProb B lam μ = ∑ j : Fin J, hypoFinStationary B lam μ (some (Fin.last B, j)) := by
  rfl

/-- Canonical geometric decay base $p(\lambda, \mu) = \frac{1 + \mathrm{sp}(\mathbf{R}(\lambda,
\mu))}{2}$ for finite-buffer blocking probabilities. -/
noncomputable def hypoBlockingDecayRate (lam : ℝ) (μ : Fin J → ℝ) : ℝ :=
  (1 + (hypoRateMatrix lam μ).realSpectralRadius) / 2

/-- Unfolding of `PaperLib.ProbabilityTheory.hypoBlockingDecayRate`. -/
@[grind =] lemma hypoBlockingDecayRate_apply (lam : ℝ) (μ : Fin J → ℝ) :
    hypoBlockingDecayRate lam μ = (1 + (hypoRateMatrix lam μ).realSpectralRadius) / 2 := by
  rfl

/-- Canonical geometric decay prefactor $c(\lambda, \mu) = \frac{\rho(\lambda, \mu)}{1 -
\rho(\lambda, \mu)} \|\widetilde{\boldsymbol{\eta}}(1, \cdot)\|_1$ for blocking probabilities. -/
noncomputable def hypoBlockingDecayConst (lam : ℝ) (μ : Fin J → ℝ) : ℝ :=
  hypoQueueUtilization lam μ / (1 - hypoQueueUtilization lam μ) *
    PaperLib.Matrix.vecL1Norm (hypoInfLevelVec lam μ 1)

/-- Unfolding of `PaperLib.ProbabilityTheory.hypoBlockingDecayConst`. -/
@[grind =] lemma hypoBlockingDecayConst_apply (lam : ℝ) (μ : Fin J → ℝ) :
    hypoBlockingDecayConst lam μ = hypoQueueUtilization lam μ / (1 - hypoQueueUtilization lam μ) *
      PaperLib.Matrix.vecL1Norm (hypoInfLevelVec lam μ 1) := by
  rfl

/-- Strict interiority $0 < \widetilde{\beta}_B(\lambda, \mu) < 1$ when $\lambda, \mu_j > 0$. -/
theorem hypoBlockingProb_mem_Ioo (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (hlam : 0 < lam) (hμ : ∀ j, 0 < μ j) : hypoBlockingProb B lam μ ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · rw [hypoBlockingProb_apply]
    exact sum_pos (fun j _ ↦ hypoFinStationary_pos B hlam hμ _) univ_nonempty
  · have hprob := (isProbDist_hypoFinStationary B lam μ).sum_eq_one
    rw [Fintype.sum_option, Fintype.sum_prod_type] at hprob
    have hle : hypoBlockingProb B lam μ ≤
        ∑ m : Fin (B + 1), ∑ j : Fin J, hypoFinStationary B lam μ (some (m, j)) := by
      rw [hypoBlockingProb_apply]
      exact single_le_sum
        (f := fun m : Fin (B + 1) ↦ ∑ j : Fin J, hypoFinStationary B lam μ (some (m, j)))
        (fun m _ ↦ sum_nonneg fun j _ ↦ (hypoFinStationary_pos B hlam hμ _).le)
        (mem_univ (Fin.last B))
    linarith [hypoFinStationary_pos B hlam hμ none]

/-- **Upper Bound on Blocking Probability via Level-$B$ $\ell^1$ Mass**: for every $B \in
\mathbb{N}$ under `ProbabilityTheory.IsHypoQueueUnderloaded`, $\widetilde{\beta}_B(\lambda, \mu) \le
\frac{\rho(\lambda, \mu)}{1 - \rho(\lambda, \mu)} \|\widetilde{\boldsymbol{\eta}}(B, \cdot)\|_1$.
-/
theorem hypoBlockingProb_le_utilization_div_mul_vecL1Norm (B : ℕ) {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    hypoBlockingProb B lam μ ≤ hypoQueueUtilization lam μ / (1 - hypoQueueUtilization lam μ) *
      PaperLib.Matrix.vecL1Norm (hypoInfLevelVec lam μ B) := by
  have hZ_ge := one_sub_hypoQueueUtilization_le_hypoFinNormSum B h
  have hl1 : ∑ i : Fin J, hypoInfLevelVec lam μ B i =
      PaperLib.Matrix.vecL1Norm (hypoInfLevelVec lam μ B) :=
    (Matrix.vecL1Norm_eq_sum_of_nonneg (hypoInfLevelVec_nonneg h B)).symm
  have hnum : ∑ j : Fin J, (lam / μ j * ∑ i ∈ Iic j, hypoInfLevelVec lam μ B i) ≤
      hypoQueueUtilization lam μ * PaperLib.Matrix.vecL1Norm (hypoInfLevelVec lam μ B) := by
    calc ∑ j : Fin J, (lam / μ j * ∑ i ∈ Iic j, hypoInfLevelVec lam μ B i)
        ≤ ∑ j : Fin J, (lam / μ j * ∑ i : Fin J, hypoInfLevelVec lam μ B i) :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (sum_le_univ_sum_of_nonneg (hypoInfLevelVec_nonneg h B))
            (div_nonneg h.lam_pos.le (h.mu_pos j).le)
      _ = (lam * ∑ j : Fin J, (μ j)⁻¹) * ∑ i : Fin J, hypoInfLevelVec lam μ B i := by
          simp_rw [div_eq_mul_inv, mul_assoc, ← mul_sum, ← sum_mul]
      _ = hypoQueueUtilization lam μ * PaperLib.Matrix.vecL1Norm (hypoInfLevelVec lam μ B) := by
          rw [hypoQueueUtilization_apply, hl1]
  rw [hypoBlockingProb_apply]
  simp_rw [hypoFinStationary_full B h, ← mul_sum, hypoFinNormConst_apply]
  calc (hypoFinNormSum B lam μ)⁻¹ *
        ∑ j : Fin J, (lam / μ j * ∑ i ∈ Iic j, hypoInfLevelVec lam μ B i)
      ≤ (1 - hypoQueueUtilization lam μ)⁻¹ *
          (hypoQueueUtilization lam μ * PaperLib.Matrix.vecL1Norm (hypoInfLevelVec lam μ B)) :=
        mul_le_mul (inv_anti₀ h.one_sub_utilization_pos hZ_ge) hnum
          (sum_nonneg fun j _ ↦ mul_nonneg (div_nonneg h.lam_pos.le (h.mu_pos j).le)
            (sum_nonneg fun i _ ↦ hypoInfLevelVec_nonneg h B i))
          (inv_nonneg.mpr h.one_sub_utilization_pos.le)
    _ = hypoQueueUtilization lam μ / (1 - hypoQueueUtilization lam μ) *
          PaperLib.Matrix.vecL1Norm (hypoInfLevelVec lam μ B) := by
        rw [div_eq_mul_inv]
        ring

/-- Under `ProbabilityTheory.IsHypoQueueUnderloaded`,
`PaperLib.ProbabilityTheory.hypoBlockingDecayRate` lies strictly in $(0, 1)$. -/
theorem hypoBlockingDecayRate_mem_Ioo {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) : hypoBlockingDecayRate lam μ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hsp0 := (hypoRateMatrix lam μ).realSpectralRadius_nonneg
  have hsp1 := realSpectralRadius_hypoRateMatrix_lt_one h
  rw [hypoBlockingDecayRate_apply]
  exact ⟨by linarith, by linarith⟩

/-- Under `ProbabilityTheory.IsHypoQueueUnderloaded`,
`PaperLib.ProbabilityTheory.hypoBlockingDecayConst` is strictly positive. -/
theorem hypoBlockingDecayConst_pos {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) : 0 < hypoBlockingDecayConst lam μ := by
  rw [hypoBlockingDecayConst_apply]
  refine mul_pos (div_pos h.utilization_pos h.one_sub_utilization_pos)
    (Matrix.vecL1Norm_pos_of_pos fun j ↦ ?_)
  rw [hypoInfLevelVec_succ]
  exact hypoInfStationary_pos h (some (0, j))

/-- **Unconditional Geometric Blocking Decay with Explicit Constants**: under
`ProbabilityTheory.IsHypoQueueUnderloaded`, there exists $N \ge 1$ such that
$\widetilde{\beta}_B(\lambda, \mu) \le c(\lambda, \mu)\,p(\lambda, \mu)^{B - 1}$ for all
$B \ge N$. -/
theorem exists_hypoBlockingProb_le_decayConst_mul_pow {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) : ∃ N : ℕ, 1 ≤ N ∧ ∀ B ≥ N, hypoBlockingProb B lam μ ≤
        hypoBlockingDecayConst lam μ * hypoBlockingDecayRate lam μ ^ (B - 1) := by
  have hlt : (hypoRateMatrix lam μ).realSpectralRadius < hypoBlockingDecayRate lam μ := by
    have := realSpectralRadius_hypoRateMatrix_lt_one h
    rw [hypoBlockingDecayRate_apply]
    linarith
  obtain ⟨N₀, hN₀1, hN₀⟩ := exists_hypoInfLevelVec_vecL1Norm_geometric_bound hlt
  refine ⟨N₀ + 1, by omega, fun B hB ↦ ?_⟩
  have hB1 : B = (B - 1) + 1 := by omega
  calc hypoBlockingProb B lam μ
      ≤ hypoQueueUtilization lam μ / (1 - hypoQueueUtilization lam μ) *
          PaperLib.Matrix.vecL1Norm (hypoInfLevelVec lam μ B) :=
        hypoBlockingProb_le_utilization_div_mul_vecL1Norm B h
    _ = hypoQueueUtilization lam μ / (1 - hypoQueueUtilization lam μ) *
          PaperLib.Matrix.vecL1Norm (hypoInfLevelVec lam μ ((B - 1) + 1)) := by rw [← hB1]
    _ ≤ hypoQueueUtilization lam μ / (1 - hypoQueueUtilization lam μ) *
          (hypoBlockingDecayRate lam μ ^ (B - 1) *
            PaperLib.Matrix.vecL1Norm (hypoInfLevelVec lam μ 1)) :=
        mul_le_mul_of_nonneg_left (hN₀ (B - 1) (by omega))
          (div_nonneg h.utilization_pos.le h.one_sub_utilization_pos.le)
    _ = hypoBlockingDecayConst lam μ * hypoBlockingDecayRate lam μ ^ (B - 1) := by
        rw [hypoBlockingDecayConst_apply]
        ring

/-- Packaged existential geometric decay bound on `PaperLib.ProbabilityTheory.hypoBlockingProb`
under stability. -/
theorem exists_hypoBlockingProb_geometric_bound {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    ∃ c > 0, ∃ p ∈ Set.Ioo (0 : ℝ) 1, ∃ N : ℕ, 1 ≤ N ∧ ∀ B ≥ N,
      hypoBlockingProb B lam μ ≤ c * p ^ (B - 1) :=
  ⟨hypoBlockingDecayConst lam μ, hypoBlockingDecayConst_pos h, hypoBlockingDecayRate lam μ,
    hypoBlockingDecayRate_mem_Ioo h, exists_hypoBlockingProb_le_decayConst_mul_pow h⟩

/-- Vanishing blocking probability $\lim_{B \to \infty} \widetilde{\beta}_B(\lambda, \mu) = 0$
under `ProbabilityTheory.IsHypoQueueUnderloaded`. -/
theorem tendsto_hypoBlockingProb_atTop_zero {lam : ℝ} {μ : Fin J → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) :
    Tendsto (fun B : ℕ ↦ hypoBlockingProb B lam μ) atTop (𝓝 0) := by
  obtain ⟨N, _, hN⟩ := exists_hypoBlockingProb_le_decayConst_mul_pow h
  have hp := hypoBlockingDecayRate_mem_Ioo h
  have hpow : Tendsto
      (fun B : ℕ ↦ hypoBlockingDecayConst lam μ * hypoBlockingDecayRate lam μ ^ (B - 1))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ hypoBlockingDecayConst lam μ * hypoBlockingDecayRate lam μ ^ k)
        atTop (𝓝 (hypoBlockingDecayConst lam μ * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hp.1.le hp.2).const_mul _
    rw [mul_zero] at h1
    exact h1.comp (tendsto_atTop_atTop_of_monotone (fun _ _ hab ↦ Nat.sub_le_sub_right hab 1)
      fun b ↦ ⟨b + 1, by omega⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
  · exact Eventually.of_forall fun B ↦ (hypoBlockingProb_mem_Ioo B h.lam_pos h.mu_pos).1.le
  · exact eventually_atTop.mpr ⟨N, hN⟩

end FinBlockingAndDecay

/-- **Cooper's Single-Phase Blocking Specialization ($J = 1$)**: under
`ProbabilityTheory.IsHypoQueueUnderloaded`, the blocking probability coincides with the
infinite-buffer level-truncation ratio $\frac{\widetilde{\eta}_{\mathrm{lvl}}(B + 1)}{1 -
\sum_{k=0}^\infty \widetilde{\eta}_{\mathrm{lvl}}(B + 2 + k)}$. -/
theorem hypoBlockingProb_fin_one (B : ℕ) {lam : ℝ} {μ : Fin 1 → ℝ}
    (h : IsHypoQueueUnderloaded lam μ) : hypoBlockingProb B lam μ =
      hypoInfLevelProb lam μ (B + 1) / (1 - ∑' k : ℕ, hypoInfLevelProb lam μ (B + 2 + k)) := by
  have hR00 := hypoRateMatrix_fin_one_apply h.lam_pos (h.mu_pos 0)
  have hfull_eq : hypoFinUnnormWeight B lam μ (some (Fin.last B, 0)) =
      hypoInfLevelProb lam μ (B + 1) := by
    have hIic : (Iic (0 : Fin 1)) = univ := Iic_top
    rw [hypoFinUnnormWeight_some, Fin.val_last, ite_eq_right (Nat.lt_irrefl B), hIic,
      Fin.sum_univ_one, hypoInfLevelProb_apply, Fin.sum_univ_one,
      congr_fun (hypoInfLevelVec_succ_eq_hypoRateMatrix_mulVec lam μ B) 0, mulVec, dotProduct,
      Fin.sum_univ_one, hR00]
  have hZ : hypoFinNormSum B lam μ = ∑ n ∈ range (B + 2), hypoInfLevelProb lam μ n := by
    rw [hypoFinNormSum_apply, Fintype.sum_option, Fintype.sum_prod_type, sum_range_succ']
    have h0 : hypoFinUnnormWeight B lam μ none = hypoInfLevelProb lam μ 0 := by
      rw [hypoFinUnnormWeight_none, hypoInfStationary_none, hypoInfLevelProb_zero]
    rw [h0, add_comm _ (hypoInfLevelProb lam μ 0)]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun r ↦ hypoInfLevelProb lam μ (r + 1)) (B + 1)]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Fin.sum_univ_one]
    by_cases hm : m.val < B
    · rw [hypoFinUnnormWeight_some, ite_eq_left hm, hypoInfLevelProb_apply, Fin.sum_univ_one,
        hypoInfLevelVec_succ]
    · have hmlast : m = Fin.last B := Fin.ext (by simp only [Fin.val_last]; have := m.isLt; omega)
      subst hmlast
      exact hfull_eq
  rw [hypoBlockingProb_apply, Fin.sum_univ_one, hypoFinStationary_eq_smul_hypoFinUnnormWeight B h,
    Pi.smul_apply, smul_eq_mul, hypoFinNormConst_apply, hfull_eq, hZ,
    sum_range_hypoInfLevelProb_eq_one_sub_tsum h (B + 2), inv_mul_eq_div]

/-- Exact blocking probability $\widetilde{\beta}_0(\frac{1}{4}, (1, 1)) = \frac{1}{3}$ for the
bufferless two-phase queue $J = 2, B = 0, \lambda = \frac{1}{4}, \mu = (1, 1)$. -/
theorem hypoBlockingProb_two_quarter_one_zero :
    hypoBlockingProb 0 (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 / 3 := by
  have h := isHypoQueueUnderloaded_two_quarter_one
  have hIic0 : (Iic (0 : Fin 2)) = {0} := Iic_bot
  have hIic1 : (Iic (1 : Fin 2)) = univ := Iic_top
  rw [hypoBlockingProb_apply, Fin.sum_univ_two, hypoFinStationary_eq_smul_hypoFinUnnormWeight 0 h]
  simp only [Pi.smul_apply, smul_eq_mul, hypoFinNormConst_apply, hypoFinNormSum_apply,
    Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_two, hypoFinUnnormWeight_none,
    hypoFinUnnormWeight_some, Fin.val_last, lt_self_iff_false, ↓reduceIte, hIic0, hIic1,
    sum_singleton, hypoInfLevelVec_zero, Fin.isValue, Fin.one_eq_zero_iff, hypoInfStationary_none,
    hypoQueueUtilization_apply]
  rw [Fin.sum_univ_one]
  simp only [Fin.isValue, Fin.val_zero, lt_self_iff_false, ↓reduceIte]
  norm_num

/-- Exact value $\frac{9}{25}$ of the naive infinite-buffer level-truncation ratio at
$J = 2, B = 0, \lambda = \frac{1}{4}, \mu = (1, 1)$. -/
theorem hypoInfLevelProb_truncationRatio_two_quarter_one :
    hypoInfLevelProb (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) 1 /
      (1 - ∑' k : ℕ, hypoInfLevelProb (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) (2 + k)) = 9 / 25 := by
  rw [← sum_range_hypoInfLevelProb_eq_one_sub_tsum isHypoQueueUnderloaded_two_quarter_one 2,
    sum_range_succ, sum_range_one, hypoInfLevelProb_two_quarter_one_zero,
    hypoInfLevelProb_two_quarter_one_one]
  norm_num

/-- **Multi-Phase Truncation Counterexample ($J = 2, B = 0$)**: the true finite-buffer blocking
probability $\frac{1}{3}$ strictly differs from the naive infinite-buffer level-truncation ratio
$\frac{9}{25}$. -/
theorem hypoBlockingProb_two_quarter_one_ne_truncationRatio :
    hypoBlockingProb 0 (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) ≠
      hypoInfLevelProb (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) 1 /
        (1 - ∑' k : ℕ, hypoInfLevelProb (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) (2 + k)) := by
  rw [hypoBlockingProb_two_quarter_one_zero, hypoInfLevelProb_truncationRatio_two_quarter_one]
  norm_num

/-- Concrete nontrivial existence witness of
`PaperLib.ProbabilityTheory.invariant_toKernel_hypoFinStationary` on the $3$-state carrier
`PaperLib.ProbabilityTheory.HypoQueueFinState 0 2` equipped with the discrete measurable
structure. -/
theorem exists_nontrivial_invariant_toKernel_hypoFinStationary :
    ∃ (_ : Nontrivial (HypoQueueFinState 0 2))
      (mS : MeasurableSpace (HypoQueueFinState 0 2))
      (hS : @MeasurableSingletonClass (HypoQueueFinState 0 2) mS),
      (@Matrix.rowStochastic.toKernel (HypoQueueFinState 0 2) _ _ mS hS
        (hypoFinUnifStochastic (J := 2) 0 (lam := 1 / 4) (μ := fun _ ↦ 1)
          (by norm_num) (fun _ ↦ zero_le_one))).Invariant
        (isProbDist_hypoFinStationary 0 (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ))).toPMF.toMeasure := by
  let _ : MeasurableSpace (HypoQueueFinState 0 2) := ⊤
  let _ : DiscreteMeasurableSpace (HypoQueueFinState 0 2) := ⟨fun _ ↦ trivial⟩
  exact ⟨⟨none, some (0, 0), by simp⟩, ⊤, inferInstance,
    invariant_toKernel_hypoFinStationary 0 (by norm_num) (fun _ ↦ zero_lt_one)⟩

end PaperLib.ProbabilityTheory

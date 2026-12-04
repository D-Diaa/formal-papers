module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.MetricSpace.Contracting

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# State-Action-Dependent Discounted Markov Decision Processes

Operator-theoretic foundations for infinite-horizon Markov decision processes with state-action-
dependent discount factors $\beta : S \times A \to \mathbb{R}$ on finite state-action spaces,
formulated directly on canonical `Mathlib` and `TauCeti` probability mass functions (`PMF`),
supremum-norm action-value spaces (`S × A → ℝ`), and Banach contractions (`ContractingWith`):
1. State-action policy and optimal Bellman operators `ProbabilityTheory.saPolicyBellmanOp` and
   `ProbabilityTheory.saOptBellmanOp` on `S × A → ℝ`, together with monotonicity, evaluation,
   zero-discount/zero-value reductions, and pointwise dominance `T^π J ≤ T^* J`.
2. Supremum-norm contraction bounds `‖T^π J - T^π J'‖ ≤ γ * ‖J - J'‖` and
   `‖T^* J - T^* J'‖ ≤ γ * ‖J - J'‖` whenever `0 ≤ β(s, a) ≤ γ < 1`, unique Banach fixed points
   `ProbabilityTheory.saPolicyValue` and `ProbabilityTheory.saOptValue`, geometric value-iteration
   convergence rates, and superharmonic/subharmonic verification principles.
3. Greedy deterministic stationary policies `ProbabilityTheory.saGreedyPolicy`, attaining
   `Q^{d^*} = Q^*`, and non-vacuity witnesses on `Fin 2`.

## Main declarations

- `ProbabilityTheory.saPolicyBellmanOp`, `ProbabilityTheory.saOptBellmanOp`: state-action-dependent
  discounted policy and optimal Bellman operators on `S × A → ℝ`.
- `ProbabilityTheory.norm_saPolicyBellmanOp_sub_le`,
  `ProbabilityTheory.contractingWith_saPolicyBellmanOp`, `ProbabilityTheory.saPolicyValue`,
  `ProbabilityTheory.saPolicyBellmanOp_saPolicyValue`, `ProbabilityTheory.saPolicyValue_unique`,
  `ProbabilityTheory.saPolicyValue_le_of_saPolicyBellmanOp_le`,
  `ProbabilityTheory.le_saPolicyValue_of_le_saPolicyBellmanOp`: contraction, fixed-point existence
  and uniqueness, and verification principles for `saPolicyBellmanOp`.
- `ProbabilityTheory.norm_saOptBellmanOp_sub_le`,
  `ProbabilityTheory.contractingWith_saOptBellmanOp`, `ProbabilityTheory.saOptValue`,
  `ProbabilityTheory.saOptBellmanOp_saOptValue`, `ProbabilityTheory.saOptValue_unique`,
  `ProbabilityTheory.norm_iterate_saOptBellmanOp_sub_saOptValue_le`,
  `ProbabilityTheory.saOptValue_le_of_saOptBellmanOp_le`,
  `ProbabilityTheory.le_saOptValue_of_le_saOptBellmanOp`: contraction, fixed-point existence and
  uniqueness, value iteration rate, and verification principles for `saOptBellmanOp`.
- `ProbabilityTheory.saGreedyPolicy`, `ProbabilityTheory.saPolicyValue_eq_saOptValue_of_greedy`,
  `ProbabilityTheory.saPolicyValue_le_saOptValue`,
  `ProbabilityTheory.exists_saPolicyValue_and_saOptValue_fin_two`: greedy policy optimality and
  `Fin 2` non-vacuity witness.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### State-Action-Dependent Discounted Bellman Operators -/

section BellmanOperatorDefs

variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r β : S → A → ℝ)

/-- State-action-dependent discounted policy Bellman operator
$(T^\pi J)(s, a) = r(s, a) + \beta(s, a) \sum_{s' \in S} P(s' \mid s, a)
\sum_{a' \in A} \pi(a' \mid s')\,J(s', a')$. -/
def saPolicyBellmanOp (π : S → PMF A) (J : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ r sa.1 sa.2 + β sa.1 sa.2 * ∑ s' : S, (P sa.1 sa.2 s').toReal *
    ∑ a' : A, (π s' a').toReal * J (s', a')

/-- Definitional unfolding of `ProbabilityTheory.saPolicyBellmanOp`. -/
lemma saPolicyBellmanOp_def (π : S → PMF A) (J : S × A → ℝ) :
    saPolicyBellmanOp P r β π J = fun sa ↦ r sa.1 sa.2 + β sa.1 sa.2 *
      ∑ s' : S, (P sa.1 sa.2 s').toReal * ∑ a' : A, (π s' a').toReal * J (s', a') := (rfl)

/-- Evaluation formula for `ProbabilityTheory.saPolicyBellmanOp` at `(s, a)`. -/
@[simp, grind =] lemma saPolicyBellmanOp_apply (π : S → PMF A) (J : S × A → ℝ) (s : S) (a : A) :
    saPolicyBellmanOp P r β π J (s, a) =
      r s a + β s a * ∑ s' : S, (P s a s').toReal * ∑ a' : A, (π s' a').toReal * J (s', a') :=
  (rfl)

/-- At zero state-action discount $\beta = 0$, `saPolicyBellmanOp` reduces to the reward. -/
@[simp, grind =] lemma saPolicyBellmanOp_zero_discount (π : S → PMF A) (J : S × A → ℝ) :
    saPolicyBellmanOp P r 0 π J = fun sa ↦ r sa.1 sa.2 := by
  ext ⟨s, a⟩; simp

/-- At the zero continuation action-value function, `saPolicyBellmanOp` reduces to the reward. -/
@[simp, grind =] lemma saPolicyBellmanOp_zero_val (π : S → PMF A) :
    saPolicyBellmanOp P r β π 0 = fun sa ↦ r sa.1 sa.2 := by
  ext ⟨s, a⟩; simp

/-- For nonnegative state-action discounts $\beta \ge 0$, `saPolicyBellmanOp` is monotone. -/
theorem saPolicyBellmanOp_mono {hβ₀ : ∀ s a, 0 ≤ β s a} (π : S → PMF A) :
    Monotone (saPolicyBellmanOp P r β π) := by
  intro J J' hJJ' ⟨s, a⟩
  simp only [saPolicyBellmanOp_apply]
  gcongr with s' _ a' _
  · exact hβ₀ s a
  · exact hJJ' (s', a')

end BellmanOperatorDefs

section OptBellmanOperatorDefs

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
  (P : S → A → PMF S) (r β : S → A → ℝ)

/-- State-action-dependent discounted optimal Bellman operator
$(T^* J)(s, a) = r(s, a) + \beta(s, a) \sum_{s' \in S} P(s' \mid s, a)
\max_{a' \in A} J(s', a')$. -/
def saOptBellmanOp (J : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ r sa.1 sa.2 + β sa.1 sa.2 * ∑ s' : S, (P sa.1 sa.2 s').toReal *
    Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ J (s', a'))

/-- Definitional unfolding of `ProbabilityTheory.saOptBellmanOp`. -/
lemma saOptBellmanOp_def (J : S × A → ℝ) :
    saOptBellmanOp P r β J = fun sa ↦ r sa.1 sa.2 + β sa.1 sa.2 *
      ∑ s' : S, (P sa.1 sa.2 s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ J (s', a')) := (rfl)

/-- Evaluation formula for `ProbabilityTheory.saOptBellmanOp` at `(s, a)`. -/
@[simp, grind =] lemma saOptBellmanOp_apply (J : S × A → ℝ) (s : S) (a : A) :
    saOptBellmanOp P r β J (s, a) =
      r s a + β s a * ∑ s' : S, (P s a s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ J (s', a')) := (rfl)

/-- At zero state-action discount $\beta = 0$, `saOptBellmanOp` reduces to the reward. -/
@[simp, grind =] lemma saOptBellmanOp_zero_discount (J : S × A → ℝ) :
    saOptBellmanOp P r 0 J = fun sa ↦ r sa.1 sa.2 := by
  ext ⟨s, a⟩; simp

/-- At the zero continuation action-value function, `saOptBellmanOp` reduces to the reward. -/
@[simp, grind =] lemma saOptBellmanOp_zero_val :
    saOptBellmanOp P r β 0 = fun sa ↦ r sa.1 sa.2 := by
  ext ⟨s, a⟩
  simp [Finset.sup'_const]

/-- For nonnegative state-action discounts $\beta \ge 0$, `saOptBellmanOp` is monotone. -/
theorem saOptBellmanOp_mono {hβ₀ : ∀ s a, 0 ≤ β s a} :
    Monotone (saOptBellmanOp P r β) := by
  intro J J' hJJ' ⟨s, a⟩
  simp only [saOptBellmanOp_apply]
  gcongr with s' _
  · exact hβ₀ s a
  · exact hJJ' (s', a')

/-- For $\beta \ge 0$, every randomized policy Bellman operator is bounded above by
`saOptBellmanOp`. -/
lemma saPolicyBellmanOp_le_saOptBellmanOp {hβ₀ : ∀ s a, 0 ≤ β s a}
    (π : S → PMF A) (J : S × A → ℝ) :
    saPolicyBellmanOp P r β π J ≤ saOptBellmanOp P r β J := by
  intro ⟨s, a⟩
  simp only [saPolicyBellmanOp_apply, saOptBellmanOp_apply]
  gcongr with s' _
  · exact hβ₀ s a
  · calc
      ∑ a' : A, (π s' a').toReal * J (s', a')
        ≤ ∑ a' : A, (π s' a').toReal *
            Finset.univ.sup' Finset.univ_nonempty (fun b ↦ J (s', b)) :=
          Finset.sum_le_sum fun a' _ ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun b ↦ J (s', b)) (Finset.mem_univ a')) ENNReal.toReal_nonneg
      _ = Finset.univ.sup' Finset.univ_nonempty (fun b ↦ J (s', b)) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Pointwise upper-bound characterization of `saOptBellmanOp` for $\beta \ge 0$. -/
lemma saOptBellmanOp_le_iff {hβ₀ : ∀ s a, 0 ≤ β s a} (J W : S × A → ℝ) :
    saOptBellmanOp P r β J ≤ W ↔
      ∀ (s : S) (a : A) (d : S → A),
        r s a + β s a * ∑ s' : S, (P s a s').toReal * J (s', d s') ≤ W (s, a) := by
  refine ⟨fun h s a d ↦ ?_, fun h ⟨s, a⟩ ↦ ?_⟩
  · refine le_trans ?_ (h (s, a))
    simp only [saOptBellmanOp_apply]
    gcongr with s' _
    · exact hβ₀ s a
    · exact Finset.le_sup' (fun b ↦ J (s', b)) (Finset.mem_univ (d s'))
  · let d : S → A := fun s' ↦
      (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun b ↦ J (s', b))).choose
    have hd : ∀ s', J (s', d s') = Finset.univ.sup' Finset.univ_nonempty (fun b ↦ J (s', b)) :=
      fun s' ↦ (Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun b ↦ J (s', b))).choose_spec.2.symm
    have hspec := h s a d
    simp only [saOptBellmanOp_apply]
    simpa only [hd] using hspec

end OptBellmanOperatorDefs

/-! ### Supremum-Norm Contraction and Fixed-Point Theory -/

section ContractionHelpers

variable {ι : Type*} [Fintype ι]

private lemma contractingWith_of_pi_norm_sub_le {T : (ι → ℝ) → (ι → ℝ)} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hnorm : ∀ x y : ι → ℝ, ‖T x - T y‖ ≤ γ * ‖x - y‖) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (T x) (T y) ≤ γ * dist x y
  simpa only [dist_eq_norm] using hnorm x y

private lemma fixedPoint_le_of_op_le {T : (ι → ℝ) → (ι → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {x : ι → ℝ} (hx : T x ≤ x) :
    hf.fixedPoint T ≤ x := by
  have hiter : ∀ n : ℕ, T^[n] x ≤ x := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n x ▸ (hmono ih).trans hx
  exact fun i ↦ le_of_tendsto'
    ((continuous_apply i).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint x)) fun n ↦ hiter n i

private lemma le_fixedPoint_of_le_op {T : (ι → ℝ) → (ι → ℝ)} {K : ℝ≥0}
    (hmono : Monotone T) (hf : ContractingWith K T) {x : ι → ℝ} (hx : x ≤ T x) :
    x ≤ hf.fixedPoint T := by
  have hiter : ∀ n : ℕ, x ≤ T^[n] x := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' T n x ▸ hx.trans (hmono ih)
  exact fun i ↦ ge_of_tendsto'
    ((continuous_apply i).tendsto _ |>.comp (hf.tendsto_iterate_fixedPoint x)) fun n ↦ hiter n i

end ContractionHelpers

section PolicyContraction

variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) (r β : S → A → ℝ)

/-- Supremum-norm Lipschitz bound `‖T^π J - T^π J'‖ ≤ γ * ‖J - J'‖` when `0 ≤ β(s, a) ≤ γ`. -/
theorem norm_saPolicyBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ)
    (π : S → PMF A) (J J' : S × A → ℝ) :
    ‖saPolicyBellmanOp P r β π J - saPolicyBellmanOp P r β π J'‖ ≤ γ * ‖J - J'‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (J - J')))).mpr fun ⟨s, a⟩ ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, saPolicyBellmanOp_apply, saPolicyBellmanOp_apply]
  have hdiff :
      (r s a + β s a * ∑ s' : S, (P s a s').toReal * ∑ a' : A, (π s' a').toReal * J (s', a')) -
      (r s a + β s a * ∑ s' : S, (P s a s').toReal * ∑ a' : A, (π s' a').toReal * J' (s', a')) =
      β s a * ∑ s' : S, (P s a s').toReal *
        ∑ a' : A, (π s' a').toReal * (J (s', a') - J' (s', a')) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (hβ₀ s a)]
  have hsum_le :
      |∑ s' : S, (P s a s').toReal *
        ∑ a' : A, (π s' a').toReal * (J (s', a') - J' (s', a'))| ≤ ‖J - J'‖ := by
    calc
      |∑ s' : S, (P s a s').toReal *
          ∑ a' : A, (π s' a').toReal * (J (s', a') - J' (s', a'))|
        ≤ ∑ s' : S, |(P s a s').toReal *
            ∑ a' : A, (π s' a').toReal * (J (s', a') - J' (s', a'))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s' : S, (P s a s').toReal * ‖J - J'‖ := by
          refine Finset.sum_le_sum fun s' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          calc
            |∑ a' : A, (π s' a').toReal * (J (s', a') - J' (s', a'))|
              ≤ ∑ a' : A, |(π s' a').toReal * (J (s', a') - J' (s', a'))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ a' : A, (π s' a').toReal * ‖J - J'‖ := by
                refine Finset.sum_le_sum fun a' _ ↦ ?_
                rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (J - J') (s', a')
            _ = ‖J - J'‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ = ‖J - J'‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  exact mul_le_mul (hβγ s a) hsum_le (abs_nonneg _) hγ₀

/-- For `0 ≤ β(s, a) ≤ γ < 1`, `saPolicyBellmanOp P r β π` is a `γ`-contraction on `S × A → ℝ`. -/
theorem contractingWith_saPolicyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ) (π : S → PMF A) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (saPolicyBellmanOp P r β π) :=
  contractingWith_of_pi_norm_sub_le hγ₀ hγ₁
    (norm_saPolicyBellmanOp_sub_le P r β hγ₀ hβ₀ hβγ π)

/-- Unique fixed-point action-value function `Q^π : S × A → ℝ` of randomized policy `π` under
state-action-dependent discount `β`. -/
def saPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ) (π : S → PMF A) : S × A → ℝ :=
  (contractingWith_saPolicyBellmanOp P r β hγ₀ hγ₁ hβ₀ hβγ π).fixedPoint
    (saPolicyBellmanOp P r β π)

/-- Definitional unfolding of `ProbabilityTheory.saPolicyValue`. -/
lemma saPolicyValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ) (π : S → PMF A) :
    saPolicyValue P r β hγ₀ hγ₁ hβ₀ hβγ π =
      (contractingWith_saPolicyBellmanOp P r β hγ₀ hγ₁ hβ₀ hβγ π).fixedPoint
        (saPolicyBellmanOp P r β π) := (rfl)

/-- Fixed-point Bellman equation $T^\pi Q^\pi = Q^\pi$ for `saPolicyValue`. -/
@[simp, grind =] theorem saPolicyBellmanOp_saPolicyValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ) (π : S → PMF A) :
    saPolicyBellmanOp P r β π (saPolicyValue P r β hγ₀ hγ₁ hβ₀ hβγ π) =
      saPolicyValue P r β hγ₀ hγ₁ hβ₀ hβγ π :=
  (contractingWith_saPolicyBellmanOp P r β hγ₀ hγ₁ hβ₀ hβγ π).fixedPoint_isFixedPt

/-- Uniqueness of `saPolicyValue`: any fixed point of `saPolicyBellmanOp` equals `saPolicyValue`. -/
theorem saPolicyValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ) (π : S → PMF A)
    {J : S × A → ℝ} (hJ : saPolicyBellmanOp P r β π J = J) :
    J = saPolicyValue P r β hγ₀ hγ₁ hβ₀ hβγ π :=
  (contractingWith_saPolicyBellmanOp P r β hγ₀ hγ₁ hβ₀ hβγ π).fixedPoint_unique hJ

/-- Superharmonic verification principle for $T^\pi$: if $T^\pi J \le J$, then $Q^\pi \le J$. -/
theorem saPolicyValue_le_of_saPolicyBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ) (π : S → PMF A)
    {J : S × A → ℝ} (hJ : saPolicyBellmanOp P r β π J ≤ J) :
    saPolicyValue P r β hγ₀ hγ₁ hβ₀ hβγ π ≤ J :=
  fixedPoint_le_of_op_le (saPolicyBellmanOp_mono P r β (hβ₀ := hβ₀) π)
    (contractingWith_saPolicyBellmanOp P r β hγ₀ hγ₁ hβ₀ hβγ π) hJ

/-- Subharmonic verification principle for $T^\pi$: if $J \le T^\pi J$, then $J \le Q^\pi$. -/
theorem le_saPolicyValue_of_le_saPolicyBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ) (π : S → PMF A)
    {J : S × A → ℝ} (hJ : J ≤ saPolicyBellmanOp P r β π J) :
    J ≤ saPolicyValue P r β hγ₀ hγ₁ hβ₀ hβγ π :=
  le_fixedPoint_of_le_op (saPolicyBellmanOp_mono P r β (hβ₀ := hβ₀) π)
    (contractingWith_saPolicyBellmanOp P r β hγ₀ hγ₁ hβ₀ hβγ π) hJ

end PolicyContraction

section OptContraction

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
  (P : S → A → PMF S) (r β : S → A → ℝ)

private lemma abs_sup'_sub_sup'_le {ι : Type*} [Fintype ι] [Nonempty ι] (f g : ι → ℝ) :
    |Finset.univ.sup' Finset.univ_nonempty f - Finset.univ.sup' Finset.univ_nonempty g| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |f i - g i|) := by
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  let M : ℝ := Finset.univ.sup' hne (fun j ↦ |f j - g j|)
  rw [abs_sub_le_iff]
  constructor
  · refine sub_le_iff_le_add.mpr (Finset.sup'_le hne f fun i _ ↦ ?_)
    have hgi : g i ≤ Finset.univ.sup' hne g := Finset.le_sup' g (Finset.mem_univ i)
    have hdiff : f i - g i ≤ M :=
      (le_abs_self _).trans (Finset.le_sup' (fun j ↦ |f j - g j|) (Finset.mem_univ i))
    linarith
  · refine sub_le_iff_le_add.mpr (Finset.sup'_le hne g fun i _ ↦ ?_)
    have hfi : f i ≤ Finset.univ.sup' hne f := Finset.le_sup' f (Finset.mem_univ i)
    have hdiff : g i - f i ≤ M :=
      (le_abs_self _).trans
        ((abs_sub_comm (g i) (f i)).le.trans
          (Finset.le_sup' (fun j ↦ |f j - g j|) (Finset.mem_univ i)))
    linarith

/-- Supremum-norm Lipschitz bound `‖T^* J - T^* J'‖ ≤ γ * ‖J - J'‖` when `0 ≤ β(s, a) ≤ γ`. -/
theorem norm_saOptBellmanOp_sub_le {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ) (J J' : S × A → ℝ) :
    ‖saOptBellmanOp P r β J - saOptBellmanOp P r β J'‖ ≤ γ * ‖J - J'‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (J - J')))).mpr fun ⟨s, a⟩ ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, saOptBellmanOp_apply, saOptBellmanOp_apply]
  have hdiff :
      (r s a + β s a * ∑ s' : S, (P s a s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ J (s', a'))) -
      (r s a + β s a * ∑ s' : S, (P s a s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ J' (s', a'))) =
      β s a * ∑ s' : S, (P s a s').toReal *
        (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ J (s', a')) -
         Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ J' (s', a'))) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (hβ₀ s a)]
  have hsum_le :
      |∑ s' : S, (P s a s').toReal *
        (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ J (s', a')) -
         Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ J' (s', a')))| ≤ ‖J - J'‖ := by
    calc
      |∑ s' : S, (P s a s').toReal *
          (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ J (s', a')) -
           Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ J' (s', a')))|
        ≤ ∑ s' : S, |(P s a s').toReal *
            (Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ J (s', a')) -
             Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ J' (s', a')))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s' : S, (P s a s').toReal * ‖J - J'‖ := by
          refine Finset.sum_le_sum fun s' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          refine (abs_sup'_sub_sup'_le (fun a' ↦ J (s', a')) (fun a' ↦ J' (s', a'))).trans ?_
          refine Finset.sup'_le Finset.univ_nonempty _ fun a' _ ↦ ?_
          simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (J - J') (s', a')
      _ = ‖J - J'‖ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  exact mul_le_mul (hβγ s a) hsum_le (abs_nonneg _) hγ₀

/-- For `0 ≤ β(s, a) ≤ γ < 1`, `saOptBellmanOp P r β` is a `γ`-contraction on `S × A → ℝ`. -/
theorem contractingWith_saOptBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (saOptBellmanOp P r β) :=
  contractingWith_of_pi_norm_sub_le hγ₀ hγ₁
    (norm_saOptBellmanOp_sub_le P r β hγ₀ hβ₀ hβγ)

/-- Unique optimal action-value function `Q^* : S × A → ℝ` under state-action discount `β`. -/
def saOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ) : S × A → ℝ :=
  (contractingWith_saOptBellmanOp P r β hγ₀ hγ₁ hβ₀ hβγ).fixedPoint (saOptBellmanOp P r β)

/-- Definitional unfolding of `ProbabilityTheory.saOptValue`. -/
lemma saOptValue_def {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ) :
    saOptValue P r β hγ₀ hγ₁ hβ₀ hβγ =
      (contractingWith_saOptBellmanOp P r β hγ₀ hγ₁ hβ₀ hβγ).fixedPoint
        (saOptBellmanOp P r β) := (rfl)

/-- Bellman optimality equation $T^* Q^* = Q^*$ for `saOptValue`. -/
@[simp, grind =] theorem saOptBellmanOp_saOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ) :
    saOptBellmanOp P r β (saOptValue P r β hγ₀ hγ₁ hβ₀ hβγ) =
      saOptValue P r β hγ₀ hγ₁ hβ₀ hβγ :=
  (contractingWith_saOptBellmanOp P r β hγ₀ hγ₁ hβ₀ hβγ).fixedPoint_isFixedPt

/-- Uniqueness of `saOptValue`: any fixed point of `saOptBellmanOp` equals `saOptValue`. -/
theorem saOptValue_unique {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ)
    {J : S × A → ℝ} (hJ : saOptBellmanOp P r β J = J) :
    J = saOptValue P r β hγ₀ hγ₁ hβ₀ hβγ :=
  (contractingWith_saOptBellmanOp P r β hγ₀ hγ₁ hβ₀ hβγ).fixedPoint_unique hJ

/-- Geometric value-iteration error bound for `saOptBellmanOp`. -/
theorem norm_iterate_saOptBellmanOp_sub_saOptValue_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ) (J₀ : S × A → ℝ) (n : ℕ) :
    ‖(saOptBellmanOp P r β)^[n] J₀ - saOptValue P r β hγ₀ hγ₁ hβ₀ hβγ‖ ≤
      γ ^ n / (1 - γ) * ‖saOptBellmanOp P r β J₀ - J₀‖ := by
  have h :=
    (contractingWith_saOptBellmanOp P r β hγ₀ hγ₁ hβ₀ hβγ).apriori_dist_iterate_fixedPoint_le
      J₀ n
  rw [dist_eq_norm, dist_comm J₀ _, dist_eq_norm] at h
  exact h.trans_eq (by
    change ‖saOptBellmanOp P r β J₀ - J₀‖ * γ ^ n / (1 - γ) =
      γ ^ n / (1 - γ) * ‖saOptBellmanOp P r β J₀ - J₀‖
    ring)

/-- Superharmonic verification principle for $T^*$: if $T^* J \le J$, then $Q^* \le J$. -/
theorem saOptValue_le_of_saOptBellmanOp_le {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ)
    {J : S × A → ℝ} (hJ : saOptBellmanOp P r β J ≤ J) :
    saOptValue P r β hγ₀ hγ₁ hβ₀ hβγ ≤ J :=
  fixedPoint_le_of_op_le (saOptBellmanOp_mono P r β (hβ₀ := hβ₀))
    (contractingWith_saOptBellmanOp P r β hγ₀ hγ₁ hβ₀ hβγ) hJ

/-- Subharmonic verification principle for $T^*$: if $J \le T^* J$, then $J \le Q^*$. -/
theorem le_saOptValue_of_le_saOptBellmanOp {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ)
    {J : S × A → ℝ} (hJ : J ≤ saOptBellmanOp P r β J) :
    J ≤ saOptValue P r β hγ₀ hγ₁ hβ₀ hβγ :=
  le_fixedPoint_of_le_op (saOptBellmanOp_mono P r β (hβ₀ := hβ₀))
    (contractingWith_saOptBellmanOp P r β hγ₀ hγ₁ hβ₀ hβγ) hJ

end OptContraction

/-! ### Greedy Policies, Optimality, and Non-Vacuity Witness -/

section SAGreedyDef

variable {S A : Type*} [Fintype A] [Nonempty A]

/-- Canonical deterministic greedy policy maximizing `J(s, ·)` at each state `s`. -/
def saGreedyPolicy (J : S × A → ℝ) : S → A :=
  fun s ↦ (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ J (s, a))).choose

/-- Definitional unfolding of `ProbabilityTheory.saGreedyPolicy`. -/
lemma saGreedyPolicy_def (J : S × A → ℝ) :
    saGreedyPolicy J = fun s ↦
      (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ J (s, a))).choose := (rfl)

/-- Evaluating `J` at `(s, saGreedyPolicy J s)` attains the action supremum at `s`. -/
lemma apply_saGreedyPolicy (J : S × A → ℝ) (s : S) :
    J (s, saGreedyPolicy J s) = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ J (s, a)) :=
  (Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a ↦ J (s, a))).choose_spec.2.symm

end SAGreedyDef

section SAGreedyOptimality

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
  (P : S → A → PMF S) (r β : S → A → ℝ)

/-- Every randomized stationary policy has value bounded above by `saOptValue`. -/
theorem saPolicyValue_le_saOptValue {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ) (π : S → PMF A) :
    saPolicyValue P r β hγ₀ hγ₁ hβ₀ hβγ π ≤ saOptValue P r β hγ₀ hγ₁ hβ₀ hβγ :=
  saPolicyValue_le_of_saPolicyBellmanOp_le P r β hγ₀ hγ₁ hβ₀ hβγ π
    ((saPolicyBellmanOp_le_saOptBellmanOp P r β (hβ₀ := hβ₀) π _).trans_eq
      (saOptBellmanOp_saOptValue P r β hγ₀ hγ₁ hβ₀ hβγ))

/-- The pure stationary policy induced by `saGreedyPolicy` on `saOptValue` attains `saOptValue`. -/
theorem saPolicyValue_eq_saOptValue_of_greedy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ γ) :
    saPolicyValue P r β hγ₀ hγ₁ hβ₀ hβγ
        (fun s ↦ PMF.pure (saGreedyPolicy (saOptValue P r β hγ₀ hγ₁ hβ₀ hβγ) s)) =
      saOptValue P r β hγ₀ hγ₁ hβ₀ hβγ := by
  classical
  symm
  refine saPolicyValue_unique P r β hγ₀ hγ₁ hβ₀ hβγ _ ?_
  ext ⟨s, a⟩
  simp only [saPolicyBellmanOp_apply, PMF.pure_apply, apply_ite ENNReal.toReal,
    ENNReal.toReal_one, ENNReal.toReal_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, apply_saGreedyPolicy]
  exact congr_fun (saOptBellmanOp_saOptValue P r β hγ₀ hγ₁ hβ₀ hβγ) (s, a)

end SAGreedyOptimality

section FinTwoWitness

/-- Nontrivial witness on `Fin 2`: a state-action-dependent discounted MDP with non-constant
discount factor `β(0, _) = 0` and `β(1, _) = 1 / 2` has distinct policy and optimal fixed points
(`Q^π(1, 1) = 1` vs `Q^*(1, 1) = 3 / 2`). -/
theorem exists_saPolicyValue_and_saOptValue_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (r β : Fin 2 → Fin 2 → ℝ)
      (hβ₀ : ∀ s a, 0 ≤ β s a) (hβγ : ∀ s a, β s a ≤ (1 / 2 : ℝ)),
      saPolicyValue P r β (by norm_num) (by norm_num) hβ₀ hβγ (fun _ ↦ PMF.pure 0) (1, 1) = 1 ∧
      saOptValue P r β (by norm_num) (by norm_num) hβ₀ hβγ (1, 1) = 3 / 2 := by
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ a ↦ PMF.pure a
  let r : Fin 2 → Fin 2 → ℝ := fun s a ↦ if s = 0 then 1 else if a = 1 then 3 / 4 else 0
  let β : Fin 2 → Fin 2 → ℝ := fun s _ ↦ if s = 0 then 0 else 1 / 2
  have hβ₀ : ∀ s a, 0 ≤ β s a := fun s _ ↦ by dsimp only [β]; split_ifs <;> norm_num
  have hβγ : ∀ s a, β s a ≤ (1 / 2 : ℝ) := fun s _ ↦ by dsimp only [β]; split_ifs <;> norm_num
  let Jπ : Fin 2 × Fin 2 → ℝ := fun sa ↦ if sa.1 = 0 then 1 else if sa.2 = 0 then 1 / 2 else 1
  let Jopt : Fin 2 × Fin 2 → ℝ :=
    fun sa ↦ if sa.1 = 0 then 1 else if sa.2 = 0 then 1 / 2 else 3 / 2
  refine ⟨P, r, β, hβ₀, hβγ, ?_, ?_⟩
  · have hfp : saPolicyBellmanOp P r β (fun _ ↦ PMF.pure 0) Jπ = Jπ := by
      ext ⟨s, a⟩
      fin_cases s <;> fin_cases a <;>
        simp only [saPolicyBellmanOp_apply, Fin.sum_univ_two, P, r, β, Jπ, PMF.pure_apply,
          Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte,
          ENNReal.toReal_one, ENNReal.toReal_zero] <;> norm_num
    have heq := saPolicyValue_unique P r β (by norm_num) (by norm_num) hβ₀ hβγ _ hfp
    have hval := congr_fun heq.symm (1, 1)
    simpa only [Jπ, one_ne_zero, ↓reduceIte] using hval
  · have hfp : saOptBellmanOp P r β Jopt = Jopt := by
      ext ⟨s, a⟩
      have hsup0 : Finset.univ.sup' Finset.univ_nonempty (fun a' : Fin 2 ↦ Jopt (0, a')) = 1 := by
        refine le_antisymm (Finset.sup'_le _ _ fun a' _ ↦ ?_) ?_
        · fin_cases a' <;> simp only [Jopt, ↓reduceIte, le_rfl]
        · exact le_trans (by simp only [Jopt, ↓reduceIte, le_rfl])
            (Finset.le_sup' (fun a' : Fin 2 ↦ Jopt (0, a')) (Finset.mem_univ (0 : Fin 2)))
      have hsup1 :
          Finset.univ.sup' Finset.univ_nonempty (fun a' : Fin 2 ↦ Jopt (1, a')) = 3 / 2 := by
        refine le_antisymm (Finset.sup'_le _ _ fun a' _ ↦ ?_) ?_
        · fin_cases a' <;> simp only [Jopt, Fin.zero_eta, Fin.mk_one, one_ne_zero, ↓reduceIte] <;>
            norm_num
        · exact le_trans (by simp only [Jopt, one_ne_zero, ↓reduceIte, le_rfl])
            (Finset.le_sup' (fun a' : Fin 2 ↦ Jopt (1, a')) (Finset.mem_univ (1 : Fin 2)))
      fin_cases s <;> fin_cases a <;>
        (rw [saOptBellmanOp_apply, Fin.sum_univ_two, hsup0, hsup1]
         simp only [P, r, β, Jopt, PMF.pure_apply, Fin.zero_eta, Fin.mk_one,
           zero_ne_one, one_ne_zero, ↓reduceIte, ENNReal.toReal_one, ENNReal.toReal_zero]
         norm_num)
    have heq := saOptValue_unique P r β (by norm_num) (by norm_num) hβ₀ hβγ hfp
    have hval := congr_fun heq.symm (1, 1)
    simpa only [Jopt, one_ne_zero, ↓reduceIte] using hval

end FinTwoWitness

end ProbabilityTheory

end
end

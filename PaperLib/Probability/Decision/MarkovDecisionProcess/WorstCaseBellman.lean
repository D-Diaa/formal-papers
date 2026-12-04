module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Topology.Order.OrderClosed
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Worst-Case Adversarial-Observation Bellman Operators for Discounted MDPs

Operator-theoretic foundations for discounted Markov decision processes under state-observation
adversarial perturbations (`B : S → Set S'`) and observation-based randomized policies
(`π : S' → PMF A`) on canonical `Mathlib` and `PaperLib` carriers (`PMF`, `S → ℝ`,
`ContractingWith`, `Set.Finite`, and `IsCompact`):

1. **Worst-case Bellman operator (`ProbabilityTheory.worstCaseBellmanOp`)**: infimum over perturbed
   observations `s' ∈ B s` of the `π(s')`-expected state-action Bellman evaluation
   `bellmanActionVal P r γ v s a`, with definitional lemmas, lower-bound and greatest-lower-bound
   characterizations, singleton and unperturbed reductions to `randPolicyBellmanOp`, and
   antitonicity in the perturbation set `B`.
2. **Contraction and Banach fixed point (`ProbabilityTheory.worstCasePolicyValue`)**: monotonicity,
   constant-shift equivariance, supremum-norm Lipschitz bound `‖T_B^π v - T_B^π w‖ ≤ γ ‖v - w‖`,
   `ContractingWith` instance for `0 ≤ γ < 1`, unique worst-case value vector
   `worstCasePolicyValue`, geometric value-iteration convergence, and superharmonic and
   subharmonic verification principles.
3. **Policy comparison, worst-case attainment, and `Fin 2` witnesses**: dominance
   `worstCasePolicyValue ≤ randPolicyValue` for any admissible observation selector `obs s ∈ B s`,
   existence of an attaining worst-case perturbation `sStar : S → S'` for finite perturbation sets
   and for compact perturbation sets under continuous policies (together with fixed-point
   realization as `randPolicyValue` under `sStar`), and strict-inequality and equality witnesses
   on `Fin 2`.

## Main declarations

- `ProbabilityTheory.worstCaseBellmanOp`, `ProbabilityTheory.worstCaseBellmanOp_def`,
  `ProbabilityTheory.worstCaseBellmanOp_apply`, `ProbabilityTheory.worstCaseBellmanOp_le`,
  `ProbabilityTheory.le_worstCaseBellmanOp_of_forall`,
  `ProbabilityTheory.worstCaseBellmanOp_singleton`,
  `ProbabilityTheory.worstCaseBellmanOp_eq_randPolicyBellmanOp`,
  `ProbabilityTheory.worstCaseBellmanOp_anti_perturbation`: worst-case adversarial Bellman
  operator and order/reduction API.
- `ProbabilityTheory.worstCaseBellmanOp_mono`, `ProbabilityTheory.worstCaseBellmanOp_add_const`,
  `ProbabilityTheory.norm_worstCaseBellmanOp_sub_le`,
  `ProbabilityTheory.contractingWith_worstCaseBellmanOp`,
  `ProbabilityTheory.worstCasePolicyValue`, `ProbabilityTheory.worstCasePolicyValue_def`,
  `ProbabilityTheory.worstCaseBellmanOp_worstCasePolicyValue`,
  `ProbabilityTheory.worstCasePolicyValue_unique`,
  `ProbabilityTheory.norm_iterate_worstCaseBellmanOp_sub_le`,
  `ProbabilityTheory.worstCasePolicyValue_le_of_worstCaseBellmanOp_le`,
  `ProbabilityTheory.le_worstCasePolicyValue_of_le_worstCaseBellmanOp`: contraction, unique Banach
  fixed point, value iteration, and verification principles.
- `ProbabilityTheory.worstCasePolicyValue_le_randPolicyValue`,
  `ProbabilityTheory.exists_worstCase_perturbation_of_finite`,
  `ProbabilityTheory.exists_worstCasePolicyValue_eq_randPolicyValue_of_finite`,
  `ProbabilityTheory.exists_worstCase_perturbation_of_isCompact`,
  `ProbabilityTheory.exists_worstCasePolicyValue_eq_randPolicyValue_of_isCompact`,
  `ProbabilityTheory.exists_worstCasePolicyValue_lt_randPolicyValue_fin_two`,
  `ProbabilityTheory.exists_worstCasePolicyValue_eq_randPolicyValue_fin_two`: comparison with
  nominal randomized policies, finite and compact attainment, and `Fin 2` witnesses.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Worst-Case Adversarial Bellman Operator and Basic API -/

section WorstCaseBellmanDefs
variable {S S' A : Type*} [Fintype S]

/-- Worst-case adversarial-observation Bellman operator taking the infimum over perturbed
observations $\tilde{s} \in B(s)$ of $\sum_{a \in A} \pi(a \mid \tilde{s})\,Q^v(s, a)$. -/
def worstCaseBellmanOp [Finite A] (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (B : S → Set S') (π : S' → PMF A) (v : S → ℝ) (s : S) : ℝ :=
  let _ := Fintype.ofFinite A
  sInf { ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ v s a | s' ∈ B s }

/-- Definitional unfolding of `ProbabilityTheory.worstCaseBellmanOp`. -/
lemma worstCaseBellmanOp_def [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (B : S → Set S') (π : S' → PMF A) (v : S → ℝ) :
    worstCaseBellmanOp P r γ B π v =
      fun s ↦ sInf { ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ v s a | s' ∈ B s } := by
  ext s
  simp only [worstCaseBellmanOp]
  congr! with y

/-- Evaluation formula for `ProbabilityTheory.worstCaseBellmanOp` at a state `s`. -/
@[simp, grind =]
lemma worstCaseBellmanOp_apply [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (B : S → Set S') (π : S' → PMF A) (v : S → ℝ) (s : S) :
    worstCaseBellmanOp P r γ B π v s =
      sInf { ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ v s a | s' ∈ B s } :=
  congr_fun (worstCaseBellmanOp_def P r γ B π v) s

private lemma bddBelow_worstCaseBellmanSet [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (B : S → Set S') (π : S' → PMF A) (v : S → ℝ) (s : S) :
    BddBelow { ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ v s a | s' ∈ B s } := by
  by_cases hA : Nonempty A
  · refine ⟨-(Finset.univ.sup' Finset.univ_nonempty
      fun a : A ↦ |bellmanActionVal P r γ v s a|), ?_⟩
    rintro _ ⟨s', _, rfl⟩
    have hle : ∀ a : A, -(Finset.univ.sup' Finset.univ_nonempty
        fun b : A ↦ |bellmanActionVal P r γ v s b|) ≤ bellmanActionVal P r γ v s a := fun a ↦ by
      have habs : |bellmanActionVal P r γ v s a| ≤
          Finset.univ.sup' Finset.univ_nonempty fun b : A ↦ |bellmanActionVal P r γ v s b| :=
        Finset.le_sup' (fun b : A ↦ |bellmanActionVal P r γ v s b|) (Finset.mem_univ a)
      linarith [neg_abs_le (bellmanActionVal P r γ v s a)]
    calc -(Finset.univ.sup' Finset.univ_nonempty fun b : A ↦ |bellmanActionVal P r γ v s b|)
        = ∑ a : A, (π s' a).toReal * -(Finset.univ.sup' Finset.univ_nonempty
            fun b : A ↦ |bellmanActionVal P r γ v s b|) := by
          rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      _ ≤ ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ v s a :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hle a) ENNReal.toReal_nonneg
  · have : IsEmpty A := not_nonempty_iff.mp hA
    refine ⟨0, ?_⟩
    rintro _ ⟨s', _, rfl⟩
    simp

/-- Any perturbed observation $\tilde{s} \in B(s)$ upper-bounds `worstCaseBellmanOp` at $s$. -/
theorem worstCaseBellmanOp_le [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (B : S → Set S') (π : S' → PMF A) (v : S → ℝ) {s : S} {s' : S'} (hs' : s' ∈ B s) :
    worstCaseBellmanOp P r γ B π v s ≤
      ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ v s a := by
  rw [worstCaseBellmanOp_apply]
  exact csInf_le (bddBelow_worstCaseBellmanSet P r γ B π v s) ⟨s', hs', rfl⟩

/-- Greatest-lower-bound property of `worstCaseBellmanOp` when $B(s)$ is nonempty. -/
theorem le_worstCaseBellmanOp_of_forall [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (B : S → Set S') (π : S' → PMF A) (v : S → ℝ) {s : S} (hB : (B s).Nonempty) {c : ℝ}
    (hc : ∀ s' ∈ B s, c ≤ ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ v s a) :
    c ≤ worstCaseBellmanOp P r γ B π v s := by
  rw [worstCaseBellmanOp_apply]
  refine le_csInf ?_ ?_
  · obtain ⟨s', hs'⟩ := hB
    exact ⟨_, ⟨s', hs', rfl⟩⟩
  · rintro _ ⟨s', hs', rfl⟩
    exact hc s' hs'

/-- On singleton observation sets $B(s) = \{\mathrm{obs}(s)\}$, `worstCaseBellmanOp` evaluates at
$\mathrm{obs}(s)$. -/
theorem worstCaseBellmanOp_singleton [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (obs : S → S') (π : S' → PMF A) (v : S → ℝ) (s : S) :
    worstCaseBellmanOp P r γ (fun x ↦ {obs x}) π v s =
      ∑ a : A, (π (obs s) a).toReal * bellmanActionVal P r γ v s a := by
  rw [worstCaseBellmanOp_apply]
  have hset :
      { ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ v s a | s' ∈ ({obs s} : Set S') } =
        { ∑ a : A, (π (obs s) a).toReal * bellmanActionVal P r γ v s a } := by
    ext y
    simp [eq_comm]
  rw [hset, csInf_singleton]

/-- On unperturbed singleton sets $B(s) = \{s\}$, `worstCaseBellmanOp` reduces to
`randPolicyBellmanOp`. -/
theorem worstCaseBellmanOp_eq_randPolicyBellmanOp [Fintype A] (P : S → A → PMF S) (r : S → A → ℝ)
    (γ : ℝ) (π : S → PMF A) (v : S → ℝ) :
    worstCaseBellmanOp P r γ (fun s ↦ {s}) π v = randPolicyBellmanOp P r γ π v := by
  ext s
  simp [randPolicyBellmanOp_apply]

/-- Larger perturbation sets produce smaller worst-case Bellman values: if $B_1(s) \subseteq B_2(s)$
and $B_1(s) \ne \emptyset$, then $(T_{B_2}^\pi v)(s) \le (T_{B_1}^\pi v)(s)$. -/
theorem worstCaseBellmanOp_anti_perturbation [Finite A] (P : S → A → PMF S) (r : S → A → ℝ)
    (γ : ℝ) {B₁ B₂ : S → Set S'} (π : S' → PMF A) (v : S → ℝ) {s : S}
    (hsub : B₁ s ⊆ B₂ s) (hB₁ : (B₁ s).Nonempty) :
    worstCaseBellmanOp P r γ B₂ π v s ≤ worstCaseBellmanOp P r γ B₁ π v s := by
  let _ := Fintype.ofFinite A
  exact le_worstCaseBellmanOp_of_forall P r γ B₁ π v hB₁ fun _ hs' ↦
    worstCaseBellmanOp_le P r γ B₂ π v (hsub hs')

end WorstCaseBellmanDefs

/-! ### Contraction, Unique Banach Fixed Point, and Verification Principles -/

section WorstCaseBellmanContraction
variable {S S' A : Type*} [Fintype S] [Finite A]

private lemma norm_op_sub_le_of_mono_add_const {T : (S → ℝ) → (S → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hmono : Monotone T)
    (hshift : ∀ (v : S → ℝ) (c : ℝ), T (v + Function.const S c) = T v + Function.const S (γ * c))
    (v w : S → ℝ) : ‖T v - T w‖ ≤ γ * ‖v - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (v - w)))).mpr fun s ↦ ?_
  have hvw : v ≤ w + Function.const S ‖v - w‖ := fun s₁ ↦ by
    have hn : ‖(v - w) s₁‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) s₁
    rw [Pi.sub_apply, Real.norm_eq_abs] at hn
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (v s₁ - w s₁)]
  have hwv : w ≤ v + Function.const S ‖v - w‖ := fun s₁ ↦ by
    have hn : ‖(v - w) s₁‖ ≤ ‖v - w‖ := norm_le_pi_norm (v - w) s₁
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at hn
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (w s₁ - v s₁)]
  have hup := hmono hvw s
  have hlo := hmono hwv s
  rw [hshift, Pi.add_apply, Function.const_apply] at hup hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For $\gamma \ge 0$ and nonempty perturbation sets $B(s)$, `worstCaseBellmanOp` is monotone in
the value vector. -/
theorem worstCaseBellmanOp_mono (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (B : S → Set S') (hB : ∀ s, (B s).Nonempty) (π : S' → PMF A) :
    Monotone (worstCaseBellmanOp P r γ B π) := by
  let _ := Fintype.ofFinite A
  exact fun _ _ hvw s ↦
    le_worstCaseBellmanOp_of_forall P r γ B π _ (hB s) fun s' hs' ↦
      (worstCaseBellmanOp_le P r γ B π _ hs').trans <|
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (bellmanActionVal_mono P r hγ₀ hvw s a) ENNReal.toReal_nonneg

/-- Constant-shift equivariance $T_B^\pi(v + c\,\mathbf{1}_S) = T_B^\pi v + \gamma c\,\mathbf{1}_S$
whenever every $B(s)$ is nonempty. -/
theorem worstCaseBellmanOp_add_const (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (B : S → Set S') (hB : ∀ s, (B s).Nonempty) (π : S' → PMF A) (v : S → ℝ) (c : ℝ) :
    worstCaseBellmanOp P r γ B π (v + Function.const S c) =
      worstCaseBellmanOp P r γ B π v + Function.const S (γ * c) := by
  let _ := Fintype.ofFinite A
  ext s
  have hsum : ∀ s' : S',
      ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ (v + Function.const S c) s a =
        (∑ a : A, (π s' a).toReal * bellmanActionVal P r γ v s a) + γ * c := fun s' ↦ by
    simp only [bellmanActionVal_add_const, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      PMF.sum_toReal_eq_one, one_mul]
  rw [Pi.add_apply, Function.const_apply]
  apply le_antisymm
  · have hle : worstCaseBellmanOp P r γ B π (v + Function.const S c) s - γ * c ≤
        worstCaseBellmanOp P r γ B π v s :=
      le_worstCaseBellmanOp_of_forall P r γ B π v (hB s) fun s' hs' ↦ by
        have h1 := worstCaseBellmanOp_le P r γ B π (v + Function.const S c) hs'
        rw [hsum s'] at h1
        linarith
    linarith
  · refine le_worstCaseBellmanOp_of_forall P r γ B π (v + Function.const S c) (hB s) fun s' hs' ↦ ?_
    rw [hsum s']
    linarith [worstCaseBellmanOp_le P r γ B π v hs']

/-- Supremum-norm Lipschitz bound $\|T_B^\pi v - T_B^\pi w\|_\infty \le \gamma \|v - w\|_\infty$. -/
theorem norm_worstCaseBellmanOp_sub_le (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (B : S → Set S') (hB : ∀ s, (B s).Nonempty) (π : S' → PMF A) (v w : S → ℝ) :
    ‖worstCaseBellmanOp P r γ B π v - worstCaseBellmanOp P r γ B π w‖ ≤ γ * ‖v - w‖ :=
  norm_op_sub_le_of_mono_add_const hγ₀ (worstCaseBellmanOp_mono P r hγ₀ B hB π)
    (worstCaseBellmanOp_add_const P r γ B hB π) v w

/-- For $\gamma \in [0, 1)$ and nonempty perturbation sets $B(s)$, `worstCaseBellmanOp` is a
$\gamma$-contraction on `S → ℝ`. -/
theorem contractingWith_worstCaseBellmanOp (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (B : S → Set S') (hB : ∀ s, (B s).Nonempty) (π : S' → PMF A) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (worstCaseBellmanOp P r γ B π) := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  change dist (worstCaseBellmanOp P r γ B π v) (worstCaseBellmanOp P r γ B π w) ≤ γ * dist v w
  simpa only [dist_eq_norm] using norm_worstCaseBellmanOp_sub_le P r hγ₀ B hB π v w

/-- Unique Banach fixed-point value vector $v_B^\pi \in \mathbb{R}^S$ of `worstCaseBellmanOp` for
$\gamma \in [0, 1)$. -/
def worstCasePolicyValue (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (B : S → Set S') (hB : ∀ s, (B s).Nonempty) (π : S' → PMF A) : S → ℝ :=
  (contractingWith_worstCaseBellmanOp P r hγ₀ hγ₁ B hB π).fixedPoint
    (worstCaseBellmanOp P r γ B π)

/-- Definitional unfolding of `ProbabilityTheory.worstCasePolicyValue`. -/
lemma worstCasePolicyValue_def (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (B : S → Set S') (hB : ∀ s, (B s).Nonempty) (π : S' → PMF A) :
    worstCasePolicyValue P r hγ₀ hγ₁ B hB π =
      (contractingWith_worstCaseBellmanOp P r hγ₀ hγ₁ B hB π).fixedPoint
        (worstCaseBellmanOp P r γ B π) :=
  (rfl)

/-- Fixed-point equation $T_B^\pi v_B^\pi = v_B^\pi$ for `worstCasePolicyValue`. -/
@[simp, grind =]
theorem worstCaseBellmanOp_worstCasePolicyValue (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (B : S → Set S') (hB : ∀ s, (B s).Nonempty) (π : S' → PMF A) :
    worstCaseBellmanOp P r γ B π (worstCasePolicyValue P r hγ₀ hγ₁ B hB π) =
      worstCasePolicyValue P r hγ₀ hγ₁ B hB π :=
  (contractingWith_worstCaseBellmanOp P r hγ₀ hγ₁ B hB π).fixedPoint_isFixedPt

/-- Uniqueness of `worstCasePolicyValue`: any fixed point of `worstCaseBellmanOp` equals
`worstCasePolicyValue`. -/
theorem worstCasePolicyValue_unique (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (B : S → Set S') (hB : ∀ s, (B s).Nonempty) (π : S' → PMF A) {v : S → ℝ}
    (hv : worstCaseBellmanOp P r γ B π v = v) :
    v = worstCasePolicyValue P r hγ₀ hγ₁ B hB π :=
  (contractingWith_worstCaseBellmanOp P r hγ₀ hγ₁ B hB π).fixedPoint_unique hv

/-- Geometric value-iteration error bound
$\|(T_B^\pi)^{(n)} v_0 - v_B^\pi\|_\infty \le
\frac{\gamma^n}{1 - \gamma} \|T_B^\pi v_0 - v_0\|_\infty$. -/
theorem norm_iterate_worstCaseBellmanOp_sub_le (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (B : S → Set S') (hB : ∀ s, (B s).Nonempty) (π : S' → PMF A) (v₀ : S → ℝ) (n : ℕ) :
    ‖(worstCaseBellmanOp P r γ B π)^[n] v₀ - worstCasePolicyValue P r hγ₀ hγ₁ B hB π‖ ≤
      γ ^ n / (1 - γ) * ‖worstCaseBellmanOp P r γ B π v₀ - v₀‖ := by
  have h :=
    (contractingWith_worstCaseBellmanOp P r hγ₀ hγ₁ B hB π).apriori_dist_iterate_fixedPoint_le v₀ n
  rw [dist_eq_norm, dist_comm v₀, dist_eq_norm] at h
  change ‖(worstCaseBellmanOp P r γ B π)^[n] v₀ - worstCasePolicyValue P r hγ₀ hγ₁ B hB π‖ ≤
      ‖worstCaseBellmanOp P r γ B π v₀ - v₀‖ * γ ^ n / (1 - γ) at h
  exact h.trans_eq (by ring)

/-- Superharmonic verification principle for $T_B^\pi$: if $T_B^\pi v \le v$, then
$v_B^\pi \le v$. -/
theorem worstCasePolicyValue_le_of_worstCaseBellmanOp_le
    (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (B : S → Set S') (hB : ∀ s, (B s).Nonempty) (π : S' → PMF A) {v : S → ℝ}
    (hv : worstCaseBellmanOp P r γ B π v ≤ v) :
    worstCasePolicyValue P r hγ₀ hγ₁ B hB π ≤ v := by
  have hmono := worstCaseBellmanOp_mono P r hγ₀ B hB π
  have hiter : ∀ n : ℕ, (worstCaseBellmanOp P r γ B π)^[n] v ≤ v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' _ n v ▸ (hmono ih).trans hv
  exact fun s ↦ le_of_tendsto'
    ((continuous_apply s).tendsto _ |>.comp
      ((contractingWith_worstCaseBellmanOp P r hγ₀ hγ₁ B hB π).tendsto_iterate_fixedPoint v))
    fun n ↦ hiter n s

/-- Subharmonic verification principle for $T_B^\pi$: if $v \le T_B^\pi v$, then
$v \le v_B^\pi$. -/
theorem le_worstCasePolicyValue_of_le_worstCaseBellmanOp
    (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (B : S → Set S') (hB : ∀ s, (B s).Nonempty) (π : S' → PMF A) {v : S → ℝ}
    (hv : v ≤ worstCaseBellmanOp P r γ B π v) :
    v ≤ worstCasePolicyValue P r hγ₀ hγ₁ B hB π := by
  have hmono := worstCaseBellmanOp_mono P r hγ₀ B hB π
  have hiter : ∀ n : ℕ, v ≤ (worstCaseBellmanOp P r γ B π)^[n] v := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Function.iterate_succ_apply' _ n v ▸ hv.trans (hmono ih)
  exact fun s ↦ ge_of_tendsto'
    ((continuous_apply s).tendsto _ |>.comp
      ((contractingWith_worstCaseBellmanOp P r hγ₀ hγ₁ B hB π).tendsto_iterate_fixedPoint v))
    fun n ↦ hiter n s

end WorstCaseBellmanContraction

/-! ### Policy Dominance, Worst-Case Attainment, and `Fin 2` Witnesses -/

section WorstCaseAttainment
variable {S S' A : Type*} [Fintype S] [Fintype A]

/-- Any observation selector $\mathrm{obs} : S \to S'$ satisfying $\mathrm{obs}(s) \in B(s)$ for
all $s \in S$ yields a randomized policy $s \mapsto \pi(\mathrm{obs}(s))$ whose value dominates
$v_B^\pi$. -/
theorem worstCasePolicyValue_le_randPolicyValue (P : S → A → PMF S) (r : S → A → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (B : S → Set S') (hB : ∀ s, (B s).Nonempty) (π : S' → PMF A)
    (obs : S → S') (hobs : ∀ s, obs s ∈ B s) :
    worstCasePolicyValue P r hγ₀ hγ₁ B hB π ≤
      randPolicyValue P r hγ₀ hγ₁ (fun s ↦ π (obs s)) := by
  refine worstCasePolicyValue_le_of_worstCaseBellmanOp_le P r hγ₀ hγ₁ B hB π fun s ↦ ?_
  calc worstCaseBellmanOp P r γ B π (randPolicyValue P r hγ₀ hγ₁ (fun x ↦ π (obs x))) s
      ≤ ∑ a : A, (π (obs s) a).toReal *
          bellmanActionVal P r γ (randPolicyValue P r hγ₀ hγ₁ (fun x ↦ π (obs x))) s a :=
        worstCaseBellmanOp_le P r γ B π _ (hobs s)
    _ = randPolicyBellmanOp P r γ (fun x ↦ π (obs x))
          (randPolicyValue P r hγ₀ hγ₁ (fun x ↦ π (obs x))) s :=
        (randPolicyBellmanOp_apply P r γ (fun x ↦ π (obs x)) _ s).symm
    _ = randPolicyValue P r hγ₀ hγ₁ (fun x ↦ π (obs x)) s :=
        congr_fun (randPolicyBellmanOp_randPolicyValue P r hγ₀ hγ₁ (fun x ↦ π (obs x))) s

/-- Existence of a statewise attaining worst-case perturbation $s^* : S \to S'$ when every $B(s)$
is finite and nonempty. -/
theorem exists_worstCase_perturbation_of_finite (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (B : S → Set S') (hfin : ∀ s, (B s).Finite) (hB : ∀ s, (B s).Nonempty)
    (π : S' → PMF A) (v : S → ℝ) :
    ∃ sStar : S → S', (∀ s, sStar s ∈ B s) ∧
      ∀ s, worstCaseBellmanOp P r γ B π v s =
        ∑ a : A, (π (sStar s) a).toReal * bellmanActionVal P r γ v s a := by
  have hex : ∀ s : S, ∃ s' ∈ B s, worstCaseBellmanOp P r γ B π v s =
      ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ v s a := fun s ↦ by
    obtain ⟨s', hs'_mem, hs'_min⟩ := Finset.exists_mem_eq_inf'
      ((hfin s).toFinset_nonempty.mpr (hB s))
      (fun x : S' ↦ ∑ a : A, (π x a).toReal * bellmanActionVal P r γ v s a)
    have hs' : s' ∈ B s := (hfin s).mem_toFinset.mp hs'_mem
    refine ⟨s', hs', le_antisymm (worstCaseBellmanOp_le P r γ B π v hs') ?_⟩
    refine le_worstCaseBellmanOp_of_forall P r γ B π v (hB s) fun x hx ↦ ?_
    rw [← hs'_min]
    exact Finset.inf'_le _ ((hfin s).mem_toFinset.mpr hx)
  choose sStar hsStar hval using hex
  exact ⟨sStar, hsStar, hval⟩

/-- On finite nonempty perturbation sets, `worstCasePolicyValue` is realized as the randomized
policy value of an attaining worst-case perturbation $s^* : S \to S'$. -/
theorem exists_worstCasePolicyValue_eq_randPolicyValue_of_finite (P : S → A → PMF S)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (B : S → Set S') (hfin : ∀ s, (B s).Finite) (hB : ∀ s, (B s).Nonempty)
    (π : S' → PMF A) :
    ∃ sStar : S → S', (∀ s, sStar s ∈ B s) ∧
      worstCasePolicyValue P r hγ₀ hγ₁ B hB π =
        randPolicyValue P r hγ₀ hγ₁ (fun s ↦ π (sStar s)) := by
  obtain ⟨sStar, hsStar, hval⟩ := exists_worstCase_perturbation_of_finite P r γ B hfin hB π
    (worstCasePolicyValue P r hγ₀ hγ₁ B hB π)
  refine ⟨sStar, hsStar, randPolicyValue_unique P r hγ₀ hγ₁ (fun s ↦ π (sStar s)) ?_⟩
  ext s
  rw [randPolicyBellmanOp_apply, ← hval s]
  exact congr_fun (worstCaseBellmanOp_worstCasePolicyValue P r hγ₀ hγ₁ B hB π) s

/-- Existence of a statewise attaining worst-case perturbation $s^* : S \to S'$ when every $B(s)$
is compact and nonempty and $\tilde{s} \mapsto \pi(a \mid \tilde{s})$ is continuous for each
$a \in A$. -/
theorem exists_worstCase_perturbation_of_isCompact [TopologicalSpace S']
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (B : S → Set S') (hcompact : ∀ s, IsCompact (B s)) (hB : ∀ s, (B s).Nonempty)
    (π : S' → PMF A) (hπ : ∀ a : A, Continuous (fun s' : S' ↦ (π s' a).toReal))
    (v : S → ℝ) :
    ∃ sStar : S → S', (∀ s, sStar s ∈ B s) ∧
      ∀ s, worstCaseBellmanOp P r γ B π v s =
        ∑ a : A, (π (sStar s) a).toReal * bellmanActionVal P r γ v s a := by
  have hex : ∀ s : S, ∃ s' ∈ B s, worstCaseBellmanOp P r γ B π v s =
      ∑ a : A, (π s' a).toReal * bellmanActionVal P r γ v s a := fun s ↦ by
    have hcont : Continuous
        (fun x : S' ↦ ∑ a : A, (π x a).toReal * bellmanActionVal P r γ v s a) := by
      fun_prop
    obtain ⟨s', hs', hmin⟩ := (hcompact s).exists_isMinOn (hB s) hcont.continuousOn
    refine ⟨s', hs', le_antisymm (worstCaseBellmanOp_le P r γ B π v hs') ?_⟩
    exact le_worstCaseBellmanOp_of_forall P r γ B π v (hB s) fun x hx ↦ hmin hx
  choose sStar hsStar hval using hex
  exact ⟨sStar, hsStar, hval⟩

/-- On compact nonempty perturbation sets with continuous policies, `worstCasePolicyValue` is
realized as the randomized policy value of an attaining worst-case perturbation $s^* : S \to S'$. -/
theorem exists_worstCasePolicyValue_eq_randPolicyValue_of_isCompact [TopologicalSpace S']
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (B : S → Set S') (hcompact : ∀ s, IsCompact (B s)) (hB : ∀ s, (B s).Nonempty)
    (π : S' → PMF A) (hπ : ∀ a : A, Continuous (fun s' : S' ↦ (π s' a).toReal)) :
    ∃ sStar : S → S', (∀ s, sStar s ∈ B s) ∧
      worstCasePolicyValue P r hγ₀ hγ₁ B hB π =
        randPolicyValue P r hγ₀ hγ₁ (fun s ↦ π (sStar s)) := by
  obtain ⟨sStar, hsStar, hval⟩ := exists_worstCase_perturbation_of_isCompact P r γ B hcompact hB π
    hπ (worstCasePolicyValue P r hγ₀ hγ₁ B hB π)
  refine ⟨sStar, hsStar, randPolicyValue_unique P r hγ₀ hγ₁ (fun s ↦ π (sStar s)) ?_⟩
  ext s
  rw [randPolicyBellmanOp_apply, ← hval s]
  exact congr_fun (worstCaseBellmanOp_worstCasePolicyValue P r hγ₀ hγ₁ B hB π) s

end WorstCaseAttainment

section FinTwoWitnesses

/-- Strict separation witness on `Fin 2`: there exist a two-state, two-action MDP, perturbation
sets $B(s)$ containing nominal observations $\mathrm{obs}(s)$, and a policy $\pi$ for which
$v_B^\pi(s_0) < v^{\pi \circ \mathrm{obs}}(s_0)$ at $\gamma = 1/2$. -/
theorem exists_worstCasePolicyValue_lt_randPolicyValue_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (r : Fin 2 → Fin 2 → ℝ)
      (B : Fin 2 → Set (Fin 2)) (hB : ∀ s, (B s).Nonempty)
      (π : Fin 2 → PMF (Fin 2)) (obs : Fin 2 → Fin 2) (_ : ∀ s, obs s ∈ B s) (s₀ : Fin 2),
      worstCasePolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) B hB π s₀ <
        randPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) (fun s ↦ π (obs s)) s₀ := by
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun s _ ↦ PMF.pure s
  let r : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 1 else 0
  let B : Fin 2 → Set (Fin 2) := fun _ ↦ Set.univ
  have hB : ∀ s : Fin 2, (B s).Nonempty := fun _ ↦ ⟨0, trivial⟩
  let π : Fin 2 → PMF (Fin 2) := fun s' ↦ PMF.pure s'
  let obs : Fin 2 → Fin 2 := fun _ ↦ 0
  have hobs : ∀ s : Fin 2, obs s ∈ B s := fun _ ↦ trivial
  have hwc : (fun _ : Fin 2 ↦ (0 : ℝ)) =
      worstCasePolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) B hB π := by
    refine worstCasePolicyValue_unique P r (by norm_num) (by norm_num) B hB π ?_
    ext s
    apply le_antisymm
    · refine (worstCaseBellmanOp_le P r (1 / 2) B π (fun _ ↦ 0) (s' := 1) trivial).trans_eq ?_
      simp [P, r, π, bellmanActionVal_def, PMF.pure_apply]
    · refine le_worstCaseBellmanOp_of_forall P r (1 / 2) B π (fun _ ↦ 0) (hB s) fun s' _ ↦ ?_
      fin_cases s' <;> simp [P, r, π, bellmanActionVal_def, PMF.pure_apply]
  have hrand : (fun _ : Fin 2 ↦ (2 : ℝ)) =
      randPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (fun s ↦ π (obs s)) := by
    refine randPolicyValue_unique P r (by norm_num) (by norm_num) (fun s ↦ π (obs s)) ?_
    ext s
    fin_cases s <;> simp [P, r, π, obs, randPolicyBellmanOp_apply, bellmanActionVal_def,
      PMF.pure_apply] <;> norm_num
  refine ⟨P, r, B, hB, π, obs, hobs, 0, ?_⟩
  rw [← hwc, ← hrand]
  norm_num

/-- Equality witness on `Fin 2` with nontrivial perturbation sets $B(s) = \mathrm{univ}$: when
rewards are invariant across actions, $v_B^\pi = v^{\pi \circ \mathrm{obs}}$ at $\gamma = 1/2$. -/
theorem exists_worstCasePolicyValue_eq_randPolicyValue_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (r : Fin 2 → Fin 2 → ℝ)
      (B : Fin 2 → Set (Fin 2)) (hB : ∀ s, (B s).Nonempty)
      (π : Fin 2 → PMF (Fin 2)) (obs : Fin 2 → Fin 2) (_ : ∀ s, obs s ∈ B s),
      worstCasePolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) B hB π =
        randPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) (fun s ↦ π (obs s)) := by
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun s _ ↦ PMF.pure s
  let r : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let B : Fin 2 → Set (Fin 2) := fun _ ↦ Set.univ
  have hB : ∀ s : Fin 2, (B s).Nonempty := fun _ ↦ ⟨0, trivial⟩
  let π : Fin 2 → PMF (Fin 2) := fun s' ↦ PMF.pure s'
  let obs : Fin 2 → Fin 2 := fun s ↦ s
  have hobs : ∀ s : Fin 2, obs s ∈ B s := fun _ ↦ trivial
  have hwc : (fun _ : Fin 2 ↦ (2 : ℝ)) =
      worstCasePolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) B hB π := by
    refine worstCasePolicyValue_unique P r (by norm_num) (by norm_num) B hB π ?_
    ext s
    apply le_antisymm
    · refine (worstCaseBellmanOp_le P r (1 / 2) B π (fun _ ↦ 2) (s' := 0) trivial).trans_eq ?_
      fin_cases s <;> simp [P, r, π, bellmanActionVal_def, PMF.pure_apply] <;> norm_num
    · refine le_worstCaseBellmanOp_of_forall P r (1 / 2) B π (fun _ ↦ 2) (hB s) fun s' _ ↦ ?_
      fin_cases s <;> fin_cases s' <;> simp [P, r, π, bellmanActionVal_def, PMF.pure_apply]
        <;> norm_num
  have hrand : (fun _ : Fin 2 ↦ (2 : ℝ)) =
      randPolicyValue P r (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (fun s ↦ π (obs s)) := by
    refine randPolicyValue_unique P r (by norm_num) (by norm_num) (fun s ↦ π (obs s)) ?_
    ext s
    fin_cases s <;> simp [P, r, π, obs, randPolicyBellmanOp_apply, bellmanActionVal_def,
      PMF.pure_apply] <;> norm_num
  refine ⟨P, r, B, hB, π, obs, hobs, ?_⟩
  rw [← hwc, ← hrand]

end FinTwoWitnesses

end ProbabilityTheory

end
end

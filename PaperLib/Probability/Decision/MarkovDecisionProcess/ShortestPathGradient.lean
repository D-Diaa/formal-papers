module

public import PaperLib.Probability.Decision.MarkovDecisionProcess.StochasticShortestPath
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Stochastic Shortest Path MDPs: Smoothness, Policy Gradients, Optimality, and Witnesses

Higher-order smoothness (`ContDiffAt`, `ContDiffOn`), expected non-terminal state visitation
counts, exact unnormalized and normalized episodic policy gradients (`HasFDerivAt` and
`HasGradientAt`), Bellman optimality of deterministic stationary policies, and concrete `Fin 3`
proper and improper policy witnesses for finite-state Stochastic Shortest Path (SSP) MDPs.

## Main declarations

* `ProbabilityTheory.contDiffAt_sspPolicyValue`, `ProbabilityTheory.contDiffOn_sspPolicyValue`:
  `C^n` smoothness of `θ ↦ sspPolicyValue P g avail t (φ θ) s` on the locus of proper policies.
* `ProbabilityTheory.sspVisitationCount`, `ProbabilityTheory.sspVisitationCount_eq_tsum_pow`:
  expected total visits to state `s` from `s₀` prior to absorption at `t`.
* `ProbabilityTheory.hasFDerivAt_sspPolicyValue`,
  `ProbabilityTheory.smul_hasFDerivAt_sspPolicyValue_normalized`,
  `ProbabilityTheory.hasGradientAt_sspPolicyValue`,
  `ProbabilityTheory.smul_hasGradientAt_sspPolicyValue_normalized`: exact unnormalized and
  normalized episodic policy gradient formulas in Fréchet and inner-product gradient form.
* `ProbabilityTheory.exists_sspOptPolicy`: existence of an optimal feasible deterministic
  stationary SSP policy satisfying the Bellman optimality equations and dominating all proper
  stationary randomized policies.
* `ProbabilityTheory.sspWitnessKernel`, `ProbabilityTheory.sspWitnessAvail`,
  `ProbabilityTheory.sspWitnessCost`, `ProbabilityTheory.sspWitnessPolicy`,
  `ProbabilityTheory.sspImproperWitnessPolicy`,
  `ProbabilityTheory.isSSPTransitionKernel_sspWitnessKernel`,
  `ProbabilityTheory.isSSPPolicy_sspWitnessPolicy`,
  `ProbabilityTheory.isProperSSPPolicy_sspWitnessPolicy`,
  `ProbabilityTheory.not_isProperSSPPolicy_sspImproperWitnessPolicy`,
  `ProbabilityTheory.sspPolicyValue_sspWitnessPolicy`: concrete 3-state SSP witness separating
  proper and improper feasible policies and verifying exact Bellman values.
-/

public section

open Filter Finset InnerProductSpace Matrix Topology
open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Smoothness (C^n), Visitation Counts, Policy Gradient, and Bellman Optimality -/

section SmoothnessPolicyGradientAndOptimality

variable {S A : Type*}

private lemma sum_eq_add_sum_subtype_ne {S : Type*} [Fintype S] [DecidableEq S]
    {M : Type*} [AddCommMonoid M] (t : S) (f : S → M) :
    ∑ s : S, f s = f t + ∑ u : {s : S // s ≠ t}, f u.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ t)]
  congr 1
  rw [← Finset.sum_coe_sort (Finset.univ.erase t)]
  refine Finset.sum_bij (fun u _ ↦ (⟨u.1, (Finset.mem_erase.mp u.2).1⟩ : {s : S // s ≠ t}))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {s : S // s ≠ t} → S) h))
    (fun u _ ↦ ⟨⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩,
      Finset.mem_univ _, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

private lemma pow_entry_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : ∀ u v, 0 ≤ Q u v) (k : ℕ) (u v : ι) : 0 ≤ (Q ^ k) u v := by
  induction k generalizing u v with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> positivity
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih u w) (hQ w v)

private lemma sum_pow_add_le_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : ∀ u v, 0 ≤ Q u v) (m n : ℕ) {B : ℝ} (hB : ∀ w, ∑ v, (Q ^ n) w v ≤ B) (u : ι) :
    ∑ v, (Q ^ (m + n)) u v ≤ (∑ w, (Q ^ m) u w) * B := by
  rw [pow_add]
  simp_rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hB w) (pow_entry_nonneg hQ m u w)

private lemma sum_range_mul_div_eq {p N : ℕ} (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (N * p), f (k / p) = p * ∑ q ∈ Finset.range N, f q := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have hcongr : ∀ r ∈ Finset.range p, f ((N * p + r) / p) = f N := fun r hr ↦ by
        rw [Finset.mem_range] at hr
        rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr, zero_add]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma sum_range_geom_le {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (N : ℕ) :
    ∑ q ∈ Finset.range N, ρ ^ q ≤ (1 - ρ)⁻¹ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hid : (1 - ρ) * ∑ q ∈ Finset.range N, ρ ^ q = 1 - ρ ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hmul : (1 - ρ) * ∑ q ∈ Finset.range N, ρ ^ q ≤ 1 := by
    rw [hid]; linarith [pow_nonneg hρ₀ N]
  rw [← one_div, le_div_iff₀' h1ρ]
  exact hmul

private lemma le_mul_div_add_one {p : ℕ} (hp : 0 < p) (n : ℕ) : n ≤ (n / p + 1) * p := by
  calc n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
    _ = (n / p) * p + n % p := by rw [mul_comm]
    _ ≤ (n / p) * p + p := Nat.add_le_add_left (Nat.mod_lt n hp).le _
    _ = (n / p + 1) * p := by ring

private lemma summable_pow_div {p : ℕ} (hp : 0 < p) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun k : ℕ ↦ ρ ^ (k / p)) := by
  refine summable_of_sum_range_le (c := (p : ℝ) * (1 - ρ)⁻¹)
    (fun _ ↦ pow_nonneg hρ₀ _) fun n ↦ ?_
  calc ∑ k ∈ Finset.range n, ρ ^ (k / p)
      ≤ ∑ k ∈ Finset.range ((n / p + 1) * p), ρ ^ (k / p) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_mul_div_add_one hp n))
          fun _ _ _ ↦ pow_nonneg hρ₀ _
    _ = p * ∑ q ∈ Finset.range (n / p + 1), ρ ^ q := sum_range_mul_div_eq _
    _ ≤ p * (1 - ρ)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_range_geom_le hρ₀ hρ₁ _) (Nat.cast_nonneg p)

private lemma sum_tsum_pow_eq_tsum_pow_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hsum : ∀ u v, Summable (fun k : ℕ ↦ (Q ^ k) u v)) (u v : ι) :
    (∑ w, Q u w * ∑' k : ℕ, (Q ^ k) w v) = (∑' k : ℕ, (Q ^ k) u v) - (1 : Matrix ι ι ℝ) u v ∧
    (∑ w, (∑' k : ℕ, (Q ^ k) u w) * Q w v) = (∑' k : ℕ, (Q ^ k) u v) - (1 : Matrix ι ι ℝ) u v := by
  have h1 : (∑ w, Q u w * ∑' k : ℕ, (Q ^ k) w v) = ∑' k : ℕ, (Q ^ (k + 1)) u v := by
    have hterm : ∀ w, Q u w * (∑' k : ℕ, (Q ^ k) w v) = ∑' k : ℕ, Q u w * (Q ^ k) w v :=
      fun w ↦ (Summable.tsum_mul_left (a := Q u w) (hsum w v)).symm
    rw [Finset.sum_congr rfl fun w _ ↦ hterm w,
      ← Summable.tsum_finsetSum fun w _ ↦ (hsum w v).mul_left (Q u w)]
    exact tsum_congr fun k ↦ by rw [pow_succ', Matrix.mul_apply]
  have h2 : (∑ w, (∑' k : ℕ, (Q ^ k) u w) * Q w v) = ∑' k : ℕ, (Q ^ (k + 1)) u v := by
    have hterm : ∀ w, (∑' k : ℕ, (Q ^ k) u w) * Q w v = ∑' k : ℕ, (Q ^ k) u w * Q w v :=
      fun w ↦ (Summable.tsum_mul_right (a := Q w v) (hsum u w)).symm
    rw [Finset.sum_congr rfl fun w _ ↦ hterm w,
      ← Summable.tsum_finsetSum fun w _ ↦ (hsum u w).mul_right (Q w v)]
    exact tsum_congr fun k ↦ by rw [pow_succ, Matrix.mul_apply]
  have h0 : (∑' k : ℕ, (Q ^ k) u v) = (1 : Matrix ι ι ℝ) u v + ∑' k : ℕ, (Q ^ (k + 1)) u v := by
    rw [(hsum u v).tsum_eq_zero_add, pow_zero]
  rw [h1, h2, h0, add_sub_cancel_left]
  exact ⟨rfl, rfl⟩

private lemma sum_sub_mul_sspPolicyValue [Fintype S] [DecidableEq S]
    (P : S → A → S → ℝ) (g : S → A → S → ℝ) (avail : S → Finset A) (t : S) (π : S → A → ℝ)
    (s : S) (a : A) :
    ∑ w : {s' : S // s' ≠ t}, P s a w.1 * sspPolicyValue P g avail t π w.1 =
      ∑ s' : S, P s a s' * sspPolicyValue P g avail t π s' := by
  have hsplit := sum_eq_add_sum_subtype_ne t (fun s' ↦ P s a s' * sspPolicyValue P g avail t π s')
  simp only [sspPolicyValue_target, mul_zero, zero_add] at hsplit
  exact hsplit.symm

private lemma abs_pow_entry_le_pow_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (k : ℕ) (u v : ι) :
    |(Q ^ k) u v| ≤ ((Matrix.of fun x y ↦ |Q x y|) ^ k) u v := by
  induction k generalizing u v with
  | zero =>
    change |(1 : Matrix ι ι ℝ) u v| ≤ (1 : Matrix ι ι ℝ) u v
    by_cases h : u = v <;> simp [Matrix.one_apply, h]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
    rw [abs_mul, Matrix.of_apply]
    exact mul_le_mul (ih u w) le_rfl (abs_nonneg _)
      (pow_entry_nonneg (fun x y ↦ by simp) k u w)

private lemma continuousAt_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {x₀ : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} {x₀ : E} {n : WithTop ℕ∞}
    (hf : ∀ i ∈ s, ContDiffAt ℝ n (f i) x₀) :
    ContDiffAt ℝ n (fun x ↦ ∏ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiffAt_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} {x₀ : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x₀) :
    DifferentiableAt ℝ (fun x ↦ ∏ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eventuallyEq_sspResolvent_inv_one_sub {X : Type*} [TopologicalSpace X]
    [Fintype S] [DecidableEq S] {P : S → A → S → ℝ} {avail : S → Finset A} {t : S}
    {φ : X → S → A → ℝ} {θ₀ : X}
    (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsProperSSPPolicy P avail t (φ θ₀))
    (hφ : ∀ s ≠ t, ∀ a ∈ avail s, ContinuousAt (fun θ ↦ φ θ s a) θ₀) :
    ∀ᶠ θ in 𝓝 θ₀,
      (1 - sspNonTerminalMatrix P avail t (φ θ)) * sspResolvent P avail t (φ θ) = 1 ∧
        sspResolvent P avail t (φ θ) = (1 - sspNonTerminalMatrix P avail t (φ θ))⁻¹ := by
  set ι := {s : S // s ≠ t}
  by_cases hne : IsEmpty ι
  · exact Eventually.of_forall fun θ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · rw [not_isEmpty_iff] at hne
    set Q : X → Matrix ι ι ℝ := fun θ ↦ sspNonTerminalMatrix P avail t (φ θ)
    set Aabs : X → Matrix ι ι ℝ := fun θ ↦ Matrix.of fun u v ↦ |Q θ u v|
    set p := Fintype.card ι
    have hp : 0 < p := Fintype.card_pos
    set ρ₀ := sspImproperProb P avail t (φ θ₀)
    let ρ' := (1 + ρ₀) / 2
    have hρ₀_lt : ρ₀ < 1 := hπ.sspImproperProb_lt_one
    have hρ₀_nonneg : 0 ≤ ρ₀ := by
      obtain ⟨u₀⟩ := hne
      exact (Finset.sum_nonneg fun v _ ↦
        pow_sspNonTerminalMatrix_nonneg hP hπ.isSSPPolicy p u₀ v).trans
        (sum_pow_card_le_sspImproperProb P avail t (φ θ₀) u₀)
    have hρ₀_lt_ρ' : ρ₀ < ρ' := by dsimp only [ρ']; linarith
    have hρ'_lt : ρ' < 1 := by dsimp only [ρ']; linarith
    have hρ'_nonneg : 0 ≤ ρ' := by dsimp only [ρ']; linarith
    have hA_cont : ∀ u v : ι, ContinuousAt (fun θ ↦ Aabs θ u v) θ₀ := fun u v ↦
      (continuousAt_sum (avail u.1) fun a ha ↦
        (hφ u.1 u.2 a ha).mul continuousAt_const).abs
    have hpow_cont : ∀ k : ℕ, ∀ u v : ι, ContinuousAt (fun θ ↦ (Aabs θ ^ k) u v) θ₀ := fun k ↦ by
      induction k with
      | zero => intro u v; simp [Matrix.one_apply, continuousAt_const]
      | succ k ih =>
        intro u v
        simp_rw [pow_succ, Matrix.mul_apply]
        exact continuousAt_sum Finset.univ fun w _ ↦ (ih u w).mul (hA_cont w v)
    have hrow_cont : ∀ k : ℕ, ∀ u : ι, ContinuousAt (fun θ ↦ ∑ v, (Aabs θ ^ k) u v) θ₀ :=
      fun k u ↦ continuousAt_sum Finset.univ fun v _ ↦ hpow_cont k u v
    have hA₀ : Aabs θ₀ = Q θ₀ := by
      ext x y
      simp only [Aabs, Q, Matrix.of_apply]
      exact abs_of_nonneg (sspNonTerminalMatrix_nonneg hP hπ.isSSPPolicy x y)
    have hAp_ev : ∀ᶠ θ in 𝓝 θ₀, ∀ u : ι, ∑ v, (Aabs θ ^ p) u v ≤ ρ' := by
      rw [eventually_all]
      intro u
      have hval₀ : ∑ v, (Aabs θ₀ ^ p) u v ≤ ρ₀ := by
        rw [hA₀]; exact sum_pow_card_le_sspImproperProb P avail t (φ θ₀) u
      exact (hrow_cont p u).eventually (ge_mem_nhds (hval₀.trans_lt hρ₀_lt_ρ'))
    have hAr_ev : ∀ᶠ θ in 𝓝 θ₀, ∀ r : Fin p, ∀ u : ι, ∑ v, (Aabs θ ^ r.1) u v ≤ 2 := by
      rw [eventually_all]; intro r; rw [eventually_all]; intro u
      have hval₀ : ∑ v, (Aabs θ₀ ^ r.1) u v ≤ 1 := by
        rw [hA₀]; exact sum_pow_sspNonTerminalMatrix_le_one hP hπ.isSSPPolicy r.1 u
      exact (hrow_cont r.1 u).eventually (ge_mem_nhds (hval₀.trans_lt one_lt_two))
    filter_upwards [hAp_ev, hAr_ev] with θ hp_bound hr_bound
    have hA_nonneg : ∀ x y, 0 ≤ Aabs θ x y := fun x y ↦ by simp [Aabs]
    have hq : ∀ q : ℕ, ∀ w : ι, ∑ v, (Aabs θ ^ (q * p)) w v ≤ ρ' ^ q := fun q ↦ by
      induction q with
      | zero => intro w; simp [Matrix.one_apply]
      | succ q ih =>
        intro w
        rw [Nat.succ_mul, pow_succ]
        calc ∑ v, (Aabs θ ^ (q * p + p)) w v
            ≤ (∑ z, (Aabs θ ^ (q * p)) w z) * ρ' :=
              sum_pow_add_le_mul hA_nonneg (q * p) p hp_bound w
          _ ≤ ρ' ^ q * ρ' := mul_le_mul_of_nonneg_right (ih w) hρ'_nonneg
    have hsum_Q : ∀ u v : ι, Summable (fun k : ℕ ↦ (Q θ ^ k) u v) := fun u v ↦ by
      refine Summable.of_norm_bounded
        ((summable_pow_div hp hρ'_nonneg hρ'_lt).mul_left 2) fun k ↦ ?_
      rw [Real.norm_eq_abs]
      have hk : k = (k / p) * p + k % p := by rw [mul_comm, Nat.div_add_mod]
      calc |(Q θ ^ k) u v|
          ≤ (Aabs θ ^ k) u v := abs_pow_entry_le_pow_abs (Q θ) k u v
        _ ≤ ∑ w, (Aabs θ ^ k) u w :=
            Finset.single_le_sum
              (fun w _ ↦ pow_entry_nonneg hA_nonneg k u w) (Finset.mem_univ v)
        _ = ∑ w, (Aabs θ ^ ((k / p) * p + k % p)) u w := by rw [← hk]
        _ ≤ (∑ z, (Aabs θ ^ ((k / p) * p)) u z) * 2 :=
            sum_pow_add_le_mul hA_nonneg ((k / p) * p) (k % p)
              (hr_bound ⟨k % p, Nat.mod_lt k hp⟩) u
        _ ≤ ρ' ^ (k / p) * 2 := mul_le_mul_of_nonneg_right (hq (k / p) u) (by norm_num)
        _ = 2 * ρ' ^ (k / p) := mul_comm _ _
    have hmul : (1 - Q θ) * sspResolvent P avail t (φ θ) = 1 := by
      ext u v
      rw [Matrix.mul_apply]
      simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sspResolvent_apply]
      rw [(sum_tsum_pow_eq_tsum_pow_succ (Q θ) hsum_Q u v).1]
      dsimp only [Q]
      rw [sub_sub_cancel, Matrix.one_apply]
    exact ⟨hmul, (Matrix.inv_eq_right_inv hmul).symm⟩

private lemma contDiffAt_matrix_det {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ} {θ₀ : E} {n : WithTop ℕ∞}
    (hM : ∀ u v, ContDiffAt ℝ n (fun θ ↦ M θ u v) θ₀) :
    ContDiffAt ℝ n (fun θ ↦ (M θ).det) θ₀ := by
  simp_rw [Matrix.det_apply]
  refine ContDiffAt.sum fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact contDiffAt_const.mul (contDiffAt_prod Finset.univ fun i _ ↦ hM (σ i) i)

private lemma differentiableAt_matrix_det {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ} {θ₀ : E}
    (hM : ∀ u v, DifferentiableAt ℝ (fun θ ↦ M θ u v) θ₀) :
    DifferentiableAt ℝ (fun θ ↦ (M θ).det) θ₀ := by
  simp_rw [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact (differentiableAt_const _).mul (differentiableAt_prod Finset.univ fun i _ ↦ hM (σ i) i)

/-- Higher-order smoothness (`ContDiffAt ℝ n`) of `θ ↦ sspPolicyValue P g avail t (φ θ) s` at
any proper SSP policy `φ θ₀` when `θ ↦ φ θ s' a` is `C^n` at `θ₀` for all `s' ≠ t`, `a ∈ avail s'`.
-/
theorem contDiffAt_sspPolicyValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S A : Type*} [Fintype S] [DecidableEq S]
    (P : S → A → S → ℝ) (g : S → A → S → ℝ) (avail : S → Finset A) (t : S)
    {φ : E → S → A → ℝ} {θ₀ : E} {n : WithTop ℕ∞}
    (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsProperSSPPolicy P avail t (φ θ₀))
    (hφ : ∀ s ≠ t, ∀ a ∈ avail s, ContDiffAt ℝ n (fun θ ↦ φ θ s a) θ₀)
    (s : S) :
    ContDiffAt ℝ n (fun θ ↦ sspPolicyValue P g avail t (φ θ) s) θ₀ := by
  by_cases hs : s = t
  · subst hs; simp [contDiffAt_const]
  · have hcont : ∀ s' ≠ t, ∀ a ∈ avail s', ContinuousAt (fun θ ↦ φ θ s' a) θ₀ :=
      fun s' hs' a ha ↦ (hφ s' hs' a ha).continuousAt
    have hev := eventuallyEq_sspResolvent_inv_one_sub hP hπ hcont
    have hval_ev : (fun θ ↦ sspPolicyValue P g avail t (φ θ) s) =ᶠ[𝓝 θ₀]
        fun θ ↦ ((1 - sspNonTerminalMatrix P avail t (φ θ))⁻¹ *ᵥ
          sspPolicyStageCost P g avail (t := t) (φ θ)) ⟨s, hs⟩ := by
      filter_upwards [hev] with θ hθ
      rw [sspPolicyValue_of_ne P g avail t (φ θ) hs, hθ.2]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hval_ev
    set M : E → Matrix {z : S // z ≠ t} {z : S // z ≠ t} ℝ :=
      fun θ ↦ 1 - sspNonTerminalMatrix P avail t (φ θ)
    have hM : ∀ u v, ContDiffAt ℝ n (fun θ ↦ M θ u v) θ₀ := fun u v ↦
      contDiffAt_const.sub (ContDiffAt.sum fun a ha ↦ (hφ u.1 u.2 a ha).mul contDiffAt_const)
    have hdet_ne : (M θ₀).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det (M θ₀)).mp
        (isUnit_one_sub_sspNonTerminalMatrix hP hπ)).ne_zero
    have hadj : ∀ u v, ContDiffAt ℝ n (fun θ ↦ (M θ).adjugate u v) θ₀ := fun u v ↦ by
      simp_rw [Matrix.adjugate_apply]
      refine contDiffAt_matrix_det fun i j ↦ ?_
      by_cases hi : i = v
      · subst hi; simp [Matrix.updateRow_self, contDiffAt_const]
      · simp [Matrix.updateRow_ne hi, hM i j]
    have hinv : ∀ u v, ContDiffAt ℝ n (fun θ ↦ (M θ)⁻¹ u v) θ₀ := fun u v ↦ by
      simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
      exact ((contDiffAt_matrix_det hM).inv hdet_ne).mul (hadj u v)
    have hc : ∀ v, ContDiffAt ℝ n (fun θ ↦ sspPolicyStageCost P g avail (t := t) (φ θ) v) θ₀ :=
      fun v ↦ ContDiffAt.sum fun a ha ↦ (hφ v.1 v.2 a ha).mul contDiffAt_const
    simp_rw [Matrix.mulVec, dotProduct]
    exact ContDiffAt.sum fun v _ ↦ (hinv ⟨s, hs⟩ v).mul (hc v)

/-- Higher-order smoothness (`ContDiffOn ℝ n`) of `θ ↦ sspPolicyValue P g avail t (φ θ) s` on an
open set `U` where every `φ θ` is a proper SSP policy and `θ ↦ φ θ s' a` is `C^n` on `U` for all
`s' ≠ t`, `a ∈ avail s'`. -/
theorem contDiffOn_sspPolicyValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S A : Type*} [Fintype S] [DecidableEq S]
    (P : S → A → S → ℝ) (g : S → A → S → ℝ) (avail : S → Finset A) (t : S)
    {φ : E → S → A → ℝ} {U : Set E} {n : WithTop ℕ∞}
    (hU : IsOpen U)
    (hP : IsSSPTransitionKernel P avail t)
    (hπ : ∀ θ ∈ U, IsProperSSPPolicy P avail t (φ θ))
    (hφ : ∀ s ≠ t, ∀ a ∈ avail s, ContDiffOn ℝ n (fun θ ↦ φ θ s a) U)
    (s : S) :
    ContDiffOn ℝ n (fun θ ↦ sspPolicyValue P g avail t (φ θ) s) U :=
  hU.contDiffOn_iff.mpr fun θ hθ ↦
    contDiffAt_sspPolicyValue P g avail t hP (hπ θ hθ)
      (fun s' hs' a ha ↦ (hφ s' hs' a ha).contDiffAt (hU.mem_nhds hθ)) s

/-- Expected total number of visits `η(s₀, s)` to state `s` starting from `s₀` before hitting `t`
under policy `π`. -/
@[expose] noncomputable def sspVisitationCount [Fintype S] [DecidableEq S] (P : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) (s₀ s : S) : ℝ :=
  if h₀ : s₀ = t then (if s = t then 1 else 0)
  else if hs : s = t then 0
  else sspResolvent P avail t π ⟨s₀, h₀⟩ ⟨s, hs⟩

/-- Definitional unfolding of `ProbabilityTheory.sspVisitationCount`. -/
lemma sspVisitationCount_def [Fintype S] [DecidableEq S] (P : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) :
    sspVisitationCount P avail t π = fun s₀ s ↦
      if h₀ : s₀ = t then (if s = t then 1 else 0)
      else if hs : s = t then 0
      else sspResolvent P avail t π ⟨s₀, h₀⟩ ⟨s, hs⟩ :=
  rfl

/-- Evaluation of `sspVisitationCount` when the starting state is `t`. -/
@[simp]
lemma sspVisitationCount_target_left [Fintype S] [DecidableEq S] (P : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) (s : S) :
    sspVisitationCount P avail t π t s = if s = t then 1 else 0 := by
  simp [sspVisitationCount_def]

/-- Evaluation of `sspVisitationCount` when the visited state is `t` (`s₀ ≠ t`). -/
@[simp]
lemma sspVisitationCount_target_right [Fintype S] [DecidableEq S] (P : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) {s₀ : S} (hs₀ : s₀ ≠ t) :
    sspVisitationCount P avail t π s₀ t = 0 := by
  simp [sspVisitationCount_def, hs₀]

/-- Evaluation of `sspVisitationCount` at non-terminal states `s₀ ≠ t` and `s ≠ t`. -/
lemma sspVisitationCount_of_ne [Fintype S] [DecidableEq S] (P : S → A → S → ℝ)
    (avail : S → Finset A) (t : S) (π : S → A → ℝ) {s₀ s : S} (hs₀ : s₀ ≠ t) (hs : s ≠ t) :
    sspVisitationCount P avail t π s₀ s = sspResolvent P avail t π ⟨s₀, hs₀⟩ ⟨s, hs⟩ := by
  dsimp only [sspVisitationCount]
  rw [dite_eq_right hs₀, dite_eq_right hs]

/-- Every entry of `sspVisitationCount P avail t π` is nonnegative. -/
lemma sspVisitationCount_nonneg [Fintype S] [DecidableEq S] {P : S → A → S → ℝ}
    {avail : S → Finset A} {t : S} {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsSSPPolicy avail t π) (s₀ s : S) :
    0 ≤ sspVisitationCount P avail t π s₀ s := by
  by_cases h₀ : s₀ = t
  · rw [h₀, sspVisitationCount_target_left]; split_ifs <;> positivity
  · by_cases hs : s = t
    · rw [hs, sspVisitationCount_target_right P avail t π h₀]
    · rw [sspVisitationCount_of_ne P avail t π h₀ hs]
      exact sspResolvent_nonneg hP hπ ⟨s₀, h₀⟩ ⟨s, hs⟩

/-- From any non-terminal initial state `s₀ ≠ t`, the total expected non-terminal visitation count
is at least `1`. -/
lemma one_le_sum_sspVisitationCount [Fintype S] [DecidableEq S] {P : S → A → S → ℝ}
    {avail : S → Finset A} {t : S} {π : S → A → ℝ} (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsProperSSPPolicy P avail t π) {s₀ : S} (hs₀ : s₀ ≠ t) :
    1 ≤ ∑ s : S, if s = t then 0 else sspVisitationCount P avail t π s₀ s := by
  have hterm_nonneg : ∀ s : S, 0 ≤ if s = t then 0 else sspVisitationCount P avail t π s₀ s :=
    fun s ↦ by split_ifs <;> [exact le_rfl; exact sspVisitationCount_nonneg hP hπ.isSSPPolicy s₀ s]
  calc (1 : ℝ) ≤ sspResolvent P avail t π ⟨s₀, hs₀⟩ ⟨s₀, hs₀⟩ :=
        one_le_sspResolvent_diag hP hπ ⟨s₀, hs₀⟩
    _ = if s₀ = t then 0 else sspVisitationCount P avail t π s₀ s₀ := by
        rw [ite_eq_right hs₀, sspVisitationCount_of_ne P avail t π hs₀ hs₀]
    _ ≤ ∑ s : S, if s = t then 0 else sspVisitationCount P avail t π s₀ s :=
        Finset.single_le_sum (fun s _ ↦ hterm_nonneg s) (Finset.mem_univ s₀)

/-- For non-terminal states `s₀ ≠ t` and `s ≠ t`, `sspVisitationCount` equals the series
`∑' k : ℕ, (sspTransitionMatrix P avail t π ^ k) s₀ s`. -/
theorem sspVisitationCount_eq_tsum_pow [Fintype S] [DecidableEq S]
    (P : S → A → S → ℝ) (avail : S → Finset A) (t : S) (π : S → A → ℝ)
    {s₀ s : S} (hs₀ : s₀ ≠ t) (hs : s ≠ t) :
    sspVisitationCount P avail t π s₀ s =
      ∑' k : ℕ, (sspTransitionMatrix P avail t π ^ k) s₀ s := by
  rw [sspVisitationCount_of_ne P avail t π hs₀ hs, sspResolvent_apply]
  exact tsum_congr fun k ↦ (pow_sspTransitionMatrix_sub P avail t π k ⟨s₀, hs₀⟩ ⟨s, hs⟩).symm

/-- **Exact Unnormalized Episodic Policy Gradient Theorem**: at any proper SSP policy `φ θ₀` where
`θ ↦ φ θ s a` has Fréchet derivative `dφ s a` at `θ₀` for all `s ≠ t` and `a ∈ avail s`, the
Fréchet derivative of `θ ↦ sspPolicyValue P g avail t (φ θ) s₀` is
`∑ s : S, if s = t then 0 else sspVisitationCount P avail t (φ θ₀) s₀ s •
  ∑ a ∈ avail s, sspPolicyQValue P g avail t (φ θ₀) s a • dφ s a`. -/
theorem hasFDerivAt_sspPolicyValue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S A : Type*} [Fintype S] [DecidableEq S]
    (P : S → A → S → ℝ) (g : S → A → S → ℝ) (avail : S → Finset A) (t : S)
    {φ : E → S → A → ℝ} {θ₀ : E} {dφ : S → A → (E →L[ℝ] ℝ)}
    (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsProperSSPPolicy P avail t (φ θ₀))
    (hφ : ∀ s ≠ t, ∀ a ∈ avail s, HasFDerivAt (fun θ ↦ φ θ s a) (dφ s a) θ₀)
    (s₀ : S) :
    HasFDerivAt (fun θ ↦ sspPolicyValue P g avail t (φ θ) s₀)
      (∑ s : S, if s = t then 0 else sspVisitationCount P avail t (φ θ₀) s₀ s •
        ∑ a ∈ avail s, sspPolicyQValue P g avail t (φ θ₀) s a • dφ s a) θ₀ := by
  by_cases hs₀ : s₀ = t
  · rw [hs₀]
    simp_rw [sspPolicyValue_target]
    have hsum0 : (∑ s : S, if s = t then 0 else sspVisitationCount P avail t (φ θ₀) t s •
        ∑ a ∈ avail s, sspPolicyQValue P g avail t (φ θ₀) s a • dφ s a) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ by
        by_cases hs : s = t
        · simp [hs]
        · simp [hs, sspVisitationCount_target_left]
    rw [hsum0]
    exact hasFDerivAt_const 0 θ₀
  · set ι := {s : S // s ≠ t}
    have hcont : ∀ s' ≠ t, ∀ a ∈ avail s', ContinuousAt (fun θ ↦ φ θ s' a) θ₀ :=
      fun s' hs' a ha ↦ (hφ s' hs' a ha).continuousAt
    have hev := eventuallyEq_sspResolvent_inv_one_sub hP hπ hcont
    set M : E → Matrix ι ι ℝ := fun θ ↦ 1 - sspNonTerminalMatrix P avail t (φ θ)
    have hM_diff : ∀ u v : ι, DifferentiableAt ℝ (fun θ ↦ M θ u v) θ₀ := fun u v ↦
      (differentiableAt_const _).sub (DifferentiableAt.fun_sum fun a ha ↦
        (hφ u.1 u.2 a ha).differentiableAt.mul (differentiableAt_const _))
    have hdet_ne : (M θ₀).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det (M θ₀)).mp
        (isUnit_one_sub_sspNonTerminalMatrix hP hπ)).ne_zero
    have hadj_diff : ∀ u v : ι, DifferentiableAt ℝ (fun θ ↦ (M θ).adjugate u v) θ₀ := fun u v ↦ by
      simp_rw [Matrix.adjugate_apply]
      refine differentiableAt_matrix_det fun i j ↦ ?_
      by_cases hi : i = v
      · subst hi; simp [Matrix.updateRow_self]
      · simp [Matrix.updateRow_ne hi, hM_diff i j]
    have hinv_diff : ∀ u v : ι, DifferentiableAt ℝ (fun θ ↦ (M θ)⁻¹ u v) θ₀ := fun u v ↦ by
      simp_rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
      exact ((differentiableAt_matrix_det hM_diff).inv hdet_ne).mul (hadj_diff u v)
    have hc_diff : ∀ v : ι,
        DifferentiableAt ℝ (fun θ ↦ sspPolicyStageCost P g avail (t := t) (φ θ) v) θ₀ :=
      fun v ↦ DifferentiableAt.fun_sum fun a ha ↦
        (hφ v.1 v.2 a ha).differentiableAt.mul (differentiableAt_const _)
    let V : E → ι → ℝ := fun θ u ↦ sspPolicyValue P g avail t (φ θ) u.1
    have hV_diff : ∀ u : ι, DifferentiableAt ℝ (fun θ ↦ V θ u) θ₀ := fun u ↦ by
      have hval_ev : (fun θ ↦ V θ u) =ᶠ[𝓝 θ₀]
          fun θ ↦ ((M θ)⁻¹ *ᵥ sspPolicyStageCost P g avail (t := t) (φ θ)) u := by
        filter_upwards [hev] with θ hθ
        dsimp only [V]
        rw [sspPolicyValue_of_ne P g avail t (φ θ) u.2, hθ.2]
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hval_ev
      simp_rw [Matrix.mulVec, dotProduct]
      exact DifferentiableAt.fun_sum fun v _ ↦ (hinv_diff u v).mul (hc_diff v)
    let dV : ι → (E →L[ℝ] ℝ) := fun u ↦ fderiv ℝ (fun θ ↦ V θ u) θ₀
    have hdV : ∀ u : ι, HasFDerivAt (fun θ ↦ V θ u) (dV u) θ₀ := fun u ↦
      (hV_diff u).hasFDerivAt
    let Q : E → ι → ι → ℝ := fun θ u v ↦ sspNonTerminalMatrix P avail t (φ θ) u v
    let dQ : ι → ι → (E →L[ℝ] ℝ) := fun u v ↦ ∑ a ∈ avail u.1, P u.1 a v.1 • dφ u.1 a
    have hdQ : ∀ u v : ι, HasFDerivAt (fun θ ↦ Q θ u v) (dQ u v) θ₀ := fun u v ↦
      HasFDerivAt.fun_sum fun a ha ↦ (hφ u.1 u.2 a ha).mul_const (P u.1 a v.1)
    let dc : ι → (E →L[ℝ] ℝ) := fun u ↦
      ∑ a ∈ avail u.1, sspExpectedStageCost P g u.1 a • dφ u.1 a
    have hdc : ∀ u : ι,
        HasFDerivAt (fun θ ↦ sspPolicyStageCost P g avail (t := t) (φ θ) u) (dc u) θ₀ :=
      fun u ↦ HasFDerivAt.fun_sum fun a ha ↦
        (hφ u.1 u.2 a ha).mul_const (sspExpectedStageCost P g u.1 a)
    have hbell_ev : ∀ u : ι,
        (fun θ ↦ sspPolicyStageCost P g avail (t := t) (φ θ) u) =ᶠ[𝓝 θ₀]
          fun θ ↦ V θ u - ∑ v : ι, Q θ u v * V θ v := fun u ↦ by
      filter_upwards [hev] with θ hθ
      have hmulVec : ((1 - sspNonTerminalMatrix P avail t (φ θ)) *ᵥ
          (sspResolvent P avail t (φ θ) *ᵥ
            sspPolicyStageCost P g avail (t := t) (φ θ))) u =
          sspPolicyStageCost P g avail (t := t) (φ θ) u := by
        rw [Matrix.mulVec_mulVec, hθ.1, Matrix.one_mulVec]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hmulVec
      have hR : sspResolvent P avail t (φ θ) *ᵥ sspPolicyStageCost P g avail (t := t) (φ θ) =
          V θ := funext fun w ↦ (sspPolicyValue_of_ne P g avail t (φ θ) w.2).symm
      dsimp only [Q]
      rw [hR, Matrix.mulVec, dotProduct] at hmulVec
      exact hmulVec.symm
    have hd_eq : ∀ u : ι, dV u - ∑ v : ι, (Q θ₀ u v • dV v + V θ₀ v • dQ u v) = dc u :=
      fun u ↦ by
        have h1 : HasFDerivAt (fun θ ↦ V θ u - ∑ v : ι, Q θ u v * V θ v)
            (dV u - ∑ v : ι, (Q θ₀ u v • dV v + V θ₀ v • dQ u v)) θ₀ :=
          (hdV u).sub (HasFDerivAt.fun_sum fun v _ ↦ (hdQ u v).mul (hdV v))
        exact (h1.congr_of_eventuallyEq (hbell_ev u)).unique (hdc u)
    let ψ : ι → (E →L[ℝ] ℝ) := fun u ↦
      ∑ a ∈ avail u.1, sspPolicyQValue P g avail t (φ θ₀) u.1 a • dφ u.1 a
    have hpsi : ∀ u : ι, dV u - ∑ v : ι, Q θ₀ u v • dV v = ψ u := fun u ↦ by
      have hdu := hd_eq u
      have hrearr : dV u - ∑ v : ι, (Q θ₀ u v • dV v + V θ₀ v • dQ u v) =
          (dV u - ∑ v : ι, Q θ₀ u v • dV v) - ∑ v : ι, V θ₀ v • dQ u v := by
        rw [Finset.sum_add_distrib]; abel
      rw [hrearr, sub_eq_iff_eq_add] at hdu
      rw [hdu]
      simp_rw [dc, dQ, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [mul_comm (V θ₀ _)]
      rw [← Finset.sum_smul, ← add_smul, sspPolicyQValue_of_ne P g avail t (φ θ₀) u.2 a,
        ← sum_sub_mul_sspPolicyValue P g avail t (φ θ₀) u.1 a]
    set Q₀ : Matrix ι ι ℝ := sspNonTerminalMatrix P avail t (φ θ₀)
    set R₀ : Matrix ι ι ℝ := sspResolvent P avail t (φ θ₀)
    have hdV_sol : dV ⟨s₀, hs₀⟩ = ∑ u : ι, R₀ ⟨s₀, hs₀⟩ u • ψ u := by
      have hleft : R₀ * (1 - Q₀) = 1 := sspResolvent_mul_one_sub hP hπ
      calc dV ⟨s₀, hs₀⟩
          = ∑ w : ι, (1 : Matrix ι ι ℝ) ⟨s₀, hs₀⟩ w • dV w := by simp [Matrix.one_apply]
        _ = ∑ w : ι, (∑ u : ι, R₀ ⟨s₀, hs₀⟩ u * (1 - Q₀) u w) • dV w :=
            Finset.sum_congr rfl fun w _ ↦ by
              have hentry := congr_fun (congr_fun hleft ⟨s₀, hs₀⟩) w
              rw [Matrix.mul_apply] at hentry
              rw [hentry]
        _ = ∑ u : ι, R₀ ⟨s₀, hs₀⟩ u • (dV u - ∑ w : ι, Q₀ u w • dV w) := by
            simp_rw [Finset.sum_smul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [smul_sub, Finset.smul_sum]
            rw [Finset.sum_congr rfl fun w _ ↦ by
              rw [Matrix.sub_apply, Matrix.one_apply, mul_sub, sub_smul, mul_smul, mul_smul]]
            rw [Finset.sum_sub_distrib]
            congr 1
            rw [Finset.sum_eq_single u
              (fun w _ hw ↦ by simp [Ne.symm hw])
              (fun h ↦ False.elim (h (Finset.mem_univ _)))]
            simp
        _ = ∑ u : ι, R₀ ⟨s₀, hs₀⟩ u • ψ u :=
            Finset.sum_congr rfl fun u _ ↦ by rw [hpsi u]
    have hrhs : (∑ s : S, if s = t then 0 else sspVisitationCount P avail t (φ θ₀) s₀ s •
          ∑ a ∈ avail s, sspPolicyQValue P g avail t (φ θ₀) s a • dφ s a) =
        dV ⟨s₀, hs₀⟩ := by
      rw [hdV_sol, sum_eq_add_sum_subtype_ne t]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ite_eq_right u.2, sspVisitationCount_of_ne P avail t (φ θ₀) hs₀ u.2]
    rw [hrhs]
    exact hdV ⟨s₀, hs₀⟩

/-- **Exact Normalized Episodic Policy Gradient Corollary**: for any non-terminal initial state
`s₀ ≠ t`, the total expected visitation count `Z = ∑ s' ≠ t, η(s₀, s')` is at least `1` (`Z ≠ 0`),
and the unnormalized derivative equals `Z` times the normalized state-occupancy-weighted policy
gradient with weights `μ(s) = η(s₀, s) / Z`. -/
theorem smul_hasFDerivAt_sspPolicyValue_normalized {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S A : Type*} [Fintype S] [DecidableEq S]
    (P : S → A → S → ℝ) (g : S → A → S → ℝ) (avail : S → Finset A) (t : S)
    {φ : E → S → A → ℝ} {θ₀ : E} {dφ : S → A → (E →L[ℝ] ℝ)}
    (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsProperSSPPolicy P avail t (φ θ₀))
    (hφ : ∀ s ≠ t, ∀ a ∈ avail s, HasFDerivAt (fun θ ↦ φ θ s a) (dφ s a) θ₀)
    {s₀ : S} (hs₀ : s₀ ≠ t) :
    let η := sspVisitationCount P avail t (φ θ₀) s₀
    let Z := ∑ s' : S, if s' = t then 0 else η s'
    HasFDerivAt (fun θ ↦ sspPolicyValue P g avail t (φ θ) s₀)
      (Z • ∑ s : S, if s = t then 0 else
        (η s / Z) • ∑ a ∈ avail s, sspPolicyQValue P g avail t (φ θ₀) s a • dφ s a) θ₀ := by
  intro η Z
  have hZ_ne : Z ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_sum_sspVisitationCount hP hπ hs₀))
  have hnorm : (Z • ∑ s : S, if s = t then 0 else
      (η s / Z) • ∑ a ∈ avail s, sspPolicyQValue P g avail t (φ θ₀) s a • dφ s a) =
      ∑ s : S, if s = t then 0 else
        η s • ∑ a ∈ avail s, sspPolicyQValue P g avail t (φ θ₀) s a • dφ s a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s = t
    · simp [hs]
    · simp only [hs, ↓reduceIte, smul_smul, mul_div_cancel₀ _ hZ_ne]
  rw [hnorm]
  exact hasFDerivAt_sspPolicyValue P g avail t hP hπ hφ s₀

/-- **Exact Unnormalized Episodic Policy Gradient (Inner-Product Form)**: on a real Hilbert space
`E`, when each policy entry `θ ↦ φ θ s a` has gradient `gφ s a` at `θ₀` for `s ≠ t` and
`a ∈ avail s`, the gradient of `θ ↦ sspPolicyValue P g avail t (φ θ) s₀` at `θ₀` is
`∑ s : S, if s = t then 0 else sspVisitationCount P avail t (φ θ₀) s₀ s •
  ∑ a ∈ avail s, sspPolicyQValue P g avail t (φ θ₀) s a • gφ s a`. -/
theorem hasGradientAt_sspPolicyValue {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S A : Type*} [Fintype S] [DecidableEq S]
    (P : S → A → S → ℝ) (g : S → A → S → ℝ) (avail : S → Finset A) (t : S)
    {φ : E → S → A → ℝ} {θ₀ : E} {gφ : S → A → E}
    (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsProperSSPPolicy P avail t (φ θ₀))
    (hφ : ∀ s ≠ t, ∀ a ∈ avail s, HasGradientAt (fun θ ↦ φ θ s a) (gφ s a) θ₀)
    (s₀ : S) :
    HasGradientAt (fun θ ↦ sspPolicyValue P g avail t (φ θ) s₀)
      (∑ s : S, if s = t then 0 else sspVisitationCount P avail t (φ θ₀) s₀ s •
        ∑ a ∈ avail s, sspPolicyQValue P g avail t (φ θ₀) s a • gφ s a) θ₀ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  have hdual : ∀ s : S,
      (toDual ℝ E) (if s = t then 0 else sspVisitationCount P avail t (φ θ₀) s₀ s •
        ∑ a ∈ avail s, sspPolicyQValue P g avail t (φ θ₀) s a • gφ s a) =
      if s = t then 0 else sspVisitationCount P avail t (φ θ₀) s₀ s •
        ∑ a ∈ avail s, sspPolicyQValue P g avail t (φ θ₀) s a • (toDual ℝ E) (gφ s a) := by
    intro s
    by_cases hs : s = t
    · simp [hs]
    · simp only [hs, ↓reduceIte, map_smulₛₗ, starRingEnd_apply, star_trivial, map_sum]
  simp_rw [hdual]
  exact hasFDerivAt_sspPolicyValue P g avail t hP hπ
    (fun s hs a ha ↦ (hφ s hs a ha).hasFDerivAt) s₀

/-- **Exact Normalized Episodic Policy Gradient (Inner-Product Form)**: for any non-terminal
initial state `s₀ ≠ t` on a real Hilbert space `E`, the unnormalized value gradient equals
`Z = ∑ s' ≠ t, η(s₀, s')` times the normalized state-occupancy-weighted policy gradient with
weights `μ(s) = η(s₀, s) / Z`. -/
theorem smul_hasGradientAt_sspPolicyValue_normalized {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S A : Type*} [Fintype S] [DecidableEq S]
    (P : S → A → S → ℝ) (g : S → A → S → ℝ) (avail : S → Finset A) (t : S)
    {φ : E → S → A → ℝ} {θ₀ : E} {gφ : S → A → E}
    (hP : IsSSPTransitionKernel P avail t)
    (hπ : IsProperSSPPolicy P avail t (φ θ₀))
    (hφ : ∀ s ≠ t, ∀ a ∈ avail s, HasGradientAt (fun θ ↦ φ θ s a) (gφ s a) θ₀)
    {s₀ : S} (hs₀ : s₀ ≠ t) :
    let η := sspVisitationCount P avail t (φ θ₀) s₀
    let Z := ∑ s' : S, if s' = t then 0 else η s'
    HasGradientAt (fun θ ↦ sspPolicyValue P g avail t (φ θ) s₀)
      (Z • ∑ s : S, if s = t then 0 else
        (η s / Z) • ∑ a ∈ avail s, sspPolicyQValue P g avail t (φ θ₀) s a • gφ s a) θ₀ := by
  intro η Z
  have hZ_ne : Z ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_sum_sspVisitationCount hP hπ hs₀))
  have hnorm : (Z • ∑ s : S, if s = t then 0 else
      (η s / Z) • ∑ a ∈ avail s, sspPolicyQValue P g avail t (φ θ₀) s a • gφ s a) =
      ∑ s : S, if s = t then 0 else
        η s • ∑ a ∈ avail s, sspPolicyQValue P g avail t (φ θ₀) s a • gφ s a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s = t
    · simp [hs]
    · simp only [hs, ↓reduceIte, smul_smul, mul_div_cancel₀ _ hZ_ne]
  rw [hnorm]
  exact hasGradientAt_sspPolicyValue P g avail t hP hπ hφ s₀

/-- **SSP Bellman Optimality Theorem**: if every feasible deterministic stationary policy is
proper, then there exists a feasible deterministic stationary policy `d*` whose value vector
`V* = sspPolicyValue P g avail t (detSSPPolicy avail t d*)` satisfies the exact Bellman optimality
equation at every non-terminal state `s ≠ t` and dominates `sspPolicyValue P g avail t π` pointwise
for every proper stationary randomized policy `π`. -/
theorem exists_sspOptPolicy [Fintype S] [DecidableEq S] [Finite A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (g : S → A → S → ℝ) (avail : S → Finset A) (t : S)
    (hP : IsSSPTransitionKernel P avail t)
    (hAllProper : ∀ d : S → A, (∀ s ≠ t, d s ∈ avail s) →
      IsProperSSPPolicy P avail t (detSSPPolicy avail t d)) :
    ∃ d : S → A, (∀ s ≠ t, d s ∈ avail s) ∧
      (∀ (s : S) (hs : s ≠ t),
        sspPolicyValue P g avail t (detSSPPolicy avail t d) s =
          (avail s).inf' (hP.avail_nonempty hs) (fun a ↦
            sspExpectedStageCost P g s a +
              ∑ s', P s a s' * sspPolicyValue P g avail t (detSSPPolicy avail t d) s')) ∧
      ∀ π : S → A → ℝ, IsProperSSPPolicy P avail t π →
        ∀ s, sspPolicyValue P g avail t (detSSPPolicy avail t d) s ≤
          sspPolicyValue P g avail t π s := by
  classical
  let _ := Fintype.ofFinite A
  let D := {f : {s : S // s ≠ t} → A // ∀ u, f u ∈ avail u.1}
  let extend : D → S → A := fun f s ↦
    if hs : s = t then Classical.arbitrary A else f.1 ⟨s, hs⟩
  have hextend_feas : ∀ f : D, ∀ s ≠ t, extend f s ∈ avail s := fun f s hs ↦ by
    simp [extend, hs, f.2 ⟨s, hs⟩]
  have hD_nonempty : Nonempty D :=
    ⟨⟨fun u ↦ (hP.avail_nonempty u.2).choose, fun u ↦ (hP.avail_nonempty u.2).choose_spec⟩⟩
  let Φ : D → ℝ := fun f ↦
    ∑ u : {s : S // s ≠ t}, sspPolicyValue P g avail t (detSSPPolicy avail t (extend f)) u.1
  obtain ⟨fStar, _, hfStar_min⟩ := Finset.univ.exists_min_image Φ Finset.univ_nonempty
  set dStar := extend fStar
  have hdStar_feas : ∀ s ≠ t, dStar s ∈ avail s := hextend_feas fStar
  have hdStar_proper : IsProperSSPPolicy P avail t (detSSPPolicy avail t dStar) :=
    hAllProper dStar hdStar_feas
  have hdet_eval : ∀ (d : S → A) (hd : ∀ s ≠ t, d s ∈ avail s)
      (hproper : IsProperSSPPolicy P avail t (detSSPPolicy avail t d)) {s : S} (hs : s ≠ t),
      sspPolicyValue P g avail t (detSSPPolicy avail t d) s =
        sspPolicyQValue P g avail t (detSSPPolicy avail t d) s (d s) := fun d hd hproper s hs ↦ by
    rw [sspPolicyValue_eq_sum_sspPolicyQValue g hP hproper hs,
      Finset.sum_eq_single (d s)
        (fun a _ had ↦ by rw [detSSPPolicy_apply, ite_eq_right (by tauto), zero_mul])
        (fun hnot ↦ False.elim (hnot (hd s hs))),
      detSSPPolicy_apply, ite_eq_left ⟨hs, hd s hs, rfl⟩, one_mul]
  have hbell_opt : ∀ (s : S) (hs : s ≠ t),
      sspPolicyValue P g avail t (detSSPPolicy avail t dStar) s =
        (avail s).inf' (hP.avail_nonempty hs) (fun a ↦
          sspExpectedStageCost P g s a +
            ∑ s', P s a s' * sspPolicyValue P g avail t (detSSPPolicy avail t dStar) s') := by
    intro s hs
    have hle_all : ∀ a ∈ avail s,
        sspPolicyValue P g avail t (detSSPPolicy avail t dStar) s ≤
          sspExpectedStageCost P g s a +
            ∑ s', P s a s' * sspPolicyValue P g avail t (detSSPPolicy avail t dStar) s' := by
      by_contra hnot
      push Not at hnot
      obtain ⟨a₀, ha₀_mem, ha₀_lt⟩ := hnot
      let VStar := sspPolicyValue P g avail t (detSSPPolicy avail t dStar)
      let QStar := sspPolicyQValue P g avail t (detSSPPolicy avail t dStar)
      have hmin_u : ∀ u : {z : S // z ≠ t},
          ∃ b ∈ avail u.1, QStar u.1 b ≤ QStar u.1 (dStar u.1) ∧
            ∀ a ∈ avail u.1, QStar u.1 b ≤ QStar u.1 a := fun u ↦ by
        obtain ⟨b, hb_mem, hb_min⟩ :=
          (avail u.1).exists_min_image (fun a ↦ QStar u.1 a) (hP.avail_nonempty u.2)
        exact ⟨b, hb_mem, hb_min (dStar u.1) (hdStar_feas u.1 u.2), hb_min⟩
      let f' : D := ⟨fun u ↦ (hmin_u u).choose, fun u ↦ (hmin_u u).choose_spec.1⟩
      set d' := extend f'
      have hd'_feas : ∀ z ≠ t, d' z ∈ avail z := hextend_feas f'
      have hd'_proper : IsProperSSPPolicy P avail t (detSSPPolicy avail t d') :=
        hAllProper d' hd'_feas
      have hsuper : ∀ z ≠ t,
          ∑ a ∈ avail z, detSSPPolicy avail t d' z a *
            (sspExpectedStageCost P g z a + ∑ s', P z a s' * VStar s') ≤ VStar z := fun z hz ↦ by
        dsimp only [VStar]
        rw [Finset.sum_eq_single (d' z)
          (fun a _ had ↦ by rw [detSSPPolicy_apply, ite_eq_right (by tauto), zero_mul])
          (fun hnot' ↦ False.elim (hnot' (hd'_feas z hz))),
          detSSPPolicy_apply, ite_eq_left ⟨hz, hd'_feas z hz, rfl⟩, one_mul,
          ← sspPolicyQValue_of_ne P g avail t (detSSPPolicy avail t dStar) hz (d' z),
          hdet_eval dStar hdStar_feas hdStar_proper hz]
        have hd'_eq : d' z = (hmin_u ⟨z, hz⟩).choose := by simp [d', extend, hz, f']
        rw [hd'_eq]
        exact (hmin_u ⟨z, hz⟩).choose_spec.2.1
      have hle_VStar : ∀ z : S,
          sspPolicyValue P g avail t (detSSPPolicy avail t d') z ≤ VStar z :=
        sspPolicyValue_le_of_superharmonic g hP hd'_proper (by simp [VStar]) hsuper
      have hstrict_s :
          sspPolicyValue P g avail t (detSSPPolicy avail t d') s < VStar s := by
        rw [hdet_eval d' hd'_feas hd'_proper hs,
          sspPolicyQValue_of_ne P g avail t (detSSPPolicy avail t d') hs (d' s)]
        have hstep1 : sspExpectedStageCost P g s (d' s) +
            ∑ s', P s (d' s) s' * sspPolicyValue P g avail t (detSSPPolicy avail t d') s' ≤
            QStar s (d' s) := by
          dsimp only [QStar, VStar]
          rw [sspPolicyQValue_of_ne P g avail t (detSSPPolicy avail t dStar) hs (d' s)]
          exact add_le_add_right (Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (hle_VStar s') (hP.nonneg hs (hd'_feas s hs) s')) _
        have hd'_eq : d' s = (hmin_u ⟨s, hs⟩).choose := by simp [d', extend, hs, f']
        have hstep2 : QStar s (d' s) ≤ QStar s a₀ := by
          rw [hd'_eq]; exact (hmin_u ⟨s, hs⟩).choose_spec.2.2 a₀ ha₀_mem
        have hstep3 : QStar s a₀ < VStar s := by
          dsimp only [QStar, VStar]
          rw [sspPolicyQValue_of_ne P g avail t (detSSPPolicy avail t dStar) hs a₀]
          exact ha₀_lt
        exact hstep1.trans_lt (hstep2.trans_lt hstep3)
      have hPhi_lt : Φ f' < Φ fStar :=
        Finset.sum_lt_sum (fun u _ ↦ hle_VStar u.1) ⟨⟨s, hs⟩, Finset.mem_univ _, hstrict_s⟩
      exact (hfStar_min f' (Finset.mem_univ f')).not_gt hPhi_lt
    refine le_antisymm ?_ (Finset.inf'_le _ (hdStar_feas s hs) |>.trans_eq ?_)
    · exact Finset.le_inf' (hP.avail_nonempty hs) _ hle_all
    · rw [← sspPolicyQValue_of_ne P g avail t (detSSPPolicy avail t dStar) hs (dStar s),
        hdet_eval dStar hdStar_feas hdStar_proper hs]
  refine ⟨dStar, hdStar_feas, hbell_opt, fun π hπ s ↦ ?_⟩
  refine sspPolicyValue_le_of_subharmonic g hP hπ (by simp) (fun s' hs' ↦ ?_) s
  have hle_a : ∀ a ∈ avail s',
      sspPolicyValue P g avail t (detSSPPolicy avail t dStar) s' ≤
        sspExpectedStageCost P g s' a +
          ∑ s'', P s' a s'' * sspPolicyValue P g avail t (detSSPPolicy avail t dStar) s'' :=
    fun a ha ↦ (hbell_opt s' hs').trans_le (Finset.inf'_le _ ha)
  calc sspPolicyValue P g avail t (detSSPPolicy avail t dStar) s'
      = ∑ a ∈ avail s', π s' a *
          sspPolicyValue P g avail t (detSSPPolicy avail t dStar) s' := by
        rw [← Finset.sum_mul, hπ.isSSPPolicy.sum_eq_one hs', one_mul]
    _ ≤ ∑ a ∈ avail s', π s' a * (sspExpectedStageCost P g s' a +
          ∑ s'', P s' a s'' * sspPolicyValue P g avail t (detSSPPolicy avail t dStar) s'') :=
        Finset.sum_le_sum fun a ha ↦
          mul_le_mul_of_nonneg_left (hle_a a ha) (hπ.isSSPPolicy.nonneg hs' ha)

end SmoothnessPolicyGradientAndOptimality

/-! ### 2. Concrete `Fin 3` Witnesses -/

section ConcreteWitnesses

/-- Concrete 3-state SSP transition kernel on `Fin 3` (`t = 2`, actions `Bool`):
from `0`, `false` moves with equal probability `1 / 2` to `1` and `2`, while `true` moves
deterministically to `2`; from `1`, `false` self-loops at `1`, while `true` moves with equal
probability `1 / 2` to `0` and `2`. -/
@[expose] noncomputable def sspWitnessKernel (s : Fin 3) (a : Bool) (s' : Fin 3) : ℝ :=
  match s, a with
  | 0, false => if s' = 1 then 1 / 2 else if s' = 2 then 1 / 2 else 0
  | 0, true => if s' = 2 then 1 else 0
  | 1, false => if s' = 1 then 1 else 0
  | 1, true => if s' = 0 then 1 / 2 else if s' = 2 then 1 / 2 else 0
  | 2, _ => if s' = 2 then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.sspWitnessKernel`. -/
lemma sspWitnessKernel_def :
    sspWitnessKernel = fun (s : Fin 3) (a : Bool) (s' : Fin 3) ↦
      match s, a with
      | 0, false => if s' = 1 then 1 / 2 else if s' = 2 then 1 / 2 else 0
      | 0, true => if s' = 2 then 1 else 0
      | 1, false => if s' = 1 then 1 else 0
      | 1, true => if s' = 0 then 1 / 2 else if s' = 2 then 1 / 2 else 0
      | 2, _ => if s' = 2 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.sspWitnessKernel`. -/
lemma sspWitnessKernel_apply (s : Fin 3) (a : Bool) (s' : Fin 3) :
    sspWitnessKernel s a s' =
      match s, a with
      | 0, false => if s' = 1 then 1 / 2 else if s' = 2 then 1 / 2 else 0
      | 0, true => if s' = 2 then 1 else 0
      | 1, false => if s' = 1 then 1 else 0
      | 1, true => if s' = 0 then 1 / 2 else if s' = 2 then 1 / 2 else 0
      | 2, _ => if s' = 2 then 1 else 0 :=
  rfl

/-- Available actions for `sspWitnessKernel`: all actions `{false, true}` at non-terminal states
`0, 1`, and `∅` at target state `2`. -/
@[expose] def sspWitnessAvail (s : Fin 3) : Finset Bool :=
  if s = 2 then ∅ else Finset.univ

/-- Definitional unfolding of `ProbabilityTheory.sspWitnessAvail`. -/
lemma sspWitnessAvail_def :
    sspWitnessAvail = fun s : Fin 3 ↦ if s = 2 then ∅ else Finset.univ :=
  rfl

/-- Evaluation of `ProbabilityTheory.sspWitnessAvail`. -/
@[simp, grind =]
lemma sspWitnessAvail_apply (s : Fin 3) :
    sspWitnessAvail s = if s = 2 then ∅ else Finset.univ :=
  rfl

/-- Stage cost function for `sspWitnessKernel`: `0` at target state `2`, `1` for action `false`,
and `2` for action `true` at non-terminal states. -/
@[expose] noncomputable def sspWitnessCost (s : Fin 3) (a : Bool) (_s' : Fin 3) : ℝ :=
  if s = 2 then 0 else if a then 2 else 1

/-- Definitional unfolding of `ProbabilityTheory.sspWitnessCost`. -/
lemma sspWitnessCost_def :
    sspWitnessCost = fun (s : Fin 3) (a : Bool) (_s' : Fin 3) ↦
      if s = 2 then 0 else if a then 2 else 1 :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.sspWitnessCost`. -/
@[simp, grind =]
lemma sspWitnessCost_apply (s : Fin 3) (a : Bool) (s' : Fin 3) :
    sspWitnessCost s a s' = if s = 2 then 0 else if a then 2 else 1 :=
  rfl

/-- Uniform randomized stationary policy on `sspWitnessAvail`: `1 / 2` on `{false, true}` at
states `0` and `1`, and `0` at target state `2`. -/
@[expose] noncomputable def sspWitnessPolicy (s : Fin 3) (_a : Bool) : ℝ :=
  if s = 2 then 0 else 1 / 2

/-- Definitional unfolding of `ProbabilityTheory.sspWitnessPolicy`. -/
lemma sspWitnessPolicy_def :
    sspWitnessPolicy = fun (s : Fin 3) (_a : Bool) ↦ if s = 2 then 0 else 1 / 2 :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.sspWitnessPolicy`. -/
@[simp, grind =]
lemma sspWitnessPolicy_apply (s : Fin 3) (a : Bool) :
    sspWitnessPolicy s a = if s = 2 then 0 else 1 / 2 :=
  rfl

/-- Feasible yet improper deterministic policy always choosing `false` (trapped at state `1`). -/
@[expose] noncomputable def sspImproperWitnessPolicy (s : Fin 3) (a : Bool) : ℝ :=
  if s = 2 then 0 else if a = false then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.sspImproperWitnessPolicy`. -/
lemma sspImproperWitnessPolicy_def :
    sspImproperWitnessPolicy = fun (s : Fin 3) (a : Bool) ↦
      if s = 2 then 0 else if a = false then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.sspImproperWitnessPolicy`. -/
@[simp, grind =]
lemma sspImproperWitnessPolicy_apply (s : Fin 3) (a : Bool) :
    sspImproperWitnessPolicy s a = if s = 2 then 0 else if a = false then 1 else 0 :=
  rfl

private lemma sum_subtype_ne_two (f : {s : Fin 3 // s ≠ 2} → ℝ) :
    (∑ u : {s : Fin 3 // s ≠ 2}, f u) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have h : ∀ u : {s : Fin 3 // s ≠ 2}, u = ⟨0, by decide⟩ ∨ u = ⟨1, by decide⟩ := by decide
  have huniv : (Finset.univ : Finset {s : Fin 3 // s ≠ 2}) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext u; simp [h u]
  rw [huniv, Finset.sum_pair (by decide)]

/-- `sspWitnessKernel` is a valid `IsSSPTransitionKernel` with target `2`. -/
theorem isSSPTransitionKernel_sspWitnessKernel :
    IsSSPTransitionKernel sspWitnessKernel sspWitnessAvail 2 := by
  intro s hs
  fin_cases s
  · refine ⟨⟨false, by simp [sspWitnessAvail]⟩, fun a _ ↦ ⟨fun s' ↦ ?_, ?_⟩⟩
    · cases a <;> fin_cases s' <;> norm_num [sspWitnessKernel]
    · cases a <;> norm_num [sspWitnessKernel, Fin.sum_univ_three]
  · refine ⟨⟨false, by simp [sspWitnessAvail]⟩, fun a _ ↦ ⟨fun s' ↦ ?_, ?_⟩⟩
    · cases a <;> fin_cases s' <;> norm_num [sspWitnessKernel]
    · cases a <;> norm_num [sspWitnessKernel, Fin.sum_univ_three]
  · exact False.elim (hs rfl)

/-- `sspWitnessPolicy` is a valid `IsSSPPolicy` on `sspWitnessAvail`. -/
theorem isSSPPolicy_sspWitnessPolicy :
    IsSSPPolicy sspWitnessAvail 2 sspWitnessPolicy := by
  intro s hs
  fin_cases s
  · refine ⟨fun a _ ↦ by norm_num [sspWitnessPolicy],
      fun a ha ↦ by simp [sspWitnessAvail] at ha,
      by norm_num [sspWitnessPolicy, sspWitnessAvail, Fintype.sum_bool]⟩
  · refine ⟨fun a _ ↦ by norm_num [sspWitnessPolicy],
      fun a ha ↦ by simp [sspWitnessAvail] at ha,
      by norm_num [sspWitnessPolicy, sspWitnessAvail, Fintype.sum_bool]⟩
  · exact False.elim (hs rfl)

/-- `sspWitnessPolicy` is a proper SSP policy (`sspImproperProb = 7 / 16 < 1`). -/
theorem isProperSSPPolicy_sspWitnessPolicy :
    IsProperSSPPolicy sspWitnessKernel sspWitnessAvail 2 sspWitnessPolicy := by
  refine ⟨isSSPPolicy_sspWitnessPolicy, ?_⟩
  rw [sspImproperProb_def]
  have hne : (Finset.univ : Finset {s : Fin 3 // s ≠ 2}).Nonempty :=
    ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
  rw [dite_eq_left hne, Finset.sup'_lt_iff]
  intro u _
  have hcard : Fintype.card {s : Fin 3 // s ≠ 2} = 2 := by decide
  have hav : ∀ s : Fin 3, s ≠ 2 → sspWitnessAvail s = Finset.univ := fun s hs ↦ ite_eq_right hs
  rw [hcard, pow_two]
  simp_rw [Matrix.mul_apply, sum_subtype_ne_two, sspNonTerminalMatrix_apply,
    hav _ u.2, hav _ (by decide : (0 : Fin 3) ≠ 2), hav _ (by decide : (1 : Fin 3) ≠ 2),
    Fintype.sum_bool]
  rcases u with ⟨s, hs⟩
  fin_cases s <;> norm_num [sspWitnessKernel, sspWitnessPolicy]

/-- `sspImproperWitnessPolicy` is a valid `IsSSPPolicy` yet NOT a proper SSP policy
(`sspImproperProb = 1`). -/
theorem not_isProperSSPPolicy_sspImproperWitnessPolicy :
    IsSSPPolicy sspWitnessAvail 2 sspImproperWitnessPolicy ∧
      ¬ IsProperSSPPolicy sspWitnessKernel sspWitnessAvail 2 sspImproperWitnessPolicy := by
  refine ⟨fun s hs ↦ ?_, fun hprop ↦ ?_⟩
  · fin_cases s
    · refine ⟨fun a _ ↦ by norm_num [sspImproperWitnessPolicy]; split_ifs <;> norm_num,
        fun a ha ↦ by simp [sspWitnessAvail] at ha,
        by norm_num [sspImproperWitnessPolicy, sspWitnessAvail, Fintype.sum_bool]⟩
    · refine ⟨fun a _ ↦ by norm_num [sspImproperWitnessPolicy]; split_ifs <;> norm_num,
        fun a ha ↦ by simp [sspWitnessAvail] at ha,
        by norm_num [sspImproperWitnessPolicy, sspWitnessAvail, Fintype.sum_bool]⟩
    · exact False.elim (hs rfl)
  · have hlt := hprop.sspImproperProb_lt_one
    rw [sspImproperProb_def] at hlt
    have hne : (Finset.univ : Finset {s : Fin 3 // s ≠ 2}).Nonempty :=
      ⟨⟨1, by decide⟩, Finset.mem_univ _⟩
    rw [dite_eq_left hne, Finset.sup'_lt_iff] at hlt
    have h1 := hlt ⟨1, by decide⟩ (Finset.mem_univ _)
    have hcard : Fintype.card {s : Fin 3 // s ≠ 2} = 2 := by decide
    have hav : ∀ s : Fin 3, s ≠ 2 → sspWitnessAvail s = Finset.univ := fun s hs ↦ ite_eq_right hs
    rw [hcard, pow_two] at h1
    simp_rw [Matrix.mul_apply, sum_subtype_ne_two, sspNonTerminalMatrix_apply,
      hav _ (by decide : (1 : Fin 3) ≠ 2), hav _ (by decide : (0 : Fin 3) ≠ 2),
      Fintype.sum_bool] at h1
    norm_num [sspWitnessKernel, sspImproperWitnessPolicy] at h1

/-- Exact value of `sspWitnessPolicy` on `sspWitnessCost`: `V(0) = 18 / 7` and `V(1) = 30 / 7`. -/
theorem sspPolicyValue_sspWitnessPolicy :
    sspPolicyValue sspWitnessKernel sspWitnessCost sspWitnessAvail 2 sspWitnessPolicy 0 = 18 / 7 ∧
      sspPolicyValue sspWitnessKernel sspWitnessCost sspWitnessAvail 2 sspWitnessPolicy 1 =
        30 / 7 := by
  have h0 := sspPolicyValue_bellman_eq sspWitnessCost
    isSSPTransitionKernel_sspWitnessKernel isProperSSPPolicy_sspWitnessPolicy
    (s := (0 : Fin 3)) (by decide)
  have h1 := sspPolicyValue_bellman_eq sspWitnessCost
    isSSPTransitionKernel_sspWitnessKernel isProperSSPPolicy_sspWitnessPolicy
    (s := (1 : Fin 3)) (by decide)
  norm_num [sspWitnessAvail, Fintype.sum_bool, Fin.sum_univ_three, sspExpectedStageCost_apply,
    sspWitnessPolicy, sspWitnessKernel, sspWitnessCost] at h0 h1
  constructor <;> linarith

end ConcreteWitnesses

end ProbabilityTheory

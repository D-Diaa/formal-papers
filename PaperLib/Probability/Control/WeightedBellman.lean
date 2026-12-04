/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Control.WeightedSupSpace

/-!
# Weighted Contractive Dynamic Programming: Value, Policy, and Optimistic Policy Iteration

Convergence theory for dynamic programming algorithms under weighted supremum
norms on `WeightedSupFun X v` (and general normed spaces for value iteration), building on the
monotone contraction comparison and scalar recurrence lemmas in
`PaperLib.Probability.Control.WeightedSupSpace`:

* Inexact and exact value iteration with finite-step convolution error bounds and vanishing-error
  convergence on any normed space.
* Approximate and exact policy iteration on arbitrary closed nonnegative-shift-invariant subsets
  `S ⊆ WeightedSupFun X v`, with extended `[0, ∞]^X` (`ℝ≥0∞`) and real-valued properness
  preservation on `nonnegSet X v`, monotone policy improvement, comparison against value iteration
  (pointwise, intermediate iterate norm bound, and geometric norm bound), and vanishing-error
  convergence.
* Approximate optimistic policy iteration on arbitrary closed nonnegative-shift-invariant subsets
  `S ⊆ WeightedSupFun X v`, with explicit scalar residual recurrences (`opiDelta`, `opiXi`,
  `opiZeta`, `opiEta`), extended `[0, ∞]^X` (`ℝ≥0∞`) and real-valued properness preservation
  on `nonnegSet X v`, subset invariance, and simultaneous convergence of both iterate values `J k`
  and policy values `Jμ (μ k)` to `J*`.
* Concrete infinite-state examples on `ℝ` with weight `x ↦ 1 + x ^ 2` illustrating inexact value
  iteration, approximate policy iteration, multi-step optimistic policy iteration on `nonnegSet`,
  and signed-initial-data optimistic policy iteration on `Set.univ`.

## Main declarations

* `ProbabilityTheory.norm_sub_iterate_le_of_inexactVI`,
  `ProbabilityTheory.norm_sub_fixedPoint_le_of_inexactVI`,
  `ProbabilityTheory.tendsto_norm_sub_fixedPoint_of_inexactVI`,
  `ProbabilityTheory.tendsto_inexactVI_fixedPoint`,
  `ProbabilityTheory.norm_sub_fixedPoint_le_of_exactVI`.
* `ProbabilityTheory.proper_of_approxPI_ennreal`,
  `ProbabilityTheory.proper_of_approxPI`,
  `ProbabilityTheory.approxPI_monotone_le`,
  `ProbabilityTheory.approxPI_le_iterate_add`,
  `ProbabilityTheory.approxPI_norm_sub_fixedPoint_le_iterate`,
  `ProbabilityTheory.approxPI_norm_sub_fixedPoint_le`,
  `ProbabilityTheory.tendsto_norm_sub_fixedPoint_of_approxPI`,
  `ProbabilityTheory.tendsto_approxPI_fixedPoint`,
  `ProbabilityTheory.exactPI_step_le`,
  `ProbabilityTheory.exactPI_norm_sub_fixedPoint_le`.
* `ProbabilityTheory.opiDelta`, `ProbabilityTheory.opiXi`, `ProbabilityTheory.opiZeta`,
  `ProbabilityTheory.opiEta`, `ProbabilityTheory.proper_and_mem_of_approxOPI_ennreal`,
  `ProbabilityTheory.proper_and_mem_of_approxOPI`,
  `ProbabilityTheory.approxOPI_mem`,
  `ProbabilityTheory.approxOPI_bellman_residual`,
  `ProbabilityTheory.approxOPI_step_upper`,
  `ProbabilityTheory.approxOPI_le_iterate_add`,
  `ProbabilityTheory.approxOPI_norm_sub_fixedPoint_le`,
  `ProbabilityTheory.approxOPI_policy_norm_sub_fixedPoint_le`,
  `ProbabilityTheory.tendsto_norm_sub_fixedPoint_of_approxOPI`,
  `ProbabilityTheory.tendsto_approxOPI_fixedPoint`.
* Concrete examples on `ℝ` with weight `x ↦ 1 + x ^ 2`:
  `ProbabilityTheory.quadWeightBellmanOp`, `ProbabilityTheory.quadWeightPolicyOp`,
  `ProbabilityTheory.quadWeightPolicyVal`, `ProbabilityTheory.quadWeightOPI`,
  `ProbabilityTheory.quadWeightSignedOPI`,
  `ProbabilityTheory.tendsto_inexactVI_quadWeight`,
  `ProbabilityTheory.tendsto_approxPI_quadWeight`,
  `ProbabilityTheory.tendsto_approxOPI_quadWeight`,
  `ProbabilityTheory.tendsto_approxOPI_signed_quadWeight`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace ProbabilityTheory

private theorem geom_sum_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, ρ ^ i ≤ (1 - ρ)⁻¹ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [geom_sum_eq hρ1.ne]
  have hnum : 1 - ρ ^ k ≤ 1 := by linarith [pow_nonneg hρ0 k]
  rw [show (ρ ^ k - 1) / (ρ - 1) = (1 - ρ ^ k) / (1 - ρ) by
    rw [← neg_div_neg_eq, neg_sub, neg_sub], div_eq_mul_inv]
  calc
    (1 - ρ ^ k) * (1 - ρ)⁻¹ ≤ 1 * (1 - ρ)⁻¹ :=
      mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr h1ρ.le)
    _ = (1 - ρ)⁻¹ := one_mul _

private theorem mul_sum_pow_sub_add_eq (α : ℝ) (e : ℕ → ℝ) (k : ℕ) :
    α * (∑ j ∈ Finset.range k, α ^ (k - 1 - j) * e j) + e k =
      ∑ j ∈ Finset.range (k + 1), α ^ (k - j) * e j := by
  rw [Finset.mul_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j < k := Finset.mem_range.mp hj
  have hsub : k - j = (k - 1 - j) + 1 := by omega
  rw [hsub, pow_succ', mul_assoc]

/-! ### Inexact and Exact Value Iteration -/

section InexactValueIteration

variable {Z : Type*} [NormedAddCommGroup Z]

/-- Finite-step deviation between inexact value iteration `J k` and exact iterates `T^[k] (J 0)`
for an `α`-contraction `T` preserving `S`:
`‖J k - T^[k] (J 0)‖ ≤ ∑ j ∈ Finset.range k, α ^ (k - 1 - j) * ε j`. -/
theorem norm_sub_iterate_le_of_inexactVI {S : Set Z} {T : Z → Z} {α : ℝ}
    (hmap : MapsTo T S S) (hα0 : 0 ≤ α)
    (hcontr : ∀ x ∈ S, ∀ y ∈ S, ‖T x - T y‖ ≤ α * ‖x - y‖)
    {J : ℕ → Z} {ε : ℕ → ℝ} (hJ : ∀ k, J k ∈ S)
    (hstep : ∀ k, ‖J (k + 1) - T (J k)‖ ≤ ε k) (k : ℕ) :
    ‖J k - T^[k] (J 0)‖ ≤ ∑ j ∈ Finset.range k, α ^ (k - 1 - j) * ε j := by
  have hrec : ∀ n, ‖J (n + 1) - T^[n + 1] (J 0)‖ ≤ α * ‖J n - T^[n] (J 0)‖ + ε n := by
    intro n
    rw [Function.iterate_succ_apply']
    have h1 : ‖J (n + 1) - T (T^[n] (J 0))‖ ≤
        ‖J (n + 1) - T (J n)‖ + ‖T (J n) - T (T^[n] (J 0))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h2 : ‖T (J n) - T (T^[n] (J 0))‖ ≤ α * ‖J n - T^[n] (J 0)‖ :=
      hcontr _ (hJ n) _ (hmap.iterate n (hJ 0))
    linarith [hstep n]
  simpa using le_pow_mul_add_sum_of_le_mul_add (a := fun n ↦ ‖J n - T^[n] (J 0)‖) hα0 hrec k

/-- Finite-step distance from inexact value iteration `J k` to a fixed point `Jstar ∈ S` of an
`α`-contraction `T` on `S`:
`‖J k - Jstar‖ ≤ α ^ k * ‖J 0 - Jstar‖ + ∑ j < k, α ^ (k - 1 - j) * ε j`. -/
theorem norm_sub_fixedPoint_le_of_inexactVI {S : Set Z} {T : Z → Z} {α : ℝ}
    (hα0 : 0 ≤ α) (hcontr : ∀ x ∈ S, ∀ y ∈ S, ‖T x - T y‖ ≤ α * ‖x - y‖)
    {Jstar : Z} (hJstar_mem : Jstar ∈ S) (hJstar_fix : T Jstar = Jstar)
    {J : ℕ → Z} {ε : ℕ → ℝ} (hJ : ∀ k, J k ∈ S)
    (hstep : ∀ k, ‖J (k + 1) - T (J k)‖ ≤ ε k) (k : ℕ) :
    ‖J k - Jstar‖ ≤
      α ^ k * ‖J 0 - Jstar‖ + ∑ j ∈ Finset.range k, α ^ (k - 1 - j) * ε j := by
  have hrec : ∀ n, ‖J (n + 1) - Jstar‖ ≤ α * ‖J n - Jstar‖ + ε n := by
    intro n
    have h1 : ‖J (n + 1) - Jstar‖ ≤ ‖J (n + 1) - T (J n)‖ + ‖T (J n) - Jstar‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h2 : ‖T (J n) - Jstar‖ ≤ α * ‖J n - Jstar‖ := by
      simpa [hJstar_fix] using hcontr _ (hJ n) _ hJstar_mem
    linarith [hstep n]
  exact le_pow_mul_add_sum_of_le_mul_add (a := fun n ↦ ‖J n - Jstar‖) hα0 hrec k

/-- Vanishing-error convergence of `‖J k - Jstar‖ → 0` for inexact value iteration under
`0 ≤ α < 1` and `ε k → 0`. -/
theorem tendsto_norm_sub_fixedPoint_of_inexactVI {S : Set Z} {T : Z → Z} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hcontr : ∀ x ∈ S, ∀ y ∈ S, ‖T x - T y‖ ≤ α * ‖x - y‖)
    {Jstar : Z} (hJstar_mem : Jstar ∈ S) (hJstar_fix : T Jstar = Jstar)
    {J : ℕ → Z} {ε : ℕ → ℝ} (hJ : ∀ k, J k ∈ S)
    (hstep : ∀ k, ‖J (k + 1) - T (J k)‖ ≤ ε k) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖J k - Jstar‖) atTop (𝓝 0) := by
  refine tendsto_zero_of_le_mul_add_vanishing hα0 hα1 (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hε
  have h1 : ‖J (k + 1) - Jstar‖ ≤ ‖J (k + 1) - T (J k)‖ + ‖T (J k) - Jstar‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h2 : ‖T (J k) - Jstar‖ ≤ α * ‖J k - Jstar‖ := by
    simpa [hJstar_fix] using hcontr _ (hJ k) _ hJstar_mem
  linarith [hstep k]

/-- Norm-topology convergence `J k → Jstar` for inexact value iteration under `0 ≤ α < 1` and
`ε k → 0`. -/
theorem tendsto_inexactVI_fixedPoint {S : Set Z} {T : Z → Z} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hcontr : ∀ x ∈ S, ∀ y ∈ S, ‖T x - T y‖ ≤ α * ‖x - y‖)
    {Jstar : Z} (hJstar_mem : Jstar ∈ S) (hJstar_fix : T Jstar = Jstar)
    {J : ℕ → Z} {ε : ℕ → ℝ} (hJ : ∀ k, J k ∈ S)
    (hstep : ∀ k, ‖J (k + 1) - T (J k)‖ ≤ ε k) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto J atTop (𝓝 Jstar) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_norm_sub_fixedPoint_of_inexactVI hα0 hα1 hcontr hJstar_mem hJstar_fix hJ hstep hε)

/-- Geometric convergence bound `‖J k - Jstar‖ ≤ α ^ k * ‖J 0 - Jstar‖` for exact value
iteration `J (k + 1) = T (J k)`. -/
theorem norm_sub_fixedPoint_le_of_exactVI {S : Set Z} {T : Z → Z} {α : ℝ}
    (hα0 : 0 ≤ α) (hcontr : ∀ x ∈ S, ∀ y ∈ S, ‖T x - T y‖ ≤ α * ‖x - y‖)
    {Jstar : Z} (hJstar_mem : Jstar ∈ S) (hJstar_fix : T Jstar = Jstar)
    {J : ℕ → Z} (hJ : ∀ k, J k ∈ S) (hexact : ∀ k, J (k + 1) = T (J k)) (k : ℕ) :
    ‖J k - Jstar‖ ≤ α ^ k * ‖J 0 - Jstar‖ := by
  have h := norm_sub_fixedPoint_le_of_inexactVI hα0 hcontr hJstar_mem hJstar_fix hJ
    (ε := fun _ ↦ 0) (fun n ↦ by simp [hexact n]) k
  simpa using h

end InexactValueIteration

/-! ### Approximate and Exact Policy Iteration -/

section ApproximatePolicyIteration

open WeightedSupFun

/-- Properness preservation along approximate policy iteration under the extended-codomain
upper-bound criterion (`Tμ_raw : M → WeightedSupFun X v → X → ℝ≥0∞`, matching
`B_{v,+}(X) → [0, ∞]^X`): starting from a proper policy `μ 0`, if
`Tμ_raw (μ (k + 1)) (Jμ (μ k)) x ≤ ENNReal.ofReal (Jμ (μ k) x)` at each step, then every
iterate `μ k` is proper. -/
theorem proper_of_approxPI_ennreal {X M : Type*} {v : X → ℝ}
    {proper : M → Prop}
    {Tμ_raw : M → WeightedSupFun X v → X → ℝ≥0∞}
    {Jμ : ∀ μ, proper μ → WeightedSupFun X v}
    (hJμ_mem : ∀ μ (hμ : proper μ), Jμ μ hμ ∈ nonnegSet X v)
    (hcrit : ∀ μ J Jtilde, J ∈ nonnegSet X v → Jtilde ∈ nonnegSet X v →
      (∀ x, Tμ_raw μ J x ≤ ENNReal.ofReal (Jtilde x)) → proper μ)
    {μ : ℕ → M} (h0 : proper (μ 0))
    (hstep : ∀ k (hk : proper (μ k)) x,
      Tμ_raw (μ (k + 1)) (Jμ (μ k) hk) x ≤ ENNReal.ofReal (Jμ (μ k) hk x)) :
    ∀ k, proper (μ k) := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    exact hcrit (μ (k + 1)) (Jμ (μ k) ih) (Jμ (μ k) ih)
      (hJμ_mem _ ih) (hJμ_mem _ ih) (hstep k ih)

/-- Real-valued convenience form of `proper_of_approxPI_ennreal`: starting from a proper policy
`μ 0`, if `Tμ_raw (μ (k + 1)) (Jμ (μ k)) ≤ Jμ (μ k)` at each step, then every `μ k` is proper.
-/
theorem proper_of_approxPI {X M : Type*} {v : X → ℝ}
    {proper : M → Prop}
    {Tμ_raw : M → WeightedSupFun X v → X → ℝ}
    {Jμ : ∀ μ, proper μ → WeightedSupFun X v}
    (hJμ_mem : ∀ μ (hμ : proper μ), Jμ μ hμ ∈ nonnegSet X v)
    (hcrit : ∀ μ J Jtilde, J ∈ nonnegSet X v → Jtilde ∈ nonnegSet X v →
      (∀ x, Tμ_raw μ J x ≤ Jtilde x) → proper μ)
    {μ : ℕ → M} (h0 : proper (μ 0))
    (hstep : ∀ k (hk : proper (μ k)) x,
      Tμ_raw (μ (k + 1)) (Jμ (μ k) hk) x ≤ Jμ (μ k) hk x) :
    ∀ k, proper (μ k) :=
  proper_of_approxPI_ennreal (Tμ_raw := fun μ J x ↦ ENNReal.ofReal (Tμ_raw μ J x))
    hJμ_mem
    (fun μ J Jtilde hJ hJt hle ↦ hcrit μ J Jtilde hJ hJt fun x ↦
      (ENNReal.ofReal_le_ofReal_iff (hJt x)).mp (hle x))
    h0
    (fun k hk x ↦ ENNReal.ofReal_le_ofReal (hstep k hk x))

/-- Automatic one-step policy improvement inequality in exact policy iteration: if
`Tμ (μ (k + 1)) (Jμ (μ k)) = T (Jμ (μ k))`, then
`Tμ (μ (k + 1)) (Jμ (μ k)) ≤ Jμ (μ k)`. -/
theorem exactPI_step_le {X M : Type*} {v : X → ℝ}
    {S : Set (WeightedSupFun X v)}
    {T : WeightedSupFun X v → WeightedSupFun X v}
    {Tμ : M → WeightedSupFun X v → WeightedSupFun X v}
    {Jμ : M → WeightedSupFun X v} {μ : ℕ → M}
    (hJμ_mem : ∀ k, Jμ (μ k) ∈ S)
    (hJμ_fix : ∀ k, Tμ (μ k) (Jμ (μ k)) = Jμ (μ k))
    (hdom : ∀ k, ∀ J ∈ S, T J ≤ Tμ (μ k) J)
    (hexact : ∀ k, Tμ (μ (k + 1)) (Jμ (μ k)) = T (Jμ (μ k))) (k : ℕ) :
    Tμ (μ (k + 1)) (Jμ (μ k)) ≤ Jμ (μ k) := by
  calc
    Tμ (μ (k + 1)) (Jμ (μ k)) = T (Jμ (μ k)) := hexact k
    _ ≤ Tμ (μ k) (Jμ (μ k)) := hdom k (Jμ (μ k)) (hJμ_mem k)
    _ = Jμ (μ k) := hJμ_fix k

section WithPosWeight

variable {X M : Type*} {v : X → ℝ} [IsPosWeight v]
  {S : Set (WeightedSupFun X v)}
  (hS : IsClosed S)
  (hshift : ∀ J ∈ S, ∀ c : ℝ, 0 ≤ c →
    J + c • weightFun (fun x ↦ (isPosWeight_pos v x).le) ∈ S)
  {T : WeightedSupFun X v → WeightedSupFun X v}
  {Tμ : M → WeightedSupFun X v → WeightedSupFun X v}
  {Jstar : WeightedSupFun X v} {Jμ : M → WeightedSupFun X v}
  {α : ℝ} {μ : ℕ → M} {ε : ℕ → ℝ}
  (hT_map : MapsTo T S S)
  (hT_mono : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≤ J₂ → T J₁ ≤ T J₂)
  (hα0 : 0 ≤ α) (hα1 : α < 1)
  (hT_contr : ∀ J₁ ∈ S, ∀ J₂ ∈ S, ‖T J₁ - T J₂‖ ≤ α * ‖J₁ - J₂‖)
  (hJstar_mem : Jstar ∈ S) (hJstar_fix : T Jstar = Jstar)
  (hTμ_map : ∀ k, MapsTo (Tμ (μ k)) S S)
  (hTμ_mono : ∀ k, ∀ J₁ ∈ S, ∀ J₂ ∈ S,
    J₁ ≤ J₂ → Tμ (μ k) J₁ ≤ Tμ (μ k) J₂)
  (hTμ_contr : ∀ k, ∀ J₁ ∈ S, ∀ J₂ ∈ S,
    ‖Tμ (μ k) J₁ - Tμ (μ k) J₂‖ ≤ α * ‖J₁ - J₂‖)
  (hJμ_mem : ∀ k, Jμ (μ k) ∈ S)
  (hJμ_fix : ∀ k, Tμ (μ k) (Jμ (μ k)) = Jμ (μ k))
  (hdom : ∀ k, ∀ J ∈ S, T J ≤ Tμ (μ k) J)

include hS hshift hα0 hα1 hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix in
private theorem approxPI_step_value_le
    (himp : ∀ k, Tμ (μ (k + 1)) (Jμ (μ k)) ≤ Jμ (μ k)) (k : ℕ) :
    Jμ (μ (k + 1)) ≤ Tμ (μ (k + 1)) (Jμ (μ k)) := by
  have hmem1 : Tμ (μ (k + 1)) (Jμ (μ k)) ∈ S := hTμ_map (k + 1) (hJμ_mem k)
  have hsub : Tμ (μ (k + 1)) (Tμ (μ (k + 1)) (Jμ (μ k))) ≤ Tμ (μ (k + 1)) (Jμ (μ k)) :=
    hTμ_mono (k + 1) _ hmem1 _ (hJμ_mem k) (himp k)
  exact fixedPoint_le_of_le_self hS hshift (hTμ_map (k + 1)) (hTμ_mono (k + 1))
    hα0 hα1 (hTμ_contr (k + 1)) (hJμ_mem (k + 1)) (hJμ_fix (k + 1)) hmem1 hsub

include hS hshift hT_map hT_mono hα0 hα1 hT_contr
  hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix in
/-- Pointwise comparison between approximate policy iteration and value iteration:
`Jμ (μ k) x ≤ T^[k] (Jμ (μ 0)) x + (∑ j < k, α ^ (k - 1 - j) * ε j) * v x`. -/
theorem approxPI_le_iterate_add
    (himp : ∀ k, Tμ (μ (k + 1)) (Jμ (μ k)) ≤ Jμ (μ k))
    (hε0 : ∀ k, 0 ≤ ε k)
    (happrox : ∀ k x, Tμ (μ (k + 1)) (Jμ (μ k)) x ≤ T (Jμ (μ k)) x + ε k * v x)
    (k : ℕ) (x : X) :
    Jμ (μ k) x ≤
      T^[k] (Jμ (μ 0)) x + (∑ j ∈ Finset.range k, α ^ (k - 1 - j) * ε j) * v x := by
  have hv : ∀ y, 0 ≤ v y := fun y ↦ (isPosWeight_pos v y).le
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    set s : ℝ := ∑ j ∈ Finset.range k, α ^ (k - 1 - j) * ε j
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hα0 _) (hε0 j)
    have hTk_mem : T^[k] (Jμ (μ 0)) ∈ S := hT_map.iterate k (hJμ_mem 0)
    have hTks_mem : T^[k] (Jμ (μ 0)) + s • weightFun hv ∈ S := hshift _ hTk_mem s hs0
    have hle : Jμ (μ k) ≤ T^[k] (Jμ (μ 0)) + s • weightFun hv := fun y ↦ by
      simpa [coe_add, coe_smul, weightFun_apply, s] using ih y
    have hstep0 : Jμ (μ (k + 1)) x ≤ T (Jμ (μ k)) x + ε k * v x :=
      (approxPI_step_value_le hS hshift hα0 hα1 hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix
        himp k x).trans (happrox k x)
    have hstep1 : T (Jμ (μ k)) x ≤ T (T^[k] (Jμ (μ 0)) + s • weightFun hv) x :=
      hT_mono _ (hJμ_mem k) _ hTks_mem hle x
    have hstep2 : T (T^[k] (Jμ (μ 0)) + s • weightFun hv) x ≤
        T (T^[k] (Jμ (μ 0))) x + α * s * v x :=
      apply_add_smul_weightFun_le hshift hα0 hT_contr hTk_mem hs0 hv x
    rw [Function.iterate_succ_apply', Nat.add_sub_cancel]
    calc
      Jμ (μ (k + 1)) x ≤ T (Jμ (μ k)) x + ε k * v x := hstep0
      _ ≤ (T (T^[k] (Jμ (μ 0))) x + α * s * v x) + ε k * v x :=
          add_le_add_left (hstep1.trans hstep2) _
      _ = T (T^[k] (Jμ (μ 0))) x + (α * s + ε k) * v x := by ring
      _ = T (T^[k] (Jμ (μ 0))) x +
          (∑ j ∈ Finset.range (k + 1), α ^ (k - j) * ε j) * v x := by
          rw [mul_sum_pow_sub_add_eq]

include hS hshift hT_map hT_mono hα0 hα1 hT_contr hJstar_mem hJstar_fix
  hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix hdom in
/-- Monotone policy improvement and one-step Bellman bound for approximate policy iteration:
for every `k`, `Jstar ≤ Jμ (μ (k + 1)) ≤ Tμ (μ (k + 1)) (Jμ (μ k)) ≤ Jμ (μ k)` and
`Jμ (μ (k + 1)) x ≤ T (Jμ (μ k)) x + ε k * v x`. -/
theorem approxPI_monotone_le
    (himp : ∀ k, Tμ (μ (k + 1)) (Jμ (μ k)) ≤ Jμ (μ k))
    (happrox : ∀ k x, Tμ (μ (k + 1)) (Jμ (μ k)) x ≤ T (Jμ (μ k)) x + ε k * v x)
    (k : ℕ) :
    Jstar ≤ Jμ (μ (k + 1)) ∧
      Jμ (μ (k + 1)) ≤ Tμ (μ (k + 1)) (Jμ (μ k)) ∧
      Jμ (μ (k + 1)) ≤ Jμ (μ k) ∧
      ∀ x, Jμ (μ (k + 1)) x ≤ T (Jμ (μ k)) x + ε k * v x := by
  have h1 : Jstar ≤ Jμ (μ (k + 1)) :=
    fixedPoint_le_fixedPoint_of_le hS hshift hT_map hT_mono hα0 hα1 hT_contr
      hJstar_mem hJstar_fix (hJμ_mem (k + 1)) (hJμ_fix (k + 1)) (hdom (k + 1))
  have h2 : Jμ (μ (k + 1)) ≤ Tμ (μ (k + 1)) (Jμ (μ k)) :=
    approxPI_step_value_le hS hshift hα0 hα1 hTμ_map hTμ_mono hTμ_contr hJμ_mem
      hJμ_fix himp k
  exact ⟨h1, h2, h2.trans (himp k), fun x ↦ (h2 x).trans (happrox k x)⟩

include hS hshift hT_map hT_mono hα0 hα1 hT_contr hJstar_mem hJstar_fix
  hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix hdom in
/-- Intermediate weighted norm comparison between approximate policy iteration and exact value
iteration:
`‖Jμ (μ k) - Jstar‖ ≤ ‖T^[k] (Jμ (μ 0)) - Jstar‖ + ∑ j < k, α^(k-1-j) * ε j`. -/
theorem approxPI_norm_sub_fixedPoint_le_iterate
    (himp : ∀ k, Tμ (μ (k + 1)) (Jμ (μ k)) ≤ Jμ (μ k))
    (hε0 : ∀ k, 0 ≤ ε k)
    (happrox : ∀ k x, Tμ (μ (k + 1)) (Jμ (μ k)) x ≤ T (Jμ (μ k)) x + ε k * v x)
    (k : ℕ) :
    ‖Jμ (μ k) - Jstar‖ ≤
      ‖T^[k] (Jμ (μ 0)) - Jstar‖ + ∑ j ∈ Finset.range k, α ^ (k - 1 - j) * ε j := by
  set s : ℝ := ∑ j ∈ Finset.range k, α ^ (k - 1 - j) * ε j
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hα0 _) (hε0 j)
  have hC0 : 0 ≤ ‖T^[k] (Jμ (μ 0)) - Jstar‖ + s := add_nonneg (norm_nonneg _) hs0
  have hlow : Jstar ≤ Jμ (μ k) :=
    fixedPoint_le_fixedPoint_of_le hS hshift hT_map hT_mono hα0 hα1 hT_contr
      hJstar_mem hJstar_fix (hJμ_mem k) (hJμ_fix k) (hdom k)
  refine (norm_le_iff hC0).mpr fun x ↦ ?_
  have hnonneg : 0 ≤ Jμ (μ k) x - Jstar x := sub_nonneg.mpr (hlow x)
  have hup : Jμ (μ k) x ≤ T^[k] (Jμ (μ 0)) x + s * v x :=
    approxPI_le_iterate_add hS hshift hT_map hT_mono hα0 hα1 hT_contr hTμ_map hTμ_mono
      hTμ_contr hJμ_mem hJμ_fix himp hε0 happrox k x
  have hTk_pt : T^[k] (Jμ (μ 0)) x - Jstar x ≤ ‖T^[k] (Jμ (μ 0)) - Jstar‖ * v x := by
    have h1 : |T^[k] (Jμ (μ 0)) x - Jstar x| ≤ ‖T^[k] (Jμ (μ 0)) - Jstar‖ * v x := by
      simpa [coe_sub] using abs_apply_le_norm_mul (T^[k] (Jμ (μ 0)) - Jstar) x
    exact (le_abs_self _).trans h1
  rw [coe_sub, abs_of_nonneg hnonneg]
  linarith

include hS hshift hT_map hT_mono hα0 hα1 hT_contr hJstar_mem hJstar_fix
  hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix hdom in
/-- Finite-step weighted norm error bound for approximate policy iteration:
`‖Jμ (μ k) - Jstar‖ ≤ α ^ k * ‖Jμ (μ 0) - Jstar‖ + ∑ j < k, α^(k-1-j) * ε j`. -/
theorem approxPI_norm_sub_fixedPoint_le
    (himp : ∀ k, Tμ (μ (k + 1)) (Jμ (μ k)) ≤ Jμ (μ k))
    (hε0 : ∀ k, 0 ≤ ε k)
    (happrox : ∀ k x, Tμ (μ (k + 1)) (Jμ (μ k)) x ≤ T (Jμ (μ k)) x + ε k * v x)
    (k : ℕ) :
    ‖Jμ (μ k) - Jstar‖ ≤
      α ^ k * ‖Jμ (μ 0) - Jstar‖ + ∑ j ∈ Finset.range k, α ^ (k - 1 - j) * ε j := by
  have hiter_le := approxPI_norm_sub_fixedPoint_le_iterate hS hshift hT_map hT_mono hα0 hα1
    hT_contr hJstar_mem hJstar_fix hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix hdom himp hε0
    happrox k
  have hTk_norm : ‖T^[k] (Jμ (μ 0)) - Jstar‖ ≤ α ^ k * ‖Jμ (μ 0) - Jstar‖ :=
    norm_sub_fixedPoint_le_of_exactVI hα0 hT_contr hJstar_mem hJstar_fix
      (fun n ↦ hT_map.iterate n (hJμ_mem 0))
      (fun n ↦ Function.iterate_succ_apply' T n (Jμ (μ 0))) k
  linarith

include hS hshift hT_map hT_mono hα0 hα1 hT_contr hJstar_mem hJstar_fix
  hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix hdom in
/-- Vanishing-error convergence `‖Jμ (μ k) - Jstar‖ → 0` for approximate policy iteration.
-/
theorem tendsto_norm_sub_fixedPoint_of_approxPI
    (himp : ∀ k, Tμ (μ (k + 1)) (Jμ (μ k)) ≤ Jμ (μ k))
    (hε0 : ∀ k, 0 ≤ ε k)
    (happrox : ∀ k x, Tμ (μ (k + 1)) (Jμ (μ k)) x ≤ T (Jμ (μ k)) x + ε k * v x)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖Jμ (μ k) - Jstar‖) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ α ^ k * ‖Jμ (μ 0) - Jstar‖) atTop (𝓝 0) := by
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const ‖Jμ (μ 0) - Jstar‖
  have h2 :
      Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, α ^ (k - 1 - j) * ε j) atTop (𝓝 0) :=
    tendsto_sum_pow_mul_vanishing hα0 hα1 hε0 hε
  exact squeeze_zero (fun k ↦ norm_nonneg _)
    (approxPI_norm_sub_fixedPoint_le hS hshift hT_map hT_mono hα0 hα1 hT_contr hJstar_mem
      hJstar_fix hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix hdom himp hε0 happrox)
    (by simpa [add_zero] using h1.add h2)

include hS hshift hT_map hT_mono hα0 hα1 hT_contr hJstar_mem hJstar_fix
  hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix hdom in
/-- Norm-topology convergence `Jμ (μ k) → Jstar` for approximate policy iteration. -/
theorem tendsto_approxPI_fixedPoint
    (himp : ∀ k, Tμ (μ (k + 1)) (Jμ (μ k)) ≤ Jμ (μ k))
    (hε0 : ∀ k, 0 ≤ ε k)
    (happrox : ∀ k x, Tμ (μ (k + 1)) (Jμ (μ k)) x ≤ T (Jμ (μ k)) x + ε k * v x)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ Jμ (μ k)) atTop (𝓝 Jstar) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_norm_sub_fixedPoint_of_approxPI hS hshift hT_map hT_mono hα0 hα1 hT_contr hJstar_mem
      hJstar_fix hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix hdom himp hε0 happrox hε)

include hS hshift hT_map hT_mono hα0 hα1 hT_contr hJstar_mem hJstar_fix
  hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix hdom in
/-- Geometric convergence bound for exact policy iteration: when
`Tμ (μ (k + 1)) (Jμ (μ k)) = T (Jμ (μ k))`,
`‖Jμ (μ k) - Jstar‖ ≤ α ^ k * ‖Jμ (μ 0) - Jstar‖`. -/
theorem exactPI_norm_sub_fixedPoint_le
    (hexact : ∀ k, Tμ (μ (k + 1)) (Jμ (μ k)) = T (Jμ (μ k))) (k : ℕ) :
    ‖Jμ (μ k) - Jstar‖ ≤ α ^ k * ‖Jμ (μ 0) - Jstar‖ := by
  have himp := exactPI_step_le hJμ_mem hJμ_fix hdom hexact
  have h := approxPI_norm_sub_fixedPoint_le hS hshift hT_map hT_mono hα0 hα1 hT_contr hJstar_mem
    hJstar_fix hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix hdom himp (ε := fun _ ↦ 0)
    (fun _ ↦ le_rfl) (fun n x ↦ by simp [hexact n]) k
  simpa using h

end WithPosWeight

end ApproximatePolicyIteration

/-! ### Approximate Optimistic Policy Iteration: Scalar Recurrences -/

section OPIScalars

/-- Bellman residual upper-bound sequence `δ` in approximate optimistic policy iteration:
`δ 0 = δ0`, `δ (k + 1) = α ^ (ℓ k) * (δ k + ε k)`. -/
def opiDelta (α δ0 : ℝ) (ℓ : ℕ → ℕ) (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => δ0
  | k + 1 => α ^ ℓ k * (opiDelta α δ0 ℓ ε k + ε k)

@[simp, grind =]
theorem opiDelta_zero (α δ0 : ℝ) (ℓ : ℕ → ℕ) (ε : ℕ → ℝ) :
    opiDelta α δ0 ℓ ε 0 = δ0 := rfl

@[simp, grind =]
theorem opiDelta_succ (α δ0 : ℝ) (ℓ : ℕ → ℕ) (ε : ℕ → ℝ) (k : ℕ) :
    opiDelta α δ0 ℓ ε (k + 1) = α ^ ℓ k * (opiDelta α δ0 ℓ ε k + ε k) := rfl

/-- Policy Bellman residual sequence `ξ k = δ k + ε k` in approximate optimistic policy
iteration. -/
def opiXi (α δ0 : ℝ) (ℓ : ℕ → ℕ) (ε : ℕ → ℝ) (k : ℕ) : ℝ :=
  opiDelta α δ0 ℓ ε k + ε k

/-- Equational unfolding of `opiXi`. -/
theorem opiXi_def (α δ0 : ℝ) (ℓ : ℕ → ℕ) (ε : ℕ → ℝ) :
    opiXi α δ0 ℓ ε = fun k ↦ opiDelta α δ0 ℓ ε k + ε k := rfl

@[simp, grind =]
theorem opiXi_apply (α δ0 : ℝ) (ℓ : ℕ → ℕ) (ε : ℕ → ℝ) (k : ℕ) :
    opiXi α δ0 ℓ ε k = opiDelta α δ0 ℓ ε k + ε k := rfl

/-- One-step upper residual sequence `ζ k = ε k + α / (1 - α) * ξ k` in approximate optimistic
policy iteration. -/
noncomputable def opiZeta (α δ0 : ℝ) (ℓ : ℕ → ℕ) (ε : ℕ → ℝ) (k : ℕ) : ℝ :=
  ε k + α / (1 - α) * opiXi α δ0 ℓ ε k

/-- Equational unfolding of `opiZeta`. -/
theorem opiZeta_def (α δ0 : ℝ) (ℓ : ℕ → ℕ) (ε : ℕ → ℝ) :
    opiZeta α δ0 ℓ ε = fun k ↦ ε k + α / (1 - α) * opiXi α δ0 ℓ ε k := rfl

@[simp, grind =]
theorem opiZeta_apply (α δ0 : ℝ) (ℓ : ℕ → ℕ) (ε : ℕ → ℝ) (k : ℕ) :
    opiZeta α δ0 ℓ ε k = ε k + α / (1 - α) * opiXi α δ0 ℓ ε k := rfl

/-- Accumulated value-iteration comparison error `η` in approximate optimistic policy iteration:
`η 0 = 0`, `η (k + 1) = α * η k + ζ k`. -/
noncomputable def opiEta (α δ0 : ℝ) (ℓ : ℕ → ℕ) (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => α * opiEta α δ0 ℓ ε k + opiZeta α δ0 ℓ ε k

@[simp, grind =]
theorem opiEta_zero (α δ0 : ℝ) (ℓ : ℕ → ℕ) (ε : ℕ → ℝ) :
    opiEta α δ0 ℓ ε 0 = 0 := rfl

@[simp, grind =]
theorem opiEta_succ (α δ0 : ℝ) (ℓ : ℕ → ℕ) (ε : ℕ → ℝ) (k : ℕ) :
    opiEta α δ0 ℓ ε (k + 1) = α * opiEta α δ0 ℓ ε k + opiZeta α δ0 ℓ ε k := rfl

/-- Closed-form convolution expansion
`opiEta α δ0 ℓ ε k = ∑ j < k, α ^ (k - 1 - j) * ζ j`. -/
theorem opiEta_eq_sum (α δ0 : ℝ) (ℓ : ℕ → ℕ) (ε : ℕ → ℝ) (k : ℕ) :
    opiEta α δ0 ℓ ε k =
      ∑ j ∈ Finset.range k, α ^ (k - 1 - j) * opiZeta α δ0 ℓ ε j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [opiEta_succ, ih, Nat.add_sub_cancel]
    exact mul_sum_pow_sub_add_eq α (opiZeta α δ0 ℓ ε) k

/-- Nonnegativity of `opiDelta`. -/
theorem opiDelta_nonneg {α δ0 : ℝ} {ℓ : ℕ → ℕ} {ε : ℕ → ℝ}
    (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ0) (hε0 : ∀ k, 0 ≤ ε k) (k : ℕ) :
    0 ≤ opiDelta α δ0 ℓ ε k := by
  induction k with
  | zero => exact hδ0
  | succ k ih =>
    rw [opiDelta_succ]
    exact mul_nonneg (pow_nonneg hα0 _) (add_nonneg ih (hε0 k))

/-- Nonnegativity of `opiXi`. -/
theorem opiXi_nonneg {α δ0 : ℝ} {ℓ : ℕ → ℕ} {ε : ℕ → ℝ}
    (hα0 : 0 ≤ α) (hδ0 : 0 ≤ δ0) (hε0 : ∀ k, 0 ≤ ε k) (k : ℕ) :
    0 ≤ opiXi α δ0 ℓ ε k :=
  add_nonneg (opiDelta_nonneg hα0 hδ0 hε0 k) (hε0 k)

/-- Nonnegativity of `opiZeta`. -/
theorem opiZeta_nonneg {α δ0 : ℝ} {ℓ : ℕ → ℕ} {ε : ℕ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ0) (hε0 : ∀ k, 0 ≤ ε k) (k : ℕ) :
    0 ≤ opiZeta α δ0 ℓ ε k :=
  add_nonneg (hε0 k)
    (mul_nonneg (div_nonneg hα0 (sub_pos.mpr hα1).le) (opiXi_nonneg hα0 hδ0 hε0 k))

/-- Nonnegativity of `opiEta`. -/
theorem opiEta_nonneg {α δ0 : ℝ} {ℓ : ℕ → ℕ} {ε : ℕ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ0) (hε0 : ∀ k, 0 ≤ ε k) (k : ℕ) :
    0 ≤ opiEta α δ0 ℓ ε k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [opiEta_succ]
    exact add_nonneg (mul_nonneg hα0 ih) (opiZeta_nonneg hα0 hα1 hδ0 hε0 k)

/-- Vanishing of `opiDelta` when `0 ≤ α < 1`, `1 ≤ ℓ k`, and `ε k → 0`. -/
theorem tendsto_opiDelta_zero {α δ0 : ℝ} {ℓ : ℕ → ℕ} {ε : ℕ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ0) (hℓ : ∀ k, 1 ≤ ℓ k)
    (hε0 : ∀ k, 0 ≤ ε k) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (opiDelta α δ0 ℓ ε) atTop (𝓝 0) := by
  have hαε : Tendsto (fun k ↦ α * ε k) atTop (𝓝 0) := by
    simpa [mul_zero] using hε.const_mul α
  refine tendsto_zero_of_le_mul_add_vanishing hα0 hα1
    (opiDelta_nonneg hα0 hδ0 hε0) (fun k ↦ ?_) hαε
  rw [opiDelta_succ]
  have hpow : α ^ ℓ k ≤ α := by
    simpa [pow_one] using pow_le_pow_of_le_one hα0 hα1.le (hℓ k)
  have hsum_nonneg : 0 ≤ opiDelta α δ0 ℓ ε k + ε k :=
    add_nonneg (opiDelta_nonneg hα0 hδ0 hε0 k) (hε0 k)
  calc
    α ^ ℓ k * (opiDelta α δ0 ℓ ε k + ε k)
        ≤ α * (opiDelta α δ0 ℓ ε k + ε k) := mul_le_mul_of_nonneg_right hpow hsum_nonneg
    _ = α * opiDelta α δ0 ℓ ε k + α * ε k := mul_add α _ _

/-- Vanishing of `opiXi` when `0 ≤ α < 1`, `1 ≤ ℓ k`, and `ε k → 0`. -/
theorem tendsto_opiXi_zero {α δ0 : ℝ} {ℓ : ℕ → ℕ} {ε : ℕ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ0) (hℓ : ∀ k, 1 ≤ ℓ k)
    (hε0 : ∀ k, 0 ≤ ε k) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (opiXi α δ0 ℓ ε) atTop (𝓝 0) := by
  simpa [opiXi_def, add_zero] using (tendsto_opiDelta_zero hα0 hα1 hδ0 hℓ hε0 hε).add hε

/-- Vanishing of `opiZeta` when `0 ≤ α < 1`, `1 ≤ ℓ k`, and `ε k → 0`. -/
theorem tendsto_opiZeta_zero {α δ0 : ℝ} {ℓ : ℕ → ℕ} {ε : ℕ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ0) (hℓ : ∀ k, 1 ≤ ℓ k)
    (hε0 : ∀ k, 0 ≤ ε k) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (opiZeta α δ0 ℓ ε) atTop (𝓝 0) := by
  have hxi := (tendsto_opiXi_zero hα0 hα1 hδ0 hℓ hε0 hε).const_mul (α / (1 - α))
  simpa [opiZeta_def, mul_zero, add_zero] using hε.add hxi

/-- Vanishing of `opiEta` when `0 ≤ α < 1`, `1 ≤ ℓ k`, and `ε k → 0`. -/
theorem tendsto_opiEta_zero {α δ0 : ℝ} {ℓ : ℕ → ℕ} {ε : ℕ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hδ0 : 0 ≤ δ0) (hℓ : ∀ k, 1 ≤ ℓ k)
    (hε0 : ∀ k, 0 ≤ ε k) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (opiEta α δ0 ℓ ε) atTop (𝓝 0) :=
  tendsto_zero_of_le_mul_add_vanishing hα0 hα1
    (opiEta_nonneg hα0 hα1 hδ0 hε0) (fun _ ↦ le_rfl)
    (tendsto_opiZeta_zero hα0 hα1 hδ0 hℓ hε0 hε)

end OPIScalars

/-! ### Approximate Optimistic Policy Iteration -/

section ApproximateOptimisticPolicyIteration

open WeightedSupFun

/-- Subset invariance along approximate optimistic policy iteration. -/
theorem approxOPI_mem {X M : Type*} {v : X → ℝ}
    {S : Set (WeightedSupFun X v)}
    {Tμ : M → WeightedSupFun X v → WeightedSupFun X v}
    {μ : ℕ → M} {ℓ : ℕ → ℕ} {J : ℕ → WeightedSupFun X v}
    (hTμ_map : ∀ k, MapsTo (Tμ (μ k)) S S)
    (hJ0 : J 0 ∈ S)
    (hiter : ∀ k, J (k + 1) = (Tμ (μ k))^[ℓ k] (J k)) :
    ∀ k, J k ∈ S := by
  intro k
  induction k with
  | zero => exact hJ0
  | succ k ih =>
    rw [hiter k]
    exact (hTμ_map k).iterate (ℓ k) ih

section WithPosWeight

variable {X M : Type*} {v : X → ℝ} [IsPosWeight v]

/-- Properness and nonnegative-cone invariance along approximate optimistic policy iteration under
the extended-codomain criterion (`Tμ_raw : M → WeightedSupFun X v → X → ℝ≥0∞`, matching
`B_{v,+}(X) → [0, ∞]^X`): if `J 0 ∈ nonnegSet X v`, `T` and proper `Tμ` preserve `nonnegSet X v`,
`Tμ_raw (μ k) (J k) x ≤ ENNReal.ofReal (T (J k) x + ε k * v x)` (`0 ≤ ε k`), and
`J (k + 1) = (Tμ (μ k))^[ℓ k] (J k)`, then `J k ∈ nonnegSet X v` and `proper (μ k)` for all `k`.
-/
theorem proper_and_mem_of_approxOPI_ennreal
    {proper : M → Prop}
    {T : WeightedSupFun X v → WeightedSupFun X v}
    {Tμ_raw : M → WeightedSupFun X v → X → ℝ≥0∞}
    {Tμ : ∀ μ, proper μ → WeightedSupFun X v → WeightedSupFun X v}
    (hT_map : MapsTo T (nonnegSet X v) (nonnegSet X v))
    (hTμ_map : ∀ μ (hμ : proper μ), MapsTo (Tμ μ hμ) (nonnegSet X v) (nonnegSet X v))
    (hcrit : ∀ μ J Jtilde, J ∈ nonnegSet X v → Jtilde ∈ nonnegSet X v →
      (∀ x, Tμ_raw μ J x ≤ ENNReal.ofReal (Jtilde x)) → proper μ)
    {μ : ℕ → M} {ℓ : ℕ → ℕ} {ε : ℕ → ℝ} {J : ℕ → WeightedSupFun X v}
    (hε0 : ∀ k, 0 ≤ ε k) (hJ0 : J 0 ∈ nonnegSet X v)
    (happrox : ∀ k x, Tμ_raw (μ k) (J k) x ≤ ENNReal.ofReal (T (J k) x + ε k * v x))
    (hiter : ∀ k (hk : proper (μ k)), J (k + 1) = (Tμ (μ k) hk)^[ℓ k] (J k)) :
    ∀ k, J k ∈ nonnegSet X v ∧ proper (μ k) := by
  have hv : ∀ x, 0 ≤ v x := fun x ↦ (isPosWeight_pos v x).le
  have hstep_prop : ∀ k, J k ∈ nonnegSet X v → proper (μ k) := by
    intro k hJk
    have htilde_mem : T (J k) + ε k • weightFun hv ∈ nonnegSet X v :=
      add_smul_weightFun_mem_nonnegSet (hT_map hJk) (hε0 k)
    refine hcrit (μ k) (J k) (T (J k) + ε k • weightFun hv) hJk htilde_mem fun x ↦ ?_
    simpa [coe_add, coe_smul, weightFun_apply] using happrox k x
  intro k
  induction k with
  | zero => exact ⟨hJ0, hstep_prop 0 hJ0⟩
  | succ k ih =>
    have hJk1 : J (k + 1) ∈ nonnegSet X v := by
      rw [hiter k ih.2]
      exact (hTμ_map (μ k) ih.2).iterate (ℓ k) ih.1
    exact ⟨hJk1, hstep_prop (k + 1) hJk1⟩

/-- Real-valued convenience form of `proper_and_mem_of_approxOPI_ennreal`: if
`J 0 ∈ nonnegSet X v`, `T` and proper `Tμ` preserve `nonnegSet X v`,
`Tμ_raw (μ k) (J k) ≤ T (J k) + ε k • v` (`0 ≤ ε k`), and
`J (k + 1) = (Tμ (μ k))^[ℓ k] (J k)`, then `J k ∈ nonnegSet X v` and `proper (μ k)` for
all `k`. -/
theorem proper_and_mem_of_approxOPI
    {proper : M → Prop}
    {T : WeightedSupFun X v → WeightedSupFun X v}
    {Tμ_raw : M → WeightedSupFun X v → X → ℝ}
    {Tμ : ∀ μ, proper μ → WeightedSupFun X v → WeightedSupFun X v}
    (hT_map : MapsTo T (nonnegSet X v) (nonnegSet X v))
    (hTμ_map : ∀ μ (hμ : proper μ), MapsTo (Tμ μ hμ) (nonnegSet X v) (nonnegSet X v))
    (hcrit : ∀ μ J Jtilde, J ∈ nonnegSet X v → Jtilde ∈ nonnegSet X v →
      (∀ x, Tμ_raw μ J x ≤ Jtilde x) → proper μ)
    {μ : ℕ → M} {ℓ : ℕ → ℕ} {ε : ℕ → ℝ} {J : ℕ → WeightedSupFun X v}
    (hε0 : ∀ k, 0 ≤ ε k) (hJ0 : J 0 ∈ nonnegSet X v)
    (happrox : ∀ k x, Tμ_raw (μ k) (J k) x ≤ T (J k) x + ε k * v x)
    (hiter : ∀ k (hk : proper (μ k)), J (k + 1) = (Tμ (μ k) hk)^[ℓ k] (J k)) :
    ∀ k, J k ∈ nonnegSet X v ∧ proper (μ k) :=
  proper_and_mem_of_approxOPI_ennreal (Tμ_raw := fun μ J x ↦ ENNReal.ofReal (Tμ_raw μ J x))
    hT_map hTμ_map
    (fun μ J Jtilde hJ hJt hle ↦ hcrit μ J Jtilde hJ hJt fun x ↦
      (ENNReal.ofReal_le_ofReal_iff (hJt x)).mp (hle x))
    hε0 hJ0
    (fun k x ↦ ENNReal.ofReal_le_ofReal (happrox k x))
    hiter

variable
  {S : Set (WeightedSupFun X v)}
  (hS : IsClosed S)
  (hshift : ∀ J ∈ S, ∀ c : ℝ, 0 ≤ c →
    J + c • weightFun (fun x ↦ (isPosWeight_pos v x).le) ∈ S)
  {T : WeightedSupFun X v → WeightedSupFun X v}
  {Tμ : M → WeightedSupFun X v → WeightedSupFun X v}
  {Jstar : WeightedSupFun X v} {Jμ : M → WeightedSupFun X v}
  {α : ℝ} {μ : ℕ → M} {ℓ : ℕ → ℕ} {ε : ℕ → ℝ}
  {J : ℕ → WeightedSupFun X v}
  (hT_map : MapsTo T S S)
  (hT_mono : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ≤ J₂ → T J₁ ≤ T J₂)
  (hα0 : 0 ≤ α) (hα1 : α < 1)
  (hT_contr : ∀ J₁ ∈ S, ∀ J₂ ∈ S, ‖T J₁ - T J₂‖ ≤ α * ‖J₁ - J₂‖)
  (hJstar_mem : Jstar ∈ S) (hJstar_fix : T Jstar = Jstar)
  (hTμ_map : ∀ k, MapsTo (Tμ (μ k)) S S)
  (hTμ_mono : ∀ k, ∀ J₁ ∈ S, ∀ J₂ ∈ S,
    J₁ ≤ J₂ → Tμ (μ k) J₁ ≤ Tμ (μ k) J₂)
  (hTμ_contr : ∀ k, ∀ J₁ ∈ S, ∀ J₂ ∈ S,
    ‖Tμ (μ k) J₁ - Tμ (μ k) J₂‖ ≤ α * ‖J₁ - J₂‖)
  (hJμ_mem : ∀ k, Jμ (μ k) ∈ S)
  (hJμ_fix : ∀ k, Tμ (μ k) (Jμ (μ k)) = Jμ (μ k))
  (hdom : ∀ k, ∀ f ∈ S, T f ≤ Tμ (μ k) f)
  (hℓ : ∀ k, 1 ≤ ℓ k) (hε0 : ∀ k, 0 ≤ ε k) (hJ0 : J 0 ∈ S)
  (happrox : ∀ k x, Tμ (μ k) (J k) x ≤ T (J k) x + ε k * v x)
  (hiter : ∀ k, J (k + 1) = (Tμ (μ k))^[ℓ k] (J k))

include hshift hα0 hTμ_map hTμ_mono hTμ_contr hdom hε0 hJ0 happrox hiter in
private theorem approxOPI_residual_aux (k : ℕ) :
    (∀ x, T (J k) x ≤ J k x + opiDelta α ‖T (J 0) - J 0‖ ℓ ε k * v x) ∧
      ∀ x, Tμ (μ k) (J k) x ≤ J k x + opiXi α ‖T (J 0) - J 0‖ ℓ ε k * v x := by
  have hv : ∀ y, 0 ≤ v y := fun y ↦ (isPosWeight_pos v y).le
  have hmem : ∀ n, J n ∈ S := approxOPI_mem hTμ_map hJ0 hiter
  have hdelta : ∀ n x, T (J n) x ≤ J n x + opiDelta α ‖T (J 0) - J 0‖ ℓ ε n * v x := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [opiDelta_zero]
      have h1 : |T (J 0) x - J 0 x| ≤ ‖T (J 0) - J 0‖ * v x := by
        simpa [coe_sub] using abs_apply_le_norm_mul (T (J 0) - J 0) x
      linarith [le_abs_self (T (J 0) x - J 0 x)]
    | succ n ih =>
      intro x
      set xi : ℝ := opiXi α ‖T (J 0) - J 0‖ ℓ ε n
      have hxi0 : 0 ≤ xi := opiXi_nonneg hα0 (norm_nonneg _) hε0 n
      have hTμ_le : Tμ (μ n) (J n) ≤ J n + xi • weightFun hv := by
        intro y
        rw [coe_add, coe_smul, weightFun_apply]
        dsimp only [xi]
        rw [opiXi_apply]
        linarith [happrox n y, ih y]
      have hshift_mem : J n + xi • weightFun hv ∈ S := hshift _ (hmem n) xi hxi0
      have hcomm : Tμ (μ n) (J (n + 1)) = (Tμ (μ n))^[ℓ n] (Tμ (μ n) (J n)) := by
        rw [hiter n, ← Function.iterate_succ_apply' (Tμ (μ n)) (ℓ n) (J n),
          Function.iterate_succ_apply]
      have h1 : T (J (n + 1)) x ≤ Tμ (μ n) (J (n + 1)) x := hdom n (J (n + 1)) (hmem (n + 1)) x
      have h2 : (Tμ (μ n))^[ℓ n] (Tμ (μ n) (J n)) x ≤
          (Tμ (μ n))^[ℓ n] (J n + xi • weightFun hv) x :=
        iterate_mono_on (hTμ_map n) (hTμ_mono n)
          (hTμ_map n (hmem n)) hshift_mem hTμ_le (ℓ n) x
      have h3 : (Tμ (μ n))^[ℓ n] (J n + xi • weightFun hv) x ≤
          (Tμ (μ n))^[ℓ n] (J n) x + α ^ ℓ n * xi * v x :=
        iterate_add_smul_weightFun_le (hTμ_map n) hshift (hTμ_mono n) hα0 (hTμ_contr n)
          (hmem n) hxi0 hv (ℓ n) x
      rw [hcomm] at h1
      rw [← hiter n] at h3
      have h4 : T (J (n + 1)) x ≤ J (n + 1) x + α ^ ℓ n * xi * v x := (h1.trans h2).trans h3
      simpa [opiDelta_succ, xi, opiXi_apply] using h4
  refine ⟨hdelta k, fun x ↦ ?_⟩
  rw [opiXi_apply]
  linarith [happrox k x, hdelta k x]

include hS hshift hT_map hT_mono hα0 hα1 hT_contr hJstar_mem hJstar_fix
  hTμ_map hTμ_mono hTμ_contr hdom hε0 hJ0 happrox hiter in
/-- One-sided Bellman residuals and lower value bound in approximate optimistic policy iteration:
for every `k` and `x`, `T (J k) x ≤ J k x + δ k * v x`,
`Tμ (μ k) (J k) x ≤ J k x + ξ k * v x`, and `Jstar x - δ k / (1 - α) * v x ≤ J k x`. -/
theorem approxOPI_bellman_residual (k : ℕ) (x : X) :
    T (J k) x ≤ J k x + opiDelta α ‖T (J 0) - J 0‖ ℓ ε k * v x ∧
      Tμ (μ k) (J k) x ≤ J k x + opiXi α ‖T (J 0) - J 0‖ ℓ ε k * v x ∧
      Jstar x - opiDelta α ‖T (J 0) - J 0‖ ℓ ε k / (1 - α) * v x ≤ J k x := by
  obtain ⟨hdelta, hxi⟩ :=
    approxOPI_residual_aux hshift hα0 hTμ_map hTμ_mono hTμ_contr hdom hε0 hJ0 happrox hiter k
  have hmem : J k ∈ S := approxOPI_mem hTμ_map hJ0 hiter k
  have hlow : Jstar x ≤ J k x + opiDelta α ‖T (J 0) - J 0‖ ℓ ε k / (1 - α) * v x :=
    fixedPoint_le_add_div_one_sub_weight_of_le_add hS hshift hT_map hT_mono hα0 hα1 hT_contr
      hJstar_mem hJstar_fix hmem (opiDelta_nonneg hα0 (norm_nonneg _) hε0 k) hdelta x
  exact ⟨hdelta x, hxi x, sub_le_iff_le_add.mpr hlow⟩

include hshift hα0 hα1 hTμ_map hTμ_mono hTμ_contr hdom hℓ hε0 hJ0 happrox hiter in
/-- One-step upper comparison `J (k + 1) x ≤ T (J k) x + opiZeta ... k * v x` in approximate
optimistic policy iteration. -/
theorem approxOPI_step_upper (k : ℕ) (x : X) :
    J (k + 1) x ≤ T (J k) x + opiZeta α ‖T (J 0) - J 0‖ ℓ ε k * v x := by
  have hv : ∀ y, 0 ≤ v y := fun y ↦ (isPosWeight_pos v y).le
  have hmem : J k ∈ S := approxOPI_mem hTμ_map hJ0 hiter k
  obtain ⟨-, hxi⟩ :=
    approxOPI_residual_aux hshift hα0 hTμ_map hTμ_mono hTμ_contr hdom hε0 hJ0 happrox hiter k
  set xi : ℝ := opiXi α ‖T (J 0) - J 0‖ ℓ ε k
  have hxi0 : 0 ≤ xi := opiXi_nonneg hα0 (norm_nonneg _) hε0 k
  have hTμ_le : Tμ (μ k) (J k) ≤ J k + xi • weightFun hv := fun y ↦ by
    simpa [coe_add, coe_smul, weightFun_apply, xi] using hxi y
  have hshift_mem : J k + xi • weightFun hv ∈ S := hshift _ hmem xi hxi0
  have hstep : ∀ i : ℕ, (Tμ (μ k))^[i + 1] (J k) x ≤
      (Tμ (μ k))^[i] (J k) x + α ^ i * xi * v x := by
    intro i
    rw [Function.iterate_succ_apply]
    have h1 : (Tμ (μ k))^[i] (Tμ (μ k) (J k)) x ≤
        (Tμ (μ k))^[i] (J k + xi • weightFun hv) x :=
      iterate_mono_on (hTμ_map k) (hTμ_mono k) (hTμ_map k hmem) hshift_mem hTμ_le i x
    have h2 : (Tμ (μ k))^[i] (J k + xi • weightFun hv) x ≤
        (Tμ (μ k))^[i] (J k) x + α ^ i * xi * v x :=
      iterate_add_smul_weightFun_le (hTμ_map k) hshift (hTμ_mono k) hα0 (hTμ_contr k)
        hmem hxi0 hv i x
    exact h1.trans h2
  have htelesc : ∀ m : ℕ, (Tμ (μ k))^[m + 1] (J k) x ≤
      Tμ (μ k) (J k) x + (∑ j ∈ Finset.range m, α ^ (j + 1)) * xi * v x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep (m + 1)]
  have hgeom : ∑ j ∈ Finset.range (ℓ k - 1), α ^ (j + 1) ≤ α / (1 - α) := by
    have hfac : ∑ j ∈ Finset.range (ℓ k - 1), α ^ (j + 1) =
        α * ∑ j ∈ Finset.range (ℓ k - 1), α ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ pow_succ' α j
    rw [hfac, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hα0 hα1 (ℓ k - 1)) hα0
  have hJk1 : J (k + 1) x ≤
      Tμ (μ k) (J k) x + (∑ j ∈ Finset.range (ℓ k - 1), α ^ (j + 1)) * xi * v x := by
    rw [hiter k, ← Nat.sub_add_cancel (hℓ k)]
    exact htelesc (ℓ k - 1)
  have hvx : 0 ≤ v x := hv x
  have hbound : (∑ j ∈ Finset.range (ℓ k - 1), α ^ (j + 1)) * xi * v x ≤
      α / (1 - α) * xi * v x := by gcongr
  rw [opiZeta_apply]
  dsimp only [xi] at hbound hJk1
  linarith [happrox k x]

include hshift hT_map hT_mono hα0 hα1 hT_contr hTμ_map hTμ_mono hTμ_contr
  hdom hℓ hε0 hJ0 happrox hiter in
/-- Pointwise comparison between approximate optimistic policy iteration and value iteration:
`J k x ≤ T^[k] (J 0) x + opiEta α ‖T (J 0) - J 0‖ ℓ ε k * v x`. -/
theorem approxOPI_le_iterate_add (k : ℕ) (x : X) :
    J k x ≤ T^[k] (J 0) x + opiEta α ‖T (J 0) - J 0‖ ℓ ε k * v x := by
  have hv : ∀ y, 0 ≤ v y := fun y ↦ (isPosWeight_pos v y).le
  have hmem : ∀ n, J n ∈ S := approxOPI_mem hTμ_map hJ0 hiter
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    set eta : ℝ := opiEta α ‖T (J 0) - J 0‖ ℓ ε k
    have heta0 : 0 ≤ eta := opiEta_nonneg hα0 hα1 (norm_nonneg _) hε0 k
    have hTk_mem : T^[k] (J 0) ∈ S := hT_map.iterate k hJ0
    have hTke_mem : T^[k] (J 0) + eta • weightFun hv ∈ S := hshift _ hTk_mem eta heta0
    have hle : J k ≤ T^[k] (J 0) + eta • weightFun hv := fun y ↦ by
      simpa [coe_add, coe_smul, weightFun_apply, eta] using ih y
    have hstep0 : J (k + 1) x ≤ T (J k) x + opiZeta α ‖T (J 0) - J 0‖ ℓ ε k * v x :=
      approxOPI_step_upper hshift hα0 hα1 hTμ_map hTμ_mono hTμ_contr hdom hℓ hε0 hJ0 happrox
        hiter k x
    have hstep1 : T (J k) x ≤ T (T^[k] (J 0) + eta • weightFun hv) x :=
      hT_mono _ (hmem k) _ hTke_mem hle x
    have hstep2 : T (T^[k] (J 0) + eta • weightFun hv) x ≤ T (T^[k] (J 0)) x + α * eta * v x :=
      apply_add_smul_weightFun_le hshift hα0 hT_contr hTk_mem heta0 hv x
    rw [Function.iterate_succ_apply', opiEta_succ]
    dsimp only [eta] at hstep2
    linarith

include hS hshift hT_map hT_mono hα0 hα1 hT_contr hJstar_mem hJstar_fix
  hTμ_map hTμ_mono hTμ_contr hdom hℓ hε0 hJ0 happrox hiter in
/-- Quantitative weighted norm error bound for iterates `J k` in approximate optimistic policy
iteration:
`‖J k - Jstar‖ ≤ max (opiDelta ... k / (1 - α)) (α ^ k * ‖J 0 - Jstar‖ + opiEta ... k)`.
-/
theorem approxOPI_norm_sub_fixedPoint_le (k : ℕ) :
    ‖J k - Jstar‖ ≤
      max (opiDelta α ‖T (J 0) - J 0‖ ℓ ε k / (1 - α))
        (α ^ k * ‖J 0 - Jstar‖ + opiEta α ‖T (J 0) - J 0‖ ℓ ε k) := by
  set a : ℝ := opiDelta α ‖T (J 0) - J 0‖ ℓ ε k / (1 - α)
  set b : ℝ := α ^ k * ‖J 0 - Jstar‖ + opiEta α ‖T (J 0) - J 0‖ ℓ ε k
  have ha0 : 0 ≤ a :=
    div_nonneg (opiDelta_nonneg hα0 (norm_nonneg _) hε0 k) (sub_pos.mpr hα1).le
  have hmax0 : 0 ≤ max a b := ha0.trans (le_max_left a b)
  have hTk_norm : ‖T^[k] (J 0) - Jstar‖ ≤ α ^ k * ‖J 0 - Jstar‖ :=
    norm_sub_fixedPoint_le_of_exactVI hα0 hT_contr hJstar_mem hJstar_fix
      (fun n ↦ hT_map.iterate n hJ0) (fun n ↦ Function.iterate_succ_apply' T n (J 0)) k
  refine (norm_le_iff hmax0).mpr fun x ↦ ?_
  have hvx : 0 ≤ v x := (isPosWeight_pos v x).le
  have hlow := (approxOPI_bellman_residual hS hshift hT_map hT_mono hα0 hα1 hT_contr hJstar_mem
    hJstar_fix hTμ_map hTμ_mono hTμ_contr hdom hε0 hJ0 happrox hiter k x).2.2
  have hup := approxOPI_le_iterate_add hshift hT_map hT_mono hα0 hα1 hT_contr
    hTμ_map hTμ_mono hTμ_contr hdom hℓ hε0 hJ0 happrox hiter k x
  have hTk_pt : T^[k] (J 0) x - Jstar x ≤ α ^ k * ‖J 0 - Jstar‖ * v x := by
    have h1 : |T^[k] (J 0) x - Jstar x| ≤ ‖T^[k] (J 0) - Jstar‖ * v x := by
      simpa [coe_sub] using abs_apply_le_norm_mul (T^[k] (J 0) - Jstar) x
    exact (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right hTk_norm hvx))
  rw [coe_sub, abs_le]
  constructor
  · have ha_le : a * v x ≤ max a b * v x := mul_le_mul_of_nonneg_right (le_max_left a b) hvx
    dsimp only [a] at ha_le
    linarith
  · have hb_le : b * v x ≤ max a b * v x := mul_le_mul_of_nonneg_right (le_max_right a b) hvx
    dsimp only [b] at hb_le
    linarith

include hS hshift hT_map hT_mono hα0 hα1 hT_contr hJstar_mem hJstar_fix
  hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix hdom hε0 hJ0 happrox hiter in
/-- Quantitative weighted norm error bound for policy values `Jμ (μ k)` in approximate optimistic
policy iteration: `‖Jμ (μ k) - Jstar‖ ≤ ‖J k - Jstar‖ + opiXi ... k / (1 - α)`. -/
theorem approxOPI_policy_norm_sub_fixedPoint_le (k : ℕ) :
    ‖Jμ (μ k) - Jstar‖ ≤
      ‖J k - Jstar‖ + opiXi α ‖T (J 0) - J 0‖ ℓ ε k / (1 - α) := by
  have hxi0 : 0 ≤ opiXi α ‖T (J 0) - J 0‖ ℓ ε k :=
    opiXi_nonneg hα0 (norm_nonneg _) hε0 k
  have hC0 : 0 ≤ ‖J k - Jstar‖ + opiXi α ‖T (J 0) - J 0‖ ℓ ε k / (1 - α) :=
    add_nonneg (norm_nonneg _) (div_nonneg hxi0 (sub_pos.mpr hα1).le)
  have hmem : J k ∈ S := approxOPI_mem hTμ_map hJ0 hiter k
  obtain ⟨-, hxi⟩ :=
    approxOPI_residual_aux hshift hα0 hTμ_map hTμ_mono hTμ_contr hdom hε0 hJ0 happrox hiter k
  have hlow : Jstar ≤ Jμ (μ k) :=
    fixedPoint_le_fixedPoint_of_le hS hshift hT_map hT_mono hα0 hα1 hT_contr
      hJstar_mem hJstar_fix (hJμ_mem k) (hJμ_fix k) (hdom k)
  refine (norm_le_iff hC0).mpr fun x ↦ ?_
  have hup : Jμ (μ k) x ≤ J k x + opiXi α ‖T (J 0) - J 0‖ ℓ ε k / (1 - α) * v x :=
    fixedPoint_le_add_div_one_sub_weight_of_le_add hS hshift (hTμ_map k) (hTμ_mono k)
      hα0 hα1 (hTμ_contr k) (hJμ_mem k) (hJμ_fix k) hmem hxi0 hxi x
  have hJk_pt : J k x - Jstar x ≤ ‖J k - Jstar‖ * v x := by
    have h1 : |J k x - Jstar x| ≤ ‖J k - Jstar‖ * v x := by
      simpa [coe_sub] using abs_apply_le_norm_mul (J k - Jstar) x
    exact (le_abs_self _).trans h1
  rw [coe_sub, abs_of_nonneg (sub_nonneg.mpr (hlow x))]
  linarith

include hS hshift hT_map hT_mono hα0 hα1 hT_contr hJstar_mem hJstar_fix
  hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix hdom hℓ hε0 hJ0 happrox hiter in
/-- Vanishing-error convergence of `‖J k - Jstar‖ → 0` and `‖Jμ (μ k) - Jstar‖ → 0` in
approximate optimistic policy iteration. -/
theorem tendsto_norm_sub_fixedPoint_of_approxOPI (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖J k - Jstar‖) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ‖Jμ (μ k) - Jstar‖) atTop (𝓝 0) := by
  have hdelta :
      Tendsto (fun k ↦ opiDelta α ‖T (J 0) - J 0‖ ℓ ε k / (1 - α)) atTop (𝓝 0) := by
    simpa [zero_div] using
      (tendsto_opiDelta_zero hα0 hα1 (norm_nonneg _) hℓ hε0 hε).div_const (1 - α)
  have hpow : Tendsto (fun k : ℕ ↦ α ^ k * ‖J 0 - Jstar‖) atTop (𝓝 0) := by
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1).mul_const ‖J 0 - Jstar‖
  have heta : Tendsto (opiEta α ‖T (J 0) - J 0‖ ℓ ε) atTop (𝓝 0) :=
    tendsto_opiEta_zero hα0 hα1 (norm_nonneg _) hℓ hε0 hε
  have hmax : Tendsto (fun k ↦
      max (opiDelta α ‖T (J 0) - J 0‖ ℓ ε k / (1 - α))
        (α ^ k * ‖J 0 - Jstar‖ + opiEta α ‖T (J 0) - J 0‖ ℓ ε k))
      atTop (𝓝 0) := by
    simpa [add_zero, max_self] using hdelta.max (hpow.add heta)
  have hJ_tendsto : Tendsto (fun k ↦ ‖J k - Jstar‖) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ norm_nonneg _)
      (approxOPI_norm_sub_fixedPoint_le hS hshift hT_map hT_mono hα0 hα1 hT_contr hJstar_mem
        hJstar_fix hTμ_map hTμ_mono hTμ_contr hdom hℓ hε0 hJ0 happrox hiter)
      hmax
  have hxi :
      Tendsto (fun k ↦ opiXi α ‖T (J 0) - J 0‖ ℓ ε k / (1 - α)) atTop (𝓝 0) := by
    simpa [zero_div] using
      (tendsto_opiXi_zero hα0 hα1 (norm_nonneg _) hℓ hε0 hε).div_const (1 - α)
  have hJμ_tendsto : Tendsto (fun k ↦ ‖Jμ (μ k) - Jstar‖) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ norm_nonneg _)
      (approxOPI_policy_norm_sub_fixedPoint_le hS hshift hT_map hT_mono hα0 hα1 hT_contr
        hJstar_mem hJstar_fix hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix hdom hε0 hJ0 happrox
        hiter)
      (by simpa [add_zero] using hJ_tendsto.add hxi)
  exact ⟨hJ_tendsto, hJμ_tendsto⟩

include hS hshift hT_map hT_mono hα0 hα1 hT_contr hJstar_mem hJstar_fix
  hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix hdom hℓ hε0 hJ0 happrox hiter in
/-- Simultaneous norm-topology convergence `J k → Jstar` and `Jμ (μ k) → Jstar` in approximate
optimistic policy iteration. -/
theorem tendsto_approxOPI_fixedPoint (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto J atTop (𝓝 Jstar) ∧ Tendsto (fun k ↦ Jμ (μ k)) atTop (𝓝 Jstar) := by
  obtain ⟨h1, h2⟩ := tendsto_norm_sub_fixedPoint_of_approxOPI hS hshift hT_map hT_mono hα0 hα1
    hT_contr hJstar_mem hJstar_fix hTμ_map hTμ_mono hTμ_contr hJμ_mem hJμ_fix hdom hℓ hε0
    hJ0 happrox hiter hε
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr h1, tendsto_iff_norm_sub_tendsto_zero.mpr h2⟩

end WithPosWeight

end ApproximateOptimisticPolicyIteration

/-! ### Infinite-State Examples -/

section NonVacuityWitnesses

open WeightedSupFun

/-- Concrete Bellman operator `T J = (1 / 2) • sqWeightedSupFun + (1 / 2) • J` on the
infinite-state weighted Banach space `WeightedSupFun ℝ (fun x ↦ 1 + x ^ 2)`. -/
noncomputable def quadWeightBellmanOp
    (J : WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2)) :
    WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2) :=
  (1 / 2 : ℝ) • sqWeightedSupFun + (1 / 2 : ℝ) • J

/-- Equational unfolding of `quadWeightBellmanOp`. -/
theorem quadWeightBellmanOp_def (J : WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2)) :
    quadWeightBellmanOp J = (1 / 2 : ℝ) • sqWeightedSupFun + (1 / 2 : ℝ) • J := rfl

@[simp, grind =]
theorem quadWeightBellmanOp_apply (J : WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2)) (x : ℝ) :
    quadWeightBellmanOp J x = (1 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * J x := rfl

/-- Concrete policy Bellman operator `T_μ J = (1 / 2 + μ) • sqWeightedSupFun + (1 / 2) • J`
for `μ : ℝ` on `WeightedSupFun ℝ (fun x ↦ 1 + x ^ 2)`. -/
noncomputable def quadWeightPolicyOp (μ : ℝ)
    (J : WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2)) :
    WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2) :=
  (1 / 2 + μ) • sqWeightedSupFun + (1 / 2 : ℝ) • J

/-- Equational unfolding of `quadWeightPolicyOp`. -/
theorem quadWeightPolicyOp_def (μ : ℝ) (J : WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2)) :
    quadWeightPolicyOp μ J = (1 / 2 + μ) • sqWeightedSupFun + (1 / 2 : ℝ) • J := rfl

@[simp, grind =]
theorem quadWeightPolicyOp_apply (μ : ℝ)
    (J : WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2)) (x : ℝ) :
    quadWeightPolicyOp μ J x = (1 / 2 + μ) * x ^ 2 + (1 / 2 : ℝ) * J x := rfl

/-- Exact fixed point `J_μ = (1 + 2 * μ) • sqWeightedSupFun` of `quadWeightPolicyOp μ`. -/
def quadWeightPolicyVal (μ : ℝ) : WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2) :=
  (1 + 2 * μ) • sqWeightedSupFun

/-- Equational unfolding of `quadWeightPolicyVal`. -/
theorem quadWeightPolicyVal_def (μ : ℝ) :
    quadWeightPolicyVal μ = (1 + 2 * μ) • sqWeightedSupFun := rfl

@[simp, grind =]
theorem quadWeightPolicyVal_apply (μ : ℝ) (x : ℝ) :
    quadWeightPolicyVal μ x = (1 + 2 * μ) * x ^ 2 := rfl

/-- Concrete 2-step optimistic policy iteration sequence on
`WeightedSupFun ℝ (fun x ↦ 1 + x ^ 2)` starting from `0` with policies `μ k = (1 / 2) ^ k`. -/
noncomputable def quadWeightOPI : ℕ → WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2)
  | 0 => 0
  | k + 1 => (quadWeightPolicyOp ((1 / 2 : ℝ) ^ k))^[2] (quadWeightOPI k)

@[simp, grind =]
theorem quadWeightOPI_zero : quadWeightOPI 0 = 0 := rfl

@[simp, grind =]
theorem quadWeightOPI_succ (k : ℕ) :
    quadWeightOPI (k + 1) = (quadWeightPolicyOp ((1 / 2 : ℝ) ^ k))^[2] (quadWeightOPI k) := rfl

/-- Concrete 2-step optimistic policy iteration sequence on
`WeightedSupFun ℝ (fun x ↦ 1 + x ^ 2)` starting from the signed function
`negOneWeightedSupFun ∉ nonnegSet` with policies `μ k = (1 / 2) ^ k`. -/
noncomputable def quadWeightSignedOPI : ℕ → WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2)
  | 0 => negOneWeightedSupFun
  | k + 1 => (quadWeightPolicyOp ((1 / 2 : ℝ) ^ k))^[2] (quadWeightSignedOPI k)

@[simp, grind =]
theorem quadWeightSignedOPI_zero : quadWeightSignedOPI 0 = negOneWeightedSupFun := rfl

@[simp, grind =]
theorem quadWeightSignedOPI_succ (k : ℕ) :
    quadWeightSignedOPI (k + 1) =
      (quadWeightPolicyOp ((1 / 2 : ℝ) ^ k))^[2] (quadWeightSignedOPI k) := rfl

private theorem quadWeightBellmanOp_mapsTo :
    MapsTo quadWeightBellmanOp
      (nonnegSet ℝ (fun x : ℝ ↦ 1 + x ^ 2)) (nonnegSet ℝ (fun x : ℝ ↦ 1 + x ^ 2)) :=
  fun J hJ x ↦ by
    rw [quadWeightBellmanOp_apply]
    have hx : 0 ≤ x ^ 2 := sq_nonneg x
    have hJx : (0 : ℝ) ≤ J x := hJ x
    linarith

private theorem quadWeightBellmanOp_mono
    {S : Set (WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2))} :
    ∀ J₁ ∈ S, ∀ J₂ ∈ S,
      J₁ ≤ J₂ → quadWeightBellmanOp J₁ ≤ quadWeightBellmanOp J₂ :=
  fun _ _ _ _ hle x ↦ by
    rw [quadWeightBellmanOp_apply, quadWeightBellmanOp_apply]
    linarith [hle x]

private theorem quadWeightBellmanOp_contr
    {S : Set (WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2))} :
    ∀ J₁ ∈ S, ∀ J₂ ∈ S,
      ‖quadWeightBellmanOp J₁ - quadWeightBellmanOp J₂‖ ≤
        (1 / 2 : ℝ) * ‖J₁ - J₂‖ := by
  have : IsPosWeight (fun x : ℝ ↦ 1 + x ^ 2) := isPosWeight_one_add_sq
  intro J₁ _ J₂ _
  have hsub :
      quadWeightBellmanOp J₁ - quadWeightBellmanOp J₂ = (1 / 2 : ℝ) • (J₁ - J₂) := by
    ext x
    simp [coe_sub, coe_smul, quadWeightBellmanOp_apply]
    ring
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private theorem quadWeightBellmanOp_fix :
    quadWeightBellmanOp sqWeightedSupFun = sqWeightedSupFun := by
  ext x
  simp [quadWeightBellmanOp_apply, sqWeightedSupFun_apply]
  ring

private theorem quadWeightPolicyOp_mapsTo {μ : ℝ} (hμ : 0 ≤ μ) :
    MapsTo (quadWeightPolicyOp μ)
      (nonnegSet ℝ (fun x : ℝ ↦ 1 + x ^ 2)) (nonnegSet ℝ (fun x : ℝ ↦ 1 + x ^ 2)) :=
  fun _ hJ x ↦ by
    rw [quadWeightPolicyOp_apply]
    nlinarith [sq_nonneg x, hJ x]

private theorem quadWeightPolicyOp_mono
    {S : Set (WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2))} (μ : ℝ) :
    ∀ J₁ ∈ S, ∀ J₂ ∈ S,
      J₁ ≤ J₂ → quadWeightPolicyOp μ J₁ ≤ quadWeightPolicyOp μ J₂ :=
  fun _ _ _ _ hle x ↦ by
    rw [quadWeightPolicyOp_apply, quadWeightPolicyOp_apply]
    linarith [hle x]

private theorem quadWeightPolicyOp_contr
    {S : Set (WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2))} (μ : ℝ) :
    ∀ J₁ ∈ S, ∀ J₂ ∈ S,
      ‖quadWeightPolicyOp μ J₁ - quadWeightPolicyOp μ J₂‖ ≤
        (1 / 2 : ℝ) * ‖J₁ - J₂‖ := by
  have : IsPosWeight (fun x : ℝ ↦ 1 + x ^ 2) := isPosWeight_one_add_sq
  intro J₁ _ J₂ _
  have hsub :
      quadWeightPolicyOp μ J₁ - quadWeightPolicyOp μ J₂ =
        (1 / 2 : ℝ) • (J₁ - J₂) := by
    ext x
    simp [coe_sub, coe_smul, quadWeightPolicyOp_apply]
    ring
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private theorem quadWeightPolicyVal_mem {μ : ℝ} (hμ : 0 ≤ μ) :
    quadWeightPolicyVal μ ∈ nonnegSet ℝ (fun x : ℝ ↦ 1 + x ^ 2) := fun x ↦ by
  rw [quadWeightPolicyVal_apply]
  nlinarith [sq_nonneg x]

private theorem quadWeightPolicyOp_fix (μ : ℝ) :
    quadWeightPolicyOp μ (quadWeightPolicyVal μ) = quadWeightPolicyVal μ := by
  ext x
  simp [quadWeightPolicyOp_apply, quadWeightPolicyVal_apply]
  ring

private theorem quadWeightBellmanOp_le_policyOp {μ : ℝ} (hμ : 0 ≤ μ)
    (J : WeightedSupFun ℝ (fun x : ℝ ↦ 1 + x ^ 2)) :
    quadWeightBellmanOp J ≤ quadWeightPolicyOp μ J := fun x ↦ by
  rw [quadWeightBellmanOp_apply, quadWeightPolicyOp_apply]
  nlinarith [sq_nonneg x]

/-- Non-vacuity witness for inexact value iteration on `WeightedSupFun ℝ (fun x ↦ 1 + x ^ 2)`
with genuinely nonzero vanishing step errors `(1 / 6) * (2 / 3) ^ k`. -/
theorem tendsto_inexactVI_quadWeight :
    Tendsto (fun k : ℕ ↦ ‖(1 + (2 / 3 : ℝ) ^ k) • sqWeightedSupFun - sqWeightedSupFun‖)
      atTop (𝓝 0) := by
  have : IsPosWeight (fun x : ℝ ↦ 1 + x ^ 2) := isPosWeight_one_add_sq
  refine tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_inexactVI_fixedPoint
    (S := nonnegSet ℝ (fun x : ℝ ↦ 1 + x ^ 2))
    (T := quadWeightBellmanOp) (α := 1 / 2)
    (ε := fun k : ℕ ↦ (1 / 6 : ℝ) * (2 / 3 : ℝ) ^ k)
    (by norm_num) (by norm_num) quadWeightBellmanOp_contr
    sqWeightedSupFun_mem_nonnegSet quadWeightBellmanOp_fix
    (fun k x ↦ by
      rw [coe_smul, sqWeightedSupFun_apply]
      positivity)
    (fun k ↦ ?_)
    (by
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)).const_mul
          (1 / 6 : ℝ)))
  have hsub :
      (1 + (2 / 3 : ℝ) ^ (k + 1)) • sqWeightedSupFun -
        quadWeightBellmanOp ((1 + (2 / 3 : ℝ) ^ k) • sqWeightedSupFun) =
      ((1 / 6 : ℝ) * (2 / 3 : ℝ) ^ k) • sqWeightedSupFun := by
    ext x
    simp [coe_sub, coe_smul, sqWeightedSupFun_apply, quadWeightBellmanOp_apply, pow_succ]
    ring
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    norm_sqWeightedSupFun, mul_one]

/-- Non-vacuity witness for approximate policy iteration on
`WeightedSupFun ℝ (fun x ↦ 1 + x ^ 2)` with policy sequence `μ k = (1 / 2) ^ k` and vanishing
error `ε k = (1 / 2) ^ (k + 1)`. -/
theorem tendsto_approxPI_quadWeight :
    Tendsto (fun k : ℕ ↦ ‖quadWeightPolicyVal ((1 / 2 : ℝ) ^ k) - sqWeightedSupFun‖)
      atTop (𝓝 0) := by
  have : IsPosWeight (fun x : ℝ ↦ 1 + x ^ 2) := isPosWeight_one_add_sq
  have hμ0 : ∀ k : ℕ, (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by positivity
  exact tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_approxPI_fixedPoint
    (S := nonnegSet ℝ (fun x : ℝ ↦ 1 + x ^ 2))
    isClosed_nonnegSet (fun J hJ c hc ↦ add_smul_weightFun_mem_nonnegSet hJ hc)
    (T := quadWeightBellmanOp) (Tμ := quadWeightPolicyOp)
    (Jstar := sqWeightedSupFun) (Jμ := quadWeightPolicyVal)
    (α := 1 / 2) (μ := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)
    (ε := fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1))
    quadWeightBellmanOp_mapsTo quadWeightBellmanOp_mono (by norm_num) (by norm_num)
    quadWeightBellmanOp_contr sqWeightedSupFun_mem_nonnegSet quadWeightBellmanOp_fix
    (fun k ↦ quadWeightPolicyOp_mapsTo (hμ0 k))
    (fun k ↦ quadWeightPolicyOp_mono _)
    (fun k ↦ quadWeightPolicyOp_contr _)
    (fun k ↦ quadWeightPolicyVal_mem (hμ0 k))
    (fun k ↦ quadWeightPolicyOp_fix _)
    (fun k J _ ↦ quadWeightBellmanOp_le_policyOp (hμ0 k) J)
    (fun k x ↦ by
      rw [quadWeightPolicyOp_apply, quadWeightPolicyVal_apply, pow_succ]
      nlinarith [sq_nonneg x, hμ0 k])
    (fun k ↦ by positivity)
    (fun k x ↦ by
      rw [quadWeightPolicyOp_apply, quadWeightBellmanOp_apply]
      nlinarith [sq_nonneg x, hμ0 (k + 1)])
    ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp
      (tendsto_add_atTop_nat 1)))

/-- Non-vacuity witness for multi-step (`ℓ k = 2`) approximate optimistic policy iteration on
`nonnegSet ℝ (fun x ↦ 1 + x ^ 2)`: both `quadWeightOPI k` and `quadWeightPolicyVal ((1/2)^k)`
converge in weighted supremum norm to `sqWeightedSupFun`. -/
theorem tendsto_approxOPI_quadWeight :
    Tendsto (fun k : ℕ ↦ ‖quadWeightOPI k - sqWeightedSupFun‖) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ ‖quadWeightPolicyVal ((1 / 2 : ℝ) ^ k) - sqWeightedSupFun‖)
        atTop (𝓝 0) := by
  have : IsPosWeight (fun x : ℝ ↦ 1 + x ^ 2) := isPosWeight_one_add_sq
  have hμ0 : ∀ k : ℕ, (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by positivity
  obtain ⟨h1, h2⟩ := tendsto_approxOPI_fixedPoint
    (S := nonnegSet ℝ (fun x : ℝ ↦ 1 + x ^ 2))
    isClosed_nonnegSet (fun J hJ c hc ↦ add_smul_weightFun_mem_nonnegSet hJ hc)
    (T := quadWeightBellmanOp) (Tμ := quadWeightPolicyOp)
    (Jstar := sqWeightedSupFun) (Jμ := quadWeightPolicyVal)
    (α := 1 / 2) (μ := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) (ℓ := fun _ ↦ 2)
    (ε := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) (J := quadWeightOPI)
    quadWeightBellmanOp_mapsTo quadWeightBellmanOp_mono (by norm_num) (by norm_num)
    quadWeightBellmanOp_contr sqWeightedSupFun_mem_nonnegSet quadWeightBellmanOp_fix
    (fun k ↦ quadWeightPolicyOp_mapsTo (hμ0 k))
    (fun k ↦ quadWeightPolicyOp_mono _)
    (fun k ↦ quadWeightPolicyOp_contr _)
    (fun k ↦ quadWeightPolicyVal_mem (hμ0 k))
    (fun k ↦ quadWeightPolicyOp_fix _)
    (fun k J _ ↦ quadWeightBellmanOp_le_policyOp (hμ0 k) J)
    (fun _ ↦ by omega)
    hμ0
    zero_mem_nonnegSet
    (fun k x ↦ by
      rw [quadWeightPolicyOp_apply, quadWeightBellmanOp_apply]
      nlinarith [sq_nonneg x, hμ0 k])
    (fun _ ↦ rfl)
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mp h1, tendsto_iff_norm_sub_tendsto_zero.mp h2⟩

/-- Signed-space (`S = Set.univ`) non-vacuity witness for multi-step (`ℓ k = 2`) approximate
optimistic policy iteration starting from `negOneWeightedSupFun ∉ nonnegSet`: both
`quadWeightSignedOPI k` and `quadWeightPolicyVal ((1 / 2) ^ k)` converge in weighted supremum norm
to `sqWeightedSupFun`. -/
theorem tendsto_approxOPI_signed_quadWeight :
    Tendsto (fun k : ℕ ↦ ‖quadWeightSignedOPI k - sqWeightedSupFun‖) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ ‖quadWeightPolicyVal ((1 / 2 : ℝ) ^ k) - sqWeightedSupFun‖)
        atTop (𝓝 0) := by
  have : IsPosWeight (fun x : ℝ ↦ 1 + x ^ 2) := isPosWeight_one_add_sq
  have hμ0 : ∀ k : ℕ, (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by positivity
  obtain ⟨h1, h2⟩ := tendsto_approxOPI_fixedPoint
    (S := Set.univ) isClosed_univ (fun _ _ _ _ ↦ trivial)
    (T := quadWeightBellmanOp) (Tμ := quadWeightPolicyOp)
    (Jstar := sqWeightedSupFun) (Jμ := quadWeightPolicyVal)
    (α := 1 / 2) (μ := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) (ℓ := fun _ ↦ 2)
    (ε := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) (J := quadWeightSignedOPI)
    (mapsTo_univ _ _) quadWeightBellmanOp_mono (by norm_num) (by norm_num)
    quadWeightBellmanOp_contr trivial quadWeightBellmanOp_fix
    (fun _ ↦ mapsTo_univ _ _) (fun k ↦ quadWeightPolicyOp_mono _)
    (fun k ↦ quadWeightPolicyOp_contr _) (fun _ ↦ trivial) (fun k ↦ quadWeightPolicyOp_fix _)
    (fun k J _ ↦ quadWeightBellmanOp_le_policyOp (hμ0 k) J)
    (fun _ ↦ by omega) hμ0 trivial
    (fun k x ↦ by
      rw [quadWeightPolicyOp_apply, quadWeightBellmanOp_apply]
      nlinarith [sq_nonneg x, hμ0 k])
    (fun _ ↦ rfl)
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mp h1, tendsto_iff_norm_sub_tendsto_zero.mp h2⟩

end NonVacuityWitnesses

end ProbabilityTheory

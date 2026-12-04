module

public import PaperLib.Probability.InteractingParticleSystem.NetworkMeanField.Covariance

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall

/-!
# Product Initial Conditions, Block Variance, and NIMFA Accuracy Bounds for Network IPS

This module extends `PaperLib.Probability.InteractingParticleSystem.NetworkMeanField.Covariance`
with unconditional quantitative concentration and mean-field approximation theorems for finite-state
continuous-time interacting particle systems on weighted networks `(V, B, qSelf, qPair)`:

1. **Product initial distributions and bilinear product covariance inequality**:
   `ProbabilityTheory.productInitDist` defines independent initial node states with single-site
   marginals `p₀ : V → S → ℝ`, together with distribution, initial marginal, and initial
   pair-correlation lemmas, and `ProbabilityTheory.abs_cov_productInitDist_le` proves by induction
   over coordinates that `|Cov_{ν₀}(F, G)| ≤ ∑ i : V, cF i * cG i` for observables with single-site
   oscillation bounds `cF` and `cG`.
2. **Time-`t` semigroup covariance and `O(1 / |I|)` block-average variance bound**:
   combining `abs_cov_productInitDist_le` with Dobrushin influence propagation and Carré du Champ
   covariance evolution yields `ProbabilityTheory.abs_cov_networkCTMCLaw_productInitDist_le` and
   the unconditional block variance bound `ProbabilityTheory.networkCTMCLaw_block_var_le` with
   explicit prefactor `ProbabilityTheory.networkCovConst`.
3. **Unconditional `O(bMax)` single-site NIMFA accuracy and `L²` bias–variance bound**:
   comparing the exact non-closed forward Kolmogorov ODE against `nimfaField` in the `L^∞` sup norm
   on `(V × S) → ℝ` via `ODE.norm_sol_sub_le_of_perturbed` yields
   `ProbabilityTheory.abs_marginalExpectation_sub_nimfa_le` with explicit prefactor
   `ProbabilityTheory.networkNimfaConst`, and orthogonal bias–variance decomposition yields
   `ProbabilityTheory.networkCTMCLaw_block_mean_sq_sub_nimfa_le`.
4. **Non-vacuity and sharpness witnesses**: explicit two-node product-distribution witness and
   zero-rate deterministic boundary witness where variance vanishes identically.

## Main declarations

* `ProbabilityTheory.productInitDist`, `ProbabilityTheory.isProbDist_productInitDist`,
  `ProbabilityTheory.marginalExpectation_productInitDist_zero`,
  `ProbabilityTheory.pairExpectation_productInitDist_zero`: product initial distribution and exact
  initial moments.
* `ProbabilityTheory.abs_cov_productInitDist_le`: bilinear product-measure covariance bound.
* `ProbabilityTheory.networkCovConst`,
  `ProbabilityTheory.abs_cov_networkCTMCLaw_productInitDist_le`,
  `ProbabilityTheory.networkCTMCLaw_block_var_le`: quantitative time-`t` covariance and block
  variance bounds.
* `ProbabilityTheory.nimfaSupLipConst`, `ProbabilityTheory.networkNimfaConst`,
  `ProbabilityTheory.abs_marginalExpectation_sub_nimfa_le`,
  `ProbabilityTheory.networkCTMCLaw_block_mean_sq_sub_nimfa_le`: single-site NIMFA accuracy and
  orthogonal block `L²` bias–variance decomposition.
* `ProbabilityTheory.isProbDist_productInitDist_finTwo_witness`,
  `ProbabilityTheory.networkCTMCLaw_zero_rates_variance_zero`: non-vacuity and sharpness witnesses.
-/

public section

open scoped BigOperators Matrix
open Finset

namespace ProbabilityTheory

/-! ### 1. Product Initial Distributions and Product Covariance Inequality -/

section ProductInit

variable {V S : Type*} [Fintype V]

/-- Product initial distribution on `(V → S)` induced by independent single-site probability
vectors `p₀ : V → S → ℝ`: `(productInitDist p₀) ξ = ∏ i : V, p₀ i (ξ i)`. -/
def productInitDist (p₀ : V → S → ℝ) (ξ : V → S) : ℝ :=
  ∏ i : V, p₀ i (ξ i)

/-- Definitional unfolding of `ProbabilityTheory.productInitDist`. -/
theorem productInitDist_def (p₀ : V → S → ℝ) :
    productInitDist p₀ = fun ξ ↦ ∏ i : V, p₀ i (ξ i) := by
  unfold productInitDist; rfl

/-- Pointwise evaluation of `ProbabilityTheory.productInitDist`. -/
@[simp, grind =]
theorem productInitDist_apply (p₀ : V → S → ℝ) (ξ : V → S) :
    productInitDist p₀ ξ = ∏ i : V, p₀ i (ξ i) := by
  unfold productInitDist; rfl

variable [Fintype S]

/-- If each `p₀ i` is a probability distribution on `S`, then `productInitDist p₀` is a
probability distribution on `V → S`. -/
theorem isProbDist_productInitDist [DecidableEq V] {p₀ : V → S → ℝ}
    (hp₀ : ∀ i : V, IsProbDist (p₀ i)) :
    IsProbDist (productInitDist p₀) := by
  refine ⟨fun ξ ↦ Finset.prod_nonneg fun i _ ↦ (hp₀ i).nonneg (ξ i), ?_⟩
  simp only [productInitDist_apply]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ (hp₀ i).sum_eq_one

/-- At time `t = 0`, the single-site marginal expectation under `productInitDist p₀` equals
`p₀ i s`. -/
theorem marginalExpectation_productInitDist_zero [DecidableEq V] [DecidableEq S]
    (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    {p₀ : V → S → ℝ} (hp₀ : ∀ j : V, IsProbDist (p₀ j)) (i : V) (s : S) :
    marginalExpectation B qSelf qPair (productInitDist p₀) i s 0 = p₀ i s := by
  simp only [marginalExpectation_def, networkCTMCLaw_def, zero_smul, NormedSpace.exp_zero,
    Matrix.vecMul_one, productInitDist_apply, siteStateIndicator_apply]
  have hsplit :
      (∑ ξ : V → S, (∏ j : V, p₀ j (ξ j)) * if ξ i = s then (1 : ℝ) else 0) =
      ∑ ξ : V → S,
        ((if ξ i = s then p₀ i s else 0) * ∏ j ∈ Finset.univ.erase i, p₀ j (ξ j)) := by
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    by_cases hξ : ξ i = s <;> simp [hξ, mul_comm, mul_left_comm]
  rw [hsplit]
  let e : (V → S) ≃ S × ({j : V // j ≠ i} → S) :=
    { toFun := fun ξ ↦ (ξ i, fun j ↦ ξ j.1)
      invFun := fun q j ↦ if h : j = i then q.1 else q.2 ⟨j, h⟩
      left_inv := fun ξ ↦ by
        ext j; by_cases h : j = i
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨s₁, g⟩ ↦ by
        ext
        · simp
        · rename_i j; simp [j.2] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hinner (s₁ : S) :
      (∑ g : {j : V // j ≠ i} → S,
        (if (e.symm (s₁, g)) i = s then p₀ i s else 0) *
          ∏ j ∈ Finset.univ.erase i, p₀ j ((e.symm (s₁, g)) j)) =
      (if s₁ = s then p₀ i s else 0) * ∏ j : {j : V // j ≠ i}, ∑ u : S, p₀ j.1 u := by
    have hprod_g (g : {j : V // j ≠ i} → S) :
        (∏ j ∈ Finset.univ.erase i, p₀ j ((e.symm (s₁, g)) j)) =
        ∏ j : {j : V // j ≠ i}, p₀ j.1 (g j) := by
      refine Finset.prod_bij (fun j hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : V // j ≠ i}))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ _ a₂ _ h ↦ Subtype.ext_iff.mp h)
        (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
        (fun j hj ↦ by
          have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [e, hj_ne])
    simp_rw [show ∀ g : {j : V // j ≠ i} → S, (e.symm (s₁, g)) i = s₁ by intro g; simp [e],
      hprod_g, ← Finset.mul_sum, Fintype.prod_sum]
  simp_rw [hinner]
  have htail : (∏ j : {j : V // j ≠ i}, ∑ u : S, p₀ j.1 u) = 1 :=
    Finset.prod_eq_one fun j _ ↦ (hp₀ j.1).sum_eq_one
  simp [htail]

/-- At time `t = 0`, the two-site joint expectation at distinct sites `i ≠ j` under
`productInitDist p₀` factorizes as `p₀ i s * p₀ j s'`. -/
theorem pairExpectation_productInitDist_zero [DecidableEq V] [DecidableEq S]
    (B : Matrix V V ℝ) (qSelf : S → S → ℝ) (qPair : S → S → S → ℝ)
    {p₀ : V → S → ℝ} (hp₀ : ∀ k : V, IsProbDist (p₀ k))
    {i j : V} (hij : i ≠ j) (s s' : S) :
    pairExpectation B qSelf qPair (productInitDist p₀) i s j s' 0 = p₀ i s * p₀ j s' := by
  simp only [pairExpectation_def, networkCTMCLaw_def, zero_smul, NormedSpace.exp_zero,
    Matrix.vecMul_one, productInitDist_apply, siteStateIndicator_apply]
  let S_ij : Finset V := Finset.univ.erase i |>.erase j
  have hsplit :
      (∑ ξ : V → S, (∏ k : V, p₀ k (ξ k)) *
        ((if ξ i = s then (1 : ℝ) else 0) * (if ξ j = s' then (1 : ℝ) else 0))) =
      ∑ ξ : V → S,
        ((if ξ i = s ∧ ξ j = s' then p₀ i s * p₀ j s' else 0) * ∏ k ∈ S_ij, p₀ k (ξ k)) := by
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    have hi_mem : i ∈ Finset.univ := Finset.mem_univ i
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ _ hi_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    by_cases h1 : ξ i = s <;> by_cases h2 : ξ j = s' <;>
      simp [S_ij, h1, h2, mul_assoc, mul_comm, mul_left_comm]
  rw [hsplit]
  let Rest := {k : V // k ≠ i ∧ k ≠ j}
  let e : (V → S) ≃ (S × S) × (Rest → S) :=
    { toFun := fun ξ ↦ ((ξ i, ξ j), fun k ↦ ξ k.1)
      invFun := fun q k ↦
        if h1 : k = i then q.1.1
        else if h2 : k = j then q.1.2
        else q.2 ⟨k, h1, h2⟩
      left_inv := fun ξ ↦ by
        ext k; by_cases h1 : k = i
        · subst h1; simp
        · by_cases h2 : k = j
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨⟨s₁, s₂⟩, g⟩ ↦ by
        ext
        · simp
        · simp [hij.symm]
        · rename_i k; simp [k.2.1, k.2.2] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hinner (pair : S × S) :
      (∑ g : Rest → S,
        (if (e.symm (pair, g)) i = s ∧ (e.symm (pair, g)) j = s' then p₀ i s * p₀ j s' else 0) *
          ∏ k ∈ S_ij, p₀ k ((e.symm (pair, g)) k)) =
      (if pair.1 = s ∧ pair.2 = s' then p₀ i s * p₀ j s' else 0) *
        ∏ k : Rest, ∑ u : S, p₀ k.1 u := by
    have hprod_g (g : Rest → S) :
        (∏ k ∈ S_ij, p₀ k ((e.symm (pair, g)) k)) = ∏ k : Rest, p₀ k.1 (g k) := by
      refine Finset.prod_bij
        (fun k hk ↦ (⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
          (Finset.mem_erase.mp hk).1⟩ : Rest))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a₁ _ a₂ _ h ↦ Subtype.ext_iff.mp h)
        (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2.2,
          Finset.mem_erase.mpr ⟨b.2.1, Finset.mem_univ _⟩⟩, rfl⟩)
        (fun k hk ↦ by
          have hk2 : k ≠ j := (Finset.mem_erase.mp hk).1
          have hk1 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [e, hk1, hk2])
    simp_rw [show ∀ g : Rest → S, (e.symm (pair, g)) i = pair.1 by intro g; simp [e],
      show ∀ g : Rest → S, (e.symm (pair, g)) j = pair.2 by intro g; simp [e, hij.symm],
      hprod_g, ← Finset.mul_sum, Fintype.prod_sum]
  simp_rw [hinner]
  have htail : (∏ k : Rest, ∑ u : S, p₀ k.1 u) = 1 :=
    Finset.prod_eq_one fun k _ ↦ (hp₀ k.1).sum_eq_one
  simp only [htail, mul_one, Fintype.sum_prod_type, ite_and]
  simp

private lemma abs_cov_single_le
    {μ : S → ℝ} (hμ : IsProbDist μ) {X Y : S → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hX : ∀ u v : S, |X u - X v| ≤ a) (hY : ∀ u v : S, |Y u - Y v| ≤ b) :
    |(∑ u : S, μ u * (X u * Y u)) - (∑ u : S, μ u * X u) * (∑ u : S, μ u * Y u)| ≤ a * b := by
  set mX := ∑ v : S, μ v * X v
  set mY := ∑ v : S, μ v * Y v
  have hcenter : (∑ u : S, μ u * (X u * Y u)) - mX * mY =
      ∑ u : S, μ u * ((X u - mX) * (Y u - mY)) := by
    have hpt : ∀ u : S, μ u * ((X u - mX) * (Y u - mY)) =
        μ u * (X u * Y u) - mY * (μ u * X u) - mX * (μ u * Y u) + μ u * (mX * mY) :=
      fun u ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hμ.sum_eq_one]
    dsimp only [mX, mY]
    ring
  have hX_dev (u : S) : |X u - mX| ≤ a := by
    have heq : X u - mX = ∑ v : S, μ v * (X u - X v) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.sum_eq_one, one_mul]; rfl
    rw [heq]
    calc |∑ v : S, μ v * (X u - X v)|
        ≤ ∑ v : S, |μ v * (X u - X v)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v : S, μ v * |X u - X v| :=
          Finset.sum_congr rfl fun v _ ↦ by rw [abs_mul, abs_of_nonneg (hμ.nonneg v)]
      _ ≤ ∑ v : S, μ v * a :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hX u v) (hμ.nonneg v)
      _ = a := by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]
  have hY_dev (u : S) : |Y u - mY| ≤ b := by
    have heq : Y u - mY = ∑ v : S, μ v * (Y u - Y v) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.sum_eq_one, one_mul]; rfl
    rw [heq]
    calc |∑ v : S, μ v * (Y u - Y v)|
        ≤ ∑ v : S, |μ v * (Y u - Y v)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v : S, μ v * |Y u - Y v| :=
          Finset.sum_congr rfl fun v _ ↦ by rw [abs_mul, abs_of_nonneg (hμ.nonneg v)]
      _ ≤ ∑ v : S, μ v * b :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hY u v) (hμ.nonneg v)
      _ = b := by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]
  rw [hcenter]
  calc |∑ u : S, μ u * ((X u - mX) * (Y u - mY))|
      ≤ ∑ u : S, |μ u * ((X u - mX) * (Y u - mY))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u : S, μ u * (|X u - mX| * |Y u - mY|) :=
        Finset.sum_congr rfl fun u _ ↦ by rw [abs_mul, abs_mul, abs_of_nonneg (hμ.nonneg u)]
    _ ≤ ∑ u : S, μ u * (a * b) := Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hX_dev u) (hY_dev u) (abs_nonneg _) ha) (hμ.nonneg u)
    _ = a * b := by rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]

private lemma abs_cov_productInitDist_fin_le :
    ∀ (n : ℕ) {p₀ : Fin n → S → ℝ}, (∀ i : Fin n, IsProbDist (p₀ i)) →
      ∀ {F G : (Fin n → S) → ℝ} {cF cG : Fin n → ℝ},
        (∀ i : Fin n, 0 ≤ cF i) → (∀ i : Fin n, 0 ≤ cG i) →
        (∀ η : Fin n → S, ∀ i : Fin n, ∀ u : S, |F (Function.update η i u) - F η| ≤ cF i) →
        (∀ η : Fin n → S, ∀ i : Fin n, ∀ u : S, |G (Function.update η i u) - G η| ≤ cG i) →
        |(∑ ξ : Fin n → S, productInitDist p₀ ξ * (F ξ * G ξ)) -
          (∑ ξ : Fin n → S, productInitDist p₀ ξ * F ξ) *
            (∑ ξ : Fin n → S, productInitDist p₀ ξ * G ξ)| ≤
          ∑ i : Fin n, cF i * cG i
  | 0, p₀, _, F, G, _, _, _, _, _, _ => by
      simp [productInitDist_apply, Finset.univ_unique]
  | n + 1, p₀, hp₀, F, G, cF, cG, hcF, hcG, hF, hG => by
      let pTail : Fin n → S → ℝ := fun j ↦ p₀ j.succ
      have hpTail : ∀ j : Fin n, IsProbDist (pTail j) := fun j ↦ hp₀ j.succ
      set ν' := productInitDist pTail
      have hν'_prob : IsProbDist ν' := isProbDist_productInitDist hpTail
      let e : S × (Fin n → S) ≃ (Fin (n + 1) → S) :=
        { toFun := fun q ↦ Fin.cons q.1 q.2
          invFun := fun ξ ↦ (ξ 0, Fin.tail ξ)
          left_inv := fun ⟨u, η⟩ ↦ by simp
          right_inv := fun ξ ↦ Fin.cons_self_tail ξ }
      have hsum_decomp (H : (Fin (n + 1) → S) → ℝ) :
          ∑ ξ : Fin (n + 1) → S, productInitDist p₀ ξ * H ξ =
            ∑ u : S, p₀ 0 u * ∑ η : Fin n → S, ν' η * H (Fin.cons u η) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        simp only [e, Equiv.coe_fn_mk, productInitDist_apply, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ, ν', pTail, mul_assoc]
      let mF (u : S) : ℝ := ∑ η : Fin n → S, ν' η * F (Fin.cons u η)
      let mG (u : S) : ℝ := ∑ η : Fin n → S, ν' η * G (Fin.cons u η)
      have hcov_split :
          (∑ ξ : Fin (n + 1) → S, productInitDist p₀ ξ * (F ξ * G ξ)) -
            (∑ ξ : Fin (n + 1) → S, productInitDist p₀ ξ * F ξ) *
              (∑ ξ : Fin (n + 1) → S, productInitDist p₀ ξ * G ξ) =
          (∑ u : S, p₀ 0 u *
              ((∑ η : Fin n → S, ν' η * (F (Fin.cons u η) * G (Fin.cons u η))) -
                mF u * mG u)) +
            ((∑ u : S, p₀ 0 u * (mF u * mG u)) -
              (∑ u : S, p₀ 0 u * mF u) * (∑ u : S, p₀ 0 u * mG u)) := by
        rw [hsum_decomp (fun ξ ↦ F ξ * G ξ), hsum_decomp F, hsum_decomp G]
        simp only [mF, mG, mul_sub, Finset.sum_sub_distrib]
        ring
      have hcons_upd_succ (u : S) (η : Fin n → S) (j : Fin n) (v : S) :
          Fin.cons u (Function.update η j v) =
            Function.update (Fin.cons u η : Fin (n + 1) → S) j.succ v := by
        ext k
        refine Fin.cases ?_ (fun m ↦ ?_) k
        · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
        · by_cases hm : m = j
          · subst hm; simp
          · simp [hm, Fin.succ_inj]
      have hcons_upd_zero (u v : S) (η : Fin n → S) :
          Fin.cons u η = Function.update (Fin.cons v η : Fin (n + 1) → S) 0 u := by
        ext k
        refine Fin.cases ?_ (fun m ↦ ?_) k <;> simp
      have hterm1 :
          |∑ u : S, p₀ 0 u *
              ((∑ η : Fin n → S, ν' η * (F (Fin.cons u η) * G (Fin.cons u η))) -
                mF u * mG u)| ≤
            ∑ j : Fin n, cF j.succ * cG j.succ := by
        have h_each (u : S) :
            |(∑ η : Fin n → S, ν' η * (F (Fin.cons u η) * G (Fin.cons u η))) -
                mF u * mG u| ≤
              ∑ j : Fin n, cF j.succ * cG j.succ := by
          refine abs_cov_productInitDist_fin_le n hpTail (fun j ↦ hcF j.succ) (fun j ↦ hcG j.succ)
            (fun η j v ↦ ?_) (fun η j v ↦ ?_)
          · rw [hcons_upd_succ]; exact hF (Fin.cons u η) j.succ v
          · rw [hcons_upd_succ]; exact hG (Fin.cons u η) j.succ v
        calc |∑ u : S, p₀ 0 u *
                ((∑ η : Fin n → S, ν' η * (F (Fin.cons u η) * G (Fin.cons u η))) -
                  mF u * mG u)|
            ≤ ∑ u : S, |p₀ 0 u *
                ((∑ η : Fin n → S, ν' η * (F (Fin.cons u η) * G (Fin.cons u η))) -
                  mF u * mG u)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ u : S, p₀ 0 u *
                |(∑ η : Fin n → S, ν' η * (F (Fin.cons u η) * G (Fin.cons u η))) -
                  mF u * mG u| :=
              Finset.sum_congr rfl fun u _ ↦ by rw [abs_mul, abs_of_nonneg ((hp₀ 0).nonneg u)]
          _ ≤ ∑ u : S, p₀ 0 u * (∑ j : Fin n, cF j.succ * cG j.succ) :=
              Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (h_each u) ((hp₀ 0).nonneg u)
          _ = ∑ j : Fin n, cF j.succ * cG j.succ := by
              rw [← Finset.sum_mul, (hp₀ 0).sum_eq_one, one_mul]
      have hmF_lip (u v : S) : |mF u - mF v| ≤ cF 0 := by
        have heq : mF u - mF v = ∑ η : Fin n → S, ν' η * (F (Fin.cons u η) - F (Fin.cons v η)) := by
          simp only [mF, ← Finset.sum_sub_distrib, ← mul_sub]
        rw [heq]
        calc |∑ η : Fin n → S, ν' η * (F (Fin.cons u η) - F (Fin.cons v η))|
            ≤ ∑ η : Fin n → S, |ν' η * (F (Fin.cons u η) - F (Fin.cons v η))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ η : Fin n → S, ν' η * |F (Fin.cons u η) - F (Fin.cons v η)| :=
              Finset.sum_congr rfl fun η _ ↦ by rw [abs_mul, abs_of_nonneg (hν'_prob.nonneg η)]
          _ ≤ ∑ η : Fin n → S, ν' η * cF 0 := Finset.sum_le_sum fun η _ ↦
              mul_le_mul_of_nonneg_left
                (by rw [hcons_upd_zero u v η]; exact hF (Fin.cons v η) 0 u)
                (hν'_prob.nonneg η)
          _ = cF 0 := by rw [← Finset.sum_mul, hν'_prob.sum_eq_one, one_mul]
      have hmG_lip (u v : S) : |mG u - mG v| ≤ cG 0 := by
        have heq : mG u - mG v = ∑ η : Fin n → S, ν' η * (G (Fin.cons u η) - G (Fin.cons v η)) := by
          simp only [mG, ← Finset.sum_sub_distrib, ← mul_sub]
        rw [heq]
        calc |∑ η : Fin n → S, ν' η * (G (Fin.cons u η) - G (Fin.cons v η))|
            ≤ ∑ η : Fin n → S, |ν' η * (G (Fin.cons u η) - G (Fin.cons v η))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ η : Fin n → S, ν' η * |G (Fin.cons u η) - G (Fin.cons v η)| :=
              Finset.sum_congr rfl fun η _ ↦ by rw [abs_mul, abs_of_nonneg (hν'_prob.nonneg η)]
          _ ≤ ∑ η : Fin n → S, ν' η * cG 0 := Finset.sum_le_sum fun η _ ↦
              mul_le_mul_of_nonneg_left
                (by rw [hcons_upd_zero u v η]; exact hG (Fin.cons v η) 0 u)
                (hν'_prob.nonneg η)
          _ = cG 0 := by rw [← Finset.sum_mul, hν'_prob.sum_eq_one, one_mul]
      have hterm2 := abs_cov_single_le (hp₀ 0) (hcF 0) (hcG 0) hmF_lip hmG_lip
      rw [hcov_split, Fin.sum_univ_succ]
      exact (abs_add_le _ _).trans (by linarith)

/-- **Bilinear product-measure covariance inequality**: under `productInitDist p₀`, any two
observables `F G : (V → S) → ℝ` with single-site update bounds `cF` and `cG` satisfy
`|Cov_{ν₀}(F, G)| ≤ ∑ i : V, cF i * cG i`. -/
theorem abs_cov_productInitDist_le [DecidableEq V]
    {p₀ : V → S → ℝ} (hp₀ : ∀ i : V, IsProbDist (p₀ i))
    {F G : (V → S) → ℝ} {cF cG : V → ℝ}
    (hcF : ∀ i : V, 0 ≤ cF i) (hcG : ∀ i : V, 0 ≤ cG i)
    (hF : ∀ η : V → S, ∀ i : V, ∀ u : S, |F (Function.update η i u) - F η| ≤ cF i)
    (hG : ∀ η : V → S, ∀ i : V, ∀ u : S, |G (Function.update η i u) - G η| ≤ cG i) :
    |(∑ ξ : V → S, productInitDist p₀ ξ * (F ξ * G ξ)) -
      (∑ ξ : V → S, productInitDist p₀ ξ * F ξ) *
        (∑ ξ : V → S, productInitDist p₀ ξ * G ξ)| ≤
      ∑ i : V, cF i * cG i := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eCfg : (Fin (Fintype.card V) → S) ≃ (V → S) := Equiv.arrowCongr e.symm (Equiv.refl S)
  let pFin : Fin (Fintype.card V) → S → ℝ := fun k ↦ p₀ (e.symm k)
  have hpFin : ∀ k : Fin (Fintype.card V), IsProbDist (pFin k) := fun k ↦ hp₀ (e.symm k)
  have hprod (η : Fin (Fintype.card V) → S) :
      productInitDist p₀ (eCfg η) = productInitDist pFin η := by
    simp only [productInitDist_apply, pFin, eCfg, Equiv.arrowCongr_apply]
    exact Equiv.prod_comp e.symm (fun i ↦ p₀ i (η (e.symm.symm i))) |>.symm |>.trans
      (Finset.prod_congr rfl fun k _ ↦ by simp)
  have hsum (H : (V → S) → ℝ) :
      ∑ ξ : V → S, productInitDist p₀ ξ * H ξ =
        ∑ η : Fin (Fintype.card V) → S, productInitDist pFin η * H (eCfg η) := by
    rw [← Equiv.sum_comp eCfg]
    exact Finset.sum_congr rfl fun η _ ↦ by rw [hprod η]
  have hupd (η : Fin (Fintype.card V) → S) (k : Fin (Fintype.card V)) (u : S) :
      eCfg (Function.update η k u) = Function.update (eCfg η) (e.symm k) u := by
    ext j
    simp only [eCfg, Equiv.arrowCongr_apply]
    by_cases hj : j = e.symm k
    · subst hj; simp
    · have hne : e j ≠ k := fun h ↦ hj (by rw [← h, e.symm_apply_apply])
      simp [hj, hne]
  rw [hsum (fun ξ ↦ F ξ * G ξ), hsum F, hsum G]
  have hfin := abs_cov_productInitDist_fin_le (Fintype.card V) hpFin
    (cF := fun k ↦ cF (e.symm k)) (cG := fun k ↦ cG (e.symm k))
    (fun k ↦ hcF (e.symm k)) (fun k ↦ hcG (e.symm k))
    (F := fun η ↦ F (eCfg η)) (G := fun η ↦ G (eCfg η))
    (fun η k u ↦ by rw [hupd]; exact hF (eCfg η) (e.symm k) u)
    (fun η k u ↦ by rw [hupd]; exact hG (eCfg η) (e.symm k) u)
  refine hfin.trans_eq ?_
  exact Equiv.sum_comp e.symm (fun i ↦ cF i * cG i)

end ProductInit

/-! ### 2. Quantitative Time-`t` Covariance and `O(1 / |I|)` Block-Average Variance Bounds -/

section CovarianceAndBlockVariance

/-- Explicit prefactor for time-`t` covariance and empirical block variance on `[0, T]`, depending
only on `|S|`, `T`, `qMax`, `cIn`, and `cOut` (independent of `|V|`). -/
noncomputable def networkCovConst (cardS : ℕ) (T qMax cIn cOut : ℝ) : ℝ :=
  (1 + T * ((cardS : ℝ) * qMax * (1 + cIn))) *
    Real.exp (T * ((cardS : ℝ) * qMax * (cIn + cOut)))

/-- Definitional unfolding of `ProbabilityTheory.networkCovConst`. -/
theorem networkCovConst_def (cardS : ℕ) (T qMax cIn cOut : ℝ) :
    networkCovConst cardS T qMax cIn cOut =
      (1 + T * ((cardS : ℝ) * qMax * (1 + cIn))) *
        Real.exp (T * ((cardS : ℝ) * qMax * (cIn + cOut))) := by
  unfold networkCovConst; rfl

/-- `ProbabilityTheory.networkCovConst` is nonnegative for nonnegative `T`, `qMax`, and `cIn`. -/
theorem networkCovConst_nonneg (cardS : ℕ) {T qMax cIn : ℝ} (cOut : ℝ)
    (hT : 0 ≤ T) (hqMax : 0 ≤ qMax) (hcIn : 0 ≤ cIn) :
    0 ≤ networkCovConst cardS T qMax cIn cOut := by
  rw [networkCovConst_def]
  positivity

/-- **Time-`t` covariance bound under product initial conditions**: for `t ∈ [0, T]` and observables
`f g : (V → S) → ℝ` with weighted Hamming Lipschitz weights `vF` and `vG` (`0 ≤ vG i ≤ gMax`),
`|Cov_{ν_t}(f, g)| ≤ networkCovConst |S| T qMax cIn cOut * gMax * ∑ i, vF i`. -/
theorem abs_cov_networkCTMCLaw_productInitDist_le {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    {B : Matrix V V ℝ} (hB : ∀ i j : V, 0 ≤ B i j)
    {qSelf : S → S → ℝ} {qPair : S → S → S → ℝ} {T qMax cIn cOut : ℝ}
    (hqMax : 0 ≤ qMax) (hcIn : 0 ≤ cIn) (hcOut : 0 ≤ cOut)
    (hqS : ∀ s s' : S, s ≠ s' → 0 ≤ qSelf s s' ∧ qSelf s s' ≤ qMax)
    (hqP : ∀ sTil s s' : S, s ≠ s' → 0 ≤ qPair sTil s s' ∧ qPair sTil s s' ≤ qMax)
    (hB_in : ∀ i : V, ∑ j : V, B i j ≤ cIn)
    (hB_out : ∀ j : V, ∑ i : V, B i j ≤ cOut)
    {p₀ : V → S → ℝ} (hp₀ : ∀ i : V, IsProbDist (p₀ i))
    {f g : (V → S) → ℝ} {vF vG : V → ℝ} {gMax : ℝ}
    (hvF : ∀ i : V, 0 ≤ vF i) (hvG : ∀ i : V, 0 ≤ vG i) (hgMax : 0 ≤ gMax)
    (hvG_le : ∀ i : V, vG i ≤ gMax)
    (hf : ∀ η ζ : V → S, |f η - f ζ| ≤ weightedHammingDist vF (η, ζ))
    (hg : ∀ η ζ : V → S, |g η - g ζ| ≤ weightedHammingDist vG (η, ζ))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    let νt := networkCTMCLaw B qSelf qPair (productInitDist p₀) t
    |(∑ ξ : V → S, νt ξ * (f ξ * g ξ)) -
      (∑ ξ : V → S, νt ξ * f ξ) * (∑ ξ : V → S, νt ξ * g ξ)| ≤
      networkCovConst (Fintype.card S) T qMax cIn cOut * gMax * ∑ i : V, vF i := by
  intro νt
  set ν₀ := productInitDist p₀
  set Q := networkGenerator B qSelf qPair
  set Ptf := NormedSpace.exp (t • Q) *ᵥ f
  set Ptg := NormedSpace.exp (t • Q) *ᵥ g
  set M : Matrix V V ℝ := ((Fintype.card S : ℝ) * qMax) • B
  set uF := vF ᵥ* NormedSpace.exp (t • M)
  set uG := vG ᵥ* NormedSpace.exp (t • M)
  have hM_nn : M.IsEntrywiseNonneg := fun i j ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hqMax) (hB i j)
  have huF_nn : ∀ k : V, 0 ≤ uF k := fun k ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hvF i) ((hM_nn.smul ht.1).exp i k)
  have huG_nn : ∀ k : V, 0 ≤ uG k := fun k ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hvG i) ((hM_nn.smul ht.1).exp i k)
  have hPtf_upd : ∀ η : V → S, ∀ k : V, ∀ u : S, |Ptf (Function.update η k u) - Ptf η| ≤ uF k :=
    fun η k u ↦ abs_exp_networkGenerator_mulVec_update_sub_le hB
      (fun s₁ s₂ hne ↦ (hqS s₁ s₂ hne).1) hqMax hqP hvF hf ht.1 η k u
  have hPtg_upd : ∀ η : V → S, ∀ k : V, ∀ u : S, |Ptg (Function.update η k u) - Ptg η| ≤ uG k :=
    fun η k u ↦ abs_exp_networkGenerator_mulVec_update_sub_le hB
      (fun s₁ s₂ hne ↦ (hqS s₁ s₂ hne).1) hqMax hqP hvG hg ht.1 η k u
  have hinit_cov :
      |(∑ ξ : V → S, ν₀ ξ * (Ptf ξ * Ptg ξ)) -
        (∑ ξ : V → S, ν₀ ξ * Ptf ξ) * (∑ ξ : V → S, ν₀ ξ * Ptg ξ)| ≤
      Real.exp (T * ((Fintype.card S : ℝ) * qMax * (cIn + cOut))) * gMax * ∑ i : V, vF i := by
    have hrow_M : ∀ i : V, ∑ k : V, M i k ≤ (Fintype.card S : ℝ) * qMax * cIn := fun i ↦ by
      simp only [M, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hB_in i) (mul_nonneg (Nat.cast_nonneg _) hqMax)
    have hcol_M : ∀ j : V, ∑ i : V, M i j ≤ (Fintype.card S : ℝ) * qMax * cOut := fun j ↦ by
      simp only [M, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hB_out j) (mul_nonneg (Nat.cast_nonneg _) hqMax)
    have h1 := (abs_cov_productInitDist_le hp₀ huF_nn huG_nn hPtf_upd hPtg_upd).trans
      (sum_vecMul_exp_smul_mul_le hM_nn hrow_M hcol_M hvF hgMax hvG_le ht.1)
    have hexp_le :
        Real.exp (t * ((Fintype.card S : ℝ) * qMax * cIn + (Fintype.card S : ℝ) * qMax * cOut)) ≤
        Real.exp (T * ((Fintype.card S : ℝ) * qMax * (cIn + cOut))) := by
      refine Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ (Fintype.card S : ℝ) * qMax * (cIn + cOut) := by positivity
      calc t * ((Fintype.card S : ℝ) * qMax * cIn + (Fintype.card S : ℝ) * qMax * cOut)
          = t * ((Fintype.card S : ℝ) * qMax * (cIn + cOut)) := by ring
        _ ≤ T * ((Fintype.card S : ℝ) * qMax * (cIn + cOut)) :=
            mul_le_mul_of_nonneg_right ht.2 hnn
    refine h1.trans ?_
    have hfac : 0 ≤ gMax * ∑ i : V, vF i :=
      mul_nonneg hgMax (Finset.sum_nonneg fun i _ ↦ hvF i)
    have hm := mul_le_mul_of_nonneg_right hexp_le hfac
    linarith
  have hdyn := abs_cov_networkCTMCLaw_sub_init_le hB hqMax hcIn hcOut hqS hqP hB_in hB_out
    (isProbDist_productInitDist hp₀) hvF hvG hgMax hvG_le hf hg ht.1
  have hdyn_T :
      t * ((Fintype.card S : ℝ) * qMax * (1 + cIn)) *
          Real.exp (t * ((Fintype.card S : ℝ) * qMax * (cIn + cOut))) *
          gMax * (∑ i : V, vF i) ≤
      T * ((Fintype.card S : ℝ) * qMax * (1 + cIn)) *
          Real.exp (T * ((Fintype.card S : ℝ) * qMax * (cIn + cOut))) *
          gMax * (∑ i : V, vF i) := by
    have hvF_sum_nn : 0 ≤ ∑ i : V, vF i := Finset.sum_nonneg fun i _ ↦ hvF i
    have hT : 0 ≤ T := ht.1.trans ht.2
    have ht_fac : t * ((Fintype.card S : ℝ) * qMax * (1 + cIn)) ≤
        T * ((Fintype.card S : ℝ) * qMax * (1 + cIn)) :=
      mul_le_mul_of_nonneg_right ht.2 (by positivity)
    have hexp_fac : Real.exp (t * ((Fintype.card S : ℝ) * qMax * (cIn + cOut))) ≤
        Real.exp (T * ((Fintype.card S : ℝ) * qMax * (cIn + cOut))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 (by positivity))
    have hprod12 : t * ((Fintype.card S : ℝ) * qMax * (1 + cIn)) *
          Real.exp (t * ((Fintype.card S : ℝ) * qMax * (cIn + cOut))) ≤
        T * ((Fintype.card S : ℝ) * qMax * (1 + cIn)) *
          Real.exp (T * ((Fintype.card S : ℝ) * qMax * (cIn + cOut))) :=
      mul_le_mul ht_fac hexp_fac (Real.exp_pos _).le (by positivity)
    have hfac2 : 0 ≤ gMax * ∑ i : V, vF i := mul_nonneg hgMax hvF_sum_nn
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hprod12 hfac2
  set covT := (∑ ξ : V → S, νt ξ * (f ξ * g ξ)) -
    (∑ ξ : V → S, νt ξ * f ξ) * (∑ ξ : V → S, νt ξ * g ξ)
  set cov0 := (∑ ξ : V → S, ν₀ ξ * (Ptf ξ * Ptg ξ)) -
    (∑ ξ : V → S, ν₀ ξ * Ptf ξ) * (∑ ξ : V → S, ν₀ ξ * Ptg ξ)
  calc |covT|
      = |(covT - cov0) + cov0| := by ring_nf
    _ ≤ |covT - cov0| + |cov0| := abs_add_le _ _
    _ ≤ T * ((Fintype.card S : ℝ) * qMax * (1 + cIn)) *
          Real.exp (T * ((Fintype.card S : ℝ) * qMax * (cIn + cOut))) *
          gMax * (∑ i : V, vF i) +
        Real.exp (T * ((Fintype.card S : ℝ) * qMax * (cIn + cOut))) *
          gMax * (∑ i : V, vF i) := add_le_add (hdyn.trans hdyn_T) hinit_cov
    _ = networkCovConst (Fintype.card S) T qMax cIn cOut * gMax * ∑ i : V, vF i := by
        rw [networkCovConst_def]; ring

private lemma abs_siteStateIndicator_sub_le {V S : Type*} [DecidableEq S]
    (i : V) (s : S) (η ζ : V → S) :
    |siteStateIndicator i s η - siteStateIndicator i s ζ| ≤
      if η i = ζ i then 0 else 1 := by
  simp only [siteStateIndicator_apply]
  by_cases h : η i = ζ i
  · simp [h]
  · simp only [h, ↓reduceIte]
    by_cases h1 : η i = s <;> by_cases h2 : ζ i = s <;> simp [h1, h2]

/-- **Unconditional `O(1 / |I|)` block-average variance bound** for network interacting particle
systems started from `productInitDist p₀`: for every nonempty vertex subset `I ⊆ V`, state `s : S`,
and `t ∈ [0, T]`, the variance of `|I|⁻¹ ∑_{i ∈ I} 1_{ξ_i(t) = s}` is at most
`networkCovConst |S| T qMax cIn cOut / |I|`. -/
theorem networkCTMCLaw_block_var_le {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    {B : Matrix V V ℝ} (hB : ∀ i j : V, 0 ≤ B i j)
    {qSelf : S → S → ℝ} {qPair : S → S → S → ℝ} {T qMax cIn cOut : ℝ}
    (hqMax : 0 ≤ qMax) (hcIn : 0 ≤ cIn) (hcOut : 0 ≤ cOut)
    (hqS : ∀ s s' : S, s ≠ s' → 0 ≤ qSelf s s' ∧ qSelf s s' ≤ qMax)
    (hqP : ∀ sTil s s' : S, s ≠ s' → 0 ≤ qPair sTil s s' ∧ qPair sTil s s' ≤ qMax)
    (hB_in : ∀ i : V, ∑ j : V, B i j ≤ cIn)
    (hB_out : ∀ j : V, ∑ i : V, B i j ≤ cOut)
    {p₀ : V → S → ℝ} (hp₀ : ∀ i : V, IsProbDist (p₀ i))
    (I : Finset V) (hI : I.Nonempty) (s : S) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∑ ξ : V → S, networkCTMCLaw B qSelf qPair (productInitDist p₀) t ξ *
      ((I.card : ℝ)⁻¹ * ∑ i ∈ I, siteStateIndicator i s ξ -
        (I.card : ℝ)⁻¹ *
          ∑ i ∈ I, marginalExpectation B qSelf qPair (productInitDist p₀) i s t) ^ 2 ≤
      networkCovConst (Fintype.card S) T qMax cIn cOut / (I.card : ℝ) := by
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  set νt := networkCTMCLaw B qSelf qPair (productInitDist p₀) t
  have hνt_prob : IsProbDist νt :=
    isProbDist_networkCTMCLaw hB (fun s₁ s₂ hne ↦ (hqS s₁ s₂ hne).1)
      (fun u s₁ s₂ hne ↦ (hqP u s₁ s₂ hne).1) (isProbDist_productInitDist hp₀) ht.1
  let f : (V → S) → ℝ := fun ξ ↦ (I.card : ℝ)⁻¹ * ∑ i ∈ I, siteStateIndicator i s ξ
  let μf : ℝ := (I.card : ℝ)⁻¹ *
    ∑ i ∈ I, marginalExpectation B qSelf qPair (productInitDist p₀) i s t
  have hEf : ∑ ξ : V → S, νt ξ * f ξ = μf := by
    calc ∑ ξ : V → S, νt ξ * f ξ
        = ∑ ξ : V → S, (I.card : ℝ)⁻¹ * ∑ i ∈ I, νt ξ * siteStateIndicator i s ξ :=
          Finset.sum_congr rfl fun ξ _ ↦ by
            dsimp only [f]; rw [← mul_assoc, mul_comm (νt ξ), mul_assoc, Finset.mul_sum]
      _ = (I.card : ℝ)⁻¹ * ∑ i ∈ I, ∑ ξ : V → S, νt ξ * siteStateIndicator i s ξ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = μf := by simp only [μf, marginalExpectation_def, νt]
  have hvar_eq : ∑ ξ : V → S, νt ξ * (f ξ - μf) ^ 2 =
      (∑ ξ : V → S, νt ξ * (f ξ * f ξ)) -
        (∑ ξ : V → S, νt ξ * f ξ) * (∑ ξ : V → S, νt ξ * f ξ) := by
    have hpt : ∀ ξ : V → S, νt ξ * (f ξ - μf) ^ 2 =
        νt ξ * (f ξ * f ξ) - 2 * μf * (νt ξ * f ξ) + νt ξ * μf ^ 2 := fun ξ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hEf, hνt_prob.sum_eq_one]
    ring
  let vF : V → ℝ := fun i ↦ if i ∈ I then (I.card : ℝ)⁻¹ else 0
  have hvF_nn : ∀ i : V, 0 ≤ vF i := fun i ↦ by dsimp [vF]; split_ifs <;> positivity
  have hvF_le : ∀ i : V, vF i ≤ (I.card : ℝ)⁻¹ := fun i ↦ by
    dsimp [vF]; split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr hI_pos.le]
  have hvF_sum : ∑ i : V, vF i = 1 := by
    simp only [vF, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hI_pos.ne']
  have hf_lip : ∀ η ζ : V → S, |f η - f ζ| ≤ weightedHammingDist vF (η, ζ) := fun η ζ ↦ by
    simp only [f, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hI_pos)]
    calc (I.card : ℝ)⁻¹ * |∑ i ∈ I, (siteStateIndicator i s η - siteStateIndicator i s ζ)|
        ≤ (I.card : ℝ)⁻¹ * ∑ i ∈ I, |siteStateIndicator i s η - siteStateIndicator i s ζ| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hI_pos.le)
      _ ≤ (I.card : ℝ)⁻¹ * ∑ i ∈ I, (if η i = ζ i then 0 else 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            abs_siteStateIndicator_sub_le i s η ζ) (inv_nonneg.mpr hI_pos.le)
      _ = weightedHammingDist vF (η, ζ) := by
          rw [Finset.mul_sum, weightedHammingDist_apply]
          simp only [vF, ite_mul, zero_mul]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext i; simp
  have hcov := abs_cov_networkCTMCLaw_productInitDist_le hB hqMax hcIn hcOut hqS hqP hB_in hB_out
    hp₀ hvF_nn hvF_nn (inv_nonneg.mpr hI_pos.le) hvF_le hf_lip hf_lip ht
  change ∑ ξ : V → S, νt ξ * (f ξ - μf) ^ 2 ≤ _
  rw [hvar_eq]
  refine (le_abs_self _).trans (hcov.trans_eq ?_)
  rw [hvF_sum, mul_one, div_eq_mul_inv]

end CovarianceAndBlockVariance

/-! ### 3. Unconditional `O(bMax)` NIMFA Accuracy and Block `L²` Decomposition -/

section NimfaAccuracy

/-- Explicit positive `L^∞` Lipschitz growth rate for `nimfaField` on `[0, 1]^{V × S}`. -/
noncomputable def nimfaSupLipConst (cardS : ℕ) (qMax cIn : ℝ) : ℝ :=
  1 + (cardS : ℝ) ^ 2 * qMax + 2 * (cardS : ℝ) ^ 3 * qMax * cIn

/-- Definitional unfolding of `ProbabilityTheory.nimfaSupLipConst`. -/
theorem nimfaSupLipConst_def (cardS : ℕ) (qMax cIn : ℝ) :
    nimfaSupLipConst cardS qMax cIn =
      1 + (cardS : ℝ) ^ 2 * qMax + 2 * (cardS : ℝ) ^ 3 * qMax * cIn := by
  unfold nimfaSupLipConst; rfl

/-- Explicit prefactor for single-site NIMFA approximation accuracy on `[0, T]`, depending only on
`|S|`, `T`, `qMax`, `cIn`, and `cOut` (independent of `|V|`). -/
noncomputable def networkNimfaConst (cardS : ℕ) (T qMax cIn cOut : ℝ) : ℝ :=
  (cardS : ℝ) ^ 3 * qMax * networkCovConst cardS T qMax cIn cOut *
    Real.exp (nimfaSupLipConst cardS qMax cIn * T)

/-- Definitional unfolding of `ProbabilityTheory.networkNimfaConst`. -/
theorem networkNimfaConst_def (cardS : ℕ) (T qMax cIn cOut : ℝ) :
    networkNimfaConst cardS T qMax cIn cOut =
      (cardS : ℝ) ^ 3 * qMax * networkCovConst cardS T qMax cIn cOut *
        Real.exp (nimfaSupLipConst cardS qMax cIn * T) := by
  unfold networkNimfaConst; rfl

/-- `ProbabilityTheory.networkNimfaConst` is nonnegative for nonnegative `T`, `qMax`, and `cIn`. -/
theorem networkNimfaConst_nonneg (cardS : ℕ) {T qMax cIn : ℝ} (cOut : ℝ)
    (hT : 0 ≤ T) (hqMax : 0 ≤ qMax) (hcIn : 0 ≤ cIn) :
    0 ≤ networkNimfaConst cardS T qMax cIn cOut := by
  rw [networkNimfaConst_def]
  have hc := networkCovConst_nonneg cardS cOut hT hqMax hcIn
  positivity

private lemma abs_diagZeroSelfRate_le {S : Type*} [Fintype S] [DecidableEq S]
    {qSelf : S → S → ℝ} {qMax : ℝ} (hqMax : 0 ≤ qMax)
    (hqS : ∀ s s' : S, s ≠ s' → 0 ≤ qSelf s s' ∧ qSelf s s' ≤ qMax) (s' s : S) :
    |diagZeroSelfRate qSelf s' s| ≤ (Fintype.card S : ℝ) * qMax := by
  have hcard : (1 : ℝ) ≤ (Fintype.card S : ℝ) :=
    Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨s⟩)
  by_cases h : s' = s
  · subst h
    rw [diagZeroSelfRate_diag, abs_neg]
    calc |∑ u ∈ Finset.univ.erase s', qSelf s' u|
        ≤ ∑ u ∈ Finset.univ.erase s', |qSelf s' u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ Finset.univ.erase s', qMax := Finset.sum_le_sum fun u hu ↦ by
          have hne := (Finset.ne_of_mem_erase hu).symm
          rw [abs_of_nonneg (hqS s' u hne).1]; exact (hqS s' u hne).2
      _ = ((Finset.univ.erase s').card : ℝ) * qMax := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card S : ℝ) * qMax :=
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr ((Finset.card_erase_le).trans (by simp))) hqMax
  · rw [diagZeroSelfRate_of_ne qSelf h, abs_of_nonneg (hqS s' s h).1]
    exact (hqS s' s h).2.trans (by nlinarith)

private lemma abs_diagZeroPairRate_le {S : Type*} [Fintype S] [DecidableEq S]
    {qPair : S → S → S → ℝ} {qMax : ℝ} (hqMax : 0 ≤ qMax)
    (hqP : ∀ sTil s s' : S, s ≠ s' → 0 ≤ qPair sTil s s' ∧ qPair sTil s s' ≤ qMax)
    (sTil s' s : S) :
    |diagZeroPairRate qPair sTil s' s| ≤ (Fintype.card S : ℝ) * qMax := by
  have hcard : (1 : ℝ) ≤ (Fintype.card S : ℝ) :=
    Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨s⟩)
  by_cases h : s' = s
  · subst h
    simp only [diagZeroPairRate_def, ↓reduceIte, abs_neg]
    calc |∑ u ∈ Finset.univ.erase s', qPair sTil s' u|
        ≤ ∑ u ∈ Finset.univ.erase s', |qPair sTil s' u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ Finset.univ.erase s', qMax := Finset.sum_le_sum fun u hu ↦ by
          have hne := (Finset.ne_of_mem_erase hu).symm
          rw [abs_of_nonneg (hqP sTil s' u hne).1]; exact (hqP sTil s' u hne).2
      _ = ((Finset.univ.erase s').card : ℝ) * qMax := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card S : ℝ) * qMax :=
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr ((Finset.card_erase_le).trans (by simp))) hqMax
  · rw [diagZeroPairRate_of_ne qPair sTil h, abs_of_nonneg (hqP sTil s' s h).1]
    exact (hqP sTil s' s h).2.trans (by nlinarith)

/-- **Unconditional `O(bMax)` single-site NIMFA accuracy bound** for network interacting particle
systems started from `productInitDist p₀`: for pairwise interaction weights `0 ≤ B i j ≤ bMax` with
row sums `≤ cIn` and column sums `≤ cOut`, any solution `z` of the NIMFA ODE on `[0, T]` starting
at `z 0 (i, s) = p₀ i s` stays within `networkNimfaConst |S| T qMax cIn cOut * bMax` of the exact
single-site marginal probability `marginalExpectation B qSelf qPair (productInitDist p₀) i s t`. -/
theorem abs_marginalExpectation_sub_nimfa_le {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    {B : Matrix V V ℝ} {bMax : ℝ} (hbMax : 0 ≤ bMax)
    (hB : ∀ i j : V, 0 ≤ B i j ∧ B i j ≤ bMax)
    {qSelf : S → S → ℝ} {qPair : S → S → S → ℝ} {T qMax cIn cOut : ℝ}
    (hqMax : 0 ≤ qMax) (hcIn : 0 ≤ cIn) (hcOut : 0 ≤ cOut)
    (hqS : ∀ s s' : S, s ≠ s' → 0 ≤ qSelf s s' ∧ qSelf s s' ≤ qMax)
    (hqP : ∀ sTil s s' : S, s ≠ s' → 0 ≤ qPair sTil s s' ∧ qPair sTil s s' ≤ qMax)
    (hB_in : ∀ i : V, ∑ j : V, B i j ≤ cIn)
    (hB_out : ∀ j : V, ∑ i : V, B i j ≤ cOut)
    {p₀ : V → S → ℝ} (hp₀ : ∀ i : V, IsProbDist (p₀ i))
    (z : ℝ → (V × S) → ℝ)
    (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hz_0 : ∀ i : V, ∀ s : S, z 0 (i, s) = p₀ i s)
    (hz_box : ∀ t ∈ Set.Icc 0 T, ∀ i : V, ∀ s : S, 0 ≤ z t (i, s) ∧ z t (i, s) ≤ 1)
    (hz_deriv : ∀ t ∈ Set.Ioo 0 T, ∀ i : V, ∀ s : S,
      HasDerivAt (fun u ↦ z u (i, s)) (nimfaField B qSelf qPair (z t) (i, s)) t)
    (i : V) (s : S) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |marginalExpectation B qSelf qPair (productInitDist p₀) i s t - z t (i, s)| ≤
      networkNimfaConst (Fintype.card S) T qMax cIn cOut * bMax := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  set ν₀ := productInitDist p₀
  let m : ℝ → (V × S) → ℝ := fun r p ↦ marginalExpectation B qSelf qPair ν₀ p.1 p.2 r
  let kolm : ℝ → (V × S) → ℝ := fun r p ↦
    ∑ s' : S, diagZeroSelfRate qSelf s' p.2 * m r (p.1, s') +
      ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' p.2 *
        ∑ j : V, B p.1 j * pairExpectation B qSelf qPair ν₀ p.1 s' j sTil r
  let boxSet : Set ((V × S) → ℝ) := {u | ∀ p : V × S, 0 ≤ u p ∧ u p ≤ 1}
  set L := nimfaSupLipConst (Fintype.card S) qMax cIn
  set δ := (Fintype.card S : ℝ) ^ 3 * qMax *
    networkCovConst (Fintype.card S) T qMax cIn cOut * bMax
  have hL_ge_one : 1 ≤ L := by
    dsimp only [L]
    rw [nimfaSupLipConst_def]
    have : 0 ≤ (Fintype.card S : ℝ) ^ 2 * qMax + 2 * (Fintype.card S : ℝ) ^ 3 * qMax * cIn := by
      positivity
    linarith
  have hδ_nn : 0 ≤ δ := by
    have hc := networkCovConst_nonneg (Fintype.card S) cOut hT hqMax hcIn
    positivity
  have hm_cont : ContinuousOn m (Set.Icc 0 T) :=
    continuousOn_pi.mpr fun p r _ ↦
      (hasDerivAt_marginalExpectation B qSelf qPair ν₀ p.1 p.2 r).continuousAt.continuousWithinAt
  have hm_deriv : ∀ r ∈ Set.Ioo 0 T, HasDerivAt m (kolm r) r := fun r _ ↦
    hasDerivAt_pi.mpr fun p ↦ hasDerivAt_marginalExpectation B qSelf qPair ν₀ p.1 p.2 r
  have hz_deriv_pi : ∀ r ∈ Set.Ioo 0 T, HasDerivAt z (nimfaField B qSelf qPair (z r)) r :=
    fun r hr ↦ hasDerivAt_pi.mpr fun p ↦ hz_deriv r hr p.1 p.2
  have hm_box : ∀ r ∈ Set.Ioo 0 T, m r ∈ boxSet := fun r hr p ↦ by
    have hνr : IsProbDist (networkCTMCLaw B qSelf qPair ν₀ r) :=
      isProbDist_networkCTMCLaw (fun a b ↦ (hB a b).1) (fun s₁ s₂ hne ↦ (hqS s₁ s₂ hne).1)
        (fun u s₁ s₂ hne ↦ (hqP u s₁ s₂ hne).1) (isProbDist_productInitDist hp₀) hr.1.le
    dsimp only [m]
    rw [marginalExpectation_def]
    refine ⟨Finset.sum_nonneg fun ξ _ ↦ mul_nonneg (hνr.nonneg ξ)
      (by simp only [siteStateIndicator_apply]; split_ifs <;> norm_num), ?_⟩
    calc ∑ ξ : V → S, networkCTMCLaw B qSelf qPair ν₀ r ξ * siteStateIndicator p.1 p.2 ξ
        ≤ ∑ ξ : V → S, networkCTMCLaw B qSelf qPair ν₀ r ξ * 1 := Finset.sum_le_sum fun ξ _ ↦
          mul_le_mul_of_nonneg_left
            (by simp only [siteStateIndicator_apply]; split_ifs <;> norm_num) (hνr.nonneg ξ)
      _ = 1 := by simp [hνr.sum_eq_one]
  have hz_box_ioo : ∀ r ∈ Set.Ioo 0 T, z r ∈ boxSet :=
    fun r hr p ↦ hz_box r (Set.Ioo_subset_Icc_self hr) p.1 p.2
  have hv₁_lip : ∀ r ∈ Set.Ioo 0 T, ∀ u ∈ boxSet, ∀ w ∈ boxSet,
      ‖nimfaField B qSelf qPair u - nimfaField B qSelf qPair w‖ ≤ L * ‖u - w‖ := by
    intro _ _ u hu w hw
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg _))).mpr fun p ↦ ?_
    rw [Real.norm_eq_abs, Pi.sub_apply]
    have hcoord (q : V × S) : |u q - w q| ≤ ‖u - w‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (u - w) q
    have hu_abs (q : V × S) : |u q| ≤ 1 := abs_le.mpr ⟨by linarith [(hu q).1], (hu q).2⟩
    have hw_abs (q : V × S) : |w q| ≤ 1 := abs_le.mpr ⟨by linarith [(hw q).1], (hw q).2⟩
    simp only [nimfaField_apply]
    have hsplit :
        (∑ s' : S, diagZeroSelfRate qSelf s' p.2 * u (p.1, s') +
            ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' p.2 *
              u (p.1, s') * ∑ j : V, B p.1 j * u (j, sTil)) -
          (∑ s' : S, diagZeroSelfRate qSelf s' p.2 * w (p.1, s') +
            ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' p.2 *
              w (p.1, s') * ∑ j : V, B p.1 j * w (j, sTil)) =
        (∑ s' : S, diagZeroSelfRate qSelf s' p.2 * (u (p.1, s') - w (p.1, s'))) +
          ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' p.2 *
            (u (p.1, s') * ∑ j : V, B p.1 j * (u (j, sTil) - w (j, sTil)) +
              (u (p.1, s') - w (p.1, s')) * ∑ j : V, B p.1 j * w (j, sTil)) := by
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun s' _ ↦ by ring
      · refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun sTil _ ↦ ?_
        have hj : ∑ j : V, B p.1 j * (u (j, sTil) - w (j, sTil)) =
            (∑ j : V, B p.1 j * u (j, sTil)) - ∑ j : V, B p.1 j * w (j, sTil) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
        rw [hj]
        ring
    rw [hsplit]
    have hself_bd :
        |∑ s' : S, diagZeroSelfRate qSelf s' p.2 * (u (p.1, s') - w (p.1, s'))| ≤
          ((Fintype.card S : ℝ) ^ 2 * qMax) * ‖u - w‖ := by
      calc |∑ s' : S, diagZeroSelfRate qSelf s' p.2 * (u (p.1, s') - w (p.1, s'))|
          ≤ ∑ s' : S, |diagZeroSelfRate qSelf s' p.2 * (u (p.1, s') - w (p.1, s'))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s' : S, ((Fintype.card S : ℝ) * qMax) * ‖u - w‖ := Finset.sum_le_sum fun s' _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (abs_diagZeroSelfRate_le hqMax hqS s' p.2) (hcoord (p.1, s'))
              (abs_nonneg _) (by positivity)
        _ = ((Fintype.card S : ℝ) ^ 2 * qMax) * ‖u - w‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hpair_bd :
        |∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' p.2 *
            (u (p.1, s') * ∑ j : V, B p.1 j * (u (j, sTil) - w (j, sTil)) +
              (u (p.1, s') - w (p.1, s')) * ∑ j : V, B p.1 j * w (j, sTil))| ≤
          (2 * (Fintype.card S : ℝ) ^ 3 * qMax * cIn) * ‖u - w‖ := by
      have hquad (s' sTil : S) :
          |u (p.1, s') * ∑ j : V, B p.1 j * (u (j, sTil) - w (j, sTil)) +
              (u (p.1, s') - w (p.1, s')) * ∑ j : V, B p.1 j * w (j, sTil)| ≤
            2 * cIn * ‖u - w‖ := by
        have h1 : |u (p.1, s') * ∑ j : V, B p.1 j * (u (j, sTil) - w (j, sTil))| ≤
            cIn * ‖u - w‖ := by
          rw [abs_mul]
          calc |u (p.1, s')| * |∑ j : V, B p.1 j * (u (j, sTil) - w (j, sTil))|
              ≤ 1 * ∑ j : V, |B p.1 j * (u (j, sTil) - w (j, sTil))| :=
                mul_le_mul (hu_abs _) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
            _ ≤ ∑ j : V, B p.1 j * ‖u - w‖ := by
                rw [one_mul]
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul, abs_of_nonneg (hB p.1 j).1]
                exact mul_le_mul_of_nonneg_left (hcoord (j, sTil)) (hB p.1 j).1
            _ = (∑ j : V, B p.1 j) * ‖u - w‖ := (Finset.sum_mul ..).symm
            _ ≤ cIn * ‖u - w‖ := mul_le_mul_of_nonneg_right (hB_in p.1) (norm_nonneg _)
        have h2 : |(u (p.1, s') - w (p.1, s')) * ∑ j : V, B p.1 j * w (j, sTil)| ≤
            cIn * ‖u - w‖ := by
          rw [abs_mul]
          calc |u (p.1, s') - w (p.1, s')| * |∑ j : V, B p.1 j * w (j, sTil)|
              ≤ ‖u - w‖ * ∑ j : V, |B p.1 j * w (j, sTil)| :=
                mul_le_mul (hcoord _) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (norm_nonneg _)
            _ ≤ ‖u - w‖ * ∑ j : V, B p.1 j * 1 := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (norm_nonneg _)
                rw [abs_mul, abs_of_nonneg (hB p.1 j).1]
                exact mul_le_mul_of_nonneg_left (hw_abs _) (hB p.1 j).1
            _ = ‖u - w‖ * ∑ j : V, B p.1 j := by simp
            _ ≤ cIn * ‖u - w‖ := by
                rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hB_in p.1) (norm_nonneg _)
        exact (abs_add_le _ _).trans (by linarith)
      calc |∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' p.2 *
              (u (p.1, s') * ∑ j : V, B p.1 j * (u (j, sTil) - w (j, sTil)) +
                (u (p.1, s') - w (p.1, s')) * ∑ j : V, B p.1 j * w (j, sTil))|
          ≤ ∑ s' : S, |∑ sTil : S, diagZeroPairRate qPair sTil s' p.2 *
              (u (p.1, s') * ∑ j : V, B p.1 j * (u (j, sTil) - w (j, sTil)) +
                (u (p.1, s') - w (p.1, s')) * ∑ j : V, B p.1 j * w (j, sTil))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s' : S, ∑ sTil : S, |diagZeroPairRate qPair sTil s' p.2 *
              (u (p.1, s') * ∑ j : V, B p.1 j * (u (j, sTil) - w (j, sTil)) +
                (u (p.1, s') - w (p.1, s')) * ∑ j : V, B p.1 j * w (j, sTil))| :=
            Finset.sum_le_sum fun s' _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s' : S, ∑ _sTil : S, (((Fintype.card S : ℝ) * qMax) * (2 * cIn * ‖u - w‖)) :=
            Finset.sum_le_sum fun s' _ ↦ Finset.sum_le_sum fun sTil _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (abs_diagZeroPairRate_le hqMax hqP sTil s' p.2) (hquad s' sTil)
                (abs_nonneg _) (by positivity)
        _ = (2 * (Fintype.card S : ℝ) ^ 3 * qMax * cIn) * ‖u - w‖ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    calc |(∑ s' : S, diagZeroSelfRate qSelf s' p.2 * (u (p.1, s') - w (p.1, s'))) +
            ∑ s' : S, ∑ sTil : S, diagZeroPairRate qPair sTil s' p.2 *
              (u (p.1, s') * ∑ j : V, B p.1 j * (u (j, sTil) - w (j, sTil)) +
                (u (p.1, s') - w (p.1, s')) * ∑ j : V, B p.1 j * w (j, sTil))|
        ≤ ((Fintype.card S : ℝ) ^ 2 * qMax) * ‖u - w‖ +
            (2 * (Fintype.card S : ℝ) ^ 3 * qMax * cIn) * ‖u - w‖ :=
          (abs_add_le _ _).trans (add_le_add hself_bd hpair_bd)
      _ ≤ L * ‖u - w‖ := by
          have : 0 ≤ ‖u - w‖ := norm_nonneg _
          dsimp only [L]; rw [nimfaSupLipConst_def]; nlinarith
  have hpert : ∀ r ∈ Set.Ioo 0 T, ‖nimfaField B qSelf qPair (m r) - kolm r‖ ≤ δ := by
    intro r hr
    refine (pi_norm_le_iff_of_nonneg hδ_nn).mpr fun p ↦ ?_
    rw [Real.norm_eq_abs, Pi.sub_apply]
    simp only [nimfaField_apply, kolm, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have hcov_pair (s' sTil : S) :
        |m r (p.1, s') * (∑ j : V, B p.1 j * m r (j, sTil)) -
            ∑ j : V, B p.1 j * pairExpectation B qSelf qPair ν₀ p.1 s' j sTil r| ≤
          networkCovConst (Fintype.card S) T qMax cIn cOut * bMax := by
      set νr := networkCTMCLaw B qSelf qPair ν₀ r
      let f : (V → S) → ℝ := siteStateIndicator p.1 s'
      let g : (V → S) → ℝ := fun ξ ↦ ∑ j : V, B p.1 j * siteStateIndicator j sTil ξ
      let vF : V → ℝ := fun k ↦ if k = p.1 then 1 else 0
      let vG : V → ℝ := fun k ↦ B p.1 k
      have hf_lip : ∀ η ζ : V → S, |f η - f ζ| ≤ weightedHammingDist vF (η, ζ) := fun η ζ ↦ by
        rw [weightedHammingDist_apply, Finset.sum_eq_single p.1]
        · simp only [vF, ↓reduceIte, one_mul]; exact abs_siteStateIndicator_sub_le p.1 s' η ζ
        · intro k _ hk; simp [vF, hk]
        · intro hp1; exact (hp1 (Finset.mem_univ p.1)).elim
      have hg_lip : ∀ η ζ : V → S, |g η - g ζ| ≤ weightedHammingDist vG (η, ζ) := fun η ζ ↦ by
        simp only [g, ← Finset.sum_sub_distrib, ← mul_sub, weightedHammingDist_apply, vG]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hB p.1 k).1]
        exact mul_le_mul_of_nonneg_left (abs_siteStateIndicator_sub_le k sTil η ζ) (hB p.1 k).1
      have hEf : ∑ ξ : V → S, νr ξ * f ξ = m r (p.1, s') := by
        simp only [f, m, marginalExpectation_def, νr]
      have hEg : ∑ ξ : V → S, νr ξ * g ξ = ∑ j : V, B p.1 j * m r (j, sTil) := by
        simp only [g, m, marginalExpectation_def, νr, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ξ _ ↦ by ring
      have hEfg : ∑ ξ : V → S, νr ξ * (f ξ * g ξ) =
          ∑ j : V, B p.1 j * pairExpectation B qSelf qPair ν₀ p.1 s' j sTil r := by
        simp only [f, g, pairExpectation_def, νr, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ξ _ ↦ by ring
      rw [abs_sub_comm, ← hEf, ← hEg, ← hEfg]
      have hbd := abs_cov_networkCTMCLaw_productInitDist_le (fun a b ↦ (hB a b).1)
        hqMax hcIn hcOut hqS hqP hB_in hB_out hp₀
        (fun k ↦ by dsimp [vF]; split_ifs <;> norm_num) (fun k ↦ (hB p.1 k).1) hbMax
        (fun k ↦ (hB p.1 k).2) hf_lip hg_lip (Set.Ioo_subset_Icc_self hr)
      have hvF_sum : ∑ k : V, vF k = 1 := by simp [vF]
      simpa only [hvF_sum, mul_one] using hbd
    calc |∑ s' : S, ∑ sTil : S,
            (diagZeroPairRate qPair sTil s' p.2 * m r (p.1, s') *
                (∑ j : V, B p.1 j * m r (j, sTil)) -
              diagZeroPairRate qPair sTil s' p.2 *
                ∑ j : V, B p.1 j * pairExpectation B qSelf qPair ν₀ p.1 s' j sTil r)|
        ≤ ∑ s' : S, ∑ sTil : S,
            |diagZeroPairRate qPair sTil s' p.2 *
              (m r (p.1, s') * (∑ j : V, B p.1 j * m r (j, sTil)) -
                ∑ j : V, B p.1 j * pairExpectation B qSelf qPair ν₀ p.1 s' j sTil r)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun sTil _ ↦ ?_)
          exact le_of_eq (by congr 1; ring)
      _ ≤ ∑ _s' : S, ∑ _sTil : S,
            (((Fintype.card S : ℝ) * qMax) *
              (networkCovConst (Fintype.card S) T qMax cIn cOut * bMax)) :=
          Finset.sum_le_sum fun s' _ ↦ Finset.sum_le_sum fun sTil _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (abs_diagZeroPairRate_le hqMax hqP sTil s' p.2) (hcov_pair s' sTil)
              (abs_nonneg _) (by positivity)
      _ = δ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, δ]; ring
  have hgr := ODE.norm_sol_sub_le_of_perturbed
    (v₁ := fun _ ↦ nimfaField B qSelf qPair) (v₂ := fun r _ ↦ kolm r)
    (s := fun _ ↦ boxSet) (L := L) (δ := δ)
    hz_cont hz_deriv_pi hz_box_ioo hm_cont hm_deriv hm_box hv₁_lip hpert t ht
  have hz0_eq : z 0 = m 0 := by
    ext p
    rw [hz_0 p.1 p.2]
    exact (marginalExpectation_productInitDist_zero B qSelf qPair hp₀ p.1 p.2).symm
  rw [hz0_eq, sub_self, norm_zero, sub_zero] at hgr
  have hcoord : |m t (i, s) - z t (i, s)| ≤ ‖z t - m t‖ := by
    rw [abs_sub_comm]
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (z t - m t) (i, s)
  have hL_ne : L ≠ 0 := by linarith
  have hgr_T : gronwallBound 0 L δ t ≤
      networkNimfaConst (Fintype.card S) T qMax cIn cOut * bMax := by
    have hmono : gronwallBound 0 L δ t ≤ gronwallBound 0 L δ T :=
      gronwallBound_mono (le_rfl : (0 : ℝ) ≤ 0) hδ_nn (by linarith : 0 ≤ L) ht.2
    refine hmono.trans ?_
    rw [gronwallBound_of_K_ne_0 hL_ne]
    simp only [zero_mul, zero_add]
    have hdiv : δ / L ≤ δ := div_le_self hδ_nn hL_ge_one
    have hexp_sub_nn : 0 ≤ Real.exp (L * T) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by linarith) hT))
    have hexp_sub_le : Real.exp (L * T) - 1 ≤ Real.exp (L * T) := by linarith
    calc δ / L * (Real.exp (L * T) - 1)
        ≤ δ * Real.exp (L * T) :=
          mul_le_mul hdiv hexp_sub_le hexp_sub_nn hδ_nn
      _ = networkNimfaConst (Fintype.card S) T qMax cIn cOut * bMax := by
          rw [networkNimfaConst_def]; dsimp only [δ, L]; ring
  exact hcoord.trans (hgr.trans hgr_T)

/-- **Unconditional orthogonal `L²` bias–variance bound around NIMFA**: for any finite-state
network IPS started from `productInitDist p₀`, the second moment of the empirical block average
`|I|⁻¹ ∑_{i ∈ I} 1_{ξ_i(t) = s}` around the block-averaged NIMFA trajectory
`|I|⁻¹ ∑_{i ∈ I} z t (i, s)` is at most
`networkCovConst |S| T qMax cIn cOut / |I| + (networkNimfaConst |S| T qMax cIn cOut) ^ 2 * bMax ^ 2`
uniformly for `t ∈ [0, T]`. -/
theorem networkCTMCLaw_block_mean_sq_sub_nimfa_le {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S]
    {B : Matrix V V ℝ} {bMax : ℝ} (hbMax : 0 ≤ bMax)
    (hB : ∀ i j : V, 0 ≤ B i j ∧ B i j ≤ bMax)
    {qSelf : S → S → ℝ} {qPair : S → S → S → ℝ} {T qMax cIn cOut : ℝ}
    (hqMax : 0 ≤ qMax) (hcIn : 0 ≤ cIn) (hcOut : 0 ≤ cOut)
    (hqS : ∀ s s' : S, s ≠ s' → 0 ≤ qSelf s s' ∧ qSelf s s' ≤ qMax)
    (hqP : ∀ sTil s s' : S, s ≠ s' → 0 ≤ qPair sTil s s' ∧ qPair sTil s s' ≤ qMax)
    (hB_in : ∀ i : V, ∑ j : V, B i j ≤ cIn)
    (hB_out : ∀ j : V, ∑ i : V, B i j ≤ cOut)
    {p₀ : V → S → ℝ} (hp₀ : ∀ i : V, IsProbDist (p₀ i))
    (z : ℝ → (V × S) → ℝ)
    (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hz_0 : ∀ i : V, ∀ s : S, z 0 (i, s) = p₀ i s)
    (hz_box : ∀ t ∈ Set.Icc 0 T, ∀ i : V, ∀ s : S, 0 ≤ z t (i, s) ∧ z t (i, s) ≤ 1)
    (hz_deriv : ∀ t ∈ Set.Ioo 0 T, ∀ i : V, ∀ s : S,
      HasDerivAt (fun u ↦ z u (i, s)) (nimfaField B qSelf qPair (z t) (i, s)) t)
    (I : Finset V) (hI : I.Nonempty) (s : S) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∑ ξ : V → S, networkCTMCLaw B qSelf qPair (productInitDist p₀) t ξ *
      ((I.card : ℝ)⁻¹ * ∑ i ∈ I, siteStateIndicator i s ξ -
        (I.card : ℝ)⁻¹ * ∑ i ∈ I, z t (i, s)) ^ 2 ≤
      networkCovConst (Fintype.card S) T qMax cIn cOut / (I.card : ℝ) +
        networkNimfaConst (Fintype.card S) T qMax cIn cOut ^ 2 * bMax ^ 2 := by
  set νt := networkCTMCLaw B qSelf qPair (productInitDist p₀) t
  have hνt_prob : IsProbDist νt :=
    isProbDist_networkCTMCLaw (fun i j ↦ (hB i j).1) (fun s₁ s₂ hne ↦ (hqS s₁ s₂ hne).1)
      (fun sTil s₁ s₂ hne ↦ (hqP sTil s₁ s₂ hne).1) (isProbDist_productInitDist hp₀) ht.1
  let X (ξ : V → S) : ℝ := (I.card : ℝ)⁻¹ * ∑ i ∈ I, siteStateIndicator i s ξ
  let μX : ℝ := (I.card : ℝ)⁻¹ *
    ∑ i ∈ I, marginalExpectation B qSelf qPair (productInitDist p₀) i s t
  let zBar : ℝ := (I.card : ℝ)⁻¹ * ∑ i ∈ I, z t (i, s)
  have hEX : ∑ ξ : V → S, νt ξ * X ξ = μX := by
    calc ∑ ξ : V → S, νt ξ * X ξ
        = ∑ ξ : V → S, (I.card : ℝ)⁻¹ * ∑ i ∈ I, νt ξ * siteStateIndicator i s ξ :=
          Finset.sum_congr rfl fun ξ _ ↦ by
            dsimp only [X]; rw [← mul_assoc, mul_comm (νt ξ), mul_assoc, Finset.mul_sum]
      _ = (I.card : ℝ)⁻¹ * ∑ i ∈ I, ∑ ξ : V → S, νt ξ * siteStateIndicator i s ξ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = μX := by simp only [μX, marginalExpectation_def, νt]
  have horth :
      ∑ ξ : V → S, νt ξ * (X ξ - zBar) ^ 2 =
      (∑ ξ : V → S, νt ξ * (X ξ - μX) ^ 2) + (μX - zBar) ^ 2 := by
    have hsq (ξ : V → S) :
        νt ξ * (X ξ - zBar) ^ 2 =
        νt ξ * (X ξ - μX) ^ 2 + 2 * (μX - zBar) * (νt ξ * X ξ - νt ξ * μX) +
          νt ξ * (μX - zBar) ^ 2 := by ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hEX, hνt_prob.sum_eq_one]
    ring
  set C := networkNimfaConst (Fintype.card S) T qMax cIn cOut
  have hbias : |μX - zBar| ≤ C * bMax := by
    have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
    calc |μX - zBar|
        = |(I.card : ℝ)⁻¹ * ∑ i ∈ I,
            (marginalExpectation B qSelf qPair (productInitDist p₀) i s t - z t (i, s))| := by
          simp only [μX, zBar, ← mul_sub, ← Finset.sum_sub_distrib]
      _ = (I.card : ℝ)⁻¹ * |∑ i ∈ I,
            (marginalExpectation B qSelf qPair (productInitDist p₀) i s t - z t (i, s))| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hI_pos)]
      _ ≤ (I.card : ℝ)⁻¹ * ∑ i ∈ I,
            |marginalExpectation B qSelf qPair (productInitDist p₀) i s t - z t (i, s)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hI_pos.le)
      _ ≤ (I.card : ℝ)⁻¹ * ∑ _ ∈ I, (C * bMax) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            abs_marginalExpectation_sub_nimfa_le hbMax hB hqMax hcIn hcOut hqS hqP hB_in hB_out
              hp₀ z hz_cont hz_0 hz_box hz_deriv i s ht) (inv_nonneg.mpr hI_pos.le)
      _ = C * bMax := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hI_pos.ne', one_mul]
  have hbias_sq : (μX - zBar) ^ 2 ≤ C ^ 2 * bMax ^ 2 := by
    rw [← sq_abs (μX - zBar), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hbias 2
  change ∑ ξ : V → S, νt ξ * (X ξ - zBar) ^ 2 ≤ _
  rw [horth]
  exact add_le_add
    (networkCTMCLaw_block_var_le (fun i j ↦ (hB i j).1) hqMax hcIn hcOut hqS hqP hB_in hB_out
      hp₀ I hI s ht)
    hbias_sq

end NimfaAccuracy

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness for `productInitDist`**: on `Fin 2 × Bool` with initial infection
probabilities `1 / 3` and `2 / 3`, `productInitDist p₀` is a probability distribution whose initial
site-0 marginal equals `1 / 3`. -/
theorem isProbDist_productInitDist_finTwo_witness :
    let p₀ : Fin 2 → Bool → ℝ := fun i s ↦
      if i = 0 then (if s then 1 / 3 else 2 / 3) else (if s then 2 / 3 else 1 / 3)
    IsProbDist (productInitDist p₀) ∧
      marginalExpectation (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 (productInitDist p₀) 0 true 0 =
        1 / 3 := by
  intro p₀
  have hp₀ : ∀ i : Fin 2, IsProbDist (p₀ i) := fun i ↦ by
    fin_cases i
    · refine ⟨fun s ↦ by cases s <;> norm_num [p₀], ?_⟩
      simp [p₀]; norm_num
    · refine ⟨fun s ↦ by cases s <;> norm_num [p₀], ?_⟩
      simp [p₀]; norm_num
  refine ⟨isProbDist_productInitDist hp₀, ?_⟩
  rw [marginalExpectation_productInitDist_zero _ _ _ hp₀]
  simp [p₀]

/-- **Sharpness witness at zero transition rates and deterministic initial configuration**:
when `qSelf = 0`, `qPair = 0`, and `p₀ i` is a point mass at `s₀ i`, the block variance under
`networkCTMCLaw` is identically `0` for all `t : ℝ`. -/
theorem networkCTMCLaw_zero_rates_variance_zero {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] (B : Matrix V V ℝ) (s₀ : V → S) (I : Finset V) (s : S)
    (t : ℝ) :
    let p₀ : V → S → ℝ := fun i u ↦ if u = s₀ i then 1 else 0
    ∑ ξ : V → S, networkCTMCLaw B 0 0 (productInitDist p₀) t ξ *
      ((I.card : ℝ)⁻¹ * ∑ i ∈ I, siteStateIndicator i s ξ -
        (I.card : ℝ)⁻¹ *
          ∑ i ∈ I, marginalExpectation B 0 0 (productInitDist p₀) i s t) ^ 2 = 0 := by
  intro p₀
  have hgen0 : networkGenerator B (0 : S → S → ℝ) 0 = 0 := by
    ext ξ ξ'
    simp [networkGenerator_def, diagZeroSelfRate_def, diagZeroPairRate_def]
  have hlaw : ∀ r : ℝ, networkCTMCLaw B 0 0 (productInitDist p₀) r = productInitDist p₀ :=
    fun r ↦ by simp [networkCTMCLaw_def, hgen0]
  have hp₀ : ∀ i : V, IsProbDist (p₀ i) := fun i ↦
    ⟨fun u ↦ by dsimp [p₀]; split_ifs <;> norm_num, by simp [p₀]⟩
  have hmarg (i : V) :
      marginalExpectation B 0 0 (productInitDist p₀) i s t = p₀ i s := by
    have h0 := marginalExpectation_productInitDist_zero B 0 0 hp₀ i s
    simpa [marginalExpectation_def, hlaw] using h0
  refine Finset.sum_eq_zero fun ξ _ ↦ ?_
  by_cases hξ : ξ = s₀
  · subst hξ
    have hdiff :
        ((I.card : ℝ)⁻¹ * ∑ i ∈ I, siteStateIndicator i s ξ -
          (I.card : ℝ)⁻¹ *
            ∑ i ∈ I, marginalExpectation B 0 0 (productInitDist p₀) i s t) = 0 := by
      simp only [hmarg, siteStateIndicator_apply, p₀, eq_comm, sub_self]
    rw [hdiff, sq, mul_zero, mul_zero]
  · have hprod0 : productInitDist p₀ ξ = 0 := by
      have hex : ∃ i : V, ξ i ≠ s₀ i := by
        by_contra hall
        push Not at hall
        exact hξ (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [p₀, hi])
    rw [hlaw, hprod0, zero_mul]

end Witnesses

end ProbabilityTheory

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.DysonDrift
public import PaperLib.Probability.RandomMatrixUniversality.DysonPerturbation
public import PaperLib.Probability.RandomMatrixUniversality.ParabolicDecay

/-!
# Dyson Kernel Linearization, Block Snapshot Law, and Propagator Bounds

This file prepares the reduction of the nonlinear `α`-interpolated coupled Dyson
Ornstein--Uhlenbeck comparison (Step B of Bourgade--Erdős--Yau bulk gap universality) to the
discrete macro-step Dyson semigroup `dysonProp (fun j ↦ dysonRate (z j)) h 0 J`:

1. `alpha_linearization_dysonChain` bounds the expectation difference across `α ∈ [0, 1]` by
   the supremum over `α` of the `L¹` gap oscillation of the tangent propagator
   `dysonTangentProp`.
2. `map_dysonChain_block_snapshots` proves the exact joint-law identity between the macro-step
   snapshots `(z^{(j * B)})_{j ≤ J}` under `dysonChainMeasure N (J * B)` and the macro-step
   chain under `dysonChainMeasure N J`.
3. Deterministic `dysonStepMat` / `dysonProp` Taylor and Duhamel comparison bounds.
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate Topology

@[expose] public section

namespace ProbabilityTheory

/-! ### Section 1: Dyson rates, tangent propagator, and `α`-linearization -/

section TangentLinearization

/-- Dyson Brownian motion pairwise jump rate matrix `1 / (N * (z p - z q)^2)` off the diagonal
and `0` on the diagonal. -/
noncomputable def dysonRate {N : ℕ} (z : Fin N → ℝ) (p q : Fin N) : ℝ :=
  if p ≠ q then ((N : ℝ) * (z p - z q) ^ 2)⁻¹ else 0

@[simp] theorem dysonRate_self {N : ℕ} (z : Fin N → ℝ) (p : Fin N) :
    dysonRate z p p = 0 := by
  simp [dysonRate]

/-- Off-diagonal formula for `dysonRate z p q`. -/
theorem dysonRate_of_ne {N : ℕ} (z : Fin N → ℝ) {p q : Fin N} (hpq : p ≠ q) :
    dysonRate z p q = ((N : ℝ) * (z p - z q) ^ 2)⁻¹ := by
  simp [dysonRate, hpq]

/-- Every entry of `dysonRate` is nonnegative. -/
theorem dysonRate_nonneg {N : ℕ} (z : Fin N → ℝ) (p q : Fin N) :
    0 ≤ dysonRate z p q := by
  unfold dysonRate; split_ifs <;> positivity

/-- `dysonRate z` is symmetric in `(p, q)`. -/
theorem dysonRate_symm {N : ℕ} (z : Fin N → ℝ) (p q : Fin N) :
    dysonRate z p q = dysonRate z q p := by
  unfold dysonRate
  by_cases hpq : p = q
  · subst hpq; simp
  · have hqp : q ≠ p := Ne.symm hpq
    simp only [hpq, hqp, ne_eq, not_false_eq_true, ↓reduceIte]
    congr 2; ring

/-- Measurability of `dysonRate (f ω) p q` for any measurable vector-valued map `f`. -/
theorem measurable_dysonRate {α : Type*} [MeasurableSpace α] {N : ℕ}
    {f : α → Fin N → ℝ} (hf : Measurable f) (p q : Fin N) :
    Measurable (fun ω ↦ dysonRate (f ω) p q) := by
  unfold dysonRate
  split_ifs
  · exact (measurable_const.mul
      ((((measurable_pi_apply p).comp hf).sub ((measurable_pi_apply q).comp hf)).pow_const 2)).inv
  · exact measurable_const

/-- Single-step doubly stochastic tangent kernel at step `k` of `dysonChain δ g x₀`. -/
noncomputable def dysonStepMatChain {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (x₀ : Fin N → ℝ) (k : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  dysonStepKernel (matrixOUMix δ (diagReal (dysonChain δ g x₀ k)) (g k))
    (isHermitian_matrixOUMix δ (isHermitian_diagReal (dysonChain δ g x₀ k)) (g k))

/-- Definitional formula for `dysonStepMatChain` as a `dysonStepKernel`. -/
theorem dysonStepMatChain_eq {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (x₀ : Fin N → ℝ) (k : ℕ) :
    dysonStepMatChain δ g x₀ k =
      dysonStepKernel (matrixOUMix δ (diagReal (dysonChain δ g x₀ k)) (g k))
        (isHermitian_matrixOUMix δ (isHermitian_diagReal (dysonChain δ g x₀ k)) (g k)) := rfl

/-- Every entry of `dysonStepMatChain` is nonnegative. -/
theorem dysonStepMatChain_nonneg {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (x₀ : Fin N → ℝ) (k : ℕ) (a b : Fin N) :
    0 ≤ dysonStepMatChain δ g x₀ k a b :=
  dysonStepKernel_nonneg _ _ a b

/-- Every row of `dysonStepMatChain` sums to `1`. -/
@[simp] theorem dysonStepMatChain_row_sum {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (x₀ : Fin N → ℝ) (k : ℕ) (a : Fin N) :
    ∑ b : Fin N, dysonStepMatChain δ g x₀ k a b = 1 :=
  dysonStepKernel_sum_right _ _ a

/-- Every column of `dysonStepMatChain` sums to `1`. -/
@[simp] theorem dysonStepMatChain_col_sum {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (x₀ : Fin N → ℝ) (k : ℕ) (b : Fin N) :
    ∑ a : Fin N, dysonStepMatChain δ g x₀ k a b = 1 :=
  dysonStepKernel_sum_left _ _ b

/-- Measurability of `dysonStepMatChain` under `dysonChainMeasure N K`. -/
theorem measurable_dysonStepMatChain {N K : ℕ} (δ : ℝ) (x₀ : Fin N → ℝ)
    (k : ℕ) (a b : Fin N) :
    Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
      dysonStepMatChain δ (extendNoise g) x₀ k a b) := by
  have hm_mat : Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
      matrixOUMix δ (diagReal (dysonChain δ (extendNoise g) x₀ k)) (extendNoise g k)) := by
    rw [Matrix.measurable_iff]; intro u v
    simp only [matrixOUMix_apply, diagReal_apply]
    have hm_diag : Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
        (if u = v then ((dysonChain δ (extendNoise g) x₀ k u : ℝ) : ℂ) else 0)) := by
      split_ifs
      · exact Complex.continuous_ofReal.measurable.comp
          ((measurable_pi_apply u).comp (measurable_dysonChain K δ x₀ k))
      · exact measurable_const
    have hm_gue : Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
        gaussianEnsemble 2 N (extendNoise g k) u v) := by
      by_cases hk : k < K
      · simp_rw [extendNoise_of_lt _ hk]
        exact (measurable_gaussianEnsemble_two_apply N u v).comp
          (measurable_pi_apply (⟨k, hk⟩ : Fin K))
      · simp_rw [extendNoise_of_ge _ (not_lt.mp hk)]
        exact measurable_const
    exact (measurable_const.mul hm_diag).add (measurable_const.mul hm_gue)
  exact measurable_dysonStepKernel hm_mat
    (fun g ↦ isHermitian_matrixOUMix δ (isHermitian_diagReal _) _) a b

/-- Multi-step tangent propagator multiplying `dysonStepMatChain δ g x₀ k` for
`k₁ ≤ k < k₂` from right to left. -/
noncomputable def dysonTangentProp {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (x₀ : Fin N → ℝ) : ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ
  | _, 0 => 1
  | k₁, k₂ + 1 =>
    if k₁ ≤ k₂ then
      dysonStepMatChain δ g x₀ k₂ * dysonTangentProp δ g x₀ k₁ k₂
    else 1

@[simp] theorem dysonTangentProp_self {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (x₀ : Fin N → ℝ) (k : ℕ) :
    dysonTangentProp δ g x₀ k k = 1 := by
  cases k with
  | zero => rfl
  | succ m => simp [dysonTangentProp]

/-- Right-step recursion for `dysonTangentProp`. -/
theorem dysonTangentProp_succ_right {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (x₀ : Fin N → ℝ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    dysonTangentProp δ g x₀ k₁ (k₂ + 1) =
      dysonStepMatChain δ g x₀ k₂ * dysonTangentProp δ g x₀ k₁ k₂ := by
  simp [dysonTangentProp, hle]

/-- Semigroup composition identity for `dysonTangentProp`. -/
theorem dysonTangentProp_comp {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (x₀ : Fin N → ℝ) {k₁ k₂ k₃ : ℕ} (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃) :
    dysonTangentProp δ g x₀ k₂ k₃ * dysonTangentProp δ g x₀ k₁ k₂ =
      dysonTangentProp δ g x₀ k₁ k₃ := by
  induction k₃ with
  | zero =>
    obtain rfl : k₂ = 0 := Nat.le_zero.mp h23
    obtain rfl : k₁ = 0 := Nat.le_zero.mp (h12.trans h23)
    simp
  | succ k ih =>
    by_cases h2k : k₂ ≤ k
    · rw [dysonTangentProp_succ_right δ g x₀ h2k,
        dysonTangentProp_succ_right δ g x₀ (h12.trans h2k), Matrix.mul_assoc, ih h2k]
    · obtain rfl : k₂ = k + 1 := by omega
      simp

/-- Entrywise nonnegativity of `dysonTangentProp`. -/
theorem dysonTangentProp_nonneg {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (x₀ : Fin N → ℝ) (k₁ k₂ : ℕ) (a b : Fin N) :
    0 ≤ dysonTangentProp δ g x₀ k₁ k₂ a b := by
  induction k₂ generalizing a b with
  | zero =>
    simp only [dysonTangentProp, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    by_cases hle : k₁ ≤ k
    · rw [dysonTangentProp_succ_right δ g x₀ hle, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ ↦
        mul_nonneg (dysonStepMatChain_nonneg δ g x₀ k a c) (ih c b)
    · simp only [dysonTangentProp, hle, ↓reduceIte, Matrix.one_apply]; split_ifs <;> norm_num

/-- Every row of `dysonTangentProp` sums to `1`. -/
@[simp] theorem dysonTangentProp_row_sum {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (x₀ : Fin N → ℝ) (k₁ k₂ : ℕ) (a : Fin N) :
    ∑ b : Fin N, dysonTangentProp δ g x₀ k₁ k₂ a b = 1 := by
  induction k₂ generalizing a with
  | zero => simp [dysonTangentProp, Matrix.one_apply]
  | succ k ih =>
    by_cases hle : k₁ ≤ k
    · rw [dysonTangentProp_succ_right δ g x₀ hle]
      calc ∑ b : Fin N, (dysonStepMatChain δ g x₀ k * dysonTangentProp δ g x₀ k₁ k) a b
          = ∑ c : Fin N, dysonStepMatChain δ g x₀ k a c *
              ∑ b : Fin N, dysonTangentProp δ g x₀ k₁ k c b := by
            simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ c : Fin N, dysonStepMatChain δ g x₀ k a c := by simp [ih]
        _ = 1 := dysonStepMatChain_row_sum δ g x₀ k a
    · simp [dysonTangentProp, hle, Matrix.one_apply]

/-- Every column of `dysonTangentProp` sums to `1`. -/
@[simp] theorem dysonTangentProp_col_sum {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (x₀ : Fin N → ℝ) (k₁ k₂ : ℕ) (b : Fin N) :
    ∑ a : Fin N, dysonTangentProp δ g x₀ k₁ k₂ a b = 1 := by
  induction k₂ generalizing b with
  | zero => simp [dysonTangentProp, Matrix.one_apply]
  | succ k ih =>
    by_cases hle : k₁ ≤ k
    · rw [dysonTangentProp_succ_right δ g x₀ hle]
      calc ∑ a : Fin N, (dysonStepMatChain δ g x₀ k * dysonTangentProp δ g x₀ k₁ k) a b
          = ∑ c : Fin N, (∑ a : Fin N, dysonStepMatChain δ g x₀ k a c) *
              dysonTangentProp δ g x₀ k₁ k c b := by
            simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ c : Fin N, dysonTangentProp δ g x₀ k₁ k c b := by simp
        _ = 1 := ih b
    · simp [dysonTangentProp, hle, Matrix.one_apply]

/-- Measurability of `dysonTangentProp` entries under `dysonChainMeasure N K`. -/
theorem measurable_dysonTangentProp {N K : ℕ} (δ : ℝ) (x₀ : Fin N → ℝ) (k₁ k₂ : ℕ)
    (a b : Fin N) :
    Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
      dysonTangentProp δ (extendNoise g) x₀ k₁ k₂ a b) := by
  induction k₂ generalizing a b with
  | zero => simp only [dysonTangentProp]; exact measurable_const
  | succ k ih =>
    by_cases hle : k₁ ≤ k
    · simp_rw [dysonTangentProp_succ_right δ _ x₀ hle, Matrix.mul_apply]
      exact Finset.measurable_sum Finset.univ fun c _ ↦
        (measurable_dysonStepMatChain δ x₀ k a c).mul (ih c b)
    · simp only [dysonTangentProp, hle, ↓reduceIte]; exact measurable_const

/-- Pointwise first-order Taylor expansion of `dysonChain δ g (x₀ + t • v) k` along a
trajectory whose intermediate spectra have minimum gap at least `r₀ > 0`. -/
theorem dysonChain_first_order_taylor {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (g : ℕ → Fin N × Fin N → ℝ) (x₀ v : Fin N → ℝ) {V r₀ t : ℝ}
    (hV : 0 ≤ V) (hr₀ : 0 < r₀) (hv : ∀ b : Fin N, |v b| ≤ V) (htV : |t| * V ≤ r₀ / 4)
    {K : ℕ}
    (hgap : ∀ k < K, ∀ a b : Fin N, a < b →
      r₀ ≤ dysonChain δ g x₀ (k + 1) b - dysonChain δ g x₀ (k + 1) a) :
    ∀ k ≤ K, ∀ a : Fin N,
      |dysonChain δ g (fun b ↦ x₀ b + t * v b) k a - dysonChain δ g x₀ k a -
          t * Real.sqrt (1 - δ) ^ k * (dysonTangentProp δ g x₀ 0 k *ᵥ v) a| ≤
        16 * (k : ℝ) * (|t| * V) ^ 2 / r₀ := by
  intro k hk
  induction k with
  | zero =>
    intro a
    simp only [dysonChain_zero, pow_zero, mul_one, dysonTangentProp_self, Matrix.one_mulVec,
      Nat.cast_zero, mul_zero, zero_mul, zero_div]
    have heq : x₀ a + t * v a - x₀ a - t * v a = 0 := by ring
    rw [heq, abs_zero]
  | succ m ih =>
    intro a
    have hm_lt : m < K := Nat.lt_of_succ_le hk
    have ihm := ih (Nat.le_of_succ_le hk)
    set z := dysonChain δ g x₀ m
    set z' := dysonChain δ g (fun b ↦ x₀ b + t * v b) m
    set Δ : Fin N → ℝ := fun b ↦ z' b - z b
    set A := matrixOUMix δ (diagReal z) (g m)
    have hA : A.IsHermitian := isHermitian_matrixOUMix δ (isHermitian_diagReal z) (g m)
    have hsq_le1 : Real.sqrt (1 - δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have hsq_nn : 0 ≤ Real.sqrt (1 - δ) := Real.sqrt_nonneg _
    have hΔ_bd : ∀ b : Fin N, |Δ b| ≤ |t| * V := fun b ↦ by
      have h1 := abs_dysonChain_sub_le δ g (mul_nonneg (abs_nonneg t) hV) (fun c ↦ by
        have : x₀ c + t * v c - x₀ c = t * v c := by ring
        rw [this, abs_mul]; exact mul_le_mul_of_nonneg_left (hv c) (abs_nonneg t)) m b
      have hpow_le : Real.sqrt (1 - δ) ^ m ≤ 1 := pow_le_one₀ hsq_nn hsq_le1
      calc |Δ b| ≤ Real.sqrt (1 - δ) ^ m * (|t| * V) := h1
        _ ≤ 1 * (|t| * V) := mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (abs_nonneg t) hV)
        _ = |t| * V := one_mul _
    obtain ⟨U, hU⟩ := exists_unitary_eq_conj_diagReal_eigAsc hA
    have heig_eq : eigAsc A hA = dysonChain δ g x₀ (m + 1) := rfl
    have hgap_A : ∀ p q : Fin N, p < q → r₀ ≤ eigAsc A hA q - eigAsc A hA p := by
      simpa only [heig_eq] using hgap m hm_lt
    have hstrict_A : StrictMono (eigAsc A hA) := fun p q hpq ↦ by
      linarith only [hgap_A p q hpq, hr₀]
    set w : Fin N → ℝ := fun b ↦ Real.sqrt (1 - δ) * Δ b
    have hw_bd : ∀ b : Fin N, |w b| ≤ |t| * V := fun b ↦ by
      dsimp only [w]; rw [abs_mul, abs_of_nonneg hsq_nn]
      exact (mul_le_mul hsq_le1 (hΔ_bd b) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hpert := eigenvalue_first_order_perturbation_diagReal hA hU hr₀
      (mul_nonneg (abs_nonneg t) hV) htV hgap_A hw_bd a
    have hmat_eq : A + diagReal w = matrixOUMix δ (diagReal z') (g m) := by
      ext u p; simp only [A, Matrix.add_apply, matrixOUMix_apply, diagReal_apply, w, Δ]
      split_ifs <;> push_cast <;> ring
    have hsub : ∀ {M₁ M₂ : Matrix (Fin N) (Fin N) ℂ}
        (h1 : M₁.IsHermitian) (h2 : M₂.IsHermitian),
        M₁ = M₂ → eigAsc M₁ h1 a = eigAsc M₂ h2 a := by rintro M₁ _ h1 h2 rfl; rfl
    have hsum_eq : ∑ b : Fin N, ‖U.1 b a‖ ^ 2 * w b =
        Real.sqrt (1 - δ) * (dysonStepMatChain δ g x₀ m *ᵥ Δ) a := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, w]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hk_eq : dysonStepMatChain δ g x₀ m a b = ‖U.1 b a‖ ^ 2 :=
        dysonStepKernel_eq_norm_sq hA hU hstrict_A a b
      rw [hk_eq]; ring
    have hpert' : |dysonChain δ g (fun b ↦ x₀ b + t * v b) (m + 1) a -
          dysonChain δ g x₀ (m + 1) a -
          Real.sqrt (1 - δ) * (dysonStepMatChain δ g x₀ m *ᵥ Δ) a| ≤
        16 * (|t| * V) ^ 2 / r₀ := by
      have h1 : eigAsc (A + diagReal w) (hA.add (isHermitian_diagReal w)) a =
          dysonChain δ g (fun b ↦ x₀ b + t * v b) (m + 1) a :=
        hsub (hA.add (isHermitian_diagReal w))
          (isHermitian_matrixOUMix δ (isHermitian_diagReal z') (g m)) hmat_eq
      rw [h1, heig_eq, hsum_eq] at hpert
      exact hpert
    set P := dysonStepMatChain δ g x₀ m
    set lin_m : Fin N → ℝ := fun b ↦
      t * Real.sqrt (1 - δ) ^ m * (dysonTangentProp δ g x₀ 0 m *ᵥ v) b
    have hlin_succ : t * Real.sqrt (1 - δ) ^ (m + 1) *
        (dysonTangentProp δ g x₀ 0 (m + 1) *ᵥ v) a =
        Real.sqrt (1 - δ) * (P *ᵥ lin_m) a := by
      rw [dysonTangentProp_succ_right δ g x₀ (Nat.zero_le m), ← Matrix.mulVec_mulVec]
      change t * Real.sqrt (1 - δ) ^ (m + 1) *
          ∑ b : Fin N, P a b * (dysonTangentProp δ g x₀ 0 m *ᵥ v) b =
        Real.sqrt (1 - δ) * ∑ b : Fin N, P a b * lin_m b
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [lin_m]; rw [pow_succ']; ring
    have hprop_err :
        |Real.sqrt (1 - δ) * (P *ᵥ Δ) a - Real.sqrt (1 - δ) * (P *ᵥ lin_m) a| ≤
          16 * (m : ℝ) * (|t| * V) ^ 2 / r₀ := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hsq_nn]
      have hdiff_mv : (P *ᵥ Δ) a - (P *ᵥ lin_m) a =
          ∑ b : Fin N, P a b * (Δ b - lin_m b) := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
      rw [hdiff_mv]
      have hsum_le : |∑ b : Fin N, P a b * (Δ b - lin_m b)| ≤
          16 * (m : ℝ) * (|t| * V) ^ 2 / r₀ := by
        calc |∑ b : Fin N, P a b * (Δ b - lin_m b)|
            ≤ ∑ b : Fin N, |P a b * (Δ b - lin_m b)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ b : Fin N, P a b * |Δ b - lin_m b| := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (dysonStepMatChain_nonneg δ g x₀ m a b)]
          _ ≤ ∑ b : Fin N, P a b * (16 * (m : ℝ) * (|t| * V) ^ 2 / r₀) :=
              Finset.sum_le_sum fun b _ ↦
                mul_le_mul_of_nonneg_left (ihm b) (dysonStepMatChain_nonneg δ g x₀ m a b)
          _ = (∑ b : Fin N, P a b) * (16 * (m : ℝ) * (|t| * V) ^ 2 / r₀) :=
              (Finset.sum_mul _ _ _).symm
          _ = 16 * (m : ℝ) * (|t| * V) ^ 2 / r₀ := by
              rw [dysonStepMatChain_row_sum, one_mul]
      calc Real.sqrt (1 - δ) * |∑ b : Fin N, P a b * (Δ b - lin_m b)|
          ≤ 1 * (16 * (m : ℝ) * (|t| * V) ^ 2 / r₀) :=
            mul_le_mul hsq_le1 hsum_le (abs_nonneg _) zero_le_one
        _ = 16 * (m : ℝ) * (|t| * V) ^ 2 / r₀ := one_mul _
    rw [hlin_succ]
    have hsplit : dysonChain δ g (fun b ↦ x₀ b + t * v b) (m + 1) a -
          dysonChain δ g x₀ (m + 1) a - Real.sqrt (1 - δ) * (P *ᵥ lin_m) a =
        (dysonChain δ g (fun b ↦ x₀ b + t * v b) (m + 1) a -
          dysonChain δ g x₀ (m + 1) a - Real.sqrt (1 - δ) * (P *ᵥ Δ) a) +
        (Real.sqrt (1 - δ) * (P *ᵥ Δ) a - Real.sqrt (1 - δ) * (P *ᵥ lin_m) a) := by ring
    rw [hsplit]
    calc |(dysonChain δ g (fun b ↦ x₀ b + t * v b) (m + 1) a -
            dysonChain δ g x₀ (m + 1) a - Real.sqrt (1 - δ) * (P *ᵥ Δ) a) +
          (Real.sqrt (1 - δ) * (P *ᵥ Δ) a - Real.sqrt (1 - δ) * (P *ᵥ lin_m) a)|
        ≤ |dysonChain δ g (fun b ↦ x₀ b + t * v b) (m + 1) a -
            dysonChain δ g x₀ (m + 1) a - Real.sqrt (1 - δ) * (P *ᵥ Δ) a| +
          |Real.sqrt (1 - δ) * (P *ᵥ Δ) a - Real.sqrt (1 - δ) * (P *ᵥ lin_m) a| :=
          abs_add_le _ _
      _ ≤ 16 * (|t| * V) ^ 2 / r₀ + 16 * (m : ℝ) * (|t| * V) ^ 2 / r₀ :=
          add_le_add hpert' hprop_err
      _ = 16 * ((m + 1 : ℕ) : ℝ) * (|t| * V) ^ 2 / r₀ := by push_cast; ring

/-- Time-shift composition of `dysonChain`. -/
theorem dysonChain_add {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (x₀ : Fin N → ℝ) (k₁ k₂ : ℕ) :
    dysonChain δ g x₀ (k₁ + k₂) =
      dysonChain δ (fun r ↦ g (k₁ + r)) (dysonChain δ g x₀ k₁) k₂ := by
  induction k₂ with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, dysonChain_succ, dysonChain_succ, ih]

private lemma dysonChain_congr_lt' {N : ℕ} (δ : ℝ) {g₁ g₂ : ℕ → Fin N × Fin N → ℝ}
    (x₀ : Fin N → ℝ) : ∀ k, (∀ r < k, g₁ r = g₂ r) →
      dysonChain δ g₁ x₀ k = dysonChain δ g₂ x₀ k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [dysonChain_succ]
    rw [h k (Nat.lt_succ_self k),
      dysonChain_congr_lt' δ x₀ k fun r hr ↦ h r (Nat.lt_succ_of_lt hr)]

private lemma measurable_dysonChain_prod_vec (N K : ℕ) (δ : ℝ) :
    ∀ k : ℕ, Measurable (fun p : (Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) ↦
      dysonChain δ (extendNoise p.2) p.1 k)
  | 0 => measurable_fst
  | k + 1 => by
    have ih := measurable_dysonChain_prod_vec N K δ k
    refine measurable_eigAsc_of_measurable ?_
      (fun p ↦ isHermitian_matrixOUMix δ (isHermitian_diagReal _) _)
    rw [Matrix.measurable_iff]; intro u v
    simp only [matrixOUMix_apply, diagReal_apply]
    have hd : Measurable (fun p : (Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) ↦
        if u = v then ((dysonChain δ (extendNoise p.2) p.1 k u : ℝ) : ℂ) else 0) := by
      split_ifs
      · exact Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply u).comp ih)
      · exact measurable_const
    have hg : Measurable (fun p : (Fin N → ℝ) × (Fin K → Fin N × Fin N → ℝ) ↦
        gaussianEnsemble 2 N (extendNoise p.2 k) u v) := by
      by_cases hk : k < K
      · simp_rw [extendNoise_of_lt _ hk]
        exact (measurable_gaussianEnsemble_two_apply N u v).comp
          ((measurable_pi_apply (⟨k, hk⟩ : Fin K)).comp measurable_snd)
      · simp_rw [extendNoise_of_ge _ (not_lt.mp hk)]; exact measurable_const
    exact (measurable_const.mul hd).add (measurable_const.mul hg)

/-- Marginal law of `dysonChain δ g x₀ k` for any (not necessarily monotone) `x₀` and
`1 ≤ k ≤ K` equals the eigenvalue law of `matrixOUMix (1 - (1 - δ) ^ k) (diagReal x₀)`. -/
theorem map_dysonChain_marginal_diagReal {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (x₀ : Fin N → ℝ) {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    (dysonChainMeasure N K).map (fun g ↦ dysonChain δ (extendNoise g) x₀ k) =
    (gaussianMatrixMeasure N).map
      (fun g ↦ eigAsc (matrixOUMix (1 - (1 - δ) ^ k) (diagReal x₀) g)
        (isHermitian_matrixOUMix _ (isHermitian_diagReal x₀) g)) := by
  have hA : (diagReal x₀).IsHermitian := isHermitian_diagReal x₀
  rw [← map_dysonChain_marginal_eq_matrixOUMix hδ0 hδ1 hA hkK]
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hmK : m ≤ K' := Nat.le_of_succ_le_succ hkK
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K' + 1) ↦ Fin N × Fin N → ℝ) 0
  have hmp : MeasurePreserving e.symm
      ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K'))
      (dysonChainMeasure N (K' + 1)) :=
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (K' + 1) ↦ gaussianMatrixMeasure N) 0).symm
  have hstep : ∀ (x : Fin N → ℝ) (g₀ : Fin N × Fin N → ℝ)
      (g_r : Fin K' → Fin N × Fin N → ℝ),
      dysonChain δ (extendNoise (e.symm (g₀, g_r))) x (m + 1) =
        dysonChain δ (extendNoise g_r) (dysonStep δ g₀ x) m := fun x g₀ g_r ↦ by
    rw [show m + 1 = 1 + m by omega, dysonChain_add, dysonChain_succ, dysonChain_zero]
    have h0 : extendNoise (e.symm (g₀, g_r)) 0 = g₀ := by
      rw [extendNoise_of_lt _ (Nat.zero_lt_succ K')]; simp [e]
    rw [h0]
    refine dysonChain_congr_lt' δ _ m fun r hr ↦ ?_
    have hrK : r < K' := lt_of_lt_of_le hr hmK
    rw [extendNoise_of_lt _ (by omega : 1 + r < K' + 1), extendNoise_of_lt _ hrK]
    have hidx : (⟨1 + r, by omega⟩ : Fin (K' + 1)) = Fin.succAbove 0 ⟨r, hrK⟩ := by
      ext; simp; omega
    rw [hidx]; exact congrFun (congrArg Prod.snd (e.apply_symm_apply (g₀, g_r))) ⟨r, hrK⟩
  have hmap_any : ∀ x : Fin N → ℝ,
      (dysonChainMeasure N (K' + 1)).map (fun g ↦ dysonChain δ (extendNoise g) x (m + 1)) =
      ((gaussianMatrixMeasure N).map (fun g₀ ↦ dysonStep δ g₀ x)).bind
        (fun z ↦ (dysonChainMeasure N K').map
          (fun g_r ↦ dysonChain δ (extendNoise g_r) z m)) := by
    intro x
    have hm_ch : Measurable (fun g : Fin (K' + 1) → Fin N × Fin N → ℝ ↦
        dysonChain δ (extendNoise g) x (m + 1)) := measurable_dysonChain (K' + 1) δ x (m + 1)
    have hm_st : Measurable (fun g₀ : Fin N × Fin N → ℝ ↦ dysonStep δ g₀ x) := by
      have h : (fun g₀ : Fin N × Fin N → ℝ ↦ dysonStep δ g₀ x) =
          fun g₀ ↦ eigAsc (matrixOUMix δ (diagReal x) g₀)
            (isHermitian_matrixOUMix δ (isHermitian_diagReal x) g₀) := rfl
      rw [h]
      refine measurable_eigAsc_of_measurable ?_
        (fun g₀ ↦ isHermitian_matrixOUMix δ (isHermitian_diagReal x) g₀)
      rw [Matrix.measurable_iff]; intro u v; simp only [matrixOUMix_apply]
      exact measurable_const.add
        (measurable_const.mul (measurable_gaussianEnsemble_two_apply N u v))
    have hm_ker : Measurable (fun z : Fin N → ℝ ↦
        (dysonChainMeasure N K').map (fun g_r ↦ dysonChain δ (extendNoise g_r) z m)) := by
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      have heq : (fun z : Fin N → ℝ ↦
          ((dysonChainMeasure N K').map (fun g_r ↦ dysonChain δ (extendNoise g_r) z m)) s) =
          fun z ↦ dysonChainMeasure N K'
            (Prod.mk z ⁻¹' ((fun p : (Fin N → ℝ) × (Fin K' → Fin N × Fin N → ℝ) ↦
              dysonChain δ (extendNoise p.2) p.1 m) ⁻¹' s)) := by
        ext z; rw [Measure.map_apply (measurable_dysonChain K' δ z m) hs]; rfl
      rw [heq]
      exact measurable_measure_prodMk_left ((measurable_dysonChain_prod_vec N K' δ m) hs)
    refine Measure.ext fun s hs ↦ ?_
    rw [← hmp.map_eq, Measure.map_map hm_ch hmp.measurable,
      Measure.map_apply (hm_ch.comp hmp.measurable) hs,
      Measure.prod_apply ((hm_ch.comp hmp.measurable) hs),
      Measure.bind_apply hs hm_ker.aemeasurable,
      lintegral_map (f := fun z ↦
        ((dysonChainMeasure N K').map (fun g_r ↦ dysonChain δ (extendNoise g_r) z m)) s)
        ((Measure.measurable_coe hs).comp hm_ker) hm_st]
    refine lintegral_congr fun g₀ ↦ ?_
    rw [Measure.map_apply (measurable_dysonChain K' δ (dysonStep δ g₀ x) m) hs]
    congr 1; ext g_r; simp only [Set.mem_preimage, Function.comp_def, hstep]
  rw [hmap_any x₀, hmap_any (eigAsc (diagReal x₀) hA)]
  congr 1
  exact map_eigAsc_matrixOUMix_eq_diag δ hA

private lemma ae_strictMono_dysonChain_all {N K : ℕ} (hN : 1 ≤ N) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (x₀ : Fin N → ℝ) :
    ∀ᵐ g ∂dysonChainMeasure N K, ∀ k : Fin K,
      StrictMono (dysonChain δ (extendNoise g) x₀ (k.val + 1)) := by
  rw [ae_all_iff]; intro k
  have h1d : 1 - δ < 1 := by linarith
  have h1d_nn : 0 ≤ 1 - δ := by linarith
  have hs_pos : 0 < 1 - (1 - δ) ^ (k.val + 1) := by
    have hlt : (1 - δ) ^ (k.val + 1) < 1 := pow_lt_one₀ h1d_nn h1d (Nat.succ_ne_zero _)
    linarith
  have hmap := map_dysonChain_marginal_diagReal (N := N) hδ0.le hδ1 x₀
    (Nat.succ_pos k.val) (Nat.succ_le_of_lt k.isLt)
  have hS_meas : MeasurableSet {x : Fin N → ℝ | StrictMono x} := by
    have heq : {x : Fin N → ℝ | StrictMono x} =
        ⋂ p : Fin N, ⋂ q : Fin N, ⋂ (_ : p < q), {x : Fin N → ℝ | x p < x q} := by
      ext x; simp [StrictMono]
    rw [heq]
    refine MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun q ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_lt (measurable_pi_apply p) (measurable_pi_apply q)
  have hae_mix : ∀ᵐ g₀ ∂gaussianMatrixMeasure N,
      StrictMono (eigAsc (matrixOUMix (1 - (1 - δ) ^ (k.val + 1)) (diagReal x₀) g₀)
        (isHermitian_matrixOUMix _ (isHermitian_diagReal x₀) g₀)) := by
    filter_upwards [PaperLib.Probability.ae_strictMono_eigAsc_smul_add_smul_gaussianEnsemble
      hN (α := Real.sqrt (1 - (1 - (1 - δ) ^ (k.val + 1)))) (Real.sqrt_pos.mpr hs_pos)
      (isHermitian_diagReal x₀)] with g₀ hg₀
    rwa [(fun {_ _} h hX hY ↦ by subst h; rfl : ∀ {X Y : Matrix (Fin N) (Fin N) ℂ},
      X = Y → ∀ hX hY, eigAsc X hX = eigAsc Y hY) (matrixOUMix_def _ (diagReal x₀) g₀) _ _]
  have hzero_mix : (gaussianMatrixMeasure N)
      ((fun g₀ ↦ eigAsc (matrixOUMix (1 - (1 - δ) ^ (k.val + 1)) (diagReal x₀) g₀)
        (isHermitian_matrixOUMix _ (isHermitian_diagReal x₀) g₀)) ⁻¹'
        {x : Fin N → ℝ | StrictMono x}ᶜ) = 0 := by
    rw [ae_iff] at hae_mix; exact hae_mix
  have hm_mix : Measurable (fun g₀ : Fin N × Fin N → ℝ ↦
      eigAsc (matrixOUMix (1 - (1 - δ) ^ (k.val + 1)) (diagReal x₀) g₀)
        (isHermitian_matrixOUMix _ (isHermitian_diagReal x₀) g₀)) := by
    refine measurable_eigAsc_of_measurable ?_
      (fun g₀ ↦ isHermitian_matrixOUMix _ (isHermitian_diagReal x₀) g₀)
    rw [Matrix.measurable_iff]; intro u v; simp only [matrixOUMix_apply]
    exact measurable_const.add (measurable_const.mul (measurable_gaussianEnsemble_two_apply N u v))
  have hzero_dc : (dysonChainMeasure N K)
      ((fun g ↦ dysonChain δ (extendNoise g) x₀ (k.val + 1)) ⁻¹'
        {x : Fin N → ℝ | StrictMono x}ᶜ) = 0 := by
    rw [← Measure.map_apply (measurable_dysonChain K δ x₀ (k.val + 1)) hS_meas.compl, hmap,
      Measure.map_apply hm_mix hS_meas.compl]
    exact hzero_mix
  rw [ae_iff]; exact hzero_dc

/-- **Exact `α`-linearization for `dysonChain`**: bounds the difference of gap observable
expectations between initial conditions `d₀` and `d₁` at step `K` by the supremum over
`α ∈ [0, 1]` of the `L¹` gap oscillation of the tangent propagator `dysonTangentProp` applied to
`v = d₁ - d₀`. -/
theorem alpha_linearization_dysonChain {N m K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {i : Fin N} (him : i.val + 1 + m ≤ N)
    {O : (Fin m → ℝ) → ℝ} {L_O B_O : ℝ} (hLO : 0 ≤ L_O)
    (hO_meas : Measurable O) (hO_bd : ∀ w : Fin m → ℝ, |O w| ≤ B_O)
    (hO_lip : ∀ u v : Fin m → ℝ, |O u - O v| ≤ L_O * ∑ r : Fin m, |u r - v r|)
    (d₀ d₁ : Fin N → ℝ) {M : ℝ}
    (hM : ∀ α ∈ Set.Icc (0 : ℝ) 1,
      let v : Fin N → ℝ := fun b ↦ d₁ b - d₀ b
      let dα : Fin N → ℝ := fun b ↦ d₀ b + α * v b
      L_O * (N : ℝ) * ∑ r : Fin m,
        ∫ g, |(dysonTangentProp δ (extendNoise g) dα 0 K *ᵥ v)
            ⟨i.val + (r.val + 1), by omega⟩ -
          (dysonTangentProp δ (extendNoise g) dα 0 K *ᵥ v) i| ∂dysonChainMeasure N K ≤ M) :
    |(∫ g, O (vecGapTuple (dysonChain δ (extendNoise g) d₁ K) i m) ∂dysonChainMeasure N K) -
     (∫ g, O (vecGapTuple (dysonChain δ (extendNoise g) d₀ K) i m)
       ∂dysonChainMeasure N K)| ≤ M := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let v : Fin N → ℝ := fun b ↦ d₁ b - d₀ b
  let d_α : ℝ → Fin N → ℝ := fun α b ↦ d₀ b + α * v b
  let V : ℝ := 1 + ∑ b : Fin N, |v b|
  have hV_pos : 0 < V := by
    have : 0 ≤ ∑ b : Fin N, |v b| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [V]; linarith
  have hv_bd : ∀ b : Fin N, |v b| ≤ V := fun b ↦ by
    have h1 : |v b| ≤ ∑ c : Fin N, |v c| :=
      Finset.single_le_sum (f := fun c ↦ |v c|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)
    dsimp only [V]; linarith
  have hρ_le1 : stdSemicircleDensity (semicircleClassicalLocation N i.rev) ≤ 1 := by
    rw [stdSemicircleDensity_def]
    have hsq : Real.sqrt (4 - semicircleClassicalLocation N i.rev ^ 2) ≤ 2 := by
      calc Real.sqrt (4 - semicircleClassicalLocation N i.rev ^ 2) ≤ Real.sqrt 4 :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (semicircleClassicalLocation N i.rev)])
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [inv_mul_le_iff₀ (by positivity)]; linarith [Real.two_le_pi]
  have hρ_nn : 0 ≤ stdSemicircleDensity (semicircleClassicalLocation N i.rev) := by
    rw [stdSemicircleDensity_def]; positivity
  have hNρ_le : |(N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev)| ≤
      (N : ℝ) := by
    rw [abs_of_nonneg (mul_nonneg hN_pos.le hρ_nn)]
    exact (mul_le_mul_of_nonneg_left hρ_le1 hN_pos.le).trans_eq (mul_one _)
  have hvg : ∀ (x : Fin N → ℝ) (r : Fin m),
      vecGapTuple x i m r = (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
        (if h : i.val + (r.val + 1) < N then x ⟨i.val + (r.val + 1), h⟩ - x i else 0) :=
    fun _ _ ↦ rfl
  let F : ℝ → (Fin K → Fin N × Fin N → ℝ) → ℝ := fun α g ↦
    O (vecGapTuple (dysonChain δ (extendNoise g) (d_α α) K) i m)
  have hF_meas : ∀ α : ℝ, Measurable (F α) := fun α ↦ by
    refine hO_meas.comp (measurable_pi_iff.mpr fun r ↦ ?_)
    have hfun : (fun g : Fin K → Fin N × Fin N → ℝ ↦
        vecGapTuple (dysonChain δ (extendNoise g) (d_α α) K) i m r) =
      fun g ↦ (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
        (if h : i.val + (r.val + 1) < N then
          dysonChain δ (extendNoise g) (d_α α) K ⟨i.val + (r.val + 1), h⟩ -
            dysonChain δ (extendNoise g) (d_α α) K i else 0) := rfl
    rw [hfun]
    refine measurable_const.mul ?_
    by_cases hr : i.val + (r.val + 1) < N
    · simp only [hr, ↓reduceDIte]
      exact ((measurable_pi_apply ⟨i.val + (r.val + 1), hr⟩).comp
        (measurable_dysonChain K δ (d_α α) K)).sub
        ((measurable_pi_apply i).comp (measurable_dysonChain K δ (d_α α) K))
    · simp only [hr, ↓reduceDIte]; exact measurable_const
  have hF_int : ∀ α : ℝ, Integrable (F α) (dysonChainMeasure N K) := fun α ↦
    Integrable.of_bound (hF_meas α).aestronglyMeasurable B_O
      (ae_of_all _ fun g ↦ by rw [Real.norm_eq_abs]; exact hO_bd _)
  let Φ : ℝ → ℝ := fun α ↦ ∫ g, F α g ∂dysonChainMeasure N K
  have hΦ0 : Φ 0 = ∫ g, O (vecGapTuple (dysonChain δ (extendNoise g) d₀ K) i m)
      ∂dysonChainMeasure N K := by
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    have hd0 : d_α 0 = d₀ := by ext b; simp [d_α]
    dsimp only [F]; rw [hd0]
  have hΦ1 : Φ 1 = ∫ g, O (vecGapTuple (dysonChain δ (extendNoise g) d₁ K) i m)
      ∂dysonChainMeasure N K := by
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    have hd1 : d_α 1 = d₁ := by ext b; simp [d_α, v]
    dsimp only [F]; rw [hd1]
  rw [← hΦ0, ← hΦ1]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine abs_sub_le_of_local_lipschitz fun α hα ↦ ?_
  -- Global Weyl Lipschitz bound for `|F β g - F α g|`.
  have hWeyl : ∀ β : ℝ, ∀ g : Fin K → Fin N × Fin N → ℝ,
      |F β g - F α g| ≤ (2 * L_O * (m : ℝ) * (N : ℝ) * V) * |β - α| := fun β g ↦ by
    have hdiff_d : ∀ b : Fin N, |d_α β b - d_α α b| ≤ |β - α| * V := fun b ↦ by
      have : d_α β b - d_α α b = (β - α) * v b := by dsimp only [d_α]; ring
      rw [this, abs_mul]; exact mul_le_mul_of_nonneg_left (hv_bd b) (abs_nonneg _)
    have hpt : ∀ a : Fin N,
        |dysonChain δ (extendNoise g) (d_α β) K a -
         dysonChain δ (extendNoise g) (d_α α) K a| ≤ |β - α| * V := fun a ↦ by
      have h1 := abs_dysonChain_sub_le δ (extendNoise g) (mul_nonneg (abs_nonneg _) hV_pos.le)
        hdiff_d K a
      have hpow : Real.sqrt (1 - δ) ^ K ≤ 1 :=
        pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by linarith))
      calc _ ≤ Real.sqrt (1 - δ) ^ K * (|β - α| * V) := h1
        _ ≤ 1 * (|β - α| * V) :=
            mul_le_mul_of_nonneg_right hpow (mul_nonneg (abs_nonneg _) hV_pos.le)
        _ = |β - α| * V := one_mul _
    calc |F β g - F α g|
        ≤ L_O * ∑ r : Fin m,
            |vecGapTuple (dysonChain δ (extendNoise g) (d_α β) K) i m r -
             vecGapTuple (dysonChain δ (extendNoise g) (d_α α) K) i m r| := hO_lip _ _
      _ ≤ L_O * ∑ _r : Fin m, (2 * (N : ℝ) * (|β - α| * V)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) hLO
          have hr : i.val + (r.val + 1) < N := by omega
          rw [hvg, hvg]; simp only [hr, ↓reduceDIte, ← mul_sub]; rw [abs_mul]
          have hsub : |(dysonChain δ (extendNoise g) (d_α β) K ⟨i.val + (r.val + 1), hr⟩ -
                dysonChain δ (extendNoise g) (d_α β) K i) -
               (dysonChain δ (extendNoise g) (d_α α) K ⟨i.val + (r.val + 1), hr⟩ -
                dysonChain δ (extendNoise g) (d_α α) K i)| ≤ 2 * (|β - α| * V) := by
            have heq : (dysonChain δ (extendNoise g) (d_α β) K ⟨i.val + (r.val + 1), hr⟩ -
                  dysonChain δ (extendNoise g) (d_α β) K i) -
                 (dysonChain δ (extendNoise g) (d_α α) K ⟨i.val + (r.val + 1), hr⟩ -
                  dysonChain δ (extendNoise g) (d_α α) K i) =
                (dysonChain δ (extendNoise g) (d_α β) K ⟨i.val + (r.val + 1), hr⟩ -
                  dysonChain δ (extendNoise g) (d_α α) K ⟨i.val + (r.val + 1), hr⟩) -
                (dysonChain δ (extendNoise g) (d_α β) K i -
                  dysonChain δ (extendNoise g) (d_α α) K i) := by ring
            rw [heq]
            exact (abs_sub _ _).trans (by linarith [hpt ⟨i.val + (r.val + 1), hr⟩, hpt i])
          calc _ ≤ (N : ℝ) * (2 * (|β - α| * V)) :=
                mul_le_mul hNρ_le hsub (abs_nonneg _) hN_pos.le
            _ = 2 * (N : ℝ) * (|β - α| * V) := by ring
      _ = (2 * L_O * (m : ℝ) * (N : ℝ) * V) * |β - α| := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Pick small gap cutoff `r₀ > 0` via continuity from above.
  let Bad_simp : Set (Fin K → Fin N × Fin N → ℝ) :=
    {g | ¬ ∀ k : Fin K, StrictMono (dysonChain δ (extendNoise g) (d_α α) (k.val + 1))}
  have hBad_simp_zero : dysonChainMeasure N K Bad_simp = 0 :=
    ae_iff.mp (ae_strictMono_dysonChain_all hN hδ0 hδ1 (d_α α))
  let Bad_m : Set (Fin K → Fin N × Fin N → ℝ) :=
    toMeasurable (dysonChainMeasure N K) Bad_simp
  have hBadm_meas : MeasurableSet Bad_m := measurableSet_toMeasurable _ _
  have hBadm_zero : dysonChainMeasure N K Bad_m = 0 := by
    rw [measure_toMeasurable]; exact hBad_simp_zero
  let S_gap : ℝ → Set (Fin K → Fin N × Fin N → ℝ) := fun r ↦
    Bad_mᶜ ∩ {g | ∃ k : Fin K, ∃ p q : Fin N, p < q ∧
      dysonChain δ (extendNoise g) (d_α α) (k.val + 1) q -
        dysonChain δ (extendNoise g) (d_α α) (k.val + 1) p < r}
  have hSgap_meas : ∀ r : ℝ, MeasurableSet (S_gap r) := fun r ↦ by
    have heq : {g : Fin K → Fin N × Fin N → ℝ | ∃ k : Fin K, ∃ p q : Fin N, p < q ∧
        dysonChain δ (extendNoise g) (d_α α) (k.val + 1) q -
          dysonChain δ (extendNoise g) (d_α α) (k.val + 1) p < r} =
        ⋃ k : Fin K, ⋃ p : Fin N, ⋃ q : Fin N, ⋃ (_ : p < q),
          {g | dysonChain δ (extendNoise g) (d_α α) (k.val + 1) q -
            dysonChain δ (extendNoise g) (d_α α) (k.val + 1) p < r} := by
      ext g; simp
    refine hBadm_meas.compl.inter ?_
    rw [heq]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun p ↦
      MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ ?_
    exact measurableSet_lt
      (((measurable_pi_apply q).comp (measurable_dysonChain K δ (d_α α) (k.val + 1))).sub
        ((measurable_pi_apply p).comp (measurable_dysonChain K δ (d_α α) (k.val + 1))))
      measurable_const
  have hSgap_inter_empty : ⋂ n : ℕ, S_gap (((n : ℝ) + 1)⁻¹) = ∅ := by
    ext g; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hall
    have hnb : g ∉ Bad_simp := fun hs ↦ (hall 0).1 (subset_toMeasurable _ _ hs)
    have hsimp :
        ∀ k : Fin K, StrictMono (dysonChain δ (extendNoise g) (d_α α) (k.val + 1)) := by
      simpa only [Bad_simp, Set.mem_ofPred_eq, not_not] using hnb
    let triples : Finset (Fin K × Fin N × Fin N) := Finset.univ.filter fun t ↦ t.2.1 < t.2.2
    by_cases hne : triples.Nonempty
    · let gapFn : Fin K × Fin N × Fin N → ℝ := fun t ↦
        dysonChain δ (extendNoise g) (d_α α) (t.1.val + 1) t.2.2 -
          dysonChain δ (extendNoise g) (d_α α) (t.1.val + 1) t.2.1
      obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := triples.exists_min_image gapFn hne
      have hmin_pos : 0 < gapFn t₀ :=
        sub_pos.mpr (hsimp t₀.1 (Finset.mem_filter.mp ht₀_mem).2)
      obtain ⟨n, hn⟩ := exists_nat_gt (gapFn t₀)⁻¹
      have hinv_lt : ((n : ℝ) + 1)⁻¹ < gapFn t₀ := by
        rw [inv_lt_comm₀ (by positivity) hmin_pos]; linarith
      obtain ⟨k, p, q, hpq, hlt⟩ := (hall n).2
      have hge := ht₀_min (k, p, q) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩)
      linarith
    · obtain ⟨k, p, q, hpq, _⟩ := (hall 0).2
      exact hne ⟨(k, p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩⟩
  have hSgap_tendsto :
      Tendsto (fun n : ℕ ↦ (dysonChainMeasure N K).real (S_gap (((n : ℝ) + 1)⁻¹)))
        atTop (𝓝 0) := by
    have hanti : Antitone (fun n : ℕ ↦ S_gap (((n : ℝ) + 1)⁻¹)) :=
      fun a b hab g ⟨hg, k, p, q, hpq, hlt⟩ ↦
        ⟨hg, k, p, q, hpq, lt_of_lt_of_le hlt (inv_anti₀ (by positivity) (by gcongr))⟩
    have ht := MeasureTheory.tendsto_measure_iInter_atTop
      (fun n : ℕ ↦ (hSgap_meas (((n : ℝ) + 1)⁻¹)).nullMeasurableSet) hanti
      ⟨0, measure_ne_top (dysonChainMeasure N K) _⟩
    rw [hSgap_inter_empty, measure_empty] at ht
    have hreal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
    simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real] using hreal
  set C_W : ℝ := 2 * L_O * (m : ℝ) * (N : ℝ) * V + 1
  have hCW_pos : 0 < C_W := by dsimp only [C_W]; positivity
  obtain ⟨n₀, hn₀⟩ :=
    (Metric.tendsto_atTop.mp hSgap_tendsto) (ε / (2 * C_W)) (by positivity)
  set r₀ : ℝ := ((n₀ : ℝ) + 1)⁻¹
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hSgap_prob :
      (dysonChainMeasure N K).real (S_gap r₀) * (2 * L_O * (m : ℝ) * (N : ℝ) * V) ≤
        ε / 2 := by
    have h1 := hn₀ n₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
    have h2 : (dysonChainMeasure N K).real (S_gap r₀) * C_W ≤ ε / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_W)).mp h1.le
      linarith
    have h3 : 2 * L_O * (m : ℝ) * (N : ℝ) * V ≤ C_W := by dsimp only [C_W]; linarith
    exact (mul_le_mul_of_nonneg_left h3 measureReal_nonneg).trans h2
  set C_rem : ℝ := 32 * L_O * (m : ℝ) * (N : ℝ) * (K : ℝ) * V ^ 2 / r₀ + 1
  have hCrem_pos : 0 < C_rem := by dsimp only [C_rem]; positivity
  set η : ℝ := min (r₀ / (4 * V)) (ε / (2 * C_rem))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  refine ⟨η, hη_pos, fun β _ hdist ↦ ?_⟩
  let G_sep : Set (Fin K → Fin N × Fin N → ℝ) := Bad_mᶜ \ S_gap r₀
  let T_osc : (Fin K → Fin N × Fin N → ℝ) → ℝ := fun g ↦
    L_O * (N : ℝ) * ∑ r : Fin m,
      |(dysonTangentProp δ (extendNoise g) (d_α α) 0 K *ᵥ v)
          ⟨i.val + (r.val + 1), by omega⟩ -
       (dysonTangentProp δ (extendNoise g) (d_α α) 0 K *ᵥ v) i|
  have hT_meas : Measurable T_osc := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦ ?_)
    have hm_mv : ∀ a : Fin N, Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
        (dysonTangentProp δ (extendNoise g) (d_α α) 0 K *ᵥ v) a) := fun a ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun b _ ↦
        (measurable_dysonTangentProp δ (d_α α) 0 K a b).mul measurable_const
    exact continuous_abs.measurable.comp ((hm_mv _).sub (hm_mv i))
  have hT_bd : ∀ g : Fin K → Fin N × Fin N → ℝ,
      |T_osc g| ≤ 2 * L_O * (m : ℝ) * (N : ℝ) * V := by
    intro g
    have hT_nn : 0 ≤ T_osc g :=
      mul_nonneg (mul_nonneg hLO hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [abs_of_nonneg hT_nn]
    have hmv_bd : ∀ a : Fin N,
        |(dysonTangentProp δ (extendNoise g) (d_α α) 0 K *ᵥ v) a| ≤ V := fun a ↦ by
      simp only [Matrix.mulVec, dotProduct]
      calc |∑ b : Fin N, dysonTangentProp δ (extendNoise g) (d_α α) 0 K a b * v b|
          ≤ ∑ b : Fin N, |dysonTangentProp δ (extendNoise g) (d_α α) 0 K a b * v b| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b : Fin N, dysonTangentProp δ (extendNoise g) (d_α α) 0 K a b * V := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (dysonTangentProp_nonneg _ _ _ _ _ _ _)]
            exact mul_le_mul_of_nonneg_left (hv_bd b) (dysonTangentProp_nonneg _ _ _ _ _ _ _)
        _ = (∑ b : Fin N, dysonTangentProp δ (extendNoise g) (d_α α) 0 K a b) * V :=
            (Finset.sum_mul _ _ _).symm
        _ = V := by rw [dysonTangentProp_row_sum, one_mul]
    calc T_osc g ≤ L_O * (N : ℝ) * ∑ _r : Fin m, (2 * V) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_)
            (mul_nonneg hLO hN_pos.le)
          exact (abs_sub _ _).trans
            (by linarith [hmv_bd ⟨i.val + (r.val + 1), by omega⟩, hmv_bd i])
      _ = 2 * L_O * (m : ℝ) * (N : ℝ) * V := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hT_int : Integrable T_osc (dysonChainMeasure N K) :=
    Integrable.of_bound hT_meas.aestronglyMeasurable (2 * L_O * (m : ℝ) * (N : ℝ) * V)
      (ae_of_all _ fun g ↦ by rw [Real.norm_eq_abs]; exact hT_bd g)
  have hT_int_le : ∫ g, T_osc g ∂dysonChainMeasure N K ≤ M := by
    have hsum : ∫ g, T_osc g ∂dysonChainMeasure N K =
        L_O * (N : ℝ) * ∑ r : Fin m,
          ∫ g, |(dysonTangentProp δ (extendNoise g) (d_α α) 0 K *ᵥ v)
              ⟨i.val + (r.val + 1), by omega⟩ -
            (dysonTangentProp δ (extendNoise g) (d_α α) 0 K *ᵥ v) i|
            ∂dysonChainMeasure N K := by
      dsimp only [T_osc]
      rw [integral_const_mul, integral_finsetSum]
      intro r _
      have hm_mv : ∀ a : Fin N, Measurable (fun g : Fin K → Fin N × Fin N → ℝ ↦
          (dysonTangentProp δ (extendNoise g) (d_α α) 0 K *ᵥ v) a) := fun a ↦ by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.measurable_sum Finset.univ fun b _ ↦
          (measurable_dysonTangentProp δ (d_α α) 0 K a b).mul measurable_const
      refine Integrable.of_bound
        (continuous_abs.measurable.comp ((hm_mv _).sub (hm_mv i))).aestronglyMeasurable
        (2 * V) (ae_of_all _ fun g ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      have hmv_bd : ∀ a : Fin N,
          |(dysonTangentProp δ (extendNoise g) (d_α α) 0 K *ᵥ v) a| ≤ V := fun a ↦ by
        simp only [Matrix.mulVec, dotProduct]
        calc |∑ b : Fin N, dysonTangentProp δ (extendNoise g) (d_α α) 0 K a b * v b|
            ≤ ∑ b : Fin N, |dysonTangentProp δ (extendNoise g) (d_α α) 0 K a b * v b| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b : Fin N, dysonTangentProp δ (extendNoise g) (d_α α) 0 K a b * V := by
              refine Finset.sum_le_sum fun b _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (dysonTangentProp_nonneg _ _ _ _ _ _ _)]
              exact mul_le_mul_of_nonneg_left (hv_bd b) (dysonTangentProp_nonneg _ _ _ _ _ _ _)
          _ = V := by rw [← Finset.sum_mul, dysonTangentProp_row_sum, one_mul]
      exact (abs_sub _ _).trans (by linarith [hmv_bd ⟨i.val + (r.val + 1), by omega⟩, hmv_bd i])
    rw [hsum]; exact hM α hα
  -- Pointwise bound on `G_sep` via `dysonChain_first_order_taylor`.
  have hgood_pt : ∀ g ∈ G_sep,
      |F β g - F α g| ≤ (T_osc g + ε / 2) * |β - α| := by
    intro g ⟨hg_nb, hg_ng⟩
    have hgap_g : ∀ k < K, ∀ p q : Fin N, p < q →
        r₀ ≤ dysonChain δ (extendNoise g) (d_α α) (k + 1) q -
          dysonChain δ (extendNoise g) (d_α α) (k + 1) p := by
      intro k hk p q hpq
      by_contra hlt; push Not at hlt
      exact hg_ng ⟨hg_nb, ⟨k, hk⟩, p, q, hpq, hlt⟩
    have htV : |β - α| * V ≤ r₀ / 4 := by
      have h1 : η ≤ r₀ / (4 * V) := min_le_left _ _
      have h2 : |β - α| ≤ r₀ / (4 * V) := hdist.trans h1
      have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * V)).mp h2
      linarith
    have hd_eq : (fun b ↦ d_α α b + (β - α) * v b) = d_α β := by
      ext b; dsimp only [d_α]; ring
    have htay := dysonChain_first_order_taylor hδ0.le (extendNoise g) (d_α α) v
      hV_pos.le hr₀_pos hv_bd htV hgap_g K le_rfl
    rw [hd_eq] at htay
    have hsqK_le : Real.sqrt (1 - δ) ^ K ≤ 1 :=
      pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by linarith))
    have hsqK_nn : 0 ≤ Real.sqrt (1 - δ) ^ K := pow_nonneg (Real.sqrt_nonneg _) K
    have hrem_le :
        32 * L_O * (m : ℝ) * (N : ℝ) * (K : ℝ) * V ^ 2 / r₀ * |β - α| ≤ ε / 2 := by
      have h1 : |β - α| ≤ ε / (2 * C_rem) := hdist.trans (min_le_right _ _)
      have h2 : C_rem * |β - α| ≤ ε / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C_rem)).mp h1
        linarith
      have h3 : 32 * L_O * (m : ℝ) * (N : ℝ) * (K : ℝ) * V ^ 2 / r₀ ≤ C_rem := by
        dsimp only [C_rem]; linarith
      exact (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)).trans h2
    calc |F β g - F α g|
        ≤ L_O * ∑ r : Fin m,
            |vecGapTuple (dysonChain δ (extendNoise g) (d_α β) K) i m r -
             vecGapTuple (dysonChain δ (extendNoise g) (d_α α) K) i m r| := hO_lip _ _
      _ ≤ L_O * ∑ r : Fin m,
            ((N : ℝ) * (|(dysonTangentProp δ (extendNoise g) (d_α α) 0 K *ᵥ v)
                ⟨i.val + (r.val + 1), by omega⟩ -
              (dysonTangentProp δ (extendNoise g) (d_α α) 0 K *ᵥ v) i| * |β - α| +
              32 * (K : ℝ) * (|β - α| * V) ^ 2 / r₀)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) hLO
          have hr : i.val + (r.val + 1) < N := by omega
          rw [hvg, hvg]; simp only [hr, ↓reduceDIte, ← mul_sub]; rw [abs_mul]
          set a := (⟨i.val + (r.val + 1), hr⟩ : Fin N)
          set zβ := dysonChain δ (extendNoise g) (d_α β) K
          set zα := dysonChain δ (extendNoise g) (d_α α) K
          set qv := dysonTangentProp δ (extendNoise g) (d_α α) 0 K *ᵥ v
          have h1 := htay a
          have h2 := htay i
          have hdecomp : (zβ a - zβ i) - (zα a - zα i) =
              ((zβ a - zα a - (β - α) * Real.sqrt (1 - δ) ^ K * qv a) -
               (zβ i - zα i - (β - α) * Real.sqrt (1 - δ) ^ K * qv i)) +
              (β - α) * Real.sqrt (1 - δ) ^ K * (qv a - qv i) := by ring
          have hdiff_le : |(zβ a - zβ i) - (zα a - zα i)| ≤
              |qv a - qv i| * |β - α| + 32 * (K : ℝ) * (|β - α| * V) ^ 2 / r₀ := by
            rw [hdecomp]
            have hlin : |(β - α) * Real.sqrt (1 - δ) ^ K * (qv a - qv i)| ≤
                |qv a - qv i| * |β - α| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hsqK_nn]
              calc |β - α| * Real.sqrt (1 - δ) ^ K * |qv a - qv i|
                  ≤ |β - α| * 1 * |qv a - qv i| :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hsqK_le (abs_nonneg _)) (abs_nonneg _)
                _ = |qv a - qv i| * |β - α| := by ring
            have herr : |(zβ a - zα a - (β - α) * Real.sqrt (1 - δ) ^ K * qv a) -
                (zβ i - zα i - (β - α) * Real.sqrt (1 - δ) ^ K * qv i)| ≤
                32 * (K : ℝ) * (|β - α| * V) ^ 2 / r₀ := by
              calc _ ≤ |zβ a - zα a - (β - α) * Real.sqrt (1 - δ) ^ K * qv a| +
                      |zβ i - zα i - (β - α) * Real.sqrt (1 - δ) ^ K * qv i| := abs_sub _ _
                _ ≤ 16 * (K : ℝ) * (|β - α| * V) ^ 2 / r₀ +
                      16 * (K : ℝ) * (|β - α| * V) ^ 2 / r₀ := add_le_add h1 h2
                _ = 32 * (K : ℝ) * (|β - α| * V) ^ 2 / r₀ := by ring
            calc _ ≤ _ + _ := abs_add_le _ _
              _ ≤ 32 * (K : ℝ) * (|β - α| * V) ^ 2 / r₀ + |qv a - qv i| * |β - α| :=
                  add_le_add herr hlin
              _ = _ := add_comm _ _
          exact mul_le_mul hNρ_le hdiff_le (abs_nonneg _) hN_pos.le
      _ = (T_osc g + 32 * L_O * (m : ℝ) * (N : ℝ) * (K : ℝ) * V ^ 2 / r₀ * |β - α|) *
            |β - α| := by
          dsimp only [T_osc]
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (T_osc g + ε / 2) * |β - α| :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl hrem_le) (abs_nonneg _)
  -- Integrate over `G_sep`, `S_gap r₀`, and `Bad_m`.
  let boundFn : (Fin K → Fin N × Fin N → ℝ) → ℝ := fun g ↦
    (T_osc g + ε / 2) * |β - α| +
    (S_gap r₀).indicator (fun _ ↦ (2 * L_O * (m : ℝ) * (N : ℝ) * V) * |β - α|) g +
    Bad_m.indicator (fun _ ↦ (2 * L_O * (m : ℝ) * (N : ℝ) * V) * |β - α|) g
  have hpt_bd : ∀ g : Fin K → Fin N × Fin N → ℝ,
      |F β g - F α g| ≤ boundFn g := fun g ↦ by
    have hT_nn : 0 ≤ (T_osc g + ε / 2) * |β - α| := by
      have : 0 ≤ T_osc g :=
        mul_nonneg (mul_nonneg hLO hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      positivity
    have hW_nn : 0 ≤ (2 * L_O * (m : ℝ) * (N : ℝ) * V) * |β - α| := by positivity
    dsimp only [boundFn]
    by_cases hbm : g ∈ Bad_m
    · rw [Set.indicator_of_mem hbm]
      have h1 := hWeyl β g
      have h2 : 0 ≤ (S_gap r₀).indicator
          (fun _ ↦ (2 * L_O * (m : ℝ) * (N : ℝ) * V) * |β - α|) g :=
        Set.indicator_nonneg (fun _ _ ↦ hW_nn) g
      linarith
    · by_cases hsg : g ∈ S_gap r₀
      · rw [Set.indicator_of_mem hsg, Set.indicator_of_notMem hbm]
        have h1 := hWeyl β g
        linarith
      · rw [Set.indicator_of_notMem hsg, Set.indicator_of_notMem hbm, add_zero, add_zero]
        exact hgood_pt g ⟨hbm, hsg⟩
  have h1_int : Integrable (fun g ↦ (T_osc g + ε / 2) * |β - α|) (dysonChainMeasure N K) :=
    (hT_int.add (integrable_const (ε / 2))).mul_const |β - α|
  have h2_int : Integrable (fun g ↦ (S_gap r₀).indicator
      (fun _ ↦ (2 * L_O * (m : ℝ) * (N : ℝ) * V) * |β - α|) g) (dysonChainMeasure N K) :=
    (integrable_const _).indicator (hSgap_meas r₀)
  have h3_int : Integrable (fun g ↦ Bad_m.indicator
      (fun _ ↦ (2 * L_O * (m : ℝ) * (N : ℝ) * V) * |β - α|) g) (dysonChainMeasure N K) :=
    (integrable_const _).indicator hBadm_meas
  have hbound_int : Integrable boundFn (dysonChainMeasure N K) := (h1_int.add h2_int).add h3_int
  have hbm_real : (dysonChainMeasure N K).real Bad_m = 0 := by
    rw [Measure.real, hBadm_zero, ENNReal.toReal_zero]
  have hint_eq : ∫ g, boundFn g ∂dysonChainMeasure N K =
      ((∫ g, T_osc g ∂dysonChainMeasure N K) + ε / 2) * |β - α| +
      (dysonChainMeasure N K).real (S_gap r₀) *
        (2 * L_O * (m : ℝ) * (N : ℝ) * V) * |β - α| := by
    have h12_int : Integrable (fun g ↦ (T_osc g + ε / 2) * |β - α| +
        (S_gap r₀).indicator (fun _ ↦ (2 * L_O * (m : ℝ) * (N : ℝ) * V) * |β - α|) g)
        (dysonChainMeasure N K) := h1_int.add h2_int
    dsimp only [boundFn]
    rw [integral_add h12_int h3_int, integral_add h1_int h2_int,
      integral_mul_const, integral_add hT_int (integrable_const _), integral_const,
      probReal_univ, one_smul, integral_indicator_const _ (hSgap_meas r₀), smul_eq_mul,
      integral_indicator_const _ hBadm_meas, smul_eq_mul, hbm_real, zero_mul, add_zero]
    ring
  calc |Φ β - Φ α|
      = |∫ g, (F β g - F α g) ∂dysonChainMeasure N K| := by
          dsimp only [Φ]; rw [← integral_sub (hF_int β) (hF_int α)]
    _ ≤ ∫ g, |F β g - F α g| ∂dysonChainMeasure N K := abs_integral_le_integral_abs
    _ ≤ ∫ g, boundFn g ∂dysonChainMeasure N K :=
          integral_mono ((hF_int β).sub (hF_int α)).abs hbound_int hpt_bd
    _ = ((∫ g, T_osc g ∂dysonChainMeasure N K) + ε / 2 +
          (dysonChainMeasure N K).real (S_gap r₀) * (2 * L_O * (m : ℝ) * (N : ℝ) * V)) *
            |β - α| := by rw [hint_eq]; ring
    _ ≤ (M + ε) * |β - α| :=
          mul_le_mul_of_nonneg_right (by linarith only [hT_int_le, hSgap_prob]) (abs_nonneg _)

end TangentLinearization

/-! ### Section 2: Exact macro-block snapshot law -/

section BlockSnapshots

private def appendNoise {N K₁ K₂ : ℕ}
    (g₁ : Fin K₁ → Fin N × Fin N → ℝ) (g₂ : Fin K₂ → Fin N × Fin N → ℝ) :
    Fin (K₁ + K₂) → Fin N × Fin N → ℝ :=
  fun i ↦ if h : i.val < K₁ then g₁ ⟨i.val, h⟩ else g₂ ⟨i.val - K₁, by omega⟩

private lemma extendNoise_append_lt {N K₁ K₂ : ℕ}
    (g₁ : Fin K₁ → Fin N × Fin N → ℝ) (g₂ : Fin K₂ → Fin N × Fin N → ℝ)
    {k : ℕ} (hk : k < K₁) :
    extendNoise (appendNoise g₁ g₂) k = extendNoise g₁ k := by
  have hk12 : k < K₁ + K₂ := Nat.lt_add_right K₂ hk
  rw [extendNoise_of_lt _ hk12, extendNoise_of_lt _ hk]
  simp [appendNoise, hk]

private lemma extendNoise_append_add {N K₁ K₂ : ℕ}
    (g₁ : Fin K₁ → Fin N × Fin N → ℝ) (g₂ : Fin K₂ → Fin N × Fin N → ℝ)
    {r : ℕ} (hr : r < K₂) :
    extendNoise (appendNoise g₁ g₂) (K₁ + r) = extendNoise g₂ r := by
  have hkr : K₁ + r < K₁ + K₂ := Nat.add_lt_add_left hr K₁
  rw [extendNoise_of_lt _ hkr, extendNoise_of_lt _ hr]
  simp only [appendNoise, not_lt.mpr (Nat.le_add_right K₁ r), ↓reduceDIte,
    Nat.add_sub_cancel_left]

private lemma map_dysonChainMeasure_congr {N K₁ K₂ : ℕ} (hK : K₁ = K₂) {α : Type*}
    [MeasurableSpace α] (F : (ℕ → Fin N × Fin N → ℝ) → α) :
    (dysonChainMeasure N K₁).map (fun g ↦ F (extendNoise g)) =
    (dysonChainMeasure N K₂).map (fun g ↦ F (extendNoise g)) := by
  subst hK; rfl

private theorem measurePreserving_appendNoise (N K₁ K₂ : ℕ) :
    MeasurePreserving
      (fun p : (Fin K₁ → Fin N × Fin N → ℝ) × (Fin K₂ → Fin N × Fin N → ℝ) ↦
        appendNoise p.1 p.2)
      ((dysonChainMeasure N K₁).prod (dysonChainMeasure N K₂))
      (dysonChainMeasure N (K₁ + K₂)) := by
  let eFin : Fin K₁ ⊕ Fin K₂ ≃ Fin (K₁ + K₂) := finSumFinEquiv
  let e1 := (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : Fin K₁ ⊕ Fin K₂ ↦ Fin N × Fin N → ℝ)).symm
  let e2 := MeasurableEquiv.piCongrLeft
    (fun _ : Fin (K₁ + K₂) ↦ Fin N × Fin N → ℝ) eFin
  have h1 : MeasurePreserving e1
      ((dysonChainMeasure N K₁).prod (dysonChainMeasure N K₂))
      (Measure.pi fun _ : Fin K₁ ⊕ Fin K₂ ↦ gaussianMatrixMeasure N) :=
    (measurePreserving_sumPiEquivProdPi
      (fun _ : Fin K₁ ⊕ Fin K₂ ↦ gaussianMatrixMeasure N)).symm _
  have h2 : MeasurePreserving e2
      (Measure.pi fun _ : Fin K₁ ⊕ Fin K₂ ↦ gaussianMatrixMeasure N)
      (dysonChainMeasure N (K₁ + K₂)) :=
    measurePreserving_piCongrLeft (fun _ : Fin (K₁ + K₂) ↦ gaussianMatrixMeasure N) eFin
  have hcomp := h2.comp h1
  have hfun : (e2 ∘ e1) =
      fun p : (Fin K₁ → Fin N × Fin N → ℝ) × (Fin K₂ → Fin N × Fin N → ℝ) ↦
        appendNoise p.1 p.2 := by
    ext ⟨g₁, g₂⟩ i a
    change e2 (e1 (g₁, g₂)) i a = appendNoise g₁ g₂ i a
    simp only [e2, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, cast_eq, appendNoise]
    by_cases hi : i.val < K₁
    · have hsymm : eFin.symm i = Sum.inl ⟨i.val, hi⟩ := by
        apply eFin.injective
        simp [eFin, finSumFinEquiv_apply_left]
      simp only [hsymm, hi, ↓reduceDIte]; rfl
    · have hsymm : eFin.symm i = Sum.inr ⟨i.val - K₁, by omega⟩ := by
        apply eFin.injective
        simp only [eFin, Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.ext_iff,
          Fin.val_natAdd]
        omega
      simp only [hsymm, hi, ↓reduceDIte]; rfl
  rwa [hfun] at hcomp

/-- **Exact macro-block snapshot law**: for `B ≥ 1`, `δ_macro ∈ [0, 1)`, and
`δ_micro = 1 - (1 - δ_macro)^(1/B)`, the joint law of the `J + 1` macro-block snapshots
`(dysonChain δ_micro (extendNoise g) x₀ (j * B))_{j ≤ J}` under `dysonChainMeasure N (J * B)`
equals the joint law of `(dysonChain δ_macro (extendNoise g') x₀ j)_{j ≤ J}` under
`dysonChainMeasure N J`. -/
theorem map_dysonChain_block_snapshots {N B : ℕ} (hB : 1 ≤ B)
    {δ_macro : ℝ} (hδ0 : 0 ≤ δ_macro) (hδ1 : δ_macro < 1) (x₀ : Fin N → ℝ) :
    ∀ J : ℕ,
      let δ_micro : ℝ := 1 - (1 - δ_macro) ^ ((B : ℝ)⁻¹)
      (dysonChainMeasure N (J * B)).map
        (fun g (j : Fin (J + 1)) ↦ dysonChain δ_micro (extendNoise g) x₀ (j.val * B)) =
      (dysonChainMeasure N J).map
        (fun g (j : Fin (J + 1)) ↦ dysonChain δ_macro (extendNoise g) x₀ j.val)
  | 0 => by
    intro δ_micro
    rw [map_dysonChainMeasure_congr (Nat.zero_mul B)
      (fun g (j : Fin 1) ↦ dysonChain δ_micro g x₀ (j.val * B))]
    congr 1; ext g j a
    obtain rfl : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    simp
  | J + 1 => by
    intro δ_micro
    have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
    have h1m_pos : 0 < 1 - δ_macro := by linarith
    have hpow_le1 : (1 - δ_macro) ^ ((B : ℝ)⁻¹) ≤ 1 :=
      Real.rpow_le_one h1m_pos.le (by linarith) (by positivity)
    have hpow_nn : 0 ≤ (1 - δ_macro) ^ ((B : ℝ)⁻¹) := Real.rpow_nonneg h1m_pos.le _
    have hδm0 : 0 ≤ δ_micro := by dsimp only [δ_micro]; linarith
    have hδm1 : δ_micro ≤ 1 := by dsimp only [δ_micro]; linarith
    have hδm_pow : 1 - (1 - δ_micro) ^ B = δ_macro := by
      have h1 : (1 - δ_micro) ^ B = ((1 - δ_macro) ^ ((B : ℝ)⁻¹)) ^ (B : ℝ) := by
        dsimp only [δ_micro]; rw [sub_sub_cancel, Real.rpow_natCast]
      rw [h1, ← Real.rpow_mul h1m_pos.le, inv_mul_cancel₀ hB_pos.ne', Real.rpow_one]
      ring
    have ih := map_dysonChain_block_snapshots hB hδ0 hδ1 x₀ J
    have hmp_L := measurePreserving_appendNoise N (J * B) B
    have hmp_R := measurePreserving_appendNoise N J 1
    let φ_L : (Fin (J * B + B) → Fin N × Fin N → ℝ) → (Fin (J + 2) → Fin N → ℝ) :=
      fun g j ↦ dysonChain δ_micro (extendNoise g) x₀ (j.val * B)
    let φ_R : (Fin (J + 1) → Fin N × Fin N → ℝ) → (Fin (J + 2) → Fin N → ℝ) :=
      fun g j ↦ dysonChain δ_macro (extendNoise g) x₀ j.val
    have hm_L : Measurable φ_L :=
      measurable_pi_iff.mpr fun j ↦ measurable_dysonChain (J * B + B) δ_micro x₀ (j.val * B)
    have hm_R : Measurable φ_R :=
      measurable_pi_iff.mpr fun j ↦ measurable_dysonChain (J + 1) δ_macro x₀ j.val
    rw [map_dysonChainMeasure_congr (Nat.succ_mul J B)
      (fun g (j : Fin (J + 2)) ↦ dysonChain δ_micro g x₀ (j.val * B))]
    change (dysonChainMeasure N (J * B + B)).map φ_L = (dysonChainMeasure N (J + 1)).map φ_R
    rw [← hmp_L.map_eq, ← hmp_R.map_eq,
      Measure.map_map hm_L hmp_L.measurable, Measure.map_map hm_R hmp_R.measurable]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (hm_L.comp hmp_L.measurable) hs,
      Measure.map_apply (hm_R.comp hmp_R.measurable) hs,
      Measure.prod_apply ((hm_L.comp hmp_L.measurable) hs),
      Measure.prod_apply ((hm_R.comp hmp_R.measurable) hs)]
    let snocV :
        (Fin (J + 1) → Fin N → ℝ) → (Fin N → ℝ) → (Fin (J + 2) → Fin N → ℝ) :=
      fun tr v ↦ Fin.snoc (α := fun _ ↦ Fin N → ℝ) tr v
    let K_fn : (Fin (J + 1) → Fin N → ℝ) → ℝ≥0∞ := fun tr ↦
      gaussianMatrixMeasure N {x | snocV tr (dysonStep δ_macro x (tr (Fin.last J))) ∈ s}
    have hK_meas : Measurable K_fn := by
      have hm_pair : Measurable
          (fun p : (Fin (J + 1) → Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
            snocV p.1 (dysonStep δ_macro p.2 (p.1 (Fin.last J)))) := by
        refine measurable_pi_iff.mpr fun j ↦ ?_
        refine Fin.lastCases ?_ (fun r ↦ ?_) j
        · simp only [snocV, Fin.snoc_last]
          refine measurable_eigAsc_of_measurable ?_
            (fun p ↦ isHermitian_matrixOUMix _ (isHermitian_diagReal _) _)
          rw [Matrix.measurable_iff]; intro u v
          simp only [matrixOUMix_apply, diagReal_apply]
          have hd : Measurable
              (fun p : (Fin (J + 1) → Fin N → ℝ) × (Fin N × Fin N → ℝ) ↦
                if u = v then ((p.1 (Fin.last J) u : ℝ) : ℂ) else 0) := by
            split_ifs
            · exact Complex.continuous_ofReal.measurable.comp
                ((measurable_pi_apply u).comp
                  ((measurable_pi_apply (Fin.last J)).comp measurable_fst))
            · exact measurable_const
          exact (measurable_const.mul hd).add (measurable_const.mul
            ((measurable_gaussianEnsemble_two_apply N u v).comp measurable_snd))
        · simp only [snocV, Fin.snoc_castSucc]
          exact (measurable_pi_apply r).comp measurable_fst
      exact measurable_measure_prodMk_left (hm_pair hs)
    have ht_meas_any : ∀ pref : Fin (J + 1) → Fin N → ℝ,
        MeasurableSet ((fun v : Fin N → ℝ ↦ snocV pref v) ⁻¹' s) := fun pref ↦ by
      refine (measurable_pi_iff.mpr fun j ↦ ?_) hs
      refine Fin.lastCases ?_ (fun r ↦ ?_) j
      · simp only [snocV, Fin.snoc_last]; exact measurable_id
      · simp only [snocV, Fin.snoc_castSucc]; exact measurable_const
    have hm_mix_any : ∀ z : Fin N → ℝ, Measurable (fun x : Fin N × Fin N → ℝ ↦
        eigAsc (matrixOUMix δ_macro (diagReal z) x)
          (isHermitian_matrixOUMix δ_macro (isHermitian_diagReal z) x)) := fun z ↦ by
      refine measurable_eigAsc_of_measurable ?_
        (fun x ↦ isHermitian_matrixOUMix _ (isHermitian_diagReal _) _)
      rw [Matrix.measurable_iff]; intro u v; simp only [matrixOUMix_apply]
      exact measurable_const.add
        (measurable_const.mul (measurable_gaussianEnsemble_two_apply N u v))
    have hinner_L : ∀ g₁ : Fin (J * B) → Fin N × Fin N → ℝ,
        dysonChainMeasure N B
          (Prod.mk g₁ ⁻¹' ((φ_L ∘ fun p ↦ appendNoise p.1 p.2) ⁻¹' s)) =
        K_fn (fun j : Fin (J + 1) ↦ dysonChain δ_micro (extendNoise g₁) x₀ (j.val * B)) := by
      intro g₁
      let pref : Fin (J + 1) → Fin N → ℝ :=
        fun j ↦ dysonChain δ_micro (extendNoise g₁) x₀ (j.val * B)
      let t_set : Set (Fin N → ℝ) := (fun v : Fin N → ℝ ↦ snocV pref v) ⁻¹' s
      have ht_meas : MeasurableSet t_set := ht_meas_any pref
      have hpre_eq : Prod.mk g₁ ⁻¹' ((φ_L ∘ fun p ↦ appendNoise p.1 p.2) ⁻¹' s) =
          (fun g₂ ↦
            dysonChain δ_micro (extendNoise g₂) (pref (Fin.last J)) B) ⁻¹' t_set := by
        ext g₂; simp only [Set.mem_preimage, Function.comp_def, t_set]
        have hvec : φ_L (appendNoise g₁ g₂) =
            snocV pref (dysonChain δ_micro (extendNoise g₂) (pref (Fin.last J)) B) := by
          ext j a
          refine Fin.lastCases ?_ (fun r ↦ ?_) j
          · simp only [φ_L, snocV, Fin.snoc_last, Fin.val_last, pref, Nat.succ_mul]
            rw [dysonChain_add,
              dysonChain_congr_lt' δ_micro x₀ (J * B)
                (fun r hr ↦ extendNoise_append_lt g₁ g₂ hr),
              dysonChain_congr_lt' δ_micro _ B
                (fun r hr ↦ extendNoise_append_add g₁ g₂ hr)]
          · simp only [φ_L, snocV, Fin.snoc_castSucc, Fin.val_castSucc, pref]
            have hle : r.val * B ≤ J * B := Nat.mul_le_mul_right B (Nat.lt_succ_iff.mp r.isLt)
            rw [dysonChain_congr_lt' δ_micro x₀ (r.val * B) fun q hq ↦
              extendNoise_append_lt g₁ g₂ (lt_of_lt_of_le hq hle)]
        rw [hvec]
      rw [hpre_eq, ← Measure.map_apply (measurable_dysonChain B δ_micro _ B) ht_meas,
        map_dysonChain_marginal_diagReal hδm0 hδm1 (pref (Fin.last J)) hB le_rfl, hδm_pow,
        Measure.map_apply (hm_mix_any _) ht_meas]; rfl
    have hinner_R : ∀ g₁ : Fin J → Fin N × Fin N → ℝ,
        dysonChainMeasure N 1
          (Prod.mk g₁ ⁻¹' ((φ_R ∘ fun p ↦ appendNoise p.1 p.2) ⁻¹' s)) =
        K_fn (fun j : Fin (J + 1) ↦ dysonChain δ_macro (extendNoise g₁) x₀ j.val) := by
      intro g₁
      let pref : Fin (J + 1) → Fin N → ℝ :=
        fun j ↦ dysonChain δ_macro (extendNoise g₁) x₀ j.val
      let t_set : Set (Fin N → ℝ) := (fun v : Fin N → ℝ ↦ snocV pref v) ⁻¹' s
      have ht_meas : MeasurableSet t_set := ht_meas_any pref
      have hpre_eq : Prod.mk g₁ ⁻¹' ((φ_R ∘ fun p ↦ appendNoise p.1 p.2) ⁻¹' s) =
          (fun g₂ : Fin 1 → Fin N × Fin N → ℝ ↦
            dysonChain δ_macro (extendNoise g₂) (pref (Fin.last J)) 1) ⁻¹' t_set := by
        ext g₂; simp only [Set.mem_preimage, Function.comp_def, t_set]
        have hvec : φ_R (appendNoise g₁ g₂) =
            snocV pref (dysonChain δ_macro (extendNoise g₂) (pref (Fin.last J)) 1) := by
          ext j a
          refine Fin.lastCases ?_ (fun r ↦ ?_) j
          · simp only [φ_R, snocV, Fin.snoc_last, Fin.val_last, pref]
            rw [dysonChain_add,
              dysonChain_congr_lt' δ_macro x₀ J fun r hr ↦ extendNoise_append_lt g₁ g₂ hr,
              dysonChain_congr_lt' δ_macro _ 1 fun r hr ↦ extendNoise_append_add g₁ g₂ hr]
          · simp only [φ_R, snocV, Fin.snoc_castSucc, Fin.val_castSucc, pref]
            rw [dysonChain_congr_lt' δ_macro x₀ r.val fun q hq ↦
              extendNoise_append_lt g₁ g₂ (lt_of_lt_of_le hq (Nat.lt_succ_iff.mp r.isLt))]
        rw [hvec]
      rw [hpre_eq, ← Measure.map_apply (measurable_dysonChain 1 δ_macro _ 1) ht_meas,
        map_dysonChain_marginal_diagReal hδ0 hδ1.le (pref (Fin.last J)) le_rfl le_rfl]
      have h1 : 1 - (1 - δ_macro) ^ 1 = δ_macro := by ring
      rw [h1, Measure.map_apply (hm_mix_any _) ht_meas]; rfl
    simp_rw [hinner_L, hinner_R]
    have hm_trL : Measurable (fun g₁ : Fin (J * B) → Fin N × Fin N → ℝ ↦
        fun j : Fin (J + 1) ↦ dysonChain δ_micro (extendNoise g₁) x₀ (j.val * B)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_dysonChain (J * B) δ_micro x₀ (j.val * B)
    have hm_trR : Measurable (fun g₁ : Fin J → Fin N × Fin N → ℝ ↦
        fun j : Fin (J + 1) ↦ dysonChain δ_macro (extendNoise g₁) x₀ j.val) :=
      measurable_pi_iff.mpr fun j ↦ measurable_dysonChain J δ_macro x₀ j.val
    rw [← lintegral_map hK_meas hm_trL, ← lintegral_map hK_meas hm_trR, ih]

end BlockSnapshots

/-! ### Section 3: Deterministic `dysonStepMat` and `dysonProp` perturbation bounds -/

section DeterministicPropagatorBounds

private lemma dysonProp_const_zero_one {N : ℕ} (B : Fin N → Fin N → ℝ) (h : ℝ) :
    dysonProp (fun _ ↦ B) h 0 1 = dysonStepMat h B := by
  rw [dysonProp_succ_right _ _ (Nat.zero_le 0), dysonProp_self, Matrix.mul_one]

private lemma dysonStepMat_abs_le {N : ℕ} {B : Fin N → Fin N → ℝ} {h F : ℝ}
    (hh : 0 ≤ h) (hB : ∀ u v, 0 ≤ B u v) {f : Fin N → ℝ}
    (hf : ∀ v, |f v| ≤ F) (x : Fin N) :
    |(dysonStepMat h B *ᵥ f) x| ≤ F := by
  have h1 := dysonProp_abs_le (B := fun _ ↦ B) hh (fun _ ↦ hB) 0 1 hf x
  rwa [dysonProp_const_zero_one] at h1

private lemma dysonGenerator_mul_dysonStepMat {N : ℕ} (B : Fin N → Fin N → ℝ) (t : ℝ) :
    dysonGenerator B * dysonStepMat t B = dysonStepMat t B * dysonGenerator B := by
  ext x y
  have hd1 : HasDerivAt (fun r ↦ (dysonStepMat (t + r) B *ᵥ Pi.single y 1) x)
      ((dysonGenerator B * dysonStepMat t B) x y) 0 := by
    have h1 := (hasDerivAt_dysonStepMat_mulVec B (Pi.single y 1) (t + 0) x).comp 0
      ((hasDerivAt_const 0 t).add (hasDerivAt_id 0))
    have hfun : ((fun u ↦ (dysonStepMat u B *ᵥ Pi.single y 1) x) ∘ fun r ↦ t + r) =
        fun r ↦ (dysonStepMat (t + r) B *ᵥ Pi.single y 1) x := rfl
    have hval : (dysonGenerator B *ᵥ (dysonStepMat (t + 0) B *ᵥ Pi.single y 1)) x * (0 + 1) =
        (dysonGenerator B * dysonStepMat t B) x y := by
      rw [add_zero, Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hfun, hval] at h1; exact h1
  have hd2 : HasDerivAt (fun r ↦ (dysonStepMat (t + r) B *ᵥ Pi.single y 1) x)
      ((dysonStepMat t B * dysonGenerator B) x y) 0 := by
    have hsum : HasDerivAt (fun r ↦ ∑ u : Fin N, dysonStepMat t B x u *
          (dysonStepMat r B *ᵥ Pi.single y 1) u)
        (∑ u : Fin N, dysonStepMat t B x u *
          (dysonGenerator B *ᵥ (dysonStepMat 0 B *ᵥ Pi.single y 1)) u) 0 :=
      HasDerivAt.fun_sum fun u _ ↦
        (hasDerivAt_dysonStepMat_mulVec B (Pi.single y 1) 0 u).const_mul (dysonStepMat t B x u)
    have hfun : (fun r ↦ ∑ u : Fin N, dysonStepMat t B x u *
          (dysonStepMat r B *ᵥ Pi.single y 1) u) =
        fun r ↦ (dysonStepMat (t + r) B *ᵥ Pi.single y 1) x := by
      ext r; rw [dysonStepMat_add, ← Matrix.mulVec_mulVec]; rfl
    have hval : ∑ u : Fin N, dysonStepMat t B x u *
          (dysonGenerator B *ᵥ (dysonStepMat 0 B *ᵥ Pi.single y 1)) u =
        (dysonStepMat t B * dysonGenerator B) x y := by
      simp only [dysonStepMat_zero, Matrix.one_mulVec, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hfun, hval] at hsum; exact hsum
  exact hd1.unique hd2

/-- Power identity `(dysonStepMat τ B) ^ k = dysonStepMat (k * τ) B`. -/
theorem dysonStepMat_pow_eq {N : ℕ} (τ : ℝ) (B : Fin N → Fin N → ℝ) (k : ℕ) :
    dysonStepMat τ B ^ k = dysonStepMat ((k : ℝ) * τ) B := by
  induction k with
  | zero => simp [dysonStepMat_zero]
  | succ m ih =>
    rw [pow_succ', ih, ← dysonStepMat_add]
    congr 1; push_cast; ring

/-- `ℓ^∞`-norm bound for `dysonGenerator B *ᵥ f` in terms of row jump-rate sums. -/
theorem abs_dysonGenerator_mulVec_le {N : ℕ} {B : Fin N → Fin N → ℝ}
    (hB_nn : ∀ u v, 0 ≤ B u v) {M F : ℝ} (hF : 0 ≤ F)
    (hB_sum : ∀ u : Fin N, ∑ v ∈ Finset.univ.erase u, B u v ≤ M)
    {f : Fin N → ℝ} (hf : ∀ v, |f v| ≤ F) (x : Fin N) :
    |(dysonGenerator B *ᵥ f) x| ≤ 2 * M * F := by
  rw [dysonGenerator_mulVec]
  calc |∑ y : Fin N, B x y * (f y - f x)|
      = |∑ y ∈ Finset.univ.erase x, B x y * (f y - f x)| := by
        congr 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), sub_self, mul_zero, zero_add]
    _ ≤ ∑ y ∈ Finset.univ.erase x, |B x y * (f y - f x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ Finset.univ.erase x, B x y * (2 * F) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hB_nn x y)]
        exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (by linarith [hf y, hf x])) (hB_nn x y)
    _ = (∑ y ∈ Finset.univ.erase x, B x y) * (2 * F) := (Finset.sum_mul _ _ _).symm
    _ ≤ M * (2 * F) := mul_le_mul_of_nonneg_right (hB_sum x) (by linarith)
    _ = 2 * M * F := by ring

/-- First-order Taylor remainder for `dysonStepMat τ B *ᵥ f`:
`|(dysonStepMat τ B *ᵥ f) x - f x - τ * (dysonGenerator B *ᵥ f) x| ≤ 4 * (τ * M)^2 * F`. -/
theorem dysonStepMat_sub_one_sub_smul_le {N : ℕ} {B : Fin N → Fin N → ℝ}
    (hB_nn : ∀ u v, 0 ≤ B u v) {τ M F : ℝ} (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hB_sum : ∀ u : Fin N, ∑ v ∈ Finset.univ.erase u, B u v ≤ M)
    {f : Fin N → ℝ} (hf : ∀ v, |f v| ≤ F) (x : Fin N) :
    |(dysonStepMat τ B *ᵥ f) x - f x - τ * (dysonGenerator B *ᵥ f) x| ≤
      4 * (τ * M) ^ 2 * F := by
  have h1_bound : ∀ s ∈ Set.Icc (0 : ℝ) τ, ∀ u : Fin N,
      |(dysonStepMat s B *ᵥ f) u - f u| ≤ s * (2 * M * F) := fun s hs u ↦ by
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) s,
        HasDerivWithinAt (fun r ↦ (dysonStepMat r B *ᵥ f) u)
          ((dysonGenerator B *ᵥ (dysonStepMat t B *ᵥ f)) u) (Set.Icc 0 s) t :=
      fun t _ ↦ (hasDerivAt_dysonStepMat_mulVec B f t u).hasDerivWithinAt
    have hbd : ∀ t ∈ Set.Icc (0 : ℝ) s,
        ‖(dysonGenerator B *ᵥ (dysonStepMat t B *ᵥ f)) u‖ ≤ 2 * M * F := fun t ht ↦ by
      rw [Real.norm_eq_abs]
      exact abs_dysonGenerator_mulVec_le hB_nn hF hB_sum
        (fun v ↦ dysonStepMat_abs_le ht.1 hB_nn hf v) u
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r ↦ (dysonStepMat r B *ᵥ f) u) (f' := fun t ↦ (dysonGenerator B *ᵥ
        (dysonStepMat t B *ᵥ f)) u) hderiv hbd (convex_Icc 0 s)
      (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1)
    simp only [dysonStepMat_zero, Matrix.one_mulVec, Real.norm_eq_abs, sub_zero,
      abs_of_nonneg hs.1] at hmvt
    linarith
  let φ : ℝ → ℝ := fun s ↦
    (dysonStepMat s B *ᵥ f) x - f x - s * (dysonGenerator B *ᵥ f) x
  have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) τ,
      HasDerivWithinAt φ ((dysonGenerator B *ᵥ (dysonStepMat s B *ᵥ f)) x -
        (dysonGenerator B *ᵥ f) x) (Set.Icc 0 τ) s := fun s _ ↦ by
    have h1 := (hasDerivAt_dysonStepMat_mulVec B f s x).sub_const (f x)
    have h2 : HasDerivAt (fun r ↦ r * (dysonGenerator B *ᵥ f) x)
        ((dysonGenerator B *ᵥ f) x) s := by
      simpa using (hasDerivAt_id s).mul_const ((dysonGenerator B *ᵥ f) x)
    exact (h1.sub h2).hasDerivWithinAt
  have hφ_bd : ∀ s ∈ Set.Icc (0 : ℝ) τ,
      ‖(dysonGenerator B *ᵥ (dysonStepMat s B *ᵥ f)) x - (dysonGenerator B *ᵥ f) x‖ ≤
        4 * τ * M ^ 2 * F := fun s hs ↦ by
    rw [Real.norm_eq_abs, ← Pi.sub_apply, ← Matrix.mulVec_sub]
    have hsub := abs_dysonGenerator_mulVec_le hB_nn (mul_nonneg hs.1 (by positivity))
      hB_sum (fun v ↦ h1_bound s hs v) x
    calc |(dysonGenerator B *ᵥ (dysonStepMat s B *ᵥ f - f)) x|
        ≤ 2 * M * (s * (2 * M * F)) := hsub
      _ ≤ 2 * M * (τ * (2 * M * F)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hs.2 (by positivity)) (by positivity)
      _ = 4 * τ * M ^ 2 * F := by ring
  have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bd
    (convex_Icc 0 τ) (Set.left_mem_Icc.mpr hτ) (Set.right_mem_Icc.mpr hτ)
  have hφ0 : φ 0 = 0 := by simp [φ, dysonStepMat_zero]
  rw [hφ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hτ] at hmvt2
  calc |φ τ| ≤ 4 * τ * M ^ 2 * F * τ := hmvt2
    _ = 4 * (τ * M) ^ 2 * F := by ring

/-- Single-step Duhamel comparison between `dysonStepMat h B₂` and `dysonStepMat h B₁`. -/
theorem dysonStepMat_sub_duhamel_le {N : ℕ} {B₁ B₂ : Fin N → Fin N → ℝ}
    (hB₁ : ∀ u v, 0 ≤ B₁ u v) (hB₂ : ∀ u v, 0 ≤ B₂ u v)
    {h D F : ℝ} (hh : 0 ≤ h) (hF : 0 ≤ F)
    (hdiff : ∀ u : Fin N, ∑ v ∈ Finset.univ.erase u, |B₂ u v - B₁ u v| ≤ D)
    {f : Fin N → ℝ} (hf : ∀ v, |f v| ≤ F) (x : Fin N) :
    |(dysonStepMat h B₂ *ᵥ f) x - (dysonStepMat h B₁ *ᵥ f) x| ≤ 2 * h * D * F := by
  let ψ : ℝ → ℝ := fun s ↦ (dysonStepMat (h - s) B₁ *ᵥ (dysonStepMat s B₂ *ᵥ f)) x
  have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) h,
      HasDerivWithinAt ψ
        ((dysonStepMat (h - s) B₁ *ᵥ
          ((dysonGenerator B₂ - dysonGenerator B₁) *ᵥ (dysonStepMat s B₂ *ᵥ f))) x)
        (Set.Icc 0 h) s := fun s _ ↦ by
    have hsum : HasDerivAt (fun r ↦ ∑ y : Fin N, dysonStepMat (h - r) B₁ x y *
        (dysonStepMat r B₂ *ᵥ f) y)
        (∑ y : Fin N, ((-(dysonGenerator B₁ * dysonStepMat (h - s) B₁) x y) *
            (dysonStepMat s B₂ *ᵥ f) y +
          dysonStepMat (h - s) B₁ x y *
            (dysonGenerator B₂ *ᵥ (dysonStepMat s B₂ *ᵥ f)) y)) s := by
      refine HasDerivAt.fun_sum fun y _ ↦ ?_
      have hrow : HasDerivAt (fun r ↦ dysonStepMat (h - r) B₁ x y)
          (-((dysonGenerator B₁ * dysonStepMat (h - s) B₁) x y)) s := by
        have h1 := (hasDerivAt_dysonStepMat_mulVec B₁ (Pi.single y 1) (h - s) x).comp s
          ((hasDerivAt_const s h).sub (hasDerivAt_id s))
        have hfun : ((fun u ↦ (dysonStepMat u B₁ *ᵥ Pi.single y 1) x) ∘ HSub.hSub h) =
            fun r ↦ dysonStepMat (h - r) B₁ x y := by
          ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have hval :
            (dysonGenerator B₁ *ᵥ (dysonStepMat (h - s) B₁ *ᵥ Pi.single y 1)) x * (0 - 1) =
            -((dysonGenerator B₁ * dysonStepMat (h - s) B₁) x y) := by
          rw [Matrix.mulVec_mulVec]
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hfun, hval] at h1; exact h1
      exact hrow.mul (hasDerivAt_dysonStepMat_mulVec B₂ f s y)
    have hcomm := dysonGenerator_mul_dysonStepMat B₁ (h - s)
    have hval_eq : ∑ y : Fin N, ((-(dysonGenerator B₁ * dysonStepMat (h - s) B₁) x y) *
          (dysonStepMat s B₂ *ᵥ f) y +
        dysonStepMat (h - s) B₁ x y *
          (dysonGenerator B₂ *ᵥ (dysonStepMat s B₂ *ᵥ f)) y) =
        (dysonStepMat (h - s) B₁ *ᵥ
          ((dysonGenerator B₂ - dysonGenerator B₁) *ᵥ (dysonStepMat s B₂ *ᵥ f))) x := by
      rw [hcomm, Finset.sum_add_distrib, Matrix.sub_mulVec, Matrix.mulVec_sub, Pi.sub_apply]
      have hterm1 : ∑ y : Fin N, -(dysonStepMat (h - s) B₁ * dysonGenerator B₁) x y *
            (dysonStepMat s B₂ *ᵥ f) y =
          -((dysonStepMat (h - s) B₁ *ᵥ
              (dysonGenerator B₁ *ᵥ (dysonStepMat s B₂ *ᵥ f))) x) := by
        simp only [neg_mul, Finset.sum_neg_distrib]
        congr 1
        exact congrFun (Matrix.mulVec_mulVec (dysonStepMat s B₂ *ᵥ f)
          (dysonStepMat (h - s) B₁) (dysonGenerator B₁)).symm x
      have hterm2 : ∑ y : Fin N, dysonStepMat (h - s) B₁ x y *
            (dysonGenerator B₂ *ᵥ (dysonStepMat s B₂ *ᵥ f)) y =
          (dysonStepMat (h - s) B₁ *ᵥ
            (dysonGenerator B₂ *ᵥ (dysonStepMat s B₂ *ᵥ f))) x := rfl
      rw [hterm1, hterm2]; ring
    rw [hval_eq] at hsum
    exact hsum.hasDerivWithinAt
  have hψ_bd : ∀ s ∈ Set.Icc (0 : ℝ) h,
      ‖(dysonStepMat (h - s) B₁ *ᵥ
        ((dysonGenerator B₂ - dysonGenerator B₁) *ᵥ (dysonStepMat s B₂ *ᵥ f))) x‖ ≤
        2 * D * F := fun s hs ↦ by
    rw [Real.norm_eq_abs]
    have hgs_bd : ∀ v : Fin N, |(dysonStepMat s B₂ *ᵥ f) v| ≤ F :=
      fun v ↦ dysonStepMat_abs_le hs.1 hB₂ hf v
    have hL_bd : ∀ u : Fin N,
        |((dysonGenerator B₂ - dysonGenerator B₁) *ᵥ (dysonStepMat s B₂ *ᵥ f)) u| ≤
          2 * D * F := fun u ↦ by
      rw [Matrix.sub_mulVec, Pi.sub_apply, dysonGenerator_mulVec, dysonGenerator_mulVec,
        ← Finset.sum_sub_distrib]
      have hsub_eq : ∑ y : Fin N,
            (B₂ u y * ((dysonStepMat s B₂ *ᵥ f) y - (dysonStepMat s B₂ *ᵥ f) u) -
             B₁ u y * ((dysonStepMat s B₂ *ᵥ f) y - (dysonStepMat s B₂ *ᵥ f) u)) =
          ∑ y ∈ Finset.univ.erase u, (B₂ u y - B₁ u y) *
            ((dysonStepMat s B₂ *ᵥ f) y - (dysonStepMat s B₂ *ᵥ f) u) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        simp only [sub_self, mul_zero, zero_add]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hsub_eq]
      calc |∑ y ∈ Finset.univ.erase u, (B₂ u y - B₁ u y) *
              ((dysonStepMat s B₂ *ᵥ f) y - (dysonStepMat s B₂ *ᵥ f) u)|
          ≤ ∑ y ∈ Finset.univ.erase u, |(B₂ u y - B₁ u y) *
              ((dysonStepMat s B₂ *ᵥ f) y - (dysonStepMat s B₂ *ᵥ f) u)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y ∈ Finset.univ.erase u, |B₂ u y - B₁ u y| * (2 * F) := by
            refine Finset.sum_le_sum fun y _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              ((abs_sub _ _).trans (by linarith [hgs_bd y, hgs_bd u])) (abs_nonneg _)
        _ = (∑ y ∈ Finset.univ.erase u, |B₂ u y - B₁ u y|) * (2 * F) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ D * (2 * F) := mul_le_mul_of_nonneg_right (hdiff u) (by linarith)
        _ = 2 * D * F := by ring
    exact dysonStepMat_abs_le (by linarith [hs.2]) hB₁ hL_bd x
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ_deriv hψ_bd
    (convex_Icc 0 h) (Set.left_mem_Icc.mpr hh) (Set.right_mem_Icc.mpr hh)
  have hψ0 : ψ 0 = (dysonStepMat h B₁ *ᵥ f) x := by simp [ψ, dysonStepMat_zero]
  have hψh : ψ h = (dysonStepMat h B₂ *ᵥ f) x := by simp [ψ, dysonStepMat_zero]
  rw [hψh, hψ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh] at hmvt
  linarith

/-- Multi-step Duhamel comparison for `dysonProp`. -/
theorem dysonProp_sub_duhamel_le {N : ℕ} {B₁ B₂ : ℕ → Fin N → Fin N → ℝ}
    (hB₁ : ∀ j u v, 0 ≤ B₁ j u v) (hB₂ : ∀ j u v, 0 ≤ B₂ j u v)
    {h D F : ℝ} (hh : 0 ≤ h) (hF : 0 ≤ F)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂)
    (hdiff : ∀ j, j₁ ≤ j → j < j₂ →
      ∀ u : Fin N, ∑ v ∈ Finset.univ.erase u, |B₂ j u v - B₁ j u v| ≤ D)
    {f : Fin N → ℝ} (hf : ∀ v, |f v| ≤ F) (x : Fin N) :
    |(dysonProp B₂ h j₁ j₂ *ᵥ f) x - (dysonProp B₁ h j₁ j₂ *ᵥ f) x| ≤
      2 * h * ((j₂ - j₁ : ℕ) : ℝ) * D * F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Nat.add_sub_cancel_left]
  induction d generalizing x with
  | zero => simp
  | succ m ih =>
    have hle_m : j₁ ≤ j₁ + m := Nat.le_add_right j₁ m
    have hsplit : (dysonProp B₂ h j₁ (j₁ + (m + 1)) *ᵥ f) x -
          (dysonProp B₁ h j₁ (j₁ + (m + 1)) *ᵥ f) x =
        ((dysonStepMat h (B₂ (j₁ + m)) *ᵥ (dysonProp B₂ h j₁ (j₁ + m) *ᵥ f)) x -
         (dysonStepMat h (B₁ (j₁ + m)) *ᵥ (dysonProp B₂ h j₁ (j₁ + m) *ᵥ f)) x) +
        (dysonStepMat h (B₁ (j₁ + m)) *ᵥ
          (dysonProp B₂ h j₁ (j₁ + m) *ᵥ f -
            dysonProp B₁ h j₁ (j₁ + m) *ᵥ f)) x := by
      rw [← Nat.add_assoc, dysonProp_succ_right B₂ h hle_m, dysonProp_succ_right B₁ h hle_m,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Pi.sub_apply]
      ring
    rw [hsplit]
    have h1 := dysonStepMat_sub_duhamel_le (hB₁ (j₁ + m)) (hB₂ (j₁ + m)) hh hF
      (hdiff (j₁ + m) hle_m (by omega))
      (fun v ↦ dysonProp_abs_le hh hB₂ j₁ (j₁ + m) hf v) x
    have h2 : |(dysonStepMat h (B₁ (j₁ + m)) *ᵥ
        (dysonProp B₂ h j₁ (j₁ + m) *ᵥ f - dysonProp B₁ h j₁ (j₁ + m) *ᵥ f)) x| ≤
        2 * h * (m : ℝ) * D * F := by
      have hih : ∀ v : Fin N, |(dysonProp B₂ h j₁ (j₁ + m) *ᵥ f -
          dysonProp B₁ h j₁ (j₁ + m) *ᵥ f) v| ≤ 2 * h * (m : ℝ) * D * F := fun v ↦
        ih v hle_m (fun j h1 h2 ↦ hdiff j h1 (by omega))
      exact dysonStepMat_abs_le hh (hB₁ (j₁ + m)) hih x
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ 2 * h * D * F + 2 * h * (m : ℝ) * D * F := add_le_add h1 h2
      _ = 2 * h * ((m + 1 : ℕ) : ℝ) * D * F := by push_cast; ring

end DeterministicPropagatorBounds

end ProbabilityTheory

end

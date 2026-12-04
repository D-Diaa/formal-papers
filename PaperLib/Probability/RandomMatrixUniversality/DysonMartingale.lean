/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.DysonKernelReduction

/-!
# Martingale Orthogonality and Matrix Telescoping for Discrete Dyson Chains

This file provides reusable infrastructure for discrete Dyson Brownian motion (`dysonChain`)
and its tangent propagator (`dysonTangentProp`):
1. Left-ordered matrix products `matProd`, doubly stochastic telescoping (`stochastic_prod_sub_le`),
   exact power telescoping (`matProd_sub_pow_eq`), and measurability of `dysonStepMat` and
   `dysonProp`.
2. GUE off-diagonal squared-modulus moments (`integral_sq_norm_sq_gaussianEnsemble_two_sub_le`)
   and operator-norm tail bounds (`prob_opNorm_gaussianEnsemble_two_gt_le`).
3. Adapted coordinate-orthogonality `L²` and `L¹` bounds on `dysonChainMeasure`
   (`integral_sq_adapted_sum_le`, `integral_abs_adapted_sum_le`).
4. Uniform-in-`B` block-window eigenvalue displacement bounds
   (`prob_dysonChain_block_window_compl_le`).
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate Topology
open scoped Matrix.Norms.L2Operator

@[expose] public section

namespace ProbabilityTheory

/-! ### Section 1: Matrix product telescoping and propagator measurability -/

section MatrixTelescoping

/-- Left-ordered matrix product `M (k - 1) * ... * M 0`. -/
def matProd {N : ℕ} (M : ℕ → Matrix (Fin N) (Fin N) ℝ) : ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => 1
  | k + 1 => M k * matProd M k

@[simp] theorem matProd_zero {N : ℕ} (M : ℕ → Matrix (Fin N) (Fin N) ℝ) :
    matProd M 0 = 1 := rfl

@[simp] theorem matProd_succ {N : ℕ} (M : ℕ → Matrix (Fin N) (Fin N) ℝ) (k : ℕ) :
    matProd M (k + 1) = M k * matProd M k := rfl

/-- Telescoping `ℓ^1`-entrywise error bound for products of stochastic matrices. -/
theorem stochastic_prod_sub_le {N : ℕ}
    (Q D : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (hQ_nn : ∀ j a b, 0 ≤ Q j a b) (hQ_row : ∀ j a, ∑ b : Fin N, Q j a b = 1)
    (hD_nn : ∀ j a b, 0 ≤ D j a b) (hD_col : ∀ j b, ∑ a : Fin N, D j a b = 1) :
    ∀ J : ℕ,
      ∑ a : Fin N, ∑ b : Fin N, |matProd Q J a b - matProd D J a b| ≤
        ∑ j ∈ Finset.range J, ∑ a : Fin N, ∑ b : Fin N, |Q j a b - D j a b| := by
  have hQ_row_prod : ∀ k a, ∑ b : Fin N, matProd Q k a b = 1 := by
    intro k; induction k with
    | zero => intro a; simp [Matrix.one_apply]
    | succ m ih =>
      intro a; rw [matProd_succ]
      calc ∑ b : Fin N, (Q m * matProd Q m) a b
          = ∑ c : Fin N, Q m a c * (∑ b : Fin N, matProd Q m c b) := by
            simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ c : Fin N, Q m a c := by simp [ih]
        _ = 1 := hQ_row m a
  have hQ_nn_prod : ∀ k a b, 0 ≤ matProd Q k a b := by
    intro k; induction k with
    | zero => intro a b; simp only [matProd_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ m ih =>
      intro a b; simp only [matProd_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (hQ_nn m a c) (ih c b)
  intro J; induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∀ a b : Fin N,
        |matProd Q (k + 1) a b - matProd D (k + 1) a b| ≤
          (∑ c : Fin N, |Q k a c - D k a c| * matProd Q k c b) +
          (∑ c : Fin N, D k a c * |matProd Q k c b - matProd D k c b|) := fun a b ↦ by
      have heq : matProd Q (k + 1) a b - matProd D (k + 1) a b =
          (∑ c : Fin N, (Q k a c - D k a c) * matProd Q k c b) +
          (∑ c : Fin N, D k a c * (matProd Q k c b - matProd D k c b)) := by
        simp only [matProd_succ, Matrix.mul_apply, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
      rw [heq]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · calc |∑ c : Fin N, (Q k a c - D k a c) * matProd Q k c b|
            ≤ ∑ c : Fin N, |(Q k a c - D k a c) * matProd Q k c b| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ c : Fin N, |Q k a c - D k a c| * matProd Q k c b := by
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hQ_nn_prod k c b)]
      · calc |∑ c : Fin N, D k a c * (matProd Q k c b - matProd D k c b)|
            ≤ ∑ c : Fin N, |D k a c * (matProd Q k c b - matProd D k c b)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ c : Fin N, D k a c * |matProd Q k c b - matProd D k c b| := by
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hD_nn k a c)]
    have hsum1 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
        |Q k a c - D k a c| * matProd Q k c b =
        ∑ a : Fin N, ∑ c : Fin N, |Q k a c - D k a c| := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.mul_sum, hQ_row_prod k c, mul_one]
    have hsum2 : ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
        D k a c * |matProd Q k c b - matProd D k c b| =
        ∑ c : Fin N, ∑ b : Fin N, |matProd Q k c b - matProd D k c b| := by
      rw [Finset.sum_comm]
      calc ∑ b : Fin N, ∑ a : Fin N, ∑ c : Fin N,
              D k a c * |matProd Q k c b - matProd D k c b|
          = ∑ b : Fin N, ∑ c : Fin N,
              (∑ a : Fin N, D k a c) * |matProd Q k c b - matProd D k c b| := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ b : Fin N, ∑ c : Fin N, |matProd Q k c b - matProd D k c b| := by
            simp only [hD_col, one_mul]
        _ = ∑ c : Fin N, ∑ b : Fin N, |matProd Q k c b - matProd D k c b| := Finset.sum_comm
    calc ∑ a : Fin N, ∑ b : Fin N, |matProd Q (k + 1) a b - matProd D (k + 1) a b|
        ≤ ∑ a : Fin N, ∑ b : Fin N,
            ((∑ c : Fin N, |Q k a c - D k a c| * matProd Q k c b) +
             (∑ c : Fin N, D k a c * |matProd Q k c b - matProd D k c b|)) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hsplit a b
      _ = (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, |Q k a c - D k a c| * matProd Q k c b) +
          (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
            D k a c * |matProd Q k c b - matProd D k c b|) := by
          simp only [Finset.sum_add_distrib]
      _ = (∑ a : Fin N, ∑ c : Fin N, |Q k a c - D k a c|) +
          (∑ c : Fin N, ∑ b : Fin N, |matProd Q k c b - matProd D k c b|) := by
          rw [hsum1, hsum2]
      _ ≤ (∑ a : Fin N, ∑ c : Fin N, |Q k a c - D k a c|) +
          (∑ j ∈ Finset.range k, ∑ a : Fin N, ∑ b : Fin N, |Q j a b - D j a b|) :=
          add_le_add le_rfl ih
      _ = (∑ j ∈ Finset.range k, ∑ a : Fin N, ∑ b : Fin N, |Q j a b - D j a b|) +
          (∑ a : Fin N, ∑ b : Fin N, |Q k a b - D k a b|) := add_comm _ _

/-- Exact telescoping identity comparing `matProd Q B` against a constant matrix power `E ^ B`. -/
theorem matProd_sub_pow_eq {N : ℕ} (Q : ℕ → Matrix (Fin N) (Fin N) ℝ)
    (E : Matrix (Fin N) (Fin N) ℝ) :
    ∀ B : ℕ,
      matProd Q B - E ^ B =
        ∑ m ∈ Finset.range B, E ^ (B - 1 - m) * (Q m - E) * matProd Q m
  | 0 => by simp
  | B + 1 => by
    have ih := matProd_sub_pow_eq Q E B
    rw [matProd_succ, pow_succ', Finset.sum_range_succ]
    have h1 : Q B * matProd Q B - E * E ^ B =
        E * (matProd Q B - E ^ B) + (Q B - E) * matProd Q B := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [h1, ih, Finset.mul_sum, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < B := Finset.mem_range.mp hm
    have hexp : B - m = (B - 1 - m) + 1 := by omega
    simp only [hexp, pow_succ', Matrix.mul_assoc]

/-- Left-multiplying by a column-stochastic matrix and right-multiplying by a row-stochastic
matrix does not increase the entrywise `ℓ^1` norm. -/
theorem sum_abs_mul_mul_le {N : ℕ} {A R C : Matrix (Fin N) (Fin N) ℝ}
    (hA_nn : ∀ a p, 0 ≤ A a p) (hA_col : ∀ p, ∑ a : Fin N, A a p = 1)
    (hC_nn : ∀ q b, 0 ≤ C q b) (hC_row : ∀ q, ∑ b : Fin N, C q b = 1) :
    ∑ a : Fin N, ∑ b : Fin N, |(A * R * C) a b| ≤ ∑ p : Fin N, ∑ q : Fin N, |R p q| := by
  have hentry : ∀ a b : Fin N,
      |(A * R * C) a b| ≤ ∑ p : Fin N, ∑ q : Fin N, A a p * |R p q| * C q b := fun a b ↦ by
    have heq : (A * R * C) a b = ∑ p : Fin N, ∑ q : Fin N, A a p * R p q * C q b := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [heq]
    calc |∑ p : Fin N, ∑ q : Fin N, A a p * R p q * C q b|
        ≤ ∑ p : Fin N, |∑ q : Fin N, A a p * R p q * C q b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : Fin N, ∑ q : Fin N, |A a p * R p q * C q b| :=
          Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p : Fin N, ∑ q : Fin N, A a p * |R p q| * C q b := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hA_nn a p), abs_of_nonneg (hC_nn q b)]
  calc ∑ a : Fin N, ∑ b : Fin N, |(A * R * C) a b|
      ≤ ∑ a : Fin N, ∑ b : Fin N, ∑ p : Fin N, ∑ q : Fin N, A a p * |R p q| * C q b :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hentry a b
    _ = ∑ a : Fin N, ∑ p : Fin N, ∑ q : Fin N, A a p * |R p q| * (∑ b : Fin N, C q b) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ a : Fin N, ∑ p : Fin N, ∑ q : Fin N, A a p * |R p q| := by
        simp only [hC_row, mul_one]
    _ = ∑ p : Fin N, ∑ q : Fin N, (∑ a : Fin N, A a p) * |R p q| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ p : Fin N, ∑ q : Fin N, |R p q| := by simp only [hA_col, one_mul]

/-- `dysonProp B h 0 J` equals the left-ordered matrix product of `dysonStepMat h (B j)`. -/
theorem dysonProp_eq_matProd {N : ℕ} (B : ℕ → Fin N → Fin N → ℝ) (h : ℝ) :
    ∀ J : ℕ, dysonProp B h 0 J = matProd (fun j ↦ dysonStepMat h (B j)) J
  | 0 => by simp
  | J + 1 => by
    rw [dysonProp_succ_right B h (Nat.zero_le J), matProd_succ, dysonProp_eq_matProd B h J]

/-- Block factorization of `dysonTangentProp δ g x₀ 0 (J * B)` into `J` blocks of length `B`. -/
theorem dysonTangentProp_mul_eq_matProd {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (x₀ : Fin N → ℝ) (B : ℕ) :
    ∀ J : ℕ,
      dysonTangentProp δ g x₀ 0 (J * B) =
        matProd (fun j ↦ dysonTangentProp δ g x₀ (j * B) ((j + 1) * B)) J
  | 0 => by simp
  | J + 1 => by
    rw [matProd_succ, ← dysonTangentProp_mul_eq_matProd δ g x₀ B J,
      dysonTangentProp_comp δ g x₀ (Nat.zero_le (J * B)) (Nat.mul_le_mul_right B (Nat.le_succ J))]

/-- Shifting a single-block `dysonTangentProp` equals `matProd` over its `B` micro-steps. -/
theorem dysonTangentProp_block_eq_matProd {N : ℕ} (δ : ℝ) (g : ℕ → Fin N × Fin N → ℝ)
    (x₀ : Fin N → ℝ) (k₀ : ℕ) :
    ∀ m : ℕ,
      dysonTangentProp δ g x₀ k₀ (k₀ + m) =
        matProd (fun r ↦ dysonStepMatChain δ g x₀ (k₀ + r)) m
  | 0 => by simp
  | m + 1 => by
    rw [← Nat.add_assoc, dysonTangentProp_succ_right δ g x₀ (Nat.le_add_right k₀ m),
      matProd_succ, dysonTangentProp_block_eq_matProd δ g x₀ k₀ m]

/-- Measurability of `ω ↦ dysonStepMat h (B ω) a b` for nonnegative measurable rates `B`. -/
theorem measurable_dysonStepMat_of_nonneg {α : Type*} [MeasurableSpace α] {N : ℕ}
    {h : ℝ} (hh : 0 ≤ h) {B : α → Fin N → Fin N → ℝ}
    (hB_nn : ∀ ω u v, 0 ≤ B ω u v) (hB_meas : ∀ u v, Measurable (fun ω ↦ B ω u v))
    (a b : Fin N) :
    Measurable (fun ω ↦ dysonStepMat h (B ω) a b) := by
  let F : (Fin N → Fin N → ℝ) → ℝ := fun M ↦
    dysonStepMat h (fun u v ↦ max 0 (M u v)) a b
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]
    intro M ε hε
    let C : ℝ := 2 * h * (N : ℝ) + 1
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    refine ⟨ε / C, div_pos hε hC_pos, fun M' hM' ↦ ?_⟩
    rw [Real.dist_eq]
    have hdist_uv : ∀ u v : Fin N, |max 0 (M' u v) - max 0 (M u v)| < ε / C := fun u v ↦ by
      have h1 : |M' u v - M u v| < ε / C := by
        calc |M' u v - M u v| = dist (M' u v) (M u v) := (Real.dist_eq _ _).symm
          _ ≤ dist (M' u) (M u) := dist_le_pi_dist (M' u) (M u) v
          _ ≤ dist M' M := dist_le_pi_dist M' M u
          _ < ε / C := hM'
      have hmax : |max 0 (M' u v) - max 0 (M u v)| ≤ |M' u v - M u v| := by
        rcases le_total 0 (M' u v) with h' | h' <;> rcases le_total 0 (M u v) with hm | hm
        · rw [max_eq_right h', max_eq_right hm]
        · rw [max_eq_right h', max_eq_left hm, sub_zero, abs_of_nonneg h']
          exact (le_abs_self _).trans' (by linarith)
        · rw [max_eq_left h', max_eq_right hm, zero_sub, abs_neg, abs_of_nonneg hm]
          exact (neg_le_abs _).trans' (by linarith)
        · rw [max_eq_left h', max_eq_left hm, sub_self, abs_zero]; exact abs_nonneg _
      exact hmax.trans_lt h1
    have hdiff : ∀ u : Fin N,
        ∑ v ∈ Finset.univ.erase u, |max 0 (M' u v) - max 0 (M u v)| ≤ (N : ℝ) * (ε / C) := by
      intro u
      calc ∑ v ∈ Finset.univ.erase u, |max 0 (M' u v) - max 0 (M u v)|
          ≤ ∑ v : Fin N, |max 0 (M' u v) - max 0 (M u v)| :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
        _ ≤ ∑ _v : Fin N, (ε / C) := Finset.sum_le_sum fun v _ ↦ (hdist_uv u v).le
        _ = (N : ℝ) * (ε / C) := by simp
    have hduh := dysonStepMat_sub_duhamel_le (fun _ _ ↦ le_max_left 0 _)
      (fun _ _ ↦ le_max_left 0 _) hh zero_le_one hdiff
      (f := Pi.single b (1 : ℝ)) (fun v ↦ by
        simp only [Pi.single_apply]; split_ifs <;> norm_num) a
    have hmv : ∀ R : Fin N → Fin N → ℝ,
        (dysonStepMat h R *ᵥ Pi.single b (1 : ℝ)) a = dysonStepMat h R a b := fun R ↦ by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmv, hmv] at hduh
    have hbound : 2 * h * ((N : ℝ) * (ε / C)) * 1 < ε := by
      have h1 : 2 * h * (N : ℝ) < C := by dsimp only [C]; linarith
      have h2 : 2 * h * ((N : ℝ) * (ε / C)) * 1 = (2 * h * (N : ℝ)) * (ε / C) := by ring
      rw [h2, mul_div_assoc', div_lt_iff₀ hC_pos]
      nlinarith
    exact lt_of_le_of_lt hduh hbound
  have hB_pi : Measurable B :=
    measurable_pi_iff.mpr fun u ↦ measurable_pi_iff.mpr fun v ↦ hB_meas u v
  have heq : (fun ω ↦ dysonStepMat h (B ω) a b) = F ∘ B := by
    ext ω; dsimp only [Function.comp_def, F]
    congr 2; ext u v; exact (max_eq_right (hB_nn ω u v)).symm
  rw [heq]; exact hF_cont.measurable.comp hB_pi

/-- Measurability of `ω ↦ dysonProp (B ω) h j₁ j₂ a b` for nonnegative measurable rates `B`
and `j₁ ≤ j₂`. -/
theorem measurable_dysonProp_of_nonneg {α : Type*} [MeasurableSpace α] {N : ℕ}
    {h : ℝ} (hh : 0 ≤ h) {B : α → ℕ → Fin N → Fin N → ℝ}
    (hB_nn : ∀ ω j u v, 0 ≤ B ω j u v) (hB_meas : ∀ j u v, Measurable (fun ω ↦ B ω j u v))
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) (a b : Fin N) :
    Measurable (fun ω ↦ dysonProp (B ω) h j₁ j₂ a b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d generalizing a b with
  | zero =>
    simp only [Nat.add_zero, dysonProp_self]; exact measurable_const
  | succ m ih =>
    simp_rw [← Nat.add_assoc, dysonProp_succ_right _ h (Nat.le_add_right j₁ m),
      Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun c _ ↦
      (measurable_dysonStepMat_of_nonneg hh (fun ω ↦ hB_nn ω (j₁ + m))
        (fun u v ↦ hB_meas (j₁ + m) u v) a c).mul (ih c b)

/-- `dysonChain δ g x₀ k` depends only on the noise steps `r < k`. -/
theorem dysonChain_congr_lt {N : ℕ} (δ : ℝ) {g₁ g₂ : ℕ → Fin N × Fin N → ℝ}
    (x₀ : Fin N → ℝ) :
    ∀ k : ℕ, (∀ r < k, g₁ r = g₂ r) → dysonChain δ g₁ x₀ k = dysonChain δ g₂ x₀ k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [dysonChain_succ]
    rw [h k (Nat.lt_succ_self k),
      dysonChain_congr_lt δ x₀ k fun r hr ↦ h r (Nat.lt_succ_of_lt hr)]

end MatrixTelescoping

/-! ### Section 2: GUE off-diagonal moments and operator-norm tail -/

section GueMoments

/-- Explicit formula `‖H p q‖^2 = (2 * N)⁻¹ * (g (p, q)^2 + g (q, p)^2)` for `p ≠ q` in GUE. -/
theorem norm_sq_gaussianEnsemble_two_ne {N : ℕ} (g : Fin N × Fin N → ℝ)
    {p q : Fin N} (hpq : p ≠ q) :
    ‖gaussianEnsemble 2 N g p q‖ ^ 2 = (2 * (N : ℝ))⁻¹ * (g (p, q) ^ 2 + g (q, p) ^ 2) := by
  have hlt_case : ∀ {u v : Fin N}, u < v →
      ‖gaussianEnsemble 2 N g u v‖ ^ 2 = (2 * (N : ℝ))⁻¹ * (g (u, v) ^ 2 + g (v, u) ^ 2) := by
    intro u v huv
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      re_gaussianEnsemble_two_of_lt g huv, im_gaussianEnsemble_two_of_lt g huv]
    have hsq : ((Real.sqrt (N : ℝ))⁻¹ / Real.sqrt 2) ^ 2 = (2 * (N : ℝ))⁻¹ := by
      rw [div_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt (by norm_num)]
      ring
    calc ((Real.sqrt (N : ℝ))⁻¹ / Real.sqrt 2 * g (u, v)) *
          ((Real.sqrt (N : ℝ))⁻¹ / Real.sqrt 2 * g (u, v)) +
        ((Real.sqrt (N : ℝ))⁻¹ / Real.sqrt 2 * g (v, u)) *
          ((Real.sqrt (N : ℝ))⁻¹ / Real.sqrt 2 * g (v, u))
        = ((Real.sqrt (N : ℝ))⁻¹ / Real.sqrt 2) ^ 2 * (g (u, v) ^ 2 + g (v, u) ^ 2) := by ring
      _ = (2 * (N : ℝ))⁻¹ * (g (u, v) ^ 2 + g (v, u) ^ 2) := by rw [hsq]
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact hlt_case hlt
  · have hherm : gaussianEnsemble 2 N g p q = star (gaussianEnsemble 2 N g q p) :=
      ((isHermitian_gaussianEnsemble 2 N g).apply p q).symm
    rw [hherm, norm_star, hlt_case hgt, add_comm]

/-- Mean of `‖H p q‖^2` for `p ≠ q` under `gaussianMatrixMeasure N` equals `N⁻¹`. -/
theorem integral_norm_sq_gaussianEnsemble_two_ne {N : ℕ} (hN : 1 ≤ N)
    {p q : Fin N} (hpq : p ≠ q) :
    ∫ g, ‖gaussianEnsemble 2 N g p q‖ ^ 2 ∂gaussianMatrixMeasure N = (N : ℝ)⁻¹ := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  simp_rw [norm_sq_gaussianEnsemble_two_ne _ hpq]
  have hi1 : Integrable (fun g : Fin N × Fin N → ℝ ↦ g (p, q) ^ 2) (gaussianMatrixMeasure N) :=
    (memLp_eval_gaussianMatrixMeasure N (p, q) 2).integrable_sq
  have hi2 : Integrable (fun g : Fin N × Fin N → ℝ ↦ g (q, p) ^ 2) (gaussianMatrixMeasure N) :=
    (memLp_eval_gaussianMatrixMeasure N (q, p) 2).integrable_sq
  rw [integral_const_mul, integral_add hi1 hi2,
    integral_eval_sq_gaussianMatrixMeasure, integral_eval_sq_gaussianMatrixMeasure]
  field_simp [hN_ne]; ring

/-- Second-moment bound for the centered off-diagonal squared modulus `‖H p q‖^2 - N⁻¹`. -/
theorem integral_sq_norm_sq_gaussianEnsemble_two_sub_le {N : ℕ} (hN : 1 ≤ N)
    {p q : Fin N} (hpq : p ≠ q) :
    ∫ g, (‖gaussianEnsemble 2 N g p q‖ ^ 2 - (N : ℝ)⁻¹) ^ 2 ∂gaussianMatrixMeasure N ≤
      2 / (N : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpt : ∀ g : Fin N × Fin N → ℝ,
      (‖gaussianEnsemble 2 N g p q‖ ^ 2 - (N : ℝ)⁻¹) ^ 2 ≤
        (2 * (N : ℝ) ^ 2)⁻¹ * ((g (p, q) ^ 2 - 1) ^ 2 + (g (q, p) ^ 2 - 1) ^ 2) := fun g ↦ by
    rw [norm_sq_gaussianEnsemble_two_ne g hpq]
    have heq : (2 * (N : ℝ))⁻¹ * (g (p, q) ^ 2 + g (q, p) ^ 2) - (N : ℝ)⁻¹ =
        (2 * (N : ℝ))⁻¹ * ((g (p, q) ^ 2 - 1) + (g (q, p) ^ 2 - 1)) := by
      field_simp [hN_pos.ne']; ring
    rw [heq, mul_pow]
    have hsq : ((g (p, q) ^ 2 - 1) + (g (q, p) ^ 2 - 1)) ^ 2 ≤
        2 * ((g (p, q) ^ 2 - 1) ^ 2 + (g (q, p) ^ 2 - 1) ^ 2) := by
      nlinarith [sq_nonneg ((g (p, q) ^ 2 - 1) - (g (q, p) ^ 2 - 1))]
    calc ((2 * (N : ℝ))⁻¹) ^ 2 * ((g (p, q) ^ 2 - 1) + (g (q, p) ^ 2 - 1)) ^ 2
        ≤ ((2 * (N : ℝ))⁻¹) ^ 2 * (2 * ((g (p, q) ^ 2 - 1) ^ 2 + (g (q, p) ^ 2 - 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = (2 * (N : ℝ) ^ 2)⁻¹ * ((g (p, q) ^ 2 - 1) ^ 2 + (g (q, p) ^ 2 - 1) ^ 2) := by
          field_simp [hN_pos.ne']
  have hint_c : ∀ r : Fin N × Fin N,
      Integrable (fun g : Fin N × Fin N → ℝ ↦ (g r ^ 2 - 1) ^ 2) (gaussianMatrixMeasure N) := by
    intro r
    have h4 : Integrable (fun g : Fin N × Fin N → ℝ ↦ g r ^ 4) (gaussianMatrixMeasure N) :=
      (memLp_eval_gaussianMatrixMeasure N r 4).integrable_norm_rpow (by norm_num) (by simp) |>.congr
        (ae_of_all _ fun g ↦ by
          dsimp only; rw [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast,
            Even.pow_abs (by decide : Even 4)])
    have h2 : Integrable (fun g : Fin N × Fin N → ℝ ↦ g r ^ 2) (gaussianMatrixMeasure N) :=
      (memLp_eval_gaussianMatrixMeasure N r 2).integrable_sq
    have heq : (fun g : Fin N × Fin N → ℝ ↦ (g r ^ 2 - 1) ^ 2) =
        fun g ↦ g r ^ 4 - 2 * g r ^ 2 + 1 := by ext g; ring
    rw [heq]; exact (h4.sub (h2.const_mul 2)).add (integrable_const 1)
  have hint_val : ∀ r : Fin N × Fin N,
      ∫ g : Fin N × Fin N → ℝ, (g r ^ 2 - 1) ^ 2 ∂gaussianMatrixMeasure N = 2 := by
    intro r
    have h4 : Integrable (fun g : Fin N × Fin N → ℝ ↦ g r ^ 4) (gaussianMatrixMeasure N) :=
      (memLp_eval_gaussianMatrixMeasure N r 4).integrable_norm_rpow (by norm_num) (by simp) |>.congr
        (ae_of_all _ fun g ↦ by
          dsimp only; rw [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast,
            Even.pow_abs (by decide : Even 4)])
    have h2 : Integrable (fun g : Fin N × Fin N → ℝ ↦ g r ^ 2) (gaussianMatrixMeasure N) :=
      (memLp_eval_gaussianMatrixMeasure N r 2).integrable_sq
    have heq : (fun g : Fin N × Fin N → ℝ ↦ (g r ^ 2 - 1) ^ 2) =
        fun g ↦ g r ^ 4 - 2 * g r ^ 2 + 1 := by ext g; ring
    have hsub : Integrable (fun g : Fin N × Fin N → ℝ ↦ g r ^ 4 - 2 * g r ^ 2)
        (gaussianMatrixMeasure N) := h4.sub (h2.const_mul 2)
    rw [heq, integral_add hsub (integrable_const 1), integral_sub h4 (h2.const_mul 2),
      integral_const_mul,
      integral_eval_pow_four_gaussianMatrixMeasure, integral_eval_sq_gaussianMatrixMeasure,
      integral_const, probReal_univ, one_smul]
    norm_num
  have hint_rhs : Integrable (fun g : Fin N × Fin N → ℝ ↦
      (2 * (N : ℝ) ^ 2)⁻¹ * ((g (p, q) ^ 2 - 1) ^ 2 + (g (q, p) ^ 2 - 1) ^ 2))
      (gaussianMatrixMeasure N) :=
    ((hint_c (p, q)).add (hint_c (q, p))).const_mul _
  have hint_lhs : Integrable (fun g : Fin N × Fin N → ℝ ↦
      (‖gaussianEnsemble 2 N g p q‖ ^ 2 - (N : ℝ)⁻¹) ^ 2) (gaussianMatrixMeasure N) := by
    refine Integrable.mono' hint_rhs ?_ (ae_of_all _ fun g ↦ ?_)
    · exact (((continuous_norm.measurable.comp
        (measurable_gaussianEnsemble_two_apply N p q)).pow_const 2).sub
        measurable_const).pow_const 2 |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt g
  calc ∫ g, (‖gaussianEnsemble 2 N g p q‖ ^ 2 - (N : ℝ)⁻¹) ^ 2 ∂gaussianMatrixMeasure N
      ≤ ∫ g, (2 * (N : ℝ) ^ 2)⁻¹ * ((g (p, q) ^ 2 - 1) ^ 2 + (g (q, p) ^ 2 - 1) ^ 2)
          ∂gaussianMatrixMeasure N := integral_mono hint_lhs hint_rhs hpt
    _ = (2 * (N : ℝ) ^ 2)⁻¹ * (2 + 2) := by
        rw [integral_const_mul, integral_add (hint_c (p, q)) (hint_c (q, p)),
          hint_val (p, q), hint_val (q, p)]
    _ = 2 / (N : ℝ) ^ 2 := by field_simp [hN_pos.ne']; ring

/-- `MemLp 2` for the centered off-diagonal squared modulus `‖H p q‖^2 - N⁻¹`. -/
theorem memLp_norm_sq_gaussianEnsemble_two_sub {N : ℕ}
    {p q : Fin N} (hpq : p ≠ q) :
    MemLp (fun g : Fin N × Fin N → ℝ ↦ ‖gaussianEnsemble 2 N g p q‖ ^ 2 - (N : ℝ)⁻¹)
      2 (gaussianMatrixMeasure N) := by
  have h1 : MemLp (fun g : Fin N × Fin N → ℝ ↦ g (p, q) ^ 2) 2 (gaussianMatrixMeasure N) := by
    have h4 := (memLp_eval_gaussianMatrixMeasure N (p, q) 4).integrable_norm_rpow
      (by norm_num) (by simp)
    refine memLp_two_iff_integrable_sq
      (((measurable_pi_apply (p, q)).pow_const 2).aestronglyMeasurable) |>.mpr ?_
    refine h4.congr (ae_of_all _ fun g ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast,
      Even.pow_abs (by decide : Even 4)]; ring
  have h2 : MemLp (fun g : Fin N × Fin N → ℝ ↦ g (q, p) ^ 2) 2 (gaussianMatrixMeasure N) := by
    have h4 := (memLp_eval_gaussianMatrixMeasure N (q, p) 4).integrable_norm_rpow
      (by norm_num) (by simp)
    refine memLp_two_iff_integrable_sq
      (((measurable_pi_apply (q, p)).pow_const 2).aestronglyMeasurable) |>.mpr ?_
    refine h4.congr (ae_of_all _ fun g ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast,
      Even.pow_abs (by decide : Even 4)]; ring
  have heq : (fun g : Fin N × Fin N → ℝ ↦ ‖gaussianEnsemble 2 N g p q‖ ^ 2 - (N : ℝ)⁻¹) =
      fun g ↦ (2 * (N : ℝ))⁻¹ * (g (p, q) ^ 2 + g (q, p) ^ 2) - (N : ℝ)⁻¹ := by
    ext g; rw [norm_sq_gaussianEnsemble_two_ne g hpq]
  rw [heq]
  exact ((h1.add h2).const_mul _).sub (memLp_const _)

/-- Exponential operator-norm tail bound for `gaussianEnsemble 2 N`. -/
theorem prob_opNorm_gaussianEnsemble_two_gt_le {N : ℕ} (hN : 1 ≤ N)
    {R : ℝ} (hR : 0 ≤ R) :
    (gaussianMatrixMeasure N).real {g | R < ‖gaussianEnsemble 2 N g‖} ≤
      (Real.sqrt 2) ^ (N ^ 2) * Real.exp (-((N : ℝ) * R ^ 2) / 4) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsub : {g : Fin N × Fin N → ℝ | R < ‖gaussianEnsemble 2 N g‖} ⊆
      {g | (Real.sqrt (N : ℝ) * R) ^ 2 < beyFrobSq (gueMat g)} := by
    intro g hg
    rw [Set.mem_ofPred_eq] at hg ⊢
    have hnorm : ‖gaussianEnsemble 2 N g‖ ≤
        (Real.sqrt (N : ℝ))⁻¹ * Real.sqrt (beyFrobSq (gueMat g)) := by
      rw [gaussianEnsemble_two_eq_smul_gueMat, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left (norm_le_sqrt_frobNormSq (gueMat g))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have h1 : Real.sqrt (N : ℝ) * R < Real.sqrt (beyFrobSq (gueMat g)) := by
      have h2 := lt_of_lt_of_le hg hnorm
      have h3 := (lt_inv_mul_iff₀ (Real.sqrt_pos.mpr hN_pos)).mp h2
      linarith
    have hsq := pow_lt_pow_left₀ h1 (mul_nonneg (Real.sqrt_nonneg _) hR) (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (beyFrobSq_nonneg _)] at hsq
  have htail := prob_frobNormSq_gueMat_gt_le (N := N) (Real.sqrt (N : ℝ) * R)
  have hsq_eq : (Real.sqrt (N : ℝ) * R) ^ 2 = (N : ℝ) * R ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hN_pos.le]
  have hsub' : {g : Fin N × Fin N → ℝ | R < ‖gaussianEnsemble 2 N g‖} ⊆
      {g | (N : ℝ) * R ^ 2 < beyFrobSq (gueMat g)} := by
    simpa only [hsq_eq] using hsub
  rw [hsq_eq] at htail
  exact (measureReal_mono hsub').trans htail

end GueMoments

/-! ### Section 3: Adapted martingale orthogonality on `dysonChainMeasure` -/

section AdaptedOrthogonality

/-- **Adapted martingale `L²` bound on `dysonChainMeasure`**: if `c m` is measurable, bounded by
`C_c`, and depends only on coordinates `< k₀ + m`, while `ψ ∈ L²(gaussianMatrixMeasure N)` has
mean `0` and second moment `≤ σ²`, then `E[(∑ m, c m g * ψ (g (k₀ + m)))^2] ≤ L * C_c^2 * σ²`. -/
theorem integral_sq_adapted_sum_le {N K k₀ L : ℕ} (hkL : k₀ + L ≤ K)
    (c : Fin L → (Fin K → Fin N × Fin N → ℝ) → ℝ)
    {C_c σsq : ℝ} (hCc : 0 ≤ C_c) (hσ : 0 ≤ σsq)
    (hc_meas : ∀ m : Fin L, Measurable (c m))
    (hc_bd : ∀ (m : Fin L) (g : Fin K → Fin N × Fin N → ℝ), |c m g| ≤ C_c)
    (hc_adapt : ∀ (m : Fin L) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + m.val → g₁ r = g₂ r) → c m g₁ = c m g₂)
    {ψ : (Fin N × Fin N → ℝ) → ℝ}
    (hψ_lp : MemLp ψ 2 (gaussianMatrixMeasure N))
    (hψ_zero : ∫ x, ψ x ∂gaussianMatrixMeasure N = 0)
    (hψ_sq : ∫ x, ψ x ^ 2 ∂gaussianMatrixMeasure N ≤ σsq) :
    ∫ g, (∑ m : Fin L, c m g * ψ (g ⟨k₀ + m.val, by omega⟩)) ^ 2
        ∂dysonChainMeasure N K ≤ (L : ℝ) * C_c ^ 2 * σsq := by
  by_cases hL0 : L = 0
  · subst hL0; simp
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  let X : Fin L → (Fin (K' + 1) → Fin N × Fin N → ℝ) → ℝ := fun m g ↦
    c m g * ψ (g ⟨k₀ + m.val, by omega⟩)
  have hcoord_mp : ∀ idx : Fin (K' + 1),
      MeasurePreserving (fun g : Fin (K' + 1) → Fin N × Fin N → ℝ ↦ g idx)
        (dysonChainMeasure N (K' + 1)) (gaussianMatrixMeasure N) := fun idx ↦
    measurePreserving_eval (fun _ : Fin (K' + 1) ↦ gaussianMatrixMeasure N) idx
  have hX_lp : ∀ m : Fin L, MemLp (X m) 2 (dysonChainMeasure N (K' + 1)) := fun m ↦ by
    have hψ_comp : MemLp (fun g : Fin (K' + 1) → Fin N × Fin N → ℝ ↦
        ψ (g ⟨k₀ + m.val, by omega⟩)) 2 (dysonChainMeasure N (K' + 1)) :=
      hψ_lp.comp_measurePreserving (hcoord_mp ⟨k₀ + m.val, by omega⟩)
    refine (hψ_comp.const_mul C_c).mono
      ((hc_meas m).aestronglyMeasurable.mul hψ_comp.aestronglyMeasurable)
      (ae_of_all _ fun g ↦ ?_)
    dsimp only [X]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hCc]
    exact mul_le_mul_of_nonneg_right (hc_bd m g) (abs_nonneg _)
  have hprod_int : ∀ m₁ m₂ : Fin L,
      Integrable (fun g ↦ X m₁ g * X m₂ g) (dysonChainMeasure N (K' + 1)) := fun m₁ m₂ ↦
    (hX_lp m₁).integrable_mul (hX_lp m₂)
  have hdiag : ∀ m : Fin L,
      ∫ g, X m g * X m g ∂dysonChainMeasure N (K' + 1) ≤ C_c ^ 2 * σsq := by
    intro m
    let idx : Fin (K' + 1) := ⟨k₀ + m.val, by omega⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K' + 1) ↦ Fin N × Fin N → ℝ) idx
    have hmp : MeasurePreserving e.symm
        ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K'))
        (dysonChainMeasure N (K' + 1)) :=
      (measurePreserving_piFinSuccAbove
        (fun _ : Fin (K' + 1) ↦ gaussianMatrixMeasure N) idx).symm
    let g_zero : Fin N × Fin N → ℝ := fun _ ↦ 0
    have hindep : ∀ (x : Fin N × Fin N → ℝ) (y : Fin K' → Fin N × Fin N → ℝ),
        c m (e.symm (x, y)) = c m (e.symm (g_zero, y)) := fun x y ↦ by
      refine hc_adapt m _ _ fun r hr ↦ ?_
      have hne : r ≠ idx := fun h ↦ by
        have h' := congrArg Fin.val h; dsimp only [idx] at h'; omega
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      have h1 := congrFun (congrArg Prod.snd (e.apply_symm_apply (x, y))) j
      have h2 := congrFun (congrArg Prod.snd (e.apply_symm_apply (g_zero, y))) j
      exact h1.trans h2.symm
    have hidx_eq : ∀ (x : Fin N × Fin N → ℝ) (y : Fin K' → Fin N × Fin N → ℝ),
        e.symm (x, y) idx = x := fun x y ↦
      congrArg Prod.fst (e.apply_symm_apply (x, y))
    rw [← hmp.integral_comp' (g := fun g ↦ X m g * X m g)]
    have hfun : (fun p : (Fin N × Fin N → ℝ) × (Fin K' → Fin N × Fin N → ℝ) ↦
          X m (e.symm p) * X m (e.symm p)) =
        fun p ↦ ψ p.1 ^ 2 * (c m (e.symm (g_zero, p.2))) ^ 2 := by
      ext ⟨x, y⟩; dsimp only [X]; rw [hindep x y, hidx_eq x y]; ring
    rw [hfun, integral_prod_mul (f := fun x ↦ ψ x ^ 2)
      (g := fun y ↦ (c m (e.symm (g_zero, y))) ^ 2)]
    have hc_int : ∫ y : Fin K' → Fin N × Fin N → ℝ,
        (c m (e.symm (g_zero, y))) ^ 2 ∂dysonChainMeasure N K' ≤ C_c ^ 2 := by
      have hm_c : Measurable (fun y : Fin K' → Fin N × Fin N → ℝ ↦
          (c m (e.symm (g_zero, y))) ^ 2) :=
        ((hc_meas m).comp (e.symm.measurable.comp
          (measurable_const.prodMk measurable_id))).pow_const 2
      have hint_c : Integrable (fun y : Fin K' → Fin N × Fin N → ℝ ↦
          (c m (e.symm (g_zero, y))) ^ 2) (dysonChainMeasure N K') :=
        Integrable.of_bound hm_c.aestronglyMeasurable (C_c ^ 2)
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hc_bd m _) 2)
      calc ∫ y, (c m (e.symm (g_zero, y))) ^ 2 ∂dysonChainMeasure N K'
          ≤ ∫ _y, C_c ^ 2 ∂dysonChainMeasure N K' :=
            integral_mono hint_c (integrable_const _) fun y ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc_bd m _) 2
        _ = C_c ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    have hψ_nn : 0 ≤ ∫ x, ψ x ^ 2 ∂gaussianMatrixMeasure N :=
      integral_nonneg fun _ ↦ sq_nonneg _
    calc (∫ x, ψ x ^ 2 ∂gaussianMatrixMeasure N) *
          (∫ y, (c m (e.symm (g_zero, y))) ^ 2 ∂dysonChainMeasure N K')
        ≤ σsq * C_c ^ 2 := mul_le_mul hψ_sq hc_int
          (integral_nonneg fun _ ↦ sq_nonneg _) hσ
      _ = C_c ^ 2 * σsq := mul_comm _ _
  have hcross : ∀ m₁ m₂ : Fin L, m₁ < m₂ →
      ∫ g, X m₁ g * X m₂ g ∂dysonChainMeasure N (K' + 1) = 0 := by
    intro m₁ m₂ hlt
    let idx : Fin (K' + 1) := ⟨k₀ + m₂.val, by omega⟩
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K' + 1) ↦ Fin N × Fin N → ℝ) idx
    have hmp : MeasurePreserving e.symm
        ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K'))
        (dysonChainMeasure N (K' + 1)) :=
      (measurePreserving_piFinSuccAbove
        (fun _ : Fin (K' + 1) ↦ gaussianMatrixMeasure N) idx).symm
    let g_zero : Fin N × Fin N → ℝ := fun _ ↦ 0
    have hindep_coord : ∀ (r : Fin (K' + 1)), r.val < k₀ + m₂.val →
        ∀ (x : Fin N × Fin N → ℝ) (y : Fin K' → Fin N × Fin N → ℝ),
          e.symm (x, y) r = e.symm (g_zero, y) r := fun r hr x y ↦ by
      have hne : r ≠ idx := fun h ↦ by
        have h' := congrArg Fin.val h; dsimp only [idx] at h'; omega
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      have h1 := congrFun (congrArg Prod.snd (e.apply_symm_apply (x, y))) j
      have h2 := congrFun (congrArg Prod.snd (e.apply_symm_apply (g_zero, y))) j
      exact h1.trans h2.symm
    have hidx_eq : ∀ (x : Fin N × Fin N → ℝ) (y : Fin K' → Fin N × Fin N → ℝ),
        e.symm (x, y) idx = x := fun x y ↦
      congrArg Prod.fst (e.apply_symm_apply (x, y))
    rw [← hmp.integral_comp' (g := fun g ↦ X m₁ g * X m₂ g)]
    have hfun : (fun p : (Fin N × Fin N → ℝ) × (Fin K' → Fin N × Fin N → ℝ) ↦
          X m₁ (e.symm p) * X m₂ (e.symm p)) =
        fun p ↦ ψ p.1 * (X m₁ (e.symm (g_zero, p.2)) * c m₂ (e.symm (g_zero, p.2))) := by
      ext ⟨x, y⟩; dsimp only [X]
      have h1 : c m₁ (e.symm (x, y)) = c m₁ (e.symm (g_zero, y)) :=
        hc_adapt m₁ _ _ fun r hr ↦ hindep_coord r (by omega) x y
      have h2 : c m₂ (e.symm (x, y)) = c m₂ (e.symm (g_zero, y)) :=
        hc_adapt m₂ _ _ fun r hr ↦ hindep_coord r hr x y
      have h3 : e.symm (x, y) ⟨k₀ + m₁.val, by omega⟩ =
          e.symm (g_zero, y) ⟨k₀ + m₁.val, by omega⟩ :=
        hindep_coord ⟨k₀ + m₁.val, by omega⟩ (by simp only; omega) x y
      rw [h1, h2, h3, hidx_eq x y]; ring
    rw [hfun, integral_prod_mul (f := ψ)
      (g := fun y ↦ X m₁ (e.symm (g_zero, y)) * c m₂ (e.symm (g_zero, y))),
      hψ_zero, zero_mul]
  have hexpand : (fun g : Fin (K' + 1) → Fin N × Fin N → ℝ ↦
        (∑ m : Fin L, X m g) ^ 2) =
      fun g ↦ ∑ m₁ : Fin L, ∑ m₂ : Fin L, X m₁ g * X m₂ g := by
    ext g; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.mul_sum _ _ _
  change ∫ g, (∑ m : Fin L, X m g) ^ 2 ∂dysonChainMeasure N (K' + 1) ≤ _
  rw [hexpand, integral_finsetSum _ fun m₁ _ ↦
    integrable_finsetSum _ fun m₂ _ ↦ hprod_int m₁ m₂]
  have hsum_eq : ∑ m₁ : Fin L, ∫ g, (∑ m₂ : Fin L, X m₁ g * X m₂ g)
        ∂dysonChainMeasure N (K' + 1) =
      ∑ m : Fin L, ∫ g, X m g * X m g ∂dysonChainMeasure N (K' + 1) := by
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [integral_finsetSum _ fun m₂ _ ↦ hprod_int m₁ m₂,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₁)]
    have hrest : ∑ m₂ ∈ Finset.univ.erase m₁,
        ∫ g, X m₁ g * X m₂ g ∂dysonChainMeasure N (K' + 1) = 0 := by
      refine Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hm₂) with hlt | hgt
      · have heq : (fun g ↦ X m₁ g * X m₂ g) = fun g ↦ X m₂ g * X m₁ g := by
          ext g; ring
        rw [heq]; exact hcross m₂ m₁ hlt
      · exact hcross m₁ m₂ hgt
    rw [hrest, add_zero]
  rw [hsum_eq]
  calc ∑ m : Fin L, ∫ g, X m g * X m g ∂dysonChainMeasure N (K' + 1)
      ≤ ∑ _m : Fin L, (C_c ^ 2 * σsq) := Finset.sum_le_sum fun m _ ↦ hdiag m
    _ = (L : ℝ) * C_c ^ 2 * σsq := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- `L¹` corollary of `integral_sq_adapted_sum_le` via Cauchy--Schwarz. -/
theorem integral_abs_adapted_sum_le {N K k₀ L : ℕ} (hkL : k₀ + L ≤ K)
    (c : Fin L → (Fin K → Fin N × Fin N → ℝ) → ℝ)
    {C_c σsq : ℝ} (hCc : 0 ≤ C_c) (hσ : 0 ≤ σsq)
    (hc_meas : ∀ m : Fin L, Measurable (c m))
    (hc_bd : ∀ (m : Fin L) (g : Fin K → Fin N × Fin N → ℝ), |c m g| ≤ C_c)
    (hc_adapt : ∀ (m : Fin L) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + m.val → g₁ r = g₂ r) → c m g₁ = c m g₂)
    {ψ : (Fin N × Fin N → ℝ) → ℝ}
    (hψ_lp : MemLp ψ 2 (gaussianMatrixMeasure N))
    (hψ_zero : ∫ x, ψ x ∂gaussianMatrixMeasure N = 0)
    (hψ_sq : ∫ x, ψ x ^ 2 ∂gaussianMatrixMeasure N ≤ σsq) :
    ∫ g, |∑ m : Fin L, c m g * ψ (g ⟨k₀ + m.val, by omega⟩)|
        ∂dysonChainMeasure N K ≤ Real.sqrt ((L : ℝ) * C_c ^ 2 * σsq) := by
  let S : (Fin K → Fin N × Fin N → ℝ) → ℝ := fun g ↦
    ∑ m : Fin L, c m g * ψ (g ⟨k₀ + m.val, by omega⟩)
  have hS_lp : MemLp S 2 (dysonChainMeasure N K) := by
    refine memLp_finsetSum Finset.univ fun m _ ↦ ?_
    have hmp := measurePreserving_eval (fun _ : Fin K ↦ gaussianMatrixMeasure N)
      ⟨k₀ + m.val, by omega⟩
    have hψc := hψ_lp.comp_measurePreserving hmp
    refine (hψc.const_mul C_c).mono
      ((hc_meas m).aestronglyMeasurable.mul hψc.aestronglyMeasurable)
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hCc]
    exact mul_le_mul_of_nonneg_right (hc_bd m g) (abs_nonneg _)
  have hS_int : Integrable (fun g ↦ |S g|) (dysonChainMeasure N K) :=
    (hS_lp.integrable one_le_two).abs
  have hS_sq_int : Integrable (fun g ↦ (S g) ^ 2) (dysonChainMeasure N K) := hS_lp.integrable_sq
  have hcs : (∫ g, |S g| ∂dysonChainMeasure N K) ^ 2 ≤
      ∫ g, (S g) ^ 2 ∂dysonChainMeasure N K := by
    set μS : ℝ := ∫ g, |S g| ∂dysonChainMeasure N K
    have h0 : 0 ≤ ∫ g, (|S g| - μS) ^ 2 ∂dysonChainMeasure N K :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun g ↦ (|S g| - μS) ^ 2) = fun g ↦ (S g) ^ 2 - 2 * μS * |S g| + μS ^ 2 := by
      ext g; rw [sub_sq, sq_abs]; ring
    rw [hexp, integral_add (f := fun g ↦ (S g) ^ 2 - 2 * μS * |S g|) (g := fun _ ↦ μS ^ 2)
      (hS_sq_int.sub (hS_int.const_mul (2 * μS))) (integrable_const _),
      integral_sub hS_sq_int (hS_int.const_mul (2 * μS)), integral_const_mul,
      integral_const, probReal_univ, one_smul] at h0
    linarith
  have hl2 := integral_sq_adapted_sum_le hkL c hCc hσ hc_meas hc_bd hc_adapt hψ_lp hψ_zero hψ_sq
  have hnn : 0 ≤ ∫ g, |S g| ∂dysonChainMeasure N K := integral_nonneg fun _ ↦ abs_nonneg _
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt (hcs.trans hl2)

end AdaptedOrthogonality

/-! ### Section 4: Uniform-in-`B` block-window displacement bound -/

section BlockWindowDisplacement

/-- Two-sided linear bound `t ≤ -log (1 - t) ≤ 2 * t` for `0 < t ≤ 1 / 4`. -/
theorem neg_log_one_sub_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) :
    t ≤ -Real.log (1 - t) ∧ -Real.log (1 - t) ≤ 2 * t := by
  have h1t : 0 < 1 - t := by linarith
  refine ⟨?_, ?_⟩
  · have h := Real.log_le_sub_one_of_pos h1t; linarith
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
    rw [Real.log_inv] at h
    have hinv : (1 - t)⁻¹ - 1 ≤ 2 * t := by
      have h1 : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [h1t.ne']; ring
      rw [h1, div_le_iff₀ h1t]; nlinarith
    linarith

/-- Elementary bound `1 - exp (-x) ≤ x`. -/
private lemma one_sub_exp_neg_le {x : ℝ} : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

/-- Elementary second-order Taylor bound `0 ≤ exp x - 1 - x ≤ x ^ 2` for `0 ≤ x ≤ 1 / 2`. -/
theorem exp_sub_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ Real.exp x - 1 - x ∧ Real.exp x - 1 - x ≤ x ^ 2 := by
  refine ⟨by linarith [Real.add_one_le_exp x], ?_⟩
  have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; linarith) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hb
  have habs : Real.exp x - 1 - x ≤ |Real.exp x - (1 + x)| := by
    have : Real.exp x - 1 - x = Real.exp x - (1 + x) := by ring
    rw [this]; exact le_abs_self _
  rw [abs_of_nonneg hx0] at hb
  have hfac : x ^ 2 * ((2 + 1 : ℝ) / (2 * 2)) ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  linarith

/-- **Uniform-in-`B` block-window displacement bound**: for monotone initial condition `x₀` with
`‖x₀‖_∞ ≤ M_bd`, the probability that any eigenvalue moves by more than `r_win` within any of the
`J` macro-blocks of length `B` is bounded independently of `B`. -/
theorem prob_dysonChain_block_window_compl_le {N J B : ℕ} (hN : 1 ≤ N) (hJ : 1 ≤ J) (hB : 1 ≤ B)
    {t₁ M_bd R_traj r_win : ℝ} (ht₁0 : 0 < t₁) (ht₁1 : t₁ ≤ 1 / 4)
    (hM : 0 ≤ M_bd) (hRt : 0 < R_traj) (hrw : 0 < r_win)
    {x₀ : Fin N → ℝ} (hx₀ : Monotone x₀) (hx₀_bd : ∀ p : Fin N, |x₀ p| ≤ M_bd)
    (hdrift : (-Real.log (1 - t₁) / (J : ℝ)) * (Real.sqrt (N : ℝ) * M_bd + R_traj) ≤
      r_win / 2) :
    let h : ℝ := -Real.log (1 - t₁) / (J : ℝ)
    let δ_micro : ℝ := 1 - Real.exp (-(h / (B : ℝ)))
    (dysonChainMeasure N (J * B)).real
        {g | ∃ j < J, ∃ m ≤ B, ∃ p : Fin N,
          r_win < |dysonChain δ_micro (extendNoise g) x₀ (j * B + m) p -
            dysonChain δ_micro (extendNoise g) x₀ (j * B) p|} ≤
      2 * (N : ℝ) ^ 2 * Real.exp (-(R_traj ^ 2) / (4 * (N : ℝ) * (-Real.log (1 - t₁)))) +
      (J : ℝ) * (2 * (N : ℝ) ^ 2 *
        Real.exp (-((r_win / 2) ^ 2) / (4 * (N : ℝ) * (-Real.log (1 - t₁) / (J : ℝ))))) := by
  intro h δ_micro
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  obtain ⟨hlog_ge, hlog_le⟩ := neg_log_one_sub_bounds ht₁0 ht₁1
  have hlog_pos : 0 < -Real.log (1 - t₁) := lt_of_lt_of_le ht₁0 hlog_ge
  have hlog_half : -Real.log (1 - t₁) ≤ 1 / 2 := by linarith
  have hh_pos : 0 < h := div_pos hlog_pos hJ_pos
  have hδ_pos : 0 < δ_micro := by
    dsimp only [δ_micro]
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hh_pos hB_pos))]
  have hδ_le : δ_micro ≤ h / (B : ℝ) := one_sub_exp_neg_le
  have hJB_δ : ((J * B : ℕ) : ℝ) * δ_micro ≤ -Real.log (1 - t₁) := by
    push_cast
    calc (J : ℝ) * (B : ℝ) * δ_micro
        ≤ (J : ℝ) * (B : ℝ) * (h / (B : ℝ)) := mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ = -Real.log (1 - t₁) := by dsimp only [h]; field_simp [hJ_pos.ne', hB_pos.ne']
  have hB_δ : (B : ℝ) * δ_micro ≤ h := by
    calc (B : ℝ) * δ_micro ≤ (B : ℝ) * (h / (B : ℝ)) :=
          mul_le_mul_of_nonneg_left hδ_le hB_pos.le
      _ = h := mul_div_cancel₀ h hB_pos.ne'
  have hh_half : h ≤ 1 / 2 := by
    dsimp only [h]; rw [div_le_iff₀ hJ_pos]
    have h1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    nlinarith
  have hδ_le1 : δ_micro ≤ 1 := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have : h / (B : ℝ) ≤ h := div_le_self hh_pos.le this
    linarith
  -- Transfer the trajectory event to `eigAsc (matrixOUChain ...)` via joint law equivalence.
  let A₀ : Matrix (Fin N) (Fin N) ℂ := diagReal x₀
  have hA₀ : A₀.IsHermitian := isHermitian_diagReal x₀
  have hA₀_eig : eigAsc A₀ hA₀ = x₀ := eigAsc_diagReal_of_monotone hx₀
  let BadTr : Set (Fin (J * B + 1) → Fin N → ℝ) :=
    {tr | ∃ j : Fin J, ∃ m : Fin (B + 1), ∃ p : Fin N,
      r_win < |tr ⟨j.val * B + m.val, by nlinarith [j.isLt, m.isLt]⟩ p -
        tr ⟨j.val * B, by nlinarith [j.isLt]⟩ p|}
  have hBadTr_meas : MeasurableSet BadTr := by
    have heq : BadTr = ⋃ j : Fin J, ⋃ m : Fin (B + 1), ⋃ p : Fin N,
        {tr : Fin (J * B + 1) → Fin N → ℝ |
          r_win < |tr ⟨j.val * B + m.val, by nlinarith [j.isLt, m.isLt]⟩ p -
            tr ⟨j.val * B, by nlinarith [j.isLt]⟩ p|} := by
      ext tr; simp only [BadTr, Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [heq]
    refine MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun m ↦
      MeasurableSet.iUnion fun p ↦ measurableSet_lt measurable_const ?_
    have hm1 : Measurable (fun tr : Fin (J * B + 1) → Fin N → ℝ ↦
        tr ⟨j.val * B + m.val, by nlinarith [j.isLt, m.isLt]⟩ p) :=
      (measurable_pi_apply p).comp (measurable_pi_apply _)
    have hm2 : Measurable (fun tr : Fin (J * B + 1) → Fin N → ℝ ↦
        tr ⟨j.val * B, by nlinarith [j.isLt]⟩ p) :=
      (measurable_pi_apply p).comp (measurable_pi_apply _)
    exact continuous_abs.measurable.comp (hm1.sub hm2)
  have hmap := map_dysonChain_eq_map_eigAsc_matrixOUChain δ_micro hA₀ (J * B)
  rw [hA₀_eig] at hmap
  have hm_d : Measurable (fun g : Fin (J * B) → Fin N × Fin N → ℝ ↦
      fun k : Fin (J * B + 1) ↦ dysonChain δ_micro (extendNoise g) x₀ k.val) :=
    measurable_pi_iff.mpr fun k ↦ measurable_dysonChain (J * B) δ_micro x₀ k.val
  have hm_m : Measurable (fun g : Fin (J * B) → Fin N × Fin N → ℝ ↦
      fun k : Fin (J * B + 1) ↦
        eigAsc (matrixOUChain δ_micro (extendNoise g) A₀ k.val)
          (isHermitian_matrixOUChain δ_micro _ hA₀ k.val)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_eigAsc_of_measurable
      (measurable_matrixOUChain (J * B) δ_micro A₀ k.val)
      (fun g ↦ isHermitian_matrixOUChain δ_micro _ hA₀ k.val)
  have heq_set : {g : Fin (J * B) → Fin N × Fin N → ℝ | ∃ j < J, ∃ m ≤ B, ∃ p : Fin N,
        r_win < |dysonChain δ_micro (extendNoise g) x₀ (j * B + m) p -
          dysonChain δ_micro (extendNoise g) x₀ (j * B) p|} =
      (fun g (k : Fin (J * B + 1)) ↦ dysonChain δ_micro (extendNoise g) x₀ k.val) ⁻¹' BadTr := by
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_preimage, BadTr]
    constructor
    · rintro ⟨j, hj, m, hm, p, hgt⟩
      exact ⟨⟨j, hj⟩, ⟨m, Nat.lt_succ_of_le hm⟩, p, hgt⟩
    · rintro ⟨j, m, p, hgt⟩
      exact ⟨j.val, j.isLt, m.val, Nat.lt_succ_iff.mp m.isLt, p, hgt⟩
  rw [heq_set, Measure.real, ← Measure.map_apply hm_d hBadTr_meas, hmap,
    Measure.map_apply hm_m hBadTr_meas]
  -- Cover the matrix-OU event by global noise bound + `J` block-noise bounds.
  let E_glob : Set (Fin (J * B) → Fin N × Fin N → ℝ) :=
    {g | ∃ k ≤ J * B,
      R_traj < ‖((Real.sqrt δ_micro : ℝ) : ℂ) •
        ∑ r ∈ Finset.range k,
          ((Real.sqrt (1 - δ_micro) ^ (k - 1 - r) : ℝ) : ℂ) •
            gaussianEnsemble 2 N (extendNoise g (0 + r))‖}
  let E_blk : Fin J → Set (Fin (J * B) → Fin N × Fin N → ℝ) := fun j ↦
    {g | ∃ m ≤ B,
      r_win / 2 < ‖((Real.sqrt δ_micro : ℝ) : ℂ) •
        ∑ r ∈ Finset.range m,
          ((Real.sqrt (1 - δ_micro) ^ (m - 1 - r) : ℝ) : ℂ) •
            gaussianEnsemble 2 N (extendNoise g (j.val * B + r))‖}
  have hA₀_norm : ‖A₀‖ ≤ Real.sqrt (N : ℝ) * M_bd := by
    have hfrob : beyFrobSq A₀ ≤ (N : ℝ) * M_bd ^ 2 := by
      have hfd : beyFrobSq A₀ = ∑ p : Fin N, x₀ p ^ 2 := by
        dsimp only [A₀]; rw [frobNormSq_def]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_eq_single p]
        · simp [diagReal_apply]
        · intro q _ hqp; simp [diagReal_apply, hqp.symm]
        · intro hp; exact absurd (Finset.mem_univ p) hp
      rw [hfd]
      calc ∑ p : Fin N, x₀ p ^ 2
          ≤ ∑ _p : Fin N, M_bd ^ 2 := Finset.sum_le_sum fun p _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx₀_bd p) 2
        _ = (N : ℝ) * M_bd ^ 2 := by simp
    calc ‖A₀‖ ≤ Real.sqrt (beyFrobSq A₀) := norm_le_sqrt_frobNormSq A₀
      _ ≤ Real.sqrt ((N : ℝ) * M_bd ^ 2) := Real.sqrt_le_sqrt hfrob
      _ = Real.sqrt (N : ℝ) * M_bd := by
          rw [Real.sqrt_mul hN_pos.le, Real.sqrt_sq hM]
  have hsub : (fun g (k : Fin (J * B + 1)) ↦
        eigAsc (matrixOUChain δ_micro (extendNoise g) A₀ k.val)
          (isHermitian_matrixOUChain δ_micro _ hA₀ k.val)) ⁻¹' BadTr ⊆
      E_glob ∪ ⋃ j : Fin J, E_blk j := by
    intro g hg
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, E_glob, E_blk,
      Set.mem_ofPred_eq, not_and, not_lt] at hnot
    rcases hnot with ⟨hglob, hblk⟩
    rcases hg with ⟨j, m, p, hgt⟩
    have hjb_le : j.val * B ≤ J * B := Nat.mul_le_mul_right B j.isLt.le
    have hnorm_jb : ‖matrixOUChain δ_micro (extendNoise g) A₀ (j.val * B)‖ ≤
        Real.sqrt (N : ℝ) * M_bd + R_traj := by
      have hexp := matrixOUChain_add_eq δ_micro (extendNoise g) A₀ 0 (j.val * B)
      rw [Nat.zero_add, matrixOUChain_zero] at hexp
      rw [hexp]
      refine (norm_add_le _ _).trans (add_le_add ?_ (hglob (j.val * B) hjb_le))
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]
      have hpow1 : Real.sqrt (1 - δ_micro) ^ (j.val * B) ≤ 1 :=
        pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by linarith))
      exact (mul_le_mul hpow1 hA₀_norm (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hdiff_mat : matrixOUChain δ_micro (extendNoise g) A₀ (j.val * B + m.val) -
          matrixOUChain δ_micro (extendNoise g) A₀ (j.val * B) =
        (((Real.sqrt (1 - δ_micro) ^ m.val - 1 : ℝ) : ℂ) •
          matrixOUChain δ_micro (extendNoise g) A₀ (j.val * B)) +
        ((Real.sqrt δ_micro : ℝ) : ℂ) •
          ∑ r ∈ Finset.range m.val,
            ((Real.sqrt (1 - δ_micro) ^ (m.val - 1 - r) : ℝ) : ℂ) •
              gaussianEnsemble 2 N (extendNoise g (j.val * B + r)) := by
      rw [matrixOUChain_add_eq δ_micro (extendNoise g) A₀ (j.val * B) m.val]
      ext u v; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    have h1m_le : |Real.sqrt (1 - δ_micro) ^ m.val - 1| ≤ h := by
      have hsq_nn : 0 ≤ Real.sqrt (1 - δ_micro) := Real.sqrt_nonneg _
      have hsq_le1 : Real.sqrt (1 - δ_micro) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have hpow_le1 : Real.sqrt (1 - δ_micro) ^ m.val ≤ 1 := pow_le_one₀ hsq_nn hsq_le1
      rw [abs_of_nonpos (by linarith), neg_sub]
      have h1 : (1 - δ_micro) ^ m.val ≤ Real.sqrt (1 - δ_micro) ^ m.val := by
        refine pow_le_pow_left₀ (by linarith) ?_ m.val
        have h1d : 0 ≤ 1 - δ_micro := by linarith
        nlinarith [Real.sq_sqrt h1d, hsq_le1]
      have hbern : 1 - (m.val : ℝ) * δ_micro ≤ (1 - δ_micro) ^ m.val := by
        clear h1 hpow_le1 hdiff_mat hnorm_jb hgt
        induction m.val with
        | zero => simp
        | succ k ih =>
          rw [pow_succ]; push_cast
          have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - δ_micro)
          nlinarith [sq_nonneg δ_micro]
      have hm_le : (m.val : ℝ) * δ_micro ≤ (B : ℝ) * δ_micro :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp m.isLt) hδ_pos.le
      linarith only [h1, hbern, hm_le, hB_δ]
    have hweyl := abs_eigAsc_sub_le_norm
      (isHermitian_matrixOUChain δ_micro (extendNoise g) hA₀ (j.val * B + m.val))
      (isHermitian_matrixOUChain δ_micro (extendNoise g) hA₀ (j.val * B)) p
    rw [hdiff_mat] at hweyl
    have hnorm_diff : ‖(((Real.sqrt (1 - δ_micro) ^ m.val - 1 : ℝ) : ℂ) •
          matrixOUChain δ_micro (extendNoise g) A₀ (j.val * B)) +
        ((Real.sqrt δ_micro : ℝ) : ℂ) •
          ∑ r ∈ Finset.range m.val,
            ((Real.sqrt (1 - δ_micro) ^ (m.val - 1 - r) : ℝ) : ℂ) •
              gaussianEnsemble 2 N (extendNoise g (j.val * B + r))‖ ≤ r_win := by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖((Real.sqrt (1 - δ_micro) ^ m.val - 1 : ℝ) : ℂ) •
            matrixOUChain δ_micro (extendNoise g) A₀ (j.val * B)‖ ≤ r_win / 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul h1m_le hnorm_jb (norm_nonneg _) hh_pos.le).trans hdrift
      have h2 := hblk j m.val (Nat.lt_succ_iff.mp m.isLt)
      linarith
    linarith only [hgt, hweyl, hnorm_diff]
  have hp_glob : (dysonChainMeasure N (J * B)).real E_glob ≤
      2 * (N : ℝ) ^ 2 * Real.exp (-(R_traj ^ 2) / (4 * (N : ℝ) * (-Real.log (1 - t₁)))) := by
    have h1 := prob_matrixOUChain_noise_window_gt_le (N := N) (K := J * B) (k₀ := 0) (L := J * B)
      hN (Nat.mul_pos hJ hB) (by omega) hδ_pos (hJB_δ.trans hlog_half) hRt
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (by positivity : 0 < 4 * (N : ℝ) * ((J * B : ℕ) : ℝ) * δ_micro)
      (by nlinarith only [hJB_δ, hN_pos])
  have hp_blk : ∀ j : Fin J, (dysonChainMeasure N (J * B)).real (E_blk j) ≤
      2 * (N : ℝ) ^ 2 * Real.exp (-((r_win / 2) ^ 2) / (4 * (N : ℝ) * h)) := fun j ↦ by
    have h1 := prob_matrixOUChain_noise_window_gt_le (N := N) (K := J * B) (k₀ := j.val * B)
      (L := B) hN hB (by nlinarith [j.isLt]) hδ_pos (hB_δ.trans hh_half) (half_pos hrw)
    refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (by positivity : 0 < 4 * (N : ℝ) * (B : ℝ) * δ_micro)
      (by nlinarith only [hB_δ, hN_pos])
  change (dysonChainMeasure N (J * B)).real _ ≤ _
  calc (dysonChainMeasure N (J * B)).real _
      ≤ (dysonChainMeasure N (J * B)).real (E_glob ∪ ⋃ j : Fin J, E_blk j) :=
        measureReal_mono hsub
    _ ≤ (dysonChainMeasure N (J * B)).real E_glob +
          (dysonChainMeasure N (J * B)).real (⋃ j : Fin J, E_blk j) :=
        measureReal_union_le _ _
    _ ≤ (dysonChainMeasure N (J * B)).real E_glob +
          ∑ j : Fin J, (dysonChainMeasure N (J * B)).real (E_blk j) :=
        add_le_add le_rfl (measureReal_iUnion_fintype_le _)
    _ ≤ 2 * (N : ℝ) ^ 2 * Real.exp (-(R_traj ^ 2) / (4 * (N : ℝ) * (-Real.log (1 - t₁)))) +
          ∑ _j : Fin J, (2 * (N : ℝ) ^ 2 *
            Real.exp (-((r_win / 2) ^ 2) / (4 * (N : ℝ) * h))) :=
        add_le_add hp_glob (Finset.sum_le_sum fun j _ ↦ hp_blk j)
    _ = 2 * (N : ℝ) ^ 2 * Real.exp (-(R_traj ^ 2) / (4 * (N : ℝ) * (-Real.log (1 - t₁)))) +
          (J : ℝ) * (2 * (N : ℝ) ^ 2 * Real.exp (-((r_win / 2) ^ 2) / (4 * (N : ℝ) * h))) := by
        simp

end BlockWindowDisplacement

end ProbabilityTheory

end

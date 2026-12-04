/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Deterministic Parabolic Oscillation Decay for Discrete Dyson Semigroups

This module proves pure deterministic building blocks for forward parabolic regularity of
piecewise-constant Markov semigroups `u (j + 1) = exp(h • L_j) *ᵥ u j` on `Fin N` with symmetric
nonnegative jump rates `B j : Fin N → Fin N → ℝ`:

1. **Generator and semigroup**: `dysonGenerator`, `dysonStepMat`, `dysonProp`, symmetry,
   entrywise nonnegativity, row/column sums equal to `1`, Chapman--Kolmogorov, time-reversal
   duality `(dysonProp B h j₁ j₂)ᵀ = dysonProp B_rev h 0 (j₂ - j₁)`, `HasDerivAt` for the
   semigroup evolution, and the generalized Dirichlet form identity.
2. **Discrete geometry, 1D Nash inequality, and algebraic energy identities**: `idxDist`,
   `idxBall`, the 1D discrete Nash lower bound `nash_dirichlet_lower` and its additive Sobolev
   form `nash_l2_le_add`, the exact truncation-cutoff Dirichlet inequality `trunc_cutoff_pair_le`,
   the weighted `L^2` Dirichlet identity `weighted_l2_pair_eq`, the exact 3-term drift-cutoff
   identity `drift_cutoff_pair_eq`, and the maximum principle for `dysonProp`.
3. **Forward geometric-scale oscillation decay (`parabolic_oscillation_decay`)**: given an explicit
   adapted recursion `(oscBounds, oscHalfSet)`, forward positivity propagation on `oscHalfSet` and
   outer-shell tail bounds across `M` geometric scales `R k = Γ ^ (M - k) * R_min'` yield
   `osc_{B(i, R_min')} (u J) ≤ 2 * U_max * (1 - δ₀ / 4) ^ M`.
-/

public section

open scoped BigOperators Matrix
open Finset Filter Set

namespace ProbabilityTheory

/-! ### Section 1: Markov generator, matrix exponential semigroup, and propagator -/

/-- The Markov generator on `Fin N` associated with symmetric jump rates `B : Fin N → Fin N → ℝ`.
Off-diagonal entries are `B x y` and diagonal entries are `- ∑_{z ≠ x} B x z`. -/
def dysonGenerator {N : ℕ} (B : Fin N → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun x y ↦ if x = y then -(∑ z : Fin N, if z = x then 0 else B x z) else B x y

@[simp]
lemma dysonGenerator_apply_ne {N : ℕ} (B : Fin N → Fin N → ℝ) {x y : Fin N} (hxy : x ≠ y) :
    dysonGenerator B x y = B x y := by
  simp [dysonGenerator, hxy]

@[simp]
lemma dysonGenerator_apply_self {N : ℕ} (B : Fin N → Fin N → ℝ) (x : Fin N) :
    dysonGenerator B x x = -(∑ z : Fin N, if z = x then 0 else B x z) := by
  simp [dysonGenerator]

/-- Matrix-vector action of `dysonGenerator B`: `(L *ᵥ f) x = ∑ y, B x y * (f y - f x)`. -/
lemma dysonGenerator_mulVec {N : ℕ} (B : Fin N → Fin N → ℝ) (f : Fin N → ℝ) (x : Fin N) :
    (dysonGenerator B *ᵥ f) x = ∑ y : Fin N, B x y * (f y - f x) := by
  rw [Matrix.mulVec, dotProduct]
  have h1 : ∑ y : Fin N, dysonGenerator B x y * f y =
      (-(∑ z : Fin N, if z = x then 0 else B x z)) * f x +
      ∑ y : Fin N, if y = x then 0 else B x y * f y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    congr 1
    · simp [dysonGenerator]
    · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
      simp only [ite_true, add_zero]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hne : y ≠ x := Finset.ne_of_mem_erase hy
      simp [dysonGenerator, hne, hne.symm]
  rw [h1]
  have h2 : ∑ y : Fin N, B x y * (f y - f x) =
      ∑ y : Fin N, if y = x then 0 else B x y * (f y - f x) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy]
  rw [h2]
  have h3 : (-(∑ z : Fin N, if z = x then 0 else B x z)) * f x =
      ∑ y : Fin N, if y = x then 0 else -(B x y * f x) := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y = x <;> simp [hy]
  rw [h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : y = x <;> simp [hy]; ring

/-- Row sums of `dysonGenerator B` vanish identically. -/
lemma dysonGenerator_row_sum {N : ℕ} (B : Fin N → Fin N → ℝ) (x : Fin N) :
    ∑ y : Fin N, dysonGenerator B x y = 0 := by
  have h := dysonGenerator_mulVec B (fun _ ↦ 1) x
  simpa [Matrix.mulVec, dotProduct] using h

/-- Symmetry of `dysonGenerator B` when `B` is symmetric. -/
lemma dysonGenerator_isSymm {N : ℕ} {B : Fin N → Fin N → ℝ}
    (hB : ∀ x y, B x y = B y x) : (dysonGenerator B).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, dysonGenerator, Matrix.of_apply]
  by_cases hxy : x = y
  · subst hxy; rfl
  · simp [hxy, Ne.symm hxy, hB y x]

/-- Generalized Dirichlet form identity for symmetric rates `B`:
`- ∑ x, g x * (L *ᵥ f) x = (1 / 2) * ∑ x, ∑ y, B x y * (g x - g y) * (f x - f y)`. -/
lemma neg_sum_mul_dysonGenerator_mulVec {N : ℕ} {B : Fin N → Fin N → ℝ}
    (hB : ∀ x y, B x y = B y x) (g f : Fin N → ℝ) :
    -(∑ x : Fin N, g x * (dysonGenerator B *ᵥ f) x) =
      (1 / 2 : ℝ) * ∑ x : Fin N, ∑ y : Fin N, B x y * (g x - g y) * (f x - f y) := by
  have hS : ∑ x : Fin N, ∑ y : Fin N, B x y * (g x - g y) * (f x - f y) =
      (∑ x : Fin N, ∑ y : Fin N, B x y * g x * (f x - f y)) -
      (∑ x : Fin N, ∑ y : Fin N, B x y * g y * (f x - f y)) := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hswap : ∑ x : Fin N, ∑ y : Fin N, B x y * g y * (f x - f y) =
      -(∑ x : Fin N, ∑ y : Fin N, B x y * g x * (f x - f y)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hB y x]; ring
  have hlhs : -(∑ x : Fin N, g x * (dysonGenerator B *ᵥ f) x) =
      ∑ x : Fin N, ∑ y : Fin N, B x y * g x * (f x - f y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [dysonGenerator_mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, hS, hswap]; ring

/-- Quadratic Dirichlet form identity:
`- ∑ x, f x * (L *ᵥ f) x = (1 / 2) * ∑ x, ∑ y, B x y * (f x - f y) ^ 2`. -/
lemma neg_sum_self_mul_dysonGenerator_mulVec {N : ℕ} {B : Fin N → Fin N → ℝ}
    (hB : ∀ x y, B x y = B y x) (f : Fin N → ℝ) :
    -(∑ x : Fin N, f x * (dysonGenerator B *ᵥ f) x) =
      (1 / 2 : ℝ) * ∑ x : Fin N, ∑ y : Fin N, B x y * (f x - f y) ^ 2 := by
  have h := neg_sum_mul_dysonGenerator_mulVec hB f f
  simpa only [mul_assoc, sq] using h

/-- Entrywise `L^1` matrix norm `∑ a, ∑ b, |A a b|`, submultiplicative and completely free of
norm-instance diamonds. -/
private def matEntryL1 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ a : Fin N, ∑ b : Fin N, |A a b|

private lemma matEntryL1_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    0 ≤ matEntryL1 A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_apply_le_matEntryL1 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N) :
    |A x y| ≤ matEntryL1 A := by
  have h1 : |A x y| ≤ ∑ b : Fin N, |A x b| :=
    Finset.single_le_sum (fun b _ ↦ abs_nonneg (A x b)) (Finset.mem_univ y)
  have h2 : ∑ b : Fin N, |A x b| ≤ ∑ a : Fin N, ∑ b : Fin N, |A a b| :=
    Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (A a b))
      (Finset.mem_univ x)
  exact h1.trans h2

private lemma matEntryL1_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    matEntryL1 (A * B) ≤ matEntryL1 A * matEntryL1 B := by
  unfold matEntryL1
  calc ∑ a : Fin N, ∑ b : Fin N, |(A * B) a b|
      ≤ ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, |A a c| * |B c b| := by
        refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
        rw [Matrix.mul_apply]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun c _ ↦ abs_mul _ _)
    _ = ∑ c : Fin N, (∑ a : Fin N, |A a c|) * (∑ b : Fin N, |B c b|) := by
        calc ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, |A a c| * |B c b|
            = ∑ a : Fin N, ∑ c : Fin N, ∑ b : Fin N, |A a c| * |B c b| :=
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
          _ = ∑ c : Fin N, ∑ a : Fin N, ∑ b : Fin N, |A a c| * |B c b| := Finset.sum_comm
          _ = ∑ c : Fin N, (∑ a : Fin N, |A a c|) * (∑ b : Fin N, |B c b|) := by
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ c : Fin N, (∑ a : Fin N, |A a c|) * (∑ d : Fin N, ∑ b : Fin N, |B d b|) := by
        refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_
          (Finset.sum_nonneg fun a _ ↦ abs_nonneg _)
        exact Finset.single_le_sum (f := fun d : Fin N ↦ ∑ b : Fin N, |B d b|)
          (fun d _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _) (Finset.mem_univ c)
    _ = (∑ a : Fin N, ∑ c : Fin N, |A a c|) * (∑ d : Fin N, ∑ b : Fin N, |B d b|) := by
        rw [← Finset.sum_mul, Finset.sum_comm]

private lemma matEntryL1_pow_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ∀ n : ℕ, 1 ≤ n → matEntryL1 (A ^ n) ≤ matEntryL1 A ^ n
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    rw [pow_succ, pow_succ]
    exact (matEntryL1_mul_le (A ^ (n + 1)) A).trans
      (mul_le_mul_of_nonneg_right (matEntryL1_pow_le A (n + 1) (by omega)) (matEntryL1_nonneg A))

private lemma abs_pow_apply_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (n : ℕ) (x y : Fin N) :
    |(A ^ n) x y| ≤ matEntryL1 A ^ n := by
  cases n with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k =>
    exact (abs_apply_le_matEntryL1 (A ^ (k + 1)) x y).trans
      (matEntryL1_pow_le A (k + 1) (Nat.succ_pos k))

private lemma summable_exp_entry {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N) :
    Summable fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) * (A ^ n) x y := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (matEntryL1 A) ^ n / (n.factorial : ℝ))
    (Real.summable_pow_div_factorial (matEntryL1 A)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ)⁻¹),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (abs_pow_apply_le A n x y) (by positivity)

private lemma exp_apply_eq_tsum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N) :
    (NormedSpace.exp A) x y = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) * (A ^ n) x y := by
  let S : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun a b ↦ ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) * (A ^ n) a b
  have hhas : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ : ℝ) • (A ^ n)) S := by
    rw [HasSum]
    change Tendsto (fun s : Finset ℕ ↦ fun a b : Fin N ↦
        (∑ n ∈ s, ((n.factorial : ℝ)⁻¹ : ℝ) • (A ^ n)) a b) _ (nhds fun a b ↦ S a b)
    rw [tendsto_pi_nhds]
    intro a
    rw [tendsto_pi_nhds]
    intro b
    have hb := (summable_exp_entry A a b).hasSum
    simpa [HasSum, Matrix.sum_apply, S, Matrix.smul_apply, smul_eq_mul] using hb
  have hexp : NormedSpace.exp A = S := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact hhas.tsum_eq
  rw [hexp]
  rfl

/-- Single-step continuous-time Markov semigroup `exp (h • dysonGenerator B)` on `Fin N`. -/
noncomputable def dysonStepMat {N : ℕ} (h : ℝ) (B : Fin N → Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  NormedSpace.exp (h • dysonGenerator B)

@[simp]
lemma dysonStepMat_zero {N : ℕ} (B : Fin N → Fin N → ℝ) :
    dysonStepMat 0 B = 1 := by
  simp [dysonStepMat, NormedSpace.exp_zero]

/-- Semigroup property `dysonStepMat (t + s) B = dysonStepMat t B * dysonStepMat s B`. -/
lemma dysonStepMat_add {N : ℕ} (t s : ℝ) (B : Fin N → Fin N → ℝ) :
    dysonStepMat (t + s) B = dysonStepMat t B * dysonStepMat s B := by
  unfold dysonStepMat
  rw [add_smul]
  exact Matrix.exp_add_of_commute (t • dysonGenerator B) (s • dysonGenerator B)
    (((Commute.refl (dysonGenerator B)).smul_left t).smul_right s)

/-- Symmetry of `dysonStepMat h B` when `B` is symmetric. -/
lemma dysonStepMat_isSymm {N : ℕ} (h : ℝ) {B : Fin N → Fin N → ℝ}
    (hB : ∀ x y, B x y = B y x) : (dysonStepMat h B).IsSymm := by
  unfold dysonStepMat
  refine Matrix.IsSymm.exp ?_
  change (h • dysonGenerator B)ᵀ = h • dysonGenerator B
  rw [Matrix.transpose_smul, (dysonGenerator_isSymm hB).eq]

/-- Entrywise nonnegativity of `dysonStepMat h B` for `0 ≤ h` and nonnegative rates `B`. -/
lemma dysonStepMat_nonneg {N : ℕ} {h : ℝ} (hh : 0 ≤ h) {B : Fin N → Fin N → ℝ}
    (hB_nn : ∀ x y, 0 ≤ B x y) (x y : Fin N) :
    0 ≤ dysonStepMat h B x y := by
  let M : ℝ := ∑ a : Fin N, ∑ b : Fin N, B a b
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hB_nn _ _
  let P : Matrix (Fin N) (Fin N) ℝ := dysonGenerator B + M • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hP_nn : ∀ a b : Fin N, 0 ≤ P a b := fun a b ↦ by
    simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      simp only [dysonGenerator_apply_self, ite_true, mul_one]
      have hsub : ∑ z : Fin N, (if z = a then 0 else B a z) ≤ ∑ z : Fin N, B a z :=
        Finset.sum_le_sum fun z _ ↦ by
          split_ifs
          · exact hB_nn a z
          · exact le_rfl
      have hrow : ∑ z : Fin N, B a z ≤ M :=
        Finset.single_le_sum (fun c _ ↦ Finset.sum_nonneg fun d _ ↦ hB_nn c d)
          (Finset.mem_univ a)
      linarith
    · simp only [dysonGenerator_apply_ne B hab, hab, ite_false, mul_zero, add_zero]
      exact hB_nn a b
  have hPow_nn : ∀ n : ℕ, ∀ a b : Fin N, 0 ≤ ((h • P) ^ n) a b := by
    intro n
    induction n with
    | zero =>
      intro a b
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_nonneg fun c _ ↦ mul_nonneg (ih a c) ?_
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg hh (hP_nn c b)
  have hsplit : h • dysonGenerator B = h • P + (-(h * M)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    simp only [P, smul_add, smul_smul, neg_smul, add_neg_cancel_right]
  have hcomm : Commute (h • P) ((-(h * M)) • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
    ((Commute.one_right (h • P)).smul_right (-(h * M)))
  have hexp_diag : NormedSpace.exp ((-(h * M)) • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      Matrix.diagonal (fun _ : Fin N ↦ Real.exp (-(h * M))) := by
    have h1 : (-(h * M)) • (1 : Matrix (Fin N) (Fin N) ℝ) =
        Matrix.diagonal (fun _ : Fin N ↦ -(h * M)) := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    rw [h1, Matrix.exp_diagonal]
    congr 1; ext a
    have hmap := NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin N ↦ ℝ) a)
      (continuous_apply a) (fun _ : Fin N ↦ -(h * M))
    rw [Real.exp_eq_exp_ℝ]
    exact hmap
  have heq : dysonStepMat h B =
      NormedSpace.exp (h • P) * Matrix.diagonal (fun _ : Fin N ↦ Real.exp (-(h * M))) := by
    rw [dysonStepMat, hsplit, Matrix.exp_add_of_commute _ _ hcomm, hexp_diag]
  rw [heq, Matrix.mul_diagonal]
  refine mul_nonneg ?_ (Real.exp_pos _).le
  rw [exp_apply_eq_tsum]
  exact tsum_nonneg fun n ↦ mul_nonneg (by positivity) (hPow_nn n x y)

/-- Row sums of `dysonStepMat h B` equal `1`. -/
lemma dysonStepMat_row_sum {N : ℕ} (h : ℝ) (B : Fin N → Fin N → ℝ) (x : Fin N) :
    ∑ y : Fin N, dysonStepMat h B x y = 1 := by
  have hpow : ∀ n : ℕ, 1 ≤ n → ∑ y : Fin N, ((h • dysonGenerator B) ^ n) x y = 0 := by
    intro n hn
    induction n with
    | zero => omega
    | succ k _ =>
      cases k with
      | zero =>
        rw [Nat.zero_add, pow_one]
        simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          dysonGenerator_row_sum, mul_zero]
      | succ m =>
        rw [pow_succ]
        calc ∑ y : Fin N, (((h • dysonGenerator B) ^ (m + 1)) * (h • dysonGenerator B)) x y
            = ∑ y : Fin N, ∑ z : Fin N,
                ((h • dysonGenerator B) ^ (m + 1)) x z * (h * dysonGenerator B z y) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              simp [Matrix.mul_apply]
          _ = ∑ z : Fin N, ((h • dysonGenerator B) ^ (m + 1)) x z *
                (h * ∑ y : Fin N, dysonGenerator B z y) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
          _ = 0 := by simp [dysonGenerator_row_sum]
  calc ∑ y : Fin N, dysonStepMat h B x y
      = ∑ y : Fin N, ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) * ((h • dysonGenerator B) ^ n) x y :=
        Finset.sum_congr rfl fun y _ ↦ exp_apply_eq_tsum (h • dysonGenerator B) x y
    _ = ∑' n : ℕ, ∑ y : Fin N, ((n.factorial : ℝ)⁻¹) * ((h • dysonGenerator B) ^ n) x y :=
        (Summable.tsum_finsetSum fun y _ ↦ summable_exp_entry (h • dysonGenerator B) x y).symm
    _ = ∑' n : ℕ, if n = 0 then (1 : ℝ) else 0 := by
        refine tsum_congr fun n ↦ ?_
        cases n with
        | zero =>
          simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero,
            Matrix.one_apply, ite_true, Finset.sum_ite_eq, Finset.mem_univ]
        | succ k =>
          simp only [Nat.succ_ne_zero, ite_false, ← Finset.mul_sum,
            hpow (k + 1) (Nat.succ_pos k), mul_zero]
    _ = 1 := by simp

/-- Column sums of `dysonStepMat h B` equal `1` when `B` is symmetric. -/
lemma dysonStepMat_col_sum {N : ℕ} (h : ℝ) {B : Fin N → Fin N → ℝ}
    (hB : ∀ x y, B x y = B y x) (y : Fin N) :
    ∑ x : Fin N, dysonStepMat h B x y = 1 := by
  have hsym := (dysonStepMat_isSymm h hB).eq
  have heq : ∀ x : Fin N, dysonStepMat h B x y = dysonStepMat h B y x := fun x ↦ by
    have := congr_fun (congr_fun hsym x) y
    simpa [Matrix.transpose_apply] using this.symm
  simp_rw [heq]
  exact dysonStepMat_row_sum h B y

private lemma abs_exp_sub_one_sub_le {N : ℕ} (L : Matrix (Fin N) (Fin N) ℝ)
    {δ : ℝ} (hδ1 : |δ| ≤ 1) (x y : Fin N) :
    |NormedSpace.exp (δ • L) x y - (1 : Matrix (Fin N) (Fin N) ℝ) x y - δ * L x y| ≤
      |δ| ^ 2 * ((matEntryL1 L) ^ 2 * Real.exp (matEntryL1 L)) := by
  set C := matEntryL1 L
  have hC_nn : 0 ≤ C := matEntryL1_nonneg L
  have hts := exp_apply_eq_tsum (δ • L) x y
  have hs := summable_exp_entry (δ • L) x y
  have hshift := hs.sum_add_tsum_nat_add 2
  have hsum2 : ∑ n ∈ Finset.range 2, ((n.factorial : ℝ)⁻¹) * ((δ • L) ^ n) x y =
      (1 : Matrix (Fin N) (Fin N) ℝ) x y + δ * L x y := by
    simp [Finset.sum_range_succ, Matrix.smul_apply]
  have htail : NormedSpace.exp (δ • L) x y - (1 : Matrix (Fin N) (Fin N) ℝ) x y - δ * L x y =
      ∑' n : ℕ, (((n + 2).factorial : ℝ)⁻¹) * ((δ • L) ^ (n + 2)) x y := by
    linarith [hts, hshift, hsum2]
  rw [htail]
  have hmatL1 : matEntryL1 (δ • L) = |δ| * C := by
    dsimp only [C, matEntryL1]
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
  let a : ℕ → ℝ := fun n ↦ (((n + 2).factorial : ℝ)⁻¹) * ((δ • L) ^ (n + 2)) x y
  let b : ℕ → ℝ := fun n ↦ |δ| ^ 2 * C ^ 2 * (C ^ n / (n.factorial : ℝ))
  have hbd : ∀ n : ℕ, ‖a n‖ ≤ b n := fun n ↦ by
    dsimp only [a, b]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 2).factorial : ℝ)⁻¹)]
    have hp := abs_pow_apply_le (δ • L) (n + 2) x y
    rw [hmatL1, mul_pow] at hp
    have hδn : |δ| ^ (n + 2) ≤ |δ| ^ 2 := by
      rw [pow_add]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hδ1)
    have hfac : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : n ≤ n + 2)
    have hinv : (((n + 2).factorial : ℝ)⁻¹) ≤ (n.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hfac
    calc (((n + 2).factorial : ℝ)⁻¹) * |((δ • L) ^ (n + 2)) x y|
        ≤ (((n + 2).factorial : ℝ)⁻¹) * (|δ| ^ (n + 2) * C ^ (n + 2)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ (n.factorial : ℝ)⁻¹ * (|δ| ^ 2 * C ^ (n + 2)) :=
          mul_le_mul hinv (mul_le_mul_of_nonneg_right hδn (pow_nonneg hC_nn _))
            (by positivity) (by positivity)
      _ = |δ| ^ 2 * C ^ 2 * (C ^ n / (n.factorial : ℝ)) := by rw [pow_add]; ring
  have hsum_b : Summable b := (Real.summable_pow_div_factorial C).mul_left _
  have hsum_norm : Summable (fun n ↦ ‖a n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hsum_b
  have h1 : |∑' n, a n| ≤ ∑' n, ‖a n‖ := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
  have h2 : ∑' n, ‖a n‖ ≤ ∑' n, b n := Summable.tsum_le_tsum hbd hsum_norm hsum_b
  have h3 : ∑' n, b n = |δ| ^ 2 * (C ^ 2 * Real.exp C) := by
    dsimp only [b]
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    ring
  exact h1.trans (h2.trans_eq h3)

/-- Derivative of the semigroup evolution `t ↦ (dysonStepMat t B *ᵥ f) x`. -/
lemma hasDerivAt_dysonStepMat_mulVec {N : ℕ} (B : Fin N → Fin N → ℝ) (f : Fin N → ℝ)
    (t : ℝ) (x : Fin N) :
    HasDerivAt (fun u : ℝ ↦ (dysonStepMat u B *ᵥ f) x)
      ((dysonGenerator B *ᵥ (dysonStepMat t B *ᵥ f)) x) t := by
  let L := dysonGenerator B
  let g := dysonStepMat t B *ᵥ f
  let C := matEntryL1 L
  let G := ∑ y : Fin N, |g y|
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hrem_bound : ∀ δ : ℝ, δ ≠ 0 → |δ| ≤ 1 →
      ‖δ⁻¹ • ((dysonStepMat (t + δ) B *ᵥ f) x - (dysonStepMat t B *ᵥ f) x) -
        (L *ᵥ g) x‖ ≤ |δ| * (C ^ 2 * Real.exp C * G) := by
    intro δ hδ hδ1
    have hadd : dysonStepMat (t + δ) B *ᵥ f = dysonStepMat δ B *ᵥ g := by
      rw [add_comm, dysonStepMat_add, Matrix.mulVec_mulVec]
    have hdiff : (dysonStepMat (t + δ) B *ᵥ f) x - (dysonStepMat t B *ᵥ f) x -
        δ * (L *ᵥ g) x =
        ∑ y : Fin N, (dysonStepMat δ B x y - (1 : Matrix (Fin N) (Fin N) ℝ) x y -
          δ * L x y) * g y := by
      rw [hadd]
      have h1 : (dysonStepMat t B *ᵥ f) x = ((1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ g) x := by
        simp [g]
      rw [h1]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    have hnorm_eq : ‖δ⁻¹ • ((dysonStepMat (t + δ) B *ᵥ f) x - (dysonStepMat t B *ᵥ f) x) -
        (L *ᵥ g) x‖ = |δ|⁻¹ * |(dysonStepMat (t + δ) B *ᵥ f) x - (dysonStepMat t B *ᵥ f) x -
          δ * (L *ᵥ g) x| := by
      rw [smul_eq_mul, Real.norm_eq_abs, ← abs_inv, ← abs_mul]
      congr 1; field_simp [hδ]
    rw [hnorm_eq, hdiff]
    calc |δ|⁻¹ * |∑ y : Fin N, (dysonStepMat δ B x y -
            (1 : Matrix (Fin N) (Fin N) ℝ) x y - δ * L x y) * g y|
        ≤ |δ|⁻¹ * ∑ y : Fin N, |(dysonStepMat δ B x y -
            (1 : Matrix (Fin N) (Fin N) ℝ) x y - δ * L x y) * g y| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ |δ|⁻¹ * ∑ y : Fin N, |δ| ^ 2 * (C ^ 2 * Real.exp C) * |g y| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by positivity)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_exp_sub_one_sub_le L hδ1 x y) (abs_nonneg _)
      _ = |δ| * (C ^ 2 * Real.exp C * G) := by
          rw [← Finset.mul_sum]
          have hδa : |δ| ≠ 0 := abs_ne_zero.mpr hδ
          dsimp only [G]
          field_simp [hδa]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let K := C ^ 2 * Real.exp C * G + 1
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min 1 (ε / (2 * K)), by positivity, fun δ hδ_dist hδ_ne ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hδ_ne
  rw [Real.dist_eq, sub_zero] at hδ_dist
  have hδ1 : |δ| ≤ 1 := (lt_of_lt_of_le hδ_dist (min_le_left _ _)).le
  have hδε : |δ| < ε / (2 * K) := lt_of_lt_of_le hδ_dist (min_le_right _ _)
  rw [dist_eq_norm]
  calc ‖δ⁻¹ • ((dysonStepMat (t + δ) B *ᵥ f) x - (dysonStepMat t B *ᵥ f) x) - (L *ᵥ g) x‖
      ≤ |δ| * (C ^ 2 * Real.exp C * G) := hrem_bound δ hδ_ne hδ1
    _ ≤ |δ| * K := mul_le_mul_of_nonneg_left (by dsimp only [K]; linarith) (abs_nonneg _)
    _ < (ε / (2 * K)) * K := mul_lt_mul_of_pos_right hδε hK_pos
    _ = ε / 2 := by field_simp [hK_pos.ne']
    _ < ε := half_lt_self hε

/-- Multi-step propagator `dysonProp B h j₁ j₂` multiplying `dysonStepMat h (B j)` for
`j₁ ≤ j < j₂` from right to left so that `u j₂ = dysonProp B h j₁ j₂ *ᵥ u j₁`. -/
noncomputable def dysonProp {N : ℕ} (B : ℕ → Fin N → Fin N → ℝ) (h : ℝ) :
    ℕ → ℕ → Matrix (Fin N) (Fin N) ℝ
  | _, 0 => 1
  | j₁, j₂ + 1 =>
    if j₁ ≤ j₂ then dysonStepMat h (B j₂) * dysonProp B h j₁ j₂ else 1

@[simp]
lemma dysonProp_self {N : ℕ} (B : ℕ → Fin N → Fin N → ℝ) (h : ℝ) (j : ℕ) :
    dysonProp B h j j = 1 := by
  cases j with
  | zero => rfl
  | succ k => simp [dysonProp]

lemma dysonProp_succ_right {N : ℕ} (B : ℕ → Fin N → Fin N → ℝ) (h : ℝ) {j₁ j₂ : ℕ}
    (hle : j₁ ≤ j₂) :
    dysonProp B h j₁ (j₂ + 1) = dysonStepMat h (B j₂) * dysonProp B h j₁ j₂ := by
  simp [dysonProp, hle]

/-- Chapman--Kolmogorov semigroup identity for `dysonProp`. -/
lemma dysonProp_comp {N : ℕ} (B : ℕ → Fin N → Fin N → ℝ) (h : ℝ) {j₁ j₂ j₃ : ℕ}
    (h12 : j₁ ≤ j₂) (h23 : j₂ ≤ j₃) :
    dysonProp B h j₂ j₃ * dysonProp B h j₁ j₂ = dysonProp B h j₁ j₃ := by
  induction j₃ with
  | zero =>
    have h2 : j₂ = 0 := Nat.le_zero.mp h23
    have h1 : j₁ = 0 := Nat.le_zero.mp (h12.trans h23)
    subst h1; subst h2; simp
  | succ k ih =>
    by_cases h2k : j₂ ≤ k
    · rw [dysonProp_succ_right B h h2k, dysonProp_succ_right B h (h12.trans h2k),
        Matrix.mul_assoc, ih h2k]
    · have hEq : j₂ = k + 1 := by omega
      subst hEq; simp

/-- Entrywise nonnegativity of `dysonProp`. -/
lemma dysonProp_nonneg {N : ℕ} {B : ℕ → Fin N → Fin N → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hB_nn : ∀ j x y, 0 ≤ B j x y) (j₁ j₂ : ℕ) (x y : Fin N) :
    0 ≤ dysonProp B h j₁ j₂ x y := by
  induction j₂ generalizing x y with
  | zero =>
    simp only [dysonProp, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    by_cases hle : j₁ ≤ k
    · rw [dysonProp_succ_right B h hle, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (dysonStepMat_nonneg hh (hB_nn k) x z) (ih z y)
    · simp only [dysonProp, hle, ite_false, Matrix.one_apply]
      split_ifs <;> norm_num

/-- Row sums of `dysonProp` equal `1`. -/
lemma dysonProp_row_sum {N : ℕ} (B : ℕ → Fin N → Fin N → ℝ) (h : ℝ) (j₁ j₂ : ℕ) (x : Fin N) :
    ∑ y : Fin N, dysonProp B h j₁ j₂ x y = 1 := by
  induction j₂ generalizing x with
  | zero => simp [dysonProp, Matrix.one_apply]
  | succ k ih =>
    by_cases hle : j₁ ≤ k
    · rw [dysonProp_succ_right B h hle]
      calc ∑ y : Fin N, (dysonStepMat h (B k) * dysonProp B h j₁ k) x y
          = ∑ z : Fin N, dysonStepMat h (B k) x z * ∑ y : Fin N, dysonProp B h j₁ k z y := by
            simp only [Matrix.mul_apply]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ z : Fin N, dysonStepMat h (B k) x z := by simp [ih]
        _ = 1 := dysonStepMat_row_sum h (B k) x
    · simp [dysonProp, hle, Matrix.one_apply]

/-- Column sums of `dysonProp` equal `1` when every `B j` is symmetric. -/
lemma dysonProp_col_sum {N : ℕ} {B : ℕ → Fin N → Fin N → ℝ}
    (hB : ∀ j x y, B j x y = B j y x) (h : ℝ) (j₁ j₂ : ℕ) (y : Fin N) :
    ∑ x : Fin N, dysonProp B h j₁ j₂ x y = 1 := by
  induction j₂ generalizing y with
  | zero => simp [dysonProp, Matrix.one_apply]
  | succ k ih =>
    by_cases hle : j₁ ≤ k
    · rw [dysonProp_succ_right B h hle]
      calc ∑ x : Fin N, (dysonStepMat h (B k) * dysonProp B h j₁ k) x y
          = ∑ z : Fin N, (∑ x : Fin N, dysonStepMat h (B k) x z) * dysonProp B h j₁ k z y := by
            simp only [Matrix.mul_apply]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun z _ ↦ (Finset.sum_mul _ _ _).symm
        _ = ∑ z : Fin N, dysonProp B h j₁ k z y := by simp [dysonStepMat_col_sum h (hB k)]
        _ = 1 := ih y
    · simp [dysonProp, hle, Matrix.one_apply]

/-- Time-reversal duality: when every `B j` is symmetric, the transpose of `dysonProp B h j₁ j₂`
is the forward propagator with reversed rates `r ↦ B (j₂ - 1 - r)`. -/
lemma dysonProp_transpose {N : ℕ} {B : ℕ → Fin N → Fin N → ℝ}
    (hB : ∀ j x y, B j x y = B j y x) (h : ℝ) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    (dysonProp B h j₁ j₂)ᵀ =
      dysonProp (fun r ↦ B (j₂ - 1 - r)) h 0 (j₂ - j₁) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  rw [Nat.add_sub_cancel_left]
  induction d generalizing j₁ with
  | zero => simp
  | succ k ih =>
    have hsplit : dysonProp B h j₁ (j₁ + (k + 1)) =
        dysonProp B h (j₁ + 1) (j₁ + (k + 1)) * dysonStepMat h (B j₁) := by
      have h1 := dysonProp_comp B h (j₁ := j₁) (j₂ := j₁ + 1) (j₃ := j₁ + (k + 1))
        (Nat.le_succ j₁) (by omega)
      rw [← h1, dysonProp_succ_right B h le_rfl, dysonProp_self, Matrix.mul_one]
    rw [hsplit, Matrix.transpose_mul, (dysonStepMat_isSymm h (hB j₁)).eq]
    have hidx : j₁ + (k + 1) - 1 - k = j₁ := by omega
    rw [dysonProp_succ_right _ h (Nat.zero_le k), hidx]
    congr 1
    have ih' := ih (j₁ := j₁ + 1)
    have heq1 : j₁ + 1 + k = j₁ + (k + 1) := by omega
    rw [heq1] at ih'
    exact ih'

/-! ### Section 2: Discrete geometry, 1D Nash inequality, and algebraic energy identities -/

/-- Index-space distance `|x - y|` on `Fin N`. -/
def idxDist {N : ℕ} (x y : Fin N) : ℝ :=
  |(x.val : ℝ) - (y.val : ℝ)|

/-- Explicit formula for `idxDist`. -/
lemma idxDist_def {N : ℕ} (x y : Fin N) : idxDist x y = |(x.val : ℝ) - (y.val : ℝ)| := by rfl

@[simp]
lemma idxDist_self {N : ℕ} (x : Fin N) : idxDist x x = 0 := by
  simp [idxDist]

/-- Symmetry of `idxDist`. -/
lemma idxDist_comm {N : ℕ} (x y : Fin N) : idxDist x y = idxDist y x := by
  simp [idxDist, abs_sub_comm]

/-- Nonnegativity of `idxDist`. -/
lemma idxDist_nonneg {N : ℕ} (x y : Fin N) : 0 ≤ idxDist x y :=
  abs_nonneg _

/-- Triangle inequality for `idxDist`. -/
lemma idxDist_triangle {N : ℕ} (x y z : Fin N) :
    idxDist x z ≤ idxDist x y + idxDist y z := by
  simpa [idxDist] using abs_sub_le (x.val : ℝ) (y.val : ℝ) (z.val : ℝ)

/-- Closed index-space ball of radius `R` around `i : Fin N`. -/
noncomputable def idxBall {N : ℕ} (i : Fin N) (R : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun x ↦ idxDist x i ≤ R

@[simp]
lemma mem_idxBall {N : ℕ} {i x : Fin N} {R : ℝ} :
    x ∈ idxBall i R ↔ idxDist x i ≤ R := by
  simp [idxBall]

/-- The center `i` belongs to `idxBall i R` whenever `0 ≤ R`. -/
lemma self_mem_idxBall {N : ℕ} (i : Fin N) {R : ℝ} (hR : 0 ≤ R) :
    i ∈ idxBall i R := by
  simp [idxBall, hR]

/-- Monotonicity of `idxBall` in the radius. -/
lemma idxBall_mono {N : ℕ} (i : Fin N) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    idxBall i R₁ ⊆ idxBall i R₂ := fun _ hx ↦
  mem_idxBall.mpr ((mem_idxBall.mp hx).trans hR)

/-- Order-convexity of `idxBall`: any index between two members of `idxBall i R` lies in
`idxBall i R`. -/
lemma mem_idxBall_of_between {N : ℕ} {i x₁ x₂ y : Fin N} {R : ℝ}
    (hx₁ : x₁ ∈ idxBall i R) (hx₂ : x₂ ∈ idxBall i R)
    (hlo : x₁.val ≤ y.val) (hhi : y.val ≤ x₂.val) : y ∈ idxBall i R := by
  rw [mem_idxBall, idxDist, abs_le] at hx₁ hx₂ ⊢
  have hlo' : (x₁.val : ℝ) ≤ (y.val : ℝ) := Nat.cast_le.mpr hlo
  have hhi' : (y.val : ℝ) ≤ (x₂.val : ℝ) := Nat.cast_le.mpr hhi
  constructor <;> linarith

/-- Every point `x` in an index ball `B` of cardinality at least `L + 1` has at least `L + 1`
neighbors `y ∈ B` within index distance `L`. -/
lemma card_idxBall_inter_ge {N : ℕ} {i x : Fin N} {R : ℝ} {L : ℕ}
    (hx : x ∈ idxBall i R) (hcard : L + 1 ≤ (idxBall i R).card) :
    L + 1 ≤ ((idxBall i R).filter fun y ↦ idxDist x y ≤ (L : ℝ)).card := by
  let B := idxBall i R
  let V := B.image Fin.val
  have hV_ne : V.Nonempty := ⟨x.val, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  let a : ℕ := V.min' hV_ne
  let b : ℕ := V.max' hV_ne
  obtain ⟨xa, hxaB, hxa⟩ := Finset.mem_image.mp (Finset.min'_mem V hV_ne)
  obtain ⟨xb, hxbB, hxb⟩ := Finset.mem_image.mp (Finset.max'_mem V hV_ne)
  have hb_lt : b < N := by rw [show b = xb.val from hxb.symm]; exact xb.isLt
  have hV_eq : V = Finset.Icc a b := by
    ext k; simp only [Finset.mem_Icc]
    refine ⟨fun hk ↦ ⟨Finset.min'_le V k hk, Finset.le_max' V k hk⟩, fun ⟨hak, hkb⟩ ↦ ?_⟩
    exact Finset.mem_image.mpr ⟨⟨k, lt_of_le_of_lt hkb hb_lt⟩,
      mem_idxBall_of_between hxaB hxbB (hxa ▸ hak) (hxb ▸ hkb), rfl⟩
  have hB_card : (idxBall i R).card = b + 1 - a := by
    rw [← Finset.card_image_of_injective B Fin.val_injective]
    change V.card = b + 1 - a
    rw [hV_eq, Nat.card_Icc]
  have hab : a ≤ b := Finset.min'_le V b (Finset.max'_mem V hV_ne)
  have haL : a + L ≤ b := by omega
  have hxV : x.val ∈ V := Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hax : a ≤ x.val := Finset.min'_le V x.val hxV
  have hxb' : x.val ≤ b := Finset.le_max' V x.val hxV
  let s : ℕ := if x.val + L ≤ b then x.val else b - L
  have hs_lo : a ≤ s := by dsimp only [s]; split_ifs <;> omega
  have hs_hi : s + L ≤ b := by dsimp only [s]; split_ifs <;> omega
  have hs_x_lo : s ≤ x.val := by dsimp only [s]; split_ifs <;> omega
  have hs_x_hi : x.val ≤ s + L := by dsimp only [s]; split_ifs <;> omega
  let S : Finset ℕ := Finset.Icc s (s + L)
  have hS_card : S.card = L + 1 := by
    simp only [S, Nat.card_Icc]
    omega
  have hsub : S ⊆ (B.filter fun y ↦ idxDist x y ≤ (L : ℝ)).image Fin.val := by
    intro k hk
    simp only [S, Finset.mem_Icc] at hk
    have hkN : k < N := lt_of_le_of_lt (hk.2.trans hs_hi) hb_lt
    refine Finset.mem_image.mpr ⟨⟨k, hkN⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact mem_idxBall_of_between hxaB hxbB (hxa ▸ (hs_lo.trans hk.1))
        (hxb ▸ (hk.2.trans hs_hi))
    · rw [idxDist, abs_le]
      have h1 : (s : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk.1
      have h2 : (k : ℝ) ≤ (s : ℝ) + (L : ℝ) := by exact_mod_cast hk.2
      have h3 : (s : ℝ) ≤ (x.val : ℝ) := Nat.cast_le.mpr hs_x_lo
      have h4 : (x.val : ℝ) ≤ (s : ℝ) + (L : ℝ) := by exact_mod_cast hs_x_hi
      constructor <;> linarith
  calc L + 1 = S.card := hS_card.symm
    _ ≤ ((B.filter fun y ↦ idxDist x y ≤ (L : ℝ)).image Fin.val).card := Finset.card_le_card hsub
    _ = (B.filter fun y ↦ idxDist x y ≤ (L : ℝ)).card :=
        Finset.card_image_of_injective _ Fin.val_injective

/-- **1D discrete Nash lower bound** on the Dirichlet form `∑_{x, y} rates x y * (g x - g y) ^ 2`
for a nonnegative vector `g : Fin N → ℝ` whose `L^2` mass outside `idxBall i R_box` is at most
`1/4` of its total `L^2` mass `A = ∑ g ^ 2`. -/
lemma nash_dirichlet_lower {N : ℕ} {i : Fin N} {R_box R_min c_N : ℝ} {ℓ_cut : ℕ}
    {rates : Fin N → Fin N → ℝ} {g : Fin N → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x)
    (hR_min : 1 ≤ R_min) (hc_N : 0 < c_N)
    (hA_pos : 0 < ∑ x : Fin N, g x ^ 2)
    (htail : ∑ x ∈ Finset.univ \ idxBall i R_box, g x ^ 2 ≤ (∑ x : Fin N, g x ^ 2) / 4)
    (hL_cut : max (Nat.ceil (4 * (∑ x : Fin N, g x) ^ 2 / (∑ x : Fin N, g x ^ 2)))
        (Nat.ceil R_min) ≤ ℓ_cut)
    (hL_card : max (Nat.ceil (4 * (∑ x : Fin N, g x) ^ 2 / (∑ x : Fin N, g x ^ 2)))
        (Nat.ceil R_min) + 1 ≤ (idxBall i R_box).card)
    (hB_nn : ∀ x y, 0 ≤ rates x y)
    (hB_low : ∀ x ∈ idxBall i R_box, ∀ y ∈ idxBall i R_box, x ≠ y →
      idxDist x y ≤ (ℓ_cut : ℝ) →
      (N : ℝ) * c_N / (idxDist x y ^ 2 + R_min ^ 2) ≤ rates x y) :
    (N : ℝ) * c_N * (∑ x : Fin N, g x ^ 2) ≤
      (10 * ((∑ x : Fin N, g x) ^ 2 / (∑ x : Fin N, g x ^ 2)) + 4 * R_min) *
        (∑ x : Fin N, ∑ y : Fin N, rates x y * (g x - g y) ^ 2) := by
  let B := idxBall i R_box
  let A : ℝ := ∑ x : Fin N, g x ^ 2
  let S : ℝ := ∑ x : Fin N, g x
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun x _ ↦ hg_nn x
  have hA_le_S2 : A ≤ S ^ 2 := by
    calc A = ∑ x : Fin N, g x * g x := Finset.sum_congr rfl fun _ _ ↦ sq _
      _ ≤ ∑ x : Fin N, S * g x := Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun y _ ↦ hg_nn y) (Finset.mem_univ x)) (hg_nn x)
      _ = S ^ 2 := by rw [← Finset.mul_sum, sq]
  have h1_le_ratio : 1 ≤ S ^ 2 / A := (one_le_div hA_pos).mpr hA_le_S2
  let L : ℕ := max (Nat.ceil (4 * S ^ 2 / A)) (Nat.ceil R_min)
  have hL_ge_ratio : 4 * S ^ 2 / A ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))
  have hL_ge_Rmin : R_min ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by linarith) hL_ge_Rmin
  have hL_le : (L : ℝ) ≤ 5 * (S ^ 2 / A) + 2 * R_min := by
    have h1 : (Nat.ceil (4 * S ^ 2 / A) : ℝ) ≤ 5 * (S ^ 2 / A) := by
      have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * S ^ 2 / A by positivity)
      have : 4 * S ^ 2 / A = 4 * (S ^ 2 / A) := by ring
      linarith
    have h2 : (Nat.ceil R_min : ℝ) ≤ 2 * R_min := by
      have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ R_min by linarith)
      linarith
    have hmax : (L : ℝ) = max (Nat.ceil (4 * S ^ 2 / A) : ℝ) (Nat.ceil R_min : ℝ) := by
      dsimp only [L]; push_cast; rfl
    rw [hmax]
    exact max_le (by linarith) (by linarith)
  have hA_B : (3 / 4 : ℝ) * A ≤ ∑ x ∈ B, g x ^ 2 := by
    have hsplit : ∑ x ∈ B, g x ^ 2 + ∑ x ∈ Finset.univ \ B, g x ^ 2 = A :=
      Finset.sum_add_sum_compl B (fun x ↦ g x ^ 2)
    linarith
  let Ax : Fin N → Finset (Fin N) := fun x ↦ B.filter fun y ↦ idxDist x y ≤ (L : ℝ)
  have hsymm_sum : ∑ x ∈ B, ∑ y ∈ Ax x, g y ^ 2 = ∑ x ∈ B, ((Ax x).card : ℝ) * g x ^ 2 := by
    calc ∑ x ∈ B, ∑ y ∈ Ax x, g y ^ 2
        = ∑ x ∈ B, ∑ y ∈ B, if idxDist x y ≤ (L : ℝ) then g y ^ 2 else 0 :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_filter _ _
      _ = ∑ y ∈ B, ∑ x ∈ B, if idxDist y x ≤ (L : ℝ) then g y ^ 2 else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
            rw [idxDist_comm]
      _ = ∑ y ∈ B, ((Ax y).card : ℝ) * g y ^ 2 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hdiff_lower : (L : ℝ) * A ≤ ∑ x ∈ B, ∑ y ∈ Ax x, (g x - g y) ^ 2 := by
    have hexpand : ∑ x ∈ B, ∑ y ∈ Ax x, (g x - g y) ^ 2 =
        2 * (∑ x ∈ B, ((Ax x).card : ℝ) * g x ^ 2) -
          2 * (∑ x ∈ B, g x * ∑ y ∈ Ax x, g y) := by
      have h1 : ∀ x ∈ B, ∑ y ∈ Ax x, (g x - g y) ^ 2 =
          ((Ax x).card : ℝ) * g x ^ 2 + (∑ y ∈ Ax x, g y ^ 2) -
            2 * (g x * ∑ y ∈ Ax x, g y) := fun x _ ↦ by
        calc ∑ y ∈ Ax x, (g x - g y) ^ 2
            = ∑ y ∈ Ax x, (g x ^ 2 + g y ^ 2 - 2 * (g x * g y)) :=
              Finset.sum_congr rfl fun y _ ↦ by ring
          _ = (∑ _y ∈ Ax x, g x ^ 2) + (∑ y ∈ Ax x, g y ^ 2) -
                ∑ y ∈ Ax x, 2 * (g x * g y) := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
          _ = ((Ax x).card : ℝ) * g x ^ 2 + (∑ y ∈ Ax x, g y ^ 2) -
                2 * (g x * ∑ y ∈ Ax x, g y) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hsymm_sum, ← Finset.mul_sum]
      ring
    have hfirst : ((L : ℝ) + 1) * (∑ x ∈ B, g x ^ 2) ≤
        ∑ x ∈ B, ((Ax x).card : ℝ) * g x ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hcardx : ((L : ℝ) + 1) ≤ ((Ax x).card : ℝ) := by
        exact_mod_cast card_idxBall_inter_ge hx hL_card
      exact mul_le_mul_of_nonneg_right hcardx (sq_nonneg _)
    have hsecond : ∑ x ∈ B, g x * (∑ y ∈ Ax x, g y) ≤ S ^ 2 := by
      calc ∑ x ∈ B, g x * (∑ y ∈ Ax x, g y)
          ≤ ∑ x ∈ B, g x * S := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg hg_nn) (hg_nn x)
        _ = (∑ x ∈ B, g x) * S := (Finset.sum_mul _ _ _).symm
        _ ≤ S * S := mul_le_mul_of_nonneg_right
            (Finset.sum_le_univ_sum_of_nonneg hg_nn) hS_nn
        _ = S ^ 2 := (sq S).symm
    have h6 : 4 * S ^ 2 ≤ (L : ℝ) * A := (div_le_iff₀ hA_pos).mp hL_ge_ratio
    have hAB_nn : 0 ≤ ∑ x ∈ B, g x ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hexpand]
    nlinarith
  have hdir_ge : ((N : ℝ) * c_N / (2 * (L : ℝ) ^ 2)) * ((L : ℝ) * A) ≤
      ∑ x : Fin N, ∑ y : Fin N, rates x y * (g x - g y) ^ 2 := by
    have hstep1 : ∑ x ∈ B, ∑ y ∈ Ax x,
          ((N : ℝ) * c_N / (2 * (L : ℝ) ^ 2)) * (g x - g y) ^ 2 ≤
        ∑ x ∈ B, ∑ y ∈ Ax x, rates x y * (g x - g y) ^ 2 := by
      refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
      by_cases hxy : x = y
      · subst hxy; simp
      · have hyB : y ∈ B := (Finset.mem_filter.mp hy).1
        have hdistL : idxDist x y ≤ (L : ℝ) := (Finset.mem_filter.mp hy).2
        have hdist_cut : idxDist x y ≤ (ℓ_cut : ℝ) :=
          hdistL.trans (Nat.cast_le.mpr hL_cut)
        have hdenom : idxDist x y ^ 2 + R_min ^ 2 ≤ 2 * (L : ℝ) ^ 2 := by
          have h1 : idxDist x y ^ 2 ≤ (L : ℝ) ^ 2 :=
            sq_le_sq' (by linarith [idxDist_nonneg x y]) hdistL
          have h2 : R_min ^ 2 ≤ (L : ℝ) ^ 2 :=
            sq_le_sq' (by linarith) hL_ge_Rmin
          linarith
        have hrate : (N : ℝ) * c_N / (2 * (L : ℝ) ^ 2) ≤ rates x y :=
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom).trans
            (hB_low x hx y hyB hxy hdist_cut)
        exact mul_le_mul_of_nonneg_right hrate (sq_nonneg _)
    have hstep2 : ∑ x ∈ B, ∑ y ∈ Ax x, rates x y * (g x - g y) ^ 2 ≤
        ∑ x : Fin N, ∑ y : Fin N, rates x y * (g x - g y) ^ 2 := by
      calc ∑ x ∈ B, ∑ y ∈ Ax x, rates x y * (g x - g y) ^ 2
          ≤ ∑ x ∈ B, ∑ y : Fin N, rates x y * (g x - g y) ^ 2 :=
            Finset.sum_le_sum fun x _ ↦
              Finset.sum_le_univ_sum_of_nonneg fun y ↦ mul_nonneg (hB_nn x y) (sq_nonneg _)
        _ ≤ ∑ x : Fin N, ∑ y : Fin N, rates x y * (g x - g y) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun x ↦
              Finset.sum_nonneg fun y _ ↦ mul_nonneg (hB_nn x y) (sq_nonneg _)
    calc ((N : ℝ) * c_N / (2 * (L : ℝ) ^ 2)) * ((L : ℝ) * A)
        ≤ ((N : ℝ) * c_N / (2 * (L : ℝ) ^ 2)) * (∑ x ∈ B, ∑ y ∈ Ax x, (g x - g y) ^ 2) :=
          mul_le_mul_of_nonneg_left hdiff_lower (by positivity)
      _ = ∑ x ∈ B, ∑ y ∈ Ax x, ((N : ℝ) * c_N / (2 * (L : ℝ) ^ 2)) * (g x - g y) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ ≤ ∑ x : Fin N, ∑ y : Fin N, rates x y * (g x - g y) ^ 2 := hstep1.trans hstep2
  have hE_nn : 0 ≤ ∑ x : Fin N, ∑ y : Fin N, rates x y * (g x - g y) ^ 2 :=
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hB_nn x y) (sq_nonneg _)
  have hrewrite : ((N : ℝ) * c_N / (2 * (L : ℝ) ^ 2)) * ((L : ℝ) * A) =
      (N : ℝ) * c_N * A / (2 * (L : ℝ)) := by
    field_simp [hL_pos.ne']
  rw [hrewrite, div_le_iff₀ (by positivity)] at hdir_ge
  calc (N : ℝ) * c_N * A
      ≤ (∑ x : Fin N, ∑ y : Fin N, rates x y * (g x - g y) ^ 2) * (2 * (L : ℝ)) := hdir_ge
    _ ≤ (∑ x : Fin N, ∑ y : Fin N, rates x y * (g x - g y) ^ 2) *
          (10 * (S ^ 2 / A) + 4 * R_min) :=
        mul_le_mul_of_nonneg_left (by linarith) hE_nn
    _ = (10 * (S ^ 2 / A) + 4 * R_min) *
          (∑ x : Fin N, ∑ y : Fin N, rates x y * (g x - g y) ^ 2) := mul_comm _ _

/-- Additive Sobolev form of the 1D discrete Nash inequality: separates the 1D Nash regime
(`L^3`-type scaling) from the sub-`R_min` Poincaré regime with zero case splits. -/
lemma nash_l2_le_add {N : ℕ} {i : Fin N} {R_box R_min c_N : ℝ} {ℓ_cut : ℕ}
    {rates : Fin N → Fin N → ℝ} {g : Fin N → ℝ}
    (hN : 0 < N) (hg_nn : ∀ x, 0 ≤ g x)
    (hR_min : 1 ≤ R_min) (hc_N : 0 < c_N)
    (hA_pos : 0 < ∑ x : Fin N, g x ^ 2)
    (htail : ∑ x ∈ Finset.univ \ idxBall i R_box, g x ^ 2 ≤ (∑ x : Fin N, g x ^ 2) / 4)
    (hL_cut : max (Nat.ceil (4 * (∑ x : Fin N, g x) ^ 2 / (∑ x : Fin N, g x ^ 2)))
        (Nat.ceil R_min) ≤ ℓ_cut)
    (hL_card : max (Nat.ceil (4 * (∑ x : Fin N, g x) ^ 2 / (∑ x : Fin N, g x ^ 2)))
        (Nat.ceil R_min) + 1 ≤ (idxBall i R_box).card)
    (hB_nn : ∀ x y, 0 ≤ rates x y)
    (hB_low : ∀ x ∈ idxBall i R_box, ∀ y ∈ idxBall i R_box, x ≠ y →
      idxDist x y ≤ (ℓ_cut : ℝ) →
      (N : ℝ) * c_N / (idxDist x y ^ 2 + R_min ^ 2) ≤ rates x y) :
    ∑ x : Fin N, g x ^ 2 ≤
      Real.sqrt (20 / c_N) * (∑ x : Fin N, g x) *
        Real.sqrt ((∑ x : Fin N, ∑ y : Fin N, rates x y * (g x - g y) ^ 2) / (N : ℝ)) +
      (8 / c_N) * R_min *
        ((∑ x : Fin N, ∑ y : Fin N, rates x y * (g x - g y) ^ 2) / (N : ℝ)) := by
  let A : ℝ := ∑ x : Fin N, g x ^ 2
  let S : ℝ := ∑ x : Fin N, g x
  let E : ℝ := ∑ x : Fin N, ∑ y : Fin N, rates x y * (g x - g y) ^ 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun x _ ↦ hg_nn x
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (hB_nn x y) (sq_nonneg _)
  have hnash : (N : ℝ) * c_N * A ≤ (10 * (S ^ 2 / A) + 4 * R_min) * E :=
    nash_dirichlet_lower hg_nn hR_min hc_N hA_pos htail hL_cut hL_card hB_nn hB_low
  have hterm1_nn : 0 ≤ Real.sqrt (20 / c_N) * S * Real.sqrt (E / (N : ℝ)) := by positivity
  have hterm2_nn : 0 ≤ (8 / c_N) * R_min * (E / (N : ℝ)) := by positivity
  by_cases hcase : (N : ℝ) * c_N * A / 2 ≤ 10 * (S ^ 2 / A) * E
  · have hA2 : A ^ 2 ≤ (20 / c_N) * S ^ 2 * (E / (N : ℝ)) := by
      have hmul : (N : ℝ) * c_N * A ^ 2 ≤ 20 * S ^ 2 * E := by
        have h1 : (N : ℝ) * c_N * A / 2 * A ≤ 10 * (S ^ 2 / A) * E * A :=
          mul_le_mul_of_nonneg_right hcase hA_pos.le
        have h2 : 10 * (S ^ 2 / A) * E * A = 10 * S ^ 2 * E := by
          calc 10 * (S ^ 2 / A) * E * A = 10 * ((S ^ 2 / A) * A) * E := by ring
            _ = 10 * S ^ 2 * E := by rw [div_mul_cancel₀ _ hA_pos.ne']
        linarith
      rw [show (20 / c_N) * S ^ 2 * (E / (N : ℝ)) = 20 * S ^ 2 * E / ((N : ℝ) * c_N) by ring]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hsqrt : A ≤ Real.sqrt (20 / c_N) * S * Real.sqrt (E / (N : ℝ)) := by
      calc A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA_pos.le).symm
        _ ≤ Real.sqrt ((20 / c_N) * S ^ 2 * (E / (N : ℝ))) := Real.sqrt_le_sqrt hA2
        _ = Real.sqrt (20 / c_N) * Real.sqrt (S ^ 2) * Real.sqrt (E / (N : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        _ = Real.sqrt (20 / c_N) * S * Real.sqrt (E / (N : ℝ)) := by rw [Real.sqrt_sq hS_nn]
    linarith
  · have hcase2 : (N : ℝ) * c_N * A / 2 ≤ 4 * R_min * E := by
      have hexp : (10 * (S ^ 2 / A) + 4 * R_min) * E = 10 * (S ^ 2 / A) * E + 4 * R_min * E := by
        ring
      linarith
    have hA_le : A ≤ (8 / c_N) * R_min * (E / (N : ℝ)) := by
      rw [show (8 / c_N) * R_min * (E / (N : ℝ)) = 8 * R_min * E / ((N : ℝ) * c_N) by ring]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith

/-- Exact algebraic pairwise inequality for truncation `q = max (v - lam) 0` weighted by a
cutoff `φ`: holds for all real `φ_x, φ_y, v_x, v_y, lam`. -/
lemma trunc_cutoff_pair_le (φ_x φ_y v_x v_y lam : ℝ) :
    (φ_x * max (v_x - lam) 0 - φ_y * max (v_y - lam) 0) ^ 2 -
        (φ_x - φ_y) ^ 2 * (max (v_x - lam) 0 * max (v_y - lam) 0) ≤
      (φ_x ^ 2 * max (v_x - lam) 0 - φ_y ^ 2 * max (v_y - lam) 0) * (v_x - v_y) := by
  by_cases hx : lam ≤ v_x <;> by_cases hy : lam ≤ v_y
  · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_left (sub_nonneg.mpr hy)]
    exact le_of_eq (by ring)
  · push Not at hy
    rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hy.le)]
    have h1 : 0 ≤ φ_x ^ 2 * (v_x - lam) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx)
    nlinarith
  · push Not at hx
    rw [max_eq_right (sub_nonpos.mpr hx.le), max_eq_left (sub_nonneg.mpr hy)]
    have h1 : 0 ≤ φ_y ^ 2 * (v_y - lam) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hy)
    nlinarith
  · push Not at hx hy
    rw [max_eq_right (sub_nonpos.mpr hx.le), max_eq_right (sub_nonpos.mpr hy.le)]
    simp

/-- Summed truncation-cutoff Dirichlet form inequality for `dysonGenerator rates`. -/
lemma trunc_cutoff_dirichlet_le {N : ℕ} {rates : Fin N → Fin N → ℝ}
    (hB_symm : ∀ x y, rates x y = rates y x) (hB_nn : ∀ x y, 0 ≤ rates x y)
    (φ v : Fin N → ℝ) (lam : ℝ) :
    2 * (∑ x : Fin N, φ x ^ 2 * max (v x - lam) 0 * (dysonGenerator rates *ᵥ v) x) ≤
      -(∑ x : Fin N, ∑ y : Fin N,
          rates x y * (φ x * max (v x - lam) 0 - φ y * max (v y - lam) 0) ^ 2) +
        ∑ x : Fin N, ∑ y : Fin N,
          rates x y * (φ x - φ y) ^ 2 * (max (v x - lam) 0 * max (v y - lam) 0) := by
  have hneg := neg_sum_mul_dysonGenerator_mulVec hB_symm
    (fun x ↦ φ x ^ 2 * max (v x - lam) 0) v
  have hsum : ∑ x : Fin N, ∑ y : Fin N,
        rates x y * ((φ x * max (v x - lam) 0 - φ y * max (v y - lam) 0) ^ 2 -
          (φ x - φ y) ^ 2 * (max (v x - lam) 0 * max (v y - lam) 0)) ≤
      ∑ x : Fin N, ∑ y : Fin N,
        rates x y * ((φ x ^ 2 * max (v x - lam) 0 - φ y ^ 2 * max (v y - lam) 0) *
          (v x - v y)) :=
    Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_left (trunc_cutoff_pair_le (φ x) (φ y) (v x) (v y) lam) (hB_nn x y)
  have hsplit : ∑ x : Fin N, ∑ y : Fin N,
        rates x y * ((φ x * max (v x - lam) 0 - φ y * max (v y - lam) 0) ^ 2 -
          (φ x - φ y) ^ 2 * (max (v x - lam) 0 * max (v y - lam) 0)) =
      (∑ x : Fin N, ∑ y : Fin N,
          rates x y * (φ x * max (v x - lam) 0 - φ y * max (v y - lam) 0) ^ 2) -
        ∑ x : Fin N, ∑ y : Fin N,
          rates x y * (φ x - φ y) ^ 2 * (max (v x - lam) 0 * max (v y - lam) 0) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_assoc]
  have hneg' : -(∑ x : Fin N, φ x ^ 2 * max (v x - lam) 0 * (dysonGenerator rates *ᵥ v) x) =
      (1 / 2 : ℝ) * ∑ x : Fin N, ∑ y : Fin N,
        rates x y * ((φ x ^ 2 * max (v x - lam) 0 - φ y ^ 2 * max (v y - lam) 0) *
          (v x - v y)) := by
    rw [hneg]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  linarith

/-- Exact algebraic weighted `L^2` Dirichlet identity (used for exponential `M_2` decay). -/
lemma weighted_l2_pair_eq (w_x w_y p_x p_y : ℝ) :
    (w_x ^ 2 * p_x - w_y ^ 2 * p_y) * (p_x - p_y) =
      (w_x * p_x - w_y * p_y) ^ 2 - (w_x - w_y) ^ 2 * (p_x * p_y) := by
  ring

/-- Exact 3-term algebraic identity decomposing the singular Dyson BM drift term
`(φ_x φ'_x q_x^2 - φ_y φ'_y q_y^2) / (z_x - z_y)` into a term absorbed by the Dirichlet form
plus two regular cutoff-difference terms. -/
lemma drift_cutoff_pair_eq {φ_x φ_y φ'_x φ'_y q_x q_y z_x z_y : ℝ} (hz : z_x ≠ z_y) :
    (φ_x * φ'_x * q_x ^ 2 - φ_y * φ'_y * q_y ^ 2) / (z_x - z_y) =
      ((φ'_x + φ'_y) / 2) * ((φ_x * q_x - φ_y * q_y) * (q_x + q_y) / (z_x - z_y)) -
      ((φ'_x + φ'_y) / 2) * ((φ_x - φ_y) / (z_x - z_y)) * (q_x * q_y) +
      ((φ'_x - φ'_y) / (2 * (z_x - z_y))) * (φ_x * q_x ^ 2 + φ_y * q_y ^ 2) := by
  have hne : z_x - z_y ≠ 0 := sub_ne_zero.mpr hz
  field_simp [hne]; ring

/-- Maximum principle: `dysonProp` preserves entrywise upper bounds. -/
lemma dysonProp_mulVec_le {N : ℕ} {B : ℕ → Fin N → Fin N → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hB_nn : ∀ j x y, 0 ≤ B j x y) (j₁ j₂ : ℕ) {f : Fin N → ℝ} {M : ℝ}
    (hf : ∀ y, f y ≤ M) (x : Fin N) :
    (dysonProp B h j₁ j₂ *ᵥ f) x ≤ M := by
  calc (dysonProp B h j₁ j₂ *ᵥ f) x
      = ∑ y : Fin N, dysonProp B h j₁ j₂ x y * f y := rfl
    _ ≤ ∑ y : Fin N, dysonProp B h j₁ j₂ x y * M := Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (hf y) (dysonProp_nonneg hh hB_nn j₁ j₂ x y)
    _ = M := by rw [← Finset.sum_mul, dysonProp_row_sum, one_mul]

/-- Minimum principle: `dysonProp` preserves entrywise lower bounds. -/
lemma dysonProp_mulVec_ge {N : ℕ} {B : ℕ → Fin N → Fin N → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hB_nn : ∀ j x y, 0 ≤ B j x y) (j₁ j₂ : ℕ) {f : Fin N → ℝ} {m : ℝ}
    (hf : ∀ y, m ≤ f y) (x : Fin N) :
    m ≤ (dysonProp B h j₁ j₂ *ᵥ f) x := by
  calc m = ∑ y : Fin N, dysonProp B h j₁ j₂ x y * m := by
        rw [← Finset.sum_mul, dysonProp_row_sum, one_mul]
    _ ≤ ∑ y : Fin N, dysonProp B h j₁ j₂ x y * f y := Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (hf y) (dysonProp_nonneg hh hB_nn j₁ j₂ x y)

/-- `L^∞` contraction of `dysonProp`. -/
lemma dysonProp_abs_le {N : ℕ} {B : ℕ → Fin N → Fin N → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hB_nn : ∀ j x y, 0 ≤ B j x y) (j₁ j₂ : ℕ) {f : Fin N → ℝ} {U : ℝ}
    (hf : ∀ y, |f y| ≤ U) (x : Fin N) :
    |(dysonProp B h j₁ j₂ *ᵥ f) x| ≤ U :=
  abs_le.mpr ⟨dysonProp_mulVec_ge hh hB_nn j₁ j₂ (fun y ↦ (abs_le.mp (hf y)).1) x,
    dysonProp_mulVec_le hh hB_nn j₁ j₂ (fun y ↦ (abs_le.mp (hf y)).2) x⟩

/-! ### Section 3: Forward geometric-scale oscillation decay -/

/-- Explicit adapted interval bounds `(lo_k, hi_k)` for the geometric-scale oscillation recursion.
At index `k` it depends only on `u (t 0), ..., u (t (k - 1))`, so it is predictable at time
`t k`. -/
noncomputable def oscBounds {N : ℕ} (i : Fin N) (R : ℕ → ℝ) (t : ℕ → ℕ)
    (u : ℕ → Fin N → ℝ) (U_max δ₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (-U_max, U_max)
  | k + 1 =>
    let lo := (oscBounds i R t u U_max δ₀ k).1
    let hi := (oscBounds i R t u U_max δ₀ k).2
    let Ak := 2 * U_max * (1 - δ₀ / 4) ^ k
    let B' := idxBall i (2 * R (k + 1))
    if hi - lo ≤ (1 - δ₀ / 4) * Ak then (lo, hi)
    else if B'.card ≤ 2 * (B'.filter fun y ↦ lo + Ak / 2 ≤ u (t k) y).card then
      (lo + (δ₀ / 4) * Ak, hi)
    else
      (lo, min hi (lo + (1 - δ₀ / 4) * Ak))

/-- The canonical adapted majority half-set `A_k ⊆ idxBall i (2 * R (k + 1))` selected at scale
`k` from `u (t k)` and the predictable lower bound `(oscBounds ... k).1`. -/
noncomputable def oscHalfSet {N : ℕ} (i : Fin N) (R : ℕ → ℝ) (t : ℕ → ℕ)
    (u : ℕ → Fin N → ℝ) (U_max δ₀ : ℝ) (k : ℕ) : Finset (Fin N) :=
  let lo := (oscBounds i R t u U_max δ₀ k).1
  let Ak := 2 * U_max * (1 - δ₀ / 4) ^ k
  let B' := idxBall i (2 * R (k + 1))
  if B'.card ≤ 2 * (B'.filter fun y ↦ lo + Ak / 2 ≤ u (t k) y).card then
    B'.filter fun y ↦ lo + Ak / 2 ≤ u (t k) y
  else
    B'.filter fun y ↦ u (t k) y ≤ lo + Ak / 2

/-- Base equation for `oscBounds`. -/
lemma oscBounds_zero {N : ℕ} (i : Fin N) (R : ℕ → ℝ) (t : ℕ → ℕ)
    (u : ℕ → Fin N → ℝ) (U_max δ₀ : ℝ) :
    oscBounds i R t u U_max δ₀ 0 = (-U_max, U_max) := by rfl

/-- Step equation for `oscBounds`. -/
lemma oscBounds_succ {N : ℕ} (i : Fin N) (R : ℕ → ℝ) (t : ℕ → ℕ)
    (u : ℕ → Fin N → ℝ) (U_max δ₀ : ℝ) (k : ℕ) :
    oscBounds i R t u U_max δ₀ (k + 1) =
      let lo := (oscBounds i R t u U_max δ₀ k).1
      let hi := (oscBounds i R t u U_max δ₀ k).2
      let Ak := 2 * U_max * (1 - δ₀ / 4) ^ k
      let B' := idxBall i (2 * R (k + 1))
      if hi - lo ≤ (1 - δ₀ / 4) * Ak then (lo, hi)
      else if B'.card ≤ 2 * (B'.filter fun y ↦ lo + Ak / 2 ≤ u (t k) y).card then
        (lo + (δ₀ / 4) * Ak, hi)
      else
        (lo, min hi (lo + (1 - δ₀ / 4) * Ak)) := by rfl

/-- Defining equation for `oscHalfSet`. -/
lemma oscHalfSet_def {N : ℕ} (i : Fin N) (R : ℕ → ℝ) (t : ℕ → ℕ)
    (u : ℕ → Fin N → ℝ) (U_max δ₀ : ℝ) (k : ℕ) :
    oscHalfSet i R t u U_max δ₀ k =
      let lo := (oscBounds i R t u U_max δ₀ k).1
      let Ak := 2 * U_max * (1 - δ₀ / 4) ^ k
      let B' := idxBall i (2 * R (k + 1))
      if B'.card ≤ 2 * (B'.filter fun y ↦ lo + Ak / 2 ≤ u (t k) y).card then
        B'.filter fun y ↦ lo + Ak / 2 ≤ u (t k) y
      else
        B'.filter fun y ↦ u (t k) y ≤ lo + Ak / 2 := by rfl

/-- `oscHalfSet` is always a subset of `idxBall i (2 * R (k + 1))`. -/
lemma oscHalfSet_subset {N : ℕ} (i : Fin N) (R : ℕ → ℝ) (t : ℕ → ℕ)
    (u : ℕ → Fin N → ℝ) (U_max δ₀ : ℝ) (k : ℕ) :
    oscHalfSet i R t u U_max δ₀ k ⊆ idxBall i (2 * R (k + 1)) := by
  simp only [oscHalfSet]; split_ifs <;> exact Finset.filter_subset _ _

/-- `oscHalfSet` always covers at least half the cardinality of `idxBall i (2 * R (k + 1))`. -/
lemma card_oscHalfSet_ge {N : ℕ} (i : Fin N) (R : ℕ → ℝ) (t : ℕ → ℕ)
    (u : ℕ → Fin N → ℝ) (U_max δ₀ : ℝ) (k : ℕ) :
    (idxBall i (2 * R (k + 1))).card ≤ 2 * (oscHalfSet i R t u U_max δ₀ k).card := by
  simp only [oscHalfSet]
  split_ifs with h
  · exact h
  · push Not at h
    let B' := idxBall i (2 * R (k + 1))
    let c := (oscBounds i R t u U_max δ₀ k).1 + 2 * U_max * (1 - δ₀ / 4) ^ k / 2
    have hcomp : (B'.filter fun y ↦ c ≤ u (t k) y).card +
        (B'.filter fun y ↦ ¬ c ≤ u (t k) y).card = B'.card :=
      Finset.card_filter_add_card_filter_not (s := B') (p := fun y ↦ c ≤ u (t k) y)
    have hle : (B'.filter fun y ↦ ¬ c ≤ u (t k) y).card ≤
        (B'.filter fun y ↦ u (t k) y ≤ c).card :=
      Finset.card_le_card fun y hy ↦ by
        simp only [Finset.mem_filter, not_le] at hy ⊢; exact ⟨hy.1, hy.2.le⟩
    dsimp only [B', c] at hcomp hle
    omega

/-- Monotonicity and geometric width shrinkage of `oscBounds`. -/
lemma oscBounds_nested_and_width {N : ℕ} (i : Fin N) (R : ℕ → ℝ) (t : ℕ → ℕ)
    (u : ℕ → Fin N → ℝ) {U_max δ₀ : ℝ} (hU : 0 ≤ U_max) (hδ₁ : δ₀ ≤ 1) :
    ∀ k : ℕ,
      (oscBounds i R t u U_max δ₀ k).1 ≤ (oscBounds i R t u U_max δ₀ k).2 ∧
      (oscBounds i R t u U_max δ₀ k).2 - (oscBounds i R t u U_max δ₀ k).1 ≤
        2 * U_max * (1 - δ₀ / 4) ^ k ∧
      (oscBounds i R t u U_max δ₀ k).1 ≤ (oscBounds i R t u U_max δ₀ (k + 1)).1 ∧
      (oscBounds i R t u U_max δ₀ (k + 1)).2 ≤ (oscBounds i R t u U_max δ₀ k).2 := by
  have hθ_nn : 0 ≤ 1 - δ₀ / 4 := by linarith
  have hstep : ∀ k : ℕ,
      (oscBounds i R t u U_max δ₀ k).1 ≤ (oscBounds i R t u U_max δ₀ k).2 →
      (oscBounds i R t u U_max δ₀ k).2 - (oscBounds i R t u U_max δ₀ k).1 ≤
        2 * U_max * (1 - δ₀ / 4) ^ k →
      (oscBounds i R t u U_max δ₀ (k + 1)).1 ≤ (oscBounds i R t u U_max δ₀ (k + 1)).2 ∧
      (oscBounds i R t u U_max δ₀ (k + 1)).2 - (oscBounds i R t u U_max δ₀ (k + 1)).1 ≤
        2 * U_max * (1 - δ₀ / 4) ^ (k + 1) ∧
      (oscBounds i R t u U_max δ₀ k).1 ≤ (oscBounds i R t u U_max δ₀ (k + 1)).1 ∧
      (oscBounds i R t u U_max δ₀ (k + 1)).2 ≤ (oscBounds i R t u U_max δ₀ k).2 := by
    intro k hle hw
    have hAk_nn : 0 ≤ 2 * U_max * (1 - δ₀ / 4) ^ k := by positivity
    have hpow : 2 * U_max * (1 - δ₀ / 4) ^ (k + 1) =
        (1 - δ₀ / 4) * (2 * U_max * (1 - δ₀ / 4) ^ k) := by rw [pow_succ]; ring
    simp only [oscBounds]
    split_ifs with h1 h2
    · exact ⟨hle, by linarith, le_rfl, le_rfl⟩
    · exact ⟨by nlinarith, by linarith, by nlinarith, le_rfl⟩
    · have hmin := min_le_right (oscBounds i R t u U_max δ₀ k).2
        ((oscBounds i R t u U_max δ₀ k).1 + (1 - δ₀ / 4) * (2 * U_max * (1 - δ₀ / 4) ^ k))
      exact ⟨le_min hle (by nlinarith), by linarith, le_rfl, min_le_left _ _⟩
  have hbase : ∀ k : ℕ,
      (oscBounds i R t u U_max δ₀ k).1 ≤ (oscBounds i R t u U_max δ₀ k).2 ∧
      (oscBounds i R t u U_max δ₀ k).2 - (oscBounds i R t u U_max δ₀ k).1 ≤
        2 * U_max * (1 - δ₀ / 4) ^ k := by
    intro k; induction k with
    | zero => simp only [oscBounds, pow_zero, mul_one]; constructor <;> linarith
    | succ k ih => exact ⟨(hstep k ih.1 ih.2).1, (hstep k ih.1 ih.2).2.1⟩
  intro k
  exact ⟨(hbase k).1, (hbase k).2, (hstep k (hbase k).1 (hbase k).2).2.2.1,
    (hstep k (hbase k).1 (hbase k).2).2.2.2⟩

private lemma oscBounds_mono_le {N : ℕ} (i : Fin N) (R : ℕ → ℝ) (t : ℕ → ℕ)
    (u : ℕ → Fin N → ℝ) {U_max δ₀ : ℝ} (hU : 0 ≤ U_max) (hδ₁ : δ₀ ≤ 1)
    {r k : ℕ} (hrk : r ≤ k) :
    (oscBounds i R t u U_max δ₀ r).1 ≤ (oscBounds i R t u U_max δ₀ k).1 ∧
    (oscBounds i R t u U_max δ₀ k).2 ≤ (oscBounds i R t u U_max δ₀ r).2 := by
  induction hrk with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step m _ ih =>
    have h := oscBounds_nested_and_width i R t u hU hδ₁ m
    exact ⟨ih.1.trans h.2.2.1, h.2.2.2.trans ih.2⟩

/-- **Forward geometric-scale oscillation decay**: if a discrete Dyson semigroup solution
`u j = dysonProp B h 0 j *ᵥ u₀` with `‖u₀‖_∞ ≤ U_max` satisfies forward positivity propagation
on the canonical adapted half-set `oscHalfSet` and geometric outer-shell tail bounds across `M`
nested scales `R k = Γ ^ (M - k) * R_min'`, then its oscillation on `idxBall i R_min'` at time `J`
is bounded by `2 * U_max * (1 - δ₀ / 4) ^ M`. -/
theorem parabolic_oscillation_decay {N : ℕ} {B : ℕ → Fin N → Fin N → ℝ} {h : ℝ}
    (hh : 0 ≤ h) (hB_nn : ∀ j x y, 0 ≤ B j x y)
    {i : Fin N} {M J : ℕ} {R_min' Γ δ₀ C_t U_max : ℝ}
    (hR_min' : 0 ≤ R_min') (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1) (hCt : 0 ≤ C_t)
    (hΓ : max 8 (128 * C_t / δ₀) ≤ Γ) (hU : 0 ≤ U_max)
    {t : ℕ → ℕ} (ht_mono : ∀ k < M, t k ≤ t (k + 1)) (htM : t M = J)
    {u₀ : Fin N → ℝ} (hu₀ : ∀ x, |u₀ x| ≤ U_max)
    (hpos : ∀ k < M, ∀ j, t (k + 1) ≤ j → j ≤ J →
      ∀ x ∈ idxBall i (Γ ^ (M - (k + 1)) * R_min'),
        δ₀ ≤ (dysonProp B h (t k) j *ᵥ
          fun y ↦ if y ∈ oscHalfSet i (fun r ↦ Γ ^ (M - r) * R_min') t
              (fun s ↦ dysonProp B h 0 s *ᵥ u₀) U_max δ₀ k then 1 else 0) x)
    (hshell : ∀ k < M, ∀ ℓ ≤ k, ∀ j, t (k + 1) ≤ j → j ≤ J →
      ∀ x ∈ idxBall i (Γ ^ (M - (k + 1)) * R_min'),
        ∑ y ∈ Finset.univ \ idxBall i (Γ ^ (M - (k - ℓ)) * R_min'),
          dysonProp B h (t k) j x y ≤ C_t / (Γ / 2) ^ (ℓ + 1)) :
    ∀ x ∈ idxBall i R_min', ∀ y ∈ idxBall i R_min',
      |(dysonProp B h 0 J *ᵥ u₀) x - (dysonProp B h 0 J *ᵥ u₀) y| ≤
        2 * U_max * (1 - δ₀ / 4) ^ M := by
  let R : ℕ → ℝ := fun r ↦ Γ ^ (M - r) * R_min'
  let u : ℕ → Fin N → ℝ := fun s ↦ dysonProp B h 0 s *ᵥ u₀
  let θ : ℝ := 1 - δ₀ / 4
  have hΓ8 : 8 ≤ Γ := (le_max_left _ _).trans hΓ
  have hΓCt : 128 * C_t / δ₀ ≤ Γ := (le_max_right _ _).trans hΓ
  have hΓ_pos : 0 < Γ := by linarith
  have hθ_ge : (1 / 2 : ℝ) ≤ θ := by dsimp only [θ]; linarith
  have hθ_le : θ ≤ 1 := by dsimp only [θ]; linarith
  have hθ_pos : 0 < θ := by linarith
  have hR_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ M → R b ≤ R a := fun hab hbM ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) hR_min'
  have ht_le : ∀ {a b : ℕ}, a ≤ b → b ≤ M → t a ≤ t b := by
    intro a b hab hbM; induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact (ih (Nat.le_of_succ_le hbM)).trans (ht_mono m (Nat.lt_of_succ_le hbM))
  let r : ℝ := 1 / ((Γ / 2) * θ)
  have hr_nn : 0 ≤ r := by positivity
  have hr_half : r ≤ 1 / 2 := by
    dsimp only [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hgeom : ∀ k : ℕ, ∑ ℓ ∈ Finset.range (k + 1), r ^ (ℓ + 1) ≤ 2 * r := fun k ↦ by
    have hsum : ∑ ℓ ∈ Finset.range (k + 1), r ^ (ℓ + 1) =
        r * ∑ ℓ ∈ Finset.range (k + 1), r ^ ℓ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ pow_succ' r ℓ
    rw [hsum]
    have hgs : ∑ ℓ ∈ Finset.range (k + 1), r ^ ℓ ≤ 2 := by
      have h1 : (1 - r) * ∑ ℓ ∈ Finset.range (k + 1), r ^ ℓ = 1 - r ^ (k + 1) := by
        linarith [geom_sum_mul r (k + 1)]
      nlinarith [pow_nonneg hr_nn (k + 1)]
    exact (mul_le_mul_of_nonneg_left hgs hr_nn).trans_eq (mul_comm _ _)
  have hshell_budget : C_t * (2 * r) ≤ δ₀ / 16 := by
    have h1 : 2 * r ≤ 8 / Γ := by
      dsimp only [r]
      rw [show 2 * (1 / ((Γ / 2) * θ)) = 4 / (Γ * θ) by field_simp [hΓ_pos.ne', hθ_pos.ne']; ring]
      rw [div_le_div_iff₀ (by positivity) hΓ_pos]; nlinarith
    have h2 : C_t * (8 / Γ) ≤ δ₀ / 16 := by
      rw [mul_div_assoc', div_le_iff₀ hΓ_pos]; linarith [(div_le_iff₀ hδ₀).mp hΓCt]
    exact (mul_le_mul_of_nonneg_left h1 hCt).trans h2
  have hcore : ∀ k (hk : k < M) (j : ℕ) (hj1 : t (k + 1) ≤ j) (hj2 : j ≤ J)
      (x : Fin N) (hx : x ∈ idxBall i (R (k + 1))) (f : Fin N → ℝ),
      (∀ y ∈ idxBall i (R k), 0 ≤ f y) →
      (∀ y ∈ oscHalfSet i R t u U_max δ₀ k, (1 / 2 : ℝ) ≤ f y) →
      (∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → ∀ y ∈ idxBall i (R (k - ℓ)), -(θ ^ ℓ)⁻¹ ≤ f y) →
      (∀ y, -(θ ^ k)⁻¹ ≤ f y) →
      δ₀ / 4 ≤ (dysonProp B h (t k) j *ᵥ f) x := by
    intro k hk j hj1 hj2 x hx f hf_Bk hf_A hf_shell hf_glob
    let P : Fin N → ℝ := fun y ↦ dysonProp B h (t k) j x y
    have hP_nn : ∀ y, 0 ≤ P y := fun y ↦ dysonProp_nonneg hh hB_nn (t k) j x y
    let A := oscHalfSet i R t u U_max δ₀ k
    have hA_sub_Bk : A ⊆ idxBall i (R k) := by
      refine (oscHalfSet_subset i R t u U_max δ₀ k).trans (idxBall_mono i ?_)
      dsimp only [R]
      rw [show Γ ^ (M - k) = Γ * Γ ^ (M - (k + 1)) by
        rw [show M - k = (M - (k + 1)) + 1 by omega, pow_succ']]
      have hnn : 0 ≤ Γ ^ (M - (k + 1)) * R_min' := by positivity
      nlinarith
    have hpt : ∀ y : Fin N,
        (if y ∈ A then (1 / 2 : ℝ) else 0) -
          (∑ ℓ ∈ Finset.range k,
            if y ∉ idxBall i (R (k - ℓ)) then (θ ^ (ℓ + 1))⁻¹ else 0) -
          (if y ∉ idxBall i (R 0) then (θ ^ k)⁻¹ else 0) ≤ f y := by
      intro y
      have hneg_sum_nn : 0 ≤ ∑ ℓ ∈ Finset.range k,
          if y ∉ idxBall i (R (k - ℓ)) then (θ ^ (ℓ + 1))⁻¹ else 0 :=
        Finset.sum_nonneg fun ℓ _ ↦ by split_ifs <;> positivity
      have hneg_last_nn : 0 ≤ if y ∉ idxBall i (R 0) then (θ ^ k)⁻¹ else 0 := by
        split_ifs <;> positivity
      by_cases hyA : y ∈ A
      · simp only [hyA, ite_true]; linarith [hf_A y hyA]
      · simp only [hyA, ite_false]
        by_cases hyBk : y ∈ idxBall i (R k)
        · linarith [hf_Bk y hyBk]
        · by_cases hyB0 : y ∈ idxBall i (R 0)
          · have hex : ∃ m : ℕ, m ≤ k ∧ y ∈ idxBall i (R (k - m)) :=
              ⟨k, le_rfl, by simpa using hyB0⟩
            let m := Nat.find hex
            have hm_spec : m ≤ k ∧ y ∈ idxBall i (R (k - m)) := Nat.find_spec hex
            have hm_pos : 1 ≤ m := by
              by_contra hm0
              have hm0' : m = 0 := by omega
              rw [hm0', Nat.sub_zero] at hm_spec; exact hyBk hm_spec.2
            have hprev : y ∉ idxBall i (R (k - (m - 1))) := fun hmem ↦
              Nat.find_min hex (by omega) ⟨by omega, hmem⟩
            have hsingle : (θ ^ m)⁻¹ ≤ ∑ ℓ ∈ Finset.range k,
                if y ∉ idxBall i (R (k - ℓ)) then (θ ^ (ℓ + 1))⁻¹ else 0 := by
              have hle := Finset.single_le_sum (f := fun ℓ ↦
                  if y ∉ idxBall i (R (k - ℓ)) then (θ ^ (ℓ + 1))⁻¹ else 0)
                (fun _ _ ↦ by split_ifs <;> positivity)
                (Finset.mem_range.mpr (by omega : m - 1 < k))
              simp only [hprev, not_false_eq_true, ite_true, show m - 1 + 1 = m by omega] at hle
              exact hle
            linarith [hf_shell m hm_pos hm_spec.1 y hm_spec.2]
          · simp only [hyB0, not_false_eq_true, ite_true]; linarith [hf_glob y]
    have hsum_le :
        (∑ y : Fin N, P y * (if y ∈ A then (1 / 2 : ℝ) else 0)) -
          (∑ ℓ ∈ Finset.range k,
            (θ ^ (ℓ + 1))⁻¹ * ∑ y ∈ Finset.univ \ idxBall i (R (k - ℓ)), P y) -
          (θ ^ k)⁻¹ * (∑ y ∈ Finset.univ \ idxBall i (R 0), P y) ≤
        (dysonProp B h (t k) j *ᵥ f) x := by
      have hlhs : ∑ y : Fin N, P y *
            ((if y ∈ A then (1 / 2 : ℝ) else 0) -
              (∑ ℓ ∈ Finset.range k,
                if y ∉ idxBall i (R (k - ℓ)) then (θ ^ (ℓ + 1))⁻¹ else 0) -
              (if y ∉ idxBall i (R 0) then (θ ^ k)⁻¹ else 0)) =
          (∑ y : Fin N, P y * (if y ∈ A then (1 / 2 : ℝ) else 0)) -
            (∑ ℓ ∈ Finset.range k,
              (θ ^ (ℓ + 1))⁻¹ * ∑ y ∈ Finset.univ \ idxBall i (R (k - ℓ)), P y) -
            (θ ^ k)⁻¹ * (∑ y ∈ Finset.univ \ idxBall i (R 0), P y) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        · congr 1
          calc ∑ y : Fin N, P y * (∑ ℓ ∈ Finset.range k,
                  (if y ∉ idxBall i (R (k - ℓ)) then (θ ^ (ℓ + 1))⁻¹ else 0))
              = ∑ ℓ ∈ Finset.range k, ∑ y : Fin N,
                  P y * (if y ∉ idxBall i (R (k - ℓ)) then (θ ^ (ℓ + 1))⁻¹ else 0) := by
                simp_rw [Finset.mul_sum]; exact Finset.sum_comm
            _ = ∑ ℓ ∈ Finset.range k,
                  (θ ^ (ℓ + 1))⁻¹ * ∑ y ∈ Finset.univ \ idxBall i (R (k - ℓ)), P y := by
                refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
                rw [Finset.mul_sum, Finset.sdiff_eq_filter, Finset.sum_filter]
                exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
        · rw [Finset.mul_sum, Finset.sdiff_eq_filter, Finset.sum_filter]
          exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
      rw [← hlhs]
      exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hpt y) (hP_nn y)
    have hpos_term : δ₀ / 2 ≤ ∑ y : Fin N, P y * (if y ∈ A then (1 / 2 : ℝ) else 0) := by
      have hp := hpos k hk j hj1 hj2 x hx
      have heq : ∑ y : Fin N, P y * (if y ∈ A then (1 / 2 : ℝ) else 0) =
          (1 / 2 : ℝ) * (dysonProp B h (t k) j *ᵥ (fun y ↦ if y ∈ A then 1 else 0)) x := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
      rw [heq]; linarith
    have hshells_le :
        (∑ ℓ ∈ Finset.range k,
            (θ ^ (ℓ + 1))⁻¹ * ∑ y ∈ Finset.univ \ idxBall i (R (k - ℓ)), P y) +
          (θ ^ k)⁻¹ * (∑ y ∈ Finset.univ \ idxBall i (R 0), P y) ≤ δ₀ / 16 := by
      have hr_pow : ∀ n : ℕ, (θ ^ n)⁻¹ * (C_t / (Γ / 2) ^ n) = C_t * r ^ n := fun n ↦ by
        dsimp only [r]; rw [one_div, mul_inv, mul_pow, inv_pow, div_eq_mul_inv]; ring
      have h1 : ∑ ℓ ∈ Finset.range k,
            (θ ^ (ℓ + 1))⁻¹ * ∑ y ∈ Finset.univ \ idxBall i (R (k - ℓ)), P y ≤
          ∑ ℓ ∈ Finset.range k, C_t * r ^ (ℓ + 1) :=
        Finset.sum_le_sum fun ℓ hℓ ↦
          (mul_le_mul_of_nonneg_left
            (hshell k hk ℓ (Finset.mem_range.mp hℓ).le j hj1 hj2 x hx)
            (by positivity)).trans_eq (hr_pow (ℓ + 1))
      have h2 : (θ ^ k)⁻¹ * (∑ y ∈ Finset.univ \ idxBall i (R 0), P y) ≤ C_t * r ^ (k + 1) := by
        have hsh0 : ∑ y ∈ Finset.univ \ idxBall i (R 0), P y ≤ C_t / (Γ / 2) ^ (k + 1) := by
          simpa only [P, R, Nat.sub_self] using hshell k hk k le_rfl j hj1 hj2 x hx
        have hθ_inv : (θ ^ k)⁻¹ ≤ (θ ^ (k + 1))⁻¹ := by
          rw [inv_le_inv₀ (by positivity) (by positivity), pow_succ]
          exact mul_le_of_le_one_right (by positivity) hθ_le
        exact ((mul_le_mul_of_nonneg_left hsh0 (by positivity)).trans
          (mul_le_mul_of_nonneg_right hθ_inv (by positivity))).trans_eq (hr_pow (k + 1))
      calc (∑ ℓ ∈ Finset.range k,
              (θ ^ (ℓ + 1))⁻¹ * ∑ y ∈ Finset.univ \ idxBall i (R (k - ℓ)), P y) +
            (θ ^ k)⁻¹ * (∑ y ∈ Finset.univ \ idxBall i (R 0), P y)
          ≤ (∑ ℓ ∈ Finset.range k, C_t * r ^ (ℓ + 1)) + C_t * r ^ (k + 1) := add_le_add h1 h2
        _ = C_t * ∑ ℓ ∈ Finset.range (k + 1), r ^ (ℓ + 1) := by
            rw [← Finset.sum_range_succ, ← Finset.mul_sum]
        _ ≤ C_t * (2 * r) := mul_le_mul_of_nonneg_left (hgeom k) hCt
        _ ≤ δ₀ / 16 := hshell_budget
    linarith
  have hind : ∀ k ≤ M, ∀ r ≤ k, ∀ j, t r ≤ j → j ≤ J → ∀ x ∈ idxBall i (R r),
      (oscBounds i R t u U_max δ₀ r).1 ≤ u j x ∧ u j x ≤ (oscBounds i R t u U_max δ₀ r).2 := by
    intro k hkM
    induction k with
    | zero =>
      intro r hr j _ _ x _
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
      simp only [oscBounds]; exact abs_le.mp (dysonProp_abs_le hh hB_nn 0 j hu₀ x)
    | succ k ih =>
      have hk_lt : k < M := Nat.lt_of_succ_le hkM
      have ih' := ih hk_lt.le
      intro r hr j hj1 hj2 x hx
      by_cases hrk : r ≤ k
      · exact ih' r hrk j hj1 hj2 x hx
      · obtain rfl : r = k + 1 := by omega
        have hjk : t k ≤ j := (ht_mono k hk_lt).trans hj1
        have hprev := ih' k le_rfl j hjk hj2 x (idxBall_mono i (hR_mono (Nat.le_succ k) hkM) hx)
        let lo := (oscBounds i R t u U_max δ₀ k).1
        let hi := (oscBounds i R t u U_max δ₀ k).2
        let Ak := 2 * U_max * θ ^ k
        by_cases hU0 : U_max = 0
        · have h0 : u j x = 0 :=
            abs_nonpos_iff.mp (hU0 ▸ dysonProp_abs_le hh hB_nn 0 j hu₀ x)
          have hbw := oscBounds_nested_and_width i R t u hU hδ₁ (k + 1)
          have hmn := oscBounds_mono_le i R t u hU hδ₁ (Nat.zero_le (k + 1))
          have h0_lo : (oscBounds i R t u U_max δ₀ 0).1 = 0 := by simp [oscBounds, hU0]
          have h0_hi : (oscBounds i R t u U_max δ₀ 0).2 = 0 := by simp [oscBounds, hU0]
          rw [h0_lo, h0_hi, hU0] at hmn
          rw [hU0] at hbw
          have hlo0 : (oscBounds i R t u 0 δ₀ (k + 1)).1 = 0 := by
            linarith only [hmn.1, hmn.2, hbw.1]
          have hhi0 : (oscBounds i R t u 0 δ₀ (k + 1)).2 = 0 := by
            linarith only [hmn.1, hmn.2, hbw.1]
          rw [hU0, hlo0, hhi0, h0]
          exact ⟨le_rfl, le_rfl⟩
        · have hU_pos : 0 < U_max := lt_of_le_of_ne hU (Ne.symm hU0)
          have hAk_pos : 0 < Ak := by dsimp only [Ak]; positivity
          have hsemigrp : u j = dysonProp B h (t k) j *ᵥ u (t k) := by
            dsimp only [u]; rw [Matrix.mulVec_mulVec, dysonProp_comp B h (Nat.zero_le (t k)) hjk]
          have htkJ : t k ≤ J := (ht_le hk_lt.le le_rfl).trans_eq htM
          have hpow_sh : ∀ ℓ ≤ k, 2 * U_max * θ ^ (k - ℓ) = (θ ^ ℓ)⁻¹ * Ak := fun ℓ hℓk ↦ by
            dsimp only [Ak]
            have hpow : θ ^ k = θ ^ (k - ℓ) * θ ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel hℓk]
            have hne : θ ^ ℓ ≠ 0 := pow_ne_zero _ hθ_pos.ne'
            calc 2 * U_max * θ ^ (k - ℓ) = (θ ^ ℓ)⁻¹ * (θ ^ ℓ) * (2 * U_max * θ ^ (k - ℓ)) := by
                  rw [inv_mul_cancel₀ hne, one_mul]
              _ = (θ ^ ℓ)⁻¹ * (2 * U_max * (θ ^ (k - ℓ) * θ ^ ℓ)) := by ring
              _ = (θ ^ ℓ)⁻¹ * (2 * U_max * θ ^ k) := by rw [hpow]
          have hpow_glob : 2 * U_max = (θ ^ k)⁻¹ * Ak := by
            dsimp only [Ak]
            have hne : θ ^ k ≠ 0 := pow_ne_zero _ hθ_pos.ne'
            calc 2 * U_max = (θ ^ k)⁻¹ * (θ ^ k) * (2 * U_max) := by
                  rw [inv_mul_cancel₀ hne, one_mul]
              _ = (θ ^ k)⁻¹ * (2 * U_max * θ ^ k) := by ring
          have hlin_aff : ∀ a b : ℝ,
              (dysonProp B h (t k) j *ᵥ (fun y ↦ (a * u (t k) y + b) / Ak)) x =
                (a * u j x + b) / Ak := fun a b ↦ by
            rw [hsemigrp]
            calc (dysonProp B h (t k) j *ᵥ (fun y ↦ (a * u (t k) y + b) / Ak)) x
                = ∑ y : Fin N, dysonProp B h (t k) j x y * ((a * u (t k) y + b) * Ak⁻¹) := by
                  simp_rw [div_eq_mul_inv]; rfl
              _ = (a * (∑ y : Fin N, dysonProp B h (t k) j x y * u (t k) y) +
                    (∑ y : Fin N, dysonProp B h (t k) j x y) * b) * Ak⁻¹ := by
                  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ = (a * (dysonProp B h (t k) j *ᵥ u (t k)) x + b) / Ak := by
                  rw [dysonProp_row_sum, one_mul, div_eq_mul_inv]; rfl
          simp only [oscBounds]
          split_ifs with h1 h2
          · exact hprev
          · refine ⟨?_, hprev.2⟩
            have hc := hcore k hk_lt j hj1 hj2 x hx (fun y ↦ (1 * u (t k) y + (-lo)) / Ak)
              (fun y hy ↦ div_nonneg (by linarith [(ih' k le_rfl (t k) le_rfl htkJ y hy).1])
                hAk_pos.le)
              (fun y hy ↦ by
                simp only [oscHalfSet, h2, ite_true] at hy
                rw [le_div_iff₀ hAk_pos]; linarith [(Finset.mem_filter.mp hy).2])
              (fun ℓ _ hℓk y hy ↦ by
                have htk := ih' (k - ℓ) (Nat.sub_le k ℓ) (t k) (ht_le (Nat.sub_le k ℓ) hk_lt.le)
                  htkJ y hy
                have hmono := oscBounds_mono_le i R t u hU hδ₁ (Nat.sub_le k ℓ)
                have hw := (oscBounds_nested_and_width i R t u hU hδ₁ (k - ℓ)).2.1
                have hlo_le := (oscBounds_nested_and_width i R t u hU hδ₁ k).1.trans hmono.2
                rw [le_div_iff₀ hAk_pos]; linarith [hpow_sh ℓ hℓk])
              (fun y ↦ by
                have hglob : -U_max ≤ u (t k) y :=
                  (abs_le.mp (dysonProp_abs_le hh hB_nn 0 (t k) hu₀ y)).1
                have hlo_le : lo ≤ U_max := by
                  simpa only [oscBounds] using
                    (oscBounds_nested_and_width i R t u hU hδ₁ k).1.trans
                      (oscBounds_mono_le i R t u hU hδ₁ (Nat.zero_le k)).2
                rw [le_div_iff₀ hAk_pos]; linarith [hpow_glob])
            rw [hlin_aff 1 (-lo), le_div_iff₀ hAk_pos] at hc; linarith
          · refine ⟨hprev.1, le_min hprev.2 ?_⟩
            have hc := hcore k hk_lt j hj1 hj2 x hx (fun y ↦ ((-1) * u (t k) y + (lo + Ak)) / Ak)
              (fun y hy ↦ div_nonneg (by
                have htk := (ih' k le_rfl (t k) le_rfl htkJ y hy).2
                have hwk := (oscBounds_nested_and_width i R t u hU hδ₁ k).2.1
                linarith) hAk_pos.le)
              (fun y hy ↦ by
                simp only [oscHalfSet, h2, ite_false] at hy
                rw [le_div_iff₀ hAk_pos]; linarith [(Finset.mem_filter.mp hy).2])
              (fun ℓ _ hℓk y hy ↦ by
                have htk := ih' (k - ℓ) (Nat.sub_le k ℓ) (t k) (ht_le (Nat.sub_le k ℓ) hk_lt.le)
                  htkJ y hy
                have hmono := oscBounds_mono_le i R t u hU hδ₁ (Nat.sub_le k ℓ)
                have hw := (oscBounds_nested_and_width i R t u hU hδ₁ (k - ℓ)).2.1
                rw [le_div_iff₀ hAk_pos]; linarith [hpow_sh ℓ hℓk])
              (fun y ↦ by
                have hglob : u (t k) y ≤ U_max :=
                  (abs_le.mp (dysonProp_abs_le hh hB_nn 0 (t k) hu₀ y)).2
                have hlo_ge : -U_max ≤ lo := by
                  simpa only [oscBounds] using
                    (oscBounds_mono_le i R t u hU hδ₁ (Nat.zero_le k)).1
                rw [le_div_iff₀ hAk_pos]; linarith [hpow_glob])
            rw [hlin_aff (-1) (lo + Ak), le_div_iff₀ hAk_pos] at hc; linarith
  intro x hx y hy
  have hRM : R M = R_min' := by simp [R]
  have hx' := hind M le_rfl M le_rfl J htM.le le_rfl x (hRM ▸ hx)
  have hy' := hind M le_rfl M le_rfl J htM.le le_rfl y (hRM ▸ hy)
  have hwM := (oscBounds_nested_and_width i R t u hU hδ₁ M).2.1
  rw [abs_le]; constructor <;> linarith

end ProbabilityTheory

module

import Mathlib.Tactic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Probability.MatrixSampling.RademacherMatrix
import PaperLib.Probability.Concentration.MatrixBernstein.Expectation

public section

namespace PaperLib.Probability.Concentration.KhintchineKikuchi

open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-!
# Finite Matrix Khintchine Inequality and Kikuchi Graph Spectral/Degree Bounds

This module formalizes:
1. Finite matrix Khintchine inequalities (expected operator norm, `L^p` moments, and subgaussian
   tails) for Rademacher sums of finite real symmetric matrices.
2. Kikuchi graphs over `𝔽₂^m` at level `ℓ` for a finite set `F ⊆ 𝔽₂^m`, including degree bounds,
   exact edge counting for even-weight sets, fiber average-degree bounds, the Kikuchi
   quadratic-form identity, and the resulting Rademacher spectral norm bound.
-/

/-! ## Section 1: Finite Rademacher Expectation and Matrix Khintchine Inequality -/

section MatrixKhintchine

/-- Uniform expectation over Rademacher sign vectors `ε : ι → ℤˣ`. -/
noncomputable def rademacherExpect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℤˣ) → ℝ) : ℝ :=
  (Fintype.card (ι → ℤˣ) : ℝ)⁻¹ * ∑ ε : ι → ℤˣ, f ε

lemma rademacherExpect_def {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℤˣ) → ℝ) :
    rademacherExpect f = (Fintype.card (ι → ℤˣ) : ℝ)⁻¹ * ∑ ε : ι → ℤˣ, f ε := by
  rfl

@[simp]
lemma rademacherExpect_const {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) :
    rademacherExpect (fun _ : ι → ℤˣ => c) = c := by
  have hpos : (Fintype.card (ι → ℤˣ) : ℝ) ≠ 0 := by positivity
  simp [rademacherExpect]

lemma rademacherExpect_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → ℤˣ) → ℝ}
    (hf : ∀ ε, 0 ≤ f ε) : 0 ≤ rademacherExpect f := by
  unfold rademacherExpect
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ε _ => hf ε)

lemma rademacherExpect_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {f g : (ι → ℤˣ) → ℝ}
    (hfg : ∀ ε, f ε ≤ g ε) : rademacherExpect f ≤ rademacherExpect g := by
  unfold rademacherExpect
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ => hfg ε) (by positivity)

lemma rademacherExpect_add {ι : Type*} [Fintype ι] [DecidableEq ι] (f g : (ι → ℤˣ) → ℝ) :
    rademacherExpect (fun ε => f ε + g ε) = rademacherExpect f + rademacherExpect g := by
  simp [rademacherExpect, Finset.sum_add_distrib, mul_add]

lemma rademacherExpect_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (f : (ι → ℤˣ) → ℝ) :
    rademacherExpect (fun ε => c * f ε) = c * rademacherExpect f := by
  simp [rademacherExpect, ← Finset.mul_sum]
  ring

/-- Jensen's inequality for the exponential function under finite Rademacher expectation. -/
lemma exp_rademacherExpect_le {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℤˣ) → ℝ) :
    Real.exp (rademacherExpect f) ≤ rademacherExpect (fun ε => Real.exp (f ε)) := by
  set m := rademacherExpect f with hm
  have h1 : ∀ ε : ι → ℤˣ, Real.exp m * (f ε - m + 1) ≤ Real.exp (f ε) := by
    intro ε
    calc
      Real.exp m * (f ε - m + 1) ≤ Real.exp m * Real.exp (f ε - m) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f ε - m)) (Real.exp_pos m).le
      _ = Real.exp (m + (f ε - m)) := (Real.exp_add m (f ε - m)).symm
      _ = Real.exp (f ε) := by congr 1; ring
  have h2 := rademacherExpect_mono h1
  have h3 : rademacherExpect (fun ε => Real.exp m * (f ε - m + 1)) = Real.exp m := by
    rw [rademacherExpect_smul]
    have hrewrite : (fun ε => f ε - m + 1) = (fun ε => f ε + (1 - m)) :=
      funext fun ε => by ring
    rw [hrewrite, rademacherExpect_add, rademacherExpect_const, ← hm]
    ring
  rw [h3] at h2
  exact h2

/-- For a real symmetric matrix `M` and `t ≥ 0`, the trace of `exp (t • M)` is bounded by
`card n * exp (t * ‖M‖)`. -/
lemma trace_exp_smul_le_card_mul_exp {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (_hM : M.IsSymm) {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (t • M)).trace ≤ (Fintype.card n : ℝ) * Real.exp (t * ‖M‖) := by
  by_cases hn : IsEmpty n
  · simp [Matrix.trace]
  have : Nonempty n := not_isEmpty_iff.mp hn
  have hdiag : ∀ (B : Matrix n n ℝ) (i : n), B i i ≤ ‖B‖ := by
    intro B i
    let e : EuclideanSpace ℝ n := EuclideanSpace.single i (1 : ℝ)
    have he : ‖e‖ = 1 := by
      simp [e]
    have h1 : B i i = (Matrix.toEuclideanLin B e) i := by
      simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
    calc B i i ≤ ‖(Matrix.toEuclideanLin B e) i‖ := by rw [h1]; exact le_abs_self _
      _ ≤ ‖Matrix.toEuclideanLin B e‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ * ‖e‖ :=
          ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin B).toContinuousLinearMap e
      _ = ‖B‖ := by rw [he, mul_one]; rfl
  have hnorm : ‖NormedSpace.exp (t • M)‖ ≤ Real.exp (t * ‖M‖) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    have hsum_rhs : Summable (fun k : ℕ => (t * ‖M‖) ^ k / (k.factorial : ℝ)) :=
      Real.summable_pow_div_factorial (t * ‖M‖)
    have hle : ∀ k : ℕ, ‖(k.factorial : ℝ)⁻¹ • (t • M) ^ k‖ ≤ (t * ‖M‖) ^ k / (k.factorial : ℝ)
        := by
      intro k
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
      gcongr
      cases k with
      | zero =>
        simp only [pow_zero]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
      | succ k =>
        calc ‖(t • M) ^ (k + 1)‖ ≤ ‖t • M‖ ^ (k + 1) := norm_pow_le' (t • M) (Nat.succ_pos k)
          _ = (t * ‖M‖) ^ (k + 1) := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    have hsum_lhs : Summable (fun k : ℕ => ‖(k.factorial : ℝ)⁻¹ • (t • M) ^ k‖) :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _) hle hsum_rhs
    have htsum_le : ∑' k : ℕ, (t * ‖M‖) ^ k / (k.factorial : ℝ) ≤ Real.exp (t * ‖M‖) :=
      le_of_tendsto hsum_rhs.hasSum.tendsto_sum_nat <| Filter.Eventually.of_forall fun N =>
        Real.sum_le_exp_of_nonneg (mul_nonneg ht (norm_nonneg M)) N
    exact ((norm_tsum_le_tsum_norm hsum_lhs).trans
      (Summable.tsum_le_tsum hle hsum_lhs hsum_rhs)).trans htsum_le
  calc (NormedSpace.exp (t • M)).trace
      = ∑ i : n, (NormedSpace.exp (t • M)) i i := rfl
    _ ≤ ∑ _i : n, ‖NormedSpace.exp (t • M)‖ := Finset.sum_le_sum fun i _ => hdiag _ i
    _ = (Fintype.card n : ℝ) * ‖NormedSpace.exp (t • M)‖ := by simp
    _ ≤ (Fintype.card n : ℝ) * Real.exp (t * ‖M‖) := by gcongr

/-- Exponential moment bound for the operator norm of a finite Rademacher matrix sum. -/
lemma expect_exp_mul_l2OpNorm_rademacher_sum_le {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Nonempty n] (A : ι → Matrix n n ℝ) (hA : ∀ i, (A i).IsSymm)
    (θ : ℝ) (_hθ : 0 ≤ θ) :
    rademacherExpect (fun ε : ι → ℤˣ => Real.exp (θ * ‖∑ i, (ε i : ℝ) • A i‖)) ≤
      2 * (Fintype.card n : ℝ) * Real.exp (θ ^ 2 / 2 * ‖∑ i, (A i) ^ 2‖) := by
  have hS : ∀ ε : ι → ℤˣ, (∑ i, (ε i : ℝ) • A i).IsSymm := by
    intro ε
    ext a b
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsym : A i b a = A i a b := congr_fun (congr_fun (hA i) a) b
    rw [hsym]
  have hpt : ∀ ε : ι → ℤˣ,
      Real.exp (θ * ‖∑ i, (ε i : ℝ) • A i‖) ≤
        (NormedSpace.exp (θ • ∑ i, (ε i : ℝ) • A i)).trace +
        (NormedSpace.exp ((-θ) • ∑ i, (ε i : ℝ) • A i)).trace := by
    intro ε
    have h := (hS ε).exp_mul_l2_opNorm_le_trace_exp_add θ
    simpa [smul_neg, neg_smul] using h
  have h1 :
      rademacherExpect (fun ε : ι → ℤˣ => (NormedSpace.exp (θ • ∑ i, (ε i : ℝ) • A i)).trace) ≤
        (NormedSpace.exp ((θ ^ 2 / 2 : ℝ) • ∑ i, (A i) ^ 2)).trace := by
    simpa [rademacherExpect, Finset.expect_eq_sum_div_card, div_eq_inv_mul] using
      Matrix.expect_trace_exp_rademacher_sum_le hA θ
  have h2 :
      rademacherExpect (fun ε : ι → ℤˣ => (NormedSpace.exp ((-θ) • ∑ i, (ε i : ℝ) • A i)).trace) ≤
        (NormedSpace.exp ((θ ^ 2 / 2 : ℝ) • ∑ i, (A i) ^ 2)).trace := by
    simpa [rademacherExpect, Finset.expect_eq_sum_div_card, div_eq_inv_mul, neg_sq] using
      Matrix.expect_trace_exp_rademacher_sum_le hA (-θ)
  have hV : (∑ i, (A i) ^ 2).IsSymm := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.sum_apply, sq, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
    have h1 : A i b c = A i c b := congr_fun (congr_fun (hA i) c) b
    have h2 : A i c a = A i a c := congr_fun (congr_fun (hA i) a) c
    rw [h1, h2, mul_comm]
  have htr :
      (NormedSpace.exp ((θ ^ 2 / 2 : ℝ) • ∑ i, (A i) ^ 2)).trace ≤
        (Fintype.card n : ℝ) * Real.exp (θ ^ 2 / 2 * ‖∑ i, (A i) ^ 2‖) :=
    trace_exp_smul_le_card_mul_exp (∑ i, (A i) ^ 2) hV (by positivity)
  calc
    rademacherExpect (fun ε : ι → ℤˣ => Real.exp (θ * ‖∑ i, (ε i : ℝ) • A i‖))
        ≤ rademacherExpect (fun ε : ι → ℤˣ =>
            (NormedSpace.exp (θ • ∑ i, (ε i : ℝ) • A i)).trace +
            (NormedSpace.exp ((-θ) • ∑ i, (ε i : ℝ) • A i)).trace) :=
          rademacherExpect_mono hpt
    _ = rademacherExpect (fun ε : ι → ℤˣ => (NormedSpace.exp (θ • ∑ i, (ε i : ℝ) • A i)).trace) +
        rademacherExpect (fun ε : ι → ℤˣ => (NormedSpace.exp ((-θ) • ∑ i,
            (ε i : ℝ) • A i)).trace) :=
          rademacherExpect_add _ _
    _ ≤ (NormedSpace.exp ((θ ^ 2 / 2 : ℝ) • ∑ i, (A i) ^ 2)).trace +
        (NormedSpace.exp ((θ ^ 2 / 2 : ℝ) • ∑ i, (A i) ^ 2)).trace :=
          add_le_add h1 h2
    _ ≤ 2 * (Fintype.card n : ℝ) * Real.exp (θ ^ 2 / 2 * ‖∑ i, (A i) ^ 2‖) := by
          linarith

/-- Variational Laplace bound for the expected operator norm of a Rademacher matrix sum. -/
lemma rademacherExpect_l2OpNorm_sum_le_of_pos {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Nonempty n] (A : ι → Matrix n n ℝ) (hA : ∀ i, (A i).IsSymm)
    (θ : ℝ) (hθ : 0 < θ) :
    rademacherExpect (fun ε : ι → ℤˣ => ‖∑ i, (ε i : ℝ) • A i‖) ≤
      Real.log (2 * (Fintype.card n : ℝ)) / θ + θ * ‖∑ i, (A i) ^ 2‖ / 2 := by
  have hexp :
      Real.exp (θ * rademacherExpect (fun ε : ι → ℤˣ => ‖∑ i, (ε i : ℝ) • A i‖)) ≤
        2 * (Fintype.card n : ℝ) * Real.exp (θ ^ 2 / 2 * ‖∑ i, (A i) ^ 2‖) := by
    calc
      Real.exp (θ * rademacherExpect (fun ε : ι → ℤˣ => ‖∑ i, (ε i : ℝ) • A i‖))
          = Real.exp (rademacherExpect (fun ε : ι → ℤˣ => θ * ‖∑ i, (ε i : ℝ) • A i‖)) := by
            rw [rademacherExpect_smul]
      _ ≤ rademacherExpect (fun ε : ι → ℤˣ => Real.exp (θ * ‖∑ i, (ε i : ℝ) • A i‖)) :=
            exp_rademacherExpect_le _
      _ ≤ 2 * (Fintype.card n : ℝ) * Real.exp (θ ^ 2 / 2 * ‖∑ i, (A i) ^ 2‖) :=
            expect_exp_mul_l2OpNorm_rademacher_sum_le A hA θ hθ.le
  have hlog :
      θ * rademacherExpect (fun ε : ι → ℤˣ => ‖∑ i, (ε i : ℝ) • A i‖) ≤
        Real.log (2 * (Fintype.card n : ℝ)) + θ ^ 2 / 2 * ‖∑ i, (A i) ^ 2‖ := by
    have h1 := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    exact h1
  have hdiv :
      rademacherExpect (fun ε : ι → ℤˣ => ‖∑ i, (ε i : ℝ) • A i‖) ≤
        (Real.log (2 * (Fintype.card n : ℝ)) + θ ^ 2 / 2 * ‖∑ i, (A i) ^ 2‖) / θ :=
    (le_div_iff₀' hθ).2 hlog
  refine hdiv.trans_eq ?_
  have hθ0 : θ ≠ 0 := hθ.ne'
  field_simp [hθ0]

/-- If the sum of squares of real symmetric matrices vanishes, then every summand is zero. -/
lemma eq_zero_of_sum_sq_eq_zero {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℝ) (hA : ∀ i, (A i).IsSymm) (hsum : ∑ i, (A i) ^ 2 = 0) :
    ∀ i, A i = 0 := by
  intro i
  ext a b
  have h0 : (∑ j, (A j) ^ 2) a a = 0 := by
    rw [hsum]
    rfl
  simp only [Matrix.sum_apply, sq, Matrix.mul_apply] at h0
  have h1 : ∑ j : ι, ∑ c : n, (A j a c) ^ 2 = 0 := by
    rw [← h0]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
    have hsym : A j c a = A j a c := congr_fun (congr_fun (hA j) a) c
    rw [hsym, sq]
  have h2 : ∑ c : n, (A i a c) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Finset.sum_nonneg fun c _ => sq_nonneg _).mp h1 i (Finset.mem_univ i)
  have h3 : (A i a b) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun c _ => sq_nonneg _).mp h2 b (Finset.mem_univ b)
  simpa using h3

/-- **Finite Matrix Khintchine Inequality (Expected Operator Norm)**:
for finite real symmetric matrices `A i`, the expected `ℓ²`-operator norm of the Rademacher sum
`∑ i, ε_i • A_i` is bounded by `√(2 log (2 d)) · √‖∑ i, A_i^2‖`, where `d = card n`. -/
theorem matrix_khintchine_expect_l2OpNorm {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Nonempty n] (A : ι → Matrix n n ℝ) (hA : ∀ i, (A i).IsSymm) :
    rademacherExpect (fun ε : ι → ℤˣ => ‖∑ i, (ε i : ℝ) • A i‖) ≤
      Real.sqrt (2 * Real.log (2 * (Fintype.card n : ℝ))) * Real.sqrt ‖∑ i, (A i) ^ 2‖ := by
  by_cases hv : ‖∑ i, (A i) ^ 2‖ = 0
  · have hA0 : ∀ i, A i = 0 :=
      eq_zero_of_sum_sq_eq_zero A hA (norm_eq_zero.mp hv)
    have hzero : (fun ε : ι → ℤˣ => ‖∑ i, (ε i : ℝ) • A i‖) = fun _ => 0 := by
      ext ε
      simp [hA0]
    rw [hzero, rademacherExpect_const]
    positivity
  · have hv_pos : 0 < ‖∑ i, (A i) ^ 2‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    set v := ‖∑ i, (A i) ^ 2‖
    set L := Real.log (2 * (Fintype.card n : ℝ))
    have hcard : (1 : ℝ) ≤ Fintype.card n := by
      exact_mod_cast Fintype.card_pos (α := n)
    have hL_pos : 0 < L := Real.log_pos (by linarith)
    set θ := Real.sqrt (2 * L / v)
    have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (by positivity)
    calc
      rademacherExpect (fun ε : ι → ℤˣ => ‖∑ i, (ε i : ℝ) • A i‖)
          ≤ L / θ + θ * v / 2 :=
        rademacherExpect_l2OpNorm_sum_le_of_pos A hA θ hθ_pos
      _ = θ * v := by
        have hθ_sq : θ ^ 2 = 2 * L / v := Real.sq_sqrt (by positivity)
        have hL_eq : L = θ ^ 2 * v / 2 := by
          rw [hθ_sq]
          field_simp
        rw [hL_eq]
        field_simp
        ring
      _ = Real.sqrt (2 * L) * Real.sqrt v := by
        have hθ_div : θ = Real.sqrt (2 * L) / Real.sqrt v :=
          Real.sqrt_div (by positivity) v
        rw [hθ_div]
        calc
          Real.sqrt (2 * L) / Real.sqrt v * v
              = Real.sqrt (2 * L) / Real.sqrt v * (Real.sqrt v * Real.sqrt v) := by
                rw [Real.mul_self_sqrt (by positivity)]
          _ = Real.sqrt (2 * L) * Real.sqrt v := by
                have hv_sqrt_ne : Real.sqrt v ≠ 0 := by positivity
                field_simp

/-- **Finite Matrix Khintchine Inequality (`L^p` Operator Norm Moment)**:
for `p ≥ 1` and finite real symmetric matrices `A i`, the `L^p` norm of `‖∑ i, ε_i • A_i‖`
is bounded by `64 √(p + log d) · √‖∑ i, A_i^2‖`. -/
theorem matrix_khintchine_lp_l2OpNorm {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Nonempty n] (A : ι → Matrix n n ℝ) (hA : ∀ i, (A i).IsSymm)
    (p : ℝ) (hp : 1 ≤ p) :
    (rademacherExpect (fun ε : ι → ℤˣ => ‖∑ i, (ε i : ℝ) • A i‖ ^ p)) ^ (1 / p) ≤
      64 * Real.sqrt (p + Real.log (Fintype.card n : ℝ)) * Real.sqrt ‖∑ i, (A i) ^ 2‖ := by
  simpa [rademacherExpect, Finset.expect_eq_sum_div_card, div_eq_inv_mul] using
    Matrix.rademacher_lp_l2OpNorm_sum_le hA hp

/-- **Finite Matrix Khintchine Tail Bound**:
for finite real symmetric matrices `A i` with variance proxy `‖∑ i, A_i^2‖ ≤ σ^2`,
the probability that `‖∑ i, ε_i • A_i‖ ≥ t` is at most `2 d exp(-t^2 / (2 σ^2))`. -/
theorem matrix_khintchine_tail {ι n : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Nonempty n] (A : ι → Matrix n n ℝ) (hA : ∀ i, (A i).IsSymm)
    (σ : ℝ) (hσ : 0 < σ) (hV : ‖∑ i, (A i) ^ 2‖ ≤ σ ^ 2) (t : ℝ) (ht : 0 ≤ t) :
    rademacherExpect (fun ε : ι → ℤˣ => if t ≤ ‖∑ i, (ε i : ℝ) • A i‖ then (1 : ℝ) else 0) ≤
      2 * (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  set θ : ℝ := t / σ ^ 2
  have hθ : 0 ≤ θ := by positivity
  have hpt : ∀ ε : ι → ℤˣ,
      (if t ≤ ‖∑ i, (ε i : ℝ) • A i‖ then (1 : ℝ) else 0) ≤
        Real.exp (-θ * t) * Real.exp (θ * ‖∑ i, (ε i : ℝ) • A i‖) := by
    intro ε
    split_ifs with h
    · rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    · positivity
  calc rademacherExpect (fun ε : ι → ℤˣ => if t ≤ ‖∑ i, (ε i : ℝ) • A i‖ then (1 : ℝ) else 0)
      ≤ rademacherExpect (fun ε : ι → ℤˣ =>
          Real.exp (-θ * t) * Real.exp (θ * ‖∑ i, (ε i : ℝ) • A i‖)) :=
        rademacherExpect_mono hpt
    _ = Real.exp (-θ * t) *
          rademacherExpect (fun ε : ι → ℤˣ => Real.exp (θ * ‖∑ i, (ε i : ℝ) • A i‖)) :=
        rademacherExpect_smul _ _
    _ ≤ Real.exp (-θ * t) *
          (2 * (Fintype.card n : ℝ) * Real.exp (θ ^ 2 / 2 * ‖∑ i, (A i) ^ 2‖)) := by
        gcongr
        exact expect_exp_mul_l2OpNorm_rademacher_sum_le A hA θ hθ
    _ ≤ Real.exp (-θ * t) *
          (2 * (Fintype.card n : ℝ) * Real.exp (θ ^ 2 / 2 * σ ^ 2)) := by
        gcongr
    _ = 2 * (Fintype.card n : ℝ) * Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        have hσ0 : σ ≠ 0 := ne_of_gt hσ
        dsimp only [θ]
        field_simp
        ring

end MatrixKhintchine

/-! ## Section 2: Binary Vectors and Kikuchi Graph Definitions -/

section KikuchiDefs

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Support of a binary vector `v : m → ZMod 2`. -/
def supp (v : m → ZMod 2) : Finset m :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- Hamming weight of a binary vector `v : m → ZMod 2`. -/
def hammingWeight (v : m → ZMod 2) : ℕ :=
  (supp v).card

omit [DecidableEq m] in
@[simp]
lemma mem_supp_iff {v : m → ZMod 2} {i : m} : i ∈ supp v ↔ v i ≠ 0 := by
  simp [supp]

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

omit [Fintype m] [DecidableEq m] in
lemma vec_add_self (u : m → ZMod 2) : u + u = 0 := by
  funext i
  exact zmod2_add_self (u i)

omit [Fintype m] [DecidableEq m] in
lemma vec_add_cancel_left (u v : m → ZMod 2) : u + (u + v) = v := by
  rw [← add_assoc, vec_add_self, zero_add]

omit [Fintype m] [DecidableEq m] in
lemma vec_add_cancel_right (u v : m → ZMod 2) : u + v + v = u := by
  rw [add_assoc, vec_add_self, add_zero]

lemma supp_add (u v : m → ZMod 2) :
    supp (u + v) = symmDiff (supp u) (supp v) := by
  ext i
  simp only [Finset.mem_symmDiff, mem_supp_iff, Pi.add_apply, ne_eq, not_not,
    ← ZMod.val_eq_zero, ZMod.val_add]
  have hu := ZMod.val_lt (u i)
  have hv := ZMod.val_lt (v i)
  omega

omit [DecidableEq m] in
@[simp]
lemma hammingWeight_eq_zero_iff (v : m → ZMod 2) :
    hammingWeight v = 0 ↔ v = 0 := by
  simp [hammingWeight, supp, Finset.filter_eq_empty_iff, funext_iff]

/-- Characterization of when adding `c` preserves the Hamming weight of `u`. -/
lemma hammingWeight_add_eq_iff (u c : m → ZMod 2) :
    hammingWeight (u + c) = hammingWeight u ↔ 2 * (supp u ∩ supp c).card = hammingWeight c := by
  simp only [hammingWeight, supp_add]
  have h1 : (symmDiff (supp u) (supp c)).card =
      (supp u \ supp c).card + (supp c \ supp u).card := by
    rw [symmDiff_def]
    exact Finset.card_union_of_disjoint disjoint_sdiff_sdiff
  have h2 := Finset.card_sdiff_add_card_inter (supp u) (supp c)
  have h3 := Finset.card_sdiff_add_card_inter (supp c) (supp u)
  rw [Finset.inter_comm] at h3
  omega

end KikuchiDefs

/-- Vertices of the level-`ℓ` Kikuchi graph over `𝔽₂^m`: binary vectors of Hamming weight `ℓ`. -/
abbrev KikuchiVertex (m : Type*) [Fintype m] (ℓ : ℕ) :=
  { u : m → ZMod 2 // hammingWeight u = ℓ }

section KikuchiVertexDefs

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The number of level-`ℓ` Kikuchi vertices over `𝔽₂^m` is `choose (card m) ℓ`. -/
lemma card_kikuchiVertex (ℓ : ℕ) :
    Fintype.card (KikuchiVertex m ℓ) = Nat.choose (Fintype.card m) ℓ := by
  let e : KikuchiVertex m ℓ ≃ (Finset.powersetCard ℓ (Finset.univ : Finset m)) :=
    { toFun := fun u => ⟨supp u.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, u.2⟩⟩
      invFun := fun S => ⟨fun i => if i ∈ S.1 then 1 else 0, by
        have hsupp : supp (fun i => if i ∈ S.1 then (1 : ZMod 2) else 0) = S.1 := by
          ext i
          simp [mem_supp_iff]
        rw [hammingWeight, hsupp]
        exact (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun u => by
        ext i
        change (if i ∈ supp u.1 then (1 : ZMod 2) else 0) = u.1 i
        simp only [mem_supp_iff]
        have hx : u.1 i = 0 ∨ u.1 i = 1 := by
          rcases u.1 i with ⟨v, hv⟩
          interval_cases v
          · left; rfl
          · right; rfl
        rcases hx with h | h <;> simp [h]
      right_inv := fun S => by
        ext i
        simp [mem_supp_iff] }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

omit [DecidableEq m] in
lemma nonempty_kikuchiVertex_iff (ℓ : ℕ) :
    Nonempty (KikuchiVertex m ℓ) ↔ ℓ ≤ Fintype.card m := by
  classical
  rw [← Fintype.card_pos_iff, card_kikuchiVertex]
  constructor
  · intro h
    by_contra hle
    have h0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle)
    omega
  · exact Nat.choose_pos

/-- Adjacency relation of the level-`ℓ` Kikuchi graph for `F ⊆ 𝔽₂^m`:
`u` and `v` are adjacent if `u + v ∈ F` and `u + v ≠ 0`. -/
@[expose]
def kikuchiAdj (F : Finset (m → ZMod 2)) (ℓ : ℕ) (u v : KikuchiVertex m ℓ) : Prop :=
  u.1 + v.1 ∈ F ∧ u.1 + v.1 ≠ 0

instance kikuchiAdjDecidable (F : Finset (m → ZMod 2)) (ℓ : ℕ)
    (u v : KikuchiVertex m ℓ) : Decidable (kikuchiAdj F ℓ u v) :=
  inferInstanceAs (Decidable (u.1 + v.1 ∈ F ∧ u.1 + v.1 ≠ 0))

omit [DecidableEq m] in
lemma kikuchiAdj_symm {F : Finset (m → ZMod 2)} {ℓ : ℕ} {u v : KikuchiVertex m ℓ} :
    kikuchiAdj F ℓ u v ↔ kikuchiAdj F ℓ v u := by
  simp [kikuchiAdj, add_comm]

omit [DecidableEq m] in
@[simp]
lemma kikuchiAdj_irrefl {F : Finset (m → ZMod 2)} {ℓ : ℕ} (u : KikuchiVertex m ℓ) :
    ¬ kikuchiAdj F ℓ u u := by
  simp [kikuchiAdj, vec_add_self]

/-- Degree of a vertex `u` in the level-`ℓ` Kikuchi graph for `F`. -/
def kikuchiDegree (F : Finset (m → ZMod 2)) (ℓ : ℕ) (u : KikuchiVertex m ℓ) : ℕ :=
  (F.filter (fun c => c ≠ 0 ∧ hammingWeight (u.1 + c) = ℓ)).card

end KikuchiVertexDefs

/-- Number of ordered edges labeled by `c` in the level-`ℓ` Kikuchi graph. -/
def kikuchiEdgeCount (m : Type*) [Fintype m] [DecidableEq m] (ℓ : ℕ) (c : m → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun u : KikuchiVertex m ℓ => hammingWeight (u.1 + c) = ℓ)).card

/-! ## Section 3: Kikuchi Degree Bounds, Edge Counting, and Fiber Average-Degree Bounds -/

section KikuchiDegree

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The degree of `u` equals the number of Kikuchi neighbors of `u`. -/
lemma kikuchiDegree_eq_card_neighbors (F : Finset (m → ZMod 2)) (ℓ : ℕ)
    (u : KikuchiVertex m ℓ) :
    kikuchiDegree F ℓ u = (Finset.univ.filter (fun v : KikuchiVertex m ℓ =>
      kikuchiAdj F ℓ u v)).card := by
  unfold kikuchiDegree
  refine Finset.card_bij (fun c hc => ⟨u.1 + c, (Finset.mem_filter.mp hc).2.2⟩) ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [kikuchiAdj, vec_add_cancel_left]
    exact ⟨hc.1, hc.2.1⟩
  · intro c₁ _ c₂ _ h
    exact add_left_cancel (congrArg Subtype.val h)
  · intro v hv
    rw [Finset.mem_filter] at hv
    have hv' : u.1 + v.1 ∈ F ∧ u.1 + v.1 ≠ 0 := hv.2
    refine ⟨u.1 + v.1, ?_, Subtype.ext (vec_add_cancel_left u.1 v.1)⟩
    rw [Finset.mem_filter, vec_add_cancel_left]
    exact ⟨hv'.1, hv'.2, v.2⟩

omit [DecidableEq m] in
/-- Trivial degree upper bound: every vertex has degree at most `F.card`. -/
lemma kikuchiDegree_le_card (F : Finset (m → ZMod 2)) (ℓ : ℕ) (u : KikuchiVertex m ℓ) :
    kikuchiDegree F ℓ u ≤ F.card := by
  exact Finset.card_filter_le _ _

/-- Double-counting identity for the sum of degrees in the level-`ℓ` Kikuchi graph. -/
lemma sum_kikuchiDegree_eq_sum_edgeCount (F : Finset (m → ZMod 2)) (ℓ : ℕ) :
    ∑ u : KikuchiVertex m ℓ, kikuchiDegree F ℓ u =
      ∑ c ∈ F.filter (· ≠ 0), kikuchiEdgeCount m ℓ c := by
  simp only [kikuchiDegree, kikuchiEdgeCount, ← Finset.filter_filter, Finset.card_filter]
  rw [Finset.sum_comm]

/-- **Exact Kikuchi Edge Count for Even-Weight Vectors**:
if `c : m → ZMod 2` has Hamming weight `2 * r` with `r ≤ ℓ`, then the number of level-`ℓ`
vertices incident to an edge labeled `c` is `choose (2 r) r * choose (card m - 2 r) (ℓ - r)`. -/
theorem kikuchiEdgeCount_of_even_weight (ℓ r : ℕ) (c : m → ZMod 2)
    (hc : hammingWeight c = 2 * r) (hr : r ≤ ℓ) :
    kikuchiEdgeCount m ℓ c =
      Nat.choose (2 * r) r * Nat.choose (Fintype.card m - 2 * r) (ℓ - r) := by
  have hcard :
      ((supp c).powersetCard r ×ˢ (supp c)ᶜ.powersetCard (ℓ - r)).card =
        Nat.choose (2 * r) r * Nat.choose (Fintype.card m - 2 * r) (ℓ - r) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_compl]
    have hsc : (supp c).card = 2 * r := hc
    rw [hsc]
  rw [← hcard, kikuchiEdgeCount]
  refine Finset.card_bij
    (fun (u : KikuchiVertex m ℓ) _ => (supp u.1 ∩ supp c, supp u.1 \ supp c)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hadd : hammingWeight (u.1 + c) = hammingWeight u.1 := by rw [hu, u.2]
    have hinter : (supp u.1 ∩ supp c).card = r := by
      have h := (hammingWeight_add_eq_iff u.1 c).mp hadd
      rw [hc] at h
      omega
    have hsdiff : (supp u.1 \ supp c).card = ℓ - r := by
      have h := Finset.card_sdiff_add_card_inter (supp u.1) (supp c)
      have hu' : (supp u.1).card = ℓ := u.2
      omega
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hinter⟩
    · refine Finset.mem_powersetCard.mpr ⟨?_, hsdiff⟩
      intro x hx
      rw [Finset.mem_compl]
      exact (Finset.mem_sdiff.mp hx).2
  · intro u₁ _ u₂ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨h₁, h₂⟩
    have hsupp : supp u₁.1 = supp u₂.1 := by
      ext x
      by_cases hx : x ∈ supp c
      · have h1 : x ∈ supp u₁.1 ∩ supp c ↔ x ∈ supp u₂.1 ∩ supp c := by rw [h₁]
        simpa [hx] using h1
      · have h2 : x ∈ supp u₁.1 \ supp c ↔ x ∈ supp u₂.1 \ supp c := by rw [h₂]
        simpa [hx] using h2
    apply Subtype.ext
    funext x
    have hx : u₁.1 x ≠ 0 ↔ u₂.1 x ≠ 0 := by
      simpa [mem_supp_iff] using Finset.ext_iff.mp hsupp x
    have haux : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
    exact haux (u₁.1 x) (u₂.1 x) hx
  · rintro ⟨A₁, A₂⟩ hA
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hA
    rcases hA with ⟨⟨hA₁_sub, hA₁_card⟩, ⟨hA₂_sub, hA₂_card⟩⟩
    have hdisj : Disjoint A₁ A₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      exact (Finset.mem_compl.mp (hA₂_sub hx₂)) (hA₁_sub hx₁)
    let v : m → ZMod 2 := fun x => if x ∈ A₁ ∪ A₂ then 1 else 0
    have hsupp_v : supp v = A₁ ∪ A₂ := by
      ext x
      simp only [mem_supp_iff, v]
      split_ifs with hx <;> simp [hx]
    have hv_wt : hammingWeight v = ℓ := by
      rw [hammingWeight, hsupp_v, Finset.card_union_of_disjoint hdisj, hA₁_card, hA₂_card]
      omega
    have hv_inter : supp v ∩ supp c = A₁ := by
      ext x
      rw [Finset.mem_inter, hsupp_v, Finset.mem_union]
      constructor
      · rintro ⟨hx₁ | hx₂, hxc⟩
        · exact hx₁
        · exact False.elim ((Finset.mem_compl.mp (hA₂_sub hx₂)) hxc)
      · intro hx₁
        exact ⟨Or.inl hx₁, hA₁_sub hx₁⟩
    have hv_sdiff : supp v \ supp c = A₂ := by
      ext x
      rw [Finset.mem_sdiff, hsupp_v, Finset.mem_union]
      constructor
      · rintro ⟨hx₁ | hx₂, hxc⟩
        · exact False.elim (hxc (hA₁_sub hx₁))
        · exact hx₂
      · intro hx₂
        exact ⟨Or.inr hx₂, Finset.mem_compl.mp (hA₂_sub hx₂)⟩
    refine ⟨⟨v, hv_wt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hadd : hammingWeight (v + c) = hammingWeight v := by
        rw [hammingWeight_add_eq_iff, hv_inter, hA₁_card, hc]
      rw [hadd, hv_wt]
    · simp only [Prod.mk.injEq]
      exact ⟨hv_inter, hv_sdiff⟩

/-- Average degree of the level-`ℓ` Kikuchi graph for `F`. -/
noncomputable def kikuchiAvgDegree (F : Finset (m → ZMod 2)) (ℓ : ℕ) : ℝ :=
  (∑ u : KikuchiVertex m ℓ, (kikuchiDegree F ℓ u : ℝ)) /
    (Fintype.card (KikuchiVertex m ℓ) : ℝ)

/-- **Uniform Even-Weight Average Degree Formula**:
if every `c ∈ F` has Hamming weight `2 * r` with `0 < r ≤ ℓ`, then the average degree of the
level-`ℓ` Kikuchi graph is `|F| * choose (2 r) r * choose (|m| - 2 r) (ℓ - r) / choose |m| ℓ`. -/
theorem kikuchiAvgDegree_eq_of_uniform_even_weight (F : Finset (m → ZMod 2)) (ℓ r : ℕ)
    (hr0 : 0 < r) (hr : r ≤ ℓ) (hF : ∀ c ∈ F, hammingWeight c = 2 * r) :
    kikuchiAvgDegree F ℓ =
      (F.card : ℝ) * (Nat.choose (2 * r) r * Nat.choose (Fintype.card m - 2 * r) (ℓ - r) : ℝ) /
        (Nat.choose (Fintype.card m) ℓ : ℝ) := by
  unfold kikuchiAvgDegree
  rw [card_kikuchiVertex, ← Nat.cast_sum, sum_kikuchiDegree_eq_sum_edgeCount]
  have hfilt : F.filter (· ≠ 0) = F := by
    apply Finset.filter_true_of_mem
    intro c hc h0
    have hw := hF c hc
    rw [h0, (hammingWeight_eq_zero_iff (0 : m → ZMod 2)).2 rfl] at hw
    omega
  rw [hfilt]
  have hsum : ∑ c ∈ F, kikuchiEdgeCount m ℓ c =
      F.card * (Nat.choose (2 * r) r * Nat.choose (Fintype.card m - 2 * r) (ℓ - r)) := by
    rw [Finset.sum_congr rfl fun c hc => kikuchiEdgeCount_of_even_weight ℓ r c (hF c hc) hr]
    simp
  rw [hsum]
  push_cast
  rfl

/-- Fiber of `b : β` under a partition map `π : KikuchiVertex m ℓ → β`. -/
def kikuchiFiber {ℓ : ℕ} {β : Type*} [DecidableEq β]
    (π : KikuchiVertex m ℓ → β) (b : β) : Finset (KikuchiVertex m ℓ) :=
  Finset.univ.filter (fun u => π u = b)

/-- Average degree of vertices in the fiber `kikuchiFiber π b`. -/
noncomputable def kikuchiFiberAvgDegree {ℓ : ℕ} {β : Type*} [DecidableEq β]
    (F : Finset (m → ZMod 2)) (π : KikuchiVertex m ℓ → β) (b : β) : ℝ :=
  (∑ u ∈ kikuchiFiber π b, (kikuchiDegree F ℓ u : ℝ)) / ((kikuchiFiber π b).card : ℝ)

/-- Number of vertices in the fiber `kikuchiFiber π b` incident to an edge labeled `c`. -/
def kikuchiFiberEdgeCount {ℓ : ℕ} {β : Type*} [DecidableEq β]
    (π : KikuchiVertex m ℓ → β) (b : β) (c : m → ZMod 2) : ℕ :=
  ((kikuchiFiber π b).filter (fun u => hammingWeight (u.1 + c) = ℓ)).card

/-- Double-counting identity for the sum of Kikuchi degrees within a fiber. -/
lemma sum_kikuchiFiber_degree_eq {ℓ : ℕ} {β : Type*} [DecidableEq β]
    (F : Finset (m → ZMod 2)) (π : KikuchiVertex m ℓ → β) (b : β) :
    ∑ u ∈ kikuchiFiber π b, kikuchiDegree F ℓ u =
      ∑ c ∈ F.filter (· ≠ 0), kikuchiFiberEdgeCount π b c := by
  simp only [kikuchiDegree, kikuchiFiberEdgeCount, Finset.card_filter]
  rw [Finset.sum_comm, Finset.sum_filter]
  congr 1
  ext c
  by_cases hc : c ≠ 0 <;> simp [hc]

/-- Weighted sum of fiber average degrees recovers the total degree sum. -/
lemma sum_card_mul_kikuchiFiberAvgDegree {ℓ : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (F : Finset (m → ZMod 2)) (π : KikuchiVertex m ℓ → β) :
    ∑ b : β, ((kikuchiFiber π b).card : ℝ) * kikuchiFiberAvgDegree F π b =
      ∑ u : KikuchiVertex m ℓ, (kikuchiDegree F ℓ u : ℝ) := by
  have hterm : ∀ b : β,
      ((kikuchiFiber π b).card : ℝ) * kikuchiFiberAvgDegree F π b =
        ∑ u ∈ kikuchiFiber π b, (kikuchiDegree F ℓ u : ℝ) := by
    intro b
    unfold kikuchiFiberAvgDegree
    by_cases h : (kikuchiFiber π b).card = 0
    · have hempty : kikuchiFiber π b = ∅ := Finset.card_eq_zero.mp h
      simp [hempty]
    · have hne : ((kikuchiFiber π b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
      exact mul_div_cancel₀ _ hne
  simp_rw [hterm, kikuchiFiber]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-- **Fiber Average-Degree Lower Existence Bound**:
some nonempty fiber has average degree at least the global Kikuchi average degree. -/
theorem exists_kikuchiFiber_avgDegree_ge {ℓ : ℕ} {β : Type*} [Finite β] [DecidableEq β]
    [Nonempty (KikuchiVertex m ℓ)] (F : Finset (m → ZMod 2)) (π : KikuchiVertex m ℓ → β) :
    ∃ b : β, (kikuchiFiber π b).Nonempty ∧
      kikuchiAvgDegree F ℓ ≤ kikuchiFiberAvgDegree F π b := by
  let := Fintype.ofFinite β
  by_contra h
  push Not at h
  obtain ⟨u₀⟩ := ‹Nonempty (KikuchiVertex m ℓ)›
  have hb₀ : (kikuchiFiber π (π u₀)).Nonempty := ⟨u₀, by simp [kikuchiFiber]⟩
  have hlt :
      ∑ b : β, ((kikuchiFiber π b).card : ℝ) * kikuchiFiberAvgDegree F π b <
        ∑ b : β, ((kikuchiFiber π b).card : ℝ) * kikuchiAvgDegree F ℓ := by
    refine Finset.sum_lt_sum ?_ ⟨π u₀, Finset.mem_univ _, ?_⟩
    · intro b _
      by_cases hb : (kikuchiFiber π b).Nonempty
      · exact mul_le_mul_of_nonneg_left (le_of_lt (h b hb)) (Nat.cast_nonneg _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hb]
        simp
    · exact mul_lt_mul_of_pos_left (h (π u₀) hb₀) (Nat.cast_pos.mpr hb₀.card_pos)
  have hcard :
      ∑ b : β, ((kikuchiFiber π b).card : ℝ) = (Fintype.card (KikuchiVertex m ℓ) : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    simpa [kikuchiFiber] using
      (Finset.card_eq_sum_card_fiberwise (f := π)
        (s := (Finset.univ : Finset (KikuchiVertex m ℓ)))
        (t := (Finset.univ : Finset β))
        (fun _ _ => Finset.mem_univ _)).symm
  have hcard_ne : (Fintype.card (KikuchiVertex m ℓ) : ℝ) ≠ 0 := by positivity
  rw [sum_card_mul_kikuchiFiberAvgDegree, ← Finset.sum_mul, hcard, kikuchiAvgDegree,
    mul_div_cancel₀ _ hcard_ne] at hlt
  exact lt_irrefl _ hlt

/-- **Fiber Average-Degree Upper Existence Bound**:
some nonempty fiber has average degree at most the global Kikuchi average degree. -/
theorem exists_kikuchiFiber_avgDegree_le {ℓ : ℕ} {β : Type*} [Finite β] [DecidableEq β]
    [Nonempty (KikuchiVertex m ℓ)] (F : Finset (m → ZMod 2)) (π : KikuchiVertex m ℓ → β) :
    ∃ b : β, (kikuchiFiber π b).Nonempty ∧
      kikuchiFiberAvgDegree F π b ≤ kikuchiAvgDegree F ℓ := by
  let := Fintype.ofFinite β
  by_contra h
  push Not at h
  have hcard_sum :
      ∑ b : β, ((kikuchiFiber π b).card : ℝ) = (Fintype.card (KikuchiVertex m ℓ) : ℝ) := by
    norm_cast
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm
  have hne : ∃ b : β, (kikuchiFiber π b).Nonempty := by
    obtain ⟨u⟩ := ‹Nonempty (KikuchiVertex m ℓ)›
    exact ⟨π u, u, by simp [kikuchiFiber]⟩
  have hlt :
      ∑ b : β, ((kikuchiFiber π b).card : ℝ) * kikuchiAvgDegree F ℓ <
        ∑ b : β, ((kikuchiFiber π b).card : ℝ) * kikuchiFiberAvgDegree F π b := by
    apply Finset.sum_lt_sum
    · intro b _
      by_cases hb : (kikuchiFiber π b).Nonempty
      · exact mul_le_mul_of_nonneg_left (le_of_lt (h b hb)) (Nat.cast_nonneg _)
      · rw [Finset.not_nonempty_iff_eq_empty] at hb
        simp [hb]
    · obtain ⟨b₀, hb₀⟩ := hne
      refine ⟨b₀, Finset.mem_univ b₀, ?_⟩
      exact mul_lt_mul_of_pos_left (h b₀ hb₀) (Nat.cast_pos.mpr hb₀.card_pos)
  rw [← Finset.sum_mul, hcard_sum, sum_card_mul_kikuchiFiberAvgDegree] at hlt
  have hpos : (Fintype.card (KikuchiVertex m ℓ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [kikuchiAvgDegree, mul_div_cancel₀ _ hpos] at hlt
  exact lt_irrefl _ hlt

/-- **Fiber Average-Degree Upper Bound**:
if every nonzero `c ∈ F` contributes at most `M` edges in the fiber `b`, then the fiber
average degree is bounded by `|(F \ {0})| * M / |fiber b|`. -/
theorem kikuchiFiberAvgDegree_le_of_edgeCount_le {ℓ : ℕ} {β : Type*} [DecidableEq β]
    (F : Finset (m → ZMod 2)) (π : KikuchiVertex m ℓ → β) (b : β) (M : ℝ)
    (hM : ∀ c ∈ F.filter (· ≠ 0), (kikuchiFiberEdgeCount π b c : ℝ) ≤ M) :
    kikuchiFiberAvgDegree F π b ≤
      ((F.filter (· ≠ 0)).card : ℝ) * M / ((kikuchiFiber π b).card : ℝ) := by
  unfold kikuchiFiberAvgDegree
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum, sum_kikuchiFiber_degree_eq, Nat.cast_sum]
  calc
    ∑ c ∈ F.filter (· ≠ 0), (kikuchiFiberEdgeCount π b c : ℝ)
      ≤ ∑ _c ∈ F.filter (· ≠ 0), M := Finset.sum_le_sum hM
    _ = ((F.filter (· ≠ 0)).card : ℝ) * M := by simp

omit [DecidableEq m] in
/-- If `F` lies in the kernel of an additive homomorphism `φ`, then every Kikuchi edge
connects two vertices in the same `φ`-fiber. -/
lemma kikuchiAdj_mem_same_fiber_of_addHom {ℓ : ℕ} {G : Type*} [AddCommGroup G]
    (F : Finset (m → ZMod 2)) (φ : (m → ZMod 2) →+ G) (hF : ∀ c ∈ F, φ c = 0)
    (u v : KikuchiVertex m ℓ) (huv : kikuchiAdj F ℓ u v) :
    φ u.1 = φ v.1 := by
  have h1 : φ u.1 + φ v.1 = 0 := by
    rw [← map_add]
    exact hF _ huv.1
  have h2 : φ v.1 + φ v.1 = 0 := by
    rw [← map_add, vec_add_self, map_zero]
  exact add_right_cancel (h1.trans h2.symm)

end KikuchiDegree

/-! ## Section 4: Kikuchi Matrices, Quadratic-Form Identity, and Spectral Bound -/

/-- Partial-matching adjacency matrix associated with a single vector `c : m → ZMod 2`
at Kikuchi level `ℓ`. -/
def kikuchiStepMatrix (m : Type*) [Fintype m] (ℓ : ℕ) (c : m → ZMod 2) :
    Matrix (KikuchiVertex m ℓ) (KikuchiVertex m ℓ) ℝ :=
  fun u v => if u.1 + v.1 = c ∧ c ≠ 0 then 1 else 0

section KikuchiSpectral

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Weighted Kikuchi adjacency matrix `∑ c ∈ F, w c • M_c`. -/
def kikuchiMatrix (F : Finset (m → ZMod 2)) (ℓ : ℕ) (w : (m → ZMod 2) → ℝ) :
    Matrix (KikuchiVertex m ℓ) (KikuchiVertex m ℓ) ℝ :=
  ∑ c ∈ F, w c • kikuchiStepMatrix m ℓ c

/-- Level-`ℓ` monomial lift `x^{⊗ ℓ}` evaluated at a Kikuchi vertex `u`. -/
def kikuchiLift (ℓ : ℕ) (x : m → ℝ) (u : KikuchiVertex m ℓ) : ℝ :=
  ∏ i ∈ supp u.1, x i

omit [DecidableEq m] in
lemma isSymm_kikuchiStepMatrix (ℓ : ℕ) (c : m → ZMod 2) :
    (kikuchiStepMatrix m ℓ c).IsSymm := by
  ext u v
  simp [kikuchiStepMatrix, add_comm]

/-- The square of a single Kikuchi step matrix is the diagonal indicator of vertices
incident to an edge labeled `c`. -/
lemma kikuchiStepMatrix_sq (ℓ : ℕ) (c : m → ZMod 2) :
    (kikuchiStepMatrix m ℓ c) ^ 2 =
      Matrix.diagonal (fun u : KikuchiVertex m ℓ =>
        if c ≠ 0 ∧ hammingWeight (u.1 + c) = ℓ then (1 : ℝ) else 0) := by
  ext u w
  rw [sq, Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [kikuchiStepMatrix]
  by_cases hc : c = 0
  · simp [hc]
  simp only [hc, ne_eq, not_false_eq_true, and_true, true_and]
  by_cases huw : u = w
  · subst huw
    simp only [↓reduceIte]
    by_cases hw : hammingWeight (u.1 + c) = ℓ
    · simp only [hw, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨u.1 + c, hw⟩]
      · have h1 : u.1 + (u.1 + c) = c := vec_add_cancel_left u.1 c
        have h2 : (u.1 + c) + u.1 = c := by rw [add_comm, vec_add_cancel_left]
        simp [h1, h2]
      · intro v _ hv
        have hne : u.1 + v.1 ≠ c := by
          intro h
          apply hv
          ext1
          change v.1 = u.1 + c
          rw [← h, vec_add_cancel_left]
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · simp only [hw, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro v _
      have hne : u.1 + v.1 ≠ c := by
        intro h
        apply hw
        have hv : u.1 + c = v.1 := by rw [← h, vec_add_cancel_left]
        rw [hv, v.2]
      simp [hne]
  · simp only [huw, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro v _
    by_cases h1 : u.1 + v.1 = c
    · have h2 : v.1 + w.1 ≠ c := by
        intro h2
        apply huw
        ext1
        calc u.1 = u.1 + v.1 + v.1 := (vec_add_cancel_right u.1 v.1).symm
          _ = c + v.1 := by rw [h1]
          _ = v.1 + c := add_comm c v.1
          _ = v.1 + (v.1 + w.1) := by rw [h2]
          _ = w.1 := vec_add_cancel_left v.1 w.1
      simp [h2]
    · simp [h1]

/-- The sum of squares of Kikuchi step matrices is the diagonal degree matrix. -/
lemma sum_kikuchiStepMatrix_sq (F : Finset (m → ZMod 2)) (ℓ : ℕ) :
    ∑ c ∈ F, (kikuchiStepMatrix m ℓ c) ^ 2 =
      Matrix.diagonal (fun u : KikuchiVertex m ℓ => (kikuchiDegree F ℓ u : ℝ)) := by
  ext u v
  simp only [Matrix.sum_apply, kikuchiStepMatrix_sq, Matrix.diagonal_apply]
  by_cases huv : u = v
  · subst huv
    simp [kikuchiDegree]
  · simp [huv]

/-- The `ℓ²`-operator norm of a real diagonal matrix is bounded by any uniform bound on its
diagonal entries. -/
lemma l2OpNorm_diagonal_le {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℝ) (M : ℝ) (hM : 0 ≤ M) (hd : ∀ i, |d i| ≤ M) :
    ‖Matrix.diagonal d‖ ≤ M := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Matrix.toEuclideanLin, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec_diagonal, norm_mul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hdi : d i ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
  exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)

/-- The variance parameter of the Kikuchi matrix decomposition is bounded by the maximum degree. -/
lemma l2OpNorm_sum_kikuchiStepMatrix_sq_le (F : Finset (m → ZMod 2)) (ℓ : ℕ) (Δ : ℝ)
    (hΔ : 0 ≤ Δ) (hdeg : ∀ u : KikuchiVertex m ℓ, (kikuchiDegree F ℓ u : ℝ) ≤ Δ) :
    ‖∑ c ∈ F, (kikuchiStepMatrix m ℓ c) ^ 2‖ ≤ Δ := by
  rw [sum_kikuchiStepMatrix_sq]
  refine l2OpNorm_diagonal_le _ Δ hΔ fun u => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact hdeg u

omit [DecidableEq m] in
/-- For Boolean assignments `x_i ∈ {-1, 1}`, the product of lifted values on an edge `u + v = c`
equals the monomial `∏ i ∈ supp c, x i`. -/
lemma kikuchiLift_mul_eq (ℓ : ℕ) (x : m → ℝ) (hx : ∀ i, x i ^ 2 = 1)
    (u v : KikuchiVertex m ℓ) (c : m → ZMod 2) (huv : u.1 + v.1 = c) :
    kikuchiLift ℓ x u * kikuchiLift ℓ x v = ∏ i ∈ supp c, x i := by
  classical
  subst huv
  simp only [kikuchiLift, supp_add]
  have h_eq : ∀ s : Finset m, ∏ i ∈ s, x i = ∏ i : m, if i ∈ s then x i else 1 := fun s => by
    simp [Finset.prod_ite_mem]
  rw [h_eq (supp u.1), h_eq (supp v.1), h_eq (symmDiff (supp u.1) (supp v.1)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hu : i ∈ supp u.1 <;> by_cases hv : i ∈ supp v.1 <;>
    simp [hu, hv, Finset.mem_symmDiff]
  simpa [sq] using hx i

/-- Quadratic form of a single Kikuchi step matrix on a lifted Boolean assignment. -/
lemma kikuchiStepMatrix_quadForm (ℓ : ℕ) (x : m → ℝ) (hx : ∀ i, x i ^ 2 = 1)
    (c : m → ZMod 2) (hc : c ≠ 0) :
    dotProduct (kikuchiLift ℓ x) (kikuchiStepMatrix m ℓ c *ᵥ kikuchiLift ℓ x) =
      (kikuchiEdgeCount m ℓ c : ℝ) * ∏ i ∈ supp c, x i := by
  simp only [dotProduct, Matrix.mulVec, kikuchiStepMatrix, eq_true hc, and_true, kikuchiEdgeCount]
  trans ∑ u : KikuchiVertex m ℓ, if hammingWeight (u.1 + c) = ℓ then ∏ i ∈ supp c, x i else 0
  · refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h : hammingWeight (u.1 + c) = ℓ
    · rw [ite_eq_left h]
      let v₀ : KikuchiVertex m ℓ := ⟨u.1 + c, h⟩
      have hv : ∀ v : KikuchiVertex m ℓ, u.1 + v.1 = c ↔ v = v₀ := by
        intro v
        constructor
        · intro huv
          apply Subtype.ext
          rw [← vec_add_cancel_left u.1 v.1, huv]
        · rintro rfl
          exact vec_add_cancel_left u.1 c
      simp only [hv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact kikuchiLift_mul_eq ℓ x hx u v₀ c (vec_add_cancel_left u.1 c)
    · rw [ite_eq_right h]
      have hv : ∀ v : KikuchiVertex m ℓ, u.1 + v.1 ≠ c := by
        intro v huv
        apply h
        have hv1 : u.1 + c = v.1 := by rw [← huv, vec_add_cancel_left]
        rw [hv1, v.2]
      simp [hv]
  · simp [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]

/-- **Kikuchi Quadratic-Form Identity**:
for any Boolean assignment `x` (`∀ i, x i ^ 2 = 1`) and any `F ⊆ 𝔽₂^m` with `0 ∉ F`,
the quadratic form of the weighted Kikuchi matrix equals the weighted sum of monomials
multiplied by their edge counts. -/
theorem kikuchiMatrix_quadForm (F : Finset (m → ZMod 2)) (ℓ : ℕ) (w : (m → ZMod 2) → ℝ)
    (x : m → ℝ) (hx : ∀ i, x i ^ 2 = 1) (h0 : (0 : m → ZMod 2) ∉ F) :
    dotProduct (kikuchiLift ℓ x) (kikuchiMatrix F ℓ w *ᵥ kikuchiLift ℓ x) =
      ∑ c ∈ F, w c * (kikuchiEdgeCount m ℓ c : ℝ) * ∏ i ∈ supp c, x i := by
  unfold kikuchiMatrix
  have hmul : (∑ c ∈ F, w c • kikuchiStepMatrix m ℓ c) *ᵥ kikuchiLift ℓ x =
      ∑ c ∈ F, w c • (kikuchiStepMatrix m ℓ c *ᵥ kikuchiLift ℓ x) := by
    ext u
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, mul_assoc, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hmul, dotProduct_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc0 : c ≠ 0 := fun h => h0 (h ▸ hc)
  rw [dotProduct_smul, smul_eq_mul, kikuchiStepMatrix_quadForm ℓ x hx c hc0, ← mul_assoc]

/-- Rayleigh quotient bound: `|⟨v, M v⟩| ≤ ‖M‖ * ⟨v, v⟩` in the `ℓ²`-operator norm. -/
lemma abs_dotProduct_mulVec_le_l2OpNorm {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (v : α → ℝ) :
    |dotProduct v (M *ᵥ v)| ≤ ‖M‖ * dotProduct v v := by
  let x : EuclideanSpace ℝ α := WithLp.toLp 2 v
  have h1 : dotProduct v (M *ᵥ v) = @inner ℝ _ _ x (Matrix.toEuclideanLin M x) := by
    simp [x, dotProduct, PiLp.inner_apply, Matrix.toEuclideanLin, mul_comm]
  have h2 : dotProduct v v = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, dotProduct, sq]
  have h3 : ‖Matrix.toEuclideanLin M x‖ ≤ ‖M‖ * ‖x‖ :=
    ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin M).toContinuousLinearMap x
  calc
    |dotProduct v (M *ᵥ v)| = |@inner ℝ _ _ x (Matrix.toEuclideanLin M x)| := by rw [h1]
    _ ≤ ‖x‖ * ‖Matrix.toEuclideanLin M x‖ := abs_real_inner_le_norm x (Matrix.toEuclideanLin M x)
    _ ≤ ‖x‖ * (‖M‖ * ‖x‖) := mul_le_mul_of_nonneg_left h3 (norm_nonneg x)
    _ = ‖M‖ * ‖x‖ ^ 2 := by ring
    _ = ‖M‖ * dotProduct v v := by rw [h2]

/-- Squared Euclidean norm of the lifted Boolean assignment equals `choose (card m) ℓ`. -/
lemma dotProduct_kikuchiLift_self (ℓ : ℕ) (x : m → ℝ) (hx : ∀ i, x i ^ 2 = 1) :
    dotProduct (kikuchiLift ℓ x) (kikuchiLift ℓ x) = (Nat.choose (Fintype.card m) ℓ : ℝ) := by
  have h1 : ∀ u : KikuchiVertex m ℓ, kikuchiLift ℓ x u * kikuchiLift ℓ x u = 1 := by
    intro u
    rw [kikuchiLift, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← sq, hx i]
  simp [dotProduct, h1, card_kikuchiVertex]

/-- **Kikuchi Rademacher Spectral Bound**:
combining the finite matrix Khintchine inequality with the Kikuchi degree bound yields
`𝔼 ‖∑ c ∈ F, ε_c M_c‖ ≤ √(2 log (2 · choose |m| ℓ)) · √Δ` whenever every vertex has degree
at most `Δ`. -/
theorem kikuchi_rademacher_spectral_bound (F : Finset (m → ZMod 2)) (ℓ : ℕ)
    (hℓ : ℓ ≤ Fintype.card m) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hdeg : ∀ u : KikuchiVertex m ℓ, (kikuchiDegree F ℓ u : ℝ) ≤ Δ) :
    rademacherExpect (fun ε : F → ℤˣ =>
        ‖∑ c : F, (ε c : ℝ) • kikuchiStepMatrix m ℓ c.1‖) ≤
      Real.sqrt (2 * Real.log (2 * (Nat.choose (Fintype.card m) ℓ : ℝ))) * Real.sqrt Δ := by
  have : Nonempty (KikuchiVertex m ℓ) := (nonempty_kikuchiVertex_iff ℓ).mpr hℓ
  calc
    rademacherExpect (fun ε : F → ℤˣ =>
        ‖∑ c : F, (ε c : ℝ) • kikuchiStepMatrix m ℓ c.1‖)
      ≤ Real.sqrt (2 * Real.log (2 * (Fintype.card (KikuchiVertex m ℓ) : ℝ))) *
          Real.sqrt ‖∑ c : F, (kikuchiStepMatrix m ℓ c.1) ^ 2‖ :=
        matrix_khintchine_expect_l2OpNorm (fun c : F => kikuchiStepMatrix m ℓ c.1)
          (fun c => isSymm_kikuchiStepMatrix ℓ c.1)
    _ = Real.sqrt (2 * Real.log (2 * (Nat.choose (Fintype.card m) ℓ : ℝ))) *
          Real.sqrt ‖∑ c ∈ F, (kikuchiStepMatrix m ℓ c) ^ 2‖ := by
        rw [card_kikuchiVertex, Finset.sum_coe_sort F (fun c => (kikuchiStepMatrix m ℓ c) ^ 2)]
    _ ≤ Real.sqrt (2 * Real.log (2 * (Nat.choose (Fintype.card m) ℓ : ℝ))) * Real.sqrt Δ := by
        gcongr
        exact l2OpNorm_sum_kikuchiStepMatrix_sq_le F ℓ Δ hΔ hdeg

end KikuchiSpectral

end PaperLib.Probability.Concentration.KhintchineKikuchi

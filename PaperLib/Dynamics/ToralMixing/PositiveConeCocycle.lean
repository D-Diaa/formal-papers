module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Non-Autonomous Positive-Cone Matrix Cocycles and Green's Operator

This module develops the linear-algebraic hyperbolic dichotomy engine for non-autonomous sequences
$B : \mathbb{Z} \to \mathrm{SL}_2(\mathbb{R})$ of determinant-one $2 \times 2$ real matrices
bounded entrywise from below by a strictly positive matrix $M$ whose column and row sums exceed $1$.
Nested positive-cone intersections produce invariant unstable and stable unit vector fields
`euSeq B` and `esSeq B` with uniform exponential expansion/contraction and a uniform transversality
lower bound on $|\det_2(e_n^u, e_n^s)|$, yielding a uniformly bounded discrete Green's operator
`greenOp B` inverting $(Lv)_n = v_{n+1} - B_n v_n$ on bounded sequences.

## Main declarations

- `Dynamics.mulE2CLM`, `Dynamics.inv2`, `Dynamics.flipMat`, `Dynamics.flipVecCLM`, `Dynamics.det2`:
  planar matrix action, adjugate inverse, reflection duality, and planar determinant on
  `EuclideanSpace ℝ (Fin 2)`.
- `Dynamics.cocycleFwd`, `Dynamics.cocycleBwd`, `Dynamics.revSeq`: forward and backward cocycles
  and the time-reversed reflected sequence.
- `Dynamics.uApprox`, `Dynamics.euSeq`, `Dynamics.esSeq`: nested positive-cone approximants and
  the invariant unstable and stable unit vector fields.
- `Dynamics.projU`, `Dynamics.projS`, `Dynamics.greenS`, `Dynamics.greenU`, `Dynamics.greenOp`,
  `Dynamics.greenOp_props`: spectral projections and discrete Green's operator.
-/

@[expose] public section

namespace Dynamics

open Filter Matrix Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev e0 : E2 := WithLp.toLp 2 ![1, 0]

private lemma norm_sq_e2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

/-- Lower bound $(|v_0| + |v_1|) / \sqrt{2} \le \|v\|$ in $\mathbb{R}^2$. -/
theorem norm_e2_ge_l1_div_sqrt_two (v : EuclideanSpace ℝ (Fin 2)) :
    (|v.ofLp 0| + |v.ofLp 1|) / Real.sqrt 2 ≤ ‖v‖ := by
  have hsq : (|v.ofLp 0| + |v.ofLp 1|) ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
    rw [norm_sq_e2]
    nlinarith [sq_nonneg (|v.ofLp 0| - |v.ofLp 1|), sq_abs (v.ofLp 0), sq_abs (v.ofLp 1)]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have h1 : 0 ≤ |v.ofLp 0| + |v.ofLp 1| := by positivity
  have h2 : 0 ≤ ‖v‖ * Real.sqrt 2 := by positivity
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Upper bound $\|v\| \le |v_0| + |v_1|$ in $\mathbb{R}^2$. -/
theorem l1_ge_norm_e2 (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ≤ |v.ofLp 0| + |v.ofLp 1| := by
  have hsq : ‖v‖ ^ 2 ≤ (|v.ofLp 0| + |v.ofLp 1|) ^ 2 := by
    rw [norm_sq_e2]
    nlinarith [abs_nonneg (v.ofLp 0), abs_nonneg (v.ofLp 1), sq_abs (v.ofLp 0), sq_abs (v.ofLp 1)]
  nlinarith [norm_nonneg v, abs_nonneg (v.ofLp 0), abs_nonneg (v.ofLp 1)]

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 2)` given by left multiplication by a
$2 \times 2$ real matrix. -/
noncomputable def mulE2CLM (B : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin B).toContinuousLinearMap

/-- Definitional unfolding of `mulE2CLM`. -/
lemma mulE2CLM_def (B : Matrix (Fin 2) (Fin 2) ℝ) :
    mulE2CLM B = (Matrix.toEuclideanLin B).toContinuousLinearMap := rfl

/-- First coordinate of `mulE2CLM B v`. -/
@[simp]
lemma mulE2CLM_apply_zero (B : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (mulE2CLM B v).ofLp 0 = B 0 0 * v.ofLp 0 + B 0 1 * v.ofLp 1 := by
  simp [mulE2CLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Second coordinate of `mulE2CLM B v`. -/
@[simp]
lemma mulE2CLM_apply_one (B : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (mulE2CLM B v).ofLp 1 = B 1 0 * v.ofLp 0 + B 1 1 * v.ofLp 1 := by
  simp [mulE2CLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Multiplicativity of `mulE2CLM`. -/
@[simp]
lemma mulE2CLM_mul (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    mulE2CLM (B₁ * B₂) v = mulE2CLM B₁ (mulE2CLM B₂ v) := by
  ext i; simp [mulE2CLM, Matrix.mulVec_mulVec]

/-- `mulE2CLM 1` is the identity map. -/
@[simp]
lemma mulE2CLM_one (v : EuclideanSpace ℝ (Fin 2)) : mulE2CLM 1 v = v := by
  ext i; simp [mulE2CLM]

/-- Adjugate of a $2 \times 2$ real matrix (its exact inverse whenever `B.det = 1`). -/
def inv2 (B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with | 0, 0 => B 1 1 | 0, 1 => -B 0 1 | 1, 0 => -B 1 0 | 1, 1 => B 0 0

/-- Definitional unfolding of `inv2`. -/
lemma inv2_def (B : Matrix (Fin 2) (Fin 2) ℝ) :
    inv2 B = Matrix.of fun i j ↦
      match i, j with | 0, 0 => B 1 1 | 0, 1 => -B 0 1 | 1, 0 => -B 1 0 | 1, 1 => B 0 0 := rfl

/-- Conjugation of `inv2 B` by `(v₀, v₁) ↦ (v₀, -v₁)`, preserving positivity and `det = 1`. -/
def flipMat (B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with | 0, 0 => B 1 1 | 0, 1 => B 0 1 | 1, 0 => B 1 0 | 1, 1 => B 0 0

/-- Definitional unfolding of `flipMat`. -/
lemma flipMat_def (B : Matrix (Fin 2) (Fin 2) ℝ) :
    flipMat B = Matrix.of fun i j ↦
      match i, j with | 0, 0 => B 1 1 | 0, 1 => B 0 1 | 1, 0 => B 1 0 | 1, 1 => B 0 0 := rfl

/-- Reflection `(v₀, v₁) ↦ (v₀, -v₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def flipVecCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mulE2CLM (Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1)

/-- Definitional unfolding of `flipVecCLM`. -/
lemma flipVecCLM_def :
    flipVecCLM = mulE2CLM (Matrix.of fun i j ↦
      match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1) := rfl

/-- First coordinate of `flipVecCLM v`. -/
@[simp]
lemma flipVecCLM_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    (flipVecCLM v).ofLp 0 = v.ofLp 0 := by
  simp [flipVecCLM, mulE2CLM_apply_zero]

/-- Second coordinate of `flipVecCLM v`. -/
@[simp]
lemma flipVecCLM_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    (flipVecCLM v).ofLp 1 = -v.ofLp 1 := by
  simp [flipVecCLM, mulE2CLM_apply_one]

/-- `flipVecCLM` is an involution. -/
@[simp]
lemma flipVecCLM_invol (v : EuclideanSpace ℝ (Fin 2)) : flipVecCLM (flipVecCLM v) = v := by
  ext i; fin_cases i <;> simp [flipVecCLM_apply_zero, flipVecCLM_apply_one]

/-- `flipVecCLM` is an isometry. -/
@[simp]
lemma norm_flipVecCLM (v : EuclideanSpace ℝ (Fin 2)) : ‖flipVecCLM v‖ = ‖v‖ := by
  have hsq : ‖flipVecCLM v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_e2, norm_sq_e2, flipVecCLM_apply_zero, flipVecCLM_apply_one, neg_sq]
  nlinarith [norm_nonneg (flipVecCLM v), norm_nonneg v]

/-- Duality identity `inv2 B = flipVecCLM ∘ flipMat B ∘ flipVecCLM`. -/
theorem mulE2CLM_inv2_eq_flip (B : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    mulE2CLM (inv2 B) v = flipVecCLM (mulE2CLM (flipMat B) (flipVecCLM v)) := by
  ext i
  fin_cases i
  · simp [mulE2CLM_apply_zero, flipVecCLM_apply_zero, flipVecCLM_apply_one, inv2, flipMat]
  · simp [mulE2CLM_apply_one, flipVecCLM_apply_zero, flipVecCLM_apply_one, inv2, flipMat]; ring

/-- Right-inverse identity for `inv2` when `B.det = 1`. -/
theorem mul_inv2 {B : Matrix (Fin 2) (Fin 2) ℝ} (hdet : B.det = 1) : B * inv2 B = 1 := by
  rw [Matrix.det_fin_two] at hdet
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, inv2] <;> linarith

/-- Left-inverse identity for `inv2` when `B.det = 1`. -/
theorem inv2_mul {B : Matrix (Fin 2) (Fin 2) ℝ} (hdet : B.det = 1) : inv2 B * B = 1 := by
  rw [Matrix.det_fin_two] at hdet
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, inv2] <;> linarith

/-- Uniqueness of the left inverse of a determinant-one $2 \times 2$ real matrix. -/
theorem eq_inv2_of_mul_eq_one {B B' : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : B.det = 1) (hmul : B' * B = 1) : B' = inv2 B := by
  calc B' = B' * (B * inv2 B) := by rw [mul_inv2 hdet, Matrix.mul_one]
    _ = inv2 B := by rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]

/-- `flipMat` preserves the determinant. -/
@[simp]
lemma det_flipMat (B : Matrix (Fin 2) (Fin 2) ℝ) : (flipMat B).det = B.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp only [flipMat, Matrix.of_apply]; ring

/-- Planar determinant $a_0 b_1 - a_1 b_0$ of two vectors in `EuclideanSpace ℝ (Fin 2)`. -/
def det2 (a b : EuclideanSpace ℝ (Fin 2)) : ℝ := a.ofLp 0 * b.ofLp 1 - a.ofLp 1 * b.ofLp 0

/-- Definitional unfolding of `det2`. -/
lemma det2_def (a b : EuclideanSpace ℝ (Fin 2)) :
    det2 a b = a.ofLp 0 * b.ofLp 1 - a.ofLp 1 * b.ofLp 0 := rfl

/-- Action of a $2 \times 2$ matrix on the planar determinant `det2`. -/
theorem det2_mulE2CLM (B : Matrix (Fin 2) (Fin 2) ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    det2 (mulE2CLM B a) (mulE2CLM B b) = B.det * det2 a b := by
  rw [Matrix.det_fin_two]; simp only [det2, mulE2CLM_apply_zero, mulE2CLM_apply_one]; ring

/-- Hadamard inequality $|\det_2(a, b)| \le \|a\|\|b\|$. -/
theorem abs_det2_le_norm_mul (a b : EuclideanSpace ℝ (Fin 2)) :
    |det2 a b| ≤ ‖a‖ * ‖b‖ := by
  have hlag : (det2 a b) ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_sq_e2, norm_sq_e2, det2]
    nlinarith [sq_nonneg (a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1)]
  have hnn : 0 ≤ ‖a‖ * ‖b‖ := by positivity
  nlinarith [sq_abs (det2 a b), abs_nonneg (det2 a b)]

/-- Distance between two unit vectors with nonnegative inner product is bounded by
$\sqrt{2} |\det_2(a, b)|$. -/
theorem norm_sub_le_sqrt_two_mul_abs_det2 {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hdot : 0 ≤ a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1) :
    ‖a - b‖ ≤ Real.sqrt 2 * |det2 a b| := by
  have ha2 : (a.ofLp 0) ^ 2 + (a.ofLp 1) ^ 2 = 1 := by rw [← norm_sq_e2, ha, one_pow]
  have hb2 : (b.ofLp 0) ^ 2 + (b.ofLp 1) ^ 2 = 1 := by rw [← norm_sq_e2, hb, one_pow]
  have hdiff : ‖a - b‖ ^ 2 = 2 * (1 - (a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1)) := by
    rw [norm_sq_e2]; simp only [PiLp.sub_apply]; linarith
  have hlag : (det2 a b) ^ 2 = 1 - (a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1) ^ 2 := by
    rw [det2]; nlinarith [ha2, hb2]
  have h1md : 0 ≤ 1 - (a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1) := by
    nlinarith [sq_nonneg ‖a - b‖, hdiff]
  have hsq : ‖a - b‖ ^ 2 ≤ (Real.sqrt 2 * |det2 a b|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs, hlag, hdiff]; nlinarith
  have hrhs : 0 ≤ Real.sqrt 2 * |det2 a b| := by positivity
  nlinarith [norm_nonneg (a - b)]

private lemma mulE2CLM_uCone {M B : Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hMB : ∀ i j, M i j ≤ B i j)
    {v : E2} (hv0 : 0 ≤ v.ofLp 0) (hv1 : 0 ≤ v.ofLp 1) :
    0 ≤ (mulE2CLM B v).ofLp 0 ∧ 0 ≤ (mulE2CLM B v).ofLp 1 ∧
      min (M 0 0 + M 1 0) (M 0 1 + M 1 1) * (v.ofLp 0 + v.ofLp 1) ≤
        (mulE2CLM B v).ofLp 0 + (mulE2CLM B v).ofLp 1 := by
  have hB00 : 0 ≤ B 0 0 := (hM_pos 0 0).le.trans (hMB 0 0)
  have hB01 : 0 ≤ B 0 1 := (hM_pos 0 1).le.trans (hMB 0 1)
  have hB10 : 0 ≤ B 1 0 := (hM_pos 1 0).le.trans (hMB 1 0)
  have hB11 : 0 ≤ B 1 1 := (hM_pos 1 1).le.trans (hMB 1 1)
  rw [mulE2CLM_apply_zero, mulE2CLM_apply_one]
  refine ⟨by positivity, by positivity, ?_⟩
  have h0 : min (M 0 0 + M 1 0) (M 0 1 + M 1 1) ≤ B 0 0 + B 1 0 :=
    (min_le_left _ _).trans (add_le_add (hMB 0 0) (hMB 1 0))
  have h1 : min (M 0 0 + M 1 0) (M 0 1 + M 1 1) ≤ B 0 1 + B 1 1 :=
    (min_le_right _ _).trans (add_le_add (hMB 0 1) (hMB 1 1))
  nlinarith

/-- Forward matrix cocycle product $B(n + k - 1) \cdots B(n)$. -/
def cocycleFwd (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 => B (n + k) * cocycleFwd B n k

/-- Zero-step forward cocycle is `1`. -/
@[simp]
lemma cocycleFwd_zero (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) : cocycleFwd B n 0 = 1 := rfl

/-- Successor step of `cocycleFwd`. -/
@[simp]
lemma cocycleFwd_succ (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) (k : ℕ) :
    cocycleFwd B n (k + 1) = B (n + k) * cocycleFwd B n k := rfl

/-- Backward inverse matrix cocycle product
$\mathrm{inv}_2(B(n)) \cdots \mathrm{inv}_2(B(n + k - 1))$. -/
def cocycleBwd (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | k + 1 => inv2 (B n) * cocycleBwd B (n + 1) k

/-- Zero-step backward cocycle is `1`. -/
@[simp]
lemma cocycleBwd_zero (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) : cocycleBwd B n 0 = 1 := rfl

/-- Successor step of `cocycleBwd`. -/
@[simp]
lemma cocycleBwd_succ (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) (k : ℕ) :
    cocycleBwd B n (k + 1) = inv2 (B n) * cocycleBwd B (n + 1) k := rfl

/-- Time-reversed reflected matrix sequence `n ↦ flipMat (B (-n - 1))`. -/
def revSeq (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  flipMat (B (-n - 1))

/-- Definitional unfolding of `revSeq`. -/
lemma revSeq_def (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) :
    revSeq B n = flipMat (B (-n - 1)) := rfl

private lemma cocycleFwd_add (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) (k m : ℕ) :
    cocycleFwd B n (k + m) = cocycleFwd B (n + k) m * cocycleFwd B n k := by
  induction m with
  | zero => simp [cocycleFwd]
  | succ m ih =>
    rw [← Nat.add_assoc, cocycleFwd, cocycleFwd, ih, Matrix.mul_assoc]; congr 2; push_cast; ring

private lemma cocycleFwd_succ_left (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) (k : ℕ) :
    cocycleFwd B n (k + 1) = cocycleFwd B (n + 1) k * B n := by
  have h := cocycleFwd_add B n 1 k; rw [Nat.add_comm] at h; simpa [cocycleFwd] using h

private lemma cocycleFwd_det {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : ∀ n, (B n).det = 1) (n : ℤ) (k : ℕ) : (cocycleFwd B n k).det = 1 := by
  induction k with
  | zero => simp [cocycleFwd]
  | succ k ih => rw [cocycleFwd, Matrix.det_mul, hdet, ih, mul_one]

private lemma cocycleBwd_mul_cocycleFwd {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : ∀ n, (B n).det = 1) (n : ℤ) (k : ℕ) :
    cocycleBwd B n k * cocycleFwd B n k = 1 := by
  induction k generalizing n with
  | zero => simp [cocycleFwd, cocycleBwd]
  | succ k ih =>
    rw [cocycleBwd, cocycleFwd_succ_left, Matrix.mul_assoc,
      ← Matrix.mul_assoc (cocycleBwd B (n + 1) k), ih (n + 1), Matrix.one_mul, inv2_mul (hdet n)]

private lemma cocycleFwd_mul_cocycleBwd {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : ∀ n, (B n).det = 1) (n : ℤ) (k : ℕ) :
    cocycleFwd B n k * cocycleBwd B n k = 1 := by
  induction k generalizing n with
  | zero => simp [cocycleFwd, cocycleBwd]
  | succ k ih =>
    rw [cocycleFwd_succ_left, cocycleBwd, Matrix.mul_assoc, ← Matrix.mul_assoc (B n),
      mul_inv2 (hdet n), Matrix.one_mul, ih (n + 1)]

private lemma cocycleBwd_eq_flip_revSeq (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) (k : ℕ)
    (v : E2) :
    mulE2CLM (cocycleBwd B n k) v =
      flipVecCLM (mulE2CLM (cocycleFwd (revSeq B) (-n - k) k) (flipVecCLM v)) := by
  induction k generalizing n with
  | zero => simp [cocycleBwd, cocycleFwd, mulE2CLM_one, flipVecCLM_invol]
  | succ k ih =>
    rw [cocycleBwd, mulE2CLM_mul, ih (n + 1), mulE2CLM_inv2_eq_flip, flipVecCLM_invol]
    have hidx : (-(n + 1) - (k : ℤ)) = -n - (k + 1 : ℕ) := by push_cast; ring
    have htop : (-n - (k + 1 : ℕ) : ℤ) + (k : ℤ) = -n - 1 := by push_cast; ring
    rw [cocycleFwd, mulE2CLM_mul, htop, revSeq, show -(-n - 1) - 1 = n by ring, hidx]

/-- Forward cocycle invariance and $\ell^1$-expansion on the positive cone $C^u$. -/
theorem cocycleFwd_uCone {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hMB : ∀ n i j, M i j ≤ B n i j)
    (n : ℤ) (k : ℕ) {v : EuclideanSpace ℝ (Fin 2)}
    (hv0 : 0 ≤ v.ofLp 0) (hv1 : 0 ≤ v.ofLp 1) :
    0 ≤ (mulE2CLM (cocycleFwd B n k) v).ofLp 0 ∧ 0 ≤ (mulE2CLM (cocycleFwd B n k) v).ofLp 1 ∧
      (min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) ^ k * (v.ofLp 0 + v.ofLp 1) ≤
        (mulE2CLM (cocycleFwd B n k) v).ofLp 0 + (mulE2CLM (cocycleFwd B n k) v).ofLp 1 := by
  induction k with
  | zero => simp only [cocycleFwd, mulE2CLM_one, pow_zero, one_mul]; exact ⟨hv0, hv1, le_rfl⟩
  | succ k ih =>
    rw [cocycleFwd, mulE2CLM_mul]
    obtain ⟨h0, h1, hsum⟩ := mulE2CLM_uCone hM_pos (hMB (n + k)) ih.1 ih.2.1
    refine ⟨h0, h1, ?_⟩
    have hμ : 0 ≤ min (M 0 0 + M 1 0) (M 0 1 + M 1 1) :=
      le_min (add_pos (hM_pos 0 0) (hM_pos 1 0)).le (add_pos (hM_pos 0 1) (hM_pos 1 1)).le
    calc _ = min (M 0 0 + M 1 0) (M 0 1 + M 1 1) *
            ((min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) ^ k * (v.ofLp 0 + v.ofLp 1)) := by
          rw [pow_succ', mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_left ih.2.2 hμ).trans hsum

/-- Depth-`k` normalized positive-cone approximant to the unstable direction at time `n`. -/
noncomputable def uApprox (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) (k : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  let v := mulE2CLM (cocycleFwd B (n - k) k) (WithLp.toLp 2 ![1, 0])
  (‖v‖)⁻¹ • v

/-- Definitional unfolding of `uApprox`. -/
lemma uApprox_def (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) (k : ℕ) :
    uApprox B n k = (‖mulE2CLM (cocycleFwd B (n - k) k) (WithLp.toLp 2 ![1, 0])‖)⁻¹ •
      mulE2CLM (cocycleFwd B (n - k) k) (WithLp.toLp 2 ![1, 0]) := rfl

/-- Unstable unit vector field along a non-autonomous positive-cone cocycle `B`. -/
noncomputable def euSeq (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  limUnder atTop (uApprox B n)

/-- Definitional unfolding of `euSeq`. -/
lemma euSeq_def (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) :
    euSeq B n = limUnder atTop (uApprox B n) := rfl

/-- Stable unit vector field along a non-autonomous positive-cone cocycle `B`. -/
noncomputable def esSeq (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  flipVecCLM (euSeq (revSeq B) (-n))

/-- Definitional unfolding of `esSeq`. -/
lemma esSeq_def (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) :
    esSeq B n = flipVecCLM (euSeq (revSeq B) (-n)) := rfl

private lemma uApprox_props {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hμu : 1 < min (M 0 0 + M 1 0) (M 0 1 + M 1 1))
    (hMB : ∀ n i j, M i j ≤ B n i j) (n : ℤ) (k : ℕ) :
    ‖uApprox B n k‖ = 1 ∧ 0 ≤ (uApprox B n k).ofLp 0 ∧ 0 ≤ (uApprox B n k).ofLp 1 := by
  let v := mulE2CLM (cocycleFwd B (n - k) k) e0
  have hv := cocycleFwd_uCone hM_pos hMB (n - k) k (v := e0) (by norm_num [e0]) (by norm_num [e0])
  have hv_sum : (min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) ^ k ≤ v.ofLp 0 + v.ofLp 1 := by
    simpa [v, e0] using hv.2.2
  have hv_norm_pos : 0 < ‖v‖ := by
    have h1 := norm_e2_ge_l1_div_sqrt_two v
    rw [abs_of_nonneg hv.1, abs_of_nonneg hv.2.1] at h1
    exact (by positivity : 0 < _ / Real.sqrt 2).trans_le
      ((div_le_div_of_nonneg_right hv_sum (Real.sqrt_nonneg 2)).trans h1)
  exact ⟨by simp [uApprox, v, norm_smul, inv_mul_cancel₀ hv_norm_pos.ne'],
    mul_nonneg (inv_nonneg.mpr hv_norm_pos.le) hv.1,
    mul_nonneg (inv_nonneg.mpr hv_norm_pos.le) hv.2.1⟩

private lemma uApprox_cauchy_bound {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hμu : 1 < min (M 0 0 + M 1 0) (M 0 1 + M 1 1))
    (hdet : ∀ n, (B n).det = 1) (hMB : ∀ n i j, M i j ≤ B n i j) (n : ℤ) (k m : ℕ) :
    ‖uApprox B n k - uApprox B n (k + m)‖ ≤
      2 * Real.sqrt 2 * ((min (M 0 0 + M 1 0) (M 0 1 + M 1 1))⁻¹ ^ 2) ^ k := by
  set μ := min (M 0 0 + M 1 0) (M 0 1 + M 1 1)
  have hμ_pos : 0 < μ := by linarith
  have hpa := uApprox_props hM_pos hμu hMB n k
  have hpb := uApprox_props hM_pos hμu hMB n (k + m)
  have hstep := norm_sub_le_sqrt_two_mul_abs_det2 hpa.1 hpb.1
    (by nlinarith [hpa.2.1, hpa.2.2, hpb.2.1, hpb.2.2])
  let w := mulE2CLM (cocycleFwd B (n - (k + m : ℕ)) m) e0
  have hw := cocycleFwd_uCone hM_pos hMB (n - (k + m : ℕ)) m (v := e0)
    (by norm_num [e0]) (by norm_num [e0])
  have hw_sum : 0 < w.ofLp 0 + w.ofLp 1 := by
    have : (1 : ℝ) ≤ μ ^ m := one_le_pow₀ hμu.le
    have h2 : μ ^ m ≤ w.ofLp 0 + w.ofLp 1 := by simpa [w, μ, e0] using hw.2.2
    linarith
  let wHat : E2 := (w.ofLp 0 + w.ofLp 1)⁻¹ • w
  have hwHat0 : 0 ≤ wHat.ofLp 0 := mul_nonneg (inv_nonneg.mpr hw_sum.le) hw.1
  have hwHat1 : 0 ≤ wHat.ofLp 1 := mul_nonneg (inv_nonneg.mpr hw_sum.le) hw.2.1
  have hwHat_sum : wHat.ofLp 0 + wHat.ofLp 1 = 1 := by
    simp only [wHat, PiLp.smul_apply, smul_eq_mul]; rw [← mul_add, inv_mul_cancel₀ hw_sum.ne']
  let a := mulE2CLM (cocycleFwd B (n - k) k) e0
  let b := mulE2CLM (cocycleFwd B (n - k) k) wHat
  have ha_cone := cocycleFwd_uCone hM_pos hMB (n - k) k (v := e0)
    (by norm_num [e0]) (by norm_num [e0])
  have hb_cone := cocycleFwd_uCone hM_pos hMB (n - k) k hwHat0 hwHat1
  have ha_norm : μ ^ k / Real.sqrt 2 ≤ ‖a‖ := by
    have h1 := norm_e2_ge_l1_div_sqrt_two a
    rw [abs_of_nonneg ha_cone.1, abs_of_nonneg ha_cone.2.1] at h1
    exact (div_le_div_of_nonneg_right (by simpa [a, μ, e0] using ha_cone.2.2)
      (Real.sqrt_nonneg 2)).trans h1
  have hb_norm : μ ^ k / Real.sqrt 2 ≤ ‖b‖ := by
    have h1 := norm_e2_ge_l1_div_sqrt_two b
    rw [abs_of_nonneg hb_cone.1, abs_of_nonneg hb_cone.2.1] at h1
    exact (div_le_div_of_nonneg_right (by simpa [b, μ, hwHat_sum] using hb_cone.2.2)
      (Real.sqrt_nonneg 2)).trans h1
  have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le (by positivity) ha_norm
  have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le (by positivity) hb_norm
  have hb_eq : uApprox B n (k + m) = (‖b‖)⁻¹ • b := by
    have hcoc : cocycleFwd B (n - (k + m : ℕ)) (k + m) =
        cocycleFwd B (n - k) k * cocycleFwd B (n - (k + m : ℕ)) m := by
      rw [Nat.add_comm k m, cocycleFwd_add]; congr 2; push_cast; ring
    have hvec : mulE2CLM (cocycleFwd B (n - (k + m : ℕ)) (k + m)) e0 =
        (w.ofLp 0 + w.ofLp 1) • b := by
      rw [hcoc, mulE2CLM_mul]
      change mulE2CLM (cocycleFwd B (n - k) k) w = (w.ofLp 0 + w.ofLp 1) • b
      rw [← map_smul]; congr 1
      simp only [wHat, smul_smul, mul_inv_cancel₀ hw_sum.ne', one_smul]
    simp only [uApprox]
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hw_sum, mul_inv, smul_smul]
    congr 1; field_simp [hw_sum.ne', hb_pos.ne']
  have hdet_ab : |det2 (uApprox B n k) (uApprox B n (k + m))| ≤ (‖a‖ * ‖b‖)⁻¹ := by
    rw [hb_eq]
    have hdet_scale : det2 ((‖a‖)⁻¹ • a) ((‖b‖)⁻¹ • b) = (‖a‖ * ‖b‖)⁻¹ * det2 a b := by
      simp only [det2, PiLp.smul_apply, smul_eq_mul]; rw [mul_inv]; ring
    change |det2 ((‖a‖)⁻¹ • a) ((‖b‖)⁻¹ • b)| ≤ (‖a‖ * ‖b‖)⁻¹
    rw [hdet_scale, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos ha_pos hb_pos)),
      det2_mulE2CLM, cocycleFwd_det hdet, one_mul]
    have hdet_e0 : |det2 e0 wHat| ≤ 1 := by
      rw [det2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        one_mul, zero_mul, sub_zero, abs_of_nonneg hwHat1]; linarith
    exact (mul_le_mul_of_nonneg_left hdet_e0 (inv_nonneg.mpr (mul_pos ha_pos hb_pos).le)).trans_eq
      (mul_one _)
  have hprod : (μ ^ k) ^ 2 / 2 ≤ ‖a‖ * ‖b‖ := by
    have h1 := mul_le_mul ha_norm hb_norm (by positivity) ha_pos.le
    rwa [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← sq] at h1
  have hinv_le : (‖a‖ * ‖b‖)⁻¹ ≤ 2 * ((μ⁻¹ ^ 2) ^ k) := by
    refine (inv_anti₀ (by positivity) hprod).trans_eq ?_
    rw [inv_div, div_eq_mul_inv, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
  calc ‖uApprox B n k - uApprox B n (k + m)‖
      ≤ Real.sqrt 2 * |det2 (uApprox B n k) (uApprox B n (k + m))| := hstep
    _ ≤ Real.sqrt 2 * (‖a‖ * ‖b‖)⁻¹ := mul_le_mul_of_nonneg_left hdet_ab (Real.sqrt_nonneg 2)
    _ ≤ Real.sqrt 2 * (2 * (μ⁻¹ ^ 2) ^ k) := mul_le_mul_of_nonneg_left hinv_le (Real.sqrt_nonneg 2)
    _ = 2 * Real.sqrt 2 * (μ⁻¹ ^ 2) ^ k := by ring

private lemma tendsto_uApprox_euSeq {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hμu : 1 < min (M 0 0 + M 1 0) (M 0 1 + M 1 1))
    (hdet : ∀ n, (B n).det = 1) (hMB : ∀ n i j, M i j ≤ B n i j) (n : ℤ) :
    Tendsto (uApprox B n) atTop (𝓝 (euSeq B n)) := by
  set r := (min (M 0 0 + M 1 0) (M 0 1 + M 1 1))⁻¹ ^ 2
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    have h1 : (min (M 0 0 + M 1 0) (M 0 1 + M 1 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμu
    nlinarith [inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ min (M 0 0 + M 1 0) (M 0 1 + M 1 1))]
  have hcauchy : CauchySeq (uApprox B n) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : 0 < 2 * Real.sqrt 2))
      hr_lt
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    wlog hij : i ≤ j generalizing i j
    · rw [dist_comm]; exact this j hj i hi (le_of_not_ge hij)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [dist_eq_norm]
    refine (uApprox_cauchy_bound hM_pos hμu hdet hMB n i m).trans_lt ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr_nn hr_lt.le hi)
      (by positivity)).trans_lt ((lt_div_iff₀' (by positivity)).mp hN)
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)

/-- Uniform geometric convergence rate of `uApprox B n k` to `euSeq B n`. -/
theorem norm_uApprox_sub_euSeq_le {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hμu : 1 < min (M 0 0 + M 1 0) (M 0 1 + M 1 1))
    (hdet : ∀ n, (B n).det = 1) (hMB : ∀ n i j, M i j ≤ B n i j) (n : ℤ) (k : ℕ) :
    ‖uApprox B n k - euSeq B n‖ ≤
      2 * Real.sqrt 2 * ((min (M 0 0 + M 1 0) (M 0 1 + M 1 1))⁻¹ ^ 2) ^ k := by
  have ht := (tendsto_uApprox_euSeq hM_pos hμu hdet hMB n).comp (tendsto_add_atTop_nat k)
  exact le_of_tendsto (tendsto_const_nhds.sub
      (by simpa only [Function.comp_def, Nat.add_comm] using ht)).norm
    (Eventually.of_forall fun m ↦ uApprox_cauchy_bound hM_pos hμu hdet hMB n k m)

/-- `euSeq B n` is a unit vector lying in the positive cone $C^u$. -/
theorem euSeq_props {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hμu : 1 < min (M 0 0 + M 1 0) (M 0 1 + M 1 1))
    (hdet : ∀ n, (B n).det = 1) (hMB : ∀ n i j, M i j ≤ B n i j) (n : ℤ) :
    ‖euSeq B n‖ = 1 ∧ 0 ≤ (euSeq B n).ofLp 0 ∧ 0 ≤ (euSeq B n).ofLp 1 := by
  have ht := tendsto_uApprox_euSeq hM_pos hμu hdet hMB n
  exact ⟨tendsto_nhds_unique ht.norm (by
      simpa only [(fun k ↦ (uApprox_props hM_pos hμu hMB n k).1)] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1))),
    ge_of_tendsto ((PiLp.continuous_apply 2 _ (0 : Fin 2)).continuousAt.tendsto.comp ht)
      (Eventually.of_forall fun k ↦ (uApprox_props hM_pos hμu hMB n k).2.1),
    ge_of_tendsto ((PiLp.continuous_apply 2 _ (1 : Fin 2)).continuousAt.tendsto.comp ht)
      (Eventually.of_forall fun k ↦ (uApprox_props hM_pos hμu hMB n k).2.2)⟩

/-- Time-reversed reflection transfers inverse-cone bounds to forward-cone bounds for
`revSeq B`. -/
theorem revSeq_hyp {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hμs : 1 < min (M 1 1 + M 1 0) (M 0 1 + M 0 0))
    (hdet : ∀ n, (B n).det = 1) (hMB : ∀ n i j, M i j ≤ B n i j) :
    (∀ i j, 0 < flipMat M i j) ∧
      1 < min (flipMat M 0 0 + flipMat M 1 0) (flipMat M 0 1 + flipMat M 1 1) ∧
      (∀ n, (revSeq B n).det = 1) ∧ (∀ n i j, flipMat M i j ≤ revSeq B n i j) :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simpa [flipMat] using hM_pos _ _,
    by simpa [flipMat] using hμs, fun n ↦ by rw [revSeq, det_flipMat, hdet],
    fun n i j ↦ by fin_cases i <;> fin_cases j <;> simpa [revSeq, flipMat] using hMB (-n - 1) _ _⟩

/-- `esSeq B n` is a unit vector lying in the fourth-quadrant cone $C^s$. -/
theorem esSeq_props {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hμs : 1 < min (M 1 1 + M 1 0) (M 0 1 + M 0 0))
    (hdet : ∀ n, (B n).det = 1) (hMB : ∀ n i j, M i j ≤ B n i j) (n : ℤ) :
    ‖esSeq B n‖ = 1 ∧ 0 ≤ (esSeq B n).ofLp 0 ∧ (esSeq B n).ofLp 1 ≤ 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := revSeq_hyp hM_pos hμs hdet hMB
  have hp := euSeq_props h1 h2 h3 h4 (-n)
  exact ⟨by rw [esSeq, norm_flipVecCLM, hp.1], by rw [esSeq, flipVecCLM_apply_zero]; exact hp.2.1,
    by rw [esSeq, flipVecCLM_apply_one]; exact neg_nonpos.mpr hp.2.2⟩

/-- Cocycle invariance of the unstable direction `euSeq`. -/
theorem mulE2CLM_euSeq {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hμu : 1 < min (M 0 0 + M 1 0) (M 0 1 + M 1 1))
    (hdet : ∀ n, (B n).det = 1) (hMB : ∀ n i j, M i j ≤ B n i j) (n : ℤ) :
    mulE2CLM (B n) (euSeq B n) = ‖mulE2CLM (B n) (euSeq B n)‖ • euSeq B (n + 1) := by
  have ht1 := tendsto_uApprox_euSeq hM_pos hμu hdet hMB n
  have ht2 := (tendsto_uApprox_euSeq hM_pos hμu hdet hMB (n + 1)).comp (tendsto_add_atTop_nat 1)
  have hpeu := euSeq_props hM_pos hμu hdet hMB n
  have hmul_pos : 0 < ‖mulE2CLM (B n) (euSeq B n)‖ := by
    have hcone := mulE2CLM_uCone hM_pos (hMB n) hpeu.2.1 hpeu.2.2
    have h1 := norm_e2_ge_l1_div_sqrt_two (mulE2CLM (B n) (euSeq B n))
    rw [abs_of_nonneg hcone.1, abs_of_nonneg hcone.2.1] at h1
    have hsum_ge : 1 ≤ (euSeq B n).ofLp 0 + (euSeq B n).ofLp 1 := by
      have := l1_ge_norm_e2 (euSeq B n)
      rwa [hpeu.1, abs_of_nonneg hpeu.2.1, abs_of_nonneg hpeu.2.2] at this
    exact (by positivity : 0 < min (M 0 0 + M 1 0) (M 0 1 + M 1 1) / Real.sqrt 2).trans_le
      ((div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hsum_ge (by linarith)).trans hcone.2.2 |> fun h ↦ by
          simpa using h) (Real.sqrt_nonneg 2)).trans h1)
  have hstep : ∀ k : ℕ, uApprox B (n + 1) (k + 1) =
      (‖mulE2CLM (B n) (uApprox B n k)‖)⁻¹ • mulE2CLM (B n) (uApprox B n k) := fun k ↦ by
    let v := mulE2CLM (cocycleFwd B (n - k) k) e0
    have hv_cone := cocycleFwd_uCone hM_pos hMB (n - k) k (v := e0)
      (by norm_num [e0]) (by norm_num [e0])
    have hv_pos : 0 < ‖v‖ := by
      have h1 := norm_e2_ge_l1_div_sqrt_two v
      rw [abs_of_nonneg hv_cone.1, abs_of_nonneg hv_cone.2.1] at h1
      have h2 : (min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) ^ k ≤ v.ofLp 0 + v.ofLp 1 := by
        simpa [v, e0] using hv_cone.2.2
      exact (by positivity : 0 < _ / Real.sqrt 2).trans_le
        ((div_le_div_of_nonneg_right h2 (Real.sqrt_nonneg 2)).trans h1)
    have hcoc : cocycleFwd B (n + 1 - (k + 1 : ℕ)) (k + 1) = B n * cocycleFwd B (n - k) k := by
      rw [show (n + 1 - (k + 1 : ℕ) : ℤ) = n - k by push_cast; ring, cocycleFwd]; congr 2; ring
    simp only [uApprox]; rw [hcoc, mulE2CLM_mul]
    change (‖mulE2CLM (B n) v‖)⁻¹ • mulE2CLM (B n) v =
      (‖mulE2CLM (B n) ((‖v‖)⁻¹ • v)‖)⁻¹ • mulE2CLM (B n) ((‖v‖)⁻¹ • v)
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), mul_inv, inv_inv,
      smul_smul]; congr 1; field_simp [hv_pos.ne']
  have hmul_lim := (mulE2CLM (B n)).continuous.continuousAt.tendsto.comp ht1
  have hnorm_lim := (hmul_lim.norm.inv₀ hmul_pos.ne').smul hmul_lim
  have heq : euSeq B (n + 1) = (‖mulE2CLM (B n) (euSeq B n)‖)⁻¹ • mulE2CLM (B n) (euSeq B n) :=
    tendsto_nhds_unique ht2 (by simpa only [Function.comp_def, hstep] using hnorm_lim)
  rw [heq, smul_smul, mul_inv_cancel₀ hmul_pos.ne', one_smul]

/-- Backward cocycle invariance of the stable direction `esSeq`. -/
theorem inv2_mulE2CLM_esSeq {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hμs : 1 < min (M 1 1 + M 1 0) (M 0 1 + M 0 0))
    (hdet : ∀ n, (B n).det = 1) (hMB : ∀ n i j, M i j ≤ B n i j) (n : ℤ) :
    mulE2CLM (inv2 (B n)) (esSeq B (n + 1)) =
      ‖mulE2CLM (inv2 (B n)) (esSeq B (n + 1))‖ • esSeq B n := by
  obtain ⟨h1, h2, h3, h4⟩ := revSeq_hyp hM_pos hμs hdet hMB
  have hrev := mulE2CLM_euSeq h1 h2 h3 h4 (-(n + 1))
  have hidx : (-(n + 1) : ℤ) + 1 = -n := by ring
  have hrevB : revSeq B (-(n + 1)) = flipMat (B n) := by rw [revSeq]; congr 2; ring
  rw [hidx, hrevB] at hrev
  have hval : mulE2CLM (inv2 (B n)) (esSeq B (n + 1)) =
      ‖mulE2CLM (flipMat (B n)) (euSeq (revSeq B) (-(n + 1)))‖ • esSeq B n := by
    rw [esSeq, mulE2CLM_inv2_eq_flip, flipVecCLM_invol, hrev, map_smul, esSeq]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      (euSeq_props h1 h2 h3 h4 (-n)).1, mul_one]
  rw [hval, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    (esSeq_props hM_pos hμs hdet hMB n).1, mul_one]

/-- Forward cocycle invariance of the stable direction `esSeq`. -/
theorem mulE2CLM_esSeq {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hμs : 1 < min (M 1 1 + M 1 0) (M 0 1 + M 0 0))
    (hdet : ∀ n, (B n).det = 1) (hMB : ∀ n i j, M i j ≤ B n i j) (n : ℤ) :
    mulE2CLM (B n) (esSeq B n) =
      (‖mulE2CLM (inv2 (B n)) (esSeq B (n + 1))‖)⁻¹ • esSeq B (n + 1) := by
  have hinv := inv2_mulE2CLM_esSeq hM_pos hμs hdet hMB n
  have hpos : ‖mulE2CLM (inv2 (B n)) (esSeq B (n + 1))‖ ≠ 0 := by
    intro h0
    have h1 := congrArg (mulE2CLM (B n)) hinv
    rw [h0, zero_smul, map_zero, ← mulE2CLM_mul, mul_inv2 (hdet n), mulE2CLM_one] at h1
    have hnorm := (esSeq_props hM_pos hμs hdet hMB (n + 1)).1
    rw [h1, norm_zero] at hnorm; norm_num at hnorm
  have h1 := congrArg (mulE2CLM (B n)) hinv
  rw [← mulE2CLM_mul, mul_inv2 (hdet n), mulE2CLM_one, map_smul] at h1
  have h2 := congrArg ((‖mulE2CLM (inv2 (B n)) (esSeq B (n + 1))‖)⁻¹ • ·) h1
  simpa [smul_smul, inv_mul_cancel₀ hpos] using h2.symm

private lemma cocycleFwd_euSeq_eq_norm_smul {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hμu : 1 < min (M 0 0 + M 1 0) (M 0 1 + M 1 1))
    (hdet : ∀ n, (B n).det = 1) (hMB : ∀ n i j, M i j ≤ B n i j) (n : ℤ) (m : ℕ) :
    mulE2CLM (cocycleFwd B n m) (euSeq B n) =
      ‖mulE2CLM (cocycleFwd B n m) (euSeq B n)‖ • euSeq B (n + m) := by
  induction m with
  | zero => simp [cocycleFwd, mulE2CLM_one, (euSeq_props hM_pos hμu hdet hMB n).1]
  | succ m ih =>
    rw [cocycleFwd, mulE2CLM_mul, ih, map_smul, mulE2CLM_euSeq hM_pos hμu hdet hMB (n + m),
      smul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      (euSeq_props hM_pos hμu hdet hMB (n + m + 1)).1, mul_one]
    congr 2; push_cast; ring

/-- Uniform exponential expansion of the forward cocycle along `euSeq`. -/
theorem norm_cocycleFwd_euSeq_ge {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hμu : 1 < min (M 0 0 + M 1 0) (M 0 1 + M 1 1))
    (hdet : ∀ n, (B n).det = 1) (hMB : ∀ n i j, M i j ≤ B n i j) (n : ℤ) (m : ℕ) :
    (Real.sqrt 2)⁻¹ * (min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) ^ m ≤
      ‖mulE2CLM (cocycleFwd B n m) (euSeq B n)‖ := by
  have hp := euSeq_props hM_pos hμu hdet hMB n
  have hcone := cocycleFwd_uCone hM_pos hMB n m hp.2.1 hp.2.2
  have h1 := norm_e2_ge_l1_div_sqrt_two (mulE2CLM (cocycleFwd B n m) (euSeq B n))
  rw [abs_of_nonneg hcone.1, abs_of_nonneg hcone.2.1] at h1
  have hsum : 1 ≤ (euSeq B n).ofLp 0 + (euSeq B n).ofLp 1 := by
    have := l1_ge_norm_e2 (euSeq B n)
    rwa [hp.1, abs_of_nonneg hp.2.1, abs_of_nonneg hp.2.2] at this
  have hge : (min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) ^ m ≤
      (mulE2CLM (cocycleFwd B n m) (euSeq B n)).ofLp 0 +
        (mulE2CLM (cocycleFwd B n m) (euSeq B n)).ofLp 1 := by
    have hnn : 0 ≤ (min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) ^ m := by positivity
    exact (mul_le_mul_of_nonneg_left hsum hnn).trans hcone.2.2 |> fun h ↦ by simpa using h
  rw [inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right hge (Real.sqrt_nonneg 2)).trans h1

/-- Uniform exponential contraction of the forward cocycle along `esSeq`. -/
theorem norm_cocycleFwd_esSeq_le {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hμs : 1 < min (M 1 1 + M 1 0) (M 0 1 + M 0 0))
    (hdet : ∀ n, (B n).det = 1) (hMB : ∀ n i j, M i j ≤ B n i j) (n : ℤ) (m : ℕ) :
    ‖mulE2CLM (cocycleFwd B n m) (esSeq B n)‖ ≤
      Real.sqrt 2 * (min (M 1 1 + M 1 0) (M 0 1 + M 0 0)) ^ (-(m : ℤ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := revSeq_hyp hM_pos hμs hdet hMB
  have hrev := cocycleFwd_euSeq_eq_norm_smul h1 h2 h3 h4 (-n - m) m
  have hge := norm_cocycleFwd_euSeq_ge h1 h2 h3 h4 (-n - m) m
  rw [show (-n - (m : ℤ)) + (m : ℤ) = -n by ring] at hrev
  have hbwd : mulE2CLM (cocycleBwd B n m) (esSeq B (n + m)) =
      ‖mulE2CLM (cocycleFwd (revSeq B) (-n - m) m) (euSeq (revSeq B) (-n - m))‖ • esSeq B n := by
    conv_lhs => rw [cocycleBwd_eq_flip_revSeq, esSeq, flipVecCLM_invol,
      show -(n + (m : ℤ)) = -n - (m : ℤ) by ring, hrev, map_smul, ← esSeq]
  have hpos : 0 < ‖mulE2CLM (cocycleFwd (revSeq B) (-n - m) m) (euSeq (revSeq B) (-n - m))‖ :=
    lt_of_lt_of_le (by positivity) hge
  have hfwd := congrArg (mulE2CLM (cocycleFwd B n m)) hbwd
  rw [← mulE2CLM_mul, cocycleFwd_mul_cocycleBwd hdet, mulE2CLM_one, map_smul] at hfwd
  have hnorm := congrArg norm hfwd
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
    (esSeq_props hM_pos hμs hdet hMB (n + m)).1] at hnorm
  have heq : ‖mulE2CLM (cocycleFwd B n m) (esSeq B n)‖ =
      (‖mulE2CLM (cocycleFwd (revSeq B) (-n - m) m) (euSeq (revSeq B) (-n - m))‖)⁻¹ :=
    eq_inv_of_mul_eq_one_right hnorm.symm
  rw [heq, _root_.zpow_neg, zpow_natCast]
  have hge' : (Real.sqrt 2)⁻¹ * (min (M 1 1 + M 1 0) (M 0 1 + M 0 0)) ^ m ≤
      ‖mulE2CLM (cocycleFwd (revSeq B) (-n - m) m) (euSeq (revSeq B) (-n - m))‖ := by
    simpa [flipMat] using hge
  exact (inv_anti₀ (by positivity) hge').trans_eq (by rw [mul_inv, inv_inv])

private lemma norm_cocycleBwd_euSeq_le {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM_pos : ∀ i j, 0 < M i j) (hμu : 1 < min (M 0 0 + M 1 0) (M 0 1 + M 1 1))
    (hdet : ∀ n, (B n).det = 1) (hMB : ∀ n i j, M i j ≤ B n i j) (n : ℤ) (m : ℕ) :
    ‖mulE2CLM (cocycleBwd B n m) (euSeq B (n + m))‖ ≤
      Real.sqrt 2 * (min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) ^ (-(m : ℤ)) := by
  have hfwd := cocycleFwd_euSeq_eq_norm_smul hM_pos hμu hdet hMB n m
  have hge := norm_cocycleFwd_euSeq_ge hM_pos hμu hdet hMB n m
  have hpos : 0 < ‖mulE2CLM (cocycleFwd B n m) (euSeq B n)‖ := lt_of_lt_of_le (by positivity) hge
  have hbwd := congrArg (mulE2CLM (cocycleBwd B n m)) hfwd
  rw [← mulE2CLM_mul, cocycleBwd_mul_cocycleFwd hdet, mulE2CLM_one, map_smul] at hbwd
  have hnorm := congrArg norm hbwd
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, (euSeq_props hM_pos hμu hdet hMB n).1] at hnorm
  have heq : ‖mulE2CLM (cocycleBwd B n m) (euSeq B (n + m))‖ =
      (‖mulE2CLM (cocycleFwd B n m) (euSeq B n)‖)⁻¹ := eq_inv_of_mul_eq_one_right hnorm.symm
  rw [heq, _root_.zpow_neg, zpow_natCast]
  exact (inv_anti₀ (by positivity) hge).trans_eq (by rw [mul_inv, inv_inv])

/-- Uniform lower bound on the transversality determinant $|\det_2(e_n^u, e_n^s)|$. -/
theorem abs_det2_euSeq_esSeq_ge {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ} {K : ℝ}
    (hM_pos : ∀ i j, 0 < M i j)
    (hμu : 1 < min (M 0 0 + M 1 0) (M 0 1 + M 1 1))
    (hμs : 1 < min (M 1 1 + M 1 0) (M 0 1 + M 0 0))
    (hdet : ∀ n, (B n).det = 1) (hMB : ∀ n i j, M i j ≤ B n i j)
    (hK_pos : 0 < K) (hBK : ∀ n i j, B n i j ≤ K) (n : ℤ) :
    min (min (M 0 0) (M 0 1)) (min (M 1 0) (M 1 1)) / (Real.sqrt 2 * K) ≤
      |det2 (euSeq B n) (esSeq B n)| := by
  set mMin := min (min (M 0 0) (M 0 1)) (min (M 1 0) (M 1 1))
  have hmMin_pos : 0 < mMin :=
    lt_min (lt_min (hM_pos 0 0) (hM_pos 0 1)) (lt_min (hM_pos 1 0) (hM_pos 1 1))
  let u := euSeq B (n - 1)
  have hu := euSeq_props hM_pos hμu hdet hMB (n - 1)
  let v := mulE2CLM (B (n - 1)) u
  have hv_eq : v = ‖v‖ • euSeq B n := by
    have h := mulE2CLM_euSeq hM_pos hμu hdet hMB (n - 1); rwa [sub_add_cancel] at h
  have hv0_ge : mMin * (u.ofLp 0 + u.ofLp 1) ≤ v.ofLp 0 := by
    rw [mulE2CLM_apply_zero]
    have h00 : mMin ≤ B (n - 1) 0 0 :=
      ((min_le_left _ _).trans (min_le_left _ _)).trans (hMB _ _ _)
    have h01 : mMin ≤ B (n - 1) 0 1 :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (hMB _ _ _)
    nlinarith [hu.2.1, hu.2.2]
  have hv1_ge : mMin * (u.ofLp 0 + u.ofLp 1) ≤ v.ofLp 1 := by
    rw [mulE2CLM_apply_one]
    have h10 : mMin ≤ B (n - 1) 1 0 :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans (hMB _ _ _)
    have h11 : mMin ≤ B (n - 1) 1 1 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (hMB _ _ _)
    nlinarith [hu.2.1, hu.2.2]
  have hv0_le : v.ofLp 0 ≤ K * (u.ofLp 0 + u.ofLp 1) := by
    rw [mulE2CLM_apply_zero]; nlinarith [hu.2.1, hu.2.2, hBK (n - 1) 0 0, hBK (n - 1) 0 1]
  have hv1_le : v.ofLp 1 ≤ K * (u.ofLp 0 + u.ofLp 1) := by
    rw [mulE2CLM_apply_one]; nlinarith [hu.2.1, hu.2.2, hBK (n - 1) 1 0, hBK (n - 1) 1 1]
  have hu_sum : 0 < u.ofLp 0 + u.ofLp 1 := by
    have := l1_ge_norm_e2 u
    rw [hu.1, abs_of_nonneg hu.2.1, abs_of_nonneg hu.2.2] at this; linarith
  have hv0_pos : 0 < v.ofLp 0 := (mul_pos hmMin_pos hu_sum).trans_le hv0_ge
  have hv1_pos : 0 < v.ofLp 1 := (mul_pos hmMin_pos hu_sum).trans_le hv1_ge
  have hv_norm_le : ‖v‖ ≤ Real.sqrt 2 * K * (u.ofLp 0 + u.ofLp 1) := by
    have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt 2 * K * (u.ofLp 0 + u.ofLp 1)) ^ 2 := by
      rw [norm_sq_e2, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [hv0_pos, hv1_pos, hv0_le, hv1_le]
    have hrhs : 0 ≤ Real.sqrt 2 * K * (u.ofLp 0 + u.ofLp 1) := by positivity
    nlinarith [norm_nonneg v]
  have hv_norm_pos : 0 < ‖v‖ := by
    have hsq : 0 < ‖v‖ ^ 2 := by rw [norm_sq_e2]; nlinarith [hv0_pos, hv1_pos]
    nlinarith [norm_nonneg v]
  have heu_ge : ∀ i : Fin 2, mMin / (Real.sqrt 2 * K) ≤ (euSeq B n).ofLp i := fun i ↦ by
    have h1 : (euSeq B n).ofLp i = v.ofLp i / ‖v‖ := by
      have hc := congrArg (fun x : E2 ↦ x.ofLp i) hv_eq
      simp only [PiLp.smul_apply, smul_eq_mul] at hc
      rw [hc, mul_div_cancel_left₀ _ hv_norm_pos.ne']
    have hvi : mMin * (u.ofLp 0 + u.ofLp 1) ≤ v.ofLp i := by fin_cases i <;> assumption
    rw [h1, div_le_div_iff₀ (by positivity) hv_norm_pos]
    calc mMin * ‖v‖ ≤ mMin * (Real.sqrt 2 * K * (u.ofLp 0 + u.ofLp 1)) :=
          mul_le_mul_of_nonneg_left hv_norm_le hmMin_pos.le
      _ = Real.sqrt 2 * K * (mMin * (u.ofLp 0 + u.ofLp 1)) := by ring
      _ ≤ v.ofLp i * (Real.sqrt 2 * K) := by
          rw [mul_comm (v.ofLp i)]; exact mul_le_mul_of_nonneg_left hvi (by positivity)
  have hes := esSeq_props hM_pos hμs hdet hMB n
  have hes_sum : 1 ≤ (esSeq B n).ofLp 0 - (esSeq B n).ofLp 1 := by
    have := l1_ge_norm_e2 (esSeq B n)
    rwa [hes.1, abs_of_nonneg hes.2.1, abs_of_nonpos hes.2.2, ← sub_eq_add_neg] at this
  have hdet_nonpos : det2 (euSeq B n) (esSeq B n) ≤ 0 := by
    rw [det2]; have heu := euSeq_props hM_pos hμu hdet hMB n
    nlinarith [heu.2.1, heu.2.2, hes.2.1, hes.2.2]
  rw [abs_of_nonpos hdet_nonpos, det2]
  have hneg : 0 ≤ -(esSeq B n).ofLp 1 := neg_nonneg.mpr hes.2.2
  have hα_nn : 0 ≤ mMin / (Real.sqrt 2 * K) := by positivity
  calc mMin / (Real.sqrt 2 * K)
      ≤ mMin / (Real.sqrt 2 * K) * ((esSeq B n).ofLp 0 + -(esSeq B n).ofLp 1) := by nlinarith
    _ = mMin / (Real.sqrt 2 * K) * (esSeq B n).ofLp 0 +
          mMin / (Real.sqrt 2 * K) * (-(esSeq B n).ofLp 1) := by ring
    _ ≤ (euSeq B n).ofLp 1 * (esSeq B n).ofLp 0 +
          (euSeq B n).ofLp 0 * (-(esSeq B n).ofLp 1) :=
        add_le_add (mul_le_mul_of_nonneg_right (heu_ge 1) hes.2.1)
          (mul_le_mul_of_nonneg_right (heu_ge 0) hneg)
    _ = -((euSeq B n).ofLp 0 * (esSeq B n).ofLp 1 - (euSeq B n).ofLp 1 * (esSeq B n).ofLp 0) := by
        ring

/-- Oblique projection onto the unstable direction `euSeq B n` parallel to `esSeq B n`. -/
noncomputable def projU (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ)
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (det2 v (esSeq B n) / det2 (euSeq B n) (esSeq B n)) • euSeq B n

/-- Definitional unfolding of `projU`. -/
lemma projU_def (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) (v : EuclideanSpace ℝ (Fin 2)) :
    projU B n v = (det2 v (esSeq B n) / det2 (euSeq B n) (esSeq B n)) • euSeq B n := rfl

/-- Oblique projection onto the stable direction `esSeq B n` parallel to `euSeq B n`. -/
noncomputable def projS (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ)
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (det2 (euSeq B n) v / det2 (euSeq B n) (esSeq B n)) • esSeq B n

/-- Definitional unfolding of `projS`. -/
lemma projS_def (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) (v : EuclideanSpace ℝ (Fin 2)) :
    projS B n v = (det2 (euSeq B n) v / det2 (euSeq B n) (esSeq B n)) • esSeq B n := rfl

private lemma projU_add_projS {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ} {n : ℤ}
    (hne : det2 (euSeq B n) (esSeq B n) ≠ 0) (v : E2) :
    projU B n v + projS B n v = v := by
  ext i
  simp only [projU, projS, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hne]
  rw [det2, det2, det2]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> ring

private lemma projU_sub (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) (u v : E2) :
    projU B n (u - v) = projU B n u - projU B n v := by
  ext i; simp only [projU, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, det2]; ring

private lemma projS_sub (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (n : ℤ) (u v : E2) :
    projS B n (u - v) = projS B n u - projS B n v := by
  ext i; simp only [projS, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, det2]; ring

/-- Stable summand of the discrete Green's operator for a positive-cone cocycle. -/
noncomputable def greenS (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin 2)) (n : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  ∑' j : ℕ, mulE2CLM (cocycleFwd B (n - j) j) (projS B (n - j) (w (n - j - 1)))

/-- Definitional unfolding of `greenS`. -/
lemma greenS_def (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin 2)) (n : ℤ) :
    greenS B w n =
      ∑' j : ℕ, mulE2CLM (cocycleFwd B (n - j) j) (projS B (n - j) (w (n - j - 1))) := rfl

/-- Unstable summand of the discrete Green's operator for a positive-cone cocycle. -/
noncomputable def greenU (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin 2)) (n : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  - ∑' j : ℕ, mulE2CLM (cocycleBwd B n (j + 1)) (projU B (n + (j + 1 : ℕ)) (w (n + j)))

/-- Definitional unfolding of `greenU`. -/
lemma greenU_def (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin 2)) (n : ℤ) :
    greenU B w n =
      - ∑' j : ℕ, mulE2CLM (cocycleBwd B n (j + 1)) (projU B (n + (j + 1 : ℕ)) (w (n + j))) := rfl

/-- Discrete Green's operator inverting `(L v)_n = v_{n+1} - B_n v_n` on bounded sequences. -/
noncomputable def greenOp (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin 2)) (n : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  greenS B w n + greenU B w n

/-- Definitional unfolding of `greenOp`. -/
lemma greenOp_def (B : ℤ → Matrix (Fin 2) (Fin 2) ℝ)
    (w : ℤ → EuclideanSpace ℝ (Fin 2)) (n : ℤ) :
    greenOp B w n = greenS B w n + greenU B w n := rfl

/-- Uniform bound, coboundary inversion, and linearity on bounded sequences for `greenOp`. -/
theorem greenOp_props {M : Matrix (Fin 2) (Fin 2) ℝ}
    {B : ℤ → Matrix (Fin 2) (Fin 2) ℝ} {K R : ℝ}
    (hM_pos : ∀ i j, 0 < M i j)
    (hμu : 1 < min (M 0 0 + M 1 0) (M 0 1 + M 1 1))
    (hμs : 1 < min (M 1 1 + M 1 0) (M 0 1 + M 0 0))
    (hdet : ∀ n, (B n).det = 1) (hMB : ∀ n i j, M i j ≤ B n i j)
    (hK_pos : 0 < K) (hBK : ∀ n i j, B n i j ≤ K)
    {w : ℤ → EuclideanSpace ℝ (Fin 2)} (hR : 0 ≤ R) (hw : ∀ n, ‖w n‖ ≤ R) :
    let μ := min (min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) (min (M 1 1 + M 1 0) (M 0 1 + M 0 0))
    let α := min (min (M 0 0) (M 0 1)) (min (M 1 0) (M 1 1)) / (Real.sqrt 2 * K)
    (∀ n, ‖greenOp B w n‖ ≤ (2 * Real.sqrt 2 * α⁻¹ / (1 - μ⁻¹)) * R) ∧
    (∀ n, greenOp B w (n + 1) - mulE2CLM (B n) (greenOp B w n) = w n) ∧
    (∀ w' : ℤ → EuclideanSpace ℝ (Fin 2), (∀ n, ‖w' n‖ ≤ R) →
      ∀ n, greenOp B (fun k ↦ w k - w' k) n = greenOp B w n - greenOp B w' n) := by
  intro μ α
  have hμ_gt : 1 < μ := lt_min hμu hμs
  have hμ_inv_lt : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ_gt
  have hμ_inv_nn : 0 ≤ μ⁻¹ := inv_nonneg.mpr (by linarith)
  have hα_pos : 0 < α := by
    have hm : 0 < min (min (M 0 0) (M 0 1)) (min (M 1 0) (M 1 1)) :=
      lt_min (lt_min (hM_pos 0 0) (hM_pos 0 1)) (lt_min (hM_pos 1 0) (hM_pos 1 1))
    positivity
  have hα_le : ∀ n, α ≤ |det2 (euSeq B n) (esSeq B n)| :=
    abs_det2_euSeq_esSeq_ge hM_pos hμu hμs hdet hMB hK_pos hBK
  have htermS_le : ∀ (u : ℤ → E2) (Ru : ℝ), 0 ≤ Ru → (∀ k, ‖u k‖ ≤ Ru) → ∀ (n : ℤ) (j : ℕ),
      ‖mulE2CLM (cocycleFwd B (n - j) j) (projS B (n - j) (u (n - j - 1)))‖ ≤
        (Real.sqrt 2 * α⁻¹ * Ru) * (μ⁻¹) ^ j := fun u Ru hRu hu n j ↦ by
    rw [projS, map_smul, norm_smul, Real.norm_eq_abs, abs_div]
    have hnum : |det2 (euSeq B (n - j)) (u (n - j - 1))| ≤ Ru := by
      have := abs_det2_le_norm_mul (euSeq B (n - j)) (u (n - j - 1))
      rw [(euSeq_props hM_pos hμu hdet hMB (n - j)).1, one_mul] at this
      exact this.trans (hu _)
    have hc_le : |det2 (euSeq B (n - j)) (u (n - j - 1))| /
        |det2 (euSeq B (n - j)) (esSeq B (n - j))| ≤ α⁻¹ * Ru := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul (inv_anti₀ hα_pos (hα_le _)) hnum (abs_nonneg _) (inv_nonneg.mpr hα_pos.le)
    have hpow : (min (M 1 1 + M 1 0) (M 0 1 + M 0 0)) ^ (-(j : ℤ)) ≤ (μ⁻¹) ^ j := by
      rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) (min_le_right _ _)) j
    calc _ ≤ (α⁻¹ * Ru) * (Real.sqrt 2 * (μ⁻¹) ^ j) :=
          mul_le_mul hc_le ((norm_cocycleFwd_esSeq_le hM_pos hμs hdet hMB (n - j) j).trans
            (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg 2))) (norm_nonneg _) (by positivity)
      _ = (Real.sqrt 2 * α⁻¹ * Ru) * (μ⁻¹) ^ j := by ring
  have htermU_le : ∀ (u : ℤ → E2) (Ru : ℝ), 0 ≤ Ru → (∀ k, ‖u k‖ ≤ Ru) → ∀ (n : ℤ) (j : ℕ),
      ‖mulE2CLM (cocycleBwd B n (j + 1)) (projU B (n + (j + 1 : ℕ)) (u (n + j)))‖ ≤
        (Real.sqrt 2 * α⁻¹ * Ru) * (μ⁻¹) ^ j := fun u Ru hRu hu n j ↦ by
    rw [projU, map_smul, norm_smul, Real.norm_eq_abs, abs_div]
    have hnum : |det2 (u (n + j)) (esSeq B (n + (j + 1 : ℕ)))| ≤ Ru := by
      have := abs_det2_le_norm_mul (u (n + j)) (esSeq B (n + (j + 1 : ℕ)))
      rw [(esSeq_props hM_pos hμs hdet hMB _).1, mul_one] at this
      exact this.trans (hu _)
    have hc_le : |det2 (u (n + j)) (esSeq B (n + (j + 1 : ℕ)))| /
        |det2 (euSeq B (n + (j + 1 : ℕ))) (esSeq B (n + (j + 1 : ℕ)))| ≤ α⁻¹ * Ru := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul (inv_anti₀ hα_pos (hα_le _)) hnum (abs_nonneg _) (inv_nonneg.mpr hα_pos.le)
    have hpow : (min (M 0 0 + M 1 0) (M 0 1 + M 1 1)) ^ (-((j + 1 : ℕ) : ℤ)) ≤ (μ⁻¹) ^ j := by
      rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
      exact (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) (min_le_left _ _))
        (j + 1)).trans (pow_le_pow_of_le_one hμ_inv_nn hμ_inv_lt.le (Nat.le_succ j))
    calc _ ≤ (α⁻¹ * Ru) * (Real.sqrt 2 * (μ⁻¹) ^ j) :=
          mul_le_mul hc_le ((norm_cocycleBwd_euSeq_le hM_pos hμu hdet hMB n (j + 1)).trans
            (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg 2))) (norm_nonneg _) (by positivity)
      _ = (Real.sqrt 2 * α⁻¹ * Ru) * (μ⁻¹) ^ j := by ring
  have hsumS : ∀ (u : ℤ → E2) (Ru : ℝ), 0 ≤ Ru → (∀ k, ‖u k‖ ≤ Ru) → ∀ n : ℤ,
      Summable (fun j : ℕ ↦ mulE2CLM (cocycleFwd B (n - j) j) (projS B (n - j) (u (n - j - 1)))) :=
    fun u Ru hRu hu n ↦ Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hμ_inv_nn hμ_inv_lt).mul_left (Real.sqrt 2 * α⁻¹ * Ru))
      (htermS_le u Ru hRu hu n)
  have hsumU : ∀ (u : ℤ → E2) (Ru : ℝ), 0 ≤ Ru → (∀ k, ‖u k‖ ≤ Ru) → ∀ n : ℤ,
      Summable (fun j : ℕ ↦
        mulE2CLM (cocycleBwd B n (j + 1)) (projU B (n + (j + 1 : ℕ)) (u (n + j)))) :=
    fun u Ru hRu hu n ↦ Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hμ_inv_nn hμ_inv_lt).mul_left (Real.sqrt 2 * α⁻¹ * Ru))
      (htermU_le u Ru hRu hu n)
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun w' hw' n ↦ ?_⟩
  · have hns : ‖greenS B w n‖ ≤ (Real.sqrt 2 * α⁻¹ * R) * (1 - μ⁻¹)⁻¹ := by
      have h2 := Summable.tsum_le_tsum (htermS_le w R hR hw n) (hsumS w R hR hw n).norm
        ((summable_geometric_of_lt_one hμ_inv_nn hμ_inv_lt).mul_left (Real.sqrt 2 * α⁻¹ * R))
      rw [tsum_mul_left, tsum_geometric_of_lt_one hμ_inv_nn hμ_inv_lt] at h2
      exact (norm_tsum_le_tsum_norm (hsumS w R hR hw n).norm).trans h2
    have hnu : ‖greenU B w n‖ ≤ (Real.sqrt 2 * α⁻¹ * R) * (1 - μ⁻¹)⁻¹ := by
      rw [greenU, norm_neg]
      have h2 := Summable.tsum_le_tsum (htermU_le w R hR hw n) (hsumU w R hR hw n).norm
        ((summable_geometric_of_lt_one hμ_inv_nn hμ_inv_lt).mul_left (Real.sqrt 2 * α⁻¹ * R))
      rw [tsum_mul_left, tsum_geometric_of_lt_one hμ_inv_nn hμ_inv_lt] at h2
      exact (norm_tsum_le_tsum_norm (hsumU w R hR hw n).norm).trans h2
    calc ‖greenOp B w n‖ ≤ ‖greenS B w n‖ + ‖greenU B w n‖ := norm_add_le _ _
      _ ≤ (Real.sqrt 2 * α⁻¹ * R) * (1 - μ⁻¹)⁻¹ + (Real.sqrt 2 * α⁻¹ * R) * (1 - μ⁻¹)⁻¹ :=
          add_le_add hns hnu
      _ = (2 * Real.sqrt 2 * α⁻¹ / (1 - μ⁻¹)) * R := by ring
  · have hS_eq : greenS B w (n + 1) - mulE2CLM (B n) (greenS B w n) = projS B (n + 1) (w n) := by
      rw [greenS, (hsumS w R hR hw (n + 1)).tsum_eq_zero_add]
      have h0 : mulE2CLM (cocycleFwd B (n + 1 - (0 : ℕ)) 0)
          (projS B (n + 1 - (0 : ℕ)) (w (n + 1 - (0 : ℕ) - 1))) = projS B (n + 1) (w n) := by
        simp [cocycleFwd, mulE2CLM_one]
      rw [h0, greenS, (mulE2CLM (B n)).map_tsum (hsumS w R hR hw n)]
      have htail : (∑' j : ℕ, mulE2CLM (cocycleFwd B (n + 1 - (j + 1 : ℕ)) (j + 1))
            (projS B (n + 1 - (j + 1 : ℕ)) (w (n + 1 - (j + 1 : ℕ) - 1)))) =
          ∑' j : ℕ, mulE2CLM (B n)
            (mulE2CLM (cocycleFwd B (n - j) j) (projS B (n - j) (w (n - j - 1)))) := by
        refine tsum_congr fun j ↦ ?_
        have hidx : (n + 1 - (j + 1 : ℕ) : ℤ) = n - j := by push_cast; ring
        rw [hidx, cocycleFwd, mulE2CLM_mul, show (n - (j : ℤ)) + (j : ℤ) = n by ring]
      rw [htail, add_sub_cancel_right]
    have hU_eq : greenU B w (n + 1) - mulE2CLM (B n) (greenU B w n) = projU B (n + 1) (w n) := by
      have hclm : mulE2CLM (B n) (greenU B w n) =
          - ∑' j : ℕ, mulE2CLM (B n)
            (mulE2CLM (cocycleBwd B n (j + 1)) (projU B (n + (j + 1 : ℕ)) (w (n + j)))) := by
        rw [greenU, map_neg, (mulE2CLM (B n)).map_tsum (hsumU w R hR hw n)]
      have hsimp : (fun j : ℕ ↦ mulE2CLM (B n)
            (mulE2CLM (cocycleBwd B n (j + 1)) (projU B (n + (j + 1 : ℕ)) (w (n + j))))) =
          fun j : ℕ ↦ mulE2CLM (cocycleBwd B (n + 1) j)
            (projU B (n + (j + 1 : ℕ)) (w (n + j))) := by
        funext j
        rw [← mulE2CLM_mul, cocycleBwd, ← Matrix.mul_assoc, mul_inv2 (hdet n), Matrix.one_mul]
      have hsum_shifted : Summable (fun j : ℕ ↦ mulE2CLM (cocycleBwd B (n + 1) j)
          (projU B (n + (j + 1 : ℕ)) (w (n + j)))) :=
        hsimp ▸ (mulE2CLM (B n)).summable (hsumU w R hR hw n)
      rw [hclm, hsimp, hsum_shifted.tsum_eq_zero_add]
      have h0 : mulE2CLM (cocycleBwd B (n + 1) 0)
          (projU B (n + (0 + 1 : ℕ)) (w (n + (0 : ℕ)))) = projU B (n + 1) (w n) := by
        simp [cocycleBwd, mulE2CLM_one]
      rw [h0]
      have htail : (∑' j : ℕ, mulE2CLM (cocycleBwd B (n + 1) (j + 1))
            (projU B (n + (j + 1 + 1 : ℕ)) (w (n + (j + 1 : ℕ))))) =
          ∑' j : ℕ, mulE2CLM (cocycleBwd B (n + 1) (j + 1))
            (projU B ((n + 1) + (j + 1 : ℕ)) (w ((n + 1) + j))) := by
        refine tsum_congr fun j ↦ ?_
        rw [show n + (j + 1 + 1 : ℕ) = (n + 1) + (j + 1 : ℕ) by push_cast; ring,
          show n + (j + 1 : ℕ) = (n + 1) + j by push_cast; ring]
      rw [htail, greenU]; abel
    have hdet_ne : det2 (euSeq B (n + 1)) (esSeq B (n + 1)) ≠ 0 :=
      abs_pos.mp (hα_pos.trans_le (hα_le (n + 1)))
    calc greenOp B w (n + 1) - mulE2CLM (B n) (greenOp B w n)
        = (greenS B w (n + 1) - mulE2CLM (B n) (greenS B w n)) +
            (greenU B w (n + 1) - mulE2CLM (B n) (greenU B w n)) := by
          rw [greenOp, greenOp, map_add]; abel
      _ = projS B (n + 1) (w n) + projU B (n + 1) (w n) := by rw [hS_eq, hU_eq]
      _ = w n := by rw [add_comm, projU_add_projS hdet_ne]
  · have hsubS : greenS B (fun k ↦ w k - w' k) n = greenS B w n - greenS B w' n := by
      simp only [greenS, projS_sub, map_sub]
      exact (hsumS w R hR hw n).tsum_sub (hsumS w' R hR hw' n)
    have hsubU : greenU B (fun k ↦ w k - w' k) n = greenU B w n - greenU B w' n := by
      simp only [greenU, projU_sub, map_sub]
      rw [(hsumU w R hR hw n).tsum_sub (hsumU w' R hR hw' n)]; abel
    rw [greenOp, greenOp, greenOp, hsubS, hsubU]; abel


end Dynamics

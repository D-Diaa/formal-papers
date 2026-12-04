module

public import Mathlib.Tactic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Analysis.FredholmDeterminant.FiniteMinorSeries
public import PaperLib.Optimization.IntegerProgramming.SmallSolution

@[expose] public section

/-!
# Muroga's Integer-Weight Theorem for Linear Threshold Gates

This module formalizes Muroga's theorem on the integer-weight complexity of linear threshold
functions: every real-weight linear threshold function `f : {0, 1}^n → {0, 1}` can be computed by
an integer-weight linear threshold gate whose weights satisfy the Hadamard-derived bound
`|w_i| ≤ (n + 1)^((n + 1) / 2) / 2^n`, and whose threshold satisfies
`|θ| ≤ (n + 1) * (n + 1)^((n + 1) / 2) / 2^n` (with both weights and threshold bounded by
`2^((n + 1) * log₂ (n + 1))`). On the `{-1, +1}^n` domain, both the integer weights and the
integer threshold satisfy the sharp bound `(n + 1)^((n + 1) / 2) / 2^n`.

## Proof Outline

1. **Hadamard bound and `2^n`-divisibility**: Every `(n + 1) × (n + 1)` matrix with entries in
   `{-1, +1}` has determinant divisible by `2^n` (obtained by subtracting the last column from the
   first `n` columns) and magnitude at most `(n + 1)^((n + 1) / 2)` by Hadamard's inequality.
2. **Threshold polyhedron**: A non-constant linear threshold function `f` defines a nonempty,
   pointed halfspace polyhedron of separating `(w, c) ∈ ℝ^(n + 1)` over `{-1, +1}^n` with
   constraint matrix entries in `{-1, +1}` and right-hand side `-1`.
3. **Extreme point & Cramer's rule**: An extreme point of this polyhedron satisfies an invertible
   `(n + 1) × (n + 1)` subsystem `M v = -1`. Dividing Cramer's integer solution by `2^n` yields
   integer `{-1, +1}` weights and bias of magnitude at most `(n + 1)^((n + 1) / 2) / 2^n`.
4. **Domain conversion**: Translating back to `{0, 1}^n` preserves the integer weights and yields
   an integer threshold bounded by `(n + 1) * (n + 1)^((n + 1) / 2) / 2^n`.
-/

namespace PaperLib.Computability.Circuit.MurogaThreshold

open Matrix

/-! ### Boolean Encodings and Linear Threshold Gates -/

/-- Encodes a Boolean value as `0` or `1` in `ℤ`. -/
def boolToZeroOneInt (b : Bool) : ℤ :=
  if b then 1 else 0

/-- Encodes a Boolean value as `0` or `1` in `ℝ`. -/
def boolToZeroOne (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Encodes a Boolean value as `-1` or `+1` in `ℤ`. -/
def boolToPmOneInt (b : Bool) : ℤ :=
  if b then 1 else -1

/-- Encodes a Boolean value as `-1` or `+1` in `ℝ`. -/
def boolToPmOne (b : Bool) : ℝ :=
  if b then 1 else -1

@[simp]
lemma boolToZeroOne_eq_cast (b : Bool) : boolToZeroOne b = (boolToZeroOneInt b : ℝ) := by
  cases b <;> simp [boolToZeroOne, boolToZeroOneInt]

@[simp]
lemma boolToPmOne_eq_cast (b : Bool) : boolToPmOne b = (boolToPmOneInt b : ℝ) := by
  cases b <;> simp [boolToPmOne, boolToPmOneInt]

lemma boolToPmOneInt_eq_two_mul_sub_one (b : Bool) :
    boolToPmOneInt b = 2 * boolToZeroOneInt b - 1 := by
  cases b <;> simp [boolToPmOneInt, boolToZeroOneInt]

lemma boolToPmOne_eq_two_mul_sub_one (b : Bool) :
    boolToPmOne b = 2 * boolToZeroOne b - 1 := by
  cases b <;> norm_num [boolToPmOne, boolToZeroOne]

lemma boolToPmOneInt_mem (b : Bool) : boolToPmOneInt b = 1 ∨ boolToPmOneInt b = -1 := by
  cases b <;> simp [boolToPmOneInt]

/-- A real-weight linear threshold gate on `n` Boolean inputs over `{0, 1}^n`. -/
structure RealThresholdGate (n : ℕ) where
  /-- The real weights assigned to the `n` input wires. -/
  weights : Fin n → ℝ
  /-- The real threshold value. -/
  threshold : ℝ

/-- Evaluates a real-weight linear threshold gate on `x ∈ {0, 1}^n`: outputs `true` iff
`∑ i, weights i * x_i ≥ threshold`. -/
noncomputable def RealThresholdGate.eval {n : ℕ} (g : RealThresholdGate n)
    (x : Fin n → Bool) : Bool :=
  open Classical in
  decide (g.threshold ≤ ∑ i : Fin n, g.weights i * boolToZeroOne (x i))

/-- A real-weight linear threshold gate computes `f` if it agrees with `f` on all inputs. -/
def RealThresholdGate.Computes {n : ℕ} (g : RealThresholdGate n)
    (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, g.eval x = f x

/-- A Boolean function `f : {0, 1}^n → {0, 1}` is a linear threshold function if some
real-weight linear threshold gate computes it. -/
def IsLinearThreshold {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ g : RealThresholdGate n, g.Computes f

/-- An integer-weight linear threshold gate on `n` Boolean inputs over `{0, 1}^n`. -/
structure IntThresholdGate (n : ℕ) where
  /-- The integer weights assigned to the `n` input wires. -/
  weights : Fin n → ℤ
  /-- The integer threshold value. -/
  threshold : ℤ

/-- Evaluates an integer-weight linear threshold gate on `x ∈ {0, 1}^n`: outputs `true` iff
`∑ i, weights i * x_i ≥ threshold`. -/
def IntThresholdGate.eval {n : ℕ} (g : IntThresholdGate n) (x : Fin n → Bool) : Bool :=
  decide (g.threshold ≤ ∑ i : Fin n, g.weights i * boolToZeroOneInt (x i))

/-- An integer-weight linear threshold gate computes `f` if it agrees with `f` on all inputs. -/
def IntThresholdGate.Computes {n : ℕ} (g : IntThresholdGate n)
    (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x : Fin n → Bool, g.eval x = f x

/-- Casts an integer-weight threshold gate to a real-weight threshold gate. -/
def IntThresholdGate.toReal {n : ℕ} (g : IntThresholdGate n) : RealThresholdGate n where
  weights i := (g.weights i : ℝ)
  threshold := (g.threshold : ℝ)

lemma IntThresholdGate.eval_toReal {n : ℕ} (g : IntThresholdGate n) (x : Fin n → Bool) :
    g.toReal.eval x = g.eval x := by
  classical
  simp only [RealThresholdGate.eval, IntThresholdGate.eval, IntThresholdGate.toReal,
    boolToZeroOne_eq_cast]
  have hcast :
      (∑ i : Fin n, (g.weights i : ℝ) * (boolToZeroOneInt (x i) : ℝ)) =
        ((∑ i : Fin n, g.weights i * boolToZeroOneInt (x i) : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  exact decide_eq_decide.mpr Int.cast_le

/-! ### Muroga's Explicit Weight Bound -/

/-- Muroga's explicit determinant-based weight bound `(n + 1)^((n + 1) / 2) / 2^n`. -/
noncomputable def murogaBound (n : ℕ) : ℝ :=
  ((n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2)) / (2 : ℝ) ^ n

lemma murogaBound_nonneg (n : ℕ) : 0 ≤ murogaBound n := by
  unfold murogaBound
  positivity

/-- For every natural number `n`, `4^n ≤ (n + 1)^(n + 1)`. -/
lemma four_pow_le_succ_pow_succ (n : ℕ) : 4 ^ n ≤ (n + 1) ^ (n + 1) := by
  match n with
  | 0 | 1 | 2 => norm_num
  | n + 3 =>
    calc
      4 ^ (n + 3) ≤ (n + 3 + 1) ^ (n + 3) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (n + 3 + 1) ^ (n + 3 + 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Muroga's bound is always at least `1`. -/
lemma one_le_murogaBound (n : ℕ) : 1 ≤ murogaBound n := by
  unfold murogaBound
  rw [one_le_div (by positivity)]
  have h1 : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h2 : ((n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2)) ^ 2 = (n + 1 : ℝ) ^ (n + 1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
    have hdiv : ((n + 1 : ℝ) / 2) * 2 = ((n + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hdiv, Real.rpow_natCast]
  have h3 : (4 : ℝ) ^ n ≤ (n + 1 : ℝ) ^ (n + 1) := by
    exact_mod_cast four_pow_le_succ_pow_succ n
  have hpos1 : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  have hpos2 : (0 : ℝ) ≤ (n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2) := by positivity
  nlinarith

/-- Muroga's bound is bounded above by `(n + 1)^(n + 1)`. -/
lemma murogaBound_le_pow (n : ℕ) : murogaBound n ≤ (n + 1 : ℝ) ^ (n + 1) := by
  unfold murogaBound
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc
    ((n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2)) / (2 : ℝ) ^ n
      ≤ (n + 1 : ℝ) ^ ((n + 1 : ℝ) / 2) :=
        div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    _ ≤ (n + 1 : ℝ) ^ ((n + 1 : ℕ) : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le
        · linarith
        · push_cast
          linarith
    _ = (n + 1 : ℝ) ^ (n + 1) := Real.rpow_natCast _ _

/-- `(n + 1) * murogaBound n ≤ (n + 1)^(n + 1)` for all `n`. -/
lemma mul_murogaBound_le_pow (n : ℕ) :
    (n + 1 : ℝ) * murogaBound n ≤ (n + 1 : ℝ) ^ (n + 1) := by
  rcases n with _ | k
  · norm_num [murogaBound]
  · unfold murogaBound
    set x : ℝ := ((k + 1 : ℕ) : ℝ) + 1
    have hx_pos : 0 < x := by positivity
    have hx_ge1 : 1 ≤ x := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      dsimp [x]
      push_cast
      linarith
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    calc
      x * (x ^ (x / 2) / (2 : ℝ) ^ (k + 1))
          ≤ x * x ^ (x / 2) := by
            gcongr
            exact div_le_self (by positivity) h2
      _ = x ^ (1 : ℝ) * x ^ (x / 2) := by rw [Real.rpow_one]
      _ = x ^ (1 + x / 2) := by rw [← Real.rpow_add hx_pos]
      _ ≤ x ^ (((k + 1 + 1 : ℕ) : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le hx_ge1
            have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            dsimp [x]
            push_cast
            linarith
      _ = x ^ (k + 1 + 1) := by rw [Real.rpow_natCast]

/-- Rewrites `(n + 1)^(n + 1)` as `2^((n + 1) * log₂ (n + 1))`. -/
lemma succ_pow_eq_two_rpow_logb (n : ℕ) :
    (n + 1 : ℝ) ^ (n + 1) = (2 : ℝ) ^ ((n + 1 : ℝ) * Real.logb 2 (n + 1)) := by
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) hpos, ← Real.rpow_natCast]
  push_cast
  rfl

/-! ### Hadamard's Bound and `2^n`-Divisibility for `{-1, +1}` Matrices -/

/-- Hadamard's determinant bound for an `m × m` integer matrix with entries in `{-1, +1}`. -/
lemma hadamard_det_pmOne {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : ∀ i j, B i j = 1 ∨ B i j = -1) :
    |(B.det : ℝ)| ≤ (m : ℝ) ^ ((m : ℝ) / 2) := by
  let A : Matrix (Fin m) (Fin m) ℝ := B.map (Int.castRingHom ℝ)
  have hdet : A.det = (B.det : ℝ) := by
    simpa [A] using ((Int.castRingHom ℝ).map_det B).symm
  have hA : ∀ i j, ‖A i j‖ ≤ (1 : ℝ) := by
    intro i j
    rcases hB i j with h | h <;> simp [A, h]
  have h := Matrix.norm_det_le_rpow_of_le (A := A) (M := 1) zero_le_one hA
  simpa [hdet, Real.norm_eq_abs] using h

/-- Subtracting the last column from every earlier column preserves the determinant. -/
lemma det_eq_det_sub_last_col {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    B.det = (Matrix.of fun i j : Fin (n + 1) =>
      if j = Fin.last n then B i j else B i j - B i (Fin.last n)).det := by
  let M : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := fun k =>
    Matrix.of fun i j => if j.val < k then B i j - B i (Fin.last n) else B i j
  have hstep : ∀ k ≤ n, (M k).det = B.det := by
    intro k hk
    induction k with
    | zero =>
      have hM0 : M 0 = B := by
        ext i j
        simp [M]
      rw [hM0]
    | succ k ih =>
      let j₀ : Fin (n + 1) := ⟨k, by omega⟩
      have hj₀ : j₀ ≠ Fin.last n := by
        intro h
        have := congrArg Fin.val h
        simp [j₀] at this
        omega
      have hEq : M (k + 1) =
          (M k).updateCol j₀ (fun i => M k i j₀ + (-1 : ℤ) • M k i (Fin.last n)) := by
        ext i j
        by_cases hj : j = j₀
        · subst hj
          have hnk : ¬ n < k := by omega
          simp [M, j₀, hnk, sub_eq_add_neg]
        · have hne : j.val ≠ k := fun h => hj (Fin.ext h)
          have hiff : j.val < k + 1 ↔ j.val < k := by omega
          simp [M, Matrix.updateCol_ne hj, hiff]
      rw [hEq, Matrix.det_updateCol_add_smul_self (M k) hj₀ (-1), ih (by omega)]
  have hMn : M n = Matrix.of fun i j : Fin (n + 1) =>
      if j = Fin.last n then B i j else B i j - B i (Fin.last n) := by
    ext i j
    by_cases hj : j = Fin.last n
    · subst hj
      simp [M]
    · have hlt : j.val < n := by
        have := j.isLt
        have : j.val ≠ n := fun h => hj (Fin.ext h)
        omega
      simp [M, hj, hlt]
  rw [← hMn, hstep n le_rfl]

/-- Every `(n + 1) × (n + 1)` matrix with entries in `{-1, +1}` has determinant divisible by
`2^n`. -/
lemma two_pow_dvd_det_pmOne {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hB : ∀ i j, B i j = 1 ∨ B i j = -1) :
    (2 : ℤ) ^ n ∣ B.det := by
  rw [det_eq_det_sub_last_col]
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j => if j = Fin.last n then B i j else (B i j - B i (Fin.last n)) / 2
  let d : Fin (n + 1) → ℤ := fun j => if j = Fin.last n then 1 else 2
  have hM :
      (Matrix.of fun i j : Fin (n + 1) =>
        if j = Fin.last n then B i j else B i j - B i (Fin.last n)) =
      C * Matrix.diagonal d := by
    ext i j
    simp only [C, d, Matrix.mul_diagonal, Matrix.of_apply]
    split_ifs with h
    · simp
    · rcases hB i j with h1 | h1 <;> rcases hB i (Fin.last n) with h2 | h2 <;>
        simp [h1, h2]
  have hd : ∏ j : Fin (n + 1), d j = (2 : ℤ) ^ n := by
    rw [Fin.prod_univ_castSucc]
    simp [d, Fin.castSucc_ne_last]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, hd]
  exact dvd_mul_left _ _

/-- The integer quotient `det(B) / 2^n` of an `(n + 1) × (n + 1)` `{-1, +1}`-matrix has
magnitude at most `murogaBound n`. -/
lemma abs_det_div_two_pow_le_murogaBound {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hB : ∀ i j, B i j = 1 ∨ B i j = -1) :
    |((B.det / (2 : ℤ) ^ n : ℤ) : ℝ)| ≤ murogaBound n := by
  have hdvd : (2 : ℤ) ^ n ∣ B.det := two_pow_dvd_det_pmOne B hB
  have hcast : ((B.det / (2 : ℤ) ^ n : ℤ) : ℝ) = (B.det : ℝ) / (2 : ℝ) ^ n := by
    have hmul : (B.det / (2 : ℤ) ^ n) * (2 : ℤ) ^ n = B.det := Int.ediv_mul_cancel hdvd
    have hmulR : ((B.det / (2 : ℤ) ^ n : ℤ) : ℝ) * (2 : ℝ) ^ n = (B.det : ℝ) := by
      exact_mod_cast hmul
    rw [eq_div_iff (by positivity)]
    exact hmulR
  rw [hcast, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  unfold murogaBound
  gcongr
  simpa using hadamard_det_pmOne B hB

/-- Given an invertible `(n + 1) × (n + 1)` `{-1, +1}`-matrix `M` and `{-1, +1}` right-hand side
`b`, scaling the Cramer solution `v` by `|det(M) / 2^n| ≥ 1` produces an integer vector whose
entries are all bounded in magnitude by `murogaBound n`. -/
lemma pmOne_int_scale_of_cramer {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (b : Fin (n + 1) → ℤ) (v : Fin (n + 1) → ℝ)
    (hM : ∀ i j, M i j = 1 ∨ M i j = -1) (hb : ∀ i, b i = 1 ∨ b i = -1)
    (hdet : M.det ≠ 0)
    (hv : ∀ j : Fin (n + 1), v j = ((M.updateCol j b).det : ℝ) / (M.det : ℝ)) :
    ∃ (D : ℤ) (z : Fin (n + 1) → ℤ),
      1 ≤ D ∧
      (∀ j : Fin (n + 1), (z j : ℝ) = (D : ℝ) * v j) ∧
      (∀ j : Fin (n + 1), |(z j : ℝ)| ≤ murogaBound n) := by
  have hM_dvd : (2 : ℤ) ^ n ∣ M.det := two_pow_dvd_det_pmOne M hM
  set d : ℤ := M.det / (2 : ℤ) ^ n
  have hM_eq : d * (2 : ℤ) ^ n = M.det := Int.ediv_mul_cancel hM_dvd
  have hd_ne : d ≠ 0 := by
    intro hd0
    apply hdet
    rw [← hM_eq, hd0, zero_mul]
  set s : ℤ := if 0 < d then 1 else -1
  have hs_abs : |(s : ℝ)| = 1 := by
    by_cases hd : 0 < d <;> simp [s, hd]
  have hupd : ∀ j i k, (M.updateCol j b) i k = 1 ∨ (M.updateCol j b) i k = -1 := by
    intro j i k
    by_cases hk : k = j
    · simp [hk, hb]
    · simp [hk, hM]
  refine ⟨s * d, fun j => s * ((M.updateCol j b).det / (2 : ℤ) ^ n), ?_, ?_, ?_⟩
  · by_cases hd : 0 < d
    · simp only [s, hd, ↓reduceIte, one_mul]
      omega
    · simp only [s, hd, ↓reduceIte, neg_one_mul]
      omega
  · intro j
    have hupd_dvd : (2 : ℤ) ^ n ∣ (M.updateCol j b).det :=
      two_pow_dvd_det_pmOne (M.updateCol j b) (hupd j)
    have hupd_eq : ((M.updateCol j b).det / (2 : ℤ) ^ n) * (2 : ℤ) ^ n = (M.updateCol j b).det :=
      Int.ediv_mul_cancel hupd_dvd
    have hM_eqR : (M.det : ℝ) = (d : ℝ) * (2 : ℝ) ^ n := by
      exact_mod_cast hM_eq.symm
    have hupd_eqR : ((M.updateCol j b).det : ℝ) =
        (((M.updateCol j b).det / (2 : ℤ) ^ n : ℤ) : ℝ) * (2 : ℝ) ^ n := by
      exact_mod_cast hupd_eq.symm
    have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
    have h2R : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [hv j, hM_eqR, hupd_eqR]
    push_cast
    field_simp [hdR, h2R]
  · intro j
    have hbound := abs_det_div_two_pow_le_murogaBound (M.updateCol j b) (hupd j)
    push_cast
    rw [abs_mul, hs_abs, one_mul]
    exact hbound

/-! ### Threshold Separation Polyhedron and Extreme Points -/

/-- A fixed enumeration of the `2^n` Boolean vectors in `Fin n → Bool`. -/
noncomputable def boolVecEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (Fintype.equivFin (Fin n → Bool)).trans (finCongr (by simp))

/-- The `2^n × (n + 1)` integer constraint matrix for a linear threshold function `f` over
`{-1, +1}^n`. Row `r` encodes `-s(x) * (y(x), 1)` where `x` is the `r`-th Boolean input and
`s(x) = ±1` is the sign of `f x`. -/
noncomputable def thresholdMatrix {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Matrix (Fin (2 ^ n)) (Fin (n + 1)) ℤ :=
  Matrix.of fun r j =>
    let x := (boolVecEquiv n).symm r
    let s := -(boolToPmOneInt (f x))
    if h : j.val < n then s * boolToPmOneInt (x ⟨j.val, h⟩) else s

/-- The constant right-hand side vector `-1` for the threshold separation polyhedron. -/
def thresholdRhs (n : ℕ) : Fin (2 ^ n) → ℤ :=
  fun _ => -1

/-- Every entry of `thresholdMatrix f` belongs to `{-1, +1}`. -/
lemma thresholdMatrix_mem_pmOne {n : ℕ} (f : (Fin n → Bool) → Bool)
    (r : Fin (2 ^ n)) (j : Fin (n + 1)) :
    thresholdMatrix f r j = 1 ∨ thresholdMatrix f r j = -1 := by
  simp only [thresholdMatrix, Matrix.of_apply]
  split_ifs with h
  · cases f ((boolVecEquiv n).symm r) <;>
      cases ((boolVecEquiv n).symm r) ⟨j.val, h⟩ <;>
      simp [boolToPmOneInt]
  · cases f ((boolVecEquiv n).symm r) <;>
      simp [boolToPmOneInt]

/-- A non-constant linear threshold function admits a real separating vector over `{-1, +1}^n`
with unit margin `1`. -/
lemma exists_pmOne_margin_of_isLinearThreshold {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsLinearThreshold f) (h1 : ∃ x, f x = true) (h0 : ∃ x, f x = false) :
    ∃ v : Fin (n + 1) → ℝ, ∀ x : Fin n → Bool,
      1 ≤ (boolToPmOne (f x)) *
        ((∑ i : Fin n, v i.castSucc * boolToPmOne (x i)) + v (Fin.last n)) := by
  classical
  rcases hf with ⟨g, hg⟩
  let s : (Fin n → Bool) → ℝ := fun x => ∑ i : Fin n, g.weights i * boolToZeroOne (x i)
  have htrue : ∀ x, f x = true → g.threshold ≤ s x := by
    intro x hx
    have h := hg x
    rw [hx] at h
    simpa [RealThresholdGate.eval, s] using h
  have hfalse : ∀ x, f x = false → s x < g.threshold := by
    intro x hx
    have h := hg x
    rw [hx] at h
    simpa [RealThresholdGate.eval, s] using h
  let S1 : Finset (Fin n → Bool) := Finset.univ.filter (fun x => f x = true)
  let S0 : Finset (Fin n → Bool) := Finset.univ.filter (fun x => f x = false)
  have hS1 : S1.Nonempty := by
    rcases h1 with ⟨x, hx⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hS0 : S0.Nonempty := by
    rcases h0 with ⟨x, hx⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  let M1 : ℝ := S1.inf' hS1 s
  let M0 : ℝ := S0.sup' hS0 s
  have hM1_ge : g.threshold ≤ M1 :=
    Finset.le_inf' hS1 s (fun x hx => htrue x (Finset.mem_filter.mp hx).2)
  have hM0_lt : M0 < g.threshold :=
    (Finset.sup'_lt_iff hS0).mpr (fun x hx => hfalse x (Finset.mem_filter.mp hx).2)
  let δ : ℝ := (M1 - M0) / 2
  let μ : ℝ := (M1 + M0) / 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith
  let v : Fin (n + 1) → ℝ :=
    Fin.lastCases (((∑ i : Fin n, g.weights i / 2) - μ) / δ) (fun i => (g.weights i / 2) / δ)
  refine ⟨v, fun x => ?_⟩
  have hval : (∑ i : Fin n, v i.castSucc * boolToPmOne (x i)) + v (Fin.last n) =
      (s x - μ) / δ := by
    simp only [v, Fin.lastCases_castSucc, Fin.lastCases_last, s]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, ← add_div]
    congr 1
    have hsum : (∑ i : Fin n, g.weights i * boolToZeroOne (x i)) =
        (∑ i : Fin n, g.weights i * boolToPmOne (x i) / 2) + ∑ i : Fin n, g.weights i / 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [boolToPmOne_eq_two_mul_sub_one]
      ring
    linarith
  rw [hval]
  cases hfx : f x
  · have hx0 : x ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
    have hle : s x ≤ M0 := Finset.le_sup' s hx0
    simp only [boolToPmOne, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    rw [← neg_div, le_div_iff₀ hδ]
    dsimp only [δ, μ]
    linarith
  · have hx1 : x ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
    have hle : M1 ≤ s x := Finset.inf'_le s hx1
    simp only [boolToPmOne, ↓reduceIte, one_mul]
    rw [le_div_iff₀ hδ]
    dsimp only [δ, μ]
    linarith

/-- Membership in the threshold halfspace polyhedron is equivalent to unit-margin separation on
all `x ∈ {0, 1}^n` encoded in `{-1, +1}^n`. -/
lemma mem_halfspacePolyhedron_thresholdMatrix_iff {n : ℕ} (f : (Fin n → Bool) → Bool)
    (v : Fin (n + 1) → ℝ) :
    v ∈ ((thresholdMatrix f).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun r => (thresholdRhs n r : ℝ)) ↔
      ∀ x : Fin n → Bool,
        1 ≤ (boolToPmOne (f x)) *
          ((∑ i : Fin n, v i.castSucc * boolToPmOne (x i)) + v (Fin.last n)) := by
  have hrow : ∀ r : Fin (2 ^ n),
      (((thresholdMatrix f).map (Int.cast : ℤ → ℝ)).mulVec v) r =
        -(boolToPmOne (f ((boolVecEquiv n).symm r)) *
          ((∑ i : Fin n, v i.castSucc * boolToPmOne ((boolVecEquiv n).symm r i)) +
            v (Fin.last n))) := by
    intro r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_castSucc,
      thresholdMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta,
      Fin.val_last, lt_self_iff_false, Int.cast_mul, Int.cast_neg, ← boolToPmOne_eq_cast]
    rw [← neg_mul, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [Matrix.halfspacePolyhedron, Set.mem_ofPred_eq, Pi.le_def, hrow, thresholdRhs,
    Int.cast_neg, Int.cast_one]
  constructor
  · intro h x
    have hx := h (boolVecEquiv n x)
    simp only [Equiv.symm_apply_apply] at hx
    linarith
  · intro h r
    have hr := h ((boolVecEquiv n).symm r)
    linarith

/-- The threshold separation polyhedron is pointed (its recession cone contains no nonzero line). -/
lemma thresholdMatrix_pointed {n : ℕ} (f : (Fin n → Bool) → Bool) (v : Fin (n + 1) → ℝ)
    (h1 : ((thresholdMatrix f).map (Int.cast : ℤ → ℝ)) *ᵥ v ≤ 0)
    (h2 : ((thresholdMatrix f).map (Int.cast : ℤ → ℝ)) *ᵥ (-v) ≤ 0) :
    v = 0 := by
  rw [Matrix.mulVec_neg] at h2
  have h0 : ∀ r : Fin (2 ^ n), (((thresholdMatrix f).map (Int.cast : ℤ → ℝ)) *ᵥ v) r = 0 := by
    intro r
    have h1r := h1 r
    have h2r := h2 r
    simp only [Pi.zero_apply, Pi.neg_apply] at h1r h2r
    linarith
  have hsum : ∀ x : Fin n → Bool,
      (∑ i : Fin n, v i.castSucc * boolToPmOne (x i)) + v (Fin.last n) = 0 := by
    intro x
    have hr := h0 (boolVecEquiv n x)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_castSucc,
      thresholdMatrix, Matrix.of_apply, Equiv.symm_apply_apply, Fin.val_castSucc, Fin.is_lt,
      ↓reduceDIte, Fin.val_last, lt_self_iff_false, Int.cast_mul, Int.cast_neg,
      ← boolToPmOne_eq_cast] at hr
    have hfac : -(boolToPmOne (f x)) *
        ((∑ i : Fin n, v i.castSucc * boolToPmOne (x i)) + v (Fin.last n)) = 0 := by
      rw [mul_add, Finset.mul_sum, ← hr]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hne : -(boolToPmOne (f x)) ≠ 0 := by
      cases f x <;> norm_num [boolToPmOne]
    exact (mul_eq_zero.mp hfac).resolve_left hne
  have hv_cast : ∀ j : Fin n, v j.castSucc = 0 := by
    intro j
    let x0 : Fin n → Bool := fun _ => false
    let x1 : Fin n → Bool := Function.update x0 j true
    have hdiff :
        (∑ i : Fin n, v i.castSucc * (boolToPmOne (x1 i) - boolToPmOne (x0 i))) = 0 := by
      have hx0 := hsum x0
      have hx1 := hsum x1
      have hsub : (∑ i : Fin n, v i.castSucc * boolToPmOne (x1 i)) -
          (∑ i : Fin n, v i.castSucc * boolToPmOne (x0 i)) = 0 := by linarith
      rw [← Finset.sum_sub_distrib] at hsub
      rw [← hsub]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [Finset.sum_eq_single j] at hdiff
    · simp only [x1, x0, Function.update_self, boolToPmOne, ↓reduceIte, Bool.false_eq_true] at hdiff
      linarith
    · intro i _ hij
      simp only [x1, x0, Function.update_of_ne hij, sub_self, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hv_last : v (Fin.last n) = 0 := by
    have hx := hsum (fun _ => false)
    simp only [hv_cast, zero_mul, Finset.sum_const_zero, zero_add] at hx
    exact hx
  funext k
  refine Fin.lastCases ?_ ?_ k
  · exact hv_last
  · intro i
    exact hv_cast i

/-- For any non-constant linear threshold function, the threshold separation polyhedron has at
least one extreme point. -/
lemma exists_extremePoint_thresholdPolyhedron {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsLinearThreshold f) (h1 : ∃ x, f x = true) (h0 : ∃ x, f x = false) :
    ∃ v : Fin (n + 1) → ℝ,
      v ∈ Set.extremePoints ℝ
        (((thresholdMatrix f).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
          (fun r => (thresholdRhs n r : ℝ))) := by
  obtain ⟨v₀, hv₀⟩ := exists_pmOne_margin_of_isLinearThreshold hf h1 h0
  have hv₀_mem :
      v₀ ∈ ((thresholdMatrix f).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
        (fun r => (thresholdRhs n r : ℝ)) :=
    (mem_halfspacePolyhedron_thresholdMatrix_iff f v₀).mpr hv₀
  have hdecomp :=
    PaperLib.Optimization.IntegerProgramming.exists_convexHull_extremePoints_add_recessionCone
      ((thresholdMatrix f).map (Int.cast : ℤ → ℝ))
      (fun r => (thresholdRhs n r : ℝ))
      (thresholdMatrix_pointed f)
      hv₀_mem
  obtain ⟨a, ha, _, _, _⟩ := Set.mem_add.mp hdecomp
  exact (convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨a, ha⟩

/-! ### Bounded Integer Representations via Cramer's Rule -/

/-- Any non-constant linear threshold function admits integer `{-1, +1}`-domain weights `w` and
bias `c` separating `f` with unit integer margin and all coordinates bounded by
`murogaBound n`. -/
lemma exists_int_pmOne_of_nonconst {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsLinearThreshold f) (h1 : ∃ x, f x = true) (h0 : ∃ x, f x = false) :
    ∃ (w : Fin n → ℤ) (c : ℤ),
      (∀ i : Fin n, |(w i : ℝ)| ≤ murogaBound n) ∧
      |(c : ℝ)| ≤ murogaBound n ∧
      (∀ x : Fin n → Bool,
        if f x then (1 : ℤ) ≤ (∑ i : Fin n, w i * boolToPmOneInt (x i)) + c
        else (∑ i : Fin n, w i * boolToPmOneInt (x i)) + c ≤ -1) := by
  obtain ⟨v, hv⟩ := exists_extremePoint_thresholdPolyhedron hf h1 h0
  have hv_mem : v ∈ ((thresholdMatrix f).map (Int.cast : ℤ → ℝ)).halfspacePolyhedron
      (fun r => (thresholdRhs n r : ℝ)) := hv.1
  have hsep := (mem_halfspacePolyhedron_thresholdMatrix_iff f v).mp hv_mem
  obtain ⟨I, hdet, hrows⟩ :=
    PaperLib.Optimization.IntegerProgramming.exists_cramer_of_mem_extremePoints_halfspacePolyhedron
      (thresholdMatrix f) (thresholdRhs n) hv
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun r c => thresholdMatrix f (I r) c
  let b : Fin (n + 1) → ℤ := fun r => thresholdRhs n (I r)
  have hM : ∀ i j, M i j = 1 ∨ M i j = -1 := fun i j =>
    thresholdMatrix_mem_pmOne f (I i) j
  have hb : ∀ i, b i = 1 ∨ b i = -1 := fun _ => Or.inr rfl
  have hcramer : ∀ j : Fin (n + 1), v j = ((M.updateCol j b).det : ℝ) / (M.det : ℝ) := by
    intro j
    have hmul_eq : (M.det : ℝ) * v j = ((M.cramer b j) : ℝ) := (hrows (Fin.last n)).2 j
    have hdet_real : (M.det : ℝ) ≠ 0 := by exact_mod_cast hdet
    rw [Matrix.cramer_apply] at hmul_eq
    exact eq_div_of_mul_eq hdet_real (by rw [mul_comm]; exact hmul_eq)
  obtain ⟨D, z, hD, hz_eq, hz_bound⟩ :=
    pmOne_int_scale_of_cramer M b v hM hb hdet hcramer
  refine ⟨fun i => z i.castSucc, z (Fin.last n),
    fun i => hz_bound i.castSucc, hz_bound (Fin.last n), ?_⟩
  intro x
  have hx := hsep x
  have hD_real : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := by linarith
  have hmul : (D : ℝ) ≤ (boolToPmOne (f x)) *
      (((∑ i : Fin n, z i.castSucc * boolToPmOneInt (x i)) + z (Fin.last n) : ℤ) : ℝ) := by
    have h1' : (D : ℝ) * 1 ≤ (D : ℝ) * ((boolToPmOne (f x)) *
        ((∑ i : Fin n, v i.castSucc * boolToPmOne (x i)) + v (Fin.last n))) :=
      mul_le_mul_of_nonneg_left hx hD_nonneg
    have hlin : (D : ℝ) * ((∑ i : Fin n, v i.castSucc * boolToPmOne (x i)) + v (Fin.last n)) =
        (((∑ i : Fin n, z i.castSucc * boolToPmOneInt (x i)) + z (Fin.last n) : ℤ) : ℝ) := by
      rw [mul_add, Finset.mul_sum]
      push_cast
      simp only [boolToPmOne_eq_cast, ← mul_assoc, ← hz_eq]
    rw [mul_one, mul_left_comm, hlin] at h1'
    exact h1'
  cases hfx : f x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hfx] at hmul
    simp only [boolToPmOne, Bool.false_eq_true, ↓reduceIte] at hmul
    have : (((∑ i : Fin n, z i.castSucc * boolToPmOneInt (x i)) + z (Fin.last n) : ℤ) : ℝ) ≤
        (-1 : ℝ) := by linarith
    exact_mod_cast this
  · simp only [↓reduceIte]
    rw [hfx] at hmul
    simp only [boolToPmOne, ↓reduceIte] at hmul
    have : (1 : ℝ) ≤
        (((∑ i : Fin n, z i.castSucc * boolToPmOneInt (x i)) + z (Fin.last n) : ℤ) : ℝ) := by
      linarith
    exact_mod_cast this

/-- Translates a unit-margin integer `{-1, +1}`-domain separator `(w, c)` into an integer-weight
`{0, 1}`-domain linear threshold gate with the same weights `w` and threshold
`((∑ w_i) - c + 1) / 2`. -/
lemma pmOne_to_zeroOne_int_gate {n : ℕ} {f : (Fin n → Bool) → Bool}
    (w : Fin n → ℤ) (c : ℤ)
    (hsep : ∀ x : Fin n → Bool,
      if f x then (1 : ℤ) ≤ (∑ i : Fin n, w i * boolToPmOneInt (x i)) + c
      else (∑ i : Fin n, w i * boolToPmOneInt (x i)) + c ≤ -1) :
    (⟨w, ((∑ i : Fin n, w i) - c + 1) / 2⟩ : IntThresholdGate n).Computes f := by
  intro x
  have hsum :
      (∑ i : Fin n, w i * boolToPmOneInt (x i)) =
        2 * (∑ i : Fin n, w i * boolToZeroOneInt (x i)) - ∑ i : Fin n, w i := by
    simp only [boolToPmOneInt_eq_two_mul_sub_one, mul_sub, mul_one, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hx := hsep x
  rw [hsum] at hx
  simp only [IntThresholdGate.eval]
  cases hfx : f x <;> simp [hfx] at hx ⊢ <;> omega

/-- Bounds the magnitude of the converted `{0, 1}`-domain threshold `((∑ w_i) - c + 1) / 2` when
`n ≥ 1` and all coordinates of `(w, c)` are bounded by `B ≥ 1`. -/
lemma abs_converted_threshold_le {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℤ) (c : ℤ) {B : ℝ}
    (hB : 1 ≤ B) (hw : ∀ i : Fin n, |(w i : ℝ)| ≤ B) (hc : |(c : ℝ)| ≤ B) :
    |((((∑ i : Fin n, w i) - c + 1) / 2 : ℤ) : ℝ)| ≤ (n + 1 : ℝ) * B := by
  set a : ℤ := (∑ i : Fin n, w i) - c + 1
  have h1 : (a : ℝ) - 1 ≤ 2 * ((a / 2 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : a - 1 ≤ 2 * (a / 2))
  have h2 : 2 * ((a / 2 : ℤ) : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast (by omega : 2 * (a / 2) ≤ a)
  have hdiv : 2 * |((a / 2 : ℤ) : ℝ)| ≤ |(a : ℝ)| + 1 := by
    rw [show 2 * |((a / 2 : ℤ) : ℝ)| = |2 * ((a / 2 : ℤ) : ℝ)| by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]]
    exact abs_le.mpr ⟨by linarith [neg_abs_le (a : ℝ)], by linarith [le_abs_self (a : ℝ)]⟩
  have hsum : |∑ i : Fin n, (w i : ℝ)| ≤ (n : ℝ) * B := by
    calc |∑ i : Fin n, (w i : ℝ)|
        ≤ ∑ i : Fin n, |(w i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => hw i
      _ = (n : ℝ) * B := by simp
  have ha : |(a : ℝ)| ≤ (n : ℝ) * B + B + 1 := by
    have ha_eq : (a : ℝ) = (∑ i : Fin n, (w i : ℝ)) - (c : ℝ) + 1 := by
      simp [a]
    rw [ha_eq]
    have htri1 : |(∑ i : Fin n, (w i : ℝ)) - (c : ℝ) + 1| ≤
        |(∑ i : Fin n, (w i : ℝ)) - (c : ℝ)| + |1| := abs_add_le _ _
    have htri2 : |(∑ i : Fin n, (w i : ℝ)) - (c : ℝ)| ≤
        |∑ i : Fin n, (w i : ℝ)| + |(c : ℝ)| := abs_sub _ _
    norm_num at htri1
    linarith
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Constant Boolean functions are computed by zero-weight integer threshold gates with threshold
in `{0, 1}`. -/
lemma exists_intThresholdGate_const {n : ℕ} (b : Bool) :
    ∃ g : IntThresholdGate n,
      g.Computes (fun _ => b) ∧
      (∀ i : Fin n, |(g.weights i : ℝ)| ≤ murogaBound n) ∧
      |(g.threshold : ℝ)| ≤ (n + 1 : ℝ) * murogaBound n := by
  refine ⟨⟨fun _ => 0, if b then 0 else 1⟩, ?_, ?_, ?_⟩
  · intro x
    cases b <;> simp [IntThresholdGate.eval]
  · intro i
    simpa using murogaBound_nonneg n
  · have hm : 1 ≤ murogaBound n := one_le_murogaBound n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    cases b <;> simp <;> nlinarith

/-! ### Headline Theorems -/

/-- **Muroga's Integer-Weight Theorem (over `{0, 1}^n`)**: Every real-weight linear threshold
function `f : {0, 1}^n → {0, 1}` is computed by an integer-weight linear threshold gate whose
weights have magnitude at most `(n + 1)^((n + 1) / 2) / 2^n` and whose threshold has magnitude
at most `(n + 1) * (n + 1)^((n + 1) / 2) / 2^n`. -/
theorem muroga_integer_weights {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsLinearThreshold f) :
    ∃ g : IntThresholdGate n,
      g.Computes f ∧
      (∀ i : Fin n, |(g.weights i : ℝ)| ≤ murogaBound n) ∧
      |(g.threshold : ℝ)| ≤ (n + 1 : ℝ) * murogaBound n := by
  by_cases h1 : ∃ x, f x = true
  · by_cases h0 : ∃ x, f x = false
    · have hn : 1 ≤ n := by
        by_contra hlt
        have hn0 : n = 0 := by omega
        subst hn0
        rcases h1 with ⟨x1, hx1⟩
        rcases h0 with ⟨x0, hx0⟩
        have hxeq : x1 = x0 := Subsingleton.elim x1 x0
        rw [hxeq, hx0] at hx1
        exact Bool.false_ne_true hx1
      obtain ⟨w, c, hw, hc, hsep⟩ := exists_int_pmOne_of_nonconst hf h1 h0
      exact ⟨⟨w, ((∑ i : Fin n, w i) - c + 1) / 2⟩,
        pmOne_to_zeroOne_int_gate w c hsep,
        hw,
        abs_converted_threshold_le hn w c (one_le_murogaBound n) hw hc⟩
    · have hf_eq : f = fun _ => true := by
        funext x
        cases hfx : f x with
        | true => rfl
        | false => exact absurd ⟨x, hfx⟩ h0
      rw [hf_eq]
      exact exists_intThresholdGate_const true
  · have hf_eq : f = fun _ => false := by
      funext x
      cases hfx : f x with
      | false => rfl
      | true => exact absurd ⟨x, hfx⟩ h1
    rw [hf_eq]
    exact exists_intThresholdGate_const false

/-- **Muroga's Integer-Weight Theorem (over `{-1, +1}^n`)**: Every linear threshold function
`f : {0, 1}^n → {0, 1}` admits an integer-weight representation on `{-1, +1}^n` whose weights
and threshold all have magnitude at most `(n + 1)^((n + 1) / 2) / 2^n`. -/
theorem muroga_integer_weights_pmOne {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsLinearThreshold f) :
    ∃ (w : Fin n → ℤ) (θ : ℤ),
      (∀ x : Fin n → Bool,
        f x = decide (θ ≤ ∑ i : Fin n, w i * boolToPmOneInt (x i))) ∧
      (∀ i : Fin n, |(w i : ℝ)| ≤ murogaBound n) ∧
      |(θ : ℝ)| ≤ murogaBound n := by
  by_cases h1 : ∃ x, f x = true
  · by_cases h0 : ∃ x, f x = false
    · obtain ⟨w, c, hw, hc, hsep⟩ := exists_int_pmOne_of_nonconst hf h1 h0
      refine ⟨w, -c, ?_, hw, ?_⟩
      · intro x
        have hx := hsep x
        cases hfx : f x <;> simp only [hfx, ↓reduceIte, Bool.false_eq_true] at hx
        · symm
          simp only [decide_eq_false_iff_not, not_le]
          omega
        · symm
          simp only [decide_eq_true_eq]
          omega
      · simpa using hc
    · refine ⟨0, 0, ?_, ?_, ?_⟩
      · intro x
        have hfx : f x = true := by
          cases h : f x
          · exact absurd ⟨x, h⟩ h0
          · rfl
        simp [hfx]
      · intro i
        simp [murogaBound_nonneg]
      · simp [murogaBound_nonneg]
  · refine ⟨0, 1, ?_, ?_, ?_⟩
    · intro x
      have hfx : f x = false := by
        cases h : f x
        · rfl
        · exact absurd ⟨x, h⟩ h1
      simp [hfx]
    · intro i
      simp [murogaBound_nonneg]
    · simpa using one_le_murogaBound n

/-- **Muroga's `2^{O(n log n)}` Weight Bound**: Every real-weight linear threshold function
`f : {0, 1}^n → {0, 1}` is computed by an integer-weight linear threshold gate whose weights
and threshold all have magnitude at most `2^((n + 1) * log₂ (n + 1))`. -/
theorem muroga_integer_weights_exp_log {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hf : IsLinearThreshold f) :
    ∃ g : IntThresholdGate n,
      g.Computes f ∧
      (∀ i : Fin n, |(g.weights i : ℝ)| ≤ (2 : ℝ) ^ ((n + 1 : ℝ) * Real.logb 2 (n + 1))) ∧
      |(g.threshold : ℝ)| ≤ (2 : ℝ) ^ ((n + 1 : ℝ) * Real.logb 2 (n + 1)) := by
  obtain ⟨g, hg, hw, hθ⟩ := muroga_integer_weights hf
  refine ⟨g, hg, fun i => ?_, ?_⟩
  · exact (hw i).trans ((murogaBound_le_pow n).trans_eq (succ_pow_eq_two_rpow_logb n))
  · exact hθ.trans ((mul_murogaBound_le_pow n).trans_eq (succ_pow_eq_two_rpow_logb n))

end PaperLib.Computability.Circuit.MurogaThreshold

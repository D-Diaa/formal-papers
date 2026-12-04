module

public import PaperLib.Analysis.Quaternion.NumericalRadius

/-!
# Left Quaternionic Polynomial Calculus and the Quaternionic Crouzeix Problem

This module defines left-coefficient polynomial evaluation `Matrix.quatPolyEval` on quaternionic
matrices, the uniform supremum norm `Matrix.quatUniformNormOn` on subsets of `ℍ`, compactness of
finite-dimensional quaternionic matrix numerical ranges (`Matrix.isCompact_quatNumericalRange`),
and the canonical open-problem predicates `Matrix.QuaternionicCrouzeixProblem` and
`Matrix.QuaternionicCrouzeixConjectureFour` posed by K. Mahesh Krishna (2026), together with
unconditional base-case and constant-lower-bound theorems.

## Main declarations

* `Matrix.quatPolyEval`: left-coefficient evaluation `p.eval₂ (Matrix.scalar n) A = ∑ c_k A^k` of a
  quaternionic polynomial `p : Polynomial ℍ` at `A : Matrix n n ℍ`.
* `Matrix.quatUniformNormOn`: supremum norm `sup_{z ∈ S} ‖f z‖` of `f : ℍ → ℍ` over `S : Set ℍ`.
* `Matrix.isCompact_quatNumericalRange`: compactness of `A.quatNumericalRange` for every
  `A : Matrix n n ℍ` on a finite index type `n`.
* `Matrix.QuaternionicCrouzeixProblem`, `Matrix.QuaternionicCrouzeixConjectureFour`: open problem
  asking for a dimension-free constant `R ≥ 0` (and specifically `R = 4`) bounding
  `(A.quatPolyEval p).quatOpNorm` by `R` times the uniform norm of `z ↦ p.eval z` on
  `A.quatNumericalRange`.
* `Matrix.quaternionicCrouzeixProblem_of_four`,
  `Matrix.quatOpNorm_quatPolyEval_le_of_d_eq_zero`,
  `Matrix.quatOpNorm_quatPolyEval_le_of_d_eq_one`,
  `Matrix.quatOpNorm_quatPolyEval_le_four_mul_of_d_eq_one`,
  `Matrix.one_le_of_quaternionicCrouzeixBound`: implication from `R = 4`, unconditional proofs in
  dimensions `d = 0` and `d = 1`, and the universal lower bound `1 ≤ R` for any admissible
  Crouzeix constant `R`.
-/

@[expose] public section

open Metric Polynomial Quaternion Set
open scoped InnerProductSpace Matrix Quaternion RightActions

namespace Matrix

/-! ### Left quaternionic polynomial calculus on matrices -/

section PolyEval

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Left-coefficient polynomial evaluation `p(A) = ∑ k ∈ p.support, scalar n (p.coeff k) * A ^ k`
of `p : Polynomial ℍ` at `A : Matrix n n ℍ`. -/
noncomputable def quatPolyEval (A : Matrix n n ℍ) (p : Polynomial ℍ) : Matrix n n ℍ :=
  p.eval₂ (Matrix.scalar n) A

/-- Definitional unfolding of `Matrix.quatPolyEval`. -/
theorem quatPolyEval_def (A : Matrix n n ℍ) (p : Polynomial ℍ) :
    A.quatPolyEval p = p.eval₂ (Matrix.scalar n) A :=
  rfl

@[simp, grind =]
theorem quatPolyEval_zero (A : Matrix n n ℍ) : A.quatPolyEval 0 = 0 := by
  rw [quatPolyEval_def]
  exact eval₂_zero (Matrix.scalar n) A

@[simp, grind =]
theorem quatPolyEval_C (A : Matrix n n ℍ) (c : ℍ) :
    A.quatPolyEval (Polynomial.C c) = Matrix.scalar n c := by
  rw [quatPolyEval_def]
  exact eval₂_C (Matrix.scalar n) A

@[simp, grind =]
theorem quatPolyEval_X (A : Matrix n n ℍ) : A.quatPolyEval Polynomial.X = A := by
  rw [quatPolyEval_def]
  exact eval₂_X (Matrix.scalar n) A

/-- Additivity of `Matrix.quatPolyEval` in the polynomial `p`. -/
theorem quatPolyEval_add (A : Matrix n n ℍ) (p q : Polynomial ℍ) :
    A.quatPolyEval (p + q) = A.quatPolyEval p + A.quatPolyEval q := by
  rw [quatPolyEval_def, quatPolyEval_def, quatPolyEval_def]
  exact eval₂_add (Matrix.scalar n) A

/-- Explicit finite-sum expansion of `Matrix.quatPolyEval`. -/
theorem quatPolyEval_eq_sum (A : Matrix n n ℍ) (p : Polynomial ℍ) :
    A.quatPolyEval p = ∑ k ∈ p.support, Matrix.scalar n (p.coeff k) * A ^ k := by
  rw [quatPolyEval_def]
  exact eval₂_eq_sum

end PolyEval

/-! ### Uniform supremum norm on subsets of `ℍ` and compactness of numerical ranges -/

/-- Uniform supremum norm `sup_{z ∈ S} ‖f z‖` of a function `f : ℍ → ℍ` over `S : Set ℍ`
(taking value `0` when `S` is empty or the norm image is unbounded above). -/
noncomputable def quatUniformNormOn (f : ℍ → ℍ) (S : Set ℍ) : ℝ :=
  sSup ((fun z ↦ ‖f z‖) '' S)

/-- Definitional unfolding of `Matrix.quatUniformNormOn`. -/
theorem quatUniformNormOn_def (f : ℍ → ℍ) (S : Set ℍ) :
    quatUniformNormOn f S = sSup ((fun z ↦ ‖f z‖) '' S) :=
  rfl

@[simp, grind =]
theorem quatUniformNormOn_empty (f : ℍ → ℍ) : quatUniformNormOn f ∅ = 0 := by
  simp [quatUniformNormOn_def]

/-- `Matrix.quatUniformNormOn` is always nonnegative. -/
theorem quatUniformNormOn_nonneg (f : ℍ → ℍ) (S : Set ℍ) : 0 ≤ quatUniformNormOn f S := by
  rw [quatUniformNormOn_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, _, rfl⟩
  exact norm_nonneg (f z)

/-- Upper bound criterion for `Matrix.quatUniformNormOn` when `0 ≤ M`. -/
theorem quatUniformNormOn_le_of_forall_le {f : ℍ → ℍ} {S : Set ℍ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z ∈ S, ‖f z‖ ≤ M) :
    quatUniformNormOn f S ≤ M := by
  rw [quatUniformNormOn_def]
  refine Real.sSup_le ?_ hM
  rintro _ ⟨z, hz, rfl⟩
  exact h z hz

/-- Pointwise bound `‖f z‖ ≤ quatUniformNormOn f S` for `z ∈ S` when the norm image on `S` is
bounded above. -/
theorem norm_le_quatUniformNormOn_of_bddAbove {f : ℍ → ℍ} {S : Set ℍ} {z : ℍ} (hz : z ∈ S)
    (hbdd : BddAbove ((fun w ↦ ‖f w‖) '' S)) :
    ‖f z‖ ≤ quatUniformNormOn f S :=
  le_csSup hbdd ⟨z, hz, rfl⟩

/-- For every quaternionic matrix `A : Matrix n n ℍ` on a finite index type `n`, the quaternionic
numerical range `A.quatNumericalRange` is compact in `ℍ`. -/
theorem isCompact_quatNumericalRange {n : Type*} [Fintype n] (A : Matrix n n ℍ) :
    IsCompact A.quatNumericalRange := by
  rw [quatNumericalRange_def, ContinuousLinearMap.quatNumericalRange_def]
  have hcont : Continuous (fun x : PiLp 2 (fun _ : n ↦ ℍ) ↦
      Quaternion.hermitianInner x (A.toQuatCLM x)) :=
    Quaternion.continuous_hermitianInner.comp (continuous_id.prodMk A.toQuatCLM.continuous)
  exact (isCompact_sphere (0 : PiLp 2 fun _ : n ↦ ℍ) 1).image hcont

private lemma continuous_quat_poly_eval (p : Polynomial ℍ) :
    Continuous (fun z : ℍ ↦ p.eval z) := by
  have heq : (fun z : ℍ ↦ p.eval z) = fun z ↦ ∑ k ∈ p.support, p.coeff k * z ^ k := by
    funext z
    exact eval_eq_sum
  rw [heq]
  refine Finset.induction_on p.support (by convert continuous_const (y := (0 : ℍ)); simp) ?_
  intro k s hks ih
  have hsum : (fun z : ℍ ↦ ∑ m ∈ insert k s, p.coeff m * z ^ m) =
      fun z ↦ p.coeff k * z ^ k + ∑ m ∈ s, p.coeff m * z ^ m :=
    funext fun _ ↦ Finset.sum_insert hks
  rw [hsum]
  exact (continuous_const.mul (continuous_pow k)).add ih

private lemma bddAbove_norm_poly_eval_quatNumericalRange {n : Type*} [Fintype n]
    (A : Matrix n n ℍ) (p : Polynomial ℍ) :
    BddAbove ((fun z : ℍ ↦ ‖p.eval z‖) '' A.quatNumericalRange) :=
  ((isCompact_quatNumericalRange A).image
    (continuous_norm.comp (continuous_quat_poly_eval p))).bddAbove

/-! ### The Quaternionic Crouzeix Problem and proved special cases -/

/-- **Quaternionic Crouzeix Problem** (K. Mahesh Krishna, *Quaternionic Kittaneh Numerical Radius
Inequalities*, `arXiv:2608.00020v1`, 2026): does there exist a universal constant `R ≥ 0` such
that for every dimension `d : ℕ`, every quaternionic matrix `A : Matrix (Fin d) (Fin d) ℍ`, and
every left-coefficient polynomial `p : Polynomial ℍ`,
`(A.quatPolyEval p).quatOpNorm ≤ R * quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange`? -/
def QuaternionicCrouzeixProblem : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℍ) (p : Polynomial ℍ),
    (A.quatPolyEval p).quatOpNorm ≤
      R * quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange

/-- Definitional unfolding of `Matrix.QuaternionicCrouzeixProblem`. -/
theorem quaternionicCrouzeixProblem_def :
    QuaternionicCrouzeixProblem ↔
      ∃ R : ℝ, 0 ≤ R ∧ ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℍ) (p : Polynomial ℍ),
        (A.quatPolyEval p).quatOpNorm ≤
          R * quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange :=
  Iff.rfl

@[simp, grind =]
theorem quaternionicCrouzeixProblem_iff :
    QuaternionicCrouzeixProblem ↔
      ∃ R : ℝ, 0 ≤ R ∧ ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℍ) (p : Polynomial ℍ),
        (A.quatPolyEval p).quatOpNorm ≤
          R * quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange :=
  Iff.rfl

/-- **Quaternionic Crouzeix Constant-Four Conjecture** (K. Mahesh Krishna, *Quaternionic Kittaneh
Numerical Radius Inequalities*, `arXiv:2608.00020v1`, 2026): the Quaternionic Crouzeix bound holds
uniformly across all dimensions `d : ℕ` with constant `R = 4`. -/
def QuaternionicCrouzeixConjectureFour : Prop :=
  ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℍ) (p : Polynomial ℍ),
    (A.quatPolyEval p).quatOpNorm ≤
      4 * quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange

/-- Definitional unfolding of `Matrix.QuaternionicCrouzeixConjectureFour`. -/
theorem quaternionicCrouzeixConjectureFour_def :
    QuaternionicCrouzeixConjectureFour ↔
      ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℍ) (p : Polynomial ℍ),
        (A.quatPolyEval p).quatOpNorm ≤
          4 * quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange :=
  Iff.rfl

@[simp, grind =]
theorem quaternionicCrouzeixConjectureFour_iff :
    QuaternionicCrouzeixConjectureFour ↔
      ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℍ) (p : Polynomial ℍ),
        (A.quatPolyEval p).quatOpNorm ≤
          4 * quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange :=
  Iff.rfl

/-- `Matrix.QuaternionicCrouzeixConjectureFour` implies `Matrix.QuaternionicCrouzeixProblem` with
witness `R = 4`. -/
theorem quaternionicCrouzeixProblem_of_four (h : QuaternionicCrouzeixConjectureFour) :
    QuaternionicCrouzeixProblem :=
  ⟨4, by norm_num, h⟩

/-- In dimension `d = 0`, the Crouzeix inequality holds unconditionally for every `0 ≤ R`. -/
theorem quatOpNorm_quatPolyEval_le_of_d_eq_zero {R : ℝ} (hR : 0 ≤ R)
    (A : Matrix (Fin 0) (Fin 0) ℍ) (p : Polynomial ℍ) :
    (A.quatPolyEval p).quatOpNorm ≤
      R * quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange := by
  have hzero : A.quatPolyEval p = 0 := Subsingleton.elim _ _
  rw [hzero, quatOpNorm_zero]
  exact mul_nonneg hR (quatUniformNormOn_nonneg _ _)

private lemma fin_one_pow_apply_zero (A : Matrix (Fin 1) (Fin 1) ℍ) (k : ℕ) :
    (A ^ k) 0 0 = (A 0 0) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]

private lemma fin_one_quatOpNorm_eq (B : Matrix (Fin 1) (Fin 1) ℍ) :
    B.quatOpNorm = ‖B 0 0‖ := by
  refine le_antisymm ?_ (norm_apply_le_quatOpNorm B 0 0)
  rw [quatOpNorm_def]
  refine B.toQuatCLM.opNorm_le_bound (norm_nonneg (B 0 0)) fun x ↦ ?_
  have hx : ‖x‖ = ‖x 0‖ := by
    have hsq : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  have hBx : ‖B.toQuatCLM x‖ = ‖B 0 0‖ * ‖x 0‖ := by
    have hsq : ‖B.toQuatCLM x‖ ^ 2 = (‖B 0 0‖ * ‖x 0‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      simp [toQuatCLM_apply, Matrix.mulVec, dotProduct, mul_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 hsq
  rw [hBx, hx]

/-- In dimension `d = 1`, the quaternionic Crouzeix inequality holds unconditionally with sharp
constant `1`: `(A.quatPolyEval p).quatOpNorm ≤ quatUniformNormOn (fun z ↦ p.eval z)
A.quatNumericalRange`. -/
theorem quatOpNorm_quatPolyEval_le_of_d_eq_one (A : Matrix (Fin 1) (Fin 1) ℍ)
    (p : Polynomial ℍ) :
    (A.quatPolyEval p).quatOpNorm ≤
      quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange := by
  rw [fin_one_quatOpNorm_eq]
  have heval : (A.quatPolyEval p) 0 0 = p.eval (A 0 0) := by
    rw [quatPolyEval_eq_sum, Matrix.sum_apply, eval_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    exact congrArg (p.coeff k * ·) (fin_one_pow_apply_zero A k)
  rw [heval]
  have hmem : A 0 0 ∈ A.quatNumericalRange := by
    rw [quatNumericalRange_def, ContinuousLinearMap.mem_quatNumericalRange_iff]
    let e0 : PiLp 2 (fun _ : Fin 1 ↦ ℍ) := WithLp.toLp 2 (fun _ ↦ 1)
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
        simp [e0]
      nlinarith [norm_nonneg e0]
    refine ⟨e0, he0, ?_⟩
    rw [Quaternion.hermitianInner_piLp_eq, Fin.sum_univ_one]
    simp [e0, toQuatCLM_apply, Matrix.mulVec, dotProduct]
  exact norm_le_quatUniformNormOn_of_bddAbove hmem (bddAbove_norm_poly_eval_quatNumericalRange A p)

/-- Dimension `d = 1` specialization of `Matrix.QuaternionicCrouzeixConjectureFour` with constant
`4`, proved unconditionally. -/
theorem quatOpNorm_quatPolyEval_le_four_mul_of_d_eq_one (A : Matrix (Fin 1) (Fin 1) ℍ)
    (p : Polynomial ℍ) :
    (A.quatPolyEval p).quatOpNorm ≤
      4 * quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange := by
  have h1 := quatOpNorm_quatPolyEval_le_of_d_eq_one A p
  have h0 := quatUniformNormOn_nonneg (fun z ↦ p.eval z) A.quatNumericalRange
  linarith

/-- Any universal Crouzeix constant `R` valid across all dimensions `d : ℕ` satisfies `1 ≤ R`. -/
theorem one_le_of_quaternionicCrouzeixBound {R : ℝ}
    (hR : ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℍ) (p : Polynomial ℍ),
      (A.quatPolyEval p).quatOpNorm ≤
        R * quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange) :
    1 ≤ R := by
  have h := hR 1 (1 : Matrix (Fin 1) (Fin 1) ℍ) (Polynomial.C 1)
  rw [quatPolyEval_C, map_one, quatOpNorm_one] at h
  have hunif : quatUniformNormOn (fun z ↦ (Polynomial.C (1 : ℍ)).eval z)
      (1 : Matrix (Fin 1) (Fin 1) ℍ).quatNumericalRange ≤ 1 := by
    refine quatUniformNormOn_le_of_forall_le (by norm_num) fun z _ ↦ ?_
    simp
  have hnonneg : 0 ≤ quatUniformNormOn (fun z ↦ (Polynomial.C (1 : ℍ)).eval z)
      (1 : Matrix (Fin 1) (Fin 1) ℍ).quatNumericalRange :=
    quatUniformNormOn_nonneg _ _
  have hR_pos : 0 < R := by
    by_contra! hR0
    have hle0 : R * quatUniformNormOn (fun z ↦ (Polynomial.C (1 : ℍ)).eval z)
        (1 : Matrix (Fin 1) (Fin 1) ℍ).quatNumericalRange ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hR0 hnonneg
    linarith
  nlinarith

end Matrix

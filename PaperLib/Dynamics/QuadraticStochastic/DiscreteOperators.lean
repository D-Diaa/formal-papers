module

public import PaperLib.Dynamics.QuadraticStochastic.Simplex

/-!
# Polynomial and Discrete Quadratic Stochastic Operators on $\ell^1(E)$

This module develops $m$-ordered polynomial stochastic operators and discrete quadratic stochastic
operators (DQSOs) on the Banach space `lp (fun _ : E ↦ ℝ) 1` over an arbitrary state space `E`,
establishing their analytic estimates, unit-ball scaling and surjectivity equivalences, and the
canonical Lotka--Volterra skew-symmetric characterization of Volterra and permuted-Volterra DQSOs:

* $m$-ordered stochastic hypermatrices `Dynamics.PolyStochasticMatrix` and their polynomial
  stochastic operators `Dynamics.PolyStochasticMatrix.eval`, with $\ell^1$-norm bound
  $\|V_{\mathcal{P}}(x)\|_{\ell^1} \le \|x\|_{\ell^1}^m$, total-mass power identity on the
  nonnegative cone, and invariance of `Dynamics.lpSimplex`.
* Symmetric hereditary cubic stochastic matrices `Dynamics.HereditaryMatrix` and their associated
  discrete quadratic stochastic operators `Dynamics.HereditaryMatrix.eval`, together with quadratic
  homogeneity, total-mass squaring on the nonnegative cone, local Lipschitz continuity
  $\|V(x) - V(y)\|_{\ell^1} \le (\|x\|_{\ell^1} + \|y\|_{\ell^1}) \|x - y\|_{\ell^1}$, and
  global continuity.
* Invariance of scaled simplices, `Dynamics.lpSimplex`, `Dynamics.lpPosUnitBall`, and
  `Dynamics.lpPosUnitBall E \ Dynamics.lpSimplex E`, together with the three-way unit-ball
  surjectivity equivalence `Dynamics.HereditaryMatrix.surjOn_lpPosUnitBall_tfae`.
* Orthogonality preservation (`Dynamics.HereditaryMatrix.IsOrthogonalityPreserving`), Volterra
  structure (`Dynamics.HereditaryMatrix.IsVolterra`), $\sigma$-Volterra structure
  (`Dynamics.HereditaryMatrix.IsPermVolterraFor`), and permuted-Volterra structure
  (`Dynamics.HereditaryMatrix.IsPermVolterra`), along with output permutation reindexing
  (`Dynamics.HereditaryMatrix.reindexOut`), input pullback (`Dynamics.HereditaryMatrix.pullback`),
  and isometric simplex pushforward along injections (`Dynamics.lpPushforward`).
* The canonical Lotka--Volterra skew-symmetric representation
  (`Dynamics.HereditaryMatrix.volterraSkew`, `Dynamics.HereditaryMatrix.permVolterraSkew`,
  `Dynamics.HereditaryMatrix.isPermVolterraFor_iff_exists_skew`,
  `Dynamics.HereditaryMatrix.isVolterra_iff_exists_skew`,
  `Dynamics.HereditaryMatrix.eq_permVolterraSkew_of_eval_eq_skew`,
  `Dynamics.HereditaryMatrix.eq_volterraSkew_of_eval_eq_skew`), inverse realization and unique
  correspondence (`Dynamics.HereditaryMatrix.ofPermVolterraSkew`,
  `Dynamics.HereditaryMatrix.ofVolterraSkew`,
  `Dynamics.HereditaryMatrix.existsUnique_isPermVolterraFor_permVolterraSkew_eq`,
  `Dynamics.HereditaryMatrix.existsUnique_isVolterra_volterraSkew_eq`), support-inclusion
  characterization (`Dynamics.HereditaryMatrix.isVolterra_iff_support_subset`), orthogonality
  preservation for permuted-Volterra DQSOs, and a two-state counterexample witnessing necessity of
  explicit diagonal vanishing (`Dynamics.exists_volterra_fin_two_unguarded_diag_ne`).

## Main declarations

* `Dynamics.PolyStochasticMatrix`, `Dynamics.PolyStochasticMatrix.eval`:
  $m$-ordered stochastic hypermatrices and polynomial stochastic operators on $\ell^1(E)$.
* `Dynamics.HereditaryMatrix`, `Dynamics.HereditaryMatrix.toPolyStochasticMatrix`,
  `Dynamics.HereditaryMatrix.eval`: symmetric hereditary cubic stochastic matrices and discrete
  quadratic stochastic operators on $\ell^1(E)$.
* `Dynamics.HereditaryMatrix.norm_eval_le`, `Dynamics.HereditaryMatrix.norm_eval_sub_eval_le`,
  `Dynamics.HereditaryMatrix.continuous_eval`: analytic norm and local Lipschitz estimates.
* `Dynamics.HereditaryMatrix.surjOn_lpPosUnitBall_tfae`: equivalence of surjectivity on
  `Dynamics.lpPosUnitBall E`, `Dynamics.lpSimplex E`, and
  `Dynamics.lpPosUnitBall E \ Dynamics.lpSimplex E`.
* `Dynamics.HereditaryMatrix.IsOrthogonalityPreserving`, `Dynamics.HereditaryMatrix.IsVolterra`,
  `Dynamics.HereditaryMatrix.IsPermVolterraFor`, `Dynamics.HereditaryMatrix.IsPermVolterra`:
  structural classes of DQSOs.
* `Dynamics.HereditaryMatrix.reindexOut`, `Dynamics.HereditaryMatrix.pullback`,
  `Dynamics.lpPushforward`: output reindexing, input pullback, and injective pushforward on
  $\ell^1(E)$.
* `Dynamics.HereditaryMatrix.volterraSkew`, `Dynamics.HereditaryMatrix.permVolterraSkew`,
  `Dynamics.HereditaryMatrix.isPermVolterraFor_iff_exists_skew`,
  `Dynamics.HereditaryMatrix.isVolterra_iff_exists_skew`,
  `Dynamics.HereditaryMatrix.eq_permVolterraSkew_of_eval_eq_skew`,
  `Dynamics.HereditaryMatrix.eq_volterraSkew_of_eval_eq_skew`,
  `Dynamics.HereditaryMatrix.ofPermVolterraSkew`, `Dynamics.HereditaryMatrix.ofVolterraSkew`,
  `Dynamics.HereditaryMatrix.isPermVolterraFor_ofPermVolterraSkew`,
  `Dynamics.HereditaryMatrix.permVolterraSkew_ofPermVolterraSkew`,
  `Dynamics.HereditaryMatrix.existsUnique_isPermVolterraFor_permVolterraSkew_eq`,
  `Dynamics.HereditaryMatrix.existsUnique_isVolterra_volterraSkew_eq`,
  `Dynamics.HereditaryMatrix.isVolterra_iff_support_subset`: skew-symmetric Lotka--Volterra
  characterization, uniqueness, inverse realization, and support-inclusion criterion.
* `Dynamics.exists_volterra_fin_two_unguarded_diag_ne`: sharpness witness for vanishing diagonal
  entries in the skew-symmetric representation.
-/

public section

open Finset Function Set
open scoped ENNReal

namespace Dynamics

/-! ### 1. Polynomial stochastic hypermatrices and operators -/

section PolyStochastic

/-- An `m`-ordered stochastic hypermatrix on a state space `E`: a nonnegative family
`coeff idx k ≥ 0` (`idx : Fin m → E`, `k : E`) whose entries sum to `1` over `k : E` for every
input tuple `idx`. -/
@[ext]
structure PolyStochasticMatrix (E : Type*) (m : ℕ) where
  /-- Transition probability from input tuple `idx : Fin m → E` to output state `k : E`. -/
  coeff : (Fin m → E) → E → ℝ
  /-- Every transition probability is nonnegative. -/
  nonneg : ∀ idx k, 0 ≤ coeff idx k
  /-- For every input tuple `idx`, the output distribution `k ↦ coeff idx k` is summable. -/
  summable : ∀ idx, Summable (coeff idx)
  /-- For every input tuple `idx`, the output probabilities sum to `1`. -/
  tsum_eq_one : ∀ idx, ∑' k : E, coeff idx k = 1

namespace PolyStochasticMatrix

/-- Every entry of a polynomial stochastic hypermatrix is at most `1`. -/
theorem coeff_le_one {E : Type*} {m : ℕ} (P : PolyStochasticMatrix E m)
    (idx : Fin m → E) (k : E) : P.coeff idx k ≤ 1 :=
  ((P.summable idx).le_tsum k fun l _ ↦ P.nonneg idx l).trans_eq (P.tsum_eq_one idx)

private lemma summable_abs_term {E : Type*} {m : ℕ} (P : PolyStochasticMatrix E m)
    (x : lp (fun _ : E ↦ ℝ) 1) (k : E) :
    Summable (fun idx : Fin m → E ↦ |P.coeff idx k * ∏ r : Fin m, x (idx r)|) := by
  have hdom := summable_pi_prod_of_nonneg (fun i ↦ abs_nonneg (x i)) (summable_abs_lp_one x) m
  refine hdom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun idx ↦ ?_
  rw [abs_mul, abs_of_nonneg (P.nonneg idx k), Finset.abs_prod]
  exact mul_le_of_le_one_left (Finset.prod_nonneg fun r _ ↦ abs_nonneg (x (idx r)))
    (P.coeff_le_one idx k)

private lemma summable_term {E : Type*} {m : ℕ} (P : PolyStochasticMatrix E m)
    (x : lp (fun _ : E ↦ ℝ) 1) (k : E) :
    Summable (fun idx : Fin m → E ↦ P.coeff idx k * ∏ r : Fin m, x (idx r)) :=
  (P.summable_abs_term x k).of_abs

private lemma sum_abs_eval_le {E : Type*} {m : ℕ} (P : PolyStochasticMatrix E m)
    (x : lp (fun _ : E ↦ ℝ) 1) (s : Finset E) :
    ∑ k ∈ s, |∑' idx : Fin m → E, P.coeff idx k * ∏ r : Fin m, x (idx r)| ≤ ‖x‖ ^ m := by
  have hdom := summable_pi_prod_of_nonneg (fun i ↦ abs_nonneg (x i)) (summable_abs_lp_one x) m
  have hterm_sum : ∀ k : E,
      Summable (fun idx : Fin m → E ↦ P.coeff idx k * ∏ r : Fin m, |x (idx r)|) := fun k ↦ by
    simpa only [abs_mul, abs_of_nonneg (P.nonneg _ k), Finset.abs_prod] using
      P.summable_abs_term x k
  have hle_sum : ∀ k : E,
      |∑' idx : Fin m → E, P.coeff idx k * ∏ r : Fin m, x (idx r)| ≤
        ∑' idx : Fin m → E, P.coeff idx k * ∏ r : Fin m, |x (idx r)| := fun k ↦ by
    have hnorm : Summable (fun idx : Fin m → E ↦ ‖P.coeff idx k * ∏ r : Fin m, x (idx r)‖) := by
      simpa only [Real.norm_eq_abs] using P.summable_abs_term x k
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.nonneg _ k), Finset.abs_prod] using
      norm_tsum_le_tsum_norm hnorm
  calc
    ∑ k ∈ s, |∑' idx : Fin m → E, P.coeff idx k * ∏ r : Fin m, x (idx r)|
      ≤ ∑ k ∈ s, ∑' idx : Fin m → E, P.coeff idx k * ∏ r : Fin m, |x (idx r)| :=
        Finset.sum_le_sum fun k _ ↦ hle_sum k
    _ = ∑' idx : Fin m → E, ∑ k ∈ s, P.coeff idx k * ∏ r : Fin m, |x (idx r)| :=
        (Summable.tsum_finsetSum fun k _ ↦ hterm_sum k).symm
    _ ≤ ∑' idx : Fin m → E, ∏ r : Fin m, |x (idx r)| := by
        refine (summable_sum fun k _ ↦ hterm_sum k).tsum_le_tsum (fun idx ↦ ?_) hdom
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (Finset.prod_nonneg fun r _ ↦ abs_nonneg (x (idx r)))
          (((P.summable idx).sum_le_tsum s fun k _ ↦ P.nonneg idx k).trans_eq (P.tsum_eq_one idx))
    _ = ‖x‖ ^ m := by
        rw [norm_lp_one_eq_tsum_abs,
          tsum_pow_eq_tsum_pi (fun i ↦ abs_nonneg (x i)) (summable_abs_lp_one x) m]

private lemma memℓp_eval {E : Type*} {m : ℕ} (P : PolyStochasticMatrix E m)
    (x : lp (fun _ : E ↦ ℝ) 1) :
    Memℓp (fun k : E ↦ ∑' idx : Fin m → E, P.coeff idx k * ∏ r : Fin m, x (idx r)) 1 :=
  memℓp_gen' (C := ‖x‖ ^ m) fun s ↦ by
    simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using P.sum_abs_eval_le x s

/-- The `m`-ordered polynomial stochastic operator `ℓ¹(E) → ℓ¹(E)` associated to a polynomial
stochastic hypermatrix `P`. -/
noncomputable def eval {E : Type*} {m : ℕ} (P : PolyStochasticMatrix E m)
    (x : lp (fun _ : E ↦ ℝ) 1) : lp (fun _ : E ↦ ℝ) 1 :=
  ⟨fun k : E ↦ ∑' idx : Fin m → E, P.coeff idx k * ∏ r : Fin m, x (idx r), P.memℓp_eval x⟩

/-- Coordinate formula for `Dynamics.PolyStochasticMatrix.eval`. -/
@[simp, grind =]
theorem eval_apply {E : Type*} {m : ℕ} (P : PolyStochasticMatrix E m)
    (x : lp (fun _ : E ↦ ℝ) 1) (k : E) :
    P.eval x k = ∑' idx : Fin m → E, P.coeff idx k * ∏ r : Fin m, x (idx r) :=
  (rfl)

/-- Definitional coordinate characterization of `Dynamics.PolyStochasticMatrix.eval`. -/
theorem eval_def {E : Type*} {m : ℕ} (P : PolyStochasticMatrix E m)
    (x : lp (fun _ : E ↦ ℝ) 1) :
    (P.eval x : E → ℝ) =
      fun k : E ↦ ∑' idx : Fin m → E, P.coeff idx k * ∏ r : Fin m, x (idx r) :=
  (rfl)

/-- The `ℓ¹`-norm of `P.eval x` is bounded by `‖x‖ ^ m`. -/
theorem norm_eval_le {E : Type*} {m : ℕ} (P : PolyStochasticMatrix E m)
    (x : lp (fun _ : E ↦ ℝ) 1) : ‖P.eval x‖ ≤ ‖x‖ ^ m := by
  rw [norm_lp_one_eq_tsum_abs]
  exact (summable_abs_lp_one (P.eval x)).tsum_le_of_sum_le fun s ↦ P.sum_abs_eval_le x s

/-- A polynomial stochastic operator preserves coordinatewise nonnegativity. -/
theorem eval_nonneg {E : Type*} {m : ℕ} (P : PolyStochasticMatrix E m)
    {x : lp (fun _ : E ↦ ℝ) 1} (hx : ∀ i, 0 ≤ x i) (k : E) : 0 ≤ P.eval x k :=
  tsum_nonneg fun idx ↦ mul_nonneg (P.nonneg idx k) (Finset.prod_nonneg fun r _ ↦ hx (idx r))

/-- On nonnegative vectors `x ∈ ℓ¹(E)`, the total mass of `P.eval x` equals `(∑' i, x i) ^ m`. -/
theorem tsum_eval_of_nonneg {E : Type*} {m : ℕ} (P : PolyStochasticMatrix E m)
    {x : lp (fun _ : E ↦ ℝ) 1} (hx : ∀ i, 0 ≤ x i) :
    ∑' k : E, P.eval x k = (∑' i : E, x i) ^ m := by
  have hsum_pi := summable_pi_prod_of_nonneg hx (summable_lp_one x) m
  have hnn_term : ∀ (k : E) (idx : Fin m → E), 0 ≤ P.coeff idx k * ∏ r : Fin m, x (idx r) :=
    fun k idx ↦ mul_nonneg (P.nonneg idx k) (Finset.prod_nonneg fun r _ ↦ hx (idx r))
  have h_enn :
      ENNReal.ofReal (∑' k : E, P.eval x k) = ENNReal.ofReal ((∑' i : E, x i) ^ m) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (P.eval_nonneg hx) (summable_lp_one (P.eval x))]
    calc
      ∑' k : E, ENNReal.ofReal (P.eval x k)
        = ∑' k : E, ∑' idx : Fin m → E,
            ENNReal.ofReal (P.coeff idx k * ∏ r : Fin m, x (idx r)) :=
          tsum_congr fun k ↦ by
            rw [eval_apply, ENNReal.ofReal_tsum_of_nonneg (hnn_term k) (P.summable_term x k)]
      _ = ∑' idx : Fin m → E, ∑' k : E,
            ENNReal.ofReal (P.coeff idx k * ∏ r : Fin m, x (idx r)) := tsum_comm
      _ = ∑' idx : Fin m → E, ENNReal.ofReal (∏ r : Fin m, x (idx r)) :=
          tsum_congr fun idx ↦ by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hnn_term k idx)
                ((P.summable idx).mul_right _),
              tsum_mul_right, P.tsum_eq_one idx, one_mul]
      _ = ENNReal.ofReal (∑' idx : Fin m → E, ∏ r : Fin m, x (idx r)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun idx ↦ Finset.prod_nonneg fun r _ ↦ hx (idx r))
            hsum_pi).symm
      _ = ENNReal.ofReal ((∑' i : E, x i) ^ m) := by rw [tsum_pow_lp_one hx m]
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg (P.eval_nonneg hx))
    (pow_nonneg (tsum_nonneg hx) m)).mp h_enn

/-- Every polynomial stochastic operator maps `lpSimplex E` into itself. -/
theorem mapsTo_lpSimplex {E : Type*} {m : ℕ} (P : PolyStochasticMatrix E m) :
    Set.MapsTo P.eval (lpSimplex E) (lpSimplex E) := by
  intro x hx
  rw [mem_lpSimplex_iff] at hx ⊢
  exact ⟨P.eval_nonneg hx.1, by rw [P.tsum_eval_of_nonneg hx.1, hx.2, one_pow]⟩

end PolyStochasticMatrix

end PolyStochastic

/-! ### 2. Hereditary cubic stochastic matrices and discrete quadratic stochastic operators -/

section HereditaryOperators

/-- A symmetric hereditary cubic stochastic matrix `(P_{ij,k})_{i,j,k ∈ E}` on a state space `E`,
governing binary hereditary interactions of a discrete quadratic stochastic operator (DQSO). -/
@[ext]
structure HereditaryMatrix (E : Type*) where
  /-- Hereditary transition probability `P_{ij,k}` for parent states `i, j` and offspring `k`. -/
  coeff : E → E → E → ℝ
  /-- Every hereditary transition probability is nonnegative. -/
  nonneg : ∀ i j k, 0 ≤ coeff i j k
  /-- Symmetry in the two parent indices: `P_{ij,k} = P_{ji,k}`. -/
  symm : ∀ i j k, coeff i j k = coeff j i k
  /-- For every parent pair `(i, j)`, the output distribution `k ↦ coeff i j k` is summable. -/
  summable : ∀ i j, Summable (coeff i j)
  /-- For every parent pair `(i, j)`, the output probabilities sum to `1`. -/
  tsum_eq_one : ∀ i j, ∑' k : E, coeff i j k = 1

namespace HereditaryMatrix

/-- Every entry of a symmetric hereditary cubic stochastic matrix is at most `1`. -/
theorem coeff_le_one {E : Type*} (P : HereditaryMatrix E) (i j k : E) :
    P.coeff i j k ≤ 1 :=
  ((P.summable i j).le_tsum k fun l _ ↦ P.nonneg i j l).trans_eq (P.tsum_eq_one i j)

/-- View a symmetric hereditary cubic stochastic matrix as a `2`-ordered polynomial stochastic
hypermatrix. -/
noncomputable def toPolyStochasticMatrix {E : Type*} (P : HereditaryMatrix E) :
    PolyStochasticMatrix E 2 where
  coeff idx k := P.coeff (idx 0) (idx 1) k
  nonneg idx k := P.nonneg (idx 0) (idx 1) k
  summable idx := P.summable (idx 0) (idx 1)
  tsum_eq_one idx := P.tsum_eq_one (idx 0) (idx 1)

/-- Definitional unfolding of `Dynamics.HereditaryMatrix.toPolyStochasticMatrix`. -/
theorem toPolyStochasticMatrix_def {E : Type*} (P : HereditaryMatrix E) :
    P.toPolyStochasticMatrix =
      { coeff := fun idx k ↦ P.coeff (idx 0) (idx 1) k
        nonneg := fun idx k ↦ P.nonneg (idx 0) (idx 1) k
        summable := fun idx ↦ P.summable (idx 0) (idx 1)
        tsum_eq_one := fun idx ↦ P.tsum_eq_one (idx 0) (idx 1) } :=
  (rfl)

/-- Coefficient evaluation of `Dynamics.HereditaryMatrix.toPolyStochasticMatrix`. -/
@[simp, grind =]
theorem toPolyStochasticMatrix_coeff {E : Type*} (P : HereditaryMatrix E)
    (idx : Fin 2 → E) (k : E) :
    P.toPolyStochasticMatrix.coeff idx k = P.coeff (idx 0) (idx 1) k :=
  (rfl)

private def finTwoEquivProd (E : Type*) : (Fin 2 → E) ≃ E × E where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by ext r; fin_cases r <;> rfl
  right_inv p := by cases p; rfl

private lemma summable_prod_abs {E : Type*} (P : HereditaryMatrix E)
    (x : lp (fun _ : E ↦ ℝ) 1) (k : E) :
    Summable (fun p : E × E ↦ |P.coeff p.1 p.2 k * x p.1 * x p.2|) := by
  have hdom := (summable_abs_lp_one x).mul_of_nonneg (summable_abs_lp_one x)
    (fun i ↦ abs_nonneg (x i)) (fun j ↦ abs_nonneg (x j))
  refine hdom.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun p ↦ ?_
  rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (P.nonneg p.1 p.2 k)]
  exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (P.coeff_le_one p.1 p.2 k)

private lemma summable_prod {E : Type*} (P : HereditaryMatrix E)
    (x : lp (fun _ : E ↦ ℝ) 1) (k : E) :
    Summable (fun p : E × E ↦ P.coeff p.1 p.2 k * x p.1 * x p.2) :=
  (P.summable_prod_abs x k).of_abs

private lemma summable_inner {E : Type*} (P : HereditaryMatrix E)
    (x : lp (fun _ : E ↦ ℝ) 1) (k i : E) :
    Summable (fun j : E ↦ P.coeff i j k * x i * x j) := by
  refine (((summable_abs_lp_one x).mul_left |x i|).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    fun j ↦ ?_).of_abs
  rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (P.nonneg i j k)]
  exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (P.coeff_le_one i j k)

/-- The discrete quadratic stochastic operator (DQSO) `ℓ¹(E) → ℓ¹(E)` associated to a symmetric
hereditary cubic stochastic matrix `P`. -/
noncomputable def eval {E : Type*} (P : HereditaryMatrix E) (x : lp (fun _ : E ↦ ℝ) 1) :
    lp (fun _ : E ↦ ℝ) 1 :=
  P.toPolyStochasticMatrix.eval x

/-- Definitional equality between `HereditaryMatrix.eval` and `toPolyStochasticMatrix.eval`. -/
theorem toPolyStochasticMatrix_eval {E : Type*} (P : HereditaryMatrix E)
    (x : lp (fun _ : E ↦ ℝ) 1) :
    P.toPolyStochasticMatrix.eval x = P.eval x :=
  (rfl)

/-- Product-series formula for coordinates of `Dynamics.HereditaryMatrix.eval`. -/
theorem eval_eq_tsum_prod {E : Type*} (P : HereditaryMatrix E)
    (x : lp (fun _ : E ↦ ℝ) 1) (k : E) :
    P.eval x k = ∑' p : E × E, P.coeff p.1 p.2 k * x p.1 * x p.2 := by
  rw [← P.toPolyStochasticMatrix_eval x, PolyStochasticMatrix.eval_apply,
    ← (finTwoEquivProd E).tsum_eq]
  exact tsum_congr fun f ↦ by simp [finTwoEquivProd, Fin.prod_univ_two, mul_assoc]

/-- Iterated-series coordinate formula for `Dynamics.HereditaryMatrix.eval`. -/
@[simp, grind =]
theorem eval_apply {E : Type*} (P : HereditaryMatrix E)
    (x : lp (fun _ : E ↦ ℝ) 1) (k : E) :
    P.eval x k = ∑' i : E, ∑' j : E, P.coeff i j k * x i * x j := by
  rw [P.eval_eq_tsum_prod x k]
  exact (P.summable_prod x k).tsum_prod' fun i ↦ P.summable_inner x k i

/-- Coordinatewise functional form of `Dynamics.HereditaryMatrix.eval`. -/
theorem eval_def {E : Type*} (P : HereditaryMatrix E) (x : lp (fun _ : E ↦ ℝ) 1) :
    (P.eval x : E → ℝ) = fun k : E ↦ ∑' i : E, ∑' j : E, P.coeff i j k * x i * x j :=
  funext (P.eval_apply x)

/-- Every discrete quadratic stochastic operator maps `0` to `0`. -/
@[simp]
theorem eval_zero {E : Type*} (P : HereditaryMatrix E) : P.eval 0 = 0 := by
  ext k; simp

/-- Quadratic homogeneity of discrete quadratic stochastic operators:
`P.eval (r • x) = (r ^ 2) • P.eval x`. -/
theorem eval_smul {E : Type*} (P : HereditaryMatrix E) (r : ℝ) (x : lp (fun _ : E ↦ ℝ) 1) :
    P.eval (r • x) = (r ^ 2) • P.eval x := by
  ext k
  change P.eval (r • x) k = r ^ 2 * P.eval x k
  rw [P.eval_eq_tsum_prod, P.eval_eq_tsum_prod, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  change P.coeff p.1 p.2 k * (r * x p.1) * (r * x p.2) = r ^ 2 * (P.coeff p.1 p.2 k * x p.1 * x p.2)
  ring

/-- Evaluating a DQSO at the `i`-th standard basis vector gives the diagonal hereditary
distribution `k ↦ P.coeff i i k`. -/
@[grind =]
theorem eval_lpStdBasis_apply {E : Type*} (P : HereditaryMatrix E) (i k : E) :
    P.eval (lpStdBasis E i) k = P.coeff i i k := by
  rw [P.eval_apply, tsum_eq_single i]
  · rw [tsum_eq_single i]
    · simp
    · intro j hj; rw [lpStdBasis_apply_of_ne hj, mul_zero]
  · intro l hl; simp [lpStdBasis_apply_of_ne hl]

/-- A DQSO preserves coordinatewise nonnegativity. -/
theorem eval_nonneg {E : Type*} (P : HereditaryMatrix E) {x : lp (fun _ : E ↦ ℝ) 1}
    (hx : ∀ i, 0 ≤ x i) (k : E) : 0 ≤ P.eval x k :=
  P.toPolyStochasticMatrix.eval_nonneg hx k

/-- On nonnegative vectors `x ∈ ℓ¹(E)`, a DQSO squares total mass:
`∑' k, P.eval x k = (∑' i, x i) ^ 2`. -/
theorem tsum_eval_of_nonneg {E : Type*} (P : HereditaryMatrix E) {x : lp (fun _ : E ↦ ℝ) 1}
    (hx : ∀ i, 0 ≤ x i) : ∑' k : E, P.eval x k = (∑' i : E, x i) ^ 2 :=
  P.toPolyStochasticMatrix.tsum_eval_of_nonneg hx

/-- Quadratic `ℓ¹`-norm bound for a DQSO: `‖P.eval x‖ ≤ ‖x‖ ^ 2`. -/
theorem norm_eval_le {E : Type*} (P : HereditaryMatrix E) (x : lp (fun _ : E ↦ ℝ) 1) :
    ‖P.eval x‖ ≤ ‖x‖ ^ 2 :=
  P.toPolyStochasticMatrix.norm_eval_le x

/-- Local Lipschitz estimate for a DQSO on `ℓ¹(E)`:
`‖P.eval x - P.eval y‖ ≤ (‖x‖ + ‖y‖) * ‖x - y‖`. -/
theorem norm_eval_sub_eval_le {E : Type*} (P : HereditaryMatrix E)
    (x y : lp (fun _ : E ↦ ℝ) 1) :
    ‖P.eval x - P.eval y‖ ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by
  let d : lp (fun _ : E ↦ ℝ) 1 := x - y
  let f1 : E × E → ℝ := fun p ↦ |d p.1| * |x p.2|
  let f2 : E × E → ℝ := fun p ↦ |y p.1| * |d p.2|
  let B : E × E → ℝ := fun p ↦ f1 p + f2 p
  have hB_nn : ∀ p : E × E, 0 ≤ B p := fun p ↦
    add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsum1 : Summable f1 := (summable_abs_lp_one d).mul_of_nonneg (summable_abs_lp_one x)
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  have hsum2 : Summable f2 := (summable_abs_lp_one y).mul_of_nonneg (summable_abs_lp_one d)
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  have hsumB : Summable B := hsum1.add hsum2
  have htsumB : ∑' p : E × E, B p = (‖x‖ + ‖y‖) * ‖d‖ := by
    have h1 := ((summable_abs_lp_one d).tsum_mul_tsum (summable_abs_lp_one x) hsum1).symm
    have h2 := ((summable_abs_lp_one y).tsum_mul_tsum (summable_abs_lp_one d) hsum2).symm
    rw [hsum1.tsum_add hsum2, h1, h2, ← norm_lp_one_eq_tsum_abs d,
      ← norm_lp_one_eq_tsum_abs x, ← norm_lp_one_eq_tsum_abs y]
    ring
  have hsum_PB : ∀ k : E, Summable (fun p : E × E ↦ P.coeff p.1 p.2 k * B p) := fun k ↦
    hsumB.of_nonneg_of_le (fun p ↦ mul_nonneg (P.nonneg p.1 p.2 k) (hB_nn p)) fun p ↦
      mul_le_of_le_one_left (hB_nn p) (P.coeff_le_one p.1 p.2 k)
  have hpt : ∀ (k : E) (p : E × E),
      ‖P.coeff p.1 p.2 k * x p.1 * x p.2 - P.coeff p.1 p.2 k * y p.1 * y p.2‖ ≤
        P.coeff p.1 p.2 k * B p := fun k p ↦ by
    have hid : P.coeff p.1 p.2 k * x p.1 * x p.2 - P.coeff p.1 p.2 k * y p.1 * y p.2 =
        P.coeff p.1 p.2 k * (d p.1 * x p.2 + y p.1 * d p.2) := by
      change _ = P.coeff p.1 p.2 k * ((x p.1 - y p.1) * x p.2 + y p.1 * (x p.2 - y p.2)); ring
    rw [Real.norm_eq_abs, hid, abs_mul, abs_of_nonneg (P.nonneg p.1 p.2 k)]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])) (P.nonneg p.1 p.2 k)
  have hcoord : ∀ k : E,
      |P.eval x k - P.eval y k| ≤ ∑' p : E × E, P.coeff p.1 p.2 k * B p := fun k ↦ by
    rw [P.eval_eq_tsum_prod x k, P.eval_eq_tsum_prod y k,
      ← (P.summable_prod x k).tsum_sub (P.summable_prod y k)]
    have hdiff := (hsum_PB k).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hpt k)
    exact (norm_tsum_le_tsum_norm hdiff).trans (hdiff.tsum_le_tsum (hpt k) (hsum_PB k))
  rw [norm_lp_one_eq_tsum_abs]
  refine (summable_abs_lp_one (P.eval x - P.eval y)).tsum_le_of_sum_le fun s ↦ ?_
  calc
    ∑ k ∈ s, |(P.eval x - P.eval y) k|
      ≤ ∑ k ∈ s, ∑' p : E × E, P.coeff p.1 p.2 k * B p :=
        Finset.sum_le_sum fun k _ ↦ hcoord k
    _ = ∑' p : E × E, ∑ k ∈ s, P.coeff p.1 p.2 k * B p :=
        (Summable.tsum_finsetSum fun k _ ↦ hsum_PB k).symm
    _ ≤ ∑' p : E × E, B p := by
        refine (summable_sum fun k _ ↦ hsum_PB k).tsum_le_tsum (fun p ↦ ?_) hsumB
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (hB_nn p)
          (((P.summable p.1 p.2).sum_le_tsum s fun k _ ↦ P.nonneg p.1 p.2 k).trans_eq
            (P.tsum_eq_one p.1 p.2))
    _ = (‖x‖ + ‖y‖) * ‖d‖ := htsumB

/-- Every discrete quadratic stochastic operator is continuous on `ℓ¹(E)`. -/
theorem continuous_eval {E : Type*} (P : HereditaryMatrix E) : Continuous P.eval := by
  rw [Metric.continuous_iff]
  intro x ε hε
  let M : ℝ := 2 * ‖x‖ + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM_pos), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hy1 : ‖y - x‖ < 1 := lt_of_lt_of_le hy (min_le_left _ _)
  have hyM : ‖y - x‖ < ε / M := lt_of_lt_of_le hy (min_le_right _ _)
  have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
    simpa [sub_add_cancel] using norm_add_le (y - x) x
  calc
    ‖P.eval y - P.eval x‖ ≤ (‖y‖ + ‖x‖) * ‖y - x‖ := P.norm_eval_sub_eval_le y x
    _ ≤ M * ‖y - x‖ := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hyM hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-! ### 3. Invariance and three-way unit-ball surjectivity equivalence -/

/-- A DQSO maps each scaled simplex `lpScaledSimplex E r` into `lpScaledSimplex E (r ^ 2)`. -/
theorem mapsTo_lpScaledSimplex {E : Type*} (P : HereditaryMatrix E) (r : ℝ) :
    Set.MapsTo P.eval (lpScaledSimplex E r) (lpScaledSimplex E (r ^ 2)) := by
  intro x hx
  rw [mem_lpScaledSimplex_iff] at hx ⊢
  exact ⟨P.eval_nonneg hx.1, by rw [P.tsum_eval_of_nonneg hx.1, hx.2]⟩

/-- A DQSO maps the probability simplex `lpSimplex E` into itself. -/
theorem mapsTo_lpSimplex {E : Type*} (P : HereditaryMatrix E) :
    Set.MapsTo P.eval (lpSimplex E) (lpSimplex E) :=
  P.toPolyStochasticMatrix.mapsTo_lpSimplex

/-- A DQSO maps the nonnegative unit ball `lpPosUnitBall E` into itself. -/
theorem mapsTo_lpPosUnitBall {E : Type*} (P : HereditaryMatrix E) :
    Set.MapsTo P.eval (lpPosUnitBall E) (lpPosUnitBall E) := by
  intro x hx
  rw [mem_lpPosUnitBall_iff] at hx ⊢
  refine ⟨P.eval_nonneg hx.1, ?_⟩
  rw [P.tsum_eval_of_nonneg hx.1]
  have hnn : 0 ≤ ∑' i : E, x i := tsum_nonneg hx.1
  nlinarith [hx.2]

/-- A DQSO maps the radial interior `lpPosUnitBall E \ lpSimplex E` into itself. -/
theorem mapsTo_lpPosUnitBall_diff_lpSimplex {E : Type*} (P : HereditaryMatrix E) :
    Set.MapsTo P.eval (lpPosUnitBall E \ lpSimplex E) (lpPosUnitBall E \ lpSimplex E) := by
  rintro x ⟨hx_ball, hx_not_simp⟩
  refine ⟨P.mapsTo_lpPosUnitBall hx_ball, fun hmem ↦ hx_not_simp ?_⟩
  rw [mem_lpPosUnitBall_iff] at hx_ball
  rw [mem_lpSimplex_iff] at hmem ⊢
  have hsum_sq : (∑' i : E, x i) ^ 2 = 1 := by
    rw [← P.tsum_eval_of_nonneg hx_ball.1, hmem.2]
  have hnn : 0 ≤ ∑' i : E, x i := tsum_nonneg hx_ball.1
  exact ⟨hx_ball.1, by nlinarith [hx_ball.2]⟩

/-- Three-way equivalence of surjectivity for a DQSO on `lpPosUnitBall E`, `lpSimplex E`, and
`lpPosUnitBall E \ lpSimplex E`. -/
theorem surjOn_lpPosUnitBall_tfae {E : Type*} (P : HereditaryMatrix E) :
    List.TFAE
      [ Set.SurjOn P.eval (lpPosUnitBall E) (lpPosUnitBall E),
        Set.SurjOn P.eval (lpSimplex E) (lpSimplex E),
        Set.SurjOn P.eval (lpPosUnitBall E \ lpSimplex E) (lpPosUnitBall E \ lpSimplex E) ] := by
  tfae_have 1 → 2 := by
    intro hsurj y hy
    obtain ⟨x, hx_ball, hxy⟩ := hsurj (lpSimplex_subset_lpPosUnitBall E hy)
    refine ⟨x, by_contra fun hx_not ↦ ?_, hxy⟩
    have hdiff := P.mapsTo_lpPosUnitBall_diff_lpSimplex ⟨hx_ball, hx_not⟩
    exact hdiff.2 (hxy ▸ hy)
  tfae_have 2 → 3 := by
    intro hsurj z ⟨hz_ball, hz_not_simp⟩
    rw [mem_lpPosUnitBall_iff] at hz_ball
    have hs_nn : 0 ≤ ∑' k : E, z k := tsum_nonneg hz_ball.1
    have hs_lt : ∑' k : E, z k < 1 :=
      lt_of_le_of_ne hz_ball.2 fun heq ↦ hz_not_simp (mem_lpSimplex_iff.mpr ⟨hz_ball.1, heq⟩)
    by_cases hs0 : ∑' k : E, z k = 0
    · have hz0 := eq_zero_of_mem_lpScaledSimplex_zero (mem_lpScaledSimplex_iff.mpr ⟨hz_ball.1, hs0⟩)
      refine ⟨0, ⟨mem_lpPosUnitBall_iff.mpr ⟨fun _ ↦ le_rfl, by simp⟩,
        fun h0 ↦ by simpa using (mem_lpSimplex_iff.mp h0).2⟩, by rw [P.eval_zero, hz0]⟩
    · have hs_pos : 0 < ∑' k : E, z k := lt_of_le_of_ne hs_nn (Ne.symm hs0)
      let s : ℝ := ∑' k : E, z k
      have hz_scaled : z ∈ lpScaledSimplex E s := mem_lpScaledSimplex_iff.mpr ⟨hz_ball.1, rfl⟩
      obtain ⟨u, hu_simp, hPu⟩ := hsurj (inv_smul_mem_lpSimplex hs_pos hz_scaled)
      let r : ℝ := Real.sqrt s
      have hr_lt : r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hs_lt)
      have hru : r • u ∈ lpScaledSimplex E r := by
        simpa [mul_one] using smul_mem_lpScaledSimplex (Real.sqrt_nonneg s)
          (show u ∈ lpScaledSimplex E 1 by rwa [← lpSimplex_def])
      rw [mem_lpScaledSimplex_iff] at hru
      refine ⟨r • u, ⟨mem_lpPosUnitBall_iff.mpr ⟨hru.1, hru.2.le.trans hr_lt.le⟩,
        fun h1 ↦ by linarith [hru.2, (mem_lpSimplex_iff.mp h1).2]⟩, ?_⟩
      rw [P.eval_smul, hPu, Real.sq_sqrt hs_pos.le, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
  tfae_have 3 → 1 := by
    intro hsurj y hy
    by_cases hy_simp : y ∈ lpSimplex E
    · have hy4 : ((1 / 4 : ℝ) • y) ∈ lpScaledSimplex E (1 / 4) := by
        simpa [mul_one] using smul_mem_lpScaledSimplex (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (show y ∈ lpScaledSimplex E 1 by rwa [← lpSimplex_def])
      rw [mem_lpScaledSimplex_iff] at hy4
      have hy4_diff : (1 / 4 : ℝ) • y ∈ lpPosUnitBall E \ lpSimplex E :=
        ⟨mem_lpPosUnitBall_iff.mpr ⟨hy4.1, by rw [hy4.2]; norm_num⟩,
          fun h1 ↦ by linarith [hy4.2, (mem_lpSimplex_iff.mp h1).2]⟩
      obtain ⟨x, hx_diff, hPx⟩ := hsurj hy4_diff
      have hx_ball := mem_lpPosUnitBall_iff.mp hx_diff.1
      have hx_sum_nn : 0 ≤ ∑' i : E, x i := tsum_nonneg hx_ball.1
      have hx_sum_sq : (∑' i : E, x i) ^ 2 = 1 / 4 := by
        rw [← P.tsum_eval_of_nonneg hx_ball.1, hPx, hy4.2]
      have h2x_simp : (2 : ℝ) • x ∈ lpSimplex E := by
        have hx_half : x ∈ lpScaledSimplex E (1 / 2) :=
          mem_lpScaledSimplex_iff.mpr ⟨hx_ball.1, by nlinarith⟩
        simpa [lpSimplex_def] using smul_mem_lpScaledSimplex (by norm_num : (0 : ℝ) ≤ 2) hx_half
      refine ⟨(2 : ℝ) • x, lpSimplex_subset_lpPosUnitBall E h2x_simp, ?_⟩
      rw [P.eval_smul, hPx, smul_smul]; norm_num
    · obtain ⟨x, hx_diff, hPx⟩ := hsurj ⟨hy, hy_simp⟩
      exact ⟨x, hx_diff.1, hPx⟩
  tfae_finish

/-- Surjectivity of a DQSO on `lpPosUnitBall E` is equivalent to surjectivity on `lpSimplex E`. -/
theorem surjOn_lpPosUnitBall_iff_lpSimplex {E : Type*} (P : HereditaryMatrix E) :
    Set.SurjOn P.eval (lpPosUnitBall E) (lpPosUnitBall E) ↔
      Set.SurjOn P.eval (lpSimplex E) (lpSimplex E) :=
  (P.surjOn_lpPosUnitBall_tfae).out 1 2

/-- Surjectivity of a DQSO on `lpPosUnitBall E \ lpSimplex E` is equivalent to surjectivity on
`lpSimplex E`. -/
theorem surjOn_lpPosUnitBall_diff_lpSimplex_iff_lpSimplex {E : Type*} (P : HereditaryMatrix E) :
    Set.SurjOn P.eval (lpPosUnitBall E \ lpSimplex E) (lpPosUnitBall E \ lpSimplex E) ↔
      Set.SurjOn P.eval (lpSimplex E) (lpSimplex E) :=
  (P.surjOn_lpPosUnitBall_tfae).out 3 2

/-! ### 4. Orthogonality preservation, Volterra, permuted-Volterra, and reindexing -/

/-- A DQSO is **orthogonality preserving** on `lpSimplex E` if it maps every pair of
support-orthogonal probability distributions to support-orthogonal probability distributions. -/
def IsOrthogonalityPreserving {E : Type*} (P : HereditaryMatrix E) : Prop :=
  ∀ ⦃x y : lp (fun _ : E ↦ ℝ) 1⦄, x ∈ lpSimplex E → y ∈ lpSimplex E →
    AreSupportOrthogonal x y → AreSupportOrthogonal (P.eval x) (P.eval y)

/-- Definitional unfolding of `Dynamics.HereditaryMatrix.IsOrthogonalityPreserving`. -/
theorem isOrthogonalityPreserving_def {E : Type*} (P : HereditaryMatrix E) :
    P.IsOrthogonalityPreserving =
      ∀ ⦃x y : lp (fun _ : E ↦ ℝ) 1⦄, x ∈ lpSimplex E → y ∈ lpSimplex E →
        AreSupportOrthogonal x y → AreSupportOrthogonal (P.eval x) (P.eval y) :=
  (rfl)

/-- Logical characterization of `Dynamics.HereditaryMatrix.IsOrthogonalityPreserving`. -/
@[simp, grind =]
theorem isOrthogonalityPreserving_iff {E : Type*} (P : HereditaryMatrix E) :
    P.IsOrthogonalityPreserving ↔
      ∀ ⦃x y : lp (fun _ : E ↦ ℝ) 1⦄, x ∈ lpSimplex E → y ∈ lpSimplex E →
        AreSupportOrthogonal x y → AreSupportOrthogonal (P.eval x) (P.eval y) :=
  Iff.rfl

/-- A DQSO is **Volterra** if `P.coeff i j k = 0` whenever `k ≠ i` and `k ≠ j`. -/
def IsVolterra {E : Type*} (P : HereditaryMatrix E) : Prop :=
  ∀ i j k : E, k ≠ i → k ≠ j → P.coeff i j k = 0

/-- Definitional unfolding of `Dynamics.HereditaryMatrix.IsVolterra`. -/
theorem isVolterra_def {E : Type*} (P : HereditaryMatrix E) :
    P.IsVolterra = ∀ i j k : E, k ≠ i → k ≠ j → P.coeff i j k = 0 :=
  (rfl)

/-- Logical characterization of `Dynamics.HereditaryMatrix.IsVolterra`. -/
@[simp, grind =]
theorem isVolterra_iff {E : Type*} (P : HereditaryMatrix E) :
    P.IsVolterra ↔ ∀ i j k : E, k ≠ i → k ≠ j → P.coeff i j k = 0 :=
  Iff.rfl

/-- Given a permutation `σ : Equiv.Perm E`, a DQSO is **`σ`-Volterra** if `P.coeff i j k = 0`
whenever `σ k ≠ i` and `σ k ≠ j`. -/
def IsPermVolterraFor {E : Type*} (P : HereditaryMatrix E) (σ : Equiv.Perm E) : Prop :=
  ∀ i j k : E, σ k ≠ i → σ k ≠ j → P.coeff i j k = 0

/-- Definitional unfolding of `Dynamics.HereditaryMatrix.IsPermVolterraFor`. -/
theorem isPermVolterraFor_def {E : Type*} (P : HereditaryMatrix E) (σ : Equiv.Perm E) :
    P.IsPermVolterraFor σ = ∀ i j k : E, σ k ≠ i → σ k ≠ j → P.coeff i j k = 0 :=
  (rfl)

/-- Logical characterization of `Dynamics.HereditaryMatrix.IsPermVolterraFor`. -/
@[simp, grind =]
theorem isPermVolterraFor_iff {E : Type*} (P : HereditaryMatrix E) (σ : Equiv.Perm E) :
    P.IsPermVolterraFor σ ↔ ∀ i j k : E, σ k ≠ i → σ k ≠ j → P.coeff i j k = 0 :=
  Iff.rfl

/-- A DQSO is **permuted-Volterra** if it is `σ`-Volterra for some permutation
`σ : Equiv.Perm E`. -/
def IsPermVolterra {E : Type*} (P : HereditaryMatrix E) : Prop :=
  ∃ σ : Equiv.Perm E, P.IsPermVolterraFor σ

/-- Definitional unfolding of `Dynamics.HereditaryMatrix.IsPermVolterra`. -/
theorem isPermVolterra_def {E : Type*} (P : HereditaryMatrix E) :
    P.IsPermVolterra = ∃ σ : Equiv.Perm E, P.IsPermVolterraFor σ :=
  (rfl)

/-- Logical characterization of `Dynamics.HereditaryMatrix.IsPermVolterra`. -/
@[simp, grind =]
theorem isPermVolterra_iff {E : Type*} (P : HereditaryMatrix E) :
    P.IsPermVolterra ↔ ∃ σ : Equiv.Perm E, P.IsPermVolterraFor σ :=
  Iff.rfl

/-- Being `(Equiv.refl E)`-Volterra is equivalent to being Volterra. -/
theorem isPermVolterraFor_refl_iff {E : Type*} (P : HereditaryMatrix E) :
    P.IsPermVolterraFor (Equiv.refl E) ↔ P.IsVolterra :=
  Iff.rfl

/-- Every Volterra DQSO is permuted-Volterra. -/
theorem IsVolterra.isPermVolterra {E : Type*} {P : HereditaryMatrix E} (hP : P.IsVolterra) :
    P.IsPermVolterra :=
  ⟨Equiv.refl E, hP⟩

/-- Reindex the output state of a hereditary matrix `P` by `σ.symm`:
`(P.reindexOut σ).coeff i j k = P.coeff i j (σ.symm k)`. -/
noncomputable def reindexOut {E : Type*} (P : HereditaryMatrix E) (σ : Equiv.Perm E) :
    HereditaryMatrix E where
  coeff i j k := P.coeff i j (σ.symm k)
  nonneg i j k := P.nonneg i j (σ.symm k)
  symm i j k := P.symm i j (σ.symm k)
  summable i j := (P.summable i j).comp_injective σ.symm.injective
  tsum_eq_one i j := (σ.symm.tsum_eq (P.coeff i j)).trans (P.tsum_eq_one i j)

/-- Definitional unfolding of `Dynamics.HereditaryMatrix.reindexOut`. -/
theorem reindexOut_def {E : Type*} (P : HereditaryMatrix E) (σ : Equiv.Perm E) :
    P.reindexOut σ =
      { coeff := fun i j k ↦ P.coeff i j (σ.symm k)
        nonneg := fun i j k ↦ P.nonneg i j (σ.symm k)
        symm := fun i j k ↦ P.symm i j (σ.symm k)
        summable := fun i j ↦ (P.summable i j).comp_injective σ.symm.injective
        tsum_eq_one := fun i j ↦ (σ.symm.tsum_eq (P.coeff i j)).trans (P.tsum_eq_one i j) } :=
  (rfl)

/-- Entry formula for `Dynamics.HereditaryMatrix.reindexOut`. -/
@[simp, grind =]
theorem reindexOut_coeff {E : Type*} (P : HereditaryMatrix E) (σ : Equiv.Perm E) (i j k : E) :
    (P.reindexOut σ).coeff i j k = P.coeff i j (σ.symm k) :=
  (rfl)

/-- Output reindexing acts by coordinatewise precomposition with `σ.symm` on the DQSO. -/
@[grind =]
theorem reindexOut_eval {E : Type*} (P : HereditaryMatrix E) (σ : Equiv.Perm E)
    (x : lp (fun _ : E ↦ ℝ) 1) (k : E) :
    (P.reindexOut σ).eval x k = P.eval x (σ.symm k) := by
  simp only [eval_apply, reindexOut_coeff]

/-- `P.reindexOut σ` is Volterra if and only if `P` is `σ`-Volterra. -/
theorem reindexOut_isVolterra_iff {E : Type*} (P : HereditaryMatrix E) (σ : Equiv.Perm E) :
    (P.reindexOut σ).IsVolterra ↔ P.IsPermVolterraFor σ := by
  constructor
  · intro h i j k hki hkj
    simpa only [reindexOut_coeff, Equiv.symm_apply_apply] using h i j (σ k) hki hkj
  · intro h i j k hki hkj
    refine h i j (σ.symm k) ?_ ?_ <;> simpa only [Equiv.apply_symm_apply]

/-- Pull back the two parent indices of a hereditary matrix `P` along a map `α : E → E`:
`(P.pullback α).coeff n m k = P.coeff (α n) (α m) k`. -/
noncomputable def pullback {E : Type*} (P : HereditaryMatrix E) (α : E → E) :
    HereditaryMatrix E where
  coeff n m k := P.coeff (α n) (α m) k
  nonneg n m k := P.nonneg (α n) (α m) k
  symm n m k := P.symm (α n) (α m) k
  summable n m := P.summable (α n) (α m)
  tsum_eq_one n m := P.tsum_eq_one (α n) (α m)

/-- Definitional unfolding of `Dynamics.HereditaryMatrix.pullback`. -/
theorem pullback_def {E : Type*} (P : HereditaryMatrix E) (α : E → E) :
    P.pullback α =
      { coeff := fun n m k ↦ P.coeff (α n) (α m) k
        nonneg := fun n m k ↦ P.nonneg (α n) (α m) k
        symm := fun n m k ↦ P.symm (α n) (α m) k
        summable := fun n m ↦ P.summable (α n) (α m)
        tsum_eq_one := fun n m ↦ P.tsum_eq_one (α n) (α m) } :=
  (rfl)

/-- Entry formula for `Dynamics.HereditaryMatrix.pullback`. -/
@[simp, grind =]
theorem pullback_coeff {E : Type*} (P : HereditaryMatrix E) (α : E → E) (n m k : E) :
    (P.pullback α).coeff n m k = P.coeff (α n) (α m) k :=
  (rfl)

end HereditaryMatrix

/-- Push forward an `ℓ¹`-vector `x : lp (fun _ : F ↦ ℝ) 1` along an injection `α : F → E` by
extending by zero outside `Set.range α`. -/
noncomputable def lpPushforward {E F : Type*} {α : F → E} (hα : Function.Injective α)
    (x : lp (fun _ : F ↦ ℝ) 1) : lp (fun _ : E ↦ ℝ) 1 := by
  refine ⟨Function.extend α (x : F → ℝ) (0 : E → ℝ), ?_⟩
  change Memℓp (Function.extend α (x : F → ℝ) (0 : E → ℝ)) 1
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  have hnorm : (fun j : E ↦ ‖Function.extend α (x : F → ℝ) (0 : E → ℝ) j‖ ^ (1 : ℝ≥0∞).toReal) =
      Function.extend α (fun n : F ↦ |x n|) (0 : E → ℝ) := by
    ext j
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    by_cases hj : j ∈ Set.range α
    · obtain ⟨n, rfl⟩ := hj; rw [hα.extend_apply, hα.extend_apply]
    · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj, Pi.zero_apply,
        abs_zero]
  rw [hnorm]
  exact (summable_extend_zero hα).mpr (summable_abs_lp_one x)

/-- Definitional coordinate characterization of `Dynamics.lpPushforward`. -/
theorem lpPushforward_def {E F : Type*} {α : F → E} (hα : Function.Injective α)
    (x : lp (fun _ : F ↦ ℝ) 1) :
    (lpPushforward hα x : E → ℝ) = Function.extend α (x : F → ℝ) (0 : E → ℝ) :=
  (rfl)

/-- Evaluating `lpPushforward hα x` at `α n` recovers `x n`. -/
@[simp]
theorem lpPushforward_apply_self {E F : Type*} {α : F → E} (hα : Function.Injective α)
    (x : lp (fun _ : F ↦ ℝ) 1) (n : F) :
    lpPushforward hα x (α n) = x n :=
  hα.extend_apply (x : F → ℝ) (0 : E → ℝ) n

/-- `lpPushforward hα x` vanishes outside `Set.range α`. -/
theorem lpPushforward_apply_of_not_mem_range {E F : Type*} {α : F → E}
    (hα : Function.Injective α) (x : lp (fun _ : F ↦ ℝ) 1) {j : E} (hj : j ∉ Set.range α) :
    lpPushforward hα x j = 0 :=
  Function.extend_apply' (x : F → ℝ) (0 : E → ℝ) j hj

/-- Pushing forward along an injection maps `lpSimplex F` into `lpSimplex E`. -/
theorem lpPushforward_mapsTo_lpSimplex {E F : Type*} {α : F → E} (hα : Function.Injective α) :
    Set.MapsTo (lpPushforward hα) (lpSimplex F) (lpSimplex E) := by
  intro x hx
  rw [mem_lpSimplex_iff] at hx ⊢
  refine ⟨fun j ↦ ?_, ?_⟩
  · by_cases hj : j ∈ Set.range α
    · obtain ⟨n, rfl⟩ := hj; rw [lpPushforward_apply_self]; exact hx.1 n
    · rw [lpPushforward_apply_of_not_mem_range hα x hj]
  · change ∑' j : E, Function.extend α (x : F → ℝ) (0 : E → ℝ) j = 1
    rw [tsum_extend_zero hα, hx.2]

namespace HereditaryMatrix

/-- Evaluating `P` on `lpPushforward hα x` equals evaluating the pulled-back operator
`P.pullback α` on `x`. -/
theorem eval_lpPushforward {E : Type*} (P : HereditaryMatrix E) {α : E → E}
    (hα : Function.Injective α) (x : lp (fun _ : E ↦ ℝ) 1) :
    P.eval (lpPushforward hα x) = (P.pullback α).eval x := by
  ext k
  rw [P.eval_eq_tsum_prod, (P.pullback α).eval_eq_tsum_prod]
  let α2 : E × E → E × E := Prod.map α α
  have hα2 : Function.Injective α2 := hα.prodMap hα
  have hfun : (fun p : E × E ↦
        P.coeff p.1 p.2 k * lpPushforward hα x p.1 * lpPushforward hα x p.2) =
      Function.extend α2 (fun q : E × E ↦ P.coeff (α q.1) (α q.2) k * x q.1 * x q.2)
        (0 : E × E → ℝ) := by
    ext ⟨i, j⟩
    by_cases hp : (i, j) ∈ Set.range α2
    · obtain ⟨⟨n, m⟩, hnm⟩ := hp
      cases hnm
      change P.coeff (α n) (α m) k * lpPushforward hα x (α n) * lpPushforward hα x (α m) =
        Function.extend α2 (fun q : E × E ↦ P.coeff (α q.1) (α q.2) k * x q.1 * x q.2)
          (0 : E × E → ℝ) (α2 (n, m))
      rw [hα2.extend_apply, lpPushforward_apply_self, lpPushforward_apply_self]
    · rw [Function.extend_apply' _ _ _ hp, Pi.zero_apply]
      by_cases hi : i ∈ Set.range α
      · obtain ⟨n, rfl⟩ := hi
        have hj : j ∉ Set.range α := fun ⟨m, hm⟩ ↦ hp ⟨(n, m), by simp [α2, hm]⟩
        rw [lpPushforward_apply_of_not_mem_range hα x hj, mul_zero]
      · rw [lpPushforward_apply_of_not_mem_range hα x hi, mul_zero, zero_mul]
  rw [hfun, tsum_extend_zero hα2]
  rfl

/-! ### 5. Skew-symmetric Lotka–Volterra characterization and diagonal guard -/

/-- Canonical skew-symmetric tournament matrix associated to a Volterra DQSO `P`, defined with
explicit `0` on the diagonal `i = k` and `2 * P.coeff i k k - 1` off the diagonal. -/
noncomputable def volterraSkew {E : Type*} (P : HereditaryMatrix E) (k i : E) : ℝ :=
  @ite ℝ (i = k) (Classical.propDecidable (i = k)) 0 (2 * P.coeff i k k - 1)

/-- Definitional unfolding of `Dynamics.HereditaryMatrix.volterraSkew`. -/
theorem volterraSkew_def {E : Type*} (P : HereditaryMatrix E) (k i : E) :
    P.volterraSkew k i =
      @ite ℝ (i = k) (Classical.propDecidable (i = k)) 0 (2 * P.coeff i k k - 1) :=
  (rfl)

/-- Diagonal entries of `volterraSkew` vanish. -/
@[simp, grind =]
theorem volterraSkew_self {E : Type*} (P : HereditaryMatrix E) (k : E) :
    P.volterraSkew k k = 0 := by
  classical
  simp [volterraSkew]

/-- Off-diagonal entries of `volterraSkew` equal `2 * P.coeff i k k - 1`. -/
@[simp, grind =]
theorem volterraSkew_of_ne {E : Type*} (P : HereditaryMatrix E) {k i : E} (hik : i ≠ k) :
    P.volterraSkew k i = 2 * P.coeff i k k - 1 := by
  classical
  simp [volterraSkew, hik]

/-- Canonical skew-symmetric tournament matrix associated to a `σ`-Volterra DQSO `P`, defined with
explicit `0` on the diagonal `i = j` and `2 * P.coeff i j (σ.symm j) - 1` off the diagonal. -/
noncomputable def permVolterraSkew {E : Type*} (P : HereditaryMatrix E) (σ : Equiv.Perm E)
    (j i : E) : ℝ :=
  @ite ℝ (i = j) (Classical.propDecidable (i = j)) 0 (2 * P.coeff i j (σ.symm j) - 1)

/-- Definitional unfolding of `Dynamics.HereditaryMatrix.permVolterraSkew`. -/
theorem permVolterraSkew_def {E : Type*} (P : HereditaryMatrix E) (σ : Equiv.Perm E) (j i : E) :
    P.permVolterraSkew σ j i =
      @ite ℝ (i = j) (Classical.propDecidable (i = j)) 0 (2 * P.coeff i j (σ.symm j) - 1) :=
  (rfl)

/-- Diagonal entries of `permVolterraSkew` vanish. -/
@[simp, grind =]
theorem permVolterraSkew_self {E : Type*} (P : HereditaryMatrix E) (σ : Equiv.Perm E) (j : E) :
    P.permVolterraSkew σ j j = 0 := by
  classical
  simp [permVolterraSkew]

/-- Off-diagonal entries of `permVolterraSkew` equal `2 * P.coeff i j (σ.symm j) - 1`. -/
@[simp, grind =]
theorem permVolterraSkew_of_ne {E : Type*} (P : HereditaryMatrix E) (σ : Equiv.Perm E)
    {j i : E} (hij : i ≠ j) :
    P.permVolterraSkew σ j i = 2 * P.coeff i j (σ.symm j) - 1 := by
  classical
  simp [permVolterraSkew, hij]

/-- For the identity permutation `Equiv.refl E`, `permVolterraSkew` coincides with
`volterraSkew`. -/
@[simp]
theorem permVolterraSkew_refl {E : Type*} (P : HereditaryMatrix E) (k i : E) :
    P.permVolterraSkew (Equiv.refl E) k i = P.volterraSkew k i :=
  (rfl)

/-- For a `σ`-Volterra DQSO, every diagonal pair `(σ k, σ k)` concentrates mass `1` at `k`. -/
theorem IsPermVolterraFor.coeff_diag_eq_one {E : Type*} {P : HereditaryMatrix E}
    {σ : Equiv.Perm E} (hP : P.IsPermVolterraFor σ) (k : E) :
    P.coeff (σ k) (σ k) k = 1 := by
  have hsum := P.tsum_eq_one (σ k) (σ k)
  rw [tsum_eq_single k] at hsum
  · exact hsum
  · intro l hlk
    exact hP (σ k) (σ k) l (fun h ↦ hlk (σ.injective h)) (fun h ↦ hlk (σ.injective h))

/-- For a `σ`-Volterra DQSO, `P.coeff i i k = 0` whenever `σ k ≠ i`. -/
theorem IsPermVolterraFor.coeff_diag_eq_zero_of_ne {E : Type*} {P : HereditaryMatrix E}
    {σ : Equiv.Perm E} (hP : P.IsPermVolterraFor σ) {i k : E} (h : σ k ≠ i) :
    P.coeff i i k = 0 :=
  hP i i k h h

/-- A `σ`-Volterra DQSO maps each standard basis vector `e_i` to `e_{σ.symm i}`. -/
theorem IsPermVolterraFor.eval_lpStdBasis {E : Type*} {P : HereditaryMatrix E}
    {σ : Equiv.Perm E} (hP : P.IsPermVolterraFor σ) (i : E) :
    P.eval (lpStdBasis E i) = lpStdBasis E (σ.symm i) := by
  ext k
  rw [P.eval_lpStdBasis_apply]
  by_cases h : k = σ.symm i
  · subst h
    rw [lpStdBasis_apply_self]
    simpa only [Equiv.apply_symm_apply] using hP.coeff_diag_eq_one (σ.symm i)
  · rw [lpStdBasis_apply_of_ne h]
    exact hP.coeff_diag_eq_zero_of_ne fun hσ ↦ h (σ.eq_symm_apply.mpr hσ)

/-- A Volterra DQSO fixes every standard basis vector `e_i`. -/
theorem IsVolterra.eval_lpStdBasis {E : Type*} {P : HereditaryMatrix E} (hP : P.IsVolterra)
    (i : E) : P.eval (lpStdBasis E i) = lpStdBasis E i :=
  IsPermVolterraFor.eval_lpStdBasis (σ := Equiv.refl E) hP i

private lemma IsPermVolterraFor.coeff_pair_add {E : Type*} {P : HereditaryMatrix E}
    {σ : Equiv.Perm E} (hP : P.IsPermVolterraFor σ) {i j : E} (hij : i ≠ j) :
    P.coeff i j (σ.symm i) + P.coeff i j (σ.symm j) = 1 := by
  classical
  have hne : σ.symm i ≠ σ.symm j := fun h ↦ hij (σ.symm.injective h)
  have hsum := P.tsum_eq_one i j
  rw [tsum_eq_sum (s := {σ.symm i, σ.symm j})] at hsum
  · simpa [Finset.sum_pair hne] using hsum
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact hP i j k (fun h ↦ hk.1 (σ.symm_apply_eq.mpr h.symm).symm)
      (fun h ↦ hk.2 (σ.symm_apply_eq.mpr h.symm).symm)

/-- The canonical matrix `permVolterraSkew` of a `σ`-Volterra DQSO is skew-symmetric. -/
theorem IsPermVolterraFor.permVolterraSkew_swap {E : Type*} {P : HereditaryMatrix E}
    {σ : Equiv.Perm E} (hP : P.IsPermVolterraFor σ) (j i : E) :
    P.permVolterraSkew σ j i = - P.permVolterraSkew σ i j := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [permVolterraSkew_of_ne P σ hij, permVolterraSkew_of_ne P σ (Ne.symm hij), P.symm j i]
    linarith [hP.coeff_pair_add hij]

/-- Every entry of `permVolterraSkew` lies in `[-1, 1]`. -/
theorem abs_permVolterraSkew_le_one {E : Type*} (P : HereditaryMatrix E)
    (σ : Equiv.Perm E) (j i : E) :
    |P.permVolterraSkew σ j i| ≤ 1 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [permVolterraSkew_of_ne P σ hij, abs_le]
    constructor <;> linarith [P.nonneg i j (σ.symm j), P.coeff_le_one i j (σ.symm j)]

/-- Every entry of `volterraSkew` lies in `[-1, 1]`. -/
theorem abs_volterraSkew_le_one {E : Type*} (P : HereditaryMatrix E) (k i : E) :
    |P.volterraSkew k i| ≤ 1 :=
  P.abs_permVolterraSkew_le_one (Equiv.refl E) k i

/-- Lotka--Volterra skew-symmetric formula for a `σ`-Volterra DQSO on `lpSimplex E`. -/
theorem IsPermVolterraFor.eval_eq_skew {E : Type*} {P : HereditaryMatrix E}
    {σ : Equiv.Perm E} (hP : P.IsPermVolterraFor σ) {x : lp (fun _ : E ↦ ℝ) 1}
    (hx : x ∈ lpSimplex E) (k : E) :
    P.eval x k = x (σ k) * (1 + ∑' i : E, P.permVolterraSkew σ (σ k) i * x i) := by
  classical
  let j : E := σ k
  have hdiag : P.coeff j j k = 1 := hP.coeff_diag_eq_one k
  have hsum_ax : Summable (fun i : E ↦ P.permVolterraSkew σ j i * x i) :=
    ((summable_abs_lp_one x).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun i ↦ by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg (x i)) (P.abs_permVolterraSkew_le_one σ j i)).of_abs
  have hsum_row : Summable (fun i : E ↦ if i = j then 0 else P.coeff i j k * x i * x j) := by
    refine (((summable_abs_lp_one x).mul_right |x j|).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      fun i ↦ ?_).of_abs
    split_ifs
    · rw [abs_zero]; exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
    · rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg (P.nonneg i j k)]
      exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (P.coeff_le_one i j k)
  let c : ℝ := x j * x j + ∑' l : E, if l = j then 0 else P.coeff j l k * x j * x l
  have hrow_eval : ∀ i : E,
      (∑' l : E, P.coeff i l k * x i * x l) =
        if i = j then c else P.coeff i j k * x i * x j := fun i ↦ by
    split_ifs with hij
    · subst hij
      simpa [c, hdiag] using (P.summable_inner x k j).tsum_eq_add_tsum_ite j
    · rw [tsum_eq_single j]
      intro l hlj; rw [hP i l k (Ne.symm hij) (Ne.symm hlj), zero_mul, zero_mul]
  have houter : Summable (fun i : E ↦ if i = j then c else P.coeff i j k * x i * x j) := by
    have hfun : (fun i : E ↦ if i = j then c else P.coeff i j k * x i * x j) =
        (fun i : E ↦ if i = j then c else 0) +
          (fun i : E ↦ if i = j then 0 else P.coeff i j k * x i * x j) := by
      ext i; simp only [Pi.add_apply]; split_ifs <;> ring
    rw [hfun]
    exact (summable_of_ne_finset_zero (s := {j}) fun i hi ↦ by simp_all).add hsum_row
  have hsplit : P.eval x k =
      x j * x j + 2 * ∑' i : E, if i = j then 0 else P.coeff i j k * x i * x j := by
    rw [P.eval_apply, tsum_congr hrow_eval, houter.tsum_eq_add_tsum_ite j]
    simp only [↓reduceIte, c]
    have htail :
        (∑' i : E, if i = j then 0 else if i = j then c else P.coeff i j k * x i * x j) =
        ∑' i : E, if i = j then 0 else P.coeff i j k * x i * x j :=
      tsum_congr fun i ↦ by split_ifs <;> rfl
    have hsym :
        (∑' l : E, if l = j then 0 else P.coeff j l k * x j * x l) =
        ∑' i : E, if i = j then 0 else P.coeff i j k * x i * x j :=
      tsum_congr fun i ↦ by
        split_ifs
        · rfl
        · rw [P.symm j i k]; ring
    rw [htail, hsym]; ring
  rw [hsplit]
  have hsum_x_ne : Summable (fun i : E ↦ if i = j then 0 else x i) :=
    ((summable_abs_lp_one x).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      fun i ↦ by split_ifs <;> simp).of_abs
  have h2sum :
      2 * (∑' i : E, if i = j then 0 else P.coeff i j k * x i * x j) =
        x j * (∑' i : E, if i = j then 0 else x i) +
          x j * (∑' i : E, P.permVolterraSkew σ j i * x i) := by
    rw [← tsum_mul_left]
    have hcongr2 : (∑' i : E, 2 * if i = j then 0 else P.coeff i j k * x i * x j) =
        ∑' i : E, (x j * (if i = j then 0 else x i) + x j * (P.permVolterraSkew σ j i * x i)) :=
      tsum_congr fun i ↦ by
        split_ifs with hij
        · subst hij; simp
        · have hk_eq : k = σ.symm j := (Equiv.symm_apply_apply σ k).symm
          rw [permVolterraSkew_of_ne P σ hij, ← hk_eq]; ring
    rw [hcongr2, (hsum_x_ne.mul_left (x j)).tsum_add (hsum_ax.mul_left (x j)),
      tsum_mul_left, tsum_mul_left]
  rw [h2sum]
  have h1 : x j + ∑' i : E, (if i = j then (0 : ℝ) else x i) = 1 :=
    ((summable_lp_one x).tsum_eq_add_tsum_ite j).symm.trans (mem_lpSimplex_iff.mp hx).2
  linear_combination x j * h1

private lemma midpoint_mem_lpSimplex {E : Type*} (i j : E) :
    (1 / 2 : ℝ) • lpStdBasis E i + (1 / 2 : ℝ) • lpStdBasis E j ∈ lpSimplex E :=
  convex_lpSimplex E (lpStdBasis_mem_lpSimplex i) (lpStdBasis_mem_lpSimplex j)
    (by norm_num) (by norm_num) (by norm_num)

private lemma coeff_le_four_mul_eval_midpoint {E : Type*} (P : HereditaryMatrix E) (i j k : E) :
    P.coeff i j k ≤
      4 * P.eval ((1 / 2 : ℝ) • lpStdBasis E i + (1 / 2 : ℝ) • lpStdBasis E j) k := by
  let x : lp (fun _ : E ↦ ℝ) 1 := (1 / 2 : ℝ) • lpStdBasis E i + (1 / 2 : ℝ) • lpStdBasis E j
  have hx_nn := (mem_lpSimplex_iff.mp (midpoint_mem_lpSimplex i j)).1
  have hxi : (1 / 2 : ℝ) ≤ x i := by
    simp only [x, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lpStdBasis_apply_self, mul_one]
    linarith [lpStdBasis_nonneg j i]
  have hxj : (1 / 2 : ℝ) ≤ x j := by
    simp only [x, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lpStdBasis_apply_self, mul_one]
    linarith [lpStdBasis_nonneg i j]
  have hle_eval : P.coeff i j k * x i * x j ≤ P.eval x k := by
    rw [P.eval_eq_tsum_prod x k]
    exact (P.summable_prod x k).le_tsum (i, j) fun p _ ↦
      mul_nonneg (mul_nonneg (P.nonneg p.1 p.2 k) (hx_nn p.1)) (hx_nn p.2)
  have hmul_le : P.coeff i j k * (1 / 4 : ℝ) ≤ P.coeff i j k * x i * x j := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (P.nonneg i j k)
  linarith

/-- A DQSO `P` is `σ`-Volterra if and only if it admits a skew-symmetric Lotka--Volterra
representation `P.eval x k = x (σ k) * (1 + ∑' i, a (σ k) i * x i)` on `lpSimplex E`. -/
theorem isPermVolterraFor_iff_exists_skew {E : Type*} (P : HereditaryMatrix E)
    (σ : Equiv.Perm E) :
    P.IsPermVolterraFor σ ↔
      ∃ a : E → E → ℝ, (∀ j i, a j i = - a i j) ∧
        ∀ x ∈ lpSimplex E, ∀ k : E, P.eval x k = x (σ k) * (1 + ∑' i : E, a (σ k) i * x i) := by
  constructor
  · intro hP
    exact ⟨P.permVolterraSkew σ, hP.permVolterraSkew_swap, fun _ hx k ↦ hP.eval_eq_skew hx k⟩
  · rintro ⟨a, _, hrepr⟩ i j k hki hkj
    let x : lp (fun _ : E ↦ ℝ) 1 := (1 / 2 : ℝ) • lpStdBasis E i + (1 / 2 : ℝ) • lpStdBasis E j
    have hx_zero : x (σ k) = 0 := by
      simp only [x, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lpStdBasis_apply_of_ne hki, lpStdBasis_apply_of_ne hkj, mul_zero, add_zero]
    have hPx_zero : P.eval x k = 0 := by
      rw [hrepr x (midpoint_mem_lpSimplex i j) k, hx_zero, zero_mul]
    linarith [P.coeff_le_four_mul_eval_midpoint i j k, P.nonneg i j k]

/-- A DQSO `P` is Volterra if and only if it admits a skew-symmetric Lotka--Volterra
representation `P.eval x k = x k * (1 + ∑' i, a k i * x i)` on `lpSimplex E`. -/
theorem isVolterra_iff_exists_skew {E : Type*} (P : HereditaryMatrix E) :
    P.IsVolterra ↔
      ∃ a : E → E → ℝ, (∀ j i, a j i = - a i j) ∧
        ∀ x ∈ lpSimplex E, ∀ k : E, P.eval x k = x k * (1 + ∑' i : E, a k i * x i) :=
  P.isPermVolterraFor_iff_exists_skew (Equiv.refl E)

/-- Uniqueness of the skew-symmetric matrix in a `σ`-Volterra Lotka--Volterra representation on
`lpSimplex E` (`a j j = 0` and `a (σ k) i = 2 * P.coeff i (σ k) k - 1` for `i ≠ σ k`). -/
theorem eq_permVolterraSkew_of_eval_eq_skew {E : Type*} (P : HereditaryMatrix E)
    (σ : Equiv.Perm E) {a : E → E → ℝ} (hskew : ∀ j i, a j i = -a i j)
    (heval : ∀ x ∈ lpSimplex E, ∀ k : E, P.eval x k = x (σ k) * (1 + ∑' i : E, a (σ k) i * x i)) :
    a = P.permVolterraSkew σ := by
  classical
  have hP : P.IsPermVolterraFor σ := (P.isPermVolterraFor_iff_exists_skew σ).mpr ⟨a, hskew, heval⟩
  have hdiag : ∀ j : E, a j j = 0 := fun j ↦ by linarith [hskew j j]
  ext j i
  by_cases hij : i = j
  · subst hij; simp [hdiag]
  · let x : lp (fun _ : E ↦ ℝ) 1 := (1 / 2 : ℝ) • lpStdBasis E j + (1 / 2 : ℝ) • lpStdBasis E i
    have hx : x ∈ lpSimplex E := midpoint_mem_lpSimplex j i
    have hxj : x j = 1 / 2 := by
      simp only [x, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lpStdBasis_apply_self, lpStdBasis_apply_of_ne (Ne.symm hij), mul_one, mul_zero, add_zero]
    have hxi : x i = 1 / 2 := by
      simp only [x, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lpStdBasis_apply_self, lpStdBasis_apply_of_ne hij, mul_one, mul_zero, zero_add]
    have hx_out : ∀ l : E, l ∉ ({j, i} : Finset E) → x l = 0 := fun l hl ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp only [x, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lpStdBasis_apply_of_ne hl.1, lpStdBasis_apply_of_ne hl.2, mul_zero, add_zero]
    have htsum : ∀ f : E → ℝ, (∑' l : E, f l * x l) = (f j + f i) / 2 := fun f ↦ by
      rw [tsum_eq_sum (s := {j, i}) fun l hl ↦ by rw [hx_out l hl, mul_zero],
        Finset.sum_pair (Ne.symm hij), hxj, hxi]; ring
    have h1 := heval x hx (σ.symm j)
    have h2 := hP.eval_eq_skew hx (σ.symm j)
    rw [Equiv.apply_symm_apply, hxj, htsum (a j), hdiag j, zero_add] at h1
    rw [Equiv.apply_symm_apply, hxj, htsum (P.permVolterraSkew σ j), permVolterraSkew_self] at h2
    linarith

/-- Uniqueness of the skew-symmetric matrix in a Volterra Lotka--Volterra representation on
`lpSimplex E`. -/
theorem eq_volterraSkew_of_eval_eq_skew {E : Type*} (P : HereditaryMatrix E) {a : E → E → ℝ}
    (hskew : ∀ j i, a j i = -a i j)
    (heval : ∀ x ∈ lpSimplex E, ∀ k : E, P.eval x k = x k * (1 + ∑' i : E, a k i * x i)) :
    a = P.volterraSkew :=
  P.eq_permVolterraSkew_of_eval_eq_skew (Equiv.refl E) hskew heval

/-- Construct the `σ`-Volterra symmetric hereditary cubic stochastic matrix associated to a
bounded skew-symmetric matrix `a : E → E → ℝ` (`a j i = -a i j`, `|a j i| ≤ 1`). -/
noncomputable def ofPermVolterraSkew {E : Type*} (σ : Equiv.Perm E) {a : E → E → ℝ}
    (hskew : ∀ j i, a j i = -a i j) (hbdd : ∀ j i, |a j i| ≤ 1) : HereditaryMatrix E where
  coeff i j k :=
    @ite ℝ (i = j) (Classical.propDecidable (i = j))
      (@ite ℝ (σ k = i) (Classical.propDecidable (σ k = i)) 1 0)
      (@ite ℝ (σ k = j) (Classical.propDecidable (σ k = j)) ((1 + a j i) / 2)
        (@ite ℝ (σ k = i) (Classical.propDecidable (σ k = i)) ((1 + a i j) / 2) 0))
  nonneg i j k := by
    classical
    split_ifs <;> linarith [(abs_le.mp (hbdd j i)).1, (abs_le.mp (hbdd i j)).1]
  symm i j k := by
    classical
    by_cases hij : i = j
    · subst hij; rfl
    · simp only [hij, Ne.symm hij, ↓reduceIte]
      split_ifs with hkj hki <;> first | exact absurd (hkj.symm.trans hki) (Ne.symm hij) | rfl
  summable i j := by
    classical
    refine summable_of_ne_finset_zero (s := {σ.symm i, σ.symm j}) fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp only [show σ k ≠ i from fun h ↦ hk.1 (σ.eq_symm_apply.mpr h),
      show σ k ≠ j from fun h ↦ hk.2 (σ.eq_symm_apply.mpr h), ↓reduceIte, ite_self]
  tsum_eq_one i j := by
    classical
    by_cases hij : i = j
    · subst hij
      rw [tsum_eq_single (σ.symm i)]
      · simp
      · intro k hk; simp [show σ k ≠ i from fun h ↦ hk (σ.eq_symm_apply.mpr h)]
    · rw [tsum_eq_sum (s := {σ.symm j, σ.symm i}),
        Finset.sum_pair (fun h ↦ hij (σ.symm.injective h.symm))]
      · simp only [hij, ↓reduceIte, Equiv.apply_symm_apply]
        linarith [hskew j i]
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hij, show σ k ≠ j from fun h ↦ hk.1 (σ.eq_symm_apply.mpr h),
          show σ k ≠ i from fun h ↦ hk.2 (σ.eq_symm_apply.mpr h)]

/-- Coefficient formula for `Dynamics.HereditaryMatrix.ofPermVolterraSkew`. -/
theorem ofPermVolterraSkew_def {E : Type*} (σ : Equiv.Perm E) {a : E → E → ℝ}
    (hskew : ∀ j i, a j i = -a i j) (hbdd : ∀ j i, |a j i| ≤ 1) (i j k : E) :
    (ofPermVolterraSkew σ hskew hbdd).coeff i j k =
      @ite ℝ (i = j) (Classical.propDecidable (i = j))
        (@ite ℝ (σ k = i) (Classical.propDecidable (σ k = i)) 1 0)
        (@ite ℝ (σ k = j) (Classical.propDecidable (σ k = j)) ((1 + a j i) / 2)
          (@ite ℝ (σ k = i) (Classical.propDecidable (σ k = i)) ((1 + a i j) / 2) 0)) :=
  (rfl)

/-- `ofPermVolterraSkew σ hskew hbdd` is `σ`-Volterra. -/
theorem isPermVolterraFor_ofPermVolterraSkew {E : Type*} (σ : Equiv.Perm E) {a : E → E → ℝ}
    (hskew : ∀ j i, a j i = -a i j) (hbdd : ∀ j i, |a j i| ≤ 1) :
    (ofPermVolterraSkew σ hskew hbdd).IsPermVolterraFor σ := by
  classical
  intro i j k hki hkj
  simp [ofPermVolterraSkew_def, hki, hkj]

/-- The canonical skew-symmetric matrix of `ofPermVolterraSkew σ hskew hbdd` equals `a`. -/
@[simp, grind =]
theorem permVolterraSkew_ofPermVolterraSkew {E : Type*} (σ : Equiv.Perm E) {a : E → E → ℝ}
    (hskew : ∀ j i, a j i = -a i j) (hbdd : ∀ j i, |a j i| ≤ 1) :
    (ofPermVolterraSkew σ hskew hbdd).permVolterraSkew σ = a := by
  classical
  ext j i
  by_cases hij : i = j
  · subst hij; simp [show a i i = 0 by linarith [hskew i i]]
  · rw [permVolterraSkew_of_ne _ σ hij]
    simp only [ofPermVolterraSkew_def, hij, ↓reduceIte, Equiv.apply_symm_apply]
    ring

/-- Every bounded skew-symmetric family `a : E → E → ℝ` (`a j i = -a i j`, `|a j i| ≤ 1`) arises as
`P.permVolterraSkew σ` for a unique `σ`-Volterra hereditary matrix `P` on `E`. -/
theorem existsUnique_isPermVolterraFor_permVolterraSkew_eq {E : Type*} (σ : Equiv.Perm E)
    {a : E → E → ℝ} (hskew : ∀ j i, a j i = -a i j) (hbdd : ∀ j i, |a j i| ≤ 1) :
    ∃! P : HereditaryMatrix E, P.IsPermVolterraFor σ ∧ P.permVolterraSkew σ = a := by
  refine ⟨ofPermVolterraSkew σ hskew hbdd,
    ⟨isPermVolterraFor_ofPermVolterraSkew σ hskew hbdd,
      permVolterraSkew_ofPermVolterraSkew σ hskew hbdd⟩, ?_⟩
  rintro P ⟨hP, ha⟩
  classical
  ext i j k
  rw [ofPermVolterraSkew_def]
  by_cases hij : i = j
  · subst hij
    by_cases hki : σ k = i
    · rw [← hki, hP.coeff_diag_eq_one k]; simp
    · simp [hki, hP.coeff_diag_eq_zero_of_ne hki]
  · simp only [hij, ↓reduceIte]
    split_ifs with hkj hki
    · have : a j i = 2 * P.coeff i j k - 1 := by
        rw [← ha, permVolterraSkew_of_ne P σ hij, ← σ.eq_symm_apply.mpr hkj]
      linarith
    · have : a i j = 2 * P.coeff j i k - 1 := by
        rw [← ha, permVolterraSkew_of_ne P σ (Ne.symm hij), ← σ.eq_symm_apply.mpr hki]
      linarith [P.symm i j k]
    · exact hP i j k hki hkj

/-- Construct the Volterra symmetric hereditary cubic stochastic matrix associated to a bounded
skew-symmetric matrix `a : E → E → ℝ` (`a j i = -a i j`, `|a j i| ≤ 1`). -/
noncomputable def ofVolterraSkew {E : Type*} {a : E → E → ℝ}
    (hskew : ∀ j i, a j i = -a i j) (hbdd : ∀ j i, |a j i| ≤ 1) : HereditaryMatrix E :=
  ofPermVolterraSkew (Equiv.refl E) hskew hbdd

/-- Definitional unfolding of `Dynamics.HereditaryMatrix.ofVolterraSkew`. -/
theorem ofVolterraSkew_def {E : Type*} {a : E → E → ℝ}
    (hskew : ∀ j i, a j i = -a i j) (hbdd : ∀ j i, |a j i| ≤ 1) :
    ofVolterraSkew hskew hbdd = ofPermVolterraSkew (Equiv.refl E) hskew hbdd :=
  (rfl)

/-- `ofVolterraSkew hskew hbdd` is Volterra. -/
theorem isVolterra_ofVolterraSkew {E : Type*} {a : E → E → ℝ}
    (hskew : ∀ j i, a j i = -a i j) (hbdd : ∀ j i, |a j i| ≤ 1) :
    (ofVolterraSkew hskew hbdd).IsVolterra :=
  isPermVolterraFor_ofPermVolterraSkew (Equiv.refl E) hskew hbdd

/-- The canonical skew-symmetric matrix of `ofVolterraSkew hskew hbdd` equals `a`. -/
@[simp, grind =]
theorem volterraSkew_ofVolterraSkew {E : Type*} {a : E → E → ℝ}
    (hskew : ∀ j i, a j i = -a i j) (hbdd : ∀ j i, |a j i| ≤ 1) :
    (ofVolterraSkew hskew hbdd).volterraSkew = a :=
  permVolterraSkew_ofPermVolterraSkew (Equiv.refl E) hskew hbdd

/-- Every bounded skew-symmetric family `a : E → E → ℝ` (`a j i = -a i j`, `|a j i| ≤ 1`) arises as
`P.volterraSkew` for a unique Volterra symmetric hereditary cubic stochastic matrix `P` on `E`. -/
theorem existsUnique_isVolterra_volterraSkew_eq {E : Type*} {a : E → E → ℝ}
    (hskew : ∀ j i, a j i = -a i j) (hbdd : ∀ j i, |a j i| ≤ 1) :
    ∃! P : HereditaryMatrix E, P.IsVolterra ∧ P.volterraSkew = a :=
  existsUnique_isPermVolterraFor_permVolterraSkew_eq (Equiv.refl E) hskew hbdd

/-- A DQSO `P` is Volterra if and only if it shrinks supports on `lpSimplex E`:
`Function.support (P.eval x) ⊆ Function.support x` for all `x ∈ lpSimplex E`. -/
theorem isVolterra_iff_support_subset {E : Type*} (P : HereditaryMatrix E) :
    P.IsVolterra ↔
      ∀ x ∈ lpSimplex E, Function.support (P.eval x : E → ℝ) ⊆ Function.support (x : E → ℝ) := by
  constructor
  · intro hP x hx k hk
    simp only [Function.mem_support, ne_eq] at hk ⊢
    intro hxk
    have hval := IsPermVolterraFor.eval_eq_skew (σ := Equiv.refl E) hP hx k
    simp only [Equiv.refl_apply, hxk, zero_mul] at hval
    exact hk hval
  · intro hsupp i j k hki hkj
    let x : lp (fun _ : E ↦ ℝ) 1 := (1 / 2 : ℝ) • lpStdBasis E i + (1 / 2 : ℝ) • lpStdBasis E j
    have hxk : x k = 0 := by
      simp only [x, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lpStdBasis_apply_of_ne hki, lpStdBasis_apply_of_ne hkj, mul_zero, add_zero]
    have hPxk : P.eval x k = 0 := by_contra fun hne ↦ hsupp x (midpoint_mem_lpSimplex i j) hne hxk
    linarith [P.coeff_le_four_mul_eval_midpoint i j k, P.nonneg i j k]

/-- Every `σ`-Volterra DQSO preserves support orthogonality on `lpSimplex E`. -/
theorem IsPermVolterraFor.isOrthogonalityPreserving {E : Type*} {P : HereditaryMatrix E}
    {σ : Equiv.Perm E} (hP : P.IsPermVolterraFor σ) : P.IsOrthogonalityPreserving := by
  intro x y hx hy horth
  rw [areSupportOrthogonal_def, Set.disjoint_left] at horth ⊢
  intro k hkx hky
  simp only [Function.mem_support, ne_eq] at hkx hky
  exact horth (fun h0 ↦ hkx (by rw [hP.eval_eq_skew hx k, h0, zero_mul]))
    (fun h0 ↦ hky (by rw [hP.eval_eq_skew hy k, h0, zero_mul]))

/-- Every permuted-Volterra DQSO preserves support orthogonality on `lpSimplex E`. -/
theorem IsPermVolterra.isOrthogonalityPreserving {E : Type*} {P : HereditaryMatrix E}
    (hP : P.IsPermVolterra) : P.IsOrthogonalityPreserving :=
  let ⟨_, hσ⟩ := hP
  hσ.isOrthogonalityPreserving

end HereditaryMatrix

/-- Sharpness witness for diagonal vanishing in the Volterra skew-symmetric representation:
there exists a Volterra hereditary matrix `P` on `Fin 2` for which the unguarded diagonal formula
`2 * P.coeff 0 0 0 - 1` equals `1 ≠ 0` and produces `2 ≠ P.eval (lpStdBasis (Fin 2) 0) 0`. -/
theorem exists_volterra_fin_two_unguarded_diag_ne :
    ∃ P : HereditaryMatrix (Fin 2),
      P.IsVolterra ∧
      2 * P.coeff 0 0 0 - 1 = 1 ∧
      lpStdBasis (Fin 2) 0 0 *
        (1 + ∑ i : Fin 2, (2 * P.coeff i 0 0 - 1) * lpStdBasis (Fin 2) 0 i) = 2 ∧
      P.eval (lpStdBasis (Fin 2) 0) 0 = 1 := by
  let P : HereditaryMatrix (Fin 2) :=
    { coeff := fun i j k ↦ ((if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)) / 2
      nonneg := fun i j k ↦ by split_ifs <;> norm_num
      symm := fun i j k ↦ by ring
      summable := fun i j ↦ hasSum_fintype _ |>.summable
      tsum_eq_one := fun i j ↦ by
        rw [tsum_fintype, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> norm_num }
  refine ⟨P, fun i j k hki hkj ↦ by simp [P, hki, hkj], by simp [P]; norm_num, ?_, ?_⟩
  · rw [Fin.sum_univ_two]; simp [P]
  · rw [P.eval_lpStdBasis_apply]; simp [P]

end HereditaryOperators

end Dynamics

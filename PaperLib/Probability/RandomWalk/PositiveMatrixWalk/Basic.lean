module

public import PaperLib.Probability.RandomWalk.PositiveMatrixWalk.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Survival Positivity, Balanced Walk Benchmark, and Hypothesis Sharpness

Foundational survival positivity, left-right transpose duality, benchmark verification, and
hypothesis-sharpness counterexamples for semi-Markovian random walks of positive matrices,
formalized under standard Lean axioms.

1. Left-right transpose duality
   (`PaperLib.ProbabilityTheory.posMatrixLeftWalk_eq_posMatrixWalk_transpose`,
   `PaperLib.ProbabilityTheory.posMatrixLeftDualSurvivalEvent_eq_transpose`,
   `PaperLib.ProbabilityTheory.posMatrixLeftDualSurvivalProb_eq_transpose`), strict positivity of
   finite-horizon survival probabilities under uniform expansion
   (`PaperLib.ProbabilityTheory.posMatrixSurvivalProb_pos_of_hasUniformPosMatrixExpansion`),
   and the empty-interval scale bound for $K \le 1$
   (`PaperLib.ProbabilityTheory.posMatrixWalk_antiConcentration_of_le_one`).
2. The balanced dyadic random walk benchmark $(\nu_{\mathrm{bal}}, M_{\mathrm{bal}})$ on `Bool` and
   `Fin 2`: verification under standard Lean axioms of hypotheses (H1)–(H5) at $\delta = 1/2$,
   closed-form walk steps, exact asymptotic variance
   $\sigma^2(\nu_{\mathrm{bal}}, M_{\mathrm{bal}}) = 1$ and standard deviation
   $\sigma(\nu_{\mathrm{bal}}, M_{\mathrm{bal}}) = 1$, and exact harmonic potential values
   $V_{\nu_{\mathrm{bal}}, M_{\mathrm{bal}}}(x, 0) = 1/2$ and
   $V_{\nu_{\mathrm{bal}}, M_{\mathrm{bal}}}(x, m) = m$ for integers $m \ge 1$.
3. Hypothesis-sharpness counterexamples refuting survival decay, variance positivity, harmonic
   potential positivity, and $O(n^{-1/2})$ scale anti-concentration when criticality (H4) or strong
   irreducibility and uniform expansion (H2)/(H5) are dropped.

## Main definitions

- `PaperLib.ProbabilityTheory.allOnesMat`, `PaperLib.ProbabilityTheory.rankOneHalfMat`,
  `PaperLib.ProbabilityTheory.balMeasure`, `PaperLib.ProbabilityTheory.balMatrix`.
- `PaperLib.ProbabilityTheory.constAllOnesMatrix`, `PaperLib.ProbabilityTheory.constHalfMatrix`.

## Main results

- `PaperLib.ProbabilityTheory.posMatrixLeftWalk_eq_posMatrixWalk_transpose`,
  `PaperLib.ProbabilityTheory.posMatrixLeftDualSurvivalEvent_eq_transpose`,
  `PaperLib.ProbabilityTheory.posMatrixLeftDualSurvivalProb_eq_transpose`,
  `PaperLib.ProbabilityTheory.posMatrixSurvivalProb_pos_of_hasUniformPosMatrixExpansion`,
  `PaperLib.ProbabilityTheory.posMatrixWalk_antiConcentration_of_le_one`.
- `PaperLib.ProbabilityTheory.isCriticalStronglyIrreduciblePosMatrixWalk_bal`,
  `PaperLib.ProbabilityTheory.posMatrixWalk_balMatrix`,
  `PaperLib.ProbabilityTheory.posMatrixWalkVariance_bal_eq_one`,
  `PaperLib.ProbabilityTheory.posMatrixWalkStdDev_bal_eq_one`,
  `PaperLib.ProbabilityTheory.posMatrixHarmonicPotential_bal_zero_eq_half`,
  `PaperLib.ProbabilityTheory.posMatrixHarmonicPotential_bal_natCast`.
- `PaperLib.ProbabilityTheory.constAllOnesMatrix_apply`,
  `PaperLib.ProbabilityTheory.sharpness_supercritical_allOnes`,
  `PaperLib.ProbabilityTheory.constHalfMatrix_apply`,
  `PaperLib.ProbabilityTheory.sharpness_degenerate_rankOneHalf`.

## References

- H. Furstenberg and H. Kesten, *Products of random matrices*, Ann. Math. Statist. **31** (1960),
  457–469, `doi:10.1214/aoms/1177705909`.
- H. Kesten, *Random difference equations and renewal theory for products of random matrices*,
  Acta Math. **131** (1973), 207–248, `doi:10.1007/bf02392040`.
- Y. Guivarc'h and É. Le Page, *Spectral gap properties for linear random walks and Pareto's
  asymptotics for affine stochastic recursions*, Ann. Inst. Henri Poincaré Probab. Stat. **52**
  (2016), 503–574, `doi:10.1214/15-aihp668`.
- I. Grama, É. Le Page, and M. Peigné, *Conditioned limit theorems for products of random
  matrices*, Probab. Theory Relat. Fields **168** (2017), 601–639,
  `doi:10.1007/s00440-016-0719-z`.
- P. Bougerol and J. Lacroix, *Products of Random Matrices with Applications to Schrödinger
  Operators*, Progr. Probab. Statist. **8**, Birkhäuser, Boston (1985),
  `doi:10.1007/978-1-4684-9172-2`.
- E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, New York (1981),
  `doi:10.1007/0-387-32792-4`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge Univ. Press (2012),
  `doi:10.1017/cbo9781139020411`.

## Tags

positive matrices, random matrix products, survival probability, balanced random walk,
hypothesis sharpness
-/

public section

open Matrix Convexity MeasureTheory Filter Set
open scoped Topology ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### Left-Right Transpose Duality, Survival Positivity, and Scale Bounds -/

section GeneralProperties

variable {p : ℕ} {E : Type*}

/-- Left-action walk equals the right-action walk of the transposed matrix family. -/
theorem posMatrixLeftWalk_eq_posMatrixWalk_transpose (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (a : ℝ) (n : ℕ) (e : ℕ → E) :
    posMatrixLeftWalk mat x a n e = posMatrixWalk (fun y ↦ (mat y)ᵀ) x a n e := by
  rw [posMatrixLeftWalk_def, posMatrixWalk_def, matProdLeft_eq_transpose_matProdRange_transpose,
    Matrix.mulVec_transpose]

/-- Left dual survival event equals the right dual survival event of the transposed matrix family.
-/
theorem posMatrixLeftDualSurvivalEvent_eq_transpose (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (a : ℝ) (n : ℕ) :
    posMatrixLeftDualSurvivalEvent mat x a n =
      posMatrixDualSurvivalEvent (fun y ↦ (mat y)ᵀ) x a n := by
  ext e
  simp [mem_posMatrixLeftDualSurvivalEvent_iff, mem_posMatrixDualSurvivalEvent_iff,
    posMatrixLeftWalk_eq_posMatrixWalk_transpose]

/-- Left dual survival probability equals the right dual survival probability of the transposed
matrix family. -/
theorem posMatrixLeftDualSurvivalProb_eq_transpose [MeasurableSpace E] (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) (a : ℝ) (n : ℕ) :
    posMatrixLeftDualSurvivalProb ν mat x a n =
      posMatrixDualSurvivalProb ν (fun y ↦ (mat y)ᵀ) x a n := by
  rw [posMatrixLeftDualSurvivalProb_def, posMatrixDualSurvivalProb_def,
    posMatrixLeftDualSurvivalEvent_eq_transpose]

private theorem mem_posMatrixExpansionSet_iff_basis {δ : ℝ} (hδ : 0 < δ)
    {M : Matrix (Fin p) (Fin p) ℝ} :
    M ∈ posMatrixExpansionSet δ ↔
      IsNonnegMatrix M ∧ ∀ i : Fin p, Real.exp δ ≤ vecL1Norm (Pi.single i 1 ᵥ* M) := by
  rw [mem_posMatrixExpansionSet_iff]
  refine ⟨fun ⟨hnn, hall⟩ ↦ ⟨hnn, fun i ↦ ?_⟩, fun ⟨hnn, hbas⟩ ↦ ⟨hnn, fun x hx ↦ ?_⟩⟩
  · have hmem : (Pi.single i (1 : ℝ) : Fin p → ℝ) ∈
        Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)) :=
      ⟨StdSimplex.single i, by
        ext j
        rcases eq_or_ne j i with rfl | hne
        · simp
        · simp [hne]⟩
    have hle := hall _ hmem
    rw [posMatrixCocycle_def] at hle
    have hpos : 0 < vecL1Norm (Pi.single i 1 ᵥ* M) := by
      rcases (vecL1Norm_nonneg (Pi.single i 1 ᵥ* M)).eq_or_lt with h0 | hpos
      · exfalso; rw [← h0, Real.log_zero] at hle; linarith
      · exact hpos
    exact (Real.le_log_iff_exp_le hpos).1 hle
  · rcases hx with ⟨t, rfl⟩
    have hxnn : ∀ i, 0 ≤ (t.weights : Fin p → ℝ) i := t.weights_nonneg
    have hxsum : ∑ i : Fin p, (t.weights : Fin p → ℝ) i = 1 := t.total_of_fintype
    have hvnn : ∀ j, 0 ≤ ((t.weights : Fin p → ℝ) ᵥ* M) j := fun j ↦ by
      simp only [Matrix.vecMul, dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hxnn i) (isNonnegMatrix_iff.1 hnn i j)
    have hrow : ∀ i : Fin p, Real.exp δ ≤ ∑ j : Fin p, M i j := fun i ↦ by
      have hb := hbas i
      have hsingle : Pi.single i (1 : ℝ) ᵥ* M = fun j ↦ M i j := by
        ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
      rw [hsingle, vecL1Norm_of_nonneg (fun j ↦ isNonnegMatrix_iff.1 hnn i j)] at hb
      exact hb
    have hge : Real.exp δ ≤ vecL1Norm ((t.weights : Fin p → ℝ) ᵥ* M) := by
      rw [vecL1Norm_of_nonneg hvnn]
      calc Real.exp δ = (∑ i : Fin p, (t.weights : Fin p → ℝ) i) * Real.exp δ := by
            rw [hxsum, one_mul]
        _ = ∑ i : Fin p, (t.weights : Fin p → ℝ) i * Real.exp δ := Finset.sum_mul _ _ _
        _ ≤ ∑ i : Fin p, (t.weights : Fin p → ℝ) i * ∑ j : Fin p, M i j :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow i) (hxnn i)
        _ = ∑ j : Fin p, ((t.weights : Fin p → ℝ) ᵥ* M) j := by
            simp_rw [Finset.mul_sum, Matrix.vecMul, dotProduct]
            exact Finset.sum_comm
    rw [posMatrixCocycle_def, Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos δ) hge)]
    exact hge

private theorem measurableSet_preimage_posMatrixExpansionSet [MeasurableSpace E]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ} (hδ : 0 < δ) :
    MeasurableSet {y : E | mat y ∈ posMatrixExpansionSet δ} := by
  have hEq : {y : E | mat y ∈ posMatrixExpansionSet δ} =
      (⋂ i : Fin p, ⋂ j : Fin p, {y : E | 0 ≤ mat y i j}) ∩
        ⋂ i : Fin p, {y : E | Real.exp δ ≤ vecL1Norm (Pi.single i 1 ᵥ* mat y)} := by
    ext y
    simp [mem_posMatrixExpansionSet_iff_basis hδ, isNonnegMatrix_iff]
  rw [hEq]
  refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_).inter
    (MeasurableSet.iInter fun i ↦ ?_)
  · exact measurableSet_Ici.preimage (hmat.eval_matrix (i := i) (j := j))
  · have hvec : Measurable fun y : E ↦ Pi.single i (1 : ℝ) ᵥ* mat y :=
      measurable_pi_iff.2 fun j ↦ by
        simp only [Matrix.vecMul, dotProduct]
        exact Finset.measurable_sum _ fun k _ ↦
          measurable_const.mul (hmat.eval_matrix (i := k) (j := j))
    exact measurableSet_Ici.preimage (measurable_vecL1Norm.comp hvec)

/-- Strict positivity of finite-horizon survival probabilities $p_n(x, a) > 0$ under uniform
expansion (H5). -/
theorem posMatrixSurvivalProb_pos_of_hasUniformPosMatrixExpansion [MeasurableSpace E]
    {ν : Measure E} [IsProbabilityMeasure ν] {mat : E → Matrix (Fin p) (Fin p) ℝ}
    (hmat : Measurable mat) {δ : ℝ} (hH5 : HasUniformPosMatrixExpansion ν mat δ)
    {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 < posMatrixSurvivalProb ν mat x a n := by
  obtain ⟨hδ, hposG⟩ := hasUniformPosMatrixExpansion_iff.1 hH5
  let G : Set E := {y | mat y ∈ posMatrixExpansionSet δ}
  have hGm : MeasurableSet G := measurableSet_preimage_posMatrixExpansionSet hmat hδ
  let C : Set (ℕ → E) := (Finset.range n : Set ℕ).pi fun _ ↦ G
  have hsub : C ⊆ posMatrixSurvivalEvent mat x a n := by
    intro e he
    rw [mem_posMatrixSurvivalEvent_iff]
    have hexp : ∀ k ≤ n,
        (∀ j, 0 ≤ (x ᵥ* matProdRange (fun m ↦ mat (e m)) 0 k) j) ∧
          Real.exp ((k : ℝ) * δ) ≤ vecL1Norm (x ᵥ* matProdRange (fun m ↦ mat (e m)) 0 k) := by
      intro k hk
      induction k with
      | zero =>
        rcases hx with ⟨t, rfl⟩
        simp only [matProdRange_self, Matrix.vecMul_one, Nat.cast_zero, zero_mul, Real.exp_zero]
        refine ⟨t.weights_nonneg, ?_⟩
        rw [vecL1Norm_eq_one_of_mem_stdSimplex ⟨t, rfl⟩]
      | succ k ih =>
        obtain ⟨hvnn, hvge⟩ := ih (Nat.le_of_succ_le hk)
        have hek : mat (e k) ∈ posMatrixExpansionSet δ :=
          he k (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_of_succ_le hk)))
        obtain ⟨hnnM, hbas⟩ := (mem_posMatrixExpansionSet_iff_basis hδ).1 hek
        rw [matProdRange_succ_right _ (Nat.zero_le k), ← Matrix.vecMul_vecMul]
        set v := x ᵥ* matProdRange (fun m ↦ mat (e m)) 0 k
        have hvM_nn : ∀ j, 0 ≤ (v ᵥ* mat (e k)) j := fun j ↦ by
          simp only [Matrix.vecMul, dotProduct]
          exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hvnn i) (isNonnegMatrix_iff.1 hnnM i j)
        refine ⟨hvM_nn, ?_⟩
        have hrow : ∀ i : Fin p, Real.exp δ ≤ ∑ j : Fin p, mat (e k) i j := fun i ↦ by
          have hb := hbas i
          have hsingle : Pi.single i (1 : ℝ) ᵥ* mat (e k) = fun j ↦ mat (e k) i j := by
            ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
          rw [hsingle, vecL1Norm_of_nonneg (fun j ↦ isNonnegMatrix_iff.1 hnnM i j)] at hb
          exact hb
        rw [vecL1Norm_of_nonneg hvM_nn, Nat.cast_add_one, add_mul, one_mul, Real.exp_add]
        calc Real.exp ((k : ℝ) * δ) * Real.exp δ
            ≤ vecL1Norm v * Real.exp δ :=
              mul_le_mul_of_nonneg_right hvge (Real.exp_pos δ).le
          _ = ∑ i : Fin p, v i * Real.exp δ := by
              rw [vecL1Norm_of_nonneg hvnn, Finset.sum_mul]
          _ ≤ ∑ i : Fin p, v i * ∑ j : Fin p, mat (e k) i j :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hrow i) (hvnn i)
          _ = ∑ j : Fin p, (v ᵥ* mat (e k)) j := by
              simp_rw [Finset.mul_sum, Matrix.vecMul, dotProduct]
              exact Finset.sum_comm
    intro k hk1 hkn
    obtain ⟨_, hvge⟩ := hexp k hkn
    have hkδ : 0 < (k : ℝ) * δ := mul_pos (Nat.cast_pos.2 (by omega)) hδ
    have hvpos : 0 < vecL1Norm (x ᵥ* matProdRange (fun m ↦ mat (e m)) 0 k) :=
      lt_of_lt_of_le (Real.exp_pos _) hvge
    have hlog : (k : ℝ) * δ ≤ Real.log (vecL1Norm (x ᵥ* matProdRange (fun m ↦ mat (e m)) 0 k)) :=
      (Real.le_log_iff_exp_le hvpos).2 hvge
    rw [posMatrixWalk_def]
    linarith
  have hC_meas : (iidSeqMeasure ν).real C = (ν.real G) ^ n := by
    rw [Measure.real, iidSeqMeasure_def, Measure.infinitePi_pi _ (fun _ _ ↦ hGm)]
    simp [Measure.real, ENNReal.toReal_pow]
  rw [posMatrixSurvivalProb_def]
  exact lt_of_lt_of_le (by rw [hC_meas]; exact pow_pos hposG n) (measureReal_mono hsub)

/-- Empty-interval scale bound when $K \le 1$. -/
theorem posMatrixWalk_antiConcentration_of_le_one [MeasurableSpace E] (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) {K : ℝ} (hK : K ≤ 1) (x : Fin p → ℝ) (n : ℕ)
    {A : ℝ} (hA : 0 < A) :
    (iidSeqMeasure ν).real
        {e | A ≤ vecL1Norm (x ᵥ* matProdRange (fun k ↦ mat (e k)) 0 n) ∧
          vecL1Norm (x ᵥ* matProdRange (fun k ↦ mat (e k)) 0 n) < K * A} = 0 ∧
      (iidSeqMeasure ν).real
        {e | A ≤ vecL1Norm (x ᵥ* matProdRange (fun k ↦ mat (e k)) 0 n) ∧
          vecL1Norm (x ᵥ* matProdRange (fun k ↦ mat (e k)) 0 n) < K * A} ≤
        1 / Real.sqrt n := by
  have hempty : {e : ℕ → E | A ≤ vecL1Norm (x ᵥ* matProdRange (fun k ↦ mat (e k)) 0 n) ∧
      vecL1Norm (x ᵥ* matProdRange (fun k ↦ mat (e k)) 0 n) < K * A} = ∅ := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hle hlt
    nlinarith
  rw [hempty, measureReal_empty]
  exact ⟨rfl, by positivity⟩

end GeneralProperties

/-! ### Balanced Dyadic Random Walk Benchmark -/

section Benchmarks

/-- The $2 \times 2$ all-ones matrix $J_2 = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$. -/
def allOnesMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

theorem allOnesMat_def : allOnesMat = Matrix.of fun _ _ ↦ 1 := by rfl

/-- The $2 \times 2$ rank-one stochastic matrix $H_2 = \frac{1}{2} J_2$. -/
noncomputable def rankOneHalfMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (2⁻¹ : ℝ)

theorem rankOneHalfMat_def : rankOneHalfMat = Matrix.of fun _ _ ↦ (2⁻¹ : ℝ) := by rfl

/-- Fair Bernoulli probability measure
$\nu_{\mathrm{bal}} = \frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}}$ on
`Bool`. -/
noncomputable def balMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

theorem balMeasure_def :
    balMeasure = (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false := by rfl

/-- `balMeasure` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_balMeasure : IsProbabilityMeasure balMeasure := ⟨by
  simp only [balMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  exact ENNReal.inv_two_add_inv_two⟩

/-- Balanced dyadic positive-matrix map $M_{\mathrm{bal}}(b) = e^{\pm 1} H_2$ on `Bool`. -/
noncomputable def balMatrix : Bool → Matrix (Fin 2) (Fin 2) ℝ :=
  fun b ↦ Real.exp (if b then (1 : ℝ) else -1) • rankOneHalfMat

theorem balMatrix_def (b : Bool) :
    balMatrix b = Real.exp (if b then (1 : ℝ) else -1) • rankOneHalfMat := by rfl

theorem measurable_balMatrix : Measurable balMatrix := Measurable.of_discrete

@[simp] theorem rankOneHalfMat_mul_self : rankOneHalfMat * rankOneHalfMat = rankOneHalfMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rankOneHalfMat_def, Matrix.mul_apply]

@[simp] theorem allOnesMat_mul_self : allOnesMat * allOnesMat = (2 : ℝ) • allOnesMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [allOnesMat_def, Matrix.mul_apply]

private theorem matL1Norm_smul_of_nonneg {p : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (M : Matrix (Fin p) (Fin p) ℝ) : matL1Norm (c • M) = c * matL1Norm M := by
  simp only [matL1Norm_def, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
    ← Finset.mul_sum]

private theorem matL1Norm_rankOneHalfMat : matL1Norm rankOneHalfMat = 2 := by
  simp [matL1Norm_def, rankOneHalfMat_def]

private theorem matL1Norm_allOnesMat : matL1Norm allOnesMat = 4 := by
  simp [matL1Norm_def, allOnesMat_def]; norm_num

private theorem vecMul_rankOneHalfMat (x : Fin 2 → ℝ) :
    x ᵥ* rankOneHalfMat = fun _ ↦ (x 0 + x 1) / 2 := by
  ext j; fin_cases j <;>
    simp [rankOneHalfMat_def, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

private theorem vecMul_allOnesMat (x : Fin 2 → ℝ) :
    x ᵥ* allOnesMat = fun _ ↦ x 0 + x 1 := by
  ext j; fin_cases j <;>
    simp [allOnesMat_def, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem vecL1Norm_vecMul_rankOneHalfMat (x : Fin 2 → ℝ) :
    vecL1Norm (x ᵥ* rankOneHalfMat) = |x 0 + x 1| := by
  rw [vecMul_rankOneHalfMat, vecL1Norm_def, Fin.sum_univ_two]
  simp only [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; ring

private theorem vecL1Norm_vecMul_allOnesMat (x : Fin 2 → ℝ) :
    vecL1Norm (x ᵥ* allOnesMat) = 2 * |x 0 + x 1| := by
  rw [vecMul_allOnesMat, vecL1Norm_def, Fin.sum_univ_two]; ring

private theorem stdSimplex_fin2_sum {x : Fin 2 → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ))) :
    x 0 + x 1 = 1 := by
  rcases hx with ⟨t, rfl⟩
  simp

private theorem halfVec_mem_stdSimplex :
    (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)) ∈
      Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)) := by
  refine ⟨⟨Finsupp.equivFunOnFinite.symm (fun _ : Fin 2 ↦ (2⁻¹ : ℝ)), ?_, ?_⟩, ?_⟩
  · intro i; simp
  · simp [Finsupp.sum_fintype]
  · ext i; simp

private def balStep (b : Bool) : ℤ := if b then 1 else -1

private theorem matProdRange_balMatrix (e : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    matProdRange (fun k ↦ balMatrix (e k)) 0 n =
      Real.exp (∑ k ∈ Finset.range n, if e k then (1 : ℝ) else -1) • rankOneHalfMat := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero =>
    simp [matProdRange_succ_right _ (Nat.zero_le 0), balMatrix_def]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, matProdRange_succ_right _ (Nat.zero_le _),
      ih (Nat.succ_pos m), balMatrix_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, rankOneHalfMat_mul_self, ← Real.exp_add,
      ← Finset.sum_range_succ _ (m + 1)]

/-- Closed-form random walk identity
$S_n(x, a, \omega) = a + \sum_{k=0}^{n-1} \xi(\omega_k)$ for the balanced dyadic walk on
$\Delta_1$. -/
theorem posMatrixWalk_balMatrix {x : Fin 2 → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)))
    (a : ℝ) (n : ℕ) (e : ℕ → Bool) :
    posMatrixWalk balMatrix x a n e = a + ∑ k ∈ Finset.range n, if e k then (1 : ℝ) else -1 := by
  rw [posMatrixWalk_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [vecL1Norm_eq_one_of_mem_stdSimplex hx]
  · rw [matProdRange_balMatrix e hn, Matrix.vecMul_smul, vecL1Norm_smul,
      abs_of_pos (Real.exp_pos _), vecL1Norm_vecMul_rankOneHalfMat, stdSimplex_fin2_sum hx,
      abs_one, mul_one, Real.log_exp]

private theorem balMeasure_singleton (b : Bool) : balMeasure {b} = (2⁻¹ : ℝ≥0∞) := by
  cases b <;> simp [balMeasure_def, Measure.dirac_apply' _ (MeasurableSet.singleton _)]

private def seqPrefix {α : Type*} (n : ℕ) (e : ℕ → α) : Fin n → α := fun i ↦ e i

private theorem measurable_seqPrefix {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (seqPrefix n : (ℕ → α) → Fin n → α) :=
  measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i : ℕ)

private theorem iidSeqMeasure_map_prefix {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (n : ℕ) :
    (iidSeqMeasure ν).map (seqPrefix n) = Measure.pi (fun _ : Fin n ↦ ν) := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_seqPrefix n) (MeasurableSet.univ_pi hs)]
  have hpre : (seqPrefix n) ⁻¹' Set.univ.pi s =
      (Finset.range n : Set ℕ).pi (fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ) := by
    ext e
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, seqPrefix]
    exact ⟨fun h k hk ↦ by simp [hk, h ⟨k, hk⟩ (Set.mem_univ _)],
      fun h ⟨k, hk⟩ _ ↦ by simpa [hk] using h k hk⟩
  rw [hpre, iidSeqMeasure_def, Measure.infinitePi_pi]
  · rw [← Fin.prod_univ_eq_prod_range
      (fun k ↦ ν (if hk : k < n then s ⟨k, hk⟩ else Set.univ)) n]
    simp
  · intro k hk
    simp [Finset.mem_range.1 hk, hs]

private theorem integral_prefix_balMeasure (n : ℕ) (g : (Fin n → Bool) → ℝ) :
    ∫ e, g (seqPrefix n e) ∂(iidSeqMeasure balMeasure) =
      (2⁻¹ : ℝ) ^ n * ∑ w : Fin n → Bool, g w := by
  have hmap : ∫ e, g (seqPrefix n e) ∂(iidSeqMeasure balMeasure) =
      ∫ w, g w ∂(Measure.pi fun _ : Fin n ↦ balMeasure) := by
    rw [← iidSeqMeasure_map_prefix balMeasure n,
      integral_map (measurable_seqPrefix n).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
  rw [hmap, integral_fintype Integrable.of_finite]
  have hsing : ∀ w : Fin n → Bool,
      (Measure.pi fun _ : Fin n ↦ balMeasure).real {w} = (2⁻¹ : ℝ) ^ n := fun w ↦ by
    have hset : ({w} : Set (Fin n → Bool)) = Set.univ.pi fun i ↦ {w i} := by
      ext v; simp [funext_iff]
    rw [Measure.real, hset, Measure.pi_pi]
    simp [balMeasure_singleton, ENNReal.toReal_pow]
  simp_rw [hsing, smul_eq_mul, ← Finset.mul_sum]

private theorem sum_fin_balStep_zero_and_sq (n : ℕ) :
    (∑ w : Fin n → Bool, (∑ i : Fin n, if w i then (1 : ℝ) else -1)) = 0 ∧
      (∑ w : Fin n → Bool, (∑ i : Fin n, if w i then (1 : ℝ) else -1) ^ 2) =
        (n : ℝ) * (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h1 : (∑ w : Fin (n + 1) → Bool, (∑ i : Fin (n + 1), if w i then (1 : ℝ) else -1)) =
        ∑ p : Bool × (Fin n → Bool),
          ((if p.1 then (1 : ℝ) else -1) + ∑ i : Fin n, if p.2 i then (1 : ℝ) else -1) := by
      refine Fintype.sum_equiv (Fin.consEquiv fun _ ↦ Bool).symm _ _ fun w ↦ ?_
      rw [Fin.sum_univ_succ]; rfl
    have h2 : (∑ w : Fin (n + 1) → Bool, (∑ i : Fin (n + 1), if w i then (1 : ℝ) else -1) ^ 2) =
        ∑ p : Bool × (Fin n → Bool),
          ((if p.1 then (1 : ℝ) else -1) + ∑ i : Fin n, if p.2 i then (1 : ℝ) else -1) ^ 2 := by
      refine Fintype.sum_equiv (Fin.consEquiv fun _ ↦ Bool).symm _ _ fun w ↦ ?_
      rw [Fin.sum_univ_succ]; rfl
    refine ⟨?_, ?_⟩
    · rw [h1, Fintype.sum_prod_type, Fintype.sum_bool]
      dsimp only
      simp only [↓reduceIte, Bool.false_eq_true, ← Finset.sum_add_distrib]
      have hpair : ∀ u : Fin n → Bool,
          (1 + ∑ i : Fin n, if u i then (1 : ℝ) else -1) +
            (-1 + ∑ i : Fin n, if u i then (1 : ℝ) else -1) =
            2 * ∑ i : Fin n, if u i then (1 : ℝ) else -1 := fun _ ↦ by ring
      simp_rw [hpair, ← Finset.mul_sum, ih1, mul_zero]
    · rw [h2, Fintype.sum_prod_type, Fintype.sum_bool]
      dsimp only
      simp only [↓reduceIte, Bool.false_eq_true, ← Finset.sum_add_distrib]
      have hpair : ∀ u : Fin n → Bool,
          (1 + ∑ i : Fin n, if u i then (1 : ℝ) else -1) ^ 2 +
            (-1 + ∑ i : Fin n, if u i then (1 : ℝ) else -1) ^ 2 =
            2 + 2 * (∑ i : Fin n, if u i then (1 : ℝ) else -1) ^ 2 := fun _ ↦ by ring
      simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, ← Finset.mul_sum, ih2]
      push_cast; ring

/-- Verification under standard Lean axioms that the balanced dyadic walk
$(\nu_{\mathrm{bal}}, M_{\mathrm{bal}})$ satisfies all five hypotheses (H1)–(H5) with
parameter $\delta = 1/2$. -/
theorem isCriticalStronglyIrreduciblePosMatrixWalk_bal :
    IsCriticalStronglyIrreduciblePosMatrixWalk balMeasure balMatrix (1 / 2) := by
  have hH1 : HasPosMatrixLogMoment balMeasure balMatrix (1 / 2) :=
    hasPosMatrixLogMoment_iff.2 ⟨by norm_num, Integrable.of_finite⟩
  have hH2 : IsStronglyIrreduciblePosMatrixLaw balMeasure balMatrix := by
    rw [isStronglyIrreduciblePosMatrixLaw_iff]
    rintro ⟨A, ⟨x₀, hx₀A, hx₀nn, hx₀ne⟩, hbd, hinv⟩
    have hinv_true : ∀ x ∈ A, (∀ i, 0 ≤ x i) → x ᵥ* balMatrix true ∈ A := by
      have hne : balMeasure {true} ≠ 0 := by rw [balMeasure_singleton]; norm_num
      by_contra hnot
      exact hne (measure_mono_null (Set.singleton_subset_iff.2 hnot) (ae_iff.1 hinv))
    let ones : Fin 2 → ℝ := fun _ ↦ 1
    have hstep : ∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) →
        x ᵥ* balMatrix true = (Real.exp 1 * vecL1Norm x / 2) • ones := fun x hx ↦ by
      ext j
      rw [balMatrix_def]
      simp only [↓reduceIte, Matrix.vecMul_smul, vecMul_rankOneHalfMat]
      have hsum : x 0 + x 1 = vecL1Norm x := by rw [vecL1Norm_of_nonneg hx, Fin.sum_univ_two]
      simp [ones, hsum, mul_div_assoc]
    have hx₀_pos : 0 < vecL1Norm x₀ := vecL1Norm_pos_of_ne_zero hx₀ne
    have hiter : ∀ k : ℕ, (Real.exp 1 ^ (k + 1) * (vecL1Norm x₀ / 2)) • ones ∈
        (A : Set (Fin 2 → ℝ)) ∩ {x | ∀ i, 0 ≤ x i} := fun k ↦ by
      induction k with
      | zero =>
        refine ⟨by simpa [hstep x₀ hx₀nn, mul_div_assoc] using hinv_true x₀ hx₀A hx₀nn, fun _ ↦ ?_⟩
        simp only [zero_add, pow_one, Pi.smul_apply, smul_eq_mul, ones, mul_one]
        exact mul_nonneg (Real.exp_pos 1).le (half_pos hx₀_pos).le
      | succ k ih =>
        have hnext := hinv_true _ ih.1 ih.2
        have hnk : vecL1Norm ((Real.exp 1 ^ (k + 1) * (vecL1Norm x₀ / 2)) • ones) =
            Real.exp 1 ^ (k + 1) * vecL1Norm x₀ := by
          rw [vecL1Norm_smul, abs_of_nonneg (mul_nonneg (pow_nonneg (Real.exp_pos 1).le (k + 1))
            (half_pos hx₀_pos).le), show vecL1Norm ones = 2 by simp [vecL1Norm_def, ones]]
          ring
        rw [hstep _ ih.2, hnk,
          show Real.exp 1 * (Real.exp 1 ^ (k + 1) * vecL1Norm x₀) / 2 =
            Real.exp 1 ^ (k + 1 + 1) * (vecL1Norm x₀ / 2) by rw [pow_succ']; ring] at hnext
        exact ⟨hnext, fun _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, ones, mul_one]
          exact mul_nonneg (pow_nonneg (Real.exp_pos 1).le _) (half_pos hx₀_pos).le⟩
    obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : Fin 2 → ℝ)
    have hleR : ∀ k : ℕ, Real.exp 1 ^ (k + 1) * (vecL1Norm x₀ / 2) ≤ R := fun k ↦ by
      have h0 : ‖((Real.exp 1 ^ (k + 1) * (vecL1Norm x₀ / 2)) • ones) 0‖ ≤ R :=
        (norm_le_pi_norm _ 0).trans
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hR (hiter k))
      have hnn : 0 ≤ Real.exp 1 ^ (k + 1) * (vecL1Norm x₀ / 2) :=
        mul_nonneg (pow_nonneg (Real.exp_pos 1).le (k + 1)) (half_pos hx₀_pos).le
      simp only [Pi.smul_apply, smul_eq_mul, ones, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hnn] at h0
      exact h0
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    obtain ⟨k, hk⟩ := exists_nat_gt (R / (vecL1Norm x₀ / 2))
    have hpow : (k : ℝ) < Real.exp 1 ^ (k + 1) := by
      have h1 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
      have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      have h3 : (2 : ℝ) ^ (k + 1) ≤ Real.exp 1 ^ (k + 1) :=
        pow_le_pow_left₀ (by norm_num) he2 (k + 1)
      linarith
    linarith [hleR k, (div_lt_iff₀ (half_pos hx₀_pos)).1 (hk.trans hpow)]
  have hH3 : IsUniformlyBoundedPosMatrixLaw balMeasure balMatrix (1 / 2) := by
    rw [isUniformlyBoundedPosMatrixLaw_iff]
    refine ⟨by norm_num, by norm_num, Eventually.of_forall fun b ↦ ?_⟩
    rw [isBoundedPositiveMatrix_iff]
    refine ⟨by norm_num, fun _ _ ↦ by
        simp only [balMatrix_def, rankOneHalfMat_def, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul]
        positivity,
      fun _ _ _ _ ↦ ?_⟩
    simp only [balMatrix_def, rankOneHalfMat_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hpos : 0 < Real.exp (if b then (1 : ℝ) else -1) * 2⁻¹ := by positivity
    rw [div_self hpos.ne']
    exact ⟨by norm_num, by norm_num⟩
  have hH4 : IsCriticalPosMatrixLaw balMeasure balMatrix := by
    rw [isCriticalPosMatrixLaw_iff]
    have hlog : ∀ (e : ℕ → Bool) {n : ℕ}, 1 ≤ n →
        Real.log (matL1Norm (matProdRange (fun k ↦ balMatrix (e k)) 0 n)) =
          Real.log 2 + ∑ i : Fin n, if (seqPrefix n e) i then (1 : ℝ) else -1 := fun e {n} hn ↦ by
      rw [matProdRange_balMatrix e hn, matL1Norm_smul_of_nonneg (Real.exp_pos _).le,
        matL1Norm_rankOneHalfMat, Real.log_mul (Real.exp_pos _).ne' two_ne_zero, Real.log_exp,
        add_comm, ← Fin.sum_univ_eq_sum_range (fun k ↦ if e k then (1 : ℝ) else -1) n]
      rfl
    have hint_step : ∀ n : ℕ,
        Integrable (fun e : ℕ → Bool ↦ ∑ i : Fin n, if (seqPrefix n e) i then (1 : ℝ) else -1)
          (iidSeqMeasure balMeasure) := fun n ↦ by
      have hm : Measurable fun e : ℕ → Bool ↦
          ∑ i : Fin n, if (seqPrefix n e) i then (1 : ℝ) else -1 :=
        (Measurable.of_discrete (f := fun w : Fin n → Bool ↦
          ∑ i : Fin n, if w i then (1 : ℝ) else -1)).comp (measurable_seqPrefix n)
      refine Integrable.mono' (integrable_const (n : ℝ)) hm.aestronglyMeasurable
        (Eventually.of_forall fun e ↦ ?_)
      calc ‖∑ i : Fin n, if (seqPrefix n e) i then (1 : ℝ) else -1‖
          ≤ ∑ i : Fin n, ‖if (seqPrefix n e) i then (1 : ℝ) else -1‖ := norm_sum_le _ _
        _ = (n : ℝ) := by
          have h1 : ∀ i : Fin n, ‖if (seqPrefix n e) i then (1 : ℝ) else -1‖ = 1 := fun i ↦ by
            cases seqPrefix n e i <;> simp
          simp [h1]
    refine ⟨fun n ↦ ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [matProdRange_self, matL1Norm_one]; exact integrable_const _
      · rw [show (fun e : ℕ → Bool ↦
              Real.log (matL1Norm (matProdRange (fun k ↦ balMatrix (e k)) 0 n))) =
            fun e ↦ Real.log 2 + ∑ i : Fin n, if (seqPrefix n e) i then (1 : ℝ) else -1 from
          funext fun e ↦ hlog e hn]
        exact (integrable_const _).add (hint_step n)
    · have hev : (fun n : ℕ ↦ (n : ℝ)⁻¹ *
            ∫ e, Real.log (matL1Norm (matProdRange (fun k ↦ balMatrix (e k)) 0 n))
              ∂(iidSeqMeasure balMeasure)) =ᶠ[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log 2 :=
        eventually_atTop.2 ⟨1, fun n hn ↦ by
          dsimp only; congr 1
          rw [show (fun e : ℕ → Bool ↦
                Real.log (matL1Norm (matProdRange (fun k ↦ balMatrix (e k)) 0 n))) =
              fun e ↦ Real.log 2 + ∑ i : Fin n, if (seqPrefix n e) i then (1 : ℝ) else -1 from
            funext fun e ↦ hlog e hn,
            integral_add (integrable_const _) (hint_step n), integral_const,
            integral_prefix_balMeasure n (fun w ↦ ∑ i : Fin n, if w i then (1 : ℝ) else -1),
            (sum_fin_balStep_zero_and_sq n).1]
          simp⟩
      exact Tendsto.congr' hev.symm <| by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log 2)
  have hH5 : HasUniformPosMatrixExpansion balMeasure balMatrix (1 / 2) := by
    rw [hasUniformPosMatrixExpansion_iff]
    refine ⟨by norm_num, ?_⟩
    have hmem : balMatrix true ∈ posMatrixExpansionSet (1 / 2) := by
      rw [mem_posMatrixExpansionSet_iff]
      refine ⟨isNonnegMatrix_iff.2 fun _ _ ↦ by
          simp only [balMatrix_def, rankOneHalfMat_def, Matrix.smul_apply, Matrix.of_apply,
            smul_eq_mul]
          positivity,
        fun x hx ↦ ?_⟩
      rw [posMatrixCocycle_def, balMatrix_def]
      simp only [↓reduceIte, Matrix.vecMul_smul, vecL1Norm_smul, abs_of_pos (Real.exp_pos 1),
        vecL1Norm_vecMul_rankOneHalfMat, stdSimplex_fin2_sum hx, abs_one, mul_one, Real.log_exp]
      norm_num
    exact lt_of_lt_of_le (by simp [Measure.real, balMeasure_singleton] :
      (0 : ℝ) < balMeasure.real {true}) (measureReal_mono (Set.singleton_subset_iff.2 hmem))
  exact isCriticalStronglyIrreduciblePosMatrixWalk_iff.2 ⟨hH1, hH2, hH3, hH4, hH5⟩

/-- Exact asymptotic variance $\sigma^2(\nu_{\mathrm{bal}}, M_{\mathrm{bal}}) = 1$. -/
theorem posMatrixWalkVariance_bal_eq_one :
    posMatrixWalkVariance balMeasure balMatrix = 1 := by
  have hx : ((StdSimplex.single (0 : Fin 2)).weights : Fin 2 → ℝ) ∈
      Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)) :=
    ⟨StdSimplex.single 0, rfl⟩
  have hev : (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∫ e, (posMatrixWalk balMatrix (StdSimplex.single (0 : Fin 2)).weights 0 n e) ^ 2
          ∂(iidSeqMeasure balMeasure)) =ᶠ[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
    eventually_atTop.2 ⟨1, fun n hn ↦ by
      dsimp only
      have hfn : (fun e : ℕ → Bool ↦
            (posMatrixWalk balMatrix (StdSimplex.single (0 : Fin 2)).weights 0 n e) ^ 2) =
          fun e ↦ (∑ i : Fin n, if (seqPrefix n e) i then (1 : ℝ) else -1) ^ 2 := by
        ext e
        rw [posMatrixWalk_balMatrix hx, zero_add,
          ← Fin.sum_univ_eq_sum_range (fun k ↦ if e k then (1 : ℝ) else -1) n]
        rfl
      rw [hfn,
        integral_prefix_balMeasure n (fun w ↦ (∑ i : Fin n, if w i then (1 : ℝ) else -1) ^ 2),
        (sum_fin_balStep_zero_and_sq n).2]
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [inv_pow]
      field_simp [hn0, pow_ne_zero n two_ne_zero]⟩
  rw [posMatrixWalkVariance_def]
  exact (tendsto_const_nhds.congr' hev.symm).limUnder_eq

/-- Exact asymptotic standard deviation $\sigma(\nu_{\mathrm{bal}}, M_{\mathrm{bal}}) = 1$. -/
theorem posMatrixWalkStdDev_bal_eq_one :
    posMatrixWalkStdDev balMeasure balMatrix = 1 := by
  rw [posMatrixWalkStdDev_def, posMatrixWalkVariance_bal_eq_one, Real.sqrt_one]

private def balKilledVal (m : ℤ) : ∀ {n : ℕ}, (Fin n → Bool) → ℤ
  | 0, _ => m
  | _ + 1, w =>
    let m₁ := m + balStep (w 0)
    if 0 < m₁ then balKilledVal m₁ (Fin.tail w) else 0

private theorem balKilledVal_eq_ite (m : ℤ) :
    ∀ (n : ℕ) (w : Fin n → Bool),
      balKilledVal m w =
        if ∀ k (hk : k ≤ n), 1 ≤ k → 0 < m + ∑ j : Fin k, balStep (w (Fin.castLE hk j)) then
          m + ∑ j : Fin n, balStep (w j)
        else 0
  | 0, _ => by simp [balKilledVal]
  | n + 1, w => by
    simp only [balKilledVal]
    by_cases h1 : 0 < m + balStep (w 0)
    · simp only [h1, ↓reduceIte, balKilledVal_eq_ite (m + balStep (w 0)) n (Fin.tail w)]
      have hcond : (∀ k (hk : k ≤ n), 1 ≤ k →
            0 < m + balStep (w 0) + ∑ j : Fin k, balStep (Fin.tail w (Fin.castLE hk j))) ↔
          ∀ k (hk : k ≤ n + 1), 1 ≤ k →
            0 < m + ∑ j : Fin k, balStep (w (Fin.castLE hk j)) := by
        constructor
        · intro h k hk hk1
          obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1
          rcases Nat.eq_zero_or_pos k' with rfl | hk'
          · simpa [Fin.sum_univ_one] using h1
          · have hk'le : k' ≤ n := by omega
            have hsum : ∑ j : Fin (k' + 1), balStep (w (Fin.castLE hk j)) =
                balStep (w 0) + ∑ j : Fin k', balStep (Fin.tail w (Fin.castLE hk'le j)) := by
              rw [Fin.sum_univ_succ]; rfl
            rw [hsum, ← add_assoc]
            exact h k' hk'le hk'
        · intro h k hk _hk1
          have hk' : k + 1 ≤ n + 1 := Nat.add_le_add_right hk 1
          have hsum : ∑ j : Fin (k + 1), balStep (w (Fin.castLE hk' j)) =
              balStep (w 0) + ∑ j : Fin k, balStep (Fin.tail w (Fin.castLE hk j)) := by
            rw [Fin.sum_univ_succ]; rfl
          have hstep := h (k + 1) hk' (Nat.succ_pos k)
          rwa [hsum, ← add_assoc] at hstep
      have htot : m + balStep (w 0) + ∑ j : Fin n, balStep (Fin.tail w j) =
          m + ∑ j : Fin (n + 1), balStep (w j) := by
        rw [Fin.sum_univ_succ, add_assoc]; rfl
      rw [htot]
      exact if_congr hcond rfl rfl
    · have hnall : ¬ ∀ k (hk : k ≤ n + 1), 1 ≤ k →
          0 < m + ∑ j : Fin k, balStep (w (Fin.castLE hk j)) := fun hall ↦ by
        have hstep := hall 1 (Nat.succ_le_succ (Nat.zero_le n)) le_rfl
        simp only [Fin.sum_univ_one] at hstep
        exact h1 hstep
      simp only [h1, ↓reduceIte]
      exact (if_congr ⟨False.elim, hnall⟩ rfl rfl)

private theorem sum_balKilledVal_pos :
    ∀ (n : ℕ) {m : ℤ}, 1 ≤ m →
      (∑ w : Fin n → Bool, (balKilledVal m w : ℝ)) = (2 : ℝ) ^ n * (m : ℝ)
  | 0, m, _ => by simp [balKilledVal]
  | n + 1, m, hm => by
    have heq : (∑ w : Fin (n + 1) → Bool, (balKilledVal m w : ℝ)) =
        ∑ p : Bool × (Fin n → Bool),
          (balKilledVal m (Fin.consEquiv (fun _ ↦ Bool) p) : ℝ) :=
      Fintype.sum_equiv (Fin.consEquiv fun _ ↦ Bool).symm _ _ fun w ↦ by simp
    rw [heq, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [balKilledVal, Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons,
      balStep, ↓reduceIte, Bool.false_eq_true]
    have htrue : 0 < m + 1 := by omega
    have hsum_true : (∑ u : Fin n → Bool,
          ((if 0 < m + 1 then balKilledVal (m + 1) u else 0 : ℤ) : ℝ)) =
        (2 : ℝ) ^ n * ((m : ℝ) + 1) := by
      simp only [htrue, ↓reduceIte]
      simpa [Int.cast_add] using sum_balKilledVal_pos n (m := m + 1) (by omega)
    have hsum_false : (∑ u : Fin n → Bool,
          ((if 0 < m + -1 then balKilledVal (m + -1) u else 0 : ℤ) : ℝ)) =
        (2 : ℝ) ^ n * ((m : ℝ) - 1) := by
      by_cases hm2 : 2 ≤ m
      · have hpos : 0 < m + -1 := by omega
        simp only [hpos, ↓reduceIte]
        simpa [sub_eq_add_neg] using sum_balKilledVal_pos n (m := m + -1) (by omega)
      · obtain rfl : m = 1 := by omega
        simp
    rw [hsum_true, hsum_false]; ring

private theorem setIntegral_balMatrix_int {x : Fin 2 → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)))
    (m : ℤ) (n : ℕ) :
    ∫ e in posMatrixSurvivalEvent balMatrix x (m : ℝ) n,
        posMatrixWalk balMatrix x (m : ℝ) n e ∂(iidSeqMeasure balMeasure) =
      (2⁻¹ : ℝ) ^ n * ∑ w : Fin n → Bool, (balKilledVal m w : ℝ) := by
  rw [← integral_indicator (measurableSet_posMatrixSurvivalEvent measurable_balMatrix x (m : ℝ) n)]
  have hcast_sum : ∀ (e : ℕ → Bool) (k : ℕ) (hk : k ≤ n),
      ((m + ∑ j : Fin k, balStep ((seqPrefix n e) (Fin.castLE hk j)) : ℤ) : ℝ) =
        (m : ℝ) + ∑ j : Fin k, if e j then (1 : ℝ) else -1 := fun e k hk ↦ by
    push_cast; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (balStep (e j.1) : ℝ) = if e j.1 then (1 : ℝ) else -1
    cases e j.1 <;> simp [balStep]
  have hfn : (posMatrixSurvivalEvent balMatrix x (m : ℝ) n).indicator
        (posMatrixWalk balMatrix x (m : ℝ) n) =
      fun e : ℕ → Bool ↦ (balKilledVal m (seqPrefix n e) : ℝ) := by
    ext e
    rw [balKilledVal_eq_ite m n (seqPrefix n e)]
    have hsurv : e ∈ posMatrixSurvivalEvent balMatrix x (m : ℝ) n ↔
        ∀ k (hk : k ≤ n), 1 ≤ k →
          0 < m + ∑ j : Fin k, balStep ((seqPrefix n e) (Fin.castLE hk j)) := by
      rw [mem_posMatrixSurvivalEvent_iff]
      refine ⟨fun h k hk hk1 ↦ ?_, fun h k hk1 hk ↦ ?_⟩
      · have hstep := h k hk1 hk
        rw [posMatrixWalk_balMatrix hx,
          ← Fin.sum_univ_eq_sum_range (fun j ↦ if e j then (1 : ℝ) else -1) k,
          ← hcast_sum e k hk] at hstep
        exact_mod_cast hstep
      · rw [posMatrixWalk_balMatrix hx,
          ← Fin.sum_univ_eq_sum_range (fun j ↦ if e j then (1 : ℝ) else -1) k,
          ← hcast_sum e k hk]
        exact Int.cast_pos.2 (h k hk hk1)
    by_cases he : e ∈ posMatrixSurvivalEvent balMatrix x (m : ℝ) n
    · have he' := hsurv.1 he
      rw [Set.indicator_of_mem he]
      have hite : (if ∀ k (hk : k ≤ n), 1 ≤ k →
            0 < m + ∑ j : Fin k, balStep ((seqPrefix n e) (Fin.castLE hk j)) then
          m + ∑ j : Fin n, balStep ((seqPrefix n e) j) else 0) =
          m + ∑ j : Fin n, balStep ((seqPrefix n e) j) :=
        if_congr ⟨fun _ ↦ True.intro, fun _ ↦ he'⟩ rfl rfl
      rw [hite, posMatrixWalk_balMatrix hx,
        ← Fin.sum_univ_eq_sum_range (fun j ↦ if e j then (1 : ℝ) else -1) n,
        ← hcast_sum e n le_rfl]
      rfl
    · have hne' := mt hsurv.2 he
      rw [Set.indicator_of_notMem he]
      have hite : (if ∀ k (hk : k ≤ n), 1 ≤ k →
            0 < m + ∑ j : Fin k, balStep ((seqPrefix n e) (Fin.castLE hk j)) then
          m + ∑ j : Fin n, balStep ((seqPrefix n e) j) else 0) = 0 :=
        if_congr ⟨hne', False.elim⟩ rfl rfl
      rw [hite, Int.cast_zero]
  rw [hfn]
  exact integral_prefix_balMeasure n (fun w ↦ (balKilledVal m w : ℝ))

/-- Exact harmonic potential $V_{\nu_{\mathrm{bal}}, M_{\mathrm{bal}}}(x, m) = m$ for every
$x \in \Delta_1$ and every integer $m \ge 1$. -/
theorem posMatrixHarmonicPotential_bal_natCast {x : Fin 2 → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)))
    {m : ℕ} (hm : 1 ≤ m) :
    posMatrixHarmonicPotential balMeasure balMatrix x (m : ℝ) = m := by
  have hconst : ∀ n : ℕ,
      ∫ e in posMatrixSurvivalEvent balMatrix x (m : ℝ) n,
        posMatrixWalk balMatrix x (m : ℝ) n e ∂(iidSeqMeasure balMeasure) = m := fun n ↦ by
    have h := setIntegral_balMatrix_int hx (m : ℤ) n
    simp only [Int.cast_natCast] at h
    rw [h, sum_balKilledVal_pos n (m := (m : ℤ)) (by exact_mod_cast hm), Int.cast_natCast,
      ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero n two_ne_zero), one_mul]
  rw [posMatrixHarmonicPotential_def]
  simp_rw [hconst]
  exact tendsto_const_nhds.limUnder_eq

/-- Exact harmonic potential $V_{\nu_{\mathrm{bal}}, M_{\mathrm{bal}}}(x, 0) = 1 / 2$ for every
$x \in \Delta_1$. -/
theorem posMatrixHarmonicPotential_bal_zero_eq_half {x : Fin 2 → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ))) :
    posMatrixHarmonicPotential balMeasure balMatrix x 0 = 1 / 2 := by
  have hev : (fun n : ℕ ↦
        ∫ e in posMatrixSurvivalEvent balMatrix x 0 n,
          posMatrixWalk balMatrix x 0 n e ∂(iidSeqMeasure balMeasure)) =ᶠ[atTop]
      fun _ : ℕ ↦ (1 / 2 : ℝ) :=
    eventually_atTop.2 ⟨1, fun n hn ↦ by
      dsimp only
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h := setIntegral_balMatrix_int hx 0 (k + 1)
      simp only [Int.cast_zero] at h
      rw [h]
      have hsum : (∑ w : Fin (k + 1) → Bool, (balKilledVal 0 w : ℝ)) = (2 : ℝ) ^ k := by
        have heq : (∑ w : Fin (k + 1) → Bool, (balKilledVal 0 w : ℝ)) =
            ∑ p : Bool × (Fin k → Bool),
              (balKilledVal 0 (Fin.consEquiv (fun _ ↦ Bool) p) : ℝ) :=
          Fintype.sum_equiv (Fin.consEquiv fun _ ↦ Bool).symm _ _ fun w ↦ by simp
        rw [heq, Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [balKilledVal, Fin.consEquiv_apply, Fin.cons_zero,
          Fin.tail_cons, balStep, ↓reduceIte, Bool.false_eq_true, zero_add]
        have h1 := sum_balKilledVal_pos k (m := 1) le_rfl
        simp only [Int.cast_one, mul_one] at h1
        have h0 : (∑ u : Fin k → Bool,
              ((if (0 : ℤ) < -1 then balKilledVal (-1) u else 0 : ℤ) : ℝ)) = 0 := by simp
        have htrue : (∑ u : Fin k → Bool,
              ((if (0 : ℤ) < 1 then balKilledVal 1 u else 0 : ℤ) : ℝ)) = (2 : ℝ) ^ k := by
          simpa using h1
        rw [htrue, h0, add_zero]
      rw [hsum, pow_succ, mul_comm (2⁻¹ ^ k) 2⁻¹, mul_assoc, ← mul_pow,
        show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_pow, mul_one, one_div]⟩
  rw [posMatrixHarmonicPotential_def]
  exact (tendsto_const_nhds.congr' hev.symm).limUnder_eq

end Benchmarks

/-! ### Hypothesis-Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- Constant deterministic all-ones matrix law $M \equiv J_2$ on `Unit`. -/
def constAllOnesMatrix : Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ allOnesMat

theorem constAllOnesMatrix_apply (u : Unit) : constAllOnesMatrix u = allOnesMat := by rfl

/-- Constant deterministic rank-one stochastic matrix law $M \equiv H_2$ on `Unit`. -/
noncomputable def constHalfMatrix : Unit → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ rankOneHalfMat

theorem constHalfMatrix_apply (u : Unit) : constHalfMatrix u = rankOneHalfMat := by rfl

private theorem matProdRange_constAllOnes (e : ℕ → Unit) {n : ℕ} (hn : 1 ≤ n) :
    matProdRange (fun k ↦ constAllOnesMatrix (e k)) 0 n = (2 : ℝ) ^ (n - 1) • allOnesMat := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp [matProdRange_succ_right _ (Nat.zero_le 0), constAllOnesMatrix]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, matProdRange_succ_right _ (Nat.zero_le _),
      ih (Nat.succ_pos m), constAllOnesMatrix, smul_mul_assoc, allOnesMat_mul_self, smul_smul]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]

private theorem matProdRange_constHalf (e : ℕ → Unit) {n : ℕ} (hn : 1 ≤ n) :
    matProdRange (fun k ↦ constHalfMatrix (e k)) 0 n = rankOneHalfMat := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp [matProdRange_succ_right _ (Nat.zero_le 0), constHalfMatrix]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, matProdRange_succ_right _ (Nat.zero_le _),
      ih (Nat.succ_pos m), constHalfMatrix, rankOneHalfMat_mul_self]

private theorem not_exists_one_le_div_sqrt :
    ¬ ∃ C > 0, ∀ n : ℕ, 1 ≤ n → (1 : ℝ) ≤ C / Real.sqrt n := by
  rintro ⟨C, _, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2 + 1)
  have hn1 : 1 ≤ n := by
    have hpos : (1 : ℝ) < n := lt_of_le_of_lt (by nlinarith [sq_nonneg C]) hn
    exact_mod_cast hpos.le
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  have hle : Real.sqrt (n : ℝ) ≤ C := by
    have h := hC n hn1
    rwa [le_div_iff₀ hsq_pos, one_mul] at h
  have hnsq : (n : ℝ) ≤ C ^ 2 := by
    nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg n, hle]
  linarith

/-- **Necessity of criticality (H4)**: on $(\delta_0, J_2)$ with $\delta = \ln 2 \in (0, 1)$,
hypotheses (H1), (H2), (H3), and (H5) all hold, criticality (H4) fails with
$\pi(\delta_0, J_2) = \ln 2 > 0$, and for every $x \in \Delta_1$ and $n \ge 1$ both $p_n(x, 0) = 1$
and $\mathbb{P}(2^n \le |x M_{0,n}| < 2 \cdot 2^n) = 1$, refuting both $O(n^{-1/2})$ survival decay
and $O(n^{-1/2})$ middle-block anti-concentration. -/
theorem sharpness_supercritical_allOnes :
    HasPosMatrixLogMoment (Measure.dirac ()) constAllOnesMatrix (Real.log 2) ∧
    IsStronglyIrreduciblePosMatrixLaw (Measure.dirac ()) constAllOnesMatrix ∧
    IsUniformlyBoundedPosMatrixLaw (Measure.dirac ()) constAllOnesMatrix (Real.log 2) ∧
    HasUniformPosMatrixExpansion (Measure.dirac ()) constAllOnesMatrix (Real.log 2) ∧
    posMatrixLyapunovExp (Measure.dirac ()) constAllOnesMatrix = Real.log 2 ∧
    ¬ IsCriticalPosMatrixLaw (Measure.dirac ()) constAllOnesMatrix ∧
    (∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)), ∀ n : ℕ, 1 ≤ n →
      posMatrixSurvivalProb (Measure.dirac ()) constAllOnesMatrix x 0 n = 1 ∧
      (iidSeqMeasure (Measure.dirac ())).real
        {e | (2 : ℝ) ^ n ≤ vecL1Norm (x ᵥ* matProdRange (fun k ↦ constAllOnesMatrix (e k)) 0 n) ∧
          vecL1Norm (x ᵥ* matProdRange (fun k ↦ constAllOnesMatrix (e k)) 0 n) <
            2 * (2 : ℝ) ^ n} = 1) ∧
    ¬ (∃ C > 0, ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)),
        ∀ n : ℕ, 1 ≤ n →
          posMatrixSurvivalProb (Measure.dirac ()) constAllOnesMatrix x 0 n ≤ C / Real.sqrt n) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp zero_lt_two]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hH1 : HasPosMatrixLogMoment (Measure.dirac ()) constAllOnesMatrix (Real.log 2) :=
    hasPosMatrixLogMoment_iff.2 ⟨hlog2_pos, Integrable.of_finite⟩
  have hH2 : IsStronglyIrreduciblePosMatrixLaw (Measure.dirac ()) constAllOnesMatrix := by
    rw [isStronglyIrreduciblePosMatrixLaw_iff]
    rintro ⟨A, ⟨x₀, hx₀A, hx₀nn, hx₀ne⟩, hbd, hinv⟩
    have hinv0 : ∀ x ∈ A, (∀ i, 0 ≤ x i) → x ᵥ* allOnesMat ∈ A := by
      have hne : (Measure.dirac () : Measure Unit) {()} ≠ 0 := by simp
      by_contra hnot
      exact hne (measure_mono_null (Set.singleton_subset_iff.2 hnot) (ae_iff.1 hinv))
    let ones : Fin 2 → ℝ := fun _ ↦ 1
    have hstep : ∀ x : Fin 2 → ℝ, (∀ i, 0 ≤ x i) → x ᵥ* allOnesMat = vecL1Norm x • ones :=
      fun x hx ↦ by
        ext j; rw [vecMul_allOnesMat, vecL1Norm_of_nonneg hx, Fin.sum_univ_two]; simp [ones]
    have hx₀_pos : 0 < vecL1Norm x₀ := vecL1Norm_pos_of_ne_zero hx₀ne
    have hiter : ∀ k : ℕ, ((2 : ℝ) ^ k * vecL1Norm x₀) • ones ∈
        (A : Set (Fin 2 → ℝ)) ∩ {x | ∀ i, 0 ≤ x i} := fun k ↦ by
      induction k with
      | zero =>
        refine ⟨by simpa [hstep x₀ hx₀nn] using hinv0 x₀ hx₀A hx₀nn, fun _ ↦ ?_⟩
        simp [ones, hx₀_pos.le]
      | succ k ih =>
        have hnext := hinv0 _ ih.1 ih.2
        have hnk : vecL1Norm (((2 : ℝ) ^ k * vecL1Norm x₀) • ones) =
            (2 : ℝ) ^ (k + 1) * vecL1Norm x₀ := by
          rw [vecL1Norm_smul, abs_of_nonneg (by positivity),
            show vecL1Norm ones = 2 by simp [vecL1Norm_def, ones]]
          ring
        rw [hstep _ ih.2, hnk] at hnext
        exact ⟨hnext, fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, ones, mul_one]; positivity⟩
    obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : Fin 2 → ℝ)
    obtain ⟨k, hk⟩ := exists_nat_gt (R / vecL1Norm x₀)
    have hleR : (2 : ℝ) ^ k * vecL1Norm x₀ ≤ R := by
      have h0 : ‖(((2 : ℝ) ^ k * vecL1Norm x₀) • ones) 0‖ ≤ R :=
        (norm_le_pi_norm _ 0).trans
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hR (hiter k))
      have hnn : 0 ≤ (2 : ℝ) ^ k * vecL1Norm x₀ := by positivity
      simp only [Pi.smul_apply, smul_eq_mul, ones, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hnn] at h0
      exact h0
    have hpow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    linarith [(div_lt_iff₀ hx₀_pos).1 (hk.trans hpow)]
  have hH3 : IsUniformlyBoundedPosMatrixLaw (Measure.dirac ()) constAllOnesMatrix (Real.log 2) := by
    rw [isUniformlyBoundedPosMatrixLaw_iff]
    refine ⟨hlog2_pos, hlog2_lt_one.le, Eventually.of_forall fun _ ↦ ?_⟩
    rw [isBoundedPositiveMatrix_iff]
    have hinv_gt : 1 ≤ (Real.log 2)⁻¹ :=
      (one_le_inv₀ hlog2_pos).2 hlog2_lt_one.le
    exact ⟨hinv_gt, fun _ _ ↦ by simp [constAllOnesMatrix, allOnesMat_def],
      fun _ _ _ _ ↦ by
        simp only [constAllOnesMatrix, allOnesMat_def, Matrix.of_apply, div_one, inv_inv]
        exact ⟨hlog2_lt_one.le, hinv_gt⟩⟩
  have hH5 : HasUniformPosMatrixExpansion (Measure.dirac ()) constAllOnesMatrix (Real.log 2) := by
    rw [hasUniformPosMatrixExpansion_iff]
    refine ⟨hlog2_pos, ?_⟩
    have hmem : allOnesMat ∈ posMatrixExpansionSet (Real.log 2) := by
      rw [mem_posMatrixExpansionSet_iff]
      refine ⟨isNonnegMatrix_iff.2 fun _ _ ↦ by simp [allOnesMat_def], fun x hx ↦ ?_⟩
      rw [posMatrixCocycle_def, vecL1Norm_vecMul_allOnesMat, stdSimplex_fin2_sum hx, abs_one,
        mul_one]
    have huniv : {y : Unit | constAllOnesMatrix y ∈ posMatrixExpansionSet (Real.log 2)} =
        Set.univ := by ext ⟨⟩; simp [constAllOnesMatrix, hmem]
    rw [huniv]; simp
  have hlyap_lim : Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        ∫ e, Real.log (matL1Norm (matProdRange (fun k ↦ constAllOnesMatrix (e k)) 0 n))
          ∂(iidSeqMeasure (Measure.dirac ())))
      atTop (𝓝 (Real.log 2)) := by
    have hev : (fun n : ℕ ↦ (n : ℝ)⁻¹ *
          ∫ e, Real.log (matL1Norm (matProdRange (fun k ↦ constAllOnesMatrix (e k)) 0 n))
            ∂(iidSeqMeasure (Measure.dirac ()))) =ᶠ[atTop]
        fun n : ℕ ↦ (1 + (n : ℝ)⁻¹) * Real.log 2 :=
      eventually_atTop.2 ⟨1, fun n hn ↦ by
        dsimp only
        rw [iidSeqMeasure_def, show (fun _ : ℕ ↦ Measure.dirac ()) =
          fun i : ℕ ↦ Measure.dirac ((fun _ : ℕ ↦ ()) i) from rfl, Measure.infinitePi_dirac,
          integral_dirac, matProdRange_constAllOnes _ hn,
          matL1Norm_smul_of_nonneg (by positivity), matL1Norm_allOnesMat,
          show (2 : ℝ) ^ (n - 1) * 4 = (2 : ℝ) ^ (n + 1) by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
            simp only [Nat.add_sub_cancel]; ring,
          Real.log_pow]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        push_cast; field_simp [hn0]⟩
    have hlim : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹) * Real.log 2) atTop (𝓝 (Real.log 2)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).mul_const (Real.log 2)
    exact hlim.congr' hev.symm
  have hlyap : posMatrixLyapunovExp (Measure.dirac ()) constAllOnesMatrix = Real.log 2 := by
    rw [posMatrixLyapunovExp_def]; exact hlyap_lim.limUnder_eq
  have hnotH4 : ¬ IsCriticalPosMatrixLaw (Measure.dirac ()) constAllOnesMatrix := fun hH4 ↦ by
    have h0 := hH4.posMatrixLyapunovExp_eq_zero
    linarith
  have hevents : ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)),
      ∀ n : ℕ, 1 ≤ n →
        posMatrixSurvivalProb (Measure.dirac ()) constAllOnesMatrix x 0 n = 1 ∧
        (iidSeqMeasure (Measure.dirac ())).real
          {e | (2 : ℝ) ^ n ≤
              vecL1Norm (x ᵥ* matProdRange (fun k ↦ constAllOnesMatrix (e k)) 0 n) ∧
            vecL1Norm (x ᵥ* matProdRange (fun k ↦ constAllOnesMatrix (e k)) 0 n) <
              2 * (2 : ℝ) ^ n} = 1 := by
    intro x hx n hn
    have hnorm : ∀ e : ℕ → Unit, ∀ k : ℕ, 1 ≤ k →
        vecL1Norm (x ᵥ* matProdRange (fun j ↦ constAllOnesMatrix (e j)) 0 k) = (2 : ℝ) ^ k := by
      intro e k hk
      rw [matProdRange_constAllOnes e hk, Matrix.vecMul_smul, vecL1Norm_smul,
        abs_of_nonneg (by positivity), vecL1Norm_vecMul_allOnesMat, stdSimplex_fin2_sum hx,
        abs_one, mul_one]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp only [Nat.add_sub_cancel]; ring
    have hsurv_univ : posMatrixSurvivalEvent constAllOnesMatrix x 0 n = Set.univ := by
      ext e
      simp only [mem_posMatrixSurvivalEvent_iff, Set.mem_univ, iff_true]
      intro k hk1 _
      rw [posMatrixWalk_def, zero_add, hnorm e k hk1, Real.log_pow]
      exact mul_pos (Nat.cast_pos.2 (by omega)) hlog2_pos
    have hshell_univ : {e : ℕ → Unit | (2 : ℝ) ^ n ≤
          vecL1Norm (x ᵥ* matProdRange (fun k ↦ constAllOnesMatrix (e k)) 0 n) ∧
        vecL1Norm (x ᵥ* matProdRange (fun k ↦ constAllOnesMatrix (e k)) 0 n) <
          2 * (2 : ℝ) ^ n} = Set.univ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hnorm e n hn, le_rfl, true_and]
      linarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) n]
    rw [posMatrixSurvivalProb_def, hsurv_univ, hshell_univ]
    simp
  refine ⟨hH1, hH2, hH3, hH5, hlyap, hnotH4, hevents, ?_⟩
  rintro ⟨C, hCpos, hC⟩
  exact not_exists_one_le_div_sqrt ⟨C, hCpos, fun n hn ↦ by
    have h1 := (hevents _ halfVec_mem_stdSimplex n hn).1
    exact h1 ▸ hC _ halfVec_mem_stdSimplex n hn⟩

/-- **Necessity of strong irreducibility (H2) and uniform expansion (H5)**: on $(\delta_0, H_2)$
with $\delta = 1$, hypotheses (H1), (H3), and (H4) all hold, both (H2) and (H5) fail,
$\sigma(\delta_0, H_2) = 0$, and for every $x \in \Delta_1$ and $n \ge 1$ one has
$V_{\delta_0, H_2}(x, 0) = 0$, $p_n^+(x, -1) = 1$, and $\mathbb{P}(1 \le |x M_{0,n}| < 2) = 1$. -/
theorem sharpness_degenerate_rankOneHalf :
    HasPosMatrixLogMoment (Measure.dirac ()) constHalfMatrix 1 ∧
    IsUniformlyBoundedPosMatrixLaw (Measure.dirac ()) constHalfMatrix 1 ∧
    IsCriticalPosMatrixLaw (Measure.dirac ()) constHalfMatrix ∧
    ¬ IsStronglyIrreduciblePosMatrixLaw (Measure.dirac ()) constHalfMatrix ∧
    (∀ δ : ℝ, ¬ HasUniformPosMatrixExpansion (Measure.dirac ()) constHalfMatrix δ) ∧
    posMatrixWalkStdDev (Measure.dirac ()) constHalfMatrix = 0 ∧
    (∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)),
      posMatrixHarmonicPotential (Measure.dirac ()) constHalfMatrix x 0 = 0 ∧
      ∀ n : ℕ, 1 ≤ n →
        posMatrixDualSurvivalProb (Measure.dirac ()) constHalfMatrix x (-1) n = 1 ∧
        (iidSeqMeasure (Measure.dirac ())).real
          {e | 1 ≤ vecL1Norm (x ᵥ* matProdRange (fun k ↦ constHalfMatrix (e k)) 0 n) ∧
            vecL1Norm (x ᵥ* matProdRange (fun k ↦ constHalfMatrix (e k)) 0 n) < 2} = 1) := by
  have hH1 : HasPosMatrixLogMoment (Measure.dirac ()) constHalfMatrix 1 :=
    hasPosMatrixLogMoment_iff.2 ⟨zero_lt_one, Integrable.of_finite⟩
  have hH3 : IsUniformlyBoundedPosMatrixLaw (Measure.dirac ()) constHalfMatrix 1 := by
    rw [isUniformlyBoundedPosMatrixLaw_iff]
    refine ⟨zero_lt_one, le_rfl, Eventually.of_forall fun _ ↦ ?_⟩
    rw [isBoundedPositiveMatrix_iff]
    exact ⟨by norm_num, fun _ _ ↦ by simp [constHalfMatrix, rankOneHalfMat_def],
      fun _ _ _ _ ↦ by simp [constHalfMatrix, rankOneHalfMat_def]⟩
  have hH4 : IsCriticalPosMatrixLaw (Measure.dirac ()) constHalfMatrix := by
    rw [isCriticalPosMatrixLaw_iff]
    refine ⟨fun _ ↦ ?_, ?_⟩
    · rw [iidSeqMeasure_def, show (fun _ : ℕ ↦ Measure.dirac ()) =
        fun i : ℕ ↦ Measure.dirac ((fun _ : ℕ ↦ ()) i) from rfl, Measure.infinitePi_dirac]
      exact Integrable.of_finite
    · have hev : (fun n : ℕ ↦ (n : ℝ)⁻¹ *
            ∫ e, Real.log (matL1Norm (matProdRange (fun k ↦ constHalfMatrix (e k)) 0 n))
              ∂(iidSeqMeasure (Measure.dirac ()))) =ᶠ[atTop]
          fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log 2 :=
        eventually_atTop.2 ⟨1, fun n hn ↦ by
          dsimp only
          rw [iidSeqMeasure_def, show (fun _ : ℕ ↦ Measure.dirac ()) =
            fun i : ℕ ↦ Measure.dirac ((fun _ : ℕ ↦ ()) i) from rfl, Measure.infinitePi_dirac,
            integral_dirac, matProdRange_constHalf _ hn, matL1Norm_rankOneHalfMat]⟩
      exact Tendsto.congr' hev.symm <| by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (Real.log 2)
  have hnotH2 : ¬ IsStronglyIrreduciblePosMatrixLaw (Measure.dirac ()) constHalfMatrix := by
    rw [isStronglyIrreduciblePosMatrixLaw_iff, not_not]
    let p₀ : Fin 2 → ℝ := fun _ ↦ 2⁻¹
    refine ⟨affineSpan ℝ {p₀}, ⟨p₀, subset_affineSpan ℝ {p₀} rfl, fun _ ↦ by norm_num, ?_⟩, ?_,
      Eventually.of_forall fun _ x hx _ ↦ ?_⟩
    · intro h0; have := congr_fun h0 0; norm_num [p₀] at this
    · exact (Set.finite_singleton p₀).isBounded.subset
        (Set.inter_subset_left.trans (by simp))
    · have hxp : x = p₀ := by simpa [← SetLike.mem_coe] using hx
      rw [hxp]
      have hfix : p₀ ᵥ* constHalfMatrix () = p₀ := by
        ext j; rw [constHalfMatrix, vecMul_rankOneHalfMat]; norm_num [p₀]
      rw [hfix]; exact subset_affineSpan ℝ {p₀} rfl
  have hnotH5 : ∀ δ : ℝ, ¬ HasUniformPosMatrixExpansion (Measure.dirac ()) constHalfMatrix δ := by
    intro δ hH5
    obtain ⟨hδ, hpos⟩ := hasUniformPosMatrixExpansion_iff.1 hH5
    have hnotmem : rankOneHalfMat ∉ posMatrixExpansionSet δ := by
      rw [mem_posMatrixExpansionSet_iff, not_and]
      intro _ hall
      have hle := hall _ halfVec_mem_stdSimplex
      rw [posMatrixCocycle_def, vecL1Norm_vecMul_rankOneHalfMat,
        stdSimplex_fin2_sum halfVec_mem_stdSimplex, abs_one, Real.log_one] at hle
      linarith
    have hempty : {y : Unit | constHalfMatrix y ∈ posMatrixExpansionSet δ} = ∅ := by
      ext ⟨⟩; simp [constHalfMatrix, hnotmem]
    rw [hempty, measureReal_empty] at hpos
    exact lt_irrefl 0 hpos
  have hwalk0 : ∀ x ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)),
      ∀ (a : ℝ) (n : ℕ) (e : ℕ → Unit), posMatrixWalk constHalfMatrix x a n e = a := by
    intro x hx a n e
    rw [posMatrixWalk_def]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [vecL1Norm_eq_one_of_mem_stdSimplex hx]
    · rw [matProdRange_constHalf e hn, vecL1Norm_vecMul_rankOneHalfMat, stdSimplex_fin2_sum hx]
      simp
  have hstd : posMatrixWalkStdDev (Measure.dirac ()) constHalfMatrix = 0 := by
    let x₀ : Fin 2 → ℝ := (StdSimplex.single (0 : Fin 2)).weights
    have hx : x₀ ∈ Set.range (fun t : StdSimplex ℝ (Fin 2) ↦ (t.weights : Fin 2 → ℝ)) :=
      ⟨StdSimplex.single 0, rfl⟩
    rw [posMatrixWalkStdDev_def, posMatrixWalkVariance_def]
    have hzero : (fun n : ℕ ↦ (n : ℝ)⁻¹ *
          ∫ e, (posMatrixWalk constHalfMatrix x₀ 0 n e) ^ 2
            ∂(iidSeqMeasure (Measure.dirac ()))) = fun _ ↦ 0 := by
      ext n
      have hfn : (fun e : ℕ → Unit ↦ (posMatrixWalk constHalfMatrix x₀ 0 n e) ^ 2) = fun _ ↦ 0 := by
        ext e; rw [hwalk0 x₀ hx 0 n e]; ring
      rw [hfn]; simp
    change Real.sqrt (Filter.limUnder Filter.atTop fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ∫ e, (posMatrixWalk constHalfMatrix x₀ 0 n e) ^ 2 ∂(iidSeqMeasure (Measure.dirac ()))) = 0
    rw [hzero, tendsto_const_nhds.limUnder_eq, Real.sqrt_zero]
  refine ⟨hH1, hH3, hH4, hnotH2, hnotH5, hstd, fun x hx ↦ ⟨?_, fun n hn ↦ ⟨?_, ?_⟩⟩⟩
  · rw [posMatrixHarmonicPotential_def]
    have hzero : (fun n : ℕ ↦
          ∫ e in posMatrixSurvivalEvent constHalfMatrix x 0 n,
            posMatrixWalk constHalfMatrix x 0 n e ∂(iidSeqMeasure (Measure.dirac ()))) =
        fun _ ↦ 0 := by
      ext n
      have hfn : posMatrixWalk constHalfMatrix x 0 n = fun _ ↦ 0 :=
        funext fun e ↦ hwalk0 x hx 0 n e
      rw [hfn]; simp
    rw [hzero, tendsto_const_nhds.limUnder_eq]
  · have huniv : posMatrixDualSurvivalEvent constHalfMatrix x (-1) n = Set.univ := by
      ext e
      simp only [mem_posMatrixDualSurvivalEvent_iff, Set.mem_univ, iff_true]
      intro k _ _
      rw [hwalk0 x hx (-1) k e]; norm_num
    rw [posMatrixDualSurvivalProb_def, huniv]; simp
  · have huniv : {e : ℕ → Unit |
        1 ≤ vecL1Norm (x ᵥ* matProdRange (fun k ↦ constHalfMatrix (e k)) 0 n) ∧
          vecL1Norm (x ᵥ* matProdRange (fun k ↦ constHalfMatrix (e k)) 0 n) < 2} = Set.univ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [matProdRange_constHalf e hn, vecL1Norm_vecMul_rankOneHalfMat, stdSimplex_fin2_sum hx]
      norm_num
    rw [huniv]; simp

end SharpnessCounterexamples

end PaperLib.ProbabilityTheory

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.GenericChaining.Basic
public import PaperLib.Statistics.HighDimensional.SymmetricMatrixSensing
public import Mathlib.Topology.MetricSpace.Cover

import PaperLib.Analysis.Matrix.MagnitudeDavisKahan
import PaperLib.Optimization.Conic.SymmetricKronecker
import PaperLib.Probability.GenericChaining.GaussianChaosTail
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Symmetric Rank-Restricted Isometry Property for GOE Measurements

Establishes the sharp symmetric rank-$r$ Restricted Isometry Property (RIP) for independent
Gaussian Orthogonal Ensemble (GOE) measurement operators without any $\log(1/\delta)$ overhead,
combining Krahmer--Mendelson--Rauhut generic chaining for Gaussian chaos with volumetric
covering numbers for low-rank unit symmetric matrices (Candès--Plan 2011):

1. **Block-diagonal lift via symmetric vectorization**: reuses
   `Matrix.SymmFrobenius.svecLinearIsometryEquiv` from `Matrix.SymmFrobenius (Fin d)` into
   `EuclideanSpace ℝ (Matrix.UpperTriIdx d)`, lifting GOE measurement operators to
   block-diagonal matrices acting on an i.i.d. standard Gaussian vector.
2. **Low-rank symmetric sphere covering number (`exists_finset_isCover_symmRankSphere`)**:
   internal `ε`-covers of `symmRankSphere d r = {X | ‖X‖ = 1 ∧ X.toMatrix.rank ≤ r}` of
   cardinality at most `(1 + 6 / ε) ^ (r * (d + 1))` via magnitude-sorted eigendecomposition.
3. **Generic chaining bound (`gammaFunctional_two_symmRankSphere_le`)**:
   explicit admissible sequence showing `γ₂(symmRankSphere d r, ‖· - ·‖) ≤ 90 * √(r * d)`.
4. **Sharp GOE symmetric rank-RIP (`exists_goe_symmRankRIP_prob_ge`)**:
   universal constant `C > 0` such that `C * δ⁻¹ ^ 2 * (r * d + log(2 * ε⁻¹)) ≤ m` implies
   `symmRankIsometryConstant (measurementOp m A) r ≤ δ` with probability at least `1 - ε`,
   together with its `HasSymmRankRIP` form and `1 - exp(-d)` specialization.
5. **Concrete witness**: explicit `Fin 2` non-vacuity witness `symmRankSphere_finTwo_witness`.

All results are proved under standard Lean axioms.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal
open scoped Matrix.SymmFrobenius.Borel

namespace ProbabilityTheory

/-! ### 1. Symmetric Vectorization and Block-Diagonal Lift -/

section SymmVec

private lemma svec_goeSymmMatrix_apply (d : ℕ) (g : Fin d × Fin d → ℝ)
    (p : Matrix.UpperTriIdx d) :
    (Matrix.SymmFrobenius.svecLinearIsometryEquiv d (goeSymmMatrix d g)).ofLp p = g p.1 := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  simp only [Matrix.SymmFrobenius.svecLinearIsometryEquiv_apply, Matrix.svec_apply,
    toMatrix_goeSymmMatrix]
  by_cases heq : i = j
  · subst heq; simp
  · have hlt : i < j := lt_of_le_of_ne hij heq
    simp only [heq, ↓reduceIte, goeRealMatrix_apply_of_lt _ hlt]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2]

private lemma inner_goeSymmMatrix_eq_sum_svec {d : ℕ} (g : Fin d × Fin d → ℝ)
    (X : Matrix.SymmFrobenius (Fin d)) :
    ⟪goeSymmMatrix d g, X⟫_ℝ =
      ∑ p : Matrix.UpperTriIdx d,
        (Matrix.SymmFrobenius.svecLinearIsometryEquiv d X).ofLp p * g p.1 := by
  rw [← (Matrix.SymmFrobenius.svecLinearIsometryEquiv d).inner_map_map, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, svec_goeSymmMatrix_apply]

/-- Block-diagonal lift of `X : Matrix.SymmFrobenius (Fin d)` to
`Matrix (Fin m) (Fin m × Matrix.UpperTriIdx d) ℝ`, realizing
`measurementOp m (goeSampleMatrices m d ω) X` as a linear action on an i.i.d. standard Gaussian
vector. -/
private noncomputable def symmBlockDiag (m d : ℕ) (X : Matrix.SymmFrobenius (Fin d)) :
    Matrix (Fin m) (Fin m × Matrix.UpperTriIdx d) ℝ :=
  Matrix.of fun i q ↦ if i = q.1 then
    (1 / Real.sqrt (m : ℝ)) * (Matrix.SymmFrobenius.svecLinearIsometryEquiv d X).ofLp q.2
  else 0

private lemma symmBlockDiag_sub (m d : ℕ) (X Y : Matrix.SymmFrobenius (Fin d)) :
    symmBlockDiag m d (X - Y) = symmBlockDiag m d X - symmBlockDiag m d Y := by
  ext i q
  simp only [symmBlockDiag, Matrix.of_apply, Matrix.sub_apply, map_sub, PiLp.sub_apply]
  split_ifs <;> ring

private def extractUpper (m d : ℕ) (ω : Fin m → Fin d × Fin d → ℝ) :
    Fin m × Matrix.UpperTriIdx d → ℝ :=
  fun q ↦ ω q.1 q.2.1

private lemma measurePreserving_extractUpper (m d : ℕ) :
    MeasurePreserving (extractUpper m d) (goeSampleMeasure m d)
      (Measure.pi fun _ : Fin m × Matrix.UpperTriIdx d ↦ gaussianReal 0 1) := by
  let e : Fin m × Matrix.UpperTriIdx d ↪ (i : Fin m) × (Fin d × Fin d) :=
    ⟨fun q ↦ ⟨q.1, q.2.1⟩, fun q₁ q₂ h ↦ by
      cases q₁; cases q₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.1 (Subtype.ext h.2)⟩
  have h1 := (TauCeti.measurePreserving_piCurry
    (μ := fun (_ : Fin m) (_ : Fin d × Fin d) ↦ gaussianReal 0 1)).symm
  have h2 := TauCeti.measurePreserving_pi_comp_embedding
    (μ := fun _ : (i : Fin m) × (Fin d × Fin d) ↦ gaussianReal 0 1) e
  have hcomp := h2.comp h1
  simp_rw [← gaussianMatrixMeasure_def d] at hcomp
  rwa [← goeSampleMeasure_def m d] at hcomp

private lemma toLp_symmBlockDiag_mulVec (m d : ℕ) (X : Matrix.SymmFrobenius (Fin d))
    (ω : Fin m → Fin d × Fin d → ℝ) :
    WithLp.toLp 2 ((symmBlockDiag m d X).mulVec (extractUpper m d ω)) =
      Matrix.SymmFrobenius.measurementOp m (goeSampleMatrices m d ω) X := by
  ext i
  simp only [Matrix.SymmFrobenius.measurementOp_apply, goeSampleMatrices_apply,
    inner_goeSymmMatrix_eq_sum_svec, Matrix.mulVec, dotProduct, symmBlockDiag, Matrix.of_apply,
    extractUpper, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  calc ∑ j : Fin m, ∑ p : Matrix.UpperTriIdx d,
          (if i = j then
            (1 / Real.sqrt (m : ℝ)) * (Matrix.SymmFrobenius.svecLinearIsometryEquiv d X).ofLp p
          else 0) * ω j p.1
      = ∑ j : Fin m, if i = j then
          ∑ p : Matrix.UpperTriIdx d,
            (1 / Real.sqrt (m : ℝ)) *
              (Matrix.SymmFrobenius.svecLinearIsometryEquiv d X).ofLp p * ω j p.1
          else 0 := Finset.sum_congr rfl fun j _ ↦ by
            by_cases hij : i = j <;> simp [hij]
    _ = ∑ p : Matrix.UpperTriIdx d,
          (1 / Real.sqrt (m : ℝ)) *
            ((Matrix.SymmFrobenius.svecLinearIsometryEquiv d X).ofLp p * ω i p.1) := by
          rw [Finset.sum_ite_eq]; simp [mul_assoc]

private lemma matrixFrobNorm_symmBlockDiag {m d : ℕ} (hm : 0 < m)
    (X : Matrix.SymmFrobenius (Fin d)) :
    Matrix.matrixFrobNorm (symmBlockDiag m d X) = ‖X‖ := by
  refine (sq_eq_sq₀ (Matrix.matrixFrobNorm_nonneg _) (norm_nonneg X)).mp ?_
  rw [Matrix.matrixFrobNorm_sq]
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  calc ∑ i : Fin m, ∑ q : Fin m × Matrix.UpperTriIdx d, ‖symmBlockDiag m d X i q‖ ^ 2
      = ∑ i : Fin m, ∑ j : Fin m, ∑ p : Matrix.UpperTriIdx d,
          (if i = j then
            (1 / Real.sqrt (m : ℝ)) * (Matrix.SymmFrobenius.svecLinearIsometryEquiv d X).ofLp p
          else 0) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
        simp [symmBlockDiag, Real.norm_eq_abs, sq_abs]
    _ = ∑ i : Fin m, (1 / (m : ℝ)) * ‖X‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hinner : ∀ j : Fin m,
            ∑ p : Matrix.UpperTriIdx d,
              (if i = j then
                (1 / Real.sqrt (m : ℝ)) *
                  (Matrix.SymmFrobenius.svecLinearIsometryEquiv d X).ofLp p
              else 0) ^ 2 =
            if i = j then (1 / (m : ℝ)) * ‖X‖ ^ 2 else 0 := fun j ↦ by
          by_cases hij : i = j
          · simp only [hij, ↓reduceIte, mul_pow, one_div, inv_pow, Real.sq_sqrt hm0.le,
              ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq,
              (Matrix.SymmFrobenius.svecLinearIsometryEquiv d).norm_map]
          · simp [hij]
        simp_rw [hinner, Finset.sum_ite_eq]; simp
    _ = ‖X‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm0.ne']

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_symmBlockDiag_le (m d : ℕ) (X : Matrix.SymmFrobenius (Fin d)) :
    ‖symmBlockDiag m d X‖ ≤ (1 / Real.sqrt (m : ℝ)) * ‖X‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m)
      (n := Fin m × Matrix.UpperTriIdx d)).trans LinearMap.toContinuousLinearMap
      (symmBlockDiag m d X)) u‖ ^ 2 =
      ∑ i : Fin m,
        ((1 / Real.sqrt (m : ℝ)) *
          ∑ p : Matrix.UpperTriIdx d,
            (Matrix.SymmFrobenius.svecLinearIsometryEquiv d X).ofLp p * u.ofLp (i, p)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    change ∑ q : Fin m × Matrix.UpperTriIdx d, symmBlockDiag m d X i q * u.ofLp q = _
    rw [Fintype.sum_prod_type]
    have hinner : ∀ j : Fin m,
        ∑ p : Matrix.UpperTriIdx d, symmBlockDiag m d X i (j, p) * u.ofLp (j, p) =
        if i = j then (1 / Real.sqrt (m : ℝ)) *
          ∑ p : Matrix.UpperTriIdx d,
            (Matrix.SymmFrobenius.svecLinearIsometryEquiv d X).ofLp p *
              u.ofLp (j, p) else 0 := fun j ↦ by
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, symmBlockDiag, Matrix.of_apply, Finset.mul_sum, mul_assoc]
      · simp [hij, symmBlockDiag]
    simp_rw [hinner, Finset.sum_ite_eq]; simp
  rw [hsq]
  have hcs (i : Fin m) :
      ((1 / Real.sqrt (m : ℝ)) *
        ∑ p : Matrix.UpperTriIdx d,
          (Matrix.SymmFrobenius.svecLinearIsometryEquiv d X).ofLp p * u.ofLp (i, p)) ^ 2 ≤
      ((1 / Real.sqrt (m : ℝ)) * ‖X‖) ^ 2 * ∑ p : Matrix.UpperTriIdx d, u.ofLp (i, p) ^ 2 := by
    rw [mul_pow, mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : Matrix.UpperTriIdx d ↦ (Matrix.SymmFrobenius.svecLinearIsometryEquiv d X).ofLp p)
      (fun p : Matrix.UpperTriIdx d ↦ u.ofLp (i, p))
    rwa [← EuclideanSpace.real_norm_sq_eq,
      (Matrix.SymmFrobenius.svecLinearIsometryEquiv d).norm_map] at h
  calc ∑ i : Fin m,
          ((1 / Real.sqrt (m : ℝ)) *
            ∑ p : Matrix.UpperTriIdx d,
              (Matrix.SymmFrobenius.svecLinearIsometryEquiv d X).ofLp p * u.ofLp (i, p)) ^ 2
      ≤ ∑ i : Fin m,
          ((1 / Real.sqrt (m : ℝ)) * ‖X‖) ^ 2 *
            ∑ p : Matrix.UpperTriIdx d, u.ofLp (i, p) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hcs i
    _ = ((1 / Real.sqrt (m : ℝ)) * ‖X‖) ^ 2 * ‖u‖ ^ 2 := by
        rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    _ = ((1 / Real.sqrt (m : ℝ)) * ‖X‖ * ‖u‖) ^ 2 := by ring

end SymmVec

/-! ### 2. Low-Rank Symmetric Sphere Covering Number (Candès--Plan) -/

section LowRankCovering

/-- Unit Frobenius sphere of real symmetric `d × d` matrices of rank at most `r`. -/
def symmRankSphere (d r : ℕ) : Set (Matrix.SymmFrobenius (Fin d)) :=
  {X | ‖X‖ = 1 ∧ X.toMatrix.rank ≤ r}

/-- Definitional expansion of `ProbabilityTheory.symmRankSphere`. -/
theorem symmRankSphere_def (d r : ℕ) :
    symmRankSphere d r = {X : Matrix.SymmFrobenius (Fin d) | ‖X‖ = 1 ∧ X.toMatrix.rank ≤ r} := by
  rfl

/-- Membership characterization of `ProbabilityTheory.symmRankSphere`. -/
@[simp, grind =]
theorem mem_symmRankSphere_iff {d r : ℕ} {X : Matrix.SymmFrobenius (Fin d)} :
    X ∈ symmRankSphere d r ↔ ‖X‖ = 1 ∧ X.toMatrix.rank ≤ r := by rfl

private noncomputable def symmEigMat {d r : ℕ}
    (U : Fin r → EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin r)) :
    Matrix.SymmFrobenius (Fin d) :=
  ∑ k : Fin r, s.ofLp k • Matrix.SymmFrobenius.outerSelf (U k)

private lemma toMatrix_symmEigMat_apply {d r : ℕ}
    (U : Fin r → EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin r)) (i j : Fin d) :
    (symmEigMat U s).toMatrix i j = ∑ k : Fin r, s.ofLp k * ((U k).ofLp i * (U k).ofLp j) := by
  simp [symmEigMat, Matrix.sum_apply, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]

private lemma rank_symmEigMat_le {d r : ℕ}
    (U : Fin r → EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin r)) :
    (symmEigMat U s).toMatrix.rank ≤ r := by
  let M : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun i k ↦ (U k).ofLp i
  have hmul : (symmEigMat U s).toMatrix = M * Matrix.diagonal s.ofLp * Mᵀ := by
    ext i j
    rw [toMatrix_symmEigMat_apply]
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; ring
  rw [hmul, Matrix.mul_assoc]
  exact (Matrix.rank_mul_le_left M _).trans (by simpa using M.rank_le_width)

private lemma inner_outerSelf_outerSelf {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪Matrix.SymmFrobenius.outerSelf u, Matrix.SymmFrobenius.outerSelf v⟫_ℝ = ⟪u, v⟫_ℝ ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_outerSelf_left, Matrix.SymmFrobenius.toMatrix_outerSelf,
    PiLp.inner_apply]
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, RCLike.inner_apply, conj_trivial]
  calc ∑ i : Fin d, u.ofLp i * ∑ j : Fin d, v.ofLp i * v.ofLp j * u.ofLp j
      = (∑ i : Fin d, u.ofLp i * v.ofLp i) * (∑ j : Fin d, v.ofLp j * u.ofLp j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j : Fin d, v.ofLp j * u.ofLp j) ^ 2 := by
        rw [sq]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma norm_symmEigMat_eq {d r : ℕ} {U : Fin r → EuclideanSpace ℝ (Fin d)}
    (hU : Orthonormal ℝ U) (s : EuclideanSpace ℝ (Fin r)) :
    ‖symmEigMat U s‖ = ‖s‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  simp only [symmEigMat, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_outerSelf_outerSelf, (orthonormal_iff_ite.mp hU)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : ∀ x : Fin r,
      s.ofLp k * (s.ofLp x * (if x = k then (1 : ℝ) else 0) ^ 2) =
        if x = k then s.ofLp k ^ 2 else 0 := fun x ↦ by
    split_ifs with hxk
    · subst hxk; ring
    · ring
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

open scoped Matrix.Norms.Frobenius in
private lemma norm_bilinSum_le_of_orthonormal_right {d r : ℕ}
    (A : Fin r → EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin r))
    {B : Fin r → EuclideanSpace ℝ (Fin d)} (hB : Orthonormal ℝ B) :
    ‖(Matrix.of fun i j : Fin d ↦ ∑ k : Fin r, s.ofLp k * (A k).ofLp i * (B k).ofLp j)‖ ≤
      ‖A‖ * ‖s‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  have hinnerB (k l : Fin r) :
      ∑ j : Fin d, (B k).ofLp j * (B l).ofLp j = if k = l then 1 else 0 := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using
      (orthonormal_iff_ite.mp hB) k l
  have hsq : ‖(Matrix.of fun i j : Fin d ↦
      ∑ k : Fin r, s.ofLp k * (A k).ofLp i * (B k).ofLp j)‖ ^ 2 =
      ∑ k : Fin r, s.ofLp k ^ 2 * ‖A k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [Matrix.of_apply, ← sq]
    calc ∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin r, s.ofLp k * (A k).ofLp i * (B k).ofLp j) ^ 2
        = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin r, ∑ l : Fin r,
            (s.ofLp k * (A k).ofLp i) * (s.ofLp l * (A l).ofLp i) *
              ((B k).ofLp j * (B l).ofLp j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [sq, Finset.sum_mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin d, ∑ k : Fin r, ∑ l : Fin r,
            (s.ofLp k * (A k).ofLp i) * (s.ofLp l * (A l).ofLp i) *
              ∑ j : Fin d, (B k).ofLp j * (B l).ofLp j :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ i : Fin d, ∑ k : Fin r, s.ofLp k ^ 2 * (A k).ofLp i ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            simp only [hinnerB, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte]; ring
      _ = ∑ k : Fin r, s.ofLp k ^ 2 * ‖A k‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
  rw [hsq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mul_comm (‖A‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm A k) 2) (sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
private lemma norm_symmEigMat_sub_le {d r : ℕ}
    {U U' : Fin r → EuclideanSpace ℝ (Fin d)} (hU : Orthonormal ℝ U) (hU' : Orthonormal ℝ U')
    (s s' : EuclideanSpace ℝ (Fin r)) :
    ‖symmEigMat U s - symmEigMat U' s'‖ ≤ 2 * ‖U - U'‖ * ‖s‖ + ‖s - s'‖ := by
  have h1 : ‖symmEigMat U s - symmEigMat U' s‖ ≤ 2 * ‖U - U'‖ * ‖s‖ := by
    rw [← Matrix.SymmFrobenius.norm_toMatrix]
    let M₁ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦
      ∑ k : Fin r, s.ofLp k * ((U - U') k).ofLp i * (U k).ofLp j
    let M₂ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦
      ∑ k : Fin r, s.ofLp k * (U' k).ofLp i * ((U - U') k).ofLp j
    have hdecomp : (symmEigMat U s - symmEigMat U' s).toMatrix = M₁ + M₂ := by
      ext i j
      simp only [map_sub, Matrix.sub_apply, toMatrix_symmEigMat_apply, Matrix.add_apply, M₁, M₂,
        Matrix.of_apply, Pi.sub_apply, PiLp.sub_apply, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hM₂_tr : M₂ᵀ = Matrix.of fun i j ↦
        ∑ k : Fin r, s.ofLp k * ((U - U') k).ofLp i * (U' k).ofLp j := by
      ext i j; simp only [Matrix.transpose_apply, M₂, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdecomp]
    calc ‖M₁ + M₂‖ ≤ ‖M₁‖ + ‖M₂‖ := norm_add_le _ _
      _ = ‖M₁‖ + ‖M₂ᵀ‖ := by rw [Matrix.frobenius_norm_transpose]
      _ ≤ ‖U - U'‖ * ‖s‖ + ‖U - U'‖ * ‖s‖ := add_le_add
          (norm_bilinSum_le_of_orthonormal_right (U - U') s hU)
          (by rw [hM₂_tr]; exact norm_bilinSum_le_of_orthonormal_right (U - U') s hU')
      _ = 2 * ‖U - U'‖ * ‖s‖ := by ring
  have h2 : ‖symmEigMat U' s - symmEigMat U' s'‖ = ‖s - s'‖ := by
    have hsub : symmEigMat U' s - symmEigMat U' s' = symmEigMat U' (s - s') := by
      simp only [symmEigMat, ← Finset.sum_sub_distrib, PiLp.sub_apply, sub_smul]
    rw [hsub, norm_symmEigMat_eq hU']
  calc ‖symmEigMat U s - symmEigMat U' s'‖
      = ‖(symmEigMat U s - symmEigMat U' s) + (symmEigMat U' s - symmEigMat U' s')‖ := by
        congr 1; abel
    _ ≤ ‖symmEigMat U s - symmEigMat U' s‖ + ‖symmEigMat U' s - symmEigMat U' s'‖ :=
        norm_add_le _ _
    _ ≤ 2 * ‖U - U'‖ * ‖s‖ + ‖s - s'‖ := by linarith

private lemma exists_symmEigMat_of_rank_le {d r : ℕ} (hr : r ≤ d)
    {X : Matrix.SymmFrobenius (Fin d)} (hXr : X.toMatrix.rank ≤ r) :
    ∃ (U : Fin r → EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin r)),
      Orthonormal ℝ U ∧ symmEigMat U s = X := by
  have hH : X.toMatrix.IsHermitian := X.isHermitian_toMatrix
  have hdec := Matrix.isAbsSortedEigendecomp_absEigendecomp hH
  let Q := Matrix.absEigenvectorMatrix hH
  let lam := Matrix.absEigenvalues hH
  let U : Fin r → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ WithLp.toLp 2 fun i ↦ Q i (Fin.castLE hr k)
  let s : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun k ↦ lam (Fin.castLE hr k)
  have hU : Orthonormal ℝ U := orthonormal_iff_ite.mpr fun k₁ k₂ ↦ by
    have hmul := congrFun (congrFun hdec.transpose_mul (Fin.castLE hr k₁)) (Fin.castLE hr k₂)
    simpa only [U, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.one_apply, (Fin.castLE_injective hr).eq_iff, mul_comm] using
      hmul
  have hzero : ∀ k : Fin d, r ≤ k.1 → lam k = 0 := fun k hk ↦ by
    have h1 : |lam k| = X.toMatrix.singularValue k :=
      Matrix.absEigenvalues_abs_eq_singularValue hH k
    have h2 : X.toMatrix.singularValue k ≤ Matrix.spectralNorm (X.toMatrix - X.toMatrix) :=
      Matrix.singularValue_le_spectralNorm_sub_of_rank_le X.toMatrix (hXr.trans hk)
    rw [sub_self, Matrix.spectralNorm_zero] at h2
    exact abs_eq_zero.mp (le_antisymm (h1.trans_le h2) (abs_nonneg _))
  refine ⟨U, s, hU, Matrix.SymmFrobenius.ext fun i j ↦ ?_⟩
  rw [toMatrix_symmEigMat_apply]
  have hdecomp : X.toMatrix i j = ∑ k : Fin d, lam k * (Q i k * Q j k) := by
    have hij := congrFun (congrFun hdec.decomp i) j
    rw [hij]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]; ring
  rw [hdecomp]
  symm
  calc ∑ k : Fin d, lam k * (Q i k * Q j k)
      = ∑ k ∈ Finset.univ.image (Fin.castLE hr), lam k * (Q i k * Q j k) :=
        (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
          have hge : r ≤ k.1 := by
            by_contra hlt
            exact hk (Finset.mem_image.mpr ⟨⟨k.1, not_le.mp hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hzero k hge]).symm
    _ = ∑ k : Fin r, s.ofLp k * ((U k).ofLp i * (U k).ofLp j) := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hr h]

private lemma finrank_fin_arrow_euclideanSpace (r d : ℕ) :
    Module.finrank ℝ (Fin r → EuclideanSpace ℝ (Fin d)) = r * d := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, finrank_euclideanSpace_fin]

/-- **Candès--Plan symmetric low-rank covering number**: for every `r ≤ d` and `ε > 0`, the unit
Frobenius sphere `symmRankSphere d r` admits an internal `ε`-cover `C ⊆ symmRankSphere d r` of
cardinality at most `(1 + 6 / ε) ^ (r * (d + 1))`. -/
theorem exists_finset_isCover_symmRankSphere {d r : ℕ} (hr : r ≤ d) {ε : ℝ≥0} (hε : ε ≠ 0) :
    ∃ C : Finset (Matrix.SymmFrobenius (Fin d)),
      (C : Set (Matrix.SymmFrobenius (Fin d))) ⊆ symmRankSphere d r ∧
      Metric.IsCover ε (symmRankSphere d r) (C : Set (Matrix.SymmFrobenius (Fin d))) ∧
      (C.card : ℝ) ≤ (1 + 6 / (ε : ℝ)) ^ (r * (d + 1)) := by
  classical
  let η : ℝ≥0 := ε / 3
  have hη : η ≠ 0 := div_ne_zero hε (by norm_num)
  have horth_sub : {U : Fin r → EuclideanSpace ℝ (Fin d) | Orthonormal ℝ U} ⊆
      Metric.closedBall (0 : Fin r → EuclideanSpace ℝ (Fin d)) 1 := fun U hU ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k; rw [hU.1 k]
  obtain ⟨N_U, hNU_sub, hNU_cov, hNU_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall (r := 1) hη horth_sub
  obtain ⟨N_s, hNs_sub, hNs_cov, hNs_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin r)) hη
  let C : Finset (Matrix.SymmFrobenius (Fin d)) :=
    (N_U ×ˢ N_s).image fun p ↦ symmEigMat p.1 p.2
  refine ⟨C, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨⟨U', s'⟩, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
    rcases Finset.mem_product.mp hp with ⟨hU', hs'⟩
    refine ⟨?_, rank_symmEigMat_le U' s'⟩
    rw [norm_symmEigMat_eq (hNU_sub hU')]
    exact mem_sphere_zero_iff_norm.mp (hNs_sub hs')
  · intro X hX
    obtain ⟨U, s, hU, rfl⟩ := exists_symmEigMat_of_rank_le hr hX.2
    have hs1 : ‖s‖ = 1 := by rw [← norm_symmEigMat_eq hU]; exact hX.1
    obtain ⟨U', hU'm, hUU'⟩ := hNU_cov hU
    obtain ⟨s', hs'm, hss'⟩ := hNs_cov (mem_sphere_zero_iff_norm.mpr hs1)
    have hU' : Orthonormal ℝ U' := hNU_sub hU'm
    have hUU'_le : ‖U - U'‖ ≤ (η : ℝ) := by
      exact_mod_cast (by simpa [edist_dist, dist_eq_norm] using hUU' : ‖U - U'‖₊ ≤ η)
    have hss'_le : ‖s - s'‖ ≤ (η : ℝ) := by
      exact_mod_cast (by simpa [edist_dist, dist_eq_norm] using hss' : ‖s - s'‖₊ ≤ η)
    refine ⟨symmEigMat U' s', Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨(U', s'), Finset.mem_product.mpr ⟨hU'm, hs'm⟩, rfl⟩), ?_⟩
    change edist (symmEigMat U s) (symmEigMat U' s') ≤ (ε : ℝ≥0∞)
    rw [edist_dist, dist_eq_norm]
    refine (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mpr ?_
    rw [ENNReal.coe_toReal]
    have h3 : (3 : ℝ) * (η : ℝ) = (ε : ℝ) := by simp [η]; ring
    calc ‖symmEigMat U s - symmEigMat U' s'‖
        ≤ 2 * ‖U - U'‖ * ‖s‖ + ‖s - s'‖ := norm_symmEigMat_sub_le hU hU' s s'
      _ ≤ 2 * (η : ℝ) * 1 + (η : ℝ) := by rw [hs1]; linarith
      _ = (ε : ℝ) := by linarith
  · have hη_val : 1 + 2 / (η : ℝ) = 1 + 6 / (ε : ℝ) := by
      simp only [η, NNReal.coe_div, NNReal.coe_ofNat]; ring
    rw [NNReal.coe_one, mul_one, finrank_fin_arrow_euclideanSpace, hη_val] at hNU_card
    rw [finrank_euclideanSpace_fin, hη_val] at hNs_card
    calc (C.card : ℝ) ≤ ((N_U ×ˢ N_s).card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ = (N_U.card : ℝ) * (N_s.card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
      _ ≤ (1 + 6 / (ε : ℝ)) ^ (r * d) * (1 + 6 / (ε : ℝ)) ^ r :=
          mul_le_mul hNU_card hNs_card (Nat.cast_nonneg _) (by positivity)
      _ = (1 + 6 / (ε : ℝ)) ^ (r * (d + 1)) := by
          rw [← pow_add, show r * d + r = r * (d + 1) by ring]

end LowRankCovering

/-! ### 3. Generic Chaining `γ₂` Bound on `symmRankSphere` -/

section GammaTwoBound

private lemma symmRankSphere_nonempty {d r : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    (symmRankSphere d r).Nonempty := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [e₀]
  refine ⟨Matrix.SymmFrobenius.outerSelf e₀, ?_, ?_⟩
  · rw [Matrix.SymmFrobenius.norm_outerSelf, he₀, one_pow]
  · rw [Matrix.SymmFrobenius.toMatrix_outerSelf]
    exact (Matrix.rank_vecMulVec_le _ _).trans hr

private def nestedCoverSeq {α : Type*} [DecidableEq α] (x₀ : α) (N : ℕ → Finset α) :
    ℕ → Finset α
  | 0 => {x₀}
  | n + 1 => nestedCoverSeq x₀ N n ∪ N (n + 1)

private lemma nestedCoverSeq_mem_zero {α : Type*} [DecidableEq α] (x₀ : α) (N : ℕ → Finset α)
    (n : ℕ) : x₀ ∈ nestedCoverSeq x₀ N n := by
  induction n with
  | zero => exact Finset.mem_singleton_self x₀
  | succ n ih => exact Finset.mem_union_left _ ih

private lemma nestedCoverSeq_subset_succ {α : Type*} [DecidableEq α] (x₀ : α) (N : ℕ → Finset α)
    (n : ℕ) : N (n + 1) ⊆ nestedCoverSeq x₀ N (n + 1) :=
  Finset.subset_union_right

private lemma nestedCoverSeq_isAdmissibleSeq {α : Type*} [DecidableEq α] {T : Set α}
    {x₀ : α} (hx₀ : x₀ ∈ T) {N : ℕ → Finset α}
    (hN_sub : ∀ n, (N (n + 1) : Set α) ⊆ T) (hN_card : ∀ n, (N (n + 1)).card ≤ 2 ^ (2 ^ n)) :
    IsAdmissibleSeq T (nestedCoverSeq x₀ N) := by
  rw [isAdmissibleSeq_def]
  refine ⟨?_, fun _ ↦ Finset.subset_union_left, Finset.card_singleton x₀, ?_⟩
  · intro n
    induction n with
    | zero => simpa [nestedCoverSeq] using hx₀
    | succ n ih =>
      simp only [nestedCoverSeq, Finset.coe_union, Set.union_subset_iff]
      exact ⟨ih, hN_sub n⟩
  · intro n
    induction n with
    | zero => simp [nestedCoverSeq]
    | succ n ih =>
      have h1 : (nestedCoverSeq x₀ N (n + 1)).card ≤
          (nestedCoverSeq x₀ N n).card + (N (n + 1)).card := Finset.card_union_le _ _
      have h2 : 2 ^ (2 ^ n) + 2 ^ (2 ^ n) = 2 ^ (2 ^ n + 1) := by rw [pow_succ, mul_two]
      have h3 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
        rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
      exact h1.trans ((Nat.add_le_add ih (hN_card n)).trans
        (h2.trans_le (Nat.pow_le_pow_right (by decide) h3)))

private lemma ratio_two_pow_le_half_pow (j : ℕ) :
    (2 : ℝ) ^ j / (2 : ℝ) ^ (2 ^ j) ≤ (1 / 2 : ℝ) ^ j := by
  have h1 : j + j ≤ 2 ^ j + (if j = 0 then 1 else 0) := by
    cases j with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
      induction k with
      | zero => decide
      | succ m ih =>
        have h2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
        calc (m + 1 + 1) + (m + 1 + 1) = (m + 1) + (m + 1) + 2 := by omega
          _ ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := by omega
          _ = 2 ^ (m + 1 + 1) := by rw [pow_succ (2 : ℕ) (m + 1), mul_two]
  rcases eq_or_ne j 0 with rfl | hj
  · norm_num
  · simp only [hj, ↓reduceIte, add_zero] at h1
    rw [one_div, inv_pow, div_le_iff₀ (by positivity)]
    have h2 : ((2 : ℝ) ^ j)⁻¹ * (2 : ℝ) ^ (2 ^ j) = (2 : ℝ) ^ (2 ^ j - j) := by
      rw [mul_comm, ← pow_sub₀ (2 : ℝ) two_ne_zero (by omega : j ≤ 2 ^ j)]
    rw [h2]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

private lemma rpow_half_eq_sqrt_pow (n : ℕ) :
    (2 : ℝ) ^ ((n : ℝ) / 2) = (Real.sqrt 2) ^ n := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  congr 1; ring

private lemma tsum_ofReal_mul_half_pow {c : ℝ} (hc : 0 ≤ c) :
    ∑' j : ℕ, ENNReal.ofReal c * (ENNReal.ofReal (1 / 2 : ℝ)) ^ j = ENNReal.ofReal (2 * c) := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hhalf : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  rw [hhalf, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ← ENNReal.ofReal_mul hc]
  congr 1; ring

/-- Extended `γ₂` upper bound on the symmetric low-rank unit sphere `symmRankSphere d r`
(`1 ≤ r ≤ d`). -/
theorem ennrealGamma_two_symmRankSphere_le {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    ennrealGamma 2 (symmRankSphere d r) (fun X Y ↦ ENNReal.ofReal ‖X - Y‖) ≤
      ENNReal.ofReal (90 * Real.sqrt ((r * d : ℝ))) := by
  classical
  have hd1 : 1 ≤ d := hr1.trans hrd
  obtain ⟨X₀, hX₀⟩ := symmRankSphere_nonempty hr1 hd1
  set M : ℕ := r * (d + 1)
  have hM_pos : 0 < M := Nat.mul_pos hr1 (Nat.succ_pos d)
  have hM_le : M ≤ 2 * (r * d) := by
    change r * (d + 1) ≤ 2 * (r * d)
    have : d + 1 ≤ 2 * d := by omega
    calc r * (d + 1) ≤ r * (2 * d) := Nat.mul_le_mul_left r this
      _ = 2 * (r * d) := by ring
  have hexK : ∃ k : ℕ, 2 * M ≤ 2 ^ k := ⟨2 * M, Nat.lt_two_pow_self.le⟩
  let K : ℕ := Nat.find hexK
  have hK_ge : 2 * M ≤ 2 ^ K := Nat.find_spec hexK
  have hK_pos : 1 ≤ K := by
    by_contra h; have hK0 : K = 0 := by omega
    rw [hK0] at hK_ge; omega
  have hK_pred_lt : 2 ^ (K - 1) < 2 * M :=
    lt_of_not_ge (Nat.find_min hexK (Nat.sub_lt hK_pos zero_lt_one))
  have hK_pow : 2 ^ K = 2 * 2 ^ (K - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hK_pos, pow_succ']
  have hK_pred_ge : M ≤ 2 ^ (K - 1) := by omega
  have hK_lt_4M : 2 ^ K < 4 * M := by omega
  have hsqrt_2K : (Real.sqrt 2) ^ K ≤ 3 * Real.sqrt (r * d : ℝ) := by
    have hsq : ((Real.sqrt 2) ^ K) ^ 2 ≤ (3 * Real.sqrt (r * d : ℝ)) ^ 2 := by
      rw [← pow_mul, mul_comm K 2, pow_mul, Real.sq_sqrt zero_le_two, mul_pow,
        Real.sq_sqrt (by positivity)]
      have hcast : (2 : ℝ) ^ K ≤ 8 * (r * d : ℝ) := by
        exact_mod_cast (hK_lt_4M.le.trans (by omega : 4 * M ≤ 8 * (r * d)))
      nlinarith [show (0 : ℝ) ≤ (r * d : ℝ) by positivity]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  let q : ℕ → ℕ := fun n ↦ 2 ^ (n - 1) / M
  have hq_ge_one : ∀ n, K ≤ n → 1 ≤ q n := fun n hn ↦
    Nat.div_pos (hK_pred_ge.trans (Nat.pow_le_pow_right (by decide) (by omega))) hM_pos
  let ε : ℕ → ℝ := fun n ↦ 6 / ((2 : ℝ) ^ (q n) - 1)
  have hε_pos : ∀ n, K ≤ n → 0 < ε n := fun n hn ↦ by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (q n) :=
      (by norm_num : (2 : ℝ) = (2 : ℝ) ^ 1).trans_le
        (pow_le_pow_right₀ (by norm_num) (hq_ge_one n hn))
    exact div_pos (by norm_num) (by linarith)
  have hcov : ∀ n (hn : K ≤ n), ∃ C : Finset (Matrix.SymmFrobenius (Fin d)),
      (C : Set (Matrix.SymmFrobenius (Fin d))) ⊆ symmRankSphere d r ∧
      Metric.IsCover (⟨ε n, (hε_pos n hn).le⟩ : ℝ≥0) (symmRankSphere d r)
        (C : Set (Matrix.SymmFrobenius (Fin d))) ∧
      C.card ≤ 2 ^ (2 ^ (n - 1)) := by
    intro n hn
    let ε_nn : ℝ≥0 := ⟨ε n, (hε_pos n hn).le⟩
    have hε_ne : ε_nn ≠ 0 := fun h0 ↦
      (hε_pos n hn).ne' (congrArg NNReal.toReal h0)
    obtain ⟨C, hC_sub, hC_cov, hC_card⟩ := exists_finset_isCover_symmRankSphere hrd hε_ne
    refine ⟨C, hC_sub, hC_cov, ?_⟩
    have hden : (2 : ℝ) ^ (q n) - 1 ≠ 0 := by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (q n) :=
        (by norm_num : (2 : ℝ) = (2 : ℝ) ^ 1).trans_le
          (pow_le_pow_right₀ (by norm_num) (hq_ge_one n hn))
      linarith
    have h1 : 1 + 6 / (ε_nn : ℝ) = (2 : ℝ) ^ (q n) := by
      change 1 + 6 / (6 / ((2 : ℝ) ^ (q n) - 1)) = (2 : ℝ) ^ (q n)
      field_simp [hden]; ring
    have hcard_real : (C.card : ℝ) ≤ ((2 ^ (2 ^ (n - 1)) : ℕ) : ℝ) := by
      calc (C.card : ℝ)
          ≤ (1 + 6 / (ε_nn : ℝ)) ^ M := hC_card
        _ = ((2 : ℝ) ^ (q n)) ^ M := by rw [h1]
        _ = (2 : ℝ) ^ (q n * M) := by rw [← pow_mul]
        _ ≤ (2 : ℝ) ^ (2 ^ (n - 1)) := pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self _ _)
        _ = ((2 ^ (2 ^ (n - 1)) : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast hcard_real
  let N : ℕ → Finset (Matrix.SymmFrobenius (Fin d)) :=
    fun n ↦ if hn : K ≤ n then (hcov n hn).choose else ∅
  have hS_adm : IsAdmissibleSeq (symmRankSphere d r) (nestedCoverSeq X₀ N) :=
    nestedCoverSeq_isAdmissibleSeq hX₀
      (fun n ↦ by
        dsimp only [N]; split_ifs with hn
        · exact (hcov _ hn).choose_spec.1
        · simp only [Finset.coe_empty, Set.empty_subset])
      (fun n ↦ by
        dsimp only [N]; split_ifs with hn
        · simpa using (hcov (n + 1) hn).choose_spec.2.2
        · simp)
  refine ennrealGamma_le_of_isAdmissibleSeq_le hS_adm fun X hX ↦ ?_
  have hsplit :
      (∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
          (⨅ Y ∈ nestedCoverSeq X₀ N n, ENNReal.ofReal ‖X - Y‖)) =
        (∑ n ∈ Finset.range K, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
          (⨅ Y ∈ nestedCoverSeq X₀ N n, ENNReal.ofReal ‖X - Y‖)) +
        ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((K + j : ℕ) : ℝ) / 2)) *
          (⨅ Y ∈ nestedCoverSeq X₀ N (K + j), ENNReal.ofReal ‖X - Y‖) := by
    have h := Summable.sum_add_tsum_nat_add' (k := K)
      (f := fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
        (⨅ Y ∈ nestedCoverSeq X₀ N n, ENNReal.ofReal ‖X - Y‖)) CompleteLattice.summable
    rw [← h]; congr 1
    exact tsum_congr fun j ↦ by simp [Nat.add_comm]
  have hhead :
      (∑ n ∈ Finset.range K, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
          (⨅ Y ∈ nestedCoverSeq X₀ N n, ENNReal.ofReal ‖X - Y‖)) ≤
        ENNReal.ofReal (18 * Real.sqrt (r * d : ℝ)) := by
    have hdist0 : ‖X - X₀‖ ≤ 2 :=
      (norm_sub_le X X₀).trans (by rw [hX.1, hX₀.1]; norm_num)
    have hterm : ∀ n ∈ Finset.range K,
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
            (⨅ Y ∈ nestedCoverSeq X₀ N n, ENNReal.ofReal ‖X - Y‖) ≤
          ENNReal.ofReal (2 * (Real.sqrt 2) ^ n) := fun n _ ↦ by
      calc ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
              (⨅ Y ∈ nestedCoverSeq X₀ N n, ENNReal.ofReal ‖X - Y‖)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) * ENNReal.ofReal ‖X - X₀‖ :=
            mul_le_mul_right (iInf₂_le X₀ (nestedCoverSeq_mem_zero X₀ N n)) _
        _ ≤ ENNReal.ofReal ((Real.sqrt 2) ^ n) * ENNReal.ofReal 2 := by
            rw [rpow_half_eq_sqrt_pow]
            exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hdist0) _
        _ = ENNReal.ofReal (2 * (Real.sqrt 2) ^ n) := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    have hgeom : ∑ n ∈ Finset.range K, 2 * (Real.sqrt 2) ^ n ≤ 18 * Real.sqrt (r * d : ℝ) := by
      have hs2_gt : (4 / 3 : ℝ) < Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
      have hs2_ne : Real.sqrt 2 ≠ 1 := by linarith
      rw [← Finset.mul_sum, geom_sum_eq hs2_ne]
      have hdiv : ((Real.sqrt 2) ^ K - 1) / (Real.sqrt 2 - 1) ≤ 3 * (Real.sqrt 2) ^ K := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [pow_nonneg (Real.sqrt_nonneg 2) K]
      nlinarith
    calc (∑ n ∈ Finset.range K, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
            (⨅ Y ∈ nestedCoverSeq X₀ N n, ENNReal.ofReal ‖X - Y‖))
        ≤ ∑ n ∈ Finset.range K, ENNReal.ofReal (2 * (Real.sqrt 2) ^ n) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (∑ n ∈ Finset.range K, 2 * (Real.sqrt 2) ^ n) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
      _ ≤ ENNReal.ofReal (18 * Real.sqrt (r * d : ℝ)) := ENNReal.ofReal_le_ofReal hgeom
  have htail :
      (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((K + j : ℕ) : ℝ) / 2)) *
          (⨅ Y ∈ nestedCoverSeq X₀ N (K + j), ENNReal.ofReal ‖X - Y‖)) ≤
        ENNReal.ofReal (72 * Real.sqrt (r * d : ℝ)) := by
    have hterm : ∀ j : ℕ,
        ENNReal.ofReal ((2 : ℝ) ^ (((K + j : ℕ) : ℝ) / 2)) *
            (⨅ Y ∈ nestedCoverSeq X₀ N (K + j), ENNReal.ofReal ‖X - Y‖) ≤
          ENNReal.ofReal (36 * Real.sqrt (r * d : ℝ)) * (ENNReal.ofReal (1 / 2 : ℝ)) ^ j := by
      intro j
      have hKj : K ≤ K + j := Nat.le_add_right K j
      have hcov_j := (hcov (K + j) hKj).choose_spec.2.1 hX
      obtain ⟨Y, hYN, hXY⟩ := hcov_j
      have hYS : Y ∈ nestedCoverSeq X₀ N (K + j) := by
        have hpos : 1 ≤ K + j := hK_pos.trans hKj
        have hYN' : Y ∈ N (K + j) := by simpa [N, hKj] using Finset.mem_coe.mp hYN
        rw [← Nat.sub_add_cancel hpos] at hYN' ⊢
        exact nestedCoverSeq_subset_succ X₀ N _ hYN'
      have hXY_le : ‖X - Y‖ ≤ ε (K + j) := by
        simp only [mem_ofPred_eq, eDist_eq_eNorm_sub] at hXY
        exact_mod_cast (ENNReal.coe_le_coe.mp hXY :
          ‖X - Y‖₊ ≤ (⟨ε (K + j), (hε_pos (K + j) hKj).le⟩ : ℝ≥0))
      have hq_ge : 2 ^ j ≤ q (K + j) := by
        refine (Nat.le_div_iff_mul_le hM_pos).mpr ?_
        have h1 : K + j - 1 = (K - 1) + j := by omega
        rw [h1, pow_add, mul_comm]
        exact Nat.mul_le_mul_right (2 ^ j) hK_pred_ge
      have hε_le : ε (K + j) ≤ 12 / (2 : ℝ) ^ (2 ^ j) := by
        dsimp only [ε]
        have hpow_ge : (2 : ℝ) ^ (2 ^ j) ≤ (2 : ℝ) ^ (q (K + j)) :=
          pow_le_pow_right₀ (by norm_num) hq_ge
        have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (q (K + j)) :=
          (by norm_num : (2 : ℝ) = (2 : ℝ) ^ 1).trans_le
            (pow_le_pow_right₀ (by norm_num) (hq_ge_one (K + j) hKj))
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith
      have hsqrt_j : (Real.sqrt 2) ^ j ≤ (2 : ℝ) ^ j :=
        pow_le_pow_left₀ (Real.sqrt_nonneg 2)
          (by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]) j
      have hprod : (2 : ℝ) ^ (((K + j : ℕ) : ℝ) / 2) * ‖X - Y‖ ≤
          36 * Real.sqrt (r * d : ℝ) * (1 / 2 : ℝ) ^ j := by
        rw [rpow_half_eq_sqrt_pow, pow_add]
        calc (Real.sqrt 2) ^ K * (Real.sqrt 2) ^ j * ‖X - Y‖
            ≤ (3 * Real.sqrt (r * d : ℝ) * (2 : ℝ) ^ j) * (12 / (2 : ℝ) ^ (2 ^ j)) :=
              mul_le_mul (mul_le_mul hsqrt_2K hsqrt_j (by positivity) (by positivity))
                (hXY_le.trans hε_le) (norm_nonneg _) (by positivity)
          _ = 36 * Real.sqrt (r * d : ℝ) * ((2 : ℝ) ^ j / (2 : ℝ) ^ (2 ^ j)) := by ring
          _ ≤ 36 * Real.sqrt (r * d : ℝ) * (1 / 2 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left (ratio_two_pow_le_half_pow j) (by positivity)
      rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      calc ENNReal.ofReal ((2 : ℝ) ^ (((K + j : ℕ) : ℝ) / 2)) *
              (⨅ Y' ∈ nestedCoverSeq X₀ N (K + j), ENNReal.ofReal ‖X - Y'‖)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (((K + j : ℕ) : ℝ) / 2)) * ENNReal.ofReal ‖X - Y‖ :=
            mul_le_mul_right (iInf₂_le Y hYS) _
        _ = ENNReal.ofReal ((2 : ℝ) ^ (((K + j : ℕ) : ℝ) / 2) * ‖X - Y‖) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (36 * Real.sqrt (r * d : ℝ) * (1 / 2 : ℝ) ^ j) :=
            ENNReal.ofReal_le_ofReal hprod
    calc (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((K + j : ℕ) : ℝ) / 2)) *
            (⨅ Y ∈ nestedCoverSeq X₀ N (K + j), ENNReal.ofReal ‖X - Y‖))
        ≤ ∑' j : ℕ,
            ENNReal.ofReal (36 * Real.sqrt (r * d : ℝ)) * (ENNReal.ofReal (1 / 2 : ℝ)) ^ j :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal (2 * (36 * Real.sqrt (r * d : ℝ))) :=
          tsum_ofReal_mul_half_pow (by positivity)
      _ = ENNReal.ofReal (72 * Real.sqrt (r * d : ℝ)) := by congr 1; ring
  rw [hsplit]
  calc _ ≤ ENNReal.ofReal (18 * Real.sqrt (r * d : ℝ)) +
            ENNReal.ofReal (72 * Real.sqrt (r * d : ℝ)) := add_le_add hhead htail
    _ = ENNReal.ofReal (90 * Real.sqrt (r * d : ℝ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Real-valued `γ₂` generic chaining bound on `symmRankSphere d r` (`1 ≤ r ≤ d`):
`gammaFunctional 2 (symmRankSphere d r) (fun X Y ↦ ‖X - Y‖) ≤ 90 * √(r * d)`. -/
theorem gammaFunctional_two_symmRankSphere_le {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d) :
    gammaFunctional 2 (symmRankSphere d r) (fun X Y ↦ ‖X - Y‖) ≤
      90 * Real.sqrt ((r * d : ℝ)) := by
  rw [gammaFunctional_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (ennrealGamma_two_symmRankSphere_le hr1 hrd)

end GammaTwoBound

/-! ### 4. GOE Symmetric Rank-RIP Without Logarithmic Overhead -/

section GOERankRIP

private lemma hasSymmRankRIP_iff_unit {d m r : ℕ} (B : Fin m → Matrix.SymmFrobenius (Fin d))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Matrix.HasSymmRankRIP (Matrix.SymmFrobenius.measurementOp m B) r δ ↔
      ∀ X ∈ symmRankSphere d r,
        |‖Matrix.SymmFrobenius.measurementOp m B X‖ ^ 2 - 1| ≤ δ := by
  rw [Matrix.hasSymmRankRIP_iff_abs_sub_le]
  refine ⟨fun h X hX ↦ by simpa [hX.1] using h.2 X hX.2, fun h ↦ ⟨hδ, fun X hXr ↦ ?_⟩⟩
  by_cases hX0 : X = 0
  · subst hX0; simp
  · have hXn : 0 < ‖X‖ := norm_pos_iff.mpr hX0
    let U : Matrix.SymmFrobenius (Fin d) := ‖X‖⁻¹ • X
    have hU1 : ‖U‖ = 1 := by simp [U, norm_smul, inv_mul_cancel₀ hXn.ne']
    have hUr : U.toMatrix.rank ≤ r := by
      have h1 : (‖X‖⁻¹ • X.toMatrix).rank ≤ X.toMatrix.rank := by
        rw [Matrix.rank, Matrix.rank]
        exact Submodule.finrank_mono fun y ⟨x, hx⟩ ↦ ⟨‖X‖⁻¹ • x, by simp [← hx]⟩
      simpa [U, map_smul] using h1.trans hXr
    have hU := h U ⟨hU1, hUr⟩
    have hscale : ‖Matrix.SymmFrobenius.measurementOp m B X‖ ^ 2 - ‖X‖ ^ 2 =
        ‖X‖ ^ 2 * (‖Matrix.SymmFrobenius.measurementOp m B U‖ ^ 2 - 1) := by
      simp only [U, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hXn.le), mul_pow,
        inv_pow]
      field_simp [hXn.ne']
    rw [hscale, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
    exact mul_le_mul_of_nonneg_right hU (sq_nonneg _)

private lemma measurableSet_symmRankRIP_event (m d r : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    MeasurableSet {B : Fin m → Matrix.SymmFrobenius (Fin d) |
      Matrix.symmRankIsometryConstant (Matrix.SymmFrobenius.measurementOp m B) r ≤ δ} := by
  have heq : {B : Fin m → Matrix.SymmFrobenius (Fin d) |
        Matrix.symmRankIsometryConstant (Matrix.SymmFrobenius.measurementOp m B) r ≤ δ} =
      ⋂ X ∈ symmRankSphere d r, {B : Fin m → Matrix.SymmFrobenius (Fin d) |
        |‖Matrix.SymmFrobenius.measurementOp m B X‖ ^ 2 - 1| ≤ δ} := by
    ext B
    simp only [mem_ofPred_eq, mem_iInter, Matrix.symmRankIsometryConstant_le_iff,
      hasSymmRankRIP_iff_unit B hδ]
  rw [heq]
  refine (isClosed_biInter fun X _ ↦ ?_).measurableSet
  have hcont_op : Continuous (fun B : Fin m → Matrix.SymmFrobenius (Fin d) ↦
      Matrix.SymmFrobenius.measurementOp m B X) := by
    have hfun : (fun B : Fin m → Matrix.SymmFrobenius (Fin d) ↦
        Matrix.SymmFrobenius.measurementOp m B X) =
        fun B ↦ WithLp.toLp 2 fun i : Fin m ↦ (1 / Real.sqrt (m : ℝ)) * ⟪B i, X⟫_ℝ :=
      funext fun B ↦ Matrix.SymmFrobenius.measurementOp_def m B X
    rw [hfun]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp <| continuous_pi fun i ↦
      continuous_const.mul ((continuous_apply i).inner (𝕜 := ℝ) continuous_const)
  exact isClosed_le (((hcont_op.norm.pow 2).sub continuous_const).abs) continuous_const

open scoped Matrix.Norms.L2Operator in
private lemma goe_symmRankRIP_prob_ge_of_pos_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d)
    {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)} (hA : IsGOEMeasurementModel P A)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm_bound : (10 : ℝ) ^ 20 * δ⁻¹ ^ 2 * ((r * d : ℝ) + Real.log (2 * ε⁻¹)) ≤ (m : ℝ)) :
    1 - ε ≤ P.real {ω | Matrix.symmRankIsometryConstant
      (Matrix.SymmFrobenius.measurementOp m (fun i ↦ A i ω)) r ≤ δ} := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hd1 : 1 ≤ d := hr1.trans hrd
  have hrd_ge1 : (1 : ℝ) ≤ (r * d : ℝ) := by
    have : 1 ≤ r * d := Nat.mul_pos hr1 hd1
    exact_mod_cast this
  have hL_pos : 0 < Real.log (2 * ε⁻¹) := by
    have h2 : (2 : ℝ) ≤ 2 * ε⁻¹ := by
      have : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
      linarith
    exact Real.log_pos (by linarith)
  have hδinv_ge1 : (1 : ℝ) ≤ δ⁻¹ ^ 2 := by
    have : (1 : ℝ) ≤ δ⁻¹ := (one_le_inv₀ hδ0).mpr hδ1
    nlinarith
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ δ⁻¹ ^ 2 * ((r * d : ℝ) + Real.log (2 * ε⁻¹)) := by nlinarith
    have h2 : (10 : ℝ) ^ 20 ≤ (m : ℝ) := by nlinarith
    linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 20 by norm_num]
  have hm_pos : 0 < m := Nat.cast_pos (α := ℝ).mp (by linarith)
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  set D : Set (Matrix.SymmFrobenius (Fin d)) := symmRankSphere d r
  set ℬ : Set (Matrix (Fin m) (Fin m × Matrix.UpperTriIdx d) ℝ) := symmBlockDiag m d '' D
  have hD_ne : D.Nonempty := symmRankSphere_nonempty hr1 hd1
  have hℬ_ne : ℬ.Nonempty := hD_ne.image _
  have hℬ_bdd : Bornology.IsBounded ℬ := by
    rw [Metric.isBounded_iff_subset_closedBall
      (0 : Matrix (Fin m) (Fin m × Matrix.UpperTriIdx d) ℝ)]
    refine ⟨1 / Real.sqrt (m : ℝ), ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa [hX.1] using l2_opNorm_symmBlockDiag_le m d X
  let μ : Measure (Fin m × Matrix.UpperTriIdx d → ℝ) :=
    Measure.pi fun _ : Fin m × Matrix.UpperTriIdx d ↦ gaussianReal 0 1
  -- Step 1: Transfer event probability from `P` to `μ` via `goeSampleMeasure m d`
  let S_B : Set (Fin m → Matrix.SymmFrobenius (Fin d)) :=
    {B | Matrix.symmRankIsometryConstant (Matrix.SymmFrobenius.measurementOp m B) r ≤ δ}
  have hSB_meas : MeasurableSet S_B := measurableSet_symmRankRIP_event m d r hδ0.le
  have hprob_eq : P.real ((fun ω i ↦ A i ω) ⁻¹' S_B) =
      μ.real {ξ : Fin m × Matrix.UpperTriIdx d → ℝ | matrixChaosSup ℬ ξ ≤ δ} := by
    have h1 : P.real ((fun ω i ↦ A i ω) ⁻¹' S_B) =
        (goeSampleMeasure m d).real (goeSampleMatrices m d ⁻¹' S_B) := by
      rw [measureReal_def, measureReal_def,
        ← Measure.map_apply_of_aemeasurable hA.hasLaw_pi.aemeasurable hSB_meas,
        hA.hasLaw_pi.map_eq,
        Measure.map_apply (Measurable.of_eval (measurable_goeSampleMatrices m d)) hSB_meas]
    have hpre : goeSampleMatrices m d ⁻¹' S_B =
        extractUpper m d ⁻¹' {ξ : Fin m × Matrix.UpperTriIdx d → ℝ | matrixChaosSup ℬ ξ ≤ δ} := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, S_B, Matrix.symmRankIsometryConstant_le_iff,
        hasSymmRankRIP_iff_unit _ hδ0.le, matrixChaosSup_le_iff hℬ_ne hℬ_bdd]
      constructor
      · rintro h _ ⟨X, hX, rfl⟩
        rw [toLp_symmBlockDiag_mulVec, matrixFrobNorm_symmBlockDiag hm_pos X, hX.1, one_pow]
        exact h X hX
      · intro h X hX
        have hV := h (symmBlockDiag m d X) ⟨X, hX, rfl⟩
        rwa [toLp_symmBlockDiag_mulVec, matrixFrobNorm_symmBlockDiag hm_pos X, hX.1, one_pow] at hV
    have hmeas_chaos : MeasurableSet {ξ : Fin m × Matrix.UpperTriIdx d →
      ℝ | matrixChaosSup ℬ ξ ≤ δ} :=
      measurableSet_le (measurable_matrixChaosSup hℬ_bdd) measurable_const
    rw [h1, hpre, measureReal_def, measureReal_def,
      (measurePreserving_extractUpper m d).measure_preimage hmeas_chaos.nullMeasurableSet]
  -- Step 2: Estimate `γ₂`, `dF`, `d₂`, `E`, `V`, `U` on `ℬ`
  set γ₂ := gammaFunctional 2 ℬ matrixOpDist
  set dF := matrixFrobRadius ℬ
  set d₂ := matrixOpRadius ℬ
  set E := γ₂ * (γ₂ + dF) + dF * d₂
  set V := d₂ * (γ₂ + dF)
  set U := d₂ ^ 2
  have hγ₂_nn : 0 ≤ γ₂ := gammaFunctional_nonneg _ _ _
  have hdF_le : dF ≤ 1 := (matrixFrobRadius_le_iff hℬ_ne hℬ_bdd).mpr fun _ ⟨X, hX, hEq⟩ ↦ by
    subst hEq; rw [matrixFrobNorm_symmBlockDiag hm_pos X, hX.1]
  have hdF_ge1 : 1 ≤ dF := by
    obtain ⟨X₀, hX₀⟩ := hD_ne
    have h := matrixFrobNorm_le_matrixFrobRadius hℬ_bdd ⟨X₀, hX₀, rfl⟩
    rwa [matrixFrobNorm_symmBlockDiag hm_pos X₀, hX₀.1] at h
  have hd₂_le : d₂ ≤ 1 / Real.sqrt (m : ℝ) :=
    (matrixOpRadius_le_iff hℬ_ne hℬ_bdd).mpr fun _ ⟨X, hX, hEq⟩ ↦ by
      subst hEq; simpa [hX.1] using l2_opNorm_symmBlockDiag_le m d X
  have hd₂_pos : 0 < d₂ := by
    obtain ⟨X₀, hX₀⟩ := hD_ne
    have hne : symmBlockDiag m d X₀ ≠ 0 := by
      intro h0
      have h1 := matrixFrobNorm_symmBlockDiag hm_pos X₀
      rw [h0, Matrix.matrixFrobNorm_zero, hX₀.1] at h1; norm_num at h1
    exact (norm_pos_iff.mpr hne).trans_le (l2_opNorm_le_matrixOpRadius hℬ_bdd ⟨X₀, hX₀, rfl⟩)
  have hV_pos : 0 < V := mul_pos hd₂_pos (by linarith)
  have hU_pos : 0 < U := sq_pos_of_pos hd₂_pos
  have hγ₂_le : γ₂ ≤ 90 * Real.sqrt ((r * d : ℝ) / (m : ℝ)) := by
    have hfin : ennrealGamma 2 D (fun X Y ↦ ENNReal.ofReal ‖X - Y‖) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ennrealGamma_two_symmRankSphere_le hr1 hrd)
    have hpush := gammaFunctional_two_matrixOpDist_image_le (f := symmBlockDiag m d)
      (L := 1 / Real.sqrt (m : ℝ)) (by positivity)
      (fun X _ Y _ ↦ by
        rw [← symmBlockDiag_sub]; exact l2_opNorm_symmBlockDiag_le m d (X - Y)) hfin
    refine hpush.trans ((mul_le_mul_of_nonneg_left
      (gammaFunctional_two_symmRankSphere_le hr1 hrd) (by positivity)).trans_eq ?_)
    rw [Real.sqrt_div (by positivity)]; ring
  -- Step 3: Verify threshold and tail exponent under `hm_bound`
  set s : ℝ := Real.sqrt ((r * d : ℝ) / (m : ℝ))
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_le : s ≤ δ / (10 : ℝ) ^ 10 := by
    have hsq : (r * d : ℝ) / (m : ℝ) ≤ (δ / (10 : ℝ) ^ 10) ^ 2 := by
      rw [div_le_iff₀ hm_real_pos, div_pow]
      have h1 : (10 : ℝ) ^ 20 * δ⁻¹ ^ 2 * (r * d : ℝ) ≤ (m : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ (10 : ℝ) ^ 20 * δ⁻¹ ^ 2 by positivity]
      have h2 : (r * d : ℝ) = (δ ^ 2 / ((10 : ℝ) ^ 10) ^ 2) *
          ((10 : ℝ) ^ 20 * δ⁻¹ ^ 2 * (r * d : ℝ)) := by
        field_simp [hδ0.ne']
      rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hd₂_le_s : d₂ ≤ s := by
    refine hd₂_le.trans ?_
    rw [show (1 / Real.sqrt (m : ℝ)) = Real.sqrt (1 / (m : ℝ)) by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hrd_ge1 hm_real_pos.le)
  have hE_le : 252000 * E ≤ δ / 2 := by
    have hs1 : s ≤ 1 := hs_le.trans (by linarith)
    have hγ₂_le' : γ₂ ≤ 90 * s := hγ₂_le
    have hE1 : E ≤ 90 * s * (90 * s + 1) + 1 * s := by
      dsimp only [E]
      have ha : γ₂ * (γ₂ + dF) ≤ 90 * s * (90 * s + 1) :=
        mul_le_mul hγ₂_le' (add_le_add hγ₂_le' hdF_le) (by linarith) (by positivity)
      have hb : dF * d₂ ≤ 1 * s := mul_le_mul hdF_le hd₂_le_s hd₂_pos.le zero_le_one
      linarith
    have hs_sq : s ^ 2 ≤ s := by nlinarith
    nlinarith
  have hL_div_m : Real.log (2 * ε⁻¹) / (m : ℝ) ≤ δ ^ 2 / (10 : ℝ) ^ 20 := by
    rw [div_le_iff₀ hm_real_pos]
    have h1 : (10 : ℝ) ^ 20 * δ⁻¹ ^ 2 * Real.log (2 * ε⁻¹) ≤ (m : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (10 : ℝ) ^ 20 * δ⁻¹ ^ 2 by positivity]
    have h2 : Real.log (2 * ε⁻¹) = (δ ^ 2 / (10 : ℝ) ^ 20) *
        ((10 : ℝ) ^ 20 * δ⁻¹ ^ 2 * Real.log (2 * ε⁻¹)) := by
      field_simp [hδ0.ne']
    rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
  set t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ0
  have hB1 : 5000000 * Real.log (2 * ε⁻¹) ≤ t ^ 2 / V ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hV_pos)]
    have hV_le : V ≤ 2 / Real.sqrt (m : ℝ) := by
      have h90s : 90 * s ≤ 1 := by linarith
      have hsum : γ₂ + dF ≤ 2 := by linarith
      exact (mul_le_mul hd₂_le hsum (by linarith) (by positivity)).trans_eq (by ring)
    have hV_sq : V ^ 2 ≤ 4 / (m : ℝ) :=
      (pow_le_pow_left₀ hV_pos.le hV_le 2).trans_eq (by
        rw [div_pow, Real.sq_sqrt hm_real_pos.le]; norm_num)
    calc 5000000 * Real.log (2 * ε⁻¹) * V ^ 2
        ≤ 5000000 * Real.log (2 * ε⁻¹) * (4 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hV_sq (by positivity)
      _ = 20000000 * (Real.log (2 * ε⁻¹) / (m : ℝ)) := by ring
      _ ≤ 20000000 * (δ ^ 2 / (10 : ℝ) ^ 20) :=
          mul_le_mul_of_nonneg_left hL_div_m (by positivity)
      _ ≤ t ^ 2 := by dsimp only [t]; nlinarith [sq_nonneg δ]
  have hB2 : 5000000 * Real.log (2 * ε⁻¹) ≤ t / U := by
    rw [le_div_iff₀ hU_pos]
    have hU_le : U ≤ 1 / (m : ℝ) :=
      (pow_le_pow_left₀ hd₂_pos.le hd₂_le 2).trans_eq (by
        rw [div_pow, one_pow, Real.sq_sqrt hm_real_pos.le])
    calc 5000000 * Real.log (2 * ε⁻¹) * U
        ≤ 5000000 * Real.log (2 * ε⁻¹) * (1 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hU_le (by positivity)
      _ = 5000000 * (Real.log (2 * ε⁻¹) / (m : ℝ)) := by ring
      _ ≤ 5000000 * (δ ^ 2 / (10 : ℝ) ^ 20) :=
          mul_le_mul_of_nonneg_left hL_div_m (by positivity)
      _ ≤ t := by dsimp only [t]; nlinarith
  -- Step 4: Apply KMR Gaussian chaos tail bound
  have htail : μ.real {ξ : Fin m × Matrix.UpperTriIdx d → ℝ | 252000 * E + t ≤ matrixChaosSup ℬ ξ} ≤
      2 * Real.exp (-(1 / 5000000 : ℝ) * min (t ^ 2 / V ^ 2) (t / U)) :=
    gaussianChaos_real_tail_le hℬ_bdd ht_pos
  have hexp_le : 2 * Real.exp (-(1 / 5000000 : ℝ) * min (t ^ 2 / V ^ 2) (t / U)) ≤ ε := by
    have hmin : Real.log (2 * ε⁻¹) ≤ (1 / 5000000 : ℝ) * min (t ^ 2 / V ^ 2) (t / U) := by
      have := le_min hB1 hB2; linarith
    calc 2 * Real.exp (-(1 / 5000000 : ℝ) * min (t ^ 2 / V ^ 2) (t / U))
        ≤ 2 * Real.exp (-Real.log (2 * ε⁻¹)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
      _ = ε := by
          rw [Real.exp_neg, Real.exp_log (by positivity), mul_inv, inv_inv]
          field_simp
  have hbad_le : μ.real {ξ : Fin m × Matrix.UpperTriIdx d → ℝ | δ < matrixChaosSup ℬ ξ} ≤ ε :=
    (measureReal_mono fun ξ hξ ↦ by
      simp only [mem_ofPred_eq] at hξ ⊢; dsimp only [t] at hE_le ⊢; linarith).trans
      (htail.trans hexp_le)
  have hcompl : μ.real {ξ : Fin m × Matrix.UpperTriIdx d → ℝ | matrixChaosSup ℬ ξ ≤ δ} =
      1 - μ.real {ξ : Fin m × Matrix.UpperTriIdx d → ℝ | δ < matrixChaosSup ℬ ξ} := by
    have hset : {ξ : Fin m × Matrix.UpperTriIdx d → ℝ | matrixChaosSup ℬ ξ ≤ δ} =
        {ξ : Fin m × Matrix.UpperTriIdx d → ℝ | δ < matrixChaosSup ℬ ξ}ᶜ := by
      ext ξ; simp [not_lt]
    rw [hset, probReal_compl_eq_one_sub
      (measurableSet_lt measurable_const (measurable_matrixChaosSup hℬ_bdd))]
  change 1 - ε ≤ P.real ((fun ω i ↦ A i ω) ⁻¹' S_B)
  rw [hprob_eq, hcompl]
  linarith

/-- **GOE Symmetric Rank-RIP (without `log(1/δ)` factor)**: there exists a universal constant
`C > 0` such that for any `IsGOEMeasurementModel P A`, any `δ, ε ∈ (0, 1]`, and any rank `r`
and dimension `d`, if `C * δ⁻¹ ^ 2 * (r * d + log (2 * ε⁻¹)) ≤ m`, then the symmetric rank-`r`
restricted isometry constant of `measurementOp m (fun i ↦ A i ω)` is at most `δ` with
probability at least `1 - ε`. -/
theorem exists_goe_symmRankRIP_prob_ge :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {m d r : ℕ} {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)},
      IsGOEMeasurementModel P A →
      ∀ {δ ε : ℝ}, 0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 →
      C * δ⁻¹ ^ 2 * ((r * d : ℝ) + Real.log (2 * ε⁻¹)) ≤ (m : ℝ) →
      1 - ε ≤ P.real {ω | Matrix.symmRankIsometryConstant
        (Matrix.SymmFrobenius.measurementOp m (fun i ↦ A i ω)) r ≤ δ} := by
  refine ⟨(10 : ℝ) ^ 20, by positivity, ?_⟩
  intro Ω _ P m d r A hA δ ε hδ0 hδ1 hε0 hε1 hm
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  by_cases hr0 : r = 0
  · subst hr0
    have huniv : {ω | Matrix.symmRankIsometryConstant
        (Matrix.SymmFrobenius.measurementOp m (fun i ↦ A i ω)) 0 ≤ δ} = Set.univ := by
      ext ω; simp [hδ0.le]
    rw [huniv, probReal_univ]; linarith
  by_cases hd0 : d = 0
  · subst hd0
    have huniv : {ω | Matrix.symmRankIsometryConstant
        (Matrix.SymmFrobenius.measurementOp m (fun i ↦ A i ω)) r ≤ δ} = Set.univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true, Matrix.symmRankIsometryConstant_le_iff,
        Matrix.hasSymmRankRIP_iff]
      exact ⟨hδ0.le, fun X _ ↦ by
        have hX0 : X = 0 := Subsingleton.elim X 0
        simp [hX0]⟩
    rw [huniv, probReal_univ]; linarith
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  set r' : ℕ := min r d
  have hr'1 : 1 ≤ r' := le_min hr1 hd1
  have hr'd : r' ≤ d := min_le_right r d
  have hm' : (10 : ℝ) ^ 20 * δ⁻¹ ^ 2 * ((r' * d : ℝ) + Real.log (2 * ε⁻¹)) ≤ (m : ℝ) := by
    have hrr' : (r' * d : ℝ) ≤ (r * d : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right d (min_le_left r d)
    nlinarith [show (0 : ℝ) ≤ (10 : ℝ) ^ 20 * δ⁻¹ ^ 2 by positivity]
  have hset : {ω | Matrix.symmRankIsometryConstant
        (Matrix.SymmFrobenius.measurementOp m (fun i ↦ A i ω)) r ≤ δ} =
      {ω | Matrix.symmRankIsometryConstant
        (Matrix.SymmFrobenius.measurementOp m (fun i ↦ A i ω)) r' ≤ δ} := by
    ext ω
    simp only [mem_ofPred_eq, Matrix.symmRankIsometryConstant_le_iff]
    simpa [r', Fintype.card_fin] using
      Matrix.hasSymmRankRIP_min_iff (Matrix.SymmFrobenius.measurementOp m (fun i ↦ A i ω)) r δ
  rw [hset]
  exact goe_symmRankRIP_prob_ge_of_pos_le hr'1 hr'd hA hδ0 hδ1 hε0 hε1 hm'

/-- `Matrix.HasSymmRankRIP` formulation of `ProbabilityTheory.exists_goe_symmRankRIP_prob_ge`. -/
theorem exists_goe_hasSymmRankRIP_prob_ge :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {m d r : ℕ} {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)},
      IsGOEMeasurementModel P A →
      ∀ {δ ε : ℝ}, 0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 →
      C * δ⁻¹ ^ 2 * ((r * d : ℝ) + Real.log (2 * ε⁻¹)) ≤ (m : ℝ) →
      1 - ε ≤ P.real {ω | Matrix.HasSymmRankRIP
        (Matrix.SymmFrobenius.measurementOp m (fun i ↦ A i ω)) r δ} := by
  obtain ⟨C, hC, h⟩ := exists_goe_symmRankRIP_prob_ge
  refine ⟨C, hC, ?_⟩
  intro Ω _ P m d r A hA δ ε hδ0 hδ1 hε0 hε1 hm
  simpa only [Matrix.symmRankIsometryConstant_le_iff] using h hA hδ0 hδ1 hε0 hε1 hm

/-- High-probability (`1 - exp(-d)`) specialization of `exists_goe_symmRankRIP_prob_ge` for
`1 ≤ r` and `1 ≤ d`: `C * δ⁻¹ ^ 2 * (r * d) ≤ m` suffices for symmetric rank-`r` RIP with
constant `δ` and probability at least `1 - exp(-d)`. -/
theorem exists_goe_symmRankRIP_exp_neg_prob_ge :
    ∃ C > (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {m d r : ℕ} (_ : 1 ≤ r) (_ : 1 ≤ d)
      {A : Fin m → Ω → Matrix.SymmFrobenius (Fin d)},
      IsGOEMeasurementModel P A →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      C * δ⁻¹ ^ 2 * (r * d : ℝ) ≤ (m : ℝ) →
      1 - Real.exp (-(d : ℝ)) ≤ P.real {ω | Matrix.symmRankIsometryConstant
        (Matrix.SymmFrobenius.measurementOp m (fun i ↦ A i ω)) r ≤ δ} := by
  obtain ⟨C, hC, h⟩ := exists_goe_symmRankRIP_prob_ge
  refine ⟨3 * C, by positivity, ?_⟩
  intro Ω _ P m d r hr1 hd1 A hA δ hδ0 hδ1 hm
  set ε : ℝ := Real.exp (-(d : ℝ))
  have hε0 : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg d))
  have hlog : Real.log (2 * ε⁻¹) ≤ 2 * (r * d : ℝ) := by
    rw [Real.log_mul two_ne_zero (inv_ne_zero hε0.ne'), Real.log_inv, Real.log_exp, neg_neg]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    nlinarith
  have hm' : C * δ⁻¹ ^ 2 * ((r * d : ℝ) + Real.log (2 * ε⁻¹)) ≤ (m : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ C * δ⁻¹ ^ 2 by positivity]
  exact h hA hδ0 hδ1 hε0 hε1 hm'

end GOERankRIP

/-! ### 5. Concrete `Fin 2` Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `Fin 2`, `r = 1` witness showing `symmRankSphere 2 1` is nonempty and its `γ₂`
chaining functional obeys the explicit `90 * √2` bound. -/
theorem symmRankSphere_finTwo_witness :
    (symmRankSphere 2 1).Nonempty ∧
      gammaFunctional 2 (symmRankSphere 2 1) (fun X Y ↦ ‖X - Y‖) ≤ 90 * Real.sqrt 2 := by
  refine ⟨symmRankSphere_nonempty le_rfl (by decide), ?_⟩
  simpa using gammaFunctional_two_symmRankSphere_le (d := 2) (r := 1) le_rfl (by decide)

end Witnesses

end ProbabilityTheory

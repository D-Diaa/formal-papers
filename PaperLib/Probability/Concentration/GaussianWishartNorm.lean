module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import PaperLib.Probability.Concentration.SubGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Gaussian and Wishart Random Matrix Operator-Norm Concentration

This module establishes non-asymptotic Euclidean ($\ell^2$) operator-norm tail bounds, odd
truncation symmetry, and second-moment / Cauchy–Schwarz truncation estimates for real Gaussian and
centered Wishart random matrices:

1. **Gaussian Random Matrix Operator-Norm & Orthogonal Projection Tails**:
   `ProbabilityTheory.gaussianMatrix_mul_isOrthonormalCols_opNorm_tail` and
   `ProbabilityTheory.gaussianMatrix_opNorm_tail` (via `1 / 4`-nets on `S^{m-1} × S^{r-1}` and
   sub-Gaussian bilinear concentration), together with
   `ProbabilityTheory.integral_indicator_norm_gt_eq_zero_of_odd_gaussian` (vanishing tail
   truncation expectation for linear images of centered Gaussian matrices by negation symmetry).
2. **Centered Wishart Operator-Norm Concentration & Truncation Expectation**:
   `ProbabilityTheory.wishart_sub_identity_opNorm_tail` and
   `ProbabilityTheory.wishart_sub_identity_opNorm_lt_tail` (via `1 / 4`-net on `S^{m-1}` of size
   `≤ 9 ^ m` and `χ²_1` sub-gamma cumulant summation),
   `ProbabilityTheory.integral_norm_wishart_sub_identity_sq_le` (exact `m * (m + 1) * n * σ ^ 4`
   Frobenius / operator-norm second-moment bound), and
   `ProbabilityTheory.wishart_truncated_norm_integral_le` (Cauchy–Schwarz tail integral bound).
3. **Concrete `2 × 3` Gaussian and Wishart Witnesses**:
   `ProbabilityTheory.gaussianMatrix_opNorm_tail_witness_two_three` and
   `ProbabilityTheory.wishart_sub_identity_witness_two_three` instantiate the canonical `2 × 3`
   standard Gaussian product space under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.gaussianMatrix_mul_isOrthonormalCols_opNorm_tail`,
  `ProbabilityTheory.gaussianMatrix_opNorm_tail`,
  `ProbabilityTheory.integral_indicator_norm_gt_eq_zero_of_odd_gaussian`
* `ProbabilityTheory.wishart_sub_identity_opNorm_tail`,
  `ProbabilityTheory.wishart_sub_identity_opNorm_lt_tail`,
  `ProbabilityTheory.integral_norm_wishart_sub_identity_sq_le`,
  `ProbabilityTheory.wishart_truncated_norm_integral_le`
* `ProbabilityTheory.gaussianMatrix_opNorm_tail_witness_two_three`,
  `ProbabilityTheory.wishart_sub_identity_witness_two_three`

## Source correspondence

* R. Vershynin (2018), *High-Dimensional Probability*, Cambridge University Press, §§4.4, 4.6.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set WithLp
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Gaussian Random Matrix Operator-Norm and Orthogonal Projection Tails -/

section GaussianHelpers

private lemma continuous_mul_transpose_self (m n : Type*) [Fintype n] :
    Continuous (fun A : Matrix m n ℝ ↦ A * Aᵀ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]; fun_prop

private lemma l2_opNorm_sq_le_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 ≤ ∑ i : m, ∑ j : n, A i j ^ 2 := by
  classical
  have hS : 0 ≤ ∑ i : m, ∑ j : n, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : ‖A‖ ≤ Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2) := by
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
    rw [mul_pow, Real.sq_sqrt hS, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)
  exact (pow_le_pow_left₀ (norm_nonneg A) hle 2).trans_eq (Real.sq_sqrt hS)

private lemma hasSubgaussianMGF_of_hasLaw_gaussianReal_var {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) μ) :
    HasSubgaussianMGF X v μ := by
  refine (HasSubgaussianMGF.id_map_iff hX.aemeasurable).mp ?_
  rw [hX.map_eq]
  exact ⟨fun t ↦ by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := v) t,
    fun t ↦ by simp [mgf_id_gaussianReal]⟩

private lemma hasTwoSidedSubGammaMGF_sq_sub_one_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) :
    HasTwoSidedSubGammaMGF (fun ω ↦ Z ω ^ 2 - 1) 2 2 P := by
  have hsq : HasLaw (fun ω ↦ Z ω ^ 2) (TauCeti.Probability.chiSquaredMeasure 1) P := by
    simpa [Function.comp_def] using
      (HasLaw.mk (by fun_prop) TauCeti.Probability.gaussianReal_map_sq).comp hZ
  exact (show HasTwoSidedSubGammaMGF (fun x : ℝ ↦ x - 1) 2 2 (P.map (fun ω ↦ Z ω ^ 2)) by
    rw [hsq.map_eq]; simpa using hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure 1).of_map
    hsq.aemeasurable

private lemma memLp_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) μ) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp X p μ := by
  have hid : MemLp id p (gaussianReal 0 v) := memLp_id_gaussianReal' p hp
  rw [← hX.map_eq] at hid; exact hid.comp_of_map hX.aemeasurable

private lemma net_card_mul_exp_le (m r : ℕ) {t a b : ℝ}
    (ha : a ≤ 9 ^ r) (hb : b ≤ 9 ^ m) (hb0 : 0 ≤ b) (ht : 0 ≤ t) :
    a * b * Real.exp (-(4 * (Real.sqrt m + Real.sqrt r + t) ^ 2)) ≤ Real.exp (-(t ^ 2)) := by
  have h9 : (9 : ℝ) ≤ Real.exp 3 := by
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]; exact (by norm_num : (9 : ℝ) ≤ 2.7 ^ 3).trans (pow_le_pow_left₀ (by norm_num) he 3)
  have hpow (k : ℕ) : (9 : ℝ) ^ k ≤ Real.exp (3 * k) :=
    (pow_le_pow_left₀ (by norm_num) h9 k).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hsq : (m : ℝ) + r + t ^ 2 ≤ (Real.sqrt m + Real.sqrt r + t) ^ 2 := by
    nlinarith [Real.sq_sqrt hm0, Real.sq_sqrt hr0,
      mul_nonneg (Real.sqrt_nonneg (m : ℝ)) (Real.sqrt_nonneg (r : ℝ)),
      mul_nonneg (Real.sqrt_nonneg (m : ℝ)) ht, mul_nonneg (Real.sqrt_nonneg (r : ℝ)) ht]
  calc a * b * Real.exp (-(4 * (Real.sqrt m + Real.sqrt r + t) ^ 2))
      ≤ Real.exp (3 * r) * Real.exp (3 * m) *
          Real.exp (-(4 * (Real.sqrt m + Real.sqrt r + t) ^ 2)) :=
        mul_le_mul (mul_le_mul (ha.trans (hpow r)) (hb.trans (hpow m)) hb0 (by positivity))
          le_rfl (Real.exp_nonneg _) (by positivity)
    _ = Real.exp (3 * r + 3 * m - 4 * (Real.sqrt m + Real.sqrt r + t) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(t ^ 2)) := Real.exp_le_exp.2 (by nlinarith)

private def mulVecBilinear {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    (A : Matrix m n ℝ) (V : Matrix n r ℝ) (x : EuclideanSpace ℝ r) (y : EuclideanSpace ℝ m) : ℝ :=
  ∑ p : m × n, (y.ofLp p.1 * (V.toEuclideanLin x).ofLp p.2) * A p.1 p.2

private lemma inner_toEuclideanLin_mul_eq_mulVecBilinear {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq r] (A : Matrix m n ℝ) (V : Matrix n r ℝ)
    (x : EuclideanSpace ℝ r) (y : EuclideanSpace ℝ m) :
    Inner.inner ℝ y ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A * V))) x) =
      mulVecBilinear A V x y := by
  rw [real_inner_comm]
  simp only [mulVecBilinear, Fintype.sum_prod_type, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, PiLp.inner_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma ae_matrix_eq_zero_of_hasLaw_zero {Ω m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Finite m] [Finite n] {E : Ω → Matrix m n ℝ}
    (hE : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 0) μ) :
    ∀ᵐ ω ∂μ, E ω = 0 := by
  have hentries : ∀ᵐ ω ∂μ, ∀ i j, E ω i j = 0 :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
      (hasSubgaussianMGF_of_hasLaw_gaussianReal_var (hE i j)).ae_eq_zero_of_hasSubgaussianMGF_zero
  filter_upwards [hentries] with ω hω; ext i j; exact hω i j

end GaussianHelpers

/-- **Gaussian Random Matrix Orthogonal-Projection Tail**: if `E : Ω → Matrix (Fin m) (Fin n) ℝ`
has independent centered Gaussian entries with variance `v = σ ^ 2` (`σ ≥ 0`) and
`V : Matrix (Fin n) (Fin r) ℝ` has orthonormal columns (`Vᵀ * V = 1`), then for every `t ≥ 0`,
`μ.real {ω | 8 * σ * (Real.sqrt m + Real.sqrt r + t) < ‖E ω * V‖} ≤ 2 * Real.exp (-t ^ 2)`. -/
theorem gaussianMatrix_mul_isOrthonormalCols_opNorm_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m n r : ℕ}
    {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hE_ind : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    {v : ℝ≥0} (hE_law : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    {σ : ℝ} (hσ : 0 ≤ σ) (hv : (v : ℝ) = σ ^ 2)
    (V : Matrix (Fin n) (Fin r) ℝ) (hV : Vᵀ * V = 1) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * σ * (Real.sqrt m + Real.sqrt r + t) < ‖E ω * V‖} ≤
      2 * Real.exp (-t ^ 2) := by
  classical
  rcases hσ.eq_or_lt with rfl | hσpos
  · have hv0 : v = 0 := NNReal.coe_eq_zero.mp (by simpa using hv)
    subst hv0
    have hzero := ae_matrix_eq_zero_of_hasLaw_zero hE_law
    have hnull : μ {ω | 0 < ‖E ω * V‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [hzero] with ω hω; simp [hω]
    simp only [mul_zero, zero_mul, Measure.real, hnull, ENNReal.toReal_zero]; positivity
  · have hsub_entry : ∀ i j, HasSubgaussianMGF (fun ω ↦ E ω i j) v μ := fun i j ↦
      hasSubgaussianMGF_of_hasLaw_gaussianReal_var (hE_law i j)
    let s : ℝ := Real.sqrt m + Real.sqrt r + t
    have hs : 0 ≤ s := by dsimp [s]; positivity
    obtain ⟨N, hNs, hNcover, hNc⟩ :=
      TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin r))
        (η := (1 / 4 : ℝ≥0)) (by norm_num)
    obtain ⟨M_net, hMs, hMcover, hMc⟩ :=
      TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin m))
        (η := (1 / 4 : ℝ≥0)) (by norm_num)
    have hNc' : (N.card : ℝ) ≤ 9 ^ r := by norm_num at hNc; exact hNc
    have hMc' : (M_net.card : ℝ) ≤ 9 ^ m := by norm_num at hMc; exact hMc
    have hV_orth : V.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hV
    have htail : ∀ x ∈ N, ∀ y ∈ M_net,
        μ.real {ω | 4 * σ * s ≤ |mulVecBilinear (E ω) V x y|} ≤ 2 * Real.exp (-(4 * s ^ 2)) := by
      intro x hx y hy
      have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp (hNs hx)
      have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp (hMs hy)
      have hVx1 : ‖V.toEuclideanLin x‖ = 1 := (hV_orth.norm_toEuclideanLin x).trans hx1
      have hxs : ∑ j : Fin n, (V.toEuclideanLin x).ofLp j ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hVx1, one_pow]
      have hys : ∑ i : Fin m, y.ofLp i ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hy1, one_pow]
      let c : Fin m × Fin n → ℝ≥0 := fun p ↦
        NNReal.mk ((y.ofLp p.1 * (V.toEuclideanLin x).ofLp p.2) ^ 2) (sq_nonneg _) * v
      have hind : iIndepFun (fun (p : Fin m × Fin n) ω ↦
          (y.ofLp p.1 * (V.toEuclideanLin x).ofLp p.2) * E ω p.1 p.2) μ :=
        hE_ind.comp (fun p a ↦ (y.ofLp p.1 * (V.toEuclideanLin x).ofLp p.2) * a)
          (fun _ ↦ measurable_const.mul measurable_id)
      have hsub : ∀ p ∈ (Finset.univ : Finset (Fin m × Fin n)),
          HasSubgaussianMGF (fun ω ↦
            (y.ofLp p.1 * (V.toEuclideanLin x).ofLp p.2) * E ω p.1 p.2) (c p) μ := fun p _ ↦ by
        simpa only [c, NNReal.mk] using (hsub_entry p.1 p.2).const_mul _
      have hc : ∑ p, c p = v := by
        apply NNReal.coe_injective
        simp only [NNReal.coe_sum, c, NNReal.coe_mul, NNReal.coe_mk]
        rw [← Finset.sum_mul]; simp_rw [mul_pow, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
        rw [hxs, hys, one_mul, one_mul]
      have hsum : HasSubgaussianMGF (fun ω ↦ mulVecBilinear (E ω) V x y) v μ := by
        simpa only [hc, mulVecBilinear] using HasSubgaussianMGF.sum_of_iIndepFun hind hsub
      have hu : 0 ≤ 4 * σ * s := by positivity
      have hright := hsum.measure_ge_le hu
      have hleft := hsum.neg.measure_ge_le hu
      have hexp : Real.exp (-(4 * σ * s) ^ 2 / (2 * (v : ℝ))) = Real.exp (-(8 * s ^ 2)) := by
        rw [hv]; congr 1; field_simp [ne_of_gt hσpos]; ring
      rw [hexp] at hright hleft
      have hsplit : {ω | 4 * σ * s ≤ |mulVecBilinear (E ω) V x y|} =
          {ω | 4 * σ * s ≤ mulVecBilinear (E ω) V x y} ∪
            {ω | 4 * σ * s ≤ -mulVecBilinear (E ω) V x y} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
      rw [hsplit]
      refine (measureReal_union_le _ _).trans ((add_le_add hright hleft).trans ?_)
      have he : Real.exp (-(8 * s ^ 2)) ≤ Real.exp (-(4 * s ^ 2)) :=
        Real.exp_le_exp.2 (by nlinarith [sq_nonneg s])
      linarith
    have hbad : {ω | 8 * σ * s < ‖E ω * V‖} ⊆
        ⋃ x ∈ N, ⋃ y ∈ M_net, {ω | 4 * σ * s ≤ |mulVecBilinear (E ω) V x y|} := by
      intro ω hω; by_contra hcon
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
      let opE := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (E ω * V))
      have hbound := opE.opNorm_le_of_isCover_sphere (η := (1 / 4 : ℝ≥0)) (by norm_num)
        (by positivity : 0 ≤ 4 * σ * s) (hMs.trans Metric.sphere_subset_closedBall)
        (fun x hx y hy ↦ by
          rw [inner_toEuclideanLin_mul_eq_mulVecBilinear]; exact (hcon x hx y hy).le)
        hNcover hMcover
      have hfactor : (1 - 2 * ((1 / 4 : ℝ≥0) : ℝ))⁻¹ = 2 := by norm_num
      rw [hfactor] at hbound
      have hnorm : ‖E ω * V‖ ≤ 8 * σ * s := by
        rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]; linarith
      exact (not_lt_of_ge hnorm) hω
    calc μ.real {ω | 8 * σ * s < ‖E ω * V‖}
        ≤ μ.real (⋃ x ∈ N, ⋃ y ∈ M_net, {ω | 4 * σ * s ≤ |mulVecBilinear (E ω) V x y|}) :=
          measureReal_mono hbad (measure_ne_top μ _)
      _ ≤ ∑ x ∈ N, μ.real (⋃ y ∈ M_net, {ω | 4 * σ * s ≤ |mulVecBilinear (E ω) V x y|}) :=
          measureReal_biUnion_finset_le N
            fun x ↦ ⋃ y ∈ M_net, {ω | 4 * σ * s ≤ |mulVecBilinear (E ω) V x y|}
      _ ≤ ∑ x ∈ N, ∑ y ∈ M_net, μ.real {ω | 4 * σ * s ≤ |mulVecBilinear (E ω) V x y|} :=
          Finset.sum_le_sum fun x _ ↦
            measureReal_biUnion_finset_le M_net
              fun y ↦ {ω | 4 * σ * s ≤ |mulVecBilinear (E ω) V x y|}
      _ ≤ ∑ _x ∈ N, ∑ _y ∈ M_net, 2 * Real.exp (-(4 * s ^ 2)) :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ htail x hx y hy
      _ = 2 * ((N.card : ℝ) * M_net.card * Real.exp (-(4 * s ^ 2))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * Real.exp (-t ^ 2) :=
          mul_le_mul_of_nonneg_left
            (net_card_mul_exp_le m r hNc' hMc' (Nat.cast_nonneg M_net.card) ht) (by norm_num)

/-- **Gaussian Random Matrix Operator-Norm Tail**: if `E : Ω → Matrix (Fin m) (Fin n) ℝ` has
independent centered Gaussian entries with variance `v = σ ^ 2` (`σ ≥ 0`), then for every `t ≥ 0`,
`μ.real {ω | 8 * σ * (Real.sqrt m + Real.sqrt n + t) < ‖E ω‖} ≤ 2 * Real.exp (-t ^ 2)`. -/
theorem gaussianMatrix_opNorm_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hE_ind : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    {v : ℝ≥0} (hE_law : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    {σ : ℝ} (hσ : 0 ≤ σ) (hv : (v : ℝ) = σ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 8 * σ * (Real.sqrt m + Real.sqrt n + t) < ‖E ω‖} ≤
      2 * Real.exp (-t ^ 2) := by
  simpa only [Matrix.mul_one] using
    gaussianMatrix_mul_isOrthonormalCols_opNorm_tail hE_ind hE_law hσ hv
      (1 : Matrix (Fin n) (Fin n) ℝ) (by simp) ht

/-- **Vanishing Truncation Bias for Linear Images of Centered Gaussian Matrices**: for any linear
map `L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ` and any truncation threshold
`M : ℝ`, the restricted expectation `∫ ω in {ω | M < ‖L (E ω)‖}, L (E ω) ∂μ` vanishes by entrywise
negation symmetry `E ↦ -E`. -/
theorem integral_indicator_norm_gt_eq_zero_of_odd_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n p q : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hE_ind : iIndepFun (fun idx : Fin m × Fin n ↦ fun ω ↦ E ω idx.1 idx.2) μ)
    {v : ℝ≥0} (hE_law : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin p) (Fin q) ℝ) (M : ℝ) :
    ∫ ω in {ω | M < ‖L (E ω)‖}, L (E ω) ∂μ = 0 := by
  let Φ : (Fin m × Fin n → ℝ) ≃ᵐ Matrix (Fin m) (Fin n) ℝ :=
    { toFun := fun g i j ↦ g (i, j), invFun := fun A idx ↦ A idx.1 idx.2
      left_inv := fun g ↦ by ext ⟨i, j⟩; rfl
      right_inv := fun A ↦ by ext i j; rfl
      measurable_toFun := measurable_pi_iff.mpr fun i ↦
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (i, j)
      measurable_invFun := measurable_pi_iff.mpr fun idx ↦
        (measurable_pi_apply idx.2).comp (measurable_pi_apply idx.1) }
  have hE_pi := hE_ind.hasLaw_pi fun idx : Fin m × Fin n ↦ hE_law idx.1 idx.2
  have hnegE_pi : HasLaw (fun ω (idx : Fin m × Fin n) ↦ (-E ω) idx.1 idx.2)
      (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 v) μ := by
    simpa [Pi.neg_apply] using hE_ind.hasLaw_pi_mul_gaussianReal_of_abs_eq_one
      (fun idx ↦ hE_law idx.1 idx.2) (η := fun _ ↦ (-1 : ℝ)) (fun _ ↦ by norm_num)
  have hmap_eq : μ.map E = μ.map (fun ω ↦ -E ω) := by
    have h1 : μ.map E = (μ.map (fun ω (idx : Fin m × Fin n) ↦ E ω idx.1 idx.2)).map Φ := by
      rw [AEMeasurable.map_map_of_aemeasurable Φ.measurable.aemeasurable hE_pi.aemeasurable]; rfl
    have h2 : μ.map (fun ω ↦ -E ω) =
        (μ.map (fun ω (idx : Fin m × Fin n) ↦ (-E ω) idx.1 idx.2)).map Φ := by
      rw [AEMeasurable.map_map_of_aemeasurable Φ.measurable.aemeasurable hnegE_pi.aemeasurable]; rfl
    rw [h1, h2, hE_pi.map_eq, hnegE_pi.map_eq]
  have hL_cont : Continuous L := L.continuous_of_finiteDimensional
  let f : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin p) (Fin q) ℝ :=
    fun X ↦ if M < ‖L X‖ then L X else 0
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_const (continuous_norm.comp hL_cont).measurable)
      hL_cont.measurable measurable_const
  have hf_odd (X : Matrix (Fin m) (Fin n) ℝ) : f (-X) = -f X := by
    simp only [f, map_neg, norm_neg]; split_ifs <;> simp
  have hE_meas : AEMeasurable E μ :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ (hE_law i j).aemeasurable
  have hnegE_meas : AEMeasurable (fun ω ↦ -E ω) μ :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ (hE_law i j).aemeasurable.neg
  have hI_eq : ∫ ω, f (E ω) ∂μ = -∫ ω, f (E ω) ∂μ := by
    calc ∫ ω, f (E ω) ∂μ
        = ∫ X, f X ∂(μ.map E) := (integral_map hE_meas hf_meas.aestronglyMeasurable).symm
      _ = ∫ X, f X ∂(μ.map (fun ω ↦ -E ω)) := by rw [hmap_eq]
      _ = ∫ ω, f (-E ω) ∂μ := integral_map hnegE_meas hf_meas.aestronglyMeasurable
      _ = ∫ ω, -f (E ω) ∂μ := by simp_rw [hf_odd]
      _ = -∫ ω, f (E ω) ∂μ := integral_neg _
  have hI_zero : ∫ ω, f (E ω) ∂μ = 0 := by
    have h2 : (2 : ℝ) • ∫ ω, f (E ω) ∂μ = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hI_eq
    simpa using congrArg ((2 : ℝ)⁻¹ • ·) h2
  have hS : NullMeasurableSet {ω | M < ‖L (E ω)‖} μ :=
    nullMeasurableSet_lt aemeasurable_const
      ((continuous_norm.comp hL_cont).measurable.comp_aemeasurable hE_meas)
  have hind : (fun ω ↦ f (E ω)) = {ω | M < ‖L (E ω)‖}.indicator (fun ω ↦ L (E ω)) := by
    ext ω; simp [f, Set.indicator]
  rw [← integral_indicator₀ hS, ← hind, hI_zero]

/-! ### 2. Centered Wishart Operator-Norm Concentration and Truncation Expectation -/

section WishartHelpers

private lemma l2_opNorm_le_two_mul_of_isCover_sphere {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {N : Finset (EuclideanSpace ℝ (Fin m))}
    (hNs : (N : Set (EuclideanSpace ℝ (Fin m))) ⊆ Metric.sphere 0 1)
    (hNcover : Metric.IsCover (1 / 4) (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) N)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ u ∈ N, |Inner.inner ℝ u (A.toEuclideanLin u)| ≤ M) :
    ‖A‖ ≤ 2 * M := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Subsingleton.elim A 0, norm_zero]; positivity
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    have heig : ∀ i : Fin m, |hA.eigenvalues i| ≤ M + (1 / 2) * ‖A‖ := by
      intro i
      let x : EuclideanSpace ℝ (Fin m) := hA.eigenvectorBasis i
      have hx : ‖x‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
      obtain ⟨u, huN, hxu⟩ := hNcover (mem_sphere_zero_iff_norm.mpr hx)
      have hu : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hNs huN)
      have hxu_norm : ‖x - u‖ ≤ 1 / 4 := by
        rw [← dist_eq_norm]
        exact (NNReal.coe_le_coe.mpr (edist_le_coe.mp hxu)).trans_eq (by norm_num)
      have hsplit : Inner.inner ℝ x (A.toEuclideanLin x) - Inner.inner ℝ u (A.toEuclideanLin u) =
          Inner.inner ℝ (x - u) (A.toEuclideanLin x) +
            Inner.inner ℝ u (A.toEuclideanLin (x - u)) := by
        rw [map_sub, inner_sub_left, inner_sub_right]; ring
      have hAx_eig : Inner.inner ℝ x (A.toEuclideanLin x) = hA.eigenvalues i := by
        have hmul : A.toEuclideanLin x = hA.eigenvalues i • x := by
          ext j; simpa [x, Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
            congrFun (hA.mulVec_eigenvectorBasis i) j
        rw [hmul, inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
      have h1 : |Inner.inner ℝ (x - u) (A.toEuclideanLin x)| ≤ (1 / 4) * ‖A‖ :=
        (abs_real_inner_le_norm _ _).trans <|
          (mul_le_mul hxu_norm (A.l2_opNorm_mulVec x) (norm_nonneg _) (by norm_num)).trans_eq
            (by rw [hx, mul_one])
      have h2 : |Inner.inner ℝ u (A.toEuclideanLin (x - u))| ≤ (1 / 4) * ‖A‖ :=
        (abs_real_inner_le_norm _ _).trans <| by
          calc ‖u‖ * ‖A.toEuclideanLin (x - u)‖
              ≤ 1 * (‖A‖ * ‖x - u‖) := by
                rw [hu]; exact mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec (x - u)) zero_le_one
            _ ≤ 1 * (‖A‖ * (1 / 4)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hxu_norm (norm_nonneg A)) zero_le_one
            _ = (1 / 4) * ‖A‖ := by ring
      have habs : |Inner.inner ℝ x (A.toEuclideanLin x)| ≤ M + (1 / 2) * ‖A‖ := by
        rw [abs_le]; constructor
        · linarith [neg_abs_le (Inner.inner ℝ u (A.toEuclideanLin u)),
            neg_abs_le (Inner.inner ℝ (x - u) (A.toEuclideanLin x)),
            neg_abs_le (Inner.inner ℝ u (A.toEuclideanLin (x - u))), hsplit, hbound u huN]
        · linarith [le_abs_self (Inner.inner ℝ u (A.toEuclideanLin u)),
            le_abs_self (Inner.inner ℝ (x - u) (A.toEuclideanLin x)),
            le_abs_self (Inner.inner ℝ u (A.toEuclideanLin (x - u))), hsplit, hbound u huN]
      rwa [hAx_eig] at habs
    have hnorm_le : ‖A‖ ≤ M + (1 / 2) * ‖A‖ := by
      conv_lhs => rw [hA.l2_opNorm_eq_norm_eigenvalues]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
        simpa [Real.norm_eq_abs] using heig i
    linarith

private lemma hasLaw_sum_gaussianReal_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} (X : Fin k → Ω → ℝ)
    (hX_ind : iIndepFun X P) {ms : Fin k → ℝ} {vs : Fin k → ℝ≥0}
    (hX_law : ∀ i, HasLaw (X i) (gaussianReal (ms i) (vs i)) P) :
    HasLaw (fun ω ↦ ∑ i : Fin k, X i ω)
      (gaussianReal (∑ i : Fin k, ms i) (∑ i : Fin k, vs i)) P := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, gaussianReal_zero_var]
    exact ⟨aemeasurable_const, by simp⟩
  | succ k ih =>
    have hX_meas : ∀ i, AEMeasurable (X i) P := fun i ↦ (hX_law i).aemeasurable
    have hprefix : HasLaw (fun ω ↦ ∑ i : Fin k, X i.castSucc ω)
        (gaussianReal (∑ i : Fin k, ms i.castSucc) (∑ i : Fin k, vs i.castSucc)) P :=
      ih (fun i ↦ X i.castSucc) (hX_ind.precomp (Fin.castSucc_injective k))
        (fun i ↦ hX_law i.castSucc)
    have hind_last : IndepFun (fun ω ↦ ∑ i : Fin k, X i.castSucc ω) (X (Fin.last k)) P := by
      let s : Finset (Fin (k + 1)) := Finset.univ.image Fin.castSucc
      have hnot : Fin.last k ∉ s := by
        simp only [s, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun i ↦ Fin.castSucc_ne_last i
      have hsum_ind := hX_ind.indepFun_finsetSum_of_notMem₀ hX_meas hnot
      rwa [show (∑ j ∈ s, X j) = fun ω ↦ ∑ i : Fin k, X i.castSucc ω from by
        ext ω; simp only [Finset.sum_apply, s]
        exact Finset.sum_image fun _ _ _ _ h ↦ Fin.castSucc_injective k h] at hsum_ind
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind_last hprefix (hX_law (Fin.last k))
    refine ⟨Finset.univ.aemeasurable_fun_sum fun i _ ↦ hX_meas i, ?_⟩
    rw [Fin.sum_univ_castSucc (f := ms), Fin.sum_univ_castSucc (f := vs), ← hadd]
    congr 1; ext ω; simp [Fin.sum_univ_castSucc]

private lemma iIndepFun_and_hasLaw_unitVec_mul_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hE_ind : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    {v : ℝ≥0} (hE_law : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    {σ : ℝ} (hσ : 0 < σ) (hv : (v : ℝ) = σ ^ 2)
    {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) :
    let Z : Fin n → Ω → ℝ := fun j ω ↦ σ⁻¹ * ∑ i : Fin m, u.ofLp i * E ω i j
    iIndepFun Z μ ∧ ∀ j : Fin n, HasLaw (Z j) (gaussianReal 0 1) μ := by
  intro Z
  let col : Fin n → Ω → (Fin m → ℝ) := fun j ω i ↦ E ω i j
  let Φ : (Fin m × Fin n → ℝ) ≃ᵐ (Fin n → Fin m → ℝ) :=
    { toFun := fun g j i ↦ g (i, j), invFun := fun h p ↦ h p.2 p.1
      left_inv := fun g ↦ by ext ⟨i, j⟩; rfl
      right_inv := fun h ↦ by ext j i; rfl
      measurable_toFun := measurable_pi_iff.mpr fun j ↦
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i, j)
      measurable_invFun := measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.1).comp (measurable_pi_apply p.2) }
  let ν : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 v
  have hE_meas (p : Fin m × Fin n) := (hE_law p.1 p.2).aemeasurable
  have hcol_meas (j : Fin n) : AEMeasurable (col j) μ :=
    aemeasurable_pi_iff.mpr fun i ↦ hE_meas (i, j)
  have hpi_eq : Measure.pi (fun _ : Fin n ↦ ν) =
      (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 v).map Φ := by
    have hsymm : (Measure.pi fun _ : Fin n ↦ ν).map Φ.symm =
        Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 v := by
      refine (Measure.pi_eq fun t ht ↦ ?_).symm
      rw [Measure.map_apply Φ.symm.measurable (MeasurableSet.univ_pi ht),
        show Φ.symm ⁻¹' Set.univ.pi t =
          Set.univ.pi fun j : Fin n ↦ Set.univ.pi fun i : Fin m ↦ t (i, j) from by
          ext g; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Φ]
          exact ⟨fun h j i ↦ h (i, j), fun h ⟨i, j⟩ ↦ h j i⟩,
        Measure.pi_pi _ fun j : Fin n ↦ Set.univ.pi fun i : Fin m ↦ t (i, j)]
      simp_rw [ν, Measure.pi_pi _ fun i : Fin m ↦ t (i, _)]
      exact (Fintype.prod_prod_type_right (fun p : Fin m × Fin n ↦ gaussianReal 0 v (t p))).symm
    rw [← hsymm, Measure.map_map Φ.measurable Φ.symm.measurable]; simp
  have hmap_col : μ.map (fun ω j ↦ col j ω) = Measure.pi fun _ : Fin n ↦ ν := by
    have hpi_E := (hE_ind.map_fun_eq_pi_map hE_meas).trans
      (congrArg Measure.pi (funext fun p ↦ (hE_law p.1 p.2).map_eq))
    rw [hpi_eq, ← hpi_E, AEMeasurable.map_map_of_aemeasurable Φ.measurable.aemeasurable
      (aemeasurable_pi_iff.mpr hE_meas)]; rfl
  have hcol_map (j : Fin n) : μ.map (col j) = ν := by
    have heval := (measurePreserving_eval (fun _ : Fin n ↦ ν) j).map_eq
    rwa [← hmap_col, AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j).aemeasurable
      (aemeasurable_pi_iff.mpr hcol_meas)] at heval
  have hcol_ind : iIndepFun col μ := (iIndepFun_iff_map_fun_eq_pi_map hcol_meas).2
    (hmap_col.trans (congrArg Measure.pi (funext fun j ↦ (hcol_map j).symm)))
  let φ : (Fin m → ℝ) → ℝ := fun y ↦ σ⁻¹ * ∑ i : Fin m, u.ofLp i * y i
  refine ⟨hcol_ind.comp (fun _ ↦ φ) (fun _ ↦ by fun_prop), fun j ↦ ?_⟩
  have hcoord_ind : iIndepFun (fun (i : Fin m) (y : Fin m → ℝ) ↦ y i) ν :=
    iIndepFun_pi (X := fun _ : Fin m ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hcoord_law (i : Fin m) : HasLaw (fun y : Fin m → ℝ ↦ y i) (gaussianReal 0 v) ν :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  let vs : Fin m → ℝ≥0 := fun i ↦ NNReal.mk ((σ⁻¹ * u.ofLp i) ^ 2) (sq_nonneg _) * v
  have hsum_law := hasLaw_sum_gaussianReal_fin
    (fun (i : Fin m) (y : Fin m → ℝ) ↦ (σ⁻¹ * u.ofLp i) * y i)
    (hcoord_ind.comp (fun i x ↦ (σ⁻¹ * u.ofLp i) * x) fun _ ↦ by fun_prop)
    (fun i ↦ by simpa [vs] using gaussianReal_const_mul (hcoord_law i) (σ⁻¹ * u.ofLp i))
  have hvs_sum : ∑ i : Fin m, vs i = 1 := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, vs, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, hv]
    calc ∑ i : Fin m, (σ⁻¹ * u.ofLp i) ^ 2 * σ ^ 2
        = ∑ i : Fin m, u.ofLp i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by field_simp [ne_of_gt hσ]
      _ = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
  rw [Finset.sum_const_zero, hvs_sum, ← show φ = fun y : Fin m → ℝ ↦
    ∑ i : Fin m, (σ⁻¹ * u.ofLp i) * y i from by ext y; simp [φ, Finset.mul_sum, mul_assoc]]
    at hsum_law
  exact hsum_law.comp ⟨hcol_meas j, hcol_map j⟩

private lemma inner_wishart_sub_identity_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : ℝ) (u : EuclideanSpace ℝ (Fin m)) (hu : ‖u‖ = 1) :
    Inner.inner ℝ u ((A * Aᵀ - c • (1 : Matrix (Fin m) (Fin m) ℝ)).toEuclideanLin u) =
      (∑ j : Fin n, (∑ i : Fin m, u.ofLp i * A i j) ^ 2) - c := by
  have husq : ∑ i : Fin m, u.ofLp i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
  rw [PiLp.inner_apply]
  simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  simp_rw [sub_mul]; rw [Finset.sum_sub_distrib]; congr 1
  · simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    calc ∑ i : Fin m, ∑ i' : Fin m, ∑ j : Fin n, A i j * A i' j * u.ofLp i' * u.ofLp i
        = ∑ i : Fin m, ∑ j : Fin n, ∑ i' : Fin m, A i j * A i' j * u.ofLp i' * u.ofLp i :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i : Fin m, ∑ i' : Fin m, A i j * A i' j * u.ofLp i' * u.ofLp i :=
          Finset.sum_comm
      _ = ∑ j : Fin n, (∑ i : Fin m, u.ofLp i * A i j) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ ↦ by ring
  · simp_rw [show ∀ i : Fin m, (c * u.ofLp i) * u.ofLp i = c * u.ofLp i ^ 2 from
      fun _ ↦ by ring, ← Finset.mul_sum, husq, mul_one]

end WishartHelpers

/-- **Centered Wishart Operator-Norm Tail**: if `E : Ω → Matrix (Fin m) (Fin n) ℝ` has
independent centered Gaussian entries with variance `v = σ ^ 2` (`σ > 0`), then for every `t ≥ 0`,
`μ.real {ω | 2 * σ ^ 2 * (2 * Real.sqrt (n * (m * Real.log 9 + t)) + 2 * (m * Real.log 9 + t)) ≤`
`‖E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)‖} ≤ 2 * Real.exp (-t)`. -/
theorem wishart_sub_identity_opNorm_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hE_ind : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    {v : ℝ≥0} (hE_law : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    {σ : ℝ} (hσ : 0 < σ) (hv : (v : ℝ) = σ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 2 * σ ^ 2 *
        (2 * Real.sqrt (n * (m * Real.log 9 + t)) + 2 * (m * Real.log 9 + t)) ≤
        ‖E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)‖} ≤
      2 * Real.exp (-t) := by
  classical
  let W : Ω → Matrix (Fin m) (Fin m) ℝ :=
    fun ω ↦ E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases ht.eq_or_lt with rfl | htpos
    · simp only [neg_zero, Real.exp_zero, mul_one]; exact measureReal_le_one.trans (by norm_num)
    · have hthresh : 0 < 2 * σ ^ 2 *
          (2 * Real.sqrt (n * ((0 : ℕ) * Real.log 9 + t)) + 2 * ((0 : ℕ) * Real.log 9 + t)) := by
        simp only [CharP.cast_eq_zero, zero_mul, zero_add]
        exact mul_pos (by positivity)
          (add_pos_of_nonneg_of_pos (by positivity) (by positivity))
      rw [show {ω | 2 * σ ^ 2 * (2 * Real.sqrt (n * ((0 : ℕ) * Real.log 9 + t)) +
          2 * ((0 : ℕ) * Real.log 9 + t)) ≤ ‖W ω‖} = ∅ from by
        ext ω; simp only [Set.mem_ofPred_eq, Subsingleton.elim (W ω) 0, norm_zero,
          Set.mem_empty_iff_false, iff_false]; exact not_le.mpr hthresh, measureReal_empty]
      positivity
  · let s : ℝ := m * Real.log 9 + t
    have hs : 0 < s := add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.mpr hm) hlog9) ht
    let q : ℝ := 2 * Real.sqrt (n * s) + 2 * s
    obtain ⟨N, hNs, hNcover, hNc⟩ := TauCeti.exists_finset_isCover_sphere
      (E := EuclideanSpace ℝ (Fin m)) (η := (1 / 4 : ℝ≥0)) (by norm_num)
    have hNne : N.Nonempty := by
      obtain ⟨u, huN, _⟩ := hNcover (x := PiLp.single 2 ⟨0, hm⟩ (1 : ℝ))
        (by simp [PiLp.norm_single])
      exact ⟨u, huN⟩
    have hW_herm (ω : Ω) : (W ω).IsHermitian := by
      simp [Matrix.IsHermitian, W, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_sub, Matrix.transpose_smul]
    have hbad : {ω | 2 * σ ^ 2 * q ≤ ‖W ω‖} ⊆
        ⋃ u ∈ N, {ω | σ ^ 2 * q ≤ |Inner.inner ℝ u ((W ω).toEuclideanLin u)|} := by
      intro ω hω; by_contra hcon
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
      let M' : ℝ := N.sup' hNne fun u ↦ |Inner.inner ℝ u ((W ω).toEuclideanLin u)|
      have hM'0 : 0 ≤ M' := (abs_nonneg _).trans
        (Finset.le_sup' (fun u ↦ |Inner.inner ℝ u ((W ω).toEuclideanLin u)|) hNne.choose_spec)
      have hM'lt : M' < σ ^ 2 * q := (Finset.sup'_lt_iff hNne).mpr hcon
      have hnorm := l2_opNorm_le_two_mul_of_isCover_sphere (hW_herm ω) hNs hNcover hM'0
        fun u hu ↦ Finset.le_sup' (fun u ↦ |Inner.inner ℝ u ((W ω).toEuclideanLin u)|) hu
      dsimp only [Set.mem_ofPred_eq] at hω; linarith
    have htail (u : EuclideanSpace ℝ (Fin m)) (huN : u ∈ N) :
        μ.real {ω | σ ^ 2 * q ≤ |Inner.inner ℝ u ((W ω).toEuclideanLin u)|} ≤
          2 * Real.exp (-s) := by
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hNs huN)
      obtain ⟨hZ_ind, hZ_law⟩ := iIndepFun_and_hasLaw_unitVec_mul_gaussian hE_ind hE_law hσ hv hu1
      let Z : Fin n → Ω → ℝ := fun j ω ↦ σ⁻¹ * ∑ i : Fin m, u.ofLp i * E ω i j
      have hsum_sg : HasTwoSidedSubGammaMGF (fun ω ↦ ∑ j : Fin n, (Z j ω ^ 2 - 1))
          (2 * n) 2 μ :=
        (HasTwoSidedSubGammaMGF.sum_of_iIndepFun
          (hZ_ind.comp (fun _ x ↦ x ^ 2 - 1) fun _ ↦ by fun_prop)
          (fun j _ ↦ hasTwoSidedSubGammaMGF_sq_sub_one_gaussianReal (hZ_law j))).mono
          (le_of_eq (by simp [mul_comm])) (Finset.sup_le fun _ _ ↦ le_rfl)
      have hq_bound := hsum_sg.measureReal_abs_ge_quantile_le (Or.inr (by norm_num)) hs.le
      have hsqrt_eq : Real.sqrt (2 * ((2 * n : ℝ≥0) : ℝ) * s) + ((2 : ℝ≥0) : ℝ) * s = q := by
        dsimp [q]; push_cast
        rw [show 2 * (2 * (n : ℝ)) * s = 2 ^ 2 * ((n : ℝ) * s) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
      have hinner_eq (ω : Ω) : Inner.inner ℝ u ((W ω).toEuclideanLin u) =
          σ ^ 2 * ∑ j : Fin n, (Z j ω ^ 2 - 1) := by
        rw [inner_wishart_sub_identity_eq (E ω) (n * σ ^ 2) u hu1, Finset.mul_sum]
        have hterm (j : Fin n) :
            σ ^ 2 * (Z j ω ^ 2 - 1) = (∑ i : Fin m, u.ofLp i * E ω i j) ^ 2 - σ ^ 2 := by
          dsimp [Z]; rw [mul_sub, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hσ.ne']; ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [show {ω | σ ^ 2 * q ≤ |Inner.inner ℝ u ((W ω).toEuclideanLin u)|} =
          {ω | Real.sqrt (2 * ((2 * n : ℝ≥0) : ℝ) * s) + ((2 : ℝ≥0) : ℝ) * s ≤
            |∑ j : Fin n, (Z j ω ^ 2 - 1)|} from by
        ext ω; simp only [Set.mem_ofPred_eq, hsqrt_eq, hinner_eq, abs_mul,
          abs_of_pos (sq_pos_of_pos hσ)]
        exact mul_le_mul_iff_right₀ (sq_pos_of_pos hσ)]
      exact hq_bound
    have hNc' : (N.card : ℝ) ≤ 9 ^ m := by norm_num at hNc; exact hNc
    have hcard_exp : (N.card : ℝ) * Real.exp (-s) ≤ Real.exp (-t) := by
      calc (N.card : ℝ) * Real.exp (-s)
          ≤ 9 ^ m * Real.exp (-s) := mul_le_mul_of_nonneg_right hNc' (Real.exp_nonneg _)
        _ = Real.exp (m * Real.log 9) * Real.exp (-(m * Real.log 9 + t)) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        _ = Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
    calc μ.real {ω | 2 * σ ^ 2 * q ≤ ‖W ω‖}
        ≤ μ.real (⋃ u ∈ N, {ω | σ ^ 2 * q ≤ |Inner.inner ℝ u ((W ω).toEuclideanLin u)|}) :=
          measureReal_mono hbad (measure_ne_top μ _)
      _ ≤ ∑ u ∈ N, μ.real {ω | σ ^ 2 * q ≤ |Inner.inner ℝ u ((W ω).toEuclideanLin u)|} :=
          measureReal_biUnion_finset_le N
            fun u ↦ {ω | σ ^ 2 * q ≤ |Inner.inner ℝ u ((W ω).toEuclideanLin u)|}
      _ ≤ ∑ _u ∈ N, 2 * Real.exp (-s) := Finset.sum_le_sum htail
      _ = 2 * ((N.card : ℝ) * Real.exp (-s)) := by simp [Finset.sum_const]; ring
      _ ≤ 2 * Real.exp (-t) := mul_le_mul_of_nonneg_left hcard_exp (by norm_num)

/-- **Centered Wishart Operator-Norm Strict Tail**: empty-variance-safe version of
`ProbabilityTheory.wishart_sub_identity_opNorm_tail` using strict inequality `<` for all
`σ ≥ 0`. -/
theorem wishart_sub_identity_opNorm_lt_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hE_ind : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    {v : ℝ≥0} (hE_law : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    {σ : ℝ} (hσ : 0 ≤ σ) (hv : (v : ℝ) = σ ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | 2 * σ ^ 2 *
        (2 * Real.sqrt (n * (m * Real.log 9 + t)) + 2 * (m * Real.log 9 + t)) <
        ‖E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)‖} ≤
      2 * Real.exp (-t) := by
  rcases hσ.eq_or_lt with rfl | hσpos
  · have hv0 : v = 0 := NNReal.coe_eq_zero.mp (by simpa using hv)
    subst hv0
    have hnull : μ {ω | 0 < ‖E ω * (E ω)ᵀ‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_matrix_eq_zero_of_hasLaw_zero hE_law] with ω hω; simp [hω]
    rw [show {ω | 2 * (0 : ℝ) ^ 2 *
        (2 * Real.sqrt (n * (m * Real.log 9 + t)) + 2 * (m * Real.log 9 + t)) <
        ‖E ω * (E ω)ᵀ - (n * (0 : ℝ) ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)‖} =
        {ω | 0 < ‖E ω * (E ω)ᵀ‖} from by ext ω; simp,
      Measure.real, hnull, ENNReal.toReal_zero]; positivity
  · refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
      (wishart_sub_identity_opNorm_tail hE_ind hE_law hσpos hv ht)
    intro _ hω; exact le_of_lt (Set.mem_ofPred.mp hω)

section WishartMoments

private lemma holderTriple_4_4_2 : ENNReal.HolderTriple 4 4 2 :=
  ⟨by rw [show (4 : ℝ≥0∞) = (4 : ℝ≥0) from rfl, show (2 : ℝ≥0∞) = (2 : ℝ≥0) from rfl,
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add, ← ENNReal.coe_inv (by norm_num)]; norm_num⟩

private lemma holderTriple_2_2_1 : ENNReal.HolderTriple 2 2 1 :=
  ⟨by rw [show (2 : ℝ≥0∞) = (2 : ℝ≥0) from rfl, show (1 : ℝ≥0∞) = (1 : ℝ≥0) from rfl,
    ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add, ← ENNReal.coe_inv (by norm_num)]; norm_num⟩

private lemma integrable_wishart_entry_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} (hE_law : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (σ : ℝ) (i j : Fin m) :
    Integrable (fun ω ↦
      ((E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) i j) ^ 2) μ := by
  have h4ne : (4 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hht := holderTriple_4_4_2
  have hsum : MemLp (fun ω ↦ ∑ k : Fin n, E ω i k * E ω j k) 2 μ :=
    memLp_finsetSum Finset.univ fun k _ ↦
      (memLp_of_hasLaw_gaussianReal (hE_law i k) 4 h4ne).fun_mul
        (memLp_of_hasLaw_gaussianReal (hE_law j k) 4 h4ne)
  have hW : MemLp (fun ω ↦
      (E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) i j) 2 μ := by
    rw [show (fun ω ↦ (E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) i j) =
        fun ω ↦ (∑ k : Fin n, E ω i k * E ω j k) -
          (n * σ ^ 2 * (1 : Matrix (Fin m) (Fin m) ℝ) i j) from by
      ext ω; simp [Matrix.mul_apply, Matrix.transpose_apply]]
    exact hsum.sub (memLp_const _)
  exact hW.integrable_sq

private lemma integrable_wishart_sub_identity_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} (hE_law : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ) (σ : ℝ) :
    Integrable (fun ω ↦
      ‖E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)‖ ^ 2) μ := by
  have hE_meas : AEMeasurable E μ :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ (hE_law i j).aemeasurable
  have hW_cont : Continuous (fun A : Matrix (Fin m) (Fin n) ℝ ↦
      A * Aᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) :=
    (continuous_mul_transpose_self (Fin m) (Fin n)).sub continuous_const
  refine Integrable.mono'
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ integrable_wishart_entry_sq hE_law σ i j)
    (((continuous_norm.pow 2).comp hW_cont).measurable.comp_aemeasurable
      hE_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun _ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact l2_opNorm_sq_le_sum_sq _

private lemma integral_wishart_entry_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hE_ind : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    {v : ℝ≥0} (hE_law : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    {σ : ℝ} (hv : (v : ℝ) = σ ^ 2) (i j : Fin m) :
    ∫ ω, ((E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) i j) ^ 2 ∂μ =
      (n : ℝ) * σ ^ 4 + (if i = j then (n : ℝ) * σ ^ 4 else 0) := by
  classical
  have h4ne : (4 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hE_meas (p : Fin m × Fin n) : AEMeasurable (fun ω ↦ E ω p.1 p.2) μ :=
    (hE_law p.1 p.2).aemeasurable
  have h1_int (a : Fin m) (b : Fin n) : Integrable (fun ω ↦ E ω a b) μ :=
    (memLp_of_hasLaw_gaussianReal (hE_law a b) 1 (by norm_num)).integrable le_rfl
  have h2_int (a : Fin m) (b : Fin n) : Integrable (fun ω ↦ E ω a b ^ 2) μ :=
    (memLp_of_hasLaw_gaussianReal (hE_law a b) 2 (by norm_num)).integrable_sq
  have hmean1 (a : Fin m) (b : Fin n) : ∫ ω, E ω a b ∂μ = 0 := by
    rw [(hE_law a b).integral_eq, integral_id_gaussianReal]
  have hsq1 (a : Fin m) (b : Fin n) : ∫ ω, E ω a b ^ 2 ∂μ = σ ^ 2 := by
    have hmap : ∫ ω, E ω a b ^ 2 ∂μ = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) := by
      rw [← (hE_law a b).map_eq, integral_map (hE_meas (a, b)) (by fun_prop)]
    rw [hmap, TauCeti.Probability.integral_sq_gaussianReal, hv]; ring
  have hfour1 (a : Fin m) (b : Fin n) : ∫ ω, E ω a b ^ 4 ∂μ = 3 * σ ^ 4 := by
    have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
    simp only [sub_zero] at h4
    have hmap : ∫ ω, E ω a b ^ 4 ∂μ = ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 v) := by
      rw [← (hE_law a b).map_eq, integral_map (hE_meas (a, b)) (by fun_prop)]
    rw [hmap, h4, hv]; ring
  let c : ℝ := if i = j then σ ^ 2 else 0
  let Y : Fin n → Ω → ℝ := fun k ω ↦ E ω i k * E ω j k - c
  have hY_indep : Pairwise fun k k' : Fin n ↦ Y k ⟂ᵢ[μ] Y k' := fun k k' hkk' ↦ by
    let S₁ : Finset (Fin m × Fin n) := {(i, k), (j, k)}
    let S₂ : Finset (Fin m × Fin n) := {(i, k'), (j, k')}
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      simp only [S₁, S₂, Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;> exact hkk' (congrArg Prod.snd h)
    let φ₁ : (↥S₁ → ℝ) → ℝ := fun f ↦ f ⟨(i, k), Finset.mem_insert_self _ _⟩ *
      f ⟨(j, k), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ - c
    let φ₂ : (↥S₂ → ℝ) → ℝ := fun f ↦ f ⟨(i, k'), Finset.mem_insert_self _ _⟩ *
      f ⟨(j, k'), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ - c
    exact (hE_ind.indepFun_finset₀ S₁ S₂ hdisj hE_meas).comp
      (by fun_prop : Measurable φ₁) (by fun_prop : Measurable φ₂)
  have hht4 := holderTriple_4_4_2
  have hY_memLp (k : Fin n) : MemLp (Y k) 2 μ :=
    ((memLp_of_hasLaw_gaussianReal (hE_law i k) 4 h4ne).fun_mul
      (memLp_of_hasLaw_gaussianReal (hE_law j k) 4 h4ne)).sub (memLp_const c)
  have hY_int (k : Fin n) : Integrable (Y k) μ := (hY_memLp k).integrable one_le_two
  have hY_mean (k : Fin n) : ∫ ω, Y k ω ∂μ = 0 := by
    have hprod_int : Integrable (fun ω ↦ E ω i k * E ω j k) μ :=
      (hY_int k).add (integrable_const c) |>.congr (Filter.Eventually.of_forall fun _ ↦ by simp [Y])
    dsimp [Y]
    rw [integral_sub hprod_int (integrable_const c), integral_const, probReal_univ, one_smul]
    by_cases hij : i = j
    · subst hij; simp only [c, ↓reduceIte, ← sq, hsq1 i k, sub_self]
    · have hne : (i, k) ≠ (j, k) := fun h ↦ hij (congrArg Prod.fst h)
      rw [(hE_ind.indepFun hne).integral_fun_mul_eq_mul_integral (h1_int i k).aestronglyMeasurable
        (h1_int j k).aestronglyMeasurable, hmean1 i k, hmean1 j k, mul_zero]; simp [c, hij]
  have hW_eq : (fun ω ↦ ((E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) i j) ^ 2) =
      fun ω ↦ ∑ k : Fin n, ∑ k' : Fin n, Y k ω * Y k' ω := by
    ext ω; rw [show (E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) i j =
        ∑ k : Fin n, Y k ω from by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.transpose_apply, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, c]
      by_cases hij : i = j
      · subst hij; simp [mul_comm (n : ℝ) (σ ^ 2)]
      · simp [hij], sq, Finset.sum_mul_sum]
  rw [hW_eq]
  have hht2 := holderTriple_2_2_1
  have hprod_int (k k' : Fin n) : Integrable (fun ω ↦ Y k ω * Y k' ω) μ :=
    ((hY_memLp k).fun_mul (hY_memLp k')).integrable le_rfl
  rw [integral_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum Finset.univ fun k' _ ↦
    hprod_int k k']
  have hdiag (k : Fin n) :
      (∫ ω, ∑ k' : Fin n, Y k ω * Y k' ω ∂μ) = σ ^ 4 + (if i = j then σ ^ 4 else 0) := by
    rw [integral_finsetSum Finset.univ fun k' _ ↦ hprod_int k k',
      Finset.sum_eq_single k (fun k' _ hkk' ↦ by
        rw [(hY_indep hkk'.symm).integral_fun_mul_eq_mul_integral
          (hY_int k).aestronglyMeasurable (hY_int k').aestronglyMeasurable,
          hY_mean k, zero_mul]) (fun h ↦ absurd (Finset.mem_univ k) h)]
    by_cases hij : i = j
    · subst hij; simp only [Y, c, ↓reduceIte]
      have h4_int : Integrable (fun ω ↦ E ω i k ^ 4) μ := by
        simpa only [← sq, show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 from fun x ↦ by ring] using
          ((memLp_of_hasLaw_gaussianReal (hE_law i k) 4 h4ne).fun_mul
            (memLp_of_hasLaw_gaussianReal (hE_law i k) 4 h4ne)).integrable_sq
      have hsub1 : Integrable (fun ω ↦ E ω i k ^ 4 - 2 * σ ^ 2 * E ω i k ^ 2) μ :=
        h4_int.sub ((h2_int i k).const_mul (2 * σ ^ 2))
      simp_rw [show ∀ ω, (E ω i k * E ω i k - σ ^ 2) * (E ω i k * E ω i k - σ ^ 2) =
        (E ω i k ^ 4 - 2 * σ ^ 2 * E ω i k ^ 2) + σ ^ 4 from fun _ ↦ by ring]
      rw [integral_add hsub1 (integrable_const (σ ^ 4)),
        integral_sub h4_int ((h2_int i k).const_mul (2 * σ ^ 2)), integral_const_mul,
        integral_const, probReal_univ, one_smul, hfour1 i k, hsq1 i k]; ring
    · simp only [Y, c, hij, ↓reduceIte, sub_zero]
      have hne : (i, k) ≠ (j, k) := fun h ↦ hij (congrArg Prod.fst h)
      have hind_sq : (fun ω ↦ E ω i k ^ 2) ⟂ᵢ[μ] (fun ω ↦ E ω j k ^ 2) :=
        (hE_ind.indepFun hne).comp (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2))
          (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2))
      rw [show (fun ω ↦ E ω i k * E ω j k * (E ω i k * E ω j k)) =
          fun ω ↦ E ω i k ^ 2 * E ω j k ^ 2 from by ext ω; ring,
        hind_sq.integral_fun_mul_eq_mul_integral (h2_int i k).aestronglyMeasurable
          (h2_int j k).aestronglyMeasurable, hsq1 i k, hsq1 j k]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hdiag k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

end WishartMoments

/-- **Centered Wishart Second-Moment Bound**: for an `m × n` Gaussian matrix `E` with
independent centered entries of variance `v = σ ^ 2`,
`∫ ω, ‖E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)‖ ^ 2 ∂μ ≤`
`m * (m + 1) * n * σ ^ 4`. -/
theorem integral_norm_wishart_sub_identity_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hE_ind : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    {v : ℝ≥0} (hE_law : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    {σ : ℝ} (hv : (v : ℝ) = σ ^ 2) :
    ∫ ω, ‖E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)‖ ^ 2 ∂μ ≤
      (m : ℝ) * ((m : ℝ) + 1) * (n : ℝ) * σ ^ 4 := by
  classical
  let W : Ω → Matrix (Fin m) (Fin m) ℝ :=
    fun ω ↦ E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hW_sq_int := integrable_wishart_sub_identity_sq hE_law σ
  have hentry_int (i j : Fin m) := integrable_wishart_entry_sq hE_law σ i j
  have hfrob_int : Integrable (fun ω ↦ ∑ i : Fin m, ∑ j : Fin m, (W ω i j) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hentry_int i j
  refine (integral_mono hW_sq_int hfrob_int fun ω ↦ l2_opNorm_sq_le_sum_sq (W ω)).trans_eq ?_
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    hentry_int i j]
  have hsum_eq : (∑ i : Fin m, ∫ ω, ∑ j : Fin m, (W ω i j) ^ 2 ∂μ) =
      ∑ i : Fin m, ∑ j : Fin m,
        ((n : ℝ) * σ ^ 4 + (if i = j then (n : ℝ) * σ ^ 4 else 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hentry_int i j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_wishart_entry_sq hE_ind hE_law hv i j
  rw [hsum_eq]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Centered Wishart Truncated Norm Integral Bound**: by Cauchy–Schwarz, for any measurable
set `A : Set Ω`,
`∫ ω in A, ‖E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)‖ ∂μ ≤`
`Real.sqrt (μ.real A) * Real.sqrt (m * (m + 1) * n) * σ ^ 2`. -/
theorem wishart_truncated_norm_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hE_ind : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    {v : ℝ≥0} (hE_law : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    {σ : ℝ} (hv : (v : ℝ) = σ ^ 2) {A : Set Ω} (hA : MeasurableSet A) :
    ∫ ω in A, ‖E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)‖ ∂μ ≤
      Real.sqrt (μ.real A) * Real.sqrt ((m : ℝ) * ((m : ℝ) + 1) * (n : ℝ)) * σ ^ 2 := by
  let f : Ω → ℝ := fun ω ↦ ‖E ω * (E ω)ᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)‖
  let g : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hE_meas : AEMeasurable E μ :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ (hE_law i j).aemeasurable
  have hW_cont : Continuous (fun X : Matrix (Fin m) (Fin n) ℝ ↦
      X * Xᵀ - (n * σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) :=
    (continuous_mul_transpose_self (Fin m) (Fin n)).sub continuous_const
  have hf_meas : AEStronglyMeasurable f μ :=
    (((continuous_norm.comp hW_cont).measurable).comp_aemeasurable hE_meas).aestronglyMeasurable
  have hf_memLp : MemLp f (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num, memLp_two_iff_integrable_sq hf_meas]
    exact integrable_wishart_sub_identity_sq hE_law σ
  have hg_memLp : MemLp g (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    refine MemLp.of_bound (measurable_const.indicator hA).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [g, Set.indicator]; split_ifs <;> norm_num
  have hind_eq : ∫ ω in A, f ω ∂μ = ∫ ω, g ω * f ω ∂μ := by
    rw [← integral_indicator hA]; congr 1; ext ω; dsimp [g, Set.indicator]; split_ifs <;> simp
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (Filter.Eventually.of_forall fun ω ↦ by dsimp [g, Set.indicator]; split_ifs <;> norm_num)
    (Filter.Eventually.of_forall fun ω ↦ norm_nonneg _) hg_memLp hf_memLp
  have hg_int : ∫ ω, g ω ^ (2 : ℝ) ∂μ = μ.real A := by
    rw [show (fun ω ↦ g ω ^ (2 : ℝ)) = A.indicator fun _ ↦ (1 : ℝ) from by
      ext ω; dsimp [g, Set.indicator]; split_ifs <;> norm_num,
      integral_indicator hA, integral_const, smul_eq_mul, mul_one]
    simp only [Measure.real, Measure.restrict_apply_univ]
  have hf_int : ∫ ω, f ω ^ (2 : ℝ) ∂μ ≤ (m : ℝ) * ((m : ℝ) + 1) * (n : ℝ) * σ ^ 4 := by
    simpa only [f, Real.rpow_two] using integral_norm_wishart_sub_identity_sq_le hE_ind hE_law hv
  rw [hind_eq]; refine hcs.trans ?_
  rw [hg_int, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hsqrt_f : Real.sqrt (∫ ω, f ω ^ (2 : ℝ) ∂μ) ≤
      Real.sqrt ((m : ℝ) * ((m : ℝ) + 1) * (n : ℝ)) * σ ^ 2 :=
    (Real.sqrt_le_sqrt hf_int).trans_eq <| by
      rw [show (m : ℝ) * ((m : ℝ) + 1) * (n : ℝ) * σ ^ 4 =
        (m : ℝ) * ((m : ℝ) + 1) * (n : ℝ) * (σ ^ 2) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (sq_nonneg σ)]
  exact (mul_le_mul_of_nonneg_left hsqrt_f (Real.sqrt_nonneg _)).trans_eq (by ring)

/-! ### 3. Concrete `2 × 3` Gaussian and Wishart Witnesses -/

private def stdGaussianMeasure23 : Measure (Fin 2 × Fin 3 → ℝ) :=
  Measure.pi fun _ : Fin 2 × Fin 3 ↦ gaussianReal 0 1

private instance instIsProbabilityMeasureStdGaussian23 :
    IsProbabilityMeasure stdGaussianMeasure23 := by
  unfold stdGaussianMeasure23; infer_instance

private def stdGaussianMatrix23 (ω : Fin 2 × Fin 3 → ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  fun i j ↦ ω (i, j)

private lemma iIndepFun_stdGaussianMatrix23 :
    iIndepFun (fun p : Fin 2 × Fin 3 ↦ fun ω ↦ stdGaussianMatrix23 ω p.1 p.2)
      stdGaussianMeasure23 :=
  iIndepFun_pi (X := fun _ : Fin 2 × Fin 3 ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id

private lemma hasLaw_stdGaussianMatrix23 (i : Fin 2) (j : Fin 3) :
    HasLaw (fun ω ↦ stdGaussianMatrix23 ω i j) (gaussianReal 0 1) stdGaussianMeasure23 :=
  ⟨(measurable_pi_apply (i, j)).aemeasurable, (measurePreserving_eval _ (i, j)).map_eq⟩

/-- Concrete `2 × 3` standard Gaussian random matrix witness verifying joint satisfiability of
`ProbabilityTheory.gaussianMatrix_mul_isOrthonormalCols_opNorm_tail`,
`ProbabilityTheory.gaussianMatrix_opNorm_tail`, and
`ProbabilityTheory.integral_indicator_norm_gt_eq_zero_of_odd_gaussian` on the canonical product
probability space `Fin 2 × Fin 3 → ℝ` with a `3 × 2` Stiefel frame `V` (`Vᵀ * V = 1`) and matrix
transposition. -/
theorem gaussianMatrix_opNorm_tail_witness_two_three :
    ∃ (μ : Measure (Fin 2 × Fin 3 → ℝ))
      (E : (Fin 2 × Fin 3 → ℝ) → Matrix (Fin 2) (Fin 3) ℝ)
      (V : Matrix (Fin 3) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧
        iIndepFun (fun p : Fin 2 × Fin 3 ↦ fun ω ↦ E ω p.1 p.2) μ ∧
        (∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 1) μ) ∧
        Vᵀ * V = 1 ∧
        μ.real {ω | 8 * (Real.sqrt 2 + Real.sqrt 2 + 1) < ‖E ω * V‖} ≤ 2 * Real.exp (-1) ∧
        μ.real {ω | 8 * (Real.sqrt 2 + Real.sqrt 3 + 1) < ‖E ω‖} ≤ 2 * Real.exp (-1) ∧
        ∫ ω in {ω | 1 < ‖(E ω)ᵀ‖}, (E ω)ᵀ ∂μ = 0 := by
  let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  have hV : Vᵀ * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]
  let L : Matrix (Fin 2) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 2) ℝ :=
    { toFun := Matrix.transpose, map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }
  have hproj := gaussianMatrix_mul_isOrthonormalCols_opNorm_tail iIndepFun_stdGaussianMatrix23
    hasLaw_stdGaussianMatrix23 zero_le_one (by norm_num : ((1 : ℝ≥0) : ℝ) = 1 ^ 2) V hV zero_le_one
  have hop := gaussianMatrix_opNorm_tail iIndepFun_stdGaussianMatrix23
    hasLaw_stdGaussianMatrix23 zero_le_one (by norm_num : ((1 : ℝ≥0) : ℝ) = 1 ^ 2) zero_le_one
  have hodd := integral_indicator_norm_gt_eq_zero_of_odd_gaussian iIndepFun_stdGaussianMatrix23
    hasLaw_stdGaussianMatrix23 L 1
  exact ⟨stdGaussianMeasure23, stdGaussianMatrix23, V, inferInstance,
    iIndepFun_stdGaussianMatrix23, hasLaw_stdGaussianMatrix23, hV,
    by simpa using hproj, by simpa using hop, hodd⟩

/-- Concrete `2 × 3` centered Wishart witness verifying joint satisfiability of
`ProbabilityTheory.wishart_sub_identity_opNorm_tail`,
`ProbabilityTheory.integral_norm_wishart_sub_identity_sq_le`, and
`ProbabilityTheory.wishart_truncated_norm_integral_le` on the canonical standard Gaussian product
space `Fin 2 × Fin 3 → ℝ` (`σ = 1 > 0`), with exact second-moment bound `2 * 3 * 3 = 18`. -/
theorem wishart_sub_identity_witness_two_three :
    ∃ (μ : Measure (Fin 2 × Fin 3 → ℝ)) (E : (Fin 2 × Fin 3 → ℝ) → Matrix (Fin 2) (Fin 3) ℝ),
      IsProbabilityMeasure μ ∧ iIndepFun (fun p : Fin 2 × Fin 3 ↦ fun ω ↦ E ω p.1 p.2) μ ∧
        (∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 1) μ) ∧
        μ.real {ω | 2 * (2 * Real.sqrt (3 * (2 * Real.log 9 + 1)) + 2 * (2 * Real.log 9 + 1)) ≤
          ‖E ω * (E ω)ᵀ - (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖} ≤ 2 * Real.exp (-1) ∧
        ∫ ω, ‖E ω * (E ω)ᵀ - (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 ∂μ ≤ 18 ∧
        ∫ ω, ‖E ω * (E ω)ᵀ - (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ∂μ ≤ Real.sqrt 18 := by
  have htail := wishart_sub_identity_opNorm_tail iIndepFun_stdGaussianMatrix23
    hasLaw_stdGaussianMatrix23 zero_lt_one (by norm_num : ((1 : ℝ≥0) : ℝ) = 1 ^ 2) zero_le_one
  have hsq := integral_norm_wishart_sub_identity_sq_le iIndepFun_stdGaussianMatrix23
    hasLaw_stdGaussianMatrix23 (by norm_num : ((1 : ℝ≥0) : ℝ) = 1 ^ 2)
  have htrunc := wishart_truncated_norm_integral_le iIndepFun_stdGaussianMatrix23
    hasLaw_stdGaussianMatrix23 (by norm_num : ((1 : ℝ≥0) : ℝ) = 1 ^ 2) MeasurableSet.univ
  refine ⟨stdGaussianMeasure23, stdGaussianMatrix23, inferInstance, iIndepFun_stdGaussianMatrix23,
    hasLaw_stdGaussianMatrix23, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat, one_pow, one_mul, mul_one] using htail
  · norm_num at hsq; exact hsq
  · rw [Measure.restrict_univ, probReal_univ, Real.sqrt_one, one_mul] at htrunc
    norm_num at htrunc; exact htrunc

end ProbabilityTheory

end

module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Probability.DiscreteRandomMatrix.Basic
public import PaperLib.Probability.RandomMatrix.CompressibleVectors
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.AntiConcentration.LeastCommonDenom
import PaperLib.Probability.RandomMatrix.Discrete.SingularityARWCore.HalaszAntiConcentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Init
import Mathlib.Probability.Independence.Basic

/-!
# Compressible/Incompressible Decomposition and Distance-to-Hyperplane Reduction

This module develops the Rudelson–Vershynin compressible/incompressible decomposition for real
i.i.d. random matrices with finitely supported non-degenerate entry laws, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.meanCenterProj`: orthogonal projection onto the zero-sum hyperplane,
  invariant under constant rank-1 mean shifts.

## Main results

* `PaperLib.ProbabilityTheory.spectralNorm_submatrix_le`,
  `PaperLib.ProbabilityTheory.spectralNorm_le_two_mul_of_net`,
  `PaperLib.ProbabilityTheory.exists_centered_opNorm_exp_tail`,
  `PaperLib.ProbabilityTheory.exists_centered_submatrix_opNorm_exp_tail`: submatrix monotonicity,
  deterministic `1/4`-net bound, and exponential spectral-norm upper tails for centered bounded
  i.i.d. matrices using canonical `Matrix.spectralNorm`.
* `PaperLib.ProbabilityTheory.exists_single_vector_exp_tail`,
  `PaperLib.ProbabilityTheory.exists_submatrix_meanCenterProj_exp_tail`,
  `PaperLib.ProbabilityTheory.exists_submatrix_compressible_invertibility_exp_tail`,
  `PaperLib.ProbabilityTheory.exists_compressible_invertibility_exp_tail`,
  `PaperLib.ProbabilityTheory.exists_deleteRow_compressible_invertibility_exp_tail`: mean-shifted
  small-ball and compressible-vector invertibility bounds for finitely supported laws `μ` with
  `maxPointMass μ < 1`.
* `PaperLib.ProbabilityTheory.IsIIDMatrix.transpose`,
  `PaperLib.ProbabilityTheory.smallestSingularValue_transpose`,
  `PaperLib.ProbabilityTheory.measureReal_smallestSingularValue_le_compressible_add_incompressible`,
  `PaperLib.ProbabilityTheory.IsIIDMatrix.measureReal_exists_incompressible_le_col_dist_zero`,
  `IsIIDMatrix.measureReal_smallestSingularValue_le_compressible_add_col_dist`:
  smallest-singular-value compressible/incompressible split and distance-to-hyperplane reductions.
* `PaperLib.ProbabilityTheory.not_compressible_invertibility_dirac`: sharpness on `Measure.dirac 0`.

## References

* M. Rudelson and R. Vershynin, *The Littlewood–Offord problem and invertibility of random
  matrices*, Adv. Math. 218 (2008), 600–633.
* V. Jain, A. Sah, and M. Sawhney, *Singularity of discrete random matrices*, Geom. Funct. Anal.
  31 (2021), 1160–1218.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Spectral norm submatrix bound, bilinear `1/4`-net bound, and centered exponential tail -/

section OperatorNormNet

/-- Spectral-norm bound on `WithLp.toLp 2 (A *ᵥ v.ofLp)`. -/
theorem norm_mulVec_le_spectralNorm_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ Matrix.spectralNorm A * ‖v‖ := by
  simpa [Matrix.toLpLin_apply] using Matrix.norm_toEuclideanLin_le_spectralNorm A v

/-- Passing to any injective submatrix does not increase `Matrix.spectralNorm`. -/
theorem spectralNorm_submatrix_le {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {r : Fin m' → Fin m} {c : Fin n' → Fin n} (hr : Function.Injective r)
    (hc : Function.Injective c) :
    Matrix.spectralNorm (A.submatrix r c) ≤ Matrix.spectralNorm A := by
  classical
  refine (Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg A)).mpr fun v ↦ ?_
  let w : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j : Fin n ↦ if h : ∃ k : Fin n', c k = j then v.ofLp h.choose else 0
  have hw_apply : ∀ k : Fin n', w.ofLp (c k) = v.ofLp k := fun k ↦ by
    change (if h : ∃ k' : Fin n', c k' = c k then v.ofLp h.choose else 0) = v.ofLp k
    split_ifs with h
    · exact congrArg v.ofLp (hc h.choose_spec)
    · exact absurd ⟨k, rfl⟩ h
  have hw_zero : ∀ j : Fin n, j ∉ Finset.univ.image c → w.ofLp j = 0 := fun j hj ↦ by
    have hnot : ¬ ∃ k : Fin n', c k = j := by
      rintro ⟨k, rfl⟩; exact hj (Finset.mem_image_of_mem c (Finset.mem_univ k))
    exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot
  have hw_norm_sq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsub : ∑ j : Fin n, ‖w.ofLp j‖ ^ 2 = ∑ j ∈ Finset.univ.image c, ‖w.ofLp j‖ ^ 2 :=
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hw_zero j hj]).symm
    rw [hsub, Finset.sum_image (f := fun j ↦ ‖w.ofLp j‖ ^ 2) (fun _ _ _ _ h ↦ hc h)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hw_apply k]
  have hw_norm : ‖w‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp hw_norm_sq
  have hrow_eq : ∀ i : Fin m', ((A.submatrix r c) *ᵥ v.ofLp) i = (A *ᵥ w.ofLp) (r i) := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    have hsub : ∑ j : Fin n, A (r i) j * w.ofLp j =
        ∑ j ∈ Finset.univ.image c, A (r i) j * w.ofLp j :=
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hw_zero j hj]).symm
    rw [hsub, Finset.sum_image (f := fun j ↦ A (r i) j * w.ofLp j) (fun _ _ _ _ h ↦ hc h)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hw_apply k]
  have hnorm_le : ‖WithLp.toLp 2 ((A.submatrix r c) *ᵥ v.ofLp)‖ ≤
      ‖WithLp.toLp 2 (A *ᵥ w.ofLp)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin m', ‖((A.submatrix r c) *ᵥ v.ofLp) i‖ ^ 2
        = ∑ i : Fin m', ‖(A *ᵥ w.ofLp) (r i)‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hrow_eq i]
      _ = ∑ j ∈ Finset.univ.image r, ‖(A *ᵥ w.ofLp) j‖ ^ 2 :=
          (Finset.sum_image (f := fun j ↦ ‖(A *ᵥ w.ofLp) j‖ ^ 2) (fun _ _ _ _ h ↦ hr h)).symm
      _ ≤ ∑ j : Fin m, ‖(A *ᵥ w.ofLp) j‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  simpa [Matrix.toLpLin_apply] using
    hnorm_le.trans ((norm_mulVec_le_spectralNorm_mul A w).trans_eq (by rw [hw_norm]))

/-- **Bilinear `1/4`-net spectral norm bound**: if `𝒩_m ⊆ S^{m-1}` and `𝒩_n` are `1/4`-nets of
the respective Euclidean unit spheres and `|⟪u, A v⟫| ≤ t` for all `(u, v) ∈ 𝒩_m × 𝒩_n`, then
`Matrix.spectralNorm A ≤ 2 * t`. -/
theorem spectralNorm_le_two_mul_of_net {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {𝒩_m : Finset (EuclideanSpace ℝ (Fin m))} {𝒩_n : Finset (EuclideanSpace ℝ (Fin n))}
    (hNm_norm : ∀ u ∈ 𝒩_m, ‖u‖ = 1)
    (hNm_cov : ∀ u : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 → ∃ u₀ ∈ 𝒩_m, ‖u - u₀‖ ≤ 1 / 4)
    (hNn_cov : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∃ v₀ ∈ 𝒩_n, ‖v - v₀‖ ≤ 1 / 4)
    {t : ℝ} (ht : 0 ≤ t)
    (hbound : ∀ u ∈ 𝒩_m, ∀ v ∈ 𝒩_n, |⟪u, A.toEuclideanLin v⟫_ℝ| ≤ t) :
    Matrix.spectralNorm A ≤ 2 * t := by
  have hunit : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      ‖A.toEuclideanLin v‖ ≤ t + (1 / 2 : ℝ) * Matrix.spectralNorm A := by
    intro v hv
    rcases eq_or_lt_of_le (norm_nonneg (A.toEuclideanLin v)) with hAv0 | hAvpos
    · rw [← hAv0]; linarith [Matrix.spectralNorm_nonneg A]
    · let u : EuclideanSpace ℝ (Fin m) := ‖A.toEuclideanLin v‖⁻¹ • A.toEuclideanLin v
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hAvpos.ne']
      obtain ⟨u₀, hu₀, hu_dist⟩ := hNm_cov u hu_norm
      obtain ⟨v₀, hv₀, hv_dist⟩ := hNn_cov v hv
      have hinner_eq : ⟪u, A.toEuclideanLin v⟫_ℝ = ‖A.toEuclideanLin v‖ := by
        dsimp [u]
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ hAvpos.ne', one_mul]
      have hsplit : ⟪u, A.toEuclideanLin v⟫_ℝ =
          ⟪u₀, A.toEuclideanLin v₀⟫_ℝ + ⟪u - u₀, A.toEuclideanLin v⟫_ℝ +
            ⟪u₀, A.toEuclideanLin (v - v₀)⟫_ℝ := by
        rw [map_sub, inner_sub_left, inner_sub_right]; ring
      have h1 : ⟪u₀, A.toEuclideanLin v₀⟫_ℝ ≤ t := (le_abs_self _).trans (hbound u₀ hu₀ v₀ hv₀)
      have h2 : ⟪u - u₀, A.toEuclideanLin v⟫_ℝ ≤ (1 / 4 : ℝ) * Matrix.spectralNorm A := by
        calc ⟪u - u₀, A.toEuclideanLin v⟫_ℝ
            ≤ ‖u - u₀‖ * ‖A.toEuclideanLin v‖ := real_inner_le_norm _ _
          _ ≤ (1 / 4) * (Matrix.spectralNorm A * 1) := by
              gcongr; simpa [hv] using Matrix.norm_toEuclideanLin_le_spectralNorm A v
          _ = (1 / 4) * Matrix.spectralNorm A := by ring
      have h3 : ⟪u₀, A.toEuclideanLin (v - v₀)⟫_ℝ ≤ (1 / 4 : ℝ) * Matrix.spectralNorm A := by
        calc ⟪u₀, A.toEuclideanLin (v - v₀)⟫_ℝ
            ≤ ‖u₀‖ * ‖A.toEuclideanLin (v - v₀)‖ := real_inner_le_norm _ _
          _ ≤ Matrix.spectralNorm A * (1 / 4) := by
              rw [hNm_norm u₀ hu₀, one_mul]
              exact (Matrix.norm_toEuclideanLin_le_spectralNorm A (v - v₀)).trans
                (mul_le_mul_of_nonneg_left hv_dist (Matrix.spectralNorm_nonneg A))
          _ = (1 / 4) * Matrix.spectralNorm A := by ring
      linarith
  have hop : Matrix.spectralNorm A ≤ t + (1 / 2 : ℝ) * Matrix.spectralNorm A := by
    refine (Matrix.spectralNorm_le_iff (by linarith [Matrix.spectralNorm_nonneg A])).mpr fun v ↦ ?_
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let w : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
      have hw : ‖w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
      have hAw : ‖A.toEuclideanLin w‖ = ‖v‖⁻¹ * ‖A.toEuclideanLin v‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvpos)]
      have hbd := mul_le_mul_of_nonneg_right (hAw ▸ hunit w hw) hvpos.le
      have hsimp : ‖v‖⁻¹ * ‖A.toEuclideanLin v‖ * ‖v‖ = ‖A.toEuclideanLin v‖ := by
        rw [mul_right_comm, inv_mul_cancel₀ hvpos.ne', one_mul]
      linarith
  linarith

/-- For an i.i.d. `n × n` matrix `M` with entry law `μ` supported on `[-B, B]` a.s., the centered
bilinear form `⟪u, (M - m₀ J) v⟫` for unit vectors `u, v` is subgaussian with parameter `B ^ 2`. -/
theorem hasSubgaussianMGF_bilinear_centered_iidMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {μ : Measure ℝ}
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : IsIIDMatrix P M μ)
    {B : ℝ} (hB : 0 < B) (hB_ae : ∀ᵐ x ∂μ, |x| ≤ B)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    HasSubgaussianMGF
      (fun ω ↦ ⟪u, (M ω - Matrix.of (fun _ _ ↦ ∫ x, x ∂μ)).toEuclideanLin v⟫_ℝ)
      (NNReal.mk B hB.le ^ 2) P := by
  set m₀ : ℝ := ∫ x, x ∂μ
  let Bnn : ℝ≥0 := NNReal.mk B hB.le
  let X : Fin n × Fin n → Ω → ℝ := fun ij ω ↦ (u.ofLp ij.1 * v.ofLp ij.2) * (M ω ij.1 ij.2 - m₀)
  have hX_indep : iIndepFun X P :=
    hM.indep_entries.comp (fun ij x ↦ (u.ofLp ij.1 * v.ofLp ij.2) * (x - m₀))
      fun _ ↦ measurable_const.mul (measurable_id.sub measurable_const)
  have hentry_subG : ∀ ij : Fin n × Fin n,
      HasSubgaussianMGF (fun ω ↦ M ω ij.1 ij.2 - m₀) (Bnn ^ 2) P := by
    intro ij
    have hmean : P[fun ω ↦ M ω ij.1 ij.2] = m₀ := by
      dsimp [m₀]; rw [← hM.map_entry ij.1 ij.2]
      exact (integral_map (hM.aemeasurable_entry ij.1 ij.2) aestronglyMeasurable_id).symm
    have hIcc : ∀ᵐ ω ∂P, M ω ij.1 ij.2 ∈ Set.Icc (-B) B :=
      (ae_of_ae_map (hM.aemeasurable_entry ij.1 ij.2)
        ((hM.map_entry ij.1 ij.2).symm ▸ hB_ae)).mono fun _ hω ↦ abs_le.mp hω
    have hsub := hasSubgaussianMGF_of_mem_Icc (hM.aemeasurable_entry ij.1 ij.2) hIcc
    have hc_eq : (‖B - -B‖₊ / 2 : ℝ≥0) ^ 2 = Bnn ^ 2 := by
      apply NNReal.eq
      rw [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat, Real.norm_eq_abs,
        NNReal.coe_pow, NNReal.coe_mk, show B - -B = 2 * B by ring, abs_of_pos (by positivity)]
      ring
    simpa only [hmean, hc_eq] using hsub
  let cparam : Fin n × Fin n → ℝ≥0 := fun ij ↦
    NNReal.mk ((u.ofLp ij.1 * v.ofLp ij.2) ^ 2) (sq_nonneg _) * Bnn ^ 2
  have hsum_subG := HasSubgaussianMGF.sum_of_iIndepFun hX_indep (s := Finset.univ) (c := cparam)
    fun ij _ ↦ (hentry_subG ij).const_mul (u.ofLp ij.1 * v.ofLp ij.2)
  have hfun_eq : (fun ω ↦ ∑ ij : Fin n × Fin n, X ij ω) =
      fun ω ↦ ⟪u, (M ω - Matrix.of (fun _ _ ↦ m₀)).toEuclideanLin v⟫_ℝ := by
    ext ω; rw [Fintype.sum_prod_type]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.of_apply, X]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hparam_eq : (∑ ij : Fin n × Fin n, cparam ij) = Bnn ^ 2 := by
    apply NNReal.eq; rw [NNReal.coe_sum]
    have hterm : ∀ ij : Fin n × Fin n,
        ((cparam ij : ℝ≥0) : ℝ) = (u.ofLp ij.1 * v.ofLp ij.2) ^ 2 * ((Bnn ^ 2 : ℝ≥0) : ℝ) :=
      fun ij ↦ by simp only [cparam, NNReal.coe_mul, NNReal.coe_mk]
    simp_rw [hterm]; rw [← Finset.sum_mul, Fintype.sum_prod_type]
    have hu_sq : ∑ i : Fin n, u.ofLp i ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hu
      rw [EuclideanSpace.norm_sq_eq] at h; simpa [Real.norm_eq_abs, sq_abs] using h
    have hv_sq : ∑ j : Fin n, v.ofLp j ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hv
      rw [EuclideanSpace.norm_sq_eq] at h; simpa [Real.norm_eq_abs, sq_abs] using h
    have hsum1 : ∑ i : Fin n, ∑ j : Fin n, (u.ofLp i * v.ofLp j) ^ 2 = 1 := by
      calc ∑ i : Fin n, ∑ j : Fin n, (u.ofLp i * v.ofLp j) ^ 2
          = ∑ i : Fin n, u.ofLp i ^ 2 * ∑ j : Fin n, v.ofLp j ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 1 := by simp_rw [hv_sq, mul_one]; exact hu_sq
    rw [hsum1, one_mul]
  rwa [hfun_eq, hparam_eq] at hsum_subG

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Set Ω) :
    P.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, P.real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

/-- **Centered bounded i.i.d. operator norm exponential upper tail**: for every measure
`μ` supported on a finite set `S : Finset ℝ`, there exist constants `K > 0` and `c > 0` depending
only on `μ` and `S` such that for all `n ≥ 1` and all i.i.d. `n × n` matrices `M` with entry law
`μ`, `P(Matrix.spectralNorm (M - m₀ J) > K √n) ≤ 2 exp(-c n)`. -/
theorem exists_centered_opNorm_exp_tail (μ : Measure ℝ)
    {S : Finset ℝ} (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ K > 0, ∃ c > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ}, 1 ≤ n → ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIIDMatrix P M μ →
        P.real {ω | K * Real.sqrt n <
            Matrix.spectralNorm (M ω - Matrix.of (fun _ _ ↦ ∫ x, x ∂μ))} ≤
          2 * Real.exp (-c * (n : ℝ)) := by
  obtain ⟨B, hB_pos, hB_ae⟩ := exists_ae_abs_le_of_finset_support μ hsupp
  have hlog17 : 0 ≤ Real.log 17 := Real.log_nonneg (by norm_num)
  set K : ℝ := Real.sqrt (8 * B ^ 2 * (2 * Real.log 17 + 1))
  refine ⟨K, Real.sqrt_pos.mpr (by positivity), 1, zero_lt_one, fun {Ω} _ {P} _ {n} _ {M} hM ↦ ?_⟩
  set m₀ : ℝ := ∫ x, x ∂μ
  let M₀ : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ M ω - Matrix.of (fun _ _ ↦ m₀)
  obtain ⟨𝒩, h𝒩_norm, h𝒩_cov, h𝒩_card⟩ :=
    exists_net_unitSphere_euclidean n (ε := 1 / 4) (by norm_num)
  have h17 : (𝒩.card : ℝ) ≤ 17 ^ n := h𝒩_card.trans_eq (by congr 1; norm_num)
  set t : ℝ := K * Real.sqrt n / 2; have ht_nonneg : 0 ≤ t := by positivity
  have hsub : {ω | K * Real.sqrt n < Matrix.spectralNorm (M₀ ω)} ⊆
      ⋃ p ∈ 𝒩 ×ˢ 𝒩, {ω | t ≤ |⟪p.1, (M₀ ω).toEuclideanLin p.2⟫_ℝ|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω; by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hle := spectralNorm_le_two_mul_of_net (M₀ ω) h𝒩_norm h𝒩_cov h𝒩_cov ht_nonneg
      fun u hu v hv ↦ (hnot (u, v) (Finset.mem_product.mpr ⟨hu, hv⟩)).le
    have h2t : 2 * t = K * Real.sqrt n := by dsimp [t]; ring
    linarith
  have hpair_tail : ∀ p ∈ 𝒩 ×ˢ 𝒩,
      P.real {ω | t ≤ |⟪p.1, (M₀ ω).toEuclideanLin p.2⟫_ℝ|} ≤
        2 * Real.exp (-t ^ 2 / (2 * B ^ 2)) := by
    intro p hp; rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
    have hsubG := hasSubgaussianMGF_bilinear_centered_iidMatrix hM hB_pos hB_ae
      (h𝒩_norm p.1 hu) (h𝒩_norm p.2 hv)
    have hpos_tail := hsubG.measure_ge_le ht_nonneg
    have hneg_tail := hsubG.neg.measure_ge_le ht_nonneg
    have hparam : (2 * ((NNReal.mk B hB_pos.le ^ 2 : ℝ≥0) : ℝ)) = 2 * B ^ 2 := by
      rw [NNReal.coe_pow, NNReal.coe_mk]
    rw [hparam] at hpos_tail hneg_tail
    simp only [Pi.neg_apply] at hneg_tail
    have hsplit : {ω | t ≤ |⟪p.1, (M₀ ω).toEuclideanLin p.2⟫_ℝ|} ⊆
        {ω | t ≤ ⟪p.1, (M₀ ω).toEuclideanLin p.2⟫_ℝ} ∪
          {ω | t ≤ -(⟪p.1, (M₀ ω).toEuclideanLin p.2⟫_ℝ)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      rcases le_or_gt 0 ⟪p.1, (M₀ ω).toEuclideanLin p.2⟫_ℝ with h0 | h0
      · exact Or.inl (by change t ≤ _; rwa [abs_of_nonneg h0] at hω)
      · exact Or.inr (by change t ≤ _; rwa [abs_of_neg h0] at hω)
    calc P.real {ω | t ≤ |⟪p.1, (M₀ ω).toEuclideanLin p.2⟫_ℝ|}
        ≤ P.real ({ω | t ≤ ⟪p.1, (M₀ ω).toEuclideanLin p.2⟫_ℝ} ∪
            {ω | t ≤ -(⟪p.1, (M₀ ω).toEuclideanLin p.2⟫_ℝ)}) :=
          measureReal_mono hsplit (measure_ne_top P _)
      _ ≤ P.real {ω | t ≤ ⟪p.1, (M₀ ω).toEuclideanLin p.2⟫_ℝ} +
            P.real {ω | t ≤ -(⟪p.1, (M₀ ω).toEuclideanLin p.2⟫_ℝ)} := measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-t ^ 2 / (2 * B ^ 2)) := by dsimp only [M₀, m₀]; linarith
  have hexp_eq : -t ^ 2 / (2 * B ^ 2) = -(2 * Real.log 17 + 1) * (n : ℝ) := by
    have hK_sq : K ^ 2 = 8 * B ^ 2 * (2 * Real.log 17 + 1) := Real.sq_sqrt (by positivity)
    have ht_sq : t ^ 2 = K ^ 2 * (n : ℝ) / 4 := by
      dsimp [t]; rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    rw [ht_sq, hK_sq]; field_simp [hB_pos.ne']; ring
  have h17_sq : ((𝒩 ×ˢ 𝒩).card : ℝ) ≤ Real.exp (2 * Real.log 17 * (n : ℝ)) := by
    rw [Finset.card_product, Nat.cast_mul]
    calc (𝒩.card : ℝ) * (𝒩.card : ℝ)
        ≤ (17 : ℝ) ^ n * (17 : ℝ) ^ n := mul_le_mul h17 h17 (Nat.cast_nonneg _) (by positivity)
      _ = (17 : ℝ) ^ (2 * n) := by rw [← pow_add, two_mul]
      _ = (Real.exp (Real.log 17)) ^ (2 * n) := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp (2 * Real.log 17 * (n : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc P.real {ω | K * Real.sqrt n < Matrix.spectralNorm (M₀ ω)}
      ≤ P.real (⋃ p ∈ 𝒩 ×ˢ 𝒩, {ω | t ≤ |⟪p.1, (M₀ ω).toEuclideanLin p.2⟫_ℝ|}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ p ∈ 𝒩 ×ˢ 𝒩, P.real {ω | t ≤ |⟪p.1, (M₀ ω).toEuclideanLin p.2⟫_ℝ|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ 𝒩 ×ˢ 𝒩, (2 * Real.exp (-t ^ 2 / (2 * B ^ 2))) := Finset.sum_le_sum hpair_tail
    _ = ((𝒩 ×ˢ 𝒩).card : ℝ) * (2 * Real.exp (-(2 * Real.log 17 + 1) * (n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hexp_eq]
    _ ≤ Real.exp (2 * Real.log 17 * (n : ℝ)) *
          (2 * Real.exp (-(2 * Real.log 17 + 1) * (n : ℝ))) := by gcongr
    _ = 2 * Real.exp (-1 * (n : ℝ)) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Submatrix corollary of `exists_centered_opNorm_exp_tail`: any injective submatrix of a centered
finitely supported i.i.d. random matrix obeys the same exponential operator-norm upper tail. -/
theorem exists_centered_submatrix_opNorm_exp_tail (μ : Measure ℝ)
    {S : Finset ℝ} (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ K > 0, ∃ c > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n m' n' : ℕ}, 1 ≤ n → ∀ {r : Fin m' → Fin n} {col : Fin n' → Fin n},
        Function.Injective r → Function.Injective col →
        ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIIDMatrix P M μ →
        P.real {ω | K * Real.sqrt n <
            Matrix.spectralNorm ((M ω).submatrix r col - Matrix.of (fun _ _ ↦ ∫ x, x ∂μ))} ≤
          2 * Real.exp (-c * (n : ℝ)) := by
  obtain ⟨K, hK, c, hc, htail⟩ := exists_centered_opNorm_exp_tail μ hsupp
  refine ⟨K, hK, c, hc, fun {Ω} _ {P} _ {n m' n'} hn {r col} hr hcol {M} hM ↦ ?_⟩
  refine (measureReal_mono (s₂ := {ω | K * Real.sqrt n <
      Matrix.spectralNorm (M ω - Matrix.of (fun _ _ ↦ ∫ x, x ∂μ))}) ?_ (measure_ne_top P _)).trans
    (htail hn hM)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsub_eq : (M ω).submatrix r col - Matrix.of (fun _ _ ↦ ∫ x, x ∂μ) =
      (M ω - Matrix.of (fun _ _ ↦ ∫ x, x ∂μ)).submatrix r col := by ext i j; simp
  rw [hsub_eq] at hω
  exact hω.trans_le (spectralNorm_submatrix_le _ hr hcol)

end OperatorNormNet

/-! ### 2. Mean-zero orthogonal projection and pairwise coordinate differences -/

section MeanZeroProjection

/-- Orthogonal projection of a vector `w : EuclideanSpace ℝ (Fin m)` onto the zero-sum hyperplane
`{z | ∑ i, z i = 0}` (defined as `0` when `m = 0`). -/
def meanCenterProj {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  if m = 0 then 0 else WithLp.toLp 2 fun i : Fin m ↦ w.ofLp i - (∑ k : Fin m, w.ofLp k) / (m : ℝ)

/-- Definitional expansion of `ProbabilityTheory.meanCenterProj`. -/
theorem meanCenterProj_def {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) :
    meanCenterProj w = if m = 0 then 0 else
      WithLp.toLp 2 fun i : Fin m ↦ w.ofLp i - (∑ k : Fin m, w.ofLp k) / (m : ℝ) := by rfl

@[simp]
theorem meanCenterProj_apply {m : ℕ} (hm : m ≠ 0) (w : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (meanCenterProj w).ofLp i = w.ofLp i - (∑ k : Fin m, w.ofLp k) / (m : ℝ) := by
  simp [meanCenterProj_def, hm]

/-- `meanCenterProj` is additive on differences. -/
theorem meanCenterProj_sub {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    meanCenterProj (u - v) = meanCenterProj u - meanCenterProj v := by
  by_cases hm : m = 0
  · subst hm; simp [meanCenterProj_def]
  · apply WithLp.ofLp_injective 2; ext i
    simp only [meanCenterProj_apply hm, WithLp.ofLp_sub, Pi.sub_apply, Finset.sum_sub_distrib,
      sub_div]
    ring

/-- `meanCenterProj` annihilates every constant vector. -/
theorem meanCenterProj_const_eq_zero {m : ℕ} (a : ℝ) :
    meanCenterProj (WithLp.toLp 2 fun _ : Fin m ↦ a) = 0 := by
  by_cases hm : m = 0
  · subst hm; simp [meanCenterProj_def]
  · have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    apply WithLp.ofLp_injective 2; ext i
    simp [meanCenterProj_apply hm, hm']

/-- `meanCenterProj` kills any constant rank-1 mean shift of a matrix-vector product. -/
theorem meanCenterProj_mulVec_sub_const {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    meanCenterProj (WithLp.toLp 2 ((A - Matrix.of (fun _ _ ↦ c)) *ᵥ v.ofLp)) =
      meanCenterProj (WithLp.toLp 2 (A *ᵥ v.ofLp)) := by
  have hvec : WithLp.toLp 2 ((A - Matrix.of (fun _ _ ↦ c)) *ᵥ v.ofLp) =
      WithLp.toLp 2 (A *ᵥ v.ofLp) - WithLp.toLp 2 (fun _ : Fin m ↦ c * ∑ j : Fin n, v.ofLp j) := by
    apply WithLp.ofLp_injective 2; ext i
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hvec, meanCenterProj_sub, meanCenterProj_const_eq_zero, sub_zero]

/-- `meanCenterProj` is a Euclidean contraction: `‖meanCenterProj w‖ ≤ ‖w‖`. -/
theorem norm_meanCenterProj_le {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) :
    ‖meanCenterProj w‖ ≤ ‖w‖ := by
  by_cases hm : m = 0
  · subst hm; simp [meanCenterProj_def]
  · have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    set μw : ℝ := (∑ k : Fin m, w.ofLp k) / (m : ℝ)
    have hsum_w : ∑ k : Fin m, w.ofLp k = (m : ℝ) * μw := by dsimp [μw]; field_simp [hm']
    have h1 : ∀ i : Fin m, ‖(meanCenterProj w).ofLp i‖ ^ 2 =
        ‖w.ofLp i‖ ^ 2 - 2 * μw * w.ofLp i + μw ^ 2 := fun i ↦ by
      simp only [meanCenterProj_apply hm, Real.norm_eq_abs, sq_abs, μw]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_w]
    nlinarith [sq_nonneg μw, Nat.cast_nonneg (α := ℝ) m]

/-- **Pairwise coordinate-difference lower bound**: for every `w : EuclideanSpace ℝ (Fin m)`,
`(1 / 2) * ∑ k < ⌊m/2⌋, (w_{2k} - w_{2k+1})² ≤ ‖meanCenterProj w‖²`. -/
theorem half_sum_pair_diff_sq_le_norm_meanCenterProj_sq {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) :
    (1 / 2 : ℝ) *
        ∑ k : Fin (m / 2),
          (w.ofLp ⟨2 * k.1, by omega⟩ - w.ofLp ⟨2 * k.1 + 1, by omega⟩) ^ 2 ≤
      ‖meanCenterProj w‖ ^ 2 := by
  by_cases hm : m = 0
  · subst hm; simp [meanCenterProj_def]
  · rw [EuclideanSpace.norm_sq_eq]
    set μw : ℝ := (∑ k : Fin m, w.ofLp k) / (m : ℝ)
    have hpair : ∀ k : Fin (m / 2),
        (1 / 2 : ℝ) * (w.ofLp ⟨2 * k.1, by omega⟩ - w.ofLp ⟨2 * k.1 + 1, by omega⟩) ^ 2 ≤
          ‖(meanCenterProj w).ofLp ⟨2 * k.1, by omega⟩‖ ^ 2 +
            ‖(meanCenterProj w).ofLp ⟨2 * k.1 + 1, by omega⟩‖ ^ 2 := fun k ↦ by
      simp only [meanCenterProj_apply hm, Real.norm_eq_abs, sq_abs]
      have hsq : 0 ≤ ((w.ofLp ⟨2 * k.1, by omega⟩ - μw) +
          (w.ofLp ⟨2 * k.1 + 1, by omega⟩ - μw)) ^ 2 := sq_nonneg _
      dsimp only [μw] at hsq; linarith
    let ev : Fin (m / 2) → Fin m := fun k ↦ ⟨2 * k.1, by omega⟩
    let od : Fin (m / 2) → Fin m := fun k ↦ ⟨2 * k.1 + 1, by omega⟩
    have hev_inj : Function.Injective ev := fun a b h ↦ by
      have := congrArg Fin.val h; dsimp [ev] at this; exact Fin.ext (by omega)
    have hod_inj : Function.Injective od := fun a b h ↦ by
      have := congrArg Fin.val h; dsimp [od] at this; exact Fin.ext (by omega)
    have hdisj : Disjoint (Finset.univ.image ev) (Finset.univ.image od) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b, _, hba⟩
      have := congrArg Fin.val hba; dsimp [ev, od] at this; omega
    rw [Finset.mul_sum]
    calc ∑ k : Fin (m / 2),
            (1 / 2 : ℝ) * (w.ofLp (ev k) - w.ofLp (od k)) ^ 2
        ≤ ∑ k : Fin (m / 2), (‖(meanCenterProj w).ofLp (ev k)‖ ^ 2 +
            ‖(meanCenterProj w).ofLp (od k)‖ ^ 2) := Finset.sum_le_sum fun k _ ↦ hpair k
      _ = (∑ k : Fin (m / 2), ‖(meanCenterProj w).ofLp (ev k)‖ ^ 2) +
            ∑ k : Fin (m / 2), ‖(meanCenterProj w).ofLp (od k)‖ ^ 2 := Finset.sum_add_distrib
      _ = ∑ i ∈ Finset.univ.image ev ∪ Finset.univ.image od, ‖(meanCenterProj w).ofLp i‖ ^ 2 := by
          rw [Finset.sum_union hdisj,
            Finset.sum_image (f := fun i ↦ ‖(meanCenterProj w).ofLp i‖ ^ 2)
              (fun _ _ _ _ h ↦ hev_inj h),
            Finset.sum_image (f := fun i ↦ ‖(meanCenterProj w).ofLp i‖ ^ 2)
              (fun _ _ _ _ h ↦ hod_inj h)]
      _ ≤ ∑ i : Fin m, ‖(meanCenterProj w).ofLp i‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

end MeanZeroProjection

/-! ### 3. Mean-shifted single-vector and compressible-vector exponential invertibility -/

section CompressibleInvertibility

private lemma iIndepFun_disjoint_finsets {Ω κ ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : κ → Ω → ℝ}
    (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (S : ι → Finset κ) (hdisj : Pairwise (Disjoint on S)) :
    iIndepFun (fun (j : ι) ω (k : S j) ↦ Z k.1 ω) P := by
  classical
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun F sets hsets ↦ ?_
  induction F using Finset.induction with
  | empty => simp
  | insert j₀ F' hj₀ ih =>
    have hdisj_union : Disjoint (S j₀) (F'.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]; exact fun j hj ↦ hdisj fun h ↦ hj₀ (h ▸ hj)
    have hind_two := hindep.indepFun_finset (S j₀) (F'.biUnion S) hdisj_union hZ
    let Φ : ((k : F'.biUnion S) → ℝ) → ((j : F') → (k : S j.1) → ℝ) :=
      fun u j k ↦ u ⟨k.1, Finset.mem_biUnion.mpr ⟨j.1, j.2, k.2⟩⟩
    have hΦ : Measurable Φ :=
      Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _
    let E : Set ((j : F') → (k : S j.1) → ℝ) := Set.univ.pi fun j : F' ↦ sets j.1
    have hE_meas : MeasurableSet E :=
      MeasurableSet.univ_pi fun j ↦ hsets j.1 (Finset.mem_insert_of_mem j.2)
    have hmul := (hind_two.comp measurable_id hΦ).measure_inter_preimage_eq_mul (sets j₀) E
      (hsets j₀ (Finset.mem_insert_self j₀ F')) hE_meas
    have hpreE : (Φ ∘ fun ω (k : F'.biUnion S) ↦ Z k.1 ω) ⁻¹' E =
        ⋂ j ∈ F', (fun ω (k : S j) ↦ Z k.1 ω) ⁻¹' sets j := by
      ext ω; simp [E, Φ]
    rw [Function.id_comp, hpreE] at hmul
    rw [Finset.set_biInter_insert, Finset.prod_insert hj₀, hmul,
      ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj))]

private lemma iIndepFun_row_dot_of_iidMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n m : ℕ} {μ : Measure ℝ}
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : IsIIDMatrix P M μ)
    {r : Fin m → Fin n} (hr : Function.Injective r) (v : Fin n → ℝ) :
    iIndepFun (fun i : Fin m ↦ fun ω ↦ ∑ j : Fin n, M ω (r i) j * v j) P := by
  let S : Fin m → Finset (Fin n × Fin n) := fun i ↦ Finset.univ.image fun j : Fin n ↦ (r i, j)
  have hdisj : Pairwise (Disjoint on S) := by
    intro a b hab; rw [Function.onFun, Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j2, _, h2'⟩
    exact hab (hr (Prod.mk.inj h2').1.symm)
  let g : (i : Fin m) → (S i → ℝ) → ℝ :=
    fun i f ↦ ∑ j : Fin n, f ⟨(r i, j), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ * v j
  have hg_meas : ∀ i : Fin m, Measurable (g i) := fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply (⟨(r i, j),
        Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ : S i)).mul
        measurable_const
  exact (iIndepFun_disjoint_finsets (fun ij ↦ hM.measurable_entry ij.1 ij.2) hM.indep_entries
    S hdisj).comp g hg_meas

private lemma iIndepFun_pair_row_diff_of_iidMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n m : ℕ} {μ : Measure ℝ}
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} (hM : IsIIDMatrix P M μ)
    {r : Fin m → Fin n} (hr : Function.Injective r) (v : Fin n → ℝ) :
    iIndepFun (fun k : Fin (m / 2) ↦ fun ω ↦
      (∑ j : Fin n, M ω (r ⟨2 * k.1, by omega⟩) j * v j) -
        ∑ j : Fin n, M ω (r ⟨2 * k.1 + 1, by omega⟩) j * v j) P := by
  let ev : Fin (m / 2) → Fin m := fun k ↦ ⟨2 * k.1, by omega⟩
  let od : Fin (m / 2) → Fin m := fun k ↦ ⟨2 * k.1 + 1, by omega⟩
  let S : Fin (m / 2) → Finset (Fin n × Fin n) := fun k ↦
    (Finset.univ.image fun j : Fin n ↦ (r (ev k), j)) ∪
      (Finset.univ.image fun j : Fin n ↦ (r (od k), j))
  have hdisj : Pairwise (Disjoint on S) := by
    intro a b hab; rw [Function.onFun, Finset.disjoint_left]; intro x h1 h2
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨j1, rfl⟩ | ⟨j1, rfl⟩ <;> rcases h2 with ⟨j2, h2⟩ | ⟨j2, h2⟩
    · have h := congrArg Fin.val (hr (Prod.mk.inj h2).1)
      dsimp [ev] at h; exact hab (Fin.ext (by omega))
    · have h := congrArg Fin.val (hr (Prod.mk.inj h2).1); dsimp [ev, od] at h; omega
    · have h := congrArg Fin.val (hr (Prod.mk.inj h2).1); dsimp [ev, od] at h; omega
    · have h := congrArg Fin.val (hr (Prod.mk.inj h2).1)
      dsimp [od] at h; exact hab (Fin.ext (by omega))
  let g : (k : Fin (m / 2)) → (S k → ℝ) → ℝ := fun k f ↦
    (∑ j : Fin n, f ⟨(r (ev k), j),
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩ * v j) -
      ∑ j : Fin n, f ⟨(r (od k), j),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩ * v j
  have hg_meas : ∀ k : Fin (m / 2), Measurable (g k) := fun k ↦
    (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply (⟨(r (ev k), j),
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩ : S k)).mul
        measurable_const).sub
    (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply (⟨(r (od k), j),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩ : S k)).mul
        measurable_const)
  exact (iIndepFun_disjoint_finsets (fun ij ↦ hM.measurable_entry ij.1 ij.2) hM.indep_entries
    S hdisj).comp g hg_meas

/-- **Single-vector exponential small-ball tail**: for any finitely supported probability measure
`μ` on `ℝ` with `maxPointMass μ < 1`, there exist `c₀ > 0` and `c₁ > 0` depending only on `μ` and
its support such that for every `n ≥ 1`, every i.i.d. `n × n` matrix `M` with law `μ`, and every
fixed unit vector `v`, `P(‖M v‖₂ ≤ c₀ √n) ≤ exp(-c₁ n)`. -/
theorem exists_single_vector_exp_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_lt : maxPointMass μ < 1) {S : Finset ℝ} (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ c₀ > 0, ∃ c₁ > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ}, 1 ≤ n → ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIIDMatrix P M μ →
        ∀ {v : EuclideanSpace ℝ (Fin n)}, ‖v‖ = 1 →
        P.real {ω | ‖WithLp.toLp 2 (M ω *ᵥ v.ofLp)‖ ≤ c₀ * Real.sqrt n} ≤
          Real.exp (-c₁ * (n : ℝ)) := by
  obtain ⟨r₀, hr₀, q₀, hq₀0, hq₀1, hlevy⟩ :=
    exists_levyConc_lt_one_of_maxPointMass_lt_one μ hμ_lt hsupp
  obtain ⟨c₀, hc₀, c₁, hc₁, htensor⟩ :=
    exists_measureReal_sum_sq_le_of_lt_one hr₀ hq₀0.le hq₀1
  refine ⟨c₀, hc₀, c₁, hc₁, ?_⟩
  intro Ω _ P _ n hn M hM v hv
  let Z : Fin n → Ω → ℝ := fun i ω ↦ ∑ j : Fin n, M ω i j * v.ofLp j
  have hZ_indep : iIndepFun Z P :=
    iIndepFun_row_dot_of_iidMatrix hM Function.injective_id v.ofLp
  have hZ_meas : ∀ i : Fin n, Measurable (Z i) := fun i ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ (hM.measurable_entry i j).mul measurable_const
  have hZ_small : ∀ i : Fin n, P.real {ω | |Z i ω| ≤ r₀} ≤ q₀ := fun i ↦ by
    have h1 := (measureReal_abs_sub_le_levyConc (Z i) P r₀ 0).trans
      (hlevy hn (hM.row i) (by simpa using hv))
    simpa only [sub_zero] using h1
  have hset : {ω | ‖WithLp.toLp 2 (M ω *ᵥ v.ofLp)‖ ≤ c₀ * Real.sqrt n} =
      {ω | ∑ i : Fin n, (Z i ω) ^ 2 ≤ c₀ ^ 2 * (n : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    refine Iff.of_eq (congrArg (· ≤ c₀ ^ 2 * (n : ℝ)) ?_)
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs, Z]
  rw [hset]
  exact htensor hZ_indep hZ_meas hZ_small

/-- **Mean-zero projected single-vector exponential tail for row-submatrices**: for any finitely
supported probability measure `μ` with `maxPointMass μ < 1`, there exist `c₀ > 0` and `c₁ > 0`
depending only on `μ` and `S` such that for every injective row selection `r : Fin m → Fin n` with
`n ≤ 4 * (m / 2)` (in particular `m = n ≥ 2` or `m = n - 1` with `n ≥ 3`), every i.i.d. matrix `M`,
and every unit vector `v`, `P(‖meanCenterProj ((M.submatrix r id) v)‖₂ ≤ c₀ √n) ≤ exp(-c₁ n)`. -/
theorem exists_submatrix_meanCenterProj_exp_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_lt : maxPointMass μ < 1) {S : Finset ℝ} (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ c₀ > 0, ∃ c₁ > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n m : ℕ}, 1 ≤ n → n ≤ 4 * (m / 2) → ∀ {r : Fin m → Fin n}, Function.Injective r →
        ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIIDMatrix P M μ →
        ∀ {v : EuclideanSpace ℝ (Fin n)}, ‖v‖ = 1 →
        P.real {ω | ‖meanCenterProj (WithLp.toLp 2 ((M ω).submatrix r id *ᵥ v.ofLp))‖ ≤
            c₀ * Real.sqrt n} ≤
          Real.exp (-c₁ * (n : ℝ)) := by
  obtain ⟨r₀, hr₀, q₀, hq₀0, hq₀1, hlevy⟩ :=
    exists_levyConc_lt_one_of_maxPointMass_lt_one μ hμ_lt hsupp
  obtain ⟨c₁, hc₁, c₂, hc₂, htensor⟩ :=
    exists_measureReal_sum_sq_le_of_lt_one hr₀ hq₀0.le hq₀1
  refine ⟨c₁ / (2 * Real.sqrt 2), by positivity, c₂ / 4, by positivity, ?_⟩
  intro Ω _ P _ n m hn hmn r hr M hM v hv
  let Z : Fin (m / 2) → Ω → ℝ := fun k ω ↦
    (∑ j : Fin n, M ω (r ⟨2 * k.1, by omega⟩) j * v.ofLp j) -
      ∑ j : Fin n, M ω (r ⟨2 * k.1 + 1, by omega⟩) j * v.ofLp j
  have hZ_indep : iIndepFun Z P := iIndepFun_pair_row_diff_of_iidMatrix hM hr v.ofLp
  have hZ_meas : ∀ k : Fin (m / 2), Measurable (Z k) := fun k ↦
    (Finset.measurable_sum Finset.univ fun j _ ↦
        (hM.measurable_entry _ j).mul measurable_const).sub
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (hM.measurable_entry _ j).mul measurable_const)
  have hrow_indep : iIndepFun (fun i : Fin m ↦ fun ω ↦ ∑ j : Fin n, M ω (r i) j * v.ofLp j) P :=
    iIndepFun_row_dot_of_iidMatrix hM hr v.ofLp
  have hZ_small : ∀ k : Fin (m / 2), P.real {ω | |Z k ω| ≤ r₀} ≤ q₀ := fun k ↦ by
    let X₁ : Ω → ℝ := fun ω ↦ ∑ j : Fin n, M ω (r ⟨2 * k.1, by omega⟩) j * v.ofLp j
    let X₂ : Ω → ℝ := fun ω ↦ ∑ j : Fin n, M ω (r ⟨2 * k.1 + 1, by omega⟩) j * v.ofLp j
    have hne : (⟨2 * k.1, by omega⟩ : Fin m) ≠ ⟨2 * k.1 + 1, by omega⟩ := by
      intro h; have hval := congrArg Fin.val h; dsimp only at hval; omega
    have hX₁_meas : Measurable X₁ :=
      Finset.measurable_sum Finset.univ fun j _ ↦ (hM.measurable_entry _ j).mul measurable_const
    have hX₂_meas : Measurable X₂ :=
      Finset.measurable_sum Finset.univ fun j _ ↦ (hM.measurable_entry _ j).mul measurable_const
    have hind12 : IndepFun X₁ (fun ω ↦ -X₂ ω) P :=
      (hrow_indep.indepFun hne).comp measurable_id measurable_neg
    have hlev1 : levyConc X₁ P r₀ ≤ q₀ :=
      hlevy hn (hM.row (r ⟨2 * k.1, by omega⟩)) (by simpa using hv)
    have hlevZ : levyConc (Z k) P r₀ ≤ q₀ := by
      have hEq : Z k = fun ω ↦ X₁ ω + (-X₂ ω) := by ext ω; dsimp [Z, X₁, X₂]; ring
      rw [hEq]
      exact (levyConc_add_indep_le hX₁_meas hX₂_meas.neg hind12 r₀).trans hlev1
    simpa only [sub_zero] using (measureReal_abs_sub_le_levyConc (Z k) P r₀ 0).trans hlevZ
  have hmn_real : (n : ℝ) / 4 ≤ ((m / 2 : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 4 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hmn
    linarith
  have hsub : {ω | ‖meanCenterProj (WithLp.toLp 2 ((M ω).submatrix r id *ᵥ v.ofLp))‖ ≤
        c₁ / (2 * Real.sqrt 2) * Real.sqrt n} ⊆
      {ω | ∑ k : Fin (m / 2), (Z k ω) ^ 2 ≤ c₁ ^ 2 * ((m / 2 : ℕ) : ℝ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hω 2
    have hpair := half_sum_pair_diff_sq_le_norm_meanCenterProj_sq
      (WithLp.toLp 2 ((M ω).submatrix r id *ᵥ v.ofLp))
    have hsum_eq : ∑ k : Fin (m / 2), (Z k ω) ^ 2 =
        ∑ k : Fin (m / 2),
          ((WithLp.toLp 2 ((M ω).submatrix r id *ᵥ v.ofLp)).ofLp ⟨2 * k.1, by omega⟩ -
            (WithLp.toLp 2 ((M ω).submatrix r id *ᵥ v.ofLp)).ofLp ⟨2 * k.1 + 1, by omega⟩) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        simp [Z, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    have hrhs : (c₁ / (2 * Real.sqrt 2) * Real.sqrt n) ^ 2 = c₁ ^ 2 * ((n : ℝ) / 8) := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    have h2 : ∑ k : Fin (m / 2), (Z k ω) ^ 2 ≤ c₁ ^ 2 * ((n : ℝ) / 4) := by linarith
    exact h2.trans (mul_le_mul_of_nonneg_left hmn_real (sq_nonneg c₁))
  calc P.real {ω | ‖meanCenterProj (WithLp.toLp 2 ((M ω).submatrix r id *ᵥ v.ofLp))‖ ≤
          c₁ / (2 * Real.sqrt 2) * Real.sqrt n}
      ≤ P.real {ω | ∑ k : Fin (m / 2), (Z k ω) ^ 2 ≤ c₁ ^ 2 * ((m / 2 : ℕ) : ℝ)} :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ Real.exp (-c₂ * ((m / 2 : ℕ) : ℝ)) := htensor hZ_indep hZ_meas hZ_small
    _ ≤ Real.exp (-(c₂ / 4) * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)

private lemma coordSubspace_finrank {n : ℕ} (I : Finset (Fin n)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : I ↦
        (PiLp.single 2 i.1 (1 : ℝ) : EuclideanSpace ℝ (Fin n)))) ≤
      I.card := by
  classical
  have hle := finrank_span_le_card (R := ℝ)
    (Set.range fun i : I ↦ (PiLp.single 2 i.1 (1 : ℝ) : EuclideanSpace ℝ (Fin n)))
  have hcard : (Set.range fun i : I ↦
      (PiLp.single 2 i.1 (1 : ℝ) : EuclideanSpace ℝ (Fin n))).toFinset.card ≤ I.card := by
    rw [Set.toFinset_card]
    exact (Fintype.card_range_le _).trans_eq (Fintype.card_coe I)
  exact hle.trans hcard

private lemma mem_coordSubspace_of_support_subset {n : ℕ} {I : Finset (Fin n)}
    {u : EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u.ofLp i ≠ 0 → i ∈ I) :
    u ∈ Submodule.span ℝ (Set.range fun i : I ↦
        (PiLp.single 2 i.1 (1 : ℝ) : EuclideanSpace ℝ (Fin n))) := by
  have heq : u = ∑ i ∈ I.attach, (u.ofLp i.1) •
      (PiLp.single 2 i.1 (1 : ℝ) : EuclideanSpace ℝ (Fin n)) := by
    apply WithLp.ofLp_injective 2; ext j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j ∈ I
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro k _ hkj
        have hne : j ≠ k.1 := fun h ↦ hkj (Subtype.ext h.symm)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_attach I ⟨j, hj⟩) hnot
    · have huj : u.ofLp j = 0 := by by_contra hne; exact hj (hu j hne)
      rw [huj]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : j ≠ k.1 := fun h ↦ hj (h ▸ k.2)
      simp [hne]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma choose_le_exp_entropy {n k : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : (k : ℝ) ≤ δ * (n : ℝ)) :
    (n.choose k : ℝ) ≤ Real.exp ((δ + δ * Real.log (1 / δ)) * (n : ℝ)) := by
  have hk_le_n : k ≤ n := by exact_mod_cast (hk.trans (by nlinarith) : (k : ℝ) ≤ (n : ℝ))
  have hbinom : (n.choose k : ℝ) * δ ^ k ≤ (1 + δ) ^ n := by
    have hsum := add_pow δ (1 : ℝ) n
    rw [add_comm] at hsum
    have hterm := Finset.single_le_sum (s := Finset.range (n + 1)) (a := k)
      (f := fun m ↦ δ ^ m * (1 : ℝ) ^ (n - m) * (n.choose m : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
    simp only [one_pow, mul_one] at hsum hterm
    linarith
  have hexp1 : (1 + δ) ^ n ≤ Real.exp (δ * (n : ℝ)) := by
    calc (1 + δ) ^ n
        ≤ (Real.exp δ) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) n
      _ = Real.exp ((n : ℕ) * δ) := (Real.exp_nat_mul δ n).symm
      _ = Real.exp (δ * (n : ℝ)) := by rw [mul_comm]
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have hpow_le : (1 / δ) ^ k ≤ Real.exp (δ * Real.log (1 / δ) * (n : ℝ)) := by
    calc (1 / δ) ^ k
        = (Real.exp (Real.log (1 / δ))) ^ k := by rw [Real.exp_log (by positivity)]
      _ = Real.exp ((k : ℝ) * Real.log (1 / δ)) := (Real.exp_nat_mul _ k).symm
      _ ≤ Real.exp (δ * Real.log (1 / δ) * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
  have hchoose_le : (n.choose k : ℝ) ≤ Real.exp (δ * (n : ℝ)) * (1 / δ) ^ k := by
    have hpos : 0 < δ ^ k := pow_pos hδ0 k
    have h1 := mul_le_mul_of_nonneg_right (hbinom.trans hexp1) (inv_nonneg.mpr hpos.le)
    rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one, ← inv_pow, ← one_div] at h1
    exact h1
  calc (n.choose k : ℝ)
      ≤ Real.exp (δ * (n : ℝ)) * (1 / δ) ^ k := hchoose_le
    _ ≤ Real.exp (δ * (n : ℝ)) * Real.exp (δ * Real.log (1 / δ) * (n : ℝ)) := by gcongr
    _ = Real.exp ((δ + δ * Real.log (1 / δ)) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

private lemma mul_log_inv_le_two_sqrt {δ : ℝ} (hδ0 : 0 < δ) :
    δ * Real.log (1 / δ) ≤ 2 * Real.sqrt δ := by
  have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hlog_eq : Real.log (1 / δ) = 2 * Real.log (1 / Real.sqrt δ) := by
    rw [show 1 / δ = (1 / Real.sqrt δ) ^ 2 by rw [div_pow, one_pow, Real.sq_sqrt hδ0.le],
      Real.log_pow]; norm_num
  have hlog_le : Real.log (1 / Real.sqrt δ) ≤ 1 / Real.sqrt δ :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc δ * Real.log (1 / δ)
      = 2 * δ * Real.log (1 / Real.sqrt δ) := by rw [hlog_eq]; ring
    _ ≤ 2 * δ * (1 / Real.sqrt δ) := by gcongr
    _ = 2 * (Real.sqrt δ * Real.sqrt δ) * (1 / Real.sqrt δ) := by rw [Real.mul_self_sqrt hδ0.le]
    _ = 2 * Real.sqrt δ := by field_simp [hsq_pos.ne']

/-- **Mean-shifted compressible-vector exponential invertibility for injective row-submatrices**:
for any finitely supported probability measure `μ` on `ℝ` with `maxPointMass μ < 1`, there exist
universal constants `δ, ρ ∈ (0, 1/2]` and `c₀, c₁ > 0` (depending only on `μ` and `S`) such that
for every `n ≥ 2`, every injective row selection `r : Fin m → Fin n` with `n ≤ 4 * (m / 2)`, and
every i.i.d. `n × n` matrix `M` with law `μ`:
`P(∃ v ∈ compressibleVectors n δ ρ, ‖(M.submatrix r id) v‖₂ ≤ c₀ √n) ≤ 4 exp(-c₁ n)`. -/
theorem exists_submatrix_compressible_invertibility_exp_tail (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ_lt : maxPointMass μ < 1) {S : Finset ℝ}
    (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ δ ρ c₀ c₁ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < c₀ ∧ 0 < c₁ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n m : ℕ}, 2 ≤ n → n ≤ 4 * (m / 2) → ∀ {r : Fin m → Fin n}, Function.Injective r →
        ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIIDMatrix P M μ →
        P.real {ω | ∃ v ∈ compressibleVectors n δ ρ,
            ‖WithLp.toLp 2 ((M ω).submatrix r id *ᵥ v.ofLp)‖ ≤ c₀ * Real.sqrt n} ≤
          4 * Real.exp (-c₁ * (n : ℝ)) := by
  classical
  obtain ⟨K, hK_pos, c_op, hc_op, hop_tail⟩ := exists_centered_opNorm_exp_tail μ hsupp
  obtain ⟨c₀', hc₀', c₂', hc₂', hproj_tail⟩ :=
    exists_submatrix_meanCenterProj_exp_tail μ hμ_lt hsupp
  set c₀ : ℝ := c₀' / 2
  set ρ : ℝ := min (1 / 2) (c₀' / (8 * K))
  set ε : ℝ := min (1 / 2) (c₀' / (8 * K))
  have hc₀_pos : 0 < c₀ := by positivity
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ_le : ρ ≤ 1 / 2 := min_le_left _ _
  have hε_pos : 0 < ε := hρ_pos
  have hε_le : ε ≤ 1 / 2 := hρ_le
  have h2Kρ : 2 * K * ρ ≤ c₀' / 4 := by
    have h1 : ρ ≤ c₀' / (8 * K) := min_le_right _ _
    have h2 : 8 * K * ρ ≤ c₀' := by linarith [(le_div_iff₀ (by positivity : 0 < 8 * K)).mp h1]
    linarith
  have h2Kε : 2 * K * ε ≤ c₀' / 4 := h2Kρ
  set M_ent : ℝ := 3 + Real.log (1 + 2 / ε)
  have hlogε_nn : 0 ≤ Real.log (1 + 2 / ε) :=
    Real.log_nonneg (by linarith [div_pos zero_lt_two hε_pos])
  have hMent_pos : 0 < M_ent := by linarith
  set δ : ℝ := min (1 / 2) ((c₂' / (2 * M_ent)) ^ 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (sq_pos_of_pos (by positivity))
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_ent : δ * (1 + Real.log (1 / δ) + Real.log (1 + 2 / ε)) ≤ c₂' / 2 := by
    have hsqrt_le : Real.sqrt δ ≤ c₂' / (2 * M_ent) :=
      (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
    have hδ_le_sqrt : δ ≤ Real.sqrt δ :=
      (Real.sqrt_sq hδ_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    calc δ * (1 + Real.log (1 / δ) + Real.log (1 + 2 / ε))
        = δ * (1 + Real.log (1 + 2 / ε)) + δ * Real.log (1 / δ) := by ring
      _ ≤ Real.sqrt δ * (1 + Real.log (1 + 2 / ε)) + 2 * Real.sqrt δ :=
          add_le_add (mul_le_mul_of_nonneg_right hδ_le_sqrt (by linarith))
            (mul_log_inv_le_two_sqrt hδ_pos)
      _ = Real.sqrt δ * M_ent := by dsimp [M_ent]; ring
      _ ≤ (c₂' / (2 * M_ent)) * M_ent := by gcongr
      _ = c₂' / 2 := by field_simp [hMent_pos.ne']
  set c₁ : ℝ := min c_op (c₂' / 2)
  refine ⟨δ, ρ, c₀, c₁, hδ_pos, hδ_le, hρ_pos, hρ_le, hc₀_pos, lt_min hc_op (by positivity), ?_⟩
  intro Ω _ P _ n m hn hmn r hr M hM
  set m₀ : ℝ := ∫ x, x ∂μ
  let M₀ : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ M ω - Matrix.of (fun _ _ ↦ m₀)
  let A : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦ (M ω).submatrix r id
  let A₀ : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦ (M₀ ω).submatrix r id
  set k : ℕ := ⌊δ * (n : ℝ)⌋₊
  have hk_le_real : (k : ℝ) ≤ δ * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_le_n : k ≤ n := by exact_mod_cast (hk_le_real.trans (by nlinarith) : (k : ℝ) ≤ (n : ℝ))
  let W : Finset (Fin n) → Submodule ℝ (EuclideanSpace ℝ (Fin n)) := fun I ↦
    Submodule.span ℝ (Set.range fun i : I ↦ (PiLp.single 2 i.1 (1 : ℝ) : EuclideanSpace ℝ (Fin n)))
  let netOf : Finset (Fin n) → Finset (EuclideanSpace ℝ (Fin n)) := fun I ↦
    let N₀ := (exists_net_closedBall_submodule (W I) zero_lt_one hε_pos).choose
    (N₀.filter fun z ↦ (1 / 2 : ℝ) ≤ ‖z‖).image fun z ↦ ‖z‖⁻¹ • z
  have hnet_norm : ∀ I, ∀ w ∈ netOf I, ‖w‖ = 1 := by
    intro I w hw; rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    have hz_pos : 0 < ‖z‖ := by linarith [(Finset.mem_filter.mp hz).2]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz_pos.ne']
  have hnet_card : ∀ I : Finset (Fin n), I.card = k → ((netOf I).card : ℝ) ≤ (1 + 2 / ε) ^ k := by
    intro I hI
    have hbase := (exists_net_closedBall_submodule (W I) zero_lt_one hε_pos).choose_spec.2.2
    have hge1 : (1 : ℝ) ≤ 1 + 2 / ε := by linarith [div_pos zero_lt_two hε_pos]
    have hcard_le : ((netOf I).card : ℝ) ≤
        ((exists_net_closedBall_submodule (W I) zero_lt_one hε_pos).choose.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_image_le.trans (Finset.card_filter_le _ _))
    calc ((netOf I).card : ℝ)
        ≤ (1 + 2 / ε) ^ Module.finrank ℝ (W I) := by simpa only [mul_one] using hcard_le.trans hbase
      _ ≤ (1 + 2 / ε) ^ k := pow_le_pow_right₀ hge1 ((coordSubspace_finrank I).trans_eq hI)
  let 𝒩 : Finset (EuclideanSpace ℝ (Fin n)) :=
    (Finset.powersetCard k (Finset.univ : Finset (Fin n))).biUnion netOf
  have h𝒩_norm : ∀ w ∈ 𝒩, ‖w‖ = 1 := fun w hw ↦ by
    rcases Finset.mem_biUnion.mp hw with ⟨I, _, hwI⟩; exact hnet_norm I w hwI
  have hnorm_unit_diff : ∀ {a b : EuclideanSpace ℝ (Fin n)}, ‖a‖ = 1 → 0 < ‖b‖ →
      ‖b - ‖b‖⁻¹ • b‖ ≤ ‖a - b‖ := by
    intro a b ha hb
    have heq : b - ‖b‖⁻¹ • b = (1 - ‖b‖⁻¹) • b := by rw [sub_smul, one_smul]
    rw [heq, norm_smul, Real.norm_eq_abs]
    calc |1 - ‖b‖⁻¹| * ‖b‖
        = |1 - ‖b‖⁻¹| * |‖b‖| := by rw [abs_of_pos hb]
      _ = |(1 - ‖b‖⁻¹) * ‖b‖| := (abs_mul _ _).symm
      _ = |‖b‖ - 1| := by rw [sub_mul, one_mul, inv_mul_cancel₀ hb.ne']
      _ = |‖a‖ - ‖b‖| := by rw [ha, abs_sub_comm]
      _ ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
  have h𝒩_cov : ∀ x ∈ compressibleVectors n δ ρ, ∃ w ∈ 𝒩, ‖x - w‖ ≤ 2 * ρ + 2 * ε := by
    intro x hx
    rcases mem_compressibleVectors_iff.mp hx with ⟨hx1, y, hy, hxy⟩
    have hy_pos : 0 < ‖y‖ := by linarith [norm_sub_norm_le x y]
    let u : EuclideanSpace ℝ (Fin n) := ‖y‖⁻¹ • y
    have hu_norm : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy_pos.ne']
    have hxu : ‖x - u‖ ≤ 2 * ρ := by
      have h1 : ‖x - u‖ ≤ ‖x - y‖ + ‖y - u‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - u)
      linarith [hnorm_unit_diff hx1 hy_pos]
    let suppU : Finset (Fin n) := Finset.univ.filter fun i ↦ u.ofLp i ≠ 0
    have hsuppU_card : suppU.card ≤ k :=
      Nat.le_floor (mem_sparseVectors_iff.mp (smul_mem_sparseVectors (by positivity) ‖y‖⁻¹ hy))
    obtain ⟨I, hsubI, hI_card⟩ := Finset.exists_superset_card_eq hsuppU_card
      (by simp [hk_le_n] : k ≤ (Finset.univ : Finset (Fin n)).card)
    have huW : u ∈ W I := mem_coordSubspace_of_support_subset fun i hi ↦
      hsubI (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    obtain ⟨z, hzN, huz⟩ :=
      (exists_net_closedBall_submodule (W I) zero_lt_one hε_pos).choose_spec.2.1 u huW hu_norm.le
    have hz_ge : (1 / 2 : ℝ) ≤ ‖z‖ := by linarith [norm_sub_norm_le u z]
    have hz_pos : 0 < ‖z‖ := by linarith
    let w : EuclideanSpace ℝ (Fin n) := ‖z‖⁻¹ • z
    have hxw : ‖x - w‖ ≤ 2 * ρ + 2 * ε := by
      have h1 : ‖u - w‖ ≤ ‖u - z‖ + ‖z - w‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (u - z) (z - w)
      have h2 : ‖x - w‖ ≤ ‖x - u‖ + ‖u - w‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x - u) (u - w)
      linarith [hnorm_unit_diff hu_norm hz_pos]
    exact ⟨w, Finset.mem_biUnion.mpr ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I,
      hI_card⟩,
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hzN, hz_ge⟩)⟩, hxw⟩
  have h𝒩_card : (𝒩.card : ℝ) ≤ Real.exp ((c₂' / 2) * (n : ℝ)) := by
    have h1 : (𝒩.card : ℝ) ≤
        ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ((netOf I).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ((netOf I).card : ℝ) ≤
        (n.choose k : ℝ) * (1 + 2 / ε) ^ k :=
      (Finset.sum_le_sum fun I hI ↦ hnet_card I (Finset.mem_powersetCard.mp hI).2).trans_eq <| by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    have h3 : (1 + 2 / ε) ^ k ≤ Real.exp (δ * Real.log (1 + 2 / ε) * (n : ℝ)) := by
      have hpos : 0 < 1 + 2 / ε := by linarith [div_pos zero_lt_two hε_pos]
      calc (1 + 2 / ε) ^ k
          = (Real.exp (Real.log (1 + 2 / ε))) ^ k := by rw [Real.exp_log hpos]
        _ = Real.exp ((k : ℝ) * Real.log (1 + 2 / ε)) := (Real.exp_nat_mul _ k).symm
        _ ≤ Real.exp (δ * Real.log (1 + 2 / ε) * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
    calc (𝒩.card : ℝ)
        ≤ (n.choose k : ℝ) * (1 + 2 / ε) ^ k := h1.trans h2
      _ ≤ Real.exp ((δ + δ * Real.log (1 / δ)) * (n : ℝ)) *
            Real.exp (δ * Real.log (1 + 2 / ε) * (n : ℝ)) :=
          mul_le_mul (choose_le_exp_entropy hδ_pos (by linarith) hk_le_real) h3
            (by positivity) (Real.exp_pos _).le
      _ = Real.exp (δ * (1 + Real.log (1 / δ) + Real.log (1 + 2 / ε)) * (n : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((c₂' / 2) * (n : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hδ_ent (Nat.cast_nonneg n))
  have hsub : {ω | ∃ v ∈ compressibleVectors n δ ρ,
        ‖WithLp.toLp 2 (A ω *ᵥ v.ofLp)‖ ≤ c₀ * Real.sqrt n} ⊆
      {ω | K * Real.sqrt n < Matrix.spectralNorm (M₀ ω)} ∪
        ⋃ w ∈ 𝒩, {ω | ‖meanCenterProj (WithLp.toLp 2 (A ω *ᵥ w.ofLp))‖ ≤ c₀' * Real.sqrt n} := by
    intro ω ⟨x, hx_comp, hAx⟩
    by_cases hop : K * Real.sqrt n < Matrix.spectralNorm (M₀ ω)
    · exact Or.inl hop
    · right; push Not at hop
      obtain ⟨w, hw𝒩, hxw⟩ := h𝒩_cov x hx_comp
      refine Set.mem_iUnion₂.mpr ⟨w, hw𝒩, ?_⟩
      simp only [Set.mem_ofPred_eq]
      have hA₀_op : Matrix.spectralNorm (A₀ ω) ≤ K * Real.sqrt n :=
        (spectralNorm_submatrix_le (M₀ ω) hr Function.injective_id).trans hop
      have hA₀_eq : ∀ u : EuclideanSpace ℝ (Fin n),
          meanCenterProj (WithLp.toLp 2 (A ω *ᵥ u.ofLp)) =
            meanCenterProj (WithLp.toLp 2 (A₀ ω *ᵥ u.ofLp)) := fun u ↦ by
        have hmat : A₀ ω = A ω - Matrix.of (fun _ _ ↦ m₀) := by ext i j; simp [A₀, A, M₀]
        rw [hmat, meanCenterProj_mulVec_sub_const]
      have hdiff_vec : meanCenterProj (WithLp.toLp 2 (A₀ ω *ᵥ w.ofLp)) =
          meanCenterProj (WithLp.toLp 2 (A₀ ω *ᵥ x.ofLp)) -
            meanCenterProj (WithLp.toLp 2 (A₀ ω *ᵥ (x - w).ofLp)) := by
        have hlin : WithLp.toLp 2 (A₀ ω *ᵥ w.ofLp) =
            WithLp.toLp 2 (A₀ ω *ᵥ x.ofLp) - WithLp.toLp 2 (A₀ ω *ᵥ (x - w).ofLp) := by
          apply WithLp.ofLp_injective 2; ext i
          simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.mulVec, dotProduct, mul_sub,
            Finset.sum_sub_distrib]; ring
        rw [hlin, meanCenterProj_sub]
      have h1 : ‖meanCenterProj (WithLp.toLp 2 (A₀ ω *ᵥ x.ofLp))‖ ≤ c₀ * Real.sqrt n := by
        rw [← hA₀_eq x]; exact (norm_meanCenterProj_le _).trans hAx
      have h2 : ‖meanCenterProj (WithLp.toLp 2 (A₀ ω *ᵥ (x - w).ofLp))‖ ≤
          (K * (2 * ρ + 2 * ε)) * Real.sqrt n := by
        calc ‖meanCenterProj (WithLp.toLp 2 (A₀ ω *ᵥ (x - w).ofLp))‖
            ≤ ‖WithLp.toLp 2 (A₀ ω *ᵥ (x - w).ofLp)‖ := norm_meanCenterProj_le _
          _ ≤ Matrix.spectralNorm (A₀ ω) * ‖x - w‖ := norm_mulVec_le_spectralNorm_mul _ _
          _ ≤ (K * Real.sqrt n) * (2 * ρ + 2 * ε) :=
              mul_le_mul hA₀_op hxw (norm_nonneg _) (by positivity)
          _ = (K * (2 * ρ + 2 * ε)) * Real.sqrt n := by ring
      have htri : ‖meanCenterProj (WithLp.toLp 2 (A ω *ᵥ w.ofLp))‖ ≤
          ‖meanCenterProj (WithLp.toLp 2 (A₀ ω *ᵥ x.ofLp))‖ +
            ‖meanCenterProj (WithLp.toLp 2 (A₀ ω *ᵥ (x - w).ofLp))‖ := by
        rw [hA₀_eq w, hdiff_vec]; exact norm_sub_le _ _
      have hcoeff : c₀ + K * (2 * ρ + 2 * ε) ≤ c₀' := by dsimp [c₀]; linarith
      have hmul := mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg n)
      rw [add_mul] at hmul; linarith
  have hnet_tail : P.real (⋃ w ∈ 𝒩,
        {ω | ‖meanCenterProj (WithLp.toLp 2 (A ω *ᵥ w.ofLp))‖ ≤ c₀' * Real.sqrt n}) ≤
      Real.exp (-(c₂' / 2) * (n : ℝ)) := by
    calc P.real (⋃ w ∈ 𝒩,
            {ω | ‖meanCenterProj (WithLp.toLp 2 (A ω *ᵥ w.ofLp))‖ ≤ c₀' * Real.sqrt n})
        ≤ ∑ w ∈ 𝒩, P.real {ω | ‖meanCenterProj (WithLp.toLp 2 (A ω *ᵥ w.ofLp))‖ ≤
            c₀' * Real.sqrt n} := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _w ∈ 𝒩, Real.exp (-c₂' * (n : ℝ)) :=
          Finset.sum_le_sum fun w hw ↦ hproj_tail (by omega) hmn hr hM (h𝒩_norm w hw)
      _ = (𝒩.card : ℝ) * Real.exp (-c₂' * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp ((c₂' / 2) * (n : ℝ)) * Real.exp (-c₂' * (n : ℝ)) := by gcongr
      _ = Real.exp (-(c₂' / 2) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  have hop_bd := hop_tail (by omega : 1 ≤ n) hM
  have hexp1 : Real.exp (-c_op * (n : ℝ)) ≤ Real.exp (-c₁ * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left c_op (c₂' / 2)])
  have hexp2 : Real.exp (-(c₂' / 2) * (n : ℝ)) ≤ Real.exp (-c₁ * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right c_op (c₂' / 2)])
  calc P.real {ω | ∃ v ∈ compressibleVectors n δ ρ,
          ‖WithLp.toLp 2 (A ω *ᵥ v.ofLp)‖ ≤ c₀ * Real.sqrt n}
      ≤ P.real ({ω | K * Real.sqrt n < Matrix.spectralNorm (M₀ ω)} ∪
          ⋃ w ∈ 𝒩, {ω | ‖meanCenterProj (WithLp.toLp 2 (A ω *ᵥ w.ofLp))‖ ≤ c₀' * Real.sqrt n}) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real {ω | K * Real.sqrt n < Matrix.spectralNorm (M₀ ω)} +
          P.real (⋃ w ∈ 𝒩,
            {ω | ‖meanCenterProj (WithLp.toLp 2 (A ω *ᵥ w.ofLp))‖ ≤ c₀' * Real.sqrt n}) :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-c_op * (n : ℝ)) + Real.exp (-(c₂' / 2) * (n : ℝ)) := by linarith
    _ ≤ 4 * Real.exp (-c₁ * (n : ℝ)) := by linarith [Real.exp_pos (-c₁ * (n : ℝ))]

/-- **Main compressible-vector exponential invertibility theorem**: for every Borel probability
measure `μ` on `ℝ` with `maxPointMass μ < 1` and finite support `S : Finset ℝ`, there exist
universal constants `δ, ρ ∈ (0, 1/2]`, `c₀, c₁ > 0`, and `N₀ ≥ 2` such that for all `n ≥ N₀` and
every i.i.d. `n × n` matrix `M` with entry law `μ`,
`P(∃ v ∈ compressibleVectors n δ ρ, ‖M v‖₂ ≤ c₀ √n) ≤ 4 exp(-c₁ n)`. -/
theorem exists_compressible_invertibility_exp_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_lt : maxPointMass μ < 1) {S : Finset ℝ} (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ δ ρ c₀ c₁ : ℝ, ∃ N₀ : ℕ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < c₀ ∧ 0 < c₁ ∧
      2 ≤ N₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ}, N₀ ≤ n → ∀ {M : Ω → Matrix (Fin n) (Fin n) ℝ}, IsIIDMatrix P M μ →
        P.real {ω | ∃ v ∈ compressibleVectors n δ ρ,
            ‖WithLp.toLp 2 (M ω *ᵥ v.ofLp)‖ ≤ c₀ * Real.sqrt n} ≤
          4 * Real.exp (-c₁ * (n : ℝ)) := by
  obtain ⟨δ, ρ, c₀, c₁, hδ0, hδ1, hρ0, hρ1, hc₀, hc₁, hsub⟩ :=
    exists_submatrix_compressible_invertibility_exp_tail μ hμ_lt hsupp
  refine ⟨δ, ρ, c₀, c₁, 2, hδ0, hδ1, hρ0, hρ1, hc₀, hc₁, le_rfl, ?_⟩
  intro Ω _ P _ n hn M hM
  simpa using hsub hn (by omega : n ≤ 4 * (n / 2)) Function.injective_id hM

/-- **Row-deleted `n × (n + 1)` compressible-vector exponential invertibility**: for every finitely
supported probability measure `μ` on `ℝ` with `maxPointMass μ < 1`, deleting any single row `i₀`
from an i.i.d. `(n + 1) × (n + 1)` matrix `M` preserves the exponential compressible-vector
invertibility bound for all `n ≥ 2`. -/
theorem exists_deleteRow_compressible_invertibility_exp_tail (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ_lt : maxPointMass μ < 1) {S : Finset ℝ}
    (hsupp : μ (S : Set ℝ)ᶜ = 0) :
    ∃ δ ρ c₀ c₁ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < c₀ ∧ 0 < c₁ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n : ℕ}, 2 ≤ n → ∀ (i₀ : Fin (n + 1)) {M : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ},
        IsIIDMatrix P M μ →
        P.real {ω | ∃ v ∈ compressibleVectors (n + 1) δ ρ,
            ‖WithLp.toLp 2 ((M ω).submatrix i₀.succAbove id *ᵥ v.ofLp)‖ ≤
              c₀ * Real.sqrt (n + 1 : ℕ)} ≤
          4 * Real.exp (-c₁ * ((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨δ, ρ, c₀, c₁, hδ0, hδ1, hρ0, hρ1, hc₀, hc₁, hsub⟩ :=
    exists_submatrix_compressible_invertibility_exp_tail μ hμ_lt hsupp
  refine ⟨δ, ρ, c₀, c₁, hδ0, hδ1, hρ0, hρ1, hc₀, hc₁, ?_⟩
  intro Ω _ P _ n hn i₀ M hM
  exact hsub (by omega) (by omega) i₀.succAbove_right_injective hM

end CompressibleInvertibility

/-! ### 4. Compressible/incompressible split and distance-to-hyperplane reduction -/

section DistanceReduction

/-- Transposing an i.i.d. random matrix preserves `IsIIDMatrix`. -/
theorem IsIIDMatrix.transpose {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} (hM : IsIIDMatrix P M μ) :
    IsIIDMatrix P (fun ω ↦ (M ω)ᵀ) μ :=
  ⟨fun i j ↦ hM.measurable_entry j i,
    hM.indep_entries.precomp Prod.swap_injective,
    fun i j ↦ hM.map_entry j i⟩

/-- Transposition preserves `Matrix.smallestSingularValue` of a square real matrix. -/
theorem smallestSingularValue_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Mᵀ.smallestSingularValue = M.smallestSingularValue := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Matrix.smallestSingularValue_of_isEmpty]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    by_cases hdet : M.det = 0
    · rw [Matrix.smallestSingularValue_eq_zero_of_det_eq_zero hdet,
        Matrix.smallestSingularValue_eq_zero_of_det_eq_zero (by rwa [Matrix.det_transpose])]
    · have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
      have hunitT : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
      have hinv_norm : ∀ (A : Matrix (Fin n) (Fin n) ℝ), IsUnit A.det →
          Matrix.spectralNorm A⁻¹ = A.smallestSingularValue⁻¹ := fun A hA ↦ by
        have hpos : 0 < A.smallestSingularValue :=
          (Matrix.smallestSingularValue_pos_iff_isUnit A).mpr hA
        apply le_antisymm
        · exact (Matrix.spectralNorm_le_iff (inv_nonneg.mpr hpos.le)).mpr fun w ↦ by
            simpa [Matrix.toLpLin_apply] using Matrix.norm_inv_mulVec_le hA w
        · obtain ⟨v, hv1, hvmin⟩ := Matrix.exists_norm_eq_one_and_eq_smallestSingularValue A
          let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A *ᵥ v.ofLp)
          have hinvw : WithLp.toLp 2 (A⁻¹ *ᵥ w.ofLp) = v := by
            apply WithLp.ofLp_injective 2; change A⁻¹ *ᵥ (A *ᵥ v.ofLp) = v.ofLp
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
          have hle := norm_mulVec_le_spectralNorm_mul A⁻¹ w
          rw [hinvw, hv1, hvmin] at hle
          exact (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)
      exact inv_injective <| by
        rw [← hinv_norm Mᵀ hunitT, ← hinv_norm M hunit, ← Matrix.transpose_nonsing_inv,
          Matrix.spectralNorm_transpose]

/-- The joint entry law of any `IsIIDMatrix P M μ` equals `iidMatrixMeasure n μ`. -/
theorem IsIIDMatrix.map_entries_eq_iidMatrixMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {M : Ω → Matrix (Fin n) (Fin n) ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hM : IsIIDMatrix P M μ) :
    P.map (fun ω (ij : Fin n × Fin n) ↦ M ω ij.1 ij.2) = iidMatrixMeasure n μ := by
  have hΦ : Measurable (fun ω (ij : Fin n × Fin n) ↦ M ω ij.1 ij.2) :=
    Measurable.of_eval fun ij ↦ hM.measurable_entry ij.1 ij.2
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hΦ (MeasurableSet.univ_pi hs)]
  have hpre : (fun ω (ij : Fin n × Fin n) ↦ M ω ij.1 ij.2) ⁻¹' Set.univ.pi s =
      ⋂ ij ∈ (Finset.univ : Finset (Fin n × Fin n)), (fun ω ↦ M ω ij.1 ij.2) ⁻¹' s ij := by
    ext ω; simp
  rw [hpre, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hM.indep_entries) Finset.univ
    (fun ij _ ↦ hs ij)]
  refine Finset.prod_congr rfl fun ij _ ↦ ?_
  rw [← Measure.map_apply (hM.measurable_entry ij.1 ij.2) (hs ij), hM.map_entry ij.1 ij.2]

/-- **Smallest-singular-value compressible/incompressible split**: for any `n ≥ 1` and parameters
`δ, ρ, t : ℝ`, the event `σ_min(M) ≤ t` is covered by the union of the compressible and
incompressible small-ball events. -/
theorem measureReal_smallestSingularValue_le_compressible_add_incompressible {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} (hn : 1 ≤ n)
    (M : Ω → Matrix (Fin n) (Fin n) ℝ) (δ ρ t : ℝ) :
    P.real {ω | (M ω).smallestSingularValue ≤ t} ≤
      P.real {ω | ∃ v ∈ compressibleVectors n δ ρ, ‖WithLp.toLp 2 (M ω *ᵥ v.ofLp)‖ ≤ t} +
        P.real {ω | ∃ v ∈ incompressibleVectors n δ ρ, ‖WithLp.toLp 2 (M ω *ᵥ v.ofLp)‖ ≤ t} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsub : {ω | (M ω).smallestSingularValue ≤ t} ⊆
      {ω | ∃ v ∈ compressibleVectors n δ ρ, ‖WithLp.toLp 2 (M ω *ᵥ v.ofLp)‖ ≤ t} ∪
        {ω | ∃ v ∈ incompressibleVectors n δ ρ, ‖WithLp.toLp 2 (M ω *ᵥ v.ofLp)‖ ≤ t} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    obtain ⟨v, hv1, hvmin⟩ := Matrix.exists_norm_eq_one_and_eq_smallestSingularValue (M ω)
    have hv_mem : v ∈ compressibleVectors n δ ρ ∪ incompressibleVectors n δ ρ := by
      rw [compressibleVectors_union_incompressibleVectors]; exact hv1
    rcases hv_mem with hc | hi
    · exact Or.inl ⟨v, hc, hvmin.le.trans hω⟩
    · exact Or.inr ⟨v, hi, hvmin.le.trans hω⟩
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)

private lemma measurableSet_colDist_le {n : ℕ} (i : Fin n) (r : ℝ) :
    MeasurableSet {A : Matrix (Fin n) (Fin n) ℝ |
      Metric.infDist (WithLp.toLp 2 fun k ↦ A k i)
        (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ i} ↦
          WithLp.toLp 2 fun k ↦ A k j.1)) ≤ r} := by
  let S : Set (Matrix (Fin n) (Fin n) ℝ) :=
    ⋂ m : ℕ, ⋃ q : ({j : Fin n // j ≠ i} → ℚ),
      {A : Matrix (Fin n) (Fin n) ℝ |
        ‖(WithLp.toLp 2 fun k ↦ A k i) -
            ∑ j : {j : Fin n // j ≠ i}, (q j : ℝ) • WithLp.toLp 2 (fun k ↦ A k j.1)‖ <
          r + 1 / ((m : ℝ) + 1)}
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun q ↦ ?_
    have hcol_cont : ∀ j : Fin n,
        Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ WithLp.toLp 2 (fun k : Fin n ↦ A k j) :=
      fun j ↦ (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (continuous_pi fun k ↦ (continuous_apply j).comp (continuous_apply k))
    have hsum_cont : ∀ s : Finset {j : Fin n // j ≠ i},
        Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦
          ∑ j ∈ s, (q j : ℝ) • WithLp.toLp 2 (fun k : Fin n ↦ A k j.1) := by
      classical
      intro s; induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_const : Continuous fun _ : Matrix (Fin n) (Fin n) ℝ ↦
          (q a : ℝ)).smul (hcol_cont a.1)).add ih
    exact (isOpen_lt (Continuous.norm ((hcol_cont i).sub (hsum_cont Finset.univ)))
      continuous_const).measurableSet
  have hEq : {A : Matrix (Fin n) (Fin n) ℝ |
      Metric.infDist (WithLp.toLp 2 fun k ↦ A k i)
        (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ i} ↦
          WithLp.toLp 2 fun k ↦ A k j.1)) ≤ r} = S := by
    ext A; simp only [Set.mem_ofPred_eq, S, Set.mem_iInter, Set.mem_iUnion]
    let c : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 fun k ↦ A k j
    let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ i} ↦ c j.1)
    constructor
    · intro hle m
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      obtain ⟨w, hwH, hdist⟩ := (Metric.infDist_lt_iff ⟨0, H.zero_mem⟩).mp (by linarith :
        Metric.infDist (c i) (H : Set (EuclideanSpace ℝ (Fin n))) < r + 1 / ((m : ℝ) + 1))
      rw [dist_eq_norm] at hdist
      obtain ⟨t, rfl⟩ : ∃ t : {j : Fin n // j ≠ i} → ℝ,
          w = ∑ j : {j : Fin n // j ≠ i}, t j • c j.1 := by
        have hw' : w ∈ Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ i} ↦ c j.1) := hwH
        rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw' with ⟨t, ht⟩
        exact ⟨t, ht.symm⟩
      set δ₀ : ℝ := r + 1 / ((m : ℝ) + 1) - ‖c i - ∑ j, t j • c j.1‖
      have hδ₀_pos : 0 < δ₀ := by linarith
      set C : ℝ := 1 + ∑ j : {j : Fin n // j ≠ i}, ‖c j.1‖
      have hC_pos : 0 < C := by
        linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : {j : Fin n // j ≠ i}) _ ↦
          norm_nonneg (c j.1)]
      have happrox : ∀ j : {j : Fin n // j ≠ i}, ∃ q : ℚ, |t j - (q : ℝ)| < δ₀ / (2 * C) :=
        fun j ↦ by
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
            (sub_lt_self (t j) (div_pos hδ₀_pos (by positivity : (0 : ℝ) < 2 * C)))
          exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      choose q hq using happrox
      refine ⟨q, ?_⟩
      have hdiff_le : ‖(c i - ∑ j, (q j : ℝ) • c j.1) - (c i - ∑ j, t j • c j.1)‖ ≤ δ₀ / 2 := by
        have heq : (c i - ∑ j, (q j : ℝ) • c j.1) - (c i - ∑ j, t j • c j.1) =
            ∑ j : {j : Fin n // j ≠ i}, (t j - (q j : ℝ)) • c j.1 := by
          rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_smul]
        rw [heq]
        calc ‖∑ j : {j : Fin n // j ≠ i}, (t j - (q j : ℝ)) • c j.1‖
            ≤ ∑ j : {j : Fin n // j ≠ i}, ‖(t j - (q j : ℝ)) • c j.1‖ := norm_sum_le _ _
          _ = ∑ j : {j : Fin n // j ≠ i}, |t j - (q j : ℝ)| * ‖c j.1‖ :=
              Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ j : {j : Fin n // j ≠ i}, (δ₀ / (2 * C)) * ‖c j.1‖ :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hq j).le (norm_nonneg _)
          _ = (δ₀ / (2 * C)) * ∑ j : {j : Fin n // j ≠ i}, ‖c j.1‖ := (Finset.mul_sum _ _ _).symm
          _ ≤ (δ₀ / (2 * C)) * C :=
              mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (by positivity)
          _ = δ₀ / 2 := by field_simp [hC_pos.ne']
      have htri := norm_add_le (c i - ∑ j, t j • c j.1)
        ((c i - ∑ j, (q j : ℝ) • c j.1) - (c i - ∑ j, t j • c j.1))
      rw [add_sub_cancel] at htri; linarith
    · intro hall
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hq⟩ := hall m
      have hwH : (∑ j : {j : Fin n // j ≠ i}, (q j : ℝ) • c j.1) ∈ H :=
        Submodule.sum_mem H fun j _ ↦ Submodule.smul_mem H _ (Submodule.subset_span ⟨j, rfl⟩)
      have hinf := Metric.infDist_le_dist_of_mem hwH (x := c i)
      rw [dist_eq_norm] at hinf; linarith
  rwa [hEq]

/-- **Column-exchangeable Rudelson–Vershynin incompressible distance reduction** (sharp `2 / δ`
factor): for any `n ≥ 1`, any i.i.d. `n × n` matrix `M` with entry law `μ`, and `δ > 0`, `ρ > 0`:
`P(∃ v ∈ incompressibleVectors n δ ρ, ‖M v‖₂ ≤ ε / √n) ≤ (2 / δ) * P(d_0(M) ≤ ε √2 / ρ)`. -/
theorem IsIIDMatrix.measureReal_exists_incompressible_le_col_dist_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hM : IsIIDMatrix P M μ) {δ ρ ε : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) :
    P.real {ω | ∃ v ∈ incompressibleVectors n δ ρ,
        ‖WithLp.toLp 2 (M ω *ᵥ v.ofLp)‖ ≤ ε / Real.sqrt n} ≤
      (2 / δ) * P.real {ω | Metric.infDist (WithLp.toLp 2 fun k ↦ M ω k ⟨0, hn⟩)
        (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ ⟨0, hn⟩} ↦
          WithLp.toLp 2 fun k ↦ M ω k j.1)) ≤ ε * Real.sqrt 2 / ρ} := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hbase := measureReal_exists_incompressible_le_of_col_dist (P := P) M
    (ε := ε / Real.sqrt n) hδ hρ
  have hrad : (ε / Real.sqrt n) * Real.sqrt (2 * (n : ℝ)) / ρ = ε * Real.sqrt 2 / ρ := by
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    rw [Real.sqrt_mul zero_le_two]; field_simp [hsn_pos.ne', hρ.ne']
  have hmeasM : Measurable M :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hM.measurable_entry i j
  have hcol_eq : ∀ i : Fin n,
      P.real {ω | Metric.infDist (WithLp.toLp 2 fun k ↦ M ω k i)
        (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ i} ↦
          WithLp.toLp 2 fun k ↦ M ω k j.1)) ≤ ε * Real.sqrt 2 / ρ} =
      P.real {ω | Metric.infDist (WithLp.toLp 2 fun k ↦ M ω k i₀)
        (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ i₀} ↦
          WithLp.toLp 2 fun k ↦ M ω k j.1)) ≤ ε * Real.sqrt 2 / ρ} := by
    intro i
    let σ : Equiv.Perm (Fin n) := Equiv.swap i₀ i
    let Mσ : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ (M ω).submatrix id σ
    have hMσ : IsIIDMatrix P Mσ μ := hM.submatrix_prod Function.injective_id σ.injective
    have hmeasMσ : Measurable Mσ :=
      Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ hMσ.measurable_entry a b
    have hmap_eq : P.map Mσ = P.map M := by
      have htoM : Measurable (iidMatrixVar n) :=
        Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ measurable_pi_apply (a, b)
      have hΦ1 : Measurable (fun ω (ij : Fin n × Fin n) ↦ Mσ ω ij.1 ij.2) :=
        Measurable.of_eval fun ij ↦ hMσ.measurable_entry ij.1 ij.2
      have hΦ2 : Measurable (fun ω (ij : Fin n × Fin n) ↦ M ω ij.1 ij.2) :=
        Measurable.of_eval fun ij ↦ hM.measurable_entry ij.1 ij.2
      have hc1 : Mσ = iidMatrixVar n ∘ (fun ω (ij : Fin n × Fin n) ↦ Mσ ω ij.1 ij.2) := by
        ext ω a b; rfl
      have hc2 : M = iidMatrixVar n ∘ (fun ω (ij : Fin n × Fin n) ↦ M ω ij.1 ij.2) := by
        ext ω a b; rfl
      rw [hc1, hc2, ← Measure.map_map htoM hΦ1, ← Measure.map_map htoM hΦ2,
        IsIIDMatrix.map_entries_eq_iidMatrixMeasure hMσ,
        IsIIDMatrix.map_entries_eq_iidMatrixMeasure hM]
    let E₀ : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {A | Metric.infDist (WithLp.toLp 2 fun k ↦ A k i₀)
        (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ i₀} ↦
          WithLp.toLp 2 fun k ↦ A k j.1)) ≤ ε * Real.sqrt 2 / ρ}
    have hE₀_meas : MeasurableSet E₀ := measurableSet_colDist_le i₀ (ε * Real.sqrt 2 / ρ)
    have hpre_eq : Mσ ⁻¹' E₀ =
        {ω | Metric.infDist (WithLp.toLp 2 fun k ↦ M ω k i)
          (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ i} ↦
            WithLp.toLp 2 fun k ↦ M ω k j.1)) ≤ ε * Real.sqrt 2 / ρ} := by
      ext ω
      simp only [Set.mem_preimage, E₀, Set.mem_ofPred_eq, Mσ, Matrix.submatrix_apply, id_eq]
      have hcol0 : (fun k : Fin n ↦ M ω k (σ i₀)) = fun k ↦ M ω k i := by ext k; simp [σ]
      have hrange : Set.range (fun j : {j : Fin n // j ≠ i₀} ↦
            WithLp.toLp 2 fun k ↦ M ω k (σ j.1)) =
          Set.range (fun j : {j : Fin n // j ≠ i} ↦ WithLp.toLp 2 fun k ↦ M ω k j.1) := by
        ext x; constructor
        · rintro ⟨⟨j, hj⟩, rfl⟩
          exact ⟨⟨σ j, fun h ↦ hj (σ.injective (h.trans (Equiv.swap_apply_left i₀ i).symm))⟩, rfl⟩
        · rintro ⟨⟨j, hj⟩, rfl⟩
          refine ⟨⟨σ j, fun h ↦ hj (by have h1 := congrArg σ h; simpa [σ] using h1)⟩, ?_⟩
          ext k; simp [σ]
      rw [hcol0, hrange]
    rw [← hpre_eq, measureReal_def, measureReal_def,
      ← Measure.map_apply hmeasMσ hE₀_meas, hmap_eq, Measure.map_apply hmeasM hE₀_meas]
    rfl
  simp only [hrad, Matrix.toLpLin_apply] at hbase
  refine hbase.trans_eq ?_
  simp_rw [hcol_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  congr 1; field_simp [hδ.ne', hn_pos.ne']

/-- **Rudelson–Vershynin incompressible distance reduction** (standard `2 / (δ ρ²)` form when
`0 < ρ ≤ 1`). -/
theorem IsIIDMatrix.measureReal_exists_incompressible_le_col_dist_zero_div_sq {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hM : IsIIDMatrix P M μ) {δ ρ ε : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    P.real {ω | ∃ v ∈ incompressibleVectors n δ ρ,
        ‖WithLp.toLp 2 (M ω *ᵥ v.ofLp)‖ ≤ ε / Real.sqrt n} ≤
      (2 / (δ * ρ ^ 2)) * P.real {ω | Metric.infDist (WithLp.toLp 2 fun k ↦ M ω k ⟨0, hn⟩)
        (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ ⟨0, hn⟩} ↦
          WithLp.toLp 2 fun k ↦ M ω k j.1)) ≤ ε * Real.sqrt 2 / ρ} := by
  refine (IsIIDMatrix.measureReal_exists_incompressible_le_col_dist_zero hn hM hδ hρ).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  exact div_le_div_of_nonneg_left zero_le_two (by positivity) (by nlinarith)

/-- **Transpose / row-distance form** of the Rudelson–Vershynin incompressible distance reduction:
bounds the incompressible event for `Mᵀ` by the distance from the first row of `M` to the span of
the remaining rows. -/
theorem IsIIDMatrix.measureReal_exists_incompressible_transpose_le_row_dist_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hM : IsIIDMatrix P M μ) {δ ρ ε : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) :
    P.real {ω | ∃ v ∈ incompressibleVectors n δ ρ,
        ‖WithLp.toLp 2 ((M ω)ᵀ *ᵥ v.ofLp)‖ ≤ ε / Real.sqrt n} ≤
      (2 / δ) * P.real {ω | Metric.infDist (WithLp.toLp 2 fun k ↦ M ω ⟨0, hn⟩ k)
        (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ ⟨0, hn⟩} ↦
          WithLp.toLp 2 fun k ↦ M ω j.1 k)) ≤ ε * Real.sqrt 2 / ρ} := by
  simpa only [Matrix.transpose_apply] using
    IsIIDMatrix.measureReal_exists_incompressible_le_col_dist_zero hn
      (IsIIDMatrix.transpose hM) hδ hρ

/-- **Combined Rudelson–Vershynin smallest-singular-value reduction**: for any i.i.d. `n × n`
matrix `M`, `P(σ_min(M) ≤ ε / √n)` is bounded by the compressible-vector event plus `(2 / δ)`
times the single-column distance-to-hyperplane small-ball probability. -/
theorem IsIIDMatrix.measureReal_smallestSingularValue_le_compressible_add_col_dist {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {M : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hM : IsIIDMatrix P M μ) {δ ρ ε : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) :
    P.real {ω | (M ω).smallestSingularValue ≤ ε / Real.sqrt n} ≤
      P.real {ω | ∃ v ∈ compressibleVectors n δ ρ,
          ‖WithLp.toLp 2 (M ω *ᵥ v.ofLp)‖ ≤ ε / Real.sqrt n} +
        (2 / δ) * P.real {ω | Metric.infDist (WithLp.toLp 2 fun k ↦ M ω k ⟨0, hn⟩)
          (Submodule.span ℝ (Set.range fun j : {j : Fin n // j ≠ ⟨0, hn⟩} ↦
            WithLp.toLp 2 fun k ↦ M ω k j.1)) ≤ ε * Real.sqrt 2 / ρ} :=
  (measureReal_smallestSingularValue_le_compressible_add_incompressible hn M δ ρ
    (ε / Real.sqrt n)).trans
    (add_le_add le_rfl
      (IsIIDMatrix.measureReal_exists_incompressible_le_col_dist_zero hn hM hδ hρ))

end DistanceReduction

/-! ### 5. Non-degenerate positive and negative witnesses -/

section Witnesses

/-- **Positive witness**: the fair Bernoulli measure `realBernoulliMeasure (1 / 2)` on `ℝ`
satisfies both the centered operator-norm exponential upper tail and the compressible-vector
exponential invertibility bound on `iidMatrixVar n`. -/
private theorem exists_compressibleDecomposition_witness :
    ∃ (μ : Measure ℝ) (S : Finset ℝ),
      IsProbabilityMeasure μ ∧ μ (S : Set ℝ)ᶜ = 0 ∧ maxPointMass μ < 1 ∧
      (∃ K > 0, ∃ c > 0, ∀ n ≥ 1,
        (iidMatrixMeasure n μ).real {ω | K * Real.sqrt n <
            Matrix.spectralNorm (iidMatrixVar n ω - Matrix.of (fun _ _ ↦ ∫ x, x ∂μ))} ≤
          2 * Real.exp (-c * (n : ℝ))) ∧
      (∃ δ ρ c₀ c₁ : ℝ, ∃ N₀ : ℕ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧
        0 < c₀ ∧ 0 < c₁ ∧ 2 ≤ N₀ ∧ ∀ n ≥ N₀,
          (iidMatrixMeasure n μ).real {ω | ∃ v ∈ compressibleVectors n δ ρ,
              ‖WithLp.toLp 2 (iidMatrixVar n ω *ᵥ v.ofLp)‖ ≤ c₀ * Real.sqrt n} ≤
            4 * Real.exp (-c₁ * (n : ℝ))) := by
  let μ : Measure ℝ := realBernoulliMeasure (1 / 2)
  have : IsProbabilityMeasure μ :=
    isProbabilityMeasure_realBernoulliMeasure (by norm_num) (by norm_num)
  have hsupp : μ (({0, 1} : Finset ℝ) : Set ℝ)ᶜ = 0 := by
    rw [show (({0, 1} : Finset ℝ) : Set ℝ) = {0, 1} by ext; simp]
    exact realBernoulliMeasure_compl_zero_one (1 / 2)
  have hlt : maxPointMass μ < 1 := by rw [maxPointMass_realBernoulliMeasure_half]; norm_num
  obtain ⟨K, hK, c, hc, hop⟩ := exists_centered_opNorm_exp_tail μ hsupp
  obtain ⟨δ, ρ, c₀, c₁, N₀, hδ0, hδ1, hρ0, hρ1, hc₀, hc₁, hN₀, hcomp⟩ :=
    exists_compressible_invertibility_exp_tail μ hlt hsupp
  exact ⟨μ, {0, 1}, inferInstance, hsupp, hlt,
    ⟨K, hK, c, hc, fun n hn ↦ hop hn (isIIDMatrix_iidMatrixMeasure n μ)⟩,
    ⟨δ, ρ, c₀, c₁, N₀, hδ0, hδ1, hρ0, hρ1, hc₀, hc₁, hN₀,
      fun n hn ↦ hcomp hn (isIIDMatrix_iidMatrixMeasure n μ)⟩⟩

/-- **Negative witness**: for `Measure.dirac 0`, `maxPointMass = 1` and whenever `1 ≤ δ * n`,
`0 ≤ ρ`, and `0 ≤ c₀`, the compressible-vector small-ball event has probability `1`. -/
theorem not_compressible_invertibility_dirac :
    maxPointMass (Measure.dirac (0 : ℝ)) = 1 ∧
      ∀ {n : ℕ} {δ ρ c₀ : ℝ}, 1 ≤ n → 1 ≤ δ * (n : ℝ) → 0 ≤ ρ → 0 ≤ c₀ →
        (iidMatrixMeasure n (Measure.dirac (0 : ℝ))).real
          {ω | ∃ v ∈ compressibleVectors n δ ρ,
            ‖WithLp.toLp 2 (iidMatrixVar n ω *ᵥ v.ofLp)‖ ≤ c₀ * Real.sqrt n} = 1 := by
  refine ⟨maxPointMass_dirac 0, fun {n δ ρ c₀} hn hδn hρ hc₀ ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := PiLp.single 2 (⟨0, hn⟩ : Fin n) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_sparse : e₀ ∈ sparseVectors n (δ * n) := by
    rw [mem_sparseVectors_iff]
    have hsub : (Finset.univ.filter fun i : Fin n ↦ e₀.ofLp i ≠ 0) ⊆ {⟨0, hn⟩} := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e₀, PiLp.single_apply] at hi
      exact Finset.mem_singleton.mpr (by
        by_contra hne; exact hi (ite_eq_right_iff.mpr fun h ↦ absurd h hne))
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by simpa using hδn)
  have he₀_comp : e₀ ∈ compressibleVectors n δ ρ :=
    mem_compressibleVectors_iff.mpr ⟨he₀_norm, e₀, he₀_sparse, by simp [hρ]⟩
  have hae : ∀ᵐ ω ∂(iidMatrixMeasure n (Measure.dirac (0 : ℝ))), iidMatrixVar n ω = 0 := by
    have hcoord : ∀ ij : Fin n × Fin n,
        ∀ᵐ ω ∂(iidMatrixMeasure n (Measure.dirac (0 : ℝ))), ω ij = 0 := fun ij ↦ by
      have hmap := (isIIDMatrix_iidMatrixMeasure n (Measure.dirac (0 : ℝ))).map_entry ij.1 ij.2
      have h0 : ∀ᵐ x : ℝ ∂Measure.dirac (0 : ℝ), x = 0 := by simp
      rw [← hmap] at h0
      exact ae_of_ae_map (measurable_pi_apply ij).aemeasurable h0
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    ext i j; exact hω (i, j)
  let E : Set ((Fin n × Fin n) → ℝ) := {ω | ∃ v ∈ compressibleVectors n δ ρ,
    ‖WithLp.toLp 2 (iidMatrixVar n ω *ᵥ v.ofLp)‖ ≤ c₀ * Real.sqrt n}
  have hcompl0 : iidMatrixMeasure n (Measure.dirac (0 : ℝ)) Eᶜ = 0 :=
    ae_iff.mp (hae.mono fun ω hω ↦ ⟨e₀, he₀_comp, by
      rw [hω, Matrix.zero_mulVec, WithLp.toLp_zero, norm_zero]; positivity⟩)
  have h1 : iidMatrixMeasure n (Measure.dirac (0 : ℝ)) E = 1 := by
    have hadd := measure_union_le (μ := iidMatrixMeasure n (Measure.dirac (0 : ℝ))) E Eᶜ
    rw [Set.union_compl_self, measure_univ, hcompl0, add_zero] at hadd
    exact le_antisymm prob_le_one hadd
  change (iidMatrixMeasure n (Measure.dirac (0 : ℝ))).real E = 1
  rw [measureReal_def, h1, ENNReal.toReal_one]

end Witnesses

end PaperLib.ProbabilityTheory

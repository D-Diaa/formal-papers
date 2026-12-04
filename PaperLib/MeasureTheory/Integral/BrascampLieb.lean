/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.HeatFlow

import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Quantile

/-!
# Ball's Normalized Rank-One Brascamp–Lieb Inequality and Convolution Suprema

This module develops the coordinate-free theory of isotropic rank-one decompositions on
finite-dimensional real inner product spaces, proves Ball's normalized rank-one Brascamp–Lieb
inequality via Barthe's optimal transport argument (in both `ℝ≥0∞`-valued Lebesgue integral and
real Bochner integral forms), establishes 1D/Euclidean $L^\infty$ convolution bounds for
`InformationTheory.densityConv` and lower Lebesgue integrals, and exhibits exact equality and
hypothesis-sharpness witnesses.

## Main declarations

* `MeasureTheory.forall_sum_smul_inner_smul_eq_iff_norm_sq`,
  `MeasureTheory.sum_eq_finrank_of_forall_sum_smul_inner_smul_eq`: coordinate-free characterization
  and trace identity for isotropic rank-one decompositions.
* `MeasureTheory.lintegral_prod_rpow_comp_inner_le`,
  `MeasureTheory.lintegral_prod_rpow_comp_inner_le_of_aemeasurable`,
  `MeasureTheory.integral_prod_rpow_comp_inner_le`,
  `MeasureTheory.integral_prod_rpow_comp_inner_le_of_aestronglyMeasurable`: Ball's normalized
  rank-one Brascamp–Lieb inequality in `ℝ≥0∞` Lebesgue and real Bochner forms (with integrability).
* `MeasureTheory.lintegral_convolution_le_of_le`,
  `MeasureTheory.lintegral_convolution_le_of_le_right`,
  `MeasureTheory.densityConv_le_mul_integral_left`,
  `MeasureTheory.densityConv_le_mul_integral_right`, `MeasureTheory.densityConv_le_min`,
  `MeasureTheory.densityConv_le_min_iSup`, `MeasureTheory.iSup_densityConv_le`:
  $L^\infty$ convolution bounds.
* `MeasureTheory.brascampLieb_orthonormal_witness`,
  `MeasureTheory.brascampLieb_unnormalized_counterexample`,
  `MeasureTheory.brascampLieb_nonunit_counterexample`,
  `MeasureTheory.densityConv_le_min_witness`: equality and sharpness witnesses.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Isotropic Rank-One Decompositions -/

section IsotropicDecomposition

/-- A finite rank-one operator `x ↦ ∑ j, (c j * ⟪u j, x⟫) • u j` on a real inner product space
equals the identity if and only if it satisfies the Parseval-type quadratic form identity
`∑ j, c j * ⟪u j, x⟫ ^ 2 = ‖x‖ ^ 2` for all `x`. -/
theorem forall_sum_smul_inner_smul_eq_iff_norm_sq
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (c : ι → ℝ) (u : ι → E) :
    (∀ x : E, ∑ j : ι, (c j * ⟪u j, x⟫) • u j = x) ↔
      (∀ x : E, ∑ j : ι, c j * ⟪u j, x⟫ ^ 2 = ‖x‖ ^ 2) := by
  let T : E → E := fun x ↦ ∑ j : ι, (c j * ⟪u j, x⟫) • u j
  have hT_inner (x y : E) : ⟪y, T x⟫ = ∑ j : ι, c j * ⟪u j, x⟫ * ⟪u j, y⟫ := by
    simp only [T, inner_sum, inner_smul_right, real_inner_comm y]
  have hT_symm (x y : E) : ⟪T x - x, y⟫ = ⟪x, T y - y⟫ := by
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm y (T x), hT_inner, hT_inner, sub_eq_neg_add, sub_eq_neg_add]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hT_add (x y : E) : T (x + y) = T x + T y := by
    simp only [T, inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
  constructor
  · intro h x
    have hx := congrArg (inner ℝ x) (h x)
    rw [hT_inner, real_inner_self_eq_norm_sq] at hx
    simp only [← hx, sq, mul_assoc]
  · intro h x
    have hQ (z : E) : ⟪T z - z, z⟫ = 0 := by
      rw [inner_sub_left, real_inner_comm z (T z), hT_inner, real_inner_self_eq_norm_sq]
      have hz := h z
      have hsq : ∑ j : ι, c j * ⟪u j, z⟫ * ⟪u j, z⟫ = ∑ j : ι, c j * ⟪u j, z⟫ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hpol (z y : E) : ⟪T z - z, y⟫ = 0 := by
      have h1 := hQ (z + y); have h2 := hQ z; have h3 := hQ y
      have hlin : T (z + y) - (z + y) = (T z - z) + (T y - y) := by rw [hT_add]; abel
      rw [hlin, inner_add_left, inner_add_right, inner_add_right, h2, h3,
        hT_symm z y, real_inner_comm z (T y - y)] at h1
      linarith [hT_symm z y]
    have hnorm : ‖T x - x‖ ^ 2 = 0 := by rw [← real_inner_self_eq_norm_sq]; exact hpol x (T x - x)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Trace identity for an isotropic rank-one decomposition by unit vectors:
if `∑ j, (c j * ⟪u j, x⟫) • u j = x` for all `x : E` and `‖u j‖ = 1` for all `j`, then
`∑ j, c j = Module.finrank ℝ E`. -/
theorem sum_eq_finrank_of_forall_sum_smul_inner_smul_eq
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] {c : ι → ℝ} {u : ι → E}
    (hdecomp : ∀ x : E, ∑ j : ι, (c j * ⟪u j, x⟫) • u j = x)
    (hu : ∀ j : ι, ‖u j‖ = 1) : ∑ j : ι, c j = Module.finrank ℝ E := by
  have hnorm := (forall_sum_smul_inner_smul_eq_iff_norm_sq c u).mp hdecomp
  let b := stdOrthonormalBasis ℝ E
  have hsum_k : (Module.finrank ℝ E : ℝ) =
      ∑ j : ι, ∑ k : Fin (Module.finrank ℝ E), c j * ⟪u j, b k⟫ ^ 2 := by
    rw [Finset.sum_comm, show (Module.finrank ℝ E : ℝ) = ∑ _k : Fin (Module.finrank ℝ E), (1 : ℝ)
      from by simp]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hnorm (b k), b.orthonormal.norm_eq_one k, one_pow]
  calc ∑ j : ι, c j
      = ∑ j : ι, c j * ∑ k : Fin (Module.finrank ℝ E), ⟪u j, b k⟫ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by
            have hp : ∑ k : Fin (Module.finrank ℝ E), ⟪u j, b k⟫ ^ 2 = ‖u j‖ ^ 2 := by
              simpa only [real_inner_comm] using b.sum_sq_inner_left (u j)
            rw [hp, hu j, one_pow, mul_one]
    _ = ∑ j : ι, ∑ k : Fin (Module.finrank ℝ E), c j * ⟪u j, b k⟫ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    _ = Module.finrank ℝ E := hsum_k.symm

end IsotropicDecomposition

/-! ### Section 2: Ball's Normalized Rank-One Brascamp–Lieb Inequality -/

section BrascampLiebHelpers

private lemma real_finset_prod_rpow {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Real.mul_rpow
      (hf a (Finset.mem_insert_self a s)) (Finset.prod_nonneg fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi)), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma rankOneSum_matrix_entry {m : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → EuclideanSpace ℝ (Fin m)) (c a : ι → ℝ) (i k : Fin m) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        ((∑ j : ι, (c j * a j) • (innerSL ℝ (u j)).smulRight (u j) :
          EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
          EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) i k =
      ∑ j : ι, c j * a j * (u j).ofLp i * (u j).ofLp k := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  simp only [ContinuousLinearMap.coe_coe, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, inner_sum, inner_smul_right]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma det_rankOneSum_eq_plucker {m : ℕ} {ι : Type*} [Fintype ι]
    (u : ι → EuclideanSpace ℝ (Fin m)) {c : ι → ℝ} (hc_pos : ∀ j, 0 < c j)
    (eι : ι ≃ Fin (Fintype.card ι)) (a : ι → ℝ) :
    (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        ((∑ j : ι, (c j * a j) • (innerSL ℝ (u j)).smulRight (u j) :
          EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
          EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))).det =
      ∑ s : Set.powersetCard (Fin (Fintype.card ι)) m,
        (TauCeti.plucker (fun i k ↦ √(c (eι.symm k)) * (u (eι.symm k)).ofLp i) s ^ 2) *
          ∏ r : Fin m, a (eι.symm (Set.powersetCard.ofFinEmbEquiv.symm s r)) := by
  let U : Fin m → Fin (Fintype.card ι) → ℝ :=
    fun i k ↦ √(c (eι.symm k)) * (u (eι.symm k)).ofLp i
  let V : Fin m → Fin (Fintype.card ι) → ℝ :=
    fun i k ↦ √(c (eι.symm k)) * a (eι.symm k) * (u (eι.symm k)).ofLp i
  have hmul : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      ((∑ j : ι, (c j * a j) • (innerSL ℝ (u j)).smulRight (u j) :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
        EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) =
      Matrix.of U * (Matrix.of V).transpose := by
    ext i k; rw [rankOneSum_matrix_entry, Matrix.mul_apply, ← Equiv.sum_comp eι.symm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.of_apply, Matrix.transpose_apply, U, V]
    have hsq := Real.mul_self_sqrt (hc_pos (eι.symm p)).le
    calc c (eι.symm p) * a (eι.symm p) * (u (eι.symm p)).ofLp i * (u (eι.symm p)).ofLp k
        = (√(c (eι.symm p)) * √(c (eι.symm p))) * a (eι.symm p) *
            (u (eι.symm p)).ofLp i * (u (eι.symm p)).ofLp k := by rw [hsq]
      _ = _ := by ring
  rw [hmul, TauCeti.det_mul_transpose_eq_sum_plucker_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpl : TauCeti.plucker V s =
      (∏ r : Fin m, a (eι.symm (Set.powersetCard.ofFinEmbEquiv.symm s r))) *
        TauCeti.plucker U s := by
    rw [TauCeti.plucker_apply, TauCeti.plucker_apply, show
      (Matrix.of fun i j ↦ V i (Set.powersetCard.ofFinEmbEquiv.symm s j)) =
        Matrix.of fun i j ↦ a (eι.symm (Set.powersetCard.ofFinEmbEquiv.symm s j)) *
          (Matrix.of fun i' j' ↦ U i' (Set.powersetCard.ofFinEmbEquiv.symm s j')) i j from by
        ext i j; simp only [Matrix.of_apply, U, V]; ring, Matrix.det_mul_row]
  rw [hpl]; ring

private lemma prod_rpow_le_det_rankOneSum
    {m : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → EuclideanSpace ℝ (Fin m)} (hu : ∀ j, ‖u j‖ = 1) {c : ι → ℝ} (hc_pos : ∀ j, 0 < c j)
    (hdecomp : ∀ x, ∑ j : ι, (c j * ⟪u j, x⟫) • u j = x)
    {T' : ι → ℝ} (hT'_pos : ∀ j, 0 < T' j) :
    ∏ j : ι, T' j ^ c j ≤
      (∑ j : ι, ((c j * T' j) • (innerSL ℝ (u j)).smulRight (u j))).det := by
  classical
  let N := Fintype.card ι; let eι : ι ≃ Fin N := Fintype.equivFin ι
  let idx : Set.powersetCard (Fin N) m → Fin m ↪o Fin N := Set.powersetCard.ofFinEmbEquiv.symm
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  let matOf : (ι → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun a ↦
    LinearMap.toMatrix b b
      ((∑ j : ι, ((c j * a j) • (innerSL ℝ (u j)).smulRight (u j)) :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
        EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
  let U : Fin m → Fin N → ℝ := fun i k ↦ √(c (eι.symm k)) * (u (eι.symm k)).ofLp i
  have hdet_eq (a : ι → ℝ) : (matOf a).det = ∑ s : Set.powersetCard (Fin N) m,
      (TauCeti.plucker U s ^ 2) * ∏ r : Fin m, a (eι.symm (idx s r)) :=
    det_rankOneSum_eq_plucker u hc_pos eι a
  have hmat_one : matOf (fun _ ↦ 1) = 1 := by
    dsimp only [matOf]
    rw [show (∑ j : ι, (c j * 1) • (innerSL ℝ (u j)).smulRight (u j) :
        EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) = ContinuousLinearMap.id ℝ _ from
      ContinuousLinearMap.ext fun x ↦ by simpa [mul_one, smul_smul] using hdecomp x]
    simp
  let w : Set.powersetCard (Fin N) m → ℝ := fun s ↦ TauCeti.plucker U s ^ 2
  have hw_nn : ∀ s ∈ (Finset.univ : Finset (Set.powersetCard (Fin N) m)), 0 ≤ w s :=
    fun _ _ ↦ sq_nonneg _
  have hw_sum : ∑ s : Set.powersetCard (Fin N) m, w s = 1 := by
    have h1 := hdet_eq (fun _ ↦ 1)
    rw [hmat_one, Matrix.det_one] at h1
    simpa only [w, mul_one, Finset.prod_const_one] using h1.symm
  have hw_marg (j₀ : ι) :
      ∑ s : Set.powersetCard (Fin N) m,
        (if eι j₀ ∈ (s : Finset (Fin N)) then w s else 0) = c j₀ := by
    let a0 : ι → ℝ := fun j ↦ if j = j₀ then 0 else 1
    have hmat_a0 : matOf a0 =
        1 + (-c j₀) • Matrix.vecMulVec (u j₀).ofLp (u j₀).ofLp := by
      ext i k
      have hid := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i k) hmat_one
      dsimp only [matOf] at hid ⊢
      rw [rankOneSum_matrix_entry] at hid
      rw [rankOneSum_matrix_entry, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, ← hid, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase Finset.univ
          (fun j ↦ c j * 1 * (u j).ofLp i * (u j).ofLp k) (Finset.mem_univ j₀)]
      have htail : ∑ j ∈ Finset.univ.erase j₀, c j * a0 j * (u j).ofLp i * (u j).ofLp k =
          ∑ j ∈ Finset.univ.erase j₀, c j * 1 * (u j).ofLp i * (u j).ofLp k :=
        Finset.sum_congr rfl fun j hj ↦ by simp [a0, Finset.ne_of_mem_erase hj]
      rw [htail]; simp only [a0, ↓reduceIte, mul_zero, zero_mul, zero_add, mul_one]; ring
    have hdet_a0 : (matOf a0).det = 1 - c j₀ := by
      rw [hmat_a0, Matrix.det_add_smul_vecMulVec, Matrix.det_one]
      have hadd1 : (1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.vecMulVec (u j₀).ofLp (u j₀).ofLp =
          1 - Matrix.vecMulVec (-(u j₀).ofLp) (u j₀).ofLp := by
        ext i k; simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
      have hdot : (u j₀).ofLp ⬝ᵥ (u j₀).ofLp = 1 := by
        have h := congrArg (· ^ 2) (hu j₀)
        rw [one_pow, ← real_inner_self_eq_norm_sq, PiLp.inner_apply] at h
        simpa only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm] using h
      rw [hadd1, TauCeti.det_one_sub_vecMulVec, dotProduct_neg, hdot]; ring
    have hprod_a0 (s : Set.powersetCard (Fin N) m) :
        (∏ r : Fin m, a0 (eι.symm (idx s r))) =
          if eι j₀ ∈ (s : Finset (Fin N)) then 0 else 1 := by
      split_ifs with hmem
      · obtain ⟨r, hr⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (eι j₀)).mpr
          (Finset.mem_coe.mpr hmem)
        exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [a0, idx, hr])
      · refine Finset.prod_eq_one fun r _ ↦ ?_
        have hne : idx s r ≠ eι j₀ := fun heq ↦ hmem (Finset.mem_coe.mp
          ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (eι j₀)).mp ⟨r, heq⟩))
        simp [a0, show eι.symm (idx s r) ≠ j₀ from
          fun h ↦ hne (eι.symm.injective (by simpa using h))]
    have hcb := hdet_eq a0; rw [hdet_a0] at hcb; simp_rw [hprod_a0] at hcb
    have hsplit : ∑ s : Set.powersetCard (Fin N) m,
        w s * (if eι j₀ ∈ (s : Finset (Fin N)) then (0 : ℝ) else 1) =
        ∑ s : Set.powersetCard (Fin N) m, w s -
          ∑ s : Set.powersetCard (Fin N) m, if eι j₀ ∈ (s : Finset (Fin N)) then w s else 0 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
    rw [hsplit, hw_sum] at hcb; linarith
  let z : Set.powersetCard (Fin N) m → ℝ := fun s ↦ ∏ r : Fin m, T' (eι.symm (idx s r))
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw_nn hw_sum
    (fun s _ ↦ Finset.prod_nonneg fun r _ ↦ (hT'_pos _).le)
  have hlhs : ∏ s : Set.powersetCard (Fin N) m, z s ^ w s = ∏ j : ι, T' j ^ c j := by
    have h1 (s : Set.powersetCard (Fin N) m) :
        z s ^ w s = ∏ r : Fin m, T' (eι.symm (idx s r)) ^ w s :=
      real_finset_prod_rpow Finset.univ _ (fun r _ ↦ (hT'_pos _).le) _
    have h2 (s : Set.powersetCard (Fin N) m) :
        (∏ r : Fin m, T' (eι.symm (idx s r)) ^ w s) =
          ∏ k : Fin N, if k ∈ (s : Finset (Fin N)) then T' (eι.symm k) ^ w s else 1 := by
      rw [← Finset.prod_filter (p := fun k : Fin N ↦ k ∈ (s : Finset (Fin N)))]
      refine Finset.prod_bij (fun r _ ↦ idx s r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · exact fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_coe.mp
          ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨r, rfl⟩)⟩
      · exact fun r₁ _ r₂ _ h ↦ (idx s).injective h
      · intro k hk
        obtain ⟨r, hr⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s k).mpr
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hk).2)
        exact ⟨r, Finset.mem_univ _, hr⟩
    simp_rw [h1, h2]; rw [Finset.prod_comm, ← Equiv.prod_comp eι]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h3 : (∏ s : Set.powersetCard (Fin N) m,
        if eι j ∈ (s : Finset (Fin N)) then T' (eι.symm (eι j)) ^ w s else 1) =
        ∏ s : Set.powersetCard (Fin N) m,
          T' j ^ (if eι j ∈ (s : Finset (Fin N)) then w s else 0) :=
      Finset.prod_congr rfl fun s _ ↦ by split_ifs <;> simp
    rw [h3, ← Real.rpow_sum_of_pos (hT'_pos j), hw_marg j]
  have hrhs : ∑ s : Set.powersetCard (Fin N) m, w s * z s =
      (∑ j : ι, ((c j * T' j) • (innerSL ℝ (u j)).smulRight (u j))).det := by
    change ∑ s : Set.powersetCard (Fin N) m, w s * z s = LinearMap.det _
    rw [← LinearMap.det_toMatrix b]; exact (hdet_eq T').symm
  rwa [hlhs, hrhs] at hamgm

private lemma exists_transport_hasDerivAt_gaussian
    {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (hf_pos : ∀ t, 0 < f t)
    (hf_int : Integrable f volume) (hf_one : ∫ t : ℝ, f t = 1) :
    ∃ (T T' : ℝ → ℝ), (∀ t, HasDerivAt T (T' t) t) ∧ (∀ t, 0 < T' t) ∧
      (∀ t, f t = gaussianPDFReal 0 1 (T t) * T' t) := by
  let μ : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (f t))
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun t ↦ (hf_pos t).le),
      hf_one, ENNReal.ofReal_one]⟩
  let F : ℝ → ℝ := cdf μ
  have hF_mono : StrictMono F := TauCeti.Probability.strictMono_cdf_of_eq_withDensity rfl
    hf_cd.continuous.measurable.aemeasurable hf_pos
  have hF_deriv (t : ℝ) : HasDerivAt F (f t) t :=
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity rfl
      hf_cd.continuous.measurable.aemeasurable (ae_of_all _ fun u ↦ (hf_pos u).le)
      hf_cd.continuous.continuousAt
  have hF_Ioo (t : ℝ) : F t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (cdf_nonneg μ (t - 1)) (hF_mono (by linarith)),
     lt_of_lt_of_le (hF_mono (by linarith)) (cdf_le_one μ (t + 1))⟩
  let γ : Measure ℝ := gaussianReal 0 1
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  let φ : ℝ → ℝ := gaussianPDFReal 0 1
  have hq_cont : ContinuousOn γ.quantile (Set.Ioo 0 1) :=
    Measure.continuousOn_quantile_of_strictMonoOn γ ordConnected_univ
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn Set.univ)
      (fun _ _ ↦ trivial)
  let T : ℝ → ℝ := fun t ↦ γ.quantile (F t)
  let T' : ℝ → ℝ := fun t ↦ f t / φ (T t)
  refine ⟨T, T', fun t ↦ ?_, fun t ↦ div_pos (hf_pos t) (gaussianPDFReal_pos 0 1 _ one_ne_zero),
    fun t ↦ (mul_div_cancel₀ _ (gaussianPDFReal_pos 0 1 (T t) one_ne_zero).ne').symm⟩
  have hq_d : HasDerivAt γ.quantile (φ (T t))⁻¹ (F t) := by
    refine (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
      (T t)).of_local_left_inverse (hq_cont.continuousAt (Ioo_mem_nhds (hF_Ioo t).1 (hF_Ioo t).2))
      (gaussianPDFReal_pos 0 1 (T t) one_ne_zero).ne' ?_
    filter_upwards [Ioo_mem_nhds (hF_Ioo t).1 (hF_Ioo t).2] with u hu
    exact Measure.cdf_quantile_of_noAtoms γ hu.1 hu.2
  simpa only [T, T', Function.comp_def, div_eq_mul_inv, mul_comm] using hq_d.comp t (hF_deriv t)

private lemma lintegral_prod_rpow_comp_inner_smooth_norm_euclidean
    {m : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → EuclideanSpace ℝ (Fin m)} (hu : ∀ j, ‖u j‖ = 1) {c : ι → ℝ} (hc_pos : ∀ j, 0 < c j)
    (hdecomp : ∀ x, ∑ j : ι, (c j * ⟪u j, x⟫) • u j = x)
    {f : ι → ℝ → ℝ} (hf_cd : ∀ j, ContDiff ℝ 1 (f j)) (hf_pos : ∀ j t, 0 < f j t)
    (hf_int : ∀ j, Integrable (f j) volume) (hf_one : ∀ j, ∫ t : ℝ, f j t = 1) :
    ∫⁻ x : EuclideanSpace ℝ (Fin m),
      ENNReal.ofReal (∏ j : ι, f j ⟪u j, x⟫ ^ c j) ∂volume ≤ 1 := by
  choose T T' hT_deriv hT'_pos hT_fac using
    fun j ↦ exists_transport_hasDerivAt_gaussian (hf_cd j) (hf_pos j) (hf_int j) (hf_one j)
  let Θ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun x ↦ ∑ j : ι, (c j * T j ⟪u j, x⟫) • u j
  let DΘ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m) :=
    fun x ↦ ∑ j : ι, (c j * T' j ⟪u j, x⟫) • (innerSL ℝ (u j)).smulRight (u j)
  have hΘ_fderiv (x : EuclideanSpace ℝ (Fin m)) : HasFDerivAt Θ (DΘ x) x := by
    have hterm (j : ι) : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦
        (c j * T j ⟪u j, y⟫) • u j)
        ((c j * T' j ⟪u j, x⟫) • (innerSL ℝ (u j)).smulRight (u j)) x := by
      have hscal : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ c j * T j ⟪u j, y⟫)
          ((c j * T' j ⟪u j, x⟫) • innerSL ℝ (u j)) x := by
        have h1 := ((hT_deriv j ⟪u j, x⟫).comp_hasFDerivAt x
          (innerSL ℝ (u j)).hasFDerivAt).const_mul (c j)
        change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ c j * T j ⟪u j, y⟫) _ x at h1
        exact h1.congr_fderiv (by ext v; simp [mul_assoc])
      exact (hscal.smul_const (u j)).congr_fderiv
        (by ext v; simp [ContinuousLinearMap.smulRight_apply, mul_assoc])
    convert HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j using 1; funext y; simp [Θ]
  have hDΘ_pos (x v : EuclideanSpace ℝ (Fin m)) (hv : v ≠ 0) : 0 < ⟪v, DΘ x v⟫ := by
    have hinner : ⟪v, DΘ x v⟫ = ∑ j : ι, c j * T' j ⟪u j, x⟫ * ⟪u j, v⟫ ^ 2 := by
      simp only [DΘ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sum, inner_smul_right,
        real_inner_comm v]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner]
    have hsum_pos : 0 < ∑ j : ι, c j * ⟪u j, v⟫ ^ 2 := by
      rw [(forall_sum_smul_inner_smul_eq_iff_norm_sq c u).mp hdecomp v]
      exact sq_pos_of_pos (norm_pos_iff.mpr hv)
    obtain ⟨j₀, -, hj₀⟩ : ∃ j ∈ Finset.univ, 0 < c j * ⟪u j, v⟫ ^ 2 := by
      by_contra hnone; push Not at hnone; linarith [Finset.sum_nonpos hnone]
    have hsingle : 0 < c j₀ * T' j₀ ⟪u j₀, x⟫ * ⟪u j₀, v⟫ ^ 2 := by
      rw [show c j₀ * T' j₀ ⟪u j₀, x⟫ * ⟪u j₀, v⟫ ^ 2 =
        (c j₀ * ⟪u j₀, v⟫ ^ 2) * T' j₀ ⟪u j₀, x⟫ by ring]
      exact mul_pos hj₀ (hT'_pos j₀ _)
    exact lt_of_lt_of_le hsingle (Finset.single_le_sum
      (f := fun j ↦ c j * T' j ⟪u j, x⟫ * ⟪u j, v⟫ ^ 2)
      (fun j _ ↦ mul_nonneg (mul_nonneg (hc_pos j).le (hT'_pos j _).le) (sq_nonneg _))
      (Finset.mem_univ j₀))
  have hΘ_inj : Function.Injective Θ := by
    intro x y hxy; by_contra hne
    let v := y - x
    have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    let φ : ℝ → ℝ := fun t ↦ ⟪v, Θ (x + t • v)⟫
    have hφ_deriv (t : ℝ) : HasDerivAt φ ⟪v, DΘ (x + t • v) v⟫ t := by
      have hpath : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
        simpa using (hasDerivAt_id t |>.smul_const v).const_add x
      exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t (by
        simpa only [Function.comp_def] using (hΘ_fderiv (x + t • v)).comp_hasDerivAt t hpath)
    have hlt := (strictMono_of_deriv_pos fun t ↦
      (hφ_deriv t).deriv ▸ hDΘ_pos (x + t • v) v hv) zero_lt_one
    have h01 : φ 0 = φ 1 := by simp only [φ, zero_smul, add_zero, one_smul, v, add_sub_cancel, hxy]
    linarith
  have hsum_c : ∑ j : ι, c j = (m : ℝ) := by
    simpa [finrank_euclideanSpace_fin] using
      sum_eq_finrank_of_forall_sum_smul_inner_smul_eq hdecomp hu
  let γm : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦
    (2 * π) ^ (-(m : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2)
  have hγm_nn (y : EuclideanSpace ℝ (Fin m)) : 0 ≤ γm y := by positivity
  have hγm_int : Integrable γm volume ∧ ∫ y : EuclideanSpace ℝ (Fin m), γm y = 1 := by
    have hvol := PiLp.volume_preserving_toLp (Fin m)
    have hcomp : (fun z : Fin m → ℝ ↦ γm (WithLp.toLp 2 z)) =
        fun z : Fin m → ℝ ↦ ∏ i : Fin m, gaussianPDFReal 0 1 (z i) := by
      ext z; rw [TauCeti.Probability.prod_gaussianPDFReal_zero_one]
      simp [γm, EuclideanSpace.real_norm_sq_eq]
    have hprod_int : Integrable (fun z : Fin m → ℝ ↦ ∏ i : Fin m, gaussianPDFReal 0 1 (z i))
        volume := by
      rw [volume_pi]; exact Integrable.fintype_prod fun _ ↦ integrable_gaussianPDFReal 0 1
    have hprod_val : ∫ z : Fin m → ℝ, (∏ i : Fin m, gaussianPDFReal 0 1 (z i)) = 1 := by
      rw [integral_fintype_prod_volume_eq_pow]; simp [integral_gaussianPDFReal_eq_one 0 one_ne_zero]
    refine ⟨?_, ?_⟩
    · rw [← hvol.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding]
      simpa only [Function.comp_def, MeasurableEquiv.coe_toLp, hcomp] using hprod_int
    · rw [← hvol.integral_comp (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding]
      simpa only [MeasurableEquiv.coe_toLp, hcomp] using hprod_val
  have hpt (x : EuclideanSpace ℝ (Fin m)) :
      ∏ j : ι, f j ⟪u j, x⟫ ^ c j ≤ |(DΘ x).det| * γm (Θ x) := by
    have h1 : ∏ j : ι, f j ⟪u j, x⟫ ^ c j =
        (∏ j : ι, gaussianPDFReal 0 1 (T j ⟪u j, x⟫) ^ c j) *
          (∏ j : ι, T' j ⟪u j, x⟫ ^ c j) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [hT_fac j ⟪u j, x⟫, Real.mul_rpow (gaussianPDFReal_nonneg 0 1 _) (hT'_pos j _).le]
    have hgauss_prod : ∏ j : ι, gaussianPDFReal 0 1 (T j ⟪u j, x⟫) ^ c j =
        (2 * π) ^ (-(m : ℝ) / 2) * Real.exp (-(∑ j : ι, c j * T j ⟪u j, x⟫ ^ 2) / 2) := by
      have hterm (j : ι) : gaussianPDFReal 0 1 (T j ⟪u j, x⟫) ^ c j =
          (2 * π) ^ (-c j / 2) * Real.exp (-c j * T j ⟪u j, x⟫ ^ 2 / 2) := by
        rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
        rw [Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_nonneg _),
          Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.exp_mul]
        congr 2 <;> ring
      simp_rw [hterm, Finset.prod_mul_distrib, neg_mul,
        ← Real.rpow_sum_of_pos (by positivity : (0 : ℝ) < 2 * π),
        ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, hsum_c]
    have hcs_norm : ‖Θ x‖ ^ 2 ≤ ∑ j : ι, c j * T j ⟪u j, x⟫ ^ 2 := by
      have hy_sq : ‖Θ x‖ ^ 2 = ∑ j : ι, c j * T j ⟪u j, x⟫ * ⟪u j, Θ x⟫ := by
        rw [← real_inner_self_eq_norm_sq]; conv_lhs => rhs; dsimp only [Θ]
        rw [inner_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, real_inner_comm (Θ x) (u j)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun j ↦ √(c j) * T j ⟪u j, x⟫) (fun j ↦ √(c j) * ⟪u j, Θ x⟫)
      have hleft : (∑ j : ι, (√(c j) * T j ⟪u j, x⟫) * (√(c j) * ⟪u j, Θ x⟫)) = ‖Θ x‖ ^ 2 := by
        rw [hy_sq]; exact Finset.sum_congr rfl fun j _ ↦ by
          calc (√(c j) * T j ⟪u j, x⟫) * (√(c j) * ⟪u j, Θ x⟫)
              = (√(c j) * √(c j)) * T j ⟪u j, x⟫ * ⟪u j, Θ x⟫ := by ring
            _ = c j * T j ⟪u j, x⟫ * ⟪u j, Θ x⟫ := by rw [Real.mul_self_sqrt (hc_pos j).le]
      have hr1 : ∑ j : ι, (√(c j) * T j ⟪u j, x⟫) ^ 2 = ∑ j : ι, c j * T j ⟪u j, x⟫ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hc_pos j).le]
      have hr2 : ∑ j : ι, (√(c j) * ⟪u j, Θ x⟫) ^ 2 = ‖Θ x‖ ^ 2 := by
        rw [← (forall_sum_smul_inner_smul_eq_iff_norm_sq c u).mp hdecomp (Θ x)]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hc_pos j).le]
      rw [hleft, hr1, hr2] at hcs
      by_cases h0 : ‖Θ x‖ = 0
      · rw [h0, sq, zero_mul]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc_pos j).le (sq_nonneg _)
      · have hpos : 0 < ‖Θ x‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
        nlinarith
    have hgauss_le : ∏ j : ι, gaussianPDFReal 0 1 (T j ⟪u j, x⟫) ^ c j ≤ γm (Θ x) := by
      rw [hgauss_prod]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have hdet_le : ∏ j : ι, T' j ⟪u j, x⟫ ^ c j ≤ |(DΘ x).det| :=
      (prod_rpow_le_det_rankOneSum hu hc_pos hdecomp (fun j ↦ hT'_pos j ⟪u j, x⟫)).trans
        (le_abs_self _)
    rw [h1, mul_comm |(DΘ x).det|]
    exact mul_le_mul hgauss_le hdet_le
      (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hT'_pos j _).le _) (hγm_nn (Θ x))
  have hjac_int : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ |(DΘ x).det| * γm (Θ x)) volume :=
    integrableOn_univ.mp <|
      (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
        (fun x _ ↦ (hΘ_fderiv x).hasFDerivWithinAt) hΘ_inj.injOn γm).mp hγm_int.1.integrableOn
  have hjac_le : ∫ x : EuclideanSpace ℝ (Fin m), |(DΘ x).det| * γm (Θ x) ≤ 1 := by
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun x _ ↦ (hΘ_fderiv x).hasFDerivWithinAt) hΘ_inj.injOn γm
    simp only [smul_eq_mul, setIntegral_univ] at hcov
    exact hcov ▸ (setIntegral_le_integral hγm_int.1 (ae_of_all _ hγm_nn)).trans_eq hγm_int.2
  have hlhs_meas : Measurable (fun x : EuclideanSpace ℝ (Fin m) ↦ ∏ j : ι, f j ⟪u j, x⟫ ^ c j) :=
    Finset.measurable_prod _ fun j _ ↦
      ((hf_cd j).continuous.measurable.comp
        (continuous_const.inner continuous_id).measurable).pow_const _
  have hlhs_nn (x : EuclideanSpace ℝ (Fin m)) : 0 ≤ ∏ j : ι, f j ⟪u j, x⟫ ^ c j :=
    Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hf_pos j _).le _
  have hlhs_int : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ ∏ j : ι, f j ⟪u j, x⟫ ^ c j)
      volume :=
    hjac_int.mono' hlhs_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (hlhs_nn x)).symm ▸ hpt x)
  rw [← ofReal_integral_eq_lintegral_ofReal hlhs_int (ae_of_all _ hlhs_nn), ENNReal.ofReal_le_one]
  exact (integral_mono hlhs_int hjac_int hpt).trans hjac_le

private lemma lintegral_prod_rpow_comp_inner_smooth_pos
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {u : ι → E} (hu : ∀ j, ‖u j‖ = 1) {c : ι → ℝ} (hc_pos : ∀ j, 0 < c j)
    (hdecomp : ∀ x : E, ∑ j : ι, (c j * ⟪u j, x⟫) • u j = x)
    {f : ι → ℝ → ℝ} (hf_cd : ∀ j, ContDiff ℝ 1 (f j)) (hf_pos : ∀ j t, 0 < f j t)
    (hf_int : ∀ j, Integrable (f j) volume) :
    ∫⁻ x : E, ENNReal.ofReal (∏ j : ι, f j ⟪u j, x⟫ ^ c j) ∂volume ≤
      ∏ j : ι, ENNReal.ofReal ((∫ t : ℝ, f j t) ^ c j) := by
  let I : ι → ℝ := fun j ↦ ∫ t : ℝ, f j t
  have hI_pos (j : ι) : 0 < I j := by
    have hsupp : Function.support (f j) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun t ↦ (hf_pos j t).ne'
    exact (integral_pos_iff_support_of_nonneg_ae
      (ae_of_all volume fun t ↦ (hf_pos j t).le) (hf_int j)).mpr (by rw [hsupp]; simp)
  let f₀ : ι → ℝ → ℝ := fun j t ↦ f j t / I j
  let e := (stdOrthonormalBasis ℝ E).repr
  let u' : ι → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun j ↦ e (u j)
  have hdecomp' (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
      ∑ j : ι, (c j * ⟪u' j, y⟫) • u' j = y := by
    have h := congrArg e (hdecomp (e.symm y))
    simp only [map_sum, map_smul, LinearIsometryEquiv.apply_symm_apply] at h
    simpa only [u', LinearIsometryEquiv.inner_map_eq_flip,
      LinearIsometryEquiv.apply_symm_apply] using h
  have hle_one := lintegral_prod_rpow_comp_inner_smooth_norm_euclidean
    (fun j ↦ by simp [u', hu j]) hc_pos hdecomp'
    (fun j ↦ (hf_cd j).div_const (I j)) (fun j t ↦ div_pos (hf_pos j t) (hI_pos j))
    (fun j ↦ (hf_int j).div_const (I j))
    (fun j ↦ by simp only [integral_div]; exact div_self (hI_pos j).ne')
  have htrans : ∫⁻ x : E, ENNReal.ofReal (∏ j : ι, f₀ j ⟪u j, x⟫ ^ c j) ∂volume ≤ 1 := by
    rw [← (stdOrthonormalBasis ℝ E).measurePreserving_repr_symm.lintegral_comp_emb
      e.symm.toHomeomorph.measurableEmbedding]
    dsimp only [f₀]; convert hle_one using 3 with y
    simp only [u', e, LinearIsometryEquiv.inner_map_eq_flip]
  have hscale (x : E) : ENNReal.ofReal (∏ j : ι, f j ⟪u j, x⟫ ^ c j) =
      (∏ j : ι, ENNReal.ofReal (I j ^ c j)) *
        ENNReal.ofReal (∏ j : ι, f₀ j ⟪u j, x⟫ ^ c j) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ Real.rpow_nonneg (hI_pos j).le _),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hI_pos j).le _)]
    congr 1; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← Real.mul_rpow (hI_pos j).le (div_pos (hf_pos j _) (hI_pos j)).le,
        mul_div_cancel₀ _ (hI_pos j).ne']
  simp_rw [hscale]
  rw [lintegral_const_mul' _ _ (ENNReal.prod_ne_top (fun _ _ ↦ ENNReal.ofReal_ne_top))]
  exact (mul_le_mul_right htrans _).trans_eq (mul_one _)

private lemma ae_comp_inner_of_ae
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {e : E} (he : ‖e‖ = 1) {P : ℝ → Prop} (hP : ∀ᵐ t : ℝ, P t) :
    ∀ᵐ x : E, P ⟪e, x⟫ := by
  let S : Set ℝ := {t : ℝ | ¬ P t}
  let B : Set ℝ := toMeasurable volume S
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable volume S
  have hB_null : volume B = 0 := (measure_toMeasurable S).trans (ae_iff.mp hP)
  have hg_meas : Measurable (fun x : E ↦ B.indicator (1 : ℝ → ℝ≥0∞) ⟪e, x⟫) :=
    (measurable_one.indicator hB_meas).comp (continuous_const.inner continuous_id).measurable
  have hzero : ∫⁻ x : E, B.indicator (1 : ℝ → ℝ≥0∞) ⟪e, x⟫ ∂volume = 0 := by
    rw [TauCeti.lintegral_eq_lintegral_lintegral_line e he hg_meas.aemeasurable]
    have hinner_val (y : (ℝ ∙ e)ᗮ) :
        (∫⁻ t : ℝ, B.indicator (1 : ℝ → ℝ≥0∞) ⟪e, (y : E) + t • e⟫ ∂volume) = 0 := by
      have hy_orth : ⟪e, (y : E)⟫ = 0 := (Submodule.mem_orthogonal (ℝ ∙ e) (y : E)).mp y.2 e
        (Submodule.subset_span (Set.mem_singleton e))
      have heq (t : ℝ) : ⟪e, (y : E) + t • e⟫ = t := by
        rw [inner_add_right, hy_orth, zero_add, inner_smul_right,
          real_inner_self_eq_norm_sq, he, one_pow, mul_one]
      simp_rw [heq]; rw [lintegral_indicator_one hB_meas, hB_null]
    simp_rw [hinner_val, lintegral_zero]
  filter_upwards [(lintegral_eq_zero_iff hg_meas).mp hzero] with x hx
  by_contra hnot
  have hxB : ⟪e, x⟫ ∈ B := subset_toMeasurable volume S hnot
  simp [hxB] at hx

private lemma lintegral_prod_rpow_comp_inner_integrable_real
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {u : ι → E} (hu : ∀ j, ‖u j‖ = 1) {c : ι → ℝ} (hc_pos : ∀ j, 0 < c j)
    (hdecomp : ∀ x : E, ∑ j : ι, (c j * ⟪u j, x⟫) • u j = x)
    {g : ι → ℝ → ℝ} (hg_meas : ∀ j, Measurable (g j))
    (hg_nn : ∀ j t, 0 ≤ g j t) (hg_int : ∀ j, Integrable (g j) volume) :
    ∫⁻ x : E, ENNReal.ofReal (∏ j : ι, g j ⟪u j, x⟫ ^ c j) ∂volume ≤
      ∏ j : ι, ENNReal.ofReal ((∫ t : ℝ, g j t) ^ c j) := by
  let φ : ℕ → ContDiffBump (0 : ℝ) := ContDiffBump.shrinking zero_lt_one
  let conv : ℕ → ι → ℝ → ℝ := fun k j ↦
    (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g j
  let gk : ℕ → ι → ℝ → ℝ := fun k j t ↦ conv k j t + (k + 1 : ℝ)⁻¹ * Real.exp (-t ^ 2)
  have hconv_cd (k : ℕ) (j : ι) : ContDiff ℝ 1 (conv k j) :=
    (φ k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((φ k).contDiff_normed (n := 1)) (hg_int j).locallyIntegrable
  have hgk_cd (k : ℕ) (j : ι) : ContDiff ℝ 1 (gk k j) := (hconv_cd k j).add (by fun_prop)
  have hgk_pos (k : ℕ) (j : ι) (t : ℝ) : 0 < gk k j t := by
    have hnn : 0 ≤ conv k j t := by
      dsimp only [conv]; rw [convolution_def]
      exact integral_nonneg fun s ↦ mul_nonneg ((φ k).nonneg_normed s) (hg_nn j (t - s))
    linarith [show 0 < (k + 1 : ℝ)⁻¹ * Real.exp (-t ^ 2) by positivity]
  have htail_int (k : ℕ) : Integrable (fun t : ℝ ↦ (k + 1 : ℝ)⁻¹ * Real.exp (-t ^ 2)) volume := by
    simpa using (integrable_exp_neg_mul_sq zero_lt_one).const_mul (k + 1 : ℝ)⁻¹
  have hgk_int (k : ℕ) (j : ι) : Integrable (gk k j) volume :=
    ((φ k).integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (hg_int j)).add (htail_int k)
  have hgauss : ∫ t : ℝ, Real.exp (-t ^ 2) = √π := by
    simpa [one_mul, div_one] using integral_gaussian 1
  have hgk_integral (k : ℕ) (j : ι) :
      ∫ t : ℝ, gk k j t = (∫ t : ℝ, g j t) + (k + 1 : ℝ)⁻¹ * √π := by
    have h1 := (φ k).integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (hg_int j)
    rw [integral_add h1 (htail_int k),
      MeasureTheory.integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ k).integrable_normed (hg_int j),
      ContinuousLinearMap.lsmul_apply, smul_eq_mul, (φ k).integral_normed, one_mul,
      integral_const_mul, hgauss]
  have htail_tend : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹ * √π) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).mul_const √π
  have hL1 (j : ι) : Tendsto (fun k : ℕ ↦ ∫⁻ t : ℝ, ‖gk k j t - g j t‖ₑ ∂volume) atTop (𝓝 0) := by
    have hconv_tend := TauCeti.tendsto_lintegral_enorm_normed_convolution_sub
      (ContDiffBump.tendsto_rOut_shrinking zero_lt_one) (hg_int j)
    have htail_l1 (k : ℕ) :
        ∫⁻ t : ℝ, ‖(k + 1 : ℝ)⁻¹ * Real.exp (-t ^ 2)‖ₑ ∂volume =
          ENNReal.ofReal ((k + 1 : ℝ)⁻¹ * √π) := by
      simp_rw [eNorm_eq_ofReal_abs,
        abs_of_pos (by positivity : 0 < (k + 1 : ℝ)⁻¹ * Real.exp (-_ ^ 2))]
      rw [← ofReal_integral_eq_lintegral_ofReal (htail_int k) (ae_of_all _ fun t ↦ by positivity),
        integral_const_mul, hgauss]
    have hsum_tend : Tendsto (fun k : ℕ ↦ (∫⁻ t : ℝ, ‖conv k j t - g j t‖ₑ ∂volume) +
        ENNReal.ofReal ((k + 1 : ℝ)⁻¹ * √π)) atTop (𝓝 0) := by
      simpa only [add_zero, ENNReal.ofReal_zero] using
        hconv_tend.add (ENNReal.tendsto_ofReal htail_tend)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
      (.of_forall fun _ ↦ bot_le) (.of_forall fun k ↦ ?_)
    have hmeas_diff : Measurable (fun t : ℝ ↦ ‖conv k j t - g j t‖ₑ) :=
      ((hconv_cd k j).continuous.measurable.sub (hg_meas j)).eNorm
    rw [← htail_l1 k, ← lintegral_add_left hmeas_diff]
    exact lintegral_mono fun t ↦ by
      rw [show gk k j t - g j t = (conv k j t - g j t) + (k + 1 : ℝ)⁻¹ * Real.exp (-t ^ 2) by
        dsimp only [gk]; ring]
      exact eNorm_add_le _ _
  let errSum : ℕ → ℝ → ℝ≥0∞ := fun k t ↦ ∑ j : ι, ‖gk k j t - g j t‖ₑ
  have herr_meas (k : ℕ) : AEMeasurable (errSum k) volume :=
    (Finset.measurable_sum _ fun j _ ↦
      ((hgk_cd k j).continuous.measurable.sub (hg_meas j)).eNorm).aemeasurable
  have herr_tend : Tendsto (fun k ↦ ∫⁻ t : ℝ, errSum k t ∂volume) atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ ↦ hL1 j
    simp only [Finset.sum_const_zero] at hsum
    exact hsum.congr fun k ↦ (lintegral_finsetSum _ fun j _ ↦
      ((hgk_cd k j).continuous.measurable.sub (hg_meas j)).eNorm).symm
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
    TauCeti.exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral herr_meas herr_tend
  have hpt_ae (j : ι) : ∀ᵐ t : ℝ, Tendsto (fun n ↦ gk (ψ n) j t) atTop (𝓝 (g j t)) := by
    filter_upwards [hψ_ae] with t ht
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [eDist_eq_eNorm_sub] using tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ht (.of_forall fun _ ↦ bot_le) (.of_forall fun n ↦ Finset.single_le_sum
        (f := fun i ↦ ‖gk (ψ n) i t - g i t‖ₑ) (fun _ _ ↦ bot_le) (Finset.mem_univ j))
  have hE_ae : ∀ᵐ x : E, ∀ j : ι,
      Tendsto (fun n ↦ gk (ψ n) j ⟪u j, x⟫) atTop (𝓝 (g j ⟪u j, x⟫)) :=
    ae_all_iff.mpr fun j ↦ ae_comp_inner_of_ae (hu j) (hpt_ae j)
  let F : ℕ → E → ℝ≥0∞ := fun n x ↦ ENNReal.ofReal (∏ j : ι, gk (ψ n) j ⟪u j, x⟫ ^ c j)
  let F₀ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (∏ j : ι, g j ⟪u j, x⟫ ^ c j)
  have hF_meas (n : ℕ) : Measurable (F n) :=
    (Finset.measurable_prod _ fun j _ ↦ ((hgk_cd (ψ n) j).continuous.measurable.comp
      (continuous_const.inner continuous_id).measurable).pow_const _).ennreal_ofReal
  have hF_tend : ∀ᵐ x : E, Tendsto (fun n ↦ F n x) atTop (𝓝 (F₀ x)) :=
    hE_ae.mono fun x hx ↦ ENNReal.tendsto_ofReal
      (tendsto_finsetProd _ fun j _ ↦ (hx j).rpow_const (Or.inr (hc_pos j).le))
  have hlhs_le : ∫⁻ x : E, F₀ x ∂volume ≤ liminf (fun n ↦ ∫⁻ x : E, F n x ∂volume) atTop :=
    (lintegral_mono_ae (hF_tend.mono fun _ hx ↦ hx.liminf_eq.symm.le)).trans
      (lintegral_liminf_le hF_meas)
  have hsmooth (n : ℕ) : ∫⁻ x : E, F n x ∂volume ≤
      ∏ j : ι, ENNReal.ofReal ((∫ t : ℝ, gk (ψ n) j t) ^ c j) :=
    lintegral_prod_rpow_comp_inner_smooth_pos hu hc_pos hdecomp
      (hgk_cd (ψ n)) (hgk_pos (ψ n)) (hgk_int (ψ n))
  have hrhs_tend : Tendsto (fun n ↦ ∏ j : ι, ENNReal.ofReal ((∫ t : ℝ, gk (ψ n) j t) ^ c j))
      atTop (𝓝 (∏ j : ι, ENNReal.ofReal ((∫ t : ℝ, g j t) ^ c j))) := by
    have hr : Tendsto (fun n ↦ ∏ j : ι, (∫ t : ℝ, gk (ψ n) j t) ^ c j) atTop
        (𝓝 (∏ j : ι, (∫ t : ℝ, g j t) ^ c j)) := by
      refine tendsto_finsetProd _ fun j _ ↦ ?_
      have hint_tend : Tendsto (fun n ↦ ∫ t : ℝ, gk (ψ n) j t) atTop (𝓝 (∫ t : ℝ, g j t)) := by
        simp_rw [hgk_integral]
        simpa only [Function.comp_def, add_zero] using
          ((tendsto_const_nhds (x := ∫ t : ℝ, g j t)).add htail_tend).comp hψ_mono.tendsto_atTop
      exact hint_tend.rpow_const (Or.inr (hc_pos j).le)
    have heq_n (n : ℕ) : ENNReal.ofReal (∏ j : ι, (∫ t : ℝ, gk (ψ n) j t) ^ c j) =
        ∏ j : ι, ENNReal.ofReal ((∫ t : ℝ, gk (ψ n) j t) ^ c j) :=
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦
        Real.rpow_nonneg (integral_nonneg fun t ↦ (hgk_pos _ j t).le) _
    have heq_g : ENNReal.ofReal (∏ j : ι, (∫ t : ℝ, g j t) ^ c j) =
        ∏ j : ι, ENNReal.ofReal ((∫ t : ℝ, g j t) ^ c j) :=
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Real.rpow_nonneg (integral_nonneg (hg_nn j)) _
    simpa only [heq_n, heq_g] using ENNReal.tendsto_ofReal hr
  exact hlhs_le.trans
    ((liminf_le_liminf (Eventually.of_forall hsmooth)).trans_eq hrhs_tend.liminf_eq)

private lemma ennreal_finsetProd_iSup_of_monotone {ι : Type*} (s : Finset ι)
    (a : ℕ → ι → ℝ≥0∞) (ha : ∀ i ∈ s, Monotone (fun n ↦ a n i)) :
    ∏ i ∈ s, (⨆ n : ℕ, a n i) = ⨆ n : ℕ, ∏ i ∈ s, a n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))]
    simp_rw [Finset.prod_insert hj]
    refine le_antisymm ?_ (iSup_le fun n ↦ mul_le_mul (le_iSup (fun k ↦ a k j) n)
      (le_iSup (fun k ↦ ∏ i ∈ s, a k i) n) bot_le bot_le)
    rw [ENNReal.iSup_mul]
    refine iSup_le fun n₁ ↦ by
      rw [ENNReal.mul_iSup]
      exact iSup_le fun n₂ ↦ le_iSup_of_le (max n₁ n₂) (mul_le_mul
        (ha j (Finset.mem_insert_self j s) (le_max_left n₁ n₂)) (Finset.prod_le_prod fun i hi ↦
          ha i (Finset.mem_insert_of_mem hi) (le_max_right n₁ n₂)) bot_le bot_le)

end BrascampLiebHelpers

section BrascampLiebMain

/-- **Ball's normalized rank-one Brascamp–Lieb inequality (`ℝ≥0∞` Lebesgue integral form)**:
if `u : ι → E` are unit vectors and `c : ι → ℝ` are positive weights giving an isotropic rank-one
decomposition `∑ j, (c j * ⟪u j, x⟫) • u j = x`, then for any measurable nonnegative functions
`f j : ℝ → ℝ≥0∞`, `∫⁻ x : E, ∏ j, f j ⟪u j, x⟫ ^ c j ≤ ∏ j, (∫⁻ t, f j t) ^ c j`. -/
theorem lintegral_prod_rpow_comp_inner_le
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {u : ι → E} (hu : ∀ j, ‖u j‖ = 1) {c : ι → ℝ} (hc_pos : ∀ j, 0 < c j)
    (hdecomp : ∀ x : E, ∑ j : ι, (c j * ⟪u j, x⟫) • u j = x)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ j, Measurable (f j)) :
    ∫⁻ x : E, ∏ j : ι, f j ⟪u j, x⟫ ^ c j ∂volume ≤
      ∏ j : ι, (∫⁻ t : ℝ, f j t ∂volume) ^ c j := by
  classical
  by_cases hm : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hm
    have : IsEmpty ι := ⟨fun j ↦ by
      have h1 := hu j; rw [Subsingleton.elim (u j) 0, norm_zero] at h1; exact zero_ne_one h1⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const]
    have hvol : (volume : Measure E) Set.univ = 1 := by
      rw [← lintegral_one,
        ← (stdOrthonormalBasis ℝ E).measurePreserving_repr_symm.lintegral_comp_emb
          (stdOrthonormalBasis ℝ E).repr.symm.toHomeomorph.measurableEmbedding]
      have : IsEmpty (Fin (Module.finrank ℝ E)) := hm ▸ Fin.isEmpty
      rw [lintegral_const, volume_euclideanSpace_eq_dirac,
        Measure.dirac_apply' _ MeasurableSet.univ]
      simp
    rw [hvol, one_mul]
  by_cases hzero : ∃ j : ι, ∫⁻ t : ℝ, f j t ∂volume = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have hae_E : ∀ᵐ x : E, f j₀ ⟪u j₀, x⟫ = 0 :=
      ae_comp_inner_of_ae (hu j₀) ((lintegral_eq_zero_iff (hf j₀)).mp hj₀)
    have hae_prod : ∀ᵐ x : E, ∏ j : ι, f j ⟪u j, x⟫ ^ c j = 0 :=
      hae_E.mono fun x hx ↦ Finset.prod_eq_zero (Finset.mem_univ j₀)
        (by rw [hx, ENNReal.zero_rpow_of_pos (hc_pos j₀)])
    rw [lintegral_congr_ae hae_prod, lintegral_zero]; exact bot_le
  push Not at hzero
  by_cases htop : ∃ j : ι, ∫⁻ t : ℝ, f j t ∂volume = ⊤
  · obtain ⟨j₀, hj₀⟩ := htop
    have hprod_top : ∏ j : ι, (∫⁻ t : ℝ, f j t ∂volume) ^ c j = ⊤ := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), hj₀,
        ENNReal.top_rpow_of_pos (hc_pos j₀), ENNReal.top_mul]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
        (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr (hzero j)) (hc_pos j).le).ne'
    rw [hprod_top]; exact le_top
  let hR : ℕ → ι → ℝ → ℝ≥0∞ := fun R j t ↦
    (Set.Icc (-(R : ℝ)) R).indicator (fun s ↦ min (f j s) R) t
  let gR : ℕ → ι → ℝ → ℝ := fun R j t ↦ (hR R j t).toReal
  have hhR_mono (j : ι) (t : ℝ) : Monotone (fun R ↦ hR R j t) := fun R₁ R₂ hR12 ↦ by
    dsimp only [hR]; by_cases ht1 : t ∈ Set.Icc (-(R₁ : ℝ)) R₁
    · have ht2 : t ∈ Set.Icc (-(R₂ : ℝ)) R₂ :=
        ⟨by linarith [ht1.1, show (R₁ : ℝ) ≤ R₂ from Nat.cast_le.mpr hR12],
         by linarith [ht1.2, show (R₁ : ℝ) ≤ R₂ from Nat.cast_le.mpr hR12]⟩
      rw [Set.indicator_of_mem ht1, Set.indicator_of_mem ht2]
      exact min_le_min_left _ (Nat.cast_le.mpr hR12)
    · rw [Set.indicator_of_notMem ht1]; exact bot_le
  have hhR_le (R : ℕ) (j : ι) (t : ℝ) : hR R j t ≤ f j t := by
    by_cases ht : t ∈ Set.Icc (-(R : ℝ)) R <;> simp [hR, ht]
  have hhR_le_nat (R : ℕ) (j : ι) (t : ℝ) : hR R j t ≤ R := by
    by_cases ht : t ∈ Set.Icc (-(R : ℝ)) R <;> simp [hR, ht]
  have hhR_iSup (j : ι) (t : ℝ) : ⨆ R : ℕ, hR R j t = f j t := by
    refine le_antisymm (iSup_le fun R ↦ hhR_le R j t) ?_
    obtain ⟨M, hM⟩ := exists_nat_ge |t|
    have ht_mem (R : ℕ) (hRM : M ≤ R) : t ∈ Set.Icc (-(R : ℝ)) R :=
      abs_le.mp (hM.trans (Nat.cast_le.mpr hRM))
    have hnat_le {x : ℝ≥0∞} (hx : x ≠ ⊤) {N : ℕ} (hN : x.toReal ≤ N) : x ≤ (N : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hx]
      exact (ENNReal.ofReal_le_ofReal hN).trans_eq (ENNReal.ofReal_natCast _)
    by_cases htop_pt : f j t = ⊤
    · rw [htop_pt]; refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt x.toReal
      refine (hnat_le hx.ne_top (hn.le.trans (Nat.cast_le.mpr (le_max_left n M)))).trans
        (le_iSup_of_le (max n M) ?_)
      simp only [hR, Set.indicator_of_mem (ht_mem (max n M) (le_max_right n M)), htop_pt,
        min_eq_right le_top, le_refl]
    · obtain ⟨K, hK⟩ := exists_nat_ge (f j t).toReal
      refine le_iSup_of_le (max K M) ?_
      have hfK := hnat_le htop_pt (hK.trans (Nat.cast_le.mpr (le_max_left K M)))
      simp only [hR, Set.indicator_of_mem (ht_mem (max K M) (le_max_right K M)),
        min_eq_left hfK, le_refl]
  have hhR_meas (R : ℕ) (j : ι) : Measurable (hR R j) :=
    ((hf j).min measurable_const).indicator measurableSet_Icc
  have hgR_meas (R : ℕ) (j : ι) : Measurable (gR R j) := (hhR_meas R j).ennreal_toReal
  have hgR_ofReal (R : ℕ) (j : ι) (t : ℝ) : ENNReal.ofReal (gR R j t) = hR R j t :=
    ENNReal.ofReal_toReal ((hhR_le_nat R j t).trans_lt (ENNReal.natCast_lt_top R)).ne
  have hgR_int (R : ℕ) (j : ι) : Integrable (gR R j) volume := by
    have hdom : Integrable ((Set.Icc (-(R : ℝ)) R).indicator (fun _ ↦ (R : ℝ))) volume :=
      (continuousOn_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
    refine hdom.mono' (hgR_meas R j).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    by_cases ht : t ∈ Set.Icc (-(R : ℝ)) R
    · rw [Set.indicator_of_mem ht]
      exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg R)
        (by simpa [ENNReal.ofReal_natCast] using hhR_le_nat R j t)
    · simp [hR, ht]
  let FR : ℕ → E → ℝ≥0∞ := fun R x ↦ ∏ j : ι, hR R j ⟪u j, x⟫ ^ c j
  have hFR_iSup (x : E) : ⨆ R : ℕ, FR R x = ∏ j : ι, f j ⟪u j, x⟫ ^ c j := by
    rw [← ennreal_finsetProd_iSup_of_monotone Finset.univ (fun R j ↦ hR R j ⟪u j, x⟫ ^ c j)
      (fun j _ R₁ R₂ h12 ↦ ENNReal.rpow_le_rpow (hhR_mono j _ h12) (hc_pos j).le)]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← ENNReal.iSup_rpow_of_pos (hc_pos j), hhR_iSup j ⟪u j, x⟫]
  rw [show ∫⁻ x : E, ∏ j : ι, f j ⟪u j, x⟫ ^ c j ∂volume = ⨆ R : ℕ, ∫⁻ x : E, FR R x ∂volume by
    simp_rw [← hFR_iSup]
    exact lintegral_iSup (fun R ↦ Finset.measurable_prod _ fun j _ ↦
        ((hhR_meas R j).comp (continuous_const.inner continuous_id).measurable).pow_const _)
      (fun _ _ h12 _ ↦ Finset.prod_le_prod fun j _ ↦
        ENNReal.rpow_le_rpow (hhR_mono j _ h12) (hc_pos j).le)]
  refine iSup_le fun R ↦ ?_
  have hstep := lintegral_prod_rpow_comp_inner_integrable_real hu hc_pos hdecomp
    (hgR_meas R) (fun _ _ ↦ ENNReal.toReal_nonneg) (hgR_int R)
  have hlhs_eq : ∫⁻ x : E, FR R x ∂volume =
      ∫⁻ x : E, ENNReal.ofReal (∏ j : ι, gR R j ⟪u j, x⟫ ^ c j) ∂volume :=
    lintegral_congr fun x ↦ by
      rw [ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (hc_pos j).le, hgR_ofReal]
  have hrhs_eq : ∏ j : ι, ENNReal.ofReal ((∫ t : ℝ, gR R j t) ^ c j) =
      ∏ j : ι, (∫⁻ t : ℝ, hR R j t ∂volume) ^ c j := Finset.prod_congr rfl fun j _ ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
        (hc_pos j).le, ofReal_integral_eq_lintegral_ofReal (hgR_int R j)
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    simp_rw [hgR_ofReal]
  rw [hlhs_eq]
  exact hstep.trans (hrhs_eq.symm ▸ Finset.prod_le_prod fun j _ ↦
    ENNReal.rpow_le_rpow (lintegral_mono (hhR_le R j)) (hc_pos j).le)

/-- A.e.-measurable variant of `MeasureTheory.lintegral_prod_rpow_comp_inner_le`. -/
theorem lintegral_prod_rpow_comp_inner_le_of_aemeasurable
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {u : ι → E} (hu : ∀ j, ‖u j‖ = 1) {c : ι → ℝ} (hc_pos : ∀ j, 0 < c j)
    (hdecomp : ∀ x : E, ∑ j : ι, (c j * ⟪u j, x⟫) • u j = x)
    {f : ι → ℝ → ℝ≥0∞} (hf : ∀ j, AEMeasurable (f j) volume) :
    ∫⁻ x : E, ∏ j : ι, f j ⟪u j, x⟫ ^ c j ∂volume ≤
      ∏ j : ι, (∫⁻ t : ℝ, f j t ∂volume) ^ c j := by
  let f' : ι → ℝ → ℝ≥0∞ := fun j ↦ (hf j).mk (f j)
  have hE_ae : ∀ᵐ x : E, ∀ j : ι, f j ⟪u j, x⟫ = f' j ⟪u j, x⟫ :=
    ae_all_iff.mpr fun j ↦ ae_comp_inner_of_ae (hu j) (hf j).ae_eq_mk
  rw [lintegral_congr_ae (hE_ae.mono fun x hx ↦ Finset.prod_congr rfl fun j _ ↦ by rw [hx j]),
    Finset.prod_congr rfl fun j _ ↦ by rw [lintegral_congr_ae (hf j).ae_eq_mk]]
  exact lintegral_prod_rpow_comp_inner_le hu hc_pos hdecomp (fun j ↦ (hf j).measurable_mk)

/-- **Ball's normalized rank-one Brascamp–Lieb inequality (Bochner integral form)**:
if `u : ι → E` are unit vectors and `c : ι → ℝ` are positive weights giving an isotropic rank-one
decomposition `∑ j, (c j * ⟪u j, x⟫) • u j = x`, then for any measurable nonnegative integrable
functions `f j : ℝ → ℝ`, the product `x ↦ ∏ j, f j ⟪u j, x⟫ ^ c j` is integrable on `E` and
`∫ x : E, ∏ j, f j ⟪u j, x⟫ ^ c j ≤ ∏ j, (∫ t, f j t) ^ c j`. -/
theorem integral_prod_rpow_comp_inner_le
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {u : ι → E} (hu : ∀ j, ‖u j‖ = 1) {c : ι → ℝ} (hc_pos : ∀ j, 0 < c j)
    (hdecomp : ∀ x : E, ∑ j : ι, (c j * ⟪u j, x⟫) • u j = x)
    {f : ι → ℝ → ℝ} (hf_meas : ∀ j, Measurable (f j))
    (hf_nn : ∀ j t, 0 ≤ f j t) (hf_int : ∀ j, Integrable (f j) volume) :
    Integrable (fun x : E ↦ ∏ j : ι, f j ⟪u j, x⟫ ^ c j) volume ∧
      ∫ x : E, ∏ j : ι, f j ⟪u j, x⟫ ^ c j ≤ ∏ j : ι, (∫ t : ℝ, f j t) ^ c j := by
  let F : E → ℝ := fun x ↦ ∏ j : ι, f j ⟪u j, x⟫ ^ c j
  have hF_meas : Measurable F := Finset.measurable_prod _ fun j _ ↦
    ((hf_meas j).comp (continuous_const.inner continuous_id).measurable).pow_const _
  have hF_nn (x : E) : 0 ≤ F x := Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hf_nn j _) _
  have hlin := lintegral_prod_rpow_comp_inner_le hu hc_pos hdecomp
    (fun j ↦ (hf_meas j).ennreal_ofReal)
  have hlhs_eq : ∫⁻ x : E, ‖F x‖ₑ ∂volume =
      ∫⁻ x : E, ∏ j : ι, ENNReal.ofReal (f j ⟪u j, x⟫) ^ c j ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    rw [eNorm_eq_ofReal_abs, abs_of_nonneg (hF_nn x),
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Real.rpow_nonneg (hf_nn j _) _]
    exact Finset.prod_congr rfl fun j _ ↦
      (ENNReal.ofReal_rpow_of_nonneg (hf_nn j _) (hc_pos j).le).symm
  have hrhs_eq : ∏ j : ι, (∫⁻ t : ℝ, ENNReal.ofReal (f j t) ∂volume) ^ c j =
      ENNReal.ofReal (∏ j : ι, (∫ t : ℝ, f j t) ^ c j) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Real.rpow_nonneg (integral_nonneg (hf_nn j)) _]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_int j) (ae_of_all _ (hf_nn j)),
        ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (hf_nn j)) (hc_pos j).le]
  have hF_int : Integrable F volume := ⟨hF_meas.aestronglyMeasurable,
    show ∫⁻ x : E, ‖F x‖ₑ ∂volume < ⊤ from
      hlhs_eq ▸ hlin.trans_lt (hrhs_eq.symm ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hF_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff
    (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (integral_nonneg (hf_nn j)) _),
    ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ hF_nn)]
  simpa only [eNorm_eq_ofReal_abs, abs_of_nonneg (hF_nn _), ← hlhs_eq, ← hrhs_eq] using hlin

/-- `AEStronglyMeasurable` convenience version of
`MeasureTheory.integral_prod_rpow_comp_inner_le`. -/
theorem integral_prod_rpow_comp_inner_le_of_aestronglyMeasurable
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι]
    {u : ι → E} (hu : ∀ j, ‖u j‖ = 1) {c : ι → ℝ} (hc_pos : ∀ j, 0 < c j)
    (hdecomp : ∀ x : E, ∑ j : ι, (c j * ⟪u j, x⟫) • u j = x)
    {f : ι → ℝ → ℝ} (hf_nn : ∀ j t, 0 ≤ f j t) (hf_int : ∀ j, Integrable (f j) volume) :
    Integrable (fun x : E ↦ ∏ j : ι, f j ⟪u j, x⟫ ^ c j) volume ∧
      ∫ x : E, ∏ j : ι, f j ⟪u j, x⟫ ^ c j ≤ ∏ j : ι, (∫ t : ℝ, f j t) ^ c j := by
  let f' : ι → ℝ → ℝ := fun j t ↦ max ((hf_int j).aestronglyMeasurable.mk (f j) t) 0
  have hf_ae (j : ι) : f j =ᵐ[volume] f' j :=
    (hf_int j).aestronglyMeasurable.ae_eq_mk.mono fun t ht ↦ by
      dsimp only [f']; rw [← ht, max_eq_left (hf_nn j t)]
  obtain ⟨hF'_int, hF'_le⟩ := integral_prod_rpow_comp_inner_le hu hc_pos hdecomp
    (fun j ↦ (hf_int j).aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const)
    (fun _ _ ↦ le_max_right _ _) (fun j ↦ (hf_int j).congr (hf_ae j))
  have hE_ae : ∀ᵐ x : E, ∀ j : ι, f j ⟪u j, x⟫ = f' j ⟪u j, x⟫ :=
    ae_all_iff.mpr fun j ↦ ae_comp_inner_of_ae (hu j) (hf_ae j)
  have hprod_ae : (fun x : E ↦ ∏ j : ι, f' j ⟪u j, x⟫ ^ c j) =ᵐ[volume]
      fun x : E ↦ ∏ j : ι, f j ⟪u j, x⟫ ^ c j :=
    hE_ae.mono fun x hx ↦ Finset.prod_congr rfl fun j _ ↦ by rw [hx j]
  refine ⟨hF'_int.congr hprod_ae, ?_⟩
  rw [← integral_congr_ae hprod_ae]
  exact hF'_le.trans_eq (Finset.prod_congr rfl fun j _ ↦ by rw [integral_congr_ae (hf_ae j).symm])

end BrascampLiebMain

/-! ### Section 3: Convolution $L^\infty$ Bounds -/

section ConvolutionLInfty

/-- Pointwise $L^\infty$ convolution bound in `ℝ≥0∞`: if `f t ≤ M` everywhere and `g` is
a.e. measurable, then `∫⁻ t, f (x - t) * g t ≤ M * ∫⁻ t, g t`. -/
theorem lintegral_convolution_le_of_le
    {E : Type*} [Sub E] [MeasurableSpace E]
    {μ : Measure E} {f g : E → ℝ≥0∞} {M : ℝ≥0∞}
    (hf : ∀ t, f t ≤ M) (hg : AEMeasurable g μ) (x : E) :
    ∫⁻ t : E, f (x - t) * g t ∂μ ≤ M * ∫⁻ t : E, g t ∂μ :=
  (lintegral_mono fun t ↦ mul_le_mul_left (hf (x - t)) (g t)).trans_eq
    (lintegral_const_mul'' M hg)

/-- Symmetric $L^\infty$ convolution bound in `ℝ≥0∞`: if `g t ≤ M` everywhere and `f` is
a.e. measurable on a left-translation and negation-invariant measure `μ`, then
`∫⁻ t, f (x - t) * g t ≤ M * ∫⁻ t, f t`. -/
theorem lintegral_convolution_le_of_le_right
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {f g : E → ℝ≥0∞} {M : ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : ∀ t, g t ≤ M) (x : E) :
    ∫⁻ t : E, f (x - t) * g t ∂μ ≤ M * ∫⁻ t : E, f t ∂μ := by
  have hmp : MeasurePreserving (fun t : E ↦ x - t) μ μ := Measure.measurePreserving_sub_left μ x
  refine (lintegral_mono fun t ↦
    (mul_le_mul_right (hg t) (f (x - t))).trans_eq (mul_comm _ _)).trans_eq ?_
  change ∫⁻ t : E, M * (f ∘ fun t : E ↦ x - t) t ∂μ = M * ∫⁻ t : E, f t ∂μ
  rw [lintegral_const_mul'' M (hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)]
  exact congrArg (M * ·) (hmp.lintegral_comp_emb (Homeomorph.subLeft x).measurableEmbedding f)

/-- Left $L^\infty$ bound for `InformationTheory.densityConv`: if `0 ≤ f ≤ M₁`, `0 ≤ g`, and `g`
is integrable, then `densityConv f g x ≤ M₁ * ∫ y, g y`. -/
theorem densityConv_le_mul_integral_left
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f g : E → ℝ} {M₁ : ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ M₁)
    (hg_nn : ∀ y, 0 ≤ g y) (hg_int : Integrable g volume) (x : E) :
    densityConv f g x ≤ M₁ * ∫ y : E, g y := by
  rw [densityConv_apply]
  by_cases hfg : Integrable (fun y : E ↦ f y * g (x - y)) volume
  · refine (integral_mono hfg ((hg_int.comp_sub_left x).const_mul M₁) fun y ↦
      mul_le_mul_of_nonneg_right (hf_le y) (hg_nn (x - y))).trans_eq ?_
    rw [integral_const_mul, integral_sub_left_eq_self g volume x]
  · rw [integral_undef hfg]; exact mul_nonneg ((hf_nn 0).trans (hf_le 0)) (integral_nonneg hg_nn)

/-- Right $L^\infty$ bound for `InformationTheory.densityConv`: if `0 ≤ f`, `f` is integrable,
and `0 ≤ g ≤ M₂`, then `densityConv f g x ≤ M₂ * ∫ y, f y`. -/
theorem densityConv_le_mul_integral_right
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f g : E → ℝ} {M₂ : ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hf_int : Integrable f volume)
    (hg_nn : ∀ y, 0 ≤ g y) (hg_le : ∀ y, g y ≤ M₂) (x : E) :
    densityConv f g x ≤ M₂ * ∫ y : E, f y := by
  rw [densityConv_apply]
  by_cases hfg : Integrable (fun y : E ↦ f y * g (x - y)) volume
  · refine (integral_mono hfg (hf_int.mul_const M₂) fun y ↦
      mul_le_mul_of_nonneg_left (hg_le (x - y)) (hf_nn y)).trans_eq ?_
    rw [integral_mul_const, mul_comm]
  · rw [integral_undef hfg]; exact mul_nonneg ((hg_nn 0).trans (hg_le 0)) (integral_nonneg hf_nn)

/-- Convolution of two probability densities bounded by `M₁` and `M₂` is pointwise bounded by
`min M₁ M₂`. -/
theorem densityConv_le_min
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f g : E → ℝ} {M₁ M₂ : ℝ}
    (hf : IsProbabilityDensity f) (hg : IsProbabilityDensity g)
    (hf_le : ∀ y, f y ≤ M₁) (hg_le : ∀ y, g y ≤ M₂) (x : E) :
    densityConv f g x ≤ min M₁ M₂ :=
  le_min
    ((densityConv_le_mul_integral_left hf.nonneg hf_le hg.nonneg hg.integrable x).trans_eq
      (by rw [hg.integral_eq_one, mul_one]))
    ((densityConv_le_mul_integral_right hf.nonneg hf.integrable hg.nonneg hg_le x).trans_eq
      (by rw [hf.integral_eq_one, mul_one]))

/-- Pointwise `iSup` bound for `densityConv` of bounded probability densities. -/
theorem densityConv_le_min_iSup
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f g : E → ℝ}
    (hf : IsProbabilityDensity f) (hg : IsProbabilityDensity g)
    (hf_bdd : BddAbove (Set.range f)) (hg_bdd : BddAbove (Set.range g)) (x : E) :
    densityConv f g x ≤ min (⨆ y : E, f y) (⨆ y : E, g y) :=
  densityConv_le_min hf hg (fun y ↦ le_ciSup hf_bdd y) (fun y ↦ le_ciSup hg_bdd y) x

/-- Global $L^\infty$ bound for `densityConv`: `⨆ x, densityConv f g x ≤ min (⨆ y, f y) (⨆ y, g y)`
for bounded probability densities `f` and `g`. -/
theorem iSup_densityConv_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] {f g : E → ℝ}
    (hf : IsProbabilityDensity f) (hg : IsProbabilityDensity g)
    (hf_bdd : BddAbove (Set.range f)) (hg_bdd : BddAbove (Set.range g)) :
    (⨆ x : E, densityConv f g x) ≤ min (⨆ y : E, f y) (⨆ y : E, g y) :=
  ciSup_le (densityConv_le_min_iSup hf hg hf_bdd hg_bdd)

end ConvolutionLInfty

/-! ### Section 4: Non-Tautology Equality and Sharpness Witnesses -/

section Witnesses

/-- **Equality witness**: on `EuclideanSpace ℝ (Fin 2)` with the standard orthonormal basis
`uᵢ = eᵢ` and weights `cᵢ = 1`, taking `f₀ = 1_{[0, 2]}` and `f₁ = 1_{[0, 3]}` achieves exact
equality `6 = 2 * 3` in `MeasureTheory.integral_prod_rpow_comp_inner_le`. -/
theorem brascampLieb_orthonormal_witness :
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let f : Fin 2 → ℝ → ℝ := ![
      (Set.Icc (0 : ℝ) 2).indicator (fun _ ↦ 1),
      (Set.Icc (0 : ℝ) 3).indicator (fun _ ↦ 1)]
    (∀ j, ‖u j‖ = 1) ∧ (∀ j, 0 < c j) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), ∑ j : Fin 2, (c j * ⟪u j, x⟫) • u j = x) ∧
    (∀ j, Measurable (f j)) ∧ (∀ j t, 0 ≤ f j t) ∧ (∀ j, Integrable (f j) volume) ∧
    (∫ x : EuclideanSpace ℝ (Fin 2), ∏ j : Fin 2, f j ⟪u j, x⟫ ^ c j = 6) ∧
    (∏ j : Fin 2, (∫ t : ℝ, f j t) ^ c j = 6) := by
  intro u c f
  have hdecomp : ∀ x : EuclideanSpace ℝ (Fin 2), ∑ j : Fin 2, (c j * ⟪u j, x⟫) • u j = x :=
    fun x ↦ by simpa only [c, one_mul, real_inner_comm] using
      (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr' x
  have hf_int : ∀ j, Integrable (f j) volume := fun j ↦ by
    fin_cases j <;>
      exact (continuousOn_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hint0 : ∫ t : ℝ, f 0 t = 2 := by simp [f, integral_indicator measurableSet_Icc]
  have hint1 : ∫ t : ℝ, f 1 t = 3 := by simp [f, integral_indicator measurableSet_Icc]
  have hprod_rhs : ∏ j : Fin 2, (∫ t : ℝ, f j t) ^ c j = 6 := by
    rw [Fin.prod_univ_two]; simp [c, hint0, hint1]; norm_num
  have hprod_lhs : ∫ x : EuclideanSpace ℝ (Fin 2), ∏ j : Fin 2, f j ⟪u j, x⟫ ^ c j = 6 := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]
    have hfun : (fun z : Fin 2 → ℝ ↦ ∏ j : Fin 2, f j ⟪u j, WithLp.toLp 2 z⟫ ^ c j) =
        fun z : Fin 2 → ℝ ↦ ∏ j : Fin 2, f j (z j) := by
      ext z; refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj : ⟪u j, WithLp.toLp 2 z⟫ = z j := by
        simp [u, PiLp.inner_apply, EuclideanSpace.basisFun_apply]
      simp only [c, Real.rpow_one, hj]
    rw [hfun, integral_fintype_prod_volume_eq_prod f, Fin.prod_univ_two, hint0, hint1]
    norm_num
  exact ⟨fun j ↦ (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one j,
    fun _ ↦ one_pos, hdecomp,
    fun j ↦ by fin_cases j <;> exact measurable_one.indicator measurableSet_Icc,
    fun j t ↦ by fin_cases j <;> exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t,
    hf_int, hprod_lhs, hprod_rhs⟩

/-- **Sharpness counterexample (dropping isotropic decomposition)**: on `ℝ` with `ι = Fin 1`,
`u₀ = 1` (`‖u₀‖ = 1`), and `c₀ = 2 > 0`, the function `f₀ = 1_{[0, 1/2]}` violates
`lintegral_prod_rpow_comp_inner_le`: `1/2 > (1/2)^2 = 1/4`. -/
theorem brascampLieb_unnormalized_counterexample :
    let u : Fin 1 → ℝ := fun _ ↦ 1
    let c : Fin 1 → ℝ := fun _ ↦ 2
    let f : Fin 1 → ℝ → ℝ≥0∞ := fun _ ↦ (Set.Icc (0 : ℝ) (1 / 2)).indicator 1
    (∀ j, ‖u j‖ = 1) ∧ (∀ j, 0 < c j) ∧ (∀ j, Measurable (f j)) ∧
    ∏ j : Fin 1, (∫⁻ t : ℝ, f j t ∂volume) ^ c j <
      ∫⁻ x : ℝ, ∏ j : Fin 1, f j ⟪u j, x⟫ ^ c j ∂volume := by
  intro u c f
  refine ⟨fun _ ↦ by simp [u], fun _ ↦ by norm_num [c],
    fun _ ↦ measurable_one.indicator measurableSet_Icc, ?_⟩
  have hI : ∫⁻ t : ℝ, f 0 t ∂volume = ENNReal.ofReal (1 / 2) := by
    simp [f, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
  have hrhs : ∫⁻ x : ℝ, ∏ j : Fin 1, f j ⟪u j, x⟫ ^ c j ∂volume = ENNReal.ofReal (1 / 2) := by
    simp only [Fin.prod_univ_one, c, u]
    have heq : (fun x : ℝ ↦ f 0 ⟪(1 : ℝ), x⟫ ^ (2 : ℝ)) = f 0 := by
      ext x; rw [show ⟪(1 : ℝ), x⟫ = x by simp]
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 2⁻¹ <;> simp [f, hx]
    rw [heq, hI]
  rw [Fin.prod_univ_one, hrhs, hI]; dsimp only [c]
  rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-- **Sharpness counterexample (dropping unit-norm hypothesis `‖u j‖ = 1`)**: on `ℝ` with
`ι = Fin 1`, `u₀ = (√2)⁻¹`, and `c₀ = 2 > 0`, the isotropic rank-one decomposition
`(c₀ * ⟪u₀, x⟫) • u₀ = x` holds, yet `f₀ = 1_{[0, 1]}` violates the inequality:
`1 < √2`. -/
theorem brascampLieb_nonunit_counterexample :
    let u : Fin 1 → ℝ := fun _ ↦ (√2)⁻¹
    let c : Fin 1 → ℝ := fun _ ↦ 2
    let f : Fin 1 → ℝ → ℝ≥0∞ := fun _ ↦ (Set.Icc (0 : ℝ) 1).indicator 1
    (∀ j, 0 < c j) ∧ (∀ x : ℝ, ∑ j : Fin 1, (c j * ⟪u j, x⟫) • u j = x) ∧
    (∀ j, Measurable (f j)) ∧
    ∏ j : Fin 1, (∫⁻ t : ℝ, f j t ∂volume) ^ c j <
      ∫⁻ x : ℝ, ∏ j : Fin 1, f j ⟪u j, x⟫ ^ c j ∂volume := by
  intro u c f
  have hdecomp : ∀ x : ℝ, ∑ j : Fin 1, (c j * ⟪u j, x⟫) • u j = x := fun x ↦ by
    simp only [Fin.sum_univ_one, c, u, smul_eq_mul]
    have hsq : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    calc (2 * ⟪(√2)⁻¹, x⟫) * (√2)⁻¹ = 2 * ((√2)⁻¹ * (√2)⁻¹) * x := by
          rw [show ⟪(√2)⁻¹, x⟫ = x * (√2)⁻¹ from rfl]; ring
      _ = x := by rw [hsq]; ring
  refine ⟨fun _ ↦ by norm_num [c], hdecomp,
    fun _ ↦ measurable_one.indicator measurableSet_Icc, ?_⟩
  have hlhs : ∏ j : Fin 1, (∫⁻ t : ℝ, f j t ∂volume) ^ c j = 1 := by
    simp [f, c, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
  have hrhs : ∫⁻ x : ℝ, ∏ j : Fin 1, f j ⟪u j, x⟫ ^ c j ∂volume = ENNReal.ofReal (√2) := by
    have heq : (fun x : ℝ ↦ ∏ j : Fin 1, f j ⟪u j, x⟫ ^ c j) =
        (Set.Icc (0 : ℝ) (√2)).indicator 1 := by
      ext x; rw [Fin.prod_univ_one, show ⟪u 0, x⟫ = (√2)⁻¹ * x from mul_comm _ _]
      have hmem : (√2)⁻¹ * x ∈ Set.Icc (0 : ℝ) 1 ↔ x ∈ Set.Icc (0 : ℝ) (√2) := by
        have hpos : (0 : ℝ) < √2 := by positivity
        simp only [Set.mem_Icc]; constructor <;> rintro ⟨h1, h2⟩
        · exact ⟨by nlinarith [inv_pos.mpr hpos],
            by rw [← div_eq_inv_mul, div_le_one hpos] at h2; exact h2⟩
        · exact ⟨mul_nonneg (inv_nonneg.mpr hpos.le) h1,
            by rw [← div_eq_inv_mul, div_le_one hpos]; exact h2⟩
      by_cases hx : x ∈ Set.Icc (0 : ℝ) (√2)
      · simp [f, c, hx, hmem.mpr hx]
      · simp [f, c, hx, mt hmem.mp hx]
    rw [heq, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, sub_zero]
  rw [hlhs, hrhs, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two)

/-- Active witness for `MeasureTheory.densityConv_le_min`: convolving `1_{[0, 1]}` with itself on
`ℝ` gives a pair of probability densities bounded by `1` whose convolution satisfies
`densityConv f f x ≤ 1` everywhere and attains `densityConv f f 1 = 1`. -/
theorem densityConv_le_min_witness :
    let f : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
    IsProbabilityDensity f ∧ (∀ x, f x ≤ 1) ∧
    (∀ x, densityConv f f x ≤ 1) ∧ densityConv f f 1 = 1 := by
  intro f
  have hf_int : Integrable f volume :=
    (continuousOn_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hf_one : ∫ x : ℝ, f x = 1 := by simp [f, integral_indicator measurableSet_Icc]
  have hf_prob : IsProbabilityDensity f :=
    ⟨fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x, hf_int, hf_one⟩
  have hf_le : ∀ x, f x ≤ 1 := fun x ↦ by by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [f, hx]
  have hconv_one : densityConv f f 1 = 1 := by
    rw [densityConv_apply]
    have heq : (fun y : ℝ ↦ f y * f (1 - y)) = f := by
      ext y; by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
      · have hy' : 1 - y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        simp [f, hy, hy']
      · simp [f, hy]
    rw [heq, hf_one]
  exact ⟨hf_prob, hf_le, fun x ↦ by
    simpa only [min_self] using densityConv_le_min hf_prob hf_prob hf_le hf_le x, hconv_one⟩

end Witnesses

end MeasureTheory

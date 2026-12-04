module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Matrix $\ell_1$ Operator Norm and Algebra-Norm Gelfand Spectral Radius Bounds

This module packages the induced $\ell_\infty$ operator norm, the induced $\ell_1$ operator norm
$\|A\|_1 = \max_j \sum_i \|A_{ij}\| = \|A^{\mathsf{T}}\|_\infty$, and the Frobenius norm as
`AlgebraNorm`s on square matrices, and connects arbitrary submultiplicative matrix algebra norms
`N : AlgebraNorm ℂ (Matrix ι ι ℂ)` to `spectrum ℂ A`, `spectralRadius ℂ A`, and Gelfand's
spectral radius formula.

## Main declarations

- `Matrix.linftyOpAlgebraNorm`, `Matrix.l1OpAlgebraNorm`, `Matrix.frobeniusAlgebraNorm`:
  bundled `AlgebraNorm` instances for the $\ell_\infty$, $\ell_1$, and Frobenius matrix norms,
  with explicit entrywise evaluation lemmas (`linftyOpAlgebraNorm_apply`,
  `l1OpAlgebraNorm_apply`, `frobeniusAlgebraNorm_apply`).
- `Matrix.norm_le_algebraNorm_of_mem_spectrum`,
  `Matrix.norm_le_algebraNorm_pow_rpow_inv`: eigenvalue modulus bounds by `N A` and
  `(N (A ^ k)) ^ (k : ℝ)⁻¹` for any `N : AlgebraNorm ℂ (Matrix ι ι ℂ)`.
- `Matrix.tendsto_algebraNorm_pow_rpow_inv`,
  `Matrix.spectralRadius_inv_eq_sInf_inv`: Gelfand's limit
  $\lim_{k \to \infty} N(A^k)^{1/k} = \rho(A)$ for every matrix `AlgebraNorm` and inverse
  spectral radius formula $\rho(A^{-1}) = (\inf_{\lambda \in \sigma(A)} |\lambda|)^{-1}$.
-/

public section

open scoped ENNReal NNReal Topology
open Filter

namespace Matrix

section MatrixAlgebraNorms

variable {n R α : Type*} [Fintype n]

/-- The induced $\ell_\infty$ operator norm on `Matrix n n α` bundled as an `AlgebraNorm`. -/
noncomputable def linftyOpAlgebraNorm [NormedField R] [NormedRing α] [NormedAlgebra R α]
    [DecidableEq n] : AlgebraNorm R (Matrix n n α) :=
  let : NormedRing (Matrix n n α) := Matrix.linftyOpNormedRing
  let : NormedAlgebra R (Matrix n n α) := Matrix.linftyOpNormedAlgebra
  { toFun := norm
    map_zero' := norm_zero
    add_le' := norm_add_le
    neg' := norm_neg
    mul_le' := norm_mul_le
    eq_zero_of_map_eq_zero' := fun _ h ↦ norm_eq_zero.mp h
    smul' := norm_smul }

/-- Explicit row-sum formula for `Matrix.linftyOpAlgebraNorm`. -/
theorem linftyOpAlgebraNorm_apply [NormedField R] [NormedRing α] [NormedAlgebra R α]
    [DecidableEq n] (A : Matrix n n α) :
    linftyOpAlgebraNorm (R := R) A =
      ((Finset.univ.sup fun i : n ↦ ∑ j : n, ‖A i j‖₊ : ℝ≥0) : ℝ) :=
  @linfty_opNorm_def n n α _ _ _ A

/-- The induced $\ell_1$ operator norm `‖A‖₁ = ‖Aᵀ‖∞` on `Matrix n n α` bundled as an
`AlgebraNorm`. -/
noncomputable def l1OpAlgebraNorm [NormedField R] [NormedRing α] [NormedAlgebra R α]
    [DecidableEq n] : AlgebraNorm R (Matrix n n α) where
  toFun A := linftyOpAlgebraNorm (R := R) Aᵀ
  map_zero' := by simp [transpose_zero]
  add_le' A B := by
    rw [transpose_add]
    exact map_add_le_add (linftyOpAlgebraNorm (R := R)) Aᵀ Bᵀ
  neg' A := by
    rw [transpose_neg]
    exact map_neg_eq_map (linftyOpAlgebraNorm (R := R)) Aᵀ
  mul_le' A B := by
    rw [linftyOpAlgebraNorm_apply, linftyOpAlgebraNorm_apply, linftyOpAlgebraNorm_apply,
      ← NNReal.coe_mul, NNReal.coe_le_coe]
    simp_rw [transpose_apply, Matrix.mul_apply]
    calc
      (Finset.univ.sup fun k ↦ ∑ i, ‖∑ j, A i j * B j k‖₊) ≤
          Finset.univ.sup fun k ↦ ∑ i, ∑ j, ‖A i j‖₊ * ‖B j k‖₊ :=
        Finset.sup_mono_fun fun k _ ↦
          Finset.sum_le_sum fun i _ ↦ nnNorm_sum_le_of_le _ fun j _ ↦ nnNorm_mul_le _ _
      _ = Finset.univ.sup fun k ↦ ∑ j, (∑ i, ‖A i j‖₊) * ‖B j k‖₊ := by
        congr 1 with k
        rw [@Finset.sum_comm n]
        simp only [Finset.sum_mul]
      _ ≤ Finset.univ.sup fun k ↦
            ∑ j, (Finset.univ.sup fun j' ↦ ∑ i, ‖A i j'‖₊) * ‖B j k‖₊ := by
        refine Finset.sup_mono_fun fun k _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
        exact mul_le_mul_of_nonneg_right
          (Finset.le_sup (f := fun j' ↦ ∑ i : n, ‖A i j'‖₊) hj) zero_le
      _ ≤ (Finset.univ.sup fun j ↦ ∑ i, ‖A i j‖₊) *
            Finset.univ.sup fun k ↦ ∑ j, ‖B j k‖₊ := by
        simp only [← Finset.mul_sum, ← NNReal.mul_finset_sup]
        rfl
  eq_zero_of_map_eq_zero' A hA :=
    Matrix.transpose_injective (eq_zero_of_map_eq_zero (linftyOpAlgebraNorm (R := R)) hA)
  smul' r A := by
    rw [Matrix.transpose_smul]
    exact map_smul_eq_mul (linftyOpAlgebraNorm (R := R)) r Aᵀ

/-- Explicit column-sum formula for `Matrix.l1OpAlgebraNorm`. -/
theorem l1OpAlgebraNorm_apply [NormedField R] [NormedRing α] [NormedAlgebra R α]
    [DecidableEq n] (A : Matrix n n α) :
    l1OpAlgebraNorm (R := R) A =
      ((Finset.univ.sup fun j : n ↦ ∑ i : n, ‖A i j‖₊ : ℝ≥0) : ℝ) := by
  change linftyOpAlgebraNorm (R := R) Aᵀ = _
  rw [linftyOpAlgebraNorm_apply]
  simp only [transpose_apply]

/-- The Frobenius norm on `Matrix n n α` (`[RCLike α]`) bundled as an `AlgebraNorm`. -/
noncomputable def frobeniusAlgebraNorm [RCLike α] [NormedField R] [NormedAlgebra R α]
    [DecidableEq n] : AlgebraNorm R (Matrix n n α) :=
  let : NormedRing (Matrix n n α) := Matrix.frobeniusNormedRing
  let : NormedAlgebra R (Matrix n n α) := Matrix.frobeniusNormedAlgebra
  { toFun := norm
    map_zero' := norm_zero
    add_le' := norm_add_le
    neg' := norm_neg
    mul_le' := norm_mul_le
    eq_zero_of_map_eq_zero' := fun _ h ↦ norm_eq_zero.mp h
    smul' := norm_smul }

/-- Explicit entrywise Euclidean-sum formula for `Matrix.frobeniusAlgebraNorm`. -/
theorem frobeniusAlgebraNorm_apply [RCLike α] [NormedField R] [NormedAlgebra R α]
    [DecidableEq n] (A : Matrix n n α) :
    frobeniusAlgebraNorm (R := R) A = (∑ i : n, ∑ j : n, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
  @frobenius_norm_def n n α _ _ _ A

end MatrixAlgebraNorms

section ComplexSpectralBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma algebraNorm_sum_le {κ : Type*} (N : AlgebraNorm ℂ (Matrix ι ι ℂ))
    (s : Finset κ) (f : κ → Matrix ι ι ℂ) :
    N (∑ x ∈ s, f x) ≤ ∑ x ∈ s, N (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add N _ _).trans (add_le_add_right ih _)

private lemma algebraNorm_le_const_mul_linfty (N : AlgebraNorm ℂ (Matrix ι ι ℂ))
    (A : Matrix ι ι ℂ) :
    N A ≤ (∑ i : ι, ∑ j : ι, N (Matrix.single i j 1) + 1) * linftyOpAlgebraNorm (R := ℂ) A := by
  have hsum : A = ∑ i : ι, ∑ j : ι, A i j • Matrix.single i j (1 : ℂ) := by
    ext r c
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hbound : N A ≤ ∑ i : ι, ∑ j : ι, ‖A i j‖ * N (Matrix.single i j 1) := by
    conv_lhs => rw [hsum]
    refine (algebraNorm_sum_le N _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (algebraNorm_sum_le N _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact (map_smul_eq_mul N (A i j) (Matrix.single i j 1)).le
  have hlinf : ∀ i j : ι, ‖A i j‖ ≤ linftyOpAlgebraNorm (R := ℂ) A := fun i j ↦
    @norm_apply_le_linfty_opNorm ι ι ℂ _ _ _ A i j
  calc N A ≤ ∑ i : ι, ∑ j : ι, ‖A i j‖ * N (Matrix.single i j 1) := hbound
    _ ≤ ∑ i : ι, ∑ j : ι, linftyOpAlgebraNorm (R := ℂ) A * N (Matrix.single i j 1) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hlinf i j) (apply_nonneg N _)
    _ = (∑ i : ι, ∑ j : ι, N (Matrix.single i j 1)) * linftyOpAlgebraNorm (R := ℂ) A := by
        simp_rw [← Finset.mul_sum, mul_comm]
    _ ≤ (∑ i : ι, ∑ j : ι, N (Matrix.single i j 1) + 1) * linftyOpAlgebraNorm (R := ℂ) A := by
        gcongr
        linarith

/-- Every complex eigenvalue `z ∈ spectrum ℂ A` satisfies `‖z‖ ≤ N A` for every matrix algebra
norm `N : AlgebraNorm ℂ (Matrix ι ι ℂ)`. -/
theorem norm_le_algebraNorm_of_mem_spectrum (N : AlgebraNorm ℂ (Matrix ι ι ℂ))
    {A : Matrix ι ι ℂ} {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    ‖z‖ ≤ N A := by
  have hroot : A.charpoly.IsRoot z := (Matrix.mem_spectrum_iff_isRoot_charpoly).mp hz
  have hdet0 : (Matrix.scalar ι z - A).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hroot
  have hdet : (z • (1 : Matrix ι ι ℂ) - A).det = 0 := by
    simpa [Matrix.scalar_apply, smul_one_eq_diagonal] using hdet0
  obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAv' : A *ᵥ v = z • v := by
    have hsub : (z • (1 : Matrix ι ι ℂ)) *ᵥ v - A *ᵥ v = 0 := by
      simpa [sub_mulVec] using hAv
    rw [smul_mulVec, one_mulVec] at hsub
    exact (sub_eq_zero.mp hsub).symm
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
  let X : Matrix ι ι ℂ := Matrix.of fun i j ↦ if j = i₀ then v i else 0
  have hX0 : X ≠ 0 := by
    intro hX
    apply hi₀
    have := congrFun (congrFun hX i₀) i₀
    simpa [X] using this
  have hNX : 0 < N X := by
    have hne : N X ≠ 0 := fun h ↦ hX0 (eq_zero_of_map_eq_zero N h)
    exact lt_of_le_of_ne (apply_nonneg N X) hne.symm
  have hAX : A * X = z • X := by
    ext i j
    by_cases hj : j = i₀
    · subst hj
      have hlhs : (A * X) i j = (A *ᵥ v) i := by
        simp [Matrix.mul_apply, Matrix.of_apply, mulVec, dotProduct, X]
      have hrhs : (z • X) i j = (z • v) i := by
        simp [Matrix.smul_apply, Matrix.of_apply, X]
      rw [hlhs, hrhs, hAv']
    · have hlhs : (A * X) i j = 0 := by
        simp [Matrix.mul_apply, Matrix.of_apply, X, hj]
      have hrhs : (z • X) i j = 0 := by
        simp [Matrix.smul_apply, Matrix.of_apply, X, hj]
      rw [hlhs, hrhs]
  have hmul : ‖z‖ * N X ≤ N A * N X := by
    calc ‖z‖ * N X = N (z • X) := (map_smul_eq_mul N z X).symm
      _ = N (A * X) := by rw [hAX]
      _ ≤ N A * N X := map_mul_le_mul N A X
  exact le_of_mul_le_mul_right hmul hNX

/-- For every `z ∈ spectrum ℂ A`, matrix algebra norm `N`, and positive exponent `k ≥ 1`,
`‖z‖ ≤ (N (A ^ k)) ^ (k : ℝ)⁻¹`. -/
theorem norm_le_algebraNorm_pow_rpow_inv (N : AlgebraNorm ℂ (Matrix ι ι ℂ))
    {A : Matrix ι ι ℂ} {z : ℂ} (hz : z ∈ spectrum ℂ A) {k : ℕ} (hk : 0 < k) :
    ‖z‖ ≤ (N (A ^ k)) ^ (k : ℝ)⁻¹ := by
  have hzk : z ^ k ∈ spectrum ℂ (A ^ k) := by
    let : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
    let : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
    have : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ (Matrix ι ι ℂ)
    have : Nontrivial (Matrix ι ι ℂ) := by
      have : Nonempty ι := by
        by_contra hempty
        have : IsEmpty ι := not_nonempty_iff.mp hempty
        simp [spectrum.of_subsingleton] at hz
      infer_instance
    rw [spectrum.map_pow]
    exact ⟨z, hz, rfl⟩
  have hpow : ‖z‖ ^ k ≤ N (A ^ k) := by
    rw [← norm_pow]
    exact norm_le_algebraNorm_of_mem_spectrum N hzk
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  calc ‖z‖ = (‖z‖ ^ k) ^ (k : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z),
          mul_inv_cancel₀ hkpos.ne', Real.rpow_one]
    _ ≤ (N (A ^ k)) ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg (norm_nonneg z) k) hpow (inv_nonneg.mpr hkpos.le)

/-- **Gelfand's spectral radius formula** for an arbitrary matrix algebra norm
`N : AlgebraNorm ℂ (Matrix ι ι ℂ)`: `(N (A ^ k)) ^ (k : ℝ)⁻¹ → ENNReal.toReal (spectralRadius ℂ A)`
as `k → ∞`. -/
theorem tendsto_algebraNorm_pow_rpow_inv [Nonempty ι] (N : AlgebraNorm ℂ (Matrix ι ι ℂ))
    (A : Matrix ι ι ℂ) :
    Tendsto (fun k : ℕ ↦ (N (A ^ k)) ^ (k : ℝ)⁻¹) atTop
      (𝓝 (ENNReal.toReal (spectralRadius ℂ A))) := by
  let : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ (Matrix ι ι ℂ)
  have : Nontrivial (Matrix ι ι ℂ) := inferInstance
  have hspec : spectralRadius ℂ A = ENNReal.ofReal (gelfandRadius A) :=
    spectrum.spectralRadius_eq_gelfandRadius A
  have hreal : ENNReal.toReal (spectralRadius ℂ A) = gelfandRadius A := by
    rw [hspec, ENNReal.toReal_ofReal (gelfandRadius_nonneg A)]
  rw [hreal]
  obtain ⟨z₀, hz₀, hz₀_max⟩ := spectrum.exists_nnNorm_eq_spectralRadius A
  have hconst_eq : gelfandRadius A = ‖z₀‖ := by
    rw [← hreal, ← hz₀_max]
    simp
  let C₁ : ℝ := ∑ i : ι, ∑ j : ι, N (Matrix.single i j 1) + 1
  have hC₁ : 0 < C₁ := by
    have hsum_nonneg : 0 ≤ ∑ i : ι, ∑ j : ι, N (Matrix.single i j 1) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ apply_nonneg N _
    linarith
  have hlim_linf : Tendsto (fun k : ℕ ↦ ‖A ^ k‖ ^ (k : ℝ)⁻¹) atTop (𝓝 (gelfandRadius A)) :=
    tendsto_gelfandRadius A
  have hconst₁ : Tendsto (fun k : ℕ ↦ C₁ ^ (k : ℝ)⁻¹) atTop (𝓝 1) :=
    ((Real.continuous_const_rpow hC₁.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    (by simpa using hconst₁.mul hlim_linf) ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with k hk
    rw [hconst_eq]
    exact norm_le_algebraNorm_pow_rpow_inv N hz₀ (Nat.pos_of_ne_zero hk)
  · filter_upwards [eventually_ne_atTop 0] with k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    calc (N (A ^ k)) ^ (k : ℝ)⁻¹
        ≤ (C₁ * ‖A ^ k‖) ^ (k : ℝ)⁻¹ :=
          Real.rpow_le_rpow (apply_nonneg N _) (algebraNorm_le_const_mul_linfty N (A ^ k))
            (inv_nonneg.mpr hkpos.le)
      _ = C₁ ^ (k : ℝ)⁻¹ * ‖A ^ k‖ ^ (k : ℝ)⁻¹ :=
          Real.mul_rpow hC₁.le (norm_nonneg _)

/-- For an invertible complex matrix `A`, the spectral radius of `A⁻¹` equals the reciprocal of
the minimum modulus among eigenvalues of `A`. -/
theorem spectralRadius_inv_eq_sInf_inv [Nonempty ι] {A : Matrix ι ι ℂ} (hA : IsUnit A) :
    ENNReal.toReal (spectralRadius ℂ (A⁻¹)) =
      (sInf ((fun z : ℂ ↦ ‖z‖) '' spectrum ℂ A))⁻¹ := by
  let : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ (Matrix ι ι ℂ)
  have : Nontrivial (Matrix ι ι ℂ) := inferInstance
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hinvA : IsUnit A⁻¹ := (Matrix.isUnit_iff_isUnit_det A⁻¹).mpr (by
    rw [Matrix.det_nonsing_inv]
    exact hdetA.ringInverse)
  have hspecInv : ∀ w : ℂ, w ∈ spectrum ℂ (A⁻¹) ↔ w ≠ 0 ∧ w⁻¹ ∈ spectrum ℂ A := by
    intro w
    rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    by_cases hw : w = 0
    · subst hw
      simp [hinvA]
    · simp only [hw, ne_eq, not_false_eq_true, true_and]
      have h1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdetA
      have hfac : w • (1 : Matrix ι ι ℂ) - A⁻¹ =
          -(w • A⁻¹) * (w⁻¹ • (1 : Matrix ι ι ℂ) - A) := by
        calc w • (1 : Matrix ι ι ℂ) - A⁻¹
            = -(A⁻¹ - w • (1 : Matrix ι ι ℂ)) := (neg_sub _ _).symm
          _ = -((w * w⁻¹) • (A⁻¹ * 1) - w • (A⁻¹ * A)) := by
                rw [mul_inv_cancel₀ hw, one_smul, mul_one, h1]
          _ = -(w • A⁻¹) * (w⁻¹ • (1 : Matrix ι ι ℂ) - A) := by
                rw [neg_mul, mul_sub, smul_mul_smul_comm, smul_mul_assoc]
      have huw : IsUnit (-(w • A⁻¹)) := by
        rw [IsUnit.neg_iff, Algebra.smul_def]
        exact (RingHom.isUnit_map (algebraMap ℂ (Matrix ι ι ℂ)) (Ne.isUnit hw)).mul hinvA
      rw [hfac, huw.mul_left_iff]
  have hneA : (spectrum ℂ A).Nonempty := spectrum.nonempty A
  have hcompA : IsCompact (spectrum ℂ A) := spectrum.isCompact A
  have hzero_not_mem : (0 : ℂ) ∉ spectrum ℂ A := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, IsUnit.neg_iff,
      Classical.not_not]
    exact hA
  have hbddBelow : BddBelow ((fun z : ℂ ↦ ‖z‖) '' spectrum ℂ A) :=
    ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z⟩
  have hpos_sInf : 0 < sInf ((fun z : ℂ ↦ ‖z‖) '' spectrum ℂ A) := by
    obtain ⟨z₀, hz₀, hz₀_min⟩ := (hcompA.image continuous_norm).sInf_mem (hneA.image _)
    rw [← hz₀_min]
    have hz₀_ne : z₀ ≠ 0 := fun h ↦ hzero_not_mem (h ▸ hz₀)
    exact norm_pos_iff.mpr hz₀_ne
  obtain ⟨w₁, hw₁, hw₁_max⟩ := spectrum.exists_nnNorm_eq_spectralRadius (A⁻¹)
  have hw₁_ne : w₁ ≠ 0 := ((hspecInv w₁).mp hw₁).1
  have hw₁_inv : w₁⁻¹ ∈ spectrum ℂ A := ((hspecInv w₁).mp hw₁).2
  have hle₁ : sInf ((fun z : ℂ ↦ ‖z‖) '' spectrum ℂ A) ≤ ‖w₁⁻¹‖ :=
    csInf_le hbddBelow ⟨w₁⁻¹, hw₁_inv, rfl⟩
  have hge₁ : ENNReal.toReal (spectralRadius ℂ (A⁻¹)) ≤
      (sInf ((fun z : ℂ ↦ ‖z‖) '' spectrum ℂ A))⁻¹ := by
    rw [← hw₁_max]
    have hcoe : ((‖w₁‖₊ : ℝ≥0∞)).toReal = ‖w₁‖ := rfl
    rw [hcoe, ← inv_inv ‖w₁‖, ← norm_inv]
    exact inv_anti₀ hpos_sInf hle₁
  obtain ⟨z₁, hz₁, hz₁_min⟩ := (hcompA.image continuous_norm).sInf_mem (hneA.image _)
  have hz₁_ne : z₁ ≠ 0 := fun h ↦ hzero_not_mem (h ▸ hz₁)
  have hz₁_inv : z₁⁻¹ ∈ spectrum ℂ (A⁻¹) :=
    (hspecInv z₁⁻¹).mpr ⟨inv_ne_zero hz₁_ne, by simpa using hz₁⟩
  have hle₂ : (‖z₁⁻¹‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A⁻¹) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (A⁻¹)) ↦ (‖k‖₊ : ℝ≥0∞)) z₁⁻¹ hz₁_inv
  have hfin : spectralRadius ℂ (A⁻¹) ≠ ⊤ := by
    rw [← hw₁_max]
    exact ENNReal.coe_ne_top
  have hge₂ : (sInf ((fun z : ℂ ↦ ‖z‖) '' spectrum ℂ A))⁻¹ ≤
      ENNReal.toReal (spectralRadius ℂ (A⁻¹)) := by
    rw [← hz₁_min, ← norm_inv]
    have := (ENNReal.toReal_le_toReal ENNReal.coe_ne_top hfin).mpr hle₂
    simpa using this
  exact le_antisymm hge₁ hge₂

end ComplexSpectralBounds

end Matrix

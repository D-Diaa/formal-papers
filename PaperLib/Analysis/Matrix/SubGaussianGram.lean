module

public import PaperLib.Analysis.Matrix.CaiZhangPerturbation
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.Concentration.HansonWright.Decoupling
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Spectral $\sin \Theta$ Distance and Sub-Gaussian Sample-Gram Concentration

Foundational subspace-distance and random-matrix concentration machinery supporting the Cai–Zhang
expectation singular-subspace perturbation theorems in
`PaperLib.Analysis.Matrix.CaiZhangExpectation`:

1. **Principal-angle $\sin \Theta$ API**: `Matrix.sinThetaSpectralNorm`, nonnegativity, symmetry,
   universal `≤ 1` bound for orthonormal-column matrices, and the exact trigonometric identity
   `sinThetaSpectralNorm U Uhat = sin (arccos (σ_{r-1}(Uᵀ Uhat)))`.
2. **Sub-Gaussian projection and centered Wishart concentration**: spectral-norm tail bounds for
   `E * V` (fixed orthonormal-column `V`) via two sphere quarter-nets, and for the centered sample
   Gram matrix `E * Eᵀ - (∑ j, v j) • 1` via a single symmetric sphere quarter-net combined with
   Hanson–Wright concentration (`HansonWright/Decoupling`).

## Main declarations

* `Matrix.sinThetaSpectralNorm`, `Matrix.sinThetaSpectralNorm_def`,
  `Matrix.sinThetaSpectralNorm_nonneg`, `Matrix.sinThetaSpectralNorm_comm`,
  `Matrix.sinThetaSpectralNorm_self`, `Matrix.sinThetaSpectralNorm_eq_zero_iff`,
  `Matrix.sinThetaSpectralNorm_le_one`,
  `Matrix.sinThetaSpectralNorm_sq_add_singularValue_sq_eq_one`,
  `Matrix.sinThetaSpectralNorm_eq_sin_arccos_singularValue`.
* `Matrix.iIndepFun.measureReal_spectralNorm_mul_isOrthonormalCols_gt_le`,
  `Matrix.iIndepFun.measureReal_spectralNorm_mul_transpose_sub_diag_gt_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace Matrix NNReal

namespace Matrix

/-! ### Private Euclidean and Covering-Net Helpers -/

section PrivateHelpers

private theorem toEuclideanLin_coord' {a b : Type*} [Fintype b] [DecidableEq b]
    (A : Matrix a b ℝ) (x : EuclideanSpace ℝ b) (i : a) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private theorem mul_toEuclideanLin_eq' {a b c : Type*} [Fintype b] [DecidableEq b] [Fintype c]
    [DecidableEq c] (A : Matrix a b ℝ) (B : Matrix b c ℝ) (x : EuclideanSpace ℝ c) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem one_toEuclideanLin_apply' {a : Type*} [Fintype a] [DecidableEq a]
    (x : EuclideanSpace ℝ a) : (1 : Matrix a a ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private theorem inner_toEuclideanLin_transpose' {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : Matrix a b ℝ)
    (x : EuclideanSpace ℝ b) (y : EuclideanSpace ℝ a) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private theorem exists_unit_norm_apply_eq_singularValue_zero {a b : Type*} [Fintype a]
    [Fintype b] [DecidableEq b] [Nonempty b] (B : Matrix a b ℝ) :
    ∃ x : EuclideanSpace ℝ b, ‖x‖ = 1 ∧ ‖B.toEuclideanLin x‖ = B.singularValue 0 := by
  classical
  let e := B.toEuclideanLin.rightSingularBasis
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ b) := by
    rw [finrank_euclideanSpace]; exact Fintype.card_pos
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ b)) := ⟨0, hdim⟩
  refine ⟨e idx, e.orthonormal.1 idx, ?_⟩
  simpa only [idx, singularValue_def] using B.toEuclideanLin.norm_apply_rightSingularBasis idx

private theorem exists_unit_norm_apply_eq_singularValue_min {a b : Type*} [Fintype a]
    [Fintype b] [DecidableEq b] {r : ℕ} (hr : 1 ≤ r) (hrb : Fintype.card b = r)
    (B : Matrix a b ℝ) :
    ∃ x : EuclideanSpace ℝ b, ‖x‖ = 1 ∧ ‖B.toEuclideanLin x‖ = B.singularValue (r - 1) := by
  classical
  let e := B.toEuclideanLin.rightSingularBasis
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ b) = r := by rw [finrank_euclideanSpace, hrb]
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ b)) := ⟨r - 1, by rw [hdim]; omega⟩
  refine ⟨e idx, e.orthonormal.1 idx, ?_⟩
  simpa only [idx, singularValue_def] using B.toEuclideanLin.norm_apply_rightSingularBasis idx

private lemma net_card_mul_exp_sq_le (m r : ℕ) {t a b : ℝ}
    (ha : a ≤ 9 ^ r) (hb : b ≤ 9 ^ m) (hb0 : 0 ≤ b) (ht : 0 ≤ t) :
    a * b * exp (-(4 * (√m + √r + t) ^ 2)) ≤ exp (-(t ^ 2)) := by
  have h9 : (9 : ℝ) ≤ exp 3 := by
    have he : (2.7 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : exp 3 = exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]; exact (by norm_num : (9 : ℝ) ≤ 2.7 ^ 3).trans (pow_le_pow_left₀ (by norm_num) he 3)
  have hpow (k : ℕ) : (9 : ℝ) ^ k ≤ exp (3 * k) := by
    calc (9 : ℝ) ^ k ≤ exp 3 ^ k := pow_le_pow_left₀ (by norm_num) h9 k
      _ = exp (3 * k) := by rw [← Real.exp_nat_mul]; ring_nf
  have hsq : (m : ℝ) + r + t ^ 2 ≤ (√m + √r + t) ^ 2 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
      Real.sq_sqrt (Nat.cast_nonneg r : (0 : ℝ) ≤ r),
      mul_nonneg (Real.sqrt_nonneg (m : ℝ)) (Real.sqrt_nonneg (r : ℝ)),
      mul_nonneg (Real.sqrt_nonneg (m : ℝ)) ht,
      mul_nonneg (Real.sqrt_nonneg (r : ℝ)) ht]
  calc a * b * exp (-(4 * (√m + √r + t) ^ 2))
      ≤ exp (3 * r) * exp (3 * m) * exp (-(4 * (√m + √r + t) ^ 2)) := by
        gcongr
        · exact ha.trans (hpow r)
        · exact hb.trans (hpow m)
    _ = exp (3 * r + 3 * m - 4 * (√m + √r + t) ^ 2) := by
        rw [← exp_add, ← exp_add]; ring_nf
    _ ≤ exp (-(t ^ 2)) := exp_le_exp.2 (by
        nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)])

private lemma nine_pow_le_exp_three_mul (m : ℕ) : (9 : ℝ) ^ m ≤ exp (3 * m) := by
  have h9 : (9 : ℝ) ≤ exp 3 := by
    have he : (2.7 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : exp 3 = exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]; exact (by norm_num : (9 : ℝ) ≤ 2.7 ^ 3).trans (pow_le_pow_left₀ (by norm_num) he 3)
  calc (9 : ℝ) ^ m ≤ exp 3 ^ m := pow_le_pow_left₀ (by norm_num) h9 m
    _ = exp (3 * m) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma euclideanSpace_sum_sq_of_norm_eq_one {ι : Type*} [Fintype ι]
    {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) : ∑ i : ι, u.ofLp i ^ 2 = 1 := by
  have h := (EuclideanSpace.norm_sq_eq u).symm.trans (by rw [hu, one_pow])
  simpa [Real.norm_eq_abs, sq_abs] using h

end PrivateHelpers

/-! ### 1. Principal-Angle Spectral `sin Θ` Distance -/

section SinTheta

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Spectral `sin Θ` distance `spectralNorm (U * Uᵀ - Uhat * Uhatᵀ)` between the column subspaces
spanned by `U, Uhat : Matrix m (Fin r) ℝ`. -/
@[expose] noncomputable def sinThetaSpectralNorm {r : ℕ} (U Uhat : Matrix m (Fin r) ℝ) : ℝ :=
  spectralNorm (U * Uᵀ - Uhat * Uhatᵀ)

/-- Definitional unfolding of `Matrix.sinThetaSpectralNorm`. -/
theorem sinThetaSpectralNorm_def {r : ℕ} (U Uhat : Matrix m (Fin r) ℝ) :
    sinThetaSpectralNorm U Uhat = spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) := rfl

/-- `Matrix.sinThetaSpectralNorm` is nonnegative. -/
theorem sinThetaSpectralNorm_nonneg {r : ℕ} (U Uhat : Matrix m (Fin r) ℝ) :
    0 ≤ sinThetaSpectralNorm U Uhat :=
  spectralNorm_nonneg _

/-- `Matrix.sinThetaSpectralNorm` is symmetric in `U` and `Uhat`. -/
theorem sinThetaSpectralNorm_comm {r : ℕ} (U Uhat : Matrix m (Fin r) ℝ) :
    sinThetaSpectralNorm U Uhat = sinThetaSpectralNorm Uhat U := by
  simpa only [sinThetaSpectralNorm_def] using spectralNorm_sub_rev (U * Uᵀ) (Uhat * Uhatᵀ)

/-- Self-distance vanishes: `sinThetaSpectralNorm U U = 0`. -/
@[simp] theorem sinThetaSpectralNorm_self {r : ℕ} (U : Matrix m (Fin r) ℝ) :
    sinThetaSpectralNorm U U = 0 := by
  simp [sinThetaSpectralNorm_def]

/-- `Matrix.sinThetaSpectralNorm` vanishes if and only if the orthogonal projectors `U * Uᵀ` and
`Uhat * Uhatᵀ` coincide. -/
theorem sinThetaSpectralNorm_eq_zero_iff {r : ℕ} (U Uhat : Matrix m (Fin r) ℝ) :
    sinThetaSpectralNorm U Uhat = 0 ↔ U * Uᵀ = Uhat * Uhatᵀ := by
  rw [sinThetaSpectralNorm_def, spectralNorm_eq_zero_iff, sub_eq_zero]

/-- For orthonormal-column bases `U, Uhat : Matrix m (Fin r) ℝ`,
`sinThetaSpectralNorm U Uhat ≤ 1`. -/
theorem sinThetaSpectralNorm_le_one {r : ℕ} {U Uhat : Matrix m (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUhat : Uhat.IsOrthonormalCols) :
    sinThetaSpectralNorm U Uhat ≤ 1 := by
  obtain ⟨Uhat_perp, hUhp, _, hUhsum⟩ := exists_isOrthonormalCols_compl_of_fintype hUhat
  rw [sinThetaSpectralNorm_def,
    spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul hU hUhat hUhp hUhsum]
  refine (spectralNorm_mul_le _ _).trans ?_
  rw [spectralNorm_transpose]
  exact (mul_le_mul hUhp.spectralNorm_le_one hU.spectralNorm_le_one
    (spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Pythagorean principal-angle identity for `r ≥ 1` orthonormal-column matrices `U, Uhat`:
`sinThetaSpectralNorm U Uhat ^ 2 + (Uᵀ * Uhat).singularValue (r - 1) ^ 2 = 1`. -/
theorem sinThetaSpectralNorm_sq_add_singularValue_sq_eq_one {r : ℕ} (hr : 1 ≤ r)
    {U Uhat : Matrix m (Fin r) ℝ} (hU : U.IsOrthonormalCols) (hUhat : Uhat.IsOrthonormalCols) :
    sinThetaSpectralNorm U Uhat ^ 2 + (Uᵀ * Uhat).singularValue (r - 1) ^ 2 = 1 := by
  obtain ⟨U_perp, hUp, horth, hsum⟩ := exists_isOrthonormalCols_compl_of_fintype hU
  rw [sinThetaSpectralNorm_comm, sinThetaSpectralNorm_def,
    spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul hUhat hU hUp hsum]
  have hpyth : ∀ x : EuclideanSpace ℝ (Fin r),
      ‖(Uᵀ * Uhat).toEuclideanLin x‖ ^ 2 + ‖(U_perpᵀ * Uhat).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    have hx_norm : ‖Uhat.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by rw [hUhat.norm_toEuclideanLin]
    have hsplit : Uhat.toEuclideanLin x =
        U.toEuclideanLin ((Uᵀ * Uhat).toEuclideanLin x) +
          U_perp.toEuclideanLin ((U_perpᵀ * Uhat).toEuclideanLin x) := by
      rw [← mul_toEuclideanLin_eq', ← mul_toEuclideanLin_eq', ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← LinearMap.add_apply, ← map_add, ← Matrix.add_mul, hsum,
        Matrix.one_mul]
    have h0 : ⟪U.toEuclideanLin ((Uᵀ * Uhat).toEuclideanLin x),
        U_perp.toEuclideanLin ((U_perpᵀ * Uhat).toEuclideanLin x)⟫_ℝ = 0 := by
      rw [inner_toEuclideanLin_transpose', ← mul_toEuclideanLin_eq', horth, map_zero,
        LinearMap.zero_apply, inner_zero_right]
    rw [← hx_norm, hsplit, norm_add_sq_real, h0, mul_zero, add_zero, hU.norm_toEuclideanLin,
      hUp.norm_toEuclideanLin]
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  have hle : spectralNorm (U_perpᵀ * Uhat) ^ 2 + (Uᵀ * Uhat).singularValue (r - 1) ^ 2 ≤ 1 := by
    obtain ⟨x₀, hx₀_norm, hx₀_eq⟩ :=
      exists_unit_norm_apply_eq_singularValue_zero (U_perpᵀ * Uhat)
    have hlow : (Uᵀ * Uhat).singularValue (r - 1) ≤ ‖(Uᵀ * Uhat).toEuclideanLin x₀‖ := by
      simpa only [hx₀_norm, mul_one] using
        singularValue_min_mul_norm_le_norm_apply hr (Uᵀ * Uhat) x₀
    have h0' : ‖(U_perpᵀ * Uhat).toEuclideanLin x₀‖ = spectralNorm (U_perpᵀ * Uhat) := by
      rw [hx₀_eq, singularValue_zero_eq_spectralNorm]
    have hp := hpyth x₀
    rw [hx₀_norm, one_pow, h0'] at hp
    nlinarith [pow_le_pow_left₀ (singularValue_nonneg _ _) hlow 2]
  have hge : 1 ≤ spectralNorm (U_perpᵀ * Uhat) ^ 2 + (Uᵀ * Uhat).singularValue (r - 1) ^ 2 := by
    obtain ⟨x₁, hx₁_norm, hx₁_eq⟩ := exists_unit_norm_apply_eq_singularValue_min hr
      (Fintype.card_fin r) (Uᵀ * Uhat)
    have hup : ‖(U_perpᵀ * Uhat).toEuclideanLin x₁‖ ≤ spectralNorm (U_perpᵀ * Uhat) := by
      simpa only [hx₁_norm, mul_one] using norm_toEuclideanLin_le_spectralNorm (U_perpᵀ * Uhat) x₁
    have hp := hpyth x₁
    rw [hx₁_norm, one_pow, hx₁_eq] at hp
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hup 2]
  exact le_antisymm hle hge

/-- Exact trigonometric bridge between `Matrix.sinThetaSpectralNorm U Uhat` and the largest
principal angle `arccos (σ_{r-1}(Uᵀ * Uhat))`. -/
theorem sinThetaSpectralNorm_eq_sin_arccos_singularValue {r : ℕ} (hr : 1 ≤ r)
    {U Uhat : Matrix m (Fin r) ℝ} (hU : U.IsOrthonormalCols) (hUhat : Uhat.IsOrthonormalCols) :
    sinThetaSpectralNorm U Uhat = Real.sin (Real.arccos ((Uᵀ * Uhat).singularValue (r - 1))) := by
  have hpyth := sinThetaSpectralNorm_sq_add_singularValue_sq_eq_one hr hU hUhat
  have hsv_nn : 0 ≤ (Uᵀ * Uhat).singularValue (r - 1) := singularValue_nonneg _ _
  have hsv_sq : (Uᵀ * Uhat).singularValue (r - 1) ^ 2 ≤ 1 := by
    linarith [sq_nonneg (sinThetaSpectralNorm U Uhat)]
  have hsv_le : (Uᵀ * Uhat).singularValue (r - 1) ≤ 1 := by nlinarith
  rw [Real.sin_arccos, show 1 - (Uᵀ * Uhat).singularValue (r - 1) ^ 2 =
      sinThetaSpectralNorm U Uhat ^ 2 by linarith, Real.sqrt_sq (sinThetaSpectralNorm_nonneg _ _)]

end SinTheta

/-! ### 2. Sub-Gaussian Projection and Centered Sample-Gram Concentration -/

section Concentration

private theorem spectralNorm_le_two_mul_sup_isCover_symm {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : Aᵀ = A) {N : Finset (EuclideanSpace ℝ m)}
    (hNs : (N : Set (EuclideanSpace ℝ m)) ⊆ Metric.sphere 0 1)
    (hNcover : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere (0 : EuclideanSpace ℝ m) 1) N)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u ∈ N, |⟪u, A.toEuclideanLin u⟫_ℝ| ≤ M) :
    spectralNorm A ≤ 2 * M := by
  by_cases hm : IsEmpty m
  · have hA0 : A = 0 := by ext i; exact isEmptyElim i
    rw [hA0, spectralNorm_zero]; linarith
  have : Nonempty m := not_isEmpty_iff.mp hm
  have hsymm : A.toEuclideanLin.IsSymmetric := fun x y ↦ by
    rw [inner_toEuclideanLin_transpose', hA, real_inner_comm]
  let b := hsymm.eigenvectorBasis rfl
  let lam := hsymm.eigenvalues rfl
  have hFin_ne : (Finset.univ : Finset (Fin (Module.finrank ℝ (EuclideanSpace ℝ m)))).Nonempty := by
    rw [Finset.univ_nonempty_iff, finrank_euclideanSpace]
    exact ⟨⟨0, Fintype.card_pos⟩⟩
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k ↦ |lam k|) hFin_ne
  have hspec_le : spectralNorm A ≤ |lam k₀| := by
    refine (spectralNorm_le_iff (abs_nonneg _)).mpr fun x ↦
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp ?_
    have hrepr : x = ∑ k, ⟪b k, x⟫_ℝ • b k := (b.sum_repr' x).symm
    have hAx : A.toEuclideanLin x = ∑ k, (lam k * ⟪b k, x⟫_ℝ) • b k := by
      conv_lhs => rw [hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, hsymm.apply_eigenvectorBasis rfl, smul_smul, mul_comm]; rfl
    have hnorm_b : ∀ v : EuclideanSpace ℝ m, ‖v‖ ^ 2 = ∑ k, ⟪b k, v⟫_ℝ ^ 2 := fun v ↦ by
      rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
      simp [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [hAx, hnorm_b _, mul_pow, hnorm_b x, Finset.mul_sum]
    have hinner_Ax : ∀ k, ⟪b k, ∑ j, (lam j * ⟪b j, x⟫_ℝ) • b j⟫_ℝ =
        lam k * ⟪b k, x⟫_ℝ := fun k ↦ by
      simp [inner_sum, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    simp_rw [hinner_Ax, mul_pow]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hlam_sq : lam k ^ 2 ≤ |lam k₀| ^ 2 := by
      rw [← sq_abs (lam k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hk₀ k (Finset.mem_univ k)) 2
    exact mul_le_mul_of_nonneg_right hlam_sq (sq_nonneg _)
  have hvk₀ : ‖b k₀‖ = 1 := b.orthonormal.1 k₀
  have hquad_k₀ : |⟪b k₀, A.toEuclideanLin (b k₀)⟫_ℝ| = |lam k₀| := by
    rw [hsymm.apply_eigenvectorBasis rfl, inner_smul_right, real_inner_self_eq_norm_sq, hvk₀,
      one_pow, mul_one]; rfl
  obtain ⟨u, huN, hdist⟩ := hNcover.exists_norm_sub_le (mem_sphere_zero_iff_norm.mpr hvk₀)
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hNs huN)
  have hpert : |⟪b k₀, A.toEuclideanLin (b k₀)⟫_ℝ - ⟪u, A.toEuclideanLin u⟫_ℝ| ≤
      2 * (1 / 4 : ℝ) * spectralNorm A := by
    have hdiff : ⟪b k₀, A.toEuclideanLin (b k₀)⟫_ℝ - ⟪u, A.toEuclideanLin u⟫_ℝ =
        ⟪b k₀ - u, A.toEuclideanLin (b k₀)⟫_ℝ + ⟪u, A.toEuclideanLin (b k₀ - u)⟫_ℝ := by
      simp only [inner_sub_left, inner_sub_right, map_sub]; ring
    rw [hdiff]
    refine (abs_add_le _ _).trans ?_
    have h1 := abs_real_inner_le_norm (b k₀ - u) (A.toEuclideanLin (b k₀))
    have h2 := abs_real_inner_le_norm u (A.toEuclideanLin (b k₀ - u))
    have h3 : ‖A.toEuclideanLin (b k₀)‖ ≤ spectralNorm A := by
      simpa only [hvk₀, mul_one] using norm_toEuclideanLin_le_spectralNorm A (b k₀)
    have h4 : ‖A.toEuclideanLin (b k₀ - u)‖ ≤ spectralNorm A * (1 / 4 : ℝ) :=
      (norm_toEuclideanLin_le_spectralNorm A _).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hdist) (spectralNorm_nonneg A))
    have h5 : ‖b k₀ - u‖ ≤ (1 / 4 : ℝ) := by exact_mod_cast hdist
    nlinarith [norm_nonneg (b k₀ - u), spectralNorm_nonneg A]
  have htri := abs_sub_abs_le_abs_sub ⟪b k₀, A.toEuclideanLin (b k₀)⟫_ℝ ⟪u, A.toEuclideanLin u⟫_ℝ
  have hMu := hM u huN
  rw [hquad_k₀] at htri
  linarith

private noncomputable def bilinearProj {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq r] (E : Matrix m n ℝ) (V : Matrix n r ℝ)
    (x : EuclideanSpace ℝ r) (y : EuclideanSpace ℝ m) : ℝ :=
  ∑ p : m × n, (y.ofLp p.1 * (V.toEuclideanLin x).ofLp p.2) * E p.1 p.2

private lemma inner_toEuclideanLin_mul_eq_bilinearProj {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq r] (E : Matrix m n ℝ) (V : Matrix n r ℝ)
    (x : EuclideanSpace ℝ r) (y : EuclideanSpace ℝ m) :
    ⟪y, (LinearMap.toContinuousLinearMap (E * V).toEuclideanLin) x⟫_ℝ =
      bilinearProj E V x y := by
  classical
  rw [LinearMap.coe_toContinuousLinearMap', mul_toEuclideanLin_eq', real_inner_comm]
  simp only [bilinearProj, Fintype.sum_prod_type, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, toEuclideanLin_coord', Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hasSubgaussianMGF_bilinearProj {Ω m n r : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    {E : Ω → Matrix m n ℝ} (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ E ω p.1 p.2) P)
    {τ : ℝ≥0} (hE : ∀ i j, HasSubgaussianMGF (fun ω ↦ E ω i j) (τ ^ 2) P)
    {V : Matrix n r ℝ} (hV : V.IsOrthonormalCols)
    {x : EuclideanSpace ℝ r} {y : EuclideanSpace ℝ m} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    HasSubgaussianMGF (fun ω ↦ bilinearProj (E ω) V x y) (τ ^ 2) P := by
  classical
  let vx : EuclideanSpace ℝ n := V.toEuclideanLin x
  have hvx_norm : ‖vx‖ = 1 := by rw [hV.norm_toEuclideanLin, hx]
  have hvx_sq : ∑ j, vx.ofLp j ^ 2 = 1 := euclideanSpace_sum_sq_of_norm_eq_one hvx_norm
  have hy_sq : ∑ i, y.ofLp i ^ 2 = 1 := euclideanSpace_sum_sq_of_norm_eq_one hy
  let c : m × n → ℝ≥0 := fun p ↦ NNReal.mk ((y.ofLp p.1 * vx.ofLp p.2) ^ 2) (sq_nonneg _) * τ ^ 2
  have hind : iIndepFun (fun (p : m × n) ω ↦ (y.ofLp p.1 * vx.ofLp p.2) * E ω p.1 p.2) P :=
    hindep.comp (fun p a ↦ (y.ofLp p.1 * vx.ofLp p.2) * a)
      (fun _ ↦ measurable_const.mul measurable_id)
  have hsub : ∀ p ∈ (Finset.univ : Finset (m × n)),
      HasSubgaussianMGF (fun ω ↦ (y.ofLp p.1 * vx.ofLp p.2) * E ω p.1 p.2) (c p) P := by
    intro p _
    convert (hE p.1 p.2).const_mul (y.ofLp p.1 * vx.ofLp p.2) using 2
    dsimp [c]; ext; rfl
  have hc : ∑ p, c p = τ ^ 2 := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, c, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_pow]
    rw [← Finset.sum_mul]
    simp_rw [mul_pow, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
    rw [hy_sq, hvx_sq, one_mul, one_mul]
  simpa only [hc, bilinearProj, vx] using HasSubgaussianMGF.sum_of_iIndepFun hind hsub

/-- **Sub-Gaussian projection operator-norm tail**: for a random matrix `E : Ω → Matrix m n ℝ`
with independent `τ^2`-sub-Gaussian entries and a deterministic matrix `V : Matrix n r ℝ` with
orthonormal columns, `spectralNorm (E ω * V)` concentrates at the reduced scale
`8 * τ * (√|m| + √|r| + t)`. -/
theorem iIndepFun.measureReal_spectralNorm_mul_isOrthonormalCols_gt_le {Ω m n r : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
    {E : Ω → Matrix m n ℝ} (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ E ω p.1 p.2) P)
    {τ : ℝ≥0} (hE : ∀ i j, HasSubgaussianMGF (fun ω ↦ E ω i j) (τ ^ 2) P)
    {V : Matrix n r ℝ} (hV : V.IsOrthonormalCols) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 8 * τ * (√(Fintype.card m) + √(Fintype.card r) + t) < spectralNorm (E ω * V)} ≤
      2 * exp (-(t ^ 2)) := by
  classical
  by_cases hτ : τ = 0
  · subst hτ
    have hzero : ∀ᵐ ω ∂P, E ω = 0 := by
      have hentries : ∀ᵐ ω ∂P, ∀ i j, E ω i j = 0 :=
        ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
          (by simpa using hE i j : HasSubgaussianMGF _ 0 P).ae_eq_zero_of_hasSubgaussianMGF_zero
      filter_upwards [hentries] with ω hω; ext i j; exact hω i j
    have hnull : P {ω | 0 < spectralNorm (E ω * V)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hzero] with ω hω; simp [hω]
    simp only [NNReal.coe_zero, mul_zero, zero_mul, Measure.real, hnull, ENNReal.toReal_zero]
    positivity
  have hτ_pos : (0 : ℝ) < τ := by exact_mod_cast pos_iff_ne_zero.mpr hτ
  let s := √(Fintype.card m) + √(Fintype.card r) + t
  have hs : 0 ≤ s := by dsimp [s]; positivity
  obtain ⟨N, hNs, hNcover, hNc⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ r)
      (η := (1 / 4 : ℝ≥0)) (by norm_num)
  obtain ⟨M, hMs, hMcover, hMc⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ m)
      (η := (1 / 4 : ℝ≥0)) (by norm_num)
  have hNc' : (N.card : ℝ) ≤ 9 ^ Fintype.card r := by norm_num at hNc; exact hNc
  have hMc' : (M.card : ℝ) ≤ 9 ^ Fintype.card m := by norm_num at hMc; exact hMc
  have htail : ∀ x ∈ N, ∀ y ∈ M,
      P.real {ω | 4 * τ * s ≤ |bilinearProj (E ω) V x y|} ≤ 2 * exp (-(4 * s ^ 2)) := by
    intro x hx y hy
    have hsum := hasSubgaussianMGF_bilinearProj hindep hE hV
      (mem_sphere_zero_iff_norm.mp (hNs hx)) (mem_sphere_zero_iff_norm.mp (hMs hy))
    have hu : 0 ≤ 4 * (τ : ℝ) * s := by positivity
    have hright := hsum.measure_ge_le hu
    have hleft := hsum.neg.measure_ge_le hu
    have hexp : exp (-(4 * (τ : ℝ) * s) ^ 2 / (2 * (τ ^ 2 : ℝ≥0))) = exp (-(8 * s ^ 2)) := by
      congr 1; rw [NNReal.coe_pow]; field_simp [hτ_pos.ne']; ring
    rw [hexp] at hright hleft
    have hsplit : {ω | 4 * (τ : ℝ) * s ≤ |bilinearProj (E ω) V x y|} =
        {ω | 4 * (τ : ℝ) * s ≤ bilinearProj (E ω) V x y} ∪
          {ω | 4 * (τ : ℝ) * s ≤ -bilinearProj (E ω) V x y} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
    rw [hsplit]
    refine (measureReal_union_le _ _).trans ((add_le_add hright hleft).trans ?_)
    have he : exp (-(8 * s ^ 2)) ≤ exp (-(4 * s ^ 2)) := exp_le_exp.2 (by nlinarith [sq_nonneg s])
    linarith
  have hbad : {ω | 8 * (τ : ℝ) * s < spectralNorm (E ω * V)} ⊆
      ⋃ x ∈ N, ⋃ y ∈ M, {ω | 4 * τ * s ≤ |bilinearProj (E ω) V x y|} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    have hbound :=
      (LinearMap.toContinuousLinearMap (E ω * V).toEuclideanLin).opNorm_le_of_isCover_sphere
        (η := (1 / 4 : ℝ≥0)) (M := 4 * (τ : ℝ) * s) (by norm_num) (by positivity)
        (hMs.trans Metric.sphere_subset_closedBall)
        (fun x hx y hy ↦ by
          rw [inner_toEuclideanLin_mul_eq_bilinearProj]; exact (hcon x hx y hy).le)
        hNcover hMcover
    have hfactor : (1 - 2 * ((1 / 4 : ℝ≥0) : ℝ))⁻¹ = 2 := by norm_num
    rw [hfactor, ← spectralNorm_def] at hbound
    linarith [Set.mem_ofPred_eq.mp hω]
  calc P.real {ω | 8 * (τ : ℝ) * s < spectralNorm (E ω * V)}
      ≤ P.real (⋃ x ∈ N, ⋃ y ∈ M, {ω | 4 * τ * s ≤ |bilinearProj (E ω) V x y|}) :=
        measureReal_mono hbad (measure_ne_top _ _)
    _ ≤ ∑ x ∈ N, P.real (⋃ y ∈ M, {ω | 4 * τ * s ≤ |bilinearProj (E ω) V x y|}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ N, ∑ y ∈ M, P.real {ω | 4 * τ * s ≤ |bilinearProj (E ω) V x y|} :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ N, ∑ _ ∈ M, (2 * exp (-(4 * s ^ 2))) :=
        Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ htail x hx y hy
    _ = 2 * ((N.card : ℝ) * (M.card : ℝ) * exp (-(4 * s ^ 2))) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * exp (-(t ^ 2)) := mul_le_mul_of_nonneg_left
        (net_card_mul_exp_sq_le (Fintype.card m) (Fintype.card r) hNc' hMc' (by positivity) ht)
        zero_le_two

private noncomputable def wishartTestMatrix {m n : Type*}
    (u : EuclideanSpace ℝ m) : Matrix (m × n) (m × n) ℝ := by
  classical
  exact Matrix.of fun p q ↦ if p.2 = q.2 then u.ofLp p.1 * u.ofLp q.1 else 0

private lemma wishartTestMatrix_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    {u : EuclideanSpace ℝ m} (hu : ‖u‖ = 1) :
    ∑ p : m × n, ∑ q : m × n, wishartTestMatrix (n := n) u p q ^ 2 = (Fintype.card n : ℝ) := by
  classical
  have husq : ∑ i : m, u.ofLp i ^ 2 = 1 := euclideanSpace_sum_sq_of_norm_eq_one hu
  simp only [wishartTestMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := (Finset.univ : Finset m)) (t := (Finset.univ : Finset n))]
  have hinner : ∀ j₁ : n, (∑ i₁ : m, ∑ i₂ : m, ∑ j₂ : n,
      (if j₁ = j₂ then u.ofLp i₁ * u.ofLp i₂ else 0) ^ 2) = 1 := fun j₁ ↦ by
    have hstep : ∀ i₁ i₂ : m,
        (∑ j₂ : n, (if j₁ = j₂ then u.ofLp i₁ * u.ofLp i₂ else 0) ^ 2) =
          u.ofLp i₁ ^ 2 * u.ofLp i₂ ^ 2 := fun i₁ i₂ ↦ by
      rw [Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ by simp [hne.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [mul_pow]
    simp_rw [hstep, ← Finset.mul_sum, husq, mul_one, husq]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

private lemma wishartTestMatrix_l2_opNorm_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {u : EuclideanSpace ℝ m} (hu : ‖u‖ = 1) :
    spectralNorm (wishartTestMatrix (n := n) u) ≤ 1 := by
  classical
  have husq : ∑ i : m, u.ofLp i ^ 2 = 1 := euclideanSpace_sum_sq_of_norm_eq_one hu
  refine (spectralNorm_le_iff zero_le_one).mpr fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
  rw [Finset.sum_comm (s := (Finset.univ : Finset m)) (t := (Finset.univ : Finset n)),
    Finset.sum_comm (s := (Finset.univ : Finset m)) (t := (Finset.univ : Finset n))]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hrow : ∀ i : m,
      ((wishartTestMatrix (n := n) u).toEuclideanLin x).ofLp (i, j) =
        u.ofLp i * ∑ i' : m, u.ofLp i' * x.ofLp (i', j) := fun i ↦ by
    simp only [toEuclideanLin_coord', Matrix.mulVec, dotProduct, wishartTestMatrix,
      Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single j (fun j' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [hne.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [Finset.mul_sum, mul_assoc]
  simp_rw [hrow, mul_pow, ← Finset.sum_mul, husq, one_mul]
  calc (∑ i' : m, u.ofLp i' * x.ofLp (i', j)) ^ 2
      ≤ (∑ i' : m, u.ofLp i' ^ 2) * ∑ i' : m, x.ofLp (i', j) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i' ↦ u.ofLp i') (fun i' ↦ x.ofLp (i', j))
    _ = ∑ i' : m, x.ofLp (i', j) ^ 2 := by rw [husq, one_mul]

private lemma quadForm_wishartTestMatrix_sub_eq {Ω m n : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype m] [Fintype n] [DecidableEq m]
    {E : Ω → Matrix m n ℝ}
    (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ E ω p.1 p.2) P)
    {τ : ℝ≥0} (hE : ∀ i j, HasSubgaussianMGF (fun ω ↦ E ω i j) (τ ^ 2) P)
    {v : n → ℝ} (hvar : ∀ i j, ∫ ω, E ω i j ^ 2 ∂P = v j)
    {u : EuclideanSpace ℝ m} (hu : ‖u‖ = 1) (ω : Ω) :
    ⟪u, (E ω * (E ω)ᵀ - (∑ j, v j) • (1 : Matrix m m ℝ)).toEuclideanLin u⟫_ℝ =
      quadForm (wishartTestMatrix (n := n) u) (fun p ω' ↦ E ω' p.1 p.2) ω -
        ∫ ω', quadForm (wishartTestMatrix (n := n) u) (fun p ω' ↦ E ω' p.1 p.2) ω' ∂P := by
  classical
  have husq : ∑ i : m, u.ofLp i ^ 2 = 1 := euclideanSpace_sum_sq_of_norm_eq_one hu
  have hquad : quadForm (wishartTestMatrix (n := n) u) (fun p ω' ↦ E ω' p.1 p.2) ω =
      ⟪u, (E ω * (E ω)ᵀ).toEuclideanLin u⟫_ℝ := by
    simp only [quadForm_def, wishartTestMatrix, Matrix.of_apply, Fintype.sum_prod_type,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_coord', Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    have hlhs : (∑ i₁ : m, ∑ j₁ : n, ∑ i₂ : m, ∑ j₂ : n,
        (if j₁ = j₂ then u.ofLp i₁ * u.ofLp i₂ else 0) * E ω i₁ j₁ * E ω i₂ j₂) =
        ∑ i₁ : m, u.ofLp i₁ * ∑ i₂ : m, (∑ j₁ : n, E ω i₁ j₁ * E ω i₂ j₁) * u.ofLp i₂ := by
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      have hj : ∀ j₁ : n, (∑ j₂ : n,
          (if j₁ = j₂ then u.ofLp i₁ * u.ofLp i₂ else 0) * E ω i₁ j₁ * E ω i₂ j₂) =
          u.ofLp i₁ * (E ω i₁ j₁ * E ω i₂ j₁ * u.ofLp i₂) := fun j₁ ↦ by
        rw [Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ by simp [hne.symm])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp; ring
      simp_rw [hj]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_mul]
    rw [hlhs]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [mul_comm, Finset.sum_mul]
  have hint : ∫ ω', quadForm (wishartTestMatrix (n := n) u) (fun p ω' ↦ E ω' p.1 p.2) ω' ∂P =
      ∑ j : n, v j := by
    rw [integral_quadForm_eq_sum_diag _ hindep (fun p ↦ (hE p.1 p.2).integrable)
      (fun p ↦ (hE p.1 p.2).memLp 2 |>.integrable_sq)
      (fun p ↦ (hE p.1 p.2).integral_eq_zero)]
    simp only [wishartTestMatrix, Matrix.of_apply, Fintype.sum_prod_type]
    trans ∑ i : m, u.ofLp i ^ 2 * ∑ j : n, v j
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [← sq, hvar]
    · rw [← Finset.sum_mul, husq, one_mul]
  have hdiag : ⟪u, ((∑ j : n, v j) • (1 : Matrix m m ℝ)).toEuclideanLin u⟫_ℝ = ∑ j : n, v j := by
    rw [map_smul, LinearMap.smul_apply, one_toEuclideanLin_apply', inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, hquad, hint, hdiag]

/-- **Centered sample-Gram operator-norm tail**: for a random matrix `E : Ω → Matrix m n ℝ` with
independent `τ^2`-sub-Gaussian entries and column-wise variances `v j`, the centered Wishart
deviation `E ω * (E ω)ᵀ - (∑ j, v j) • 1` satisfies a Bernstein-type spectral-norm tail bound at
scale `256 * τ^2 * (√(|m| * |n|) + |m| + √(|n| * t) + t)`. -/
theorem iIndepFun.measureReal_spectralNorm_mul_transpose_sub_diag_gt_le {Ω m n : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype m] [DecidableEq m] [Fintype n]
    {E : Ω → Matrix m n ℝ} (hindep : iIndepFun (fun p : m × n ↦ fun ω ↦ E ω p.1 p.2) P)
    {τ : ℝ≥0} (hE : ∀ i j, HasSubgaussianMGF (fun ω ↦ E ω i j) (τ ^ 2) P)
    {v : n → ℝ} (hvar : ∀ i j, ∫ ω, E ω i j ^ 2 ∂P = v j) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 256 * (τ : ℝ) ^ 2 *
        (√(Fintype.card m * Fintype.card n) + Fintype.card m + √(Fintype.card n * t) + t) <
        spectralNorm (E ω * (E ω)ᵀ - (∑ j : n, v j) • (1 : Matrix m m ℝ))} ≤
      2 * exp (-t) := by
  classical
  by_cases hm : IsEmpty m
  · have h0 : ∀ ω, E ω * (E ω)ᵀ - (∑ j, v j) • (1 : Matrix m m ℝ) = 0 := fun ω ↦ by
      ext i; exact isEmptyElim i
    have hnull : P {ω | 256 * (τ : ℝ) ^ 2 * (√(Fintype.card m * Fintype.card n) +
        Fintype.card m + √(Fintype.card n * t) + t) <
        spectralNorm (E ω * (E ω)ᵀ - (∑ j, v j) • 1)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      refine ae_of_all _ fun ω ↦ ?_
      simp only [Set.mem_ofPred_eq, h0 ω, spectralNorm_zero, not_lt]; positivity
    simp only [Measure.real, hnull, ENNReal.toReal_zero]; positivity
  by_cases hn : IsEmpty n
  · have h0 : ∀ ω, E ω * (E ω)ᵀ - (∑ j, v j) • (1 : Matrix m m ℝ) = 0 := fun ω ↦ by
      ext i k
      simp [Matrix.mul_apply, Finset.univ_eq_empty]
    have hnull : P {ω | 256 * (τ : ℝ) ^ 2 * (√(Fintype.card m * Fintype.card n) +
        Fintype.card m + √(Fintype.card n * t) + t) <
        spectralNorm (E ω * (E ω)ᵀ - (∑ j, v j) • 1)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      refine ae_of_all _ fun ω ↦ ?_
      simp only [Set.mem_ofPred_eq, h0 ω, spectralNorm_zero, not_lt]; positivity
    simp only [Measure.real, hnull, ENNReal.toReal_zero]; positivity
  have : Nonempty m := not_isEmpty_iff.mp hm
  have : Nonempty n := not_isEmpty_iff.mp hn
  by_cases hτ : τ = 0
  · subst hτ
    have hzero : ∀ᵐ ω ∂P, E ω = 0 := by
      have hentries : ∀ᵐ ω ∂P, ∀ i j, E ω i j = 0 :=
        ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
          (by simpa using hE i j : HasSubgaussianMGF _ 0 P).ae_eq_zero_of_hasSubgaussianMGF_zero
      filter_upwards [hentries] with ω hω; ext i j; exact hω i j
    obtain ⟨i₀⟩ := ‹Nonempty m›
    have hv0 : ∀ j, v j = 0 := fun j ↦ by
      rw [← hvar i₀ j]
      have hz : (fun ω ↦ E ω i₀ j) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
        (by simpa using hE i₀ j : HasSubgaussianMGF _ 0 P).ae_eq_zero_of_hasSubgaussianMGF_zero
      have hz2 : (fun ω ↦ E ω i₀ j ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
        hz.mono fun ω hω ↦ by change E ω i₀ j ^ 2 = 0; rw [show E ω i₀ j = 0 from hω]; ring
      rw [integral_congr_ae hz2, integral_zero]
    have hnull : P {ω | 0 < spectralNorm (E ω * (E ω)ᵀ - (∑ j, v j) • 1)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hzero] with ω hω
      simp [hω, hv0]
    simp only [NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul, Measure.real, hnull, ENNReal.toReal_zero]
    positivity
  have hτ_pos : (0 : ℝ) < τ := by exact_mod_cast pos_iff_ne_zero.mpr hτ
  have hm_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  let G : Ω → Matrix m m ℝ := fun ω ↦ E ω * (E ω)ᵀ - (∑ j : n, v j) • (1 : Matrix m m ℝ)
  have hG_symm : ∀ ω, (G ω)ᵀ = G ω := fun ω ↦ by
    simp [G, transpose_sub, transpose_mul, transpose_smul]
  let A : ℝ := √(Fintype.card m * Fintype.card n) + Fintype.card m + √(Fintype.card n * t) + t
  have hA_ge_m : (Fintype.card m : ℝ) ≤ A := by dsimp [A]; linarith [show 0 ≤
    √(Fintype.card m * Fintype.card n) + √(Fintype.card n * t) + t by positivity]
  have hA_pos : 0 < A := hm_pos.trans_le hA_ge_m
  let s₀ : ℝ := 128 * (τ : ℝ) ^ 2 * A
  have hs₀_pos : 0 < s₀ := by dsimp [s₀]; positivity
  obtain ⟨N, hNs, hNcover, hNc⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ m)
      (η := (1 / 4 : ℝ≥0)) (by norm_num)
  have hNc' : (N.card : ℝ) ≤ 9 ^ Fintype.card m := by norm_num at hNc; exact hNc
  have hbad : {ω | 2 * s₀ < spectralNorm (G ω)} ⊆
      ⋃ u ∈ N, {ω | s₀ ≤ |⟪u, (G ω).toEuclideanLin u⟫_ℝ|} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    have hle := spectralNorm_le_two_mul_sup_isCover_symm (hG_symm ω) hNs hNcover hs₀_pos.le
      fun u hu ↦ (hcon u hu).le
    linarith [Set.mem_ofPred_eq.mp hω]
  have htail_u : ∀ u ∈ N, P.real {ω | s₀ ≤ |⟪u, (G ω).toEuclideanLin u⟫_ℝ|} ≤
      2 * exp (-(3 * (Fintype.card m : ℝ) + t)) := by
    intro u hu
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hNs hu)
    have heq : {ω | s₀ ≤ |⟪u, (G ω).toEuclideanLin u⟫_ℝ|} =
        {ω | s₀ ≤ |quadForm (wishartTestMatrix (n := n) u) (fun p ω' ↦ E ω' p.1 p.2) ω -
          ∫ ω', quadForm (wishartTestMatrix (n := n) u) (fun p ω' ↦ E ω' p.1 p.2) ω' ∂P|} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [quadForm_wishartTestMatrix_sub_eq hindep hE hvar hu_norm ω]
    rw [heq]
    have hhw := hindep.measureReal_abs_quadForm_sub_integral_ge_le (fun p ↦ hE p.1 p.2)
      (wishartTestMatrix (n := n) u) hs₀_pos.le
    have hssq : ∑ p : m × n, ∑ q : m × n, wishartTestMatrix (n := n) u p q ^ 2 =
        (Fintype.card n : ℝ) := wishartTestMatrix_sum_sq hu_norm
    have hnormM : open scoped Matrix.Norms.L2Operator in ‖wishartTestMatrix (n := n) u‖ ≤ 1 := by
      rw [← spectralNorm_eq_l2OpNorm]
      exact wishartTestMatrix_l2_opNorm_le hu_norm
    rw [hssq] at hhw
    refine hhw.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) zero_le_two)
    let Mnorm : ℝ := open scoped Matrix.Norms.L2Operator in ‖wishartTestMatrix (n := n) u‖
    have hMnn : 0 ≤ Mnorm := open scoped Matrix.Norms.L2Operator in norm_nonneg _
    have hMle : Mnorm ≤ 1 := hnormM
    have hden_pos : 0 < 2 * (512 * ((τ ^ 2 : ℝ≥0) : ℝ) ^ 2 * (Fintype.card n : ℝ) +
        8 * ((τ ^ 2 : ℝ≥0) : ℝ) * Mnorm * s₀) := by positivity
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos]
    have hAsq : (Fintype.card m : ℝ) * Fintype.card n + (Fintype.card m : ℝ) ^ 2 +
        (Fintype.card n : ℝ) * t + t ^ 2 ≤ A ^ 2 := by
      have h1 : √(Fintype.card m * Fintype.card n) ^ 2 = (Fintype.card m : ℝ) * Fintype.card n :=
        Real.sq_sqrt (by positivity)
      have h2 : √(Fintype.card n * t) ^ 2 = (Fintype.card n : ℝ) * t :=
        Real.sq_sqrt (by positivity)
      dsimp [A]
      nlinarith [Real.sqrt_nonneg (Fintype.card m * Fintype.card n),
        Real.sqrt_nonneg (Fintype.card n * t)]
    have hMt : 3 * (Fintype.card m : ℝ) + t ≤ 3 * A := by
      dsimp [A]; nlinarith [Real.sqrt_nonneg (Fintype.card m * Fintype.card n),
        Real.sqrt_nonneg (Fintype.card n * t)]
    have hτcoe : ((τ ^ 2 : ℝ≥0) : ℝ) = (τ : ℝ) ^ 2 := by push_cast; rfl
    rw [hτcoe]
    calc (3 * (Fintype.card m : ℝ) + t) *
          (2 * (512 * ((τ : ℝ) ^ 2) ^ 2 * Fintype.card n + 8 * (τ : ℝ) ^ 2 * Mnorm * s₀))
        ≤ (3 * (Fintype.card m : ℝ) + t) *
            (2 * (512 * (τ : ℝ) ^ 4 * Fintype.card n + 8 * (τ : ℝ) ^ 2 * 1 * s₀)) := by
          gcongr; ring_nf; rfl
      _ = 1024 * (τ : ℝ) ^ 4 * (3 * Fintype.card m * Fintype.card n + Fintype.card n * t) +
            16 * 128 * (τ : ℝ) ^ 4 * A * (3 * Fintype.card m + t) := by
          dsimp [s₀]; ring
      _ ≤ 1024 * (τ : ℝ) ^ 4 * (3 * A ^ 2) + 2048 * (τ : ℝ) ^ 4 * A * (3 * A) := by
          gcongr
          · nlinarith
          · norm_num
      _ = 9216 * (τ : ℝ) ^ 4 * A ^ 2 := by ring
      _ ≤ 16384 * (τ : ℝ) ^ 4 * A ^ 2 := by nlinarith [sq_nonneg ((τ : ℝ) ^ 2 * A)]
      _ = s₀ ^ 2 := by dsimp [s₀]; ring
  have h2s₀ : 2 * s₀ = 256 * (τ : ℝ) ^ 2 *
      (√(Fintype.card m * Fintype.card n) + Fintype.card m + √(Fintype.card n * t) + t) := by
    dsimp [s₀, A]; ring
  rw [← h2s₀]
  calc P.real {ω | 2 * s₀ < spectralNorm (G ω)}
      ≤ P.real (⋃ u ∈ N, {ω | s₀ ≤ |⟪u, (G ω).toEuclideanLin u⟫_ℝ|}) :=
        measureReal_mono hbad (measure_ne_top _ _)
    _ ≤ ∑ u ∈ N, P.real {ω | s₀ ≤ |⟪u, (G ω).toEuclideanLin u⟫_ℝ|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ N, 2 * exp (-(3 * (Fintype.card m : ℝ) + t)) :=
        Finset.sum_le_sum fun u hu ↦ htail_u u hu
    _ = 2 * ((N.card : ℝ) * exp (-(3 * (Fintype.card m : ℝ) + t))) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * (exp (3 * Fintype.card m) * exp (-(3 * (Fintype.card m : ℝ) + t))) := by
        gcongr; exact hNc'.trans (nine_pow_le_exp_three_mul _)
    _ = 2 * exp (-t) := by rw [← exp_add]; congr 2; ring

end Concentration

end Matrix

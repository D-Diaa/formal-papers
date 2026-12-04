module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.Analysis.Matrix.KyFan
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Stewart–Varah Spectral Separation Between Matrices

This module defines the Euclidean spectral-norm Sylvester separation function
`Matrix.sylvesterSep A B = sInf {r : ℝ | ∃ P : Matrix n m ℝ, spectralNorm P = 1 ∧
r = spectralNorm (P * A - B * P)}` for finite real matrices `A : Matrix m m ℝ` and
`B : Matrix n n ℝ`, and establishes its basic algebraic and spectral properties.

## Main declarations

* `Matrix.sylvesterSep`, `Matrix.sylvesterSep_def`: definition and definitional equation for
  `sylvesterSep A B`.
* `Matrix.sylvesterSep_nonneg`, `Matrix.sylvesterSep_le_of_spectralNorm_eq_one`,
  `Matrix.sylvesterSep_mul_spectralNorm_le`, `Matrix.sylvesterSep_transpose`: nonnegativity, the
  fundamental Sylvester lower bound, and transpose duality `sylvesterSep Aᵀ Bᵀ = sylvesterSep B A`.
* `Matrix.abs_sylvesterSep_sub_le`: global Lipschitz stability of `sylvesterSep` under matrix
  perturbations.
* `Matrix.sylvesterSep_le_norm_sub_of_mulVec_eq_smul`,
  `Matrix.sylvesterSep_eq_zero_of_mulVec_eq_smul`,
  `Matrix.IsHermitian.sylvesterSep_comm`,
  `Matrix.IsHermitian.sylvesterSep_le_abs_eigenvalues₀_sub`: symmetry, vanishing on shared
  eigenvalues, and eigenvalue-distance upper bounds for `sylvesterSep`.
* `Matrix.IsHermitian.eigenvalues₀_last_sub_eigenvalues₀_zero_le_sylvesterSep`,
  `Matrix.IsHermitian.sylvesterSep_pos_of_eigenvalues₀_zero_lt_last`,
  `Matrix.IsHermitian.sylvesterSep_eq_eigenvalues₀_last_sub_zero`: spectral-gap lower bounds,
  positivity, and exact spectral-gap formula for symmetric matrices with separated spectra.
-/

public section

open scoped InnerProductSpace Matrix
open Matrix

namespace Matrix

section PrivateHelpers

private theorem toEuclideanLin_coord' {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private theorem mul_toEuclideanLin_eq' {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem inner_toEuclideanLin_transpose' {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private theorem exists_top_singular_pair {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {P : Matrix n m ℝ} (hP : spectralNorm P = 1) :
    ∃ (u : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      P.toEuclideanLin v = u ∧ Pᵀ.toEuclideanLin u = v := by
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ m) 1).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hm_empty : IsEmpty m := ⟨fun i ↦
      have hi : EuclideanSpace.single i (1 : ℝ) ∈ Metric.sphere (0 : EuclideanSpace ℝ m) 1 := by
        simp
      hemp.subset hi⟩
    have hP0 : P = 0 := Matrix.ext fun _ i ↦ hm_empty.elim i
    rw [hP0, spectralNorm_zero] at hP
    exact zero_ne_one hP
  have hcont : Continuous fun v : EuclideanSpace ℝ m ↦ ‖P.toEuclideanLin v‖ :=
    (LinearMap.toContinuousLinearMap P.toEuclideanLin).continuous.norm
  obtain ⟨v, hv_sphere, hv_max⟩ :=
    isCompact_sphere (0 : EuclideanSpace ℝ m) 1 |>.exists_isMaxOn hne hcont.continuousOn
  have hv_norm : ‖v‖ = 1 := by simpa using hv_sphere
  have hnorm_ge : 1 ≤ ‖P.toEuclideanLin v‖ := by
    by_contra hlt
    push Not at hlt
    have hle : spectralNorm P ≤ ‖P.toEuclideanLin v‖ := by
      refine (spectralNorm_le_iff (norm_nonneg _)).mpr fun x ↦ ?_
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      · have hx_sphere : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : EuclideanSpace ℝ m) 1 := by
          simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
        have hstep := isMaxOn_iff.mp hv_max _ hx_sphere
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))] at hstep
        rwa [inv_mul_le_iff₀ (norm_pos_iff.mpr hx0), mul_comm] at hstep
    linarith
  have hnorm_le : ‖P.toEuclideanLin v‖ ≤ 1 := by
    calc ‖P.toEuclideanLin v‖
        ≤ spectralNorm P * ‖v‖ := norm_toEuclideanLin_le_spectralNorm P v
      _ = 1 := by rw [hP, hv_norm, mul_one]
  let u : EuclideanSpace ℝ n := P.toEuclideanLin v
  have hu_norm : ‖u‖ = 1 := le_antisymm hnorm_le hnorm_ge
  refine ⟨u, v, hu_norm, hv_norm, rfl, ?_⟩
  have hPt_norm : ‖Pᵀ.toEuclideanLin u‖ ≤ 1 := by
    calc ‖Pᵀ.toEuclideanLin u‖
        ≤ spectralNorm Pᵀ * ‖u‖ := norm_toEuclideanLin_le_spectralNorm Pᵀ u
      _ = 1 := by rw [spectralNorm_transpose, hP, hu_norm, mul_one]
  have hinner : ⟪Pᵀ.toEuclideanLin u, v⟫_ℝ = 1 := by
    rw [real_inner_comm, ← inner_toEuclideanLin_transpose']
    change ⟪u, u⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hdiff_sq : ‖Pᵀ.toEuclideanLin u - v‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hinner, hv_norm, one_pow]
    have hsq : ‖Pᵀ.toEuclideanLin u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (Pᵀ.toEuclideanLin u)]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hdiff_sq (sq_nonneg _))))

private lemma sq_eq_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) (hx2 : x ^ 2 = 1) : x = 1 := by
  nlinarith

end PrivateHelpers

section CoreDefinitions

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The Euclidean spectral-norm Sylvester separation between `A : Matrix m m ℝ` and
`B : Matrix n n ℝ`:
`sylvesterSep A B = sInf {r : ℝ | ∃ P : Matrix n m ℝ, spectralNorm P = 1 ∧
  r = spectralNorm (P * A - B * P)}`. -/
noncomputable def sylvesterSep (A : Matrix m m ℝ) (B : Matrix n n ℝ) : ℝ :=
  sInf {r : ℝ | ∃ P : Matrix n m ℝ, spectralNorm P = 1 ∧ r = spectralNorm (P * A - B * P)}

omit [DecidableEq n] in
/-- Definitional expansion of `Matrix.sylvesterSep`. -/
theorem sylvesterSep_def (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    sylvesterSep A B =
      sInf {r : ℝ | ∃ P : Matrix n m ℝ, spectralNorm P = 1 ∧ r = spectralNorm (P * A - B * P)} := by
  rfl

omit [DecidableEq n] in
/-- `Matrix.sylvesterSep A B` is always nonnegative. -/
theorem sylvesterSep_nonneg (A : Matrix m m ℝ) (B : Matrix n n ℝ) : 0 ≤ sylvesterSep A B := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨P, _, rfl⟩
  exact spectralNorm_nonneg _

omit [DecidableEq n] in
/-- Any unit-spectral-norm matrix `P : Matrix n m ℝ` bounds `sylvesterSep A B` from above by
`spectralNorm (P * A - B * P)`. -/
theorem sylvesterSep_le_of_spectralNorm_eq_one (A : Matrix m m ℝ) (B : Matrix n n ℝ)
    {P : Matrix n m ℝ} (hP : spectralNorm P = 1) :
    sylvesterSep A B ≤ spectralNorm (P * A - B * P) := by
  refine csInf_le ⟨0, ?_⟩ ⟨P, hP, rfl⟩
  rintro r ⟨Q, _, rfl⟩
  exact spectralNorm_nonneg _

omit [DecidableEq n] in
/-- **Fundamental Sylvester separation inequality**: for every matrix `P : Matrix n m ℝ`,
`sylvesterSep A B * spectralNorm P ≤ spectralNorm (P * A - B * P)`. -/
theorem sylvesterSep_mul_spectralNorm_le (A : Matrix m m ℝ) (B : Matrix n n ℝ)
    (P : Matrix n m ℝ) :
    sylvesterSep A B * spectralNorm P ≤ spectralNorm (P * A - B * P) := by
  rcases eq_or_ne (spectralNorm P) 0 with hP0 | hPne
  · rw [hP0, mul_zero]
    exact spectralNorm_nonneg _
  · have hPpos : 0 < spectralNorm P :=
      lt_of_le_of_ne (spectralNorm_nonneg P) (Ne.symm hPne)
    let Q : Matrix n m ℝ := (spectralNorm P)⁻¹ • P
    have hQ : spectralNorm Q = 1 := by
      simp [Q, spectralNorm_smul, abs_of_pos hPpos, inv_mul_cancel₀ hPne]
    have hle := sylvesterSep_le_of_spectralNorm_eq_one A B hQ
    have hQeq : Q * A - B * Q = (spectralNorm P)⁻¹ • (P * A - B * P) := by
      simp only [Q, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    rw [hQeq, spectralNorm_smul, abs_of_pos (inv_pos.mpr hPpos)] at hle
    exact (le_inv_mul_iff₀' hPpos).mp hle

/-- **Transpose duality of `sylvesterSep`**: `sylvesterSep Aᵀ Bᵀ = sylvesterSep B A`. -/
theorem sylvesterSep_transpose (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    sylvesterSep Aᵀ Bᵀ = sylvesterSep B A := by
  rw [sylvesterSep_def, sylvesterSep_def]
  congr 1
  ext r
  refine ⟨?_, ?_⟩
  · rintro ⟨P, hP, rfl⟩
    refine ⟨-Pᵀ, by rw [spectralNorm_neg, spectralNorm_transpose, hP], ?_⟩
    have heq : (-Pᵀ) * B - A * (-Pᵀ) = (P * Aᵀ - Bᵀ * P)ᵀ := by
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_sub, Matrix.transpose_mul,
        Matrix.transpose_transpose]
      abel
    rw [heq, spectralNorm_transpose]
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨-Qᵀ, by rw [spectralNorm_neg, spectralNorm_transpose, hQ], ?_⟩
    have heq : (-Qᵀ) * Aᵀ - Bᵀ * (-Qᵀ) = (Q * B - A * Q)ᵀ := by
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_sub, Matrix.transpose_mul]
      abel
    rw [heq, spectralNorm_transpose]

/-- **Global Lipschitz stability of `sylvesterSep`**:
`|sylvesterSep A₁ B₁ - sylvesterSep A₂ B₂| ≤ spectralNorm (A₁ - A₂) + spectralNorm (B₁ - B₂)`. -/
theorem abs_sylvesterSep_sub_le (A₁ A₂ : Matrix m m ℝ) (B₁ B₂ : Matrix n n ℝ) :
    |sylvesterSep A₁ B₁ - sylvesterSep A₂ B₂| ≤
      spectralNorm (A₁ - A₂) + spectralNorm (B₁ - B₂) := by
  have hstep : ∀ (X₁ X₂ : Matrix m m ℝ) (Y₁ Y₂ : Matrix n n ℝ),
      sylvesterSep X₁ Y₁ - sylvesterSep X₂ Y₂ ≤
        spectralNorm (X₁ - X₂) + spectralNorm (Y₁ - Y₂) := by
    intro X₁ X₂ Y₁ Y₂
    by_cases hne : ∃ P : Matrix n m ℝ, spectralNorm P = 1
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
      rw [sylvesterSep_def X₂ Y₂]
      refine le_csInf ?_ ?_
      · obtain ⟨P, hP⟩ := hne
        exact ⟨_, P, hP, rfl⟩
      · rintro r ⟨P, hP, rfl⟩
        have hdecomp : P * X₁ - Y₁ * P =
            (P * X₂ - Y₂ * P) + (P * (X₁ - X₂) - (Y₁ - Y₂) * P) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul]
          abel
        have htri : spectralNorm (P * X₁ - Y₁ * P) ≤
            spectralNorm (P * X₂ - Y₂ * P) +
              (spectralNorm (X₁ - X₂) + spectralNorm (Y₁ - Y₂)) := by
          calc spectralNorm (P * X₁ - Y₁ * P)
              = spectralNorm ((P * X₂ - Y₂ * P) + (P * (X₁ - X₂) - (Y₁ - Y₂) * P)) := by
                rw [hdecomp]
            _ ≤ spectralNorm (P * X₂ - Y₂ * P) +
                  spectralNorm (P * (X₁ - X₂) - (Y₁ - Y₂) * P) :=
                spectralNorm_add_le _ _
            _ ≤ spectralNorm (P * X₂ - Y₂ * P) +
                  (spectralNorm (P * (X₁ - X₂)) + spectralNorm ((Y₁ - Y₂) * P)) := by
                gcongr
                exact spectralNorm_sub_le _ _
            _ ≤ spectralNorm (P * X₂ - Y₂ * P) +
                  (spectralNorm P * spectralNorm (X₁ - X₂) +
                    spectralNorm (Y₁ - Y₂) * spectralNorm P) := by
                gcongr
                · exact spectralNorm_mul_le _ _
                · exact spectralNorm_mul_le _ _
            _ = spectralNorm (P * X₂ - Y₂ * P) +
                  (spectralNorm (X₁ - X₂) + spectralNorm (Y₁ - Y₂)) := by
                rw [hP, one_mul, mul_one]
        have hle1 := (sylvesterSep_le_of_spectralNorm_eq_one X₁ Y₁ hP).trans htri
        linarith
    · have hempty₁ : {r : ℝ | ∃ P : Matrix n m ℝ, spectralNorm P = 1 ∧
          r = spectralNorm (P * X₁ - Y₁ * P)} = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨P, hP, _⟩
        exact hne ⟨P, hP⟩
      have hempty₂ : {r : ℝ | ∃ P : Matrix n m ℝ, spectralNorm P = 1 ∧
          r = spectralNorm (P * X₂ - Y₂ * P)} = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨P, hP, _⟩
        exact hne ⟨P, hP⟩
      rw [sylvesterSep_def, sylvesterSep_def, hempty₁, hempty₂, Real.sInf_empty, sub_self]
      exact add_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _)
  exact abs_sub_le_iff.mpr ⟨hstep A₁ A₂ B₁ B₂, by
    rw [spectralNorm_sub_rev A₁ A₂, spectralNorm_sub_rev B₁ B₂]
    exact hstep A₂ A₁ B₂ B₁⟩

omit [DecidableEq n] in
/-- **Eigenvalue-distance upper bound for `sylvesterSep`**: if `Aᵀ *ᵥ u = μ • u` (`u ≠ 0`) and
`B *ᵥ v = ν • v` (`v ≠ 0`), then `sylvesterSep A B ≤ |μ - ν|`. -/
theorem sylvesterSep_le_norm_sub_of_mulVec_eq_smul (A : Matrix m m ℝ) (B : Matrix n n ℝ)
    {u : m → ℝ} {μ : ℝ} (hu_ne : u ≠ 0) (hu_eig : Aᵀ *ᵥ u = μ • u)
    {v : n → ℝ} {ν : ℝ} (hv_ne : v ≠ 0) (hv_eig : B *ᵥ v = ν • v) :
    sylvesterSep A B ≤ |μ - ν| := by
  let uE : EuclideanSpace ℝ m := WithLp.toLp 2 u
  let vE : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have huE_ne : uE ≠ 0 := fun h ↦ hu_ne (funext fun i ↦ congrArg (fun x ↦ x.ofLp i) h)
  have hvE_ne : vE ≠ 0 := fun h ↦ hv_ne (funext fun i ↦ congrArg (fun x ↦ x.ofLp i) h)
  have huE_pos : 0 < ‖uE‖ := norm_pos_iff.mpr huE_ne
  have hvE_pos : 0 < ‖vE‖ := norm_pos_iff.mpr hvE_ne
  let uhat : m → ℝ := fun i ↦ ‖uE‖⁻¹ * u i
  let vhat : n → ℝ := fun j ↦ ‖vE‖⁻¹ * v j
  have huhat_dot : uhat ⬝ᵥ uhat = 1 := by
    have hsq : ∑ i : m, u i * u i = ‖uE‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [uE, sq]
    calc ∑ i : m, (‖uE‖⁻¹ * u i) * (‖uE‖⁻¹ * u i)
        = (‖uE‖⁻¹) ^ 2 * ∑ i : m, u i * u i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 1 := by
          rw [hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 huE_pos.ne')]
  have hvhat_dot : vhat ⬝ᵥ vhat = 1 := by
    have hsq : ∑ j : n, v j * v j = ‖vE‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [vE, sq]
    calc ∑ j : n, (‖vE‖⁻¹ * v j) * (‖vE‖⁻¹ * v j)
        = (‖vE‖⁻¹) ^ 2 * ∑ j : n, v j * v j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 1 := by
          rw [hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hvE_pos.ne')]
  let P : Matrix n m ℝ := Matrix.vecMulVec vhat uhat
  have hPtP : Pᵀ * P = Matrix.vecMulVec uhat uhat := by
    ext i₁ i₂
    simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply]
    calc ∑ j : n, (vhat j * uhat i₁) * (vhat j * uhat i₂)
        = (∑ j : n, vhat j * vhat j) * (uhat i₁ * uhat i₂) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = uhat i₁ * uhat i₂ := by
          change (vhat ⬝ᵥ vhat) * _ = _
          rw [hvhat_dot, one_mul]
  have huhat_norm : ‖WithLp.toLp 2 uhat‖ = 1 := by
    refine sq_eq_one_of_nonneg (norm_nonneg _) ?_
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans huhat_dot
    simp [sq]
  have hP_norm : spectralNorm P = 1 := by
    have hsq : spectralNorm P ^ 2 = 1 := by
      rw [← spectralNorm_transpose_mul_self, hPtP]
      refine le_antisymm ?_ ?_
      · refine (spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
        have hvec : (Matrix.vecMulVec uhat uhat).toEuclideanLin x =
            (uhat ⬝ᵥ x.ofLp) • WithLp.toLp 2 uhat := by
          ext i
          simp only [toEuclideanLin_coord', Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
            WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hvec, norm_smul, huhat_norm, mul_one, Real.norm_eq_abs, one_mul]
        have hcs : |uhat ⬝ᵥ x.ofLp| = |⟪WithLp.toLp 2 uhat, x⟫_ℝ| := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
        rw [hcs]
        exact (abs_real_inner_le_norm _ x).trans_eq (by rw [huhat_norm, one_mul])
      · have hmul : (Matrix.vecMulVec uhat uhat).toEuclideanLin (WithLp.toLp 2 uhat) =
            WithLp.toLp 2 uhat := by
          ext i
          simp only [toEuclideanLin_coord', Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
          calc ∑ j : m, uhat i * uhat j * uhat j
              = uhat i * ∑ j : m, uhat j * uhat j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
            _ = uhat i := by
                change _ * (uhat ⬝ᵥ uhat) = _
                rw [huhat_dot, mul_one]
        have hle := norm_toEuclideanLin_le_spectralNorm (Matrix.vecMulVec uhat uhat)
          (WithLp.toLp 2 uhat)
        rwa [hmul, huhat_norm, mul_one] at hle
    exact sq_eq_one_of_nonneg (spectralNorm_nonneg P) hsq
  have hPA : P * A = μ • P := by
    ext j i
    simp only [P, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hrow : ∑ k : m, uhat k * A k i = μ * uhat i := by
      have hi := congrFun hu_eig i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
      calc ∑ k : m, (‖uE‖⁻¹ * u k) * A k i
          = ‖uE‖⁻¹ * ∑ k : m, Aᵀ i k * u k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.transpose_apply]
            ring
        _ = ‖uE‖⁻¹ * (μ * u i) := by rw [hi]
        _ = μ * (‖uE‖⁻¹ * u i) := by ring
    calc ∑ k : m, (vhat j * uhat k) * A k i
        = vhat j * ∑ k : m, uhat k * A k i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = vhat j * (μ * uhat i) := by rw [hrow]
      _ = μ * (vhat j * uhat i) := by ring
  have hBP : B * P = ν • P := by
    ext j i
    simp only [P, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    have hcol : ∑ k : n, B j k * vhat k = ν * vhat j := by
      have hj := congrFun hv_eig j
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hj
      calc ∑ k : n, B j k * (‖vE‖⁻¹ * v k)
          = ‖vE‖⁻¹ * ∑ k : n, B j k * v k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ‖vE‖⁻¹ * (ν * v j) := by rw [hj]
        _ = ν * (‖vE‖⁻¹ * v j) := by ring
    calc ∑ k : n, B j k * (vhat k * uhat i)
        = (∑ k : n, B j k * vhat k) * uhat i := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (ν * vhat j) * uhat i := by rw [hcol]
      _ = ν * (vhat j * uhat i) := by ring
  have hle := sylvesterSep_le_of_spectralNorm_eq_one A B hP_norm
  rw [hPA, hBP, ← sub_smul, spectralNorm_smul, hP_norm, mul_one] at hle
  exact hle

omit [DecidableEq n] in
/-- If `Aᵀ` and `B` share a real eigenvalue `μ`, then `sylvesterSep A B = 0`. -/
theorem sylvesterSep_eq_zero_of_mulVec_eq_smul (A : Matrix m m ℝ) (B : Matrix n n ℝ)
    {u : m → ℝ} {v : n → ℝ} {μ : ℝ} (hu_ne : u ≠ 0) (hu_eig : Aᵀ *ᵥ u = μ • u)
    (hv_ne : v ≠ 0) (hv_eig : B *ᵥ v = μ • v) :
    sylvesterSep A B = 0 := by
  have hle := sylvesterSep_le_norm_sub_of_mulVec_eq_smul A B hu_ne hu_eig hv_ne hv_eig
  rw [sub_self, abs_zero] at hle
  exact le_antisymm hle (sylvesterSep_nonneg A B)

end CoreDefinitions

section HermitianBounds

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Symmetry of `sylvesterSep` for real symmetric matrices**:
`sylvesterSep A B = sylvesterSep B A` whenever `A` and `B` are real symmetric. -/
theorem IsHermitian.sylvesterSep_comm
    {A : Matrix m m ℝ} (hA : A.IsHermitian) {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    sylvesterSep A B = sylvesterSep B A := by
  have hAt : Aᵀ = A := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hBt : Bᵀ = B := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.eq
  rw [← hAt, ← hBt, sylvesterSep_transpose, hAt, hBt]

/-- **Eigenvalue-distance upper bound for Hermitian matrices**: for real symmetric matrices `A`
and `B`, `sylvesterSep A B ≤ |hA.eigenvalues₀ i - hB.eigenvalues₀ j|` for all indices `i, j`. -/
theorem IsHermitian.sylvesterSep_le_abs_eigenvalues₀_sub
    {A : Matrix m m ℝ} (hA : A.IsHermitian) {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (i : Fin (Fintype.card m)) (j : Fin (Fintype.card n)) :
    sylvesterSep A B ≤ |hA.eigenvalues₀ i - hB.eigenvalues₀ j| := by
  let eA := hA.eigenvectorBasis
  let eB := hB.eigenvectorBasis
  let i₀ : m := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))) i
  let j₀ : n := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) j
  have hu_ne : (eA i₀).ofLp ≠ 0 := by
    intro h0
    have hnorm := (eA.orthonormal).1 i₀
    have hzero : ‖eA i₀‖ = 0 := norm_eq_zero.mpr (by ext a; exact congrFun h0 a)
    linarith
  have hv_ne : (eB j₀).ofLp ≠ 0 := by
    intro h0
    have hnorm := (eB.orthonormal).1 j₀
    have hzero : ‖eB j₀‖ = 0 := norm_eq_zero.mpr (by ext a; exact congrFun h0 a)
    linarith
  have hu_eig : Aᵀ *ᵥ (eA i₀).ofLp = hA.eigenvalues₀ i • (eA i₀).ofLp := by
    have hsym : Aᵀ = A := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
    have heig := hA.mulVec_eigenvectorBasis i₀
    have hval : hA.eigenvalues i₀ = hA.eigenvalues₀ i := by
      dsimp [i₀]
      exact hA.eigenvalues_apply_equivOfCardEq i
    rw [hsym, heig, hval]
  have hv_eig : B *ᵥ (eB j₀).ofLp = hB.eigenvalues₀ j • (eB j₀).ofLp := by
    have heig := hB.mulVec_eigenvectorBasis j₀
    have hval : hB.eigenvalues j₀ = hB.eigenvalues₀ j := by
      dsimp [j₀]
      exact hB.eigenvalues_apply_equivOfCardEq j
    rw [heig, hval]
  exact sylvesterSep_le_norm_sub_of_mulVec_eq_smul A B hu_ne hu_eig hv_ne hv_eig

/-- **Spectral-gap lower bound for separated symmetric spectra**: for real symmetric matrices
`A : Matrix m m ℝ` and `B : Matrix n n ℝ` on nonempty finite types,
`hA.eigenvalues₀ ⟨Fintype.card m - 1, _⟩ - hB.eigenvalues₀ ⟨0, _⟩ ≤ sylvesterSep A B`. -/
theorem IsHermitian.eigenvalues₀_last_sub_eigenvalues₀_zero_le_sylvesterSep
    [Nonempty m] [Nonempty n]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    hA.eigenvalues₀ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ -
      hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ sylvesterSep A B := by
  refine le_csInf (α := ℝ) ?_ ?_
  · obtain ⟨i⟩ := ‹Nonempty m›
    obtain ⟨j⟩ := ‹Nonempty n›
    let P : Matrix n m ℝ := Matrix.of fun a b ↦ if a = j ∧ b = i then 1 else 0
    have hPtP : Pᵀ * P = Matrix.of fun a b ↦ if a = i ∧ b = i then 1 else 0 := by
      ext a b
      simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single j]
      · by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]
      · intro k _ hk
        simp [hk]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
    have hP_norm : spectralNorm P = 1 := by
      have hsq : spectralNorm P ^ 2 = 1 := by
        rw [← spectralNorm_transpose_mul_self, hPtP]
        refine le_antisymm ?_ ?_
        · refine (spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
          have hmul :
              (Matrix.of fun a b : m ↦ if a = i ∧ b = i then (1 : ℝ) else 0).toEuclideanLin x =
                x i • EuclideanSpace.single i 1 := by
            ext a
            simp only [toEuclideanLin_coord', Matrix.mulVec, dotProduct, Matrix.of_apply,
              EuclideanSpace.single, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single i]
            · by_cases ha : a = i <;> simp [ha]
            · intro k _ hk
              simp [hk]
            · intro hi
              exact False.elim (hi (Finset.mem_univ i))
          rw [hmul, norm_smul, Real.norm_eq_abs, one_mul]
          have hsingle : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ m)‖ = 1 := by
            simp
          rw [hsingle, mul_one]
          exact PiLp.norm_apply_le x i
        · have hmul : (Matrix.of fun a b : m ↦ if a = i ∧ b = i then (1 : ℝ) else 0).toEuclideanLin
              (EuclideanSpace.single i 1) = EuclideanSpace.single i 1 := by
            ext a
            simp only [toEuclideanLin_coord', Matrix.mulVec, dotProduct, Matrix.of_apply,
              EuclideanSpace.single]
            rw [Finset.sum_eq_single i]
            · by_cases ha : a = i <;> simp [ha]
            · intro k _ hk
              simp [hk]
            · intro hi
              exact False.elim (hi (Finset.mem_univ i))
          have hsingle : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ m)‖ = 1 := by
            simp
          have hnorm := norm_toEuclideanLin_le_spectralNorm
            (Matrix.of fun a b : m ↦ if a = i ∧ b = i then (1 : ℝ) else 0)
            (EuclideanSpace.single i 1)
          rwa [hmul, hsingle, mul_one] at hnorm
      exact sq_eq_one_of_nonneg (spectralNorm_nonneg P) hsq
    exact ⟨_, P, hP_norm, rfl⟩
  · rintro r ⟨P, hP, rfl⟩
    obtain ⟨u, v, hu_norm, hv_norm, hPv, hPtu⟩ := exists_top_singular_pair hP
    have hA_low := hA.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v
    rw [hv_norm, one_pow, mul_one] at hA_low
    have hB_high := hB.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq u
    rw [hu_norm, one_pow, mul_one] at hB_high
    have hdiff_eq : ⟪u, (P * A - B * P).toEuclideanLin v⟫_ℝ =
        ⟪v, A.toEuclideanLin v⟫_ℝ - ⟪u, B.toEuclideanLin u⟫_ℝ := by
      have h1 : ⟪u, (P * A).toEuclideanLin v⟫_ℝ = ⟪v, A.toEuclideanLin v⟫_ℝ := by
        rw [mul_toEuclideanLin_eq', real_inner_comm, inner_toEuclideanLin_transpose', hPtu,
          real_inner_comm]
      have h2 : ⟪u, (B * P).toEuclideanLin v⟫_ℝ = ⟪u, B.toEuclideanLin u⟫_ℝ := by
        rw [mul_toEuclideanLin_eq', hPv]
      have hlin : (P * A - B * P).toEuclideanLin v =
          (P * A).toEuclideanLin v - (B * P).toEuclideanLin v := by
        ext a
        simp [toEuclideanLin_coord']
      rw [hlin, inner_sub_right, h1, h2]
    have hupper : ⟪u, (P * A - B * P).toEuclideanLin v⟫_ℝ ≤
        spectralNorm (P * A - B * P) := by
      calc ⟪u, (P * A - B * P).toEuclideanLin v⟫_ℝ
          ≤ ‖u‖ * ‖(P * A - B * P).toEuclideanLin v‖ := real_inner_le_norm _ _
        _ ≤ 1 * (spectralNorm (P * A - B * P) * ‖v‖) := by
            gcongr
            · exact hu_norm.le
            · exact norm_toEuclideanLin_le_spectralNorm (P * A - B * P) v
        _ = spectralNorm (P * A - B * P) := by rw [hv_norm, mul_one, one_mul]
    linarith

/-- **Positivity of `sylvesterSep` under strict spectral separation**: if `A : Matrix m m ℝ` and
`B : Matrix n n ℝ` are real symmetric matrices on nonempty finite types with
`hB.eigenvalues₀ ⟨0, _⟩ < hA.eigenvalues₀ ⟨Fintype.card m - 1, _⟩`, then `0 < sylvesterSep A B`. -/
theorem IsHermitian.sylvesterSep_pos_of_eigenvalues₀_zero_lt_last
    [Nonempty m] [Nonempty n]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (hlt : hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ <
      hA.eigenvalues₀ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    0 < sylvesterSep A B :=
  lt_of_lt_of_le (sub_pos.mpr hlt)
    (hA.eigenvalues₀_last_sub_eigenvalues₀_zero_le_sylvesterSep hB)

/-- **Exact spectral-gap formula for `sylvesterSep`**: when `A : Matrix m m ℝ` and
`B : Matrix n n ℝ` are real symmetric matrices on nonempty finite types with
`hB.eigenvalues₀ ⟨0, _⟩ ≤ hA.eigenvalues₀ ⟨Fintype.card m - 1, _⟩`,
`sylvesterSep A B = hA.eigenvalues₀ ⟨Fintype.card m - 1, _⟩ - hB.eigenvalues₀ ⟨0, _⟩`. -/
theorem IsHermitian.sylvesterSep_eq_eigenvalues₀_last_sub_zero
    [Nonempty m] [Nonempty n]
    {A : Matrix m m ℝ} (hA : A.IsHermitian) {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (hle : hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
      hA.eigenvalues₀ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :
    sylvesterSep A B =
      hA.eigenvalues₀ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ -
        hB.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hup := hA.sylvesterSep_le_abs_eigenvalues₀_sub hB
    ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ⟨0, Fintype.card_pos⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hup
  exact le_antisymm hup (hA.eigenvalues₀_last_sub_eigenvalues₀_zero_le_sylvesterSep hB)

end HermitianBounds

end Matrix
